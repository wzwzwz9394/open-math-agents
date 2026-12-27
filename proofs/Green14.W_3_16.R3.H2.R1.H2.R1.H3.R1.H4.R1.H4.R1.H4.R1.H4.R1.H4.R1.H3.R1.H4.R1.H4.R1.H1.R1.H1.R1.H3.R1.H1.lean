import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H1.R1.H1.R1.H3.R1.H1` (p = 114).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1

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
    ClosedState 114 238 (0x220000000000000000000000000000, 0x12410400000000000000000000000000000) ∧
    ClosedState 114 238 (0xa0040000000000000000000000000, 0x1010700200000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 112
(br 135
(br 139
(k 8 16 0x52b14b52a4b10812a5263ba06c1077abb0249692c90a33ba0610254dad5b4ae5e9ca4abb06ea3e5e1b28f9288eb256540cb52c4a92e4bb2f5469f097ab4d9285024949a9932f4fb0c494cd519864e8c930e369705a95252c951b4e4c12e492dcd0a5d4cd565212e6aba8c62a1a8e9731b19aa2aca8ece5260b5304c366c950da491d4351b508c181b3c2b68a5e866cc509187195866a5246692a51963570cd98dae1a40e3a304465824cb75352c24fe3251d5d546631d9ca2a16ac1294ad2e4dd2ecc336451d3160976569862b4874fb344ac864aa7)
(br 145
(k 8 18 0x1965794f253754f5251f15759d5e4394e678cf24aa745cac628c52b5726e9b22bcd9989435351ba788a98acb3665689945a4c842ec4792ead2d64a9093a8a857b2c7b29cb12ecb92d5baa91096299a618bb0f6459025d986a71bc7f1dc970775dd5731986af1624a98acf6592751c671bc7f1dc6797661a1c5250a1628ea54a5498ee44ccd65a9c62a965891d4aabd82364ab2b46597643a8e53d2c4b99662c4ca49b2cd92856962cb364c1334c312ea3b3e370d0956092121c95568b49530d293354a51d04e476bea3986334decb4e4b928a4aa3a52ab54ebd)
(br 151
(br 103 (k 6 11 0x7d316629094b352ae57a924aaba658579475d62c94215652853e9aa4281b34a6957284cb958cb5964315206909931d) (br 79 (k 8 15 0x11d454cd2f4c944c5a91944d32a0935929f611e51ad4aca6a64a65413eece5bcfb40c92d6f2e102b3cacfb40d1b54f0e77145456b2b58af9a9928197a4553526a99262a4d046494a9ac94ee0867b24aa32bccb30c8e2d5194553526a995044fd2b648d92bd4a9ac94af57176619ba255491639aa5725668ad5ea1ca2a429aa0658cc7b0b5b5c455cafadd75534d64a131adc953540d5346e92475257d8b5abb1d0cb9fc9627470b2cc57a52931485194d59a1867dc8535465ba0cd659565794b3f0c9569bb214d64a14abd4d62b07) (k 8 16 0x2aa41a92569ba7daf4a10952b57aa4942ab1bb031155ea6a54b0c438cd474a4c845092a8e95a5295762c0ca9559032a5766586c99721285868f0b93052a08d2058a8ec84c145a563751d818fb3748546cd93057a23ac14544d5164ab144d51d4c4ad365f62b682bd43850642818fb5eb151d3655618a8e95a6ec84bd2a586af2c64fca92f447ab85e9dc50aab2b1fe6e4d64e4848aa6a5287d6eaa4bd439212f428cee9b8bd43cad674fc6615a5aaa48b10ebd1f855d273da548b4fc6e96aa9258cb9f65ed5c95cdc5497a872b86ea3a56a7e9548456aa4bd318a4b3515474a495f21146bd17aa955845c8455a6abd2a586bf)))
(br 142 (k 8 20 0xc1364bd3244e54e496a69f0a728d822bd766c99a4b9922f57e046a2ca312c83b5b2d612c22d6627dce49fa6b2546d534f860afcbb0bf2be4a568995055d26b2565a369f318af131658b519caf9292551a369f378bd15d505254fb2c7721cc11826c97a2f596a71314dd254351b609b2af49d1c649b24c5199c8af2f582254ad1b30d92aac5ad4d46d554967ea993f2fd4b4d5271b325868dd55498a7c659128dc3642304ad4357ac31962d53111f4ab366a2d4cd819435351b4961a8a91b4e642cf) (br 148 (k 8 15 0x2542c4a6d164233cab4a8cf81b1427c5fb0d6598843a6b0730cbf46ccb62af45a986187759a8ba6089aa7cc365a728d89aa5632cc5491869ac64c5a6b345392e3050e14e4ba4c6099b07a98f612121c9528d135e93954d625a99b074f829c8d609165796a5097ebd17a5aa7d86dd1b26498665c545587b54d9e54c69a3865d1c12a52a14cb9fb3c2259a9a96ac3135428e23d947530b594aa3a9b3f669bb494f85fa0e47946b5525151534f8f649b751354832e96c889f29d9acf60c54b0e5725) (br 80 (k 0 0 0x0) (br 163 (k 7 15 0x2d6838c498acb50e428da630d056912cd9f843986558bf30cc94fab4cd90891334ad19a5694a991134694aa9624569526099a52d261b25282a78cf3ecc350636938bf2d4dd17f0d1569f153c1a544aae2a4993910fa6e9493661b750ae34b364e6a661a823651f5553ecd10d534dda8a834b9286ea1a6299b2549e62282c557446d9aa6952bec9498a728daf49ca4add908c5186434c362c961335) (br 166 (k 7 18 0xc590a3698c34b5424a5a26316432518acd24e9bc546e97a2ad46a58ba35a4227cbd668a5334bd524dd2e56213f5f17a66b0ccfda855d4ccf17ac362892932c324aab54db213f41d5749d878323293a5692d4c9299a62b3f4209741d2755c9fc186f5dc9fb5b0c8da575f18acfcb85f9b258ad49d24acd206c5262a4af71a4c5091b325a890732e2b35) (br 169 (k 7 13 0x335b213eada4aaf2524a95c350910d2664292c54b7a7230e0e938855d56b1bb392664215ea4b14abe8466afaaea1ad9928a4c952724b21c688696a6e986c14e49ca929bc9527486ca2bb254aea218664c1e2b35) (k 8 19 0x1214e44f89327e1a54c94929b31509f2bc9721c66a9e4a314bd2c49fb360e5191f494a92f583351199aa1a8ad6447d2705cb2d398fa568da7e6a8ad7c5497a2f54924e1a8a99246d0712752d2b40aae494dd324b92d53e49d16549395ee0c2f57e58a97514566a296933242a4bd7d937b4a4f35b282f57e4e99b31314dd4345953946e6b2121a549172513f4f9169bc645054b50e4243a4b15b5893a1222e3335456be4544857a8a99a6e8c1214b53363286cd6b2c319a8189314e6f2cea586a2a13aaec653112a81b14a515d28d21368953e89562c944249f504b1ab92e47ece9392546eee47d1b4fed70d042a3f3f928b52c63640ca72558240d46cd0c565c566a18b353349a95795a3e93c3515af866cd48d9970d456b2cf))))))))))
(br 132
(br 139 (k 7 17 0x374629a667c345693e69993131354351d4aa26588bb3251d5b967564a32c5135389a9630d2d51d67b04aa8b7304ad6288997da4b154a226a4d54792aa95564526bb755b56515a60cb5ba26f5d5d5592b4b3ab2dda2a6a375198ece45685d5a651c9162a549ba1d6718e609a7136e95959ca38a8ae93ac5525159a8c7304d34d44facf3386c1c4d5234fd334ac4eeb34186a2a2cf0d4ae3a59dbb1b) (br 131 (k 7 16 0x55c7c1874912b3f31e4a4fca5c961a18e6e9665598a60c34a2a4b3f18e60d263e1ba619830d4fe36314c33245552a4f89564b1e2b3b23e86a6e998c94f4c392a274718a52a922eaa5d756d2d54d1933d9286193f475561a27c834e63218aa6b250d8acd4929826189fc954a50864cd53f13951e7aa2c0c2456ec762862b1d358a84fa7ec72a55d44c8728dbb29) (k 8 16 0x48d2b3526aa4a7eb318a56c0c9a850a5b470a93d9673b95a2614752e7725465291665490d5b8de4f89f3dc6d3728232d391875759e76a3cad139fafc8d04fc967661892cecc39ba9e11d438f3672daa696a9ad64b12b24e5633f53e4614d4352d9fc8c9f29e5fca62616e9db14dd81895a6661857a1e4689b049ea4699a27250954964689ade8ec72068d90d2a53331d2340c92a372ba39475353932ece4e43168f1b32ebe454a390695a470d256a3a7cc740eae16e8d97e9ec34b5474474a5434c55f91d9ec967e25692b1e6ecf0cb4e59e4e556286bf46d3d19f6712586966b3a5c3159692a72c74de762969ec951b4e54313faba869ca364cd068e40d3f09d6095b6150c6798f3918f258e8cf51d3b23b2b40e5222ca921a95b04b12d4bb15ac534c4351d608552a4b10fc8165a4ac725c65a7292b3e471f)))
(br 126
(br 142 (k 7 16 0x85454b517aaea422f50a2f55d2ba7d5aa2a26465164792266b311324293a3296ac497a2d3712d35d2f5435513749e723c85911f2cd447545589484a119a5c5214cde433ea266b12334932dc85276f2890cf5aad67d8a128e4996eb5de5154c8c1274cd62d1369aaa52952c2988bf305122dccd4e4b230d32ad1864eccb47d9a4ad5a2a2954a58325) (br 137 (k 8 15 0x2e29f2ad3717e5bc9c4955a589825e9a707037d1d2b9f9062791e26292d1d2d4f90e5bb1c304a1548d33057a8182856e958952857ad32eca3ad65297acd4f8cd304d383a3e22d251765e97258932529bc294b14395c2c4de52a8e6302f52dc1ad66f54f5e20496ac66f26f361bca0d1d59295cf11d7e2f5a69f1034fd87378b5265419b92569add8f2f04b67295cfd8e131286aec72f52d9789fb1d1e29ec79392e8f89c983274ac53c674b56b49c8f4fcde2bb1d4f23) (br 129 (k 7 14 0xad4c483245294e4264b12f58e162c729d2722d9a18e95a7d962a4b12e53d4c59f210a3cee429fa0e4ee4e18f474fe570d16a999f6558b1a7d554e59e334c1182af13923eae43b3c9a935205314c9555253152d395ab1e5e0cf459336b3ecc1d3c2c59e6e90e6097a838cf2f55e5d94b4dd872d54f63cbe8e4f43e8bcb3ccd3052a50ad4182952856b49131679665d9425ebee531f) (br 134 (k 8 20 0x99c7c41d1b47e92267494c55247ed3470aba7e929d48393a5a5ad338fd544954f4ce3e33e37632ec8fcac90a624554d2855128a8aa4b894c5214c9254f58927aa6c8599333315483064a334a961a63073ed210c33056e92a6667c9cc714b928a5a7a9f33e671fa49071326798f271331faccec2aac334cc732c654553b4c4a54d4a5a4325838ac9629ea430728e9fb3e362773f95d0412acf49465afe6e92a4294aa2a4a7519eb72f244952ac9644f4eb270cb67a4e83244bca7a92c7e8e2f4a92249925d1f56976276aba5b3f47e5723) (br 131 (k 8 15 0x2f490a2a92b0c5951590a62928c334cbd8ddad5f29231e4e5ea2a27cbd496ba47c57a3ed333456af642525652cb2549e7f2f27ad2b2a92a6252565293259793918f2f938bd27c918ad4c90a2a8dd3430cb12dcd32f4619ba66cbe428da3f470a92cc98b1e4a19a5caccbd13e49b1e3e14966982b32f636112ac9524fb1cbd8acec2ccb14848fa42c72dccb15290b0c50af53e28525488a92f521a393f494b3575212f6732924a3e8c35c93d525254c52f0fb92ca498c84659a71fa38c3186aea3f6913254e6559524acad2a4907271826655325aa93f26697c7d291325e88238973214967335) (k 8 16 0x2ec2a257d5d3b6397a2e5a60f6c79b94e26a52cbd7f2b33c566429594f2ed8d1ba4aac3714ae6a27b2b25c9133e471f257270d332d3e3d86098669abe5e3f8bd34c659671f43a6e4789f51d354ba4e51d272822a48b2f65e198a92f7064d4b3af88b2ced687137959ec4d68ea08d34c4b997a7ca3a6ab396765d5751e5e4b92b2f4b393b0d7e13f97ab53758c9aa7e9097b4727d6e1259aa427512f9091f51e6a27b479fa629f1475c67e90a459f1b))))))
(br 125
(br 95 (k 6 13 0x62a5e5ecf5212b53133417256af5219799f2d23e51e7e93c942cd8a4f8aeb152a27cb35a89aa54b366c648da431d2564fa3a056aaf479dc94c150d1b4d67e51cbd12a535614864aa4cec8ecd64f0d) (br 140 (k 7 13 0x12b4bd4b2cc57896c5cb35b8b767b146c84be4b5d27f452733d2358a9518283a744951b2dd9e5d9172ccb1619822bd2745ccf2dd8ab51354be0e24a96a6b1749d4d48d4e0b160c5d0367b3483a461233b20ca74ae4e41e2f0d1398b8a716ab793a3f1d) (br 131 (k 8 17 0xc30dda4a82a90cda4a7ea0acc6c98aa489f5193f47d9a97c5c17b5530cc55b462d1462d35ba3167a23ead4bd4d15a85234953764a30d9a16eaeb746ca3ea4c962f2118a5c9ba9c93e15f390a32a4a54796ec927e4b3501c5553245d674c14a942bd9e8c9272aaa8e64cf45b672a3d158a16ac9364d330c9fa5ec59285eac68b98669a0d474e45357a51a7dbb2927646d5d54d219e84e912c951cd33366a27e4bd4d90ab4a9a8ea6a5e90a6acd92cc41873b5049f929254d46098666cc62e316421073b2b64f0d) (br 134 (k 6 13 0x6760d1c4768eb719a54c94304cfab827e926ccb51d13e8ecd46199f2b19b318d862a8c3f91e67b364b1718256ac24f962aca363059f3f1863055750d255391d30cdd2f456b148eb056f27) (k 8 18 0x1234d4378ae438bd484a95bcbd5f55c8f25e91a534f25c5ba7c252bd27ca997d1d3f1525ec9d1f0b72949aa47254752a9093e2d52127552cf0a3484c54a44395a518a7204cf66cb4524b55b9333515fb299e8fa631d9c8277216e87727c5caf4ad969554c55b8e88517b5b9aadc0ad5e902c534cc91933bd4d6e95a1c969ba66a3c96a3acf9794936462cb49a98abd33451d6edd1baa0c763617a9791e53a7e8f99f2d25e8da6335ab88d474ad3142b4b7649825a98aa31866995d5452d5b82dcef5d4752d67cbc5b99e13f3b134853652d47d5a315bb210b31ecc32ed1e8f8952cc7753a5e0fa62ad4c126c3b92a5aa9d9ecd92c5c25ec55b99a53a4e678cf3752f097b165ab712f53ccf96a52c18b83052ab094298a7ab7334aaa7a9899acf2b7170a1a553d2856e4bc9e3a1ba992b44755767b063f03)))))
(br 129
(br 142 (k 7 16 0x65992b70c132cb71965ba7e8ec71416085056986a629eb068ea6895214b55356e2749565a72cf286a08bbaa6afd0ccb4e59eb5cfc5a8994cc2a95e60ad58e9384ad54992d4ad4c44a9964e95b3d5b8a14c45c56a9acf59f2f04edacbb2f4c718f414cd0e26cf6264a0b1d265584c955585454e68299b2cc79029aa8e3b8b563cbd3e3052f32d9f1f27227f39336328f8c74e4dd1066ecc4a299e56c7e5f17) (br 134 (k 6 9 0x83c7d2d20e5ba7aa5ccc83d3cb0a9a9faae15e67b2cad8f8cb2ccb731cc14c60f411825b95a9fa0e2b467cce4f3b) (br 140 (k 6 10 0x10733ccb304b718b3d4b49c939838cf8fa6f350cd515355a907b5a673b1074e66a6e833ca362a3f399684fc1c912ed9b17) (k 8 14 0x13514116aa0cf65e67864cbe8a32c63a6e83cbccf9ac7d3b27a66a6a6493f4e4cd20e20d82b52869c997355142f67b418fca498864aab074dd4918a66cc558d3797cc66a3370755cad57d375044c4c583a5f35668cd0c16395b2f6ec5c27e5253a822d48b13e155873056a49d1653ca418e5396ebd94d067a25e60926c725d176ec4c50533979820df2f4dd415b94e29f2f25f474a418ebd335966099f414cc51c974fab63e9d8c13349cab416289b14a59c95ab718256946525612b56e67856a52b79bcbe2f2d29e9da2e2e5754e4714c43e9398ba66c59a862cd549a688b29ca6cd45ba9b414ee7a2dd1726ea4cbc62d365a196a6cb55a252a2a7a9a91f0729d3b45c96b1ccf6681e4a95e9624e93551c855c98a66c1c83a4e53a8c5eab4a393397b2dbb21))))
(br 131
(br 154
(br 100 (k 6 11 0x3347d4f4c522e28d6a4e9126698b31262274a36293d66c8427665d2d2f484fa6285189ab59e84f98e59d5caaa634927f3b25f1f66c944e8c55ea9a5367b15) (br 156 (k 6 11 0xc32cada962dd294cd166c51466e96d376962cc7121c8327d9b252f42bc7562858b2dba5b4715557b2114d5f70ab68d3104ad966aa28cdd3364b29) (k 8 16 0x2339d13bb11ba993048ca92869ba94c94a6a4261892cec92d24854859a6597a484a490a3bb34b716ac319acb2f6aa5758f52c5ec84872d2bdaba57aae9fa9755db8a4b34b732cc72f46688debd732ad5fc78bd43a4259dc752335752668b2bd1b2d2bdaba57aaea5d5736335252a4b9454b5294bd1734d0b54cb3a92a9b55c6a7c5c9328cace8691e2f51b8f92f4dd3b1259da2e97ccd274854baaa0c4b9a6659254355e51533a78a714e6f52e7e9796915eafa7e8fca453ae5493a92115f29264a92a3491e96929c874a5490bd4355e3b8af5399c96242af242a2c7c94cfd2f0bd5ca92752c898a1aaf19a9729d065845ca4a4c9528696ac3242a4a528da1a92b2c37531948cb46d33a48b54cb353f47)))
(br 139
(br 134 (k 6 11 0x61d254128a1bd739fa2a69a831f464628d35194530e69cfd9b2515a4194555d3fa3cc42cd53a4aa28c84ca7c916689f47ecf33) (k 8 17 0x47ca3a72c552497856dad4766cc44a95a2aa8fce58b210cd2d4ea3691a565392953e41c64484a359972639865b88f27c28cfa28d1b752ba364fa2147746c4d2f5289f146c6895296da46dd4ae93e46c4d2f5a89f91e4fa4d8f55c5a9665c98261d252f12a2dc8723c9f4bc64d74b242aeed94ed1f5693928e34e7f5708e4b8de698c33b89a2d8c12d4d34912e4f98663cec4b83e91eb32b53e538a761b6416d734ed6669c7d9b2528e093aadcd6d55c182b75f559aad951f9ca7e8d959335392928fcbe8a5152946d39276b2a3f2f126abc4e4a5555d19a5c98f490b12a4b72b6aa628c5a2af51f909655242e4b14f9219cd149faaea4d7632dd18e5a98634cc7418c5374d90b3629866eaf445b1d2208d5cb657125ec312a90b1d3e17a59986c555452a2417485266aac2a549090ab924297c959315))
(br 148 (k 8 18 0x99c95274545d4a1315318a87527d476e99a9e89ea9b1b4cccd2626ec5545aeaf44553349c67aa8975cd5f4f9259c93d64899c9497ab31516e4f92713ae848d8d3927ac947f4619b25314bd106dd13e64c573213e286baabd54a9d8cc9c79132722464f53c286193f53bdb1c9ea9a27d2f30cc911b4ce4aa2a9a2e94660acd9a23693cf57a5549f51dbb490b518ec59e84fa72a3cf52f13e64a72a3b364a494a147c97ce5476e92547cbd51e8b3f05596ea3cf58a11653cf5334a912a494d4f59a03ca14b14e54daaaf4cd2a451ceac56e864b141e49f2a6aa62b762b21) (br 151 (br 94 (k 6 12 0x15a33aa4d554d515ba66c853d27b1f44c54cc7576aa2c8acd54ce21c6f2dec631d06262ae9bcb72953e13eb898e6f2d59315) (br 138 (k 5 10 0x89a3eb8a7c8316b29453aea7aa6d544fd9cc913a324b92ad8a47dbb21) (k 7 20 0x4f4c3a96324af55c951304d932b52e48fb2446a564a13e57a3f255054552847d6b2566892a458ac71ba66ce42d4cd92a7a4ea322d58e62cc412a40c955a3e862c96ba08b92ab6aa18b25a693a13ead2928faaca2ac4c766856b2c5c98f4918e40c7dbb210b547c4393e3591e8f9861145d6e92a5a94ace8ddaea9b4914b34d5a52a9a6ecfc2dc81324c35355a4ac864a2d5375067a27ead57662a9))) (br 163 (k 6 13 0x6e93355315650c547dbaaad14a4a269f84fef23eaaa8f966ad15a5b9bac590c94374c5909829ea369992118b4b92c3486cc43354b9294ba2a7a2e2a4c963e9ca633b) (br 166 (k 6 13 0x11549531125376428a92586a629cadc89a8699a6e93a2a9ca6286d4c49d334fe42b3962c313e9ca1b5f2fe4e67e27d4f9e90d2f54609f92a3693a733f24ec72f59a4e5633b) (k 8 20 0xd3304c53244f51537642a4a6227cb331e4a9f92146d314961ab704ed556d3150d18b3d5164298a4e24e2eb124cc850d8a89fc864ac32baa4a7e86a735f2824ca7eb1941316365068a2366c99aa290252a7cc331cb79989fb0d339389f2e2a4a543269679156659862955d2353e17f2948d2b5669f32cc39f8b363b3427e1a59a8c254dd336933d9289f98ecd1659fd2ca39c8a49472524a62c366218a92b1c9286ea7e8b3f09f998fa61c36324c53316e5998a61c346486b27cce57aa2c78acec9089f53e26aa83767f259ca864866eae81934f9bc854b50e7a4868a4fe6627ea7c964e988af95e9158cc92669f8a89fa87214c525868a48a0cfe965189f31d9a9ec953714b9299a9ecc43364a98c34869254c53e434ea9cc649fc9e7753)))))))
(br 139 (k 8 17 0x89962c715a4fca35da8ec51334c53e9fb4ccf09b5895224d46668afa9e9f99f5728c3c9762554666a279308349902379455f647891674a99a51dfd4e0de588b6bb4756e28e672baa3b76bfb5acfa0d1d0a741a568ec4d8e2ae8990747554bb2b51dba92d24c6f176b71068eb1c29ca341b3ed6c11862568e95ad32cc5e966cd264c34f8c33151e6084fd8a609874727c4aab51d5b8c329e754752b27d9f1b166608c15698a6c8b725d4f23c9f18acf519650ad27e9289164a498a6919b5058744de4791865d95ac4a645694ed9668475535b93f3f1268fa93414ac95a632713ea9b12348f26ccb62725) (br 143 (k 7 13 0x143a0af250e662866798f414cefeba9474ec7b31c41b3ed648ca0ad747abb0495a768e8cf48d3bb59354543168e4b95b6b151a3d0c9199f57a09352d6678df3b48e66cb09f17e9731d279d84fced9e5857158d21514b2d2c90921898a9a5d068e1762bd82992b5793663a335492a4a8b666a1ed1d23aa5abccf91c9427c30682a7afe8e504a0d1d9e28e9f1eca3b3e771b) (br 147 (k 8 16 0x338a599e66a7d1c55ca332e8e8da0c67986a7a4a8dcac4997a5a5895e51965899464d95e46ccce9a364a3cce868d8429969919a3cde4d992c7430ccfbc98e2b51d29a60a36a1b0c6f5b8c346c17ec3a6adc6f1f45fd0ccfc394b484a3145bca9a23ab72e6ab30ec255547a49475c55390afc2dcc35fa5c5fb1c5b94a54b3e4a3042aeb7acd5359d6edfa8ebf17e4b9bd5f31ccf99cec70d9e9f8ea51d4d55d4346d224189155c7550d1b30483bf94d50d1b8e8c327e8991e52a9d5b23) (k 7 12 0x619829dadc3056e4fd1c27e8eab8f77f12da3aae59d4755e772b2aca391d5bc4ca3aaea78c3928a1aaf2b4945a63ac12dcbb2864fd5f2bd9652ccd92d1e462af2327ea78cb2dd4f30683470cb494c12f68f1d89b1c50452cecb58c652a7e8e51e7e14f49677475049d9a73f959474944ee8f1b8e8338ea254754acf2e194b4728a3aa4a55d43496573f20c4aa7a5894266c7646cf))))))))))
(br 103
(br 139
(br 132
(k 7 14 0x11a4b48d52b14c92641070d52834ab250c6c9bce56a2d4a92956e2caa0a9446a5a9c94a81cd496ca58a46cc125b3718a8e96a60c7d3164a8c8d91b2dc1f506c1529354350314940cc79ca6ec12dc4b5169a952df21b1b62850c6cb74e853c347d224a11828db156a4e51b37e3ab1)
(br 129 (k 8 15 0x23298cd44be6a7d5b497a344666b4d23290a74a6a5ea52624e57262af4162c53069a2dca3465312f67218a9ac7e5f2d11947d31609194c6724c65f1d0c913264d36627d9558ca5a8e8265733197b344ed45468fa9693a26b8b14e3a304b709d64a6a94a9ac54740da71458c95053aa6ad54611ab6aba2563a96dd722146b531cc52e4d61825c98e5ba9460d1d157639a8a32556e93ad4949639a8ab2dd92c59785395629632c11169fac6b531c64ae44094a48b159a0b764b164325) (br 125 (br 146 (k 7 13 0x11d27c5a94a609496495d2752d4765e9509d1529a8f64296f2f5a92f60ca5629725d11d5a94a628b52e4c5979ac6198e628a54658214a64933355b444a35193156a0b24a98e994754e26a8b324c75cb3464a823258a29d9b21) (br 96 (k 6 11 0x2c44bd41156b19692d94a9ac52d4408a52c4bd968b18cb345b9a6278f25559a4652a58c742f56514b4147562475194e59b0d) (k 8 20 0x276ad9369ac7423e9d943212334d6697a26cd3465398e8b13461a8aa648a96a33521a692a25c64a3a9523ab126a8ea62cd26a8ec8496a3b2f428b12e4a52d4968ae724b4bd10d475623149b668fe908c397a146a2f486a5a8eac52f3348ec847e2c49f11ab52a4a70bd9689586a2a8ea149210d5494a9325ca62f4c530cb52a4b913e4b9365ca14ba1429327c9725eb529cce19a5acc5213144ac351d12b1538898af2aab3468c746698658c35154c86691a5491d97ad454ac48eb251f1b17a21b1b4752a3146d4351d9c939b3a9a12269cb42556a5ec765e1af2d4551d90848a5c969429b2d49d0ea6bc3486c7562b7))) (br 134 (br 102 (k 7 12 0xa0a7e91a628cc3d2b13e5051d348b1474b223cc5304f216b35304b12951d448b1bc9351867117a58a6d331b29230551094528e451a367516a6398289314e24d4b112e55a6c9aa82c518a47582d3b191d0bf41bcce427d6a609562d5322e89f528a51a44da66825953b47e3b25) (br 88 (k 7 17 0x62a6a5393763535792649514743d57a4a5a8c965c497a514a59a8a7526828e947164d743ed61068792aa54d4bd5051d9c949292852f69ac10e62835548d4d3a8599c8854ed2d4e5ae8eadca6b2a9a8fab6a3a1429d13a5b29d4d137635e6b256d4929f762734d684478be5389d2952b59d6895186a7cf95b1366b91f49136950b6bcac6a7c1896d6c5f524a4e3c566934d153635e7231b) (k 8 16 0x4ad8a55b7c62c6c62ce44e4a75e956d12324687529c9b07f4193650ce41fc8d41b7d7a13941a36bd5288d26a93a364da72bd688a12f4df494d1549394955613950936bd2a56e5345ecd41157b4549412882b51ae1349d41a94528b229b452d4a55e953ad16a9aa4a20c9b52e7c5296b9114d4688d9a902548b54d57b756093521e95a365ba72bd0712f4d1224a9a0b22acaa646a958aa31752356a4e9522358a1959ca93752645252dbad949ccd57a528c11125093a46983752949caf63a2dd392d45b9359caf420d0f60c76ce17a5598e5b88aa92bd50b7c1c4791256337c995e96f1b1635ece41c5be5ba94a9236a39ae5b9539cb16b295))) (k 8 14 0x4c5214e5193042aca3484b2a6ea4946b59883165757525738ccd44bd2398a52958a39c82369f26e5e2e6d794f572565351cc45354737d2398c866abd24e49e5e13731316364c67211b534ee4f96b4dd635958397cc66a526420eec18cb349a8b1c6d2f23697d6e624e52f37e331d29a146bd5858f595735366e2552b56521a48d12e53228d210b94dd7a646aeb28b995cbe631516a529a26298242846527ab986992ae34b04aba4e62a1462d959a0f6cda489ad8d5b5ac2a695a4cbe5448cd6d534acef570c1ad94da9ad7499794d33462864b146b1f52a6b94e931524593a8551a4325)))))
(br 142
(br 94
(br 128
(br 100 (k 5 11 0x46d2638a54cb0b54aadcbf26c8a8835a9274a90aa312751a3660a9451a369f) (br 148 (k 6 10 0x4fca3c6d3b3ed2b1875ccd352d41a1a37270fb7e946a6a5737127499374ad4a50e8e40d1b3ed6f2f) (br 52 (k 5 8 0x12ca52dc9b91593a361d4a5255a22a32f297377d95545683590a38da063f52f7da8369) (br 180 (k 3 6 0x24ea0bf5755352f) (br 36 (k 6 9 0x689fb471fb351fab725e9f9a2255fb79143a8ac2aea8222b51506f3a90a6d75419f9152449a1ac4d7ed647e94665a5e4f48dc9c8dcdcbcabaa0cfc51c61bc9867dcbeb259) (br 188 (k 7 15 0x97adccb20693bf48ad854d21449d3f5356e22aa8a8298c8d3f40ca0c9dfa6589324e9fc8c5aa9435903a3ade5e990957ea9a0e32f34cb732d4d262fd2c5321914224f2f484bf2c5322914daa90a8a893a9a9fb2c93bf4294b5c0aaa2d6069dcbd3239) (k 8 16 0x29737242485517ec8ccb1219bc6d031fa8dc9c4dd318da873f11b7d8a5619a32f242a0a629e94195895c6d2152e6e46e7e1c53721c9930c8da86d15064e4dc60932c33448da42fb97d642dccb4beea345fa254b160a9a0aa6516a5d56d2a9c44a9849115f30cb1a18b7979317ee65324353116a6889acbd377da8359dc8645090a49d4b2b32f2aa8aa6a42c84a6a5e52afc7e936b126aa0981acf25322924e7ea3624efd46e6e50e7e344fb2de5fa91f632d6a68aba2d5152648d9fa65b56b9b0c4cb445465e9bbed5dac9514c45a9a27dd6772390fd939f695a36af91b4ae6e2367eafc954867e1863dcd54724ca52de5f89)))))))
(br 126 (k 7 17 0x5fccb0cbbcd0c43ae653e449389f1cc8b28c9b134cb8fd9d6d2736156ca1a5e8d89fd65398fcdc27cf2348af26c9f4cbec25e34a8e1a4799ba55f632c21d323c8d2958f9591a1456b2956a42553379a1d552910adaa2a9a96ab685ad646926539688b54d44d5234caf25ab44cb31) (br 138 (k 4 8 0x68b7d1b47c3453d4c5be50d964c53d97a9b0f) (br 134 (br 156 (k 6 10 0x505955e53337cadb16344df4cca55b6e61a779b4c9c4d72a51d3d6faa251e82bcc3c4c90a519be2c49f28c9b65aff1f) (k 8 19 0x1a2344b534a8224b2c7da14535a2a0a8ca09f6b706a146b50c285274a50a4390b24938b7ccc8a32fd213353a14a5aa776a564133b096465cc9a29db2825906a53471a4d5990e268866d1d3181a3e9d13bb50ca2294a4d2b2a8e37b25452150499a8361344b0a36a6d679259433599a8844295465fa4266a7442a8a5f8d666a4239dc9621f6a0d0ca3c6c4696e35946dfd4a642b2a721d4749e365b9210e25d52a419a3596f982791413ece22d5a22aa6096a28ccd309a35119a39594328e266a753228e93c6cb7242346b2df31ab2b04f38929a24eb7214a316a46e66a0b2c5199ac116e52982df348bf334b0a9a8d9466698428ccd2c859148ca38a758d236a6d95336907d345321e43cdd5691469391a3f96e996f834532cb13f4cade9b79)) (k 8 17 0x1a29ecdc5bcbc9e9a34726a938694d8fe0fcc351cbc9873f2b3354867a4f4aad0d1f3ed5d5089c96f62521b6b3a1649bbc8bce270b430a351e875b13294d544e6b29191b64a6b3d1826fbec6fc7da214e9ba8f3f2ab5d10aaac843e9821f4f2648c968cd6630f145a1a3e7d96a5352f16a4594e2fca799abaa0d0c509f450c7c5bbeeaa3ed330fbaca557912a539f6a0ca4792f299ce44e68e9a9f67a51cc726aa72dc652866212721ca7a1a9aa328ea1a4f2f0e24be4e46b04274b51c89628d312d5923786f53b2da303)))))
(br 102
(k 8 15 0x8fa369f09a92a895a94e58b1d2113b4b656909252852d63c046491f95a424ed2d2851f63beca3abe8f849e86caa9c53cccfb505823069a24e99a7616a9517c838fc649da425064f010b5a3a3f317e81fd2abfd553d4c501978930f6d3a877718253b5c529269a99263c9c258c64998e60b3655b071f1434d6ee9398f2f92c0c1268fa566a17f252c453a82c128e0690c3c12a4d8fe9912a52963195a58266c28cb5448e234e2451863c9d1f4c8d334da41c47f4c8b24d9a77992850e7650c9d0f2f299a8292c7e7218658d94a3a72a1604389a693cee370d)
(br 100 (k 7 18 0x10f09327cc73445b25e774ac959a24fceccb80a3e2dc65a7e97c04638d64b9ae2564e8fa9651c9451cc4d181868c062a13d9aa5452cd728e4b03031a4e46a554b659be519564fb461e2dcb184ad40a8c966a954861e958b547c60bec97cc54d09f5f90e5192b2581a2a1f5038484aad5a29d0c1a5e93a7f0308528e064fc3d099292b0df5065ac724a51c0e022544f28c24d46b531da2a5) (br 104 (br 90 (k 8 15 0x285272941f4911a52e32cc15794246493ca48dc25392e838d652351d35129610bb434e52515e53b051b1989aab234c65794253920939494cb27cf44ed3e1c51b4550f529965091b3f5011fa8099687c6481ca4ada6f392e8ab2749f1289328460abcab32c663f4692027e99687c65791fb392090140d1543c225564fbf4cb27cbc93a869a8a51a632464894250f4048c9122293a84c0d1a2b319225397e942a309ba4e71244a18c929248fd348819a51a95) (br 97 (k 5 11 0x24a8da42879f6848f29d45446d5e53bf443e5ea5) (k 8 20 0x4ec8da572d12a97c0c23e5e4abed0f4254a25a2360684a1ea52554653851a949d5d4794f61a0894aa8dfac11fa53b2c4ca5225e51a64910923891208b919265193e654c879124710a8422283c93d6d454a25444ca25152e843a4665244a7454d2957ea1a1fa87a1b59196979be1d5fa928fb3f4a3190ba438f3090de8907f51926994e81f582a5a1c60a54c1871465332f12a97c9497c6c3f8de1fd3741a32a321a84b7d4aaf0a394791a06957e942868fd264a34e8a35284e8f72f14aa31e582ab))) (br 96 (k 8 20 0xb52944cab23cbf493c0429e322bccb0b557a76954b6022d4a584cac929253884cc9512508536aa1ac656d4953d1124cc04aea843a8d2715a8a0a52b88a23696234ad4fa1c49d428389123ead51a58c469c4588ea9791292a752a1294d56aaec04fb47c9fa3f191419acc44c8d29493f8cc95fa0a136b82cc93faea6a4ac6413a715f90e51a5e4ac944fd2f929f684c054b030a525606264a10872c4da0e8629aa945b94a95808b8a6479564574fb4a96a2554b1926e939f70111f40d2a438af97c95317ea12c71621753d2a89e947351551a928b11e422d7e9e9629d4e50a0fa80912b1132bf2aad686e47a8d6a464511898c8a23ca348cac292a362dc3229c7b4389bb18a71fcb76fa644696e8ca72b14a88cb1a849c50109a50a02278c6bf2728ca54b0a3220a023897e4aa8c29e3284a024aac54b0d) (br 82 (k 6 12 0x1888a2666abf24a5b9b492cbc464e250a7ca31468b25ec713251c3431c9f4d49580881adca38c94212ab723d1f28e1ab1) (br 80 (k 6 13 0x2728ca544a90a84a7446e02848951b46327a50e5e7da0298adc8fc6461ce2bc93a22ee32781865ada80afc5ba54a31469913284a325bac61a46d3e12ab72068acbd8eb5) (k 8 18 0x1192329509d4d485585965b89f8da7246d1f2324c8da39a664293acb4ac3465979448af4c8d212a4fc8497aca96b1c93a769fa5f0308532eb244cd6020de256b25bc0c575034a923554fac78cbf44be4a8ca6280a1e8488095e3f43da4f014552a99133690c23ed4580c644ace48c9fa80ac43f5454c962894266a1326fc04a346c97b2c80ced151269f47d099581d49f24e999a8b69c465406b24fc635bafc9a8b749e4a4d6632f0894593ea30e33d1011aada3e8ca465129eac417499808699e8a725caea7ea3adec62dc539265be2c6dc789e9128cadca39265ba66f21221688b192c5792253a958185b91a4b94e40d014aa247ea0684a02b1057bf503234b74a9034250158a658e28c4fc632728c9f492a7446539baace8934a54bf2325b9011c5191128d1128091eb74a946990a7659468d8af5bac61ab5))))))))
(br 151
(br 129
(k 8 18 0xc550418ec550e533d12962ce4b5ac663cd428ccb23c571dcc762cb4ac894a55352e67a4a458cf58a2f5294d5474e66268929a483acd49ca629aaf6aafd131282d152431cb75d57a2cabd3292a46ae48fac5faa28b120298af66a0ee5fa2cd13ed8a17258bf47db1498b473566c84405317ea8a9ac9c63893b2535629fa1639a9557eaa21386e554c53f4cf5719266a1c2d4c52bd062db1e3f2528e94895a874114750d7b6b3ec95575219a89acc53a52898a5299668a34d52132d8a65d511a33ed8b2bb779ab12a886093b5713aa95472ec39dc4717e6094662aa26750ca1c9c52a1e4b0f)
(br 126
(k 8 14 0x57916bd2a4b117ad13345e89aaf493c0a96a1a929dc9c5d5694c54dc085ed3eca96c8c54962909a22033f14980906c7484d19384deb29ca63576064719063a6f2158a531f0bd50d3b808bd31cd1aa9ae2aab2ae2bd29468ae3358f8bd27a92dc45c952909a22cf4f50d7b0191c544a462972bd25692404d730caf1314057a5c99a77908bd242a49dda21dc3bb5c4a97b8d5c56351e6a1475ed24a4b4417a49d55419b937bb901a39af2126ebbabeb1a8f3545880a3e4aaf42e489a49a247e429ad1c9addca4a464f66a68d5c5a97ed74f862da39ea62add5c27e524c57a52d24bba4f654ee7f1b)
(br 125
(k 7 18 0x55cc92dcd727e3627b5751e57355145eb3462895b14b72d63729116a793f2d0c52d55252557958b52e53f2548c26e66cd52d8dc8494a4296c7c1533546d292dd7a66a5a55ccd92a462a4b74b51b335454964301058b7d25304b76288f8992a6aeb39ae5bcd4b2a76ab96f255a91f4b49aa559b19)
(br 143
(k 0 0 0x0)
(br 138
(k 8 13 0x91ad42d4c3a98b3a64b791af45c96a09591a657ac71324799693b442dc45c9d7aa6c842bcc32e4c95288d4f56a0af4ecfe469529932d7b2b2571b1a22629f2026889f988a9aaa644d4876aece22c9d9ba4ea35e8b527c9196a994955e13ed15ad5d5045c9315557a27d2368a65252baa9a4630e56dfab85790ad15348094398af6ca52c606c691a8650f56b2d9c50ecf8713d9aa564aece1dd87aed5c64a6a32565a5a8609f5d09db759ed737286a5c9d970f)
(br 140
(k 6 12 0xa55f52d24acd037cef5716caf5249bb2ca59a81f59f62d6a2e53b354a451982a592851a7c5192b354859b0f)
(br 141
(k 6 12 0xae9a27715cd721cb5cde63354a434494aa33f5258a66865d5e6b3d0a4af45a9bea0cae7a4865b01)
(br 135 (br 102 (k 4 6 0x4d5210ce4e9824d532bd26a9f) (br 146 (k 7 16 0x5244a67a4a49918ac92e8da32d57524afae828e93a2d6acb214af3e8ab28d1aa916a428da4c91ad119246c849aa7c5496aa490209b3d2347d649322baa8b16529524e324692358a4ca74688c5cd55149eae4d4d127eca66c5493f4d57692a5) (br 98 (k 6 12 0x69206cac4a82bd234a4a7e68b2417b534fc9fd8c499932b49e7b292569baba98a929fd34625a9525522a5924689d21cbf26caf256a35e9a3350a3af432f0eb1d74aad068a32d0a619a2515bf21) (br 82 (k 3 4 0x132bd2354d) (br 78 (k 4 10 0x4f82e9463c9495f9364dda237c795ccd57b31) (br 148 (k 0 0 0x0) (k 7 20 0x28f4357d2709f24e7aa68da146264794193649d973114b98cdc98d2458d231e6633d50c548db5516ad11326fae57a08965aa45489f649721729bd4532264a380af4fa1beb510ec30995eb4426ec6b3b015edad0a2a49f34441a7a68972bd46cd414640af66aa2a5414654d56025950198a8721))))))) (k 4 8 0x9930cd191cd4cd4ad25)))))))))
(br 154
(br 145 (k 8 20 0x35cdf4dd5f27d3927a37c2e54babb2e93ace9eaf4b5336622a64fa54a594e874f44fb364a32cbd5953d336430f27e8fc64256b8d653d4849f6fa3612b4347d3d2429ea4edf2661f15032cb5ac99a58d5c4a99a58e5c6f997270a4d06aebaad65ad96a696ba1d9e1e47d4f0d64ab069eb7d259596e11a4a91f2bd6266a7ac15343ed41ab9a2b5a669da1e93c6d256bc34344c7609965b890b2c58b04b75e94a9694d312cc8a5525629eb04cb8684aae4bd2d45ab2e2a21d3d4364b0121a9ea4a5c84ad3d3727a17a951fe9e9893b5966e93c844fd52132b121f121e4b153487acc36029ca36fd10f4dd829c9963148d94a62c36b25a8c516ad72dc8aa1c79a58c531d2d2749f15e6593f32d6e8dc356309) (br 126 (k 5 10 0x524a3a931b225310a93053f8da8f254e5210fb5ea0654c0515) (k 8 20 0x2a67d5948d2a6a58c3596eac13442373d4ad49554a6a724c9befb15ed717f318785f83eab37757e7a58c3e3e155ae9592fedaa69379eaa70f8c93d17e8fa7b250c1ab91627d719f9438fc66064dd4d11b4b5646096e65a36198b72794664cf49e8b23e912bf2c6122870337d2b4dc2fd3d92955659be9cc3d27081d2cbf9296e65a730980ad52d2d64e6ba4f64a08d51c949e962c111a58986cb15268b7e1e43e42234c32c4a58d88d9966fc3e320b1a394b1b21e8cb7cb77d8549a33d1f4b520663a3463a06b1125566ba46a952d84b149898a55417f31b5b2d4d0c334662aa8fa4c67a2958a58b7d398789ec3e4243df6098b06ae4c55da6a727dc3e0251cb70bf5653dab9773b93f4f54e4f68f0f8daf45acaca42df87a1315146a6a7221499305394aa425e84ae1e18b5763e3f255354348606cd)))
(br 157
(k 8 20 0x1154854747d3924a27d3f2f5218d837d6a58aa69f31e32fd13f554d14b63692a6e7da5690c049e9252dd454b67eafa8693a4303081d2cbf929255a849656a99a28da06c59ea2a96c244fa7e13f3f31cd14e63227e68c6d494ac4aa5a66c86022f468a9290a57018a8cd13e7e8c75ba4b151259f9398fc65f6494bfa3692d3d3f196a49125ec712554932d253a861af4a5196b1179595247a2c496186bd0cbac8fa66ac4b21fa4cdfccb4950646c4b95e58b2d254fd1c5b96a928c334495575952d525a38aba8e92a7c2f56f3fa793f93c04a091f5059692cac4f95e2d56e55906498832bc9360a4ad7869592d44547968a934b1014ae1a96ac61323)
(br 160
(k 8 20 0x3342566897ac5554b59e94b4f64a66c3cfb13fba97a9ebf50327a19b0392a5a8d9f71f18b090c54957f151153f58a455a3211219e99a5253f4f4cd9282a54a5a98aa2ac4cd4f43aa8a5ab2c5467a90b7c55daeb74961a0c5ac99a9e8c590c36361216593292c3e2a0c1494995659a256c1b3a7b0d4851f243157d9475c4314a549545a3890a5aa2d1e9e564cd4867e266e30d455397e8bd2a4c922b4b16a9291e7ecf48da1a5a94ab11e4cd808c5182659325351b58ab30d4561323)
(br 163
(br 148 (k 7 13 0x62d258118a68cb5250b59e9621874927cc12c552316423157afd19aaaa8a17b3d554b52942169290bf47e94aae9a32d49637010a957d3911a61962a9b15279e94a6696d5454927ec53364b0f1fa66a563373d2872d334b68c52c67abca9298932fd8f89ccf4cd87c0c52cbf9295331c8fcad039ea9a40e5a46c4ae7a5fc956b09) (br 132 (k 4 6 0x46d2b58c349c992a6cb525) (k 8 20 0x27a96a4afd19a4a96a565675285b997494f521196abd145759629d6e4c89525aa75b5fb5958896a3e8d27cb130c516b2b4932a49753f4ea49ccb314fd418fd4fd9498af2b495204b176eadf5854328ab6bf51b2deb3ad16150d1b2dcfdacaf2485321d52b54e843f48da9a36618c13f499b28fd5b53f950b7644cb34af2a489f4ad524c8cb2dcfd2652a4ad837d28a90af2b48b130cc52dc9fa4933715e949152ac975564a5a4ac49fd9ca4c84a4ae73da6c342f67a7ea5a928a92929eac498d6459e92aca949949458a7b4d86a962c4bd2545e9932d0955e9630d33643011214c67a53498d5d4314355d7a6b597a694adf27b1b8695d6693d3350d5364b0f)))
(br 166
(k 8 17 0x1214dc9fa421f6c52d67a529193159a4ad3f2da8ccf49f3364b0f0bd4861f150c766a5a33555295214b57b010bd486369ba4efd09f4052b9fa4e3361e27b3f29666a7b0f92a43032969ea2a96c2480a1e9597a21a80a1f732bccb675652029ca1ebd4a480b267a4dc86a12a5b7d2727a52a8a6491b62a2a92c3d0e15e2661e4fa570d21afb4e449e1b1921a52c044f93d4a537466029cbf52d13386c25624650d057ac4757ea5aba8a7d94755ea2b0135c8ca1adf49c658c56fa370f9087e8c590c6d254ad190995e93e92c3d9b23)
(br 148
(br 126
(k 7 14 0x12729293acabd3346b93e608b556429602b15fcc50a75a94a549629f152d79f89f405313157a2f4c547e431b0d6a493f54dae5260211b48d1f5acfd532c53e24e7dc058f1909f5e98e90c54202a72dc66a8a62b5c62dc67e4fc6ba189ea9298a7d7127e8318a5494352d6a4cb5c6297b398f84f56a53c05399384f5aeb8cfc5aaee31cd7669831f92a4303)
(br 138 (k 5 7 0xd737d1b4949ba46526ae565216f92b3464b0f24a659be6898f09) (br 102 (k 5 5 0x46cc748460a364ae4b0f121a1862c3c62c7e4b03) (br 150 (k 4 5 0x11927293c0c80a728fa06bd) (br 94 (k 6 12 0x6fad69cc3cfb2dc29cb721d5749e3695a6e246afa4eabb7c4d9be62a4f3916dbbc6e1e27e5ba9e43c6d0f7d9212de073d) (br 158 (br 98 (br 129 (k 4 5 0x6bc7d3f23287d7c87a4353) (k 6 20 0x2dc1635a5455b549929f661dde560a3bbcaeba91aa62a67e28cdf46da290c3cc713f54e1f191ae162a954e564ad1b689252dd8f09)) (k 4 8 0x43cfb47ca9a570940d432dc9ba1f19)) (k 7 12 0x9520616a8ca6f0f4aa3481834afa80ad52a649f4870c9ae84dd238caa25bd756a50efb4b23e8188fa06b5ae854a868cad4fa64afc8da1258a42484206a32fc7b2ec96ba575193ed0321e8fa368498e29651ddd5381c945fa3651a1258db4fa47d4f4c5193ecb740ccb50c43d2a4390351c951ac5)))))))
(k 8 15 0x12180a8a98a72fd43d0916a66c345ca671522a7e96e4b5013f50d4a915434f24352b2b2d127d0e2d4c32b30f27cc74ad9aa50c7566124652b9e8d727c6b93e90a1443d4e43a4ecb242a2a649e9454f5ae80a56c111b55caf6bade1a16ebca92848b7acc365a21a909331b1492651986b059a4651f4b4465659fa7a96a42c6a369f0cb90a1a32d599e92196c048cce5fab10fd8a95327e569c89bcf4272fdb28ea2eafd4a895ae99b214b454cc35968695a7a4853d9bc56023f5712e2df46ca4a5a53e7a264a94f5515252d9fc0431d576f9832b86859687495452b4c460aca9c9be8dcf4c5132cd57455e1a9ca63452aeb5871a19331587af466a4a484cd40466c961e32d1b4946fa7a4ca4b0f8a91b1376faae8da4b1547df62d5252c612c9))))))))))
(br 100
(br 145
(br 128 (k 8 20 0x1264c97256cbcd62e92f4fc2a72f4fd5d8e8bb4c97c454b94c9fd2a22ab526626bd09aaf4ad4b51597a7f212a4a198297a4a4c976265861f695224731dc7f2a456a656e0b23ea632f4fd26c704d89eb3af4ad254a9978a92f4fe0fa2ca632f17d8e872425249e8ef2d55c9690b4f286abc9d8e8f18e970ad2f49908aad57a455254cade5e55a7c484d131cc18e9252e51b242b78a89fa7ca931cd155d491a33b236d95a91b484c166b5c2accea3a4e454bd3b87749cfe4392546ccd4b8b545521335af0f) (br 125 (k 7 18 0x2b4c1292ab99b252ce4f499a68d7a1827d7ab6abb752b48912ab916ec5344baa86a6cf4a7ade9bc85be92c548f91268c74314bca7b15475255b89299b4955c9f13ed96b9871b18e31ece8f8c5ac96309) (br 135 (k 8 19 0x2ecc319661c9c4d52b63cf6345864d8c62a64c9a325484ad559769722a2ae4a5dc5c2b46895a8f559366599c22e97aad1e25d326091516b25474c5304bb25d96771764b8ce93a2e7f2f41a2ad0c13ba2e8f5584bd8a8e99a8fa3cd95d97a872925c8d26c84cad45cb349d2f48f97aad558773351f1b25ea65761731530ca92c44cabead1313ba8ebd65a7c274992c4a5438294ee8fa1c57bb892a3e87a3a2e3f854a1c7f45d561c47f2a53549d174591722eab4791f499174852e0ee5e9a25dd5c19c4715d165dd1c970ee7b4ad964852545c21c9325d8a5a95aa9619492af2b45c98cd498a7abd12ea3c74166a24793d46a6b154fb7c4d52a389a23b8d12a52145d361a28ba6d0e1dcfe2ac559dd730ab549a295d5d1e2a52145d2b498318ea55b7c8723cad0b56f93256aa43b8d242b452146d2ed7) (k 7 12 0x9f35c9296a8e95ac724b3545c6294a9a96a47e2aa691f8ed9c4b5a2b09454d52d2dd8b590ea27ea9ab456b1d2b928c753d1f4ad6a37d172dd8a4ad2d5062b1324a4fd35474c56f92b24a5c95a6fa7dae4d5312a56f4b0515c1616db2d569352a58ab1))))
(br 139
(br 132 (k 8 18 0x4e561095a8dbf571376fced032dc5e4b142afa2e8eaa28b12b4aba26b70ee68b7d8a2f6a7b151a11ab11d4234b183a726fb152a2f656a9ec54e8c3504b12344fb4c53d2e4795a30dbec552cb458a6289d34adaaa95a624c47dc88bba8258c1e9e9ccd459c4add5592c66ab5083141556769bab6a9a8c9aa52958385d9725bd9c9aa55be277678d8c5344a0ab496a9e94a6a95ba8b3d556d2e69a29ec55551facc5429a9c9be9fcb55a9d8df4e63e4ed1f688df46e571d) (br 125 (k 8 16 0xb797ab3311214a5074f8b3255295b98ebd2944e5575b8b79ab146386b98f312e69a1ae63cc66acd15a23d6f43f3611acaa82ad248c5274ad124b698a4a51a27d3a6257156a56ea4d527276d728ab724e34d27255b22dd2781aae8fab493a9424c9b525ae5bb165e25eb747c4290f27d2f8189f34db25063ead908b9c9c9b4d48f9869793b4bd1f0713534e768185b5415593a52cd47f6cb5ca4aa281a3ec766c9493a72a3aa61a298cbcc14e49aabaa2c96764c4d1c08989a34d4e45199b252be4c56f2f818952b45692b1b15ab743cc75e8ad4c5252569dcbcc18fc74478a4cd541282accc49ac852918f3783851b14b9146ad56456c869a2569aa7cd713e87255678d94915a27f3624a8d4d08f27e766c89d576928fc864b15) (br 135 (k 8 15 0x1bf314e449d6d57662cd4845258311aa35b460b3451b0623d8397b14315be60af66290cd417b75484959b8bad24d9958ad56521a6856662dfab8a08bd216b7313641e49d519b26bcde5f152b6a8a2a9aada9bc74599864bca36346325cad5754d48493b36921dc9d13e24c7753c9f51dd456a9b910ad5352ba892b9aa4f2f04f91aa9a6eda27c779a95393b36ae18a9a8ab93cbc23cdf6295b210e293b35b214d6b10ea30cd4856651a7c19d4690a5e0725) (br 149 (k 0 0 0x0) (br 131 (br 138 (k 8 19 0x1069f1a48d5055325298a6ab9a3e26b5b8d8975ce764ed31a989dcb51b54d314d6ce4a5354c51f10655ced37dd931262a6d4d1f4df5a4ed5f53c9dd9f3e4d498d9f22a326aafaa64b4851d48d18a9d14153d5b62af498ab547752529a92d4a535ba9495757d4d4a4a7646a9f2d546ce9512d4c455e62a35696d5fc61e4461aa74f174bf9acb6afe876289f15a795c85c93256aaa9f5dc8d54d2b5917268a62505a72d54f31f1e5e5255558b26f635649adad33969514d5414ce3e4c456a625cadcc3a6ec52aa98a9b519d9254c5b32f17b344ad2e5315e9254c5b258e3e6256d34e9321) (br 146 (k 8 18 0xfab6d4ca51a49f0a581a768d4b49d2b4a993e46ca54698927e5a4e8932ac5490a9f568df2767f47c9fdd8ad4b75aa69772dc56a7f3ea311a9693a56862cb49d156ad519e44e95a2354d27452ab5468708da8d1a28d6a28d5aa6e4455d26c790a4fdb2a494f8186cab67229b3f29b4f96c4c62a6a53462c0d1f526a25267e34cb715144a9ec596cbc5055d4b5394dd4db69475366234d7223caea9aa0b64a0cb497c0c97a831f62c8498b06b688fd45316554d4a51a30655e9b513889ba3553156cd8de9f4bd362e69ba34ab26eabddc2091e9f30d2f9a9534bda6cd) (k 8 16 0x69aa25aaab314a42c4c36291f68a922357a6691b4fc5c93e61b3443b3661a82c520666ad52f9883eac26297298af4b5c7d0333643351792cd723e929aa89f5048d34da25566213eac96261a5e852da3697a4bc89364b134d5130e9234d5168a94528b12372a5cb0a68a54c4a5e5898755568c32c42ad6f3f23d2f47c4d83751840ac54130d2e254694bcfe344b31629544d1e6bd3c519be478a0d85514a5794c4e2aa90a56a2444e821a76340d3b978b928d6261ce459d2144c5195b89147ad4695623cd734ca35887761ded8a2c4c325e4fada95186711f44f96269986ad2349aae4aacc59b2d))) (k 8 15 0x2d45152ec51415365a6291f8eab5571215994608d4295acd44d2129eab91a9a952a34f833aae9da7d0e0aba78b54fa3ea313f131468f8ab56c852e2d466ab413654a7d5b1309b49d5b2163c942aa41956ada88c1a8e6a476be1525296a99041a7ea2afa4ead63cbc4d9464958ec11314bd576293a4b69a15b2d4a496cc57a5a862cc4b55266a16a9acc5552563a1fc8715362c85131135696a9f15a2b4954a56a1bd372ad5762cbc55a6ea6cfe4ab7))))))
(br 151
(br 142 (k 8 18 0x939366996ebd2429a85fa4256add7a19661b44a5a863465ac714359ef2999f65f9a263af64e344bd486364d443a6e9db7cc795c0490a6a4dcc795a371505aad699add7a35da263a571347caf951c3a8e08d5aa6452962c12be1ed3626c8d43a86ad639439382b4bb294fe8731c1967f43d7d3524b271625195cab27d7e04faf4ad17a94ad4994a9975513326aa2ad686b38bd2544aad6ab010b5aaace554b556c4cae9f73126a658592053a265292752a21c992ad5b255bc0c4f9354fc5f93656a7f315ea421ecab226afa7a98a6a9f13e61b2c8f35da2262a3abe9f346070f) (k 7 16 0xa4c3d0320e898535525e9a2c549e1e8086ba3e8996e83b152750d6b3d28a47d2750cd39eb3414a98a9b51206c534ccd83a567d862c0e2680868a06c50d1526a2a53361f250c740e3e668cd90a268d8b780cb468a42315252baa9a62d14860f15))
(br 154 (br 142 (k 7 13 0x5946fa6ebd196a1a366191f46ccb4dcc36891b32d379889f30c4f63e6caae4b0f0d1255be5ae7a5ba3665c54929ae37d25344d78d93b4ddf632cd187c24a18b74fd0f47e4a47e6303276276df4966e5e89d895a3a6edf31e569fa060952d6c2df32c4a96a9dc964f01) (br 102 (k 6 12 0xc313f4727f3b52427cfa28f255252a5ec3c61cacbaa9a9cc9c92abe9c8ab50e0f1f484afa1e61c6c98a4b03) (k 8 20 0x15327c84a06bf14661a354b1465fd345b9ae2355d0e292cf4ab9974d27a909b60e17f471525d94a58996c320eab8786fa4cc3126ab2dc7710a49d9457d4f83a7e6f96f3b32e122128fa6707494d72fccb24a5fa42b781b1483a3e8da9241e132d09f43d49b6925beaba47d2746c4a8e2a69822dd0ac0aca9d9970910735e1295a1e93a3e4f4c67a4f6b2a586f8954f96e8d10946c6b9be4bc194a6d26284cf54623480a929e91a85202a4b053953562b51535d53d16ea3c860e243077da56819033ee3e41d3930462b7cbf8784fc1d4749cdf2dcbf43e36bd17a96821e8dbaa9b6d5258a448bd688c52d66315))) (br 157 (k 8 14 0x668a31f49fa06cd92a7b0748468a7a96a431b0a352cbf1f64a5a8959a2c59e89fc1cbf37d3d96c242ba3457a46a5aa308d51e7d9112a62d660e18a989748d4b613150bd2dcc74ddbe93a3e0d190c9e9a3452105596a65b7da25ec9c5ea4293bec2552130dbe0fedf4fcae0219661cacfb4fcafa3e9fa7c9c93747e86a8b1c59d37a1aa29fafcd32dd1b8495f27c5b90e4b98e5552b405255fabf2726295cfe071d) (br 160 (k 7 14 0x2954b2fc5a9f420665d4cb78991fa5a3446c553d4b455460ad67aa2a2abd13d4960ea29212fd4b8aa2651c65b0cab87a12c511b50e02cd0cb6897a63aba4fcd130e3631e562633f24a65986a9b449eaf5218786f97e878e64faf51f7d89f13f471255f93eab27e98a4ab78189bc056d1035855a5296b554f6131d) (br 163 (k 8 18 0x37c364d35294b44cbfa693f31d2b50cfa44c8547ccb4688fb45494ad8b252daa2a125ba860d192a36659bf0f44cd72dc9fa430713f4aeae8fc258b3d046b155510f83a268ddd4c14e67abd10746d5349c6baa70362cb492aa2a1a4e69b345baca2fc6fa7e90c9c22cd12949527cc3365be63cacfb80a3e0d1aea7f1f4cc8f93e49a4b2b46e1232e2614663a1d6f4fcab23e9c98e9f04a96251acf4344ebe4fa7e93ade06494c137c9c91a94a4a98d4498a7a6fd7c37d25559215f9874324281c9e1f1d) (br 142 (k 7 16 0x849f6df0fb8197a59c3c20263b7cbf35ebe2be4dad6df2fcc7899f62f5394fe368193f2369fd7e1e40d1343d398fa7c2069fd7e1e54e4e495ae17a90c3dbe50e3e12f0f23eafafcdf35c80cfed6ab1965ea4231cbd4864e2425ecdcd749df64fd5f89a122655f1314e97abf1333ee8627f4380a4b2781adc31c95cde02484d1879f6c3) (k 8 17 0x15f4fc599622cd2e494c56bc3c5298e5aa5a8a97adf099a929edb60e959039f8839466fdb61e43cfe14b25455521b2b5454bd4b4cda89a612d8398ebd20e9cb348dc56be9f22645a0699843a070755c40e0e972fcdf166d7b282f551839ae6fa6c7f2a4d34f8cd5884cc3d4324b3f49c13f3f9293f34d439ea2b07304dfa993d226519076295d1f54b2524a49e02cd24b15bb85296a669438ac1c6297a66ce499304dfafaac89a7a40c89b164a2070937e5a2266fcf4c520eafbed035157a20e5dd1338af483b1462c85098aadc41c9e97e83c951b3ec4acd19ec2432e1e99a4e7d96f4562a5a18b4d4b48d8a8b15a890a4b072fd2b43d9ac3)))))))))
(br 139
(br 97
(br 132 (k 6 13 0x13930a2ca6aa4b14ad2a4d10c156a2a2344c95a4eadd196e92962a1cb92d41263ab7d3f23cb79695212d45922c55696a23683a728f18e47cfc95c3e1a46d3937e3ab1) (br 134 (k 8 16 0xa298a9aa0c6297b6d1be60a0e8d96edd0a3a6adf41d7b491558d88d4796ea71492577f2574d6f96e9c8bd8da0f591355051a4c8ad8e887d1c9348d7a2a6df584b715a62c6d074e6b3ad12e5351d18b356f91b4f92b5fe1e4e4b715a62c6d07ace7c408ea4698a9a8a390249a6adf29d075e86faf4dd34468ab4c5ace4454dbe51d3b8d96e83860656b9aa6df2dd1b2a707ace0c2a335469022a4d1374ad4c8ad8e89592da9b7ca741d7a2c6a9b7cb718b3917b1b41eb37512e2b4a75b91d4ac752b44b94f4f2f88396e2dd2e812724f1645998c2b5824ce0e9cb1c18b1b4ba0e8b47854a9c83a72c705b498f651c3fafb0e47a46b79f8a92369ca3c8725e1eb11356c9425ea7626a6289e8f17d0f24ea727e36569396089dc756d147c98f6dda3735504c59289c8ab16cc627cbd238e335131aca6b193160ecd) (br 125 (k 8 14 0x4751917a62862c1cad4748eb048ec6c13260ca5ba5698b393c843ce54d16e4790f0735d6422b3516e93ca5ba8e8b749ca9568408eeb721d8a18b0746d7b2123243ca725ac7928b31dc872f4a78d83fb1ca73155a6088d28e5dcd4a52f60ecd027932970beb7a78ad0c16e95a8ca044755ac747854a9cc79f85498b1b2b4c187ac495842c74dd2f45e9ba992b53e1195453f64d3e3badf5b54c87839392ec911422958a7716a569729f2a56f2f) (br 138 (k 6 11 0x4ac6e94f6294f57cd69ac1c264df23e5692a6ea98af98ea95444c55baf8b69badcc54d60f2f24617ac54d60f21) (br 135 (k 7 16 0xb14bdba62cac08da9d7a6fcd4ad31545438c146d39668b78a8a7eaeb399147cac6ee4d830cd4f90e9b91f6397cc49b88da5f375cd2353e6b210df4e4a4b057354dba3059a4bd5362c6497a8e4d66e58ca1aaae693aa64bcdf8cc742ccab2950a3da362054948c93478a4d55312cd4e4d47f2aea9933192b53e55d370934790e62d3f6354e5e504d95264325) (k 8 16 0xd955d3b08da68c5526529095913ea557632aab344dd0e66af468842a94b18c8e24a4a527248ac58a0896151a5cac55a2536d1037b08757dbec55ecb4245025e857c5b4de5e43ca4b15b85badb292c4bd9093718aa2c851a2b2b28f2a526466ca4b18cb7466887485be27b5e2fb1e20c3baeebb4e49f479739fade978dd2d45d97b8b3376731490d54aaacf47ad837eaa7520d3916a9f8d9594e4b913e9fc65319dcd45491a9a9324652913f35669376bd532b69daae5f25))))))
(br 88
(br 91 (br 134 (k 8 19 0x1355049da3693e3c9690a6cde44d89b5389b29f3eacd34a395a2b5a634f3e6e834a5c7b639826c8d98989aab289d24609ae930a3aca272d366be1ae93595493644895a6cd3ede5f11b41e5a4b7022735f139afe7e92509b246e7646d41475274ed33c793953507bf89ca6aa0a67491394a912519673b284d9b79bc2d9a6918d76a4591d4912b51d468a761d23bf8d32cca726ea626c6a16d4d1a6931cc498cea726c9e0be7b26c1e0be7b2cca71cc3e0e669a4ca726c7e224a72cc9b37cfc25485568854893f4e63a4e4690c639a14934b5ae5d8bb609ba24435234ad35d8a6ca3c34d39d59abc0ae61187eab8959d89d214a3968ad254a32d5261cd42224a16e9b25d98e9f) (k 8 19 0x1655250a5c6c22e5894a5415646094648a96723ee8e28daf2d0a7a7e3791e91968cf6d1ae48a06a7903899f75d0aca933955cb341caca5efb968ba44c5d506bb5528a3a9ae25e35d1f2d819f74d08d2e4a708f27d8e27da662bec5cc4d03968234b98393389a832d17289d3612ad15d234ea6b8cf35062c65073ed099aad431cd98c95a2b4d32ecc7305f684c744aa5e1e53e3693a54875609725d98a2e4a92ecc13160e27e26dd)) (k 7 12 0xa326cab5bc6f095629825d9b26ec7c5da429ca6b2f15a4c88d11d356c907214a354886a6a9b49ca96090d2848d66a9c4d935264ad6e9b22b4a315a61c958dc35136981ee0edd54a7c34c8d2a449b160e26a5498b079788d21c9f34cc55684ac35492b582c70959aaa220ea331d8a28cbb3749f899528ea4edf))
(br 91
(br 129
(k 7 15 0x23a44cd7928b1a4f2557d3597946b505093e32937552b4b93ed3196a6abd095495ae5a97ac10a3294ad928ad44d254be3a4757ad90ba95b6596896aaf658c847a7ea98aed54b1cde5f2d5b4a2a5e8d94931484276afce4fec79074c5139f8bb2b49bce65f2d5e931465210a5252bd236269087f4bd472da6851a5ea51465754d97ca64a17a3494746a54566bea34843ed5f4dd7699ac69ccbe6ac5)
(br 132
(k 7 17 0x23ad32ec1dd4a9aa52c535c1593d8d246b144fb4cad2e4c152846b14a9304b99a8c159d198e93794a542325d9a7596e95a295296287f37f062829a94a8eb04ad0772854ac5b3a1c08d2152b352949bca4b31be776297229eafb151d609a6a303a9024694aa114aa095a5ccb49caae1dd3ed314d5b542a0aecaa9299c976c16e8d32ecad35cc18684b58e4a9651b542a50d249893214331a48d4aca58b13)
(br 125
(k 8 20 0x2a44bd0755d0d4aa625083f94a5e9535912a6b59cb3a1d210a14fa3a9ccbdba294bd568bd374ad51d3924572d30de4faec8f17a868474bb3b90254cbc8ea1b6723a956eb04485024a8518d65ed645e8c7751476726a9ca2a94a54aa95ab0a369cc869e24251d04a52f6de5d55959ebe2d45e8bd55ea65756f55d21adaec40ce44e48996a445eab65ec521a25e50a04284939494a951294d65e3f9dd8a5495a4f850a7d5f17c8f07716c852863a62a6b2f5a842a948d26572d7142529525697260a3a5e9374d44a4814d51d96a76a4ce447d5d254a89554c2ab2d4c50dacce4c155f062b27f23d0e152dd2b450b1419d3643af642c7)
(br 134
(br 137 (k 6 13 0x1b260a64a68bb316caa525a4c89cb14c135d2634cef4113f56922aa976a78d32753e2b5556f9825fd55a6856e255350469a7e72bd0d999aa69f89fb6547505459286cccd3f51e731d) (br 81 (k 6 11 0x53956bd0bd505352968e62553504a59c87f37d76c512d4e9521dd3b2156a62b5c2551d2857ad315f53dae6287f476cec1) (br 74 (k 6 12 0x2d4d22d4a9304f62ed1a4fcd434869c4ad24c9679c9492655513f399aaf429cd36094a5696a16da88eb395ec742ad395d90a5a883af5392a4ad2d51d639392b4a9699ae1a4bd4e49ccd58b59) (br 172 (br 90 (k 0 0 0x0) (br 53 (k 3 5 0xd92468daa6c5246dd) (br 46 (k 4 6 0x15ad91355d9ae9cb14549b26998add) (k 7 20 0x4757a4e9664794256b64df35cc709a234e22fb145da6aaaa0e8eb7539046b3f3b54d8f3fabe1af532af6b46dbe31c91b5d1e871a66f93653859af5b22ed1d34d39535ba48d5f2ad8a1717a51d554e51d6e88d54c9cd058a251a65d9be6b98e2ed1d4e5ba0f2a48d29cd05352f58a3316d629396e9b2410a94fdba6995a15a3baf5b26b9651815ed4d4117aa6a6a5918c7731d8a4f)))) (k 5 7 0x5eb64c129238b14dd2da5069223b5346dbadf18a8f)))))
(br 94 (k 7 18 0x4e45dca4a3827cbd3f27f871fd224e8794e52926d7656931284ad699822e446a84ad24c9b63859a44752ecad6c8c74fcb42e6722ca3ddfd2f27c5d93e6ce54b9ac8c7364bb21e9aa084fc4c4fa54872721dc8d21c9b5d93f2f948a110a54a835531642dd03faec37a7dba53c3faecad62896cbd21638469264cab5a7152724fe8e37531252c55d93f35) (k 8 18 0x454c705ca52a6c954ad91b263ab444c9db5e4a8a851c95b2b513a96b04a6a2a224591a4b93644098e599734d28a4b545a6d651a25e47a7e379362e559639661bcc740860d948d4acb497a9a6cc944895b1552885364a1454555474e4d7378a52046f2d9485d972a39ae9ccb493139a7a7f3b9ab1431cd9304b5264a54d44bd134858e63132c09729a9b425d4a4e98a60a548d51c813a8b28a1524d997a832909d96a77350f64dc5b2ae5ea0a949da357612aa5264d956850839a2aa12e4de5a932c712e53aed3edd))))))
(br 111 (br 135 (k 7 13 0x27cbbb3946aca373549d232b25ad8b46d5b97a4223aadcbca3ac691a1d215592f4847748d765982cf6b56e5ea0b154731043aeece2ee5e4a9164d527234c1aa6c5518a359c9559cac97ace9092a26a8e9e49d5196b12d5345939498a32556737) (k 8 17 0x4a496a7294a635f1663e9ba988a3a3a7228c95aacd42aa7510ead2454624251cdc5b57c875d9212b58ec526a2aa62c85356eaa49aa56a089f26abb248a12d4ad2be4748d37acc48e6a3f89346a7c9193ebb26a9391aab4a89f24cab13e4997653556a98a2aa72bc0850b1cd924cbb24d6460449ac9164998f83438831065d8d6cdae6afa7c9522c930388a6d11ba7d15246a4e832b50e2349f4aaaece475416257b6acad9ccc8a8a39db49a8df5f49c4c527a9a6a8f883959fc56535a2a2a5164e3665aa0a3441a4ea926aa0a7230e4920d81536b22373e4b5354c72253441abe1a4df9bba852abecdae62350687b3b15470d4bc6ea729885db165a254992a4a511a3f8a12758a4fd3354aec91a2c9314555e568e94996a3e93a72a30d1a89ba4cd1a54a7e1b13)) (br 99 (k 7 18 0x2270d484564cd8680fd3e49d330d89ce48e95b2f262898a0a3b1386b046099afb08d96a6a1261a988dd2b2b6972b0a9234c8d9498b2d2b3152769ca670d272aacd43165a94a2a63e6b834a8a9454d3096498dec5262629729ccd6420352e48d96a728aa635f13645926294dec52c62b4b92649b3d906379532453949b4c629729ccd65e27c752ed214e45d95ac54c4538de4993f2d8989b1c5352359b07) (br 83 (k 8 17 0x10d33641a1ea344d0326a8e83f936a30692555b9aa4e4db361a8a90f4fdf71b07f2ed39af8264716694690d1d391464cd566a2e5370720e42ab42149d2661a2644d4c4fa4d47f1c5494a87f262715091d1324d4f24d49b2d5470d24f1340c38c1da2c12a451a42528a8a4f0d40c28e1a81cd67212a2790e5189f66c344d53743a524aa420d335669378ec3e364b499c35152a60ed921a11a8ec6e1e4f83ca6e99a6b074e4ad0f299ac87f49c9b2352a1357d943074e49ac6e42dd) (k 8 18 0x45b64cd07e6ca62d351c342a53f1e438af2a88726c942a6b4c9cb461aad4bc132d32ae5e2a2344b99a9a72f2a546fb1a25690d10db38ef351fca95192d4d5151a555d464384fd514ad39acdfc429dd4f59ca32b52b0d6999b1b1461e4ad27498a524be5a8a96d86a8d8a51cad20ca3aad1a54851adf4720c4a933399a83c93ac505f44d8aa35b4a94d5261d4ad374834d8914e451ede1b8ce6f1365189328d063752d4d67248cbc4d9461d526258ab28d9f339227f6989a98a54aac9b3ec6291a4d9532f2de159abd8d6b5be3f5f16f9b9565ad13af9fd7654d3b57c5aebe559f71f28eafade469bd66085274bbafcb51527246b3428d395544a9f623abebb68cd45ca6a4ca6ca90294fe9a9eebe7d8fb3388d26c5a8da3f9165ccd4a955b749c9ba5d8afaed1a54b653f070954863608d1c5472f2b51b688a3669bb0f)))))))
(br 142
(br 91
(br 94 (br 129 (k 6 11 0x50d394fc8089956cbc13b5f1bd4b264b597b2c2653a5a94d1c531405b22b49f3646593e9928cb53ee5ebf3044f9965695e2ce9526533979412d46f3ee4ec7) (k 8 19 0x4cd2d4fc90cdc359824fe872705fa6acb4c8deb29214fd274ce464cc31ef2c4c9d69266939465fb65295acbc0cb5fccca72d5419fabb1b16b51d3d8d8afcfd4351c3c90e2652a3655a2b453b668f236f88db64c132c2659779146264d95fad44855ba69969c939a1ccc53561a5a3652da561d73a1b6646f4e4e533cd9434cd79c79435ce8e16a60946dd1b36da98d92b646df93c349b94d9f8564815ab123489348d333f165a8a5b539789f8d99ea6299b7d3959cc751e1b13121a1a261aca14cd132d65e243433664e8dc5418e609326597950c4d1baa91355561568a146e62132b4cdd334a52308749d32a0a52c732e02fd07726d5e378a9b765e574af59d0d609355750da397e3064e24e8dc353d1c5312b4acad24ca1a8db7529305be2bc9f49c3bb7d8efb)) (k 7 15 0x12d4dc96c9e028aa1215b3723d277db1c40535454fb93a36b31fb3f03a91aa2a6add2b6028a9fb2108cab24cd676c93d5bf46add3458a7ac116a6095a52ce4182455f4adc3d0c5fc964e15a9ec8d336f87f27e5fb1eafa8eadc9c5a95a60b7e36093478fe5fc9df70d))
(br 88
(k 8 16 0xcb6fc05091169a8dd20535879f622dfb2110193a7e404fd6f88ca4cd92861eb32aa2055d1663256893a8494cb4af809274dcaf7da12c708d5392e24e8cb2cad46d7e0c68cc3d5e304ad63c3428c996e88d154d34a93632c8546cad0a12b50efd07e9a7474d50e7b1f681cec4351b237013ee4e4066a7eb0cab5f87ed1c8fa1caf1370f4f8fd1fa819bc86a0281cfc28ccb4e64e227232ad3646c3c46936af2fd4e18249d4256c0c264143476d42909b5d4c9695646b34a56aa2544292b610f228eac955335556bf42541552a3690a991a47dca5fa32c9ea9699cbd439394744c9348c56cdd27698ac9f6999ac049c9472b5394c9830d63848cfb4dc9bd4e4e272dd4f66a1f4b32b49546c3d1300e6aa3a9e5694e424eaa9956bf5bebd)
(br 85
(k 8 16 0x3f48689294256c357e4b85ac35be8a9fb274bc484d193bec5a85a94b2513a5a94a90b7d2f6c8a7304d95095f0f15a344d37e97e1a298942fd434bf3b83f53f1fa38fd434bf9f9393f64e2fd27234ad8798250d2f25e89d1c8d364d32fca1c3c689069f8d187936c108fa6339689865fbf55e1016cac260a7227294d0d017ec9c295b25da9a5f98615a9cd0d830f5394750c4721c6ca869ca666196da9c9c349593ca424ac8c9c9359ea4e49efe24f3dbc89cc36daaa824d6565624694e456b668610f4759d278f86ccd47f18e630f06987ad294bec4f55547d3187c5447d396891f4e55a4e46998bf5bebd)
(br 97
(br 135 (k 8 15 0x4951b6697ea751c27a5a99b2513ead304dfa986fd4ebab314a6091e578bf4c87e438a3b64932bd3e33597351273592537cc12b50e49ca3a4eb5284a50af5a94add2b57e50c43a8f3549c6598cb327d1966c34166a690a408b350d0d276e8b327d9a9ac844394e4f92e4bd2546cc126e3888729d373fab4a557857a8e52a4e9b8f72f4949bc6db20a3cfc2704f6727d9a27a9cad28e35abd96d125e10aad274a12fe864d48da5e8713557e63552be9acf4fb0875797e2399743b38a1a1cae3ed43cb85451598aaa9e9fc65a349ccd45ac571bca54d58f1832354ef743539313ed554f4c398297d0c21d5e539968da38569475397e6fd0c6eaaa3ea7a68cd66e21a9ea6edf15a65a9e4ebd) (br 132 (k 4 8 0x1473ec2b50e9ea7ec71372965663a1a60a46df) (k 8 18 0x94cad251814ed5b9892baaa8692cbc2cea3cc65e92afcb0aaa625594e5a22fccb92c9caaa6292b7c2372357c90e1c4d656bf2a69091aa1a6b4728737978fd18c7ea6ab4a4295a5a31cbd334dd8e34477205534d4bd48454d7a2ce6a90afc5097a96b1e4e0d92bd2d95a36b35743f6569f0a53748d2d4c159a5e4fcd4c7485bf01057b1d354cd2b978c72fe4e6f863cbc3358f272fcdf7ec64979a29886f98f2724e2658f2f2373780c548da6614e9d83b9fe36bf9f8305c795a66dfa398751d3f9198e48c6f23c1dd966c9395eb3466cf52114357c9dd1e3657d7d1753b4d4a2d1d964e4d932e4a13240b2ca12f55abf0ca6c8e2599826e8bd568d92fd3d5a94adf182a1a72929bec793c341fd5f1513052d63a3c5093a529a25aa5e4e4f8bd4857e578af9b86897aaf17a6895a6ea7c13a6eb447eaf55e874dd4749e5efb)))
(br 79 (k 8 15 0x14795bf4a3abe2b94e8dc4d0312b4551340d963c83d9972b48d3f44dfa9cb1caf1fa13699214ad0fd3b93543a8ed1364d35793d4ad1544c8d4d4d32622fe9980bf58f2f272264ad639354be8e095b3a8e2f94789b443468e99b4c34a6694b2c255325ab1dfa18e2545f68bf5f61a2999a422d8e22d0e4ea642950e3b98ea3ce61b1f063a66a3a432b46c5dd4714e23b1ebf2316d4d6461b34712b5f95cfe1a8a95f89889a8eaa9551c5f651d234d46995b44aaa62c77eb7c46ece0eedf0519dda7a8a6b39a993156d134f65eaf8a9ce52337c89a629ecbd1b25e8fe1d0e44c9ac6cdf1be65d2cb394b98a7a89c8c6fa7353538cb46cdf4bc8fa62aad4497a363c9b29ccd68f0f) (br 145 (k 8 19 0x2649d09d43d5f4389d1b88e3390d20cfb3f68e9baec4ca729316744dfa868565317ea2a8081c50e991e6f29cb465e4bd01435a64bdb23f486abe8709524dfb372a2a19fb476f9792d49a936d13661eaf11b454fd3f93daf898a2686b04306861ba8b3d926ad32c1be871b878609968da7293c3cfda38a6c346f06f87d0d014ad133f67e21c4b24d5e3f4fb9b89390b4312d3124ea3a7e2be93a8e879ea9651c9e908691e52a1b28725c3487c4ca1a271513260becfd16d86a2a89a6e989f67ea4dbea7202869fa405153ec98942fd4bd2121b13335321154050e97a4266a64721330144c6fc342ca3eb0bf49204853343abe93cbccb4cc04979a71314d4cc343ec592851f44d314cbf6f24343361a7da2a99b490d1bf13454fb13180ac2ccbf486a024c5fb693482b5be60c342655a98b32fd3c8ad4c672c7) (br 151 (k 8 18 0x16b274d4196a12b4a54d50e93c0c34d429895a80bf469bec16b591a49926339688b2b449926ab3ad6023f4d31a269a1c9b9bdf60474e5a29aa1c11cfd50d4b68d1e06af28e0711dd3256b44c1439474dd262b5b21fc7dcd5275fc3c578871ec256869ea629b8f6a310ebf32c93879674de264c44ca72318873d931499395db45fadf1434ce4eb58a1a5698a02994cc49ad450cfea3a6a531269a9366714a851ec2352720cbb26d423d96acb28ead81a2a404d38982d56b51d323ca85312b44c85fa65295ac05fac7) (br 157 (k 5 12 0xa1c3468bf44e5433f5158f9f63f66e9fb1d2723e93a369fa028a9f681afc5f98e272d17ea36df) (br 163 (br 61 (k 5 10 0x93c3d371fa65b7c46b1cd308d878ad2957e47d274cc51a3e5fcad1b3ecfd6f83c9fa46ab58e87) (k 8 20 0x4fc93c3d371a687abc770af7e996c721e9b8a5c351f93a367d8fb7eb7c9ca6e65a6695a36819f68086f88eb7a3e5988b03d2b2cd530ad2970e395f98f0d2870f40d019388dc3c4358343e866ca369babccb2fc2fe1e93a6695a367db7ce2196bf2bc4c9425295ec71554aa62df7e88dc3cfd32c28e1a879fadf206809faaf1be57b1d1a1f6bf13da6870df57996698ee37d8e47ccb46d272370f196bf0bf24cbb31ca512195a36af869fa2ec9d24e1edf4398c46e4e579a68f91332d8e43d273ecfd31dbe15471234fd4dc47d467ea366c9a6af32c7e996bf15e5d8c152b1c07995a36af294a3869fa87b7d0e6f)) (k 5 10 0x13f59d6f89a4e81b1caf0fb9ba1a9f865c351593b7c29d2728dbf0f))))))))))
(br 135 (k 8 16 0x335353751518a5a89737ea6958df1d8a79f83354a58d2579565093649e1824c96a668d73550462ac4b30d18a4a5ba234992c4a5868879aa7e25c7f61c8795a2c5653d484b12961a8a89725252962df2158a314995696aa906fabf2b16b0d4851a388b54f5155250da88559726725c2659a52972a721e6a434a52b4b554a7c15edd08d4f54e55b35153166a4351531682495152a4c5948478de4b93ecd2bd2f52b444f95e14c4855a1b91c830ad314832f8835b75e4a6feaba8ebbb7c238be9f4388d21c7f13e43cd54337cce0870ce86af2a55707f1e59a4eb2c55d299a93f13c793f952c12a29ace450d0a9a94b1b5386721d8f54cb389e65a9e4ebd) (k 8 13 0x2028aa123f4a92dc4c96e6093e92c3458a4b09a3895a72fd28692a8f0d4267ec705bc84b549602494cd29a52962fd8c8a7d5d37242b78a9351fa9294a58a6b1905aabd572852d1fabd80c558e0eeaba6e5bc6c4fc65f72f23613e9e2424f3f90d9f9191f6429fb152869fc358e4349fb443060256a72c7478cd51d391fac74b9214fd352a44d4a580a7e5693f2668f0d5bc9c92a7a4fd2b4863251c5eacaa6a6a5049913375a38ad17fac88f474d64e8708749c6b5ea829acf45495a51d3f1dd275ea822f4ad4cc861a9b886d2c6e98a872c612df)))))))
  · exact (br 144
(br 96
(br 94 (k 8 17 0x25eb0a4b27544a08fa5a64a2a9321bc1be82b4c964e49d233f85895e8915f590a14493b399a850b0c95a9c9954c3c5654191a3e4bc92d0c5da6a29cbba38b697d4d2b87c64618a928ed64ca4b1b16b14eab06fa1b2ca1c6e1f17246549574956b47cacad695cbc539866b92295977234ee3235cbb8b9191ae479862df3f51632a1c8d178dbec564d797a569d865a4b471bcd5939555b5611125b56341282d528e5dd66464fcb8cc5590a79fa5e57aff471a15dd7bb7a5e9fcec4197648c8d358d8a34663e24e9ba67415652b4bd2347e2afd2929c95229257ac5a11229913b5da566bd6493a5e489ae9ce2492b5491a77358c91924b3549e1e28c8f35c3f91e92aacc38fbfc162a5d5ccb5851baa84d443d0a46afa38226aa8c943355c5419c94148d3b9589aa83393557f55d2546e1e2accf28d2313) (br 74 (k 7 13 0x3d926a9041df5958c9425f6824f515889112a6ca991265c95223e37907414c9d446461aa4b93acd428ca7a48fd5c9322a2fd45d1343e320ea47a2c7b24c9945ca329d52d526a6ea92448635c87ed04b94c93a81) (br 84 (k 8 15 0x5b449a9c1567561a2e10f1b0a34b53c3c40bfc1d636fd25a6e923aab72b490f3f4ff1ff199aa921d4969bb35c49190a7b89570f3eefab121e8b87da771b14e61c3d1758a2b65053c3c87c5cff3f563590bed24592e47ac88592888b90fbeb4aab3284e9a4391148724d43110a2499fe8c8cad54196ff197232cc66b20a57d525c188a641ec931ae989d48da1d3b5388c9fe889d449b5ca321c3aaad1623d321570f35e2ed5) (br 64 (k 8 16 0x293415e5391fa9ad640c51ca2b419c92f32d433f4c5a4aac4bd4331692456729aafc495173ed56b925a28861a24b91bc8b3fcfb3f515a0abc9c8d2a49129d06e96449a48628e549166721f6ab5c847a72591f4b912451579394ec443f546499224b8935c93ad52821120e9723e93a5795741938b9076da1434e4b9226da0e87231d04d5149417e800d04a0aac106ab35e822962862de53956561164af28a64a1a6a7e98a28c9344889316f2488899aa7f824a3c6b35e23270cb88d0c24b1692b1) (k 8 19 0x18abb35c32e8693aa70f17688bed1544c316268d9fe7e8495f67fc651345d691174498b4922e7e9a432cba349193a89d15eb69346918c7f44942629190b4451d5997ea66822aa8b9feb14e6ca464bb112fd3fd1706bbfd1745632144897ea6469ac8224eb133f5179a8aca469ac6d273fc6368e9ac4d176a9353f42ac9325ca3284832be4e62ce4629fb590c5589273153b490af28afaa09420baa162a66228b091459fa2924ca2e22b8845a66ca9a823d323ea2daa6d)))))
(br 92
(br 145 (k 6 13 0x29c65a5e4d63622e58d0d3549dab0f0ababd2d6a997134cc9c97695bec27a949f7432a47d95299dec99c9cc55789f2a4954e96d2a4c550cdd8dc443ed2b579552ee367f8895c4b131632fd) (br 110 (k 7 16 0x1ec9b2049f3784fa751b8b8817d94e31c925451b2bca61024fd445546caf2e9170a46f14cfb33c4443d554091f4bd2746d196d90f4f952a328620b33494fb29c99a7b178884eaa311ac91b2d4a745e52850fb49c774cca7889524fa32fd) (k 8 16 0x27e226a9fb5109988a726ad8c28d3e63c6c4f9329d106558ff4f92a54abca710ab08992f6720a74e95e4ba6485928994e55559d433144ca5d966a9197e84ba647fb2cd53f4be2f529354da2656117a4b93b392867daa296c94d53f4f769062a86b5142a7147acaaa9aa9333287258d892af4a38c5a0a645498a9aa8f058791b4bcd549497a3650d196aa4a54e7b0f8ba4e3552f32c4b4935e4d7257f92f49482a3f391525465e9aa2f1b7d86a947ac94794a6a9dc6d273fdfb3f1178285064a97c3c4fc5c93a3292c4d32102652844ec1428475274b1638da0f6972bcbf2ac9326d02711024a8da45ca750a0a850ce27d5e4ea66220fe46a4f0f2571945c9aa3293c4ca1a33054edaa445facf)))
(br 88
(br 110
(k 7 14 0x4fa1e43d472522e6dcbc3ed5282a92948d24a4922e917928e31b09f898b0aa482a049f20d4987b2c204db1669228e5249cd226aa1ab2694f4e311095a8f714ed5247d2b949235051f247598c8498fb2928f5924622fd)
(br 103
(k 7 12 0x21ea325e8507743d179793e9944c639164f9ae30e96c4d1747959428bd1649f22d332511950e469392789a2e82a1ed5125389363298a5a426e0a3298a59a48811940cad285948546563aa8e6ba1e712d327348629424da2c9f4cc445b4a7aa857c8ca74f8835b4a727693a3f472447731c91a7e325a49150622fd)
(br 145
(k 8 16 0x52d574fd272570f214938a787b5433abd2661e99b2c548c64093e0b5c4aa44ddb5433161a99c6c8d9aa6597646cd52f53ba38bbc1a4f19236a19ab1724e43d9697bfc93a6642845d1ed7244bb21636fb24e5da7e0e3412d4a129d5e2bcbb30e2fb419fa774760caa977338c88c937acd54b2a669ea7cbfa7b4713ebb4a636fd15e87a4e49d964bc4cb4952235412853227d0e35cbb8b9bd5a652306549d4a09429945d291a887a67172668dca48711)
(br 152
(k 8 18 0x996594e9291b496930f0b593a3682c3442a4afb2369abf410f97e25464793246551cea8643d96928acb432f624acd1d357ea244484cc3d0d3f596224cb544fd538fb3f5279b8fd9286493a1e6aa8625b0f45d96929174d6367e838a8c5d25e9926b1b05d2661ecb1f7251474d57afd4489cbeae251eb23ed1fa990f22e2e4960a1faa94666a29d375254332c7dc94a3a1a9abf512350c54d51987a1a7d9fa4d63646c852648ca6ea8e754321ecb1f7253f5124313b4d636829aa0ce96c3d1b54d3b4d517414fd658fb3f66e32cd523657a654e13293c3cfb3f64a512367ea86224993f64a3569297)
(br 159
(br 75 (k 6 10 0x2528b92942957244a74cc6c4c90b2507faa5194d54e4653550d2750936d5053ca5354ee368fa4e565418c8a7495fefd) (br 40 (k 6 12 0xa72322494745d054ca531b50cbc8924cc947fa668d89987a2ecb0a726e3234952465432a49bbca52d525e9aa5250632869fefd18a93894a647167636a18999290f6591b15516b6b19435fa89) (br 33 (k 6 12 0x8397a654313325136d51297fa2ecb1474d5298dbf44291931428e324d98b2f49d3226686658fb92894a771b49cff282acc65fa89) (k 8 18 0x1ab1924b793f4b8afa4bd1aa0a0a5c517415418ca647fa2e82ca446ccb50d3292d2445d2f50c82a2f1b4ca4a14f0f45c54c15aa4646296a46a650a5e43e98b191c5fba1127495434c9aa24e9945d963fd357ee146a917659fb6911b49d0aa188ba1e6296da1a4f2f23262a871b4c8992164a43d176582f5a9aaaa2aca6a9da531b49d1f3fc5b68292947acc65fa891966aa4a2bcc77e8c51c53210a38c6d432869932c51d354ed298da3e939fe8cbf48cc95121914e21f47414816a893a86999290d16a998d894bfd17658a3ab29a97d94c6cff7e8a306f2d48d4cc6d2532c565354a636939fe8ca3efd4489c92892948bb4c89b29daa49d2917694bfd17659271d4af31dfa1298da5e85174cb12f49ccb458922aa644ca9325282aca6a94bf51235))))
(br 75 (br 194 (k 6 12 0x2a296891122409a4894790a2bd33252d246a0a509412347718c8b27d32545274d4216a25098cd22ac4cce2478f5a526b0523553112f2aca924d93229d52d52229aa76fd) (br 201 (k 6 11 0xaca52429331128ca4d0c26f0e27cd747ea3252a2fd10f9594f1b14f1af7b27c4fa8c85889334d52d9289f6a9fb69) (br 208 (k 6 10 0x28e8ba7629e6b1b236224694790a4cc944790653936d514efd052bca823488d4cc4420a9aed49d9288d274910322caf299214698890f6a9fb69) (k 8 15 0xe28c9436d1aa83236889fba30ea489ae50a9d1349427ca9a88993f4d54593a49d0f5784fc4453d8489d5ca350ec626c8693e832567123eb7a2f6d44d2529e363508144d0d3ed1743e3646d512be4a2776d1c52529dfa891054a4998da86464a94a5aa1c5257e9445b535574bcd9450a92bc941b6a0aaed3c51a7e2213ac722c9f9290f27daa47d197eda44cd3b46527505325fd6747d0f445174791b518991c4a352686524994664a2829da336d1c52529dfa20c3ba9d256a89aaba5e6ca153655769e4fc444cc948bb548cbf6d3bd0ab6295e6d886c6c7fbf511b685d9ae87dfce224e9928cd541894a671b4ed4f3fd175391189857a24d729c839289ac94a7aca4fc448793ed53f6d3af)))) (k 5 11 0x2149950c264a3244b521455da887a3c992145a24c9449e32fd)))))))
(br 84
(br 106 (k 6 12 0x9f93f8da1ea723687a7c3da26a32369384cd74459336b53d33919235754f2649b3688b0ea46a9c994b90598abc98931368f6b493346e46cb22e8fa26ab) (br 136 (k 8 17 0x1264f91a47932af0ce87b0ca31f6c710f6196d4d450a2c9d628c32758e0ea712348f2655e21a9a94469236a36910f6193e6b94e9390f49d5e5198e2daaecacb2adb394d529b4ef45794e51d0f61946639474d4b195f4326a8291b51b4ebcb6a92b289982b4abe91a2da9a9c5910ea4c8d246d26d3a118e18633d8c8b132469429d135ca8c328c8a8291b51b4e4c2686193e57c14489022aa858a63875186670a162a2c23d8aaf13528a0a46d46d38507158532a884ad0f47e72a89c56113958565514e23d9979128969d2afa2bd5128ab2a93915f4ca4ac9127c97c3d1a1c48d272ac93938a046950c540994ec3d3346d8652d3310d4f746b0a971b5f822c63498815f50e50851619c48f0a246a655f23) (br 130 (k 6 13 0x38a8c565659fc6c624e2cb09f9f67b376367f8895199739051fb294a8a34a331b2332f0d28ca87399f93932ed250ccb47e6299) (br 154 (k 6 13 0x2da4ab0c9f29cf64e4d77da2e89c6c5f9565ea8c2aca78789f5562e7fb2c352bcd554714e9f35e36fd) (k 8 16 0x9a628aa3ed947ea1e3ee54b693f4575a21f15ca8772466d9c481b2ad4ca851b2e945adf45a8c22d4e222a71148fd98da425d151f471d684ce478d615791ecc55a4971fb15ca861275791fb1522a8d886fb1910f27ca33f62a46d3a254c28d1391f7611f67f8da99036d1e3646e5e435fefd22e3da8e7e4642065f0d51c58caf4e543a3c3d17988cb1199ccecac9634fd279dbf411655bfcdb418e253a6e43d2b65cbd178a8456329910f4c94727ec2cb19743132a5b8a466c31b132455968dab339165565394667e939199990d27d5e2255959636fd91af448dfa2bd5561e72272b553d23868a7c54dd97857bf54332e562c69f95efd22aa324649e2acb1378acbdfe25d3f3763e246b52c24c8bd20672cb0ff9ca8e260cba1a564ae924ad49b286ba8f3f9ebf4dd48e364bd4346e2f29)))))
(br 150 (k 0 0 0x0) (br 136 (br 76 (k 8 14 0x36c77b193a23c5145aac629963b9069f106a111e5091aaf28ca702fceab89228db68af2fd3329f2b4bc5d97f1f7e825d166daec95abc458ee40afe4e2349f6954108b5d8aaa11224fafd8b1513e8d8a0a6c9ea53431b645c9c4be6e4abf55e4e9961faaf26d86117451fd1b35d8a07545902af2748da7d7e2bc9d53c8c4f8514a8a327c8b05e4fa6d426194e24e8b2757e0a211675a0aac20d1633a1e4ba858acf) (k 8 16 0x8a9babb25c492747e936a325224aac24a9c4d98a29c6194ecf30e4cd5e8dc8c15ebb4ac8327d1a0927edb5351eca24d4badd0c727e9e95c5652a10ce8d86e9359994e618b3291ba91aca392873d0c77ec55421132ea858a3146aa846a8ea594ece420c955d94e375235f8bb63820c953d8ce6191a51aecab33cc72fd426913662869125562fd4e29e721aacf25d153746daa28aa7a6909d4f5152883948cdd454ba454d339509c428d7e0acc8d152c891ce49245652af37a8a88a964a2368f6248d22be526eaac51c9f678f68aafd4281)) (br 80 (k 8 18 0x4ba5447ccf82cdcdd1154c57a828ff465052325598662a0c20e4e62a325ec4ca74c88aaca9ea649e93a8aaf5054d4e22f41c4a720e7e0686244cce44d1699274f60ff9494e9941535429652f5354a5050bf2bcbd4cc4ca73751f39312626324553f949051bb29b08a329d373767216a6ea8cf6234bd4148ac64e24a50a4545961e6ba54389af6d15f3729c1471949d7a5598a834ccbcc6912629594c51954447a257a2f7123ed17be8bd31551b285ec3d1a2f53b45e6a898429123154318b194c9439ccfe0a4148d6e8dd4fd2345e531b22aa8af24c8b49a48144a724c7124cd2f49d2b14f4194f0d4f51f46e525e5894e43e92653a6f29b285d95f234bc53d3d5564699a5e5553d93c544ca9616902ff18a48d7b19a091b9abf44f94620c954dd13578989ed2333caf25d4e2364e95f234c4cf5f956d5) (br 130 (k 6 13 0xa32bc20d764d9464985e93e6daed4e51d1747d7e618fb3fd5e46d2f62cfc1fd76658ff5798a9719731) (br 106 (k 6 12 0x5194e5053357956176a719e98a66af30e8443545556d6128c299a4a8be349899e288af33cc37907b25dfe8ba269d) (k 8 19 0x262b48be679138d2463d99e44ad29d11379454555255b45dd135d4e95dc693f4c6f28adc4b6aaa17ea1b2caabf51bbea2fc52fac6af248d39515498aa2fb9161575314553b54efa4c68e7fa2fad05b6aab4a92fd46efba1112b897d1b742bc9395262b952622fb53515498ae244ccaf51d2b15e55c3e5e3fcfb48dfa61c5d946ff28f0f45d9633d1525e4a10da3cfd2f21a9babaaacc48691b233ed0f8dd64579562ae5e25ccf51ad65767265959928c1dcd3351c61ee643c7e2a90f35c5462a5c5ad2f50d5e6289f50d3b2314e6295ecf37833d3a62a2b3919e8aabb2f2aaaebf467ab325dc8a711eaf21f7f5ac7ea8caea7251d5cb6aaea4ab32550eee13f35d0f27d12684eabc887a7e2aaf28ca732c91aecc32acc54d8aea8f394be3f41))))))))))
(br 136
(br 135
(br 99
(k 7 16 0xb132432ec627e363c91b5d5154395e6788aaa4cf204913248c99eb13091b4ad4b2eccb1489d31658c6caf1b82c597632626ec6caf22ccc526628aa5e21c7b5350533e664c527a79bc4ad9240922285314555222aa9285794658a284c95d8c0942dd534cf5c88da5ccf54d63170f2408792757257963250953f5352355e8c9762933113a974555222aad5d4bb6489733d62c3)
(br 139
(br 84 (k 7 14 0xe69b2c53522a262c52ad8c659ae28731147274d52fb199c19f93a5e91e34ce3c86754d3d1e74628eee2ad63870d728ca72e4cb05f1a5353dd18cb35cc3bb9654f66a32d2b58b044d93e164b126d5653a6a9d14d99a5e98a6a4d686a485ca8d5935e8b1b) (br 64 (k 6 15 0x19e6e8ad93edd48ccf25cf2575812c8d2b12ea3cb04a1069589835909d46c675698a2b5865098251a6492a6a18ab8cf505564a7cd525c08a0d8d8746ebab9) (br 74 (k 5 9 0x2364caec4cab4c309d5da8456b249a8fe8cb04a1a7abc8d65093ab9) (br 97 (k 0 0 0x0) (k 8 20 0x12eb128ca72ecc132439a44b90a75d992569195898a5ca7c519725d9565389c589826497216343464c54f8ec629726498229c6098a53adb7518253d151513662a329fa485c98349c28c48ca4e26c4dd0c4ec65270e87f138a1af69b465271d8b926c6495a5c9545cc9c635d08da4a322c43d3c8c55c9426485cd8c9d46d3f351625197633ca35c9195b4a15385094e235727918b7558d1b4f91428ca7228d733cb928cab29e92464471feba525191e462ae4a13266a4cd715248d1fcc52c64ea37354f93caea2a142c1316ca4cd35bd895a872717c4b26d9628c872ece61925c9423d1368c93d62d6c1fc9b3cac6234f9645d8ab29d3a3397b4cd53ba8a7608bb29e36196569e45699c58a6a48a743d92f1b4f98c285725587f1551b6098a0aa8d99250aec64942ad3144ad353aa8ac689ae349126a7a62ae53e6d)))))
(br 84 (br 154 (k 6 10 0x196c30c38d8ce2c55e28d34998c26194f69067a69ec1f666308a1255864f52b53d4ec119259457d3d4eae9055cd8731) (br 169 (k 5 7 0x2ac9b14b578ce29cc38a8c329d8230d4b246472b) (k 8 20 0x9f5844f853ce453d254395dac7d0cc993315b55952d395246129e574f0a73b93e2d69723cb5abcd70fe578af2986e3eaaca795ccc5956d2666569637156629394f796db944a5a9ea4e8e56c317752d43998b4945a361ad618b3311b99cc4a1e1cd730ca7a4e3c56539a6a861858d5dd612c6925392b29e9e2c4a73e891e3ca4a9b2b61e14a1a468f84fa3e6b95e99999394f51fa78d1ccd4f3e94d4653d5644658ac5d25877b0a194f2bb589f29e9e53ca73e85af1a53f46bb99553d59a5cad87712ee8fa964cd4f184569964ab0ca72894f29d3e5c88aa8f6b16946f2ad3a0a55ccd4f3124bf46b7b0e936718d47cb152d3d2e4ae2168ca973135eb69381e4c991a623da64b798453497b39ae98a9ca1b1698b0e935d))) (br 149 (k 8 19 0xc52bcb93248c8b147e82119195b47fadd745c94e28699c69ba58d24649733505145485042db55ecf10a7b15e56a16dd4c99203ca64755793a56dec29d3229608bb2acad48860a644d1d52527572950915395a10a6ea64a1579722c4b958c21d76679727919c53c6c4c972af4f914464694d549588a7509925c8c12acb94a93c2648d57b2a3c93a648af305425c956488612447d57462919ad9494f533c7a644e95e47c953e5911b4c8a494f4f32d822ad22648a713a8d8ce57a643094e4c9e450d5e8da844ea36913253e630cfaba3aa36af30cbb0f228ab53215e53a64753558229d9248899495722e4579566594e5d972993253e6d14e0feab1423c93a8daec399963fa9d3e77099579964b9564e9225097215a628e657a649113292ae47eac53e81) (k 5 11 0x8ca92c1171534cf1c89a3aa7ac924ab914e232dd25d624954f29d415c9929f0c15ca7281)))))
(br 126
(br 99
(k 6 11 0x10e4f92661ce47946461ca41c4834b99eb11390adc8a929bcc4baae2977da4ea9095b754d2c4cf7da5eb9)
(br 109
(br 88 (k 5 10 0x23691a62ad24e4ba472b12e2f9babb26e205356eb0abb9352a6d20746ee256fad8dda690b63) (br 72 (k 4 7 0x266fa266ca22ab491a36bb13e5091b22d76c5) (br 84 (k 6 13 0x13349ca31431b1325391e50931455ae22a8124d5a0dc519593eaf1fecb15eab09f458ce1329f24ccb8db145792e99a36c3) (br 64 (k 5 11 0x30c931f455ce41d5154c49757986628973755651a648d) (br 60 (k 5 9 0xaf15e9b20c57a7c30a840eaaf27d32a730ccb132ab) (k 7 20 0x4a4490399c8925d464d52346b89526d3e1067250841a84918ea8aa96955d8bb5386b9072724f334ad2f3ed566189b284c3628289426d1f425dba7556a644a95e569292e9aa46898b0eaf25c6b4e48f1dc9b20c2555e45a36a131457b0c1bc9f25dba28942ad28d32590511744aa65766598a2655a6111b5d9865689717656c8d42690699ca368c8ab28c9b29cc32b42b62a234ea143399eabcccc6d3271))))))
(br 134 (k 7 17 0x2ed1b0adb274b2bcafc2e567da324d6365754f93a3e4d70a9703cc7cbcabb274b8349aa9750da42be5e106996e450dc55f8d91b858b113258de42beb6a4d3e4f31094a83575155e26529514712c4915d987123752ee964f6364652993c8c91a3e5182c516c7a664ecf) (br 149 (br 79 (k 5 10 0x544dd4546ea3f3358c4babd57097454ddab94f0b08b1f52e3d94e989495462b1b14f29eaf23) (br 84 (k 6 12 0x12713357a9632e3693e8c9702d186594d55e998cb2ac67a5a4e370872048d24cfb2655e1f64cabcc1558af47d4b4cd1b619965114eb9) (br 64 (k 5 11 0x236ad35c97314af15ac11ae4ba4412f394a516a12c4b9) (k 8 20 0x4cad2264a18c8919cd741d4f234a7260cd42bd3248d248c8dd1ed0b35d3226582488ab32d72950bb35ca7215322655e3c9224d529589724513525542255824d55d589724f0752355e5c95a3d8468ea4cabc912b4b14585091a588f68b4b91e2bc4aab47912a56b040e8d6b1618af6b8ad659642be9e39a46658c12c42bc8f4c93529d4258e345d9825794253b5c29d421ad625515f0b4598c14e694645945838aec6125228ab48f14d234555791e498ea6b94e618755595a954c82b47545a64f213226542952b58222d22252992accb5c9b45592a619965388fabe3da84915d91f23d2f5897277)))) (k 7 14 0x4a4793047dae49ea5e2bd1ba38af305ae2528730d5a47d4d9c8a3ccd35147578bf5fd472f91eafc6c35d352b582a5a632f0c599acea1a323065eff0c158caf999332654ba7c9e924c451127a4b051548ea6a91318d91f2ba53a631b9aa469f)))))
(br 138
(br 109 (k 8 17 0x15b49283394a41b8d6b789f6f46b5bd1a57d0b5b4c5154b793e35a37725bc6bd28bb244b8b0a228af4ada4a20b28d11585256fa2bcc36e836a92ad244bb4e682990691274da655a133275457649d0b579867915a30caf28d3246a0457ac60dd6f4c822e6693a36338da2dab440abcc33c9333ed171d4c318e619a4ca26e959518f91fb0a63691948b9aec5a7a629f698a3f9113dcae94a230d1aa90ad4d88f2a58e2a53e49c9b42c8baa54614b4592e5194b8daa54e2b58629d76c9) (br 99 (k 7 14 0x2169f09b47ca34faec94ab42b6b22b65215345a827d987992578529e61dc672a1129124389073950a0419647cac9f2b62e0f651235f661aa4255424f90b1174a4da4aa935121667217872671b56854e6295bed4f237335498628c6726c9f1ed76c9) (k 8 15 0x244326a293a16591424894e450ff990c54c92264d24468c91af495464e85a544a8a6a9298c9d5f42d32489926d14e771566192e12aa15789998a8b60922811372bd5f8d8bf46d332bd3753e461f662ccdfe4cc99cc4c52664e13357a4e2ac3ba309957a66938dcaf8bbd5d4b57a668da5e8fa4e51959233fc48d4f578fe99cac316932728ea6a90b0c6e66a79fe09154c6d0b1771f95a7c539864f9776349b1525593160d8d462569e8a355d7bd1aeea919661a6cc58d821a3e2b48db251fc4aa44ad1f54dec46cab54b0a46d7c958c16bb166619e518d7559974915fa4a5f5b1452c95b379bb4f193251972b93862aa29bafd4f47c3fa4e4da542848b3fa9e278de6d17e37a3e7716d315414c8995447b3c8995089964a7d7717)))
(br 153
(br 147 (k 8 19 0x15115164d756932c47cb7d251625ca31ed4b32f4615ea5d1cc9c7949bd8d750d892e48fcd6ba1ae98d26a6a90c161c9d5d91e679565789dbaaa2658ab11a58932af2ec5799e558d68f1767b32d163b865a2d022ac8f12e47972a1abc5cb2d532b1164eaa219e8b25c55b2e3baf6a3b18ab6b88b25ca312d9233d9f35d5f32e56286bf63d6f1bd77171524c5392ed0e2eca12a59225d2f58845d628b4ac7b67b1c51a86658b1aa343151a18fc6baa2a332d2e0df4f1fc4bbfd2f3d81dade28a2ea10f6659ac7d30e4e55ea5aa297d0d1f6e94f1fc576eb5f47c56abe624bc7b32e46db) (k 8 14 0x4be72d2aea57aa3a32de97ac5610a7649025c98215e47a3e972beabb044b9ed522e5051ec59eae3da5d3f352aeaea9259d5f4b9351c519235ba526625dd6755d2f91b6c25d31142609328b182952ee2048d9ab465caa55e68c6b478af95f4d1675795bafa5c53543afcc53e2a4bb36cd727e3f2b16326291e7d3e3791e14665a3c6f2ef1e13ec54d55f1bede1524fb24a310ebb35d7e304dd58e5f172be47cb1d7caf2fe9a27c6f23cbf3d93732d4998a5e32481234bb2fcc32bdbac7))
(br 156
(k 8 18 0x51922a28b2a58a73ecc39aaa44c47b37497b588bae937539455ed86db15f47c409825c93f8d36853a7ca935d232b16f47d5f28d2e57e630d2624b857b747b2a49726f31205f62743d93aa961b1c28c9d314b92bdb69a98e1930d54d3531cdd252304afaeda460e44a88ea4ec64a6aa694cdd230d73151f6d89733e1a95e1c0e5423a8d23c9022b4bb6498379458c9434814d440992a93e95754d3753c3a969b293a5355f466f248f2a314d747f0e2ec9332cab25cafa7b6c770f250a045d875134c54a55f5dd2e6344d316624ad9f0d03c9928cb7a7527565aeaa53253d53185bda5637951ae902db4d445b1e8327)
(br 162
(k 8 18 0x14657b6c98a9aa3b1c31ccf6497642dae4343b35efea3858b25192a549274af306ba8b0d7325b6466ba1935d548dba9919869f40b1a7a2ca92549192e98b62636dc4ee3c7786aa622c672bc9d5d5b69903087258b254946428aa42a50b45af6a9d3e1a48c2beff4f6de1c50d313c8a2435494c43070697d0ee20cbadadaa492fa1a46adbf81da2d875d46728cc15459248caddfd9f63d6f57d4f2fe51a86a99bd7614f51b76bfd6d43183236bc5cbf9aea3d04ada26a18b96d92a4c58f252529ea3e45cae9f68325ea5a9c2bcd6548b1c493f4922e619f68fcdccb9888baba9f1bc8babaa4afcafad96b574549722c4a92e6ba61cd498bec4c563afb1e379274c57e47c5e9a0af21d714589ec78c70d27c97a6edb2ae9bb3e2a57e47c5e464d454c5d831b)
(br 165
(k 7 17 0xee5c98adb5250d28e11ec329e568692f6d86dabd765fd5c6d8afcc55186a56910435dc974c5b686a8c2bcbf57e9a3ecc36e90d32e62c717250864c947d0ea990f231b7953d4149532264912c69264a2c47d767708ba488b4c97281958c94a45268292a9edd132458fa5098a9729e8fcc4a7c8db61625cd0498d3c6496325639310bade66299262a8d745954fa4a53238689892e609468b2655327)
(br 168
(k 7 14 0x9f5ed0d22e7da8ea1a3e1f66d9e8c95f5050daa15e4b12e66a94d34a3a3ea195b9ea52970c36da563ecc363b74464c52a6565ad5d30e6a2a543162c58bb04639875cc94a8e31e6a97d3d1613745902a1cac9aa6e97a86c715a468dd5351f5c962db9295b4ac5fb1e67a9f435345a52b32627351826b99258cd7325ab4658767cbe2e18f5345d352caa7996db2bb754be8327)
(br 147
(br 198 (k 7 20 0xb4d354929adb2056d07932692b0a52a9c342b667ad233cc233e5f0d2c73136d2b31ca398e6fa49494aca9a1aa61314cb6c594514c962a931e9a535473e8c92e66b5d16356c67d0d2b19badaae89a86c3cbd5f2b723a49498c9634bd315a55f94931a991956d134ad43a6895ac68d97255d93499ac5c58a6e4c54d8ba6a2bca32ecb1204c92e5b63258f25) (br 186 (k 7 15 0xb1af231d1748d71a7cc519494bc979524c92a4c798d346ed4c2b6b1c5e92a9ca4988c95fc91b5e932f21a31d4da7aba92d1ca4a6292cdc36daee290658d7348d7636d92526fea38b91168bdec7f16369958bb3258f41) (br 204 (k 7 15 0x233494948cd354126aa084ec5c95435a336f865053554f6e4d553b8a8c4ae925c52b98a9a9aa83570abcadb75c6629795f9ae7c2c69a678a7b24816ea62c714f6295d2a4c745d49465bb4968645d4f6ee521ae95ae35d49662163a4c5d259a9259b9830c9a689d92abadb1b7352dec1c5c58b1e8369) (br 210 (k 6 11 0x3759132d1912b6e982c292f9894791d24bfa8e9598f412ee2e9ab252aec4a8ea097335117525414d6c612a86a64b157835d0b45a4b2b16598a869ac5d8369) (br 216 (k 7 14 0x45ca4a6ea1a5298d3c9ad05251494a531a7a6aa0a4aaf0a0a9e65a2e564d4958b91754b0445a2e3e94130a54d253562569b2949088b4d25414d531d09355a4146c92066a75bc8a4972c4ad36510da4a625ce849a5251926aa4de4c245c814d4ada9a2fad291b6d0d26aa931d635d) (k 8 14 0x5353553d4116162549a18c8abe8dcad0da3989524dba08c92a4b99adec6ba8e95976e19464d5895075622f49535358d8b8c5c89cac5ccd58357256b8afe9790da38a4a632b45c6e592bcb13356093a53c9ad37579f0b9b193a57a3627552c71ae95a6a8698e5888b548af22ccb1dc5bd43a4aa4a68cba1c5ca1a52db2868baba50e930dc38a4c5c9b96598a934f26aa4d06c629e6586a9b4911fccb458ef2b113a0a6aa19354ac5ca4a2e9aaa5836914351d414d4bc9b6f6256a3d252528f4d4d541ab89ab25410c26095286a6b635c5461ba989e464984a96394108b95a6a22e2e25cee63ac4574456d8da3b92a5253186a644341ecb651a2e9e575328baa4a38a4d3d174d541b1b2432c8b959494d46d2562e45d3554b06d3bd))))))
(br 186 (k 6 12 0x12f5ee469ba564b9ba316634915f42e628fa46594c52c66e526534d09f2fd1fbd8509374d56cdd48eda16c6d31d8a85cf44894d3155f3765663a1b47) (br 174 (k 7 16 0x25651d8e5184ada1c5b2ac0d36af3526b1f06497edd56cc19ad0ca6d648c936ada1618e95b755ba18c755e6b3128695d242af43a4a8f23036f1aacc8d5b3769298a6b2f152a19364d51f4bee64c543c3a473d) (br 204 (k 7 11 0x14956d5923f4d4f48b92f6d96563a1a2bf175ad3f57292aca5298a5e9ea178727a8ca9a57e6a9ba937b29a9ea864c6924f9313066a4c52386dbc1826ea63579eabe27b175c4afcacbca5335a6ab22aebdc5c9930e8781) (br 210 (k 5 9 0x1594f4a4a7add2b2abcc5233049a9359486ea6357585239eab2614c148e8f81) (br 216 (k 7 11 0x4349f21a91186c71354f95f4bdb65949f6393d86d5cb696d57d1a4c58a85e1c36d0d31d5e4f90d5fabe8fdeca49318b93d8685890250a5d313066b6f26a56e7aac8b1c5c62a872b5c494cd69a2577b12ba6ab757244c748e8f81) (k 8 19 0x27cdb31d0d5844fa1b3148c63d652909f45e9a9e94986a648121a1ee6ac91bab10dd4c6ae36c772489ea64a11f6b936931639e42e28fd356d5965697a6245e52912329aa2ec1095a1b579e9379aabe2473dac898dc52b17294af335a69793ec992bf17a189593f7b23230e6b5724461b1e8f810b68b88c8b7579aa1a55d5953547cf90d20499132649426127aa4a6a7922ec1c694d2af3543455db6868ef8d24897304dd5194d4c549435222168ca6aa4b748fa5ca1a933163f249aa1a4098e15ac94a549204b121a9930891d24a4cc529489821f735129436af3d256b89299ad346eafa8cd0c94a6ac692263d1f03bd)))))))))))))))
(br 140
(br 138
(br 96 (br 149 (k 4 6 0x246bd1525e8ba99d64539765e952c9) (br 94 (br 164 (k 4 6 0xc4ac34d155919fe87d6491ac341) (br 179 (k 4 7 0x4e52310f539ae679462555f3f) (br 189 (k 4 6 0x21f775851f159b085a2ca3f3f) (k 8 20 0xa8df54d505595dc9cd851f0a25f742ca8bb64898e452fa09234c51faccfc93a665dac22ecaf9f98c5da1e46ccb35ccf30cbb9f9dcab8ac9bd1f9fa2cbea82504c95f4a99ff2c9ca4664ab3c1161bea82aca3e5847fa3f590deb0a3f419fedc37ab24eeee8f931495554e54d5067fad139a693343efaa0ab22c2a8df4c90fb41176aa9926bd667fa324e8796f1f4a99fe64b1afe64a1e1f56f2a5599fe3c54561be90f3feb21bd593268385)))) (k 4 7 0xa7264c354d934d04acfc6564aa759))) (br 100 (k 7 14 0x2f430c979f8fb4ad7687dc5899c941a6a64989423fd0b5391621ebda087faa51f7da66264c72fca717f414ce5ea306f50a624e48f17499bc8515524888f5350b51a9c6f14298a6426676bbb58a14c6667d93123d871b1761535ea44615193325) (k 8 19 0x123266d8af2fd4bc91ce5950bd255239998729061bf48f28d7b4d0b0a9b1b5e94759087bf4a35ed049591e2f52b31d297e8a9af5468d0c52fee2ac8fd5070a2369ca84912b291d04a0a52aca7331142a0a6248e3c4c6b29c939a0e144e54248959a0dec24523125399f9feacdc448cff9ca5e4e637675e8a0af52a14148af6922e3391764fd04911844f9769ccc5b652491a5e8fd0447e837d24687a3e4c63643e5f5924e85a5f29869714a450d64509234d95a641c6a29896b5e5311f4c33eee217a288d2a71d47d142c3a68fd11a3e9874dac89f43c9c96b47e9a7112e912b249cc53226250de4aaa62a8942c34ce52a9)))
(br 126
(br 148 (k 7 14 0x4ae8292cfc61a4aa0abc9fd14436aebb13fa3ccc24adbb8b324a933262c3548c34957a645a1285815c5514c65663951a4c6c459722833f5794735d2e58cd751976436aeff21ab88af2f4b131e8252667271ba4a9871f) (br 106 (k 8 16 0x3fd232625096943479304a958a65512566d984869b66f112609f48d86bc6e5e2ed1b9590d4ad959192b87a9c2b32f4e5312553228f2b256ff4e54f790a726d232fd16256b12e52e2fe4e4bd3148c25ea75ea1a5492ed72fe3635d3951976fb02be7f4748d2f5e9454fcb225ebd165163692a28e97a473f549234bdb630551a4a57330ea5e94230aa228ccb448449e55127eb1aaeb6aa30d5c56225e91a4e95af4955258341) (br 160 (k 7 14 0x41a6e53a24868db4ad0dbc97a21a2492aaf0da1c44d9c842bd448bb2fd8a9908a0e92343d3e122d4ae35d2c65d915b6638be87a8919e27c7a509123a9e433a869124e7da1f995457a14398aa70f09787aa32b4ec4bbfc5d94760e7f2386ac42f2a8ccd254ed374bd2b49c4a9224c943235857a106388912651e5386a1743d1c42d44af562c1) (br 94 (br 172 (k 7 17 0x3115532328e3315849512a38b04b909fa674727cbb9195d9889f43d9e5744194e9960ac40b25ca645d5889443c9f3c8e45484ec9bb12a439952591a4339e43d1756213331388b1c8b02095aea9c8f264b12a5828925e98a9a8f9ff7914e4a9475c4bb27d6227d7351) (br 184 (k 6 11 0x1312aa4fd6191a4aae845264915766243d9eb104697c6933d63790fb3892333d315892a489d44bcff509225899f51) (k 8 19 0x1232c25555d9891b23633a3f2f186ffa8895a7f2354d5f3fd3ba28a3bec45952509135d13647942c30e254a9e9a6c56d1235111ba8b6347262a2a672328affe2a4ab10c14c44a8e37d44b1a2249a2bab4cc5792d3b12467fe456299097a247b33c539874da894db09a4988f651d49609336796f2fca9af95126286cbea65446f36c4bd37a8a929ca62b0d1e9a304890894cd35fe514b0b228fd364692ee4535321c8ea3485869a98d1d3b3fd2558eb4b4ac29891f4cd91a8a922247b6d91f43ed61b6a92febe43d27a985468efb2a2c324e98a7379a6895a62a2bec9fdac8da7ec34cd399189929cc37fa4ba113b2a2aecbd6219f514bd23349321d4690bb2868e97ac458a7299a6e54a2a923053136c93ac29ca6e98d1e9a24f7d9d9ff89))) (k 8 15 0x348c754984910e4892e412a3ea46c14c5522a731604ff6d8af2e298a929f04f9865644a545d9565798a44b2298922db1824c58aa9a693186a642a4911b64f953314c8a9609d42625da2c9da7d518684c68eaa8ff4fa1f3f548ff4bc9d8bbc1c8cfb6d8fb43d2f63886927aaabb4718e86ada4c6bb2f3fd3b13f436467fa1e4350f97d64aea572527697d46e22e3474bc15f3f9194ea9a769f0c391aba13aa649aa44ed238da4e2bdf6db12f285867db1e9ab1)))))
(br 135
(br 99 (k 5 9 0xbb2a5925e962a31468f07b61a4a51e671b0499468958952cb) (br 94 (k 8 20 0x79244c1284aaa92a0a6a98a4a4d6f2505311825494248a63799c981504c95e732d28c4b04914c4be8d379b4941236a1aea24489825085392a4c952c1244a14c54d6959957513b5142b8a624cd354c5250a7264a96094298ce492e9599095608a250da513a1262355420e23fa9c8f264952bca960e3448a726d525ae8c31328d9929ccc43feaaa2b071a4d051254790af5392a89244a96088f33ca364972751394c9490c6d6451d8969bccd52566465d153927341608992a6e215d9a95dc6a9c6f236c3509715051748a7444955524449334d608f21873547d274ccacc94a1cc6d228ea4b05692d34d216cf507623045264b695074a5a4c345d41cc89fa4a5f33c495065391e24596c1a28cb4951b23d3128c92b3ebab1) (k 8 18 0x5194e5597325162629572f093589224cb2ca0a6a64932c1142b88ab2c90b5be6ad5266a094749541b8895d0525cc89923ca3a99254ccb22a692a9a50c2ca6d1d5928741326ba5069208f58a832509b58932cb3562e0cbc787aa0ac48d10ac91aa4291ea19aa7c4c9aa648c92acc518ab91326498a912853e6d1924894232c8d3550b4bd4195a921bcc93548d8b81d4a74499664b044fa866a952e2584539968b9874d13553a664d62e21c93a6b056218298c5c53582b1288d206a24b2c8f16224a8d1a0c13a98a58a8f4d12759139a6ab2ff4c85193e612de289d451982b16493551c5153351d62b0aa64c54d18c8710f339aa9c3fcc995a66a9a64258a327d93176aaa41dca2d0455b553254a6a46c30aa4c3648479472f26aa3c6c091989dcbecb12e44aa5630d)))
(br 141
(br 134 (k 7 12 0x18e17cbc95a6a9f2be93a5e5f2bc6d1aa82ab22c66a85a76971924d5554e55d1326297b615094531ca322562354bda88588bd314b14cc14c948cfc978a70c953de4cb30e765166b3109fa6a98b02fb5ad5dab8da2765ed6535a285edc5953252323) (br 133 (k 7 12 0x2fcaf17e57a2c950b9132afb5b6c142a99f92a4fa9c2c4c56d851b6eb2648db82d7428a3e9336b9f899304cb19258982a3aeaf4324b1304518b7a345b2a3788bbc9792733f0be6bdfc6f2fc9f53cd49a9b72524ac7) (k 8 20 0x1294d428d6228d42388754a4a92f52226b6b2659557525368911b4a34d054a45125f1515869a9da6b8509f5bd5fa68a72fddca6aba959b62b761284679aaee7b09fafade4d55e972ba9aa56dd0c92c48b9a8c329caf5e8c93553595b04244b12a5326a8c71328b2a4db163a11166397393123854b82867e993682a5295c5224d55d274c54a4949877150ac2a8cfcf6162509333f4482657a4f9355498e7b1326d0a3b8b22a8a2497ad8369469f5253516250922a8aa450b22b0aa231522db18692972c7a689913554ac5bb0548d3114e579835d897a8ac9146d55646ac8d5d4145398657a0b2b14647a726acd55212e5c97657cad354a9492de2be673f2b264d6d3131b4d08f4ac4dcbd4e6184f47d765fd1c5254d0b1286b36dc6a8a15ec12aa8faec8c448db0526258cd57a143352c4974c44d5634d15258c158efb)))
(br 153 (k 5 12 0x1354ac9abed1f08948d7b5e9b663a565055f4be2694c9c6592d374c997c5d05) (br 156 (k 5 11 0x60b24d505e5ff4d4c8aebfd9236cffa0a4a6a86a8ada8d92db1aaa931df63561b27) (br 159 (k 7 16 0x36c9f4b99ea351562c08fbb0a62d54bc8b9225cb2c8bc94324c347d524aa2e7db04978b1326ba3554392a82246a3b5425db663d34a3c954331a28f3f2f7d8adb545dc94ddd0ccfcbe2e25298cbc8babacb176284b18bb561b27) (br 162 (k 6 9 0x1925899e98b54cb4942ee6a2e8af2ed622ed92c124aa0943ae8a0d752565a464ae2e4ac45d49609414bded237da1b27) (br 147 (k 7 20 0xd505894260b24918ba4a156a2ae9972f48c3562f294ac4c8c718ebdaed1c36ea2546bb414dc9d8bf8b9172f48fb6d2b6a94357d2d51d3b5064a193172545195ebd2a5822f4af36e460a344c5c44a76db0d78b9b65d48e5efb292c68c122523ae8974952f354cb6d8609aafb5482669ac12c4c93554195bfc50d318b88bb56ae5852d171adc5d319799651d51bc92f32ebb0d) (k 6 12 0x1fed550c9f494cb0971eccf8b864a255b19697376c698864aa49560a8c27d6254858d5d250dc7f26aa935495a5582af0c17fa1abb25e11e5199eb13264a13158a5f1749596c7))))))))))
(br 100
(br 135
(br 156 (k 6 11 0x569029b5253522a4c67eaeaa69593f0e4751366aa90bb9f8f28d8ce26b3f46d4647827a16a72eca360af4a38a949e5e57d6d50e829ac3426ca15691e2e52f4d50b8d946c7) (br 152 (k 8 18 0x2be85a4e4dd6c97983493744d58e4f97b252366086bd0d0b49ca0a2a58983491d88ba829b2b5492695b2ecbe14660af4a91628ad24e22a52742d35d18a9346a4cd50b538a931d4f27dba304c72169f13ea3a833f4d4bd928d48da5a4acc70ee9ec5d4d50547af96319c7946d2d22f3f25f4925aa4ed451b74aea9296a7f25a193f1bb43355258590d2f479216a94ae4fa106ec5d7159d494b636355574f48da572f13d8bd354f1374151ebe45d0d5753f2366095b4953c91a9ea3b74ae97a9fc96862f4c7494a74ae162ed2b93e1c3551a1fe9aa0a8e21aa4abf1b4ad521469ec6d634ae6a46cd58592b9393d1f) (k 8 18 0x25a9ea6a8ae044be5a9ea6a31e4a56ac41465d8d753cd52a40853a2e29c9761cd5522a57a4d67a4d64a2a62ac12ee91897a8a95204bd60a7e45d2b1aa9f14d5691e9fa5ec79684ac5c9f31cbd2bf3f515359285ec945ed5d2742cc14be2a2da9b4d4569462c72f4b6b7433561b4109fa8e5e92a9a435326a895204bd608c125a8da7e60c942a4bd255824b69a92cd460c54979358dc36937128212da1d0463ac55a4c86393e9a8c25ed0451245912929aac64a0d729cbb28ca19aa54bd2a58227d0d6ada456d3d5498e4f5659a93525ec7a089fcbd1b15b52e5f418686bd264b61099496e2496c228d434d5252b5624d5172f45392d51986a917b43609154ad352da95a169ac9492a6b4322e9597ac126ad5a0d6485)))
(br 141 (br 148 (k 6 13 0x2f24c56a61a6692d7c9fa6c92d45271b62e4955a94e9aa4b0b08daf851d7d364fd4d93975535252b6a267d5f22abf2869ecfe171751c4cd25a88dbaf93624b5f59d1f9aa4f13) (br 152 (k 8 14 0x292a9152bec5c5253b54d64265521335f5f62eaca346257d2362f5122e28ebe4d88da8cbc5c7133d05a913715f62eb2c9c4f97e2fc53afb5d5e8a727db62d5256389e9d44ca346090a56df4a2a87ad0adbe8ba5ee845fb545f93eb7e2427d465ad662e13f17494bd24a7b29e6b0b12f45d4628d17af8a717c8356e162d6a345cc39aa8656d0b4d5439e92f57cb548cb8c5d3593c3457d519f93f57e1a57e5611e9f97ea913751587afa6d972ee24443b8c9c47a7e5fd0c97b42acd462e22c634acc7a68af88514a3faf0bda293f63a3e43171b2a1b619a8bf4be46fb) (k 8 16 0xfb28a2f5828bcd52d097c8d6250d819fc3491a9a2a454c5d2360b0315312c0967434e2a6aca9a8b2cd515508a92165daf583391f63ed4545e6a9689f0bf8bacaa6a472712393a6c93a76a6dec56917389835f8a93526b2325c93abf15869274950b0a4aa52b9abecbda5eafa171509f4beb68ac36737126a9684f97f2325d3f868fb43673610bfa5e5fc8ca1cfe1a608afdc5893062a4d52d1129ec3485c5673590c125cdd45e6a9681c4ad306e3175962a4950b25e85a4b1513f5366a8abee7351))) (br 138 (k 8 16 0x152a112725351368b8ac6d49c52b41283490c329cbb4da165483686ed5c673fcfcbfad267a5c3ee16c74cd5a0992193637cfcc74ccbb3d9514789ba5b0b21a63a93133ec506964ed8e86a7f1f0b8cfd4f85a6e8fcc53351ce44b986498c730d364f94e5f8525294c56a53977170815ab6c5fb1c29298d453f4896a22d0222d2abd518408c738dc4a8d25290c32e2c727cb8947174083889234d3463d952aa4d048bae2a4cc55a27f494e428cbb4da4e85d0493a17314cc942b575496e248b6231d976855f9cab22370229ead49451a7f39a896357cc74fc2654fad9ba92c9d2b47e6245d132969fd444c5b64c67f27a0cbc45f12a8a5e93a4a859511173fd4695c9c91abea9a2e59c8f116d7a6aa6922462849325ca39f93395aa45390b51976bd9c92742cababe2ecdd93a171752682c1) (br 153 (k 5 15 0xde7b1164b5192e6798e959b64a54196c4c5065a94c5d3148cfb) (br 156 (k 7 14 0x9f92e639464ae4a6a98228d35146508b554972db14628e6292a6a60af52b15a51b1e4f0b52427f314d52b85beca5840ab525639462b685b1d4936d2b93c4c28e6ac2d2b4beb6504913552f4ad1f9f8b51459e9885a9f67112e38d84132b594ae29113fa79f6a108fa39aa3ed8797cc64f0d) (k 8 17 0xa09462a5826acb44ae4e1b72752d451ae9325058d3d4193927979aa92ca4355256da5628d312832563898a572555cd54a64f0b18249e4a9e892c9e822932da88a0c9e6a49d2f264a33552594893aaf254a498b554385c5c6095b2ec5195ac13742874956d255185f525255f98e5dcc492a5f358b91791a3efb12b94a92ff2921475b1312c561baa4667b33499791753c98ab72f94828eb65dd0531524c324e49d9e91cbe5a226a3a96a1a5e7fd247b177234c4ad8b12ecbfa494f4c653276ac3450cbd98a9aa0a6a23ed528d4950d312c298a86099bcd85315265f27868989174c65ad550e1628693c3551495ff3f))))))
(br 96
(br 156 (k 7 14 0x4b552d508aa6553591aa815045a4a30d554c9e2649ca79aa53aa6164ecd542e362e240872228d250b0c06a3daa8faa714e4e88ad587cd449c539465083fa9c3eaa4a1448a74946f4bd494ecd61e1124ecd41968b9ac9e2629c93cd6162aa57a3ea58c36552587cd50b8d90f989511fe91aa495c2e2abd) (br 152 (k 8 16 0x127a4acf5535c9197af53b0ad54a773f146508ad35d522a6babca4b3508fabe5ecd5faaccac1af275e8a3c9cad9f8a6c9e568da5b0b055c9d674bd4148d7a68cbd9f842c7f4487247a9cab0e22ca84a304f20d4f538bd20586a99a8912241d265552874956491a1606ec329e6aa995c3c8d831a4e62ac41473548c9358aa4244f2a49122c552bd152d5152990975897a4c8c093d5631b55195415195a15a5e9e499ba85ad6275175595f4d5969352f45595b751ab2d00a061e2a44092691c9c54cb5f7171ba509514ad4954d2715293c5d0b5e87ea4e85af68315) (k 8 15 0x2268fcd53f24b2b45cfb3fc038d2431a24b93acd52a0b94acd50224e85a045bc51a1b0cbcab251d89b4a8b355ec3c959f64d61e5a57555d5d5462f3d1434bd615161f3310f4ad025e569564899ff4945814e79bc889b4ab21a1388f30f44e9247d73350f2a89145122ed54acb4075448a26acd52a14335e1f2548d7afd12a4941547142dbb57408c4857d2499225025e6fa91c9c99a769ba4e97a46fd54491c2d7b15)))
(br 92
(br 160 (k 6 14 0x1133552f48c63a932747d2b25a5dc5d3f3fd054cc2f51f4fe52639f67f86da0453cd65a99ce4929354acc7bc89a4e98b0f) (k 8 20 0xfb4b4dd0ea6daa250b5499a5a1aa6dc2d1b7da4a5aa0443cfd9988a53a4abd0bd7ea642f63695a5e92a5a50d79236929b6fb316e217b1b4950fb0832c9962a5c8925a92cfccf4084b9ba4ec6c3db1543051332d4a789899a4b4d17e7b25d773744ad3517c4f1bcbf4beb6448a4952d1ad5334967e6ec163691a2e2b4a345ca71512a2db5aa6a5389f4fd3d8b91792c6d4f859fe226b548c4aa929fa649accc5aa871f27ea4a6b1b27a354cb2b6265dc5c8fa929aa4699bfe4e15a488af95ad45ea64a72565252b5a93253c6d270a1cfd5b376372524a8dc8c4fd3e5497ab3a56ff16a4cc7dfb29))
(br 88
(br 160
(k 7 16 0x43535181b1ad22f6ea2a95e256814365a8912f87a4a26b0f13587c5d0b659e41dc638b8aed0d0b5ea1a9921e7d98a9aa173f18a9aa5b45065d0e1e7da468fccc568f24c96348cc74acbd2569987a3e5361727087c8d25126d249571bc925ac85ea570f4c8ab52d2342cfb089bccae1afd19697a9a6a94942cff93a661999fc8c9fae26396d4f61a5e8c795c2dfb29)
(br 164 (k 8 19 0x354cb4bcff1324b99e918c8c9e7f0d495052b64fcdd82a468bc6c2aea1997273c91b354ca46d895aa5a234409d450d2748ad254abe53d94bd2ea56df46668654d6425a935ad598bd345e95293a67232b629d962f53f9295b47052bc95aa6a4b358792f0a897ad74ae5ea698e3566b1b52c6aa4a9da8f3f48c35d4797a969f9326ac34a8a868dcb5337d86289fc5d254b686b1a970f099879ab2b24b333ee0b31) (br 168 (k 7 14 0x93cd50509ae262e9fa669691f495fa25b8986a0a8921a45d0d42e369fa6646d2551d0d7ed64355594b61682da49aa2e46e1632cbeb552d86a0aa919ea69ba177172d4ff93a7e99a4a42d77375314fd171339f9bb058d9714d4bd4acb517aa74949ab325e8a1b8c6d2f24aff186a79ff1f216959868fc35fb29) (br 172 (k 8 15 0x13f31d4558d3e31d5a969ae95c2c5d923abac62d451645999fa5b0d45d3327e59cbd51d3f91a568bc6c21e95a1b758d8fb27aa3a6b0fb1854a8c9aa9e9ec3eba5d4d526b2551ed20cb49686a3a6b0f3230dab89598f0f48d0d42d1f61d53a58fb42ca195250d61859aa97a8e9ac3e7e22e91c3e66133aa95a5dc6cfb4944be3723236a3c7c9fa6a4958f0f10f3c9991e6b66590fc890f2ec9f5a8b5574a30d7e82c8c2b49253cc2c85a3465946a69aaa93165b31) (br 176 (k 7 15 0x21e5ecd51f21f6541413f3542d2f35cfb8da46187353553f87a3e2d52d86aa487a3e82da44fe165f4b586a0a99882c361e9913f9185fe7e57ad2b1d3d4b49616435253fe3e2470d4150b9690b1436ddc4a94151331c29dfab6a0a89a5b352f636435130fd264a3246cb86a3689ad420d2d86a3e89d3e4e3fe6729) (br 180 (k 7 14 0x11f48d1709363d238ba569a8cb264d528d7a4958e6249922ea1b55530f12587a3e7dccc8ba6aa9a8e8f92585c9c32e7e63a6a4ae4e4ad4787a7626b0f91a4a8fbf449d4385a0a89a6692814ebcac73f5153e25cc795c2dfb29) (br 148 (k 7 13 0xcb2da419970d44cff0dd246d5aba5e4150ba1a9b2d12d89a47334942b7354b9655167e6e8b529cbd31d35496168b95b25651b76271b06ddc44c5b64fa0495aa44f525b8a633f16a92b1c61a6692cd444af636157a796a53a4a9f145496e2b6a9a9126a63ab45792e63cae1616b272636324698d2c9aa62a7cfe1afd) (br 84 (k 8 20 0x16345d96ae9474d26543354792bc36cc745e16869f69ac6c46d32bacfc87ccca690dba887d371b2713f49e169aa5e91a3e4bd230891f6aa4fcd63686bf43ee368689ac6d1f435fa99a0a11b499031728b0d22e61cd61e32d0d414d596e2432c792be1e9fa6696935536364b50f37546625aa2571b47c578f29fc3d0d7ef242bc9f35e3653e4e14665d3445d35a6a8a7167444b54998789ac6d2347d2d42df61ab7d4d5458689982865906b89224fa571b49c2449f8da57231069b9bb1f17ac49aaa692b918c39ac3d0d7ee64415352489695f0f25a8fc169a4c8db20487a66652f5aa43cfb4cc87c9c9fa569ac6d0d47dfb79) (k 7 13 0x21e46e8a9ecd4624aec94ad879f76525b051259aa1abc8b2a0a815749fa4eae9fb3516a3f6f2d494f0d2495d4d50d0c92d694fd2f43f57b894352220a86d95353c886c6d5752d272a686bf52d15e26cc5236369fa5a5d64e535fb79cca24355658685ec6cd585a0a41437a46a3af462a870d27e1e99886a36248bd43d0d12733713545e93ea991b6dd35fa0dec2ae291927171fadb1053f4f224c371299)))))))))
(br 126 (k 7 18 0x1472445e8992352251cdb1b6bd48e625094937502264919fe2b47d86912812872ab5091cc49116aa1c391b4ad2f2b3153fc98a5f0dbca9cbe85850298cfd6754cbd26ea5cd61695a5e102b9cfc977f8b0cfcaf52d279193120491095b0a8581868c78fd3c204a115b313472b8d9fe2464b95e9dd853131e1a8fb0c26abbabe97d8d9b51c57abf2b8da4e525ff33) (k 8 15 0x3749ca866ac340a33186a64a48912ac99112bd86ad4a7c8d1f1964c523205324e5575ac2c35626858ea6bc5c2855186a468fbfc30d42a88ea2045aa8c45d02a68eaad2c248a629997853d023aab43fe9e5aa8c999c8c317b5118e4b95a9122e95a173165c545251589a569f8a191a2e14297a93157fa0b330c74d6b6266a154561a69ba5251310246931245614cde4568bf26d33871264c5b691a9c5797e4ae5e3472b4e67ec3256a4a7f338a89fdd43aab49913fc8aa34d8b8a716a9ccfd3517e6b8994fa7f17858959516266a4bd6c5a9864ad4399cfcdd82c6c568aa8da665a8ad32d86469aa15a512350529ad5a88a3b2c8f2b4d5488c307d3d95144a466ea2aad2e2e0971607222d533b09245aa4661ce5032d)))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 114 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(113, true), (124, false), (118, false), (117, true), (130, false), (133, false), (136, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 137 = 1 := hmem (137, 1) (by decide)
        simp [hcell]
    )
  · exact use [(113, true), (124, false), (118, false), (117, false), (116, false), (115, true), (132, false), (105, false), (102, true)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 116 = 0 := hmem (116, 0) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 1 := hmem (106, 1) (by decide)
        simp [hcell]
      · have hcell : c 103 = 0 := hmem (103, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1.main
