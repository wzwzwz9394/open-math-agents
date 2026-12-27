import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H1.R1.H1.R1.H1.R1.H2` (p = 114).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2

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
    ClosedState 114 238 (0x8000420000000000000000000000000000, 0x10080000000000000000000000000000) ∧
    ClosedState 114 238 (0x420200000000000000000000000000, 0x8050080000000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 97
(br 96
(br 136
(br 88 (k 7 16 0x28e6dd54102a4a12adaacad854f4376aac2c7c2aeab230816ea9280dd5210bd656924867a80a9b451793c86fda5122ad4d0f232a8a4eaf4bae16b21a559516920aaab2f48d27553250ca468652364a1f67a851092a69aa5) (br 109 (k 7 16 0x1071ed0e8b24eb589b2cc8722e0eab93c5e94216c4f5495c43a0e5f10e4d81bd0e3d9363c964475689d1f49b5e8d52345116c7954966672ec22a9d3557226c8354976599fc21d224591a50abcbd9768f) (br 144 (k 7 11 0x52451542595455687d4267a2eaa2a1d296894d4a5756ea149e8a4a7b45569ba5516d21542a091a2ad834a54d5693728691ce494d25ba282a2a1c3e93aab4a5a31508e708452b48d276b24b44e9bf594494b42d4d2d7434b6d22ad9551446b86921e48d2acb354c94689669e8b3275ba4b56551542d5) (br 158 (k 6 12 0x294b92ccaf2a423cae83aac92a5a94885d3d7b91a5687129bd88e56509b2a72918cc92ab2b1a12411525592d4a52b48d0e4f2724b525a794b63cb3c2cbb4de8a11d4fb19e42ae3e95945536465d) (br 165 (k 8 17 0x2bc6f09c5795241b1c1bc8e7f19c9b98e5388d298a726c6f338a719d6342efe1fc8b19c9b29eae22c6fa189b0beab6f9e45595e508ce1fd4e4d8672ac572bcd61714323aaea38ad374b90de41a84ae3398e2854e2511a5293a5593626d4e332026e8622aca7ca4e1a48ab3854d369296897a4106b2b8a719cc73791f4968e4f18e60e4ea3a86a0a7217a559c2799192755d7731ca79597463cb655a1624a95ddd8f60d0bbf94763d8342cb3dfcce22c432bc4f59cc70af558d65328e67b59234ac91c9ca759e86172a9244bd2ac95a85be87) (k 8 18 0x85cb5395ad2349d290bd448bd4a48e9c9c214a53dd433abc8341f065d54915c95ddf3e58d7b5ad4342ece4dc93d0d0b22a29eea31d072b4385d9375321c439576324a9ca5b0b2ea15cac2e14abd18c95ca4ab53d393848597520e5687128bdc2c3b12c8fa12ab26ca196cbb198bb50d154e49ca52d10c468a7259534928ca8a94abd1298ab1a7ea13492089cb7d2b257431c36316d0b216a3a1c9e3365dc9c93c5422b7552463a0d0f2b2172d2e88d29ea525a94a4e2a4ab95a1cd759))))))
(br 87
(br 83 (k 5 7 0x41896671fc8708f419664b52350c2c418b6318febb) (br 71 (k 7 17 0x4548b7953450a1d6348490a2654d6360c9aaa691dde4e2c6bda2727a39214546e12566cfd53547b1c9d130a743438b14f51321e0eab2c699815d47b1a86918872741d564b14d2cf024867231e2a2c6b9dde4e8b10a8a963484f218d424687955c8d3390edb28651d1328e8ad0ef2a693f5ad779094728e1fe0d7793a0ebb0a1ce64a80a5a9189ece6421b63590f2d48cb130a2b0b) (k 8 16 0x55c652d4215155494cae2f87e83a24a5143244ae83a841762b1124891a29cded6bfa4e14c5b2358e4dc4b58c5b2ae0e83091284d61da166705315a448ca59a35b62361635817ab2a2a3094c3f54a25561ac3b20c858c74307f6b06149cd61da1667508db0ec5b2ad0b50d6b488912ac5b83a1c16a449ba5721d2220d5636c4b2ecab4694a7f1696ac6159c4b2b88e639211426b1e4b116687a18a12cc2e24e43d0efe0d6870dc1848d9bdacc71f8470a1a5ad64dec657d6b89806a195ca5b06b9a26a1c9d47ab9134a5231628990f475de0e8b)))
(br 80
(br 83 (k 6 13 0x2464a576b5a5685b344a44b42d2b339074b086a3d070f683a0d762469ab1ea39ed0718d4b2d8949ec4b5ad2b33c4c4788f20c2beac9621535b4a4f2111548cb92d886838f687) (br 67 (k 8 14 0x12b10a4304c95aa43daf4b1a56a596ba3a4e42d2358c85d2c37e47271f83ba194750d2b3d96b5ed4358e0e4f4dc48ece938a3ccd234acfd3d9673f45490a2b959309eed66bd231ee860b24e8d77562c56d2491a575f28e576f93351d2948e0e8b29e90a86485299b929c3a0e53d3322645d9da7266a786ba5c9d079184152d8b20d07c189193641decbd88ab19ac5ec468b52d6b136b581e8e107474de16672c285a9a2ef4b42d336f9fa57c66a430b52e8629ea0a8b2328f634dd432f691cce0e53d375dccf91a239732350c6aa0cf65b) (k 7 12 0x4dc7e4dd473dd34a38ae96ca4bd1d44189ba86cd36c6e242ab0f68b20c9b2b8459ecb350c8e24266ac2df19b43a383ad252d08ad4d6348d3685b347933845ac6db13348d634db360e6f1a280a52267072a6c1aef2751c2ba8e678982b97747234d5aae8a99c44d23559365da57279087b09e9b4ac94aec4d8d6676696f21abb1232b93c94a47074adb68f)))
(br 94
(br 128 (k 6 13 0x14b2ee4e94d5494855116aa1e927b294b6914a66a4f2d09cac4db928ea5294420e4a3aa6a94a5a5b0875388923d6223c89112834e95a5299450c7b13c5b4396252aac2448958a5ab5) (br 148 (k 6 15 0x37d045a447569665394a2b4b329ca5aa8a486aaa688f444cb444d574d9225996c569664494e529943f9134ad0eab115568e22b51e44889539522454a7908f569125994edd) (k 8 20 0x29244c95454f45264b2342ca49a93442d92359125792ac23ead1f4b11d522529e4328ea8914b490ad0d51f5553652aa64a5ad04089a38f2a6d643c8d351087539564dd2456956a992b84449ba70ab24ad5350c13d3d3354b36ea6b5a668fa874711f52543a28db70c8c419570b92ce442889a9d1210aa758966568dd1944e4fa2521536969254ecd42ccab127539e4a52a682564a9a888736e7219ad4b02168d34151692aa95921cdb112a4c4d5a52479545396890b6ec545b4a50814d93a24b869250512505521626dc951f1b69ea87279cc34244795695238891275a2fd)))
(br 143
(k 8 16 0xdf106528df2acbe4d95c13c9c4ea6e22cde4705f22caba6c832b88b238db2962b9b68b10a41aac9b939fc2868b1be27d8c9e9368994a430529368b64c4337d0a118d3472b82c6a6b1a86cdaad2b93a3c26cab3f8b92cc8664cb5d8d4b156b3a4e53156a5d0c7b278569a259a149b05cdf4588d1946f2ac831896364cdf18f48d0ba58df99ac76769c52d735bd63c1b4ebbc9c4cd63b58f7371f848e8e99b7c85a6ea5d0c7b2da1c0ea4491e48906872527e9e4a6c855a1c29b5a8cda6d4b5992117241a1d3a29aad2456220c7b2cc9b5494ac7)
(br 150
(k 8 19 0x44a9c8d2e44daccb51b666a9446992a91619ea4289aac458964d88f5d937859b669c26d4e83d7d532bf2318eb3c2d29d589b18ea52862ed0b23a9cb3c785395c3a9c294a9b4757eae6914a538a548852c95013751e2ad1262c4fec6158870b10e47b6c47cac4e94abb3481c2969236cda68a4229d52152529f5432d45390e4714a8f27a66a4253952b3348545294e4887d404dd478a944d162ccbb176a711aa9294b53488c5992250c7d2cd4e5494a1f46b15f4d95653acd43268c41f5363454a26cc75484eaccb52ec8f2c28498e4daa43791e63a94d23f04199361424c7549225d83d8fa68a1cdf1fd5613a4190f0b1123eaacbb53925195152438b21689a47790cb672ae6fb57554d92136d665b1214e64a32a7a4e529224fa10eb3274bb1234a642a76e8a7295a285)
(br 171
(k 7 16 0xae7f19c18d5a4d9625994a8f1624d95f648f2a70cdaf7470fc4f513559764d93542562529155a95c92a2a94c1d1e24f474a4ce16a5763c1f4ae59ddcfe13c7b26c3c99c7f53a1423894abe85539be5b)
(br 164 (br 45 (k 5 11 0xfe5c97659a348b2c49d0bb83a6c4da9c90a4a224b3164f64852953879375532362a85) (br 38 (k 6 10 0x94abe70a6c3f55a5999a8f15ab111a5aa941fd1a3c98e4d992a911e44a9ca6a4a9e8b394a1a29d2b84a2a85) (br 31 (k 6 10 0x26cbb11a44a2cb11628f29a6dabe536a691a169d11a648f2a911e8398e9ba944a5394d509436da18f0d164b33d9134862a23e5685) (br 24 (k 6 13 0x194710b254992ad22453b74d115992aca8a885a56a72ec8b1669b2a4a5a6853c9513203234aebe2e5c22965269) (br 17 (k 7 13 0xa70ca3888f2755a599725494e8714a649ba5ad341fd5a589365a95253972e108d569165c9665294e54ca4116675bc5124343212b35688aab46b2cca72c9c5389155b4a7868478b2ad2d44da8a84acc9d29dba5c4a94a5a285) (br 10 (k 7 13 0xb30dd70a7a90a1294a9c94c5447cac5da2a52e8242d4e95848d655650bcaa1c2a64a86a42e125691d7c59d55569725995252ca7561c2a6d55670f74310e470b14da966dc34b3c789390e8f41cdf2a410c8b43a52a69ec94a9b15136a5a9ee669) (k 8 18 0x5dc8aa4286c8d5f213531665595252ca4b3c2c48515bc915a1ace425214561a59e3c48d655650b217a7439254252142dc214f2b20e53c8ebe11e4daaa86ab4b92cca92965224651f2a53a1caaa42b3a862396b869674d2429a97292a1ae124a95d7f1e690515bd594794d6fa0ea18b343543b69295362a0de9d2a49b294f642c9b52d4e21aa19667b21aa1db489a9715166a742dcc4a45493a9594f2511e35967c509b53adb9519246d944e91b552da95d14aa21c6319b295362a15253ca55f144e11a86f144c91e48a528b35a9291ba46c5431d078a93c43a9c47cad0a07))))))) (k 5 10 0x24f391475364ab08719e9a3214550d121869bb09)))))))))
(br 136
(br 93 (k 7 15 0xb9514e123c5e9775a4f282962253093f54d5690aa50b9ac8d69ea0a588a4d0e9abb86394eabd36567b26e538a73787e18b2123b3d2c68e4f51d4b71e1294aa4b590bd489a33d36d0517aa6a0ab1a9892d0ed637d570ff2715a41b1c56a9e5618aaa95a5317258942df2de3f50e96dd2929ba8a54d739387d4b5594869e49cc712755cc7c1c8505a195514c638fcb594f433f69715127c1a8e9ca5a9ea0b07) (br 111 (k 8 17 0x26f7b0872f68f8b0b12fc5fca525476f75329e438b3a3858c9c93a8e571ab378ae2f91f07a9aaca2a82b1a7290dac8489f5ac8763c13aae6390f830874725393448b92f889bb863a2c9f2ac9b528bf27c4719cc759894a4f094849d4e5bb4b17765cc7a596b66d4ba782e68eab5c56b54e3a53d0793c8c29e21cc58ec8c9ed34a53768e48d39bb94b63ace3325ea83479685095eaf0b0bf9bb0e9398e588c74dd275669a2e49d27aa52fcb16e9592fd218aa472b) (br 99 (k 8 18 0x22a96a4a2cd3d2c505a985c8f658a1c58c9ce191ac616647d4d431589e9634358c7651d7741c2cea62ce867b2d86e9125990647a86a39ecd77b047ab37b6aea65ee86b189624a909634348d176b2a623c7ba3963b592753e469b143a68ad2f4a529dba5ae2a5af3623eee5dd155e49d58ea691cac51e4a8c94396a722cd4d375398f96f5c545385675ae4650d63959435ad159bc2c8f966578563584b26d8f54c5342c2bbf8aa96635e4cce48d675551fb583c8de9d545631ccb329c46abe874b) (br 87 (br 165 (k 7 14 0xdb26e8529c2ba6e9383e97e574294e01d5c9b94eab8ad93d0ca1890a336b9ba4e15c2ba1527ab8fc17a3f2bafea1a8e938b34394e4928e938ab4394e49d375ad5717c6327ccfaaea196d5a5316b1e4aea3a469386d2cd0e538938ae43a2ca196cabad6db569742c4d6258b36d9472cd2350c4fb6d0b5699cbba52345614962a21d194e5714a4a16e9664a646d5) (br 133 (k 5 8 0x10f43286bbdfc2b94e56d5c43a463f10a8a96651e466714a91b54529668a947a1a468f) (k 7 20 0x5288f83dec05d296f66b1fc83429aa47b575314aa6a2b63083c755328f27bd953d5c8c06bc990ea6a191d49543107a1c8ef64951f2428acdec656567414b16ac9bd8d4348c576b10a6a9fa2250717e83b5556568ec24eabb1a46218e64b16c62d0e478438af7b20f8ba3aee4dd1f28e2bace4550e83d0ed659c5749cbdb668396747b374791a2ca993733953b591e91b6ca7))) (k 7 17 0xad5547b32eaaa528facc1c4fe4f90aa541c539365ec5b52d6333a121233791f2721ca72968a966b199c538b33390c50e465b4e84ed2c91cac93b6ce649d4124f2b4a4969454ec8ca53c895ae4d50ab939234394ea91394eb44fe2c64ea5a8494aa92c4d14285cc8cb32949cc548aa8e9196652aa51622ca5274b327254c5522fd)))))
(br 126
(br 104 (k 7 13 0x5799c4795ec729c92a4e15e54aacdba9ad64b527a1927b185cd1d0554e670726ca49729c855abcbd24e9fa6aa1a0a3a11ea1a7f495051f4ce0b1515eb2a5a3a9565e8bd28e8ec7d2d9c8b94e6a24b60323) (br 128 (k 6 11 0x142a4cad331732d46499a4abb8df94894a5777a0933a6a9493927a9ad62bd2525292dad534b6664b53951d534d5335ae87071079998ea1acc57857b6d6b4ad4ba79162537b15eab52e4f23) (k 8 17 0x57a549d2948515e47495429f49393f4b69a2da52c9d3f4ae82505338ea843ea8252893a5b4d505426927e5994a27b5118539589c452942a0a2a7916a5e91d2cca558a04294b3a0a7e8fa5696a3a23b072cca558a4493a5a9ea721f4b322c792bd3fa0896a73070faa5a3aa44b53d28f27a6a3a1a4b128eaca3a93c7cb5a569313a4898e54af672b9127669be5d97a4fcaf1413c9579f95e96d3c628fa3095a525424b6834512da9a46a5c9c48a975954aa22f4a124451559458f29f93396aa4294bd256e2b0aa2c72ed732924e949334a70a2d47f244a92bc67172c72562da8ea5956a79f858a96d215593a3e94a853d464b5232b12528f8bb96926b9a696b0dba0a6b2724ea3a7e99c6493ac71d13f5a93da197289a672d4a60e25a9ad0d3352d2947d6709)))
(br 106
(k 8 18 0xc92145cc652124e454a52cd078c8815ca85012423744d51d48e42d13c8275156ea1a374612ada248c86b220eacb4682375231b7159c842a5515294ad08f29d232ce428aa842946d20da2911e65213a94b7507454a515729d3749e2a598b583a863216aa134491a0e9180abc0ea7f8c8ad2864264907295150794b4d61d8b621d1620ca1559b72922a59ce45094e59c6420ca78aa4619d672157aa47b23e969591e4b52a450a46429c907224b322a83966a18c8891b493c8cdd41d9222b1915296ca53910e59c7d7225290a8602df0794a912134536b254a53215b5423e8712d435a16288db59885174733d8db8384552a8410f1541ca5509e436c9f26a5929aa9508a147e8238a26322548fc94a0c642cca98c8674b54b4ae5262d1d90adaa1648810f24ea8490a4e91a0e40abe02cd)
(br 111
(br 80 (br 51 (k 7 17 0x4ac91c1da765ca9a1767247272528cd1c8aa562533759c8cc1ed69198b5ae8e85d248394ba3a4659e17c72964dd672870724ed658d4ba394749e4659e17b90ddb3a4e60d2383eac83923939294668e1159bace83dad23316b5d1d0ba4e749094b939212e64695e3c44d3648e5685cb4465094069a48cdd4550e4260b65216bd) (k 8 20 0xcdaf77751ca5a66b1a86958138f74d294dd4557f28e499174348c29556399364585e4e6f25626c2748d43938fc25abe12c4e3986b038bdb169b22c91aacde50cab48c7f070cda3b7eaf88348c418f691d1d3741cde470de1f84e24659d1c8eab94709c6f8393c1ed23a38831cc8b1eeee49849d4d779b88b2ac9383895a87575dc9099b4712155a57274795c3988366d53107470d647d5c8e29b2b50d4b54c84ac6a9cdd7748c6e94a91d1cae455294cd2383a7c238ae1bafc448b5ccd2750cab83885274916e89499a96b25515043ca5b212c4b9919192b4854862a87)) (br 94 (k 5 9 0x10279245514b5532913a9c90754c64545398ca0ab1) (br 73 (k 6 11 0x57d232c62c454a1c6731d176b0bf4592c5b02b8cf53bd916919ec5ad8f3390e9b0dd5368652a2aa7a470b) (br 66 (k 6 10 0xc52d456a42488f24095309464448e24892d2563dd248fa5b299189f2ca8fab49d2fdba5447112a66a049183b242ce422b4c5849072ce32b1) (br 143 (k 7 16 0x15259c24b14645495a5ab24b94a49b06e936ad2a4b3848dd8c92d58d09648a9454b39082ce428b425624d152649224a459c2519326822acc5334b52a4b390962151721e4b548d626488f2cc9b10e8b3488c2ce125ca52648b39088720c9b2ccd2312c294a325496164929294c5334b546499aa4c9a08ab2ccb52a6422ac7b26cdd294b3588fc54972375231ed622b536599535dc7b2cd1548d565b) (k 8 18 0xad2a4b94549ca2a90a134d24a95a475f24a90a1280a2b054a458529545726696a8ca4217e3cae4b58089b2fcab648aba6f611669b31d522a69b25284a823890290a02bb22a91cad0b3486296aa916b0109b5497e55b24a08a21a4e24e529a893d2fe02b90a9194850925685c045352395a16c9118629026ec251925284a72b8ae52116b0110b48cd62ee8662b246209f1fe8699aec7b26cab2832b17655d4d232ae91c2c7f2d09b2fcbb2cc91a16ab969225b))))))
(br 131
(br 93
(k 7 13 0x1074757c9b28e84a5293a3c5f0bda3a7c27c8b4291eaf3069e99aa6a8a828a116c58aa2a4a14af8e8d18a88f29e4e4f4cd25a4295f1da3d0c2bc858ea036b10a39889a15054f8f6534c9274a390a57a5a6117ab5da48d49d1e63a7b33)
(br 87
(k 7 13 0x8f4723d7710e238ba4782d59a9f1066e84950a1c930ce0fd1622d2643a14531a2a09625488570a125d0670de8e8ab4ebb97743a3cd622c976b01fdecd64f8c64590e1848504fa716ba3efcc1a463f17ba9ddd4d109a1a1d1eab)
(br 99 (k 6 13 0x4dd7748d331a248c47d4d5fa4ae648d5f968a71c258aee8f0ce47a6d7a50d535dc9ba6cb626c5b4b4d77b123969268b13626d7b8b0a9454cda4893b98e134529429154a57b6b) (br 90 (k 6 12 0x2a699a269199c3722c2852d55c8f458e78b17a479532af4733882962852b46727a8f45dec48d1e27c9345daca793e27d19386c6b9ad62e44327ea691b6cab) (br 102 (br 181 (k 5 7 0x284a71635099d5714a852925393e431294d9b6bd) (br 109 (k 5 8 0x2cc9b2263392d19e46476c639a3c5493648c8f5090a59a1c9f) (br 197 (k 4 6 0xa721c286a6b1a6c4d8d64396c73) (br 189 (k 7 20 0xce13d0e4d8a1b068715c671b8bd0fd1e0bc37539ec1308d539224392d49d534cd36230673d9664186c3314c339525989b5393e2b17a1475390e673d90c53833886bd215363b11e339aca3a0a8ea2a91a667313628e7b538a3aee7b438d65b) (k 4 7 0x24e9bd8d1348d3314e5b))))) (k 4 6 0x13d2acdb1cc4b6269393394a1ca7))))))
(br 86 (br 146 (k 6 12 0x1214a4909125496349404bd10ea6a0a1528b5ac3b11edb42da236e5227491aa527808914e521112a970abc4dcc79f89d485292c5ba8a94abb) (br 156 (k 7 13 0x13f2cc4548516e924ad6b51d2342e3e5eb1c448c749e3e4dcabd1c8499d2731d0a8088fd5d3749d26b511ea1aae28f5719d435fe96a98dd4552321ed61d8e122ad1405b620323534892cd1585abc5e95e212852bcbd6e9212e62abb) (br 171 (k 6 11 0x2cc28505549c252e1280a164850145527a1abc535124853d4d5ba1572159a0a8aa02b52022c4b94069abb) (br 176 (k 6 9 0x1492d48485b20e3eb290ac7142bb152a094e8aabc51c8726f0b52d5e285475d8ab4ad6a1925ac7c852bd8f43) (k 8 20 0x424bd31caf24ea38bd6395e5da3c284bd5d91f2f58e7b1210a9858b63da56a5c7c90a14bd6395628463a6e8ac2d8b52d2b2ad6a57d094dcaf94718f23bdb168b0ec53a8e9ba2b0b57890b75694fca524263abea9973155dd0c52d0b639214556a5d9094055e2428ac2d7b1ec90aecaba1e4c6d9561925c9c2b52bd0933976424af2ec70a12b54551e17ac73d83c92152e3e4297ac711585b16a5a5655ad45ed8b458764f616af1212c52b415356ea7e2f94a8aaee8789068a531f214bd6394342c80b6d5e29b2731d76385015adfc535298f97a12124515a1b4e47a2c3b42cdb5793a2bd65115a191ea12f576424e12e449b25015add4d3b7eaf9216ead2528c72d646344a12e62a17a42b1c84abcbb2d51518eb4c869b6b))))) (k 8 16 0x790a5668f2731c26d1fc29d625e9365994a11ea72cc599c2c914e4391a47ac494a959a8517aaba3e348b126c48592469bab32f4a51295994acd42a4449a2a969224d94a8b05894a856892264a029d14a2427b19d066491aa908f29e7e4b44e8fa378fe53a14f62144697a9b29c9d17a489ecb16e8bd234d14849d2162a52aec63a4e1c268cdc3eb1c6891a8729ed6232709a2329ba5f95d2729eae1394a91253b84b1346862ec455233c94d6e95c5ed63afad62368e8722a85916c729c2aef65dc9d1e12a4699a62b8470c849134455af65d9016da3ca61224692a6698ae146446966a90f22d90655a2a23ca9918b16eb44ba126489ac3b22a919670b162db06ea7a46d1c876da3cceaf))))))))
(br 133
(br 142
(br 111 (k 6 14 0x2934f46d1f4b8b191a2b3922b4129453d2d47d2e1733d5292d47dbb09165a7a06a4a5aa1c84225253758e2e4a54b58a29e91aa73d4b5255fc4519) (k 8 16 0x5cb54b152541484e109ca2ab9465216a9c2af0ad2655e4849d58b444b879245394f4d12469f96653d3d4bc84b957b143031146d3962933093242e4b1576124fc99708b13849d162d113da4a3e968f6b9172c99c89cc7d6540caf2155a179524b9a1c8d1912ea8a8a90cf49ea328f92345687390d14e4b9a1cb44e5155172633915b592d4e5b32bc73a1cde225952d0b943ac622ca70ac854e55f43554c096388acb3d8d891966b4ce49d1934592b1c4fe12909c223ea31ec859c84c95f736049c99270d94aacb6364650392850c649cb25216ab346399231c709725f98a669228aa66722b4c53751e5288925cb3454ad36ca537546212589c29ca82c52e4c74b4c98d8a12c4c9485aab5))
(br 132
(br 96 (k 8 17 0x282a28a4b0b9560d4d18f5f12eab0855291e879e8b5504c99cc7c638af2ae3f371722be7b351473194347854a3e9a514b0a3e2ae7a4f46f2ad8b65297499f8b3ab6baadac550d494f6823143355f3d9ac842aeee28f0e33aae0de4b0dc8753a6e3851f2ca52c458f2b18a6e9394dd21a488f293354ad39ab826ed6cb8c647cd51b4853750c5c5192128d566d88ba8cc729cb3258a536caba2ea32ccab1b664957632f89cb6d214f5011571f4dd3612e8d146a538451aad5e23e8ba568f142a5256634dd0f2d) (br 102 (k 7 14 0x47d170a59692d9fa7a9a93f8fa2e95896a3f3f23eb32335b9c92d4d5212969aa327a9aa7218b394853d1578ca7a9bcd50a214b92989cabca726aa32e93956d3f15e5994e85338a727a9ca6a52a8ce2464ada7f6d0db57e7f5729ca54c8aba4d652149ba84f71b12b4e52dad92b5a5124d4bf31eee2c4b92fe9a17f2d45c286832b46d4adf) (k 8 17 0x25d3f236a512c146a5a9622ab14a50a7cb31114e63e46e6e9a843c6d1190843a8e5aaf06f62962548b125ac59ca9a2c4c518b1f59451abe364f4c0ade9c9524bb1622272a6c7c9ca4295c445994aaf56b1c9c8b325d5a27cb38d89c92f1b2b58eb509f54a36889214b453c448fa42ad26f1b63b748895a56d8527d690a196a2e4f4c795a36a5628a348496b1ca72b5ba55b7c4e5465996a8d8b3579324e53f27eb4c7d3527256a232b4648891b2d638a525688a368fb1dbe27e8ca5696a0ac76eae45a93e4e5358d8972ce22db22e15ec5534dd51921465391432b4b5be0dd6fc85374e52b5693d2ef2b4e5371bec595f2d88afc45d1f9c88fad4a129c9d8d91b2b58e9694f2569ca5b5b15663ddc96b75bec9)))
(br 112
(br 96 (k 8 17 0x28ab2a9b491f495a82c53744d94e184973348d194ad3155e58551257493250a26ca5096af12eab1369bb6e3e2a454d446dd24c95ec94b6a922b47d3142f6fa6517a8f9e45699a5fb254192ce4b914956450eb2a498b4592a364951b9b95955d494de56524b91e673111416045fd24c94e4a6d664a496c210ea736cbf2f4928eaa32d5ba2d4a514b615c851a2495a8aabd24b94e58b2d26e2a288de5992645e95e96ce4a295e96d664a2b29cc96da25addb092b4dd174b57315) (br 102 (k 6 12 0x11254cb48ca4268a0a62862ab32d51ce4a694a0df1529497518793d915535234cc9448d5e4b9365293e142af6d9394fd4628cdb388bd27ca136cf6465331b) (br 90 (k 4 7 0x6498a8a947390c98ca5a80c6cad) (k 8 20 0x1214152508f3c9068d946bd2b468ae4bf1112833923e799093992a0a24aa396b1407943d9d835165a2be4280862d25652bd1f0de3c92ea39c8a5a434320a58a428f1525f98a6497a4d9623f16253a8629cb12f51e5d08f5498a5e94e531455b6468a8a926dba671c4a1a6e7b14552dbabba9a8a92ea324248e728aa664a1529cc95192be8ca4a58eceaccb457c863614b59e87234651f484a2c94a9a8e9282a50f4355519b397e90ab32d159a1a929ccac5c97a5497e57cde22c718a272a692ec72c4bd374c518b2151937564c52b32b486225699303))))
(br 102 (br 140 (k 8 14 0x55d1f18e59d648fae64de5a87146929be496b29b0a7455aa455321331b28d2513547d4280b56daaf31e54e3e1376aa366fcb4af47eb39f0a1b99218f86acb4a147c8d946aface54a0a8e3551b9fe2c4d4a58da4a6f850cd5254f539405aa4d49aa7ad5494dface0414b1b5798e598f65f91f51a4a2aaa1405aa31cb31155797ed523ea3a7a95a8d25ac9bf772f2aa893162a336c96abcbf6a95b51c89455be5063763) (br 128 (k 8 16 0x10545c96aca81bb68710359aaa50a6c92a7290abcb29425797a5055550d67aba074f2722872d4e5214952b45e8b9f17990aaa29b4392a725848bda53957464c868b95123a0a722872d45d2b14b255a539a2e2c95a0a9c9435564a11792aa46d29b215768b811579ea4a4dc57c952ba2ddc5e4c94e64a8b8a1958aece541918c990db496a7a496829f9435e541959414f6368b969665792a4c990d8c37ca359526287254fd414dd21819214dd4150860c953f41539504a34855f59) (k 8 16 0xaf2f5733928ab0963bc91f2f552132af594bd47e72506b32514a9a97aac8c19c8b956d2ba2cb496c144b582112549828aa8e4a8d94f29e51c546f5652d9cb445052330431ab2b39297250a0ac915260b32b485f91aa918a60a649c941b4ac429d8259b264a53d634aca286e31c96f210e62b06da51d7947cc0acc4c952c5b08a94fd2a5a41351b9aab650e7e969572463e32497565575de57610c7910c53189960e7f79286958af62db5421626492b3f0c52d52537c7b355523156d4c993819e93f4553946c8ac944c8a346b05a321))) (br 92 (br 167 (k 5 11 0x4ad1748c26ad59ca2e9ba466e9a3150df4b94e51d4391a6e14ec195c448ba4705) (k 8 20 0x19268d650536c4b58e4b5c76f9014558230aa4a071112b639aa6dc049c94ab5b068a870994e493639ba6d9a264849b1cdd36cbd3268a9b15746ca396a328a8b5c45154d50550501a2abc8ca72355756162280a0a8aa2e27a8aa3e9ca9291ad7114153f25a9aa7295a2f013268b9f30e9ba2e4f880a22c7354db344e623e96a2ac7374db354d122ac14389cb1cdd36cd1305154d949405193455e23e91a2b114d4aacb5053248ba6b01a2e548aa0a96a3646e6a9c92d415118f88d9aa8bc05395251544505a2e2c88992a0a3280a0ac292d415a24b4c19aa928a83265b014550513d54d6150e5a50cc136cdf91a3f11a2e048c95188a0a4e5178a92b09cc6e6e1bf3d91c45354542468ab1e7264c168b7715188a6a8ca0a4e62a13d525039ca6e616371145505a2db4535433565a88a0a8aa2e8ca36454d14666a4463f63)) (br 100 (k 0 0 0x0) (br 140 (k 0 0 0x0) (k 8 19 0x1254545f8892b58e1565faa4895258a6ac445a9826d9ab0129a1a3219e921404d10629674992b068225e7e534ab92e59a8f259c96b9b9854fe6a18b391a29cc946098a6894e43c863629d4725e4610e9bb462a153254d51505897ec518a7d28552284f2146c536ca12b56144c4492a469bd2455ee2a491b88a6a8aa0b392f28fac250d424554d928a94e67aa4c848da5a6396a5f9696ac068a26ea38fc688d192a431b27e9aa2a8dd5c4e5354551b43aaea317e225375a53988aa248d3747e924dca18aa6a8292556d1f1533d526424e5374d4b531cbf80d16ee48d350c1b493ac4a7325415150876096a629a253c8488a9252642508d580d16da4945a64b414fd1522b3546c18a9eaa642a8ad2a48ccad2a4b14bd354c7888c72d4bf3560345b1892a9288a428fa5a8a901285aac11aa8aa5abf1825496a56b1c92b46b2af))))))))
(br 109
(br 87
(br 141
(br 155 (k 6 15 0x4e4acc641aab291a58d154f385826884fd3ce1515835d97b1110e53e9a466e25e9c3411416692d7092d2e68b350c6439c31d) (k 8 20 0x5ad4d6cc9f69ca0a7b8f0bd5368288a7a4266b7729a1c25ead7775368294cfc478fa6e95a224a10b6afa3c270cc478ae1997c3b11e50aec529626b1426360840b049f598a16a842ac489b05a2304e14656a23b9512a8d11f3d66a5cc7b7e4f8a6a528e8af3f4cd23d393fcb891b34d14b99c27a92d2ca0dad1dbba4625c94a5a9ad7c86e3c5731faf28284a6a88a7b77ab941476667729a4b9652349eac64e69f772ee46e9d820a1bba8246b0566142598eec16a846a82c1182599196eb5572222dd4cd7a87))
(br 81
(k 8 16 0x157a99fc5316c7327b834ccabace5094952d1f23b16c189317c5b26ea64f6b77707316c4ed7afe136298be49d4d33d38fca5b36c5b06a9a678f05311a731825c9a28b27c8f472668fa7e29a61574c591fb5a66adce4733368e27e476c6b5d1d1f21333d3892ad74756cb3ccc494fd56c534ce8f3f28e99c7f2e19a9c8b339d1d1f0e733c392127c92a5296d1cd3ac73f28ea9ad6d3c7eae182449e48d1726897a99b74a3d6e4e672ee4f8c12735ba38a3b1e4fd14cd12160c2450dde9662d7766cc9aeed19a366ca65270f5313923f7731787a9efc9e94286e3c2f61b8321b5b93847a1a50d1e667722a184469aa446b699c9d3911f4cd5b93c55824448913910c91455aaa08d2c1688449c24ca34a166879594ab3757a87)
(br 71
(br 93 (k 5 13 0x56c1f52d929254cd132665b48582a6875235ba59d1c9984ebba5c226c13768e999dd11) (br 94 (k 5 11 0x4e529244a92c51105719c7748c879295a88b8416c933cb345058258a3313) (br 104 (k 5 10 0x484ab13b1d3840992067e99a5e4a7e942cd1422968ac1) (br 106 (k 5 9 0x404808ca5892e50b3410f2956582909628cc4d1d) (k 7 20 0xb1404264671dc874689d21cf20e6898c73f4cd234bc943c92f3913f2dac654e26ad82de0442e4c4590a10aab1a48d204ae52aa539142cd1332b81c272ab1a475294812b8dc18cae27a3842a7266d1c8aa72ada47773b8a9cfda71c3234cdbf65c91ddc198c62389d2e55c16c7518d1b4709cce28b235ac90d8d5b28a89ad71f11b3343b044ba1219c8760a3ab3)))))
(br 171 (br 137 (k 6 14 0x15f18c69294bda087f1dc9b19c97a99414692142562c114760a5299182ad172589a2305154fe42d51414164a27f415365a4b612fd) (br 173 (k 5 8 0x14f27f6b4b5832129be3c609aa7ea72304d596d1c5268e94a22d9b072728ea0a2b77) (br 177 (k 5 11 0x17757c3864a9a8d53f65b47141c5af222e92b3aaa9ea1b271932b87eb5d3c2ba0a3353f37) (k 8 18 0x4dc49cb3c7a8e1b83f9271fbbabe4df0e5b129385114263e9f829c7d6768e4f9311f51e8a70a129390c5264e25e7e49e6e56aecd5a6ed786ae4d3ebf9092129fcd8a0c9c92a4294d150910dd5b2759c79a32b293e4d9b24acbe3e8e28a849dc97af81b0732b955444ee5327acdebdc7bb825e4377a7d2c33b46c388fa7ea396fb65d8aaddc45b478f3475f1a3c78b3a3b361b99e9649c5cd1d5f0e192a4e86d4c7ea7e2c47d25435371597626a94d1492a1a8fd6462e4a9eddd0924a8fc9d4f12ea7cde978309cd4d77669532ee47d0da994cc7b06a3aee8b68e4e5053721b5370893b04225834b444fd84a9f7b1af2cc270dc77a394d51d15bb94510d9298256b85090fea77324ab39594263e3866e29f29293212ee3ea9e53eab252b284c7e976b)))) (br 181 (k 8 18 0x1631365d97c26cae8b1ac6311d4586635926470353e8c6358d511c6b50aaab38a595c6bbf95b52e2226cab11c930bbbb97ea6971365d95616a5d95d163184e22c8f471fc8ea429c870ab337a994533509a5a265de3e770a2a2c3711c6324c9f2f2999ac8aa3b55093bbc7e6e2aaa7d2d1f29699cdd0e14b3e8d76514f3ee05492935547e8e22c9327c371564697e8713e43d1ece531368f8d5214d62b8fe4dd4b47cee0d68fcdc8759ca6170474b8fe3b85aa7c5f92e873587713e6b298dd56d4d03c5727c974d9374fd1f4999ca5a7e3192647470a8a8ee3c498c6458932c51d33e9c9f9b93752d3369d0e1a4332c49f474609847ea73690cf532e68e3f) (br 191 (k 8 19 0x1a724c66d23a5a2699ab648d5f47c6ad2d130fdc7ccece52f8e2976753f6ed389ca9a6ad2d674754f111a5c9d1f24693a9f5bbba1ca5ab648ece56c8fa2691d9dd7cdb4ecb94f0b52ed163f8e74b47d3fbb95d53266d9b064371e21a84d2d5b54cadb26c1a472747eee7724a4dab663ec614ca5ac699a1ece11a6ad2d134cd5b6fd8358c4e52cb1ccd136cd2356c5fb363e8d6a98fe4d927672b93f54c87d3852d3356d2f8f60da74ff2e21f0e670386829ed8c6ad2f1ed394b60d7b44d3348d5b0d64d9276733b2e1ccbb2ac9359c4eaf8fd021d0535b1af699ab72775d7371db724f4b53cb28ae59e828ec8d5f69d0e3f) (k 8 15 0x29e444d5a5a6689ab7670c14395b54f5ec192221cfd54d7b4724ccba963f583494bda39dc5f9a214a46e144d6099a3856b270d54e511b38ee48d5360c88e3dbf15b43e1e4e1833913f4d0ca48b5444d455656332c968e0d5a3d35256cd11cb9494d4aacf56728f374fc9c9a39bb0e9f9a31ac933b649967374fd2e35737b38b34fe8f530e1123096089cac693b5572305a2494fd5eccc21d82485aa34515929fb130e64392e8ea2623a89d1f0e4353393c8f4e29ac1202d52b6a9ce4a9c9447527a3ace4dd676adbf68ea61c284d9d8799953899052cf4db1e9f7667)))))))
(br 102
(br 93 (k 8 18 0x82ce50926427c7b4b87e2b91e3f913234b9414792d4ef572ae45e4a23cb3839fa28c8f20cb9314ee27c8f118406aa37ace35a0cb9314b31887f27c8f2647e314b923cb3268608f246ac49d264b623cb33150b4926e93ad6a5883946771bc8f0eea7946978d87b48499294554f652ca50160895a3a94c2494c6dfaa124e8b84e902a12547d3b8952b8be59895ddc231cc5f44d1e304794fcfebd0b923c42a6b5712e3ba6f614e582183411653948519385019282fa5c7729f174de3628f8b53d2718284a329fc4c8cc6e0f2d) (br 89 (k 7 15 0x44af5494b493808a3355075c9075889d2245e90e8fa6d826f55c51d3741e5a1fc9fab891464b142a3e49a3424a69a4885ab9014251911a43aa65a55d269714b48d638391b8b8b1c6c44a8c4a4455190c370fd41ec6a49cc93438a5c1d572af173f86aa422c9bc63236872c4934b90946d3ea11425490784a42b5) (br 79 (k 6 12 0x4b942a90993f50748d8a4d92a35542b52744a519404a16aa361cc9b5244ca860e51ae45a8b53386e21942146e12652eb1) (br 75 (k 6 10 0x850f63790ea12ae3f542b12a4b50c55548f2849b58893284b15483e912479a47722e4d8c543932a160842a5ac507326c5e41a856aa3) (br 73 (k 4 8 0xfd4944553f378ce478ad9cc3794b273b90ea3) (k 8 18 0x1dc11a3cb04713ba722f64a7e90a1be3e4f23e3597c5897a5aa2e0b23eaf51f3799c25a9aa524dc1d42163073e98a8f881234852391b4555b8b823a3e629bc4d9824492239a84b53b82f4fa2398aa4a3e6f33a8c3d83eaf51f3387b23e673b8e658d5317a6096b0707d3152d47e4e3999c5de3e6288fd4d7f5dd6f51d834ae4e2f4e64d9dd468314258d2b4cc8e314304961ea862e2f437c7c5f33850d2e0e284ee07b6094640932a1117509bc792a44ca0eb9132b54d90719c6f1d49909591c279383f3b97352e0ea3419fc8f8fe5047b5e8ce41c7b1e47f2855226572096a0cd26a8f64b4fd47d1a1947b3544550b0446a9437942b921420c5b194b93494220cf6bd51a1c07b27b0542528e6339521bcbd285620de1a51f46844a1d42c11424091aa90509349d1d4d2a984393682bd0ce4760e3bac5468f))))))
(br 96
(br 89
(k 6 13 0x1171fc5f19c8f9425569e2855994a1c28636908b0a0e4565d5350652215174e52911f1bab96356d21a491763d474fd3354e5a4a55352d1b88a3f09)
(br 95
(k 8 16 0x4bd3c3db4f270d2a08ae589563708b2ac7e298ce3d92c549565512e5597cb584325c9916cad3d888c9cce87252a083daae1f9f5421f65a2fa922d6a14b50f1308325c875165243602939274b52b4a612a5084a648d2d4a5274ee2a455ab446a2a992762211aa92d4a52765a10e549ec438fc2b50ae4292530591f552529ec674288b21cad2aca51f8ad16a5694a55a149a292269ec3fb987b19cb62947f25cabab8ab2e4b52943d8ce9707f731725a94a4bd5cee2348b07b2355a97172992ae222a4a52ae5ae1)
(br 93
(k 8 18 0x2ef1307e158a6518f72724a8da27070a10de9e95a6717172529562954228d070a52c4f6aba0e51d6c9baaf2b1422454649537abd4d33938a11c25caa6ab2c4962aca533ea1899dc838ee5f0589ec2fa8ca541e4e374c50a5a7a4e4ca86120c542a222b4d34f67c968b78b0f651c9c5f7092d5255741e269722e9b88db843f1b8be259375c93549465d3352cee1f895c471ea32efa703fadacebda660fe977f939bc4255ba392283a2e8d92b23695b8491bb97725d072f85e9f45f244bb8bda392e2acdd274eee129250c36268f)
(br 85 (br 75 (k 6 12 0x11e83d5cab93444c91ab96ca31535948d1dd362f89a2d90f490e144d1e839472d20e5192215dc247843b149b2261311) (k 8 18 0xbbc1c83ad7bf10683aceab8fc839070ad6bbb8dd8f2ae51a47170528d5294ea41a8c3714a7086e91a2e4e1c291a2c5b25841d5babad68b64cab8568396e265ad5745d367709b8b9472e51707e8b8569b44cee4f15741d2344d6b458b60ac832ae3f1225c844d2325915364194b5ad573b9492852d55c77388b7073f95c4452d83a2e2268b13c5b11641a8cee5f11a2b8459dcbd04fa09aa3fbf8772f4b38fc7fb59275ad2944da748d252265b08d91a26b59fe0e2f52d47c2da3496a3e52b5546870d5438ee1ab4b4fc5cd4c91a2c5b838a620e3bd05532c443a2e3bb55466f1475dd1f48c5f41c77146877083fb85364b5394a53f54d1f14143cae12129ab97a8f917470a556d2345b2648cb67725291a5b07356b1a1e268f)) (br 75 (k 7 17 0x11d3c3e90727154a78a193a444897c1a542047114b41d87511a864e8725a1f6223bb84118be3b90ea50a5175525a884a5a5a94a231c2afa528beaca4e3c86a5a478fb810f651dcc70d948bd5cd2404dd22ea54b470a8c86ad4ee2263e9ec8d21294a94b54283d91a47ab43e93a3d902a92c50988863052ca4a9424632baee4262e7b1bc44cf651a1d429b) (br 71 (k 6 14 0x41a8d29096d8e8e839358b8becfaee5048d438ee56d53117230cc792346f4db842154258a725488d2c475204a51ba50aa53951c24458fe3391b13) (br 69 (k 7 13 0x7715d412c445e228fb4e67079438ce158ff6b07923525438939c32357d4b4dd63379233fc1c4a4992e71356cee33d5c1aa8726d7758d72296449842b10f392a6122cf8f55d7751c8ba8e17eee45c3f37d6ca3a52ade2c88aaeade0c34a2241d436323f3393888a0ec559c7d435c2a3) (br 67 (k 8 15 0x1a4611fd9b5dd410fe570f2505652790c8d2823700c214a527542329ba2f6a3b56b5b275b4dc9e7b05c8fa224293a89879214dd548695c83da0c652746f5e99c509474a533938a15de120f377708a1cd86890650b027ec9caab84a5b291528ecd91fc194f95a6727143091525ea5a3cb84a5a091b21a7923e93a8e830a9274658495b4ce4ea13d888a5a50a3f27384a54692d2856353c4e6229694b4ce3f27295aaa3) (br 55 (k 7 14 0x7d5e9274256246c1ca7a6e8b9ec2e62248d4b4de3e968891628a9f49bab67b5e99c838bd137a9a471f338dc24ea5a46bd2660e338b9284f67f1422057218a3aca499222b9a3e9aa5a80a2ab93e92717345153939dc949730745c2e60f4f4d888a9a7ec9c1d64e4f185398492d2f49b1ddc2a32728492719d071ddc224f0715369e4e8b9459199c7b1fc19c7745e4ea32a68bc253683) (k 8 15 0x1875ac8648d6bbd96ba5d1ca3a6eb5affbf20eabd7cadaaeb5c5c838aed3b1ebb8d3b1e58caebd384d28b9024c85095c99c5cf67f0164ae19c1cfe3d87e5f0b94c8f611793a1289ac42f61ab52e4ee6707bbb8418fd5766d771392b58d330a1258a641a67278b82e22f2d47cbd2f9361063f2e51717c3da6cce838b9136e11394db16bbc24a9a425255568d1f2929ed6caba9a7ea4b4b4ce8e5fd6524a86a0ea4d4ca3e2c44525a5e0c9ea4b332a699afeb7aaf2bc783c942419235351ca497a50d2d5bbb8a14cc838bc9ceea3))))))))))
(br 90 (k 7 15 0x598b334c244f962911469184993250a5d235689f8d850c750583b8489a3a58889ad649e970722e3bc6e1241ca32642c541265429ebf4b352862a331b264ad70aec628a3142bb838ce4c91d4663656ae42f896a7a4e5c8e1284b9568732329ea95fabf14749e32272b98e8ab8996248a42d526c5052d45d4d5464e9ca3628ca14b51b2fdc2bd) (br 126 (k 7 14 0x4ba52107348f6a32757a2a4a14657e2c4d53152252c9c1524eaf64e9b0b16897e4ec7426d7a6a88392e8aaec9b2c4bd68c4c14aa14457627e2c54aa327cbf2cc911325894224c4d4a449eee59c44a154a5c52966bb6293709) (br 77 (k 0 0 0x0) (br 93 (br 136 (k 7 15 0x58a5c589dc7f2568da2e9ba0e15d1741e9e2b68a0ee5fd6c8bdec3f9ba8ab4eabd4c83d2e4eb91371c47d378ee4f91e17f371dc554f727a69272f87715a4ec9d1714256cddba485252aa50d3c94aa7b367c8d91e5f15babb4ebf946a5c9d2e2972b514cfcde2ae125629f5b3762e59848942c5384b117d2e54c316935b52e4e83c24bba0e5ae6e22aa341e4e2ce371d) (k 8 16 0x17ae1294b915523cc5265c28e8b1374c5605731dd2d848995c83150a5eb851d2e55b39094d3cb2c4d424cd8f8b81bdc252d9450a5e6e5ad7352d373b89bb854f25286c4cb9ab8a7a568ca6ee12e51d12f139689bb85135ec6cbb8a14769e9b939275774dd273b89f57d8f4b94747929504d14d51d2929eaca5ed1c94d5d3f12f278994f5dc516528491da3a7f13b98b923313475098d884ca535b58a5464a0a9a4bc9e9707121549626889ba2ea94e5454544ba2f491dc4dd532d15a23d52bd708428ee5ea5ae1938e1464992c50152a3b25)) (k 6 15 0x3753f2cc2c52647a5ca0c6c0ba450cc752ee9f19cb12648f2ad2e5251f59c445053f54e52939298dc1c49d6b4ae22bf))))))))
(br 139
(br 102
(br 141 (k 7 15 0x425390b3a7859d3d6f59d239ea869aa6e4857156539555251395895259c04e1b2a4c90a021754ce02bc98a95d15735553594a845369e5b4d1243090eebac05599e829576499677753d855364a56480cf656182accf5559a95ba1d5c909a27094a2b2aaa9b4f94cb4929c25c942123aa8ca5ace4a18089ea7215e9f776b4516aa9aa4b8966e52bd) (br 106 (k 5 8 0x119253575952d096afcd33ddec6b1195087b5950b6b08ad5e728ca5b2b) (br 111 (k 7 14 0x48c3da861ed461ed26b191e4b97724d63599774fd6cbb8be5dd0e5193348d19cfdac58d8b5dd1548d57b59666b1094d52116ba4acb37465422d892e2d3358d5b9684f94ab328cc92d50a19d5b324b321d269b2caa9839e7db362d634f91e1cc5f58d2e27cb16995b455472b) (k 8 19 0x4552107b61e4e49d21b1d6c84aec8acac385215f96b538d34d897454bd5d826d27a9aec99dad4310e4a52da6a2b2b51ce44f8a52a57e5391e12ca6a2b2b518a3146d32fcf6598b123ca3246b34d9430f2bd605651c2a1d24abacaa1daca6a2b2b1932d5dc9449cf61467bab93d48501a18a325c8f29e43a9c51b4ed614e4b91e699eef617aabac4a5292aaaaea1087478b1338f6abab6b32a699ab6b5a8c1ecb249555404faa74d8aca8aa7acb254b451c9cddd3492a5a94a02b3a7b574dc386529bd6d8309b49d57a9dec29f259ca6eaddacc5ccc48515424b1939572f69f435d846a8c8f2c49712712c873da9c21d4e5898c5390ed30849ec3d8fe4e29c7f0fcb1a7aee56c1))))
(br 112
(k 8 18 0x16abf495110835f96212708c874b54e7bbd8484fe7b18c67b5ab610a3a90ea918cb12d4ad087484793d962a74588747856cf645afd2e21d36c146c1a4a4a34b12f4496aa3ea1a7b25ab0a564da366f60a8cd11394951b5eca7dad3356d4320add0733d87325d3e82a4315688ad5f856932a511e8db758a242dd46c996481ec3fa787150cc993896bf29262c8426cee2b50a4957ab10662e50d3daee118964da8d82bb)
(br 132
(br 100 (k 5 10 0x1a660dcc375be56a36598b31dd6a10ab3698ab28583572b6a69832d) (k 8 17 0x4b8f42f294ad1062b8f64444392290a8556478bf4bb0458a6c445625faa6b328c2b67b2ad7e4d966b927c56d439089e589270dd434ac735faec6fa425d96a24d5a2ee2211abf21d2160b745692b46c10e9f458b75b6f95b1ac54c6d660b1adc455610e558a18da5ca52564ac9758eb6bbb7cb3518872944b16c572564389645ad68da8c8dacc4f52146aa658aad822cc912ad6a2946f2ac4deee4b12b48622b2a924acc128d3996d3c55c9d76c51118d85095aa50b3569272ce22b12d70a444bb46cb51578dac6b3bb8ad2cc56aec56ad69a2944cd368d956b322256aeed22946f95a88afc4cc874da36b3142548a94faec8d94ab56e92113ca30f6bf17e5994e8717e51a9451a7a95aac2ad475309597669a48a517c875cc55d5d0a52446b148988ac582d3))
(br 142 (k 5 9 0x2852d0a15252d5994a8ab4c64a32b511948692b2a5adf) (br 92 (k 7 14 0x8aa5a4ec44888a396b444cb14c90a3438e6c59624d8bb1153dafcc6a6a58a7aab26e4e2b72748d1bbb86e936a92445fd149d456dab18b12cc4451954a2a4eafc48b26b2df25a829428ca02b525a0a1519662855687b398b21cd1c9c95a6ea4ddc88a5add1ab4f58d7e28b112229ad244da9f2d49e7a2fc7921c96b449ca2296b76b2c1) (br 147 (br 67 (k 7 19 0x8b20c1dca63daac67094a42a120d826488b03db06b12b5163993b5b163d58b6ab2b6cfa872b5fb7c0f658af52d444aca847760a3c930f63494233a5c1ed829b063a1b263d91ea718a1ec5eaac9b60a8c58d7e0bd2848560a2a344a5cdb774362c6fc8d5640454796c7b7ec3d8d335bc80d3d779593348d36d3) (br 77 (k 6 11 0x2ae158f655b0448d63bf926559535cd333daaed317b58d8266cab69b7c258c611eb1162df256a654ef699aec68976a3) (br 62 (k 6 12 0x2f4d12a4484b160a2a3daec9724c609526fa8c6094649952a70ab28d826e8ab66e46d31825154f4ad4388a0268a32a5) (br 57 (k 3 6 0x2ec9325cd328cbf) (k 8 20 0xc117a6e9aa628ad314a160c442ad2b5f9aa5ec046ac64d10b1a9836318f6162c1324d10ba418d67f558bb2d4a94b8a52ac676984448560ac4a92d4bb5385b1ac8b1ecab5192691058b04a92d556698ab5d946498f6230f63196227a58b04c9345564b9a62c54e2ad4649854c44316234917635ca5193454a2d1825494a1eca55d858b04c92eca56f852a3c531ed2e6983f5f8dc8a8c63d858b04c934556698c12c4a92d4bb53845b047b2ad46498c10c13769294c445f9aa5ec05193454a4116a4f495559a6499212554e18a6f19ca75185dc44b5146c11aa5ec05193454a4b0c188a32809a228c62992855cd114b4588f669956bd24d2255052aad822adbe17a9694aab1dc9369880cacab5f97c458b656d5312c631ed76498936987b12c93518bb34cad8d33dafc3d8d6459a65a976a324d4a69))))) (k 6 11 0x244d5304a10b1698a12ed7a2b4a1609aa10e5197e58aa48916250d258b1112b5f9ab01162628a329d82d1)))))))
(br 145
(br 147
(br 85 (k 8 19 0x2152d47a0ec52f4b92fc6297e0aa5b53572d528eada86e5b7615f5b5dd6f17f532425f96343d5bb644c43abc972debbaa7abc98b15dc2c692aaaeeb78b1ada8fb92a621c9f9f26ef659c58ded775bcc5d1c21cde4497f41c7e57d6c1beb6bbadfab4594d10e508ee3849e21d5e5ed0c86c1e96c10d52158a5c97a5f8bb93658dec21c7fa1a0f4b112d3a2d82a9141578af5c93a25b41445296097a5f857c45394a58afd0e12e58a2152d649aa5ead424252d0d82284bd5692d2bca56a929a68a1a92b148622d308eb24b1444bd34c5ea5a88b050e445222f572444952d54adf) (br 165 (k 7 17 0xcd57a1cfd31c43b7e53d0c41866df14e57a8e8392e5f8444c56f9a38d1549710188a92c715a4ca0e60abd0e8b0df4394310f073555e15e874b9acbb98e9b15e458876f88b41d8e4d8fc579be4d98e23446962bf132a68cd83abc9b31d0e2bc9bbba8e4b01da2c4b64d0e4444b5392e4d91118b433555e570bd2d4c71cd4e334b66f90650d4d3f42c567a1c45074592e359366f) (br 77 (k 6 10 0x2f645b04fd44466c1d0d15a4e4794858253dfa48622376bdcf4cd83b1c47ab65e87e83926af16754d5b9c9390f75b60b1652622d3) (br 173 (br 45 (k 6 9 0x83b342f55a7e8cd83b1c5897219a8753b7c63a5c5398ed31114387ea3aee21c43d1e86dd8875de0eaf) (k 8 20 0x15e2befd77287472227e8c73f4aa31c7e33888955be83888a1adf2bd07b9a1c50cfd4b49337d07639424b9bc08d73545ab4cc735e97b4ccee42a5a4586719a6f90cc75cc3250fab22c73538c7498cd10a3b926c709d7721d2e17a1f911b9845b7d6f3f4c73ba1c6fa0289a7b770e6458eea1d1d7e14a8724c8f14a56b1da67b0b92d452b4d264b88b25c6351d7e578ac22c7337d0e1bc73538c6498c721d774b9a60c134efe7b0f6df24c635f8ec1cc8b539260c131d0e349c28b0ac7318c4599a935f90723d5e4b)) (k 8 16 0x5697375274c110f2d25a43a0c2147f668b399d82292e3b5f435bd530df6763a9c4458e9316763a66971494f68e49a66df222336ea28634d24bba8511608c1444d596afc60d5e6994e306875fb0e1bcbfa3c57c1ece162c724c2c53d63d0c43abc3f43b3050ed39bebfbd8c5c1c487166f94e62d7f43b99075eeee50ca708763e878bb798b12143b06c734c1827ed0d0e298876f8c13f4a934cdf3dafc24343c5abe8e1dc10f07b391ea3abcd32fe662e6b2b07430af2fd675968617f43a6ded6f12d5cc37ded65a18a72fe929ed1d33cd89e93d5d6e689d542fe86c3d45772aaa8dbf568b)))))
(br 112
(br 85 (k 6 14 0x20ec52f4b92fcbb88710e5765d4729d0750e9651d494b4bd41e261dd4716b57ddd7e4452d5de4217aa4c94a4ad3354e52158b046097ab5) (br 87 (k 8 13 0x56a0f4916483ca423acd314c18398e3f083a2c5bad907a5d1c31e36272425890719d43a59675dc41d334196c738d91141d77162a0d2c66c6cd61629946d0717e53972c11a2ad45a1c1f8ee5388b2fc5b1ad4ba388b46d9b296ada362d90645ac422d828da0f412371d4392c1837746cd618a63d0c5346d16478b3a8f4b11ebfd6c56d1e9b10db3c6cc6571074295a08d429331b14e8b26d8e2b56a5c8b15e91b2659a22d7e93) (k 7 14 0x12d2f4cd952a19531bcb11ed7a0fa5cc4e5a88b04b515222d62a594945411ea929cb9a4ce51f4c8b912c8b2d6a1d2c50ca94e6928fac52160894d3c8726c58af46299a90cb63609d549725a962a599b4919a58a96bd8389688ea1e87672eea9d2c96a8b0548622c717a96a222e4a725ca51dc22d5b111430ac3fb5af6ad8977312f2d6089924a90a2222c8312ee64ae5ac1548c12859a3056abf)))
(br 137 (k 8 14 0x1ab2d47caf15ebd20ea592d6a9a6ab19761d6741e5a86a3a494b50a7c3aeedf24aa2a5a66b0507a4896972a0b7cb541d4d292c1a8b243dad692a0e25a5ebf48fa5a5e99262c94d514b5795307a086294f252cf07a4b44354b96297a5f852e3e5ea5a6aaacaf84e1987e2b88d43abcbba8ebf608b92f5250f695896a5936c1126af2fd9a2b64b5565f94eb5b04d528f25698c52f52d0a16690a4997a96a9c53aeebf34dbf290b695e3499aa2d2457dcd2d6085859a57a9c775dc57d1daa2b6b9adf975fc56d4f875dcbbd3c53d2dbf21) (br 142 (k 8 14 0xd5292cd2fc5a93d2fca4b36c2172cd2d4e22ce66c7d2d489492fea2c929247c26e928fd7c8f96aab60d92b112d524ab64d04a115e6382755e69ce49ca82fd589512c7064e5415467a08757a5b395059ad115634cc7334b294296b24d18d868d95499c855a9eaf34d2d335aa2caa4a5b4f25b476fc84132ad344b16388ab1d726a842abd8a2acb5b1d7e18eb12acb30b163ae4bf3553a1396397f4347dfa525394f4a1a7b212d6adafda62fd215edbb66cab53d6b27b5f54dbf11) (br 162 (br 82 (k 6 12 0x52d753349e9ba314ad1c583291ba89252a125282ae492d24b1050e96c7314d3438d6575992a5492e54d58a0a14e63a86a39ec6b2ad7f1118e24aa1a1e7a455296684ec456250e0ad1) (k 8 14 0xb531c6396a608a73ccf46b18ea3afc24d8e5ac14639beb10a725d621e4b14697a25d0761d474f96b2428f20b0720f4711ea395c6a9a247a0e9755911414bf504b118f2149abc4b49d455be83846962c72f539314d17e93d6082dd2d6b2d6a1a0e8b20ea3a966b18a5e97261d476097e69aac5c9825e8b16e9a653a0f1b57a1c6394e55a5618a63c451f2f6968296248469ac4bd354571169f18a5e9a663a4c25daa69aad5e911a224cd12825e926b9639a664a6c8385ea6a8ab446aa6ac19c847e4b49284b94d505648b9324525125c98ac12aa62907a4a849cb46520c13264a68972bd2bd2d5951fa086fd25434e53d3451b35642cd)) (br 102 (br 187 (k 6 13 0x11b28e4fd4727307ceaf52127eb4a437328290d946fa0f4947c55702484d1406cab99252b6a5966dfa491bb396b46c8e126bf2bc9b2b890a831b37d8e83a8f4f) (br 192 (k 7 15 0x47d7292ca541524a122a9ca92c120ed29aa82b24b0a9a82aaa2f571948bd35672aea9301272a0b4a2db446fc841355c9524ad853d4965258929415926895b0858dab6959832d415292ab25808df53507494b359e922cb1b356434f) (k 8 18 0x14b46ca5cacafaa6292439eef64aeb62845f8decc3ea3e304fd46d075997546d3e34e3dab7476987d53a6c356523ca72a49424c9a2908a0c6c6b4386ad9cc751cae51d5b26d1b4f9411370148526af1a2326822831b6ac5096662d6c90cae5a11a9ead32111ab4d06ca5ac4fe531b14d8dad64dc86e665c6fe1d472cc59c1d25314a5d9e934f1664d85253e49abc8dd3ece29ec146cfd4384d94953d6657a1f0e20268ca54948539639013444d98f2915f3983e7caeaaaa6ad213ebd5951f9c846f1ed5b3aaf2852b47e522d6a5b050737e924ae422d6b2a5b215848db56adad695a9729166166a5a85be9298ab3d269f9518f5cd5e5093924ad5d05655e8a3a86c1296dfa48c78f894a432d28290aa76525290dccb592b5ad4b6fd269f8b))) (k 8 16 0x8d9ecb38891b9687b5e862cad0756d1b49b1cab0c74392e53966314d54f95618f2d27592df27a526965fb04b9ad4b5a8683834d1a4c9628715c50e22a093f5065290a4c9f12633aee838cf86693638ae363268757d770d34397a58869a1e831b2963995c69a4c83d6cb610d9334c18a9f24d2e43a0f1b0c9a7c67495aa3560f4b358c148422aa62bb44990455360e2ba8ed534d56af15e9096a24cb320eaf6384f956af688a7699929b0871e4b18d91b52d4735842a1d5625ca92744b4bd639aa6fbf4b510e4d8d6c109326d8f0134572a5)))))))
(br 163
(br 85
(br 147 (br 96 (k 8 20 0x29b435dd13226a1d4c5b42f4a39ea4baf04f2c4d322d1e3790e6fc7ec6c9a9e5654d30b6302340cafb1e4cb1e3cc2b1ec9d5d4f21b83a18a7ac4a7a8cbfa98589463dd35253f6279b2ae1ecaa9343d8cc4850d8f8a952562428f7850478ee3dd5c9e57e4c6ad3686a7b2e55c8f9625d95f4365c57d3e0615eb10ee57c7d4f2eebfa9decc29439097ec8b06bd8a31012a54958e14bfa9925435293f593899832fc8f88b64cd328cbfabc4d7b596ef8b1136ed1e23f26a194615c8f6f858af4852222170aa10cc284851b5be9b2050e5f8b13554e13dbb2ecdf50ca30384f34c45b862c57669d0c3d89b69e4cbbb7284962a33b8699dd112425f962892f4a3ab8abb26772ae8b26ca330a40a1d5f5b2222bcbd4446fd0ec5c7d462125c93677146af09ca7ab8bd4953d04e43b9621c7dbf4b) (k 8 16 0x2e48755ca71115eb4c215bea195ac9354a4aa6a78c5594d5a1a26a585c9aadf42443aae899224db4cb516a5c97a5f9a6afad91950c6aa22a1aaf5bd79494651352c4a96aa2a1a2d58a6ad6f2653d0324286d0d1352c6995a5a9fa6f9576ad6f0a2b68fb7cd510dada068fce525bba242c58a07a56ac4bb699922bcbb37c5790e81a26a1b4cae6a856a4aa1a06c935443936d33dd345f95e5a9765e9c24258a2f4b5699a2a5)) (br 137 (k 7 18 0x2521ee428cb5410355daa6497b0d1576aa8a890c5aba9ae153e52206aba93219e9572bd4b9f9032f5499a854e2c4d4ef6b52caf316a5a1e3ec128a15f41485494348fb26e153d4d6081dcbfab97a8fb06ee2eb294f54552844a1a11ebb0c147aa4a31bdc21b94f8b52e7f25232fd15111270949a7b0464c26523253f4f63a1c2a7b05453f64b07) (br 112 (k 7 16 0x536222f94a51a0eaf14abb2d454d4392a52968acca5354b52543888dac6f29d0755d1fa596511e50c4f494ee43a3492a73419097712da092d46a1d07518aca9e564a753d45a98851bcaf29ec6a5c9492a6b0d424a1a963ba6e43c7d62c1092abca355d11147292aa92cb582bf1656254154d823056a5db24445072655e54976d1) (k 8 16 0xd1404a7ca53721b252971f092a52c1252a52250e3545350cae4b52583881a3c92daca5ac6add5c528874e582a325b07a2abca2a82888c1544fd27aaaa3f4504dd16b6bd94581ad76d94a6a8c8ac95f5b26d7b28b0350e5a2b32d4d51fb18af5445d8b657a072da7ae4628af1a6649725f9767bad8d152857b173928cad3f52529e7e2e43e92257aecdf2d47ea5a8890a5ab145d96ac9838d32449d2d5671d0ad5997628c8ea535b295771fa1bac656cfcb323a96a9707628a32c52147c9ea6e9ca6a2349bd4e5258d5396b158211da19dc875f888953969378fb04b9182bb11f60976d36f890d9494a33570f6839832d1669fc7d9309))))
(br 159
(k 0 0 0x0)
(br 61
(br 67 (k 8 18 0x23b3937d4d127b9a6e83a9ec3ccc2427eb05256994f1323a90a3e11f495826997a5ca8c8f27ca7152bf899091a210ac16997f134750799892d3e876b069b05af4d96619a9b8392747507a188ea0f33b58519a64797ec13f50789e2c4970a49539598d5b4927a68b3838cd25a8fc24599ba83c74668e61351d6158e4451e53c9e86425814754347ed620ec0a5acd47d774854f14e599a71d1294458e4dc9e077b0b95eae681a9229b4f514a19fa83c265a202839a6a0d1509889595157753e7a40ca7a132d9c9090dabaa0f2d9b9098c859b174f5149695aa1a2309908c12f43cb348b32439a3c64a6c304bd4d9166491ed306ed95459c8c934e9a7e92d2f4bdc0d85a1b1c52a8aaa85eb4ccd268661b70a2b4a937e3f33afe4e355074645257760e9b273f6262cc6497e59b349d1666497ed314381a9296b1e3b5b) (k 8 17 0x6fa94b341c4b59a84a3290a3b5b2b6599ba8386e335333f4ce4597c29d21476b6a1a662b699c273629c374cd761728ed6ca50a3adc1d734cf16e39cc334fd2ec92a3b435ccd337ef623b7b99899b3509cd91d4a521b58b934d0914259b16cd22321476b64452123a52dae074f2d6c586f8def68385ca13294dd211aa88c76b6335454851f2531d81ddc334fd539222c4a73751d29466ae4b36f967474331dda69b0d5494fd29d07b58d328d07cd82a49d689928499b073f57634d3621329486b713))
(br 55
(k 8 18 0x20649f461c2c1424fd40f0640f36a3206c7173518e629a9cdf093d6c6e9839b14b60e2c2e736c58cdb351825a8c33638bd698c737cd33196c3b5ec206c13758b08d355826386d46142a3259a631cd33056631a2c6b1a65e94e28c55194d223cdf34c66304688c14b57aa322c51a9cdf34c9631a6c354675190940dbe334669bab32ce8989619b4c669ba69b7d3628cdf26cd637c9d2d4c9344d345888b74b3294c5a9f4314f44dba52966a337d769f)
(br 49
(k 8 15 0x50d13294df15e4e9bf070c70c1579a663a3c60d0cb618239abc8b83d6c5f98e4251d14d5e83dac0c1478a63360f6b5796b5f9acb30ce0a2a27af64ca6afb5925445192ce0e4252731dbf4b052ab4bd639669b0af45857966cd324d14d911264fd55d0737c444df6ea0e4ddad7622cbb26c5d93689e4c891335d8af4d917071075dacf161675716667374444ad2955e5ddac70a8a84a2289c1c84b7e9634c991779350c8f0cd4751926577072b6b69f)
(br 43
(k 8 15 0x69a965b5ec5320c3b1ac259a26484b639a657a2ccda0e47a6ca5906bd87635936331a60cda729cc74d89612cc75ecd326caf45ecc2e4a50c1244a5509a66eabc299be284cebf3594ead8c715b534a5298dd1fabd161ba3f0cd1fb1c8f41ca74ddac19c73089af4c9449bad30cd345126eabd36224dd0dd295aaaf1ccbf26cd644c1f82fa1a8529a86358e15150944d1e6fb742133355d4b2592d427363354bb5c1c889fa839bea55d8bb2bcdf354d352c3251f8495e70e6c9084cac5218e8af89dad169f)
(br 37 (br 79 (k 8 15 0xdd21c4cd136eebc435dc6fc1c0ceaf5dd663749997c5316a6897e8b1a22359a8729a2d5036e9666751866c64669fb258388322dbf4b0c52d513344bf4596314c6ea1c1948d6296a6897e8b19d46224a5475a76b1219ca0e9b9be2bca929c5c962df2d4d12fd175b17765d8351a0e6f8d5264a69baa337cbfb58af2fc41d5e96a8cdf1cf3616a6fb75072cf166b0215033386e4190edf29c40d6383966af668dd294df2cda656ca523da29b14d2cc3e8f25f14c529326fa2c59a128999a8f2388f53847b74a53b889a12c52c51909984b3444d4bbca6e38b460ebb) (br 165 (k 7 19 0x9b1421824494a831e4a115e81b75620a757a2242a06b15dc661e4c2a0ca1a088ca7b1123e88c94fd46881c4d27335aaa305fd948a3f51a49d132e4a72ccbf6ab765316f2079b2d2509baa6ab78362d4617cb6398a14598b235366397e5991f5bd8bdd99c6697a1ac83639362f57e53b7c6a8cd514772f51192a2707) (k 8 17 0x162579724b5825ea8c5e982a731cbf0a7518862f8c11a68ed0d136e96631cb3339be2bcdf83aee2bc629a2355412068d2c58263a8c6088d1a3835194c16d035197e6399c5f98edf1826f94f07ad9af2cc6737d075dc284af40d462bc7716703298a32fcc7338c1839bf5bcda2c6e8e144d09d794544d1db4aee2fcbe30537ad85ca8cdf34cc729d4a3569a20aaf37e0f6b23aaf8ee28cdf31cbdbbb5e3f4df1df0e2ccd131d1f2f4d3cd858a3a6fa0f5b6ce0634e2641e66182a32f4cd29cc724b9b1628e98e3fb98c137c6fb74b36bc9cac2889bf5b2c70725283ecc23aa369e4ab0dcc6f96683ccf16182d337ccd29cb931c5398ebdb5a6c69a06899330a0972cd2a6c64851d4a5078191947666af37c2255ed326c152afb1afed66b))) (br 67 (br 193 (k 7 15 0x1ccc70dc6393edf41c818a541c8ea06dd22283579be2bda64f97f6b143d794a59aee8988cc454d584fd24e57d0c88a066714c8195996a3290a4edfad859d0d6337ef60be3b83548d385824731c3b13c36a314c285035198e5f96667a584251140f5edd5a48fa4ac1252a1a6f5b536d68b) (br 181 (k 8 17 0x4d463cdd1f182a6a0f331fa2f5a653c4c474549729ba13635151340dba485452428fae71324289a8b25608d54451d4651f50d3728b2537d4a18a494b160abca726e0e8b1110a341d5e81a9241ee68b14e52a18bd1296e8be60a2e7222c539bd6c5f9361b89e5398e0fd5e2bc86198b91549f324888aabf31ca62851f0a1609ba374a1a6aeecda2d4623ea337cc741d2c15e65244a726dba44862abca726e0e344dd41d063b1aa355a631cd32fc4cabd1217e892f862972af34cbf26c5491a6f972c76e8a9244b910635542af37c9b34cbf60853085469bac734c9b27ca1afd4a1296098a2859aaf26e0e6b) (k 8 20 0xc131e672b5465f94337ce625aa337d074dd6c11949cb75b51a0eb9a8689e2c47a866f8bd31ca70c7278466741c2f08f6397c771336fa0e334d85093c7710a3b8cc224bd17add41cc1172608ce568ceb65b5185ea8c5117cc141c032981993d0719d661466f9aa5fa245139866a8ca7324bf0a39ca4a7ea0e6fa6c7619c770cef61395797a1f50d8182da6ac1375421da8c4db7c92c1c57a065e94c732ce9641c6744c83d2d43358c72fcb30c12cc8e278c12da8cd7ab62f8da6711f285296e98252b7c6a98a59c1d179b))) (br 69 (k 6 11 0x7326ca5384af0af15f4d56c1b95e89b7489a948e26c5f172708be4dd3489d6cce26d4e44e0f6b068abc47ddc7e91e5dc4c8e22689374ce5380783) (k 8 20 0xd564c6741d5eb1d4d1315e3337c20d5e5a9726e82d60eaf6286ea0e52abcfd689925f9bf6b0d533452b4507226709dd5e6f8e79b099579be2bd1137c57dae0e28c7723c7110c73529678b15e6f8669aa4cabcbfb5dec0a323dba2454a5991c1e4b53246652ed7072f94e2942954d92a227ea0ecdb063755b41f160d97cc1886a9c4c14d0aaf3b90720699aa74f44caf1dcd629c330a150d4bc1c1cb339aec374ce478ee2f8d63340a13383e3b8bf0720f5b2cd9a68abc334d133a9c6e966bb0eed320c2e4c933b7ea6042abcb323d9a5d9bb0737c662b6a69926e9be671ba529dc1ac7d28501669725d9bf07089434ce41a9ed69b))))))))))
(br 169
(br 85
(br 147
(br 95 (k 5 10 0xc9384af1bf352c54b2de770f6ab9bf771bea18dca7) (br 137 (k 6 14 0x83ca50919b56d2b52d5760a0e0bd1354947e82a6aa296b064ae110d608c192a0ec920e69eae94b44648af94a32d5) (br 81 (k 7 14 0x26abba9637b14d5344d334ebba3cdf18b52cfe298d3498b641abc35572579c2528be08ac5344d529b0e1ab2b47c2fe2d5bbb95b176a5ab653172849013e9c2b7efc7e294de770abae4e1294bb1d4ad628abae4e12949168848b04b56aa5c63c6f60837b44a15c96a5dc6f5e98f59c6f2af7756d4b629bf07) (k 8 16 0x92a5a94c7d3516a5e95ed313592aaae108f50d824ba0ed120e4ca6a8e95e5696ad5182ada0ec91727095e4d86fe3c5720e6fddc66314d534cd63149e34cd51a65a9be57dd776324df34cd53175a16a6f69c6295c9cddf3e2bc535926894abb2d42155e5a9a6c5c88d534c2bc9729f1e1f8b53788fcdd8b4ad5bbbdd7069513950d07378df41d432ef1ebb86495cdf16a6f20e6fddd2b6715e14c7f29c6495c1b8a777ab9571587e15c3555e6fd4d3fddc5a9be0e08326ca7609e45294ed56fd2c5495e1c34337c8fa68f623cdf1ed77ad83729c57a3c7b4b8429aaaf37e0e15729da66fa6cc520286a4492a1ae118a6aabd82b1))))
(br 131 (k 7 11 0xd527a828c1222af42549a7a7f291a25a9aa182c534460b5460a12c994c4c344bd5798a4d99234460b262622651a22c10a360af4c5325c32512942511628b9315a2524a164c745c9665a97a848b516d9319) (br 83 (k 6 12 0x14b37c8ea122d5c24b0dc37abe4742e5be6acb5254af4e2ec7b14f8e0d55c9c32d4a51db3d3ca5a6c25a95e9c3fad78f2af5f609a25a9ab13) (br 59 (k 7 15 0x4fe8aaf29463c9f57b84629a664c249b1a25f9296a99214c375acf69fc4c44ca392972869254e489b05a25f8e14952b4758a30470a8a4e9368ec95924749b6988ca56b92948fc743ea32304a994c4dab7722651962c78a34e511305a21c2c1648af3851d62855c535c97caf475aa9725644f164f93614192a7a9fa3b1322669caeef871c28498a8fa864753650ce14251d5794b4145ea3e530fc849eeef37) (br 75 (k 8 16 0x1132c4a3226afb444b5822ee4a9cb24df2262c6b7b06c5c4ebec50c5d7e263155e273548995e9f24a58e578f0a691526b04b53f4df2c6d52163e1fa609aa7b29e89a8c60b7e06314c937d260b92d4d16a982531826a8ac6aa3d5f7712537e064ac9b0a6c5ad68ca5713abe9c37d365ad5e40d11146305bf2d4f5351825d927290a6afa791f4669625aabb04fd89d9c30592295be2646d474a5172af6a8a5dac7b55d052c5a255d4f4758b37) (k 7 16 0x17711214a18e95e70a129f17e2d8be5e95e81ddc475be84a866f35e0b8a63d91d53dbea18af26f1e18a699ac9327a27862abd63828306d6c5899fc5793689a3c64afc9ea9689d7c8aa7c84b7eae1fcbf14c7b50cdf1be14c9b7092b84892a32a4a5b8b6ad2b5ae2757d39094751f14c699ecdf18a5796a5f992282a5a7e9ec4c81c7d82699bf57bb860a2256a86e15151d25b1353ece57))))))
(br 61 (br 79 (k 8 17 0x41d334ad1f050a3e598dc325766991c239baae958bb47d2e83ddcd3ad6155cfb06df5ac6e2fcbb0b16f8dd2e1be5fa56d3ad7373384e63a94dad334b6ce2ec5d866df59d4e40cdf2cca312ca2dae0f4f1375d85557950e6e8691ebb2cc6e51868aec8e4acce19c474deae8397c9ea829691f59d5741d46334df218c93849ea5b5b8183464b5729d6737d771314e6e8b10a1669bab92cdbe68866a3b375dd571dda69b) (k 7 20 0x34c93a0e17a2395a6992e5394f63c9c49d462317c53a6d1337893a9ec72fc938bed32b886a0e28e932712751c4c81cdeeec7d6c046c725c9b29cd36fc575de9e1374e5433c911849434ea5ac735496afe4e2fe277b17e51a068f8e149451af669ca51da78462f8df47ca74d8a35ee276b029c4e1faeecd5195a5e9ba6492708ca312c51ddd8e25a3cb35513261f8aebbb1d7f2b)) (br 79 (br 149 (k 6 13 0x23ea31135d9be6984eddd6344d0937d2f5719cc5847aeca334eee5dd1337d2e770a3bb8cea7e1c37d6ba78e1b1aef3705deac93a784b2ef16aba26a7) (k 8 20 0x26eaf2fcfd2d4df1be5fa0c6facc598abc953383a8c13d33c1d3949450a9a285129914285107225725ab7c1bea12d46f3391e37c8f1bacc4c90aa7668a91be42a245f1bedd06723d9ab3648a2d5d77115338cd2c6d6499062f82c5fa4cb34af371dca76983b8a133abca7374a568a6c4de221ddbe5384755ecd324df83d6c2d4265425889928e1252c9928dc2af6684b8dea311525d5ed5385722d5ba20ea6a7292a225aa96673544b8ee83a8d2d6284b942b188a99ca33f48a4449ad2d3aaf6899217c4b53d7e41d660297374cd43839a26729ad519a99b5abcbfbd83ca4a4c9a26eabd366b08f3f49937e26a18372bc7e9154cdad431c35737e6e24a6fc4d4322a3f6277761cab9fa425bf373b86fd3d4b26d1353925085669a229bf5110a657a6e26627572eea78f284a5ab3a8d2ebb)) (k 8 19 0x2b8de2fa2a5999c37b7c2cc9d649376395f0708f638dd5794e55d677b08cd5cc741cacb4e44499496eec7a0e6acdd4347d5e4dc9741cbe12e4c9aaaf13ca334c6999d6741c5190a838aec7a7a263342b9779ba3ec707731e6ed334e83a26a74d8b1b1c5799c4f2fcd311f63aaea318e5385769a6c976b13757a0e53d19bb8be19a571a6639bc51a6e455be83dde4e20f294fd2d49e262d6839bf3719b2744d360fd5f083c9d37bb907af96c975b07762aae5a9c225c8f0be7719d9a5e9ba14384a5a3383614d629baa31186725d3c25d4d18a6f519152946f47915a1c9c5354a448939ad2e6e9fb63638a319c51b1c4b55c2b8df2744d4e16c6394e31c77276ee04b93ac6c755c7ec7a8c93d0d7e127a6927bba2acd24e94a9ea2a94dd1112b54a6ec25a72b))))
(br 175
(br 73
(k 7 15 0x286af37c0a7578dab645a56971465991d8700f4b53544e3645ab767056359be69936770732ce361ce5645a9c2ccdf2f4d58d9164dc1c5495e4056a5984392e83a26fd1414a4b184a26a91c2b50a54392eaf6297a6484daaec9294b32f5be2568729c7769aacc7)
(br 67
(br 99 (k 0 0 0x0) (br 85 (k 8 18 0x14f23adf2d68f91f898a2ca43551194d3c8f9fb1337e9622729ad8a2cb45c98a6f96664c76876714396a728a8a1b864a8ea5222b1dad96b45626182adc24a0ab68ac4e566ad8b4ad1d2c6a6ab68995b5365694a3aa3a7929455254752b6fe1ca592e125535826ad2d6347cfd579a618a9ca9e70a132b1a24297a629434b2571f518a3256a12bd1fdd8425472b53f4e24aa6d2d6340f2621270cad1e475bf772f64b515476b6b58d52132d476868985262670c969707) (k 7 17 0x46c3b26c8b28618c6989d9310c69d6ca1a66a52ce3646c76236af35936294d3324a1a3e69b75151fa4345d9c889fa6f9161227e952c5334c98d96651a5c34cc90ecdd849c2096d337c519cc3b2ce362bcb3358d1314c934cdf4ad1b459378725223a94c6c9b60e9e09292d46c9a379b2b6c9a3783a58669725997a6a9931b26e3e0b925916a395ddc6f87325cbd20cb328e36359363451707)))
(br 55 (k 7 19 0x37c95a8c34ca323cdfcd8a323cdf11f0625ddda72578729f672b68d9162374b50dbe26d67072561cc4b44d764d92b26da6a711f51895ac689a8d2e4ad1e22681ddd6326d4fc989591e5f53c9bdb88f1b88f2b9be4b5034474ec3913b3a861a62312c8f44c9b5394f44cdf24b4b25b4383aacc7) (br 49 (k 7 16 0x7717d1d0a53b92f1312f4f1826fa6c4babc8da568987137c9d0bf4d225152ceae296ada5647a9f2e1cd2b06f4f26f0e53c9b44ece224dd3b857a276b69c5299a39b7c66a271b15e89d5d2e0c55d9be8dc744b59309206aba362f89635a96cd0bb2cd9a5ea6d1383a7cc7) (br 43 (k 8 18 0x478e2399bebb0ec83a6c8308f37c662bcdf359a646ca71be97398af459379b23e959a75391b19a849c39babace252829ba5e9a2bb20a5eb7ca5b360e4b14552c95c4eae0d65346cdf2ec834b85da5ece2268daaf352af2950e0f6b19215e8fd2c57a3f132991e52cb12d4c16f860b8422e86bdad6af1434aeb38b092b14bd3555f4b26c2d6a5d04e192a329fa5a9594b4ae5313ab8a5abd1f40c4b91e2334b57d5cdfbb92b23d93172849c21ab4b4fd5e4d96b52d3f4ae27573b8a1a96abd8ca5c4d4f26d4e14f44ca644c9b47a5d43b391d4954d29f5b5ac1c28ee2d5b9fc4d570d52f63262a22384df92d2c8ea5aa7d0e0eab) (br 99 (k 0 0 0x0) (br 75 (k 8 17 0x1be999acb328cbb56c8b2ae4d53da5a2646c8b2ce3ea7e0c6fcac60e3645a6695ecc60c68ddd0755e36d9ab628e5646d6755c2fc1d7633053359760eec5344cd2ed466f88dabc89a8cbbab8af44d4f4cd1bdb92b55f4e0d52655e6b28c8b2eece83dac1dcafa0aca58862e3f1356c44e529f91f9ca6a384af92a0f4b10a889035dc855192d2bcb6d3aceb5a0f4f2272b629254b5354a481a2257d2c60c7c2d95f4f2272b6886095b4127cb12e51d6494f3048f22c534adbe11f2f91fb1ae452d3fab91eaf1724295f4f0b52be9e8fc75aaab) (br 83 (k 6 11 0x2ec3c99a56d4b14b1b2592b41cbb199cc46cee9b0e689a568f11b26cb1669aa689a6831928b12b14c5b52c9f20ec656c47cac83d2e26a7936ab) (br 131 (k 7 15 0x2b6b597c4951dc5ab71352c17e3a96d0cdf53ca0a72047ada26bb58d1b226b5ac68d9ac2fa6c8330673a7889aecb3ab82fc75150bf1b156c1b36c5ad68dd3ce5b06199cd63a1859557524bd9ac653d444669c3251572f66a9cc6e969f) (k 8 19 0x9b32670889ab74b47d2bbbe6c14c9adde3695e0c89a576b068eaf13c5b562278b6ae7eb5af64d4b94249b25313226a2a1377a5ab614a70ddc5f958299474b4ac8fe38e142484d0686ab177cd95bc1ad668d935ed6b4fd1311f89a8a849c25291f64cbe4fd5e384af9aa3b7726d57b717762d13c18e1256ad909a5ddc52d46bfb2627f8b5359352d2babc4c9b55894a5713b58fc37cafa59a68fa5610c5f29489456ae52d2b23c89870b0499649fa888e1629a7575592cc9993aba6652d2b14aa2a127095ea364c8f0b926d09a58a59fb411ab2964d2d89a7e95d5d579709bcdb06b58505454fd1dc5b26cdc4d7b5ac89cad5b28295d0d5623650d6b4ad1355d5c9787))))))))))
(br 142 (k 6 16 0xd13152e53a2b394953541c3ba0e53cfd5b58cb38d38aa7e5294983d0c8c862abcbf34cbb37e2258e9337292d3aceb193fa1c7d13) (br 137 (k 7 14 0x6a8c5384d1324d392ab68cd0505326519a612e5dd0e53b0451b55092be97291827e96a1b8ae4b897a794f53862d2e0e17a57a42c134cfdb38a72bd4fb1cd43f692a6a9e58d5d1de822b8934b94e182add050529f0e2934d416af2b0bb8ae3052f57a0a6b1f) (br 112 (k 7 19 0x20e51abc4952ebb2d49b95a504a32bc851de4a848bd40e1a505374e4b98aa3e484a395841e832515b21426b24952b4251515b219a8871dd072974123e819ee5212b46e24b3a9651d959b095a350e3388b0410e770ee53d5caf44582bf10d4a494a4b4160b248f93a28d5e29d76d1) (br 132 (k 6 16 0x1770c934eaedf93e4dd394fd3550d2b4676e4af4e47d2bcb91947d2bbb95ca188fddd8a649dc95a7294a3e46464cad1fbb860b14c99ba1c44521223294d58a64a5c52d9262a8707) (br 92 (k 6 18 0x82cac416569fa0f294449489fa2aa5a86a0a231f4648192e53a6eaba232b6a9764acdf4657e5e860ca45dcad19688b564d648ca3f630d52f4d18aa0230622445575253f2f451a0eaf24e534f) (br 143 (k 0 0 0x0) (k 6 20 0x111060d2e9f2903169f4b92a869ca6e809fa9a95725ec653d2134eb24869a82841e9f2556d4315b90cdd398889aa4ad18a86164aa4d2d0706ad2d374392e83d3d0394a32af14b579929b)))))))))))))))
  · exact (br 132
(br 141
(br 103
(k 8 15 0x2a49ea4251ab44b92647893568a94f857e3e4292b556228baa5462b44b27c875088f23ebfaaa8ea8cad2654ac511e4291f2148f24d5a2b454a3c996291321d3e2b54224249ab48f2854ec9095aaa9da72a96294e42b344795749c488c63da5d424858e2453623c9126d4a12f1323d5a0972b5c5392b4914051f51889ab2c594666a4220932692beadaae8b95d4ec115a0af57276ada27274798e52c6948513294284a918d1ecd5388528442d951f44d3e24e2fa4ca147ca551ad4a58399535745d4f4dd4b1366b0ce422789b214a723e8f66899c5cc747ca7519034ed114dd0eb3)
(br 79 (k 7 15 0xa128699b2d11193572665aaca2d6ae88da498a42606529c8cb9991595e1cabad37d15a242c58896b3702aac4b52bc6f28c6591e519765797c28d625a97643988b12bc2b334cb162bb4b847b14b52b437d4d5e6aa5c66286ac42c58a5aa44a9528ad2fe4c672c529c62b35122ecad8ad7d19) (br 175 (k 7 12 0x13598ac5592624bb34284a76158252ad22945295489989ba872626e8b4ac4a74398c5899a609ba3754a5a95a5d9bc5184bcdd33b986360c93b28439a45dd94499764da9eb14759650d37888a728eaf17) (br 73 (k 8 17 0x8e91a29546b532cc92b4536aab9852b2cb5b4ac45799656912163552b54a0f64b94ab1243410b564a029cd969a19a5aaaf553245ac0539988b56ecec93afab7aae2b4c92593753d064de562b54f12e2b90edf131374b6a715a2b7421b24249ece692deabeec66ce44bc7c4e6625569a244ad529ba4b2622b54a6e84c25caf2956207e57ac4f22d6424a8af25d9a29caf43a0caaa828892131d2e2b54a6eede777712e4c539a79559594d4466e2aa9cb14aba42cd324ad23a4790a56ad6776b) (br 139 (br 155 (k 5 10 0x98a5d62374b58eaee1fc971dd76684b15dd673b1662c577110c6cb) (br 110 (k 3 5 0x22252cf462a1d21) (k 8 20 0xaecf52755c9ea4e94a734f0f74308728d822f8da3d8df5296637c50a1c65b34a32ae9dcf583988aba22b11a4889ecabe249ed969a2851d0d241a64c9c2898a85118ad544d966519554ad2e4ed4355d4e2b33b59c5367773444dfaf13d476769ca529aa4e998b332e862626914e4b946a127677276c18c6cb18b11aae944b942aba22658875193d5384b946a13066955c19c9755d465db2c5894711aae6c55cabaceeec294f50d828a8b3182c486955d6d4ca7288cc585456ab91266a28cba194395aaf8714d9ea4eab939a794d18262a1c65942a5326ab7d08953ca7aed6217631ac5961435540480ac4a34858229ca32c4a55a82d5628ececcb55d9369))) (br 90 (k 0 0 0x0) (k 8 20 0x23cbb2cc4b9365d9665289c15a3b0cd1b81e13a0c774b8ad1dc8e2f8fe25c5b1dd1e2c58e2c4cd59ddc6395e398c123c99598a929c4cac53626ca12bc60a9cb64c489314dd3344bb048f26c22a8459efa228be63a6eb33d8b1658aaa0c7519b1d52a1c314c11e4b12958e479065d8484675999657cdc2da9cc718f27438fcbb8fe4198e2a43d9326e9824da6252b1c448c5529521399a6eabc325628ea9d0e4b1765693663966528638be50acc7720c9726d6234f7363d972b37f52c14e831d6aa9ca036723b374395c09cb115d2e2f8ee3f82ba5c3f4198e31d662cd1e14d58a5ccb23caf0229eece638679bacc57966a72aa8ea950e6315a589764d867598529364bac4a72cd0e6f)))))))
(br 136
(br 98 (br 139 (k 7 15 0xb1484a3a8aa8a9313162112b148cecaa9ba96c9c4c8914f95625ca1588dc30499b8a4241132389521aca34892c9099e609ba98a925516254835dad3b32d225f07b27c8d5188927ca95f8a92660a1b5991074949ca958a9494a5a1475551505a48b22c4da276cf2ccc1549a44e4aba1a8e89a4e1fc9108d24cb12ad4a6092ea3959962c67687) (k 8 19 0x32c558b3d8d9f67d2c25cc765a9655d4cb584853e51b674731c9615731ed6cf12c6f54ec633c25ebf634995622c63b3cafaacd9aef474389339caca38f66390e55d0c5bd7f33d8e58d21bba8eab849ac505484cf52cab8fcec52cab58a424ec65a1cab33e57371575ac589ec6f9d905174b1a38bbac657d1d534f8972958b17caf5595731ca5ddd474ed9f032ce8fa7661d1f4ed565a52151495a63031312a68a90d2c98a3f6328b6fa39214ac7b0afa3aaca3d7d3babc4ca584c73619b075b15725cac5954151aaf4b679260fa5790e90d1d562c45fa3e9cd552d9d89351cab52ea727)) (br 110 (k 6 14 0xbf17ead2bcab12610e51accbb52a442fcad2acaf2cd4a36a6444d4b48576484a359912a11218b90e1d43a91a56ed5a5655850d485194489465daab6545556c1) (br 96 (k 7 15 0x2d2a0d74a908a3695528ab2dc442a8bad35ab29b5993ecc45f836ae2489f52b2ee638511598de41f48d54cab98db44688d5290e4daca6591739d24468fa428eabaa2a4c70abcada51d2b2454289094c4d4b11abf22e55ac6aa429134a521a2a2a17e469635551515b6ab4898cf9588d5063e59545908a5234ae90254d54cf5055a5548551599616633d) (k 8 19 0xa2cc442ed4958bf31e626532abaa0b9d0da113655f485415454e51d32e444ac852ee638533ac2de56d0da0db05634a5409f4a2aea429451b52b55d4aa112b55cdf528599b4fb550bb5288b9666d2ea52a05213ecf420542588b1ae87f28cc716289946a6e354a63489828bf52d0531ca38a8b12268a11258b4b050fe63a9444d142fcfea298f151e8a3166892c50a293554552128a8aa24a2aaa908fab12a8b3196449671724ccf48ab40f64cb3c8d17e9f24d5aa9))))
(br 101
(br 139 (br 153 (k 6 10 0x12c9b1823797ea517e870ee338a530531263395350e07f4d50cdeb11164b90ec90a5244cd314be2ecc94d8d9ac4c53250e9f) (br 149 (k 6 11 0x122ad314cd1225099a4dd55465625aa944b5294654a891052851955562202b12fcbb668559c5a55a8b12ec55ad4a164cc4324d226256d55629ba5ac10a15a9565698315) (br 157 (k 7 17 0x1694c45f9815749e669762fc3f9f0c12b4de5d8b13150e670c15594a5f89b25d5a5d860ac4c5294bf2b4bb2aef65dca2ac51ded8a525d772869ccc79e245214b5450bbb483e30a7a3bdef86df18252a622f8ce2aca54392e3aedc2ecce238ab2ecee2c4ab2950e244755146d4bdbc10ea5226864ba9a9cc9c324c5304ab3b8ce294ad4b97f57) (br 181 (k 5 9 0xbb82ad2aacc51d4a4d5ae7372428e96955537bd89bddc404bb98a3b9f62f0f43) (br 185 (k 5 9 0x12d4a5274dc13cdf67d87378a5438ab28cee2b4874757f43) (k 8 19 0x47d3549eeea7afeabe6ccfaaf5f2628ea429ca4f872726494a5dc149498261ed2a68c18ad553730e5fd876ae4e49d4f5dd874df2649f6caf849e4ece20369545454e6ee24464a9b5563d6793f2c4a49ed251fcf91f4bb0eb7aae5dd9757c9cdbc9ca5296d5d8730fc72f8c3aff9f71c98a736f253574d8b7b0eaba7cc39bdfe5254393a9e14d5866294a7aa1e7db313eff2869cd3d27cd82d66260a2b3924f43262b498231a5252d5f575328ad5931aba5225c94d5cdf9c9314770e9386094a82aab5733e5f8dfafe4c98a3e90e1c3b91655c9e86b7e2c9bb165253761ec24c5294b6ae2eed5da53757cbbb7d8b2beaad5cbbe1e87830c1456528ea425c6629c91f829779b89f2ec47d3d1ecde4c5151ecee2b4bb4fa6c262aaa6c9f9ca8aa1e2c8faae11ddc3259f37ade33d3ea77b)))))) (br 127 (k 7 16 0x91183896b457ddd4194a5a325318c87b305319085155db5d6d6350d394563b3704999d971dc874de428c93794cec4f9364795e304b169d873387f19c9ca96a1a76af9bc7c2bcad2ff7e2acbf2b46e45891404c92b6ae163df89345d0f4e2b4c92023395a64d5d1dce92923b4354f262ad712652954c52d5f12286c12244780e5f90ea5456fe17e43b0456aaea5456ea2ecc9a68c14c67327) (k 8 18 0x1b95e9f37eaebb92e06e9f9b98f530c74b537a98df632a74b15763d772b953105b1ddcaf4baacab9870dc4715c7722a52a5ac7cdd572dea7aaeafddd5624c5b07e2b98e5f12c3753c6318e6f2aea72b29e6fac65ecdf9b931b78b1ab86392e931bc5dd2eab8fcec47ea64dd671dc96b58f643ccc27d0d47487af95725cab53d4b09657a5ab1a9e8acdea7030df139dfced263345ccf73b0cd2b5214995f4e31c535395fcf73b1f8b129a8aa4f1e29ab5324a6ac4ad17e5d95a6496225d3955cdf498af3b52eee29457d0d4d4e50e1635b0871bd0d4d06f574e42bc971df1e1f8af5316a5894d55e7a21e961dcdf12cafa9ddd5727)))
(br 111
(br 139 (br 149 (k 5 7 0x1374b45f97655cc43190e5d956c11766097edd19b15) (br 137 (k 5 10 0x5253d4b4568589ec9b5d97f3b58c96d7c9dac651c7d27) (br 161 (k 6 9 0x1664fe2c4e49fa4acab9dac32526439673b0a16099249aac485655096349c732ae92166649fcab1de76bb) (k 8 20 0x56992609578b29298a8e94a7293e6c96aec5a551bf8ddd9489176ee46561b795d4b5515bf3a1756522496a6f6fba8bb29555a6a72515555353951f865fd3951f6e1122a36517489bfe7d39d5864c653dab8b4a43494e55729b3d4b51993cec334c94d9762b4c91625495a64a4c4da1cbf0f63b8de4daec43aae777b28e9ea6ebd8b28c9bae7c1667b2af3f7f1934d4e45597f7b1565f9269cc9e7645dcc52557989579ca529b93d465551666ec753126f6f113b733fab4e45f97655decaaa7ab3d5e76afdac4e5271af16bd95754d1d4e537b583155a6496254a4c530e6972cc5687e969269b21e763055613b5f8d68292a7f2457763)))) (k 8 20 0x10e53aac5698a98a7a10f7715b6755e424e65a8ecec55ad6ad843956a5c8539243319da5a50e3b470b12949caec8f2fc448ada694a939da9612c9b16c908b7431934d4e50e1533da62c9305561925896d8326c6312c6b52c4da733b1765f9212450e519ed530f6989824857657aae8f2702bca6763195696abea3a2a2fd5714d9da4cab93cdc60962598c12cd56162569933b2ad271f24e3753156e8e479464b93109746a8258aa652b0452aed572b12157d159b889294dd456569f256294b12fcbb0a764a56879da4f13))
(br 96
(br 161 (k 7 14 0x12712d49cf649e6f3b4cd2b47c95a2a9ba676b57d5303b9ed764586f599462ed4e1ec6619a9928c5d966519eca5324962ecb32fcae10a3b97f6b4ad3b43c5c4293b454ee278fe0cc4f2c54e478be51d3b4dc8190b271294854242c5d0e21ca352aac93a96589474e501244ad5191e1224c9568728cb1598ad2957eff) (br 171 (k 8 14 0x12111f272fd130b144ca54d8b32fcb62ccbf17eb1294f61ed161eca532496958974ac4b16c338fe8b16245a9c2c676b331c5c164c93b8fe5391e10a5ab24ad4d88f2f9211acb128d221aca352aac5394b5a5375064207e33d2d3d3589b282a72959a0a7348fa99234a51ed7e25a56d43274ccafa5b2b256a5c7d46cf1565283fa3455e2577156599ae42157212e8b599c8f1fc971dd462a4c528cb32959a1525a947012b53920480a64a55f89b2acc51569712e672fd62ff) (br 156 (k 6 11 0x17e8f99a51c5c66946ff0991ed7e3599a4b51f51b3c9394e4b9224d94631cb329ca34ca1c98a1a56b245262e9d91786a062764cbfd178fa56b112747d629ea9624546ab) (br 181 (k 6 13 0x4dc53666a7a6e4dea65dd652cb4d9dc5c4f53b4d62f0d27729262a5a6f151775069ac794da48b15057712cab9dc4c4ed0e4ed9e2848555cac4ed4190a6a94a2a4865703) (br 186 (k 7 15 0x25acddfc94a8e8b917c999ca39567fa3c96942a311f3391e51efc9d9fe8bd4c94a769bddc4852d46d943fc8747915bf91351d0445466c7d21bf953c99134795ca3a429b917485299dab64cd214b6264560654d3b4dd478f9ec47cab25a8fcec99c5c9da3f773d88fa06ad9ef1232501b293d52ca3a9850d24dd4f4649c489a093b40d2147d634d) (br 191 (k 6 11 0x559fe4ecff99c7c1471f9ec5d15226a4a7a449ba80cb45658aa2b12bbacb21276a9a832b09eccd218ba5a8a93b4852d89a060f73b276ab26689c5cff9398b2c693adf3b52c52aae3f4d) (br 196 (k 6 11 0x11747c535fea98cfa394733d0e25abb26d2b8b99cab2a6998c5d1d7b8990360565ad91f44d2745f767b0cf198c647cf6bbabe55aa6335fe8f22e2ad2d89a4e958ee3fd471ed172aca5d363ea3) (k 8 16 0x89a7a58ab49ab250126e93a268baec89a4e8be746788aa0831c5d6223f3b2ad173fc55b3cf633567a98ff33d1754c554a5456266697e316427bb0849e76a39ed533fc4db3cab1533dd845645ca09ed655dd53282b2aeea9d347e21cb119e55a2ea39173fccf2ae9a7b29e9c23e95a4ecd67a424ac4bcec636ee264cd274ad0e534876ed5624f2159ccd7f843cec3da562959a9090e35b3cab57cffce8cd59c6296aa6c84bba7713d3a3c4cd9e3d84b1ee26559477f88b2ad2b8b87523e8ba0c2ad42ad4069aa328eaf9567fa2e2aeeeb28ff4dd17a991345cae45d5b44cf61623d956a99ff270f655abe58c4c66d472c6971f2f6a9c5e9b93))))))))
(br 86
(br 156 (k 6 15 0x8ba6e24e4e37657570dd9391752e6e45e668aa568ed246e9bd2257d33d4d375419386ec9e5233e568ecec9ea9a6793d939272c61a26f29376568a93d8ec0c8a8c74aace59d46a58919e9631f13eaf) (br 171 (k 6 12 0x14b18ea51562657e5798edd27655a96b356c9e94b2c54154e4e9b92727e6651caacce524ed558b8ab2d62662cab28258d2e3f4d) (br 176 (k 6 13 0xa9aee9dc7d135154145d1522f291538b98e4ba533323f371212fe6e2b89361cce95ace52459c7c5fcee2e454a5293175398f43) (br 181 (k 5 7 0x2a69dc5ca4a7657c4c4ee4294c0c51e06958349ff490ff3b8b98f43) (br 186 (k 7 14 0x8f0bd9cd5d9dab699890ced1fbb9172149347f127b2669ba2e9f1014a91751a0b5311353e4e8aa528fa669bd043e94ab10c957c8babe9327ca5bfce623f4d23b5b14242acd153e849ac49916247a854a1665b214932852247cff52c9f2ed5f43) (k 8 18 0x99a6f71635010ff47eee4cd27a093ea9a3c2ad424995e8fa8c2ecb12fe4e8f9274dd1f22d2b49abea394715c7f192a74dd5657c5719d334ad6729d3e2c44795f270af93ddc8ea5299d1c8ad9dfe1763765655d24ae8b35d95293cec8ac7e2f431fe6785b1fd2131cf60d242a068f9eca624f415dc9f54d1e49c932bd1f5192b17e57c9c3fa4e278be4ed7e4fc5c59e76a3a564f9fe4ee2e6719f2fc4f8ba3e9995e9395c5593e8ba9c5fb1e87a7055214f65dc93d049f4791747d46588ab24286a3a2fc932ae4e2ae3e95ced5f23a8aace2bcbf3264eff0bb4acaba48a9575279d9158fc5e879d15352e4e9ba2e62d3752e3e2ad5f29655bfc49a928fc5e879311345d2b508a5d34c78f88f6858b57ca3abf438195f8922e5063e3fd179384ee2e9398e3f9992727c4fc5c9393b8b99c9d9564fa0657a9c5fb1e877f))))))
(br 156 (br 71 (k 5 10 0x2a4dd31491059cf4954156a21d8a24d1f64867926b527ca72ecaf2059a99) (br 66 (k 6 12 0x19e6761c62acab9a768f95f33162549ba62993571927f20258ad4375522c902910a920482ac70245cff49d5b4af8645d2bcb8c52c4f216262c5d2bb5a52a3) (k 8 17 0x3744ec938b9494ee5681dac2fccd2b86695eca2d4c5334d258cc92cd3e25cb3588cf162b33747f5711f599ba98a2b4303aa0241a256a1564fad5522a5ba505512643e8f25acc58a0d25995ec54884995e8fcc54d156972cd62a310e5599e22e7f957771576523e57a7c62c744bac532531015a9924499a6296204b8ba9e439fe93a4c49dcc63c7caf4b5465d1526e98a0d25995ec5488ff5882ee2f6516a6498b532068fa7d1d262b14c99c11f679a47726d6a4392a55926668ab21c79628972cd62314b32ad2223eb3149146354c58a3a8ca9707fad4a72c59a62a241a51d5a8894c58acf034aa4b328cab628955ab745a99b154c9c424d2d8b9fe99a3e23e48a62c50fa2ed2ab118a989565db244c5625db35327b))) (k 6 11 0x15351c7b21d33147ada56a5c9cbda96b5bfc3144faccbf2d4b1b0e498ac5a92c6bb5848a0b315551595c5c5550e3145e8e93e49c9f5796280922ab))))))))
(br 127
(br 150
(k 8 15 0xcb2d414ab52ad9625e4fb2d7a51c64b0a924ed4b2d4af2ce324654998a82d550c4bd414794646541314cd2bcb36aa863552f4ed4b9c93994aa449c675db569d8571dc6721c5498a599563ba5d27232a48bb2ce628592a9612a9f1234fa3aa0aac55a84c512ab50be3da7ebb659694fc1eef623c979d936b33148c912b56ab2455a86659294e54632d9a9789dce45f947314a62e45d2f919634cd232c694a971f908a4a632149527818aaa529109b25d425e96a55b2415eae33a2eb3a5ebb8985196b3926693aee2ac115255d924392e4cccdacac4a6aa6b04a332e429490591a4e1eca332c9f8ca3b01)
(br 138
(k 8 18 0x9fa4ea6ab49390f2f292b0a62d51616aa9a4dd1f97b345d8dd3089f4e45266e4ba4ebb38939988af2d459b56424dc871ec850bb24cb8af4a59ba4e4dd6acb28c2d4b34fb55424e4dd272d54089ba3e6aa7d2f49498a433944c65430a32d6725d8bf4e49f08f5a97e57ab4bb9084871aa0ab5714e652a90bd56a864864a16733a4ebb978bd294a924aaf6691d14510e6e91a429f13a274978867f4faf44fa3aa51174fa3aab2424a95e27c9333a2e93ab42a65709c633fa4e338f637a2e0f6138873745d3ebb65b4450852a865232a4a3e9a224325374d116626d6a559645e95651884caafe678ee518bc909565a9463d1665a9565192e722d45e9465ace4ce2072950423d372fcf621536cf11aab13665956bd1a245d3794a955a07f26ea6469573714281a5d1749d76c1)
(br 129
(br 144 (br 96 (br 155 (k 4 5 0x2cc2988d3da5ca39dcbf) (br 165 (k 2 3 0xab21c97) (br 185 (k 3 6 0x49d5b53d4744d1f) (k 7 20 0x59d774bd1f51d271634ed7759d5b4353193a9e49c8797a2658dab5ed2f8f897a3f655d54d4d68f6923ea3ebc97a8e9384e6af3b65d7751d274bd1fb4e948fa8ead89daf6b5c950d10f2f44d1f51ed39b27621e5e2b66a15d75526839128e89a9e97e1c92a628993197a8f7d)))) (k 7 13 0x11f51d3b49c5a89bab592689373dce43166244966568f72f23e50676978ee4383dda573938b34c66f2504baa55a49d1347e4a979428f15222c9b23d2e314b1334f64ed1f4dd6652d9ed524aa49a250897e0d8b52d6b9896b218bf25e9aa3b31368be3d82b4f7375aeb610f2f49e9acb)) (k 7 15 0x272a2c94a08ad5d56752d2f9c925988ad2d459b561a13a4899b2547e0ac9262a121a89a0aa9272a295a66925264ca922a2ab55250ca44e99a9ca62545454e45798a5da5ecd8e8c390e66c960a12e3b90f252b626d12969799a2ab575454b89855e2648a5c774e58721d37928b14a4cd9396a11e6717e772265fa9648a5c9ca1c2c5225ac9e1ac1))
(br 144 (br 96 (k 8 20 0x55c8f4bc4de4a5268a9a96a1279dc95454d4b5b9931344bb08f2b8daa4c050db29451669891e89a1aa0a973bab9a424a86ac5363f90e4591e5f880a3d0d224c52fd6a40556518abc04c9c78c921b01b989daeb012ae48c36ca0eb01326927714ba69579a86a3aa8a6289ad5eea1d4c5b596a14962ed6baa9aa2a6b0144d31314989230d6a848b54c5434b5b0a5ea108797a7e918a5c9d3f48e029b94f2af3b8bb2c51d2fb19255352f2cf419d84db67579984ba5f3b24eabb9a6e55d614bd4d44d29346971f) (br 101 (k 8 18 0x58d5d4d2af9f2329bcc53f2aea69614e5572266e29f579d94749e5e49d571dd379fd6c56d4d4fe778313955e6e273315353f9ddec49d2f4eeb6a69379fdcc61c8955e6e1de7e176aea733167d5b5353f9ddac6aa5e2d4c54153526b315144c44ebca8b8544927c98ab2185da0331369272fab61b45f64e9a49d379fd2c10f01436964146295e87c3b4ecba7e3b93b5352f4fd4b938adb071d9b8526d6c1cdd4f4ee2f230c1a653b2ae3e47e0a4ee022af1f49c5fa68558be49c9d574de7f63) (br 106 (k 7 15 0x23e498dab52cc2b49f6296a2bc71668ad59aa45a99a912d221e824c49748d7e6690d5a966b104c99a4692aaf27cad262b15f99e11e86c8ccf272b5cc56a0c2669a4b1276b58d64dabd67010a925491274ad2c4b534a3e2d4ee4fb246489b314a32c4cd2fcf617e9f9ee4619a1e57e589ed4b2966b16256a2c9b4b9011d48347487244a9314ad26d9e11730e049d14553602b0a326493ecd25c64aa566a1) (k 8 17 0x1ed891f5411a433d423495e49aa4649543daca4fa744c992b52928f931224972cd621575896b055b5353493e8e89dc7c9312668abd5a29e98cec93524a292ab2a6a49ab51f3dce43d93e34a3a47d4719c57a5d271768f92657ce55a8f1425792655a0258d6b52e72a30bb2d5421928e966a14c95721c4cc9d379d88f4994b8f95721b2751d4f4dd1f569472f2760b32cb5646ac6ae2c47e9784db24ab24c9f2bc4b90eb312e57aed1e2ccaf0ee8f95e992991f1dc932bc8f95e49a64ba276448da991334d0bb31562689933133cce2c4d13882c52f4ccec5f9562a4c527d1e7719e5596259c7c933d85f9667b1663f93e4b26cbb29a67c7caf24d5a26d6315f6b44d4725)))) (br 156 (k 8 19 0x2d34358caa92e67ceca993b488b65ac8c4ed4955d3213daaaeb6963557112b5658a92d5ab192aa5a555a9a8e55553a1ac66457558d3d8cc95292521ec9733c5a922c94a4a4b06aa3249797ec1b48d532e330d0b19d90d4a6871f0cb5251f64a5268c74477162aec64c5964d8c111260b2c7ba9a8caaad29e8c13253d04dd8244a629b2ed7a5d53d4c6929dc062e97917948abd7ca4aaf555a64a4ed29919252655b0a329299589ba5acc44c4cf92b24494dd2d48f989930d0afc3a2f234bc64a47298298b5ec93b4e8ba5f3b52d3524660b45318f8d14a63b33) (br 159 (k 6 11 0x8e95f6b28c2d69dc164a9789789d5c92a2691a3a7724a97a528ed1d3728692a5e98a9a948d519aa8c945d92651cbe324a54d4652f918a1b2cbb28b254be3b27) (br 162 (k 6 13 0x1253551d13b47e4a40529a69aa971dc609aaa1c5c8ed1d3711fa4a825cd334ed2f94a629aa02ada4649465a4b0154491cc61a56e3b27) (k 8 16 0x10129b190a3356324661a94892da602a90a0cbd4d28c64b563248d4d50e6223aa0d0c67dd602b520264a6a948cb2eca699f3b1aaa6a5f5b8ca4632c97d6cbb8ea3ecd0a1a8e9ac04d19289ac061a4355b9895b4ee5291a8228d0d4a5318fb0425f294944a55992b4492c05521623485dc4d234be8298c3421e5e5f864aa55d2ec9789a462fd598bca457e6a98a5292a4701608c92c447e4a8ea82d122e9aab2a0a468fb0451d1d929aa60c059a1232bd1d6a983015accc29a6eb44c14c64a8092f28d43192c19492986a463252550d2f8e82ecc994b0498b562e9b9314a4a9ac6658cb56e9a518c9405aa62d5592c648ca03230d5496028ca530d1aa65a4a10f193452997c764f511826aa3e97894a0b1347eaea3a6e0c19496aa88c998c342a6ae4a687010bd51936649761a264d34438af2f658a68eb47404c96ac664f4b))))))))
(br 128
(br 87
(k 8 17 0x52c6697a5985992c9781ced3317a4ca624bc9c096270fc5757d0248865b54a11aa8ead4d14c85f99721236b54b48d8f292b351a10c5f29c975897a1625ea6435a3c589429699acb43c8cb3abeab94dbba6e19a5ec6e62ad8be0cd8da9e7e4b853d31b3aee4392e63a6f1b2369dcfc4fe77394b64610e66c6c6b2b6a7a6c4295aad91b4957f9f8aaaa31b446464bcee4e9309755c8759e361624a99a43c6e6e2833759e66a38a3b2cb3c6c65a3aa3a6e4dccc32e63394b6469f1965d90d5a97a2d4bd2773f17d3125e4e48539139939aab5345114b5252f646ab)
(br 102
(br 139 (k 8 18 0x5a512218a2bb8f64ba9ab12a4b5162c12cc27e720774d942b12d4bf2cdbe16651a845992f3b276bf276b56a82f86f4d86ab12a18f6b12fd0e9dcc54d25d9632d3b9184f676b18eb555d5451464c542d560ccc26d432864bb2c9292f3b2eed21625ece5455253d285290c7872537d24aa1a7a50d3365a777360851a6d3b4ad9e0bba9ce5574cd434ae624e54391c9c4ec9b143b9a84776a85a53760cee4a4982d4b3c08bf2ced631cec4f983436f845dac9b518a6a6291ac4a1162a32ec91ad4c165c849ea52a6925476762d6729994f55d434cd1d2668e8f49dae6616febbaceab95c6099ec2a632729b75aa832eab3349d2bc393d2cb4313951475609aaba975a6d56fa4c545286a7ce44dccebe59493262bd4ee6e13ebd153651933b32e471b) (br 145 (k 6 13 0x4b44ed2d2856a599275e843accb129c53ad50a2f492ac443a6e9faccf71b099a364bacca72fcb19d9212431da48a4a7321b2b5451d629392e5f96acb122bda662caa132d2d1d642c1) (k 8 16 0xa5a764993e324c167c84a3a76a9b7c4e5259da524395b4fe8e3559e25c8751ccf8e8bb2fc2691e68a1c7518c6f4a51d27e4ba4c60a7292b3e432728e8caa64ecc1475534c64f3317637d4332d2543aeeb58d54993e3059e0a1678f66496259b5459b7ccb8ec0c25d626097a478b15d966196b105760a9aa72a4bd26eb3475334389b2cc873788f0a1354ae2af3b3390e9bacc509524284151af44d965538574bab221c8f25e9a51b0427e93ced59479aa51ad51d678b34c42768f354852854e29cee5150e9b850952c14bb3ebe07d2867e98ac4bd262b5141234d528c854756a28c851ed7acf498bd28ca72ccb55646a9961dd9533e9b5f0972ccbd2a6bf294753f1b)))
(br 142
(k 7 13 0xad214a1354266aca1c915897e4cd232cd3fba91b4cd3f17f51b4a7425c368f27d2cc9b589a210ab14a4a1354d148d1493a36a4aca22ea3a06b34fee61aacb594795264613a569423e922d520775596d3210df32d925197f2d25a8191b4b4cb918a15983cb3d232cc679669946522b5)
(br 147
(br 67 (k 8 18 0x1435a54b0a5d558360a8695863ad92d2f66217f5b62cf7112232527292c642422d8c13693ab118264aa4bd4d89d2857e0f7114951b32d2e09125a1a90a5643536c12fd4f3b17a5492e9302456289284d16597a649450da48cec5091e94c84a5c35824ba6218264c85195d6eeab09d25d965f9925e92128d331434f5259da3769125b4a4299e6c444f25a702319a39123695e1cb48f231a537d28a2b292a8f459d8a728e86b18d550e675560894d0d4758d335566317090d0d822ad2121a90d0d962f4cb284b129c48b2a3a90ac18d8368b64888f26d8f551d623231415e8c1508a12143a90abd2555222c9b5385e92aa96397e1531b29d214959221a90a84bf28daacf) (br 62 (k 7 16 0x27562519ec58a4237d1b495112f4de146c12f4ad3dc5c1b4ee21896358b62b87e3794e479beab18e930bd51a96ac92acf12115653ac47925676a0853aae8e1e454ac52125646498b11565390a50946c12b4d1254a918298a32bb12abd8b8d52359e91) (br 57 (k 6 11 0xa92b67acf48c6b22e67a4721123868d69552c86a2e4ed1751d23908cfaca96284a72ecf23592a91) (br 52 (k 6 11 0xad2a4bb1ac952f446cde3da4649ac48d99667a8c46d9e86d2c5892a5e890946c12245dcc4bd8b8952f6462f59e344c733d2691) (br 47 (k 6 14 0xab09ec3545565556092e3593346e631709ea42c12249752e1a4851f3b23688c8c23d5acf176479262733b504a594711558c72f51191855946c14c52325e2e12347ab59e91) (br 42 (k 6 12 0x28d8244a625ec5c53c8c5aa4c2556a6097acf21a4e5119187725cad21a2d8d698a225e9bc35a1a578b8a9cc489498c92b59e9b) (br 37 (k 6 15 0xc145cab24c4862e55cc4518f6cf2da98c8c12a299beab1ec8322cbb28cde24cbb3b8c1254a3344bb5398e15d4128c7b3559e91) (k 8 15 0xc1274b510d5589dda62e498c13259f4548c565214f5834cd1b8b91b446462f59f3112a196b115c7b2f6462ea4c9bc6891e4717a589be5716a305624aa9c91996975583c8cb58a43234ed262f49715558a7a908ba51b04ac889565214a47928ed3312322f67a9092b238b853946c12b4952a4a18d68d92ab52f59e9128e8b853aad176091798851a42c12f4c9679214c5119193d15649c84499e44a8ea7b08f5594e5195a6592ad51a22ad333552a4509318cee6394e55ac5222d1568b99e2ad1733eb22ad1733e8a2466f2467b2accf9883797b230bd3788f14cdf2b8cb4b8a153aac146bd378d518cef170a3609524a8a15a97acf488dc8ca2221a7b1b4899d92621ac11ad318b91b11e2cce531446462f4ad678bb26c4594f230bd9da4c1b88f238ae24ccb6f94eab07719ca755582989112f4cb91c5c6a9825eb3d2241))))))))
(br 77 (k 8 17 0x2924fad4d516698a92accec4994d5755114d5dcfa67a6250dec15ed24c60b570b3286feabd8e772129a565216086ad54b3286d25653d17b052143793eb5356633316555d8b4858361d7d4cc88cdc5ac9358b075f8b8c12ccbd3559e2c5594f4549665e897589ec2c4c196a9e92aacd562eaf9bc4c9424e992659214e49d589335487f4cd7a2c54e87262931214f5825495a6497acf9dc6ca6a824ed5b9ea66a8aea82888c6d3b51e964f54b414a5a0b3b9c93b5dc5fccb9dd1c9dcdd6d9082d60a8da7a90cc56f9689096b1b1214f54b8dced334b69f2315743676af890a5a9490f3ba383b859c850e498df3b8dc0c9ea765493b9095757ccf2aa285552ce6e45eae52ebf3b8d882a7a8d942305694154d35677179989dc6e0745) (k 7 16 0x234bb08a42aac486d2243251a485bc921576b2414452050d21672b10ca9290a82a64588b1a2a0a9d2849ca069692d9290a82af427dbe42890a8293234ab658b1235822349f2c532b5027642a1ccf48d4e4e94251c6c50c853360890ac4a1658992256ad5))))))
(br 130
(br 137
(k 7 16 0x1924e96b314a53247851aab195045499266ca4d19992923ca3a2847c0e7e4662a96cbc4e99a28eabad69799f512a298a74b493e9799ecd999339f9315065b2513b99a7e45c8727d2f2632d40d3f64952a084fa46a99486ec5c8727d2f4fd158cb7c51ea297abaa293a4ec9d92a629592914b62a7aa93465b11)
(br 87 (k 6 11 0x4855f4b4ab24d3b0b59899a4468a1bf3151465d3e429f8d1968cd4e62b2309b66eaeb39255348f37ccb2b45154fa39364bace9f91ccc4d91f25c7755825ceccb51d0e50d3f03) (br 102 (br 104 (k 6 12 0x26ca925cbb29c4f94a5397a5da7e81843af4a78aa642c4bb99a5a8527e9097a4fd62a309f999468aa061dc95c85035889f2c576cb) (k 8 17 0x5362e92a473304fa25960ee993e84f932cb628629124ba64711ee4a1972f47c48c5d461969d9228fd1d716fc845d9be629969292595898a4a9f1dc938fc0c81a569994990d049da92628277535a4a36fcc62e2caa6cc543554c54bd4f99933958b313b98b7d2b4ce4a0cb216d2a9cc6473913113e5da56b19993b1629899f33277234ae7209b97a4a6f88bcc46b47d96b10774c93a5191ea7049cbd2345c9f4cad4b3132bb9091f48e2a4948517a5294e5d96a9948c649fca44991e37d2f628dfc28dfb68fa33d3f23c9d2ccbf92892c8497a4b3345423cbd24e77398c8c54951994aa445d664e9765883ea632117653c9497ce52d4787d16a53a247140d321f44993e45d0347d36b1123588a981a9cbd22e4fad5bec9)) (br 82 (k 6 16 0xad1491652931c894295636b2e8ad1264a2ac4514a92765e92a564f4d15165a8ac443165a6f9326e89689f8a922bd534c7315a25a881a6745545633122b19) (br 152 (br 67 (k 6 17 0x244589a2519662f4b34ed2333091514d18895192c0c32d624e91e4c9465399e63966489ba6898b2118a68cb515) (br 62 (k 6 14 0x1230bd8ba5e958df91a1b390df48a07451624e91a3253223e4991e3bb2522629bb210bd48e7217b39998b132643190bd316731112288b4417a5594ec9484a34891a4e98a68cb46893b15) (k 8 19 0x11f40d1113e5599e49d8c6493921525589a24b6233b1214c9216f94668d3c2ca6a1662ac9344ad4652759225ac95e9ba4e45a93adf1765aa724eb2ca3588bd2c6220db2117655c55a29b092b457a21592224c95a83691a30927212d56223e26cab29d92df264a314697c64d10d2b167296c45224b02462e91a5692ac486b25039c848a56b1374c50da4e996c9908c9a28589126e98b39889a232511968d13748d2249d8a9542f4bb6f99645c5719c7b25ca308ba47396fa669290a915892f26cabadf034b515889a25f0bb484a72d479649ba0db210f251ad49d58a224852d17663c55a20dd3153224a4a5190ab10bd6f90ac934496c45226916a8a9ba40c81a5a916486397696a44c5889a273))) (k 6 13 0x4651153d254a4b194ea5aae1f4b38b8975354b8f94b91c8412ec932cb32f48d0ee4bac4f61625a97b194a4c9378b12f4b343ccc53e42aaa7a86a6a4365229b57275974e64b030d192a7b2d))))))
(br 129
(br 85
(k 8 15 0xc5c450d48464a522829bc850d9daee256a61ad1160e8f271629ea421a2954f460e8e93c85221dd112fc74608abced9b28ea7dacf61825d9dc6f158c12a51e2ae53a4f2518267c4493b552211e3f8ef5725d272fc4ca38c92ce3a304cb4452b474608f61f91f3b93860a2292a9e939ec60a3e2687043b0727cd87b89af6a58bfa9ed39ec15c7f53a9f5737e37a3c90a5a94a4a8eb7e765ed4b11353eaed3a3b3b5fc9da3edf32eee056b04bd88a5b3b4748e8cb588d64ac9ea623b3b337134debe9b1aa6f932658a95e96a474659bf31262449bb2125d622643a91d48b2da2af0891e522525824c81e57a4c982912ed1d9892d454990bb2b61a65b0652244bb3055249c48a1d136892aa5)
(br 103
(k 8 14 0x2cc59b34c52fcad10d6aa366e94e47a1c4ad47668ad4ae4e1aacd4ec5fc4d272b652a9090a3cd52b5534110e3ece53125a97a36a38879d8bf31cc52b4919385094a6394e91316622a49f2f4a72fe261223e97e89ab4c53542957e62a863b112d28d93a6389d2f4b52b54f10e4bced224ac41cc54f0768d90e25ced4a2425ad1d6749c2da9cbf12297898a12a4a522a8da9c8b106bf66b044b98e31d663351347448c85324753952454c950a0a190a2644c8b86a9cc76084bc4d5ac9)
(br 79
(k 7 12 0x874748da3acd08797a8f1312e28f132bc62b36529caa44754798ac49baa6a3858a4487989314d94746d5e4bd478e9692455d274a3d152d89c444c90ea692b252598eb371668711ea7668dd4b63a161a68f659a929eb3495c746e91288c4c4de5e21cc96f91e4d4c9314bb65cc68f21)
(br 73 (br 169 (k 5 9 0x8f95ad14c42833149e3a86ac4474adc9d3758a7a4ed6b9797f1123a66a3ec9) (k 8 20 0xaa95a9cd9d7f47498a434f19393cfd5719abfa3aaba363351d3de6d4322c8ecac96a729aa62948264b548906339aa334a13d91e56da431d365799b412626fcdd2d9085dd27b4a82b128296b463a15a47d055586868ac4a12a4af354ad10e97aee58af4588bac5142bf88cec5299a4a63a524994e4a90df2b49662e363dd045c4af296362c2a4dde3b6922264a4a86a3b559ddac66a3a18ea556c770c788b753f25e775f)) (br 67 (br 163 (k 6 13 0x5dcb14aca5a5a9ccc44be63450cb2cd9a1669bcd5459886b32d5f212b69da56bab06978cdab69da6c8f31ca929caf90c9c4c4a53756232d5e23d114bd671d09b609925e95f13) (br 175 (k 6 11 0x1553343756264a2a59c75130b3304bf31c96958326368eb1c6d69c8f37d363055b2fc8f11e8eb1cb73b) (br 181 (k 6 10 0x1670b3b392d8f2aa8eacf775bd2b18e4e6ce31c97bbade7b0fec391614b875991e47596325134e6ce256a54758e324b314c42a2d4f2f) (k 8 19 0x17f6350f9695a362fcc765d73516964b59ca7a96b398c4e543b394f273678d9ec2878b6383089646c6f2ead898a3686b2511282b2a1b5526286d8c98ce6ce16c9b31d67b786396c9b23ca19ed1b93864c6d112375558d2b9b9672ab9797ceccbb168d898c850d0a764aab13b3931346de49ca759c8b1214b6cf3b65d1346d934acb3a56c9d0c44c33b1a36a1a578723a89a3773131c3d2e5f9b17352f363191d3d91d14e9b91e6396caa92f46cdf64a3a9b0c72cd92aaa3a7b9de3c32e5e1a2265232faa89158ee23551b37c5399659cbd924ed5b8ee0c89a3a1229cc45154759666d394763609619b073153ccda58c722ca72428ea279b9590d18256d4988a5268a633908324622304bf898c186d54909bf630d1909218994b3561ac9282286d2aac7497cae7777)))) (br 61 (k 8 19 0x5ce4e98a3a898369bc5f152c715c9399c66cdd578da6c14b31336368eb06b350c8b04e2b8ce3f92744c8d47aeca198eaba6ec1b2c26c915499a62877136974dd624754a0691f592975697a3f891132468955ea6c4da958e25c52b1d1e0ef1322286c9c93c7458b343fa9576334a55dd1d23a5894ac714a669bf3759cec9085a55559cbe3a25d4a6685789dac3351d4da9e0de33c9d574dd76b594125e9e9631116297a7b1d336775306f98f9b4d9664591319d4f5dad612d4dd365d93766c8490c9c446d2aaa5b1d44e7747) (k 7 20 0x9b2c4ad245130cd2941b0adc367d3f9da2653d935ccb667c7f4da369585d91130536671fd3fb3a9c4ad4b26d4f87306324fe2c4c19fddc29d36899969592b446974716a1d8b6274a7334a55d8bb479675cc92d4c09d776bc5ac4d7f5cd670d82ecb1188ad2d8dc6725aa79b12925a9ea9ead1b21a92ced36052dcd379b04b5deac8f18d165fc9c52a4e058a0c739da9695a9d22c7)))))))
(br 100 (br 137 (k 6 12 0x48c50da44bc879384bd174d93567b0497d14b599d242af45304b58d8c130f452d6674109199ad3290bba5c6f29d4b12e879d93e525651dd3b9191b48d9f21) (br 142 (k 5 9 0x1565396632d625692f4fccf4c53b3924e6792933d3b97c842cd22b5) (k 8 18 0x1aa67ccd252af2f52d4524a97c7c8cc5c978cf3562f3928a5a97348d4b908cab04b3534cf9c9392d6331b22e8ca963049d2d53b4e45517c589a4a59cc2c5824ea727d8da7e52e662cf234be422bac12374518a92ce49da6691c850f311825a921274b5ac860a4a8725eaace460da5592e721a289aa4a9d1b497ad6622a4ab2c454af422d821dc8f4e8f25d9523056a9b208cb152608c15a9234868aac85a9e6629b25867c847127290b05312a8b130436a8aab2f417a3bb0531a28b648cbb909235a98e9b2f8a2b05312d4a592b69564182a6a1d6298ab3394643050e67a47213489da367b24d2345c60b3c5094e873991754c609635523f875f569276a6ad221e472156460a7290cc5193e9230c14c62e56d3f9dce45567260ca44fd4b9d9564be47212429cc652327))) (br 96 (k 8 14 0x4452754ccf47d1345c5e91b48595515714d890c4cfa4a64e07993c452952ab49d8aea8b492a483939be089aa65e8353d3b5268224f6d0ad93adaa79339da94b6c565355143b491b4ce82246979e6420ab4eee279989312d2a0c45214485d64f710baa857993d55214fe529109388e4ba947d276913d93b4a4c6b5823e4e3394f2fa984bc79b4cc52917b132c62e45d56bb13319485354b597aea267172668758a9621ccf909564bc46e768733d332ac2aebeb4c5e62117cd8b1354f69b0514de9b978aac5d626ad4c0f69b2e7175897b3b0a748a4251a7aab25e9ea42cf25e2b72f589aabb956678a292255dcd559da1e4f39) (k 8 15 0x12f4c44993e5599f5919e691362ad5e0f31d2750f4916a8909f33d6a2453b5ec6412371474bb9090b2908993b93a46a22f46d052ad2bd3c8d244a44df06922522c5a2893a62bd314ad356722b456a8448b1448b5643112269d976106bd2b49158cbb939be17a629ab272be7224c8d2accf1f49f21c5dc4c9193eaf908af22ebb27c8ad54978dd554d52464e57ce6520fb392ec9f0ab5a93e912946aabe32a9127658cb9c854c9daa0af9ccee360bb8dad53f51432c465228ececaf8dce48ba4727988a4a95192149da464ed4993d44a9176d4a462a6aa8e8a98dd144ee3a5795b535313764f3988844c9b464f73b1374d226632bc4895e8e91d93a268711d536e6a0a32b5a4c9f08cc9e768faac10f498ec8e42b1))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 114 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(113, true), (124, false), (118, true), (115, false), (135, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 119 = 0 := hmem (119, 0) (by decide)
        simp [hcell]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        simp [hcell]
      · have hcell : c 136 = 0 := hmem (136, 0) (by decide)
        simp [hcell]
    )
  · exact use [(113, true), (124, false), (118, true), (115, false), (135, false), (126, false), (105, true)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 106 = 0 := hmem (106, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2.main
