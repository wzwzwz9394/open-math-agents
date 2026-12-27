import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H1.R1.H1.R1.H1.R1.H1` (p = 114).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1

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
    ClosedState 114 238 (0x4a0000000000000000000000000000, 0x10000000000000000000000000000000) ∧
    ClosedState 114 238 (0x420000000000000000000000000000, 0x9050080200000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 135
(br 141 (k 7 19 0x2a238cd51d05192e6299a579a653a1c57b566a5665ac112396aa45894b15e4fd0e46ac9238ba3b210a726e6a9ea1691a3ac92944f666538c154672ab8ad2ecc1324d39a86099339192aacd6164850d8bc2433569425394867eaa8abad335495514ad5b2a2b0cb539a6863cd53985c6418b5b2cf431aa629774b9ca3aaba4229ac7304d529c9f34e56304c527cd326e4711) (br 96 (br 144 (k 7 19 0x5c545287394f42f25a9e492afa595a48fa25094e5562ceb6ac7792f2591a5095a70649539426e3410c1a8b2b2653fb5ae6444d5266c7652929ca8a29687a0d656116b2ee862ad7b5accdb1a97470894253955913318ab584ea50d1f22ca1d2d2743cd42bc9729cd3b59165ad4364cc329e9634e572324717) (br 136 (k 7 13 0x52c52e869ea8b254551756c55c6750e96b1b1a4f54ba8a2b2b08730e96a194b1e53d95ce4578f22667a5894a479aa3552b4b94e4f4b127b71619a723176156c5374a32ecc7a5855b14dd28cc72ed6327) (k 8 20 0x29c994f4a9166549772d2265d96128caf47d9aac82b6f252cb238b2291a9e7919a1b4595c4bdb4a5a89166c917ad6b322cd642df8b478b2a19674992971524ac992a4c967a2b214e59d2cadb4aa3256252d14b92a5b5758495a3e91a5b439a844c955758461a9666d2454d4f92a5a99d662b411562874b1accd95ace59e469384d5235050e2acd651d2c2766a2f682a3d64a3cf45d88f5254ecd928cd56491cf4a3969552d52d14b92aceaaa3eada674119b2319a59ab247c2e2b390799a9624d5439e94f3254d51c9c993359293d525354e4d3919239393d176c98b94f4f4a396c0423c9728cd3a68cd28c4d68699a1c55aaea9a6b1396899a7f4151d6b156b5d3461aef398f8a4d34a6cb5535053527a9ace64e4d5272ae2f09))) (k 8 16 0x48d3f2cd6b0142519242cd0d63c90e66b245cb14dd26a8fa3a296879c96242cbb56d3f0bb96a4e909ec8ca8248a43396688a967395e9162a4b34051931cbd699392f4b12d5baa32028ea2a1926ec9d1f45e124050920284a1d2728d059cab427ecd484bb2f4c337562568a2b4e0218e6199a58a14992b5932512549c528c6a691259ac44652ba6966b9638b130d761394893942572c76eab62e4a9264bb6289eb15a711272a689144d194b4a95c845887ad956b32bcc56986995f19233394859ad5)))
(br 138
(br 96 (br 156 (br 144 (k 3 6 0x196d3cbd114ad23) (k 8 20 0xaf25ccf16a99216ab056d9f32caa561e4cd2d53248d9e29caf3358655a049799a48d53504bf3332f33503d5095a1c91b3d954096a1d0a71ba99cc8c4a0887256cf264ab4084ad0e5059e810eeb44ad0e67956452dc2175f2bc99a58ddba887ac8996697e2831f46d477113a569ba3c96a2649d23cce2886950451b7451282a29e4fa21d67336de4fc95a7eb3cbd4d506b2bd12f54cab4445e44dcc8a34d146668a6aa28cbfd28cd28e5a47cab4b48fb0cf24bd5348cab6eaa42d5454cd3791a2295a1749)) (k 8 13 0x49c45e93372aa9ba8a92cbc12287a58f29b94f97cac4469245d1b4cd0b5c50614a4ccbccd95899133495d8bd16481445ad57452f12992252331186559964bc97d65239595e264892dd2226ea2c45175dc842c77956a922b6b24855d615225d841a7f2f6144514a5ad2491aa8ad2ecb512289b8d0466a968991746d0b44c2a549a6a833341850502a321d134882d69aa0ccca9a228ba372717f37568a4952992acb730d7709)) (k 8 17 0x204489028d256dd2f58e6d85d942ad6184bd423caf4b32eda646c9ca8c996685f976992de42a9262b89025792213ebd29cbb2bd9a52897af4b32fcc70712bc81244db5e89cb358f1b2ecb730d52146bd2ac5359a52952bb2cccf2fcc32dd426ec641124cab69a6690b4a6728b951224a115a89ca46695a5b9baac9b70b45e36264cd65c246797e4c8a294648b6cc332d2f33c1965992b4b28d2f4897e28cbf2548d5a552c734d5b11))
(br 132
(br 141 (br 96 (k 7 15 0x50a427520cbb244509964187a258b245d7f485222a4a3276dd29e722ceacb1c1eb2ca756a1c554eabe9ba4c9224195a8119a6393a429225d88156ac49c96a28d134850b6eadc9ea8a9c8a2aa55d6169a33539b88bbb58872c4cdb2939536be4f6b22866a31ccb8589ea9ccb8bb2452cb198a26ac8aed557d214bb2d67aa5) (k 8 16 0x4fd392dc25c6d4c56eb5262254913daec445229c9762ec9158848a1c812dc4bac4a556856a5c544bb2deb22067a7b1b531649274e4bb2b56ac71762b4a52bc94a9a85a8ca6a237525464cf52163b745894a16248932a525d76294895689764898b24912b53927eacc856acb0a1a84911424aac45092ab50f66e94ab95db6c2ecc927d394b94d644a1484da2ecb51dc5d93eb1284c9988b909951a42bb040aa5925da62c73d8a6a7d4b4fd3944b345d84ca5c5f534895681b4a1a6b24af2ec895494a2bccb2ed9a294ad1134d5656ad3)) (br 137 (k 7 13 0x34cb52bc4ed1e0c399d372628f3349cf62bc8b97b2d64f4dbf8a3ccd171871f19327486eac115e1a64b95f334851f60dac608c1678aa95a48b04af6999aa313345d3d4ed45186339932d28e8bc85835715e619b65f946b711f9e95a8b8c133cd32c4a936e4e34e5311) (br 133 (k 5 10 0x5fadca332c304ad27b39639436499a6dc7c2c4cb36e62abc4517) (br 139 (k 7 17 0x2ecbf19a2fe662ad43938a9a4e99b3d462fca32c5431ed61244ab374a55db046499ead0b54b91609536d3d5ad6d7b5cd3354c3256a5697e55d0c9d9389095ab516b335199a0ee4b93ea9dbd8727639ccca1c9d76cb1295d9434c64eab95311) (br 83 (k 0 0 0x0) (br 153 (k 6 13 0x1512762f69aa933d52d47a69494f521bab04a6a76bab2c64ca0d36aa3591e98ce461549a6aca4a54da0a8f4313b535636095a2633b536731f) (k 8 20 0x1836354d3f17f608cf4b0ad63daca30b1d357b63a9651adc14c675acb728e9651d3bb1ce452d3b69a7e2c73b63d0c50d8e4b8dbe7d8b2a4c336e96242c131da7110bf52e82a8962156259764c53da58f74d29a5da97414d5731562ee9a11757a3d6ca591eabd4c3d91ea595b4deaf3b2829d95b52e9b7f29a9d94da4a7a5368290dd5821933b54d414a4a0ab4a9a7a62d551b6966dd346495a4f54b36e9b9d19236e9a94e4c4f69a94e24aaa9a534fa8691f7f276a9a525550da6dd5962ad3b54d4d4a490a7a2ecc9a08aba38bba6aa6c12021ec894c4dd94acaa9860aee9aa317e3c8af4392951962a5ab686505292eaada7698a864c5654d53bcfafc2bc6d28d82a0aa298b345c96a4ca625d97e33596db29a94cf67231ccf2964388331d7e90b04a90a321c43c85822ed7e6798edd2964a8cf31ca15fab46dac62327)))))))
(br 141 (k 8 20 0xb5485459898eb12a5393540f2bb2c4955a952c9058ced4d4e58e6d9929a9ab19048b2672a88c998a42d318a2e4b1a6a62ad94a4e5ba2c521658872aa418834c95aa3204b125c4895a41962af1219ca5641adcbb14656902245695292120562cb0872c55e2c56e5db1441851ae4a9276724b9395b8834f54e95b55822b53d2254d295313749e9392a29d6ea9a52ae4518a1ab4af286a32a50e12e51a1d273d9022a4795a54ac10ad438c6a6ac58e095a1d2154b1410e91aa4a52b58a53b5429e5629ca349e725d95ac169c4454a5a908a92b5924a4c92257a25c5c98a7b2245454ec94859a5a897c45254b53532583131254b4af48ac64f89e91966ae4999c85393ecd272a932d92335454e52d326624e531889312b56a1329dae2914f45396229d2e5099663b2429d0e518a366a7b3913d9c93956c45830b) (br 105 (br 150 (k 5 9 0x6494692c4d211528994b19156245551495396ac989976c123293a3a9cc0505) (k 8 20 0xc910d94a32a922698a46c115e54976628971564bc4c8731ca34bd831124a296c12b6228ca7b010992a5666589199e59c4482d0d2f32d8a66891ad2cb5a92b4dd2f28e95c8c2ae8f1328e41a571f2ecff0d521d279da6ea1a5632d4391c0583210a9524bb889fe868ad808a910e7f959524a980b0643450599965d98e578cb3056a54c052f909218ca3e86a0b3f23260a22808cb04da7e4499e48d669928e0297a0a8ea1ab51525aa0ac53344ae229a8a72d64697a3e2969921cd52971f7fb06433957c908c1486268e8bd2bc978c86082a95e995ac85195154d808a92b5015360b33)) (br 102 (k 6 11 0x6099298c2d290c985a631945c6a99292983134144bccb2a4a182a4647c9d92e95bfd238ca2e3555715f2589c8419297ca52189a722bcbb32ca30db97a4b138c9218ba6327) (br 79 (k 0 0 0x0) (br 144 (br 96 (k 7 20 0x14b4ad370bb93cec52caf4ed614cad254dc495a6e4e5619dd956b4cd591162d8f6a193965853b3e9695a772f26e96cd4578af618a129d9e2c49765c8cb8a7250ec61566798f2755cbb5f4b2ae2aba8ebb9716ed2e5618aa5aae9398f2b9b92b978a3d2c65c9e47110a29879324b69a5c7c1572728d332eca980c5c328a2c8ad25093b3c8871ecab659524cd868fbfcb186b52d3b4cd27a38abd2d3349e5713) (k 4 8 0x9fcbd530547482c6458c445895301)) (k 6 11 0x324b1a86304912a4bba594b95887535631112b88c7488a5b1927210e67b04ad2c6224b4c92d63b01)))))))))
  · exact (br 129
(br 95
(br 87 (k 8 17 0xa74ddbe6a9644b20d6256888b4e90a6e53b7ccd5ae025ccec8b23a90a76444a2c55219b921b393b93aac57d1da1a269388305d6311db398eb7831d9d6f49d3718e1bd399c93a6e31cb799ed64b2ac31e728e95a55d0c47511096cdc86ee14f012b480c750528a90c46cedf9da1c21d4356eeea9a7610ec7e1d3b0a5b7da750ccb43ddca7a789da8725454a1c76be262a094f1d4b67e25b3920cad4066f0b051957392ec6ea72ad609314dd294cd3b49c8ec2d135c90624339474bb58952ff) (br 102 (k 8 17 0x7fd2d514dd414b46aa7c6aa27634741b4432cd3e9daec4f82565dcc62b2f49d0b2631d4c9154fc4553e938a327e1731659156a9beb909f518e26f972a90a718c94a1c29d9e96a6f1542e56456aa29576c112a42d3e4150b2932126244c95322d29fc75252cd0b0db216a88ea1c931275309d28662ada7f0b6f8355432142d82c926e0c997aa6a7a769bcc5552ce4a0ee93b5452966df13ecb8e8d5031cbd9e55e7694d2d732772d4de4301) (br 127 (k 8 16 0x354c525c9d2ec7d21c474a5989aa14b315dac42b58aa90a32a44f946bb8a8bb8ea4e89ae4549765c9972913a5c8b39288365855966b71166e966ad121544aac08fa9954b242ecbc8daaac96829a92d4ae6224aaab24c59492952caa969125332349d5d64a6ab2499a4ead1925298abb8692b24a36b24ad43616153a591665a1655ce52910e4b10b9c996670b59cd8cad2ee2a52d2750537069508fa594759889ba5b312ce4a86b2498a4a9ba833907d434a11a59262aec5998a4ccc53e8d24dcc5d4ab642c1) (br 92 (k 8 18 0x4396ea2b7cbb31c80a724b5399899e9d12eb394e63ad454c4ad4b2ee9f2f5151d9c851a7c932acb7155274574cace4b94e60b3e622dccf4bd554e49f2ed454dc5dcc463c76531510e55abe5b99e63a53051572726e50a6257d874de5a82851cb4c72729d262a1a72b58e84de9ea2a3b390dfaa965566728e93f318ac2c16edf33e5237e6264c4c374958b797c55462629c9e58e5d90b24cb721c7f11d4ae16bdaae5196edf10b4ac6b4ed0e1c4a349b1ccf4e8ab156978ab5bd5ca314a4b9328594e51b1d8213b49eaea28fe56b3c9d8b685b1d5311) (k 8 17 0x13b50d932accb182374c19d93a65cbc5dd439db1c156a2a5a2ad0adf648993560225c63a15625552d4e9424ecab5d9463246496edf444a3284e65ac742dd524bc5b93ea9648abadc5b92c5b0a35b94e2dcbd824585bb0460963310df5482dd464b16c8b2ecab60ca4548b760c4429d565ba4f213e84ae5e9d956c1156b70ce5ba4e45a5c9d92b5bb7d0f131be44c5da6293c344acbb98c55825484f98aa9152b1284ab94663b062218aa9284bd99686a5656976c147652277251832925a608939965d9272f4ad8f1124a988c79ba7e95a5a9dc2c28a9edd45d6bf695056aa893a96c7602a5)))))
(br 90
(br 128 (br 144 (k 5 8 0x31289524a90cf32e6231ccb578a966d2c5b956245276a9766399b3712d989663559ac9) (k 8 19 0x1412732d4dc166c729c5c97a649aa51a4c6aa7e5e26357126c70856697252a9c97678b128c2be595c4a9a2a5a51a94af192e15b864a4c6a9c25d97a26d924aadc52c6f5396e4bb3e7626e9dd049ed14608c1b4a8b31131639aa65ce45a68a98cb6171b4cc33e76b5abf072b227a99d06ea4cf22c6b02a2899e6daf66975525996055dc38792e549266fa5553d4bd33b99314cc6aa92b0d56d2266b6dd54557431d624a99a9ed06be255671455c9372f2c46ab35926745273acd25e797343cd54650cf449925ca54a396c74505695fcc96a95a33d962948919e65cb65e28ccd4ec559359e9355188b66b3c9d9965dcbe0e17766a7ac186a92341aca76cf192969874fd7367cbe372714b506625295e5d4c72eccb33c98b263a15667d564f0d)) (br 144 (br 96 (k 8 20 0x524a14353d2f2c4acaa087913513626c6282a1a451258eb2a48e10f331624895668e287312bc62b84ff9c8ff386563855b4b29213291868cf265424e55b7d1472b5c251cad89a4e7fdcccb8895668ea0afe4f50d506e2506723855b690891a4792866244ce162a7aa4cb42449d13b489aa4dce42952489558ab35616dd0b8a46767fa6a97a72568a3a7295adf86142b7cbcdc244969e56b29a96c4e6225e9132e7fad73b5cd272771322648d061a3855ac9) (k 8 17 0xd52b45b9261966aa44cd67d6424d9a57d24658659aa56a459e790cb37d6e6e902668913359e89147316265d856a1ad52ecc57f98e4d91b1747137cd566aa4668cd4dd4218aa18293a9912266996638af4169a4ad1d244c5334bb31c31d77379888291eaf3fcd52ecc74b9bab11399ea0aa494b46e629684b96e82a6482964794dd2d62854a8c2a6c64ea36ad6e8793752d5d84dd2d38cc462de56d5253d25449b758e66b8459a86132e10cb7f916489c36d1ff616285351f2153932c99448d659a6c59b84cd1c2c5a485ba5e4c9aa65bfc11ab72651259a6c4c9966aa461a29a9cadcb5b2cdf26426485489c27fb1446ccb37d8a5345d37eda410a75f5378da5a4d0795ad133346a2649a592362e91b5f53758c9d5b8896f9944da5ea19968d89d46d6e6fc3662c9)) (br 112 (k 7 15 0x5854925f31292a19929c9766399b41145505494c60e2934397d5456a362ce9eb3e72979725d9074bd8edd1492a539478c5236cf3354625f1f49d1b44d8246d1d23a5d97aa15bcb44c5414b56d133555087fa3b555052a14e83b3dba5c9762e58e15685b749ca56b9608a346d072aa9aa6e991c451cc59b1504a942b7282ad8f8b72b6264c4952e4bb3362b05) (k 8 15 0x11d19a8113666a170510293c357110d7f897a5a918ea0a37446ec2388d541c7148cb4256c248c542462b055c883a2a82ae5533921615a4a996cf2ae2a254d528e3a8288d9be6ac4c67838dd5594a8d541e2666c741c73a49d1d3369226b0a4acb5934128411283adccb4889ba498a82ac446d1f27a2e6562f58548ae241e8e64cb68247d0b3fc7fa7650cc993c3672224a52e55915a4bca35cce4a0d262ac122647e0a2d31386a4e10d97da5414b496923138e9134bd05194a5a2682c3536415137f8711959a55428d32b0da4a0b353925e66899679ba2bd8f150cd658ab6f9472d05db2e2a51a3e89c157222a82a64cb37ca3508b4a8b1f44c6399644d92a0a0b0d2824c9bb1d5894b2966ea6f6325f5525f392172b0a699f1ba591b49e7a20d4654cff89cb4b1b0aa1a8e49cb7c4d929cc358331))))
(br 130
(br 102
(k 8 17 0x2a5665dc8459a632945494c4c5497229cc7c48671d48324571624e22e6ea106891a3292e6c20b6a599c911d4bb27c6896238996ae314959065db4497ab331a6a8c89913224694a546852421224fac4a92f4b922694a2a90a9c4c4c52a6429494a8ab1c1bc9f9893127c70a84b98aa5226ea4d448b27642bb97a644f8891e499489315da562bd634ac979febb688d11e5522d69facc9d2c4bb2629f9129964c944bd762bcc70ff8aaeda222a7fa1690abc1432f3fe2abb708ada9a27d0b98c84a4a826889f4ae6252c7c5da5725589311314fc550b5cb2c8fa8e5252590a6247d2114931531246434758892a1690a9ca914ebd31d92df)
(br 99
(k 8 18 0x434b364933214b52917b1124ad11926884349d33d6e6e897598df33d4ec9146bd3142646990a8a3147d9c992b11254bd6e53b4523311a24c9624b48ad16520ead12c662a50d69b99616331295155b92634616af09990a3e96a2a14d688e2a498a4ac844be430d4556e04ec854595a5a8acbd4612f214b4265a3156584e992a49524a9bb214b437553159c84c52b4eb7495434d13149ea9286aa622e104c4f32f4a6724bd3b4a68a548cf9684c53abaa5b2f24d5333e2a2b44c6728aa5b2b858b7264ad32e3eb9)
(br 111 (k 6 12 0x13951485285152a4263394a4a15752296857c4d521633190b1490a5231a244aa4293b2547c26d62558a8a456f214b6625152d4a4a293a96cc626c90a558992cb) (br 87 (k 7 13 0x24b112a42454719cbb176aad356e4a55a10ba8a445dc845b9772d928504b19dadd5315a932ae22d11251634d4e4b95b890ade22216b75195a54b142433724286d2dfe3fed6af8369157fcdea649521a78a195aa6c85294368e22ae1314ad2c496b4529131a3c863e2b4d125a68abb1f4352528e4bc861651d5327e66cb) (br 93 (br 101 (k 6 10 0x2dd6b57c90d1c4849d98a8a344bd2b62b2f1ec435c24ca5258a942b7379094a8689bb44509a2e18abfc4bd6b8a9feb9) (br 100 (k 6 10 0x1362627d2624ba444bb849b5bc844c498d35575bc4c2cdfe3fd6d3d82766e95bfeb29d93125d6e4d8a9275754b62725) (k 7 20 0x1392a41325e922b29733197a66a4a564ac2c765989bb2f90a5a26321a685b8977758c56cecb9a1a5226694a5ab7131538ee0a1549334d455315bcbe260ab8aa5ae11a45ba6cb98885452296cc44c64254bfd1392b4492a528692d889720b948c45259c8d14e552122368f2e11227094254bfe42c5))) (br 78 (k 6 14 0xb12e4ad1565b94acf19ebd3744adc255890c349b44c852647fa2725649665884ca26c92c5ba5c97aa9) (br 75 (k 6 12 0x7f9222448352b449d95688a72e111156a72b9374b12cc44c90d356e4ca722dcad26e4ac915a9cb14244835b8b7495114e58a6e925445392b59e2e596a3) (k 8 19 0xa699c837095b2104c4d190a1ae115198bfca55895acb1132965626ca541aaab722a29433c5596b92cc528ad68af47095a5e972dd1665694a6e97a254bd294cb2acad68b3c344b99685ba724c8f2e190b142428a94b2b1d490a2292a0d6e0f68aadc9b28d5a20d2b588a3adcab1c28994b2b4e49f0f289ab495a265152d88a721ec5b4ac9356ae59e11556a72b96e92f494b9294ff4e4dd20cab2c57a086a54a127d6e4855a54532ff067ab4a4a1a3cade4295890d25799ca5ae128a96a4a94c4d92146ff44cb962aa44454615252a26ad2627faf4b9678a5896d3d133fe8ebb85cce52142d6e3fceea362855ad641adcc523e90a164851fa195aa316e4d98a226b72b4bd2e5472f0a95b97b2568870a26b72659291))))))))
(br 110
(br 144
(br 103 (k 4 6 0xad64aa4c515a64966548b3324c52a5c2c7) (br 133 (k 5 10 0x2ccd131c55966519a26298e43cc4215156092a5898a6894758d2b3258ee11a25998f1d) (k 8 17 0x1762729cb34dc70a2657922abd3cec2b2bb26cdf29c26caf4ba4e53aae778f07094ebb26cb33545257695a3a2be72ab31e765712e2f98e4d9be5994e0ff13474af50c3b92e579bf3b55ddc5393625d56599374b53a6f98e6f1134ad821224688f559be4d94ec19d84e55e93b04a326daa598df1826faacb3648b3474af63a1c2bcd114e57b1e769325a9b815e75baa6ac109160b54b32ec384916095a6fb2444d4654889164a957b1556272226709d6ea42b0489a3a11e1faac8b579be2a5464d95ad52cc559be4d966c922270992c743d1c51ca9629929f14e5d87516392ced4d21e622b4bb344c518ab110a56b241bd8e5192c5894e571626298e631666888aaa4b363a1c9f70856b1c6493ebb8e8a728c5cc5718d41709363056264aee4f2f)))
(br 152 (k 8 18 0x2e50d02e53d0b57a4ca449eaaac588a3ab2a4b3911d64a1a508c5344c94967285063ce565214a54962286a743453992d1413a52ae56921428c8faa90a79888b2c448f216c2a691f9c84ec2e363464a2e4c76f9932d0a329c51ae5372bc29d46e15e8e1244ab5d8e1204990874de5e4ae9651ae58e156b90a35cb1caf25ebb68c54a9a169790a228b4cbc8751c9caaeaa5a5396290b2ad552d2bca938d31a42dc47516255b1a89b24bb2aa5de0539929515a4325712eed2a8c9445155392145797655b14b48b144d925daa3358693d3255928ca5a27252a67fa8f553165a1394acbd29d8e5d86f1ed46abcbc44d575312faa92f9cbfcaca56b1c2e2ac1) (br 136 (br 138 (k 6 16 0x13927cad6a4bb5fe9ea1ac72f296b1cac33e9eb1cb537052d0baaaff4f50c9f58e5e50e5a304cf14ec7958b32ac9f9b85ca724fcbd592ad76e108593ea35c8c756956599be5dc749ba36af) (br 96 (k 7 17 0x14663c9c5da568d936e12b24d841aec9b938709724d9069bcbd3d2c676276bb37c9b89913b585d9be4d94f3ba9a8e7b1aa0d63d9372f4ad1b709478985193663d1d3725e4e5788d8ad92a5aaf26cb329e768713b3850e9e94628ce19592b8984ea8d130b1bda26874ee4e0b268d6441a56995264aab12d214551d4c55d5c24ac912b5730b) (k 8 18 0x6399eb9344892b4992c45795a5da546512a56a4e9d95e67b54ceafacaacac6857af4a72b4b12eccf354f219ec55544f92f27d27aa95436b557217267b0a5e8943d1b5321722caf2bd4345553d5ea1ab8b145e57a638af628da950da4ad941b57267b5672176679426a9e4992aabea1a8eaca6ace6d249c95b0ab2d6452aca992e44f6ab3919ed5aea442f4d12bcbb9ca14898df2bc3865e4faecf2314a32bcdf4482a7555ea4489354d19c82958e0b2aea72bd5d99e2eca32bd8a6aa4451851af4af3ca84d1ac8a883218a047d2845798e5d9a2678499167512b0a1a8ca2eccf52850a8caf33daa790559646d28daa5e99e33d8e5da45732d15e96a4a2932f2eb2b25f274945ccb42bd27396384acb37090e52972c7679aa9d))) (br 112 (k 8 19 0x4bd831f25f1304dcf69e982bb23cb328c63978a34392faf92628d9e85c6c59d5729d0751a361733d9fea354d0b10695aad82578c1598a346caf256c15c85ca8caf688a92e497678a7a964d94b29f6b68e722f4a929e572f272b8cd55324c95c2d8e1464d91a1bd023193f2f2ad771505dcbe4e18eb18795d99e60cbc60977338a8c18f96333cc92ee370d1152c5a2324c525a3cae4856384fcbcab46cad5d95f1d) (br 104 (k 7 15 0x97c6d4742c85c943fe4b4524a89cf44491f5568a29489176eaa885db72a95a4da14ab92acc92f4af2eca29aa929b65a1532560d049692d8f852c960f4923e2bd5326cff92ce412ba79459ca82b19772f5ca1624aaf2accf7f8b1d052f4acbb89c5407a338c3151e455a45726790b26c4cae424545186722aa2aad2958e3fc35475488918aaac992c4c757864a5aab455771d) (k 8 15 0x146979bf1f2771b05c53b588c2d52ecc71c4cf3c82cb5565314756b46d48c744893221d5654c519532f3fd7a5d84ccbd8e152871ac7967c543a875ba836902916a856a568915e7f88d34aa45da56aad664a10f252e42acbd7fabe0abacaeaff92a5f1f12792c6e7215755c4caf42caaae2ff0a321dfe2ac872657297ce62a51c912ec92a669789d9772f93893a673b5784ca8ca72ccab156597fce61a21aff055ce4bb869fe85a6c7fa3eaf2e485cb44e5597fa1715a4b0495a3e7f9721525d98fbd15731c91deb04a891360e344b9763f98e30551acdd45498e5dd14839aa639be22725355832da0860d066a47c93c6c4ed367fc96724ed5d5144bcc12c64e7fce493a3e7fa8b49868314b948a5a6390b3912263d048daee3ac9))))))
(br 100
(br 102
(br 93 (k 7 20 0x1062fa9e9b9ec138834de5e46cc1264df3b04d9666f97e0c1c2a7da5414dcf61399b11cc71fc6f5048dcde777704e9ed8e1ecc141d4e3f8cc4c92a404de1eee63f12a4d92c4ad9b4dcf625866572776b57c929835318283d1c929828d98c4ca0e9f182ff) (k 8 18 0xa5a76af846a5f2147507a3a1c60bfd0b12a3393b4392fa393b51e0e589bc5365e4399b20e763fc928ea9ac851b24a98aa64e92250c2d82113252555524b4b4c82367bcd8b49ed06bea5aa5ced53091a58aeb592d5acf72f83a9c4ed0e66d8720c9953a4ca38fe1bd1b57d478390e216aa8f643b043dc1d4e9b20e10e8551c398fed528f0759a7c8397254890e1d731bc1b63690b0420e768da9707336c3ae6a5906995386f26485498c38de42c6c92a5246e3b0759b3c45841c2d5351cf63188da5a7b52e7646c16f373b4388728498a0eb920c3d86639906a72f4a94f8a9906a749849ae63d906a74db7c97a765cc6f6784aaaaa72e4a94c841a4c8d2549b274bd2650a13b3d8c620d26a72f4b92a5be254a92369da96a9a9c9da972f26e0ec7))
(br 111
(k 8 15 0xaaa5256455d2cb183c9492a5aadc2c494fab38b750c84508b72ad0a1e52f4e89d5885464a629e56717b2f2e2b1042d9525316d24ecef214892f2446b1695b94e96c84e65a4216d29b1dd0f31155486768f8851626d0c54851291b48316429cda52d506622752d83897962b72b4cb0b148a8aab196739fc744ba96182549236915c936ac8d97aa62a49d21a9aa4ac14b494d446093aa2a5b310db4914b9d957bb96b8fc856e5149d0da83a1aa920f2d4853f1323a9884aa5c6a98a1b4c3694cc7f31e5a4fd31a283a92b2d23b014e84fe8b2913f50d078ece53127522b9)
(br 96
(br 137 (k 7 17 0x15741d427d13ce10b69b12283a1c2b60e970a1166ea9a84d6165a3e92d989753852daa96917d5b682b0aaaa6a9250642d524375267358689b4ccb4aa2914864ab71291d5314b6aa086903314a4fb69156348e69796f5708a40a1a9128321928929f5294b46d4866aa70d24891b568a15489aa84835b83eda46d48491538e11f49155b3c3e85ba9c91869697f9422dd36bb) (br 112 (k 6 16 0x12f1b6d29bcd42acca1a8aa3691a42a6f6598c84b2a6b2d585550855d4754d642ad16950642c096957527aaaea14f2f5d66b0d) (br 127 (k 7 17 0x214d550c85291f425f655b5372854b4b49b956423aa53315542db7559642ad25e29339588d79f4a4a34d525f2d5f57307daca5e8f967372eaa4d04558b39ba8265166ad90c944bd219292d496625095b0b262afa4e272a0cbd4baaaea4e4a0cbd219292149dab0d) (br 147 (k 5 8 0x18e658df2f2ac63921678418dec79792147e8e485568712f929aaaa9425561a91) (k 8 20 0x4852d1699daa697a524e5219ba824865b250589f489b4a1aa0a5b6524b5512192a1aadace2c49ba5b21ca8b1487524343c9772134858a1a9ca4325554a1488ab9569b93b214351f5044de42a5a5e94a145890e908b4d2d6555e5f2525e5a55d48529a5a8335556624bc4956297d5cc7484639a492aaa50a444852f92b0a9a8794a696a0aab31bb9354b51f4a48da1696b570227697c950b14b4dd419dc8490a531fb6858adc571bcab2368fa1c4ef2e5dc86c62ea96a73252854942c92c848fa8211a9bc85714b5492f49d928bb4a54b5066a4b6ab31ac921242ab2630b4b41ee76af892afea785c6e9e9b)))))
(br 99 (k 8 20 0x26d27474989274c69a24a972cd311374d9d93bb58a767925476162a4bb10eb1428a92f4b12cca7122b92494d12e53b3d5f42ca614d9d9ec8713642a9b2f14eafa96cf2e84c54d9db06ad9ed6b42ccf33927384b938c6c92a92868a991a5e84f48a6c43a5c16c974da7486ac6620b69b2b290a5cafac49d8e896a6a98c6d1d23ea1a925989d98c845493b0d7084be368fcb52925a48c7572b7079488874e886c9ce1548852542ce634b5cca396e97cde429903f137bb8961fa567637abe4951d4b5835b841a559e11d60d6e2ba546f54ccf2e84ee3a86aa69399e95b38a933cd61ed3711d43525cdabe9bcec4de2cbb5ae5e49696244b92a563072424ed472372f26e4e4e4b4c844daaa90a763a4e572ad) (br 78 (k 6 11 0x2ac80a5ae125aff243131569b10d495075365e47535435594e52a89889a4ab732d1b1564fa5f079684d92f219b92541ebebb) (br 84 (k 8 18 0x21c2b4991070743a9c21d9e9705460e4bced0e4caac55aeca3a5e5d89710e4bacca72ee769b05698a6a9335869b6929b250dabad554b94899882baab3251b6925a44897a56af6aa9072dcd52b6d2bac96825248da5e929ab29a28d1355553152524a49533839aa50d05499686ad042856e56d15751ab29868a6adcbb2ac55a5c5691f8db3e431323e9b8b18f2a8ced1f49d474bd3752e425352f5242b6d2a8c948f9664d93ed5a08b0a4aa4c867225f1349d2547e521399fadc7127e458c5b49ec3e922991664d93ed58689cc95493145098a4fb565aff097a9cabaaa925341754d4a95b5589a3e8da8a5347551442db54990829ab74a95b29595495042b6d2a0c84755161a282a2c6d0b28b0d8087d4065ae1) (k 7 13 0x1372c498c4c89889d563aa2a82514b198959514b19292586a44315498ea62255412c61a41cb34c5455d4612c64a42ce4123074e4cb60d2f8ea369292546eb259d254bc4ed2f5b9564fc1c97c6e272d1329ca366589cbfd3bad8ff25c5f49ce126e9a19692d444de5e9d96e55d8c4ee6f1b10a3aa8a92df4a6a8f2d9887fa656721)))))))
(br 150
(br 85
(br 111 (k 5 9 0x4751f1e515139445725096690b54bd083b4a42c1) (br 93 (k 6 10 0x4c5492e4888b741e2692a3a284a990b144a47d89a8e93a3a44d1528dc22dd534755e41cc128d72d1) (br 96 (k 8 15 0x555391a2b0a4b590d1acb129ca52355733d28692afe65a0f4b1aa83a4b1323ea59399e92989f0c8390b344d53850e2472222c5ca5291c18e153eeaac92b555291aa83a4a9189e34709720d6b93aa0249c989a292ac283d6483a874b24a85a0f3d4891147d0b08588a5292a3e93a0f3d21683d2cdb7b0d55650624b5948a0241e7a2454f556276928e2822291acb12f0b33cd53a95f54d4742d0623e794e4929aa891aab948a02a3147418e19592948a0321) (br 84 (k 6 12 0x2dc8993f0711594a2290888a72b92952167966d5172e127288a0e8093b385135b8505154187d48a02b757b444a54a41d394ad729095e7fb14bd) (k 8 20 0x16e3ba0ea312a5288ab2d1141c258ea4fa8d725989ea3d13172a35e85ca8d8a679aa6d1c2262c5344d557c84a2942529c24797a629aa9090116e43a0f4b68d351a292c7d467911e6297a839aa23f2741d46679fc6599e2dca52f4cf70a028508aa8d722e5aa7f99e59a2c49507272b0a4a5ea8da24551141cbd10e65a8d7250d114e5c22bd3922a5cc45216a99e59a4442ca35c92b4044891e83abd3b6889f1d58a678b9172a348448b45aa9703fb2c42d9683abda232c49d96a37096e5999e0af65b45aa9d)))))
(br 75
(br 127 (k 5 8 0xe1214c5b0b0539060c858b250b99c8b330642d5) (br 133 (k 6 11 0x2a44ed2b4e53747d8eb9172e115f4fd7228dc2cb1674dd3f98a76245c2c1088a3e915c982a4a42d5) (br 103 (k 6 11 0x255153551b0f6498b6b70f247b1452d132d927226b72e492a94a748a6690b0444d825494e659135ba8c274a329dc229e4e8e8519ac3b528489ed72c7) (br 79 (k 4 7 0x8fa52a9ae4b70e12a6bec525288a42d5) (k 8 20 0x37cd131c709598ea8a8991d44cc644d2b56d8b11d689be243316398a6ad9c6398a6ae5d9f11ba0a4a909aa8ee3c6a98b07136959777f18a314b9b29ab374fe763851312280a5650576bfa7f3bc1adc5c86093a6f9aa62a3a4c58f6712241a0295cdd3f5b870adc60a95762e4df3054e7b1138da5616ec72bcdf23a89b1457a6a6f966d59da4c88a266a89dafeafa2a9fa3a8fa9679254a3176629bf135b83564e9ea267b2273b1ad2753)))))
(br 156
(k 0 0 0x0)
(br 65
(k 8 15 0x5b976d11765395ee119a489766796f011465b95e52b1231cbb2dc9b274afa48e144d3b2ecb726caf94885a8cb744b04579c2608b763976a911b33c368723ca8c91274df5e952384bd33cd52a4df32d6e1964fb84a92dc90b542956e4090ed11fe4fb155e21d3128ca72bd5f54c539373b22653a4e95a765299647916cf12b898875295e17676b72629dc2d82304a524e29676a9a8e7b085255a22bd8a65adc90bfd76a1)
(br 60
(k 8 16 0x41d8e4592218f11525014e9766fae4cf2a440572549c2cd107669965d8951c572d1222488e244a4aa4a4268b54345015189b5b9722e475404bb549015794ac10c722d46689262bc93709724a8e152b14a18cd17349314491c48594931708bb2dccf80a42474bb2f45262a5d215a22bc9d2f4a323ad137c54b3e2222c315154891e4d90ab710a870c5488daa5131aa9a2bd608555726295e60ca4152c1aac445495ed118267c85aaa1)
(br 55
(k 7 13 0x16e5db448902ca94b362912e10449c2b3669a26596f0116e528b72cc67a949d348c5c4869ac8722ec71585492dcb326cd14065244b04668c533576335212ed01609be19a62cc498c84295826693a5db44e1ac8b732cc537c49e56808eac10d2bba4848af4b71076697a8896e6aacc46ca566996bb37c2ee4e485fec1948c129c3559ab32dc9d37d12a1)
(br 50 (k 7 13 0x52652c1256892aa98912a4b846599e5d96e70c04245825b92a4e94e5db4437ce2124912e898b1cdf314d1889aa0ea809769aa74809769b29582b91214d5828a99a2f4c135430642889c2c5345124ad1d2ec1a58acaa2b31068b04a3889c355ac8305aa62a8b211bea5a0f3123a5db45011965bb86920491a58270d5470d2448a3a5db445e9830194931384679747116e6299e52b0428d831129288b5572a1) (br 45 (k 7 15 0xc724cb73149512b2450160a8c479165c9be19f47638439264a9feb928d6ea90e1aa9228e8cf2dcc180acc41d1137d722973b3fd665ba9c2a6767f96ebb048b55722a47f2457a2a5a228cb762996354d14e8d526ccb2147f926b33159a10a3a98a6a83fef665ca4d14c6aa912429da6285a0e88d1c6794e5ba6f2b405824ad0126d136f870ced4717aff1464aadd76a1) (br 40 (k 8 18 0x15558d1d183012ec31522b1a8e8ea025d8a7164a31528547c5da56c7c385ba16a32bca72249d52453ae4a3a5692912a9e18d11264eae4894a45d9a295a4a44aa75e114c525254a1497a4e9db1d1f4d736470a9524e1aa8a395a3a5da0248866abc9d0bb5c91e92912a928c8f5f1c24be8e51e56262b91a5292a522526034b10b47d2f41e8e44531484e12a5223fd76958bb524e1346033715558d1d4acbbb08c516915654d5314b2334d53147d428af8f8316c247eaa9115f1d404bb2428ea021fd76332164da028e9761fb98b711328d2f5b91c474d14050f6716f0719aacd1c5b82c4ad015ba8e8387ebe4c4e12634719d616c2b1a8e4a4e1aa98a98a450116e7fa8f2ba58c128a99a434712157966914052b16e7faee6ea1) (br 35 (br 80 (k 8 19 0x93d1cff54d5b16ecb2ec53d6327e5f1b25e4fa2c97a3f0b122908909478d16483d851f6289127d474752b6a8565b15a6c2c68bd234d52ca44a9ccc6d47e2a1ff291643193e891c2a942e1c32f0e2ed2ba39fe46d47979474fd2f85a77c319a8f91d42d1b47e5e404bb51a428984858a6aa2b8d1aa4858a592627fa576147c44e5254a170faf25ec7953b3a0e58d593fe8e33cbb3fe4e8f9210a6c84a3c6b145571ad545483d84448b259976949528547f0f9b1229994617649c4d2f28d6e2451d404bbb38cd474bb28e0e5645da8e8f5f099a4251a1c6722677c394e1968da86b1a4501b39754be8e4551383d2c3fd5e5e9be2bcbd2a4df4f8c14fd66498df5b97737) (k 6 13 0x11301599965797654b343e912c10dfaaaea888c13a9555249f2231d2ee2a9aae451d555ca4a90b5488902448cd5c895976a360b145b972659764e94ed1)) (br 155 (k 8 18 0x3fc689822ecbc6a9a25e982872b2939a294a029513b42cfe488d1a2a66cd18298c842ec7f9792a23f451fd33668939087c2565dced630875ca7644ab2b4d3c629a34549e2221ccd988d19089fb34b72ecd18085d9ec8532cc1708e10d168dbf9d9c31141d1f454ff1ff2794a3424caf32cea80a562a53e0fe93a8e7f9ec5ca0254a7cb75d8658f659d1c669be54a7d2b4043d9214f96ebb508cc182b94948931622a48c5525c2334bb98a0268a42176609bf2f174839826ab3460888d55496aa1c2cdfe98c85423d) (br 165 (k 8 15 0x51c51a9c97a77070c64489b215464aadca394e29d9e29d3e7f891263474ac9f5ba34a394e6793e7f89f5b854a79c2445294868e51d074f89f80831adcc751e561f0a353a0e174852556e4052b1529f0f898a0f4727d014ac5399e4f9fe27d6e0b468a428d4e8389118d6e16e9f4ad010f91122298a02b92aa92a635925680d244fa8e80ca51a3d1fe4a52147e8e28e5ba0eaf1fc85274df28ca94f9254850b27e023fd47958e14a49ea2283a63471529f19e7fa8f2b24285c047a33) (k 8 16 0x2ee269e92a51adc4a89ea395c5bd9c4fc1c8ea565db1c334a3a38bb1753d28d6e27e0e4acbb638f48093e16e4f9ec3dbfd53bdb1651d8f54eb62dc9f5d9838d91d858bb23f471276741c8ea8e456565db1c959965d94642e8e28ece304bb28e0ea1af9276ed7b62d5b16e4faed1b23b0b25665976519834f68eb38bb28d7b8392b2ed8f5fd792709f3daa77b24e99d6c5b9febb46c8ec2cb194759d5e1bf47dbade41f3e32c732eef61b96741d469991d4acbb63d7f364749f2024fb2cc1c6c8ec2cbb15eb4a665198e5d8b70585ba8e3b9b533176a350d7f0e33)))))))))))))
(br 85
(br 160
(br 93 (k 5 6 0x1154dd2b49d212264e6224e5318e94d3064250d3f4de2ad1) (br 96 (k 8 17 0x1254d50d44d2745470c8494aca98a1a9a93538643472ceaca7a899075534a2c91235565ae8a999f794a62a5c92535492a7ab6abb2159486a423aaba6aa25152e6c614688a4ab29aa89164b95671a12189a9e93b545cd968e2269eca459222b9566aa911273fe4a246f249cffb6ac2aa9c24a5074d50b49d115c8ff86ce493a263fd1392a6a47e1a889138a92720d753854990ab4898b92a2a5a9f1349e229ca6a988a5aa313496523fd49386432b) (br 111 (k 5 10 0x22ab944501484b12cc54431284a52b522255118aa42cb0f29f94a48962bd) (k 8 20 0x121083aa62bd3151890a6245b4a7a91235a23454a246021a288a452150848abca1295c256adcb3222405119c8d513168a8e2a70ae49f8f68392e4fc949255ae8a4fd079cabd220ee839e48894a6a89528da2af8a949384a12b42bda26a95b151ec9753642cb0b78a8cb4e42b5a31551af44c450b84ff2948994ad55bb3c95a02111175214368aaf2429592f131699ca56ff4056e202b77091538501445725990722651adcb36797aa9))))
(br 170
(k 7 13 0x32c549675d9be951224e96960a8b592233d15e2be722a685b44ad15ebd33e2a33cd54053a2e492a1ad52f4c5549be45495a529aa4a868aeca5258fa2a8d12545539988a37090d9da275324b651259d97295a3e89b55834b)
(br 175
(k 6 14 0x4ecff868aba9b472b49f899398aca437e762dd8757a27250e18aac6a7a4a1832938460a9b1167c915fc3f55e267fcac44cff516528aa4b1f1454ecff92a529a9298fa2b37)
(br 180 (k 8 17 0xcb2e42650748a02d12f490b1420d01aca7a47d3f405623fd354a642c110b9ca8e4893e80aa44868ed5aa648676df11568857c850762aec7096256a0249672aeaa222c28d8a5b9a26aabe422bc9f2b62a15ecb242d533d2227ea34b8b2a4a91044abd6f4fe8e928e19cac6832a658ab45cc05824e5471a25ea445ea7d01548273254a6769a885a73254d6624a51f52b04ad2cc98adc60af448676a2b54b96fd2d1d) (br 185 (k 6 11 0x1472b49f89a7f29226386872107f95ac1516529c9392ce428ac7ca2a272512547d15a9868997217f91f41e8e47e1737) (br 190 (k 7 13 0x2a29ca8b1124b0b272aec7c4ac5424b31455a26f9966ac848399e2be421ab3958d2b8a8b12f52133cd5429154fca5354b333d2210b3caa29fa8d2e162cb2b4d52dcb32f4cf4e888a5270adcb92cccf2f4c55486ac851345498a27252232b1214551ac4ca58225290a56c1355bf4b) (br 195 (k 7 14 0x22285d4424aabd6567328f33957515131a3a23212a6589aa19691575154846a9624c529a995785b046599e9d19e89a9e7f972a337cca14789a9ed53fcb10b9454d5316b2a3c2c92d4cf25952529288a53216344ad2960921579be4ed757515a95c551a4dd1f227214ad434b) (br 200 (k 7 14 0x42ca2a731147d290a4cecff4453560a6259c8490c54314cf41c83eacf227279235ab2a939ba9162c4b920ed12f49cb155e2f4b32dcd533d3a1069592270adcb92cccf2f4c554856a02a325656d5c809b48aa4446aca859ab2160844676495359894ac12e4bd172a7b2dbf4b) (br 80 (k 7 16 0x47d15254b11828a967210af8aaa2162cb454ad314d52cccf90868abd2216eaf4e890a1b4725286a2a91404ad1972b6096327d2b4055218265c852b6fd2c4a8ff4c4b34564258889ca44c5224f95b154ad1f068abc91989fe89c86979b) (br 70 (k 8 15 0x13115a809314a68b4b2537513764d825999f21163a5a565da3b1528abaa428af0c305312ce42a2859c850742eba8a9291966798b45223752528893b5d07d38582346626796721111b1ae295c5697b91966093a31576549be2cabaaba8aa64a912b88a02b91b960a2aa29526fca697af28aae87f9c2c14c4b390a2a080d753d94a6a92b057510b452a42652960916549be57c84b1a5656c5697a512540696b1a4e1c23866ec11a29bcc4b333e424a52b15750cdf90a1737ae86ad2e2b9b) (k 8 17 0x12b4951f4a5150c55d9bf21272949728aa7e45891215155788aa4a95a6492a03591fe70ce4b92a66aca582344cb33d3a25252b04cb2f4b96fd2c98aee4f89f7fa8e4ad1f4561651c94a6a5dca533d3f41e76d52767fac46096e5c97a514b96a98b0b1965e99e9fa5a3a27eb12b44ae2ab9344bd314cf1aa67a7442d5950cd59c931a395ab192980a56c124ab8ac69593e80aa4486762449d294b998b7c4f5252b5964e9524edbe5e976405252b5aa54d476898b37d2845b046086e4badc9d2bc5bd0c6a99e4ba8ca3a3ecb41c2e662304b92f676df24a9a957baaa28a95751e43cd272a8aba1c27fb04a3cc64229731484ff8acdf3679)))))))))))
(br 155 (br 70 (k 7 17 0xd53152242a4e98c450117270a0268aa45d676859fec125694d743fe964ac54385319d93e344d54adff2112f334a98f95b1765796ec10bb1366aa2cc4b390a1615345127bab052188870972af0cd4852997abe7faecb32dcad2a4df15e859be5bb0494b562a304bb23693a5290b3602a1) (br 65 (k 7 15 0x2c4a526c445314f7363d8c6a98a2c9521242a6a0e92974909529514e76b70e14c4a5304d55b8d11ad5e65a1c579be63a4c9f16e65c2cff1824b93b42c6a98a9f3fd5e49898c84909ab151c25eaa46a98ac15b8af6f84552137cbc57a76b73fd76a1) (br 60 (k 7 16 0x18254c7c525a25ca62948bb2f4a915ecd70c545d5824e907a88e18a8bb2f4a93568b111825d99b010c557976988d560a2b211726f9366a89b1cc630864d8f7771965dd4c4d8e6298f624ad1304c55da573b5b8631ec46d8f3b4384ad8f3b2dd261c29ca6a92a3e98b1caf454d518270a3e9aa6292b2cc585885adc31642bb7f8ff2dc458f6cb2ed3e97) (br 55 (k 6 10 0x12aa526c9dabe439264fa16e12764dc9cff166335212cd824b93a5b866c85270993065e4bd433059b151829099b1b5d8cd4edbea1) (br 50 (k 7 19 0x111405154848587b5b9164d99659b049d13e49b7c90a02cd22a9389f90aec1aa62a449d306229e880c2e72272a2c466299a569aa4e8f8d527a58b064a2ecdf306521fe872562a16e3d90f3b27c929aa57bfe4297) (br 45 (k 6 13 0x2e9721992a26d62b716e65a1c930b93856e49d7c5b9275308aae4e1639970b0c15b9215dbfc222d1484bd1aa62b044db7d6e2dcd53fcbd384cd5993b51c70adc5b8fe93bfd76a1) (k 8 16 0x65a1c314c12ecd188a3eb14847f90732c85d9d59439299e9314cd274d454c951f5885dcec9f176ff9093b27d0b4ada418d29639762a4b12eda2658b14d5674c529608958a85dcec9f3fe43411fe0b9495524e982d527656b1cd121660b2d0e46d3349d1f4d5293067a4e5695749d16ea94552b550cd68a925c8a920e4cb35c22a4a8887a2a449d25ec11c3151c32b49e2251497a961772f42d9b1598895b84df354c19a8c10cd7f8df3366270a571549c66c7e520df9da62b724c9f19a98cbc6a9634ae5e58eaeff19a585319aa8b479085cb54a9384bb2f48da4e94a42cd80a8442c8aa42ff579be0e6af27490b04a95b926335661dcb151c5892a3dadc3f95e93bfd7613b4a9319092158adc3d8c631e768718aa9a4c2b2a5a1c952c58e579aa6598b0b0d542cc55b9665dbfd2e51))))))) (k 8 16 0x28cad2bd1515e7f93f41d728aa1aa9293212c454a0290acc1471522abb1215657621ce151a44555638a91590a22a95b962d11223ca22bd04ba1d4b2555e519be2dc873fd0b11141cb997aeca337e2a4554d90b2c2f475a292a6a931385118a8952aa4f95b1524e95c450d12b01548a92ce42cf12b53575294bdd56263564e7f8576ab2f0a3ba94b2b14a28c9b2bdab278885d9295beab5d5a66213b44e52a4a944a522d586a6a4a465a9e564b9488af41d5448af69ad8ca7ab4bb8a83edd4455595e5223eb553590b046aa8a5154daa8c12be269397627755345618d8304af41d556327cbb8a8574cb55514b1aaa4f9771598a6a2bc518ce93c6c7123c2e50e93b2ca4b563a15ed532c5554f4c65e536761aab967c6c8da570b80824a3a54a2b494d642cd)))))))))
(br 111
(br 128
(br 147
(br 139 (k 6 12 0x32ca5354c10a95293358e622ec732748322ccd0f68760afc2e57eab08756cb95f91e499362e5565d9494ad5798b246a93b56d1319) (br 97 (k 7 17 0xc92ad3526ab513d2c56aa2a734113d9da529acb41fc609aa9292a52ab698d2d564e68252c285832f2565a2752d2a57f110a1b05696494b5a8f65fa624d5319bc84548ab2b49d2a5925296a5f8b52fca5aac344ed331eed225b3b58d5383c7497a8e14b526b76723d9d448a8ab2abcec94d6cb9cce0f19) (br 151 (k 6 12 0x4750d1294eed2c92aab510e06bc1a7687334b95f96b4b0c156e36928c124e232d1318dd043797e59d2956d1224c8d9ee7f19) (k 8 19 0x6497660a9c8f26ccb19a3994abf111a5a829683dd6e320cc8f14a60a9caf112529829ca4abf9d89db2519c78c117e4dcef0614e63b249dac6adafc44a0f19bba1c16d6a9b992378a55f99693286a5ab6b19369b8c132cae2e4c1294bf378506fe92d2c5b183634384c49b5a9425295acb22254ae45697252afc4d972c90b4d2d2d88a42c1a395b62d7b4852b17e9ea433bd38a5b2cbb324bf1625f90ec14842e4c92fd129894a4452d60d1f3629696b047b222a54c52b50c609aaa0a5a5052d83a3290cef1e13b596969bb04bb1365cb2488a4a8ca1abfc18bf325194851d19d69e0ea1a4a9c89cb2cbf3263250d3990ceeeeab05dcfeeaa1860962519aa4aaac2e51d2c556bf24e220cba58b95892a51aac64a4e0e304bb2fc7b3261b53))))
(br 141 (k 8 16 0x85a76cd2a4bb0a13c9129c8915c89da9ab745d2f6092f52d215d8a14ecaf6698f3719a9884dcbd965090b2dd5e2e4b72ec9ca7acb27ac19d92f15958a7a97cec97a76cd2ec8392e97b2c5c5265bb1e822853b2bcb72e4bb13b5ba5ec131e6e1075798f0b27e96b516a9793b24cb54845aa430b4bd9a5d96e42d5f2165aa42b714a5c99a5aa432f6085bc2d2f63cb45e5552856e5d94b25d4e4eccb4b46d1625d9ed8541d3f8e85a8c11d4b54b4852581248559ca92d9ea6c53942879884a8f32d2d5724bc3dceca11614ba4c2a5425a90a96a7c9690ac766b242e4b32ec9132e764ec9f2dcbb5792d1625c96a21c935789ba4d6665ceca6a5a5998e65cbc85a7d9b19) (br 139 (k 7 13 0x4e45a952608aaafd059ccec609aa91294354852d57e26d922d49182a6e354b9524bf29249cdc5a97f059ccc4a8a76b187917f633053798a7a9484fad44ed624f95259c14bf4de72cd19298852da53165c745fa0a9b955277af20c526aabf19a5fc1454702b1d7d3799d14496628e99a09b609933b4749db366e26ecd5f93b24450d0b45aa2cd828a8cee3321) (br 131 (k 7 16 0xaf2ec33676a3c15414dc172c310ecd9da6f191833118e4b8ab609728cc452914724ec6465294451d1674dc9be0d86a094e49d8c94a2249d5e7631d254669656d63105afa8e58eced5cec57e775719263d2e1612a5199b1da1cb45d91d465562bd2656464a8296c76173f276a5a5a9b94b4dea658c6696a659925d83d8ee59dcccd9bd873b27e3333) (br 133 (k 8 13 0xc3554bf13b4ba6260c95354bcb52832b17e5b59a61c64b88c166a8a98931648adadeabd153b4c6564ec60b52ccad3450da2a93a4f54b60cc6222249753632155b0a22a3da5318ecb4326764893b1559dadb394b59a276bf61cab25ab2a9f755ac96d0e3a2fc9da934161c58d9a8ea629dcb4669225cc665686cfcb893f9d95630d314ec9914d4ed5e61afc6097e51d6761aac66b269631c2c67e45aa2cd19a5595a5ba4498a762a59a25d965babc9d8b532662a6b0e0a14560abcc9182a6b0cbca76cd4c51d968aca5a15c6d9db3432cbf9dadaaf30e3321) (br 153 (k 5 10 0x465534749d9632cf3b276b32773f8c94b4152d286b3d3cb3cee42a2a1a4fcb34ee3b2f) (k 8 20 0x30ccb2fe5e2e4a5d14afa632b96c44b1a56acc644496695c750d50c2632da3a528cad68e95b1ed51304ada56a5d3ca594d8cd643069695d1482a56116c3aa30553697314765f2130619acebbb661b8ae12239a2c833390da98ee5b8c64c52b54d773d85fa2d531eccb56d2655a9e57cfc8894d19b3f8c91d446822cf2d03da9eee29ece4856f3f15f5baef9f06696e61c65114857e446bf572429faaf4b97cec8ca52a7896aa2a5cec30d824499b4f2cb319089dacec188a3a27698c85254468a485199c888cb5451a14f49ed6d864bc851d95a7f37)))))))
(br 130
(br 100 (br 137 (k 6 11 0x18b692d65b310a72fe6296b342d52d98d4454e6296ab3452764fa2e9796b25b3b45e633312fa8a8a6699d6147d315694f65b2904292f59532baa4b33382bfa74b5a884b99553cfd9b19) (br 102 (k 7 16 0x1c4896448f50cacc852924217f2147d134908919693855e417f214a5123edb4287234a5074951f44d84a4d5448d2d5393e137216189f252a75e8a75f9175acc4a4a7e968a4afc9726c45a7ca72a6422fc9726c9f2f4a723f5398a84839124ba46988c323c8b25cbf12f9d90b48eeea79f92f5651f12f30e7f3b116a8b83319081f56723d4e6197f3b4c67319) (k 8 16 0x21699d45452e227cbb4fcc72d48baac9d5e917ab89293abd9dce4b2aae9da3e4ed1fb491f5449daae9ba668fcfc8b3bc84123398ca624965e8593986892a933909d2ae9da92b524673318b93194a3e16a53cc52996897a17755451f4b4214b5a891696cc42ecb598d66424b498c850d262b1c2e9e47c96a4331a2a6c466bab491942d23a895198a524bd315455942d0d4a68a49498c2d0d50d374cd2f1075bd3f31e7698c8d299c91f4a65a52d3b09fd5d12ad8da4edba2dd6731e630b2629dcdd3313b48b02b6a62a28c721d371dd45d4cbc4c54f15eee6393b9bc8e42c3))) (br 136 (k 6 14 0x51459d499dabea38c730cc598a52093254bf5898a54b0c30d624c9529b978c30c74898b3151646314ab2dc9d26ca98bce462861b14a154cb42bdba9198e4a8c309161b75425293315) (br 88 (k 8 14 0x6696a5b9863353b63a4489aec58d1366a7c13291a8889a329f12548cfd9b3127e38ac2a6d1413a7d2769116b952777761923578af32c164a7bf8bae8561646d219d2f45cee259992f4a948cec2eaa8ac2c8cecb24fddd9a0fa339269fced330a4da5536689d619652bd814ed232314991cbc9d99632e4697a930b0bd52676a3ae22f5715261635649d4d4b9ba665c4a3d26472509d27c972cca36684e956cb2d4bb2dcdd4d97f1798ce498a8a4d8b523cab2544eccb33916cd19a9b29691a6e99abe724c53b27ea8916cd262c712f4dd3348e72c34884b916cd266af2d4dd2dc57b153e272a2b0d5a26cc32bd7721) (k 8 15 0x25f1312f89c34a7a772315a5da8e66cfc86a5f3918a9ea732d054b14bb32d5e2d462aa54510a5491248923b8971b4ab492ce4bb6191742d252c292dc450a9292d1d39668a931cc52929cb35332128e5dcc44da26083518914faf44ed2344d4e51afc9c9224fad44fabd9a043672914557b312dcbf26d136e858c9f2ed6a2f67290b0c5eabc448e2a089f90891505219cb345e9766e97f13548b8ac65db0ccb0b52bd0629cb352d214f851accb548b345997e4fd2166aa4275861233f27d9a17761266a2246cd2fc258ee2549db086ac38aaf54319))))
(br 134
(br 100 (k 8 17 0x1431b4ccce917466af39196abc841e495485562ad766394e17aa723c53a4c508b65e926bd8f6bf15acb17a8f91e6399747116b189a918f66aaac55c5d0f2724a8da6629b2f46d33908a71ec631bc932ac4992b531571793a6c2750e4869aaf894a32a951494b04548e65d8872552f42d1660c8542204b523c9f224515524592260a84ee48d071163d9372749893a7e85a0eab2fc9f2b4b56585a9573f2749fd14a5a66a9c9c4be728cd8e3ec32c290a828c8ab2fd452b4a0ab298a5eb52632165aca5144393721a4939274ad0f297936b58fc74a296a216c130e7e28b2f45d4b9982f56e5d986c158ca2ad33f28a5a9831ba085097ac12aeb2a924997a4896b459885ea3ec19484c69a4fddc53d1f55e8299ab298dac61aeb294744cc2c54949539864fc8e4313) (br 140 (k 6 13 0xaacfd151074cd5363444244af2fd6a1865f8dab550a221d4b5548b52fcbb30dba4e5ab27042d22cb2f4af2fd6a1865fad5426e9474e5aa88cc4355331d) (br 136 (k 7 15 0xb89774f4bd1f44d1d0c10bd355574b151274a9a5ab355242bf151a597e90c8e8e242dd48e5e28e5597e91b066327152152a4a3b231235593d14909274c51d9185db0521545bb1b28294a3aaaa3e8ba4e132bd12746d1748b15553546aaea62b05ba45d7f39) (k 8 16 0x30d75181919bb274fc6299660cab2277f56929566e219593912691f493d64ac95345a392f46d135d8a3a5ea0d6469224a0ca45a9566eaa5224ca3b2124f3917e51dba5dcc4a283eb522d4dd48c9c48b0d45a39235c54d2fcab569762428dd3c2955ab18892f5225dc4c15435314a5548a39a489b4d16820a9aad2fa5852d1c32d1aa98d2ad27a90a46466ec9c48553939274fd3d48646b6a826eb0c5fa462edbb139488926529216439868b95763041da64e59e662caa4c8cabb7642a2d1c2adba5fa82bb9890b16a55b0c6ecc44bd216ec9c42d3357afe72c1))))
(br 133
(br 144
(br 87 (k 7 16 0x4c5825a99a8928359464a92644794b4d9233994ea099c558c52856a5dca751d7f91a329115953c48cc68e830a761d475f96a5253f91925a086a99a549233b2ca8acc6333915751d9a5b99648d8a9f17e54932304c344e46ad09fa8f2358a5b1d) (br 142 (k 6 14 0x48c9dab226e92dd19615b9b29c972fd735052d9d85517cc326d5625b3b50e2ec9196a494991ae6991622fd2d6293311) (br 137 (k 6 13 0x4642b93f53c316e34b12eb9a973b2329945d6e5dcb745d7e29f7124b8d53b245f96a648a32fdba91ab43257f53d57a5a2e91a7c5ed6e247a76fdb753b0e48cdda7ade61eaf2b) (br 102 (k 6 13 0x13b9faa28dad4a727c2256a4697eb0a468ca4aa909da9c9b6393e619522a57ec90972363291992b10995398a58b0460a36277471332b3249a4ac83132c92467ea1) (k 8 18 0x6096c6f18265aad4b07364afe2ac6fd58c1546969ca8f490a160a64659b414e55a65923a8a595645b2506325199c93e055d94b531525b4b2450d2c65c8c639626ea2b19488b127c9143cc495925456e2a68574fd564ad4b1399e8ae88dc4ab5368a4ad2f5bcb716f5759f3e53448b74a4a72c14545265a9c9395369691d172a29b4755d6731cb8873258fec1d1716246a9156c94e54929a244b56ea2b59c08c94bd474e49197ea5d16ee4ad395c54d2ac55a9b45b69754b48894296b74ab8e75b2a34d0a5a6c731fcab3c8c65ccab47b0455cfe762ac51ee6dd2cea3aae9fd04316e29ca7f4b073a3ad69fc8e9e21c3b8ea4791651d0e9da9aa124c649629b27c2baae62c3)))))
(br 138 (k 7 13 0x23691a5ead24571256488a09bb1d244a499696cac4c8cd09559b0d55733114148d555b45557f495c8b92acb55a5555652f989222aa5aad2bf2acc148d333914f4c5ba9697e9c91d30ca4b752d95a3691c4413598af427d7a5fa859a48d5e17ecd1465797ebd2dcdd3562655c5b6193133539285225053148c5094e3a93598cac1d6633906f97a3691a7ca0a72aca457319) (br 159 (k 8 17 0xa78999b2b51c5ca773912b5ca7283a8650cc49da8a3ea624c63e55d1f66a463154920f3189b243756a328ea4284992347916b10aeab1235a922a120e2d57baca76a9618c32fccb2f55e131969319c9d44c55996aa25ab249caa2ba96a915c8990935f9775398618ea330c93b1af4c0abc244ee33a0e6392ecb18657aee6bec698c7c31863539af3d8bd9ed7e659861bcbf4994757cec5a94663cb424c8b28cafaf8575dd2f57668a730cb725c54932509d4bdad26715244932830972dd6abd95f25cb7abb24aaaea9189c654f2922c555504dd246621bb314c8cd3742d5862f8d29c8fa66ac430ccb5899a6ea444e67657a3ea4a5ab98c86f0fc4e69265a5b5f0af97f415a551baa36bfa733b1224b57223c5f15cbf61aac9892232ea2a4a65931d) (br 141 (k 7 11 0x282a727d9aa895952cbd33662c927210666ce582514a5a7b311234c58ea293ecd64cb448c833766248d2d27665a5b312774164c744c54f476465653d96883475bb111ba5b9923246eb1ccb4d85aa45391d49f5c8cb2f55e32c4c71acfa766d2726493eb52829da629126232d1f2f5223393b64b1d9b19) (br 162 (k 7 12 0x2ae46a0b04bf17ea919a98b249ea92aa8ab20e4697a82183314bd7f114d4b524683a231d28e958b926cc34746e98aada5692d05922252b524a1a565352ba3aaab929657d175c6c2a1b26625853d4c4a12e46297a65a7c5497355476232d) (br 165 (k 7 13 0x286ab15550d9a61b244ed63bcaaa61c64a499229b3b55633314bc8ca9b1f0bd5c55398aca8fa93230c598a8291a5e8c92318b31a4aa7110f2ccab22f4bf30e322aa5aaaf134ed49505395491150456581b8aa6a4ce42d5576198a66a7d7255c832929ace5823345ecc44c6333b149abc4d932d) (br 150 (k 8 16 0xcb2564193ecd13166986bd0792d4a79895918a5acc53e2d4d52c8a1ac3318e859d133369a83cc444ccd4f66361564eab929a6299a5aacb4120e3353d98a76ac92341d755663b3917e6597a62875083b1cb2a5254d515795a8e4c53e9c9138e9b4664da27d2a5e9542c93e9d5cc44334af30c5365697a7b130ce3acee32a092f48ca0c4c9ccee22a916941eb24d88fa5c7b41d23668aa8c6479bb195067652462d063a50450a823e9b4a0ab2a8ad4ab96b198986396a61b345c986bf0b95acf4b496b1398b24505112b33961861cacc917e97ce676256a3a94af293591725a54b3d28e64d9e625a43fce5576692f47d2b2ae5ab2626c1) (k 8 15 0xbf334305076697152466b05550cd9dc1d86c9066aca8fdc4bf6b4bd52592aacc42c4bf989532320e5551f504a6a0f6366935534579aa6195556d93752dab4ab69aa3e6b6aaa6b34a6aaabf4be765353d29b5d2b658e5e9ed549eb556598c649892e5754927aa4a3f6919aaca7b316494947c65a928fae4a4a3ec991a824c54950498d1d1f28eb5c8e331d0aacc52f4757e25f3b2aa6acc51d8c83c97e97cc64711))))))))
(br 136 (k 7 16 0x8c9174add491a2e98d549198e6e98365246c511d5649dc4ed25658359d3d5cca7d6d13ab88e976abced233f860ced236391351cb4316622774727d2396d2c9e8aba5a6ea0906277135645ccf4acd2ca396d1432ec651583ad95126f590f77359c9bac4619bc1228eb0ccbb9a1d4b9d8834981d6725da3b3b558ab52c26c834758628d56dda98a5962c1a2691296c1a26834741577b54d633991c9c93a6f15) (br 140 (br 84 (k 7 15 0xbb1674f6769f93d96899ac263cb6b2c31aaaf1865e9aab90b59d9234ed6399a961ed1727e5a4ec8727e369fb349d9335353f619334ee2e91c4c9b9365dd862b830c8f26ca79d96c6191d8352c834385b4dc8349864972619ab3b55864ad248a733b4cd3752e4727) (k 8 17 0x1136185ab0d7aa131c6395e2468316a3fa668da2a9f16a8aa4542cd00d641a859a8ea7ca75a9123351d5995627d86d5374348b62ad7a57861ad46aa5cab988911ab514c4fa26636a2a6196a9f1d46696a8aa4461a2e55946bb5084f97acd28d66b911e3e8b22454254581575394b67a25ac34c496c74d62a2954b461ac84aaac9f1ae962ac5c957512143fa672d438b923693ad461a2f2d898a70a14faf4c71364fb0d9ac926289a66a58915051d48e4e8d91324a6a90a5accc8e91d91c9c91c6ea24752309127cc764ccc4fc6c61cfd9a0b31277559e76c30cb9dabc59ae46198e65a471d06f2ae7652647270c32bcbd5aacb311173c8bd1b54925e4aca955ba8794766a648c35ab3672b1)) (br 88 (k 6 13 0xafae69bce58691b751725c0caaf9ca4eab065926c349c45ceecd9c90aa4b242761b4b565ce45ad25931d093a74cd293396493949d59558b52ac4d4b58dd445a98b398e94331) (br 100 (k 8 14 0x12349cbcaab252f2b3cf493a7ea88c32e49f24eab0c389a4b5f18689c8d4796d0429713565273765a28f2da0cd493a46a3a2e091275869552d3d2a69ec9c0f6a745c9f5eb364b39139546968999a24b3b30cab49c89c8d4745e5b312c207d24ccbbaa5a955653d33672574cd4e52d9886398b2d2449e956b5a0c7466d8332c9daac83938c126eaaa44a9ac91d359574fc8ece52d9e93b55c3792f332472725a60c6e264ed2317a54a7cc730d9b29) (k 8 18 0xc311d65aacbd19b1510e5592e8da469692345cb508749d3d92aaccd125aca7a5aa4666b0e7216a55d05178ab045292e29643c95565aa2a26e9f29461ad493a2a51aad73310a34f4354c538aa2409e4551865aa292d4de2a2359a15a53a27230c35698e5d97230d174d94edd25c4e67a359474e48343aad821394566e43946ab27266a272348ca46ea2a608668a3cf58360a272394a6410f598aa9625ac389a36919414dc2ed8d5c923a3cb6620bb51d3760923590c35d92227696b0d5348d1760c4c4b5374f92224582cd28e52a10953067212d51cb6afa8496a0c96a5c8bb7454e4e51aac49cb9a489f555494b5474e67a89c8c4f4cd93a2f37948ab45c66a266ea829fa6e55ca64aa9)))))))))
(br 102
(br 130
(br 138 (br 131 (k 7 14 0x1f4895eb0a9acc4611c426d7a911619ca322044092da497b39989315d922b9098cfd2f2a697ccc4fcd6324fcb994a844a5425caa42bcc74184659696d8cbd30c85abd3e2f522172ff57caf86597a7ca8c5cdb122c35db44509314cd354e55e2669cabd96e1) (k 8 18 0xc717a96aec2e58e1a3314a4ab86d3394e52a2ea15da644c98e2ecabcae7e999ec2665671073959763390e3fd4e344b98b8a731d1f13e488bf339764eaa3574b4344e1aa82f57e7b33c9395cfd3358e5ea30e22aac6af4af988bd2c2aab22811025ea7e9993285a5f31505722657148a5290952099abc652d2bdc21fe98c648ca5a57b851f390b2a8b02388b0a724acc3311044e6628c9c45dd05720974f8b233906282ff4ccabcbc975dc649997329508af18651a7d391377fa2ebb9081e53e49932b94ac5ca8c8313ea1132a531cc3146bd0a197a2e17241cdd177f9173fd7abb6884faaa9cabcc7142328ff8c92f45c20e6eff68aec5553957b0dc2cb)) (br 153 (k 8 15 0x1c317405234a480cbc48e6254aa26487d59ca6cc53b3fe02ac9019485ccc5512a497b262f0750ca4a76ac89595349565c213ed151cbb2466211e38cc4e16482c922688f263da4b4aa450ed2b8a62c980c94a395747e2e4b42d5465d8a33d9742ed4650d4f3dd34809c428e024ee3268a145198e5d93a999795e20298a14775953b2be7218b5751c64d3f33e8ec38bb2fcc5aba6eff29a67cac64c7e4a2eca6cbd1f28f2b29a97a8e9cc8d9721) (br 156 (k 7 15 0x2e662ac95270a8c83a16958891c5924055270c94658b957865cc53b63a7f230a32ed7254993174a44ee7eb1aae5d867cac4bc5d0b9295e17e58a9c4c6169ba5e91b1c9893b8c98abb0faaf4a5325e561494589527099e4c5326d98b5710b33cbfab8b51bcbf979fe8ba4c7fa8e52e5ea1a2f4927f730992253f55e16a1abd462bc988f64495e91ac462a4ae10c75895e4b97e5d8815ac059721) (br 159 (k 7 17 0x2868b51d630b0eac935399e63aaf2b56d3b0de41aec3d87b52d6237ac67f9c25dc7358d9e4acff58d26a315258d465395729d7628e7b48d8e9990cbc1fe97c0531b49c2a48a764952405315185398eabced4317ed7b0ea597733d2f2b4dc9ba5655e76ff47e432514b80a16aca5307) (br 162 (k 6 13 0xcf56ca4cc5615364289a8cb0ab2a8a82195c294a02344af4054948d4d5652990b2c161b893e5da8eb998ab2a495294a0307) (br 165 (k 7 14 0x68947254bc98a52708c72d6464064acb1311e602b8952a8a92a399268a4a544c989c1c2ecda918be4488550d3b4dd1f4ac719292d13180a8e4b6c61bd772f50cb683f98f2fb1a871f25e679b72b3fd4610e4f9fe91ac48fa6e98a46af31c4f9b67fa8c970c7979fe4baed9721) (k 8 16 0x23e8f63901345762ed012a55e11aacb4491224a94c50151c942ee62ac949a895224abb31d921773b48e0294c1c2cad23c9a21a291abd12246af4aca32ed42257312ed415c92b18f235260294b2cb197658d5753d3b4a58f2f23e4c62e2fd5e5d8b114947cff4ad625397e59a8c51cc333e56c710ba3a9e2fe869da6e7fabc2cd179da6ea1a56bb92825e166d88325e3e7fa2ea323e4ba769b9377fabc8b9febb12685b1c5897e5bd5f236586713c61d6267966875dc62c5c91a9e659239589d2d4c92cccfb1b1c51cf66787b2c65b2c6bf2c77351d5c5cd37ada62958519bcc30ce6d17cb3b1aee5f21)))))))
(br 133
(br 138 (k 8 18 0x2ab5148c971c4911229adb41aa811c57e37d8454899308f20fa59ce52b388599c512184751c57220e519265eaa49932d224dd2f25e9fd8c9fa475526e911472b50c648c94265d042fc795e95e1552d569465354ca2ecb132519aa9cabc1ec26b5502c2cb42649f5faf5721029ac749115e6193e48c652b50cc48ea5618e3e97acb28d07aa827e5e95a72a317e57a64aa94235b2c9fa6f078c85fa83652f48ca82cb2372d98897a6f1948cbf4ae4ae104cabcd5142cb8ca624664b21065906af196a315e51a9c652a4b930e32378a346c9f14a4c946af2a4c35098ed109897268cb4752fec62fc96cc4bd3467228e56c1) (br 141 (br 100 (k 7 18 0x4dd7745c5a937071664d8b3379263d8bd24c26c931ee5a5e87f0e2649b24c7bab8a14ecbd55e7e16c8caf4399363dcb46e35439936caafe9eb049e1d53b2f42baaf0745c99338931ed16a717c349264684f4d33b47c46a142fa4d665082851f31b543324c7b26572970672860e2190a4c92e45a7c2a5268f97a12c9baae1992e9b4ec5f3d83d92e59cb4690f6bd83889276b32c49d0f63eaf50ac7) (br 140 (k 8 17 0x3440cb9dac4a12a4da518995a8bd2bc4b9973b2cf1f14f2fb1a0c4b56abaa4a17499496aa5554138531d4931cd9955f57555525c689fab75548efe4bd3b50531b1a44aface4f6b270b2ac0b16989b32bd57aa96755ca741ec641d23bfa7c5365e91a4a55d219fa829ba5a2d4b90d54b8de428f633acc2c5aa42abc4bb2e770129619a469b85895e3393e7726f3d28cb94b870ad48e2bcb9288989b48941c589523d8ee51a7a5ca5cb616698ad55535525328b32e48fa5a2ce76b53786b26a7d356969079dd551f2aa42cc4f229a9fde49dac7552469fe2ca6a7f1f2aa6acc50739) (k 8 14 0x155578855998f01173314d480a722cdc31d089809c2609722a460a02b9468b94e4ca10146a8268ae4c14e4de31c60a34f224252d46972f5072d23a8fa629aa4260870b3280a24aad64a906a97a9127cc598a02b99690150535122a09a270c766ea10c2caafe3c92e4c952344bd98f015c862e553d5fcaaa7a5ca5e732301649f96cc572a09524b5c212a81384710b2b11aa791312cca39ca2451d6424daa4693eb92a602314892853140454c8d2d50642b5))) (br 156 (k 7 15 0xdb32c25e0e979aa60d2c98a32608c9204bd22cc3839973f0e12e5966a8cb50d0752cb6464bf3faae5aabc47c8fd2caad5c70cfd2e2e4e14056a45d7e68a8c5989d8c6af8eac92f60e2bd9651b1c1466598e97344b39a9aa9284d6329898a9927e9892ecb3556a4ed012a4b28c725e774b5fa824fcc752e464fc4cb1d9321) (br 159 (k 7 15 0x304b0aaea1a5e31d32c932cab8b54f5356596b196abd35356ac646a8af6094765c8c659834111a5f95559d370af4bace9bd844bd5cb4973436583fe3289a8e5e247014f4c52e4d1565414dce112bb0a6ea3cc582345590a2318a9528ea3d9b62ccaf31d7a31d8612eb320ca730d93191865c9a260993138394d4f42d52f55ca350b021fd6928ec23264319192b1a563255d3060ea1cc5ab2d) (k 8 17 0x8fc6445ca721d122f821d1768a268d2fd825294750e0e2431f41d2f2d24a2c292d1d3b8ca4650d2521480b04d51fc809c2b52268fa8c518a7a1c846a94725d37659464dca392ec3a276383dee5aaf0b52cd7325e32505921a307304d51014ad824ed59659372c701839aa970b6af92b4052ea396d5c4ac914063264a46344c90c52d54d2f66280a422fcbd709a2cb4bc50d2f5f92ea3143648649733b4752f8c91d809a30796b1c34489ab259a62a3928a348e5e13ea1244b918a5798ed115f4bf0292a7698a47011664293e58d314058ec9839632af47404c96084c5063a9731930498b25aa13238c9462a3e59a6292a86a31312cd23a38ea48a0264b5428c974057e9189764b06434b16a4968252cc764a4632cd541c51d01609aa83d2c70a4298a025c9012e6aea31c28e854c94a3809012a642af19683b1e5b45)))))
(br 127
(br 138 (k 8 17 0x13917e9f89165946838b55045d9972d197230a3408e2a0afe72b9052561265352f5423eca42648194ae5764a4b94948d488cf2646a99e92afe72c111d1291772f3066e5fa47611764fa476d508fa4aa4b2112e9197e16a594a92520b22c28b5bc9233882d52ab8d56da2d471b091226e8fb2c990b5c4e5ea350d0750b842a4bd2ec7b09f19c6f535765297a991074a5772f0bb65d042f576c148d4241c9f26ebb4bb447097268896d2d3f0d541e96b5887384993459763419414dc6194e5994652eff2f167254884cad4b92a4c329cb32fc59a5c16b534ca0e6aabc8fa8e721352d6c6ad9173744d23050906af6aa5e2be0e1219ba46af65d2c7b25ca34f8bd6045849150d5c93aae8f4b458e6e9392d97c1c5192e83a6f391a3251259383f91f27978a59fc9f83827e96c69534d541b1a844a54d505426b9bb2d7719) (br 144 (k 8 18 0x27ab534455d1f8ca9f35524285769a96a629015cd2350455d7693c652b47a3f2f29a3d8c59f96650672a3202b1ad69d85f97661a6b192d69a52c73276af2eeb64b455e6a5ac650117e7e26a61c652d2fcf64fd274dd1791b2ca2945a4864d2517b2a6a3e896a471347d8a53464a721468d2c4c94e4cb651547517e649295265b4580854a35a2c10c947d1d2fac6acaa2a9a474cb4923a8be74a4e44a09418fa2f8526e8ea9379508fa2c67a25ea1102bf4e4b5142609625852f534d225cbf2d67323266938a79fb260251c9f2c501325390a15794e2bca15a986389662be022d5522cd934d25664cb44fa73358cb542ee2e8fa0247d524189764467e6c45e5baf2cd1f61d73649012a4c95f91f45e6e17f13a093b4b4af13f25d76618975793f49f828f14d4fd765498625d5f8b1575467eb499f7929249a7657ace3325) (br 153 (k 6 12 0x12320f2925ea1cf5414d4b2a731d47c6497f25041d55355422cd125cd259220e51a5f1345d1d949177093b2dea5a76a7c8d29476032d) (br 156 (k 7 17 0x10716b232fd375045b53d47d675a92b15ea8ac73b1323ad255747eaa2db3b2ce406ab4947eea29b3b55c58d251f6ac642773f2776933e322a7194de0e8fc95354a434692b2a3f1d05964a5cced925aa86a58bb26e939139b54ccb2a77b25e6acec6ad2d2b8ca5227b2752e464ad238f870982bb256a38b8b94663b2d) (br 159 (k 7 15 0x4bd254b45a9734edaa52c8b0fecb196bb292a397949535532aaa6a93695464a4ed4b2a64be7695c941de5e92ac2aba6ecb07f2d4a355d2f50b02b0b565b1905d9973b54e322a7555754d4f535a58a6c6545474e14d56a0fe7b2b69daed4b30d921766592f9dc642bca92f6026099325475494a5432326a98264a934b96c1c16a51aae97a8581244bcd8632609c23868313) (br 162 (k 5 9 0x12352d1f4dd414d494a8264c75251296085dd25416492519695c7dc2496032d) (br 165 (k 7 14 0x23e93aaaa4b05232e4c941c4ecc3a691291854eaaa6ced3d8398f5242ee0e51d555d978c96a828d9654a94d525c2ecb52f4a35095264c1ccf96c6420e4b99ea138632a0a4f3519224ecb8ca4689ca4192a4c8ca396a5e27a4be5b0715593b2ca4aaa9eb563301) (k 8 17 0x13b22c23f6344d166591795a8c89a4658d432e501474c141d2365820dab194a52344e76af24a518a565894b052f898cb4a62e0a158479246c7192e4c14a5010c93050146aca97ac73b839074be3abb0cb4be0292925a09a29489e92e41923232aaa14d44064694c75251254a676ad92e6191d4a576c905d97a851bda3809932d11d80ad60e23a94b24b512570a532d203238b87097264cb51d4a63e1426d544835a47f172b511619c8b1b47f3d996c993d537121b4b5bfb546aa8c648a55359651d5c5d8cba685fd36762ec5dafc6f5ceb691cbc97a9aadb26c5b06bdae64de46a986310680abccd96297aec43b2ccf9dc1cbd89754ce15d847a0cbf65ae631b071765497a5797e6591369534cf9d97731acf95c963327))))))))
(br 143
(k 0 0 0x0)
(br 137
(k 8 18 0x11d068a84c15fc795daaa8e88eb44c1418571bd5f36c8ba669f5352f2901e52f4faeca9294c32bda25c9835111d25d7260cc41773b4be5a1872d9f827d765798667957556772d51e662764fb6ccf8d9534bd6325ebb93c64a9a76a3d2c4bc5d93f2d2771b49c891329114267ae63258d475491d5891d70ad469d8f57c574bd1727d764b92f62d5b52c4665ebb33c979382caa7214e6358f64db3c9727cbb8db242bd7f3264f23)
(br 138
(k 7 14 0x12912f2be8bcb54968a62252aca449baed8223a97cc4bb305722bdc2344e1a5a845d8bb2529c9a32d8baa62cdb6a5a5c4dd065086d93f71267552ee524e66a28cc72ec1c5224f976a127e3c9766397261b2c4cec693cb65f1923a9689f33e720bd339aa96cbd358c897adb1945d52284714c419e5f192bdc2b5)
(br 131
(br 141
(br 145 (k 8 20 0x324c14042ce3294a028e8b564845ccf64acc53b04c512eb90f6469aaa92d4b6474c911a3daca6aa3a5b1886749c8eb1c7e324599525b2d49a0ce93a9c234b959a5c4391ecf23294b1cd33b166348469ab3b47527bd85996c8be18c920f3e17254b24a52358e404d14c666a29015acb4a28ce37891514b55391e4b8914d8a725c8f6d9653251d678b299c974fa844589e4188b439452e4b5338b94b89720c9b6388c99c97294c54fb2c2cd622d53eb2965145539ecb62c5652785399ec932cb50b3c9d1e8326d8ebd16699b3e63a8a40545c79192c458ce51d4050e2d51916b9904a5adb5832f53eaf) (k 8 17 0x17b014c539139404da48a671909b80a333717a16d2753b241a592508c94e4b5b29aa2629298f7708f1ac87598cf9b0b5809c29ca4b65356769a8675553911ac9949294e45ab25554de3acf1275d67633e6e4cd394d4ab8a726d3725d8e0b6a723c9b4dd9e2af9b5cd373368d598b14e4735dcee324053547480833accc729c972aebbcd8c75163ab29ab3b11d63aae6790e51e0e5a7b08e4d6969b85dd16b1a9e1f1422465a7316aa30bb65a5c5565a92a6a94d5ebe9f070c754d4d54213e5da3b2913b949723cc043ccc53920e5a4b696474e14d51a4ed290d59d8e19aa526d27e93a52a31779da46322e6968b12cd77356769ac64e14756adb1962631d4cd355097a284bd2eb3b4dd922029ad556a23a2e4bd648c9608b968cc4a2a7a64ab28eca45ace65b17))
(br 153
(k 8 15 0x6294248c8c91ce4bb172c907b33caab0cd54f6764eea62447516b39324bb97975544912ab3932647194d494a9b310c32dab897aaf91ab2296af2d460b0cc92ee765449dcf45ace5295165f011865d92f30d5333e329bc94176b91aac9989526885dcbc6ad1c97b131707b45d1a678bfb36831bd865655152e5e6acec4397ab8837b0c43cbcd59d93b3562f630bd3468eac8d59dcc63251cba8c341b369792e6acec97c5d4553e521ab3b59464b0c9f5349fa932f2628cb3e4a2aab3c052917b491a25ca9252d933115551c5cb2652988c380cec98a9294d16472d)
(br 156 (k 8 17 0x277014d5314742e73b56d5317a6595f23534b9a92589466faa90a32d552549d9beea2a6a4aaf3b92c641532358d073719e19ca99da5e48ccf80a629a8a4c663ab50de2d67643a5c0c6a79dab64d866cf65464631cec3dd6c9b6389d96a5b1a4856192e4ed2f5db244f9274954b5489ddd4a6a2f55495358c84fae48c93f015a93b4dd234bc4ee3294a4a27d3b8baed4b186a3a5f3f1865da5e60a63276483db6d1727d2f2d) (br 159 (k 7 14 0x4ecc3324d12be97a8e55cafb1c7f25caf9d8379aa5eb6c4595e9bb0ec625e6ab6e97190d59d88ccee3aa1ca4465019d89db25455265e36e972514e5191612e12d7f6399625d7696ced4319651d4d373d82e7194d5254b5299daa6832b6459bd376182ec9730e76a49971912f8c98294a632d4ddb727) (br 162 (k 6 12 0x22e93893aaf015649398eabca676475494c517b191da1cb54b18e9492915594a458d2537f4764f23097aa72751c9f80a2eb5) (br 165 (k 7 16 0x34549163a38bd57d8321d596654997a6a1ab47988cf4be7719149324c735662356772302c5776d9ab3b33c33e77530e132eaa3a9925dcbc64c8e320bb9d99e91c667a246cb2bd574b6629a867c64973264a10e26cc737c8c63946cf565532aa96aca98a4a4c4cb31ca3a9cbe0327) (br 150 (k 8 16 0x31d570a9465464649b5785797668993478ea9e4669b6315bc18bb29b636dc9c80aa20fe236d251d3d51a4e63c6463b1e929765464f01b1cbc18268a8ec655c9b92e244a34f8856dd8d77171b66186497a529ec8eacadb30ef6325015a8afc649736ccf45eae66d3716c971226daec33ec67f12ed5e7caa93d55632556037b07f9b92f570c3809525c992b5938a912225ec9389731924b310f64b9025c95252b458e55cc72d48ca4a42a4e1b8fe8712c6357cec97880a14c79d8b95454918e93b24d18e8c70a964c9e53430b5a7a3a689011d51d12e61b24a1a9a50e9298dec50e5264a62910851c60264ad64e12f93a86a6a9f014ec4ed925ccc44064eafb02a7b0f293458f23) (br 145 (br 142 (k 5 8 0x17301324d1276adabaa9a6e97c645a54ec1b3349) (k 7 20 0x555375740a1ba9326a9833baaaa6a8a9ea1ca57f534609c2a8cf42c5518c943492aaa4acb314d45097214dbaaa33b4bd378ca7a9aa62c926e524b4aa33b32e7a50d3d136add24cb1833b948af22ca9b2e6301)) (k 8 16 0x48a3a57977294d5312a698c0405bcda9cf64d829c9d3d9379b6380cea721f365b61863b873b0871fccf252c79ddec92a3a98d8d0626cc356f0e07b20d4f3b202c7b985498e9b19c54b0e6e252beae6136259dc671fe6f3b2e641cbd76c91511bc5721cdb9d8c9b18cb36ea69702bd5161ced534be029aa62b5129a4a6eab86dcdd31a98cb167a4d6e5e4bee6196abd35494dd53196b9cbec606731d864b8974ddb629d0f63155b1ab6abeaca4ab29d1ad5d8cf32cc71866396caaa93ab58cbbcd9555fd1d58cacaeee62866f7532231c975a99630d2f5dd4431d065391e16c7f5ed0e2582da1cbb31abe7719)))))))))
(br 141
(br 90
(k 8 19 0x1234b49792d2ae4bced1d6793e4ec5725e476109392ecfa0a324be5a8e93e3251991dd42f59e31c732bd265893f390a725cbb2ccde23459cbd264f88967939464c99d832b24795e63a850a19188d4759e4993e464c94ed1d4297420e5e4fad619f2f428bd284af2728ca1646166939bc9721442c8c42b3e76670bd2864648e76232bd1dca127285679c4166cf498ee2cacf4bd23508cf10290cbeae24c49a5c77166cf9d840a4c91a7d5ed512e478ce978c4a3c8b31c9315d271729791b2c708a95e539465596793e8ea8c5d451ce4d532eaa90951484b9ad69da86afaab3991a6f17)
(br 100
(br 106 (k 5 10 0x1230875392f3b13429e766955c85276979729310a9f) (br 96 (k 5 10 0x4b4f4b650916a726c9712d5393626c875e90a1955550b3c9dad6af8c64de2ebb) (br 66 (k 5 10 0x9f25d3b26d1708727aae3dacc4f48d59ac4bd31c2349b27d665092ecf) (k 8 20 0xbd67a7a5ca554512a4feaa551d41a4a12e4891470a484ea32a8a32a7b1233dcb44aaf4a1ba8d45e942968afa569a22aca534eb9d0a14b4bd4a88ab292323ceb8908f4a85ea54422289dd54348a385115751a8353a875a2d84918bb9d92631d7b250f691a2e29d264b8a9254a72f4b92843da5d9e25d3e1523c93a599732d595572f58e4bd3b45d7649137ab9164b92f29e23e4f2357e5a29c9f2cc4eb1cbb5e8a72827325c4792ecf0f68baee765308f1673b2d89dc9455194d218f251144e994755e865509744186d25ac748646b584192ea748c9b2ce7625cc7678c725445e4a4551458976651d51e67081235661369323d2d54853936999cc612a46d5e9765889529a679954271))))
(br 140 (k 7 14 0x5054d0bb2a4b131d4a449554f67e4b4a1a688d59cbc978a34852da6a52db172599429697acf0bd5cc63a42cb356da10a6adcccb2978f93c8c2ea9a3292d5352a2f648a67559c8b32aeaf2f4bb17a5d19e4a5454d528b30f66daecb13895765859ddc8d4bcb14285c9b4b8ac457d5d33485ab3b) (br 145 (k 7 17 0x1212cc42abcc71aac10a749d5e2bd2d285665e98f29065135750d4a5355422bcc72f652591814b5219494235471214cb3051a6915e639e42f4b124d8e6d9364f95e4b9274ece2608c74ecaf304f223cc146942a918f4ddaa3a82bcb636b54c1bd891cf9179998eb92fa21d4d4dc679266395e65a5eaa25e8231e5a49c5898e5ca5cca4b4cb20cde26f5521496dd525354f339) (br 150 (k 6 12 0x4bc50b3cdb4ed7911a60946b91663395ea594660942a94e4ad99e609e446a0c94a3a4a5399dabe57d3e252c12e59e97) (br 155 (br 70 (k 4 6 0x284c117252982d52bc85) (k 6 20 0x45d3b2bc2e4a52793a035afa3a999b6b9294b12bdaa908d244952a10a9509c4578b92252150b048513b5d9574ed393059e6395e791395d9365798e83)) (k 5 12 0x12a624ae91448a54816a99625546b9176578678f6d55c9e4528610a43cae4af6aca46aa24a9)))))))
(br 150 (k 7 13 0x1474eca58a9326c658e8a07b64a52bb4ce772f1333465e0bb479464fd972fb18cb25d332be77190bed6d4b97a4a5f59627e67cbea6b88cb9da5327183230c72ec4595b3d9366d89f5da8e5e14a9f8b991cbc91d85971d) (br 144 (k 8 13 0x4942159e49e7694cbc319872b0596aae265a76b50d59786acbd824ee4a2532f998c14962e51493d949dc944fa664ba56d5a5b2430a8597899d5c536c69fcecaf9288f5e4a16585994242cbccb4f56a27657a2f4d4f5ab1922e9792745d474a44ed295dcbcaf60cdc9f94262d5b93a6612ebba7a8ecfc3267e8b17e58c9d331394098358abdaa2bcc730c46a3250ac45518658922d527649c978bad59622caf27254c9c99a4e234b157b558323) (k 8 17 0x16313abc90eb1a4abf286b993b5ce4a6ab242d67232e87231514289d9972f9e92f5189fac633cbc97dd44fccf9797432ca51265ea3aa95525e9e8e2b55d4850bf25cb5aaa7acb9c8919491425cb2cafba8cfaba735531616327542bf1e444ac6b52bc43ac4c9a4ae36d6a84f6d2a8a94616768ba5c9da8f3f33e4a25c17aca96b2365a82a3ce6bb1903da84af28ee656d3b2ca91a3ca3978b525d2316a91cbd9615ed5246cb28e8615f192fc58b264b1d)))))))))))
(br 138
(br 99
(br 134 (k 5 10 0x48461ce45fca4994c44e66261c640ea94b74a092f91a0c972fd19aa8275ba5fcbd6b30d76e1) (br 130 (k 8 18 0x2568f92b41e224cd550d135a524e49d564d14a53faa8fb2b29323a78a7c4519b6976b92b2222ad54a322b441cada7c4488a336d5c979555a2c31395ca421c4b0a4622116ad2e4912a53f544af68d145794a6e8cb28b2f09da488a5e90232d6b391ad2f672910992de5e658919cd54bb5ca42374a505ea752d95a6e83a3eb9888b920c83a44bb5c5a331030ae5a966579564a92229115283aa833d5c4fc9dabb028fcbd2d11696c44cb9588ca624eae44a972b51baa99c94b5dc9b25f2b5ad3326e99d7d5330d76e1) (k 8 17 0x29631abcc36893552c5ecbd1d708c36092f5cb7430ca9419ba9c977190e197a96b50a32556e971724c952a49a2505315142551925cb57097226525989a3554884b5c355bf8aaa465aa3296a9a9bb84c31c2a4d14afad62fccb97cc65656498c84aca5460952264c12b2a2982595cafc609525ca5e72484d1568bf4e428cbf5c96ae148490b463b0b12f52dba4b88e91d2b54b2566e970b3ae4ad484d18ec8c564c3aa9379595a0ad43d9ca3565218eb74a48a9aa8ce21ca54c6565155a294b9374e18eafe1711)))
(br 96
(br 127
(br 93 (k 6 14 0xc3234cb29494ac6152a14a47d4953161a7270cb44a4d150894a82b1a865e1968d49e43370af2150d70a5c506424b62651aac4c4a94350a5784c9ecaf28d96bf) (br 86 (k 7 17 0x5e4b92a45095e6597a434812f6ab290a9a0dc45c9522bd334fe53611baa5aaa33caba0d64032a2c9b57b74ab2151a3d8d228d9609b9ecd2cf146cba09874917a61ce4524b92a5614e529a592989a5ed1186558cf5a97e5854d4bd39918cf49e6f21) (br 156 (k 8 17 0x52d7b5ac5ac2c9fa432317b3312e5187f21d2128d5e25edd48cbf2d6679b25a859965597e5ad8c5c9a228c7b6e8b95adfc25ed1146bd6ea5a918b95585c9e45d4856a9117e25caf1fca36e9565a8dd2acb54884c4dd2d44a92aa8b55ca4a525352f5ba6885592e2e4f34b4852f28d222108728d2f6ea829b8dd96a462e50d5a8a35f8bc578814d4bd518a321d234bcbf9996a9085e9a2dd2acb5488f428c874bdba3765a2d646147410ccc35597e4b1722bca72cc4de96874bdba52d2121c4387790abd562bd335f867d2c87484bf4b9649b87921d2f3361992e378f6a36e8979189b4cc2e6963792ea31472f0cb86a6e91c856a55ca34b4a5a16af32d7e67) (br 177 (k 5 10 0x999a292a6e97d054b264e1112ac93232ca15c9a25e4995664291) (br 170 (k 8 18 0x598ee5391edd3325ea523c932a117a349327d30a22caf28e9240ae497b4438532504d15c897cdd231732d9497115694af6b2910b9246522f6b2a8929375892e559a08c35069268dfc4a4795093292949574ca3e9495c9a224655a5b29252991a2b917ab8d65221315665ad65254da5899937a5ca4a5cc422d6461d2455ad741db95711655b751f25e659bca492f94d2f362f259a9b29545492f259a9b41bf92f688842cca71ddba26542264fa524815c9a226468ae4919572917b59488bc284bd32d734b65224a86ca551506f22f6b261599574315c8a0b74cba49a23d00ede4b321dba4a5491e49950929284993e8815c94138496ca5226892c244e15c897d453266450af541ac8552e5c1a49641e49950a4a328993e8815c9a22e4992835924696ca52267) (k 6 18 0x121098a1a6e9e4875fc98a476b584e1546964c52548d2d899465852590de4374ab2d662a8a42990a5a16a9ac32d98a8a92aa25864359161345259ba464ba5b29))))))
(br 133 (k 8 14 0x131344a091391a6e96a4a16a46cc4c32497f54d112cde42234b989c291a4292a64a8a42a2a4b591564b9495a97e222e14fd1330dba107a5cc51746d3f4bebe0a32d6968ba7f3130c98b865a2acb5262dd113bccb498a3696a43b916a96ea41bb315e6bb5916a991119695e68ae5236325e4fd1b2372f48e829b9a214ec390ab457abe5aa6e5f8bd3568aac92d0db5a95697cdc19ccb28d5ebf9887d082988e25ec95795b5610b254ae5c22ad2361ce429c972dd379f8a497add14e5ba2eabcb5472b) (br 136 (k 5 10 0x15e61cb52914b374a1cb5b65158667c9d1714b508e12ecc3147276ecbca989749cbb6da5f37) (k 8 20 0x52d494848dd041c261d0552a8932a492794d5425f29164a9525176e8ab45d7e0af285bb2954549aa8e1524c308dabb6d2f50d3346e82bb24657a9e61867c4c6dabd4f1565396ac3a08a2c8cab2d4bf52e42ad091957413ca429893228293aaaa1a7eab45d2394a449897f390a36ea6e4dc0bb9fa96ab8990f5f1576b1492a4b913389ca5429ba5a55a72cf0b55ea922d4ab658912ee5a9cb6c49d3321e26c3a0816dba99b0d77354b1aaa93a369289196a7299d06b24dc89ac6aa9552b56393a4a49d3f94a729b8b730e6741a98a0e3571565514a45b84e932b96d986bb1c25798696ce66a0dd8d976db2668714f2365a70a8e2e13f49d4b21aad2ee82a14e4556625caa256a7270ad45e94249f1e505554a53996b753797c1d2b))))
(br 93 (br 134 (k 6 16 0x41c917f8a52347b939b661c64dd0979fe4ba4ecb8c95622ecb5f82d32f4cd2745cf22c92f8ca36bd274bf6e889add86e109f2ad1770a728c9196192f2ad172bd7ea9) (br 127 (k 8 19 0x6d2747950af4a50a15ea4415a7f26d1a57882cdd174f94ab9232a7849d334b9891a56c844dd425ca4a0ce5b9ac4d66e93a5e795652128e32232aca84b945e0ae125e27d279092a10a4792a48adc9f2f44aa642a65e44e6aaf9e63212f5366ea1378284cb97a6e25513a9a7e93c650616954d42b72068227e93c65374b85a57fabadc5496325a6645ed24a6fe5cc1c508a1556ae4c5295ecbc1325793f5312cb99b96383a2ecb82847abcbd55b44465275c9429495a9089928c93a4aa57089f1163d91b2705ca7c73ab95e5e4e5294862ebf1075097a2855a4bc93c655f5554b10750cdc83a9a2f55797aa7052ada22b572c3) (br 131 (k 8 16 0xc312f4158711082a5f1161a853114229a93a856a6ec64529564a94e2f8ce56ae499061c65395491d266222633912d4f8fe6916c5851d4e6623e9dc45e0a1f5ba1fc9f55c4572db2529783ed7c9faac7b36c6d93f2f8991318c7b36ce64e54926496aca4ca463a0e6db93882a7c971ec99222b5aad2f5c90527d135786da664de5e89b7499a0c465379795f464dd89a84b18b998a265ae67052ad8613255ae496a931d8bb4415e8eb45115b83f97b2f4fa2ecb) (k 8 17 0x4b44cb1254c45a25f996e12be6d956b92943456e52d3788b0c5949f1574ca5a28d574cc915089f54b84245c345132b96894a2156305ac64a94a54288a5ab726655ca7afae641a3c9b96e53ab5865f85ca8b630bf4fa8b571dc688d170a8ab765cbc13256b6c446623ba5ad11324fb2d7209927cb74ce62d14d84dd215162296b443462242a5adb1424693a5cb2dc20b970b2d4b1701dd861ddb75f5dd832928cd356e13f5b8ee53aaed115ac32fe5f13)))) (k 8 15 0x32ca8922d530c6a99632cc34a97e978cb51bfc65987072f23890248a9305099a1a83a84b96185e986a1264679724cd54caada2cd73391aa5e9869f1ba22d9e5792e917f84cb54db2fc33d425c9329f245554ae261428d9528320e8da1a914ae4f190af30cbf35465a66c632d0b266aa17eff2bd059ca564ad39449071c51b32c8519667a652232d2f55539096a371d2452b6a9392452b58d9661c2c4fa96978f251a730713329339659224f99e61c1573311fe65a5648a4e8996e6d97e678d5374bf15ec319e4dec227c918c91d4be62ff13e30ccf569230d057ead954ac8b1dd8667c154211f435196abfcbf0ee9ba4e5bb0d532116e9788b42dba0b331255192e45ad1b6054246d2646ca3abc1c8396e2dcb655bfd9e2ab074c49789aa8d3349d1b2be0e46e16dd5e89995f072dd86e1))))
(br 141
(br 93
(br 131 (br 139 (k 5 9 0x1014e45c9a254a529ccb480ad45892d8e8b19d972c9252dd) (br 109 (k 6 11 0x469532d252dd464b51596093254a022d4a38c89f94a94566829c95225a9ccee32869198084fa5c7920d1994a441e5294e5a24b6031d0a0ad48d96a76146772ee7f29d42b9) (br 79 (k 5 10 0xaf11a62848a265487d925a94544eae1724894a5f58d134bd7c8e9726498b6b) (k 7 20 0x232af47469d371dc4e31cc52b8831f9cf11d735ac58aca8e8dd464c72d7362bee6a5d9dc72d2a296aa5ebc5ac9cd9d2e18f6741e9c59c9b649ba8c967a5e7ca2a97972322bc6ea5e9f8f119b3a9e2c513b9965a5cfc96a028ecdd6f3b1926ea6e375294048ea26c913b80ad56f771963258e52cb128e623054a253751065293767564a38e894a62c108d4896ac9316275f)))) (k 8 20 0x46470a6a8e8a5284a9384c12825097ac9272dd554b7aceabc66764d4465554fd060de9637cef06b718e465c24c4e1488c152a3b6b13966c339894a464c970a3a384a1374c114265b24de464e1284c5374c131854a72dd55519324f72f0bd64a7c23a50c85baaca724ca32465214756adb2ae5092a4e5ba5aaab17192608b5464a1325966889692f25d5970972c9304c73d89894ab51ec9716a968a525e32cb0854b52e8cb440c670a5d36c904297ac94d95e52b056e4b5191c24d972c912ed14f9452a448676a0a3a50442c75215097b370a35c957949529c8c13c88d418a53052f2d0b99d9c3196d84c52150b6cd12f42153d988b38ea4e70972c90cb2e592b58bc04658c74b52ea5a822ba4b51d4292adb32d424ed278c8a1a629cb74992a470c661b11152445354bd692a5baaa89fa596a1825eced9313))
(br 79
(k 0 0 0x0)
(br 90
(br 96 (k 8 19 0x5c9c291099489c237537215fc48d2d62973392b44b4e19895ac92424caa245e72169b8a446597ac90a59ba9133e7665ce6624e64e485411b652e173908d5ba46832b55e58c995554b0d44c8b93243444e5b3148aaa3a90d2c5136495a2bcb99c9c3074ac59992658fe1fcc923cb307f4db2ccf22c4db1c4d9629728e622c4c933d3b1dcbd2a91733cbe2423c8d69b28ce631c5eb3ca393852cb2a2d64995292f1aa7928d721393197293c8d5f564356173b2dd5f01) (k 8 16 0x13125b1d11ea595a4b63acf0cf93a3a0c68f20cb3709722dd214dcbc479964bcee33858e3d211e4938a7a7cbd5f31879484951f8cb5548f4c4962bc9b294e12b89353d1d384a52e4de4b4bd67c8c4e5c2649721265797a42b854580858c047998a6a404b72e442a733d1732f152792565a20331192e12be420dd90a149715fb2a7696ce63b0b14147602968e124e8ec042451eaac652a4b4499964da5706384a919f013593913d4ed261ad9f272a4f24ed6b57c80a5a24d2a15cf3232630bb386794a5797293c6496cc501a590149c9d9971d06b19d261f96eaf295630713964952162914e4c9406622453b33e4e4063a0b78ca4285a46b11265e96f015794b0d))
(br 87
(k 8 16 0x94ad631b7415296add063389d926b74a52231b1f192324aa965dd63231c2555398c88926521464a9554ad91c34474ad91c441625e8ce6590e56a0e47012468e95a245018cc2c6d89d9a29712e12f65356763c96246b6c509074d0a1808975695d16d3f9cc2c4396e50c1e6e5948d05ca5c8d48afe2d2afd153b809379cc2d132aa80a7285c1e5a107552423c91254ab43c89ca0c8d588d59088d53d2731d0e066a8891486ee972ef3712e9bd3db7010916d9394050e4e5019b94e63c2c2354143870a1e96435624e4b185c1e4648c9cca52d2529cadc9c8514c743a9690ce6766da465049c9124cced2348c35bac1)
(br 99
(br 128 (k 8 14 0x12753d1d18256cdc5baae2dd2659e5aa5d7c555674c4b388926306b724ebeb9ddcab896d9d5f5cdb35dc9b9bc2c2e5212c6627092d8e8e12c45e1274f477a6254a7a6f2738499c77360a95e9a25694e2548558c9c98a6d1d09554962e141c8c538855e93a4bc54d045e9264e84daa4a796c8e4e1654a8ea42aa454cb49d2f4b37085993a53cb63a0f65bcb4615cb242ca92ce4b1cb5c20bd5493a596732333e4f19) (br 134 (k 7 19 0x2f40fb2158865932b170c745893290ab4a9060de5692a6235513254a4e5289dae29170a3add1c258849a6d71273615644da4b2149c34b85312be48c694da4e24dc23f242609344853698a4e28aa97096e76485414c454a4eca4c4a5abe49b8527ab867ce5274c4e15e8c1535214e46093a5e94554b85278fb242f455565a8ac467ce433e72c993a62529c319) (br 136 (k 5 13 0x262ab9391d4ad2771d3849b3664dedc70a3b9b9ba5c4dd5f4bc8c98aaa56a3add26270a7319) (br 133 (k 7 17 0x2b555474304c54b97254afe8eaaa4ece19ccb48eaaa5692d66d2f232421674b4f52f14f212c6622433b2152d8e892a5aa9274bd7083dcb572c9151708c95465a384b93268a9aa6217f58d5251b853190aaa569218eb7412d185219d93a53b24d12a4bd4d90e5284aa44a95c8c9485c22e4aacc67319) (br 103 (k 5 13 0xdd2342e592a89c298a728ea333d2338311d64a33591314653996a4b4b232a3) (k 8 20 0x8caf51d32c64a3215260e6c96f0d379e8cdae641a6eb71069b86c272ee3312c3f2329695c529726f4a89c953192832da5854c651d325633b2324e4c92e637a6e41a5496a8b3d12ea0a6e54a8ab19da4c94a3b6b19241ab2465622752d2a44b91d64a335960c8cd9c33739544a9294b98ca624c65b4b23aa313964ca98cac56f5f05d64906aa8a2ca5515683caf52d596728e8a795c3f1bc9e63c29c7749ddd670b964aaa8e8fd5f12c4894a8e9c25725a6f4a89697a7925696294a29971d272aa99254c656323))))))
(br 128 (k 7 13 0x589155d484a5a7a90b3cd136cb311a658a91e529528894e66225c755c86594f3b4be4f2d14b1e52f678972948b6d9665164226c4be8ab2ae494a9467a5f2796a8414ed54953624a9b4389b29e9e36c4bb2c53d3d4a2cca71aaa5a5d7225ecf1223f92ecb93c8c2f4a132cca11a4e9973b544bd4b64a4f58352d2f53d0a2848553ca76a93b14296adccf32c9da9e8a28aa722c9714e9b32e4ec9) (br 149 (k 0 0 0x0) (br 134 (k 7 14 0x876ea0e93a2ea31ba4ba9ccb079225ba495329148c51646548899aaa9a0d5436e269d87949d21384892a646ad12f4699e9e86ad74a127a26e96bd32e62282cf1422852eb789a4e5153533ccb495c2125515373b196e119f1390b243b92e30a22598548fe6592c6133d92244c5444bd27665b26623764f39) (k 8 16 0x32c70c8c8d1c293b742c662a893d70a4ec9067891aed8e8236d1720c58db6972d25cced239885cab2913a8accc4a9aa8a58f29ecc5276496549cb9506732d0aaa725ecf46ab6e46554834e65a28dba49c6ad9d932906e97341286c63a9a2568e1648e12e6729a8d5215251795644b907692e45c9d65b6312d4bce452cb1929c2c9988c93752d0911d65a9184cadc50a9ccb6485bced1f32d239ccc451b86430b0975b9461232d2b4c9679b7131aa173314f68a2629e9315bd2f41cb45396eddb1afe48cdd56896a5e7311)))))))))
(br 144
(br 96
(br 128
(br 150 (k 6 12 0xa6b2a85923254d4b506f59592aecb5619233b12931cbb61d149da46af0972364a328ea9a8c92bd7952529a285364ab2a8ac933cd26252948bfc95a16a1949a6a4731) (br 145 (k 7 12 0xa7adabbaf6af52c5b55e348fad49233f31c57a6663b0cb5a8eb394e9b935998b3ccd7b4b94d15f6ba583ea1aaf6a4919fcec4f53f51c34d267216224586b5292d5a18b68d3494e53597c9c30c9da4686b5a5e29b49266a5cedaa4ed279a897a9ac75ecad95b5753d9cc9ecb31) (k 8 16 0x131245ab0b11a6abfc6595e1e6e29db0ccf2169593b50e4eab25e99a2e25d4b2ae4e292971965dd2c93aadfe354b52929d9974b2ad8618e55d3727149998d5a5bfc93a169998e5db0f3629b255d4d50ab2ed974b214a112f5ae976518e3fcbba588e4bd5f2212e99bfc9998ec32cb27c389da7aa1aaeb2c9499a4ed512eb525e98a7699894b0e56858d57fd2efa22f2714265a7699a16c312e5d897a5bfee6c9129a59332ec6599e5adab4b7f84b9965d946ffb990b4fd3349d5ebf01a99e851dc6aa5ea17f899a8586495292af3593861aec97d2c30eaea1c9e762acabad65b98668bfd5f37)))
(br 133 (br 99 (k 7 12 0x5bc9755d4b2643752d48ccb48cc4a0a466e96a2d52216b2d1534148e56296bf296b55067216c691664ec7c852d592e10b491a8924b0d2b592918a3a9264a56a71229b07346a7a88ab4b76e86ea6cb12b56ac314b448ea6292256833911a5a349196931918752b57eaf) (k 8 16 0x2ff4ec3a9c50a777715d5718630cdb3397e2a5395385f99c4d96655a1c525c2899fea7a58ab14ea3d2eae8ba2c13970c457347ed644d6e5042b932a4b5246a7ac92829d9ff6329688ab4a0ce52bab939272a6996e11694f6aea6c4cb491aff9fa5c44cff32ce11c369558ff384cb5a91132d7e3fd3122697a7e8316f7f9c2a3aaf2b2d244a465a4452d2a4b4a22a4952e14c5baa328e28f4b20c48a5c62ce44694e4bab56a52cb721c972d45b92e5a9d42de9643a0d5616b4c4a3a5d1d770a3a5a9c15ac39febbd2d3fb5996975f8a395a9caee4bdbca3cfe462936f2a55d52c98a7a929a24b1565928e5b92e53a0cb78abd6696428894ba465aaf)) (br 136 (k 6 14 0x51d6b4ec6ac4cb1a720f29498abb24539938a3a97279d9392463e4ee26dd0a2d1cdb2de96a1a722b5399d94b4ee5ebf1632ee2697d0418ab2a8b2728b4b31e8e293455955b23) (br 137 (k 7 14 0x15e0c955d1cdbab93f4ce3eb5b7447caf18c5ae3e87a39874b1aa619476e993291929485bd854d12f6b55e973b157a2ad658cb4aecc95264a5a8a49934b2a5ab411479f9472b55e5364f2312e435764ed294d54d27628e8f57a597529ac529ab54d464a92d5192b197725a0855dc492a9a61ac2bb16ecbb0f2b142928a0c94a13eb265a171b09ab3f2be46ff) (br 139 (k 5 9 0x9dc945d85dcc6762af315857347e672d2c6c9ab64e667372929ba9f23) (br 134 (br 145 (k 7 15 0x58543070a62a2a3c32e4ea5a679728b3f4a69a5257332e5e32b3b4c545b0a86276a7a8b614bd4348d1c4885970949a28ca384af628915a8a4d16caad0ff4c69a9789729b27292c7a2aea5fd6b50c9392ecb5cd495a893cec98d25aac9) (k 8 15 0x276ff49c4c98623e99ce6772f534a694d5aaea24ea1d364a25d276a861ced6d3854528a5366270cbc2af2f9d9c2a3a633325e43c9c5268a29d6a6abfe96c9157536967f94b949279d85ae767fa9a94d2e3eab1290854eccb9792f99b869627218c79568c55da534b7f887252ff57afc2b74758e92a5939b99b628eab1eeae35652525632969cac648d5e5e18f4b55d3f2c77328aa88a4b54b5496faa5c9e764a53b0aba6d4b9d922495c32f9988324f391aac91279ca5e91252979c3698fb74ab992a588d5d963635399f94ba389dbfc5db0c92a8a525ba62b865e2daff386661654fd233b5dc61db4559ba62b84a5d163f41)) (k 6 10 0x12b5c49151c49e7629b45314b5d9696ab0adb6af2584c528f311e696b52969992f2b6c6297594bd299ca8f372572d04d4a6962ccb730c7f9985aa8aad4c499c964ec9)))))))
(br 128 (k 7 12 0x2169925e99a46c92969199696a449792625f65524ad32d43918ad2d59f271235a97e9ba8628e5a0915ac8d971d05aa8696cc6161055890b5ab2cad919265babca4aae9682db246f20d192d56e9295ac3) (br 130 (k 8 18 0x52c834dc5f55c7b25d3347d231925a9a223e1f50a28d272f0a7649764e9ba62963251239daaf3948997311766e96a688b12ecdd344a992892ac4dd2d4a99c89d2568f9ec68cc4b313a46966dd5b83cc7c850d242aa491272b123e4bd25d5ad2c9568a9176d11a2dd88b0cb5b0655d9e3253912da5b0ecf10a3ba22dd2cc3365fcaeae7b97896997632634b1ba67cae8e2157355c2665e619a52d24e7e374b31ec5fb372b9d8b31eccf4ae6e12d518cf4b4c52cd6e4c9972f9985a96259cbc325474ad6f4d2641ed524c98a6196658c9459c44cb8f84c67299534ab92696a8c28cc56ea62a69672532e1628ea6d253b4b51132e46e108332cad9d8b3a383a9a248cc4b385a6e9991115a85b2e46af) (k 8 19 0x25eb109faaeb1cecad1c333a088fadc61ab696c916a97192bf04897662cbdc22dc4d1a4a2d249347d92dd15aa58c928dbb270a4a873b2bd5a15ab165c8caba964b82656e5397e5ab24c52c662048b75524b98a5f96658c942cd925aa46990672d8dea5a725f92ea3162cb70923131649bb250892cd316496a325bab719224b4951559224916ea46ad618b52b52315256afd5f0b0a49272f162cb919baa0891a833916a4ba5acb85c741764ca54852d65e5192f4cd6e2d59632e4625c2d532aba9a51a4a65b84b1ab248abcc28992dccb5356a9acc4918b9cec875356e92b0e17190ad2fa3cac4e12a64648e828f92310a92a75ba27aa0a96a2a924bc8c48a3a5698add162599ba7095ebf85a6f11))))
(br 128 (k 8 16 0x32d5b26c25a4b54e96ad90d295315d85b1bcc920c252cb52afd272f08b1326490694a4e5e57119126bf9798c8ca5a6497e324832b6bf979ec64a728ea5a43622a088929632870a5a1e1a3da828ea320f7194765a55d196491d5ad1c5495a5c96a4bd39496328e91950e2286b3c4dd4125f2d839394961a888c92d48f8cb0c4b6b64d87b22c9b1172f52cb18382f56a4e9532f4c85ec1d0d568bd0c34d91658c1d822c4968bd5acbd9632c56e7a65865ad48397963079c951056cbd36a59652b596831bca5962972961269d65afe221492f4932bd6b5b18b458ac45dec3b52c969827b32e8723) (br 136 (k 7 17 0x50ca32c72f52c58a5ea5c8c548912e65abf8c3b1a3a256724ec9dcbd4b5d89da972d46c64b383c93a60a6f3b5dcbd98353276cfac856ac77314e56a0c9b2ee5ea587b54cbb51b74254b160c6f54ca33d926971855347b9d92615aa282aab54529552488eb5525ea597f4712a5fdc42c4e14ea8b1d91ac6244894e45793a51b05ba0b14a4bd48d445d97aa92ab398cc352b) (br 149 (k 0 0 0x0) (br 140 (k 8 16 0x589233b51c549319ccbc4e65ea32725a9c2cb0b12e44999eb52a44ca4a54d552224cc3bf8122b5545273b08523e7645ab6c3b184194a4b9ba5cd442e4e14998667adeb58e8a9296b52c59225f5157429c774188e2da6ec35d89da477567ccf17325c3f1bc939d89da5646a999f672ea328b1324a9aaaca5acbc4999e4ba8c56ccb91cf67216762d2b3b0b99dcf4cf28c56d49b9cbc2553d9d9595454d2f65f6352e5b07) (k 8 17 0x68ce4a9304bb0f29ca7e1064d976954bea260b242ed929ecdc378ae6ea5ca28c12a6aa64a724e45467657aa52b230c94985553d505933b3d931344a52e59e2e49d937add649dcf456ee6d7cbd86555314e4b9172c917268a546492b4b1929ccbe472d2725492f28c8b52d821629ece4c1544bb52d921929ccee5a4bc9417a4bcb1a4b04134939daae5ea44e14a4136bd2b50e6798649da59213960992709263868f555f85d8ea48b85314e4c925e2532f9d986c16e86496b2f10e5aaa33b18256b0e9651c2a4872d4c36096270b24a6a87511933115183996192c15469b2991c34918709a32337424b39276764292f564b1a4b24264855246b22dc2b5272948b5215932d83c74569626e92ea596b1f)))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 114 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(113, true), (124, false), (118, true), (115, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 119 = 0 := hmem (119, 0) (by decide)
        simp [hcell]
      · have hcell : c 116 = 0 := hmem (116, 0) (by decide)
        simp [hcell]
    )
  · exact use [(113, true), (124, false), (118, true), (115, false), (135, false), (126, false), (105, false), (132, false)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1.main
