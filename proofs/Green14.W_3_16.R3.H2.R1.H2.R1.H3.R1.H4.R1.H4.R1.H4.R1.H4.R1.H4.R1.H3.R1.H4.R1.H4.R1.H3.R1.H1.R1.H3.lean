import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H1.R1.H3` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3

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
    ClosedState 116 238 (0x200180000020000000000000000000000, 0x4600000800000000000000000000000) ∧
    ClosedState 116 238 (0x8180000000000000000000000000000, 0x1204601240000000000000000000000000) ∧
    ClosedState 116 238 (0x180000000000000000000000000000, 0x120c601240000000000000000000000000) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (br 87
(br 99 (br 157 (k 5 11 0x2d485106ad2543786f19c8f28c3306c434c8d52a5292b5029d125469aac5) (k 7 15 0x1ee8ad3d671973dd6f12f7bdee8618b7b22ef74569e3151515ee612f2bd0d73cd9ec26ae130c21c56afd3e2e52d313168e45d0fa1d6d6b0c9234873de4a23c5f21d6a29ea0a0347379860dec3a9e92a74893155b1c293a624569e9324af73d88d2d4c31bcbba6297a4e4569e59d4f3168e7b0f641bdc160b2448a61b87e7b17c6f20c360715a8653de4a1644f0dd327b14c4e97c6730ca7a4e8720c572b)) (br 106 (k 8 15 0x2e493ad5252de49d2ba3ab641d094992145d0926caf01256b095a42493a1ea7ad5270b2a45a870ad52654c54a28452661680837a34a327c9724c2f93650890a6d4f4ad07389ec308ba208b226cf22163dcf52b41c9b38a3d6a9d24a49d2949492a5249212249019284e8a25292d146e2a3194150b4bd27405291331520325369474bca3afeaf88121e5f432c684a8e26c879dd9ca3c1e42283454ec8b49d5d25a8aa4f4f22a90c961ebb11685a4e12b4f8ca528788aa1e811c4514064a2e52743e2ec5) (br 107 (k 6 10 0x1214960253c3456ca4810a78287b25d6a6eae4514b548495a5b474e91953d1742c8b5389d2e50d80af424ca794972c1) (br 100 (k 7 14 0x17a29a568c2bf9471516b214445dc94cb4514222b4f22a32b851a43ca34e46d244495297a568f745429e768d26c90c2d6b0d0b59aa5a928b58a88118a65568ad86ca42366a2e85aa0290a364a484f76e8b53761a29cc53dd7ab9) (k 7 15 0x10d2e45ca1a45a9d0121ab08aebb0b54ea6227cbdb088ca949f4d4bd4568a445722744b68a244792f4a547a528b28a48a9c4b523170653c95a4e9225c89d23cb94693eb570b148712d2f4b580a2a112469ec670aeb7a2c6f629ee1ed4e18a8aa3d0d21aa76eb0c16abdca58a8a97a5c9bac1)))))
(br 135
(br 92 (br 100 (k 4 8 0x48a4325234bd43453a1662ad4c7) (br 99 (k 3 5 0x88a4ac512792c150d) (br 106 (k 3 5 0x12122ed9216b528ca9) (br 134 (k 0 0 0x0) (br 96 (k 0 0 0x0) (k 6 15 0x5ad644eac4a5a469faeeb6a4e98c4426d7b4192a522753f2d4a782b6449529415b2a296a54b148d)))))) (k 7 10 0x96b148d2b5051826c91edd2f621e16cb8871ac8bc5afe9d85d8f687a1c9c2873b4c5a25d845b64b52ed8a28a4eb14bd435ba1764bd152912290c3486a4a4bad5929b22a7ca0a8ca4216ad52dcc53448694e6896ac9a28d11a29d3169da3cc5a169d90b90b564e2ec8f344a91156caae62a5))
(br 79
(br 107 (k 6 12 0x4044fd2d809ac4342ca7046ad5059485b4085b414dd5cb048b94e0d637a34a742d6a2dcb521a7411a9d42d6a9705ec2c712dd721c4b74e936304b726d02d915b3d92e438ee304d6a3) (br 106 (k 6 10 0x1c48d45cc522e5a8b53891a62ae45cc2480926225761bc812953a27ebb2ad2e49c372e546e105d11d764b9b251a1c132379b44c8de794257642a2e24e9305f4290ebb0dd6a9b) (br 112 (k 5 11 0x1bc69244b74e9152b502949565cb0427532539228b8a745d8225696c450742c94c556ac5) (br 98 (k 6 11 0x16add1821224ec9461253172d5b2b906523c9936523310bb1bdb28b96a9b0a745d3a0de8b94e9d2edb2a5) (k 6 15 0x14a559364f49d27a4ead45ec141493cc946d5049d22882a45412996a53b757212548d31484a76ea0ab916b292f576d909d84972c1)))))
(br 71
(br 99
(br 45 (k 6 12 0x4cb14952d50da7b845a85e354b5314873b0433ddc25f257272144953a3690a4698a1ed011843de9e30a4e42a4d6ab9) (k 7 15 0x3859f162709ef4f17d31244c32fe418b921c861c243a4a5cd3c96384872e4c3172439878b49d7f4bdab65c5e23292a52430962fadcec16ab9a7b169da4e4392261cac5c98629eb190ee1425ee2568bb84694c50949d267b))
(br 97 (k 5 11 0x12e45c0529116c522449d2b13252ab6179ecab2785593685244ce26cb74b8575bd16d9) (br 98 (k 7 13 0x912e40beb18a79da2c9d5286f2647ba2d362449d29d72d90670fc8b265173454a0f74587f4f345174d972a92d4a28da1baa52dd2241c1f45d6f49c1947b1c4ab258be9393c4551a55bdc499564322d6ae1) (br 106 (k 7 14 0x55dbd8710b70a12212935c94a4f1264496c42d293aa2a44962a316a528868b0b95aa5c6894a1ec26ce21c50b688712089b17cf24cb844dc9d0911210ce2a55aa748596a5caa425a4e28c8b4d90e10451224a95293d2f572d9) (br 110 (k 4 4 0x2d46129c3c8b96c96abd) (br 112 (k 5 7 0x4a5ee4e94eb512e514a5519214b4f95aaf422a52328eb0d) (br 94 (k 6 14 0x24ad905f4d92548490cbd176cc244ad014dc9c26db3310458870b2dc9b19d271166d275b226c715a86f0714353ad151a948b94eb9) (k 6 15 0x3aad505036a2c85514a928d4a146a59e91a24e9dc642ac2c7126c8d4e82164da964b3b49c24ea592c2449c9e21a1c915a95a27448ad65a1467ba9458c261ad1))))))))
(br 55
(br 151
(k 7 12 0x2ed3b6397a609a249db30910e9393b49c87b790d4a4439331548576a38bb13c9753b8453a2a354c922ac55d8d1548c549ca96ca9405f7b4ad3b5a952325474b94f4ac35a0e9ddbca945850dc2a796753e125cd4f93b544ca4a5ab146aa52d9325769b03151693af61de0c86116b516c4f304c73587b1ac9726d4ba394ec3)
(br 159
(k 7 13 0x42d3b4ac858bd434d1176c99da6c4da529bcc491a4a5f5373564e43676455392a48198a942ee5a2ee2a1326a97abb4e93d5146a993294d52d18a9a9bb111076aa5264c556a345114055228cb54a582e104c8aea4aedaa5b898a468bb657a2ed1542dc22758242d0d68c24364c5a2897344d99495b9ba1ac3)
(br 191
(k 8 15 0x45d2b4ed0930c95a769b2970b5ec95a2f5728a32a9a6aa6e868dc276c2869434adab8712ba8a8e2b29aa9b373549d85c9c3151570986c7296a18d124294a2ae19d86cdc3231c29aab69ba17174969e24280a5a84a2e85b864e53c90a2b3b10b9ba8727528b524ed5204629b29d2a45e96e649a2a31463727685a2c91a1627612bb4d85736454a6c6b24c4550b5a9266c869105828b0d91aca526d164994e1f04c3651649952608dc4a5825a90dae4dd2549cc761dbc97)
(br 199
(k 7 15 0x22d091095d91687216a1a2e9b0929eca716d6a14e4dad53a6086e548d93393755d16d730ca198b42e6f271466c8dd2555b494549b281a2835ce185e7c85d5c85c9d815366e2943063288a2ae11b25d933090ce4ca0ed74e94742c8ca2aa51a30912342d155d95251b84d76a90935cc3868e12edb35ed4317d272b68730d8f4f)
(br 207
(br 167 (k 7 15 0x56c8698fa129c8590b17685a56e1d9a623864e2d545365ae22d2d4d8a76195c42dc2938a7454d96b8bb4d9864ed2b27695ecc5da6c95ded2712568976275830b0a846982dd21693cdca720dd451982639ba146d1374c9306165389d30576274a926cc7355b22752d4262a6d0e135d3a638c78c9234c4c7b3a64274adcb48b22ab51164492a53926c1708d54546ca74a952986c5) (k 6 12 0x80cec27487424c79da968bc94c30c52dd0b9da1242e4e18a5dced0b2172770860c2d0e61cdc42e6e4dd47939278bb5c4dd8b56e76518f656d375da2ea7))
(br 215 (br 75 (k 0 0 0x0) (br 183 (br 99 (k 4 6 0x17625d3c870e121d76c5c9cc3) (k 7 15 0x14f1239b85ea7a862748b53d3b50d372710e4d86ea74d5b168b61e76a7885cdd4750c85d3e4ea5049b543b1956a3550d454dd27a80af4b73153a48d294349ba4e91cb4b5193215d9524a4a7a4e9d60b8410c5b26c4daedaa5b84db657a42d157090b4f48b19c5b365a260c241128b16c4329d6a11621ad53a121859268aa2c5b19d524a45b22c676cb5c93a1ac3)) (k 6 9 0xbb29d0b5ec8ba5691a6f5712648d76a399c528c3b08bb8690935dab87256514c1b47378590b4ae8f27176958962f90e93986c7))) (br 223 (br 167 (k 7 14 0xb52a4bb28c2ecc592a5635e5a2ec67364a3c58c52ee8a9d24aa0a5a1ae9d4252da2a041b3278c90e82a2a969c26b90b84b548ca4a95a960e1426df8b68d83445314ae16306abaded1b670b48d2b64e4f371154252d5a8b5539464e89bb54c95dc3448d3770a629392b43986c7) (k 7 15 0x52d4303176685cdc2f7085db854f3b28608685cdd5b50c2f29e76a528684864a96768728ea1a0e9b26e8aa0ec31b356c92c2e6e838b52a6865ac5b10e8ed702466bc588652557d9ced9368d832ec68b530b9b8d7a185f27)) (br 167 (k 8 14 0x28cd9216366ea28ca9a8a12968a94252d408bb2d4af450d6ada8e4997685a9a176e135cc32b8d9314a7216bb40cdc294999ea1622a3e56ae12a58a2953b425b20b570b15ba25a5aa124ae2ae160892a0ab5454a92ae6c8da83b05ae9d10e5da8e859254e5354554a24692aed0b456124543756d56d375dc65c22168aad5aed522a1ac7b42ca3538dd4e95222a84b54c95d9870d11a12b1513a5aaec4e902449324ab15c22ec2edc27b2f95b3650e36586c7) (k 7 14 0x45cdd4b50d170bd072168ba868710f091a22aec5946a724294a5b3718a91a528ad9dc243884a1a90a47370bc5da9d4b3b1434ec9da8745426ce83a6c94892a1b0142c9da2f1529d6a2164594e4dad53a2cf3b41c94a433751d176c8dd2d4d54b51545d52d724286a4a8a9375ae0ec3054936499178b50dae60d7330691e2d43199487566458be598b10f664a7273b26a80a4a8494a70c2e6f27)))))))))
(br 151
(br 47 (k 7 13 0x12b2e4dd25cc312b9aa864852b415234a5154d91548d8a62d3b93b649389e50d2b4b98a1ad3b1ec8b3dc9753ad42f642828c38aa1293b0429e423661227a53dfe4aaf8b0c55271ab0d48e9e12e9b57d43246e1316ce242e13166ebb) (br 39 (k 7 14 0xc32f4a52123654a5c9074ad873510e4ad869d91c52d7c1ed2b438d5374c1344969dd0c53ca761947544c73561231e629da344c62aa7a1283a6ea1a562ee429489baee1ae112b41d29709635297261b143dd6fbda7727) (br 15 (k 7 15 0x30a9e458f635aecf710c6092522d767b99c5a9524711626cab4395c7b89d22cc95d9dc4384596a29aed834d98697186c71764984d9ecab13693182c333886304432d48e19c8d2b8672a4c12d43096abb438871925a9a229a6cbdc9cc34b84b49d3b2768730d8e2f) (br 7 (k 7 13 0x429525d8f29b24c549825a976871262d976771865d8bb43926c724e84927929a28b9869720ca70bb4d8a795cbb4586c9ee8b10c45a0ebb4390608b7b99d472ecee29e9da2cbb5388730cab4b8ab25d8e3f) (br 31 (k 7 14 0x10c458d6218f6bb13b304d62188758cc313a2f7ba8e425251ec8b5d99c30d3b26cce470bb4d833a6cab4ad0e212679d95c338ae7ba8e15d7b4ec8622d095d9dc1dd761c2bb4386488e8b2ee7661a9c62c962ecf7439434ac70a6238612bb05784e0cab51d364ad8697077b19374ad0e52d7b59d2b61a76c7) (k 7 15 0xc2bb04eb64a92ed360c24d9ee4e9d8a93058667152429825a91c1428124d7624c5da6cce570ce548676096a1c2b549460c2576870c592cbb2adc24ad0e0a695b54c93453651cf76184d9a38b5ee4e9713b8498a21d274edc22ed2b4ed721dc6725d86c70775d92ea7))))))
(br 47
(br 159
(br 93 (k 6 14 0x4a52522284a2a86a768593b33d3daf12f7f2523164b6710e304d94bd6cb0a9e60e16adcdc12ab54248b2650e3b) (k 6 15 0x324d130c3858a4b97a5c9ba5ba744451748d8a5e8ad90f372ad4548e4a2b612137adc960a414ad94a2a2e4876ab6436486279431c2a1d6d2e1ec9722dae62ad48292d8489d4a62ac1))
(br 191 (k 6 10 0xe130d2b4ec95c9c4968695a4e971ee4e982b710d44515ab92ed710d34517708b545d7236586c70f7218f71b93748eae3dda21782e4c3425eed924e7baecc13b88d2645c9c2a69ecc312a6b2ad8f4f) (br 199 (k 7 15 0x49d37344ab2e4c326e4b93a5c986a2ac64dd1793b6449d2eb526ea197293b1c93a2abb1762e495af6ada8e858c11788b30492a6b6426d092e5b29d21236532bb3390b22cbb538b1d6d7b52ca3aac5da1d8f4f) (br 207 (k 7 12 0x45463c950b45c5d8d99d96e85cdc18719455256392e85a975b0d96392e85cac80a2a20c771ec8b25db222d6ad72b6a5b669d8c124e1622e2e16d7b4acb90915c986d91aabb23282a2a55a1261972c13b88593693b64f71565cb048aa1a709aa60aed0e2349913d3dcbb709727b1b2c31acab1ee5da1d8f4f) (br 215 (k 7 13 0x50d5742d4710b9ba56a3b848ba569b147a2ae4c358c2ecce5bb6eabcec60d769da16306d942d4795a2f2727693aae5a92ed72165d92d4552b45dee3dd2b42e4e2f4b937424f164ee6e55b6445b169baec8ab04ce2e422f16d913b49f16bb13a5cb04ab3b891d5cf7538bb4acadaf6959ec772ad8f4f) (br 223 (k 8 15 0x50cb52ee95b84a1a2e95a6c86a6a4de8ab930c2ecc133a1a5a98f3b27688a2a96a2f6302eacabdb64ceab96a4bb5c2ed3b42e6ebd9514054742e572718a5e9726e8c521c5ea1a96a2ac90ce93aaed55d8912e45dc9cc3186f70ab3554a2ad36204ab4898614c6130d1712572671aa8a972619a2872ae1b8b97ba9db223293a128bcdd152aeab2e58245c3748d5749d6a614709872d0ecd545c3d9866713a6b176872ad8f4f) (br 167 (k 7 15 0xbb42c6089e859152d5235dd5c95a2ef7172a29ab2717a5c9ba4ed3149c5ec249121cc3092b96c84e8c24d90f2514c8b1b299425762ac9d2e582671ba5c8a549c9b13ab90ab5295a82b44c36c86a8a7251aa6ca2d095d861c6509455827726e918b922ad9274b548cbbab9231b93745deea72121ed2b938ada7a7b9767b7087b5c986338d636456aed0e31556c7) (k 7 12 0x13b6c89dc948b5d96aa545c92a2e42e56b92168b8b545e8642d014551145ece1eed12d5179b8c72d656e1276aba8e56e6e36656c318b5da76496164f4265b3514054742e572713a8aa029b9720d6c199d2755c97455b21ed6ad7))))))))
(br 159
(br 23
(k 7 12 0xa935e96a8c4324a8b8d5384c18494f68a0e6199c2d536549833395b1ad0e21b5c42d465d8867710b558a658cc32b9069711a324c128cbb4389d2acce21d6349d2e304b5384471b24bcd54349dae2d4d9315864f)
(br 15
(br 39 (k 6 10 0x14660883a1d6ae11765e9826c96f090a31ad6a84ae42ecee2ecd94396ea530c2b8a322c9735ab6d7) (br 91 (k 2 2 0x22c77) (k 7 15 0x518865ad6f5cd7725d3c170876741c26c9d294d95d8bb519dc468bb3dca34391c4589b2ac9543986572c69d9bb42c85e8c15a8685b8787a794f23a6e839866703a9165712c671dd3643986971463390a438ee2192ed7)))
(br 7
(br 39 (k 6 12 0x17623a2d07116a31b222d825185cb64a385a8e5d9dc42cee832166c982518e142d768708b19c8310c87b7ab62b69595e8ed710b10cf7458eeb708730ece839ae97) (br 75 (k 4 9 0x1361b8da22d8643a0e4195cd7) (br 91 (k 3 5 0x2168b1ae8326c77) (br 59 (k 3 4 0x1165d95cab) (br 107 (k 2 3 0x4195c87) (k 6 15 0x35a2c431aa83aeca31232ae9e8388b20e6e6714f4590616bcfa469dade48f0e42f462c7674f05ca791c458876741d0e57))))))
(br 39 (br 91 (k 4 6 0x867ba2cab1dc83a1697) (k 7 15 0x17270a0eb192ca7a5683ced2730c85ab6958bb1775b49d0b4ae6e286bb1ecab4ed2b56c93c2e9e4ad2548ece83a1c314b930db22ad8242d47519095d9dc5da1695885a1ca1d8cc3b3a0e9709d95c43b78a5a769a9c29395d2b25e8e19d4325eb6d7)) (br 75 (k 5 10 0x85aac424d122c91a4b674d96343967618c38395cd7) (br 91 (k 4 8 0x19c773853b58c3bb5cc308b3853a9b) (br 107 (k 5 11 0x26c6709b2a45d1dcae438a933e0c13668a8ca92d4ae43d6c4303dad4d12b88747) (k 7 15 0x1562ad1623bdc6a9926c90ca31091ad6fa796fb3a0ebb052973750ac42e1aa29b4b7d24c5257c32ae9e56c4342e6e2ed3b8399c256e106e40ae69eb194f9d986418c39b9435ad5b4ed0b4ac6ea0a6ad9c2185cb182b2ee9e472b685a5737177074395ca3a160915d9b29b13aa330cae52ca366c95a9f0b9b89d3055677))))))))
(k 8 15 0xd56c891a2c7b5d88b51a944589d51982e11824ea1a55a4493ae4c317222abb6a8b5365a23dd92618ab454b960a1c709ba5c8c53544eae5b2648c93646c93ab9518e14c4b942576274ab2e582619dc36676a1a4e2f443ad4c18589d2c4d928eb6364a31de8ed7276858bd3dcbb30e1a2f4c130d5635c234d6a51dd3a127255ca9c5692a11a9aced4384846c250e12b0d314b5257154c5c24ae4e18a5ac4509435725bd3d49cd93dd86c7)))))))))
  · exact (br 97
(br 90
(br 99 (k 6 11 0x13cab5fc7f2bc4596e578893f97c2d8963189522438a85164dd765bb8c13cf65790e45a0290817eb67b26a53e968b2ae2e435119b88b2be26b3) (br 112 (k 7 13 0x135485252e42b63e49d662ad1654c448b9831b3e48f9358bc047ca2e28cab38c9726ca19a9665e8f94051145cb3628b396c4c4951713b5152a92c7d3d0a12a66a92a4296c4dc647d135591f54cbf495174f63624259c4e5315) (br 100 (k 7 14 0x328ae892b4c52e423e892b61a949726b0f99fa2e89d0c89cdc89a6e908914ddf23594c13c8b224b71fd2a4c94a4f4892e52ecb0c54a94a2870d4853f45cf922d2e3391722cfe435764550d44d6ee304f4bd0e49d2f44d2e4355eb3) (br 98 (k 4 5 0x3faad372e48ba7a96a2ae3) (br 113 (br 139 (k 6 9 0x58caca265f2c71f04ad8d139a8992b6b20e29b529fc1fb2e26a9b2cc972f8fe670fe8da9e658d6bf) (br 134 (k 6 15 0x494a7ca5212829ea8ab988b2aea62fe9eb1c7c96a534b51d432d628b35d5cfc1fd368fa7aa995f3b08d9aa8e528de57cbc5ecc62bcbfb39171b) (k 7 13 0x4dc9caea6b2509719cb717c7f276a3a4eaf9ac844848b9aca52d09aa5642948ea4c94a25b1f4ed5b5552526a8fa4292a529dc4df216e52c7d134bd5259c542b5f25e95290a529688b2a62b1b25a9493590921a2a7a928a9c9c59d653b4be2b01))) (k 6 11 0x1154048ba4245df259ca48fa2e97a26438ce3faac2a4bf2acb388cdc25d664aae44b6b2a285b10c8b64c9aa2252d8e3e13d45c7e7617c6f1fc530fe9b5ce2610f5919cbf8ba6f0d))))))
(br 98
(k 7 11 0x42a2ae329c38c854a97e53be480af489a5e71acc8d957172228da0289a2a25b11465171669b9565cc7455c559626b11232f91717c9324b623157181c65188a6a4ccb5a2a920238ca722b1f7c9195497abb)
(br 94
(k 8 15 0x1a238ae266562a0a1428ac2a155596d452112e509464ab0496aa49c8af286cf64cb3536424dd495053526a8cce460d14abc863a10a54d4d3519e63965aec7459c865a31c3aaa34528e9da865798f214b4639e64b1325a9ea42a983b89e4b8cea909ec1558a35ca366888ea7aa72cc4d642529f2a9495c663c5c63a3e928bb2acaf38cc79096b204a522e8fa3a1551d1f4a590cd433c9789a4e90a3f2d548ab14a5091ae333cc718f3d60c04a1aa2a2825ed1a2a4267a5cbb27e4b94a9099ea31c6c74287d474a50aa4754f38cb93a94b690cf4294a215c72128c50cee71b1d530d)
(br 86 (k 8 15 0x13f22e9b99e8093589dd42a6ea31c8daa4aa2a4da152c7294e33c9352952369252808b9204c754d742dd8f4519e599f28b8f92549f9f2d133d464dd532928bc6cd10bf88a02e35484d4f23d1664190ec0ade4693c2de96910fe3e6862ce32852369daa58e445194fccf31d772d23219e64a8c42b1c63aee5a26a2350a4aad2c7514a318ed1488a89b47f28c9ba2659b1c9aa5ee3132d154c34599065f94e3f9174a51b49d13518b3608f92cc3d966438bd9fd361fd16a925e939525baec548fe53d274bd1659abdc62f6a98ef1320cb32fd9e57c54cbcafb4697ced3f25e9fc5ca3afe67adf131dc11b3526b51464b72a6269fa2f4f26a8ea5a98a5e8c9529f9352a62e5bacd8f15) (br 82 (k 8 15 0x28c8cd1468993211464483aaf345648cb58a449a91f56e721978fcd6269da6e4d5394de364e53597a325353b44642a92265997e12e86956a928ac1658f91314457b368af48aae1947b0ba771e4511d4732226d3faa5c645c9e8fe8c8e68dbe5212cc4687f4066a8cc3593151725199612e8512e9168c9429d82404c1454895485ca1a8daa4c16783bb46bdaceaea7ec103692a7f2351949d831722d0d2cdc71d) (br 134 (br 66 (k 5 10 0x90aa42a52acf1622228eaa5354ab1c4848d56552cb11a54a845491ab91114d6da34922d1) (br 62 (k 5 9 0xa94949105198f2d54922a28c92e6429509ca3290a355315) (br 58 (k 6 12 0x2daa29b49123446a6a409327c891484a6b629a9328db6839144992a8cf32d398eaa45192e455450e23fa452ac911d5491ab914d48581244992c552d1) (br 54 (k 6 14 0x968d248a54cb1228a96d20290c74914aaa411564501624615466a88a3552a105096248db4b78a971185012452d9a8ca4b4191a545177210e2914ab24244a331ca94aae4d1) (k 7 15 0x24a910b35144da32b1284b948a542dd191464b98e488912c4324849731c91129212447a0bf53a8cb124a345d18e9aa326164c542d2a4a7280aa3352a8e319e59b1cae9fca32444ed3f8ea8288933210a3a7b020c9232d4a89132a489634d081644915451b353e5598aaa432d22ac84aa451d5655224495649a265))))) (k 7 14 0x28d1f091658cb44d2f21caf55a3611a7d2649ac4490b8488a45c646cb3679132cd8ea92268f8ca39a365149aa534d574599431d1525794259a35c608189abca12dca32cd8e2bca928d9e2a4b365b045999e8b9960fe67c4d8eb10e123f6d3690145e9a1cc7f22cc728d1a464b1405114c65ac9)))))))
(br 87
(br 95
(br 133
(k 5 9 0x1152961a505662757ac917ac514b53e2a4e931908a79563fc561a5eb54a9)
(br 153 (k 5 12 0x3149d2f495c84a905cc7531958a64af46cb88db8531c59314b51dada87171316399311) (br 139 (br 112 (k 6 11 0xbd8562d9263988f59cac23d674b0bd63890a04bd6a881949ec2f4a9b399328ee627aa09ec48932ab96d5f22a42a8eb71b2369496617b1b6288aa05aa9b) (br 142 (k 5 8 0x469565ed6c8ccac60a2a96a42dd0bd63b14af895da53d9a8bd4b58ad5) (k 7 15 0x1462b499204a92f4933d95626b2d29739455ba6082358e7b2ac9b628456b67b28c40a6cab6a88c8e64b0ec5318c3198a5b25295acd5b28d934f14a6285894a9aaa4b36e84451a55b158e56d2b2ac92a5a90a05ab31))) (br 157 (k 6 12 0x1352a5ba7199263c351d0a7b3eadaee7bc99c64198759cb6494e7151926a854d9dba2a4b3ae6c754e2b1b) (br 161 (k 2 3 0x5cd3d45) (br 141 (k 5 9 0x5dd153109926294c94b563953154442567f26ce331e8a6aa3b0d) (k 7 15 0x2347b7094ab33e56a3e83e5c3475952956551928c98b6a5b84639f2599535acd4639f254d469e26663151351f69eb5a824ca4b1d06ea64629bb258ac642026ea4b3526ca94669e26d194d4e326ac9a2a3b0d)))))))
(br 96
(br 113 (k 5 9 0x15d46cb329d6b1543c23481384ad8a96ac714153e26878399574f8a96ac5) (k 7 15 0x31cdd21d218aa162b2dd2e463c75278baf32b0c5959bb33504499465694a5e98a6e99223a90a52dd316823256a1262fb74c53262e31cad12a54b14a53746e94a64c5c2a4c96ed05071311532421d8ec5374bd8b86eca4498f662b1cb95aacc14a8aa047370972204b96291b2e5baa7))
(br 103
(br 89 (k 7 14 0x3150d32464b745193ebd1723e53531d8a52885275215e8ada6c7b62d4352c52e9ebbcad0b43c6f2517a2f64a530b65c8ae408c9205113d85b13c5309e7b4984313c531ed3e518bb1ed0e990a7c54a7a3b0d4065645511a592b4a6162052993a1e23a8ccaece8b) (br 65 (k 7 13 0x4bc2d927475194050b45886ab74542c62a5e9aced1d49e4a2329ac34c54750142e832b256a099731d67c38a0d9d0f57d27df86393e5b10c73298c72cea3a4f41378b398f3b42c10d93b3a76adae6bfcad2792c4c56527bd886398a628b7b4e4733e87392d0d33) (br 153 (k 0 0 0x0) (br 149 (k 7 15 0x7b10c5b0f6a794c2998c4711d86a8a454a96a8a91e57208b8aa2680b551b05b96a428ec3490952b94a74210dbd8561f21b8b1574861a8a8ec435165751529326b90d8bc8e285a14368ff15232a0c844593291348a0a4bab0fe098fb932d6b9ace8b1163b46e725ec50c4586a3285d0416f5609b86c9a37252362d9f53a9b) (br 77 (br 69 (k 2 2 0x49d2f) (k 7 15 0x86a74a94844e9527d1433e8a637893deca1e6d5b07dbda4e8ca2a29cbd0ba791b9298c1f46f494c7b72b6afa8e939272a54712d5ed9b8998d0ba793549d4f4864a4ce3c44c5e49c56d43afa1f132f913bfa7c0e6c99351ddae26495294c686ab97b66e9e1cca35ec5a4e651af62727e7767)) (k 5 9 0x1612254f9d89f2a64f97e367342c27d3b17acea797b13d212f42458a9f0a6632f9eca3))))))
(br 106
(br 77 (k 7 14 0xa945d01434b516a13a58a02bd2ec5d952c52d4db4d093476568d8c5899214351d8085a9bc8ea0290dad358bb7485a36274b12d62e86a5c4f9522a58a58977310991fcb145a2e38c934f814585af22da04b1376568b27c205351bd222d8ff176296727d7715) (br 113 (k 5 11 0x10d11650c8450a7c5493e4aaec12545c551d9592a54a1ec52264a952b923abd) (br 83 (k 6 15 0x45cbd2cea987b8b8a5a2d6b17b3b18d5b1ec932eca74f0bd254a7612425e952410b54587b22cbb2e5524a97aad24256d4d3757a0eda35cc532b5173d) (br 65 (k 6 13 0x172655848bab445e2a988f64750b22e92a3b0112f45aa22049f929524762f156292e22cc7435414cd176486d17cb124cdd152975ccac4998a6498f43) (br 161 (k 2 2 0x1427b) (br 149 (br 47 (k 5 9 0x8f374ad11ebd2d4c711e388fa6e9427b11e4aa4cb9) (k 6 15 0x15a389424acd4a09c352e9e8ba8ec549c8a92e5282762a90a1a8bb1ca92f4f616a649ecc618a264db1529a7b18f3116a97295164c5152955616a6d4c47b295268f12a508639925ac54a51b51e47)) (k 7 13 0x54c5eb67b26a54cc46287b639531508ba2d3b8aa1add2941ecaba7ae64582ba2c16a90c9d167b2acca17a7b28c935694f08f8a9ba98a2ca791e6324cab17a649eca6156651048a92622c4f18dba3694c8f130534594514cf64994f0532969e8b16aad24e264cd13ad9765f)))))))
(br 100
(br 89
(br 150 (k 5 12 0x11310f4bd164652195a965dd4d6122345296a19772911724c895ab1c2466a8caeeb6ab24668b0d) (br 90 (k 5 11 0x48545194a2ca48ba4297a562568fa9913948e163c54bd1014451e5cb144d54395a5297a430d) (br 144 (k 3 4 0x375152950d) (k 6 15 0xa2a6a08ba2a3d8a8502e68ca2e8b2b42d0f49eba11345ab4850bb45b74a53169e22d3928b2b31ed621e8f4a50d31e2e2054f150479734d2358a29d173e4b96e85c581a7c54a55161a91))))
(br 83 (k 6 12 0x11744d4f1cca7b1e27ace89a2e2174f44d165154f5851931c344551986a8a9a8fa454452755a62a049da8a8ca62bf92fb992f4ed174ce9e465214c626f913a44e422248b28d6abd) (br 65 (k 6 11 0x434c725a8b98e94a4280a162e54145e1a3147f4bc31e6293c5e2b2b0f922dba6298e21b2b56d0b8ba2b13) (br 161 (k 2 2 0x10b2427b) (br 149 (br 47 (k 6 13 0x4d44ea3c8522ca503fa2c86a4d1eb511ebd16a7116a7d147a7ad68bb742d45ac4d163dab45295a6ea84b9) (k 7 15 0x8698b67116ad8f639d3c7c90225d7a4558e2d4c522a6297b492430116e62c4d16434812f41b56a3e90a89a028697a8b318a54548ab14e621a8abe486a626331c8149a3c31c8697a409ed1e2f0a4a26528b780a2d1e16a4095a52a3d2647)) (br 173 (k 4 10 0x16a998bd9025e98f4f3da3c4717cbb) (k 8 15 0x1af7c8a4dcc3b14e2e4c61e9791999a2c5b21e8aa1a7b4ec8697b0b0971bece318ad375263d94b1ed3ba785e31c63d0fa596b504b545ea65be762043fa7a2c5aa8c9310b86a427b478a7a4ea9a2c9313145a364994c8f1302b8ec5318d1631cf652d0b4994f45cc715a389155091e5c46917b194490d5889162a2c62942630ad45a3685a4c43481bd94f4ed167b8987b4ec464c5458c68d88b46d262f5213dc4ece5f)))))))
(br 110
(br 93 (k 4 6 0x5ea4f4f14f5b17a93d0cb3) (br 92 (k 5 6 0x21a8ea14308fa53c8432aa444e4a8d9252d62e2463ac5) (br 91 (k 5 10 0x4ac9f16af921a89ab6519562fa56a18ab43536bd) (k 8 15 0xa927c878ab8bd3c5f20c7c93e549314b515a992d8bc4c7c952a750ca786f13a8d956d7d9c46f5e2f22b7f4189d2ad8f0bc7620c8e46c9d4dcac23a9e3d8c6459564e50d2ac86d141746f12cc244c8487a2e2161a1f556a911343d178d9b5360b1938c31343c8ca435310a3cc34be45c2c4ba45c991c94b13089428f258d3d1e54c90a7697d1490c351b53af4868c253852a3c5293e9d62a52b311343d1e2154b25e1a243134aca78d88f385562ac9f2c58ab5))))
(br 112
(br 98 (br 83 (k 4 6 0x13a5cc5c8ca1e8bbe452af48ba16b3) (br 89 (k 5 8 0x24f154051142c2453a4797223c8b091409ec8763c5d4116b405474693e88a16b5) (br 113 (k 4 8 0xb5a9e2372b5a92b92c554318ea9a930f29311) (br 161 (k 2 2 0x26d2b) (br 167 (k 5 10 0x45c812f5274ed0b2e68b2ac4c4b98ba6c5a8c616d7b4d85a8cabba3d1626c8e26ca72b) (k 7 15 0x6f1014b64a458ad9ee2e5aa3c1228322e2e8cd9c4b64ab5a825adfc31f17504b547b8ebf88c8a842a5b2522d172d51e50496c94b5bf8ec185394b43792a660de2e5a8bc80a5a8a8de5a91c24a838aa0223e2e5317a4f842e364e9725f23e2e4555b4ec8ad1d2f55d179592b27cb522efe2d48b27d492f517b9895c54adc5d1143ece9b)))))) (k 6 14 0xb310659963154d52d162599c725101718478be388f655c551795942a19724ad4722a96a6b174851159ad4bd))
(br 99 (br 89 (k 6 11 0xb515a50a2c5a98c45a0ca30962b5168708bab49d222b52a531469ec2d8c641946274a93d90e15a8d28516810a93d90e519169908d5a95293) (br 113 (k 6 12 0x8ecac5b22d3b1212d57745a369d9212d4b6891135b29eae93a50a4a4c88d16e995a9531511618a41d14b94763646e7656d3b46d1997a66f925a244a9628994962b31) (br 161 (k 2 3 0x9d8f683) (k 8 15 0x12c8926662c53a59ec43c17a5aa699a2ec5a2d6b316b9cec53d5310f2d34f13d2d8b45a362d443b14bd285560bd5ed16430a345e4d1f1302f66a40a8e87a76999ed1f5b17a1f24e69a53cad8a8c52b6631345889a668b0a12f6273b1ece65f14753e9a2d5352a458a6ac52b62aada6217ab70b3ebd9353d6e8b21c8a92c5496a5e869439327b16a5ca4d1e2f4a12e4a68b18aa628b17a7b2fcac51e36a987d558b79f676378a0a76c5434a12b51618ab9c6c5b2e48b4ee4a8b8ad2247b23b3118a508855893a54a2e2c48d92c565683)))) (k 6 14 0xa2a75512a43e4a55c66a9885abe53192a5a2463b1312b44c2cd0254aa35d14f95a968ddad164c4913e8f9928a8be56b1550c4566a2369d544a9455f259c445997b0f)))))))))
(br 77
(br 103
(br 75 (k 6 12 0x14b0d24e98a2c6ab4421495a762622d258e94393af444cd51f4a549c8b5eaa45ecbbcae2693b2c378a63e916bb2b486a7a6e9aa2149192885374d5494a6b9) (br 93 (k 7 14 0xdd2148ea748da8a93af4d509d5491d868855e927b59f421a908dea5a284d6176727d3f56e76296622463a93c9459d7f2fe7e434b9598bd4fa641de761dee6bface8b1355ad434a67e2cca92f4f940452c44455257cc664e2453f1de7622ab31163bdee5f4f) (br 81 (k 6 10 0x474b14ed3117b4f17a17a271bc13b38d10fa378aebd17a6a9a2a931c4c5eab46e94a56834499a7c4cb5a52c5c9cae3448b47acc4fe7691a36bf) (br 72 (k 5 9 0x5c95af9484b31f45999662a3a50a2cd106e6aa3a11f612e4d5a78b5b14b3459a2a9) (br 69 (k 6 15 0x4ad0b2f52346d0f22a88c9ca7a845ea476747449d62a523a93a22cb10f5ea22c523a17c9593acc4765698a4e589663550d23a98d5e9ea9) (br 84 (k 6 12 0x992823eac668a74a797f0d2f64caae68a42d52e4658fa3153255e9e6896229e6f5c97e732563989d0ea9a90a4ac34d546e8223b0d3551b4c9a22b21a13e52d74fa3797f2fc774ac9f4c9a27f) (br 62 (k 4 6 0xf947ac4a53141f2b189906ad) (k 7 15 0x2e44aac4bd1cc296425f94520440ced1d49c5e97e5ca1e90984871f29fa42292d89fa4eb1314bf3f8bd0eecb294c52c48eafc158b6b31bc942b6b5d1486a7e7364d8d92d3c1847f1cd2753d7a6e8bd17a5b11e735c8bd2fca54458a569bc868a12b4b129aa096c7f14a629ce2623685af4d5284a52fcc52b6762172b18d3f12d494be47acc612564ed1))))))))
(br 104
(k 8 14 0x16696925254c22f495294d593a726d11e5f87caf54e56966851e45e94a6a95a44888a17273843b8be2bc4d66234a51c237af4ad5388917a6aa94a765885a3e91a373b5fa748692a5698a6596e911171c30f0cb2cd3b1346d7a2f55a6a8b72c490946569625b96695c4e1a97111a6a7e4454a5984f61a87cec2252353996629671314ee1428b7b031746d5d43d0b0cb8695b55d2351dc629d3a29e37130519bd474d61a8da1687cecc21470d4448ba1e8db84b79434ad4737a1e3fc4d2e11f172cc9f28cf947c71adc4ea531142d1b93ad4629aa29d1124cb1274a527ccb2b4bf2ce1aa9)
(br 106 (br 93 (k 7 15 0xbd08b2d65e3793e27e465f9318fc844c890c7d234f92f53d1649d4f4bd3154c549aa6245a7a92c6c45a9e9f8de18c9963c3b4fd7f0b152139929325396ac3a831f42d2d4be7623f3b4bd2da79394863b0d) (k 8 15 0x152a722c4050b2431d53a8a93a5c2a43fa2d4e93ad42454e1bc8f5496ab904bd178aaa54ec51132e45490a15a2e4ed16a749d6a2a48b5e845e2aa738d8a9f0b12851d8b92a539569086d2257a11e8f8ff1d0ff0b117589571523a5cc355224eaca8abd2e52e44d1743490a5aa2a1686a26bd0a58aa2e85a1a5caa56acb1c629c97868c629d521534d22e8fa1b3f13b48c3bc7cfea785e53cdea75e96214e6f0bd3f23d72a31612452d5ee2e85a029a88ea64a52e61a4b57a2771545c27c639da9f0d2f56a28262c5d3b22ea2af53abf)) (br 98 (k 8 15 0x515f25997a9a85e9670f42d01aeaa28523288cb43844cb8df24f96616679b0a371510b9f91343d39404a08fa4547f5154e55b844fd6e55b8df253d1f23ccb1fcab2fe56374e122d66196a0a031d1663fc9cb93862e9d22e38cb34d5769122a9a9f216688a2e1fd2a7c9844794e4e89f55a371515653916852edc2172f945c4ea2d9621eb322a8ba36f971ad429481b090f55c8f2d47f44d564e97224f870d483166458e63f93e5fa3c8ca569da4e89c6c3fa265aaac9d23ab96e84ca23154b5c6a9) (br 112 (k 6 12 0x5a90b54aaca32cc8d840a17612ad1b5491b51afcb70852a57ab92742068a8da0242d193e50146d7ebb) (br 95 (k 7 14 0x2e4a51175e9522a5729d2442a51547d0b9da2e5cad42961a409f2bb2628a8a91528eaf4b18ec54a7e76a79219f8b5274a9a188e972a909d9d972b595a461f2548b55ed9d2b8d83991e8da3a5caa45b2d62edd) (br 113 (k 5 11 0xa52769393f1ec892953abd454a925c5e952b9096d3d5751e2644d1545e4e5ec7f0acbb9d972b5) (br 101 (k 8 15 0xa525453a568ba74ab26410b0f42e8a2161a1168bcfc7b28e892423890253a953abd0da22647a2c9d8be22e2a52c35172f53ab114a0db0d45cbd8e68697aa54eae421a8ba75625089d5ca444e9225094722d2b21ab0c74b0c9c9093a42d1349cc3455e822e6142af48d2eca5275729714a1623faf51e2c4bd4e829a2e23d32c5c7495ade8bc4d5651d2b1324d5414e5215e9771d1625e94b3b8688ba9572a92564597a5144d6bac4ae74f252b3a2e4bd0d5724a94d1c1be9f2b89915214a90de4797b1dace4be566117b58c2b868ae4593a47a3452a529aa565ecf442d1f699d8bd12d5e92ac5a756f12a5ed152993811a9d184db0d1f26345c46a54a94f572b5) (k 6 13 0x5191723ca30dd66558fe45c845994e51a148da4236aec23d1b9da2693ad4a79725394693887a170d46d2727d76a9)))))))))
(br 92
(br 134
(br 91 (k 5 7 0x2f4972a41f53a48952cb1224bb249f853599f2c7) (br 84 (k 6 10 0x975394ad51ba53cad5394abb16abf2cc44d3b958ee5fb2c475f259b1c1aa4e97a6124295a08facf) (br 133 (k 5 9 0xbb27ebfadeafb2cbf121274b55f97add2724ba425ab5428b2546d214e9414952ecf) (br 70 (k 5 9 0x6e99f134b9e463a146397e6e9926aa44679ba53d1d8ba423793253a746397e6a95665a76b5) (br 161 (k 7 15 0x4fc7d1719e6a8712f495639dc5994f4f176ada765318e67a9e9dcac4994e41afc498b325cbf6593d2fd4f5d874324cf4e92e45c712f495638c7374d532cbf5a8ac1935d4e8cb2fd6a392b45d85f98d6a4716a2cd2e2cd765f94e55) (k 3 6 0xd5374a32f4c718ecf))))))
(br 142
(br 144 (k 6 11 0x852a4234996597a5fa74166a92dd3ac70994eb3c4c5138b93253a9499a2edd12eaf8e25d92245e4e4ad52d5) (br 156 (k 6 14 0x549673f17ac7524938430adab1cd96c193199ac65cccba58c555a371718ea4a2f1322e6a99e5067f0b) (k 8 15 0x21f4129c53880ccd1729d521aa5298aa9d28a094ea9ba83a97a5692aa95d4c2254d5295251aa92e35014f4da1aa3d080aa6668b94f8d1b5253c8c54952218b3310b99a544fd2a62d0432cbd4ac5ca7264a54953b691527099e33e4a528a9152c72ed8a6a89d0cf4e976c5494ad354c2274bd494a5354da494c52fca533cd53c867aa52738433d3ac53550a13e53b144ea54ad295835d0c72f53a5f9826e9492f5133e44e92301123116283c92242976c546d11318c5444e204cb1e029d3051b445c22ccf9524bd46e4e0c19392f2b2f61745)))
(br 110 (br 124 (k 4 7 0x14f245212d5290c54e9225496b1324317) (br 148 (k 5 8 0x4853747d1b44d2b0b5859329299e2ee1eb313e4b96a5995717) (k 6 15 0x5a9028dcad3f2f517145a1ac2aaa564ed27929252d6268f9138d8651dd6187a2f2104cd414096693c2e425ea3e8d9218bcf489a364962f39099a4b0b44c5593e5997e60c5e4331))) (br 106 (br 148 (k 3 6 0x21e8da268ba7c95) (k 6 15 0x16b174ac952f4a1996b1a7a54a76204bd2a6163853b8fa36939272ae2e33e272104d1d4da4890a5d953312268b92a2d48d54451977279097b01)) (br 86 (k 0 0 0x0) (br 146 (k 7 15 0x932ec9d089a232742c8d599f2b5055b2ca75aa7248976c508f2028591a9765af4bf28c13eb329cbb5aa72e11223c93a9c84ad6665a1c8d1769f1f24e91a935a8854857ac7085a1ebd4e97663888aba9d62922cf) (k 5 10 0x5198e8bc8501098a3f0142e8a166a498e48d162254b142cd3d88ad529)))))))
(br 82
(br 90
(br 96 (k 2 2 0x40515) (br 104 (k 7 15 0x1c2938e18ba3e8da1e546272522691a7eb8a428fa2f4d11392a37452369da42a2a1f3d12189a3699a173524a9ec44a8a8aaaa2287be457d1b2a28d9066a256a5d44a960454c867626b4b6055d1465ba5c50eb2889f29aa168b0d) (br 106 (k 6 9 0x1964bc9d1328a9b94e89c84235972b0cb4ac8f28ca8aba909b6770d0b689925485c2468a73fa4e9f11e44a42a9) (k 7 15 0x2cca7036a3d0d9aa6e9592b1165eadc5e9c443d665ec2e8a16e46a2c4796e45af446a86f92a6765c46d4bd451ba9d4dc8595380af46ea6ea993b2c3e49d4dc9da7b0d65aec92a6e3e4bd22e8a2a6762f4a993b8c23e1a8b97a54854c35232430b46d176e9c6bf2168797680b842262a4049ea271522ae359921959272cd138b859a4e8d1547f7c832cd5213e57a2eca30bd38a163fd144bc4e1ac9))))
(br 96
(br 104 (k 4 6 0x13b514f90a738cbf28a71ade32c5) (k 7 15 0x7d4cc465137092a4fa9d174c501262549f2908a920495a793e1dcc532c951c2811024e9926592b2127d4e1264b9524f92a51b84c52accb49e2f1514e8da5687a6a37a2e29ca132d0f7ca02bd12a998ab2562e10f3b90650aac97081254a9469427d0c571919a2a6e6f22a3e5175749d8c8958598aa76599f1d))
(br 84
(br 104 (k 3 6 0x3f9354852f9dc34d5) (br 106 (k 4 8 0x994cc45956c527ca333cb111671932bb) (br 103 (k 5 10 0x14f2ec4dd27a7a26a324cb314f658b1479275ad668b18a5ea3a475016ea6488a1f33) (br 112 (k 2 3 0xbf2ccbb) (br 113 (k 4 12 0x47956c527ca32ccb12dcbb132bf2f50d) (k 7 15 0x15d2646f8ca0224e42274ab8aa6a13ab70fa4fd32ab4de3a26a2ae3a891d57a5dd1358d3b86b2c0ee4aa2c574f6459f5964c966bb11da7a664843ab2e2e375321625db753545662bf0674588b3b8fa4c84451f1d08b47c54832ecde45d3502893f5d98a6a93c650113f5e53326535b4c75bac5))))))
(br 78
(br 138
(k 6 13 0x45b2cb72ec7d2fd1713b44d02c8ac245d228884c8fa38cad175759613f71204714459ec50629568b95a4249c8d8bb542ec9f132b31197ca9d1762962e119e4992e4061a908bf2c4a37ca2ec9)
(br 144 (k 6 12 0xa2a2ebd266cf10d4468ad119299a2edd196689bb2517e55b54515116899e6e9926ac4c659a2649ba6ac9c6a96ee107126565b48f26a91b1d) (br 174 (br 142 (k 3 5 0x23596c535511) (k 7 15 0x3456110b2351368c344f50d68be48b97a6a9f242c46acc59932c5232bf68c9443d3f3e517929258c85f92e499164f9467f234b74661a6aac4273190f945e333d5358a648515023c9929cb15ba6ab841665397ed192a7a649c311)) (br 180 (k 6 11 0x89a7725404f94351d0b39f88b27e562c270a0288b14c97c97a2023899edd3261a0b189c949ea9a92c6462c445f9923fc35a345) (br 186 (k 5 10 0x1f339256564bd596727ca032507cb156da2a9a9e9bb191a27cc451d) (br 192 (k 6 14 0x13b404f9435193846299e6ac749caa603cb1502649c248a3af98ca3e11949da259b14f9476228090b464b70fe8596e8cd7c834761b45) (br 198 (k 5 8 0xbd7cce445d0b9ca03251927c8f31107fa2a9e8596f0d0ca3c91a679ab1d) (k 8 15 0x64c45195e5612567ca1a435a29123270a22791279e9ba4ad174fe4a2f602203452f5257c846d2f9dd7c836854f17a5bc4e1a22e9133cd58ece44458a54e325b9c28591d48d2f158b74b8e14290d54e96434f92f5764950b40519342419f30d1226ac7673b123a1770d474d548880a64a74cd111f4f2404dd354f9342af9067cc346ac7673a51c2222c52dd0b386962dd2e4051142e4e43576514dd22e5e88d465a3253e50127689c344899e6ac767399))))))))
(br 93 (k 7 11 0xbd3e46e9330d23a9fa6a59a0223b0f495f24761b39045a7e7e4454f1bd259a9f21926e96f45868f923b0d9ca44649963e95a678c533d3e1c65f94e65b1453a36c97c89929c8097ee3598c92b4d586c54709aa2cc6a9c28ea9c4754e6f14e7db585ecf4e1354649ab0d4753221aa1c2c93c64e12deba14d3e68a98a4edd13b85a629aa4ed51aa9bb864b21) (k 8 15 0x324d51aaa331433d7a6a99240596558e117ad12c45eb24d51ba8e9ab75518bd324649661c89aa32c6ba32cab1c6589c26e992a3356a2850c932c688bd134ad435c670962649aaa3429b458d3b4e473276855f8d1599562ccd15b8d124ecb116cf27ca32ac36add2f21262909c245d3151853d1d40c5d0d27cc95f88b26566166a36796e6598b151ba27daa435a26495a559625b8b72b515384d533cb13252e91))))))
(br 112
(br 84
(k 7 14 0x47c4d0b29c8aa3685895c6e2ebf2d4b321e5397eb714e59aec9d2aaa6895405135a83da3c7d2fe5a265174e82edc624c7b479665fad66a1f489883479669d8e8a12aa89535355eb1c4aa6a9884ec755a195356e87d45ca78ab048ea3613313638c78ba168a95a588e34ad1537465284ad5a8538cb155db5422258ad65a4e9aad1)
(br 75
(br 106 (k 5 10 0x4950142d4e4f946bd0bd4d54e4495a459c64faec2c54ed1) (br 104 (k 5 10 0x5aa9cb127c89acc5aadc952747ca7abd2265ea3725) (br 100 (k 6 10 0x45adcb51214053f2b5ba8aa54568a35ac5c4bd0222d1e1c68b4a88f22ae35a8e3374c156acc4654e5197659a02bd) (br 93 (k 2 3 0x538fac1) (k 6 15 0x732265aaaca327c8791e2fa86b70ab9096ab304eab6bba26718e67b1ad0b53889af5564f89538c835b917226b529d66c1)))))
(br 96
(br 138 (k 6 11 0x4e9ba28d2a7d0e34a93a6289ecd53e275f24bd1348d66a703254e9d3767a162bf95a3f1726a9da5227e7a13e5b92a719665fb144195a3eb5) (br 90 (k 5 10 0x89a3e8d9218ba1e9eb74c522690a3e8dcd41f66af9) (br 98 (k 5 9 0x11343c2449f5997e53c5c2549f21e89a9d3345e3a0bb4e93e46c65399e821e32a72566af9) (k 7 15 0xf908d4e88ba1e9d0de5ea36aa1129d234bf42a8a0e6a731cb72cc9f1135196e5396641a752a17f171f4a74cd656055d254b8a62855155b1d2baa28a7185175ecd44f92a5e8a7599214fe1e898b1252909224eacc85a9e2edd))))
(br 93
(k 7 14 0x13554c778f9c653899a4b1416a9a9271f8aa3687b54132a742cbf6a86e8faa728c99504b564c841b4b58f9494952187a368c8a785af42d48c89d2662a5aa9d8a1564cc55c65fbe42d48ca6e5aa225b93f4ed374fb15c64ed23202b53557ec703d8b543a641e502a716a8aa169f62842d324fb157e264b5374bd64888a2ab54744cb158eb3)
(br 99
(br 94 (k 5 10 0x2744e962508e34ad3e5f88f51c5c509464e84ecb63b010a327dc6a1c3c4851291921495f313) (br 106 (k 6 10 0x1174042251649a9f150838aa428da1e22626ab2263791ea307b47942b524a2c4a12d6562d64628ca12c62e4f54d47602bf) (br 142 (k 5 11 0x4991e559669d1e473214914e44e92b2de87a9f135595d4b489a2f154e56622a9f2cd7ec5) (br 98 (k 7 12 0x26539244951169d09f4d51b48e5626b134ad160de9aa7c9ea64b771ad42362a3c96a2228d2dd3a1ed6b0f74b4ac8b4cacc3d89b97d3b58c734f87b4ad66bf16a29a3e91b152d52a2028a92d1b488b74fac453c9f2cc832fe2a8da2212d29a7c7f89a1eab) (br 78 (k 5 12 0x23c2acd622c7b2c4a3478ee4183692aafad4772848928c8371897e2d4f44d6715) (k 7 15 0x2cc3b8be4ad174188353d1e23566b108b45c9159b24484fa525215b4598c351468286268ba1ef94fc8ba2289aceba28489a1e8daa80daa8d2e4a90a4659c4d0fa6901a284f943174451b9e8ab0934052ae30a13686d235328f0913d8374ed3e5096249afc2f86e4392ba7acc0c2b4a0295284b3368824cc4e2a24cbf1268991699126b32ae5ab5))))))
(br 81
(k 7 13 0x969134291343e424056abd21c598b54a93a5685facdba485015eb244ed1b215275a8599f2b52566a9c8b553495515355e8855152108f46d1a444f25090a93ad45a96e952464ad10a71b44fa9a9fb8d7a454a72ad6a344bd0e7174048b96a4fc557ed5)
(br 72
(k 6 13 0x2648127d66c52b4d5324930b395a7e64adcb12ac4b48d599a26e98a6a8b3374d54f849accf93457e5b956b5)
(br 69 (br 106 (k 4 11 0x8aad489254ab2b4b1344c524c9f) (k 7 15 0x27f2b2565ea3d3a4187ca34832d54ec50bd4e9062424a9123d97a9d53942c909d53b4422ac95a962e324c345c64bcdd948994789790144cbe264b520d1ec522289b453ab3047a748329d8a689c69f07729cbd4fcb31357c88f59ad58aab)) (br 66 (k 5 13 0xd50a2a2af92554e29ce35e88ba9d3e4784d5114f92aab5ab145a91298962d107b24d3e5eafcc9) (br 90 (br 85 (k 5 10 0x4d53f2168fa272b21ee34a892c4d1142d664d5114fb14d5) (br 91 (k 5 8 0x3fa5a53b44c90996294e4f97f154041f291c4da293) (br 89 (k 6 15 0x24c95a163da3c35a1ca704a8868d1d499478d64d53e53885a3c6543b14dd13e4798abf2f49384e9843d49e2e7c9298588d27626d1) (k 5 14 0x345354851722f6f52cf9255153d87f10cd6a712a930bf719269f)))) (k 6 14 0x7c8f92655647899505110b6b74f95a5ea2e1331fcf65589e39be5175384051125b132d8f91baae9906ea70a7abc5d66c50ab5e95a49962d512d27d7a5884465aa2accf9629aad10bd53926c9)))))))))))
(br 137
(br 72
(br 90
(br 98 (k 4 7 0x454aca648d4d4c940511) (br 76 (k 4 7 0x1f2cb0f965b1cc937463accad) (br 175 (k 5 11 0x2ad372e70d27446b4458b8d1512e5b966c9304dd14ed5) (k 7 15 0x46cd4e3374c121ad15646ea1a46be4b135463c44c90d1304c99aa22a29aa929ba624515649aa8a90a4af9444c9374d520dd446a4e8596e548b1234548e246b1c65adce3374c1312ac9f2d118e59b24d520e2c235164988f5994f25a654ad962c5c629cc72cd92515821952d485256884793e8fa4f1517c8fc8dab49))))
(br 96 (k 3 4 0xc53746ec5cd1) (br 75 (k 4 8 0x16e50c34b121a5890ac933c67b74ad) (br 99 (br 85 (k 2 2 0x1fc9f) (br 53 (k 3 7 0x185163e9a28bab49f) (br 101 (k 4 10 0x43c7f6293a86ac4a12a4d11525093ad5) (k 6 15 0x24c2cd8a6a96f26a91a8a94a6315568b7a1f4b4df562a287d2d6f45473c59454d491a972dbda2d5b0468fead2dd173b1328b8fe5482f8de8ba793e67cac4698a5495b1b)))) (k 6 12 0x19e5092968acc6793e23ccf59ac4ad1928e98a56adcab0a72c596569564f966126991f59e6896ea906eacd923449d5b956a3)))))
(br 57
(br 96 (k 5 7 0x67c8444c6447d9667c74539a2c523eb7a9e4f89f8bb745393f15) (k 8 15 0x8f17aa928454ac4549fc870c542d7a2f4c534552a706a93acb58a4c9f18a5e85e9f34f1f30f6484ea1acb38d5268adc37552538a929d8a5b90f099bfa3e7f65aac47a1e2a5622a596648b10ba54a4635a7d7a49b3c09d21ea9a69f2cb1968fa1eb727d7a0fe87a3eb727cb16e818e1e37adcb129d921524faf468ac59e55a5c11ebd20ca96787c9c6bd538a76496e55a8c4591e4992b1aa4aa3c8321d52454a91ad3e5094613e3fc548907f62be5562a44c9563cb156e24254be48905b4fc8c51b3d7ac7))
(br 52
(br 62 (k 7 15 0x18a8bb2ca12c4a72b4d5196c933c3549d588b12857a2149d5694f0a69f55b1c2851631d261ba6487f63a4c6f13a8b5b845b1cbd344dd1ed3e2f4c727d56324c553ad42552b5a83c90acb1ed7a5683aadcb5284ad29d9208b5a8da3cadda267a5c234b76392e2d4ad2c4b731da22f59ea30c72f51d2b66a6285ab1d211dc818a8bd2ddbac1) (br 96 (k 4 7 0x3151518e6498a6ead4a726ad1) (k 6 15 0x1aaab22aad1423d82f8fecb4995a354c55395618e62d74c9154ad1ac3f18b0f598dd4fad45a9ba6a94e29c936485f1ec89277156599e9d19e6896aa30b36599e97)))
(br 47
(k 7 13 0xa718a509a2214614e4d5274a7c5562274459331556b1c8b94e68b04304dd3148f5993e10a8b638aeb134f28a8f1171f65ad4599c69716a6285094eb56598211ab52f44998271a9d2e4f8435a29312e4eb2c835b85697a8f02b41adc2351618c8d2dd069f12351d8a8ca870f08d465165bd3d8e0d6c72849f1eccb24cbd3059e7d)
(br 42
(br 62 (br 103 (k 4 6 0x54a5cc711ea315a8318293) (br 99 (k 5 12 0x24ca320d6e549258c98aa1c3c4196e499bc7c8a92de2a2891236a3c3688513292c56fe7f) (k 6 15 0x2d4a12f4992a4458de47952b720cc116a4c9626095a6aa4c4191e718b5344854549d264a1142bd3042992a60aa596971925e982629aaa707f6587f53d0f608b53058a6aaac5e96e435a2539aaa3))) (k 7 14 0x6498262a9c9316a31e775fe1e14c7e278fec725c6a98eab16a558c116a55a5e3e2ad1f25cfe25ca737b2c5aa4e4298254aba569162468b2ae1eb30b524cb34ac5b1ad8e2f6b198e2dad485275968f162519771aca3598991bc5307656a4d524b982cf))
(br 37
(br 62 (br 103 (k 4 5 0x15a4ab1c6390635a8c93) (k 7 15 0x20c6b0b56a8b56498254a9c689aa9319268a5c4a94e2dd3a274a74b84e92e7f09c58a54535484ea9c9360b2c629828796316d966aaac6894e345aaa30ee106558ab499168b9fefe178ab28c7e27ade3044fa78a33788a94456953313e51ec7)) (k 6 14 0x7f23d6a22cb5629c62d59260a9c37afe878432b4b5478fec71525a9466098eab25c6094e07eae93c7f1bd6a4bb2cae87e568ab87856ad4a928d1eb3095354c5688a637a4acf))
(br 32
(br 62 (k 7 15 0x9d284c52645aa9cbd27c8694e27dc6478c927cc54eadc5aaac5a97a568b52b4a7648bd284b768a5c2153511ab50a715658a76290668aa4cf0b168a32539565e96e6e99ea30b7355352a4c54662a28646952b54744c952c52f4ad7c94b24c5191a3f8ee87a2d2b919153566220c9367b1c3463e344dd3f8dd2d4d18799ec1) (k 6 13 0x62a9c3161e3153e47acc6096a6aaac246a1dbe6e1ace3bf877879294ec4fa78de1acb3478533fb1c25cab8f8ab47c973f8a2956b52751e12eb537b2c20c85589966295259982cf))
(br 27
(k 8 15 0xa30fe55ad46eb043dad655aa45195b2ac7f5a8c72ad52454dd6089d28cad8fe55ad4689aaa9304322acb333ca30e2c72e656aa4c11525194f4dd8e608b40b5916a54982274a9304429323091238ad6b3810b55393e5589f5999e5198229ec518c71638b53049d0c638b1c5b450a9638e333cad29d8265c74345824594663cc438d6a6289d38c835b88d29c68a759632d561163b8f65395637b2cc53455221eab608e329cbd2dc5eb74c1518499162a4ef0f0fca31bc9591622ca617956bfa7d8e32d9e7d)
(br 22
(br 62 (k 7 14 0x274359063da9c254d15a98253a4c2a5969727c32c2b274c131a163590d27cd149906b70a916c3fad49d6587f43d8246c2b16d8a6aaac60952cf09f2dc771d89ddec8a942569831b418562d89f20cb7358b7658b50d6b7498891dc44c3d6f53c339069f55b1c6894e345aa3059e12a15956a92dd8ea3) (br 152 (k 4 6 0x22a56b1ca314e68b04659a297) (br 142 (k 4 11 0x45cab54b1ce3374d529c5496653b14cb14ec1) (br 162 (k 5 8 0x10b59956b516a5995a55b1c85a8c8a9bac123e97) (k 8 15 0x4b5154845595a9d2ba4d62ab50f655aa465a3e971bac11ba629aa8ad8c65967270da3153a344c55492e2cccb2ad6a3758235515b18e332e4f5925a8aa42344ad5a92e4553a2ad52375822b456a8c65956b525c8aa74c1acef49092e4e9521b4991a2c55a982152d52b4dd31455ad4c1acea49092e4e8a12acb15a87b2ad52375822b4c5156b51569d306b39513a5192e35552344ad2256a6089d2a430912b5306b381)))))
(br 62 (br 96 (k 5 11 0x11f17a7f2b4cf3145698a2759f1d027d3c7f638a367c542ad233f906499465ba9e27a1edd) (br 90 (k 7 14 0x23c6d0a12a44797a54ac4ca455c64497f95b2c2b54e6589f55b5428e1a25c2dd2dafa7dc613a6ad34f965b447c90b5384ecb44bab67cc356ec911556e9291912ba8b1324bd4d5432a4dac7202968b14d48d92a222c62ac5) (br 84 (k 5 11 0xb10cb4aadc559969d47445d06ad196bd0cb2ad8e53b14156cb5b98add146cf18ad1) (br 75 (k 4 12 0x8b1ad7a8aadc9d27ccf28cad29cab) (br 81 (k 4 6 0xcf3442f6323891ac71ba8a93ab7) (k 6 15 0xcfa2b14d524d0d589565095a8516e33d6255cb4588ab2658a1b4a12656e284a79848556c545ea1a8ac842b58e7198a658dd116c532d6e31d563154e9d)))))) (br 142 (k 5 11 0x469172ad52c738cdd1523fb54a708aaad8e5499e31d6653b14cb11f8b94ec1) (k 7 15 0x6596655ad53928c8c8cf8598a9d18e6e99e689aaa91929713a6eb041ec8f5a8b55393e0868f2b4d127d0f59956678cf518598b355b14a6a1a969c45998c679fd8e2b49d15b153758243c558c71f4bd14678c52a4ab49454ab515639464b98331))))))))))))
(br 142
(br 72
(br 106 (k 6 11 0x22e4caa49d26a21e86a9c9954aeccf21aad086b2c7720d37548c63fb1c4347f858e24fafc27c95525355d8c745d5a0998ab2c8711e9bb1c9f2ed5245d4ec5) (k 7 15 0x102994e56622eb34e98231cc15b89f98e9f4d57653b14a105a43ec558e9927c4cb3d8a46aa50d0429525dcb49d2d6a7a6642d144ad328b862a6b2ba78872dc9980a631522ac163862a8a99152419f5874cd9ead03faad526797656829e2aa95f89f4fc46d3760569408a29caa58a053c54539d62e62a049522eb327d82dd))
(br 57
(k 7 14 0xc10953155218aa9214bb5e8bd3149d60b2c4650f5e8a93058a86b1c4197e2a596cf17a5093146c80a2e8da1f2d454a6c85520d6bd2fd4611eb733d2e42d1b4651517f1760b7485ada4e98a93b54549c638d7667996106a963862b2cc733c8bb758287)
(br 52
(k 7 14 0x808d590a5abd24236a2aa116e5db743ca2a6aab4428f2c50a0a02c76299e65942909aa9d19e46a2a4e8bd205ba2ac9d29d8ac10bb2649f304cf0f260acca762942868274c11e58a46a323fb1c59b3d5a1664fb048b33c56aedba2eca331daa87)
(br 47
(k 6 11 0x6a9966e98abb1762b566509aac725c8b8de998dd46c9d38d4ec124214ebb20cf22eca12b50a3f8a72b516314a7284cf32c5694ed54e871a9c40a75823049d38cad3552e7d)
(br 42
(br 67 (k 6 12 0xbb1212ac9728c87acd8230576dd0836098a478ad494c559b3c8c8c63f88aa8a96ab50d9a8b32ad8a4dc5356d2b11e87a0cb354b1c5d854cad8ed5060a22ab2ed3a50a1a166c122cbb6e9aacb) (br 147 (k 2 2 0x2dcbb) (br 157 (k 4 6 0x11b6b18e679ab3548c609c66398ab7) (k 8 15 0x25a8cd74a713a5494b60a43332669aa7aa5c5d250bf315ba38c8f2a4bf6389d6599e6a8cb3545fa1ec733c6e2fd1f38ccb29c6599e6a92c1e31ccb33cd50ce2794e3f99e3711ddc6093aa29898aa7229ede31515288c732e4233c338c65d8febf56ce347c99b2c86952a71b8dd4dd5b23d1f29ce3142469ba99b2c1e0bf6098add31cd533ccb25d8c304a963849a3d9e3149d144bd304a12359626a4aaa4c528515514a2a52c16e939275ab4f))))
(br 37 (k 7 13 0x7f2355a0f68f1dcb354b1c2cd8ec129c548b315d4514eab46d82dd15a60b3c6791f56c6b38d7663b54558c12754e59b2c2f45fb04419465f91ea963854af48d454c5152c1275962566597ea92b49d67845552ab28cb72eccf2fc4548555a8a94a36c10f920552a296e5db15ba3149d2b5aa7d) (br 32 (k 7 13 0xdd32c65b1cd533c4e9155489d608dd354c733c639824eb2c6e29d1f38ccb26ead9c653a3e24d963707d8c1dcbf23d8e678c5284c1234bd6583f62531205ba6a8c12744549d1badec4aa4474f18e2026521515315524e8a7275833b19e6ac9c718a91523fb558e2a4bb19e53a758a65859b1ca732ccf1568db758287) (br 27 (k 6 12 0x1373b97e27d2f2fd37418c571b1c5ea1a4eb2c24cee5f996cf0ab4dd0d549462a51760b745d93a3158ed50b322ca36e856b757626e7756c9ba0cb338d8e152359c686a42bb31daa1dcb36799687) (br 67 (br 101 (k 4 7 0xc515653a744ea850d0b36098a4cb74d5) (k 7 15 0xab22c0ab8b95290a9c9727ca30a71ad0255acd82dd166a0871c3d8abb0c53b906478a92b52531566cf044982ab23c992749f2ed8a10a60b15352355a3f89914d2b0eecb9339ba0c3d94649a3c4cacd52c707756c86a428598aa738d761532b4dc631fd8ed5)) (k 7 13 0xee8f8a6478c15fb744eb544797ec733cc492f908a2cb146374ad315823e50d4e9895bd5211ec71524eb2c51b3cb9a62dd3541f4f0bb314c16e8a93049d658629831543d8e24a99cd523678bb31c9d6acec2f4c12ed9624285aeccb6a8bb32d9f27))))))))))
(br 147
(br 62 (k 6 11 0x16254982cb27c54982cf16ea313ebb06b6796a16a64c84a938d761424e92a68ad4c526468982b12ed9687) (br 57 (k 5 12 0xa9659264bac4c53049f28c3563e71996bb2dcbd) (br 52 (k 7 14 0x3049f314ad2cc4a8da8fa22859a217d374bd664fad4908c933df22d52f33d664faec5aa8c45d924291a2ccbb4d49f2c58a609a23249f13a46b2cd15a8d1568406929fa2e64d65355348096af96e8bb6aa44bd) (br 47 (k 7 13 0x6891e60ac468ad4374ad305f2bb18262a424dd6a24329514e39791eb327c5d982cf095a74a13456a588b52b4e325c4556ac922ec1345664f96e16315484a1344c9354c52b4c16784ca4a5aacc4cc849f18271be57691) (br 42 (k 6 12 0xc1314b511e67acc11f1147d0b4056a2d4d13056259b2c354ee2a535355c6658ad314b559aec11e4b9bab516a54926b1305965190b4048f11a4e98a4ca4a68b3d66314c13456e38cf92cd7691) (br 37 (k 6 13 0x6898a7191e97acc598d6cf0d65996abb0a2a556a2d43725d665db2c49529859f296a3e91a368c8cb314ad8894f32c6e9ab25166b58aa2e91) (k 8 15 0x4caecb5344cf1c6b3166cb0c132e2a45dba9298a2cc9f28cbb5a9016ad64478c942ca3304d133d66718b31dce35d8b52c4d11824bacd96146cf2ecb51a2cb2f65d9824b946b316d14598b338d7665cc45d8b12ed9e549822ccc12c4a92ed8a093889624c93a46b2c5d9f259b24d15a8d1569254051945c46cd48aa668bb254d19e5da3e5aa2ef96e853d6b54a564fc551b1770b1965693f176aa441ba62b3d662cdc638cb35d8c53044799eb32ed963046096254976c50a96599268ad4ad176d50f95d94f4bc9f2d51759b752241)))))))
(br 110 (k 6 15 0xc98aa033515321156b33e44ed2f4fd2b2ce2a96a1e809f34f03562a80aa69e7ca644d4c5355522ac4e62b1b60c5c90982a2ccd25) (k 6 13 0x4b4cf324c12222fa7d8aa4a1775927e8bc44c9969113269ac51824c94e8d095a468da2ec733cd1969829a843b1ccf29e2aad2426489a9445d326da2aca94692943d01a688bc555a14e92c565ad5)))))))))))
  · exact (br 135
(br 99
(br 137
(br 69
(br 113 (k 6 11 0xb52f49d246a5a6297a34bdad64c525a5a369198b46e5e4bd29a9b1462a2a6096ae124a8aa43272a6b3a5e65a3719) (br 138 (k 7 15 0x5fd2549d4f59c29996378896acad304b52cc5332c93dac86224ad0ddbc21a4693ad62f62b996b9ce545a7e0c52e8a9da629797f6bd4f23d27b793115a5aa333b49cb5b86a5d3f2ec19ac96a8a55ad64e5454c69653d2d9194993a5e93) (k 7 15 0x1835bc6b1129321a314ae3a8c5b78c53590d44896b150d498e14ed4491a7653dab4bca7a72b3a5f7b2ad1bc18526f6d5a7643b785dee6a7b1eb7d2da360d534bc60a627cced1b358298ef4b077a5eec5169693ead2f1128c8ef7b296c1a5eab46d2729)))
(br 85
(k 6 13 0x5d24c98d1c224b124c81469c28c96f29152344b56088ed9d2d54d125991950c9ca864cc75314bdf2c5092a9f475165251e328ea42465252d67254d0d969259883b8ae5f15)
(br 141
(k 6 14 0x4a48ca4c6aa4b470c12e84f2a502a39193048949b14adac6a38ee35b3ca3a5267a8c5754b61d492978fad94b4c6ee416e6416d6b3898d2ec628c9ca329495a82a5c893068e33cc14c65ee3)
(br 101 (k 7 13 0x60aa2931f28f2cc9f172689825a9aa589132909d132a4a3c9f589aa1f5525992d1cd6a60c54265625a8499ccb91f5525753a2756e24d6f1ad3e4951d194914648959b14589525096a49972358de4c515398a9344c12e4ee2d52349d2e48d3ee3) (br 157 (k 6 10 0x2d4d5105a896ab1163471192dcb39492946521a3a740fa399acb3a787328cb30ad322cd6b1515d4184196c3bad8aea382d856833584fdbd4739b141be820d62da1c9f28c73688872bcb328d32cf) (br 53 (k 7 13 0x4b498d1c3e55d4868f272a267a8e71d4c67d0c3c97550cce5c5395054550d3a27290a62695c6a2242b5345834b282a3a4e3168650490ad490aa325a5eac5b886cb69e938aeca5214952724e5bd1696a1a5f9b2621254847d3568f4b9394146521a9a8696a5f8b0a1a5ea3a0cb645486c9a9ea5853e525264a98d2c86ead264a5532334733c8ead696a6292c55475b) (br 45 (br 181 (k 4 7 0x14733c5724c50d5351d06c994733d475b) (br 189 (k 5 9 0x4e5512a5153042a51e3795e4b9415f5234bd43419612251938c96a4adfd3d2633cb9345675b) (br 205 (k 4 7 0x5152d4e5532932f50c49ca9a294f9ca874b) (k 7 15 0x62adb675fc53f4ec7a8f6374c49ecce9d4c2bd1e63d934392e58c4714c5790a4e93e549728f498be5657d2df2351d431314968f934194754ca9a0c470fa3788e8f51941265252e4d159d6caeade929a2a7a8623d4f5fc919a2a7e5caea9e9291d43adeec4b55324693d2e82d1941c39154b5219288352ca32cda3ab)))) (k 5 9 0xa929a4c971264ba3c5f082ad52549b8c305c6a329e3b9a2b3))))))))
(br 101
(br 112 (k 7 12 0x27ca113e54942bb2c44b50a3c88cac4990894653ebb48982c50ab2ed8a4698254942574a1305218cc54629195893e5097a27d195d9152c552d51338ea22345218ca2a9d1514b646545252f5764865223ca927ca12ecbd71892a433f5152d12d8b4bc734ee2b0d) (br 92 (k 6 13 0xc12a49d8e9f213aa0d1622c50c1474f94458b3d0792758a90c947ca42bd1522cd3a60c141827ca4d8a389524f44138d3b46ad49e8a70d) (br 142 (br 57 (k 2 3 0x5da2aa9) (br 52 (k 3 3 0x9d3046a9a291) (br 47 (k 4 9 0x2acb312d6293a4ba3259942bb142bd) (k 6 15 0x548b3304ab284a9344d548d3c9292327163ada664fc8b5dcec5b952152c543455b5522370a962a1a6a8bd304a93e9042dca93e92c2ed526084e96ec515255b552255)))) (k 5 8 0xa4cb42258b2512da4a331524a94b545b5114b4889534d6288d6acc50d))))
(br 113
(br 87
(br 141
(k 4 6 0xa95648eb3cc12245ad11628a95455b31)
(br 173 (k 4 8 0x14cb54cc6f28c4bd194ea5a4e5828a9525b) (br 45 (k 4 6 0xae91650e824e5274c69e4864b4b) (br 161 (k 0 0 0x0) (br 181 (k 5 8 0x24a96a424fd254ce3aaaa9e4544fd8b052b6628b) (br 189 (k 4 6 0x2669fcb45e9433924e70ad4c1) (br 205 (k 3 5 0x4cd8b2974f43519) (br 213 (k 4 6 0x24e5ca6254d3f92a1b4b) (k 7 15 0x43d9c28a5a3eab35360c93d8d7324a23e6624cbd5a86e298bd234de166679bcb120440945110c11bd664492a931f470d65160fa49a2c374b09328c6f0c52f9668b2a6962b0c624ca62f8ce518de2bf7f11c93d3cafd9d163b)))))))))
(k 8 15 0x46d624c93e6097654b1482a2aad15a5a97a4552529ea1a4a91bd8b6358b51498a8fa9eab4535295750ec52f57649697271762352720d5a096ad8d6c528c9f286ad040a229f2cd8a4a942bb4888d3152746435acca318abb438e71d11a16293c958a26662276229095a5e89c982c54848d8e898ce54582952b90854843dcb4c15197629e6f4f95250837a22bb2e448982b12658a0b9304bda1c74c553d3a0a8ddd2e25c9f9fa465469b2529b2111f2d5a82556a51c94c14c4a98a89d2548da5a97aa44e9425493e51af450a9292aee1ae1))
(br 161 (k 7 13 0x17617f1dd4fa8aed0e9da97271414959e9ec744753a4a849cf4cf23abb56d3b629253156ab912621a8e9d886a4acf24cf6af1392a55e49cc5d6cd651d5b058b455d218e66b0f962a8e5b9d8bd886cf0ad3555e3550f331aa933d84453d24e3a8716b62e66d5856bdabc629cd5683) (br 167 (br 59 (k 5 7 0x1726b0bd3d917330f74724c1773148a7617d258e93b2ed72b3) (br 53 (k 5 12 0x51d8a8c93b8ea44a5c9c52c2b16d9b4990e3d9769dae493992388b12d5c28e8e64387b5ca3c7d) (br 89 (br 87 (k 5 9 0x56d472328a8b645a4c24d9b3db1624e969da7416a378b515a4e969d90e06fa5a4d16c5) (k 6 15 0xbb1ed8b05f5da962ed4b98a453b126629764a89318a54a4ebb43c744993a379465888e8c292a1a93264952b69d2c4a32da76274f60de2fb1576b9)) (k 6 12 0x8e8a23e9729317c226b610e14589579735b14d265b0b6730d158912398891ccc52dcec1c35b62c3852721dcd3a2b4b52f4a9448af27ca92e5267b03b14e668b)))) (k 7 12 0x1251178aa6292a0a4ed0f2708f629528c90524b1d565635153b2d5235b126a39463799e504c14c5452d94733cbfa4cf62b644a64b59d8a5abe9333c8f45abc485255051718ab59e91d4c6c218a9316c6b62c7b33cbb29843a4f253bae49293f48d4b8e898a3b5b52c498868b578c5415252d57367))))))
(br 96
(br 130 (k 6 11 0x23a57a4e89be53f0874a54546e3a31440a1e262de4e4c5535151b1954ad117add0ca2ac99a825aae5f2cb) (br 138 (br 139 (k 5 8 0x32c59996dd0ab98a442759664a94658cb52d67272bc538ca295c6e1) (br 153 (k 4 7 0x294e147414e4ac7dc267996f9) (k 7 15 0x4e94a6e95e23ee113970c4ef3212cc47dc26499655be42634b51d2349ca2cee422634b51d23b389d2ad3e49ea62771f41ccb9f896956a732df36b071d2553548475bb4944cc92bc6e99265a453f5991f44cc9156cb7cd3c4a992529c24f8e1524cb7c9132bd66b5))) (br 110 (k 7 12 0x314b95953f172b32f53327a5cc5c5253d2f54f1b23a898a8aab4918572524af44d6a2e47d9fa664f54f4b53932e2f290cb2ccaf8ba365ec64384b9474af28aaaa9a5ea3b6b53823345538fae1234bdbc8e12f56a4a62f21) (br 142 (k 8 15 0x48a2c293394b557170499bc7d4cd175c8b348825d2771877314a9558e331573171562ae8a5cbe521528b4a3296c5cb3227214e8ab14ae3275135eb2c9f91f2669d15a65aedf22869d8b871d0d13909450bb32caf236d62149540a46e316eab46d7a13953a9e50d1f99be45399671c5d8ae124213aa9484bda088fbe666cf196515565b8968ba56902449524eaaccf6284ed55651f48d24f450a2a728155b149543843b14bd3484aa8a9d3152209755a9c55b1462a3f4533c9cab2c8a32aa919a2a429d0ab1bccf29ca35169628672235194b8cb28e4ee346d4ad1) (k 7 12 0x345190a750dc293be4689f2578f9485c2b515e98a540b57cab51770a4289a740b571aa653acc3e8a234a4e9eb44262cb5c95f1794832d6689a2e68ca65a1a27d6349d535194f5f2c5121a2890a96762be4e486627c81154e3ea2e29c7d505172d6422b51b7cb8464abe5abd)))))
(br 87
(br 100
(br 89
(br 133 (k 5 7 0x51519445212f46a89a49d1a4c4b95ec944092546652465aabf8a352eb715) (br 93 (k 5 11 0x2142a6dd42c95214b51513262b546aa9448502bd14a5e9370d) (br 103 (k 4 7 0x1255068a6515a8117ab922b0d) (k 6 15 0x8cc3456ca4811aa56d7b22d2752e529311e4983786c2f24d36a59419d89345b1418a6164d3952c18c5fb1b56a58d52d54637c56760586f0d85622a30a3543464f611a6294c412249dc6516a7))))
(br 139 (k 6 13 0x52c931178324a98a528cc2c2f53626d475b0a68da162c6b5af74f6bd974db460e685d3f1622a7ca6294d3ee626eb6a70b95ea1b43) (br 124 (k 6 11 0x2d48c94596a1a98d3c435195ce8a525194be769891628b2d46531a7a9c4e52f8a9ba86c4c96a1b07) (br 94 (k 6 13 0xadd154f29c8dcb4b527eb888940a74514b9a1c844293a90a3c10aa4a42cf92a5a62c4d07083aed0b42a4229c994ec64184e14ea5a9096b0d) (br 159 (k 3 4 0x1c24dc348b) (k 7 15 0x66c6724c89b54898d5454bd9b47659cbb44d0726f1e29c7352d1b22aa28ca3e95a9b2eea629c99494712848f0b3451f4652b489b5403dc55458cd3d4353a2638521839b4c70d2260ad53c55834f4932ee9e8b))))))
(br 106
(br 139 (k 6 11 0x1a362c2e54e3f94c294f6318a616a3da9ece51dcc5e972629575b27a859625a8c662d0c708c5a196229cb15ca0c85890c2c98a4b154090b49f1e152c55294f49d3ab3) (br 159 (k 7 13 0x2a453d252a576add0c8d1770b24ac528292b3c8ea665ea422f4a92ccb9486624a91d2d52d486862d61a2429509d2ad3ec511646ace4ae326299a824864a86a8659a0c384a971a66588b31f5764551d4a58a5c8bd2cd6b07) (br 134 (k 6 13 0x166a993e3e916566833b47453c975395951ca5272455534f599c68e854a9dc2bb23c70a72a89795045526525908f238d4f54af454ae4af926589133fa86b5) (br 144 (br 131 (k 4 7 0xcf2f4b52268b1ec2d5c694a2aab2d6a0a3abb) (br 137 (k 3 4 0x33ce345529) (k 7 15 0xa2ac69899f1910b59c8d49d419e93d929418cacca39264748ca9ccfb394c7097c5c99e8303da9e8e52926b3a3ca093192a8e5a898a773d5385aacd8f1c3538590b2749db3d074321628ea9c9561939528c9452ae86b1915709438e8b5b0ea7494832e662e3))) (br 94 (k 6 15 0x89c9d1b13b25162929c32d4c4a0a624cd0b276d6acc745146eacb395353d5453b4be3289a4e44e361c3199687908159a9a4ba7459ad64b53) (k 5 13 0x1459cc654149d0500bd02bb46541544a14ea2a22d6b250a0d3d7645a772d2b2a0a8f29))))))
(br 103 (br 159 (k 6 8 0x24ab9a6c24b5b4dd9c4950da1dfc5fd53496b649686346c3a6541496ceb324aa0a6652d6bb38b5d16fee3) (br 134 (k 7 12 0x3169b56c59ceca8a4254a2a26d5b2a71b4ed4e166a9cecde162a73ede48b102a8a42588a656545474b93091d166a9cecde2b24ee8e52a84812765dac4fa45d748293928b2d4651dac854a37135148dae52644e8e2b4b9476fb41236a195b46e2613a9b515215ca3b25) (k 8 15 0xa55344b68a98a270522a93c448dc74a984b59c7b539164552d1425cd4e4a1478293353a0856b8c6eca454ae44b532829162e64aa0d4ebab3226938a9376329884eb0240c653196951141a2a4e89d4d6714389a4e2c6ba576ce9d127a9cb64a8e91d24a8ecb498a668eaa692bd13b2833d14da2a2698c951d5ea2a2a54a5085ecf44f687255c8a741d1317a88c95bb2115327c56e5f674d8be56d3b41a7a3160e5fc5f59d0744d154c91359c8341ed618b5ed5b31aa69b2d73b46d4e464aaa9298c153d4b68241d1b45898a3296c1e66f9))) (k 8 15 0x4749d4b54909d53a9e0e72946445c760e5155153662a4be426eb62e68b22a9ba7a871724aadace56cf92f60ea1cfc3093b2251d54642708b3242a741c869cd1b5d85ca36a79988694782aa446e4a86ad56256c8308b4693e4994ab346c8eaa44993e46e7223d5346cb9549114e84ee530744d115abe44c5194750a4c5194755246e5abd096a73292e49d4d8b329e9629cb345a371762b7449c4b51749a78c24b429547a2d4c8ed764aa088d27d6a29423445175052c6fa4548d174b1b584ec750b54d29505022754a9f9fa66222a0d247d4fd5229aae8b3a9a7f2d24a969395163a85071544e1378e130a7482a9aa2aa57ae3))))
(br 84
(br 93
(br 103 (k 6 11 0x83cec9daa71f49c6594221c9159a0e1371f59c9f93b4317acb41cfb5d11d454a54d95a8389b245669915a2369b1cc7d8ea62938791555146c9d1f5734103b32c538f8b921ece49e86ada0f33) (br 106 (k 5 10 0x2f5211c25cb8c8ea425ea1a70972cb14a485335cc1c435217092198972a714a938ee53972b3) (br 98 (k 6 12 0x5cbe505087a4966aeaa67ca0493166a5236bd09339a4e4884589e8127d4ab793a27d72cb08ad253f98a9e93972e3) (br 67 (k 0 0 0x0) (br 101 (br 92 (k 0 0 0x0) (k 6 15 0x6e96a5e8558ea0a2d5059693f4b45a0ca9b3847622c39cfc922b81c962dd2950540d1482b8c466429fa744f8ee22c992d54a1b453b74a0af4a570a3b0d)) (k 4 7 0x1fc385052963e7726270a9d07))))))
(br 98 (k 3 5 0x65a4ef9444b9) (k 7 15 0x1c625f0d48497a3ea4a431525f0524259cb62626c912948d9d8a4a431525b114164ecb2e4e114eaa9c6859214fd178aa5a828539564890e52c4cb986b5449e0a4165a9ca220ea469aa919671328a90a961ad1)))
(br 81
(br 93 (br 103 (k 4 10 0x24a4ac7e7e1d8c6b3a6c23b2ebfacea0acd07) (k 7 15 0x49c732945984a97a908dd9f9413b9669b9d8a721499294bd98890b74b54350b5c94f2b296ace4ec90a55ea1ae329e494a10774e9c63697a52c352164b848694138e425e90d358951c2bd539272e566d5)) (k 7 15 0x8593a22d4f3b1a252adc4589b4a9f2598b114e5589b5bca45b94f1f68c4c68a9e42c6b27567270a74f47f2c53685a4e3e8c952af482a2a34452af55f89a1616668a6c7d294bd93b8cb901b4a571a1653c9513689721c65894f253e57a8aa0ee11214354a53a265c8a744dc2d514e5b972dd))
(br 93
(br 94
(br 112 (br 90 (k 3 4 0x25c9d23653b74d5) (k 7 15 0xab54e733f0c99cd764a98a14aea371928a55a36f943449555536726aa1b510771f46f4d96e5693e5594e224b125cad3e42d8e2c799285308aa25c9f3ccb44d94a538225364fb8d9647ca2a9dba29cab6ac8450e7e576327ca421968b29d4f1be1a9d)) (k 7 14 0x2152d4843e55da29539696a909024941be3ecf31490b2d3a48dc61970d19697cb50510286a36dd3149086f4eb3e764849d43496a42cf374c58e840a14e3236718db2198a6c8d93a868812429d16a92a3b0d658b5275c621a8524b212759e204436a250a633914e92c8486a36b56e98aa5))
(br 124
(k 7 15 0x13910a12953c653a5ad148fc5470a3a474a56296a5cb2c4354a5896a045a1c6f4ce8a4a9264fa14888c29994e9d2d58add0a76e92a42a2a5a98a434b513b153154a22b4f2d426d3ab0c7cb3938dd435215c852d14b946d2d98b244ca82988ad5ccb3938ad8e972cf)
(br 134
(k 8 15 0x2d445a4a22cb35aa94599531dd2a41d3a5149f93b4353cb5abaa7c654ac929e4e5454ed4fa181bd3a9b46edaa8ae51d13f4bd5d4954a1b42b88b2093214e3793315515022e4da9d1f59256b8423290e2d495281f453ceea72cc8aa2d373b6488aa534f1225093aa2d6d432931f1b447d294589127ca52854e2864acb7089d385728eb748c8a72249922ab12b5c254521385395ca3ad513a4295a6e8990994d8aa3fa2d2552a3a4e5451e52154572cf)
(br 144 (br 103 (k 5 9 0x98a5a6aa3a5cd7447d673550745a5b6b14a6a9275c8d598c9541) (br 100 (k 6 11 0x295312e52711535529658dd0da4ca74385ba5aa5b1b4a63e71a2c2dc95285ba49ce14ea826aa0435545aea5a2a2baa7eb94c52d92a82b3) (k 7 15 0x2942048b5749552aee2967642e3a09f92a82cb38e4e09d4c64aa55995124b0b099a8c9d72d514a949729da5a1fcb91724fa868fc9daa71ad42329d244b96a8aeb554a5ab84275c24aa228e9429496a14e3ea9453ae4b525465a2c1c5194ed31528a75ca3ab341daadd))) (br 164 (k 6 12 0xe11ac7750cc2a8696b8c37522122c596a2a45676cb196cf0c924acf23acba291db792d454b51d8cb249274eea62d52d2451d949054e4949ba82ad57212d4393e3bb15c6b3) (br 159 (br 74 (k 4 7 0x6e96a5c9aa8725c969254893a8a96a9f) (br 69 (k 5 10 0xed675cc6b41c3ea5ae31c2528a54da629db2c2f8e665a0ed533c4da16b3) (k 7 15 0x14a8e9c50b14a4eb144552d649ba67a6c185418ea6206f48d8b1d112a52ccb96a82e53653d8f1cc9b295c6c57094f4f4892cc6b23e7726d076e95b18a6a969445c235662528c5274795cd3c2fddca788c4a58a5094a5ca6d3b6589b1cd3b5049967a7c1ec4e9de9e3164aa081f63a94a2292a82c5295050fadd11d294b962925708fed533d3e81))) (k 6 9 0xb14464a9da5ea51aa24a77b9852b569e374a8a0aa3b54cfa1c9c12351252a09aa792764a82a22b9)))))))
(br 101 (k 8 15 0x1cc97a3f7b1fc2f4d19e915bf89d46a2cbfcfc47a165b8b7235164f46742d7f235669f8bd3e49b59c345215ba2ca1acd0ba2a945246d8aa7a919aa6e94a29445a6c9750e2e08b92a4282a952368822e4a6ea6d2d4157a23c8b25d672709b31897b389e47c4494f3b2ff0d13671a5e8d2829cc9c29b0d46a4f494595f50c8d29aa0a528a9326ec848a9212c51a93d252a38c8914a9d29d472c57a294b3c8da2454c52762a30d58672a0c7cb1b32baaa262ca44a62b212adf245529315671310b27ec5598314ceb33562e869f2b9) (br 85 (k 6 13 0x1671309b4e8b31f31f28eac96f29252a38bab189a16d1052b4626e3071c4da2bd14a9f888d6c8fcfcf9968d14fcbd27daa8ab842356649a1670ae41667cb462641d153e5c2c5) (br 91 (k 6 13 0x25424248c55164ac4cf949c5154a1372d4954393822cd6b129c3994e9b89b4414f2d68b8426e4e899c2bd2b6455057c839a6e7ec51294cd1f49c9b445f229c9b42d7add) (br 79 (k 5 13 0x294cab56a991b133854ed11133854ebd2e4539724b95add113384b953b54599727098ae3) (br 77 (k 7 14 0x2c4c618ce63f87345c4c6494a4352134507458ff3b01799c6b24d92858649130b27516b30a99163fcec398fe45c4d4ebd0631ec8d9cc8b1fe260c93397b271929759b8c1748d24d0b598e6b91166897a5cb843851145a0a688fe8b89ea5a45b24324999391ae359b14598a75e972dd) (br 75 (k 5 11 0x1172d689ba345aa5eb84910fe7097b132e44890b37572b3) (br 73 (k 5 8 0x2265ca2e49c8b1230b59b24e137421d5b42d66d5) (k 7 15 0x13b689f2859cc8b38c4b50768b84dd0d145dc2d51166e9254b4f970af456da222d1a3fa86708e15e8e150dab13046b85f248a2ec52e462a4e24ec9374d14886894e8f4349d2f4e31421c62a29e4286b5453b754a1ad0b3746738c9d10e33b1572b3))))))))))))))
(br 138
(br 99
(br 97
(br 90
(br 89 (k 5 8 0xaf12e4ec571ae4e6308230a2248a3444cf93a896c048d71b841bcea449c6a9) (br 125 (k 6 11 0xa92dc8d0954f4d24f6b248a246b1524a9f43f8f643a7e1ed5ead22e4695e1c6af07d7b939135357921e5a28f272363633a3c4b96e5495ea1) (k 7 15 0x4cd172f699c9c08e7f4bc4f4a95613d5a508aca6a9da4e7f11657adc8d07d80962e147cac2dd514d48d386565f29e28e93c6c4b22d1e2b48f29260a545ba84ab3595726a5babd4f2fc4c4c9520be299fcbb1cc5da5c7b22d2a1ecd620a953e845a5c5b91a44abc3d96e99478578d6478f6611924c953013044696e915691b23cbb1f24c8d25347d4f5c28b25d42e3)))
(br 86 (br 167 (k 7 14 0x871ec8b07ba5a7645a3c5316e2325b9173345d27479ac5ba325f2667711a5ba32549114355b16f012a69a464a94388b304852bd932b17f0a44d2a55b526569da2e97acc4d553b693bbf93b1da8e9fa2e958af4ed3f51eb625a57983274ae02fb048d450e5b94b29a43479515193b10f7b2dd4b2324690a8f1f63ba8e5a15248a1d4b0ee7da8d824ed9317d4b18c8f28d5e15c6b26ae35bd1617d194bd5713) (br 137 (k 6 13 0x33c3f95e67d2c57d4c57893b3caf305664a527a699249d31c7d1c63e8e21d3b67ddc4eca949e8f6f08705b419fc8b2cc939aefe1fd27478ef2f05f449c65fcfeb7a5f57) (br 125 (k 7 15 0xb7652249f919bfdec33ef644ed4509454fd478d93f58519bd8b7910bab2af69aaa68d8af8b8779f88f2bc2e64561464524ed3f45c776d1226096288ae6b689f91249606624ad1b8ca549da7aaba96a397f57d6f2be2e5153b9fd6ca3a8a9aa6233c5babe564c4c12be2f01) (k 7 13 0x49d3f4ed170ace4467ded65a69661fd0e16ea89fc8f67caf33e2219e57c9c64a9a439fc3f95eb72a6024fc4c9924aa035912b3b86cac4bc5496f012b30d4ee575b11696ade9daa29f92b246369793317fa4a63275bd17889170c124693277c95f16e54cac4ce965dc9c95cbc4598317809354a56f45d2f5161ae3)))) (br 130 (k 7 11 0x7da9ead911405c646e26950bb4aa14808ea5087542a0c679063a91a42acc5488b4fd6e8c899a569fadc4ad6e394690a3ecb388ac444d2a4685494258946953b857a54857d805eb72a4b195a2695215061524a90a752c566c1) (br 74 (br 96 (k 6 10 0x16cb325a4ee324856d468eb4d0fe5ba33290fe4c51ac911295a368bc7420ca36782ba92b133cb73f8834765e20ca322c475352e88b469027f57c4c3f9523a8a24b5621fd214bd274c52d4d59301) (k 8 15 0x10ae31d44588dc9c2e902a3c644be36e12de2625a9490ea6c9c8d15eb7465f6444810af4fdc2939478c9191388f57d4f4fd6e49d97236234d9588c8b6468da42cb53f23244a2d66b11c66787e378a6ac48e8aa4893258c047da27311f71111ae3968fb05b43b8c830de41acd5e20c8bc3488bee7e0e1a3c4d5b119c98ea50bec88b8e36a92028da5a4fd2d16250a2d1bc094d13480a632d4346222c80ab298cb51bb4a420bb2fa5e551627f2493f23c6f1fd223850ac9)) (k 5 7 0x9695e44d6e46d46c906db696b708fa48ac4289519a96220c7f38dc2a9)))))
(br 112
(br 134 (br 106 (k 6 13 0x2a8ea1472d5a51936a647d132850c28c92d1451958a246954d21d629123417d665f95e32cbf2bd222ccb12488742a844ca2ea9) (k 7 15 0xab24c45c995f95e55a34469d4558ab469767d077459328b959605193088b45c99302b2a3261469594f4911b4fab117e6049118519132458e243a35625da1428e1d4de8d4c92f2569e2562ea913f5988924d5e27e33acca1244a346d2ac912f4f51b50a32126b12acb748d1b44d2f32579458a9234478fa1f5535d5e4c94c82be52a3caca39932f2eea3c8e9e0be1ba5e9fa9eb1324a92be2e9d)) (br 124 (k 7 14 0x22c4797eaf2dcbb126b322693a7c97a7e8da66ab15d2eb2abe85a26ada44e3a468fa42a6471a028c88cb8c6bad90645c9ea768b53caec656653c9ca2c97a3290a66269d1164b47d495c62369da5e91c957e25b25598a88938d9164ea3c6509d629f420932a108232ace26b5) (br 136 (br 90 (k 6 13 0x266368a5a4a4aa4c7322d1e24d4229a4ea558b2b59c0bf5f28eaf0d6aca8f3f53e564f53f8ba46b307f24e5699a465da36bf) (k 7 15 0x1174cc71d3d0108b2fe83958be4cd1b7193346c9f5f93227c995b97611a93122952656612a9a9844925641a151b55b142acb395aaa06d95ccd1754a4aa13249f94f99a2e1bc991568b45e56324a12055d4867a9d)) (br 137 (k 8 14 0x1fd575bc549662972755c60d1efe22d574ed274fade2053551e5f5d166549bc2853aba8ab2a4a32365a608509aca594ce323c2b8d67197d2f4589d254c92a44e916b70935993ec537d3ca792148e8e23747939514765e53d274be5a51e629911b4b48dae298a35515899212ab1204932649f6287f4bd565452d5bc94548fa5081fe9a4ea847111e7d1164ea36950cab336849a3c952cc2bdb96f4bcb324e9da8eb7a5e8fc589791e59cac2f9664129e9794c9693a6512653d3ee36289dd7459a349d4b532b5) (k 8 14 0x24c8f0b195abc48962bf2ecb72e6418b195a2e9f11748accab122428c2990a94792b3b8af4bd062ba7d22c36aba9945d962ec4caa4af7184e50249c5c9959a744893a508ae89335a8f2b59c3dd6d1e27c8ba4697a3c7d71847a1caf2e7275989aa675d27e57cf497cb57eb516a628a1314b128d1e3b8af41899d753d1424cc754d5f8b125c99274aea6aa127e97aad960f48e88b4ea84ae93ab559b545a96e558458f72b59d5b47854cacee2bd0613ab528caf2a5c6274891431d5356695)))))
(br 87
(br 134
(k 6 13 0x9ad2cab56c51d4b4fe9e4feb32b059b46719c49556c83496573b082484ab449c611ab52b6a24ac8b2ad6e1569954856d3d799ac4c5a913ae9135464b1b05b22d669597f17)
(br 71
(br 141 (k 5 12 0x22245cad675cc88b8d5b232f91676bca3dfd2f49c27499254194645c4c5ae4efb) (br 125 (k 7 13 0x71d2c3fb5671dfdaf0b52b4a31ec892766671ab74f2325ba265353b5256b2d74f93dbc46856a0c9d5b89d648b72356a28d621469accc568f6419fce39394b1063da4b3395d7c20cb11cc5e219274ad3156cff17) (br 137 (k 6 11 0x53d672a76f132929b31fedea7d2d275ac1fc5b3990659946c987f38e973b2fe61ce64184987e3fe1cb6c987352c5b0b6c9d3e4f2b0fea59c68b) (br 149 (br 136 (k 5 11 0x26b331912d6becb9a365d6ba788bbfc9d9f15acfa973107b22e9f871171d) (k 6 15 0x999162fe44498f7a3024ca29de4c432d896719663d8bf7f1a399a0ca7abf4916e9aa7a29f7f5a53da5b6ed594fcf93552f2651d4b4945a9135f6bc42d3e4e515774754f22f0f01)) (k 7 15 0x718bf3309a8a74f99ae653d47ad9667b09ad3ca356e66598ec5b03e2f8c929b461d886599c68b5ac7c83b28d5b38cbf99cecb98258374b1ec8ba7c5c65c1d8868ba78b614b99ae621a8f4f3da762d45b22dc727)))))
(br 137
(br 167 (br 125 (k 5 10 0x472cc316528e94996a4e17dbc515394584595d5783146299575b10a438e6cf) (br 85 (k 4 7 0xc52849507d692deadd4c5f) (k 7 15 0x6cede9327ca3095224ad718be59d2c4d52549d6651dac304952b45b71946099408c2a89825b21d673b0a8a4ee3162449c65f3989d96d672b2a625727c19667195d5cd26e596bddb864d5bb38cb3c98930ece3c3871c14adb78935bc56b8e9618ab32c6768b))) (br 151 (k 5 12 0x4ecab22c9d9cd652cc99ae8628c6532cd6a4ed734ae4b671164ec8b18d275988e22c93c95077f) (k 8 15 0x13932f4d2a51995d5c38eaf5305fae96a7db5e52c5723616ce651906e32968da4ecf9f24a7db3c33c98b8e9633d8338ea60e3cb9534b54eaf8f15b0e641b8c55a4ece38f1e4ed4b6791d4d42cc8333d5b38ecf53d7e1c9aab62cc7322e76a995b38e96c9895b8d3b8d8a2a62a5d7449966b53eeaf7f29690a3a56e729a9214a6ae4648c88322c73629529a8b571d9e776f2b298a8a0a6319fce32fe93a599e5370633ee6d78a5ca6aeb79af33d6fa9c9c264892f84a97cb69d84ca4a3f97c3b558c625489499464ac17cb66f28d66484735944696e5358a7c93a509926ac950747)))
(br 125
(br 147
(br 167 (k 5 10 0x518f659862a2c7b2cc85c195c94ad76f15f808a34aadaa4ccc2a50e4c96ee3) (br 47 (k 5 10 0x891ec32583458e63d9fc436ac2c506398f73313a5a932e3) (k 7 15 0x20c9f262a4dfd8f2ff6f037dfd1a4396ee30732389dad77fb7b0671846298e360d062b4f67f4ccb7b56a590e2bb0671946598bcb9aee99ad60e65995c399fc83132e3bf93bb7e5cb7b06af96f28e6655d1b60d775cf2faf)))
(br 139
(k 5 11 0x2f2fc6297c5488d314a94f51dadb2e296cbd6e6aafd3d31)
(br 141 (k 5 10 0x15327292d7d9f1359fdfd771c767147570c5b3a6a54afe2a6ee5549d515334e6bf1d12b31) (br 149 (k 7 15 0x29aa9859b8c64aca9cb3e765ad3baca621fdab33e3b5752cacaa6aba633327633eaf770b738d7d8e94b4ccb5aca775f05998b0567c554c4e216e62a2c732ad2a116c5544b7809574ce934f13b5158a5651153d31a8abf3f) (br 159 (k 6 13 0x3243242daa251cd52d4ceb63164a5ad4d326933b1454f6669c89dafb5b5865296d64272c594888b16665495b336b3b0f339a8c94d6a34f15a2b6bea8a6b31) (br 165 (k 6 13 0x2751a5b9625713d4958a5092a56b3c4c93e5196eafb8c7f0a62f8bf17d973d8469324717c2f9ec53378ce1ecfe265c6314e62dd4733) (br 167 (k 6 12 0x38c38aba4a52aa4dbd5b67c2cd19b797e2fe4c718e22f92abf8a3add5c568b3aa69ac14554c4e24d49a9cc1da1cab28d2a29a889f2c55b55f2a45a95a64cd6021ece328eb62bac52a4b74d69333) (br 152 (k 3 4 0x26ab49512a6495b33) (br 142 (k 5 9 0x56d775bc2b49d5b89ea23675758a9a953332b69da9357) (k 7 15 0x29b5f2dcc92b6a9cd411d6728c7b38c3b17cbfaf8c5d9d9e2deee0ad6783badd9cb385ce32cc59d06bfe5c398b6598bc3d8e6bf5df0e2ccbf0a9be8a9ac99220c8b5bd9d2db7890a6a6fd9f68d7fb3aab192429acf428e6a96a6659d6eaf3b))))))))))
(k 8 15 0x11b52d8b131558f680a3aa5ccc41a5e99ced7345c16e50ccc6299e3fa2d06474459912253999a2e92a0e020d2488a92b4873266224b27aca0c41942549331d88cac4752b516029dd6c99a7e9d9352a55146499d7e561274b4fe2f4f296ad82faaa92a925560b4f133311331d9592b9d93b1ec448c921c2f24d6a4ca4b2b16b5cd19459252155595a974f9391d40449c462eb326622d4f2d533316928ca4a4ad3b46c48ccc99ab49d11a5ba64a103b4ad4b46e664caa42865697a369dad60a2a53349e0222c494ada7ab250a632b2625694b4ad324e92b50c9c98a4f1b11b99aa622e3)))))
(br 137
(br 57
(br 96 (k 5 7 0x15258a5427d8afb0c51d4854fa2c558822f862dfcfe3158b38e5e29e1ae56c52853eb5) (br 90 (k 6 10 0x69256a7ac561404a38fe9789dcbe5a1fd2f53c9fab8cb4ec6b3ef0e431265b9561f8be51c954793e2ae5e671c627c9523d2f359268b) (br 91 (k 4 10 0xc79fd324f956c5434a12a4c9) (k 7 15 0x11e3ecb4a7aa4589929524c2a49396a646a91a3ed0e49dd42660a24c996299351105204be479268b12a45992970fb93aae458cea89529f12723516a895154a8419cfb54aa2a325a45826b4fb792647278be3f87f22d3eab))))
(br 62
(br 167 (k 7 13 0xb5368ae4c8932ad8a8eb0e9d0cb549aa5695775196499562c5472d0a12c5265b85f24d561263ba548927456b3d46c118349d9352d6f358362d52671841562569565718a5691a8ca6a6b38cbe38cb747a5e8b) (k 8 15 0x20a94d2c38c93a5d344a52ba2a5a988b53ee775709d20d6e8d8b12dcb549d1c4e98324e3645822dc74b54e4e106499469d19c4ad626289d5696b1ba3a3c08f975feaea3849a74674b48b478a92d4df6f0e32ae36c19261271b32c864584b71f5d5ac8b31eb5131ae96b7fab96b59ede0bf8be8b28d9f359274b2ff571252d4d7535be4e9f167b7af693899518a5c9d2571926cf27656581c5b46515355358a2c4da08b4b6f6aba4f4d4c47196a82afb452b655997472fb3bae8ab17f23f165598ab5bc93213a96ac4a12ae4b2f))
(br 52
(k 7 12 0x978de4f8fe8b05f27cd62aeb62192617cfeb507f24d6a5196256a6461e9e478fe2cd1b67bec4fa5e38d2f23e9e28cab22c5ba3c559fc9f10635b3df6162c5354ad4c84cab4de254c5264b3071968ba8694cad2256a91)
(br 47
(br 103 (k 2 3 0x43acce3) (br 63 (k 4 8 0xa6a6aa58439f759204b7abdfd47) (k 6 15 0x8771c9c8dd1c15c409ace3458324d68b5996e3b956116cda767d8c66595657306939f6659566b38d5b5ed0f4f0b52ac8708745956a5d3cd6ad9c69f)))
(br 42
(k 7 13 0x23655a643fb0eb391e2ccab9786f3269e8b0de1f86b478ab3f83bade41acc971ad9efb162368ea5591a42942869aa62c942ea1ab599632c2cca3258b6359966fa795629e6b38cb328c3f1fd162b6358af4f1fccf7d81fd3a46ac45893ac52ae4a87)
(br 37
(k 6 13 0x28ce31accb0712347f14d626295725196559263fad43f99efb0fe8b0bfad4fb495471dcfe278e349cfb51d1e18ab513aa8a5a9394259957259786f4bc71a8e8fa7841a3635bed9e91)
(br 32
(k 7 13 0x28c762b4b62b63665a64a793e358ae2cc6b5dd1b67bec359962a526b5162509472507e1426b38d3e8b0fb32efe7f16619c9d0cc9093a4330453132b3659252d6360e23f91a62ad4a3494d619e8328c67acdf626a5b91ab516a59962c510e59ab51691)
(br 27
(k 6 13 0x15d2d52597b1ecfd9c77054cbcde0f85f7f00ed163bab4a928cb32dcde27448cb4c127d3c299c614c4338d0e9f132928875bdf6cf)
(br 22 (k 7 13 0x419c65694659996992ac4f8d62b8fe67bec649aa4e93e51957253042c58a5491a3fad416655d3c3f0d68f083bfade559fc9f09d598d6cf7d8b328cab2b5321629d2142dd6255a54c53564a16749162c52656a91) (br 17 (k 6 13 0x9d4b51b30419655e4d7b4e9461f665d3cce4bccf8d983451529a98a60c753111b53ccb2ad32236b12dcab928c9b2c6b2ad1b5a855d3c9f33df691) (br 12 (k 8 15 0x8b46d5114280a729d10d58ac32d30445a36a887f314a94053a60d14a4932274ad4368bbd2a293a9a968c99aa7222d1b5449d3068ba913258992304b13268b9524e3fa3224d8a46e0424cc958ac250a02608ad2a4b5274c1a2db51d1f692cc420d4724ccb156471dcfe2796f2a28dd1d6747824d1637d746291e4cad43148d589425a95725978b13ecb52653e3ed9e1acab23293a743793e8b08d62993511594946faeb3e8295b2d16a45a5e67b069e91) (br 7 (k 5 10 0x25e4f99f6755d2723cae9834f0995491a608fe62c7531) (br 72 (br 167 (br 103 (k 1 1 0xfb) (k 5 15 0x8728c770569928b35996298ee5b952499466f0d6c991655cbc4a9969f0e3458d68f)) (k 7 14 0xad1067192665849ac4a92ac8e3b9fc204d6a38ee1f0cb14d471dcab3f8fc4f296a9ade18c531ac8328d1ba388bb3a3c659567d94b67c8f5bc459975393899aba7c20c6b7db3c2ac8bae8de162c516656a656a13ab1324d5284b52ae4b2f)) (k 6 9 0x25eabdfc9793e67d9c54ade939f68f2a24e9174f16ac1081184c16291b3ecab54a6b1d1354f91e67a5e7da4b31))))))))))))))
(br 134
(k 0 0 0x0)
(br 142
(br 67
(br 84 (k 5 10 0xbfa023d9572b56c99a0c80a56bf2cc5f99eb39334ed2b5ee9e1fe2e1fe4efb) (br 98 (k 6 13 0x48a922149d3d90638c773ed16ad184c124c9513a4593213a93d3df6659264a93ebb12f45e5a45e7e60acc2fe6695a368b9162fdf6ab) (k 6 15 0x3049d0e33ed5a4f946305665dc9c568ad2751a6324e7f080ac288a76a4cb53f22c448d2ae9545f9fc48a34c156cd47d8bb938fed5)))
(br 57 (k 5 12 0x4893e54a5433d3324d524a9165d932122995b956c5152d5) (br 52 (k 6 11 0x16e4fd66910c24292d2351b25a9fd34b348ab46c581808c29092b0f5052ad2246a7448a841f53a2acb327d5a82b049a8fed5) (br 47 (k 6 10 0x1f6808fa9d17f050b74d48d9597e234b7534b32753148ab440a62266026089913228c0459a9b494c522c518a93a6ad5) (br 42 (k 5 9 0x9512a6a98b4d15a9fa0a62982b329eb68c180a752104cab4d5508ad254c5968ad46a0a7d) (br 37 (k 6 11 0x2a4bb28cab20498903051f21ca0a40a745596ead314d514d2cd5a4a88d4e89510c8d2b53f46d5223451629aa91) (br 157 (k 6 15 0x914c4c1262909354852b4c5494880a18b4f2fccf57c1e274ad354c50c8c14b446274c52b4d5168bf33c6e25698a452152482fb292aaa7af9) (k 7 14 0x5db149199e32d7f45e7ea927eb7054c05495693f45d2f11a55ab522cf85b2ce62256914fd2f828a957cd51ab350c2608ad2cd22c508f99a7e91adc4613f48b1448a7482b0460ab4d5168cb27e31a2e97dec91a5f6d22e97d7c3ea921d9968d1ab352dc6e16d7927431505229664ea44834f060d3d455349520c41cf5497d8ad2a65665880ab4c5718a5a8a9fcac6ab2cfb5b43060265d3c90a7e8dd252327))))))))
(br 147
(br 62
(k 7 15 0x43a3c832e29a9aacb38c94a6a469aa2c2a4ac5294d4753569a389294ea420b12d4be27d3c8f2769f176df8bb3fcfd0efb2628ca7a2c28cd347127e87958fb23e9e65c145243fa66877d85694692a1dc6f9)
(br 57
(k 6 15 0x21c254b51365a2a4da2e91a1dd7f1ac9f13c6f27e7f23d3343bec830934588660849ac48b284c129ebb43b2c21c8b53c43cfd622c4934f95127cc14fd5222c7db056a5bcac235525d9465b96ae3)
(br 52
(k 7 14 0x45af62d5763da76b3105bf906a492d80cac82a22cb15a5d8b362982e306f13e9e4ccb34793e2d6b9aedbf1767f9fbec5250546501599065248341501958b68e24aa034f4845988941cac6a96b4915b3105f20eba7ca43197d8c92651114920d5a4293a8cbe5017182991298a32fb4059691)
(br 47
(br 72 (br 101 (k 4 6 0x46ad49d176d5404469425256b11) (br 113 (k 5 11 0x992742b475264c9a493a2d64a8cbe45693a64c4501) (br 125 (k 6 15 0x8b1ecbb0b14d5054a932509665d96f5f1bc3f8d65dcfc589425b9668f1425d96e59d3c5a8a15d8f69f) (k 6 13 0xd53592e5093e589825bcac4592e5b9dc4e91a649825096e44a0cbb0ae35b2ea391e678c5a2c7b5ec851163d8c26b45e9eb3)))) (k 6 11 0x116284d64491e41cacbb0ae678d63d9769dacc27e0a918a2ad622cb3063fa66314895d94f2848f59bec22d5a6092e4e976e3))
(br 42
(k 7 13 0x82a02b322292a02e30a9284b188a0b2b0954054913e9e9f8fefb093589aa4b93a5097660b2c2937b2265692a6238c770f68fa799608e7f08e919bc4f09e65d3c6aa3df626b2d808ad7c8959677b17480d3e0a91)
(br 37 (k 7 14 0x3eca7b8ccb13f95a9e48d4f719964fdf75923229982978cb3fe54569825a92b32ce33ec959f6b5d3eb3812024188d35692928c1658b320c3fbeca7b8ccbb69047d8fb32e9e3b91f45035dacbb3ee9e65cc422c4714c6b24e5633c471750633d17599233e5017184191f7f11f5f11f6f16f5fd16318d65d8fc4793c18a46239bc3b9063788e59cfc479829f89f4f7d87f53c4f4bc96a3d9691) (br 32 (k 7 12 0xa48cf80acc8308f1dcb380906a4a4b2b0d62b976998a114cfefb1494055a4958ae31324b8b14e93e5097659982cb11a2cc659c659cb48d5a859c04838289691afb405aa3ed014153a20c4390698bed2b19eb32755a91) (br 27 (k 6 12 0x12f1667d9597189f65d3c3044f5999641d14a7cc413ccb4be9e9f9dc238ee11e564189692b32d834f46c9e32d059783e4ac7e2cd9e14d3e91) (br 22 (k 8 15 0x12b32ce33ec4e9834f111968d52b4863ece332d114e8cb9fa3660db480a22264532d4c1b6ea495a5a1fd3a8d9839515a2c5215a9828892b32ce33ec4a9828c8e34face0438ccb4e8861dd4f4accb9fa3660d144b4c1a793e65cc423892a0297a32e3bf8ee5fd5f4fd7313d2f33d064b49d4785b93efb1dc8fa78469324b93e4e982569ecb716e44a0c629129395835d3c21a3d3f33d660ba9a96efb18a5a93a46c459691) (br 72 (br 125 (br 79 (k 4 7 0x1614652b14d9713f48d76b7d3c8f) (k 7 15 0x4cc218d6238359065d2dc23a04ff7f106118a63588e3d9760d68b10d7546c9d47d7c4792e5b8af6f11e1eca3b788b2eca3af8fc107471ace34cd1eb793c4188e2b4a947949496de6f0c93b88325c873fb5e1accb1027fbf83e1dc4737cfc254713790ab7a7e4b5512751f4f)) (k 6 12 0x29667af68b1ec1fd1633c7b4788e13e45a3ca61aa46ad4ad2c4d649827d7d3f33c8941cac1ae9e22d9ebf91eb329699a9298a4a5254f16a5bc94717c8b52b49544602e30c52d49d23622cb)) (k 6 12 0x9fcaccb38c4fa7efb0fbaeae6568cb82d3c608fb20ccb0b537acce3bf8e3182b332e9e3b854a751b47d14659c6465f62cca791efb38ccba2db44fc8b3069e184c1448fb4f99731)))))))))))
(k 6 11 0x2a4c5152608d6afb11629932d1f48d1f6d51aa608fb18a8d1526a9627d958b4aa6a490f2d0a971db66697c147d91697a2e5944458a54a6a8c92b4f2250ead))))))))
(br 96
(br 139
(br 133 (k 6 14 0x266cb17d1cd6f4a51b8eb74c90a4ade94a7ccb93a668db5c257296b8d78d95662abc9995738d3f54d1b4cd4b9e93d4a6ceada9e95b8427aa8d6d538d89193a4251a6731) (br 125 (k 5 9 0x2a293b0ca311b8ea629398694b746194a578a322c932cc40abe4ec924ecb) (k 7 15 0x3851d35c545ae8e89d2351d708af62cf4a5a665fe7b2724e9ed3c167275458614727545ae6598b490c3998ab3f92e30d471f14f55d6351a666192e3155e28c9727cc335c9aa9f8b4588bb585f9669d3167354e9654d3352e560974fc912be3a61b7557070d730d8b5ac619265192f5b1865fcac2a54acb7198a4f52f4cca90d7519672715262c753a13f244878e96257986dd32d5701)))
(br 89
(br 85
(k 4 4 0x4bc9793e97116619f73f)
(br 78 (k 5 11 0xdd093be53fa794e5a93f25e0e49e56e10b54bc9f9392e51c4c1bcae91a9f97d165a94ed7) (br 113 (k 6 13 0xe1186579c25d142519f71d12251cb4649f661ab48e95a850d740495459867da3429c9728dae4d4933e55e19caf25d86b51220f2428be38a4c6316a2d99c6f2055e5d90ec5) (br 64 (k 5 9 0x2b44594e7da2661b741265f4598653b5cc510b6e91a29d8ae1) (br 50 (k 7 15 0x579c28b1c264ad4fb30c628b16e89a2bcc5a6a7a2c55b450f95a9f661ed42c4c36e83b564bf2a4c5568bf46a7ba72422c54d4f4ada2e644596a7d9878b11a70ab298875314b1a2df43ed2e2d86f25d5f2173f4bd165195f6f1167d9866596a629c36115e6198a2ed962d5c353) (br 29 (k 5 9 0x17e4e97a7e8b16c4494253abc5796aae94e7da8cbb) (br 22 (k 4 9 0xc31c26194e7da5c6196c539f6a32bcbb) (br 15 (k 5 11 0x12f4fc4bc6f45c9c9fa5ca32ec2349116e4d12275458c25a94e7d8972bd8657) (k 6 15 0x42ca7279272f8de9fa2c5b25e3ee7e4fa5c70a8cbb01e45ba793d2f17c6f0de448d2af459452b4c2146951d4c5539075a9f62bd8657)))))))))
(br 124
(br 90
(k 6 13 0x7d9f5264a96eaf2fc9d2ac25aa6c9d350fb3f8f23592eb74a891284ab56b0c18655cadc65f94e314a789b841c68da8a956183cb8c8d2756e5295e53b245298acb)
(br 98 (k 7 11 0x15e5f9567d145579452ad1d2bd768b24e49d5e9dbec8e8a52544a8c68d5796e47557330a7cad1347d163e8e311a8ca7aaf2ee6629f332bd4ee114e4f91b1c72b2568329d5e938a789b3c439760cb45116e32ac8e9c6bb52a26cb) (br 86 (k 7 14 0x57c9ca90fb4f4ca4b48e148f2aa9914b4627f1358e8afa78a753c533ee2653d3393848abcbb2a4a7284a361b3c254a128d86898619fc8724c7725cbf29d4a57b246191643857a2d4f4cc45b0ca728dc6146e32b85f946e33288b21c4ee4e97a3e89b8ede4cd5553d194ae521fc552a53ad7) (br 130 (k 5 12 0x61bec7747d1320ca72fc2569e92aa7a7529205166194ed711d99976cb) (br 78 (k 6 14 0xcf44c2fd1a93c7453a9439aca33c9f4ed3f47d2f4ad1627697a2cde585674f5194ad5b9989f2fe9e53b5c575ae99a9e4a859d5b8ca9f332eca35f54ee1) (br 70 (k 5 9 0x24e2052932e3a2bca370ccc4cc8b44d5f4f22693992fb1c238cab65828e66a7b8daea5) (br 66 (k 6 14 0x3333355c7f7185b3d08ccf49b4528a7d08b71c74ab14f1b2042ea32709621555797650b8c811c31b4a63a15e54b8c8146d295565a95) (br 62 (k 6 14 0x133186e32fca103fa3270a2c999dca97191919502d7152cb15e539525296e15e5d2a4a7294793f8b1284a91c67f124a3678b293b8fa2691a9ee31c63b95c730f345205ae29ca3708e3515293859695) (k 8 15 0xee26916e30cb452ac9f1063884d5397e812667d9861d10e4f8b46488b13d5d164a9718a293f795846b9765097e65d7461abb7d32a365d051b8d456b9971d17d69451464c9a2826a8ab6b02190a12e95454a325794e51b8429c49114ba91718e1604919488c993450a72eb8d291685794e51b8cc0ca47a26a90b8d1b4a40e15797651945c639a379118653a9e809f77d0e3515295b953550911fca3718e68da863a02e88aa92c6b251b0c93a36949c665a440fee34cc2dac922af02d25caf29d8128c9171b5c2bca728dc694c765a95)))))))))
(br 144
(br 90 (k 6 14 0x35c24e6951652dd32c8d294c920e89b8447d13708c3324e146a542adc264870a9ccb5296430e524a91a2bd927098c6e9569f) (k 8 15 0x44e9a3eb841f66a81050974e17182ec2cb73865240c74202a7284bac91a12e88b3489994f0714f137088cb85912275533d0214e67c4e5222ca744d9219f134747d7da742851644df630c719031d1427d4c4cb18643b2430d5e4fb852a8d2ba7da7a32cbf3e8a98ca95a543852a7717e3e9c2a927c25596b2a3b6139889a0223a89a34e11f59653a2ca94e84ea8ae1474fb30ccf408898ee5da9ccb284c355a9444d0230c814692713f1394913103292528db884acbfa5cc5334bd35524999867daac7d9874514e99ca63a4c445cf52b0af53953555634a66661c1c519871370889a7489ca4a2a52771464e9765f8c321cd753a0592dd))
(br 149
(br 79
(k 6 12 0xa2d5d532ad1b19e6b942569975d24e8de8c65e1c6b9126595b7908d5fccf54d274595f4f15e50a36569ae5597eb508dabd9efb)
(br 84
(br 153 (k 6 14 0x2c4e15347d47449b74ad1ba82a04a11ae70a74709866599e4093b530af6e9c2ab095524bf679c26bc6ce3) (br 125 (k 4 5 0x30c3e91a4eb8c5155edd) (br 167 (k 4 5 0x3790e30e8b2717e6b86eaf) (br 97 (k 5 11 0x14ae3204ab3fc4c372b507414a6a3a80a0e8295b45) (k 7 15 0x975ed4b2bd2746c33d1f249271b871956af46d4b2d865a748138cab46cfe32cb72aef62ba3fabd4bc684915e938dc8da965b24ea5a367f2baa5e3470def628b1164093aa9a366f1ae4b88b5788b93a37a327e57a4e8d8d72dccb45e1c20c32a327d2754a4094d4d51a82865a2dc379)))))
(br 64
(k 6 12 0x266244fa7dabc4badc579f683b0c24ca5274b12dccf62841aac9730dba6b89d448c930c9d2ad5a8b)
(br 59
(k 6 10 0x4b94256b0ccf32c8719e932dc48a8a41cfb3f8cb33e664b864adcc53867e44cfb8d8c324c245334e8e6b732e4e8b)
(br 49
(k 6 10 0x4bb0ccf24c3ecfe4badccb0e6234e171abc5692e2dccb33c67abe528d8e62d470abc67996c51868592657ab4fb718cb384972dd3a8b)
(br 44
(k 6 11 0x162972b4b524c4ece1294e68d8a5385c6af274295966785296a70b8c73578c3568cb33d6233d3a226dd30c89b85568b)
(br 39
(k 6 13 0x4fc2d54f19dc6a993b271cc4998639abd1b0b72accb3eccf9f83849a30912e310c9333d5e38c431ac7f33e9615e67d14244b55795a7db8c9d9391315e55bee368b)
(br 34
(k 6 15 0x9316c35ce139926af0e324c9d3f95eb7043a54c957962324e15294238cc9498af2d4a56b8c5294b16799620acb4e86ba756e1f6dd1c6c5385568b)
(br 29
(k 7 14 0xa5284ad1c2509ba649ae679865b8b165d745095a16c9d3242714353aee1432d4a46d292d542568c355d245296a5b942569573512911a439c2e323699a4c6b9c23f9cc82ad55e49c8b2bd6e6585890a5aa1c832dc5aabd8695)
(br 74 (br 78 (k 2 2 0x32cb7) (br 141 (k 4 6 0x61c4c1fd92fb1f645b3c71abc93) (br 57 (k 4 7 0xa52c5193846e9c2af0b157b5c85a26cb) (k 6 15 0x13f2b2989c229aa52d4b12bc58b7457ab68a6518657d4c9981ed4ac335cad2d52e14c972665092e835b90e498c324ccf32d162d8ce4742eacaa782f61926a53855ee3)))) (br 154 (k 5 11 0x5296e8e9ba35d1d5795b4519f2915a5ee2685b8c2bcc38999f1b10b6e9c2ab) (br 164 (k 5 9 0x56ca51b0c335ccb5295a62b8c6e92e18aa5679965b994ab) (br 194 (k 4 8 0xe132438e16bc93a648cf32ea616c9d324135d) (k 6 15 0x1271c50b13a52adcc5384509ae2ad5a38cad1ad8a33c9d2acb74190544d9607d2154a9491a70992e346c7316e9d106ab04d743ea3a6e9014e95a2033321670d1465ad6bb99))))))))))))))
(br 84
(br 164
(k 6 10 0x4b54d474e30e32ae9a3ea3aa5043528bf8d902558cb2fc528aa9571a348e99671b14408814c51a2271b514c58eab4579ae4091a2ad1b3ee3add)
(br 169 (k 5 9 0x295f680d95595350520e8f996e115a468af8288d528e36288d4b47d44d966e9c335) (br 174 (k 6 14 0x21697a3b3129b6114670d45010dd5690a62961545314691946d5b32d1306598b13c8afa8c9f48d52a3a2360220345829c335) (br 179 (k 6 12 0xcf384af065d3d7944eaec69130e19ad3e8a8b0dd384bf38cd7a78dea320a35ca5474e19accc70a9cfb) (br 184 (k 6 11 0x1164b9954a409427d1b932871957b93e92a82a348d8e19994edd0dd40a0aad0e332c8f8cba7e1d1623ea7c1d0b3e90b14b01bc8e34150b20b079998629505375f73f) (br 189 (k 6 12 0x8ec1d013ec3ea0a569ba8e9c222761408b6a94850a580a32a8a352d2b4c57191d384c355853c4e3735) (br 194 (k 5 11 0x47483b8505262ac8814748d46c40b8d5a235ba2058a829c335) (br 199 (k 6 11 0x28b13415072976b0cb41d86c6aaf87297790813868a559c74f0e1a29c6a72033320e8f89d2ace3a7986999f73f) (k 6 15 0x146c34cc1027d2b51d37483dae8a30d46ab870d1557a790746471d3e668b116c6aae46e66266e346cc7a328a55a3653a7c83a3e38c6f23b4506f83a4757a790741482a3b019998613aa5415f73f)))))))))
(br 154 (br 69 (k 7 15 0x25cb52bc5723ecf32c752b4dd38425d4e5d9425796a7308d3860e658af89ca41fcc52b54a9499222693a94464fb6d468a3515338e913475c2e30c328ca72bd2f89a171b14e05f568e24494e811cc89a0f291064494f1b6b98a284a7678852d4a5709969f) (br 79 (k 4 8 0x1cc46dae4998a70956b519e5d9c2a7) (k 7 15 0x5d1d4cb324b53846496a70b74384af2d5baa68fa375235f63a6243925a52d64c9386a673067d253146499d860e4ce0a2bd2789883a2761466fa4656115f6716183cfede1c2a3294ad29caf2eea6810af51c99ced7b42c33d8657aee0e53caf89ca454e9eb092d99a5e91861ced335ac6b2934b18664946bb8383fa3ea31972727693abe2644ca72d54946616e3028ef6449c2c31ae62992a711ab589a171b))) (k 5 9 0x1077099e419ae65a2c5f956b50ab578af67996fb))))))))
(br 87
(br 93 (br 89 (k 6 14 0x6a98aa705b2461aa5d3d2513292a9e71c9c51531485aa0dd452448b5689d2a5c24c4e10dc91628d52950d6493f5fc2c21a90a6501275aa569c65f93f2458a6494f0724efb) (k 8 15 0x2759e6a9932751d3b1f29daa72f1f2a9a9699a76858f9485331f31bb3a9c434953e54ea793f9da675b095275524d95a28e9fa6c7d4cc4855286a9daa3553329dba618d527e9f6299307046c9d4aaa49b20e4fb74ad678a962992fb15322d2a26a458fe9faa49f9f68dbe50d568a95291158449d5388aa426d022dd51204e288be483a7d8a709072768dc352127d276ab8c29c9d18d2514e92a9ed53761a162dd4855229e7db24e12b5f2bf)) (br 95 (k 5 11 0xd530cdd046b8c9d24daa11ac538dc26190d445ba11a6f28c7b6bacc23658b15c2f9) (br 106 (br 89 (k 6 11 0x234e12d69a8ac9c2939bd324f83f5754ae31321bca327c631ed1a4b87b11a7947a7493a16c0826e8b139088d8090b41dc29313b56e5e22e2e898709434b04ca322d9361e16a7) (br 79 (k 5 9 0x716b8a1839fc9d07f38542e324c4e926ad1073f9c6484e12c5269b) (k 7 15 0x113136a715c468de4cb8c97a4e931425689b589272b2569f89a94ae3122a724c38ac51626d351c445b1e7f189074ad3f46c762ba8da2c8a42ca72b49e57c711fc46d16c7a569fc2d352c86f325352568da4cc70d04d95aa71fd1717))) (br 107 (k 5 10 0x10b0ad44a2c448cab30e315795a6c7f28d2a3183f9cc5b26c9d28d3e414ad22516b7) (k 8 15 0x10104cadd3549c8d4acac2da9546933212524c94b0d09e4588b4fcfe5646f54490cd4c628b2b49c2b0ec5b256fb5bbe423cc6b31294153e4a966b0905544b33089f22cb3235222aaa4ac2617cb144adf238e0e5096629a3890e1e8db0712a3293a46d1e13a9546d3671cac4ec5c45d4b83a5671a7c95a4a4d52b838652762280acc46d1e599364e92b26ca72ce4a27602f962b84708c645966444e144c619169d8b14d5117da264dcac939c3171c288a7cb362b7447a0e5395a29e5694efb0be44a264d8ba9691a56cac4491b2111e4d95a53c351613b22d1f4f5cc4348d47cac4ebec47a364e88f959f6c529c47a36274852468a8690d1fd169b2b5f249ce14bc9383d94b01227213849129271b7a3c294c542c3ca9d1f5318a23d2653d14569126509292e7129ee2d0b221ed26308a79096d4d49b80c3566c9)))))
(br 84
(br 93
(br 97 (k 6 12 0x4dc7c86c1c5263683bec9da661fe7e27829e669f9f64fa78a597848a22951114a9fc4713ca989e0bd244aa1c3b8e6b78fb8ce1) (br 112 (k 5 8 0x1950d27e90a1a9d1024e95625ea722d1b8693185b7453a3e8da16d5) (br 82 (k 7 14 0x5754d4750d1f4a693a3ea1a7123a3e934a68fa4087d48e1b0121ab314d32a1a8da54ae8653ea9a40521445694163a476c2233214e88b17eb525e9986b2c5f96e4fb8c1bcee4f93a3ec992227d71b1432d5d134be8f31d275f657ccf1fe162661ad5) (br 142 (k 6 12 0x11b2ad3320a5693a8db3c584b3409568da0a9fb144eb2c5253641cb1a5a8dd2522389494ce62ae9669fa42d5) (br 147 (k 6 12 0x29226b541f69b6ab74355222a8ae7193acb13653c9d45a3e65a66cf03749d4d912fb6a9c61aaa29fc672dd9629e659329b679cc1028d93a9b679f4292fb415aa3ecb36e89d2cc4ec7d9e87) (k 7 15 0xcb274810523b92111d4ed510237b7445932cf04db54952fccf32c4da36dda48ad254bf314cb1aa82b767e2b45391b7da0add9aa43310a76a97e2c46f6e8b11dd962746f678c54cd5d13426c7729c4dbedaa82962dd1339fcb66273162379024f932828ad989c66284ed629b415ba7d0ae95a26a5b316a97e255316787dcc4b1415ba87))))))
(br 98 (k 3 6 0x4cd148f2ac48b8cdd) (br 101 (k 7 13 0x2266b9872f5fc7f0fb45d23b7afea78c39797e22cff4b046a92889f6c33f836a924cb0d2e22daf3f29a9d871a2c7f25d452ad864450b355af331366b8fa4894a23d3f4bea622c311e5514fe8a44c9135ca56a8ac93313405c727) (k 8 15 0x1cc672762da8cab14e3a9128b2b4529c222c9fa4e9b0c290a8c28547136b88d92e9b2255652438a2ca325d6602d22c9186b5c0e66bd2d2f458a18dc4d333854ed501fd274d946458de5593ed71ae70a9cb36ab745884da8d332171b6bafc3284f55a364d4b108758a6b598682648dbe974285213e88d20921a2cd4544ba55a6a4cd644fcfe39adc2fe0248a95c62028fa0e89913266b2b596ee30feab2baa6d148892a26c65254a189c6dc2c3))))
(br 81
(br 93 (k 7 14 0x9e8b51bd3a6e889254b35289512aa5a78953e4b3938952966213b0d70b251d17e42d231c24653f275990b90899494a724491a3658b861ad504aa6e3e14b0d27cf95f84ca970b49492c9d6683a66cf05a9931f16f3f1fc9fc852a13f4b5931f46e1a47ca73edf2679c2c3) (k 8 15 0xfc2f1fc4f59c630a73fa3eaea0a8b09aa426b3e89d415162da7c448da46890b5c871ae9b2961a35ce18b9014451326ae14a87094a4b90f3f11749ca571a1a6f0de4394a296968f59859a4ea2a6c39c4ca57cb2458b7437a7e2949a84e27ace46916d711322d1b6b98e1a0612c48b86b5ce18b8529c33f1c2899bc7094a8f598e12c4994fb5409d38a7dae35d662cc9f528b3709f2bf1568b8b113656b24dd8687f2252a2371f44cfb1365fb85f2c3))
(br 78
(br 93 (br 134 (br 112 (k 5 9 0x47c858aebaa9c990459335d29e5e5ac6329e3e8593ecb) (k 5 15 0x9b2dd0b5aa949096280847d6755d4f2fd0b46f16baa0f3b4db24494995895acf04141d92dd)) (k 8 14 0x1014654f97a94e12be7199ea7a33273ec2451f2d64e8e87746d0b38dc21f65aa6c33e4ea547497a9e85b856699cfc59a3a951196a99e42d925b87d92f80926c9375291c68fa32d533e4e2952746427aafb25365296ea6c06768e90b70c8440a2253d1f4cc99a028fa64ac86ea723e4cad5c231457d754d90162cec4fc8b1de9e8ca7a1366f1dee62bf252428b18ab54ce3e24d017dc9d9209b9db24914757e13656967274759ef9)) (br 95 (k 1 1 0x133) (k 8 15 0x9fa2c9f25258c342268b2553670899c851712ae1538406428b4fd2b45c4b91e5396e956bb243aa1a58b74b314f93a969997f35c35e668f47d2f9091117f47d4f93a9699cad2a4ac994cc9535e7e2227dc9d0b8b94b0da4ccfc958689759b2c459964d9562562fb84e32ad3e5384593689adca7445f28b88f4fd271c31326d66c507195680a0e89a2e422accb9588b46d2753ce18b8a523c35cbe3791e4f8d72787099cb7271164fcfc70a5d66d5)))
(br 75
(br 93 (k 7 12 0x27e4fa4685c348fa6693b8c93ad42253e49d1d38566264b186b544c4ad475aadd1c66a8a521c9b32cb393a622241b61aa5214b570b2452a3a26ccb93b3c324b5294cf2c52a4586499e70c7c2331f649c2a738cb1a8a71c1e1a2042256a4c94252b8ca73eccf385f2c3) (br 79 (k 3 6 0x8b284ad6b966d5) (br 106 (k 5 12 0x184b14048b86a42d749ce145c22dae6316d6bab216a8a0d3275642d5153626b012529ac1dc2b3) (br 107 (k 6 11 0x25a950a8a026d86cfc4ad9c46c674acad2127e338c986a426310d649968b0e32ae7eb7844b0cc99786538cdeb3) (k 7 15 0x8dc4cb30da45885b8d2b2452944c8759c9c47a2623d164ad012252a2548b4da0e405662026d13c479366328448491404a10f8628da54485012853646a2c46acdc6c30e323d662c458a2c4da26f92cd865bb843852a45966dd04dbe5868b89e234714592d22d2a5987f4bd1f8988b12b3f4ad172ce4ecb)))))
(br 93
(br 134
(br 112 (k 6 13 0x1f6ba53a4b2f48d0b1164be4a5387f1e4852bab49b5321b4b4a6522d508b495aa2490ab11664fa844bd0b46f16244594c89922cdac930c29cb3488da32cc3509aa1f48b30d62dd) (br 97 (k 6 12 0x4bc5ed369a96eb504fd22b4a430746d2a2dcda47d1b41d6ac90bfcfc4f2332f83a368f8c94a54edd20ecf) (br 157 (br 72 (k 5 7 0x952fc53e3253cbf9aa94859531dd36d527ebf9535fe3e2651997b2c2fd925893edd) (br 67 (k 5 9 0xa8a0290a944da6ac937492932b113642d356a88b2cc954d5926ead42559e5a9c6ad) (br 62 (k 4 8 0x10ab1264215628090290b545895acf162dd) (k 7 15 0xb50ad3693d5ad645a90a56d144850b3c8da2484fd4d3d1ddaa719534f477658994959ea51326a88b27d6a5690426cb79286ea24852b4a12556a355162954e4b0da22c7f4f56a4292a56899284ad254850feb5aca8a2463fa6a85a32d523264b8c45b2c92b3d4a5f18151501528ea6e8a721525265aa56954528772425aa9daa5f89fa6d1f42d962c4c9254bf678b12d5ba73)))) (k 4 9 0x13291a369aa3285b24e323e858b14d65ecb))))
(br 124
(k 7 15 0x91264ab18140a221f67f29c6f48a02ad12aa11594055aa513e1e48e95b811b5025f555888e2c514abf05e4b392a335d13240912168db3d10a44c754d62b84a29424f9621cd3d5f56138d4a9491138d298e80e745132e39e92faea952970b2c0a771902a2a36956198a0f22158b5d1c640a372d4f5364ec655f438cda32d1436c6c24c9b2168a13701564bf71cf54ac912d4a9275852917f1b56992cf)
(br 144
(k 6 14 0x36a9a0e68b2cd4ac91f49494255b74193454a4e3938cb2ad4a5f9866e9c22fd664fad4beb4a495794cd4a648a55a84c90a5aacca732e164c49fc760ed5)
(br 89
(k 7 14 0x41d0b48c29292c0442ac5aa53d2526427daa64bed022d4aabed19948b5284ad20256b55c72713e38c9da5f571ba56d148292a6e95a790992b5aa629b537310d506ec54dc744a66293a3a314c9408bf71a44488e25891d23a939275ac04a2ad3312c5aa0da26a3ad52b43cb15025647da0ed52fc7da0e93b25c6a51734bce348e024a53152d274fe16e1)
(br 79 (br 164 (k 5 10 0x529054cb544892a4c942cb33c26daa65ac42c2a2a458a58942dd0a56a9e43564eb5) (br 169 (k 5 12 0x32e633f062997114b5059fc7d5752c98a96fb20a7099f1b0dd1ae3ecb8e1b999e4a59727) (br 174 (k 5 10 0x94a168dcec4edba6acc482a3e53d01494dd6a99e4a597270489173f1a499629431d216e1) (br 179 (k 4 7 0x992d4709970b0b54167f1f23afb48d1b) (br 184 (k 6 11 0x11d23a4fe62a5a364d51b9d85acd64ed523e85a36e11354ed056a9c694b2c22d2552962cf0c52863a989c2dd) (br 189 (k 5 10 0x6e8f25096b351b4951356a9c25f996678fc2446d62848cd5aa67a0493a3b05) (k 7 15 0x1cd2938c92a3b1b23aafa4e7190b709c1285ba67a041e44058a916a898b552938d96679c228a5e5aa916e94220ed53156b3516a6e9969527eafa0e538949b4954d71a4946d2d840b1452b5495264b1a28d537495284f2286d25ae649893f46e3a0fb2d66ad533c6aa52cb9391149d1b42dc38f06d3ed8a828916e9055892a50898a3a708d54a51b48b14a19a8f249d6b85))))))) (k 6 14 0x81314b5284408ea2dcab629425ab74236a530c912dc8d922a12d4da4d8c325e3f9229b136b7285ba96b24a28ae949c697b2c14d5acf))))))
(br 141
(br 95 (k 4 5 0x2c4612846ba7c70892b8586f9) (br 79 (k 4 5 0xe11136aa9d270b186a0ad7) (k 7 15 0x22682b0cd50dd3258622dab0d0c33561b1708ba1a7f224e31628b1cd864d52b6284965686a2e7f22d1e9524c193132263fa954535cdd8692a62a9c4589545d8aab09b5852b5752d6186708b19ef2c7a2e17a3dc62c52d434ad64889b254ef9)))
(br 153
(k 7 15 0x9aabea2b0cd73844fd355b55f234b71fd869d847e568b1fd6319d3f70a54659ae4ac6761ac72727e338d708f47d2f659c66bc9ce108d83a02c345c844d473ac95f42dae30cd529d0b32d4a116a724cbf708cb58e4f1715615a509325296ec32adc65384aabac32b4a524ca7648b74ecc523596f9)
(br 147
(br 89 (br 79 (k 2 3 0x8f3750b) (k 7 15 0xd697a7ed532cc5194ce719ae5f0a56a9c26e8d56b986628a535cc3314f9718a5d26526f0a5a5871e1ef615c9338ec638c9129471384c5374d518a82c2ccb45a3c2448f264ce6e9966a867528676189342d0e2948730cde6b93c1265f338ae27929378e322c7092246b14dd32d1e5b)) (k 7 15 0xe137448b2cd7089458fec30e63388fd146199753050cd54d619aee3355172b0d738cd595cfc5156154d296589aa524cb2dc6709ba4fc89a5288a2d8608964a54a1295ae32c936ac84459013ed864993f32edfade719268b65c5c0fe2ba2c4f1cc3ca5a8f2dc4fd364c99d86498478ce39b0c52936438e7530c336d15921326293f4ab0c9370be44fc8b80a0a11e94b5d6e9f))
(br 69 (br 171 (k 6 12 0x1113ec7f63d5f0fc88aa66f27d2f1862fabe4ee5fab1016ba2270cb46b9c63ed7f3fb062cc9f2de173f) (br 177 (k 6 12 0x29e2f93e838feafc4d3b25e9a92f46a7ad71569796e3f93e27cab2dc7ec4b8497a7a9db0c2dc7f618b370886c7c1fd1a88c5d2f6ba173f) (br 183 (k 6 10 0xd5374b332cc913e6596ed71ae6596ea51ae5b9921f9134ecd7326e6e122e9d90d97b0c32c9f2de762dcc970871c7cb34bc71c1d8657d4b41d3b4bdaf3f) (br 189 (k 5 10 0x64997132bea7afe97b5c978d5326ba1fae6e10fe53dc6c3061c1cfb48dc65893b60cfe8fa173f) (br 195 (k 6 10 0x234b732c3ee9e38d1e3fc4c559ba5ba2264b8423e9e9da5e8bb0caf91ebfb5c324d51fd1f32e7660d1f1fd862dcc9355c20fe8d445af3f) (k 8 15 0x9f1bd2f22e35d3b44ce130e9e354b7374c530ebe5cc939793c1ace324d0ba7a0e42c93af93e9799c494869572bafb1e30e2e4ee5e7f2be83a5e4ed1741d2f3f849d3d0757d2f33cb45ac5ba6b4f5b471ad75952d864a4ab2cce3324d57091f2accb0e347ed7074bd2b52dae2a67dc7e763249f2de173f0e130cd7afafe2be4f4ee5e57c6f4bcce0ceacb0c5593e5b9926ab842babe5ae0e97a56a5b5c6b9ab3b1c252c2e7fab13e37a5e8386bd9c6f1875f186afcbc7098649d3c9e1274f18649cbd5f27cce63d174bcfe1cd0d54c6b93ee30e3599566196e571f7bf1fc97a47831c6709af1f42e7f93)))))) (k 6 10 0x9b2b4ab244e123426ca52848d86a2e6d18c3ec86a6d8630cd7658cb30d6e95056cf461234398b6b7445ae5598a9f)))))))))))))
(br 99
(br 144
(br 106 (k 5 8 0x2cdc2bb2bccf0b32bcbd93a6250d274d63b010b32f44ad6650906af679232cccf50e0313) (br 134 (k 7 14 0x8f38545474cf0b92a63a4fd574bd3d51d514a5c32b1c69e99e534cf97cec67a5737057cfd1d719262fd7638d2e30caf2e52b67c6c67a8a22cd18e85f96e5e916e32ed2913ad170c8c5a8b7a5d232ccaf949472de9717cc796f23719674ad6d50d9f13) (br 142 (k 7 14 0x4491e5f885594950a451644b2a6a54a84fa2dc67aa5722a4814d5870107f2a6027cc5c9aaaa4d6c23ba565bd177193548d9f1304f543999f6b913299aa4d1889f294894952fb8b8552dc3e95ea92da54ae4bd8096d25668a8b29594e333e269d) (k 8 15 0x7dc5c9392744c4445c105f260a46a685649d5f3571848adb35252a3aa292d3512224d126ee396c4c2daf93253f48c49d614ccbf7cd766a5167a44e5b0117211261bed27386323862e2a4c122f2349492b3c91a629299e892629199f2d898c34d5251319aa4ab916a918fb32e6a256af2d4c392c9ca6871a8f315352333e6b13808e15daf45ca8a709134049d9c24b976b59682e9730146d3b44c5ca8a89af64a9d))))
(br 150
(br 147
(br 128
(br 136 (k 6 14 0x2a49d29eaea824cab426545569c31d135204952b485275164d49dbc88ba08912a52b54d32c515e629c264c944c50554cf91f3355155ac307f43986578f92cc89e752223d232cd2aa29c2b5) (br 130 (k 5 10 0x1415e5455b54f4dd3f3e454d82bb92f5999e98c4c54e569ba9e6592b6297b25) (k 6 15 0x57a9e2f59f4116aa4b24e1182bb98a67ca418ba16099f35182b499f2f04b99e9fa55452147ca7f355689aab5827096b204b74d57a1327daccc133d8b1d29632cfba48cb38d43274f92873f8ec8d25)))
(br 137 (k 8 15 0x20b831f76f14f4bd626b15a479822f92e98a467f24a68aa69aa249a92eae8c55264a8ca0a932a69595e70a74a8abac1af28da96bda56cf1f6a58b32c49d28c1ae9e68ad4ad6084e95b854492e4dd4329eb7b469b89d3547f24ef68b1ac6ab2c4795e576ff4ba68609124ba7c7ddbc52d83aea877fbb8cb5264652d9f291a28b9027097a45e2248cb79496f9291b52c458d68dca56f568bd9968d92e91ca56ae3) (br 130 (k 5 11 0x1534c52b0a0cacbb3eccba38d14be7a54ea3252567ca6f1b2531d) (br 136 (br 142 (k 2 3 0x5698ae3) (br 90 (k 4 7 0x2cd434dccb5bcbb26f29) (k 7 15 0x26e41b8d2922e4ca44254da4c8cf41b0c4c5c694abc22d5a4993e4c9665d8aa54837d3ca7de49945d22256b691f4f20d4145d5e53c9945cd1215c2c528a26579505173458a2655e345c29d0cf54d3fa3af245ea325))) (k 6 12 0x1252b4177595adf2a3a6a949293e4a3cacd58cbed234742d52546dc615a8e9ab2913f52e5292b1461cf430e9eb7aae9fb8df717)))))
(k 8 14 0x464c32b54915b374949d474b50e34de624dd2b619c226b378e96b1112b2fc5497e5797ae32edc225ee32eccf5dd234de7625c5495e58e2e97b8ccf0854e4a967cdc71aed870d29217c879584bb8c4bd6c830cf9ba3c58cad8627ae33052b57c143152952c62a6b3755e3aa388f51c5f4f46f4a4bb0be4d66ea3b3d864c408ec354b6eaea975757bec608e3ad897a8a524a4d78eec125c56d869dac635926cf979296bd8fbb8a5b5ecf5dcc14c66f13))
(br 153
(br 141 (k 7 12 0x4755d4f5352d49591e182c5292a926e95a7b455c89fb8c8323cac9632b6192b272c55b4a2a6ea98ea770545c4fe4a45d1923a5cc15259b937b388ec1517adbe4adabebbace15305234c52f5255c80f6afd7b1f674dc63d5e4dd35b1d7e3a35662fb) (k 7 15 0x60a635d4ac9ba8a92be4476d6678f6a597630c98abca38b4975915ee3a4e64acf9594b5ec8ca4b2ba78c11f29592e60a74a3ac4bb7d91d65c1453df298853d43ae8a94168af9224719f66594f2be569ab063a91c04254754ea8a2934562a6a3164a17254caccb828a5a474f15e2f9124bcad4312e5ca46cb5ac4465a8695a2317))
(br 156
(br 141 (br 134 (k 4 9 0x89b3c89d1cbf0b52f5869da268eb8c5faed3d) (br 124 (k 6 15 0xa92ac5f1a4af4962670b151728a61d5492af46297667862beeb69491a5ec74524fa9291355525ae84a4cf89a4aaad750a46a3b351473162692a92ada6e44d3b21c9130d1d7197f05) (k 7 15 0x28a2b6b2ac75f48c67cdd278ea32c515f49d298ea628cb54929aab502f58a9aae6b226a9eae68a1419f99e60b14a98e9374ae4e9dc15170c59a851d824b99f35949aa126358de519867db3c9782a6251d3159e4a38d2933d774de3b13))) (k 7 15 0xd526acd9964e8af6ac4c33e27254c45acbd4959b3ee26f907f8b82d6276d2275d35432d2b60a7ebd9a83ea56b6b149d3568a4ac97b567a1fc539285ecd53d91c045db36cba6e6596ba7b26bdaa69d93d958fb29ebdb36659594d5f695c04659f657d1c18af94d5f6cd9972933e270524a6a9f633d3d4ae0b19129354bb7d93d33e0b1d))
(br 159
(br 141 (br 125 (k 5 13 0x11126a575352a55f450b6cd60a95a229491a9e9055ea4ac31474f64a2c53d51e0a94c9d31) (k 7 15 0x9aa8ab91374f5257190695b0c54c74a4cec5d99ea3a5327046952c3244a2b851d718549228eb8cee1868eb8d3d418e34f57e187514f4cf9bc341868eb8e1a929274366e98be492a1b172a29e91d9589ecdd06b391d2bd7f11)) (k 7 12 0x18b01196d50fe71c94f906152b53d3aa4d74506b2a794f57ed6a1d14a794fb5a2ec180c7410665a9b4562a5617295966a3ad64a28b018ec4417d4b2d67720e6e2ce9e6ad3d20288e0ccf51e56545f705))
(br 162
(br 141 (br 134 (k 6 13 0x15b48c51cc91c2afcbd1d495357c95757d254ba46e32465acf4bb172618b930d1e359c61a3354be26cf) (br 136 (k 4 9 0x569a25a93a9eb155d2cac6a7b1d09d67ad305) (br 130 (k 6 13 0x5fc8f4bd5f18689a3b5b07da455a5e9a2589725f55d1751d28e752e3652c5515493acf0d1678932fd62c1097a529ab8d61346265f8cf9baaa2fcd18ca92f9) (br 124 (k 6 13 0x2755e1e46d5b4a927465474d1899130bf4991e5493aaf38632c513a8ea4abd1a25fa4a2275d4a4bb9a97ab5) (k 6 15 0x2ce7b25cbb38e6a91d6d6518267c4c9383465e4fb151d33c62a6aa399f5b25e27294f53118a93a272518a6a89a8b16099ec525d253562719))))) (br 136 (k 5 12 0x56a9a5493a4c96a4d68268b1422e2665a6f051714e96aa8a92aec94c1adf1d) (k 7 15 0x15d536965749d534d6cd94d7d996c526267b545469a59a6267c9432ca6cad8a6a9f719060953136284dd8ab6c653a2744ede53d2464a2967dca4bd4956af92469da571d07d628c5b68c5568f93053a4c49d6a8a4a6ea1a56bbacd690915697262952cf0a234aaa4eb046094f62be63a92c04a9a561662cdf298c04a9a6b5114b7ca632915a51e96bda56cf898959f3012ec95adecf4a63b05)))
(br 165 (br 141 (k 7 15 0x1054c5253550d324899224fb22b6aca496be868b9a89c291a74544a4ab6a8d060a6a8bb8693531622988cf2ee3aa903852771a3c70a7d5f4bd2e435134a51144859d2751e267d977352265f9f6aaca5111c6adb1aa4a8294ad3251254bdc65dc35f291ad427ccf8997a252fb44e3a9e85c95e61ab72b26a67a3b134de0ac1) (k 7 15 0x11140489c152535492a52535514a53d8290588a7428f253562644e026cd2545df2918b325d4d5444bca480a7aa8c960a5347cad2ae976a3a033549622b517a25d115353133d835e489a5f5182a468b9aaa90f90b333ebaa980a529ec7419e5e8fa61ad62f5f7018e88ebecf98b86793b055545eadaaec05494c4ae861d749d2b60b2926294d3626c1)) (br 168 (k 8 14 0x38c932ed112f471a7695a6a679770d056be4a9899768ba225eb149d9867da3260a633d22698c94d526e47ace4d525afa5e4bcc127d9f33c67b0e2625eabad267c4d5e304af25f139dc148996b16afb7ca2e29ac58885aab602304b55e8b51135aa2e7da334d1f68d08d62a74bd92919494b50b95ea4b0146e7a4ec9da3661cdc13af95763292bec45b3633e362e29adfd6f7dc4c479357d8f9b5d3c29a9ead4bb2750ecb8287348c57a4698a6a48c05192a657c15ab27) (br 96 (br 141 (k 6 11 0x292b2a52fb0cfa4a769bc4ca3ab64dd3b8e92751d3b94c142bac528e5699ef947467ca6268b92982cd49597e24e9bc75194c4c37da2f3d) (br 137 (k 5 8 0x35a566598b0116a4faf7295a42757b3ee524d52f5a5318092b5ed9f05) (k 6 15 0x855763a4aa9245d5348d49aa96a575696291d94a622bb1d48e6b010c528695a7aa4c063afb020e7a9bb15f25ec642be529e9866793b4f497c0495b3e3b05))) (br 90 (k 7 14 0x44c2ce7a89a6a4d5694f64701091cd4c589ca48995d4960294be4a092e94a9a4ad693453d92c1451e4a9aa53112d211e7db0caf38513ad8e34a55b2fc94bed375545da4f25435f23ed274ee461c28993eafa5e9714754d3b56e4a44d494953b94aaa38c59e269bd6d653ec7dca4bb9aa2286be6bb1b) (k 8 15 0x2e68f053551d1498ec04e31a25e91a4d5274ee0a6a91323c30e828caaaa4b8cbb8687db3cbb8ec6c223018285999e7cc063a6a9252b45c92294c1482c7494c5ca3aaaa9a6ea793d3e4c554d4f8ba82949373e54f50e3b01057a5f415352933e0a92c4c50e3a82c453a093478ee51cd57db3c7c9138ca62c51f65faec10e579869dd060aa48c549e3298a224ee1ae3051aa69bc4d3d49d1d4ed9e49d3b4452926f25475f251ce14bd3d4ba76375d)))))))))))
(br 141
(br 71
(k 0 0 0x0)
(br 90
(k 8 14 0x2e42a5215cb54bd17290afc4354add3146aa6e1ab0d27d7e71992629f282cec2f50b2a5aa9b9c7270c986a6e8286ebe5212f4a97d8a92a29a9530d2ceada4a1fe1af93edc6c3094cd4a525d2d445214f9525e8dd274ad4b4bd2fdf285b84909ba9691f51cdd11f9a8d1969bb298986eca62e12e8f93ed7514e111f59dae64ab6a4cd4c517edd4de1615ee31c624c955798664cd5172f409f5fbedc26494e68cb5f25151349c4d53e25caf5e88929c5fc2da295b5c5e962c33160ac1)
(br 96
(br 130
(br 110 (k 5 9 0x9113357986409572b2fc8e95e8994ea90a72c58657a26bd) (br 107 (k 7 14 0x56d554dc4598628b3553ace13a85a9c8325ea65751357af44d55353935a0a7c46439e2ca31b4574759e25475949124d47f15b1953849d3741b168ea7cbf85b444759e30cd18f8d19ecfc51e4e1b4892be6b2b) (k 7 15 0x9ba9c13ec529d0b52c744dd1f22ca352cec29ce64f94a51c4d270891d63e13b3992f1f57d2f1fd4ec312a5694e2b27712f2b56cfb26ea7618c35cd5b3eec629cfb4f52b5c8b1bed5e17afb4f4628d72b29e3a22d37344c3938a71f65189f53986f9147530a32f49f538772f4f961cd43994a6186b51b4461cae26256a507354ae57ecf)))
(br 124 (k 7 15 0x94d74b69f49d24e33cd13e8e14ec64093579765659e68895274bb27cbf70bec71c4d8a0af2ed8a4689d4de4ee352c74899f6ad1c65397667af4344ad0ff176192218656b8cc9578ad13756a1545708e15153a344cf8ecb415d5055e4f9a25594f1362a3b35) (br 133 (br 142 (k 6 13 0x53b8c26aa2d5d3ba4a2e99aced722e9f9a29eafc94a7e9c8a5c5d41345454e67b5b0d15f9c656d676bcc44fa829fa660ad4fb5c93314bf2aca38b8d73857a0a250a94c54d5a337) (br 144 (k 5 8 0x19e22f354fb5c6babce127b4517e47d6f2fdaedd) (k 5 15 0x27cd1047d5d5fc7f59d4e5053ed72bc8fb8423ea76bb757a62935315a319))) (br 139 (k 5 9 0x4b45594edd157244bf6294e12253b165230ca72fcc571c7521) (br 140 (k 5 8 0xe1484d14a41c55b29d7b3d24e68b14448adaf5514a65a504cf2aca70a79aa5ad162929315bb13) (k 7 15 0x62aaa9eb449ecac62cd47db745792b4bc4fdbd9e2352b384c571a5233ce115e6192e2bccf25d164a53e938cf385532b09548dc26e99ebd13d528eaa289f2fd8a54a4ed17d8224c5afaba27edecf14630d413455d5155a5298ae39aa7f1d11d555135ea8a9e91f15ee31464f95ecf9a91f2bcc330a8ea7a4f68a4f6aafb6e91d1654cd3d8ebed4b21))))))
(br 133 (br 95 (k 6 10 0x1c24e912dd3551d092d9d8f6e99e5057f4de7f0d1c2474e14fccf869dc4ca664cca76e9c262aa49f) (k 7 15 0x4ed1d27c52972939c26285ec95aa414b92652513192932d5384458ce3f8dec9315365cc6f5048b1aa7099262a6c8e4946e98ae149c9119e708852459262a6ca61925cc34ad414dd3844664227a9fc85392e61ad53149f2f89897252b545293998972c93154f1f0278fe9fb3ce1105aea4ad5314ee47d5f27d4f37)) (br 130 (k 7 14 0xaf475390ad7d8a95c8ee13354ae63e2e66e4de3a152298bf1f93b3c26d728e8af2e51d6eafc4348fd4da322d3f4d8a93b8779b89fa92a93e4bd7d84aa45bac311d549224eb144fe768e8549229ba94970be3f8de8fbe49bcfd865fb8c8e9512749ba3aa99f8af5ea1ad5) (br 136 (k 6 12 0x11d05495b378ea3e1731f86b3c56afce1058e6a4db0ce1908a74dd214365a4e97edd0e12e6423861ac925a4e9f24d5494b552c5) (br 134 (k 7 14 0x494a726caf15e5ca3e505c2bf4743757726b3f48e7617e9b95b3763f2d1365f9c7212a5c22a63ad509b568be9b9690f929553454e4914b45ec85c6316770a18f94d5b29c9b6eb0c25e9d9738b6ed73474ee35ab64bd3f0a9485865ca771f13b8fdcd362944d952b94757ecf14a57891618a2a5b1f38d372fdc228a914b66ac9) (br 125 (k 7 15 0xc523a6ea5a950cf274dd3556f315338eaa492ace9a92596a3a18ab7a66aec75524eaf42549d13ac54f89d5e9533f0a9057ab4b196b0dba7193a09522552589424eb744eab4bd6797e08cb85415468a8523a9d24e8ca3aa9628a2b74953149d2f592f90275531d678495364652a50b3d7a26dc22f5922a2c32e499a7b312531d1365c852a24a326d7a61b85bb21) (k 5 10 0x25f5359c9f0bd4b59262986a71dc495416e95a62afc6e9474d65b1f12d6194a7097e9a98ae3)))))))))
(br 110 (br 137 (k 6 10 0x2164e9fc3fd4461d1ca3dbc51ca4474ea4492616b294e90b24c9da892780a7c94a8ea2972257295454749abc1855b996651dc9aa264f1f) (br 128 (k 7 15 0x5e90e5b992d74ec8d30c9111d1cb122888534ae2468c3276d75e93164cdca69926515e3e87d5b49a8fa329a5ae2d495618caa54858eca45acc38e993450ba9d4858e9355548598a8aab08abea9a35cea469229d) (k 8 14 0x5ed142ac8b5389b93b6d58e6622d2b94a3ee1296d7098a575d257454f5c2938afade3f97f4b2823e96b2717f336b9351764ba9c7d4ccb55cc2c22d2b9485ca52a2d04a5b0e4b9469da9c94cce171d1c26b85d94699b84d785c645797261a3a5589ea931d2e4d74c52785c5c27f292ef3347dc2489865c8a1a6e95ca63a0b329e8a4a8ea5ab848ea4440a528ea9a5aae6162bd3f1438ea7f2949d311730b47e2efb))) (br 90 (k 7 15 0x384c335c4e9c655c2c85986fb1ae61a4f17187011729fa4ea285cc9d3f8f85e94ad732c5794ac9516028b9c21c72714d2f64f1f11f939b45f27d5f0823693eafd2c64abe2629c64c05f24f51f4a4d72e4c30fa47d0b5ed151383cd424507224b332d8616e6487d2757b016b89f57caf15ee347e2644caf35e2e44dc32d) (br 82 (k 7 13 0x2167345d0141c70aac85b1a8109ba9ca1399ae45c659c30b40845b2ca74e853b84c32bca1559a33d2328ba022ae7a3453b4d17685aa21970b48cf941e7b4514e4093a172a29570113aa295639c2d136593722ca7575332759e1165188d4ec2d454dd0744da31d) (br 94 (k 8 15 0x30c4656db2b85131c29892730d0b3d20e858b6b5d3b0fa1099331b289d1f29ba0f754b48570a2675262939ae96a2e7c93d80a2755101aa885b5cea1c35596d34898af204fa98a5483a263ec618fa6bc1c538fa6bc2e7b4506f2dd23718539669191ae342871adcae48cb716f134e93d215a5555021d4b755844dc64edbd6542d3da2c7417cc347dc22ad5e1c2afa28e32eccf8e9ae266d71c667abe162167199f2719ea30c371a166499eaf8993d1765b9665791a44d4219f1d4a946e322eb099428d86649af372ae0335) (k 6 12 0x689c6fb27e4fdc62aae1514859e99e5dc1ca0b72c8ad24693f283431ae67cf52b4292bb2867abf410cfa0943432669facb2b4a92ba2c2c8b94565c04809c6af94628d9f13)))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1.H3 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact use [(115, true), (122, false), (116, true), (117, false), (118, false), (129, true), (95, false), (89, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 117 = 0 := hmem (117, 0) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 130 = 0 := hmem (130, 0) (by decide)
        simp [hcell]
      · have hcell : c 96 = 1 := hmem (96, 1) (by decide)
        simp [hcell]
      · have hcell : c 90 = 0 := hmem (90, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, true), (117, false), (118, false), (129, false), (132, false), (108, false), (105, false), (102, false), (123, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 117 = 0 := hmem (117, 0) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 1 := hmem (109, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 1 := hmem (106, 1) (by decide)
        simp [hcell]
      · have hcell : c 103 = 1 := hmem (103, 1) (by decide)
        simp [hcell]
      · have hcell : c 124 = 0 := hmem (124, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, true), (117, false), (118, false), (129, false), (132, false), (108, false), (105, false), (102, false), (123, false)] hsym ((closedAll).2).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 117 = 0 := hmem (117, 0) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 1 := hmem (109, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 1 := hmem (106, 1) (by decide)
        simp [hcell]
      · have hcell : c 103 = 1 := hmem (103, 1) (by decide)
        simp [hcell]
      · have hcell : c 124 = 1 := hmem (124, 1) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1.H3 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3.main
