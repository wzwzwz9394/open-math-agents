import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H3.R1.H3` (p = 112).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3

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
    (hsym : ∀ z : ℕ, 112 < z → z ≤ 119 → c (239 - z) = c z)
    (hcl : ClosedState 112 238 (R, B)) (hR : maskOf true F = R) (hB : maskOf false F = B)
    (hr : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1)
    (hb : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0)
    (hF : ∀ q ∈ F, decide (c (q.1 + 1) = 0) = q.2) : False := by
  let f : Nat → Bool := fun x => decide (c (x + 1) = 0)
  have hs : Sym 112 238 f := by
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
  have hn : ¬ Goal 112 238 f := by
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
    ClosedState 112 238 (0x10000088000000000000000000000000000, 0x101140350000000000000000000000000000) ∧
    ClosedState 112 238 (0x20080008200000000000000000000000000, 0x840280000000000000000000000000000) ∧
    ClosedState 112 238 (0x88000c000000000000000000000000000, 0x402b0000000000000000000000000000) ∧
    ClosedState 112 238 (0x98000000000000000000000000000, 0x140300000000000000000000000000000) ∧
    ClosedState 112 238 (0xc8000000000000000000000000000, 0x140310000000000000000000000000000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (br 145
(br 105
(br 101 (k 6 11 0x242911211bd2286ad45d91362aa49589959b0427e95932c554a1a5a946cd1452ce7a998b38aa5243d6ad113f4ad0d2a53a2cca962976b9) (br 137 (k 6 11 0x13d35453cdcb8abb6f2e2a58acd5d3795ca46dabb1f33c948cfa58aaafa4fadaa4a8a9cca6af2109cacc9f6299f27) (br 131 (k 6 11 0x4aca318a668a35ab6c51b44b330ea0aeeab893a997b2ee8f211879e961a391f54d6f9cd2cb8abaa9a922a73d51d2990d1459a4268c3ca494b68a4333) (br 143 (k 6 11 0x15b36cbb4345994e16e8b11977631b6b8a5252d2b2eec622ca3c592c4e51552e56868cd9f9b61d46ddc529bb97c4590d5d9399596f4dcd666a5e4fdb6731b654a1ac3) (k 8 15 0x36c8b344971211ac7936ca32e451b466e770d11d8a633d15346565f05d1e4db9bdfca3a1e24286c6c61a2c6b36c9ccae6e8f0c12bf462bc8b298c1aaedb358e62bc731ac8bd9ac615e85c583a9773f4e50f1292ae87d98272ed5e431159fa1e8513d9fafeaba8f4b95a9c455b6a9952515638689f25edb13e68d250d5394755d4b10eb1c3e575b053976aed8e7eaba1ea389ccbd8755c3751c87a8f77272a2a2aa3abc2ed392449f6d9464565f27ad8a3cfd0f24e99a1f5bc59474854b36c87a96aba4e6dd6efeb3)))))
(br 147
(br 137 (k 6 12 0xa6e357752c1aaa9b6cb39ca5f5b272b1e0d79145b895b6aeaa335815a6c65c49bd4d219cca458e52b1252bd939ada96cf) (br 101 (br 148 (k 5 12 0x5897654a42c52e4434b1162a9484db242b348976b52424ca96dd2e2b193fa3b3539) (br 138 (k 5 11 0x99afea3a7ea9a36a2d255b2a64eafa5a68b4f0cf9089f689b737) (k 7 15 0xa2d2cbf2b6549b658d0f2d59a5165e9ca42242b327cbb29445d3f66a426daa71abcb1456d7962ac45a9829ca42515394871a56d39bcb3c908b8b2b2162875535624359f470cf69c54e543f163b0944875369298a6e344b369c87a99b653e420a29735ba4c3e2f33))) (br 71 (k 4 7 0x28e5ae9e2748b33ee6b34dd1b) (br 155 (k 5 9 0x67a2c7b06b5ce42314cf86aec86d6d1b16e354b12e576459464549c93b5b4cd7e2fd152ed06db) (k 8 15 0x2c68ec1a2d5728f4b5ac514d5a39474c652bb46c5dc548ab6c99a624c5524a8c562c4e95ed5d55316d94651467ce547534a29aa678b530569be9ba33ebaa6d24ae8daa69bb3116a6899e62c35675b03ab068bb151533d6b4cc33d83a4ae2a9a2e86d6c4858a8a9ed660bf4c99eb8acc5f953551664a952834c4629aa67c34524d533d6686d6d768ddcc43576484a15f50f0953771667a2c5197eb8aa686a5f5b19e5556394a674b1455a62aaddad6628a9099b2956c59ccdb74f)))))
(br 98
(br 189
(k 7 15 0x54c7458a2e5ca1a3b9532b25686d6c86a2f07272bf05f2e4a99e90d4ad1f9788b1832b41e4222c7b0a92ca3f39132910bead9d57e0ea8b30562b30b345d0d2a67a41d0d438992a5174357e13e449524ad428b0c4af23ac190aec9bab71b272b7ad2aba8aa589f4766690b0e4dd07b188f41d1f52c83c851613f3762d7f2cc59c7e7e2fe36db31a4af4654eeea5a3e126c1ade8b166af3064313)
(br 203
(k 7 12 0x659771552d3943c8aa722a52b36c9ec850dba9548bac6a3a3a27c5920466a44a13462a3467225eb8acccd2a4d125666c5e1e9d0b15490e90a2e29699d3d6325673598b19aab3498bf484a945c875da26c11213bb1ea9a1a21ecb58cbb2fe2e688a4a9b374bdb71b)
(br 182
(k 7 14 0xcd45c52522cc982b4c54a4ad22c5b6689636354799a1b45292a3a3b4b0c12a67a43a5e66c3c3699a4e87a46937354abca65636c93615a255caacdcb9356933921a14c9baa694a7a7f5c45268ab0a1a95a5387139508b1d2b22b4e6486a7a54dd516152b32568eb0cbb5781eb2c5caecb360c8465ae6868a4b6c9f1d54d434b1c5e6e346b71b)
(br 166
(k 0 0 0x0)
(br 217
(br 196 (k 6 11 0x58e668799a8ac5c4f59d4bd639ca2b2b165585159ea3a32d9b21242d12370d09d3353d476729988aa2d2f90a36db) (k 7 15 0x5ccad4b11f8a93f27e8aa593f665874ad759091d9ca66db46c4850d2a54e1dafeb990658d159589913aa93057e4363ebb0c1264a92c54e2ec7b4acdb4190f2c457983215cacc46db633454cf51d9090f959338ba1acb27a8e9b117e4313))
(br 224
(k 7 14 0x133b2a7b49122608da548915c50f668b2d271a4a4b5d25999ea1b451623352254983750a99e8bb4ae1a595794f5338e8c2cad0f66c845c575a4949bc8b1ac9122c6531514543d8d4eb7a2367a2933746cd58ece443eea6354722e68c3d0da28d1475494ae722848d50459976af27a86dd4c190949224c12c5293462a45d7f5cc4f5558bcde3789)
(br 231
(br 196 (k 6 14 0x54d594bd4127ac691a94dd4a0da49badf3958c5bd6b5867aaaaeabed2c94a92485499cd1430d9abea7a8eccc9592b65917619770f196b9a6f1b1172cd5547d2b4898236da315) (br 137 (k 4 7 0xc3a8a8b2bcc127a67b0694ce51f) (k 7 15 0x53972a4d2c8fdacbf9732b11d4f4b1598b1548cd4f51d90a2e9592f4861acb0a75269641ad619a58aa4b354c8711a8ec85171530d65a4ccfb16b1ae69bc6cb48fe2748d435223a899d3d074fa3a486564753d9cb6c5a539a4891448b236972609395488dc746d4f64286aec5997e5296a9ca3a879761769945d2921d524e5215c962c3)))
(br 210
(br 91 (k 5 13 0x14b4ac4762a2aa4fcfe8aa588b90a72db272a2a968fc4c9310f4c962c31b694c6ca593248582bb) (br 63 (k 5 12 0x6da422f90ebba1acb1968ba6f1b21a931168d982b1aec204995494a5d9215c962c308b3064313) (br 49 (k 6 15 0x1214ad1719a9ca4258aa50d13d4853e2fd525157186aec62ca9dcd3758d971b08d1d4992454e438a9265164799613aa95f8915dd2e58b6c52d33be97d2bcbe474c13a89d87acc8e9753064313) (k 8 14 0xa5ad74f5cd07106bfcac669622596341cbe2e4b143b2d1b2de59c4c2e499538b090aa74cd3e5f96658b6c43921454c1a78875788ab6ec6bb09d485665d99a2648921d525c962c3121489a2588c12d45aaa67a2d515236fa4dc9bc6cd5242b98e9212a4b55f61a5149bc6d1509fa2aae369228b0d12a5165f4e832aa4b92d443d5258b0cdb66975304cd1269499f3947e262b11733c87a4a529c83a9957d28b69554b5548b360889acd1b36da243d7d33572226cd235625cd074acb18be43b2d1b44c489822fd52bb10e8b962db30c8e0f))))
(br 91 (k 4 5 0x599766327244972752428aa3729) (br 49 (k 5 11 0x1211164f9525fa4286aec5c9824eacc65967130b12fc972a8b1459394eb6c8bae645e6f1b) (br 63 (k 5 7 0x5246dd4ccf22717272a5a1f2b23a60aea8dc850d) (br 7 (k 6 11 0xbb8b8b16790f4910f5912b4390f4862eb8aa46695346d0e67ce4515759097d8aa668d939454ab29272b921a304af58cb159a368988744d962a4b12e58618658ca51b2368745db647) (k 7 15 0x16315e45ac660962b346c59c4c95a4286a2eb1aec2955258972c32728a88b90a36db03362e91344b11457121e921771721eb26548da1c87a431723a4edc55233490a56a9a368719acf9c8bec553346c90a728a9565233495ce5722b)))))))))))))
(br 91
(br 196 (k 5 11 0x2571551c8f9764546eaeca3710db54d2b51cbb9c8bb90a368a9d46da56226af5d6428aa3729) (k 8 15 0xdb2ec5dce5452934b25668c3c619b6a597660c8430d479bab71b18630d7e24d0621f5b5cd6622a58b0e5624d2f2c62617c7362d6328d138f8c1354dd5ddec959766da3617694a8e51d7f375ccb30be39b16b1c7c2c5868f9772b23f13bdf046d8b31fce6bb8b32fa3657a262bd464750f454959068aca4b1618dd5d8db2ec5da732b52d0d29660977212430f46f2fb3113959b6435768d836eaa86cdd732cc8acad1317e1cdb64994689c7cbbbde94335b651da2a48d136ccd8a9394368a526964aca7a565dca53d908609aab330cbb878bf4a6376d))
(br 189 (k 6 11 0xa3ccc6d89d68ce468c848fb34669b7150c32cd3a3f9262cd622c49346e8e0bf4aeaab92cc4a566d51aaadc35760db50cdd4941d5b62c83ab6b39985f94659b6d2b0dbbbac6c5cfcc1a2f3343e3ea9) (br 84 (br 159 (k 0 0 0x0) (br 203 (k 6 11 0x16351d1d29295ce48ba570f14e2c4bb356ea2c4bb60c845550d659765f90e61c6c5892651a8e509764e52122661b0566aaa1a43e3f6d) (br 210 (k 6 11 0x1712c45890d438872972a3aa2f3d10d90a37291174a56633595476633327266a1f1f0bb354b14a483ccd664a547c5aaa4cd178fa1b6d) (br 217 (k 6 12 0x2cc46ae24393ea727a9ca62b7acabb21e90ac44352bc1ae3472428dca49ca2f1f2a68ba43330b39e97658a3e9489bcad5d34672908a141d8b47e676d) (k 8 15 0x21d174a51f16665a3e7518289166868a5609176aaec94ac421d768f8bbb8a52182bb3a94555c6d2928bccc99c6d3a23f1721c66ca5622b2564af2a2ed1fb893346e5230cbf4390f8b9fca3a3e5d4c1908cb28cbb47e1e2ec8fb6e660beb1a52cb8d98c5192658a52a38bf3048930c932ed424cca72662b2c4234a55c9aabb51d290db52d8b99a8e9498d664a547aaa1a4e50f8fdb443d334e843e7b8321e4993f7121d4e4ad1721d622cd315550d5d92b5c5178f92b46cc35c68e554bac85634cd1b9491b32cb14a4bb0d54ad395da52a3acc90a665892b94e2d554349ca1f1fb6f3c45e6660c875c54e4cd62434d52e57660d7145e3e21a95e0d1b30d71a39214cd1b948932c52951c484f21e91abeacc46e5299a8e4acc15da85554344ae7287c7edbc1))))) (k 6 9 0x99a1eb92c4599265f962d128e8fa1e95b3435656688b355693391622e4b12457646d3947667211765f91f6694b15)))))))
(br 141
(br 93
(br 110
(k 6 9 0x5898250c8446a6a93c5c988f2388d21ac7d2f25947d6244942950934e96a5289320a835cc6b26c99cdd422fd72c7)
(br 96
(br 79 (k 5 7 0x49c50cad5b13a5c92acb08e558f298942a7137999966b) (br 139 (k 5 8 0x13d95a54b925629b14628c595d6ca9a66bf18a54a4ecb) (k 6 15 0x262a2d24439594a8b72550f4ce7a58cac6296e1fcb74ac8430caf90a6a2e4c52c6561f49d06a9b47dc893a1891295242b93163e23e87106992dd4e24cb16583fa42834cd7ea9)))
(br 106
(k 7 13 0x629ec9525653ab64a936a927e56d524d92a6d12a1368fa1c8d25552a510d54a73311523d97e7913a434c51378698a98da55229d1fae831c911fd36a9294c59ca2424e755444a97e7e245124e54ab9112b1)
(br 92 (br 173 (k 4 7 0x6990661c34a598a6597ea913761d8665a549f) (k 7 15 0x18a86c8487254bf242a28a5cac8bcdcb8aaa8354d332e2b5a66a9dcea223e9bb6c77435a65551f4de6a5ccd354e4e2672b2a299a3b37afcfc20cc34ce7e1a73f8f8d347d362954e2948965ddc5f875294a13c8bf4889cd7c4dcbe50c9d6a23446a44854e45c63e6297366d378694ab50f652a86a224e9ac7d0d58549ae93f45d3547ca8c348b8da2f9518687b6d0aca34f61ed868b4d)) (br 88 (k 5 11 0x9eb2e628faa435b1c9f36cbf2844c88d1ad1295) (br 84 (br 98 (k 6 13 0xa52b6b6a6e4194e4d890a94996591f29ccb4dc2e32c670521e2667b5b4918f869d6d4e1dca720d2195a1ca6ada4e834a0c9f9b94e2428395b6c1eca541a66bf) (br 95 (k 0 0 0x0) (br 109 (k 2 3 0x9ba3ea7) (k 6 15 0x2b6a4afe4aee61267a8fa6e63a428295b5257f485055ccc719a6c5448d61a3e4da5456d0e5b93ea70f21992acb)))) (k 7 15 0x16b314542b9b47b2546597e2d5154858a990da4c8c529cf69d22a3d8d34c9e4658996294e8918a3157e4c92aa50434a282a2f371c4953bab61b6d38f8c74d94e5f848d153909986ad49d4545167e52c858aa1)))))))
(br 97
(br 135
(k 6 12 0x315330accf46ed2d3318a58aa36b9592ba98ab5c5059a94b4ae431f05c9624e98b2b68d8b8f862c7cb929862cad376712162ac62c4c5959354c52b999674868ecb)
(br 88 (k 6 11 0x4dcfe9fa8e2d6b6998b927f211733331cb236c90964c71791323c54b2c9b1e8b9116639532918e3f116632ac972b) (br 142 (k 4 6 0x9d10ea692120d2f4cb1515) (br 149 (k 6 10 0xc1374c72d45c99b290cb23d3b33182485335c99a5ac7c5a94a669831511f4cd7212ab94e9ba0971f60a2a7f22e5a53f4c4b4a4266944ada6281295520767744ccb23c2f14a834c8a6a7eb548572c5) (br 51 (k 5 11 0x90b1529454dd0c59baa24fd35ada5299a2b391728adc44566e65d8c9b89f94aa6b15155f99747) (br 163 (k 5 8 0x19aa92050d31c4cd6954a1a47cbf90a6e23eb93358e83) (br 170 (k 5 10 0xc5454c13744e95352535455172da3ea7b21629ba4558283) (br 184 (k 4 8 0x11f0dd2d63eadaa3394a515) (k 7 15 0x22b3747c0ca50aa5214558a6e86ea74c14559a274c55c89d15d1527e9a9b690b14c1374b941841552c5374b5112b9304421965f8fe5c96a4c58a44aa45c96adb1516299a5ac345cb1c5e27515142c5374b518a44ae4c11e89d4542a521828c694902c5374b5156b924282b049739)))))))))
(br 105
(br 138 (k 5 8 0x2849eb0443b145a942cd0b59796e132a4cf4d62d4f2314af2dc4fad59ad119a5a98adb) (br 98 (k 7 14 0x4fca53045391d2664213e26122a723d1d0c1539364bcac59d2f49e571343890a7a6d21e9d828416729343d2b21d9aa911343c9b5389c9d46714e83475264686d2a49d52b449aa629ea9a1526893a6696b5b16b5147e724f4d18ec341b51d4c54e29d2edb226322be942cd414db21c99ab713548ada6c714dc8f183135a8548d238902509b42190aadb054e24426e0a8990ea9224899a54a44c89a6d5e9f) (br 143 (k 6 10 0x43d2b4e4a90a59c959908db548a936d3ab91524fd72d52624b93a4fc975cb344989894aa714aa126d224861eb519f62d2744d5249c4cce462d3756d273ad1c93b172b43da2c1) (br 148 (k 6 13 0x2449f272aa93f5b053a929fd348d2756a6a9514857227e4ba62ada9d9b2b1726a99a2b72b27d6b13172cb) (br 153 (br 73 (k 4 5 0x18b0bf372bd5b0be5590ecb) (k 6 15 0x2625282f2449f0ec9592d82a732c539feab2bc284db53ae429db66b09a85aa7608a75c9967513e6d9fc2a5216095e29d6a6a97289)) (k 7 14 0x30432c893aa728e90687b44a90e64da7c4fa8a5aa1e4e4a94854518252a7c8343d4e36c6090687a9cd61b47b25ca513ec1534ea28a4eb45354850d36cfe152c121e33ad460c85133d02bcea4fa1f3d538b7418a3a9d1e29d361a29fa6a90a1a4fcf59693))))))
(br 109
(br 138 (k 6 9 0x2fc2454e5f96e44b145248162ac494afa2d5323c9022c695d248158b342fd5347e4e6295347d6ed1) (k 8 15 0x6696e6596aa72528f96a930a92d4a63fa8ac50a927d7250996588b5575a262854b14b10c599a3ed12665594e58b56d247c8faa7334f6ee8915e63845e5693a8a9bb14af97e9ba2f331879597eb3a972916a68c7e9a7b2528f865ce51d17e5b94e83c1983d98cb2e4b72fd2b27aa89122fa9c20eef1f256b1b9aa60c55398e658a757cae673f26610c6323c7729c8395855526a93449f2aca7658bbd9d5f2be7fb0ebfcad2f89a5c4bd9aa28cd4e63e2576354e52335632dd359e89ea3b8965c9cd7e6731))
(br 101
(br 138 (k 6 9 0x2c4a716298a549588322eab1716249d829f182266915a93e5291213e934cd62c714e5889358d5318c83bd8b12fccd4be4ed1) (k 8 14 0x19322db327c9ad4d630a94d5826e96d4d6b64d67e304bf2d54f3d2f69aada4ad0f1ba5cd542a47f609126ea3caa9aea22a35343d63ad93760db34f49bd8d2b13353a3ac468922669725892b5855b44ebe234c5954471c6a2304b12e66a23c4b6cd772cf1311c5894e7d2278b548afaa663330a9484612e423e5648ad5122d4b94b8cd2be93ad6622acb12d5bb291124c8da25cada74995c8b52648b6088d55448b053f224974f86d25c24b0499538c120a24c712459a5110560a7e989a489a0a14505669d466a4282a268110560a624ba65520cab4a0a1e96ac14c44867ab6a9a2ea248d58854982909942910e8b8ea3d152909444c90e2e89990963691515d49ca67695498290c144891258a354ac5))
(br 137
(br 69
(k 6 12 0xc52bcb7354c72fccd3742fca717e3d12e722c62a912c5374b14a52233814eb76749d372ce9ba9d3e4be3a93)
(br 65
(k 6 12 0x97ab6c51fca71124bca463c7cdd1a2668b718d825384dd2f62982af2785292e44b14b7266a9ab693b053e2dcee434955f8449a34d1335092a4e93ec125cdd26eb72fd8e93)
(br 61
(k 7 12 0x1b4b54f90eb6c527449d37629fcd18ea344d58e9374f53ea747cbf0579667233a3a2a5220d647b14dd2dcbf2785bce45b8ee9118a68c74314eaa7b39372bea696782ccc5366eadafe82cf52949d3e93)
(br 57 (k 4 8 0x97294dd12754d1d688c125d3e4aa1a93) (br 53 (k 5 7 0x1a2c547c6a98e8918e9725258b748692a4757129da22d4b72c58e2b693b048925d3e93) (br 49 (k 5 9 0x8e8f24c9229318a6aa24448be3b862d9cd1539369737458a7a2ba4ec1) (br 45 (k 5 10 0x4b86d52b14b113ea714e48c7c314c12fcc73a939338c78e88e96a66aa5220eaa5224c125d3e93) (br 41 (k 6 11 0x9f174bf3fb14c193e5f90cb12a64393ea747c2bcbf1dc5f96ac79c9393385a96244936c719aa918a66c352259cc78e8a8a94c1224609d529133afa5d3e93) (br 73 (br 79 (k 4 6 0xc12249523c9b0cd304eea7) (k 6 15 0x10d1a26e98a0c1354eaa1344c5639365f85f1bc4f578871dd4f3909b31e725799c868bf26d8e9112f9e93d536671d)) (k 6 12 0x3f85ec52c56f29d1f1123151f529bad1d4c14b53628915895353a3e0318a53a3f6b0b7218433aa3a48e0c0daad93aa562a3e33))))))))))
(br 73 (k 8 14 0x31d2716a608d609563a1b6349d071f23c998d12050d31e7231d0d4888741a3abf06092e7520da24a916a7085152a72758a15258b155e5589f29d1f15b4dd3e29e3a8fb456a27d21254b15b8b16e827d8a27cd650d6c56d3e9ca1f311479fa7ab9a630d13964d6362a2a58a8f372628ac7d9a29ca52bcab1225893ab7335aa27e44a6252b146692b1519a255a25ac7d8e1839c93941a3ad123e47da30d45cc72557e9b) (br 69 (k 6 11 0xbf29c539aa6e99a578dd5f98e9b0b731e3e304b73fd4e16e66a9c27d4f734dd1f31d3663060cd4b75397e14e35aa6b72bcbf4d9cc10d8a4493a2fd4e3fa3e16e93b04d53348fb1c94afcff2bd5683) (br 65 (k 7 14 0x58d2760a746698f152e48f13a3fafc1055496ec1336c63364f1f2c67fa9c66a528a85d33453a1d8a09962a528ab34955b82df06c54547f63821d728a8fe55b1ca529cb733412f63a1d52528665bb163e1a2549228b98ec514a9d22e4a876639fc54a9d7e9b) (br 153 (k 6 13 0x23460d453505c98e630cc532f8e6304b91729543c7c8fac73716260a2a8f8b166a3c4d5a24aa9c9ca8ebf) (k 8 15 0x4a4cd16a5b9726a98f1f10f6893e86a9c629aa27d354354e18aa7958b1354c58f91f63a6c5b88acad27b98a79b8d14850d60c609a25bb07a314c95a6e939ae3e12f53cacb58fe19a6aa7c953454f7316268a8e29d6362cdc1ed6e2e4d555c7c1d547475a26a98b834d89fb450d2ad172557e7308f5888f4493e53862d1c668b58a84362d6c5c9aa639fc6290d66abaa71224555d9c967a3afc5897e62c7d3607fb1ae6a70b52dcb9354c51239718b7f5cd5d53a6c5385c9b4994db4662c7cc62dc535cc3f887b4458b154e9b052a7e9f43d4e7723c5591e5b98262c7c1d4672450d45c954dafce753)))))))))))
(br 137
(br 153
(br 142 (k 6 13 0x182c5b59692cccf37593a593765c8469aa254d743169665b1c2a4ddca9a95e569af8b91eccb67cd45ca6e4dd8e2a48d59957419862e4d54dda72b2d259a9adb) (br 149 (k 8 15 0xfecf2c51ebc98ab90b1628fa2051e0b4b152d4f3713f2909629b1c6789cb54b931e4e13e4c962c12526a9ff5b628689ab5b2551a1335d25c8154acc348a9ad8a96092a832a2609622ceabd44fe2c5529a87f2cd3567865aa4b362b0c182b3344a95c893ae71657ccf6a8a6d7d072b661d5e5212caf30c5371a1ad0b6b9bb4c18a539fc3d2c495a682b8e647da4c72be4abfd2e314d12a462b3410e949ed4e4e912b52c4af34c629a69730eb62526a9ff5b25566db) (br 156 (k 7 15 0xaa619a6c16cd454bc9a85fdecd3688b93fd29908bf51935619415993552776414356f690dcd37cd9ec59d0749d4fa29735c9735a56bb7a52524d14866ecb27a53e6a26abaadb7741ece5ad65a4d2c5295e519723151f59d5d5486acd49ad9d5d5994d33ca5ca5a35b09969d054a6b631489a68c730caf2d52e345413fcd52e566db) (br 109 (k 5 10 0x1ec8925c732cca6ab659a44bbad2a6ab64b15b5368ac0aa26696448aa2672baa899a75) (br 101 (k 5 8 0x16b9aa7cb331cd10a4d453e671292e66aae9a275) (br 72 (k 3 4 0x59949b5cd517) (k 7 15 0xaf29c8b877bda7ca313ed3149bd9512853eb31526299a5a8ff4dd823d14945ef63fd3fbb051cd56752517bd88ba937b68f764b12957d4d9aa928be6cb3a2f8b1518b9615166a4de936b1526696462d664b93e6999c4a44faa56b9aace28e2e75)))))))
(br 147
(br 143 (k 6 14 0x354c12d7550c1b8d14608b9574c1625795a529aacd49ba9aa29714a56ba5dfca2aa6a78c13366e835044d6a6a7a9aa5d8c66cdbbd886e1d835a57366eb656ed653573515519b94d56cae9eec739) (br 148 (k 6 11 0x29b454dca485a50562a45664851267dc42d4a4aa745adad220d9e5d69a4bdbb5529a334dda8b02ba9494152f5aad3631b61735b635122e50d6356d59a9a6e94f16668d6d9f39) (br 103 (br 173 (k 4 6 0x5caab35514599a253d3f390b94d9a72b) (br 188 (k 4 7 0x18b31d0d1515ca93352aab0d04a8cbd39) (br 193 (k 3 4 0x163095a89672b) (k 7 15 0x334a5ad6a6a9f2b19a5ad8d5526f3922e638a7ae56952656b889d3750daa96b9cd4497abe5452b28b4b2f895d8f5e4ae6fbf2a234cb5d46569ced422ecdad6b9a8963cc85ccad9b3c93254673ab2c695aaa9c99b6ad8b5acb1a9eb5cad39a8e849ba9e26ccbb197b5cd4f95859cae97972929ba5ea6a96546aaa2a738d)))) (k 7 15 0x1972b127551b628aa8d34a53056949939664992e4609af5613639a7cbf20cdb2c6535519ca4c5995c3049995a726bcb89caaaa4d34524d69ca0ab314d4172f69c692f0b5cdd5754ecb392737f2936314a609672bc18cd2d22d29dbeb3ab69398699a4e505a6d46f2c50b3609725f93513940d4d8b19b12672a58cd2a66a4e6924e54bc0a9b0d27252efea7ae4435059cb549c953aad158b5b))))
(br 162
(k 6 13 0xc133c1ac9329e0e4b98267a7c33e529ea835530a52d9e15bc3ac6a6cd4b8a434b20ec2ab6a6d4e52067cd70edb92931aace0ef6b7d6c60eb6cdd8d372b616d62d361a90d2e3e13665b3e5f39)
(br 165
(k 8 14 0x57447d2933cc39ba6a5dd079ed545a597628b4b154e678aada4cf3765219f079ecac9a94933d35a8ade09695a9ccf3767b1d2d24367a20ec5a88b490d356b6c52b69ea9e5631d2b1aab36785993260af2b7ad2c52cab7b3e422ce2cec526575bba5cb3acc95966aaa7a555975461a2bcc52ce6b5b27acf0afbd8d16990da88c59ad349a95ea8932dd94831e9b6756c68decb8a82b5869952691fd515b69b0d4863f39)
(br 156 (br 143 (k 7 15 0x4dca785469eb39a77b6de1a948d54a6c69b9ec374cd30537bda5e8b1595454d9ba6ca695159a5edb29a1a6b933ccd30cc52d61a30cbf374c145861c352935566172a6ca50d5bc59b54cd2d5b610d376f6b2d6541535b34d5a35b) (br 103 (br 167 (k 4 5 0x1a22a8c7352ee9a98ec5) (br 155 (k 4 7 0x2ab7b34dab4a551356bdad76f) (k 6 15 0x95b1c63d8c97b54aac34b5cf5290d5688c31725cda2629414159b2f2d61a94b1ec3aff5b18f6f5dd07))) (br 148 (br 155 (k 5 8 0x1556356d2f6b1aa6959a30712b345533fb3b4d1a2dd) (k 7 15 0x2ab79066c1db7870dd3452666d8f2bb0641cc75a54d6d8bbb06b78d77b459961795466b87644b537569add3ca9ab7570a7aaec5ad9572b957358a9b076941cff3f8dd29f694e94f61d4e53f4a29f875ef362b6c1a747f29f222b64e8fec198753d9cb394eff53cc7a9b57aacac2a355346b6345bb2f)) (k 7 14 0x345ba6dcbc14a60c866ea9a6a97b146ea0e3356953483cf58b2b27a6e9b620ea6b1656315418ed4465ee6aaada2830d2e56f54d8aa89ba3fd8741d5718755d4f8693a6aaa6c5958875c5055366b5b25615b4f5a7536aecfcaf1a4dd3d4bd36bb92f5a66a4f5518e93d4d642a7)))) (k 8 15 0x8ed3d5315f54ea2546922a341a7861d93a4b155753caca0c945c50721a8ea94c162cdc62aa73529292dbc4ac9593ec55560e304a7599554752615783cad55588bcd557f474b1bb9bb3d2a6ab859b4f5754e560934fa56356ab072f77713e2be56dd9b93d53d539a8aac1cb3a4ca4506f6d5b06cdad613d4d996b8a7c86a7b551971d9b8a8d9cb29ab5f2d73753c4a6bea7d241a660b56be9bcf656cf0619b737aa9555ad9b5069f1f))))))
(br 149
(br 105
(br 135 (k 7 14 0xd13346095247d15688911dca96698a344ae19ca9328e650462d45022ad1f7d115544accf54e26cc549eb65653d14ecd314c32ce664853d535718f89d2ad775313d59830ea29cabb3d4bd21335524f5a2b90c19ea3e29d212cd9e6696e5d92f4858a2a572d5) (br 147 (k 7 13 0x5ac7c55aec59b3cc51568f95d3551da38bb9989fa72a3dc55f2658a344c58a86ad751d4359f2118a4ea6621b2167ab68aa1c13ab92d63e1669fae4d55d89f102b34c58a8ab6c454c1629154e89b27d0d22d9ecd) (br 143 (br 138 (k 3 3 0x55df499a9b53) (k 7 15 0xd554c5a5362f9874b4f4357162aea694d1c6aa1a9483312c5ab6d360c125a9cdb20ccf22cbb26f165a4b561ac73f086a526ad2c259296dcfd362d5862445da52b55a6c73917d5b4db66ee6b3ab656daaa9b1636d865f569336c733)) (br 138 (k 4 6 0x2d4db116cd166c111d1be4210c59669b6d1) (br 153 (k 5 8 0x142cf32cc529c4e98a52d67438a766aa42ad294e8835398ad12c6b3) (br 159 (k 6 9 0x574c3a8aecafb0eb1976b3ca457576608d6dfcf45da7a6ce52b195116eb2bd93d4a5592eebf5b25347) (k 7 15 0x52d5786af259ae4c121a399024793abcb14cf1a3652bf3d19b566aeaf86fb1ca4afcdc9ea52add4c51e964d850ae49eb54b55e49ed95475d89bd4555505392969cde46aaa73d1726aaa747628ab19aa3a04b34359e2ab57525514f45eebf3754d6751e5321)))))))
(br 97
(br 139 (k 6 11 0xa9ac4a8b3ca9aecc513d334e22c4b93355213b515a4dd3351a544cd376da182b931d299a8a4ad4a93358b331422c47f2bd9a5aaa226ea162894a6ec54c98315) (br 135 (k 6 12 0x454c533c13ab9306a2306da5ba6a951722758a33d6a60acc30562479fe5598a8b16a5344da6acf5c8ab6696260b1c32d821828923eaaaec9d5c99a2e58aa9) (br 127 (k 7 12 0xc694932c51fc4cac42be0ebb30454a6a628cd18b6952e9ed3b3e2a535315418394dc78db2a4c59bccc2c5522cf213358a2ed5b4f56e2ec5ab15332c45da6729536a33f306336b630863ad29d484cd3586eca4fe60a66152b93057739) (br 143 (br 159 (k 5 10 0x2e410e67a53b35cd8e435295ce423043d90e4dae6bb5a94d56e6751) (k 7 15 0x2d263aa2609648322c638b9315b69eaecb9907b72d2a796bab2d25ad8c1c48da8850b04cd0fe4eae55229b539a98b3318a608b55c9ba152add4454ab6a7acf6d316674b2a260952c498a2a4c5998c5c3860da697211366296f15)) (k 7 11 0xb558865ac59a2353927572319835116a669625c8cf2ee42334b916ab19fa6c5a8da2846d8a93730eb990a66c51624a5766289d2c4bb26e5db166610d5c982bb1829d2c4a3a66adb167e10252b148314a9d136bb9caa44a66735)))))
(br 89
(br 84
(br 88 (k 5 12 0x2fac8aab3d1fe40899d255b36c9532c9b55a527d12a5558268a743e94a8d) (k 7 15 0x9eb1cdb32c9eb44c11aa97a422796a60879485a26dc7c6da6690ca41337fa3ed12dcb532db6106d1304f24aa9c3caaa14a7927a2e559224f652a55aa1e49546895658d50528d6d93213294a1a639ec7726d6a3549d60aec294992d64220475265b6c5))
(br 98
(k 6 12 0x27349272b929c306a25567231e2b3d182a890f9ca2a9fcbc2535946a825a88d1f522689321ab1d1f53d60c84938b71d6724a62a4fe4227c9d0cec2a2e91a8b6c8a982b1)
(br 91 (k 5 10 0x24e14458d4e3e7fb04a524e9ca4229d82b936c4e96294b548a962d1) (br 70 (k 6 11 0xa12644e8da4292290ae4b109d4845d93ab963932b5090a2ebb5c962db13a2be9fd664257d275a8fa8bb4424ed12ed3a428255714a576b934642d5) (br 77 (k 6 11 0x9d254a5264bb15945d9e22ecf4eae4b136c33c6b47e1e93a4247d299c8c74a47d8ab44224b95594a5d93e4cad42c4bb1b6420bea49ba9d2ee72d5) (br 147 (br 28 (k 6 11 0x292ab36cb943456d5167a2a304dd2e5626dc5c8b944509121626da74951b489a49729cb54689aa7d) (br 21 (k 5 9 0x6e98e8fa2b2129267a9a27479319325cac458a3e67d2c8fa2adb) (br 14 (k 5 10 0x344c11a2609623e9e42c4db8b9aa3e924909b65913a992426d9624eae539) (k 7 15 0x182526faab43553182589b78515b5aaa28a982689626dc5c142a5b1d0d6798268a426d944448b1a4a429cb54379ba6a9824c85c9bacf344d5306962ed1f0a399d726e8a268b3cd590827d573351c6b32cbb33cd113ab913ad5588bb354d12c468c7d156d98c2a2cf4cc891f6428f8c78aa966d9173546a972dd1f5620f)))) (k 3 4 0x2e4d10b199b0539)))))))
(br 109
(br 65 (k 5 8 0xbb3151f55c8f96e0c77fe0ea33f0cb8392e18abb2dd5f9fc84205316291f315315dc9c29da315) (br 169 (k 5 9 0x575731129cabab9d349cabab989c94d135b2c7310c52c4cd3464f151293151f908cb3462b07) (br 177 (k 5 7 0x4f45dc1d5b18a5d8732ee0f150e65bcfc8aab72722e4551e18d3f10d4e9399733) (br 153 (br 143 (k 4 6 0xb931cd51aa688895caac8f13f5c9aaa7) (br 147 (k 4 10 0x891727b07b14eb6a698ec50ef314548a97ccb) (br 139 (k 3 7 0x5d952872755167caf) (k 6 15 0x12553c5c9126397662d343154e4b93e558da09f53b1486118579ec89298be13e7b25cef5b2be5798b310a723d4d62cdc18a6ba8858a9c9731ebf3f)))) (k 5 11 0x2ed1f4f4167a6b0a98a0f9f8fa7b39043d463f3f0d15597715)))))
(br 101
(k 8 12 0x559fca718abb4f51527e93a2b470c67fa5e19e638789e99e635ee7e4de2a5454b3355b93d8c7f98790a2a3fd4f87831576ff9f9213364e43d2721c5d8fe67c84629568ab372619f0f4fd1549ec683094b0f0790883c86968a85db1515156b8d1c66d6e4e2ed5b49d4b8bd4c31531d98be3173e548b12969099b9d22e2ecfb7911566a9690b14638cd52ea73193a7e253514d4a958c7d5e44a53f2750e39b1531839674c4c51568f18ab916255b1e1f33)
(br 77
(k 6 14 0x8fc9d0f18a5aaec8aa0e4496a6e95e5c96e6a98e354c55dd4c0af8aa424eb45623456a5c96e6a98e2e490a72d50d6c55d9cc23495689526e9aa33d725796e10e4e52167ae4a935490b157683)
(br 69 (k 6 9 0xc710cc11123f99e8f29d0719a689aa243272a5825b8cf57a0c41a0e539cc16ec10a7b9b14e618aa718a439dea60ab6e92a4eb04d531506bb) (br 65 (br 75 (k 0 0 0x0) (k 7 15 0x24293a8422a948f29d5092acd11ad111ad52a463aa29a88fc864e087335429d23d52c11154e89167982af0608fea9204958f819e43276789aa7c813454eb914eb70aaae4a15489d2dd2a24e9aae59e2a521284cf6383caa47711f4c5529a8a946a5421a87548d6a76a860a541e5426a972c76e854cf46b15263c858abb)) (br 169 (k 7 12 0xd518e4d4b749ce63189a9ce0e23ed131c8f962b92550e5f0548c73352d628a8508c683ac4838c65ba263e530c5a1f07454c158831b44c1448d1182633fa3c6896a545825ba9c869523790e1aa952e44e886a1086c7242c53b854b04b92d4dd3154ebb) (br 153 (br 85 (br 83 (k 5 6 0x162d127c4ea3460b324092b351feb3a1e4a90351) (k 7 15 0x2e4bb33cc106354b544a912c7089454bbba8c73f95f218d52ecc73385899b272353a2766a334b52e4d52ed5e254b9284cd20437542c7a88d14d49aa84b9609ac2566a2e44fa8495a88952e4a10cc5354c1c34466ae4d54c4c1588792bcc1355122d4c18a8b927c93a6ad10551e64e9aa559e8f)) (k 6 12 0x62972508e62c4a63b94e9f0b947c9d4d5825a9ba23f274d5aa46a545082754e3ba1d8aa909f5ac7b358eec7)) (k 6 12 0x1fc4aa3c87a2aa712a5c94e62aec9386a836318a69f43435b1ee629cb74f51f0c7a891b1509adae3f3928e8a95151e3f2721e93d8d5631cd12dc5b976a7177073d91e73)))))))))))
(br 109
(br 153
(k 7 13 0xb55469ea4d8ca4ce51d0b9ada728eafc9ca3acb0952c4b95d97e6593117d5bb1a3b3718e275525589921c9aabb4d2ad72589aa2d57519c59a2a9d132a6a4e55b4d519c8a9314d1156b927e62d363b1f1865195b58c4a6c74f4e51d53939479af29c5f65d63245394745d9634f8ab8ea734f59bfc56d66544c52a66eb199717)
(br 169
(br 143 (k 6 11 0x34d3f5149d45456e7e9ba5e98a2a4c515aa915bfa44aa9312e64e8a945545aa66a0c49ebaa58b5574b1b493f2cea215d2fcfcb34c68a2cc9ecfe422c62abb) (br 131 (k 5 7 0x1632833956c4fa72aaac73f0aacd67f4f242a8a4b4b) (k 7 15 0x62cfc5466f211719ba63154954b2aa2aa774f859b1672575054c576314cd454bb418aa93e316735b2aab1e5d961668aa635b5f89caa258a5289273312aa5d907152fc2d4a35a4b1ada2b6b505259b8931295e5279b253634e49ce0cb12ec5d9359cd6e9f272c69c9972735b53e4f2f)))
(br 177
(k 7 14 0x17badcfc5ed515b5b9554bdcfe52a2c1c9fa9b154c44554b4feb72f135ad937535495053f4bd318ac5c32f2931522a7894a45519ba3a5d886996a6ad4b935449b3420536658ff0da8119aa6cc4b72e5062d4b9699050915aa733159b146698b1512251966b120a1ab5d41531598b941aeeb727)
(br 173
(br 79
(k 5 11 0xd3112499623549cb14bfca462c54b1598b365c9c272b364e4f4f062a6c8329da6b9cdd07)
(br 156
(br 131 (k 5 9 0x1354f4628c3669a217633d457b5ac7cc1b3669d2c8698aaacdd15) (br 127 (k 4 6 0x9fca5154d49ea2a53cbc668b35d99727) (br 151 (k 4 8 0x2cf66b9a6c4b16b4f30d27) (br 155 (k 5 8 0x16a3b8ced35dc2fe7c5ab0c4fef65196557d4d5ad314fda727) (br 159 (k 4 8 0x15d8fa6266b542755d3363eb94a53d) (k 7 15 0x2cc2d58ad328c2d4d559aecc3ad2252a0ecd6667c59b037b28c83176519068730f77b99272eb7b22f061669b11abb99a5f61c9aad2b8c9da6334b561c7c5fd5c9a9875ed4566cc3e44b5505698fd3c5cd83366d334ec7a8d362590ea79874b))))))
(br 93 (k 6 14 0x13a2ea6e36a7b2927a5aabb3126a1869d636a2aec7c61c5c2bc7709d2be8a4167f8368d6615e2f8ce3bacda60deb35187728e6e4c49bae5062cd7f2724e8f96315) (br 65 (k 5 8 0x6293a53a0ecd5748f85150298b14d193d542d2d1246ab15) (br 72 (k 6 15 0x4fd6a5494ec52fcd533447cc59389b7fa0ed327f451374fcbf93a3eaae0c7f9637327e8f962275512a33f2e27fda58aa2acc66a8c3f9662cc8b628a6315626694715) (k 3 5 0x145575510b193a7515))))))
(k 8 14 0x94c855d545452744fe42978c58b94d4bd315063e4fe52a2865a3e3fe4c4997ea7e0c2c5268facc62966d39391f4dd45505354c4ff23e0b9b8a831f699632727e9b9ff29bfa44166699871f9f9074fe6ea2a2e0a783a7f214a5fe1313bcdcbf93aec5253162a7a9ba5e081ccb52acd44566a35d5a63e27ea6ad31f3164f1d26e9aaa29882cd362d69bb9a9e61cfc6982fc1859a6d4fcdc1c4dd865ccc32a571336db4d4c63e29cbb7fa5f39)))))
(br 153
(br 101
(br 139 (k 6 14 0x3153a9498f776cd9f21c7349c057772f96f58586398939387330c2e57558545bb8e66ea2b3db38a9186c5053a589727c598b2ac5f0be4bd7793aa349ad927316630f) (br 135 (k 6 10 0x2344ca9a82b14d329a97a62a92be274a769a4ed124e24eab2e5a623d3154aa22a468972d359d7455a9a22a8d262a9316ce262a9aeb1c544cd9295d3367a297274969e3360f35) (k 7 15 0xd390de4c54c6a60d36892e75b38a9314d359a7f470c54d69e43a7c68a6e3057534e428aa62a8ce4599294c5a234e7f631664f98e9aa422a34f524a49a3374867218f792e5732baa9d3c55aa667a9a94d2531a385f69ecba6f5312966aa3494d6c62a3214de3b2713951e9eada932f)))
(br 93
(br 139 (k 6 12 0x1272bd8d08dbb95e93acc6e98a98862abc4b30f370718a4c98244972599ba30c73cdc7c356daaf99d636a20d65fe359f2bcc36dd8b370c5838c54d5518f96d57d513166f6324f0f) (k 8 15 0x33c5126567494c49a8dd4c547639214d54754cc1d8d3952d674f14958d675b0c5a493e3164337139939521728318a5316366cc71ce0a4cacea615259d4454966c5152d39f8a6956bf4153d9a82e4b3a8a6add18f8d18f3990c7c4154d1a7254f53118b4f5986a9a6a298ab34182bc9f54da662acc83ada6eff131548c527aa99092a2da9ec85661a721ae93d0d58faa460acc959a860acd31a4c1c3fd451ccb911f8287ec5a9ea3d4d5d59869acd0747e6a53d312a54954ca8cd4311662a6ba9ac7d8f0f))
(br 97
(k 6 11 0x14743c31e728e9398f859a0f7b87a2e7b0b5b57394763e8388f2ce1e8baac8b82e55262ae6b347e1f4b1fe9ba0e47e735b)
(br 85
(br 89 (br 105 (k 4 9 0x87a3a9c97c4b62d2741c4ea0e5a972ff) (br 70 (k 4 8 0x1525a9ba58b1cb90f22728e97ca54eb44bf) (k 6 15 0x8fa2f633fc9ca962e747142a8ce490af71d43ca3a3a87e2c6ed2e9e53d1d928b14154b98925475395f91d52e3eadc9c16a529e526354b52e49e0f2d1414c14e84496ac72e52a5897ea9))) (k 5 13 0x27233ab653ac693a3e2e48f47e1e8eb4468cd4448ea4eaa49f))
(br 81 (k 5 9 0x1068eb44a92bc9f11d2449f3d8ff5ae728790fad854c3e96b3) (br 165 (k 6 14 0x23ca749d1f4748fa529797356c498f62da3ead97c98a0e92ab64b0cf41c978b2929ad3c45d5fada3e60e9f2787935067c855d3769f2747e3a24b074bd3149e8eb3) (br 173 (k 6 9 0x25caf29d0f27c9792f59c954893e18ac12a6d324e8b9ee1e3fd352fd2747e72b3062e2ec5878b34fda66b) (br 89 (k 7 15 0x3fd3945d2747c49d398fa0e1331d635390e6bba4a8fa9f0f1354869eb097e92a3f270c5a7ac24764aff28a4ac1ef6485594f4bf21ea3a548fb048f9feb3a2e83daf5647c53d9f7fa4a2560e5f9218fdef365ecbf59d0745c67c3f167b) (k 3 6 0x23ef69392183a3e7b)))))))))
(br 105
(br 173
(br 169 (br 135 (k 3 4 0x59cbd272831f) (br 131 (k 2 2 0x25339) (k 6 15 0x10d4f55998cfd1510db4aaa246725a9aa60a8e68a5245547669472717916ac593a2a53cbc4d98651c793364e26a86a8b055da2b1f))) (k 6 14 0x16330d5108b2cccf47d224fc8b47cc1acd7632d35a3c9c2ee7e68a8f372aaa3d1410ecb93cbc4c987391294de7e9785f4dc8b93894cfd273b9a2ff272aea8268a4b07))
(br 177
(k 6 12 0x10528ca3dcd7f146a8a2a5d99f370a6ce61ab3aba3349c99aa32d49b983699f8a34fc93d2d5151515a9c7d2f26a9797f5cd6723e9659bfc8f93f4dd1da5a2b0723e93a5f0f)
(br 181 (k 6 12 0x1474dc4dd8a989774b053d1cbb33e42153a399f219ba628ac1cb3cbc2634754515a98cf86afe9bc9d0f) (br 185 (br 135 (k 4 8 0x18b09ea6b1f27d3949d66bb) (k 7 15 0x5256698b14a9a4266d1ccf1671528eaa947bd97f51d5613693acc8b2a5760a92cd0d9f99390a6d9f27e67b2698c9c8eb0e971f18a8a99e4fc5da8f538f93f3723f2f15665887a5c1c4fee2aaa8e9e88ac9d474dd7621a68a4ec52ee96ff)) (br 189 (k 6 13 0x1479099e92d2ca0a4aae947a893fa2a2a41d391715cafe92cfca3a3b8ba5c7c51ccf90a7e929a24353f8f9254e6a64fcdd2f26e9784866ec54a52fa5bfc2a547495358fa5f0f) (br 165 (br 147 (k 5 9 0x554cf2ed1d26e909254dd1d6894586c7c4850d8fdfc5fd72b6a4ab32a29b8bb94a8ecb) (br 127 (k 4 10 0x28e0c63a933219bb14bb4c44fd319bca52f) (k 7 15 0x22e7ab3aaab0c8486986147555392ee0e67a6d691472ee0e67ad38b30e431f0bb9091d9ca6a92a623441ad7292921348a6b8a6c518a70f6b949537b317cc38fcfc28f21d1921a9a7e5a4cf23a5dcfd454e63f372632f))) (k 7 10 0x28e87c1d2720a9299b1f26e51ca3a460e2429fd1e3e87a4f8b08ae2e1e9ba5e43d454556f8f84dc7cb393aac1825c9aacdacc2ae4286a2c3c93f5150f27aa63ebb1779fa6e9798b454c5aec66d1e4ecb)))))))
(br 139 (k 6 10 0x49c5564ecdd6d8a2b7274fe5215559c9c9b28d9e9127e1b96656e4ebb16f9aa4a93a5e4f6cec58b9a8abbc9eb70f) (br 131 (k 5 10 0x27b3f4dd0f10f51f264fd7bc1947b9939a996159c84909a259c945168e8799f31) (br 135 (k 6 10 0x514cd2e493a5ea925e989694e5459aabab3093629625d862a4cab298bb60d474f56651b1c9e8a651b4451ed23072721) (br 151 (k 5 10 0x4c45cc5ecdac6a3d6d21017e4f5bb198b2fe8e24f4733ee73f47539) (k 7 15 0x9a8bb4e56328cc394cfc4f5479fc75451472ecc1dcd5328cc39f94730d8321122044acd215a9525899a91948204554c52656ee626e93a9893b1a458a12690946916785ce7e9ba835133c59ac6a99bb291675b5d84c6feade8c0cf7f33cc717cbf49e4c5893114d8a67dcc5cd5b86d8c98ad24c956b8a5353a3859b3c266426790eb1b14b1d1e3b27))))))))))))
  · exact (br 114
(k 0 0 0x0)
(br 112
(br 144 (k 7 11 0x2f44fe4a9a9554e67a55c9ccf6b6304b5264cda8a52b109719d5a6b899a7ad74f9a253d970b0cb4f494cb54a9a8d22ccd15e8b71a4cb568bd2cd6abb0b792a7a9b99a528b613f59cee26ab4bb43e5aa4a22cf) (br 134 (k 8 15 0x1434d53725ead9aea4a233325f5725e9b99e92833cbb5b9114a4ea92aa454a46675d1499997aab996c10509934140511555494d66692b349289d254bd176850b35ea4482b045997a60b3667510632ec4f26c9f63e674b28288a7aa4aa22255558cd7166609ae7f9497f1335298259e0cc1ecd9b5d93d52d334c45dcfe162ec98adcb33360225cb759d6f4dd3f5545b26eb79fd332663fe7d9f2d13e4d85bccc575bd5b1966b1d47f9495b53d574dd762669aaa4a1544cb4b4cd808a1adc872ed9f0f) (k 8 14 0x1af3f59c5aa5abd0d15da7a67cd42e57667a16d50cf509968590b68b342d5394b47f224bb9e8a125a8d96eb316a87b6d9e2926dcb4d585c6496833e6aa49b72d4f633290cf99a7e4f4db33d2942e33252ca4296e2ce6a2625893e59cd4d15aa922ab334dd0f46c6da925996a5bcb59a2668dacc9ccd5ab0109f25cad27656a567e6b99632cd72566a4fd5b4cc8099f6725a88a76972929da22b72ed664cc89193016d8166a9334b599a37012eda305)))
(br 110
(br 128
(br 104
(k 7 14 0x855a92a569d44a56b11274890b359cee1e5153486b1dd67579172249b658cd274b588ac427515589224a95a27d6a8111d5892210c7f42d6a60a1c5995a25c9b255628d09d5998254a16569123f83e91a228ca9a92aa91e44aa223cce51558a6426634a8a87dad5b22d0baba3656c59ccd0b9d86b46c7b2d55e2c4b526622b7)
(br 139
(k 8 13 0x32c2a4b3678ae53561b7ced6309b57a23372de3594267916c596f60e7610c6b65cfc1aa6b15d6f1fcaacc5299cd5c679351966b15c509fc5796a54b3e734b06796a4dabe965966e5bd6b60eae55d41658993542bcd4b733e7632d3b9fd141ed3e2c52e578b6359662e6aba7c812343db06992ae50ac427c815095aabb0d362c4af2224455eb9aae9fb587b09f3dabd57444b592c2b5b8c5102b52b49727eaba82b32bc4b95e27d666ba6457b54ab9aa5ccb0dfd9f55cf615ade7733)
(br 134
(br 106 (k 3 4 0x9cccc9ccc51d) (br 103 (k 4 10 0xa1225ab62d4f50d3f0ee4b90e9b56d0b) (br 97 (k 4 6 0x4c5292529a9832d25b11296af) (br 70 (k 4 7 0x1525995e62ccc2a6669cca51d) (br 67 (k 3 5 0x8ead4cb2bcb7) (br 64 (k 5 15 0xee31af73353cf61d9354a6b64cd3f85916b726cc532c2848b5b936b3) (k 5 9 0x3144e4949132d4fd3f11165444af5bc151d09b5091275)))))))
(br 89 (k 7 14 0x2bec39aa6796f3b50d372eeab9ae12c9b5dccb4f9aa4ed1b5b87767a6f3f30ebbac6ada869b95765d610bcabab5193073712e9b9fdeca1a6e284c512eabac43051558a6537146b726ed533e7f7112d9da6e116ad9968d9dd57232d74de7f6730ebba669b857c6d2d12c8b22a56ac33b336ada76abb0e9b0d6cb4de7f5d) (br 84 (br 174 (k 5 8 0x1158916240e55651334d235050811a65ab295e59d9735) (br 179 (k 4 8 0x58cb5372e731067d159f2d65a87cd51b) (k 7 15 0xb531577475051055bcd49aa349ab465793e9920a9489f4ce644584dcecaf32e7eb11772dd379fb3c5365a2172d8e885ade6621d8735e6b8f2ca8e9628288f314af32e6b85157a0a9a32e3a1de0a2bca132e6b7b21e2be662c4872645886e51adc5bb3e7f71))) (br 69 (k 4 6 0xb732c58946569115b99735) (k 7 15 0x9b16c60877588b29ccb458922629a4358b64dabcbfb12a7a7aa110b2175b26ccbab93b12d4b32daebb899a630b12d6e9b84b6662b99677096dbe76a5a66bb8cb9fb5c85add379a8b735d370cbabaee6ba6e5bcfee20ad85b072d4c5371963142f9d93f53e16c1888c64adadcd6ce276ad937334e519273314dc1dcc532c83b38ae56c7f4392e28d156b96e9bcd6ba9f)))))))
(br 136
(br 133 (k 6 11 0xc12964665f35252574894a4b95eccc5a9194765a6089ea3aaad5c96a7697a62aad9c1d4ee4b91622506b74fcfc304894a4b999ab69791d4c67f0d2668e996d1) (br 103 (k 6 12 0x46ceeadcfd874ec9fd9d37043c6d33489334194b8eaf4aa93b9695d1673513c5996463276bd9cc5c59c4bc5d77a591b56e7e9dc0c9ba3b0d) (br 98 (k 6 12 0x12f4ed33276a593665cfcb32669daaaabac64ce96334c19fc5c4f94a6a8d796c34968b32c49fa88cdb2931adc0c599aa43c6c368c213346d1246e3291186a2bd) (k 8 15 0x97a6e92a3b3f17b1b4b4969729ccd44951d489373f92d4971a4b6d2abc0caeaa2968da1b53a166619729d172cd46c8b8d55ece52210c58d6d6a4d54627535139ab9394d6971702fd5d5f52e2f2d46cfe4b4b51223693e9d345133d1359c89b68868a6a7b56d3b4f84b9ae9baf4598b36b97b351359cac66bc5c9cac68eb456333139aa85567b17abab63453d97935346764d50da889f27b39a58ada6f391513d906add8cd7998bd3463729))))
(br 140
(br 104 (k 6 15 0x972649b16a3fa7c4953d54a8a2a8c2368976693d5a8b725c5aa7caf8aac458c611ac7f8aa368eca4910ad27d392bd6226ab14ca7459d3e4ee7ea59970b) (br 139 (k 7 15 0x1413549ca5a2735752d234fede1675748d3750d3bc1b2eb10cd2d56216555e72b148a8275079334b55889c95a6bac522a0a2417eae9ba964297aa2a5a7f25ab1a9616298cf68a9fb1452c2baeb652973d9c9064dc9b4b4968b34b4fca5dbd5a2df4b26e3acf0cf58696305636469a4f6af29) (br 129 (br 103 (k 5 11 0x7b23c7f30cb320cad43c57a3a87a1c9fa3ac3a5c53d4b56c7b4b98777) (br 138 (br 96 (k 3 4 0x50e6b0f282b5) (k 6 15 0x1411ae2549d2b7329c86d336d2a8ac466466da562a09a4504d72b5626a9849da82829aa5e9c4ac95b9d9e45696a6197a81282b2ab2890d72b5626197ab9)) (k 6 12 0x16a61a64b93549b9374f4fe4f56b2869fc772e9d93b47535c19055ad3b4d6de2775761d3713967545494ae4b63a57d46ca4f535adac4a18b126e9dd47064f4fecb84faa4d52c6cab796343eb6c5))) (k 8 15 0x1976f3153d1979756c9d9970b21691304408da248ad43cf296a722256a0adaee65395444e6baa8ace79146b55888da7ead99eb3ac4c542d220ad35d0f8ad75514e462a16915c92f534b7ab73f42d2960af45952956d626290f67a160aeb7a76adac427ea2adb144895a55d2d5d5318ec2c9da5a26d5a8eb3e7ea9151515394b5626084eea2adac428d4558c54c52ee5ba3a9bb3e7eb3159514578aa7a04fd9d87bfc5539ad84f9af1552d45858b3679452d44c8ad43cd758c548aa16c122b395e939454b9b28309728119eb0aa48aa5262a16b1216c19688a98a2b59f6725cb74dd5e22a85b5c4591c2c5ae5719d8722b3721d9735))))
(br 130 (k 7 12 0xab97a273034d4bda8ac44d4cb9ca0715314544c14cc9ac54818699aa2f695e49d92f4ee0633e2f395883ba7eb395f8ba6ab12b553311335893a6289f295965794550caeb04855e88319698cd552272a986ca44a57a22a8da1f294482bd9a368c3294c55122a791294ce1e98a824a63aa958922d1) (br 134 (k 7 14 0x136cf1aa5ec5450d2f4e65aab95e5e92d52ccf35d1d43c4ece55215b52c8b42e9e33ca54dae5432924442c9d2166793a7719e9b5ccc45a8d51129f8a82253e8eca531859292353a252a8a7c4fcc58ac121e5eaca4e8bd8a85e90eb3a2a9f32e16d1) (br 138 (br 104 (br 91 (k 4 7 0x9c93294a8445a3685af48d8f6af2b699a173b) (k 6 15 0x97949d4891392ccaf27ecec38ae4a53b9b89dce49f4bac481c744fa048ea1e59d3e871661dd7715d870fe99cdc4ea3a36a1c9da5d629916657b0ebb93b57d734b89f22d3b4ce6ebd)) (k 8 14 0x1352cd030bdac93215a8ecfc8ec0cafab69aa869fa67591712b5554ca7f8913b33e0632c67c0d676958cc467a764fd4558495b893f5e91b56c97a9ecb2b73b4b435ab62271a5ac0c5acfd83390474ad2656267c0e6216a46d5b4ecb30307f81a2c35d6645cd672062ad5847711d3d15b9aa7f395eae433cd2c38969dc8d6093b32caf08d58af4810bd58a6460916298eed4a9e4d8c54fa866a5446b90f5ecd57329)) (k 7 13 0x26b51135a8ac4b54b458a5a8bccc40ea299a2e969fca88b996b150b2629f9352f66685b045ca06206b9a885eae67a09b5cb3d52999833928a3699a5a8a1a62af2f6662f4cb85b44272ab97a659454e65ab125acf8ba1729)))))))
(br 128
(br 106
(br 98 (k 7 15 0x115486324ed0d2849f2bd5aa79373710d36c90a768cace6e471218c95b6709aacb4b5253b16e4287a364866e36d1bc3911bb99c6d946277212e731b384d93e9da3ac15150f48519aba1c2ae9b5cd4b465824668a2aeaf2864317) (br 86 (br 87 (k 6 13 0x6b33c35a665dcdc272765193e5722a177154c66e6799d871359884d9769dce46d334b514321679392d4cd4853328567170ae8b85709c7745ca159d5c4aa1a8a93eb7) (br 80 (k 6 12 0x10d22cdb27c2643a9e64224375b4a8a5153d4d53a102b16696ab31224e96aa289fa58cd58a24868cd2d566cf27645aee8d8774fd3715) (k 8 15 0x989672143c85cfc24439a74cd8b91736cae26cce2556e2329a94b98ce459a629fc84459366dc545bc6cee2dc8916e911b49ca745bc54ad9b68db342a19a648b3bb9dc672dd171187f23c4795c672dc9ca6a244c92c6428aa36771882fc5d3719ccd2dc52e62a1a1a599dc7e19b1719cb722a9ca4223d9a7726d241fe6e4da2e3396e1fccf11651d9c909b757292afadc98a7f173b89b6bd8b50c9b932b31f89b089265667722f430ee9bb0eaba3c9b3b))) (br 89 (br 91 (k 6 10 0x5ac8b4ec8d1174d6322369d9df0a46499c5d12525359ea741dcf61da369f034a251942a5446e7a435124ee32a1) (k 8 15 0x1769dc645da773d2768927e2333b4c50f484c2a771b19eb0cfece50f2e13d90ced1d2b6bdcfeae06ba4aaea2a436b22c26d9e7b10f67cec00c3f27c07c1b7ecbb6e6e771438cb0ab0aae46c6b33f4e46f2e13e1f93325a6c5ada3999ec8b0f645e2c17cd6dfb2e99b6ca4a2257aec90cee6e4705099e7b9f8772d66da846d976af1155099b65444a2cee6e4ef0e4c51d13736d5b3ba7a50a329dc8444a7b33ab95c57ace9dac6a18c13353916cb528e7e09d9774d5953d8cce51dab9374eca1a6f39a298764c9ea8a98d5d5f4fc8ca6f3b9086d9769dcf49ba761ec2705cbe4f8de57a6ccba6e31a764f8ae37a266717)) (k 8 15 0x2729da6a8a93b90a8c40891869b6af2343b95e9d90699085a66b70eec30eeaf8693f4cc57a676b62c57d2c1dd5f3b8b88bb0d1613721e66334b12d4fe46cae53096a5a363d9dd3e27c3dabdb6a121a4355e4c890a674f4f519508bb458b3abca16d93e8f06d578f62bcf24853d9d939ae8af4890a19eaf6698210d48a8a4e90ab7324cd07b3c90a66ae414c6b464775b91e4fb0446d9eaf2c542952664448b4ecc19ca362bd3b908775a89fabd3b5de2a2aedb2049f2c4b532e17c81998d71709f9984e204ff37162117436673721d5b4f99c3f9dc1de1a214c14362e43b3d429b))))
(br 104
(br 100
(k 6 15 0xad1b4a093e46a75210234bb2dc8988d166694945314cb90c344a61ab2912b528b3d266a2aa25aa3294c144e9175a8b52888b254da267454852f1d2668ca6e90aca8e99715)
(br 109
(br 87 (k 5 10 0xb31334ec548eab44553a568891f4b31663e8a6ad4f9524ab345153599a2a90c34569175999b05) (k 7 15 0x8d5a4264612366a94a7a8299ab289ea0b3343d454deae85162459665b29a2ce0a177378a89bacc9f22d9a2dcec2668da6f494ec99a3b575993b6084b9124693f455948b2cf154756255d3b21c8b5c9dc86a0a2749f22d9a266c5266cd415674368a8d8cd4d67311))
(br 91 (k 7 15 0xa927c911857b3d87b45a162b65da173343d454653742d5c22b334a60a2350566a3b4928a4aa9a4ce0a9a95a1ec893056a2b4972662b3b232949625263a9a93b5251d3362a869a48296a86895484b52662a1069f21c913d91b4babca2854d14c182a728e8a92bc8da5c8b668439ec893056b11) (br 76 (k 6 9 0xc12c4579962c50b1511558ab48a9825495e4a95a124a91e4b3c55630508d34915428a2a149d5d622c5) (br 70 (br 79 (k 4 7 0x434c535c8ba6e6bacca912a8911697) (br 142 (k 1 1 0x111) (k 5 15 0x25c8532c2cccb2148722c9754c15352749b254b52b4c5))) (br 67 (k 5 11 0x22294a0a8e9828aad4af32cbb0b58a98a4ea3ab1) (br 64 (k 6 14 0x8ab34c54741e4772be2a8ea74ad26c950ce21a9aa3a82ccd3946d66167334e69a0f7334eca8cd5399f8254c52d5ae9bcecaf8a84b2cc8b4b9129f) (k 8 15 0x5153531434c744d916275664b913110c12cc893b8c1aba2e6b93b4551b1a48b4bc140cd2b5353150a9f26c8ea6a9d5988d916cd274a9485394b84f933668fb05254b54484d6bf492bccb0bb6b877b38bb9bcec8ea67058aac422a8eacd3a4d95e2ae1dd5e331173b12d2e26d124a841676569368d85765acc8cad29cc544ce0a3ea2a8692a89116974f9d42d4c54d457c74cb3a854b34a2a36c5476222bc48b149534899a763fad4c532c3f98ab32bcbb82846d3e4592f45595154d51d1123f9164b9370523a951366bad44b95e599364ab15627b))))))))
(br 100
(br 139
(k 6 12 0x32ca8a8b310c56da965dcdd3b1421acd766936335725153b5696a5153b828ad35e3a15b452d58b331455559a6596a4758b21)
(br 109
(br 80 (k 5 12 0xb10ee4ba1433e6ec3aeeb38c133cee1552e4ab34870cf9bace4b90ec5131304b21d6ee305370d) (br 98 (k 4 8 0x11e4f9373715d571525ca1c42a2297) (br 86 (k 7 15 0xa4cdcd2972bc9991e8509c23caf9b95c9999c4c50d9bab6a792d52686774ec57a763ea1b870b4a6690a5e5a293433b8b4cfd495ed0f4cd0b7702166ebf9acada168f20d2e10a8f22c9f14c832b898a932d5152143cef5725a8d93b4652953cee87aae33e6f67) (k 4 6 0x25a57c550d48423d5ecd))))
(br 134 (br 101 (k 4 8 0x60cb43065a90a62439af3f25343) (br 107 (k 4 6 0x13f4a5334dca5a172d26711) (k 7 15 0x1050c12d545998b590a1e8a9dc1dd9b25d36ada9685dcc90a8a4a59a8ad94479065195fa589fa5d374d91652e16306532d08925e962de1619d36af03ac855aa2826ceaad549821029b2346d21c751662a5155528a438eb2d4542890ea6cc5294e867d15156693d52c774aa84ba8ba2d515568ad1255e50a9a88ae43295a4d921267451849d13715508b6454d226e4d92ead96821c9754a6e22c5))) (br 144 (k 7 13 0x1313068b2d06d3065a950d79695e65ad41633b22ccb568a12bccb4696b1503b9ad1b479161aece3e856982a6d145519f5545495508518fab12d4519521faddae15a50a548b5cb34474c25a8f2535153692d28b4d475522852ac5) (br 179 (k 5 11 0x3349dc141965c9dcb735e5a8aa321773b8da6f3f) (br 184 (k 5 6 0x8aab48da6ecd4148ab144a89fcb55a4cd2932e0a515514b58aa9) (br 189 (k 5 8 0x1334ed370b2949334a59a5a899cfd298e9314cd3b2bcc532e0aa9) (k 7 15 0x4756533465c144fb1ec515a4d996276d726ccb284b24eccda485ba6ead2d48ea9a50cd796b14cd19ebb92e25d5a5bc155225c9f11ca12e4cb21c10c5765d5b4cd3ed74dcda52d0b26ca132c568b54d99650aa5373b8a12b49b32c3163a66a0aa940854ab4cd45505458ad28423cb74c5435698a50aa52b3f))))))))
(br 98
(br 109 (k 7 15 0x11ebfab5730ad15d1e6191915cad20d3e13f3b0c43f21496a768890b1959cdc9b0b32ec9f13f4db3c3285e8c9368f9b91c6791a0f6b1428b12654225296a6c41236adc6622970c1a6c9727c5713656cccbb9b99c47976b995a4f99e13f3b46c61d0cceaba9f671874da3225c8f2aec3a6d5226d7213e6513f195da1cb1aaeae8599423faae9b466a26689b2b44b9773fa2866976a14764317) (br 97 (k 6 10 0x2f6a963c4f237670979aa7c4f86327e6eb39af0d19e4b87e0ec4f27d422b4974655f2105349f4da84af2b6664b99f17) (br 103 (k 6 11 0x15f7b1373f21a548c697054cfc634bddc25d528695c3199c9f89e870ad2be4286847a1d525188f9bd9c9d9974dd8b52d3b9fc5c1ee6e45d36b3) (br 76 (k 6 14 0x972cc9518228cf64ba2a5752d4748bdf5158c8c12cd151781a4cb8c9151520890c672e32d1512e5aa0ee61824788e41a1c6725e9e28246cdc8728a8891a90c5d3625d5a9f) (br 70 (k 5 11 0x2cc1777353c9b2b439a4869ac8972ccb22ce9ba2e6bb04b325e529f) (k 7 15 0x4baa56745c951224b92a25d36b329245cd243458983490973044bda48aa489750d174df2ea912e8bca4ca25a9bcfcb32769f8b18aa1f3545d218c8858fa3f91e6745c974dd5a1ec8309c8688e47a6e6725e9e1291d521b5a9633b065da77371525a96660a429fc5d369f1524aa2e0c13494c6529e8bca44fd1525d0f9aa2e90c643045925ca120e32a927e909334fe2e8aa6d3e87))))))
(br 92
(k 7 14 0x30ccb1354a9b690c548898111b1132d2d9a88d33d0a8a92d4752b0d19e4b586ad22e86966b522e4850d45ccf8e9174869a45cb2a428bade522cccf19f0d2d517888b74448b29a5ba532113b22c855bc5d1a48490c54aac5d621dc9526e13ace8b8ad3babc254913ba2e6f19c50a2a4a9fc8315ec3ace112b3ab8ce8f22db6cd)
(br 90
(k 6 11 0x1152248d2c44fab4408ba4f91758a84cb1025099eb31354f91d90a2e8689f4550d255424d8cf5695b46cad22e9b59996c1)
(br 88
(br 102 (br 101 (k 5 8 0x55e86b30b327c8bc1ade85cfc415414a53f9ca4317) (k 7 15 0x277170a19ac734bace3eb6c3ea7c96a3a4b51db29294e53d29296ab494c648eaca968db4fe227527294a3a46d3f88a9235117949174763285a291d595492932d29285aa8b75dd8759c99a3b1782905475654b45b8aacc59d7133d174853f1968a27cb3968aa2528cd152d4293d51485aa92127e2aa10e63d93b11d82a53495983ea7c9728491206424ec6b52e2e28c9f25d52d7)) (k 6 9 0x2cc9b2548e92a4b5319aab4909664d8694b55a65c5488a6a56936659521373526b1132d662351d2b55732e2f05))
(br 86
(br 76 (k 0 0 0x0) (br 96 (k 7 14 0x971dc8f22c9b224bb09ba2f35564d28aa3a59c9755d1732e0a21a8bc159a235369f11e458631dc8b32c3bacc551cca14f9d40ee42a3d3b2851a3f9764db3c9aa6e269354dece41517ab935476921d542c3) (br 142 (k 4 7 0x122b736cc327c36d662fa2a5b98681) (k 6 15 0x6dcb5572dc674dd1746c4f98619e81328aa21a814290d484db25abab0ceb290a491e86a24792a53e1129fa7eae1b686a7cce4352e2a50d5b8b336d0d6790d61861cce2f05))))
(br 84 (k 6 14 0x197352151a4ac34232b722481234db3a8aa6593d1b64f90246994555081dd19534ea3298244addae2852acd04ecee8cadd9a6d9329e9964d92b05) (br 80 (k 6 9 0x13246a544396e515292e735215154692b0d1294092145d29469461128d089cba05195988aa35822bcb9a32c104f9dd0a8cace22cd) (br 96 (br 91 (k 5 9 0xee38a7c7d2644690a4c9054487b22f2e41499b091d4d51541632b316695) (k 6 15 0x27c8ea6a3362208ba250a5d8331b68da5d191453a9f82842a2a44a7c4653e9d3a89f4a894a749520a8a92a8913e9b46acc22e4bacc9535e0a2ce2a9930ccf)) (k 7 14 0x2143f96f0510a909d5224a82586b4ec7b5ba251a30adf91a9d2544aa250220a972447b1129d2541c47d55d854e92a2749544a05b667acc4e91207b59a7432d1a894f92a6796eaf059a7d224147520512479464b92a1129eacd1746b5cc3))))))))))))
(br 130
(br 106
(k 6 12 0x22281aee3395bb3899a7b312c5410cf5496311968db4351740d828aabac5162889328a98231533444c18b84ec858cac5113056eb3)
(br 104
(br 138 (k 8 14 0x16244d143a9068e9b494a62979fca4ccc5d95e2b51d23a6d1fd2f871435e5314f90626d16314bd161215624f9b65ed94b48ff034b977771363f8d66595e4fd7627d4156cbb4bca1cc4ce50cadcd54146d3f28731141bf9933b3bd9c56d6910b452d4ad8f6292534f6767f4f8ada7c6b569161fd2a1ec40d62629825e9666b03ddbe767f4b976d707fa48773d95b15c7f4ce7660c9da7e8dd6e060ef1b0ac4b0fe8b5e95e524972f4af358af27d76b7) (br 98 (k 6 13 0x8725d5d15e8192e4ecbd40caf488af2f4818a52c55e5ee945995e9d97b8d248af26c57a06a9308f35122e6b88da7e225991b57a06b5106889664ba0627cb157b3499a1e1669f46cd788a06c1) (br 93 (k 7 11 0x1970bc5ea93672e3572ae5735cca87d436d246d44a89634755ba296a6bcf44f8766d898d1459d44b53062ebb86b20c9f97d6f3317a919572b88e21cb39d9ae22c4f27d6e99c3c0e73f59c9f5b9662c5af1b) (k 7 15 0x25d3314a9146c17b7199a7c1ad6e5e96a6593659c3c4f8b35296ad716ac9042a333d3e91a2528ea630356d1b4fc5ba2f33a2899c3cd7476ba21f3d2f48d27ac6aba8e91aa9186a21f48d3c83f9ec4b1cc9b32c9997a8ea7caf5a90f27e3fa075107d22eb34fa3a87ccd9ab1))))
(br 100 (k 8 15 0xee1f95e5eca4754f445d332bdb6ad936cf2a25aa2a6da1a1b68193b5115e9dc544d9472d4b8973391112303bb825c6d95e7f5152d0f09d4bc0c6d9494f67f2d27e6dad6ae40d0d2a296a1e8a9628721f57b389d9112a4b599a97512a3032669eab22d6a2a4cb62ec50ee454c526caf81b0e33ace4388ad257759c775e93d61d6721cbb3161a0af8327b6f1626b40c5feaeb3abea5aecc58bb2c9e93b4b62a4b58a292308d715113293157a252619176f56c5895c751ac4a88315b25e86969de529d16fa1a7e2deada7c979dc542453e6592ec581931524a5a463aca4c586852d3e6196eb13162ed7) (br 98 (br 136 (br 170 (k 3 5 0x9d5d58d2c4c1) (br 107 (k 4 8 0x276adcfd491825ac0d17434bd) (k 6 15 0x8bccd970652253d99a5ea5892b6d4b9fa5b6329a10d4897b334d53d4bc9ecfc48a76a24659a96854a7cb360dc41b6a5d5d0ebb8ce26692d44c18b91796a36bb))) (br 96 (br 140 (k 3 4 0x19f0355ccb) (k 6 15 0x45c4ee2eb3a8686a969f87e26cb421e26cb6ce6b92f2927eada53571364792e5999f032064a9525992921e1a8bb2c09b6745c9735e5a36d0d45eae45d1b4559741)) (k 7 13 0x4b53ccf55c9e9368717a57a5cb4aa23c96a54922544b54b5154ca4a25c89264792455a2cebd12e15a9f32cc36bc0cb3948ad45529a0ac45797a3348baae5a5754baa6064ecada773f6754b624ad58866a64a98d8438ae4ba662b19))) (k 7 15 0x24467b045844b69281ab56225e4a8689a97a9d9035b93b4bac6328b88695b2915b33455821295899f1943622b326440d494950d266522cd030b381ca63225319888c11f416cbd40d63198ab5c4e54540e321825293254ab51943446606a4a26524a6ca1af193062acb)))))
(br 106
(br 136 (br 89 (k 6 14 0x26f3d33c4f66e4dccc9e99e2e2c5976bd99e9fcde664709f26c65586666789baae9daec17cbbaba7e99ce49f9ec5d6711d67906b725e9989f20d6eb3d6cada768d95b58c834759e77) (k 7 15 0x67aa41ac8f46552bb1769899e46abc5d8d657ac429616a3051a24a491264cf5192c45eada8e9193267aa9a290d232328bb44aa454ae4b19686556ccf2b667cf6422a4a52c49f60b142633d56d7622e33aee9bccc21e7e5298383183792eeb3dbd3d2aebbd6d8a43487678419228eb3cee9b0cf304ea2065eb3ca59ea66649624351913a275534509f33d524ecb45299f213058aa1)) (br 140 (br 98 (k 4 9 0xa0ae34d53d6958c6d93e6715c4f9b687) (br 86 (k 6 15 0xb39dc4dcee992259704f9fceea161c5093257116b709d9866da3c8b26caf28d9719f373b8ae3396eb9) (k 6 13 0x6d97b391b70f206c91372d4b16d9164daec12c839c9634fa1e43c8358c9f9b9761d49f2ec4e4dc9f20c62e6eadc3ca6a9ebb238bb2b90fc388327d6eb3))) (br 134 (k 7 15 0x9b2ec3495f0b09b936ad678b785a842073721d52c50a162976912b68ba66859764553d19eabcccabc2d42b89224fc87cb53927e9cc5662142b8a6248ce6924b51514d8aaae5da6739a093f4c523294294a15b90eb3a6e21d36cf1379ca1f1523a87b14bb90ae426d638a9128e922858855d88ea6cbb62966c11124d9421446315e509d6162ce33a6f2140c43cb51545d8a13e47ac24dabd76c9) (br 89 (k 7 14 0xad9dc9bcc45ca841dcb99b826d9ed38d6ad9dd43211373bb048d89fcc66e20650cde4226e7760e5c4f9068785c943311432113e5db066e470b9286622864227d825724260e1c162a19091228c8d10642a857227d82b7) (k 7 15 0x2c481b24c11b65ea1c9d88796f3b3b94226d5e2bc8b26c2bd0e2be1c4d99e2bddd372de061164196a5893657cdc3715c4d95e7721db616e5894657ce5494c57ab90ae58890a627717a572066761c136cf224ee40ccf672dd72ad)))))
(br 138
(k 7 14 0x129504bd0c333cb79494a35ca132d7ac12163a96e9a8816d9294857ab91029c99694859c0caf26eb7a1643b2d4a15ea52858140d6e14aaf10e4bc0db609d50cf351484b9285391435096a5cca57ad116a518859172d16f031b685abd5a31a40eef4148572165422b4c52d4b712e42d4a4eabc90af44b8bb2c936a111643b2da2c95648d)
(br 140
(k 5 9 0xcd2f5391424e966b527a92a3a8daec8d8cd5167ac518a92d9464977290b53167f0b)
(br 104
(br 142
(k 7 14 0x10f52c87a96cb2bd454fc6d992528324b9a5a5caf2ccdb5eccc5e86b5b89d2955e65c2c246b32b57a274b72f55ebb17ac514a629b66496f0315f55d7728a5acde6626ebeacd8bc1af25dede27cc9b2933515252d4a54c4a5dbcafb2a43d95621664fad4992744faf5762a49d2d4c13357918266dbca6a4266d958a16ea5abebbccd574e4a5cfe1711)
(br 134
(br 133 (k 6 13 0x9ed2c4f9765ed3d311112f54b2976f4fabe1825052952e9a9fabaee1dcad2945da7d6e57ccc5d94a64ac73f0a52856e296c2a4b5735d3e27cb6222b755cee5e8a55799739) (br 98 (k 7 15 0x12948503444225022a57922559888b195edbb3769444d794a4227b294d61e9f14281a342cc9b8889b5094b2b55ea5152528a921d422853e0f6a92b52e444d2153112d5292ce9bc855e252972d49babe06c928a14642bd) (br 93 (k 6 11 0x27488996439112056a9f0894fa34a29259ca4227d6ac9041a35422348b8893e57adcad09cacc893053136e6e27e96b9a46bd) (br 148 (k 7 15 0x17a81d6cadd2c4bd4f52eb73904eda57d506724e69626ccb8790d2110a5aa4a3249f2f53b3319236c7b9989d495754d6722dc8787a42572d266aa29c933a58bd32e1e36cc98185525e42610bd4e90a9a9ac6684d9b646d74815a8a525cad87a97cccd743d034e9d4528cd304bd4289b5a8599828896a9f40c8d2944faf53a7f) (k 6 10 0x13148d3517a9a8c94bc6da7e2298ccc21edb14ac927e6741152ae97a66ab288d942949f2f4a697b575dcd799d6c234a52f66751)))))
(br 102 (k 6 11 0x2942cca93ea7c525459ca7a4cec627a9bce652928972dc528f69f2d29bca5aeb10b75de6690a7213f336bc2c26f334851b4f86092e3da7e8da7daec5) (br 146 (k 5 9 0x484c1136579422634d4f48d4fad499a069d133485414f933217212d59242daea526681a42bd) (br 98 (br 158 (k 5 8 0x4a48da62bfac64fee34515b2a46d2d5925d89f2edaf21) (k 6 15 0x27c8757966588c9c69f48d09f285925da742747da2aa42268a27d1a4ead413b454fb044a68b2104eccd294868abd16a9fa4226eb4ade9f505654a68b4d)) (k 5 9 0x4a459aec5db5cb3ce49090a4ea7260890cf539ae93d6b50ba692927290cf68abd))))))
(br 98 (k 6 11 0x8e88130ccf94aa413e479a47b9489f25d4a67b0413e6199ea95e4caa4a5213e3a98667aa5292867b111b6b9) (k 8 15 0x50c44c9152888b736d7215d4216a896b8db22d5a2b4a117ab335cd604faa512ad2ccb9444ea15ac10f6409b6b9444fe2b4a565ca42258290952444bd224c936d724a8b35086496e6b56c3aa425cb6d5a0d69d6bccc2b6774e5292bca1649221928ed7d295498225c3a92d94adc56d2e91af4db5c8ad2943badc8b19260a229f6b8af65c2c12e57b6c5bd6c4b95e51c2d9225c8f30ca312d5225c7f42cc36082b43da74ee8f61c3db163f906b5cdc3dc5cb5ab665e16971524eadd72142b92b6a944566cf)))))))))))
  · exact (br 132
(br 105
(k 6 12 0x19a51b3c28d6767a8e9e893d4e2a9491551c889af3da4af480915406728c89e8d580d2d6350e6e4f65a27a66d0d63948cf4a647171274752935d8a2acd73562a67c3494a968094ad1)
(br 97
(br 145 (k 5 9 0x2b2498bd62a52a321a6ca5262b3411621e5db2294c5adade4993a95) (br 141 (k 5 8 0x2926c926c7232bd13c95a4e505192f67a951b211a67a84d963a32cd) (br 101 (k 5 6 0x4043c85751b14219469b0bdad947270ab51a7acf) (br 169 (k 5 8 0x4f56b56d2713dc1ab667a8e254a198acdb796f33ec72b) (br 173 (k 5 8 0x66a1b2925255a9b2719aabcdc49cc59e8d912e3d936c54052a49c52b159b2b) (br 177 (k 5 9 0x51c935bc5bcd6a3dad7b15a57d464dd8757c9720f0620c435454325cc5b799f2b) (br 181 (k 5 9 0x24e9527f3d18ecd2be62a4e57d5150d3f49d16254cf336f61ac35dbc35ade2f15ce72b) (k 8 15 0x117094926afc5eae9fb06b78632b95f4dcd78b0a31ccd610aa351d3a80adeab35655551527069b9b318a20d5f6ce0e7e4fc39a0cab0de33d7e860a362a4e3d90645d7cd5a4f432b9294044326d5119b43316de4a44daa2a188bb7b650113f51adec5a39ab28ca0a6f2767cac94929b4929559173366e286a3254668cf51d7caf99a67a024aaacafe1ca48cda3a7f3795dec544d6a38579ad834056f51c3b95e8b97a60d2ec533e5773))))))))
(br 141 (k 6 11 0x529925bd7b4b59ca99063992637b0f3d24e6295241b3480a2a67a5231c930a163a76579725ed0e7a29ad122d3f45ca90a1a1a46c766aac304cb20c934a9165157b5489313c49a546b59d8e9b) (k 8 14 0x1431cca189ed0cd650d9b290c131e87010c131e03730c78097aa30af51b3c9e93d9691d9b8a3939375ce2e26d512a44f90e6793753d8c41dcc529567323a2acfe5391d57d372b855dcd63a087f15d3ea3958b9ac72b24eb62832722215a5756ca7528a31cc834c937405394f5921e45315245a8d9e24ecf3157b2ba9862dcc5399e5e8e7530c726ea7b18a7a998c4653e2baa62f59e53a8c4a53752d8aafaa28ca4e76cb1325287912b5797a8767850902bd31c6394b4ed7a95b64a915e5cd454621a5ea8e5217a5295e951e495aa68b97b4b3341ad3e3692a5498e244a14a57aa3628951b262aa294a8d2623acd18ea311aa289f1ed46284d129ccf66a83292555723))))
(br 134
(br 105
(k 6 13 0xa0952b89339ca3b2914a4e57194a849123a9c923195549699a99a7235d4b47539335724cc8b42d23111155e9aac113a2acbd85a2ad1)
(br 133
(br 102
(br 140 (k 4 11 0x1351474d65aa8a96a7c44c947464ca523) (k 6 15 0x284d130c4c99e68ae432e5261b049f8eec925233e3a64b64b98ab61a6aab95f5654728eaccad5b257514d51d9fa9ea9851cb553a58c94749fcd55754d4b9394b1255c99294aaca3a7ea7b0e6711))
(br 165
(k 6 15 0x2b25489f51cd75ca92a09821565e9525c94aa36482d4c72e622a4af565564c96ccb51d1b3231b26889f51e233317a6296a54972a898268a8a2f5b327)
(br 172 (k 6 14 0x5f555325414a51d465352aa30d635ce8e2e47955547544a936535959294d551366472d0ab2e51d2a4c93448eca5519fa929ac9c4a5929aa828c9b3151b345) (br 179 (br 74 (k 5 11 0xb197358ca3a3aae306872d4745051d6481a5515b65aa6c45b2a2cad1519327) (br 60 (k 4 5 0x26c9313fc3915b8a32a3) (br 53 (k 4 8 0xbdaac232a8cfd27c1a862f6c6a3) (br 46 (k 4 9 0x24c7320c42952a89226c8c93664ea2a2aa3) (br 39 (k 5 11 0x23228a7732cde0f86c8febd32ccf325065c54522cb6a305f9fe1d73) (k 7 15 0x41ac665e6d73073a1906ab24ca3aae3665666c5b20db3106ab0deaf956179964193f879f9414a5254d62a0cb55cfd494d64ea2a8c24d5667996464b8a8b9b20c8cd7c41996ab518cc4d9265594351caf82727f0e55cfc9fa929ac9c5e96b155154641)))))) (k 6 13 0x1190c32d4cf13e95922bd475b22568eca572245715859224f3f4d53327f2d8893f4b5238c88eb6488ae4a932519baa8d41)))))
(br 101
(br 138 (k 0 0 0x0) (br 145 (k 4 8 0x67992d9192c54d52d13e64a92a6a6a96a8329) (k 6 15 0x13296b14cf05194f1d9f93fa2a5ad92a4c1324d119f4108d324cd6cce466855cfd4661ca49ca6e95a5a464c9515276292b2733751517464adc9c649332d24db34b)))
(br 145 (k 5 8 0x1b29499f2711950696a2a8c8299a5052951ccc9325296a8aa58d150666ab) (br 149 (br 97 (br 102 (k 4 8 0xc5564cf2228eb65394a494b24c1) (br 172 (k 5 12 0x29a8ea8a5097a96b65411b3392e451d46c927329) (k 6 15 0x364cf09397a8ea5b836c97264a8236672445395059e2d46cce4b89566bcce522be4bb652933f22a31112f51d5152d6c9115c992222d933e7375))) (k 5 11 0x1529c95e5e9924a93966947331925497268b3c669463366729)) (k 7 15 0x66d3751ccf51a0a9b0a396f3622e6e4bdeca399eab1561469b2aeea26c3a99eab8284e99eab66ccc2833333d577313366aceaca0b6b035decf61b2509825ca2e876326a324a54d59a49d17828609926cc14183294464e9a98acd2e6675b07b0c93db344da8e6753))))))
(br 138
(br 139
(br 101 (k 5 12 0x4d49b3156751c156c98c69bcd49b315273b2da9298a41d4d6b14720da23b97a24a9bac6a6d3) (br 105 (k 7 15 0x67c1dd62d5a0a9eccc953569f96f4dd4351dab99aac9fa2c68a723b9292e4d15ea237b0baab26692b3355dcc5a6529fa7a16266ca511111345566ac06676b2d65accf30c9399d8c2e67217a8ece5416895f4fc5e9a34359ccd948a0cccd5476031b0c19c9374e5338096b2f48b889a353) (k 7 15 0x556729e939575455558f5ce76a4a8259ccd94d0c50e722c4cd94cd4b98531cd624a99b5f0954e5924ed3d8083b916b194a6c336d5ccd363d93526645b1626eaeafd0d5626d3517a429b343bd8a1aaee614136537a194162ccc809726556d88cd4c199b29496b617b56d1743b193d56c62ccd25a9855866ce6bebdada8d25a9b315351366292ecf9564d4c566ca636c3)))
(br 104
(br 105 (k 7 12 0x5ec6c7b0999ec5311c0fe666b58abc36a8a8b23c898b1284ad30516cb13551c8ea4b534fd0b4dd3350d6222cc132e0a930b99f8c617a509268b2029ca4e35d9c939733fa185a4b59aa7f47858889437b4fe66ab) (k 7 15 0x27ccf31c63a4c27f8322d0619aa296a63916838d88da0cc61624ac6d2633413ac5412524a99b0ba1885d0c85a4e76ab0b133617330b52f438aa6418c6af33cc749c4c94a6e44c9320cb3d4d5b2cf1b1548998e6a4d42cab9d4d379ac4cfe28f35475254a5138596320c9da175393866de632cb))
(br 99
(br 101 (k 4 6 0x2b4a728c9494688af483060a4e7685946ab) (k 8 15 0x1377b2f735157271335bccf6ed5628ccdbdb174313355dcc938cda1dac9aa4e4f4cda1d6ca1d4c4ce22ba8ab30d67649b28c8a187c284915698a5c9bc4ed434ff365b11a499325e93e970ad6493250848b2632ab5189d61d2d4fd512a699c45192e67a50ca8a228ccfd3554d9b0b0a764a6a8e97a42cab4d67a278809b33d3584055649a56ce2b499aac5e9b2c3828c314280aad9b1b12e3b89761d163988b5ad0627d3513e64866b913eb52b436572aa9425a8fa8325d36272c14a51910b46582bd365262e44ff3654d2f0b19e56a6c8b20d4713))
(br 94
(br 136 (k 6 11 0x13749c5a53d4fe6a9293f4f53596a524fd534d64f0b18a939a641926519562a6b12553d85ccc498b56590b519562ae673b) (br 108 (k 5 9 0x8c98aaf33c9389f524d64657157553459295c5498db0c61c2c9da662be96d2496c6616a3) (br 100 (k 4 5 0x2330b22653b2d1b11d8da16ab) (br 140 (k 6 12 0x2d461a1691122811a68293bac93f4d53989b0428d0230c872aca348ae49daaea7a8ebf98a34dae227615667e28cb526a9dba29126ba965559b88ab27ed328ece46d5b094e455945acf434ee92b1) (br 92 (k 6 14 0xc891b42d9fb0ad2b11477513b9cc4d3d11655a77591394f55651ab36722699a369dd4d5d162ac9469b869ac53d28e7349) (k 7 15 0x11631b0c9996ad310eab22644da6cb0d3438d38289f2be263156109f9ca8f434dc147815151dc8b5a33b65c1ab33f1a651a2767286aa8fa6b8cb42e3a4fd25621f4234d3a49e4b513ec1184712053241428cee2b433ce5134593eb114660d9c2d5623ea8aaca0a51cfd4329))))))
(br 79 (br 164 (k 5 7 0xb5d0c4e9273554c30e82187298caaa304c39ac2c285519f8a322d639daa6cb) (k 8 15 0xa71b2b1135a190689ae4cd906c382d4b92d9939b4dc8389a6c16c8b4dc9b6096a2c616932764593f5fc2e4a6648d79b0d6971928357616a311966851b24b12e4b59f982aeaac4656b20a51ca51da18285bb5ecea4eaacb29394a4b999d6e6a505194d451b0b292329adee1656c8b42c4d54242ded6b89851cfc859114066b334dc9ba7f13b88ab22d7b5ad6356c50cab25d469ec2d13aeb0c8ca522aca358c471568324e7e22c60ee60f835a173f1bc8755a6ea30df639d9371834edab3592685cfe26cb08e9b93549616a1a6626c8b5accb6185f53780972b4a83354962753)) (k 6 13 0x50cc51969102dd6c7b26d866b97b6299e55a77011425a82cce501524291971912562196b1162b528ea129d32c113999a1711))))))
(br 130
(br 141 (k 8 15 0x9999266aac6298242b4c50ca1578a12c4ad669b26a880a537916367285962accb64d2426c834044cd434db26935306798c9dc4c9320c52907334d94926691a853b2329310149ae76755899a848c8af4933c9313641b658626c93126a9126b9a46ab65b1c58986315474f63215b50e724195aa994cd42049154891122a927e8e8f2a4ca5625089fa6a6babb29123336099218f394a4cf11633d335794ac36caf49998a1a6549652a549a1ce450ca59ccf462ced1d808cf404c5648c518ac36cc5c1ac7d20d5e638c74ecad324b12f49486947602c116257942cd5582868abd8b61f4fe63aa4549b4790ab12562cd304d9658c12f449e02a8a3a32d9a3fac5a6d1) (br 159 (br 83 (k 0 0 0x0) (k 7 15 0x64ccc1dd9b5cc4b4f9ae20256cce76931374d58a6c8939eaca4d6deadd2c2bd26830bd31d268b15b0b1cd92f336094a6a9b227d92518a52b58e9b11715ea911649b45626a89ea52b14ccc55eb4c6099a50d7a49666ab0bd315270a2dad5b2ad7b294d517a191717b25998d926c6ca2e26c3)) (br 147 (k 6 14 0x1532f57b65a76c726c91a86ab4cca998ec334c63a7767030597014469694a76998274c54f9116397b3332d860c14f98e54ca6473519e33ea6b193591891ac6cb9da86999a6d1) (br 162 (k 7 13 0x1654f5470bd9193648c9b32d86898c78e88cb2cc38bb642f5b2c11866389da9eadcd4a0aa55d31d5389a6f0113b2b656ef3239a93b63ca4809b2305a6276b29b3172e69dcd4bd13b49b46262773534652304d13664733) (br 165 (k 7 15 0x13754d6309ec657b50e2e5eaa64055b5466b1328c8ba92a1c74ab2a22f4c7324aba48cb2ae2e9ac8c8ba6a5e98227b1788865983354448b9531380b4c5e85eb066a688d169946558c55448baba63a6c7b20c8b97ad328cab888ab34e4733) (br 168 (k 5 10 0xc9bc9432350d3b4cc94a4a0a95e5833991cd456ccb2ae46a7a7644e66c71a6a0a26d1) (k 7 15 0x1172761534945d1965851ca66b2302a66b294f646ab17a66a6a9d95660d0c6ca528ca6a465492ac9b56d294d686c306c99f4391a3a8ca520cbab99f1950c9b14355d369d997014f62e276a94658e2872967d6f56ccf9ac4c5255250d6344d238b929222cf5eb4c069b0e7234d11609529b1835b5acbdada305a6ab8ba761a2d39289ea7269c5cc70bd34eb62bd364067735126d1898aeca549324d13664733)))))))
(br 128
(br 149
(br 98
(k 6 11 0x31e6c96f57e5a9b1473f22658ab22fa19e6c4d94f8725a9751c2c96a531b0b11fd4644d2754d3e28d8e8bb2ca0902aea529a86c96a4ca565aa295f93a364ce2ec3)
(br 161
(k 7 13 0xb5304c7064d94b12349ed06369d92d1a341938a3a4e9fabca2aa34918e669932d8eaac4f666a29492bcd91632d204c78d8d98e8b9b3c574ce4ec31414ec9695e9fc755694a8c5d4b1334a6ac767326b7b16b5ae7472c75f96866a7b2da88b4a932da2860eca58ad6a6cb42d65a50a926cd7e7f0b)
(br 80 (br 154 (k 5 9 0xc12d4a91465595f61ce45bd5f9ca9254cb44893a589529696a609ab33) (br 150 (k 5 13 0xa51a6825968aa6a930b46c519fca8a6c26d8689d7c61946a4c9ca9) (k 6 15 0x4c9623acf5114e5295f44f5b29cafaa52d428333a8ad293e54d527a54a4f7512746d0b9ed9485861d04d5938356b341a895345))) (br 179 (k 8 15 0x28c832bd1b0c741aacc31dc678fe21d0630c67c4cb88da43db4e20dab8d14b544b2c5195e8d843a0ca35584f98e836189a91a9390c7f25acf27f0b658cb31ca330cee7d156619a215eab22296b0d06295454d43ca6a43a0c218fe4b59e4b6167d2b59611043a0cb118ea35598661d4b57cab30c831945aa24c38a3a5956af9867d658ee232ea52887a2a6a2d461d153541843b2ca3236c33b9aa688c34a889aa6418e6cb28c51aac4e64ec33e8d458c7354c8599f1365885a6a93a37af66c9aa4e85e1c969b35f6187346c9695e65b0d935591c31d460e77318c5cd8e57a8d564e45048b93abcd9312b6abe4f54593a6b2d61a366b) (br 62 (br 215 (br 197 (k 3 5 0x99aad1b44c8daa6c3) (k 6 15 0x15952c2771357d6330e5a8da4e859694a6677f65c28d33a5a76ac99b490c14d92761957371565198773)) (k 7 11 0x535650c7a6ce4519872d186acc752913318263c4c58c2d3616a60c4d5927ea98e6b13359619a3590e832c463ccd562bc952d4d9162cd14ec75195142d45474a2a6b2d46c2548b5796a5294666c9d879d)) (k 5 12 0x3252a42a7a96aac63a16a358d1b44c6c95e364af99b0cd5))))))
(br 139
(br 141 (k 6 10 0xd399cf412ac2d954a4c89558a83390a918ac334ccb669415556558943505559eca4668d350e7b1d) (br 153 (k 6 11 0xd731c6b2c53b1826498e9b1ec8311162a6aa18b55149d30536c315eab136498b53055626cab619aad3) (br 97 (k 4 7 0x55cc5af633d4955d0d6332d53) (br 105 (br 85 (k 4 9 0x245692d6734b27f452977b5cd6b) (k 5 15 0xa5a86af2d48b09ecdd4109155cb59ccd51da593fa2ae64dd1d4a6c6b5a86a9ac4d5)) (k 5 12 0x49cd5370b6258d6638c14dce47b272b5a0c8b276a28a589333eceabc4c49cee728eaa694b2cab)))))
(br 104
(k 7 11 0x5cd3b24c9aa522ae4f0b2229aa4f330b52c4c72528db3d2713139227298da1688a6a28a5acd63a2728dde63218caaa9c589cca9a0c58d8e4ecb2f68895e4459a5a911475294e48b4392a252b8d15650b59c927a2cd51d5881248ba2ac532d3)
(br 99
(br 101 (k 5 14 0x9396a96971304fc4e5b735ad6356d531354652957e7f0b2972719a89c6c9ea166692752d46ab) (br 137 (k 6 15 0x14a61d4b25d36b53044daa42a5366098c46c7f679aa6b13673142ad15a8316a2f73353d5b9aa728dacea9b0c56a2c1ad523249f2955a12d364593354d86a3) (br 141 (k 6 12 0x294c93551d2ca6caba968d7a4cf44f27a9f9ac5267a79093618c324d731ad57670d5499061ad574b12d2ca3dd24a164d734cd561063892250aad86cd) (k 7 15 0x445499ec743474b5bd6762d57518cfb1ae60be2993653a8c45936cf5a53da1cb450e5aae850eaeb1cb55d51ab250cab6693d564b1b368b2906f5198355ae7270a3b38a38e9368caba5ec4dd0d6b10b45ad63d90763939734f428547439aa7228727ada9ea9b0c132c322260aae4e0acc2d56a33365333))))
(br 154 (br 84 (k 7 14 0x2c4c12169d90b658af2c4d333cc114a4fad467e7e272d15342d96ab95e1a74b2ad0b32e5b1d0576173b1971396ca422634b4c89b2e3294ce42a6cb315464194b32d7356d5369a77270a32c626609a655a5333) (br 69 (k 5 9 0x50d2754d132ac96b0c226c158956d30ad51ab6a998689b2ccf) (br 64 (k 5 11 0x13a3faa23c922cb35cb535442ccb51a26c312d6199e58861c656a95) (k 8 15 0x13354d872709e9fa5b13292acc74618c196a7f1925a4e92d4e44e49989a533349cab609aa49c28e5a93c2c9b182ab6195151444e32a9a4f391832d65a7c99aa29c9393ca5a2bca72ad826323a34a8a446923051daca321871349cab9c8aa91e50a6cab2268ea5acb14655b5cb52528c94665b14d524e8ea5ac34f9b4232b133da68594622296ccd0b6184db04a323294a3aada4ea990689b2d3316b0b2b665a6e85b0d3e77)))) (br 84 (br 169 (k 3 5 0x11d4e53749d33) (k 7 15 0x8eb4a951925799a65a94a6dd49e93d94d1442ca332d1b44d478e8caabf132268dc7489aeb45a08c5236c9a688de454d474a6e0d3d94cfc44e3b7b1459f864cb5298c90b32e3a2bea6cb53b4de264a52d8d9134a667711279fa729da52ad81973f8ecb53b0c5304c99fca441c9e161824996aab126cb8d885a7b2929341534cf6982d54a589932d46d3989d9c948aba08c5408c15049546929679935d)) (k 6 13 0x4b51d4a5275ad5b54c28ca19cc65a0c938ea229d8c9315933046699262d0c93948a393aa70b14194aab331115954d5065a9b8a5cb5378e860a6c8328e6713)))))))
(br 136
(br 153
(br 105 (k 5 7 0x35ca3906b19ae811295a90b2ad4b96a72bd106d1) (br 133 (br 104 (k 2 2 0x182ab) (k 7 15 0x9e8b91e569227299aaa6a4a7c2ad73c594266d73628ab6b8a32788329cab2c8b9e2cc535cc628c832ad733688328cee20cab28d032b12b35d2e4fd49cd89b1ec8e324914acd7558abb9893a7cc9a5b1c4b8fe519564296a488ab6092d4a5b2bd)) (br 85 (k 5 9 0x12a51a74b133c31ea226dc1b687d2c64e49cb29a84ad45351829cc9d422c5af2b) (k 7 15 0x9a962aea7c8118a9531c2bc265296293d335b24ea7c83958c527e6a5b467cd44ad294d59a96b162e35c7b1ad8e4d4c55eb0c1294f95b9c9af3526a63a7e9b1aec527f5189a4c9598e5e81ed29628b250895358beb89af2b26d86a3))))
(br 147
(br 105 (k 3 6 0x10b12d8598a94af539) (k 7 15 0x1cc8310ba98e6cb26c5845c94ec72f5494d616a315318d964d84f9930b51cec26eb99cc4318c8365885d4d362becdb0e4183eab3532dc2d472b0cb2565f8599e9492b42c16a58b44c78599e7319ea3b982f4c985962a3216834a706ab1732e655a6e45ad7516798a19f5160db24ad5757459e9aa8ababcac2aacfc958a363d04aa92a9fcd4a898349858ac99a589b262caeb62c6a6c3))
(br 156
(br 105 (k 4 9 0x16aa3d2d3d28e67af52956d53252d1) (br 97 (k 6 13 0x55d3727e306559064b9c6a24a53f4f551095b390d1a33e6a9bcac2aab4db551058adf559499f3595a335b2a29e96267d8d53) (br 85 (k 2 3 0x18356d2b) (br 149 (k 6 10 0xfe67a6a19e9522cc727d371326b5308d1fcc72d6a2bdabf6326a27cfa509ae1fccf26c67cd626a3) (br 157 (k 4 8 0x94a32a8ab71358d53226a3) (k 6 15 0x27e33d992f5713453f54418f6f5459f35a5c4c5e98e51a278312933e277b232bdabea8d8c8cd6d53))))))
(br 165
(k 7 15 0x9ec751723289916a8cdc6387f31d2627cc9898f632ca7419172d0c725b1789b06a9a6c19b3d8ea6a4fcaaa8f3596a8c27d474d55196cec2f65a19e358cc4b18c7b899134590621d3f27c5e98c9f8c71351aa72b1464b5269daac27b1d5566a9d8d9304c95545192a4f5555a85550649a7c9b6ccfcb1ae651aaa226b1d9e3a2ad92aeb1c8994659d738ea8eaacd65b0b26a1572d62e9aa7f4720e5a8e9a2d3)
(br 168
(br 159 (k 6 15 0x13731f06c30a322e566389e9626b4f927130c392e4e90658b0e5655dcd6b17344e569ad6c2b6afc4ca32bec3afa63e0cc39579395a329aa530b54c19655dcd4d95a6a8ccecd3) (k 6 13 0x65a264d947619562163147142d464194d33d86d91fc4c9b2b54a8a313f132acc345cac0abc1a76a320db358c536169e99e4da6ac39596320c975bd874ee26aba9ec7))
(br 171 (k 6 14 0x1374b67f132ac28e8e99258d134f861e0c9344d6b58d8f2d34496cd44f993299fc2c4b53585b06b1827cc796c2d3551aa628d573b) (br 174 (k 7 14 0x16735d651af3d55436569566174d256b5b06b1d1c5a4b9596573534d1726b13060992bd306b1ae6afb1e169aced4f05ad3e64ae29eac258eab2d1932985859d6196a6aa9c2e7642d6556d173652589861a2623ac6585493e8d630f16325695253daac2e573f) (br 150 (br 105 (k 3 4 0xaaa3b3f27f13) (br 133 (br 154 (k 4 7 0x59d555dd6f5053f2e747) (br 99 (k 6 10 0x18728cacced6f2575f12b9dabeb7d5489cf444d8fb1abf4118b89926619551872747751d9f06b589d24ebe24cc332ca3276c73f) (k 6 15 0xab2e4c1187a6ab2aaa7a30ab8d8d9363d8b2ad875ae7e58d73a3823d8d7344c939da7c6c96aa3ad628c30d4a58982d9132b595a540d9afd55619f895a8c955d5134ee9a9e9554ae8ebd))) (k 6 11 0x27a45cfc28e8e19f13af8afa9b1351cb7a8ea3282a6a8ec36285cd1d4d9acac13d65b149eb0d6d95d8c60d1333d3d6397a8ba6a51cab4d6573b))) (k 6 15 0x53ae434d8a85a52c10b518295c761694da427cc7628cb53676a98c5898a6cad3d4652928f35859a6cd026ece66b0db395aa64aef644ebe8ba528c856575aaa82948cd5669b2b466162174d4a676d9)))))))))
(br 153
(k 0 0 0x0)
(br 146
(k 7 15 0xb499ac9345592d2304cd34d639fca495a2618f29324d18dd455711b30cc134d1342e522372933da34519234da3271a24f855ae4d167857d4158c6e8e2accb24e7a32d4e28eb1a9f1b94ce445e7a2aeadc8d9e9da8e1233d1452a562ba96735e7a66d249da726ba8f3522666b1c5899ad18d91b17b5d2c54945e5a24ca09a2d330d73196adcec57d4da88b15c5815467b139f8c334e4f19)
(br 148
(br 142 (k 7 15 0x26d2662cfd173442ad7a15ccf24d8e26d458bb0c9e985a4967162a1e0ccd4f49ecfe2e27ea4ac53d5e98e34da31b0a32c460b3458979668c9acaa53d0c14fa2e7e4fd910596e367185912c67ea32933d5e8544c55067ea327f4549d1b27ecd4f58e564cd68c2cab9a2273378bc4c315554fd9a2bea0cfdb20cd61906b1cfed244cc1b26a1cfea250ca4b229eb0ea0cfe8b2b) (k 7 12 0x18ea1a6b13182a4a6b0b2c2608ab35d479a9973b1624194d4f58633225c83b196323a7c305815068a9aab49e96266b26164b545197639dcfc4f67e1af456169219b711d48335e6a3358e28a5a8eab1325a31b0b5569234eccb4f99327))
(br 150 (br 140 (br 168 (k 4 6 0x14d4e51d324d5069aa5aac2a8b49) (k 8 15 0x45cd9054c74659869f584b298ab927ea4b26163259e52d6756462946b93268e3251d6ca04ae8755966a5c82a6e2c74fdb16859231d17475b24d55d4fcb2b66c24e9c44d442ccb366e2b0c75393255228c9b24cab32d3e03cd9e970b51c2b61642d3ba3cfcd95e93527c9a93e8b336920cfb5a7ed31864e4d79e98a26d9f130cb31526b193655cee2eb12363246aaa55d12a65cd426ab125afeb4af48992ac78585593650d270b32d4e31c89a7d8a2931d325b2c1)) (k 7 14 0x58c2d6f29c4f9aac526b511498594e6798ab28409625290aaa9ab49a8b2446d43a39175946396ab967ce4085a954545d06560b995d05521435b616bcd04c16397a2873f9c82e4c129cc940b1c332e0a06569f0a1d54a1db6577104ce7656a9a885190e66d44b150460d14a898355a491b30e2ed9)) (br 154 (k 7 13 0x236aad4527049aaf51334792d562545498591b1e4b567b44344b9286a9a974758889b459f3918a3356f58af28e9ae17a65c2c85cee8e4754717a65dc4abac67a16ac0aba66dc4c5065aa4d1b496a5eeba66d1c5e962d78d89dd1cd70c3a39476bc6e8a286d328ccb17a9f92ac3286b3ab659cbd604cb4eef246d3b32e8e17a4aac4d1b2b3c65a9e7319) (br 156 (br 170 (k 0 0 0x0) (k 8 15 0xd115d306cab8a9a53a7abd28a9919e53d04534a8cf52ab2b2445eca22668d9541a2ac445eca918b55c99232da23449f13fa50b168dd468d94c734b49a884d9aeb10bd595495899b1b07d23cd759e2ea9a7e8dd2c2a6bd525a62f45b24c9f61d0e8e32c9f98f1348cb2a922294a5aae4c99e854abc7b22cd731c9b1535ea8ca294a4d8f68db0c62e96bd8e65194bb19862375f54527a98d145cc789b2ca1a6e659a2a4c8db22ac3eb2d4f1d)) (k 8 15 0x514a3d9d655055d08998669a86a2d455b9bcfc50d3b639a2364b1a495b9f8d931551a2c9c136b2b071330db2196a4d0485a8e2f6ca1029f22c31eaab6dc4a2aa6a228d4b44e822b266b0cacc2e92d934656196578d131d9f51256a73144f97a33c67cad7965a46d90d92f5499f868b65575268218e5eb668b0b938bd045987516ccac32e56d110b68d8432cc5524d951e57411b252d75a0c8e371d1a5a899a0c954cfc9f0b2c749ca8d249f962a8d65b212b45d498db6682236b3b1c8dace4f98e6bd24514a736450e8a669b2b1196a49b263d463a8d94b56e6f3f1438ec5e333d)))))))))))))
  · exact (br 114
(br 140 (k 6 14 0xa32dcb32aca712991a6255966ad2541d646a0a84b911d5045992f6162d6f4e95b525355ad655655f17a36d0547a28b35c85fc8d2f8db1499a5698a46978bda084fae4812ae3ac1) (br 160 (k 0 0 0x0) (br 159 (k 0 0 0x0) (br 142 (k 4 7 0x5ca6ec117e4dc6c872742fe36c5) (br 141 (k 5 15 0x11c5f418d63d9164dadcb52e43dab652a8e49c7b58e46bf2ecbd26ab0969515339ca42c525ec1) (k 5 10 0xb12a4b3081a9a76b09232ce52bf17eb9252bd26ac5276c1))))))
(br 156
(br 104 (k 7 14 0xea7946caf23a968b54694254ca496a3a83d442fe534723a286533d2b65f89b5c96e598d63ac7d572468e93f48e5244cb54a52dad907476a2a392344d514767a2e63e9d13746e5a958b34fe5293a462cd3f90a3e8e84fa754d0ce8e93eb5888af27c5f1c44e93f5b4de0ec50a15a45c9e4b5888b54f48d90a76a893d8f9118ea5a12eb9244a113a96a42b312e4fad626cf) (br 84 (k 6 14 0x13554d2199a522b54ecb2528fa56b712949d1f4750e51a0a4159650aecb52bc2b54e4cd054fd2b4e9215da3ec113624699c6d055d911475134154ebf) (br 89 (br 95 (k 4 8 0x2bd13107a9a8a6ab1489a428eca51f252bb) (br 81 (k 3 4 0x24690aecb5) (k 7 15 0x1d4a75453d2b49fc7c5267a8fa744ad2148d07a991941d53b0890c4d3d47507949074668ac508120ca525a8d1e58a3a93ab92228ca0abb2264166a414bba4a7e4a642cb2844ea0a276264f513415822ec5da74f2d50b5978f29085ac860e22c735ecaf16d33245218c92141d3f8286d0dc9dccc91524586a6a5a3eb548626cf))) (k 7 13 0x14e52b14ad2bcab2dc56b048cb3c4d8fa5d96e60932558c5529462d5190af29d8a5296a8d0da4c9225a9825d1f4294b567d751d40c8425ac5304a733e0a1b5692d67aac94615f334fc12e9d2458a3149167c4ca318b055666a15e5d96e52b149918a8e91ab92d4c68de9e94ec19084658a67a1d3d19e60c86569f))))
(br 144
(br 142
(k 6 10 0x46c99996a70b92f582bb1438d93246e7a99a6e26cb34345aa7cbd5cb143466e305355593348d1327cb341d7250cb93461acf2d25f92b8399e41d6729)
(br 149
(k 6 13 0x4f4b146cbb46496c7c4f51f54ce630506a189f9992929c832e54959a46c5091c491f46d82bd09926c9f6284db14d63fa6658a3e9db44919234a61a8f95d435234f6229da32cf)
(br 93 (k 7 15 0x8d27c469668cac4992e49ea9491845a4cb748cb53694a3b919224a54f9114355d4151959b14316368fa3292af448d521b5164a566bf059ccd1f369715ad1f5051948e5a3e97a2ab115067ac120a8ca1acf) (br 170 (br 72 (k 4 8 0xcea328d20a89a228cdb48c8fb5d2f50d) (br 79 (k 4 8 0x314b1294b92d4a92f4c1) (br 90 (k 0 0 0x0) (br 51 (k 4 6 0x314b9294bd27a5eb044497aa9) (br 44 (k 3 5 0x9944462a14a927ac1) (k 7 15 0x265111a286a148c97a5cb04a918a5c97a4f47d2f5824350a54a0c6294a2e4d1094313a8d132c92314aa5e8bd5493d2f58213083689665e9522a4bd608845e90a548bd608d12f4a917ac13a8bc419521f52d2f53d608f4428bd46449156a9da559524b9609524b)))))) (k 6 15 0x2f50d1f42a36f21c7f6294e24c7f29e524dd434fd072273b678bcb1260a221cab22c9328cb153d25a46a1acfb8a669f)))))
(br 150
(br 134 (k 7 14 0x32caf2dc659725fa9caba8a2b49f4ad474288cab56317f474ac38cf4da51d2b3cb1455e0ab3a8a46d7ea586d17ea9275459e92346d574dede54d355052326eabb56b6a8aec256a89e6b29ea0a28b472b65e1fe26cf1a24e95a49d233f850efeb1aab13227594f4bfb4ca45daa22949d2de7a5f9a2a3) (k 7 15 0x2b651aa2536671349c438c532d514ce2658c6d054745d97e2fd134151da4aa45fa5e1b4a34ce268e9fe8292f19e49d714fc4d1d23b05a486255db496aabc4c2c6bb2b5478fa4b05a9acc2ecad147998daa290e51a7c599468b8c9525a4a94663e91cfc2e4c1316364cc878ccac097a3a529f47498cae36518c52dc519535bd273f87f2d4a3bfa7c4faa28fdc454a92536531d89aaad1))
(br 141 (k 8 15 0x1354351147482d25191a25e92b2f4bb998ab2dcfe18b0717e5e9ec62a3e58a5c475255e9a286a252298d4421d2f2fd3d628ab2b57127d2612265c3498a7cbd5d84f52f8693ec512f94a32bd176d53453b451968f848b2c9b5895e5c8ad1448d4153d32ca89e465ac5762751f2ecb15e92947c4fa56b16882194791aec9aa62b15faa49f8f65e91d5c51f2741272926ca54fa0ab168848a3ad14ad8ab504ea7a9f9f84fb148f2a4b92565624ab1474bb2757ac1) (br 147 (k 7 12 0x26b1f25292859a9b519ac4d1d4ac2fe62a48a9a8a8a27aa8b2d3a112a4973515158a21d132fc5fa27512a29ea5e9d94c340a32767acb344c54a61a5a982ff27e2f50da290a51cbb47428e99d756289af51f28e4aa3e5ecfd823065719) (br 71 (k 0 0 0x0) (br 162 (k 7 14 0x176c6a8e98c45352227fca52f4951f0d18fa5e9aabaa4c149ac652b167252aed652f4f62295856495a3a7b234c52b869675653d123118f8931725eaea9521a5e982bf28c5f92a60d66321a254ab31f435494bc60c660b3f) (br 165 (k 6 11 0x88a8298c7d354bc2ce232b2232923e82c94aea5697c3492a222f57626b254bd29a38aeb45358e84a4f653ace5733) (br 168 (k 6 9 0x13d13d9797395c4531414aca7a5653d88a0b1f14794a570d09ac9529839353449ac960a2a497d1c8fd8cac8a99ecae2226b114a4bd8e84e9533526ad15262733) (br 96 (k 6 15 0x4e957193fd072222f64b5309527e32919fe89a0e9ea4a989534911947eb29e9632b04a97b333fe329e91997a6e4c53d95919929495052533d3d3fe464c5258f9258392f47d252a60b3f) (k 7 15 0x1494f5314151f4ad114744a52b868bb2fe2282a3f3f27a8ea2757133539055d9624ad414d507415190a4cf622828a7c45058e85ccd5492552b2f633334ed745d563554bba4a560bf254a9346eb113fc92c167e4452544d1dab84ad9f1141525474a92dc29e2292ae4bb2f4bf316bab5))))))))))))
  · exact (br 136
(br 137
(k 8 15 0x5654946448cc1a4b128cc9cabaa6a8945a6a9e2e2b333d2324745a5ca4a523ea994d53cf22c4c1a4a528c8911fca354cd46894a66aa22fcc5509193147f55ca3549454848355cb330d83391462ee8facca330ca2a52bed9d5728aaba9b5f3d83da74264a957d66ffad84ea5247accff1823399ea6a4e965848bacf4516a5499b29659455255b30e373313e18a4aaa46d61962314d132d12132c3528b12d4c332d9e6089c97ec349e4737)
(br 145
(k 7 13 0x33ccd30c6099b1f0775d9626795e29aa92bcb52c5862dc9713a54aee3ec53448f0b15d862a9a8ba52a961afc9ca321d447cbe8ca64cf4e95b68d1f2b95b5cd4dc5836ee658d148547ce6479315348fab699a992746652b3)
(br 109
(br 101 (k 6 10 0x26c9908e62c973ea624795659aa453897a429949c895994d54b14989024b9526188a92eab2a54ecd) (br 97 (k 4 6 0x771ac5496e8309d6295258acc9b95b8bac69b) (br 93 (k 5 11 0x1425a93a3593e3b94ec50c54cacc53a3e59aa4b1) (k 6 15 0xb105096331266419ec6d4554e4b827ca723c83b98d64ba64892a4b1598832cc734db148f8b393a36b7))))
(br 141 (br 97 (k 5 8 0x4a8a71f20c9493226f695ecb554a6c4c4974cd525a982cb14a58a2abf) (br 77 (k 5 9 0xa6a8b3749c31a2f630a732ca16296e5d97e8319659d175fa3e93) (k 6 15 0x16e5aa9c8f25454e4e25afc46489234952649d295562ad52294a95f98a315275ab2d1f0c18fa6e2a5962d57ebb))) (br 93 (k 2 2 0x45cc1) (k 8 15 0x1274dc97a6f5304c5223da82b5304ab1b54593a2e9329e2d489344c530448aa54593acc5392a4e94a5497e52d3147d4f5cc4e8b6a99ff5b0c52d4c14ca526b1454a5534c8d16794acb5995b0cf5994a4397ecb41854b456b304cf0a95a97e60b2d2633ccb5188d2a431952c1294b524e8cb3c26a7f6093a2347f5a94a16698896670fa7f23d52cb55ccc5488347c3fcab54982b303b9fe995995ec52c454afe66c3))))))
(br 134
(br 104 (k 6 12 0x2e446932a929cbf2cc5c89ca634d5649909b4c8eb41132679372959cac13e46902b52e4bf14b534d224cffb8ace525292947d2b4b5458bc4d1b) (br 80 (k 3 4 0xa52325fa6341) (br 84 (k 5 11 0x50c9724eb354d9625c892ce262ccbb95ca465a573146c262cb2ed2b94a3aada3719) (k 6 15 0x36d2b46cad122a0a57294749598689a362534117f213493f535413a8669862cdb7412446285aa3ac532cc344d6632d2e9fc853256c95cfd022cb211974152ae531))))
(br 127
(k 7 15 0x1cc930bb23cb722ea699cad5b04fb45364a5312c58660d0c29a9b2cd864882ce52c35c99a628b92f4a19085a98a9b20c8b1625293226d2b94acda226b3948583135042372958a629c913608b368c545c976a08952cd416198a2ec8db0cdb90a6226659ac72b52c932ed2346cc344d831d)
(br 138 (br 104 (k 4 6 0x48d3b1672b1371b32d41) (k 7 15 0x5248dd65652266d92b2fcc344d3ba89132cebe5b94f93ca4669ba94a47411866297ab68ba44dbb2113b48d1390a844dd3b30d1348e42544b7315219c92323e82c12b246d13609372751b5f5599182f692b2a44815865226f2332cab4a68319)) (br 163 (k 0 0 0x0) (br 140 (br 139 (k 7 15 0x47493a5a4c6a24ce7f2962c659ba206c37d5bcb0ade8f2669d2ac48c811a65232cdb4acab5ea3ab91022ecab5ea82a10ab9a97a4fe3ac1089a47459596b55e6696a5e56571484b8ac3292c26ed068609328d973309bacae2586534348e7e99) (k 6 9 0x4e56661af48da6e2cd4232cb330cbd60cd49ba4a96a6a9988b26e724aea31d1322f4a9408992f481b08b3a88cd2a522374b348d7329)) (br 137 (br 148 (k 7 15 0xcd49d452319a2cd1b26d8667ac430e46679c426ca713695acd6279030af4cd27dba58858906c39199e8117a2f56289059ac57e5e99626d9e91102488cf30d629912b67987210a326d622c59e14e35a8c9b5a8b15f84091ab526596174a1a6a939ac3f04934b3aa2ae21d92339e24549369759b445a54d49c4db74b3be8a3374b31629b17b512a6b229cdd4093b4ae46b9) (k 7 14 0x11d54d4d48ca11335a66a5463ac1162136399166e946b11866799660af5659d8c550d27918b12be60a7aa79e45e94260d65399a951314b309ba8abe598c12cd2362ae63b2129a565612a66a29ab098335a4a7a2c28d8ba52903359c9494e64a2c52328a9ccd642d1)) (k 8 15 0x62d64b92648fc742eca330d7e478c32acdb46d3630460a6596266db8fc84a91253756252a3a0f2b1476d217e47a4a6eac6b223eb1475120e2669bab1508a5095a699a6eac4b49bb1d5486e912b190cc4474759885f1ed339f8a34ba46234bd6e8dd0dd40dc493d0561545720b9a1a5692a3f514c51232c7120c91ae522122b0a83434ad1f4c92347e422365d99e6ea569b1766ec7c3763699a46bf58ca4908a9266b56585a93260952cb2bd1f49a4611a9a9525fb2d46d1))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1.H3 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 112 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · exact use [(111, true), (126, false), (117, false), (115, true), (128, false), (116, false), (112, false), (114, false), (132, false), (140, false), (136, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 116 = 0 := hmem (116, 0) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 115 = 1 := hmem (115, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 141 = 1 := hmem (141, 1) (by decide)
        simp [hcell]
      · have hcell : c 137 = 0 := hmem (137, 0) (by decide)
        simp [hcell]
    )
  · exact use [(111, true), (126, false), (117, false), (115, false), (127, true), (131, false), (137, true), (105, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        simp [hcell]
      · have hcell : c 128 = 0 := hmem (128, 0) (by decide)
        simp [hcell]
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 138 = 0 := hmem (138, 0) (by decide)
        simp [hcell]
      · have hcell : c 106 = 0 := hmem (106, 0) (by decide)
        simp [hcell]
    )
  · exact use [(111, true), (126, false), (117, false), (115, false), (127, true), (131, true), (113, false), (112, false), (110, true)] hsym (((closedAll).2).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        simp [hcell]
      · have hcell : c 128 = 0 := hmem (128, 0) (by decide)
        simp [hcell]
      · have hcell : c 132 = 0 := hmem (132, 0) (by decide)
        simp [hcell]
      · have hcell : c 114 = 1 := hmem (114, 1) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 0 := hmem (111, 0) (by decide)
        simp [hcell]
    )
  · exact use [(111, true), (126, false), (117, false), (115, true), (128, false), (116, false), (112, true)] hsym ((((closedAll).2).2).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 116 = 0 := hmem (116, 0) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 113 = 0 := hmem (113, 0) (by decide)
        simp [hcell]
    )
  · exact use [(111, true), (126, false), (117, false), (115, true), (128, false), (116, false), (112, false), (114, true)] hsym ((((closedAll).2).2).2).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 116 = 0 := hmem (116, 0) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 115 = 0 := hmem (115, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1.H3 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3.main
