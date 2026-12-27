import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H3.R1.H2` (p = 112).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2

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
    ClosedState 112 238 (0x88000000000000000000000000000, 0x111140350000000000000000000000000000) ∧
    ClosedState 112 238 (0x22080008000000000000000000000000000, 0x840280200000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 104
(br 135
(br 85
(br 105 (k 7 11 0xad97c9b095bc93347eca1e491306a2132a59ea9c10f335392f95a866b0be4d89ece5514854e7531aa09364c5410a31e68353237470c1266429ca633b8fa24167354951d998a526cb34e55b5de7a304b38fa744a946167534ee8212a97a24659fc9d5ea3b15) (br 141 (k 6 9 0xada5698d8c56d4e95a0f532b7432568396723ca153a63332a699939485319a89b17a5ba24a782c7c276d21533350e0e4ceb650d5b47d934ce62b1) (br 101 (k 7 15 0x27695da459ac6419475b5dc4f66a96a3a49cb3a0ccc2347fb3b169393525f632ff8b49e86ad96317d27a59172cc7f27e762836349d3b95831d0c531cc834db3c3c898ad45ac84a9448be2759e2573383846a75212a566b1096cad3b3188f4c66606b4e9228d59a9c53e4e4da5715) (k 7 13 0xff13d4bd3a8f99e58cd48fab7271511e5452653a3691d4b56a489359ca3458aa45994e2978368d6354eb64d66227283cd5254c6661535141d3125a9091298cf459d6d620fe4da4eb594b41131b1cbc98a873b1394ea5a6093348cd59e4ec4352d5c92ad1d0d3358c33d0790a7a86d4c30742b58b33360ea1a7298cd63e2f52f26497ac62b2b))))
(br 105
(br 138 (k 7 12 0x5996e4e467528a53ad0412f5996f6f0452958a669966096f2da0a64524a24089d4c9392df494c6e2d0899262a4dc72a4ed474bf12515312d351be92f23f6f0945119e82bd12d4f69e979399196f9da671d) (k 8 15 0x54491d657d595490bd928eb414d452cb42ccc1a0a72992471d2468d9739d882da44c8ea46a3a9ac8d319e9532c295a6b3d26eca56541416b65a55b4c49dd1ea2a70a32273b21e6a29487928958e92b32c9dab695acc4cae54e21cd6277352f51d415413a8b090a9a99a65972a73f885282a4a4a9d44ccc1fcee45a0e2f91e4ad664d8a322c8f26cb33588f26cea23a82adc3a92a82a949953889ab6459139da564ed2b9eacc4d676a30da9b4ec7c4ad06478ee10e754148123a992344ca954e14982a423fe2697cec06ca745d6c6b10d89a5e90cad661323391e4facc5f1b44ca2436a9536c5))
(br 101
(br 138 (k 5 10 0x12b2ca3a932528cf51d334ee828ec9c95a4e7f5b444d628e98e9b) (br 103 (k 7 12 0x2832d474a8ab2a4cd53923b8b0794e89d58a4228c771ec7f25ca75a983611352c50520a69a4ab24d4c19c93345182468f24e9221e5435546b4b92725d0620c9ec4d360d63d9063793e8d49d66b913547572518b35294e4857a25691a5ca5272a329d6b0d) (br 88 (k 8 15 0x28d2341c31a7691a6250d1b4eea249d35236f26b1529696146ea2a713d1cca39885192c636e93b839fc37454a94b341ea21fe838311350ca19cdba50e6250d1b1cd13529432a566839692942a535b4acc21967315de7a4d6476f1163c8792a6a21e4a92653b6512d45d274953152d462624594ea959a475b25ac1ac6166b3af68f31c4e9529f1fc9ba1ab609b6eab7438d963a588d9674391d1c17b519aa5a525698287fa089d9fe6333) (k 6 11 0x46d2313e528e65a9355e98226a28d3654a9451a6a8d29686a6abd14196a64a8a7291c753b3d11a2f66a5494111a4094a545414e57b350c1a8c741fd275ec953b33))))
(br 81 (k 8 15 0x49c54abe93a5f3b56ca5a768ea6a24b5b539052644d9fcb5e5c5456683a9c96a6a92a436f24365082d465a938bd4164b5b58847696ad8d69da74a5a76b199887264bd0f650533b5c151d2429cae28ecec276764dcd63e4ec4ea76ad936b310a4eac43da5ea9a3a9dad44ed5b1bd66c7678bd18f1d15196a4f418ac4c9d949a5ab62dd3553a664d5434e896aa7434d63e29743276b5cd423907276792d277275b62b23) (br 89 (br 153 (k 7 15 0x1ac8d54d2349ca92ea9789ecd51db0ab256d27a09354552f9ca633b162678be4e9822d89a92e8b92d2354cce2c4562c4a91d8972c4d612c2b0ec4c9ad4e1624b18c69514c10ac5b47d2c4ea3e5ed3b678a4a2f514e51a2750529c4e8c241549eca08b157ccf9aa2f2b) (br 137 (k 8 14 0x5bc0bc9746a4e4dd6c6a9326b0853056e415529aa9c415ab60cd61e4a95393b52c9bb7aca274a9adac44f545b4a929c95f4153ba885b1ac8bc19514f54e1832125a97d46de272afcb55152505adb1496a8a4b54b90a7225e8ecec7b2b296cad4ba889ca772f5c545b282ea6b46cec4e90a48a6ede25e9b4ec97c152325a82b1527adb3c504b1ad91d3594e25a33d051d628a0cec7b31833d051d4da4f1523a9da6a273851834328a60b552da093b475a15d6c24ed35ac89aa7254b149da971da89595f4a54d6431f) (k 8 13 0x538d667a0e8b47c0a4dfd4e35cf69e4e63f4b24aa592f9894b9cab22c458b16835b18364d233589b49c98952b1ad8549499acf49e9535b538a760c4b54e35a933d0bd98a7296d6d8a1499a91b630b94e5499a97c978d6909629b49d9e48e2a24f414d63f2b127a584956d9e9acc50964da4ecf47e574322a8ea96aca6a4b6629c8a3a2b4f50ccf9092f2c42a5595398a3163e50d9f214e44f54e6798aadcb496c5457d49ac95131549575439ecd6573b))) (k 7 15 0x15313b4356d1f18a4e94e14e639223dda5935de3e14e971eca59e882b14b1ad9ba2d4991024eac48fc762a052a76823d94148ae4a111f3b93e27d8aa713ab167c4c3155b64cdd18a4d57258b3e268aa3f2b))))))
(br 138
(br 148
(br 105 (k 7 14 0x16e7511d3681a4ea2c9b52d2bd0a9932c0ea49abca720cb74cb345796f4bca32d32d59a744c93e908995394257b140b33940847a3653a053e2049d959131a5218ead45aa3a29e65d557d0f495a84b51b665a9e8993797e1456eaac88a3b496bb11d850a825ace48da475551c4490e97942899d466a2651a7d1db787f16adb21d75247214bccebd) (br 98 (k 7 13 0x7b89a8f5b2b66b54c2b69cc4cb148567230912f51d8997e909633b2725893927d1d62e269da2c58a2f2b09f2452b1331d4e6269b2728ea9223a4cc4c6b14e5095e5ab349fafcb14d97b1b042922b326c4dafcb7052a7408872249124c48acc4d922b710a8e922a73492b12d4293a48acc4893abf12d4299a4e92e48a9d321ccb325cb729d7a0a766ada968b5a6a7c668fa5ecad62db) (br 91 (br 149 (k 5 11 0x11306b14c9b899067d0571fca789ec52322c19e2653accab) (br 141 (k 4 7 0x14e3596224c835fa6cdb1224f8db9ca3b13) (k 6 15 0x2c52d5997f5b4dc6697a55d272ff4f4dc96cec93edc9bea49de353e2cd7959ca1b18a0a5b2f4ec57a774f4de724dc9b36d3b8ec4c4588b3daaec5a6e4da76ff2424ddb625ab3899262454723))) (br 77 (k 7 14 0x4185994641d6d7f4de4e56d379db6cff1229ca3a1625398e5aa7d1d4e67631cb54347d2866e16adb10293a996393c4c5796a538d60a13aa3a932657e24c9f588b52c6271b06745efa5f4de45ca76da8f2b) (k 8 15 0x11b4cd2b20ca74fb6c9599eab2268ba8c5faa641926519674362609f6d9cc8324cb3926869431328cfe0eacb36cab28c41926518bd2d4b1899c456244b517a5088bd4d56519fc7254c831b650c4c899b68ba8cb3238cb31caf2aca32ccaa0dbb3a1a9d9671354d17196a9a0e89c6c8b9672b31d4432d3b56d37998bf19f4857a51ca327d625ab2c65af69dab6b3919534ec9da637f28e4f9062a8654b5675b093aaa1a98cddb620c4fa62cb2ac65d6e3617e5897b711b6ad9968dd8e2727)))))
(br 156
(br 142
(k 6 10 0x15157c97d8d7325ed329a31ccba794f31e3e1b6c547e6e54637130c72de26839138dcec8d9a6afccc9ba3647da63fd3b46d6f23)
(br 94
(br 98 (k 3 5 0x50dc434f3a86a2741) (k 7 15 0x256376e2a6a835112fdc883408834c83ba7aa9d145b28c66da4509464e93eb5b88515a47916a51b22b4dc499ca93b4bd2b44d1f0cdb4dc712625515dc6f47c99a691347c67a0b4c2d4ddb8855a24a234cdb2a6ab28c7220c9f245325a45a833712672a47d473ff12312bdaa3711445096a392669a48e82b7))
(br 166 (br 58 (k 5 10 0x99624284724488dd546528532b757c1e4a14cb4c50d4491a6741) (k 7 15 0x67a84ce4f85261304910675a9228918a590da2ce243e89a2dcda1b5423286d194c53ca5a99189224911c8b2314420da48d54655a462a852d4c9745b88a268ca368b713e41b4d4a5108f9759a3686da3e96c4d534eccb4cd2334d4b41)) (br 160 (br 82 (k 4 6 0x89a46932fca9cb4a989334d2d246270d) (br 58 (k 3 5 0x48c91b346d3750d) (br 110 (k 3 4 0x2dccb4cd5f) (br 134 (k 4 8 0x1758a2656ea8c4d5334ccb) (k 5 15 0x15f546ca28a744d8b43d1146513448d9a5d2a25bad46d314b0aa72d))))) (k 3 7 0xa89a64dad29d1f58d)))))
(br 164
(br 88 (k 6 10 0x13341c498d662aa699c6d23071b88b3a689d4c8c54c4b8aa2b2955125054d3ca7c99a46534714f8551249d4cd543eb3654d074dd1ba38db294af96662d34bd167658ba472b) (k 8 14 0x2d35d2aa59912149615adb4aa93e49d374cd2b12b69c1d1ba39710de91374378866ecae7628d27256d33164649d518baf44886dcac8324492254d2244c56341225d668db5512a62da44198b2d4c92b2aa5aad2b099f275ec9583ad357c3caaac55ed34224912f6c626644d236340869accc54c4379366ea453222691a67633386ea24391e4b7a2e276e26ea645b956bd2953e18b232be93ceefe3057513aa51babd246698ce99a6466abaa697a52a7eaa24eb3ccd5b26f2341e8f4120e1564cafc24eceb99973d093218deb0b6cd38d88d98ea0ced2d55cb39a62e33d12c6133d8b3789862aab3727a89c6cc7959371559bb4cb7196ff46e471d))
(br 76
(br 144 (k 6 9 0x912aa62ad25573214712bd1691e6cab12de8b9234ce8e4ceab412aab0891a0e89d07123fd612aef31d) (br 160 (br 180 (k 5 10 0x9d2bc62a4e98a5ab7a668ba7c91a4e8b93e9692e98d8c8fa4e32d5791a6747) (br 204 (k 5 7 0x1230c59194528e268312741abe62cccc2ade8b8a3969174b6669f246316671d) (br 212 (k 5 9 0x9112498d8d7f20e8fab66ed551d1374c51f44e4e4ecab36d6e4cd2344d8a24f4727c79475a789) (br 220 (k 5 10 0x11d2767f0ea3ca3a6d2269d8b7919969123a4f89b488f2a30cb47cdd44e4e6998a8ea8f33) (br 228 (k 5 10 0x44d234cc49d22bf875aa933a3a3a931334fd5344e4e36d6e62afc93c5cb8a3b2d) (k 7 15 0x93e748ecf5b52aa8ede42dd276d8c59189fc9d961162a95e4eaeb7158d1d89a44b1989aaa8e8e893b6d2324ecb44d223101cc9c9b2dcaaa3ac5488641a789aa933a3a3a17e49a2f2726cb74892449d4524f335987f4cd45699564cc99b4c7f65b0427cea1376348933a393b48e3a79)))))) (k 5 9 0x5528d6912420c9f2566b6989162a4ebd12f9393699a765b9a7652571d)))
(br 180 (br 60 (k 5 7 0x1474ac51e9ab1163651255857b310bed1c91cad7b2113e4893348e8f41) (k 7 15 0x5f57a2ce66d1e9a4b49d2769eaf6e22f4cd3ad4469a4e6294727695a2e50af6a269123a392395aca2cc8448d7a5c491a2f0d06491274bd17a594f891dcc974c6c62f5274cd23a3d045c56595833caea2aa866d44893a82a6a39ff5142dc48bd35652753e5442d6a2892cac2909230b7a2f3d5752d42875668b24ea7e82b1)) (k 8 15 0x95d44c5262277514c712274952f6eab0c7434e628eac36518955e3b4d089a46911369f409138ed042d55537495a5f7d4f57a17a86d954a51cabb225aaf41e96aa5a688babb3b44d2b8e92324699a7c48eaa8317a912de8bd8c99a47471966162691c76821228ead45ed54dd11d245b647c75698b7314d391848a4c516162741b891f5c445d2d95aff4d13b4af121e52da686537479bac746250daa886aa7555eac6bf88319a9f4091348e3b41bc8ba848df4b55c525c4af46da7699d04b8a563e97ab10926096e62c766223b41099d1cbea5f2b5e9622950d2f547a09134ad238ee264289))))))
(br 130
(br 142 (k 7 15 0x419a71b093a889348712c093229d13556f248537143a8c6ca1966aac5d13ac8ff49e8245cd398ccc7fa4e998ff41da614f512869ba6cd34ce3625b515256589b144fcdd8da66939070a198b518dcfd3349d6a14b4ed67273746ea7f1b287079088da77072cd3f96ca446d13629135389f94eacd453160cf49fa5a34e66151548b594cfca8ccca1cb5b64b52989c7c838cb1971747e6630626cf) (br 163 (br 141 (br 164 (k 5 11 0x83a42a8a7e6ea5b294f459d5523cdd4d52241a9c56d374d98e9a9b6c52a69989f4fd2645956b1) (br 148 (k 6 15 0x32c5b4cba1ace5397e8fda45f2865f9b47b1352a54355871494a720da62a4a72f4b565c1c5a922668c72d65a54e8b5b10683b46a991f69a673f1062c8eadd) (k 6 13 0x3149998b51604b111f436a29e858d455237de45e4bcd564292a7a8915371264aaadaa1a1a5152d277218fab69eda429cb14f6d24cd846398a9ea3e4ccd320c4de661c9524b4f54f59))) (k 7 14 0x266a9a9669997212521964966b333155f25262a96d350c2f58b52d4e94a86db90c1d2f094b6e0e9fa5f0d14365a969d9b66989b2fccb33e1a92c9c314b34d927a5ac649eb617a5fd4cb32a6752d294a45732f36b12993a5b5b6d8d34b68650c90a8a93b4e771f)) (br 170 (k 7 15 0xcf4fc166a5a6eff99867a9727659296dc84252d332cdb90c1c54982183334f4cf52d969d93d6dc5c5389fa429997c99a7e714dca76d97f68c94d6c4ca52a769c7ccf9fec59358f8234cd5171286b32a92437926b69a8ac247eb217a9eda58527699a87072d2a2d6c545693ab765251521246931b) (br 177 (k 8 14 0x33432e362bcb3236b594a4c2dc89949fc516533d093b2d5b26e2641ccb1cc8b2ac9b8d966b12364593626db669966c512765b3c98a4e8d91320e44c6c89c36524a4d33f88996624da69dc9c6dccd1b6290d3147927f2925299a25318f93367a4433e268ba3e86a7a9889124ecd948cfa58cf4c52947e8a36e7e3148919b2911294a4636751968d844a5aa2a671325a9fc3483943285131b948a2ca67a49d1716955d8d31e5b131a7332924f53645a526dc6d8a1371332d9e83) (k 7 15 0x253271298f92986a2edb152b094533e5313135b49525454b4bd3551652b0a931b2decb92dad8b52bc8d9a6b72cd261272746d45484ea35927224fe41d711662cd7166e5a4b4afc6c4c658d639916559371b5891b44d4e24edb2ccd309b2ccd3969298dc4c93a2e599a69fdc58a46c2d4c18db1410649cde3689a9ca2a5b2918a5391b94a638d9e832e5b1367a669f)))))
(br 127
(br 88
(k 7 12 0x16649a9721242c796649ccd2328639926919434ce8e26b5113e91ca531b889aacf29525214c6aa2aec61372949531484ea1366dd4d2958c26e529ea6a989b64c597432bec7a7f3395c6c9493d95a925264a4ae6626cb324c4d94a4599659a0e91cae4313)
(br 98
(k 7 11 0x48527242db2c69fa42d325660a96908db50d2b4de6630533485a71d09edad4b4ae3b231a649a46998959a691c853359c1c34e4f96aa7958a783a861e5211ad3656d0769c6c1b7294f52fb1852d5f94a6e56257295053d99899d44c18ea1a24cc120e9196660c7451533305664dcae4313)
(br 83
(br 153 (k 6 13 0x5aa629bb6c8324c4c457d31acaad3f95b1649c6c95c1d231b641c4c9588d8ea42919138386dc752341d52b3) (br 163 (k 5 8 0x2972149449c74474dd4d566a9cad3b09bc18af41b46a9ac71b) (br 168 (k 5 10 0x8ead495a3689a3aaac85452a73f4e46d883a4b1b499669d84ba0f392cd454862619b1b516c729) (br 173 (k 4 7 0x1299cc4c4accb4de530d41d3f) (k 7 15 0x48d3526b1b44c57e7244cb348e431d25644d6964e9e97a769191348d3bb192148e9609b9cc4e8a9f8979b76320cb39431348e3729236899238e9634ed232cd4f41cb1c4d1d94dbccf93b48e52b1abaa5890ca50da2a7f65)))))
(br 78
(br 153 (k 5 9 0x839571b49c83c8cdb2cca48a5a83399aa4a95c4c305774fea29ca531d) (br 163 (k 5 9 0x6eb2c8f26d2b94c6c94a569fc34514854fdb707) (br 168 (k 6 14 0xc75566a9cc6d0d27f1d04ad7159e1d378992b86a3a44cdb4be361bb1b4351da5a8a46cb34750d9f91b4764f29) (br 148 (k 7 15 0x13732d4b4ac95cfc37596478db959371b1879ca56669b7250cb8dc8c9c952668af35aaea2a7e50d3b48d0f0713b48d634f52f4dc5bd63b4a6f435044b90297d3e725c5672a56d4f50dab840accaf2d4bda2857a6b394ae971329661e7e939531d) (k 4 6 0x46c9cd65354342cd239cc7541)))))
(br 148 (br 63 (k 5 8 0x7abd136b521483c842dcb569996cd2a42048d5a99a32cab63825e271b2ad6e93) (br 58 (k 6 11 0x57966912349921443aa454b345091a34a388ab39488d3246d20ba908f48ee9455a89214288da9a4bc4c875485cb4cdb32d9a89) (br 53 (k 5 9 0xb7214b32bc3685bb4cdb32d9a1a6318e2bd1a49b4890a89) (br 48 (k 5 11 0x25da63196e38af45123466a426920412e41d3eb511b89a629b936b72ccd22dcb325d1a3350293) (k 7 15 0x174cd1b642952908ba66d1c4ae1a91a364e54b898a93368f5b1224295220cc766ccc659666da4626c8f32e362ce0e13927e3690adccb13eb52ccaf898b52342256a46d452111aa92663a9302e99a8d5a869549321b643ad4cd21443aa5124316a34ccb669524284fad4dd1f4990ba8d2051d499345b98e599962dcb32bd2657))))) (k 4 7 0xdb599069bc74839b71b15e5993e526c713))))))
(br 131
(br 98
(br 89 (k 7 15 0x913cd2c296729fb6c91aa61cd1f95a6721152b10a8ce53f6d92b9096248d1725721474c12691d4a4b126721102a99aa4868ac38d2609345248517474776d02954edb2fe729f8a790a67a30698e8909b6589d42a6429127d4f9127296929908958f269c849da7edb2c54e29c777f2de948b8ca5459c939474c19084a6cea5aaf2b2529cd8e6713) (br 109 (br 105 (k 5 9 0x3a8691d4994a4a948a9c2452b1d54e8f08d29522338a93a8a52a63a93) (k 7 15 0x8b89a86398ee7f65d4756c4e56a6b11b13c8b16c90a5a639189f219b318ca62435156d298985310d13a9a9c0b6468c609c8c3314d5353a3c48a5a2d4a98e8734fa4c44c2f24c49a4489ab24b53a5c52894ce48bcfd2148853a449633929214992c4a52a4ea274a52a63abf)) (k 6 10 0x8daa7294d5714844d68aa9a96534814a4998dce467c745e952528a521c289527511a3d04a54a454e12b22d22a74788147427672a2a42bd2955e23a794a4474ea3193294c8491a428ea1d26d3)))
(br 103
(k 7 14 0x1c47f234b5272a2a4258d1d48d6a2973550d5e58a8c8b4acb5aa6959139d9212352d91895a34531a6664ed2b0d68da192b06c8d0ec1e66a5b1ac7b31acc5893309cded2d64d3352e869aabc59e2d3b95aac5452910e3cce492ccc48f3ea3c8451e7290e5c94a3a8686b54643894690d17260963513f88bccef652d1348471af94730ea89565c8f260ce49ca9a51d0a60cb489c866acb)
(br 88
(br 58 (k 5 12 0x4cd3f949325a64a9d504794c41fcab8daaec6a66236a298aa499a62cd0f2549b6919168996721) (br 149 (k 6 13 0x49531998f226729505315a9522a5439682fb3e57abf472a54190aac4fc4c8b09643a764cd214f91653b2c9aa425491ab3) (br 79 (k 6 15 0x2e33b4dd2545d4348c24d6b1b22692a4629e37454fc89a8691c8490a8765035c4d2548e5a8dd6c46e864999691967470a9658e64994691a26598a8a82cb4c5432cec733) (k 4 6 0xaf4cd2317a90a4a91b2cb3))))
(br 143
(k 7 15 0x1ba5ca768dab74313b8dd4c33f3595ccc2e4c62a6bf2d4e653b6c39ac68b1b6286db5fa6660a4d230f6298d60be399fc4a4be4ba75561ecab479161b690ae44cb34b55392d474475b63ca424aad526d31a65584e96a4492653ce5556d8db1a74b58d3b48e3aa30896da9651a4236d33484ea04b8e8ea48b4d350ea48aa54e2a699b4e4ab3)
(br 153
(k 8 15 0x4cabc5cb2c5aa8c51aacb32a64fa562e49ab04b569a261224f8eb554c5964b448a344694a55b4ca959946a711795a26918cb16faa9a71b44d2322659cac919674794895cd4d348d6351e821ecb332d3b246a9ca52b2ac69a271b9c8d35554722e2ae6aa0cae5a1465091e3054559ce549544164a59c9293a92948b4c94cae4a9d0d391a3648559338bf4191b44caaa6f29535411a69bc8e724f852a6a6a933211aa9aa9b2516692ca523a391746ec693)
(br 78 (br 148 (br 159 (k 4 7 0x15e43b4c9328acb2cca3) (br 141 (k 5 7 0x2acb1a7639956db0bd3f8d3c389329e8aadc4c24922cd) (k 7 15 0x51d1d07a57d432a4d3ad8fe5593751d23cb8d32f91367d2349ce4c48d3335024b8fe2a543add8cb1a8e8e8a9d842d10c6f4d4dd0b543b3e57a27972b76317e735713b2be95ce5024ad1a335132ccea6ad44b1aaaa392b36c5b6b6b2a76acad2a9a83134967345))) (k 4 8 0x139475454b49aa8b2b435231aa9ca931b)) (br 73 (k 5 8 0x35a62cb2cc5f9665496adb15ed31a7230d32a451a356a57855a35351227118d7e36d6729) (br 148 (br 63 (k 4 6 0x2e4a9146b5236bd2a6b19a651a26a7) (k 7 15 0x2a4d308b2acdb9cac68e9236f0a99ca5a8dd6c6d99b470a3468c62648727d5223d0d388834749169a9c6597a2456628cdd55842a0d1d1aa42a454e5711a5488d1c46aaa4d35398428d1a2f66a245a62acaf449ac9ca4266939273515153f4854e75)) (k 5 10 0x1535cd3b11d2f6c620ea65ab6ccb2569d952b30cb54c8c2451a157212554a4093233454c84ead3)))))))))
(br 139
(br 137 (br 144 (k 5 7 0x33cb13158925d7312624c9b2869aacd9e3058b1d) (k 7 15 0x12949460b3c94a924d6829f081948916da1b6319e62a832b2a26792924c94a046b2aeafa5c62a7a1375b1ed8b32e524a73e4bdfd634f8a5a6f2933d1f8e8b30c1a89b6c509ba8a924b996cf1aaa0ab33d95cb449b36c5966b59b65ad8b36e5a25c5a5595066a4d652b326a6590e3f92edb9592d695751724bd5769d8e2a6c3512a24e95296ca63b33)) (k 5 8 0x11d33cc50cd6da47292d66da9614a6ad454195cb44a54b475973f17a8e88ea6d8b1b))
(br 137
(br 156
(br 103
(k 8 15 0x6b29c18cd629abcc71228e89927d8a316a2a18969ad5b52c2b4ac7b4685c59f4e88da2d2d2f135b3a5f2b3186b4ae4eb30f663846d6d2b11a3198abb9ed669ba0c1e4b56291a3f88d05b6294646d6cd61024b25d732cea8a6a3891a8f9ae9616a5389d5993ec52347f3da4c1b4915153a2646a902912d248a8a9d5789d28449a458e08148a3a4cabcc751879484612749aad640a45722569babd4e1729d31cb328d2152a6c4d5232053e4d9261f5462e54a53846a75210ce911e5660ce8d31e7f14b4349d6a0fe9729d82cb)
(br 98
(br 89 (k 6 14 0x4a5354752f3054d48c4882ea74c236a428d091468f4919e490a1a28a90c7d4f55efe4a72a93aa74121a9a89d2a6536911a4094a125332d12947502b5) (br 105 (k 5 8 0x48af4a92946089152a9c49ca653a7c5aa6c4097a2754aaf) (k 8 15 0x8114a4c92e40aba5b2b693a5e918af29d23a59ac5366a226531b1aaacad69683096a48adc40abca944a6a334538f28d21c814b8a92569d52a6c8f8af1aca7b3af61d4764f9320e76718cadcac8da6e5aa7d367b2f6998b69ba3627cf616e54a247b294974da0c1532921daa224a93a92d1e4a14091a14e7552932132894d497152a54da2c94a82978a92d52d17a6da692f16e5ad34be16a4cadc9d2a49327d1228296d6c9aa7690a668dddc4c91b694b89aa4420a569d484a95288fa9c872dc9f25e46db)))
(br 143
(br 83
(k 5 9 0x2ccc129723534409aa52932912a25b8b7598e6458b7498b74d96f2a5a675)
(br 73
(k 6 12 0x50932b7274a9294b516a5494a9b0ea545274d69a6dd75476522a49b4c891d2cc6b325291a6a52e3abf1415a52d5999adb16aa3)
(br 63 (k 5 6 0x132b722c5f96a9b19a56d435b8a550d7edb0634ecb2a3) (br 58 (k 5 10 0x9993252854c8ca54d53ab323a4ca6c5983b8de3c8e6b321c9b2953adb) (br 53 (k 5 14 0x5a97a609644b12e672444d52717d663d91d265a61ddb6339164392e639369d) (br 48 (k 4 7 0x6d4cc4dc74672442fc7d35522339233063a9d) (br 43 (k 5 11 0x9d3d8b6b31668b31c872dcbf09111c5344a8c4590e0793b8ce378e6b322d3adb) (br 38 (k 5 11 0xdb868975b0f4968972f14d1d244c11b64d49b488ce8e9829d) (br 33 (k 5 7 0xdb2744ca666d89b36d3a5913331e3a4b0894d92e599a667) (k 7 15 0x991531d17a9123aada9a91e349d9229a8a94bcc18ea748ea6a90d9443a76a697b5123a6d932205234d4db4753b2925291a9a3763b3d1225e93226467246c39831d4e844919ba266b629891b89821b0db26cb2504d326c962cc9b2252226cd33389425d666396e5f83da254629b1d265362242046f4eaccb72fdb62f166459364398e2d546136699463dd6cc11434d56643947233753a39))))))))))
(br 148 (br 83 (k 6 15 0x46c28ece4489b36d6c86942972965a94bada829695b4cf5e25ed2b3282a594f4b71f4d1124b95b09d8759ddc4b91254496cd4a959dbc56db6ac89140d5d2f3122a9033716650a6f23) (br 73 (k 7 15 0x46a44cd2d45b8b32dd3252d1a9709b5b9965796b1b08d26d665196e5a9ac2ccb5ada0452d4354d4f5b99659d6a2049761d665fddcc492e40a376f48c197234095b5352335a372729a6e95b3754d968ddc3cbc9190337) (br 63 (k 4 7 0x973745a9462e8bd40841a8d6e5a5b689) (br 58 (k 5 9 0x246cd1b65c9425e9666d2a46d967210b39a902918b4d6c3d6da5e9d) (br 53 (k 6 12 0xcb95e5e8be63b346117ab50b3469b64397a4c8a721244cb8814d4dbb393536e9e36d3593869aa29aa4eb31668b26ccb2f8b3638acd6c973765e9d) (k 7 15 0x2cd9f2478946c34d59ad9b6918adaee91a051b4e8bc2a93acfa36236ac9035b48cdb1028da745e4d0b76697a2351d5aa42548db0c72d47bada468125d1b4bd3a484a92d497a743d2a32b27d1dc190c44ad2a0a6f3307d66a42489521b6972468146d3a5715b5bc574cf3e8d92e1b69aa462d68a95a750261)))))) (k 6 14 0x60c74282a5af4b4cee6a4c85ab052f8e89bc752569d2f4d54d49ccc284b35a66a27c83acacaaba9a59cb38e951a08b3dce5e9b859c756948e7aa7)))))
(br 142
(k 7 14 0x1826399f5114d33ea31f13a12f4d36d6a54ca41127733d3d2e58250cd3ba8893165a14362eba958dbb3a6ab92ce9aa56c713a54d86a21536715936ecf514ae53330b94dd3d5454e26e86b2c83196931229b95e6598e9b0d2b3678d527aa0c353762893126b3126cf3765321093a18b3ccd2f376a2a4a7a16796d3490b76531b)
(br 149 (br 148 (k 6 11 0x56ca6b4ccb16a54acd453063f99e1ab691a723376ae282a9ace9bda4cfbac844484dd348b3d94b296a4d7d2ec38a5aa644d9cd3ad9babf94d4f54561e5f1b) (k 7 15 0x67d45410b3dfd5f536822c4abd3459d4f57d63412fea694f35a889b10ad8a9a60a4a9dd454932d9e2d25a98f4148e7b2d0306a2c52d33d9ac6ca0969b294e5a553374a79e8afa4eb36795733e472125a5ad1b0d332e36a0d7d8f49d4f5266b33)) (br 177 (br 150 (br 51 (k 4 7 0x18e3fca53333c6792753d3794933a0a469f) (k 7 15 0x1415a44fa3640ca4bcadea895b36c9746c434c26c561536a29f94a3fa911b9499e2372954d4d505234fdc42369f94a9a91e341b68125d1b94969a0a46136c59b68dca4a0b153333d0621136575b68d8aeb6d6b26ccb12794c6d3e2f133a094da88cf13f1b25c81948f4544cf9aa4656d335368236c9f46c58a5c30892819492c33e6aa6962565692e2b3de68232cdb1069752c1ed3f1b0ba388924ca065259)) (k 7 15 0x275692a4c799d45595245a9752a90236d5b5d4adda48399ca4a4a533d05594d2c1ee6acdb16b5ab6505b69ed1415f9497b355b6a24a44faa35b47d375868a26ab0a3eb3ab729a6aa64deb2a49375bd1f9e852a465f1b129a8ab2a2a830d)) (br 79 (br 153 (k 0 0 0x0) (k 7 15 0x9dd445465ac50b19ac6cb796f628c53f927211662cd231850259d354b8b3314972247f24e42154819396954d5b2b67b49e37290b594a824d5232f78967ca7a475d25e4267c53e524cc868acf26a868cd2a6525055913758982a6a8246a6b51182cf4f4274c2638971aed211a85a895329968a1adecfa46a9aaf294f491a9a6798327a28b4aa6ada4e3dca63771)) (k 4 8 0x2a2b495266ca50d4945a54594a1ab0a931b))))))
(br 141 (k 7 13 0x11d54c2f53fa3a3b3948c2acbd57e8e1a354ecf4729a9fcdd2b9ca620d549ac69ace4d348eb613549ac6a9d1cb19a71da8a9c50e8e29b479ca62536a229a9ace49cc7452a3b512b2a9a5f214d89ca869ba569ecd52f475a6c526a36daa4d561a6aa64ad550ce95d1eb22b69334e5e1aa5ed1e431f) (br 145 (k 6 10 0x4fe5655ccba3cb4196831969f96ca54518a67cc467865b344fad4418b34fcb65327069a9ca3aaa9394829e8e17e7a94acc93252d3628cb28d9f21) (br 101 (k 4 8 0x1ad4b1d566988ff2925ecf) (br 149 (k 7 14 0x2ce8e8ea429cb14a390e9ab3ca9ab627293d6c93d35a629a67ae6862954d64ce625e7e18ad3458f62e4b529467ab64ca3aab4d8484794bd124bd3ab914f58c968e922a717b31cb597a8a96a4f5b59844ae57f29c7b0be53acc34e7293d6c93d35b71f) (br 151 (k 5 10 0x29a2b6d32cd4d6d99f390ada8e5fce5214c5b69e99f27) (k 7 15 0x286a5ca51d2aab1a7214d9fd2d278ec7c3152609331566a6a632947686156289425b96a892cd31315363157e167294e866ca535143a3a53214b4b4a8ea684896ab3282aca9a49e52d328eb64a5474d6873914d64e971d8fb6c8ea7a4e51d8f85a83fb4a9a98ca51d2b640a82a394a3da9a8ec7db737)))))))))))))
(br 96
(br 144
(br 138
(k 8 13 0xcd374508d32dcc53eada34cc52dd9a1565d186558de65b3466df44f571c4a9250d76829929234cb7316b2525410b7ae98e55d64ba9cada524999ea9444d49a8a462d48927c2ac86273478fa843fcab449233fd76b30431bd12358735db2da62567facc7faecab5b8c48ce3ea245da2659996995251793af48993b2b313526a24ad1327695a26990cb5ecbb91a7695a27499389ea826eacc932ed6e13371564b362ac49e8b79baaeaf865c4d2f45d279992726299525399d8629029ccdc14f3769a4e8f5f56f16e93bfe461579bd255931e571d)
(br 127
(br 153 (k 6 13 0x29d37053aa4bd284b3254b95d8c595c1c29ebb24d4e156b91935d9574f4c5665acab30e571d176619569592bb992b2ac7b24d4f1b18a9aa764e526619a713) (k 8 15 0x95a1ecb17ab30d354c9365a0e27d7250966bb1223990f498bd59956143532cd76a71a65d9662cc59c752b2ec5a32c7720a8eacc7a0eb1d4149a1d4a520a26a04b1b68b32271d136ba1671d2ecac9636d2e92b669074145d9671d20a8edb441596cdb2865c6d072cd13b7b14314a72c4bd598c52f6a61695fd5349d26cba5935618c5256bb1494959632d8b5da4cc38d882acd2b46e7627c658d6bb09f15d6b5da0e8eacda747))
(br 130
(k 8 15 0x4e54754cbb2ccc30cb2ed4ba3a7e97862b2e4e2ecab0bea79874b8fb4c5da9655855aeccf61858977510c59397697a6f4765d0c628bb87a5e93869d3d4349d37a38a2a6e559aa51eba6eaec87b0e3f3b16655986658cb419224fa7233c5489667b54ab5d9735b4bf494a9d3c8eb326ad0c4e57655cde4e2aab332d1d4e65e197554dcc30c59b9aa55aee2e34c2a556bb8fccc92a6e50cd354ca1ac23764a1baa99baab512a3655d84fb2cbb176c359562273672fc4d559aaadb07169aadcca3a732528e284cb2fd7658d0c152bb32ceed583f37998cb266a9c1cbf58451d97430775dcdc83a86d3628832450f11617a89595525b98abb25a6692d5492a5eb4c4b4bd43d2a6eb0e3f1b)
(br 137
(br 143 (k 6 9 0x43ca5ce43d917551373d91617b434de373527245a3687a9759236a5d4c598b39c867c3c7561ced17) (br 153 (k 7 12 0x5ccd49ad6434ed665d0446da64dd965a4892a49949846ed2a8ab2351a659db431ed68da0d8a34cc550d9f1d143b595732d4ba08629131dac8bd33c6799659b166a236d355cb330e773914e18eb3629632b) (br 103 (k 6 12 0x204a72569f25a5ea3a2f621a7e7acb20c529325895e50b0ca58b63d996932562d93d658e63d90649a4e69e0c9e93d6990661927792962f49ccd5176591d619076f) (k 7 15 0x555a6659671d2ab5f54c65cecbd5042f5523c973351353594e2b8b313dafa924ca7c672452b658a4d45352cd164d5172452626a91c3d2b6189f26a91c3c91b7ac42a74195a6aaa8aacd65a5049ab68b334c932771b8e9416682de6e8d98f1d282a512669b5448d6649ac4355525ccd67a1629a91d2c55f54d174d5273d1229cb2edec5))))
(br 139
(br 135 (k 4 7 0xa8926cb2ed671665d98b430ab65acecf) (br 142 (k 3 6 0x60d732ccc350ccf) (br 191 (k 2 2 0x2ed23) (k 6 15 0x6aaca9a97a2cd4330eaa52d23e294346f6e2f541d4aec4d47f46d5f50d65545765559e8fa0caaa4424d235d96665a7c5daca9a98a67a3f9b2462a2bb2463771))))
(br 141
(br 131 (br 142 (k 5 7 0x448a92e6a2b2aec50d555dcf44f8e6409162a5a6c5) (br 145 (k 4 8 0x1435ed6d1435d9973534d6526b330995d996c5) (br 169 (k 3 5 0x13951c5393f772bcc3) (br 172 (k 4 7 0x99e9d955c55f2f4968bdb48d3bf97347) (k 6 15 0x55952628a969b5469af4ca88b24c9f18cd52c57665986196a92e539b889f558b12a5395ecd42f5a65898a4e4b99ad945cea261a8612a7330e8f5f))))) (k 6 11 0xbb14358926618b14d58acb28e9198645926558cb62a3c51e76698be498a3a3b9f62ecea71565e84cb0d8ba3a86a58c39dc7d2b))
(br 142 (k 7 11 0xd318ecb0b34199655aec34ccb9d82e67aa3d3cbb32e46a7196cf147698b31aa55972bb33c65966c5959372e4a5a9e9bcf45d9876f17262adecf1a63f9124999e264cb33d8b4791844ae44b4f45cadeb095751176255a655b3cc5a1c1d33) (br 131 (br 145 (k 6 12 0x51c21ea745a56cf4cc13557a9f37328b139854a54dd2fcc56a8a12869f2a572bb0b96289ea66d55c4b1549a69a8d35eacc389332eda654b0c3348ba78b943986cb) (br 154 (k 6 11 0x28e679374e547a5a3ed330c558ab635725dd615cd9f4954fa385597665aa6aa2c239176753167333067ae5762ada62ed8743) (k 7 15 0xbda3b4c316e66586f47c2597b476986ab14af2a56623ed32a5872b15659a8a4dca7d1da64dcb92569bd055961d0caca922e6b5b4c7f315435b53f4de569c8c32cc4a966d30dd0d562529aa698c64a967512d26a972a90b332f769c8fa66b168f330d550d5f2a462952b3958735dd4f2babea7b412f5a619e49b4ca916c8b6187321d4f30d9753))) (k 8 15 0x2cc9d8d6a591e2c49359b0c2c263ac4bba185597263d0ca1dae82b2ab253d279aa5e544cf2ec9395262976b319ec39db2c2cd4729d7629cb355a5e28eb30a3d3e6aa733c9e8b32557a66c7ccb9dad61561de771f10655b3e86d314354d450b329d7a9699b418f98a18b4118ea2969a0af45eb0b6d376a252d5f1a65b8de52cec6ed4e7a97cac32d9a6a94330d6154c52563452869594ed51aa9a94eb99e8cb314932eca70c549cb754eeb4f1965dd0e8e29cd54ad9f23)))))))))
(br 152
(br 130 (k 7 15 0x43c0c59b89f255aabb4ee2e45cb5a72b357cff41d2549ea623b51495439f8b359cc755ccc67a3e21e8eaa55f1fc56e2e92d0e66c3067976628c7514bb93ccc5dcee2e45cff41ea6152aca770f9ab2c8386aa8b1f494ff4bd279fa6ad3) (br 127 (k 7 14 0x4bca74d4bb12d62a872b0c52ee5733126618a8b2c5654ba8a9d7613ecb34d8a4ad4399c6c9a8c52ee37271338dc944acc55bd358795399c8c8da4707059d456f62a8e31c954fe671d083af6369da6624f335998f15) (br 138 (k 7 12 0x18f2b46c93256c30cd52539b295331c8118f1bac9594e54952895a7e63c6d3b8ed4458a3a6591d95a365db142ee3e2ecc38dadc8ba92a9a8e31d4554e564be37270cb56d2743d2f4753b25e8ec6d7a28b2f4ed1d958bd47566d3) (br 139 (k 6 10 0x12b48d3f2b258828577439e98b1b0a0d25a34de86356a262ccc20d76558b118a5dc6c40d14ab31d96266cb4acc547893a6ac3ac424d6297b144aaed670f) (br 135 (br 154 (br 172 (k 4 6 0x11b9eaca48e3f6911b31cf2509bb51) (k 7 15 0x8da46a1cf54747c58702636a2296ab58495b1ca5a871b336d27923e0a595a88ad6047d1b4ddbc92f5e481d8887254b1d299ac697f49e8a0ea529aa5eae33d10ea3d2c9503d6367a5e9bab11aacdb4829c7a368b1636a2c099b3d47f32a919e2c74b59d2fa8a8f49)) (k 7 12 0x99b2d1f30d1b0a7162b3559333163619661966b1314cf63a8b49286af96e3158e2f2b4ab37533459cb5aa18a99a28ab14eb156c63b3cc5978bb33d1f11f698c52ed1f59b543156661996c79d8b1504315665db548123e472b)) (k 6 10 0x1a74113d2ae571d4943163b1b1665eaba9591ba198b2305d962aea8a66d4454c7c30cd350ed2cfcf63735))))))
(br 164
(br 160 (k 7 14 0x95a5f0f45cff12b99ab71349ca1947176adaccadcacc787a4e7f8c549e2e166b954c87cf4cf21ea5a573389cb419653b3c69cf42ae86ada4747879354fe0e0bd2961f3d89c942fe8e89889a46c0c3e7b1d266918c78997632d371534dcff65af65dc8d3b18f13938bb2acc344d6eaf85beee44d671688637ac2bd27a89acda715) (k 7 15 0xff44c5ec552d12b2ccc78a95f5ed34b3a864f4cf8393d33e262cc87b1e2a7fc7417ea5a56919270799897ccccd87a3a1ff4b474bf5d91d678b4a749333e2644d692272d4ad2748c699771b28f1d62cd44f53333e26d5))
(br 168
(br 156
(br 138 (k 4 4 0x2cc59d4c69cfc5ea9b2b) (br 127 (k 5 12 0x276a5c4c2ce2693a375b41e6a63aa695ccc82a4e15f2b4ce3683a3abb) (br 131 (k 5 10 0x2368ea3e3751f99aae2a6cb26667aacbb4f95359cd53f0aca971b44d539aa772b) (br 130 (k 6 14 0x44c122cfaee3646e4a97a3a878cf93af492a669395556cbf13e2a58b138dcd4a583fd7453e27354951d43d2754e66a3824c8396c4d3b4cd27474489971b113499aab3628a5c4d9ec72373f) (br 159 (k 0 0 0x0) (k 7 15 0x18f4f4bd6758667132ec18a41986c72cd3d89cb453cc32a75929e62d2d2f0cf4cd2fccaa7139aa6f2b0628c767c4e6a5dc9c52d139aa8f2522618e4eede6556bb0c4e6a4d53b95c7c29697cad1f0d38f94d4ed8b139a889cd64b1b0b399f1346d8e44c4b4dd89cecbba5f4b46e6b1d))))))
(br 92 (k 6 10 0x475251028e94f32cb327e6a30ccb63c3c52e5a4ae664753587c5c528a51a4816791d29452a058a23acf2249d61935204c35988947cb369c4c5d92f598a9aed2a9f98eff) (br 68 (k 7 12 0x4dea7274bc93c5d3f1fe93a1e9fc7418f532b25b9027fcad1787a7f25095356564751363a2e31d172fb71228bcdc50231c9547c95a057945cff4170a23f2b45c89a3e8bb1ebb2d186698c75651d2f62715) (br 172 (br 52 (k 6 12 0x6248ea0a9fa2b5d2569ae145694abd30a4b53d3351d9a97a71092c749fa2b5d2c915c297ba923a66b0a9a97b91087cb4cd4f66a43d054fd1545d7b7921e9fa2aa1) (br 36 (k 5 7 0x23a529642fb992ca0492a3a9fa2abd34aa28a79665a9fcd43fd074fd152c9435d) (k 7 15 0x10551c166267fb231d22e2a6bd17b6d45d3d2b64a2f73d0b2bd2b66a8ec3c87afa82d14a9a2e47d5b53c8fa1f792de7f9ab919a87fa0e59aecb48fa5e959fe8bcfc9da268ec54414a52c4b21648a665025949e95a8ec3d4510fbc913c8cb53f9a87fa0e9fa2a59286ba39))) (k 7 13 0x54d1721f3521f2530a44e6b2d4fd1512b4fe3a9289598e8ba7e5922e639c4a1b8831d1796964d52e29fa2f05c2863d9c6b47cdaa7a5db149699a9ea4a6ede49e95a6e99a6aa844ae5a6ea3a9e9666a54d1d294c74dc59b552a24b054743fc5d7b69)))))
(br 172
(br 156 (k 8 15 0x205524f9662752b46d7b350a0af4b3698a51866b2527f1d27a4963e998c733d3d8e89323a142bd4ee669d1965e98ecf2de8f98e4596665b166b1316e9598e31e5a8e8cb0510f4a13753b3309d99e3499aec5e90e277131accd4ec7c9d97a5d99f659ac3c19ea9ab71343c53c6d1d5e91b51d2d4755f2dc8e966c533c9996f0f638a18a09baaea762616663a764b3333c2a4c78d91396b166a46cb34b67f0520a50c5994e5dacb3531d5326b2b9993f50cc7a3bfc55e7e27f1d638d32dd4546cc7614819584acaab2cad2cea69fb4cc71665dadd7b15) (br 138 (k 5 11 0x24665a0ebd69d4cc557c20ebd27da62055d62abf3f18aafb1c2ed8b17) (br 159 (k 4 9 0x82a6a8ec7d2b4bcff45d23) (br 150 (k 6 14 0x113475a65babf2b042a968fa3a89b4cb73fe569511f2dcff95d74899fe87b1c27b5d62c5c58c83cae66a792b8f91f2ec8bad32b58eb735) (br 162 (k 4 7 0x2dc45cff958cd5bd652571f87cd525) (k 6 15 0x18e69a5659cff5866b134bc32d4b8eac695c5d1f48c95c1c5562e7fb528f8c73fe3aa3c145a65647ea68b824d1fbcaca52ab4b16745ccf48f9629eacb699a8c745e0a4d5178e9254cd174aeeb0f))))))
(br 176
(br 156 (k 7 14 0x3fd2341d134548e8bb33ca7829fe57d418aaf4a9226a9a3682a2a7f867c4cffaeb1c8da3e4952746d1f354bd6697e97859a3a30cb32f6669d13e4596665a9c319a14752db8a4c32d7a2749363b3e264ccbb7f893a1ebb33c8db160b35236839fe91a2b3f) (br 92 (k 5 11 0x4bc92da545879fe32e265152d59cd4679768f98b171967fb1d3f) (br 76 (k 4 8 0x12d0cb44e4e2ed8aa1c5c45e2a82af48aa0b3f) (k 6 15 0x26a9fcb51530a415131fe89a0ab320e8998c929dc8b9aaba20e82cd52a44c9a8de92c3cff6392757d438ba7e49d074cd7b69))))
(br 180
(br 156 (br 127 (k 5 10 0x2ee61c4cb39a8499671363aa62273595ccc99a3a66a4f47) (br 137 (k 6 15 0x13ad3972a29aa6396641c6999663966a0ccd8a20e659673353cd49aa9a9d861cd5528e9664cc7c658c4a833524d8ecf4f499a7b2b1055999f53) (k 6 12 0x18a67a3e496966697f352651d04392550cf3335954747e6a3549914e65af59a9ec3c2fd3514ebd31e368e95328f358785ec6c33e6b254760f05))) (k 8 15 0x47e572d4fc59cb1334adcf65630ccb638b2cad1f2aea1cf4b399aa127a591239ea9666ae66b0f0b2cad3554e1e9fa4e31e3f254744f50f9a90fa1a4f17256aeaa68b917d392756c95ccd1f5ce6a4f51f9289accd0f8ec4c89a3a92bfc63a7e5ea2e2489ea3f274d48b97a639fc59b4c63b14319a6d0a7a629e4b254d3f45c2222e8eb2ca9a2f1334ce22273511387ac75321f17bc88f97b5324f3f24f1722f794c8a397a99d4d3f45d1305))
(br 156
(br 138
(k 5 11 0x27a59cfc26eb2ae2a0b4d13a99133356ebd16e14b1332d8ac70d32dd235e8592f69b2b)
(br 127
(k 6 13 0x2cc2bcab30cbd22697acc56d234752f59956a79a849cd4ad2e489acd8e53d37a9a573315b4cd3782a564ad474cd0f4b50547696bb)
(br 130
(k 7 15 0x12f41d6b24f13081659422868e1971b2cd0f41d1d5d94e34d9ebd0a197b1b0c24e97a59830f068b130615eb0ac0967252a7279982757a4fc6c92c3d2d49d764b52f49c2a6b6a1a8f1b6290f49cab5159f3511b4951d09d13589caa7b13227279989bcce8e26641c4d0f27a65c6c44d265bacd8a08f49a4f1367b1c244b531e3697a4f3f)
(br 131 (k 6 13 0x17aa0966d310e56d3351e3621c79928bd2a4b391a3e17a4f9033315661c7ccf3159a47cb35f89d97b3333e273518d43d579acb444e6b1d) (br 159 (k 0 0 0x0) (br 142 (k 4 7 0x67c4c9796d89a36b8acb3526a6299f5d) (br 141 (k 6 10 0x196bfa863363f352caa5a5f2b0939a853595499a7352f63e16f4ed67aa95559d4550e1f3599a7b13) (br 143 (k 5 8 0x26acd4f54b024d666b28a7b1662cd873b13b6393ba2a2e6b13) (br 145 (k 3 3 0x99cd467a7b13) (br 146 (k 5 8 0xbd21e673551ccd4f4a08b3af2adabb3599a7b13) (k 7 15 0xb794b32d8f9518e6ad34619662cd8b3b0cb4eaf666283451e4d52e52f31d9f1351cbb13534c63b3e269ecb45d830ccb6694f59e27332ee6a2acc34eeca9ecac9a8698cb1fc93998c767cd6269e97727)))))))))))
(k 8 15 0x47ca99ff271479992b48d17b1866c3e9693cd49a9a693aaf254fcc2a2e69c6f9aa7f2d0bd69a7e62c5483a2e2cb0fbaa7e31cd53fd074fd17968bd31d173162a4cc49c5e0a4cd0f1fea9a1e3fd8e8bcb458889e15b15bd7a24cab30ccb63a2f150b75ea2f05c4a2493927878c550d0f5149ec9e2e49e7e2567fccd0f4fc1a90f44a7b758e93334d27374a11a654e4e5b85be251250af499cfc27abb6297f93c5e2a44d0f23a899ff2b45e5a4cd3d51d2748cff41d1f45d3f06ed4d665e8c549d1f8bc5450d1f3162f05bca6496a7e4f82752a9e99b2b17627a2aaed2a4f54559832ece952cd2f96cd4c7878c550ca2a5b0f8b82953a6e99b3356d3d57457d434f59669966204d544cb6262b7137f851e1f354fd1f31d173fd139291743cbf09ad766687c4c95a7f754f63ab9)))))))))
(br 92
(br 148
(br 127
(br 134 (br 144 (k 4 7 0x4bd86c99592a5672b1772314f13) (br 147 (k 5 9 0x36d3f69ac66598559d6c36d129f96665d0c66a5b23) (br 150 (k 4 5 0x1d46918a53a04a597691d0551) (k 6 15 0xa16048150551334186408beb65049a16b51204206b7412192b36ccb2b89d544a130a8e18e2cd2251a746d334d63346d1e48d2a459a0e9d3a89741c48ae253507a896e66a24fe27b2b34d4b5d94f39)))) (br 137 (k 7 13 0x8d2d2a4abe4ad1d99933a5d444cdb651996cd266abaa2b3a96b529a59aea2b68941cb3535b629b512a4b7958336b65ea85810bdadd457119f19d42a89a66a53ce437549639662ce6a14f075a4b1535b72d1b1429329c89723695a670748cb3628914ad623354f21) (k 7 15 0x4ad3b4cc9ca9296c8c66840d654b3352f4f44f4dd3c90e66cad4954847b4c44a0ecb09d3c962c35e89ea974330cb12ec44ac6cb63829a5ad44912c6d2891ec53cfc23d0669986a1c1db71b12365a564f54961ca4d7c834cc61b2659a672b23695c8e0f21062cfe8636d3f8da6652e921439fa9751505339590734d2f29c61b2659cad4b4ce431d)))
(br 134
(br 144
(k 7 12 0x26cbb47ca1b0d4b4bccb2869ba5e2ff1f4dd2fa9b6c5d539b497b64d9e9fcacda90a4c9865dd1f29d2e29c695987b62c9f32d2b67c4c5d83993657acc4deb25d45dbe8ded328ec39594718a5da8e23d0d7b6d89ba3ea7b6ccb30d47a9c1c1d5865199a6992b1974727d8a52d4e34c8330ccb27d9e28c699fc69dc57723)
(br 150
(k 7 13 0x272b567d8d0ea468da2a8753550a2356a16b3921431408d519e44a04c37115f30923b1943314b7bf97f41d3f45d3e41d175d85bc8c91c1d2fa38ad96e659b7134bd3f41e734115b62ccb899b6a589733e86a3a6e44d4336e3e8b86dd0e0f51)
(br 159
(k 6 11 0x23eb1963ada9aab96332e0e97b4c839512858630d7645d374bd974311fac8bb30c87a5a7a66a5f2b28225667996536770323)
(br 147 (br 145 (k 3 5 0x32650b02b5142cd) (k 6 15 0x7b28cab2ec26cc727d8a51d3a5d84ea73512d467cad51f36da8c69110a4e96b8116ac0a0512db32c273512d4d6a3b12508c540acc9c96a07a91145392d6a22d5512cd434d2269e99acf)) (br 131 (k 6 10 0x1865d55111e8650ec6db04757d41a1a6ed328659986a3d4ccb15750db64d59a9e8b1d7d69ac88fb6e832b) (br 149 (k 5 12 0x5d535b3afe97aaf5b12fada5ca0aa34d18eaba5eb30de9ab3cad92e36d69598b554541a699f1f) (br 151 (k 3 6 0xa6955adc4ccf54d4b) (br 155 (k 4 5 0x34d77534cf29a4099f13) (br 137 (k 6 15 0x5042cf554d63e187c2d9e86b7aa661535a7aae30ca0a24db5b2b2d0b0ab496e55f4e971422a56e56eaeb3322c08b7a0aa34d1435bd534d996cf) (k 4 8 0xa5b4c29ed330eb656d66a6a86db))))))))))
(br 139
(k 7 15 0x17656a3ab1b6ccb54c2c691aed9756e8ac696a4fd5350ea248d9b1b12ba296a58c58caea266ccc58e468d96399cb44fa66246c325a91c6d768ec84274ad5344191d4ecccb8a1427666a9a88a6a3b515a87b26cdb32c659b7336695125636ca3b1cce8a3166da0c659b6ad136c59969f1b71d96848d54679131d13665a7e4313)
(br 141
(br 131 (br 94 (k 5 7 0x62a3ea716957b4c8f96253aac62962515612c53ac318acb) (br 109 (br 150 (k 4 7 0x167524479564fd0d2347d3b) (k 6 15 0xb50b14ea842a535a88da5145095aa9c0ac2476e258a43690b14e8ab66a7a8ee9450971584b14851db4e6c1c52136a7a4ea3a569796c6bf911426291e8f89f2ae87872a651d879dac723)) (k 6 14 0x51c2244d1d59b394740a79ca3a876997e246875d99631436a7491aed862edaa2ed56a913932e6aa38de61d032b14e5893a50d6348d762ed636298b315969f))) (k 6 13 0x4493e5e8f75b1124b89b20d2763da427c9730cb19a9514bcb19598e5ed341ecad25e6a4be5625e42d31594d527b4a9acb19f2d5422d34d4488fd34f6db18e5497add))
(br 142 (k 7 15 0x5d9b7211875edb7391b65dcfcabaf6a8a7e5ea933b1435254f51d376da7f6325aa8a6631ca71126ea04c52fab3aa35963c53ade4216f215e92124299a5eb32e2a8a4307535b62c26ac8490d4693131b6aca7a50c398bb4d95eb3132c390883aff2189caca8ac695a5a89c7d27) (br 143 (br 137 (k 6 11 0x29a56b6c9a9b72d0c32b6b39ec5e98e598da62cec9b9a8b32e261e769bc8d4d6dce41ed4b36eaa5dd694f4cd3767321) (k 7 15 0x15240ad451b3428db6619a659a824d53f506865c4a6cd6460c334db666d6d7b5654395ce45a67ea9d8c339a64eac6a095350c95a76a1e1c69d067f4526a143beaa446adab39bb714d67e59d445c5b6546ce9a966b1a472d2b2a39472acbb4ae864aea721)) (br 137 (br 144 (k 7 11 0x2f43d1b4cd112b78b7a6ccb67b3e32cb72cc834b863cb4af546e29f0cb9189b32d9e2f5666e8834b87561d5456499356aec9951bf8a9acf8d5f53dbacacbbac26997537b353c94b578369aacfc68db2de7a09b6794ed3246519b6af669bb39) (br 150 (k 6 12 0xcb102aa986418b19aacc32d3e56d243166a234d5a4aa42cece4db36a59962aa5196661d6ccb2b54ba4a6ac72724f95a205515058a15b61167515053a2cd62db) (k 8 15 0x1412c4d0d46aaacd2466ad2a695adb2ab350f6154812b5b7630a93749aa76a21026dd45415a8db32d9a59cdd53507a2cac1b44edc566408ac8dd9196e40cad5252d3b32c25ccb2bcb7699065988148d872b5e92b2f45d19e59a0465e3c358fe62add8e04db34bd4f512b0d6c5397a4e95a9ec1c9eaccd1ac323142a0aa34d6d84b8c3599ba9d1666393ecf13a66a9ac50c5ad96631d4b3359ea69baaad3c15a9d19ac533f0e1b6a160571586d3079ace454569448b19196629f23d1a9a2c6a7c8d695371e33e9d2b54dc2891ab659b6d4b32ea6204cf95a9d2c4cf9a8a0ac2c6b35815144499e59d469327))) (k 8 14 0x585b618aa1e8cdd9593b334c0ae2b0b6cbf9ace4b096250cb39a86dd0cb3a4cb45594715d864e4c56d861b6cb327d76102379b6a3b4cc199e5da8ec32fa9e97ab327a2eedaa28bb57d0e5626edb32c408816d881accac9aa8b47256c3a989e99a69a5adb18669cac34e8e28d86bb166cb9185993eab272cb2fa4e6dab2cac4b57d374b3a3aee672112b03ca85412b53a66b6c4e922b39c88d2056a1a73fa28b35146dd6ea226abd2ce6725))))))))
(br 160
(br 144
(br 127 (k 7 13 0x16d3343f953cb861cad534ed77515bc2ee5a25691a0ebb6a93bb7cf42cd9330d53959a655a974725683a273313351daa27691a26854d54b0febb26d8a66a9c355b15be7ab68a765d7f2577127c5b98b795bcbb51d339699ab1) (br 134 (k 7 12 0x12b133712861b661996c591a1f47083e748e8ea852569b9b6d562d44918d5294bd2658b3d10734e869ba7e9799f362bc9aa4cc3d399595150d39898b334e46cf1a62872b34c4cb6ca3a734b838c51fd6d34e46bb25a9c82958a4d96eb32ac9fa72c39598717b514b5b653d2f30697d0c9cd2c33d074fdab536990f5fd554e6271f) (br 135 (br 163 (k 4 8 0x2ec558ab27d77432876b17662d9ecb48d4b) (k 7 15 0x5dd0d4b2873b2866aa926c5992879d494d50bd476866add4f22ee83e1d7526acf196c5338a198aa55f5232ee55ade5a2ec892f4c529da73d20e6c467977253565a26a6acb73a2872d556fab68839864babaa50d5b4af37d2dd359e94b50e3a067dd52561da5775ed445ea5a30ca9b06bda732b44d6b3273b59d4b678aeade7925689cb46714a5eb4ed254d274eeee4ad6f2576b53c576575352e0f1f)) (br 139 (k 4 6 0x89a669f2ec4ce271d15f55) (br 142 (k 5 9 0x13f432cc3faa2c518b3d19f95a96cf25691a9c10b51629514dd9e166c5254cf99c4d27) (k 8 15 0x37448ccb5894b62a3e2f4dd48d1c2a699a86d3a3986919d4832669f04dd1da6659461a66d9bb4727e8618b479198b5bd7d5cd494dcdd99aec6d93e65847d5369d1ccb2ee961a74791dfc6a9320ff5119e6ad0d5f16a2ab4c264ea6a94ac5969435755f2f2c54ccafd9462acb6d369252644cec4c3a674328eae87126d0a2ab567a265253555f1326aa464fd0d7a6ecac998c51d565ae8659b6c533ca75e9bb3917a669ba1fca8b146b27b6513665b3ca74fa6661d4513e598a7c59ec9e9ba9b36ccbaa8cd36233ccd9297abad44a7149546ba66a5ac519e33daa30ea5d7e5b3d1bab5b2683cce565751f2f2cf2aaaeccc8fa66cd3767313))))))
(br 127 (k 3 4 0x21a8eaec2ee6b33) (br 134 (k 7 14 0x62d0ccf43d3f0db52d515e60e43d835e46b3359f2b147a1a1e9f99e9bc752f051dccb330eb62d2a69874b69855dccbb1b697acc4da9ed31b697b0e5616ebdaa2db334bf52e871f0c5275434da9652d4ebb8c5a7aae17b34d43b3b3d779a9352c69a98ec529e5e4d4cf5342d59f2d476a2146d985bc19875b0d54b6b6a7a6e56e1e7b2b6619476b2b659ad2db534a6d2e3f13) (br 131 (k 6 11 0x28d67354fc59cacbf16f5863ea391f3154a4c88eb1502db19e1b75b50cab8fa1e95a262771f51e3a33e4abd) (br 142 (k 5 10 0xa5cd4b3d74575674d63e2f54e26e5bb6d355e58a2971f6795d4d4dba8c4d3f) (br 143 (k 5 8 0x4d52531c6da5aae852a6ca30d567ae2b30f6b5af452b6e6b13) (k 6 15 0x2a32b53c62a5e332cf54ea20c767cbd515fd77b2852966629babd34ec799acf654d3ddc66c3e67132562954d3553516663b3e26a3cb444e6a99a8e5dc9cb2976a3a6723069aa2a7a4f136797725)))))))
(br 144
(br 127
(br 98 (k 7 13 0x29446b5446a5eaadd48510d2352d6a90f5e8429d499a1c29a663fd7cbd8e8b7a8e9994c7f4be6a8123a5292f6a8d5217425859d4be6a39091ce87933491b29aab11aa4089f5e90e9d899c1d233f93bc3a5f591625e94a4edaaba8b14b442b567a1424092236b56f22469dcf6de3557558555474b5b2883cad4b34d0f4ee8f712b24f6e297a6699) (br 83 (k 6 15 0x1671d2949912b26cbb28d4b44d3bafa6a2cca352d3b46ea221d3b266664cd3b2ce8ed50a56d96655af4163076d956cd) (br 153 (k 3 5 0x41c4ad669ba0ebb) (br 158 (k 5 9 0x11d4d4ab2de9aa5a6adc49aa3a692642cd234fd07b7923d892726daa16eb699a91dc65ab1) (k 6 15 0x169294b34fd0716693d1ca3986474d51254e4ea4cabeb330e56436a64ac6990650c1e3646e764eede23a58cad5346d3bb2a46bb)))))
(br 134
(br 143 (k 5 7 0x33d3908da8699ac8c35e89fcad4352c9fc6dab47) (k 7 15 0x5a5494fea220f2b36d4b30d0f186476871ba3b14a38d516a3cc758b3d099a387251efa25b47b8ade0ea43c748edc6a25d499356ca27f5111a46d3255d1d0facaec9ea5a9fa6e28f4310a36a5a5ab0d0f95ad60ceb319743939a64ae26cf13f294d56293f5d92b30d0f67d4c256b8a3b656286da968d99661b168e0eab8d1c8eaa66acf5761bcbb32c6a9649e9aa8567c8c17a9fd1d8a48d9f2f))
(br 137
(br 145 (k 5 10 0x12d34c4f4f223a48d95a657a5ac515e96ac424e87ace96959064ad866589ab2c8330edecf) (k 8 15 0xcd27c2e3752661ebd2e2912e32b4e4b88cf95a736512b1ee7a8fa662729b294b3679bad518a32d9e29cc519e53a3e3358a91b894352c67d44a73145898a53cf4b0a4ea7acf1f878dd171b0b3b7d19ec7aa8792bd650feb8a8a1fd4540c7d331a6733513e8f8bd574dd9ca1e5953317b390cf5a63f0f2a32b9dd649e83b1aaaca6cc332d9e6e86ac3e3e5bd1b276b5a968dc3c67a3f550af678d3399ad4ca8857a5a752a291aa84b53665b3cc54cd3f170995c45aaba4cd941668142d458a2d22654ac51a64c97a62912b3376664a92b076448c32ccc734cdf7d0b534c796189b34d2e34cc5aea94a8d644da9665cd59f1d))
(br 139
(k 5 8 0x8da7d3347cae9338d943336b2ccd2361aec4f68667c7454596b38c52ec61ad2c2d4462c6e870f)
(br 131 (br 142 (k 7 14 0xea558c64c93e27db6a891b51e7a1ad0c3aabeb8a7a4cacc8d8a1abf591ab71a88b5b283a94cbd57c991fe8ec504096a54b4c698e63da1e5dc8d8a4ad66a7186558c5d1d9f30e5632e462ccbd32d2350e96cf) (br 145 (k 6 9 0x52cbb18a50cc5589aa43cbb9acf464ccd62d94679593552d62995564bd33e8650caf4b5634718a3168e9aa7333) (k 8 15 0x67952d357d4316649586546662f5a654545b99b6264b12d2bd8d97b32d39a599d5f4dd57499a1d642665624b2b5e9432ccc332d62264bd2c6362f4b15cc5fa5dc457f169ba8a2f4b18d8d3a587f34d5199d945da9e18a54acc8315ec5ab3430a92ad76d3959436d853b4c62ab3438d8b8ab2b289ebb95ed314d73a58d31a6a1acca91fd1b13e59952bb2c4c599b544e5a62ed3951ca3b6ca3a7ad3a189e9428fa864faec50ebeca97ac528661ac469a9e3621c4faaccf2c2559616797aa7d1cb4a973999cd446d4b87a669c85494e62af46e8c55e9624cd645656f6284cd65a6a8d94264bd53a865893d2f58a1025eb4c2fcad9ed518a588c6658b129d5667cd68f53))) (br 143 (k 6 13 0xdd4b4a59434e54551d4b53e76b588dceea6bd23664cdd9db540d35e8bd266dabeaba66ceed25175e4edbabbd644b5516193b50da610662a947b3763735) (br 103 (br 149 (k 3 5 0x1231629297a4edab51) (br 83 (k 0 0 0x0) (k 6 15 0x306279234fa4e63a5ec7abe2ccbb48cd3cb865aa2474f75e26ca8891a3acca3a04bd31cbe13ecb26cbb34cef432765d9a6b5aa6a5a477f0bb1de8630d96b5a9767))) (k 7 13 0xd33754b48c6198e6aa366589b14acb52d1b3568e46e6a91ac46aa6a8e94332c7b29e8ebb850ea2a4ced5352d2b598c346d2b6ea46bb25e9a94f0610b566b4a47435268ec528e668a75e88dafb3b6a9439a93b46e3a354bb2246aa6ab129e95a9e462ecb16e891d3d6726eef3d))))))))
(br 127
(k 7 12 0x8354c9b4ecb317a6a8bd16a2cd07a8c756521aa14e85ea748e9c5133d1566d9590b39aa566da849ab124ca453a244d5205128eccc21b4d23693a1e30cd496a4a8db551da891d43555389252570d47428b546ae248e96b712652221a46cd4a526542bb)
(br 134
(br 142 (k 5 10 0x87883b14bf2ecb3a9e3655ccf899832f4cfa1d444bb0a5a99e46c46d6a8da89025454346d2371) (k 8 15 0x4fd8a4ea845b6e25e9aaa6c7c29542cf0cf6a8cfaca3e8104cb169a910c336d2b49d42968cd4b507b89a120430d8a17b594ea8455a9b8118a2cc972953a96dc63e44c529669faf4ab5c54d00d3c922b893a6695f5c65a46a9ac5a8847cd528ae2910793a93ab794aa12b6518a555a9ab8d45762dea115f2d16f509e429f5995a4e1fc9d89d44204bd274a169956cd67cd4a194352e3e9ba5a97a0e0bbb8aa28317a9a98c59d4a9fa0eadd4d438d841d3abd5353543d2f4b586544bb33d9747))
(br 131
(br 142
(k 6 13 0x315b6b527aa91b69aaba968b4a5a714e862b6d5d5ad848f99e2fc99a3a4423ebdaa55d28653a7b4923648dc5b64ed431de7e44e6a4d53f4f9711449159d444b4b5629715445ed863e81)
(br 150 (k 4 7 0x4d49aa0443d579ad445466b6127e990a34d) (br 154 (br 64 (k 4 5 0x14266b3ca71424699ac5) (br 72 (k 6 12 0x36d812a4dd1476d88d334dd3155259884669ba4f95a59dc44699a2cee2451476d9135994451d516d889b3d665d0b347d3ab899e5a4a15c58abd) (br 168 (k 4 7 0x334508dd5291aa915344cfe51aaedb13ab3) (br 184 (k 2 3 0xa398aa9) (br 192 (k 3 6 0x29a2899aac94aa1) (k 6 15 0x11328cbf36d3aa394e6299ebd12e1e53ab327ccd09d29cc55e8cb8be9d46aa46e87531436d1334a745ea34dd335420db4e99aa12889d134c5ac828ab252b4b9d374c361)))))) (k 3 4 0x13b1a6bd08faf5a723))))
(br 141 (k 6 10 0xa1a3f3514ebd19661b1c4cd1f9acac1bb352651d4e82469a2052e52cd51d62a7a1865393640cd44d906c726a97a9a44b6e3f13) (br 142 (k 6 13 0x97cd5675748127c5bea2b8af430e6665b1c9e99e47c5e96663b3d334885aad31f26a38b3d3db085aa3e59923995bd612b25652d9ab3caed34dda885ab151f48d0313) (br 143 (br 159 (k 0 0 0x0) (k 6 15 0x11aa15853a26aa266acf350972dc29cf24893a6ea8cc318a33cc54ed3ab314d3dad630cb39daa451b1c5298e59a6c3c9a633f232cca54e863a94b3536a2db9a94d26aa6b1e5b13)) (k 8 15 0x52c529a65989717a9daccdd2953a2c6b8aa35b0a55092229ea6e64b3a8ccd8a2bd0f32cc32ccc7065e1d0f5998f2f67c4cbb28626b7110f1ecb39ad454d18ecf4f6272d0b8d6cb39b6a994eccd454f2cf33159cc8a14e863a5a489aacf314acaeea30f9acac14d2cd8b1351c2ccd3312b890287e14d54b62644cab66b3cbb9ac9ca6897b3ca75fd775bca1a6695c3e6b23296919aa52ccf51ccd9a8cf32a9d8d315b5993e5ea74cd67cd53d48e2725))))))))))
(br 88
(br 144
(br 135
(br 141 (k 6 12 0x4f547415351963b94ebd3542f4f24151226c9358513355524f692dd256a19434ae7a8fcc41873b89ddca18a95666a82c1c4d52f18649d0ca1d1d9632d7723) (br 137 (k 6 10 0xbd3742f4c79e99e1e62a8fe1c515355058a6ea2a3763e8b12b54c63d0495926d59ea3f2d27a7f935595416289ab3ca4c557a1533551525585bb51) (br 145 (k 6 10 0x32c314c3478bd409fe6a9e43564e9a96e292b332d8a0f33d457328b19e1ab3d51e865b8cb30c3cb13492a68962dd46a96e3558a67a6b2d) (k 7 15 0x9b29e4da3e25a9522e5e966dda1b0ca8a774b29c28a8b45cc722aa32c2a298ee6c9b06262a4ac2a2a5ec537566584ab5153d2df4f6189898a2cccf5e945585596ed44679ab4b587b79312cd8eb0d1c52a8e8ba829acf68666467b0a839bb51a5b2c459364ecc759861966c75d93d50d412f4cd2cd56276b32adaa292b326cab30d41a986e9ab51314a9a8b1597898d4459986a9cf5ff2b))))
(br 137
(br 149 (k 7 12 0xb4ab35126f3d4cc5ed51af87d2a46ed64d5ab86d92e7f6ad8333efe8dca436d4fbfb0eb3abe14e8b6655114a4b9fd2daba4b3b0cd2f6a2949075fd5f9ea6641cc322c9b4b8d54cd4a27a94aa296a66c52f566ff0cfbf94b83a6e456ae26ecb30cfe4f55230d6e55d372bef723) (br 79 (br 170 (k 5 8 0x13d1ba4bca5152529ea672d0a9ce90ab0d44354cf4d9466dabc3fe0e5292f1b) (br 198 (k 5 9 0xdb2bd6f59551454c518a57b3ca88bd578dd96a3771) (k 7 15 0x892a45487b9d2de692df45043a28d3972546688131d1b265961e51b6d9467f0af25d1b9491bafa2e930af4d9464b596cf0856659a3e9aa5e9ba1aab0ca4d5a873d96885496a228cdb2f55e17b075a4a58ddc449c9b5059a6e97ab88cb27adb4ce5a36cf226ca336d5e8dedc57d0736ea23150724d162555e8d9512f4dd2bd1bb8ea4574bd314db526a231e7fca65a19e9b28cdb579078da679b))) (k 6 11 0x2f4c50ddb0b34853548aa6453e0e5994a9198ea913254a245a66a9186697b61174d594a924488b2bd1b4c8a8a36cd1f454af4dd226e291)))
(br 130
(k 7 14 0x51c9f24a2663e8b9fe3546aa4add99aec6e9122a6a1d1c44d549f4d85fb74839bad531d771b24e83a36678a1c9d3752d3b4bcff1bb1ba391746d4bb888526645a369faa8a931c7fa0e8daf43ca5254b7576cb10726c3cb7576c3)
(br 127 (br 138 (k 5 11 0x32ca726d076dd4cb32ecc324e5b98a619772329e8397733) (br 131 (br 93 (k 4 7 0x2a4a127cbd36c4ab54b3) (k 6 15 0x14b4cc59a66918315874764d531fd234cccf2b1962cd8a18b2b669aa59296998592666795d542cd8a6a99aaa9d49595324e3691a669f17a6a99a91)) (k 5 7 0x2f57624d3ea3b2cb9a669f92e314d55295130d3d4ce632b))) (br 139 (k 6 12 0x13e6d8ea619773b1969b98b234ccb4af26e8a0a6575584d53749292a6edc52246c48c8efe28ccb4f854cf455a352d2664ce36dd15ebd1664db557707) (br 141 (k 7 15 0x99926d5091a3986958dd5268655667290c326f43a3a96b9dc49998b6b2a294d94307476186ea9329a1ae75f0a3b0d7350e564f977591b632cdd525432877d66c5eafab2da54ba3d4c27cbb17a919485ed1cf2548bbaccd44f99651d864dd3351d7723) (br 131 (k 8 15 0x51c1528fa6f476194764e8a6a9672b2566aa6e36c6ab172ba3d0c958fe628ab2cc6a967512a4c5a3ccc6e8a92ea57a7ec50d52a59a6ed4543a3d4ca393e0e6cb61cdb2a6b6996a49bac32ce560e66197659cac4acbbb68c32ee92dba18a393ecb30c2a5562a58659cacbb99ca428edba99862ecdba186a90abb99cd4c48b394a665552b27cbb2ceda0b35da57292ab3d1b747a189f11657a5abb2525495f559a94725d2b27ccb24c65acc95a8e65b0d8b23) (k 7 13 0x17e59adcbd1966d9662ccaf4f94148b149b976065488b34fb2ca326edb2ee464f45dcde7614fa3977752be6628a63acd33147b287db8d4e57270995646324cb3a396948976618c7514bfd4c5eeb32f95a671f))))))))
(br 160
(br 148 (br 130 (k 1 1 0x13f) (k 7 15 0x1b69fb146da7e988c74fcbaafb719b9661669fc8efea7c9d2f2c6aa922315336397a534b303b5ec55330d5b8cb5b62aab8c546696adbcb693134ac96aab1f12d56ac64faaa998ad2ed3354d238aa57172a22d58a44c2ed7d5e9bb3b8a9134ed239685eb1666a1c1c9da6625adb5262691a564fd2b5260eff)) (k 6 10 0x20b49204839fe31cbd87ad45a90262a6a8527e6ea44315592d49187d742661e7fa0a9690b450cb4cc9326ca348c5eb0e1ecd22e8796e13edb62a4e49d9610f61996c526e8fc9e6715))
(br 164
(br 148 (br 130 (k 4 9 0x839075e8912d52d4498e30e7e6ec6c8da5b13) (br 137 (k 6 12 0x535271b65998f154cc6588a9fd3645a36ad8d5a286acb57db8a7ca2a2a30ae229a4cc557148aa355236544c51462a454d53ca5a4e8b8935a8d549ae444492f2d31a7966ab462cb33162a4be372b) (br 127 (k 5 8 0x17692cecc317a59977234cc4ce7e8aa6232ca7919bb1b1b6619665e97707) (k 8 15 0x59adcbd065af4af48a564fb14276ad97adb2632b2cd338aa862a5351672d91c1c2fd6328cb3ad9969b8c527c8f1ba6296eb39195b53d379986ed6ccb4de77274bc4fd96b398e315274f865af49fad85693edb2f54e4d95f4fe5625630cd55d922a919a5aa7c29d6a66b6c29cad244973768ac099a8aaf60e97c6c50d2354d33a2aaea8a7e36d23968cb4ac2b4bbad8c52ce5699b6c4aca3afadb591662452b27d8a2b6c5b2c8f176bf93c8e2b17)))) (k 7 14 0x1234ad350cf4b4cd5585ab2c7723cb34b58e48d7157c66cd68b0f13b4d58a4bea299a0f1b266a88ad98ec52accf5bcbaa9aacccc9ab1a54a5b5187c5ca2aba624d54955da8892d44f296a0eff16330e3695a66544b7316762d717a992743e8e2f4c54cdfe46c31e2e4fa8e7fb14b7acc544ce4a9d90f978a898b334ee2f05))
(br 168
(k 8 15 0x1454cd474b5250c7355459592b56e36152bd0a9244ab6acae764ad1bb3a8e1e46e97aa95166b0f29a9aaca4acbbac8ac9524dad4a6a6ac53561f1708dad487aa57a1aa5eaa4b59e9ba968a1c6e4e92a0eff1174fe6617b174d5964b50f9dc144f4ffb49074bcff51d0f2fa878b363cac9597656ad263c6eb2334be8926ed6445d7a4ada6cb1526636c6dcacb1aab3514d2cdb6a9a6b2d898b1d4d35938a1cfca9a5b138f92b36d692a69aa574d3744ac5d92335548c5334bb2d53e1225ab352d6dc1e3624edb5652d135565379991b96a7f078b837637351873f828db50c6d98e9a8a75ea626ec6c6d98e4497a6ea6631e5b1349dfe0792055a4fe644f902b525a452c292895e74aae2455479285020eab732cd08195966dd16a2caad6692b2cdbb7119d56a5a36c9f4b56a6ee147f92b45cc354e3636c9f4ad5389af62b29)
(br 172
(k 8 15 0x26b2d4fc316769faa651656998c52de47154bc95a7e6d98a5e8baaa5154b499b360f1b1462871ba2a5b1f152628f255d0a4fd9a27d572ee5a57d6d5353f8ac5c4b4a1cfc4794e4da5c96c1d238d891c6e4a36d3f8abfc96a361e4852f55a36c62b1cbd8a8a95c545102c2ae25ec5657132eac697a2eeba9695a12d9eab699cac3fa5a549365bd7466cd61e4d4b58f95f236b0d0d358b88db348d99a87dd52d8392b46c8da6c32e562f55a2cccb1853ec5236879fe94ade2b31)
(br 148
(br 138
(br 94 (k 6 8 0x51cff36c899669894f44ea69fa2f27049aa94211a8bb2d13097aa8bf1eb6d2251d312a7694acf2c5) (br 64 (k 6 12 0x1134bd276da3695a2e9b24ea113e284852352d568ad488f2c50bf6d98651956b51534ad668b93edd) (br 44 (br 194 (k 4 10 0x244790c56da5663adac6a5a46ad4dd) (k 6 15 0xb6b3b4d257452ce8ba569fec493cc43ea5a0aaa62cb44db69fa2f270ad495b6a3a6d9a469666e87d13f2d2b4715858b71)) (k 6 11 0x1615b52d2d495b744f8b09f56d2fa46cb58a0ea59522db4acc745d9a4ad612cd176e8b331c91c5c8a4ac492cd1736c3b71))))
(br 130
(k 5 9 0x2364991ba3d4c334dd8daae336662b4712168a334bb96cd49989b30e373f)
(br 127 (k 6 12 0x2572317a1f56d14ebd5493a6e92b244bd2ec9f19653b6cc75a8932acdb668c796c6c958bd31cb4912db8d84fcd44f95a59b6e5b13) (br 139 (k 6 14 0x4fad49accc4d666cd2b656d4391aa648d3599d149ad5c30e36a9a673f04d58960eab575854d4f646b195b8d8add54bb58e672d1336059a5a84f93a57c9e8a20535195612aead27e5b13) (br 141 (br 131 (br 150 (k 3 4 0xc51764f9b735) (br 102 (k 5 9 0x2f4aa8f246a4691055aa4bda2b1a490dc46936b515733) (br 90 (k 4 7 0xbb6da56a9196559225daf448a049f) (k 6 15 0x2f42dabd3754d354914cc7a26238af4dd3568ac08bd4f47d3548dbaaa42058a851e417f4523ca15e9ba9d)))) (k 3 5 0x4b46d9864da5cdd)) (k 7 11 0xa9b6cbb50ca1cac6da569ac95331913366b230a395ac55b54315a5dcd6472d0db4d6c636cb3516562a7451b65eb345a4cf66a8b7117fa2cd64e0cb26ca74fcd44faa620e5992e9fb8b6cc713e54cca671b6638a79aab65b13))))))
(br 138 (k 6 9 0x147b4d7c2458b8925f2718a2649398abdc4895d1d1b0ff46ebe62ced17b4dc445d7aae8cd19b2726d1245d754ed894c96f65) (br 130 (k 4 5 0x1669fccc8ba3e92b0c8ba6acb) (k 7 15 0x12b50e472d4fd3549497a5aa5a664ed23ae8ab50c54ab72f18a5d96ea18b36ac8e5617a6ea8a2aaa4cd12b48d9a799ac3c8fa6691a7e958cd9a85ed752b13d47d9aa2cd61f1b26657e5a26c918ba4994a4da4eafcf53516f658e22ceb6c50ab4cb3c6696a5497327b43a69ab3387c5c1e48b0a75e9bb1b54837552449275eae31b495235a91b49d3348d4796899c6d2d4960eff)))))))))
(br 84
(br 152
(br 148
(br 134 (k 5 8 0x12b41c5dc5c2456a28f4362976a98d521cbf336460d549d8c6aaeda727) (br 130 (k 4 7 0x36caddfd532c7078fcfd27) (br 131 (br 153 (k 3 3 0x24c66c6d23) (k 6 15 0x54d43334bea3a29ccb5e85edd51d1e54d4f4a1afd6a6ab0266c6d5711b5a9aa66a9b51037a3edb4f4bf3363745)) (k 5 11 0x4cc4aca1dfd71476d2a88a732cdb5a9bb1b49d23))))
(br 143 (k 5 12 0x61ced4b0d56252d5d5b62f4cd9d9ba99c151b26b0727717) (br 153 (k 5 8 0x1847f1d489314a714e5e98aff17a669aa4998b07) (br 98 (br 158 (k 6 11 0x47535528a7645aa5d4d55ee24919266d986659fc2f54e41996395145fca732e0e9392d87a2f712cab8a8a99) (br 168 (k 5 10 0x434b2a6ad090d2f71245eb27f2969d8d595ab38720b2f514cd) (k 6 15 0x29d7b0f474cd14591a5e8ec351741426a3fa8abd474cd83a4e264bd57e1a9d8d336d434ee0a4ed4b87d1c8e99a86a2e828a2c1d274150f4368f7914b87a4643d17416cb6f))) (k 7 13 0x17b074ed0543cff23ab8aca2a2854e565829324150f5f50d13e86d45656a95121a82aa2cb246a75e896a370f45dbabb236869fe19653c7443d664da2e48e0e6561ad521e8688b2659620ca750af45eb7576176d5374cd498bd335133d)))))
(br 156
(br 148
(br 127
(k 7 14 0x30d2131c8698ea1242869026998e2b51a891265195ab71427f20a4c9666591abb29c9192365855916a1122cb4484357948d06898eea123d3a48cdb53af48691e48491102ad448514148d28c8990647a4d4248d213f8ea1865788324d8e55a846554247d453a144a14354ecd093225054758e5b8a16697add)
(br 134
(br 131 (k 4 7 0x1372ac4d956599774332ca890237a6b2b) (br 147 (k 4 7 0x2b665a9a598f6d3089ad966a699713) (br 137 (br 166 (k 3 4 0x4d4368695aa8551) (k 6 15 0x18a538aaadaa118471245d16c4d8d4512b08db5b14b22c9b32eee4ad57d3a5e12290b170a316d29716ab3)) (k 4 6 0x1754754d14b2cd8743151ac9029a96f2b))))
(br 130 (k 7 14 0x28699c8438921659ba41cdd32e8650ef253850ae2a8cd53f31eb61b6a148551aa89fa867b1b4bc90a76ad9434f6372706299a5aa770763cadd9d852cc6351d48da5b60915c55183b6d6931cb3376a6314ada0ecd5a4b33766b13) (br 141 (k 7 14 0x167062d9d6f6cd2763e6aa998752e575b07526491629ab692f6bbad2a597b5a4b3d2d42c0aa34d034b1caf32c9935526dd142a89224f44d1f6428e89d4752d4092d4c83fa67612045551632ecf2117646a44bfab653a26a15e8a8942db4fd214ad6a1951dd024cb14629d46d9964da9c9d669351bd2324dbb07) (br 142 (k 4 6 0x1b73b1225a54d6d8bd354dd90c4d27) (br 137 (k 8 15 0x2cccb2d4dd314918db4996e9ae7c1168926cc52749350893184a71fc894888d374bda88b3376c2ad05a97a55488add0b026547d2d43e955422f6a2224dd90e24484a1668cb265ba2246dd45212457a244668fb212f49962a5c50865a24509969d5e96a29aa11d44cd42bd265510cd3a97b2162b0c9089d2d49329c6686a5eada96b2ac52da4ad51aaa9696a245a97a959eeb616b5bc28930c555656a9a43572a76f2573716aa5c7e462f48929c931423cb146697ab54b60e16a96b156681) (k 7 13 0x276c334c30ed2bf946076c32ce7656e86db050da5452d58669966a1ac72b3224eec25b53d4b563b89915c7322868758f1e5c4b5c28bf28c2457adb142cd3766a56cb3186b1b6ccba985e90e4f8a2468eaa119a812465723099aec7f5091e5f9332bd4e32ca71fd9a4d545246a1cf56d334508f28128a66a658a3356a4cdbb21)))))))
(br 143 (k 5 10 0xdd4ce6b0744d0d05e9ab1352912599ba9fced2f) (br 153 (k 5 10 0x4dc6ec6d2f06edd4a9d7589a3a46334dd9ac1cff0a6349354ecff13) (br 158 (k 6 9 0x29cff44c86a26d5227651965f96617acb2fcd3539ba6ac748398e89ad26a923b284ce942087b692d63ac5) (k 7 15 0x32d674ac9a9235e99a46cc78ec4c9bc14a18c524d7352d4383a769791d91a4e29d4953d438784dc6d7350cb32acc3868b37fd1c87a6e1ab434dcb34fc4fe370d3fc8dc3c6e8dda1af6b9a970720e6ac8e8ebb)))))
(br 164
(br 148 (br 144 (k 5 9 0x44d051c45da6453a7ebb97ebd3345391e59b54475fe89a2e82b1441daa8bac2dd) (br 168 (k 6 13 0x2264b4ff82a2e86d6d85026e865f94f1b82a1a8bcfc4350562acc499b62b5611c5865f8715d886a048d5859b0724e8ba1ad50ad355618da56939fedd) (k 7 15 0x12d89a7e82b14bd2d4b888298edd2f4c5a288929d554749f28e3fd05b8a3ac53765a0c58da268ba0e86ab5d91814355ac8e2441d5b750ad51f02959259a811053341bf231b55d4b322d8cfc89a367fc9eea236cd49ee26071a3347f29cc5a2a4497a0e898c5354dd09f2ed6a4e9865a27e978d393c3448b1b1314e48c1d9b61))) (k 7 13 0x1ba6a97a1b6bd10f5ea64d59e8d551ea299a9c53a248ea0a3fd2b12386a870713d83a6ca722e82a1aa2acdaa514ab5e830912a8a7b07159b0c3dbabb2467fa0a8baaa898a787896aeea525a6ac8c8eb426aa0b693f8b0ad2c4af438c7489a2ed5117c3a1f051aab0873c91e92744d1743c4fe3699a1f052998521a8ba4f3f28eaaa5687a6723978d55668ac5))
(br 148
(br 134
(k 8 14 0x2d49fb1217695ad6eaa119a50d239fd849f92b66e046694227f2344ec35716a4fc599635fd472ee7f75b08cd19accc9dc1509436955f27b27337034b2269592b1772349d13508a1afe61e9b3fc094715a4ba8f3f44ec227f234ad13ab8c8ab49751d0524ea12fea394767e4e89d86976914b44889534b389865d0d5b18d699fe65d2d7f28665c75470ff4399b2b9fd44176d332e861664bb2e9628e408df0718659bfe5661c8924c691fc61aee4625c95a86aac8cb389c841c4d533ecd314166ad5a8b562a06c248c2ee469ba5f5352d1390875484a1a9689ad4cd356a32d)
(br 127
(br 110 (k 4 6 0x59cd4b722682a4e8eb1cbd) (k 8 15 0x9b2cc8f2844d8fa59942bb1fc891964f96ea70a1a7adb27b3527aa1cfca8b02409332b8da462a34d5fd3d5c52d89899a7e93ac3514b63a1d4a3cb47d0e2d8af2b09028293293c7451d2b4c8b49d63b3d90b14898a110f71585818da4e23689a4ec5a28db4fd355846196ab446d2349c8ed849106da0c7129e36a1b4850c6d2744e8a22497a8899c1c8dc8c97362c4a2642bd14f41e56968a6cd44f60edb27b3f14222502a8cae3691a4e27d474ae42cd))
(br 130 (br 137 (k 6 11 0x30cb312215ac4b34bd616a2509434b5375151bb8b6c20f1b6db1eaca5b53122644a1569512f4dd3890b35) (k 8 15 0x4fcdd13f376863769e9bc855b27e50a429b9baa1850cfd354ed21619694846197f53eb62ee869daa73f0c52ecbe4194eb31455452dad9edb628e9dac6a5aa73f4b521121b6951add0da697c7c1136934661953bfadb3f3763e5f8dd659532ab352ff3fad8196b6af553a8da55b0895693e17c835d83892e4197f7fcda3b3f242dda18b516aa14b67b1b0c32ed63176b1d0d3b9f8a3a769e8a1a1b6cad96db8a7a54cc3bfb373f0adc8af250b3a3890b358d93b8e8cb0d32be8e9fc6c3148d2f483336da9b9bb431964f94724d355dcce4307)) (br 139 (k 7 13 0x23adb2ecb332d531aa50d3f5a9594f4dba286dad4d5a88cb3749d66c6c4397e5199b332c68da472d19a6a893489064f84dc6cc332d7650e3b211966d95144963335261664b62854d3d628c2669ab7109327d6a2b59b515865a112599ba8167d8928a669aa48942b0aa2ad9382f561354ea48d5462c744ba7e4313) (br 141 (br 131 (k 7 15 0x5443eb3ab6c84a12443ea4296a0440c745d542b094d476a2969a451642992c2c08a750922266a1a296d5fc8329ccb44caf90af45d97add2a247642122db4f4794857624453a47215eb545449148512224ea4843ba0499629561253acd25a0ec492ac96ac26e99a812292d6b45a284814ac4fc86faa68818e865aed322fd1a29d7ab5) (k 6 10 0xb747d350ad2655962856b1571449ab6918617a7b9a98f57d2f9593da9d6c2856a66a8a96b024d52b476a22f6c34d0b39ab1d2b526dd)) (br 142 (k 5 12 0x4fcbd4ac598c53768721151958429024cb14bd354dd908629ba6ac84a6b6e5b1327ea5c7d27) (br 137 (k 7 12 0x5848129ab1a9697a8a586ab532d291967710c72cd2662cd45a53727d556d8afd8e6a2a3590e2db4d49aa446ea06573315a41840b14dd3566a1c420dba4b96681639512041c5794d6e2a8b1456ad4d56dcb424d3329c8137489132974f8dd19a449666ea044caea97aa8814cc40a9c7f2ea42a265613240b14bd2d58721) (k 7 15 0x4ecb3276bb58cd350ca8af72b256a38ad4acbb134836192e1d93b6927695e1c6dac72d1612066b234cc4f545a38d361eaa4f89128f7b27c4893edb32c2be8e61aee461565dcdc4f9776d3768627cab05f2be8e61aee661ba4299a891d43e97a66b147f1b691aee5721))))))))
(br 98 (br 172 (br 130 (k 6 12 0x4fd354cca38573fd76aab0eb8dd41ea1a45d1f38e74b494a839248e8e3892869da6641da65d966d50fe99) (k 6 15 0x514515326a97b4716b1d4bd6f5451f08691e4faf48117ad52968e2ee6a8ec1d3b23a5c487285aa9d8249ab692857a4cd32ff45c9aa76a2aa24752b99a3f13)) (br 180 (k 8 15 0x189147c4cd4b0c74afb069d90ed5312ba9aabd135c4b730518e4ed476a8d5528d55e8bd35575b291b31cd51ab139a88daca99a3f896e60a5316b5963aa391d9d883e257a82e74295139a8718e90a6a989829fc414a586aea20a8994c388f482e747f6a8d542e842c251287128288f18499a4422a85aa20ad55846a428d54173a3917a8e83d52a0a1aaea4ad5349d434ed0f415136a889b550b7132a276969fd338e90db2955828d53fee299) (k 8 15 0x41c83d8499aa29e91308ec8cf4bdb8b54102b8c1d0fb0b3a2050a4b53d2f5236acd4b0b0a20e9fd453340b422c3554b4b5b8c74a8ae217a3ea5b75674e2248b341dab0517a2d63a4750d2f44154e41dc5136aaea1515b5338ea04d542895a868992d9eb5485d08aaaba96a671d684aa96b654148eacb7120b2f5153379028c35716a94a2265393e65c1d8548e6a3559d584395c63a5d4d58282bdaa9aa0ab311359e1486aee4370aa50d59ea1a8e91db7a8e99c8c32c859a9aa545478ea0b07bcee482a1ae0a3a4372a3b913105a790f4fa1aa520a42a248ea6a82aceee1aab32244c9aaa5c28a3a2e2d5715b63a1ab912866b3d28695a66772668b887284799aa0b538390d4743c94296cd44ac79644a14767ad51aac1a7683ae3474ce4789))) (br 93 (k 8 14 0x5287d348e22cd654cd331d23e254aba197586951185659bb625973ac49330514324d3307699c8e0e48d4e435053b883a0b431fe83a470d20a8bc7c91a9d0605f4588297c693d946950be3088205f4aa649edc517529175c55e83105348bea75990545ca18ff95c1c5950d4aacd36d520a6a90d2672321a8bcfc48dfec5a9e99c1d963fcc71247150af445865cd51d48e3623ed54d51d969331975948c566863ec760e4cd1f8b97b4dc5eea33346c23a0e99aab9127ccb094612260add) (br 143 (k 5 9 0x1073745f96a5ea9c1fcc76a94a5e9d4669ba43d6a931ba5e9023a94a37712ba90a89) (br 153 (k 5 15 0x44c6e9563fa5e93a463a9aa5ea2e7fc748924e7fd1d2b) (k 6 13 0xb72fccb37482ad4bd13248d3f5b95e2bc996697e6590f226db21ea35e96a6ecf4899472256e5997e658a35e9134156b6520a5f9ba669aa5ea2751)))))))))
(br 106
(k 7 14 0x34d131665ba4c878ea95a664888698475594cd4cc7fcf6720b730aa2999a6b217f0746d13416524ca9c4a91613e97ca4992264192a6e9e435a8e1ee1a6e985666688b415172cd5624687a0ed313e1e547130beb491646946b35e91363b3c2723c94adb44cd3868910e85f95e79246ba434851685761a9795e79184ba2b24c9848546894a4425d0f699e57ac5)
(br 110
(k 7 13 0x13354d4b0bb94a825ecac5dc8c26caf678cf1fe66499392463f1317721cc35e99a89c6c4a63699a27170a8a5e83e75395865213994c4d23b89612f6b244d234ce8315089113595e8bb18e45b3cb4cf5519ac3c4cd764ed860bb94af4cd272c326e3705)
(br 102
(br 130 (k 4 7 0xa724d3328cab33c9ca1ec3) (br 94 (k 6 10 0x44c27da71519d51094a4a8ab4d2e4f86743d868921a91869a2c9f83a2e878c351828b4e26cf26a4fa1ea7) (br 154 (k 4 7 0x33c7262ce4898ba8d9fe8bca469) (br 160 (k 5 10 0x113434ff9ca8e4f91395a1e8110d3fe724fa5641a1e99) (k 7 15 0x3fc8f99c629fe53cac9f20d0f0869fe8ace49f2447fcae6e48d2b47cff46d17b692b47d1b45cff1d89cac24289f4cad44fabcbf8981ac8940abd0653ca444d1b3fd159c883ce45dc488ace49127ec214e55a7c8343d3365)))))
(br 98
(br 94 (k 7 11 0x831d491414ff45d070724c93720d12294da8a88b20c990967f3c90750c5145d22bb20f132264891320c994b8832457626443585354fb4c1064ca2cc21068b3690f21c41a2cf24ad071063ac4d2e4dd6d20d151164c9e576c3) (br 158 (k 5 10 0xaf21b39214792e2a2a648989f7f90a63a343693918e1aaf238d047f264f2a51130e4491e65335) (br 174 (k 6 11 0x4e4851395052f2e939164daa55c4428678a243a730d4554b59031cf25d9c86d215024e485accd44dcf24e4da4e61b05282515652ea0a99) (br 134 (br 130 (k 3 6 0x9ba8693a3edb25f1b) (k 7 15 0x1473fd2f0e2368aad6892428ba0b22e8929c9b485468551e52f4c830d1336d0a388a539584990dab0e54eb2931a12fc49b4551d436975615d49994d949c8e242889a2b391c4854093f4cd0491a2a4e4da1b51526682266caa5)) (k 7 13 0x1b649164249230520a892648292936d35428206268aca42268dce652452268b9fe3890b4127275272a5414db6d061b128d9ff29468a21856d1b435528f422a97ca489a2e8ad65412945da5f050b2a0d14da5d)))))
(br 94 (br 83 (k 4 8 0x3c90d48d075d88d2dd1f958793ab6cbf) (br 103 (k 6 9 0x9a92b41cfe46aec3aaa29a86d46b0c9ca1e4893e1ed0695c4c45e4e2451ab328a9baa64de522449f4ae262ef45585294de2a24e89ca52f48e1a20497c361ed3) (br 93 (k 7 14 0x22d1b13350e629f93f419668dc1459a9eff45ca1c1c8d95617c4b0963ba538b53e0e2769ba46b09cc8fa0eab4a62a31248ca61a11641c1cb37fb4c47c831dda620ca3a183ca0c959a91ac310f2f861c351743d1252a2ac7) (k 7 15 0x11655a953141c5996e4684f8b44352ca0a0e87a7689a5f1f6998e306a390f2d63ed3618899fed323666890958f69d95643106308d71f58410d1f655419caf236912504f2949d5a663821ac2d311b511558715)))) (br 158 (k 5 7 0x1e48921aaa8ba9909ca24792654b6510d626fa2ec9f4c8bb29) (br 62 (k 4 9 0x43e4a42a24794e444c150d0714e4d22e90329) (k 6 15 0x2651b415152268ba1e8294a4a62b6d674297394acbb13e63ac236902452264f9762d14e5ddf6524286797e6d93e5dca461c55324541650ad89feb4ac3515291b82c349484e6caa52ca99416ba5d)))))))))))))
  · exact (br 114
(br 110 (k 5 11 0xb151af4cd26ccf10d4fb44c51294fb049513d30652c9) (br 100 (k 7 13 0x6b23ca7294972423792e9f3364bb0e13a7729ebe4851d91a8c4f8995c54694a0c29a4647aec4865a56e92268d242b0c123c492ea39093b5f52d8a8a38e857c85864cc4499f2d88b1448576a5ae695a4699b44c1) (br 150 (k 6 13 0x314508b52849790897b0ab2a8a92b916a9293530d8a45972b12a448c97619765e99a4696267ca42c4bb2f4c312e992a58b11) (br 165 (k 2 3 0x11148d5b) (br 145 (br 142 (k 3 5 0x9c96ab9304c5) (k 5 15 0x142d527cc32f642b92c4c14d4a94945da7a2d5732924a6b89f5d99ed126a68a4ac5)) (k 3 6 0x2853b2f4b144493))))))
(br 112
(br 144 (br 146 (br 153 (k 4 9 0xbb57d6f4e5554ed7f35d57) (k 6 15 0x30f6f1ae43b0e5393dbbd4ca306bcee9aaab3ea8a92a0af6c9aef670d76056f9dd7cb38a733e775b1775054da9ab757)) (k 7 15 0x40aeccb3046bad432c45aecc1568adb6a7aa4a945dc2dbaad6ab94b4ccbacc5234fcc12d65a5d55116b2da6af46d93e32cbd9f829d5a8128c2d5aecb8ae4394e4ba7c43aaedb96b144f5555398a6899667a5acd27a5dcd753696a08d75aefe52ece52ebe52eb6177326a73dab9495bd4d5fd4155e465069e13eafb5d5729e6614b53b25552ed575367f0d)) (br 156 (k 5 11 0x2026d93eb8cb519345490bb33da296aaad54a525) (br 153 (k 6 14 0x19b3d050cbd65a4aaa2aec133e821aec12869aa8c34304d95461a9eaab311b61777765d5735e1b2d05db5e1b2914d86a926dc94689925884f95b2d244d93458a5a8db534d1669ab01) (br 165 (k 5 9 0x5ea932d07f364a31475796c3418a9faf5495665b1929a67ca4d1) (br 150 (k 7 15 0xa6ace51d5d2f4fcaa93e97aaedb05ddde92bfa7aa0949b39465253dab9554f65e146abab55527e8610e53aec9f15ad9d55639fc345696a33497aecc586a9245a9a2d53e314cd6dc046585d93e5acfd7a2f69250d314f54916a6ccfdb719) (k 5 8 0x2b6988adcbe333d5054d2ba26e929ea9a17701326630d21a436825267b23))))))
(br 110
(br 138
(br 104 (k 6 10 0x12359c9b08b41866cd8a0d5cd991adccf1872b5734db1c3bb4e338b188699a0c335b98e9316267992247574f98ecb) (br 134 (k 6 11 0x58cd704b997294f97a489aac11af310b9a86820995c96f41969826597a2f4cb5cc6598b24aa99260922989aed9) (k 8 15 0xa7ace31b2455e7655e471919b20ece4bcc46c8c158e3232c9312665c655127665cc466c8353ecf294fcd49aa3a1969923a91add824749aae65228caeb0c918664b95ab76c84faaeaedfd7135e326a97316d4347411c5bc3a2ca311d4593e25c5b48d460b72e48e0fa3b874cc3323a974dcfca0aa29893e16c975cd375364b1c2b562bc8912b4d513e569aeb11aac18c8afa7aa346498b0d7227a8ccfd5332d922be9aab5731719aa62a2c649aa5e9693535d4398d85b261c60d74a79ae9da8aa1cd652bd)))
(br 153
(br 128 (br 107 (k 5 12 0x4fa1ac32dc730a5305712855d498a6318d639b1c27d8683) (k 7 15 0x3bb0c6193f9734468987570974d8ce30cee2ae56b0c5318cfe26cd63793e398548d66f35f4b25d260ee2fd2daf1862f9324fa5d46c712b4d83f498d12a49f4fd2b4194653d7f1a25493e95a0c99cd8c323a760754a4be2393261926c753c952a49f2c6b9cad2eb7)) (br 134 (k 7 15 0x11d5c55535c6b8c74badc1dd2e37a7c52d2b25d6e31cb76793e9b1ae5b025ede9fa6d8ebb9ae6309727d6e08e4ba7e95adca927d366b1ae5b9cc13f4b11c975b99e7b0934fd2b5baee2dd9e6ba0c4192e97a7e0be97cb85f5fdb765d8f4bc4bb073f638b79dc88a256167d2b65d5f4bdae32424ea2bd98ea5b5eeec31224f94b25eae0be976bc67495bfd2d8e66ca7d2d6ea3) (k 7 13 0x9f17f53d6e6c9af2b13f4b94649a96c72f46cac3352ae66d5d6395f09f419466cd757a58cb72964ba7c5fd3eb1a3a52d8ac7173a8a769ea82d79a8b72f49fade51b1cd795c4420c8ee6c4752d6eab94b63b444acd188ca44acc717294ad33588a6257da325)))
(br 162
(br 134 (k 6 12 0x4c44ae825ecb40c596a646333e82acb2496864a5e95a6a6ba3ab72d6b25952f4d662d92828ea629aaaaaf8a0e54a5594ccaf2548d252cd65b01) (k 8 15 0x4b56117a9aa56b4957a0b6495ad24fd5fa0b253d1654ed5953656535639a935a58b39af35a1aaeaf94d193234f53b4c5352aeb7abe96a6a9ec74ab9b2639574b54665d8cb398a98cae7f1929aaba769aabe97ca41dccfa5aae52e8653561161b3d0cbcb326ccbe6a59d9d187b3a7ab9d5d4353535a9861e1cb1ae6b764c97534b3d8656af845b1c4986628c9b6388f9b70cb755c2dc9322c9fcb83ba8c8b24d8eaba5c16e45b652d24eea65955b092f4eeaf8718a649aa67a0d5f9fc04acabf25))
(br 165
(br 150 (br 134 (k 6 10 0x16d1ab7f5e59355c68623551b231d9230e024fb9a9b0bdb28b7294bdaa8bdba9aa60d8455543586523268257d7180e144cae25e89f405260ee2793ec3418f6325554053773) (k 8 15 0x989596c992c7282c2a9b3f0c55463a6b93e648cf9d8c5b28b8acabd2c6ba5b53d575592beacd84b0d367f1906396a812e4d91b2c12baacac632a8a8335016a81504c18e91962d9d8e5e4b8d0d4d9aca4b392e28cb533c9f1464fd4cc35757a2cf1d23b6313fb3a7c2c97ac91678e8ceb189fd9d574f97568593711618e96728d3e64d4d5d638c755431e32b9a7e6b111864593e33d295344586b518a367d9c28d866295a5499e64dc44f99f5d04daa69a67d4d8e19ec727e7f01)) (k 6 15 0xb1b8a449f2b4b8992aacc4445554f663014346c8d15a62221a68c457a8cb22c2aaab6868b658d63c609a2aac46629e863ddca8d9e86a6c746ca9ab0a829ea3323))
(br 168
(br 159
(br 140 (k 5 9 0x1d4958eada9eabb7527b850cb3653d4ad318ea02b5) (br 145 (k 3 7 0xa7a5668c75414d53d) (br 151 (k 5 12 0x18e65e6c23e1dafaaacb11534d7cf420eaa80cd531) (k 6 15 0x2e6aa56d5da0a1aacaca59c97afc454d1b25eaca59c5b92a5ad5457d478b88a9b1d29aafc044ae2280cf42dcc7536233b2eaa7a7b351654eeea86ac331))))
(br 140 (k 4 7 0x2ceb0b4ab2a9a57e772b) (br 134 (k 5 10 0xb958cc154c61d7d5748c28280a0d61b3aa691cd418329c29b280ac3432b331) (br 128 (k 5 8 0xb2b0ab9d4d5d30f2f33e4b832e8367c393bb7abf2b2ce306a697a7735) (br 146 (k 3 4 0x57d575052f) (k 6 15 0x13504c9076733ab9dfd539a8b99076761d6b54e824ae7aaf973554d72dcb7e1d5f9d935978c2b6a5aacb53abc441dc9735cb7958b0e1c9763a46a1cc529))))))
(br 171
(br 150 (k 7 15 0x1115049748ca9b8eae888a7a92d4d1930617aa73f4ef0e54f8644525575534f519b9a46c717350e022bf019fa4a8e832d4d80b1d59496a6a918213f3b2bb3d1064f9933f8893f54d436c91148d5350d618ea52bd2226096557e0257c919977309bb9a7f6758682406870d) (k 5 7 0x404a95656915d9ea2286cbd3b2baa0aaab0a1b23))
(br 174
(k 8 15 0x5053526a366e295a9abd2c69593e63b2c31d774b84bad44bac4de30cbd418b396556e629ecad55c3abf11262a6a7aaaa6a4d4cb3653d8cc04444d96256195ac658cd960e5ea6a46aac3458d432569dd9d5f16e4fcfe82b2899304692a4d99a8bccd5620b728d172b1675be569da5e9fa7c32d6a60b1c4cb324ec95cfdb2bd88a52928364c15e96343097a1cd44f95fb1cfc25d5fa6a6b2b8c8c14bd5f48c6ca033f54d5550e1b2d)
(br 177
(k 7 14 0x12b4bc4651d4bd6e2dc9fd7a0c9a89f34ea395a5e9726a869698e85e99623cd6339b57d230c93668292849b1ccf05f1dc8f4bb36c387721d0d41a8c31cde23b2e022c2b4d4d732a6afd04b9abf4d4f427a23ebd0624d2eafcfc58573aaa829ecbe2221a56a3b435353d4d5239484192f435655f4f4bb8934b906afcfcaf9969acae332d)
(br 180 (k 7 15 0x2df3bacaaaa6a7b2b57d2f50c80a82c3a4a2deafced4d27e23532aa97aa650e32a0a52505198ecd42a7675ad59316b5d7d93a0adeaa94197955a1c34609415656195843d6d4319359978b0c34b0cac9f96ae210d5c65b11aa92d4be9a9e8aac466a286b0cb53d4eca6a7b2b09b96a56aaa7b318090129b2b8c89f2f6a9af2c1a7ab2dd5a72f6b2aa6a7aab9d2ca9eaaaa7e249ed363b3f) (br 150 (br 134 (k 6 10 0x2b2c9acf4157d2f0586cf2bac8d92d501afaa73f2a6136c2a57115867e4fe0294d5448ec2afaab43) (br 140 (k 5 9 0x16716f26b87acceca6cbc59d77acac33f4f4cda6a9fd0c16abd22c65aa67f5f) (br 128 (k 6 13 0x1465a9b294cd45867ea6aa4c186496e6788f8733eb7a5c61c975bd3665dcea64f54d5ae5e25d9ba1b1c30f675bea69ea7ea6cad5f) (br 146 (k 3 4 0xb7a7ca9b1d2f) (br 148 (k 0 0 0x0) (k 7 15 0xa6aab2b54d434fca9ac2acb049fb24a19534fd4357e82d919917320d59b3cae9a30ebbd4e7a54d4d5066a61d93187a9ac2a6dbe7630f5559427f3641b0e20d87aad9d413364af0f615342f4c7aaab3771068e93f539f88b5bd930cb5e9173faf831c8327e7f55187aacd46bd665f11)))))) (k 6 14 0x348b74c8cb6897311594bd4ec2f63a4061a9ab044be224d53b32e328692f80b34634bd17b2f88a6a919014d61a5542b355506569aa4775634aaa8291abf9362491a02afa63438e8b0aceadcd632d9)))))))))))
(br 128
(br 150
(br 98
(br 149 (k 6 11 0x5754554d494d45bea6b1aba99a92afdac6698b9fb0eb3a764d6a71105091b7320ece67d634cd6730ebf4d2be9d97357e9b7f) (br 140 (k 5 9 0x5b9873552425d4b9fa6a9f1629aa7f2116250cb567b1c88a8aafabaa4a9a27e863665edb) (br 86 (k 6 14 0x6c9464186e5a993675dc5719246a9d5708d23ccf29db620c8736c9924d524fa5c6792eb71365d9464b96ac7) (br 77 (k 6 13 0x14354f2e2f91e9719c9f1494855336ebec396b97a9c36d2e29ca133ddc4f9065a8db4bd5c4aa1a2793eb715750cb6a5885238a54b96ac7) (k 7 15 0x33cc113e27db62a49f51986970db4ba0c3053e525b686a34a6aaab7953bfad66ad6f2eeceb1abe282a2d4eae30c63d34cfa59773046da6a63d365e486761b24c8db6099e8d3245e25c50572b49328d3248373)))))
(br 102 (br 101 (k 4 5 0x539ae8d14a60a8463986b5) (br 107 (k 3 4 0xb724cb10b14996ac7) (k 7 15 0x2be67ac4436aec3abca9304b513e16ca6c847f142a6b1d162524fa72b12a4c71651552e6794ac96d858a5d46a709754942831625796a5498212e8b18e86a8d4e890a329452a2d92608af2d4c150a54b8b069dabe6d99e4354a60863aa6aed0c33ca364a530d192a69f52e5154d4a4b18c88132455214b114d90902a55096aad16e6091a1473f25c94ddd925899e29caf33cc131db6b9))) (br 108 (br 134 (k 6 11 0x695b460a7e2c3534ad4367cd4679937d067ad34555415469569865d9ae9564dc42624fd31a2a96ad649023251ab4d945c9af11) (k 7 15 0x12b2254a3aa32b926c549b637a3263b2c4c57d6554118ecc8c790a924c4cf32d5345075988da679125518e4da5592514956253212ac2d94a498f7d1b663d054a16e97234c9183452963a25c54a42a123e6aad13f4d55295851b3cc924d2ab5)) (br 92 (k 6 10 0x12e4ea5465a14a515a1326d1e49d528cf4849d4ac344e93f27f212554b1d13150569868d729e42958bb63ad44b8f225d5a4a61a8c94230c7b32d6ac1) (br 90 (k 5 11 0x14e9b35cad11e9593656b0ccb02a6be978a6a74d976618a965890b0daec9) (k 8 15 0x4a91253a5c8d13a638952223b95ea553b242a48127d92328de8cb2c11edb2a48b24c9f4b95725d1a295424c4a991d9fb0a6784598d144293e65dd44767e1f59e27f4359e8a98d94264da4c52e448db67aee28b315958bc295465a6626d8e4fd574cdb61835357e565d5654a6427528626d9e36912c5867d0d2e608a2d4d5f2a6afd966247a5436c9fa48a14c642c28c14aa9592ad2223c9324d51ab88a55d5359486d3047d27e3ea62551954c4caa8345568fa7518130569b89315a53f3aa8294a7555116579825d8691e4c12bd5a29d961b4a2b054230cc129c831eccb6ba945d96e25ccf5493a609421e467aa49d3055a6ba55930d))))))
(br 140 (k 7 14 0x33c6ad353d2c229ac5a796a33caf53697351876acac2424e99a9db569a3354da285359b2f9eaba29aaeb145ab44d90cb5353b62ab46096d6cb566a15f32d9b4d35656364cb2b2a4abb1164caca9389222579974d19a6a9a33d15588a862dccf6c997358ecfc595aa4aafa4d53a354973055aae9574ed4ba6957a2a7a5d4b551555504b11b695b559b39) (br 100 (br 144 (br 170 (k 4 8 0x54c5c6aeb0cfd492c2baca49fccc8e98b31) (br 180 (k 4 7 0x2156135457996a4c34304c535ebe67a531d) (k 7 15 0x59d5122ebec8c7435e8acd2ea52ecad527e2af3f52d6b53d294ad33af92b4a533c8c34af95f5d61a5a86bd7d9a2953f17d316a9572853b32f233d14e18b9f90a6cd852e6baae1b3314fe969de1c52d334ae1a4cd2b2633d6a95760d294ad338e9575d68b7d26695a7773))) (k 7 14 0x66d7d4b5a46c91dbaa8aaaa7a6a84dc356d5551d2b58a30551c485161a6ad7d3d4754ba1cc53b088d063a9e8bae5c53e1d675853dafcac4ca76a0cbc9fa565b9ae4a561524a5abf455061a18e5b9af45669aa314d54c6aa21b452d5512569fb367a25668d7c959a2994a63b33)) (k 8 15 0x27ea94d497a72aaa1a43652a595599a7acd364669364486ac846792f0d27e9e3567a2a257c844d5594c8cd94a773326a9ca4259d3267a773fa5866c346a98ac70994a53b33e42264cf4ee7f4bc39210c1314d194a7667d2efa4cd3b13d4ca774b33ee60c386a7aa2ca53f33d3b0d5869b2628cb2e4c56393f55b4899c35534fc952a49fb452baf90d4ad354c42af4557575628c5255b232d9b3f0cd869b29ace682b5))))
(br 134
(br 104
(br 145 (k 6 12 0x169574cd23a95d44d90bd216ca2bd5731daa5291d18257dfcd7498d75d95765c8450e526c95729d875dcd727e979aebb418de50521364f22ecd75a9414a59315) (br 100 (k 6 12 0x9896a9eda4579965ece49fd5c32e6226529a0c84a7957a0c5441ccc99dcc32caf90aae2bd578a8af55e666bd7c5ea3a2be422651d57cbd9fa664fd774b) (br 160 (br 70 (k 4 5 0x2bf1132c998ad2ee4229672a1) (k 7 15 0xcf2b2a109990a677313f659264c99f5f2429c84fa4d6a5d9174b057a7ccf36d8a6684f95e9b1ec812ec932bedb33d6a5b30e266e6af85aa4c8ba59944d93e4c9b6679bc8e8b54f99e16b4b5cd6e4c9e45d8912a58a4e99a29a94adcbb14e31a5229d0e9f33cdb5a9ae83)) (k 6 13 0x4e4a72bcbd11d498ea48adc539ec4e56e5e95e830f641a7c3bdfc3693e60ab56335c4c521ca8d7a6a524f97abb))))
(br 106
(br 145 (br 152 (k 4 6 0x14d5256f286a4cb55d1ae649434b) (k 6 15 0x2e4b53256eab98e55d42324a1538c755d8a292ad29cc59698731e5627a833252b6bc84c10a152d2d5685555b3f4ae4231d8ad9)) (k 8 15 0x1726bc44538a556c842634b57db259d7755c4c5213065a52e22a75c8bd3051157daeb50b5245710a533d6b11525722d5b3552560abcf49b9c95995cb49152d7229233ccd6ccb46c94b4b56a8461898a22a49645dddc5aa6c4c70f4b53921456ce2249b2eeae2aab9a96755b890ac33f45531262aadc4631865395e995cc4cae2ad94b4b0a33b8ae57971585595254e5249babd7d5a24296a2aa755cb7628a5a728aa2daec9))
(br 100
(br 108 (br 107 (k 4 12 0x2552e60a2aad2a4c32dc5696e73186831eccb) (br 101 (k 4 6 0x91ae75761c5698651d9c50ecec3a4667) (br 86 (br 109 (br 99 (k 3 4 0xee2fa5c8b) (k 5 15 0x25c8361d6715954d2e4181dd4954d4f4be5ebeb9aaac3aaeb389761d6733a6cabb0eaf)) (k 6 14 0x1dd2e2525f3369613a5f1de46c71153b92eb704aa5c6f5cd5561d67678ce5cd4b2658e5ba6c5853126ca15b99e8312f96afaaf93fab8a7a5f0e25d8752c178ef236391533ecea3)) (k 4 8 0x1114d9b6975dd6719c1d5294097ab7)))) (br 107 (k 3 4 0x1dc6922a94af511) (k 7 15 0x4e54124b2144425b154b8971be7e91a8c29d467b12252d156346f51a0c5398edb13f51555297413065a29d5e504cf265421716c585666ca4f712616fa4f6832d12e53abc4c99ea1b092d14eaf2867212e53abcc109d33ca32a8a50e87254a8652ad)))
(br 108
(br 145
(br 103 (k 3 4 0x146ad30ccb) (br 101 (k 0 0 0x0) (br 97 (k 4 6 0x96a2ad7132952844b9aec5) (br 107 (k 4 10 0x55d2f4b9764e8f25ba4c5da0d15) (k 6 15 0x288f24b92298af4c55b8971dd4625cb763ab42569fadc8741aec2355a952842a49d1e4975b84ad6e2590e4baf54663976b9)))))
(br 72 (k 0 0 0x0) (br 80 (k 5 10 0x2a32d0b55698a9918a811595698a5cafa8d59433e5b291335f1734b) (br 165 (k 4 8 0x262419765bb5cb917a5cad45a98ac3) (k 6 15 0xd72b461972b9abe2345b57d8a6b95f568cf35cc34a4de2b4c535d072d12a8a96a098b1c8f20c98a42a35e9264c9313059e5bcb55a2b52b6292b20cb516a95ab6afb0dae97)))))
(k 7 12 0x5e98a44982d72b45b99eb925228d724ad7365894c84c15692b24454982adafa84186c14fe5b4b0ad29cbd2e543551966285325acb888db32d726bad435cbd32cb5286420d7bfaaf214fccb5c92d52d454fc4bc858323)))))
(br 138
(br 79 (k 0 0 0x0) (br 104 (k 7 13 0x1af7357cc6aae9fa42831066b96c6515e6f13b16eaf98a929c89927632c909326e32a109b2ecdb8cabab516e638af31d2635d772314a66afa2eccf35c2c55a4a98a66a86464a43163a6695a6bd056a2dc9336c811424992a5a99ab11625aaf632d9) (k 8 15 0x31440c640df195cd72ad284b516eab98b23056ce44189aa0c8d5cd5a61c6572146508ad8c986b99196abd0a761d6755c57315925a85ccfcb3d0e32db31c142932ed8e5a8b957646459234ce4231d92d70bb28e424b5195e9b6638bd244af2545292257a34619162424c65abd41922971464b8bd484db41977191b6b55c862b1c62c646dad4c94d88d4b4cd315424652d3244bb6c91b1c21e32a088b28c833b96e6392e28cc72ee465aae55a0b14b8b72ee466496abd0bb2de7699c8430d423997645897a2d92c76b859c7735e5a91cd44cad519324a09928cb6c294b6284de4b6e66d8a32ec671dc7f24e468cb1d96d9)))
(br 108 (br 140 (br 104 (k 5 9 0x4e4b28af26d6a4ec742ed3935e6abd17ac51355b97a6db349daea9c9af21) (br 107 (k 5 8 0x2d57a61cd4a5a6b1d0c74ad2e3d8bd2d4c56092b98cb521) (br 101 (k 4 5 0x334db1b68724357162c7) (br 98 (br 144 (k 4 8 0x27e8d504bd574cd4b45daab35) (k 6 15 0xbda7ab6aacd5694c5415245ed74aaabe4c6871d05ad555d9f8c1a1a76a4cb496d5c23a98a5aa4abb3f5e9524b4bd63d2c354c92ce5b98f112bf4355e7f45)) (k 7 12 0xc6ab59d1b77d14663447ce49cd2c9cc866abd274b50c728d219a9b6cd16aabaa36516a58d065267231e562ca58cc4c15686da1cc75dcb454463dd4afe4d891555457a6d98f439faae2225ecfcc7a593536cc726a972d6731d))))) (k 7 14 0xc525613695b16aab0cfd6918ac12ce4384ad56ae21cc32dd8ab51312e4c52dd6ad704aa949936d8a6682a521254cf671dd7735d6a334f2cb2623e98a669aed114a28c8b5e99a5a836cbecb91e338db41ac623e572d62845cb5416ba5c484a92f45db6d8a1dcd76599ac9)) (k 8 14 0x8e99a98ce4c127e60a624c4a5305421873f3051b2d098912a759d571ddb625b3128552b52424c4896db243046194241cc65a649458cb5c4ad5535d422848d27ea5a3ac18c8a915236c8453aaedb64b149093a66a7e9c88ea9b3f2674b18aa5c84d713d4c6966bce56a242b52f4d54e56924325648c133d4d4f51d15b31e6a2d4c75a6ba20d5fa68adac6b531e7b3f13d4970eafae75723a5ea9a9eaba66ad216acecd5655351d4c6734b8cb4497))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 112 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(111, true), (126, false), (117, false), (115, true), (128, false), (116, false), (112, false), (114, false), (132, false), (140, false), (136, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 137 = 1 := hmem (137, 1) (by decide)
        simp [hcell]
    )
  · exact use [(111, true), (126, false), (117, false), (115, false), (127, true), (131, false), (137, true), (105, false), (133, true)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 138 = 0 := hmem (138, 0) (by decide)
        simp [hcell]
      · have hcell : c 106 = 1 := hmem (106, 1) (by decide)
        simp [hcell]
      · have hcell : c 134 = 0 := hmem (134, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2.main
