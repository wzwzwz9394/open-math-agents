import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H1.R1.H2` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2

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
    ClosedState 116 238 (0x180200000000000000000000000000, 0x1204601000000000000000000000000000) ∧
    ClosedState 116 238 (0x8000180040000000000000000000000000, 0x1204601200000000000000000000000000) ∧
    ClosedState 116 238 (0x180040000000000000000000000000, 0x9204601200000000000000000000000000) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (br 144
(br 106
(br 131 (k 7 14 0x29d314745390b33d294f63a2031d4f662a2ae40fa4ca7499b3d5ecd093434a72a572ab22c4aa7e8e9455791d4fd412bd3629c994cd72574775e4b91f53366845a54771f4b90ee45a9c54cce62bb13145ca74aa1aa0b2429ca91b5c23e91e66935234cd5ca1a57942b5) (br 135 (k 6 10 0x2bd6338449ee6294b99e93b86a4a8cb2ca38a731e7a32dee678c732d07430a093252a54a75d9975853d5c99227d6b1f) (br 133 (k 6 9 0x5c9525d9dc47ccf5c96a6b1724cd2557a0c4cd726496a8f0a55c99e6496a8e95ea714a4e942539525596acb) (k 7 15 0x18f314746593f270cb47d3a5384ec7d234d89929d3324a999329523f175c8b95598e23ca75796b0112738495a7ca95a854c7ccb5d99e6498e095a7d6a9b2ad31474af80c551b4648f915534c91375d94e67a95239d91f0a98fa469595e4698f157089b94ef714f3d4a63b0d))))
(br 102
(br 133
(k 8 14 0x62d5f4ad634fc25e7e67855d4c40d1c55d7e3e6b093d7d634ee3e5323e5590f7323e25c7b33d726495d5d9dc27d6e4955e2dcb9265258fa0c28ca92acb727e95abe5f0ee4724a538f8b92dd07672c29aa8a4d4a5455452d67a57d3f516aa475454ee560feab2e545988ab514b99285acfd1586b2c49d2b5b94254a2e5596a262b4a83534ac5bd1d3b8f8c12a4b50fc9faf8b53f93d4950d57b5ca294728ab1cfd5f33caf4a9331f517344be4348ea1a95d192b4c535bf89d2550d12a7d1dcd7346da266b712999abd0633d7307)
(br 135
(k 6 11 0x495773d24a86c549ea1b2913227d0d5a93d535532d545a091b4364a305a31f2bab58953e4a95a9a30709f3447720d079e93d4959e51d3b5345ad063f43)
(br 131
(br 103 (k 5 11 0x12aaf28ca52eca9176b5a569bb0c6f176479729ba62b5a96a9a573308f5293a50946549828b) (br 93 (k 5 10 0x16d1c5374c461abab59294de66951f42553a559dc4bd1f619329b16ab91163ba3aa1) (k 7 15 0x256b7304689424daac5aa2e30d178f8c3a3a664345e2d68b9fd474cc72218d7324b523c559fc9a35ca12b87f3089520c9b2848f35c5447ea647e6647a1a26d2b94a6e8914a5587d2655e649334f5235b9729d)))
(br 152 (k 0 0 0x0) (br 124 (k 5 11 0x2ec4f6524ec5d1b097a4e8ee8c71252558e3915fccb9589eccdaf15) (br 138 (k 5 9 0x8ba671f4942764e8ecac8ba4ad7312496ca97ae2919024bd2370a530d) (br 139 (k 0 0 0x0) (br 141 (k 4 5 0x67c7d2b35c9fa462931f5d99f0d) (k 7 15 0xbb8a59d90270a5e54d435a4a4cfe831f15257a822e53d28ca52bd92cf09567a7e91aaa5aca40db4d5a427ca9a894d4de7a268d6324eaa52c73f8f8a5515254e9371dcb90978fa6d235d92748d374ad9f1127a5d93599a531d)))))))))
(br 90 (br 134 (k 7 14 0x11f16e3793d4050b45592216c9b1895a47155e5514f50b52981574a988b5c2256d1a5923ea469f9155453d2dc5263e9ea2ac95ad23a688fa7b4d48e82524bea92b69b4d1152153155453d3692f15b16a495f4d27a4f5153693da693f7152cec7ba1647c3895264c550b5469a54429c958aa468591542d239ea02c9b890b54483a7f3d48e22545793de8345) (br 150 (k 5 8 0x222a2b0c54a028ba3688b5c87b842bd3f80a373b) (br 146 (k 6 15 0x10b0c78aa7e7cb844a93ea39f232d2b35cf9a99533e51e5c98e9bc9c12abb49e7ec995115f0fa68b98fa5392b1f32cd74ae2a8d94d256164551b7ca03451f23e535808a550553514b985a373b) (k 8 15 0x29a46abaa2aaa9bc451b3e4448f948cfa46abb010a52e63f0b094d7485a027d5368a7091b071868793f4ce2231953514da8b92a35d5d4f8a29274ed457c86d265ee950a92569a4693a7132e562554532eaa1f461a348f9af6da49275147d2bcc3192d78084ab5ca989529d56948b24a62e54d2936b844794e4ad1470aa60f1513e9da4e35d611875309d649c3451aeab179574995263e95a7c386a63868a6d2c293aa655c5e2a639a33d)))) (br 82 (br 146 (k 6 11 0x26e86adcaf08b3ca1a7c8dabb09d4dd1b434915d95e4ab245b9864e992d109eaf2b2c5d1b7c92ab9) (k 7 15 0x2049e9b49d12b859f242c8bcf60e87b042648b45e16999eea90ab46c8f8596e61a66d109d2256e5784eb2d3341d76678d761845a2e5493e7c9cc6b94ea9a049d08130d1d3e54e95996ab6084ea8a1167d24cf932ca955b042a53a29d56a2adcaf1961f54ebb70895a0e7323c9d64c5436a2a4e9024f9522ec5db2ccf2acc9458bb2bc57b2436ae54e11a454f7649b4911767baa5861527badcc3325a30d)) (br 134 (k 7 15 0x53936c32dc26d86bb09d9c2b29847d1b68233d8692ae45756b2456e5d9415784aa8a936147091f3dd3da09f46793683a9d7208592e774ad726b95ec992a7409b22d3ac94a6768ea84708ea40a221726b9565b98e75596822aab48cba1625411448fa16e14aaa432cd755992d11865785364a9f92a91ced724ed52949a2888549469ea52c32bcc92e5c2384b93463a8d) (k 8 15 0x28cbb1cc8729c9f2fa4746d1f4ea474c7469197caa45393e3298e518c754b8431e3a7ca6455aa66398234a844091ea298ec90c7b2aaa14ef9a288b8e56d4a867a3688cad3714580a228799f4341d5243d0770883a56750eb6510b8395595a5545609a20e15b95e5d99e63aa44adae152a745dc246a5227f072ba37a672b8eb045d95e4c8e1538af47cc78bb262a9d266b299e7b9014cd2b609c268cb415e63a759325))))))
(br 135
(br 131
(br 104 (k 5 8 0x20a86a9462a525bc74e108ea5ac50ee43a75565bb347b) (br 124 (k 6 11 0x514a2ae53113394a46cd222b50b597a72336528cc342ecc0b3c9d1c5113059a98cb45c8bb2ae5e98ab22d4c196c1418d4f4feb656d574fe5214298d3e7a67ad71d) (k 7 15 0x1730519f1d454cd22a8fa829ca62969314b62247e3b3f23e88d4d19136359262731f4744ea8a9ea2a70cbd2d48cfa1455c895648b9324ee9b09e318eebb2ad4e25e94a72b92474528b1d38682474e1458b92bccd5aad70d)))
(br 143
(br 134 (k 8 15 0x2ecb50b58aa72c9053ac551286ba6544f952712856a28ab52a53968a4a5349ccee9ea516a648a2ced3f49420e773952a444e545a08a94e4fa33d232954e515399286d2556ab90a7a7aa1ac6932adaa1c4913a8771426d648678da448c3414a502528a568b344ed2d4a69eca929bc82ad9a8514f4525466a5ad5a087b29c8948ca5688bb334c92dcb992b842a4d5335761a2cd5697b1dd3f5c8669b445a956f1d) (br 104 (k 7 15 0x6d9fa4e94a4660b3466852a46cd88a4f3d4e466a7b3116a489434e8ab668cd988cd708a54c64f2506091291ca59a93a632d18296c6416253d1525528a59895d93c143f93a2942acbe52a533f14f236299648d6e5152927494cfd831d) (br 159 (k 7 15 0x4caac8b28c18a8da64de9b20ccb1565711d414b93b9532e506b71415e4994da6645946cf27616e371369defcbba765323a611beba58ca54c4e1d184dd770e1975d4591d4f5394c52d0e64d9c2309172918a5bc169e354734a5114148ea0a9b386824b5114ed052956a23a98a6c91d3e4a9f) (k 5 8 0x1455754128a6289952c752d1452ac738e8b56689b52c545297305))))
(br 101
(br 134 (k 6 14 0x26d1916e6496a5c9763f9273d29cb11c25cd444959a5c93f8e91d4b676f7276a6a2e9f8cd91ca427ca59d92f4b53b4fd17708b545d9b15) (br 99 (k 5 11 0x494d51632648f27cc11c58b310915587d5496f1d13a8296a5896eb907cc662a928a9465aae1) (k 8 15 0x53d770be11aee4da76bb29e2385f26d575b1fc88a3b0b1151ab1d98842d4a4699b1d4b45cc142635d474cda28b54cd5715a4a32a911d384cd5bd3a2d65215252b14b12d47b20c53a7daa204a92f6a18cd9993677216a19369f5589894af75bc8ea869ea2292a4c17c7b23ac13baad73170a2b3652a0a222963a1ccab4a62a8282ecb5c0a8260a2acd3865a2952d47427d565d94a29582cd06d66aa260ae67a16353e669ec75054b6862522ed3f27e8acd294214a55159aa8a733d13345d9a48a731d4b505989150c18eb152d8cbe4274ab5284cadc9b27ca1294a9304ab15654a750b668a514a49d8254a763a24aa54760ad1)))
(br 161
(br 65 (k 6 13 0xaf23a3e53f45d8a6889351cf76685c9630d1623fbe59e9b1a227df215f2f4761a0ed8f3b04961a63b3c8945d5ea392624d27999ee7b1172b54ead8f66b) (br 59 (k 6 12 0x11d53c4e5825b9c25caad7b1057ca1abb23b3b2627ca4625a66be5173450d9e90d4f59e315254150da88cd1624f9a325435ee3e68e9b) (br 53 (k 6 10 0xe12e55353d171277c92a4b52f49d026884c96ae3be54f1ee2b8de23a9ed19f89c96b3d3dd518ba6cc7) (br 77 (br 139 (k 3 4 0x434435eecd27b1d) (br 159 (k 5 8 0x11d13d8ea643865a9ca46b515686c945890d7bb44a89ef4f) (k 7 15 0x2e4ab23a96a0a5abe428a349572d7ca221f32d4aa5e8ca4b5324a678a0a4acf1daca2a69d9b4a946523a89539e9ef0d14e0eea6d10514772f53c679ef2548e1a58d4f48d397c9a36729eaeace928f9409a2a9867cb5234651d869569f))) (k 6 12 0x62be495262398fed14349f21a5ca3a98aa6a4931c589f54e9e57aec5787c93968a1c572627f559275b12a54a92688a4aed3e4b6a73b)))))
(br 167
(br 83
(k 7 13 0x5155323cb91398ea5a182509731d4b67a4a4a2c752d8c91d4b662f9494455199da8a32443aec9caf73b5794a5c96727e462a5458ec34244ad98905529c24e4a9152c18eb449ea3a17d234daf609b98d8d564652548c8ab06a897331b585a54d4c67254abb1d12998a7b1515e5cc961717)
(br 59
(k 5 10 0x16b1ec8b2ac68c2c24ab9344b124ac57b9172ad7b4988aa470d2a445be5761769dbe68e9b)
(br 53
(k 6 9 0xb5c5c1be2f732d63788b25576a3d4c172f92548697d773f19f5fc3edf919494d1a9d6c54cab8b916670a53e6a628d5326d6b86856a6cb7435162dca32b47b22d8e8f)
(br 47 (k 6 11 0x5b18c6393e7b2ac63ccc56cb65590cf705a9f262a7c63adad655a4d0b27e254d1a98f9344364f807d0f3f59c8b45dee54cae88b4095b0d09f378c54596af95d92321a9f45d269b) (br 41 (k 5 7 0x2ce458cef70734f83b59cdebb51c4f9123de1a22d8e8f) (br 35 (br 77 (k 5 15 0x2b62f2ee18a1f9face2d8f6458e61d8ce47bdcb39254fa2e930a922d0e5790d4faed47) (k 4 8 0x1267b9135b2767b8ea498ec7b22d0b)) (br 29 (br 71 (k 6 15 0x31c2beb6c1886a3a668919f0ceb69990d3456727d273d9463995b10d8351d332d9164da744dbdc435a318c23ad86d204a927d3655a4d0b) (k 5 10 0x7312ca39eca3854ded17498b524dee1535b48d766f0fc2d4b14986f5da7c44962a39ee67)) (br 77 (k 6 14 0x2a4d798a2f51c37aec0fc8724a6f5d83716d269f0de4985dcce1bdcd6324c5b1cc7b1bdef170de2d8549bc3792c548fcaf27c494de735d81f2ac5b1ec737bcfc1bc7327d768b) (k 6 15 0x3e4d12787e344864f8a9b14c92dcc72e43158eaf2dd6c3e4a54e98a4493f3b0c7579264f9ec475a30b22c31c9f3d83d93c67559178b09f2249342cf65191773)))))))))
(br 173 (br 99 (k 0 0 0x0) (br 71 (k 5 12 0xaf3445783190654abcb927e763b10e4faad0b10e6b1f2409526888931481344a9a98f724d3e9b) (br 65 (k 5 10 0x27d1b42c6b2a68c8b12e4a7504a0a7b3f7c87d29d25869a22a467a4aaf2c53e9b) (br 53 (k 5 7 0xc5e3c5cd4c384b9a9a1c3861a979a2283314f462962d11595151d2fc367e9b) (k 8 15 0x44aed0e4c49f55be44763691c34d107f4349f55d8c318635d9a20a631a92a9aed3e85cecd7afe9e94e8c95d1237cd04b529c8ca56ce928a712f46d9a70a8b674ee1a6887c9bc81254a93443f24a6896ca0aba86a4a2ba4ca04952a4de688ec67a988159d293450d35eb39a253c6d531af0539755c8e53ced3e4941fc9faeb0eb58a927d3d5a9a3af236a291598a7a27d3d3464b670b11bda22ba68cc5537f9fa6c48ecea4895a9a7e4f93f2548da469f21b3d5a84fb2f0d9291b13d534ec630a55d8a64989355a760ed36f913b86a4a98a54a99c29da7d4e2ac3b42d3b18c539564ece15a99258a6da25f))))) (k 5 8 0x4bd053e4b1a36c5c3448e1a92ae4515f286ac68babc2a5158b9a24153d7ccc49295a6aa1ae1)))))))
(br 141
(br 133
(k 8 14 0x9d89198a7d5f2e409e8f1fc9f45d4a0ff35525179884f94e35c75824359e0ec6b43427c878ea1a99a0e7f3713e438fe434d1474b92ce87538b921d1e344a9bb95f5b0b52229296acd2e66a13b52ab698c9492b34e114a3ec15a24d45cc15195486896acd13f5299f3b15ab9a4a5aa7ab928292b861b1f0ad2244154e8a9155a95e66a7c772a66a29caf224974561a12754d825896a9f2ad8f2be2e47c23b056087b3056a4c5629f16a8f2ada2d7)
(br 124
(br 155 (k 5 9 0x4cd511456294566aaa969694b63b110c362a5b191723359f0d) (br 83 (k 6 13 0x5fd2f15733d7f8c92f4d8b3aaf19a9abc59d6d8ca5a59e1ac30eeb0ae468ac2aa89d8c8b586cec8ca777347531) (k 7 15 0x70d164b154446193f505774bd765899f0d25f194c44e8c523d5e86a5a16260a0aa296b2d22acb99f0d6190d2357212d516664c96b1545c5aa2e514c355d9f0d668255255156a5898660c5519435c21868bc54cf22f3327f298e82d68e51d6b49b2f1515eafa7e4fb148ab3c9aa5b51939174b6632b)))
(br 130
(br 107 (k 6 9 0x8e95f2b55549494274a75a95e58a7c448450e2c1538b54b562d1052c7d6a5693a5797229511205630d) (br 143 (k 7 15 0x589773f454548b533cc1314e22d4ad33cc109b28c8f5a95a6290660cecb64ea949a8b5868c1515a20e27729d5228ad12a50d4fc54916ee4d50db6860aa248cd460b450d4fe76c30c14a90213b455490d9dae4314ad2c4a52453e4d55230cb527e560ea9da5471495a327) (k 7 15 0xc32e468c74c9a4a16267ae447abe8a19e5894b3f55c92aaf59619154cc99a7a4d98a8a9414959f3f1a32f0eabed5e3a13f3d314a3986cf13261c564f2b057d14c395d9d3b13e525524ed1d6891d4ee1aa7)))
(br 138 (br 134 (br 107 (k 5 15 0x565353842bd022556270b24ca83e94e2c912b1584a95289daa2b5a46b1be8ea46a6a64ad4cd) (k 6 10 0x30d234bc1373b5a93b92945618b54959a70c7c708b566aee30cb54968b2b05a9773bb3871274c98f986a7)) (k 5 10 0x63da51c49d8faa49e8c34ce3f3f1865a86ba4eb54fcacb389f9594f17186c7)) (br 139 (k 5 11 0x12e91cb46b8ee1519fb5d2358ace499369593d4754f0d) (br 134 (br 103 (k 6 13 0xbba8a31d6f9ba3c126b9334c39b8cd30ebe479dc8ea7656cfa378a2aef2b4fd8692a6c136bba76cd569765893b1f4615c94a2e64a11f455a4a361c7c61a764749fada6ea7) (k 8 15 0x15a52b44b518305359ea235dbc9b9fa5628a6b94b514dd114beb659d3791ac45a9629301b56a2d4ad4fa949748e7aa72768e8ee05aa4b3f5dcbe5385f474a79796d5dd45b3d6d9762d734daec9c833539acb0cb9139aca92d7282e126a88a8230cf745ad854d4a88d643466aa0a23451a252b86d215361af25a539a09a254ebb59106baa93452829adb67e4f52b272b4a7a95a6e20e7f4128a9e94a344b59fd4eee5fd2509b3f8a64193e619773f13952dde771f)) (k 7 13 0x4cd5d4742a55162827e6f4130d3366a5a5acd48f8a998a6e6b8d79eaaa314b55553d4c66a35e3b3f066cb499c75525acac0a54ed14b56289d3165a47d292a4ab28ab6a6a96b1448d8a52a759a3153d8eb446293d8e96ac7)))))))
(br 138
(br 99
(br 101 (k 6 12 0x2fa7e97ad4b127c6a932509525bc750d1064c9264f89f5492f2a61a7ca222750d4bc95558869169d5b982e1) (br 173 (k 6 14 0x2bc87384c351d3b3dc5b48c5790e28e40d3d455dd314750521d2661cac3e505618a791ee10ad4790e55b0e567ba8e9f8c3979ac4395e4058683) (br 179 (k 5 10 0x12b4bc830af1ee45a3e569fa5e99b842b65697cc43791e77) (br 65 (k 6 9 0x15f4fe027b90f1d21a54a4a27ea392e668babc6a93b4bdee88a1ae121a42a22829114bca6c050d3255ac3) (br 59 (k 6 13 0x8b3847321cc31013dc54956871ce3a16247c151129e5091e67c052561843926b130cc12dca90fea7a848f70cac16254982e116f1d0b74aa0a54b0c22d86ad95dfc28ec33865773) (br 185 (k 3 5 0x55b845a95a6195e8f) (k 8 15 0x5b89756c742dcab4a9422028b2ad5ac30b12dcab2f8de3f9479fa5ee10f935a460ec998e66ba582656a54b84569324b94215a509ad6e1db0c8729693a6649d971fcb6af95870cac870cf1d8f697b0ef63848749caf30c3b9d824d5e708a7abcf7399872b1868b126bda8e9d9ee919ec4394698a3a569861874f999af168f296a3af6a9a76039ad4892a53b47b84116ad4792ec30c323cc5356b535a1c3f87e43986af0479f63a2dc5aa3dc24fd865797e577f)))))))
(br 134
(br 90 (br 97 (k 6 9 0xf92a44adf26132412d07324b74a86d0fe8fa2ca925536b11368f91e7c847a2cf952a84564b18fa2f01) (k 7 15 0xa732c8f1365493e71196479124f489538a11ee3f8af2b1929ac7d2323e4fe5e3f2b5373b14595a1629f2b45d3642d4e2c4955160eaf0895291a94826ca3ac9f48911a9527d3925e4faa56248c5f44565563592b335324c2246b11d57d0da2c93ea529aca8a9528a52284fa94a234d6445b2434ca4e248e02d71f26a8892b6a2b88d51a4755c4e213ed51164fa9542cd)) (br 162 (br 102 (k 4 8 0x408d6cf95b4f1f44d571409c2c31923e93b25) (k 7 15 0x1865390e6595657926e12ec7109294eb72bcbb70a9470a742a6ba1b6aa1487a254a932a32273191443d3e9075543d464654295d22ca8aaa45c953ab10955b8814bd2b6195e10e9d2bd622c4e152b245c50b6049d325021f4852756223ec32be02ad)) (br 81 (k 6 15 0x2569eaccd47f574649525b858e6aa6d6c2b4c92966a92a7b8b27f3b61861cec64cd5ae192c34959b1f1925887f2bd868fc5c53c2c274d52b48729592549c22b59a29d6f23) (br 180 (k 7 12 0x11742d2b12f56e3ea7a961571f8b9358395995b0c2bca5648c956b5c5855122e9e324cb8b9592c6b6cd4b8b24f9618a4aa2a53264acd22e8ca168f8aad3c61d353d9789590ac345e6a29c469ab3d4d65ae1) (br 63 (k 7 13 0x384af35c26e765796e5dc949d93ea715a7093d66c5cada969da7e8b9ae294af2ae56c3256b990e6584aadcc92ed1770858adcad32dae495176686499a70caca735d877b13b2ac92a2eaedee3e4bd96838acd7d3f2beb5cee57c323e48d1f4bd9a0c9accfcaddb5ae41d3f5545667e96d44a8cd48f8c39fa973d708576f71f23f2b42cf70539875952ef72f9dec46692b6193555466cf5c38d) (k 8 15 0xbe8eab1324e10aaabe91cf54b4d4a9aca92a50fa30cb1529aead0a970b5432335acb02aaa522869292b345b9962dcc92edc253d174959a2c4b72ee762ec41cbcf745d3b618bb29c65a6c29d62549928708b5b99247d76e116e6495ad70ad4588a308fa8ba4acd22ea5a762c453a84e10cd2b581acdc65e15acf10e56c3368cd1773b30c4d88a378c23ea4a2e32f4ed2b618b8a32b1545016b8b72edc22b5512a4611f4c345d25669b44a35d4f2b45b95acd1365dcec8ba76c3136438c92ddc2324ad6b94f45d256686bcbd4b45d3b4ad866d1b96b494d71925bb8415b593865e9d8cf95b0c61a2e92b346490156962308b12b5168ba4a1165dcbcf745d3b6196c937b))))))
(br 124
(br 149
(br 148 (k 5 10 0x14d3693ae10955aa2e2bc6d2d69ecd30c4e99ad719a4ed153b18a619825096f1d) (k 8 15 0xc39ef4f2bc7f32f5f0490ded2474e13f8a53856a4941be9e8b93292da45b992629b4929fc1328f4e4a126dc2b54edf48e88b2929ea64c345ed253caf10e8127e6795e6ba742bcc36288166a3e6622e61b84999868bd64276be8ba5f1d3f8a6a3c70a4e8d15b524954451e39996cd2b293a756b6110219a9d25e579ccab15e5589437b48a399f692d9271ad5b11e4dd1cf732d6a19b4f14f47abca693b2719657b86675319e2dcaf2c532404be9f58d1831d0af62d3453334629626693a9922e9e24eaf2934f33d3f998cf2b667d3ca4aff2729b476193d2744eb24a53864a2a2609974d0af4d8e147a7470a9265b356b45))
(br 101
(k 6 13 0x16a4a73e82d3d4715647dbc7f28a479563864a8ccbc4b666948e73f0e694cec92a32f713fa28ae94c8c55a5317)
(br 107
(k 6 14 0x266b12a52312a4cc774654f4e8e62768a94b0499abc495194f57d4e94a1629d2568ac913f99a2ec30a360a5f051562ae92cd)
(br 167 (br 83 (k 5 13 0x145474cdab65aabc1579f205c28e8bb2ad8657ccc8ebdd472d25aa5223d2999ced1713b408d723) (br 59 (k 4 8 0xab48d3b06f23c9f93a7e8ba769b) (br 53 (k 5 8 0xdf535ad3f48c24b27386a6adcbc37c5c4d95b99a9691a5e4cd568f) (br 47 (k 5 8 0x30c9dabcb72acb395327e4e9fa2e9d845a4abb2d6469b) (br 41 (k 5 11 0x1234ed2f2ad17066d9e667ba4693b464ecc64593e8f) (br 77 (k 5 15 0x15b03791633d1e438978ba9ac654cafb593f27125b5cfc94cec5d9925896aa3c8c499ef17) (k 5 9 0x18f59c9f5ec57986a993f3b13351cf74beb69d96c8b027b46a9d6c1d96a1fe2e66ab))))))) (k 5 11 0x12f48c2baaf294bb999ee91cec4665e8ba6cab09f4d870c965e0d655cf519526675b)))))
(br 139
(br 148 (k 5 10 0x16b2b32c4cdae959970b149495ae65a571114f54d3f859362bc7f55a564bd3f14f4f458ef07) (br 106 (k 5 8 0x1c2b5334c916acb24e8e9c257c0465c2c5595e4c533629626496b07) (br 85 (k 6 12 0x314cb334d730c3355a4f9015495e58895294b165da4535494f5538fa7e9795f3314e4a9524fad4334c33b8d64ad2f4d9335389b284ad2bccd4c44d9de0e7f23ea3) (br 78 (br 169 (k 4 9 0x29d2b28caf27d6ae126651b3527) (br 176 (k 5 10 0x11a5889532dc252a4ec12b4af07f4ce3a93b14384d7458c62c92ab5) (k 7 15 0x579fca35a44f92ab510648dab4bd634d907b586b496962549f65a176f12fb9a461374f41ed66593f85a5699f0cb9ace2cf334b51d8389fded3332e3e95a4bb52969ca7e99e9c2bcfe51ad25a8a72d69b20ccb2cea7a3e811966d27ca9b7e649687f2d4779ea678b))) (k 6 10 0x2c4af296c3334c12d2371965b5ec35986b510e95a960fa96a548d216ad6088f9fd8a314c118693ac46695ec915252b845ed8ac3c46a681)))))
(br 149
(br 79
(k 7 13 0x3690a548f212d144e9567f15351616498fe7b9274fc49a17450b6858945696e6d1567fae8cf2ba5b27e7b99e491fef28b28a5895626d5a5b8ad2dc7fbc95e990da22c99b491d2b4515a54d54c5793305a284795694dec45a93455a6174f09d589426695e5596e4bc947094a54d36828a5384cd8f95f414af2f8af5255f6b83fa6caf35d5ab5)
(br 84
(br 90 (k 5 6 0xa9a3c4391f4516e4389e35d1eab0872b59a529c2d5) (br 153 (k 6 11 0x80d3d1f19629e37b2d4985a0e80d843b90647997530af859491c307b491daaa968c8b14c60a2bce180d14d5) (k 7 15 0x2022286e29d3c4795e679514c4b13855d83a0282a648f99e85a2c80a0a67962c308f32d3242d1625586130cf315452b5163e88098a58d1586492762de9e398b719d1e22d566a905464628a74f20282a64679268ba286296e569625799e992164999e8bb496c6a8af4044da66a615a99a2880d14fa51487205866d)))
(br 64
(k 6 14 0x559865096e589828590e64d244d98683142589c46195a5596f0115e19e7090e6098a589844515e6f9984dabccf324c52b5324cd45124fa4ccc95e4871fd8695)
(br 59 (k 7 12 0x47c7f4d9c261ac44d982669ae61ab45895ab70d7a48c380a4aab0b1334ca6096e5086099266adc6b8fab1314ad4e91e0922d8fe8fac4e60cd2245fa7a3e47a7f3323e2f97d4167e47d148f8be4796d5695) (br 54 (k 7 12 0x35d1d294b73148f9ee8591f4652fb499e999334ed4c1c4cb24d6a6296e568ad315634516a5b95b2904db3ce1588de47835a6c935a95ad51263f99e1256225c9b18aa9abc3e932389c2a5284e62bcb5404a1202ad4786bac4691d4c929a1be8ae14753a3847bd4c574c34955e7ba5fab33e5295) (br 49 (k 6 9 0x13ab51324eadc619aead2c42d4b12bc73a28384a2b52b51e16c67a4a7f124b54e85796a8d6ac57b3e5295) (br 44 (k 6 11 0x4e94a49ad4c325cc113ab118aab2162693aad0af2c4ada28a52b51e1a4753251d4e88d54ccf9482516c492d480da4b49842d8925aa355695) (br 39 (k 7 12 0x11e62889808b52c59630cc14195b710ab2951e6b87d23d96569075d15a2951e559af4914a4992e55cd453caf938af678b5294294af93d151e15a4394a57a3ea654c8f2bce61126096c4915eb51fd3a15e8d15f5308357b3e524ccb50cf96b4f2bd5f859ee80da447abe9795e2fa3e65d4d5695) (br 34 (k 6 14 0xa4a0265aba82926b530c2949330d6aa130433a3e678feb114a589264eadc6285f479aeab0af2c68a2d545478b50fa66a3b7d1c260d153a2bc46ad6520b7690afa9a5333202b516252d155695) (br 74 (k 7 13 0x5b29a8e99a3c841a0e5d2b4cd608c12bcb1398c32dcb1494b51f4934515e529427098a2bea641d6a2d6fa1262698a3ac9c6295f5333e8a8f2661f68a1625ba2d251f49222d251c27d3f843b846910e24ac4c95aa7497a6642d5e1fd332d51a3dd7552d33a98af67ca424916618e130ccd5a88b494c315e991c266ad6d20b6248e12c5354156b6930845ccc4c9165b19a70ad51aab) (k 7 15 0x13a3e8d68298666ad4b72c4ad2ac26e02658b19288f54c4d95b010e69493a831825896ecb09b30c935a98a1cd625bc94620aab48dc5b9565b13a949567f1292acfe37ad4135d23a6695a15b793249d42ca2ac2949aa5582432d6a3868a99d4ebb852a615cb1a28e6314d75588f1bccf6a8cf949292acd504d2447832d4ac12dcada29aa948d74bd5735)))))))))))
(br 84
(br 159 (k 7 15 0x91c04f75ed3b19a618a29474f1562bad4c357536d18b54cca71f0889bc5725e3f5b1335ee3e830c3bd8a7c7d1d4c52fa288d54c7730c83998ab5186f2dd6b0728a406665ab2c4cd2f55858c1d314068a4cd3ad7) (br 169 (br 154 (k 6 15 0x14f5658670a6266c7d4752d3b3dc82cbc5d8c18f9972714e66c2c5594f62d7b8fa66a393185a9707) (k 4 7 0x14e65ccd0b2671f49d2d)) (br 78 (k 0 0 0x0) (br 174 (k 6 12 0x23e8c8a3b08b52befa8f10b4bece8f8e12047d474ad458a55ba774523e6b93665aac5a90665a3ed5161284d599a3e8ea762c5613555196a6349) (br 179 (k 6 10 0x35d5a66ccd3928b3148c4051138498d857d4793b29f1f19a708cb334be8a4bd4b42d6b4cd561070742dab35) (k 8 14 0x23cab3544cc812ae3e97899a3cd5266b9a9697aaf6e8b0b1c7d0b4cd566a84da3c7335497aad1623ca32d473354c7a326a93ad6a7a9629f1f9d8d5516464ed27466169f26662c61d6d6348d338f899c1e9e1c34520499aae028c8adc7ca2c8d0b41ca29566acce938f051cd4a4cccb51cec263c8b146776a88fa66775592f0adac7358f91f32d1d53e669ca4697e3e8a53d6b52d3b48d0b4fe14a3a96444a72729dcce3e1ae4dd6ca72c29532e9e47d4b11f334ed23808c34eca18c86ba8ea2a731f52c6b987334ec8ec2ca3c8e937b2729da6212a82c7482ab4cda291f41daa4cd564cca7a3e8c9332d4a3b0a3c30d338f8cd41551294e1a7a6242d234fd141f63e8595e4fa5eab0b5838af334cb85b566b71))))))
(br 79 (k 7 13 0x26cd732c5a8e11cd2735e024c4d782c7d4b080d3d36a5906223456594d54cc3c44a7abb058fcfc41453603355263f3b04da9c56ad4ae96a92cfe3ef71ae65ade7ba4e9fc2cada028888f515294469323) (br 148 (k 5 12 0x1493845b67ea4b16a295b5ee9eb9882ccea685945a3c1d31) (k 8 15 0x1c26d16c70ad40a51d4d75699582648d215a5ab051d1a4a23045d1a501414659886570d14999694ccb68590e18229986ad0f232ad31d26661b347da294f20345be94714ebd8fb4507da2d9c41ec280cfede0d685a970720c9d8b65dc7c809c29ba9a04508c2709072b602061368b651cc4b538470c06a6334a5284e1314b5b0866cc45698a5ac045ab868a8f1336695a5a4c219b45988a2b160270942518613856aab)))))))))
(br 123
(br 134
(br 142 (k 7 13 0x5088230a8288ae4a5101445419f941405115d4da23d8e518a533eaea914f9faae9112f129a093d889b47f24a61a2ea7a467e22d4145eaecd1865b8a35498e31daa25ccf295733907d29cf94e8b72e4c36681cc94c32e54a445012455b45) (br 97 (k 7 13 0x67cb5294644ee6e8314597a76a70cf96a7e45a6cb1a9ea19354954950d41ad8779d841abea52ee975368a2aca2a4aa4945a0d6c5aa8aa0cee7e2948d9c831aa75b14154d59adcfd4396c7c5598b59d3666d8b8f90717) (br 102 (k 7 13 0x14f1fccf1162b4a92e4ab8b8ad2e6569b1725495664976770a92e4ab3e4ef3709717cb79f86d29497978a9294b7378b73fb2cad92d495299ba765d49d9515068a6d15e568f1925b8a0d14911fd2e08b4ad3b4f96e64cfd4536836cfd6958d514e51228a9cd7c24b5fa2e2c4d4d5a89b54b1f15a549722de822772b4a488a52ad2a5a22de4a83) (br 92 (k 7 14 0x13f2942eaa4d3e7ea5d748faa47c8c75a93754d4452ce42d65653a228ba3f770ee57d755252947e9f6d0b58f91f8bd8c52eba54929a8a733b153a7a822956a53d412d63e4ad49978b12964a0ef1f42e2345) (k 6 15 0x4fc2a4915893f5acac448f71f1579c8a94e6a210b1f4650b4ac27b5954e3e9da6a859358c95d52e562c65e6d0d1494a7245625ba0ca79392163e9fa1697d7e8aa5)))))
(br 133
(br 140 (k 4 5 0x18b4526e959338bc74e1) (k 7 15 0x13f33c9f9584bab4b72e50665b349594e8bb5414f6092e67cac95cc42dcab95cfd494a837b2c83133576568f29d520fa2dd164ca0c8f29d3e14f4f0fe99cae2f1d17f25ccf9594e4ad4929d3e2d4cd275296894b8bc944d53f19ad19b99711))
(br 140
(k 6 13 0x4accb60855b04c331e2e70a231d4b45152d6898ea8860aad53274c78b95d2225d96f574bb52d149b54454c9d3130df2c518e4b62ead)
(br 136 (br 143 (k 6 10 0x24aa0cfcb55755316b491273156a62d7b0d64dd6c5ab2d9ad113366a6a92c5c2ad5b24f355759a62a3aa9) (br 139 (k 4 5 0x1729b29d2d09e4c4beb78decb) (br 147 (k 5 12 0x17354d1e35906d58f612667a3e965dcdc4f9a2548ee9b152cb) (br 145 (k 5 8 0x1f268952346b6b3a6c62d16ad977370a94b4b57c9a2a7) (br 77 (k 0 0 0x0) (br 159 (k 4 6 0x8eac76b52c4deb645a0cada3a1a28758e6ecb) (k 6 15 0xbeb1d7ccf1f2529a23464a1865cbe52518665942d16693a4cd523e5355aaa29493554e5b3726f47186b1a6743))))))) (k 8 15 0xc114e55628db695d431c99b15535d14e67891569c25c9834509f569c2314ab54cb4314c19595223c60cad23638a79767720c8f29c539565da6df29d13ad5052d2d3122cab17b1729c8e76b2f96f5ec98e2c5a9736b37a6e9e04aae64a2e5617c93f49d514e5ab62e529ba18bd8d74322d0619b575454307731d26558b5172969a2589295a97d374f23b2f0ee4da7e5625cc72e62948b16cb51b4a731e9e4f316a18b1294c129d31a79314b533cf91d4b6fe26c52a2c979f97c989aa92a6a969338e92e5398f2f2725498247525528d54a54e5a852ae4c7304a92d67e25292b36de6f65c5c6693a9e9aa9ca5a29b9b5ed8b32d2d4cd2b8e9514e5234b64a3148e96a629aa574c124f2d9aa549a9aa810bb2aca12c4ad4d9c25aa7c92a3b1729a9a91d4e91d4d58a5aaa6031f)))))
(br 147
(br 130
(br 99 (k 5 12 0x5ad1932e1825aa735f2bf4f998cf306f22be8e9ecad3b17260a3acb) (br 124 (k 5 9 0x23292aa69b11d4ddad4b068963452d5374313333e8a96a7a2e64a4ce332b182529a28ca4ad7) (br 104 (k 5 10 0x8b27c2c63ea3a1642d1f5311f5a962859836115360a0460a7e98ca4214a92d56345) (br 154 (k 6 10 0x5c96a8f1dc45a0cd732c304c52d45a98b2d4a84999f4515a3e91ab95487d50447a52b54fc7c95c444a97325) (br 151 (k 0 0 0x0) (k 8 15 0xa52b4505255da769b20cd70b5306ba575335149e574c619e9d23cd55148a274b516b4523cd52b4b213d4fa745725a6523c80996bfd14d5368b73b87d1bc9916e56a2d025ccac2963e4d9ae33c970b11d522354b11148b4ed1424516a0986274b999b04514b960a7e44a4ab50b72d63ea3a4b2d95a542ed3b42e3ea191f4187d2642748f4aa022955765d4c4e89b32d623060267d141f69ea0a666196ab926665b5656a9))))))
(br 124 (k 6 13 0xa2ae4c729e95b04bb15e5d84ae8aabdf56954982c50a8d1536a586299e4eb35254752d959014cd519b9af1109ea525852949d3d364f533959af1719e5d9454dd8a51d6d528c59e8c592a5b19) (br 151 (k 0 0 0x0) (br 128 (k 7 15 0x136a931c25d5260cac60c5c548549825c95f3f8ea4a196a925a5499e919829f2be6a08f5497257b3c9a91a96a2331306564b49d47523639258bb144acc127ea9256c728a60d25178e88ed15513066a9e93726d434ac516565dc7d1148e5aad054a7665a571f45d0b9f89f31d1760a46b50cb4ae2e25665cfccf48e3a2d44ea563ed5) (br 140 (k 3 5 0x8bcb4a54951d) (br 139 (k 5 8 0x256c54a53309f4fd964ad254185cc95ae98a530b) (k 8 15 0x53d411812854a4b99e28b4f5053360cac2949733c62b06575d091528a96784fb153d60cd413e51e8cee35906122b7314cf28a9f2be561f49965cfc2754a2746d4cca3609379fb442948b22457a5ccf958ee2dcb54d5494f82754b6916a6693a629634d68c942c5a3311969b96a354b54ce6a26aaa96acd3151d68ca48ea5a9291f4952d9a9355a9252d6e24a535ae92d24a5acd6a6334b5a4866a5b5324a8ea5a9d27e67a67371dcb919aaaa5a819594954c99951514892953f5acd55d26233d4ba4aa695adaae93342c9bb3e6acd15d85a671d4b5522d462d155d25247d2b62a164eb345155d5a99a2c53b2513a6198b1d4b5a21525c95ec524a9d286ad4758f11)))))))
(br 156
(k 7 14 0xd54a523494495192631d68a929a91d54a2f0b1378e96a80be4a68fa4693a52a329e9294c51f66c1c31c8b4ed31928c35665283845cae16286f98ec148b8d14d549297178e9358ca565a88f93a9e9075d99ecd0a96688f5ab0c2363e9ea52d72573b86835e5ea1a6e9da570d4945ac5d1d7c90d8091d4ec6bcad314960b2d)
(br 159
(br 150
(br 139
(k 5 8 0x5bc571566b2de2b8d735ac49b9fcc51973317b869971f)
(br 131 (k 7 12 0x133a29564ea6ea918ad13e4156d12a58a306031d11d68a6b29141326b6bda665ecbb549161296ba3a66d6c8b19b7b688b09ab7f5ee571f28aa784396e4bb0ccd4f5764d5418f868b34bd976c3159adb5e530d) (br 136 (k 5 9 0x2d73756c4953a6296acb19ad718a58a0230d6135c709af379993167a8f2b1af23) (br 130 (k 6 11 0xcf2c5014f52551c95ac63463a0dab5344b1256c16b9352dc54d6cbb4ad871f4ecada9e948c38fccc929af2f) (br 124 (k 3 5 0x948d7918cf95a6f0d) (br 142 (k 4 7 0x15e4dab4e1304c7ad69ab1523) (br 134 (br 151 (k 4 9 0x2eeb69ea6c4733d7f32cd7) (k 6 15 0x32cd7161b6ac63455dac8cda7a8a2934f29341495c21364187620cd75b2b6a19ec8b2acbb61c7d3b4dcaf0bdab6a7d063e9ea022b680b3e772b)) (k 3 5 0x4fb8531494c5))))))))
(k 7 15 0x1293e5232528b94a859f251623354f49aabaa0a8a9195935d632573d4c43166213a62c7da291a53454d6224452945df2cd2562a4c5689456392b256a915260ab456a5657b1602405f28b9291773bcdc9bb2c307373b9974f85c744a61691a2e8f92b47ca983b54a2a3e16a4eb453531e227cc9428a1deba1dd531d44525958774969e2ba35656950b954ceea92a6d18f868c7cf94ad2f4a495c2e0f05))
(br 162
(br 153 (br 133 (k 5 8 0x82c1d494651d0cda78fe12a47a5d9e57cac579358ca0253d6f8ea22a4aa55f) (k 8 15 0x18a9d2552d0b7b04e13469f1d0ad6296a35d3726f5f50c59c9d668cd62a3b1f13756f1ebda927f6885695b32da31f465499a89d4d52d246cd26f1d2d5f22933732d8f1128654d35a7a8e0852a54a48b445894b2b4c495a7ab98fa52232f931cad8d4af371644d1a7cae3a464d131e230506ac652323282a566a2334f12e5f19a98a5a82c7c466de7f4bda24b52959d534146292a9ba5b197c8a930e570714f29e82be53529e4bcae3a83895c764a0a9384d783b0a60a9b3508bae89754cae3f01)) (br 136 (k 4 9 0xf9504d14354b22d234dd53) (br 130 (k 5 10 0x4acd74ed2f0f64b935608ada878f1a3534ad86526631f4a47c9a2638ab9830147e571d) (br 128 (k 5 8 0x8ed3d37495470c3504b59a8b5958cf86c7c476565aa52474b52c529a49f307) (k 6 15 0x25e9b93d53e562f29285fea64fd6d2f4ae82257415e6ee9719a5052570c8e3e30ccd2bd9f0d474152a0c766a9488ecd5a22d5f24d5418691d47e5707)))))
(br 165 (br 150 (k 7 13 0x13a57cad3b2df232029e8d791a769b8659af5b48e5f0d070a635f55e566594e19f2b4c66e91c445be4635d2b32df288c5c202356672b29e3a6ba7697a5286a23050b6ac711525174359a256b151d33405ae34480cad178ea6307) (k 6 15 0x9bc743e462aa53529eb7a6ac18ea4701257250a76797729d5b2564b50ebeb78a757c441f2b52c4a5a79869d9a2a8a6250ca714f33d832b3463a88c1453d2b80a624d62282c1c689528b94f4dcd70b)) (br 168 (k 7 15 0x8594a2a4c7889f335222989177cb34d51a291a328fa0263c9454d254a5a27c8cb63c148b8b5c5ca935632958b6d05351629ad64d52bc1a65233ca96ab34355258fa868ba6e95b8491cee1a20e65a6f1731c669ae70cad358889da632b4d4c715a4e96b0d8093518670ad45aa75310a98693588a2ecd7c85656d53e3e97b0c153aca9f358fa86979f2d70d18fa867ca0f314ee0b2d) (br 150 (br 134 (k 8 15 0x14f2929eaa6a1833b3cc7a7cbc83cdc5a50733d5bb1b265be9f1f336bda7b174ac4dd174be521972f4dd7658ca1a9323091585936912251a5c6aa6ac89a3078f8a0a22ad18688aa44d93e3faaebb67b3453ef650c3d95633cbb0ed3629d1f4f17ba0b365e1654dd3e568babc648b796f8156562669414dd3d27a971ec95c1d238f897a6eaba0f5b48e5225d234de02d70cd496b61223f935b4a263e47e6e55d3d95a2e2b6bbac71f25e63d0d5745d2e29ea4a871f4a5012ea6acf646335f2e1066d5d9e56c63b3e5e12b4d99a6bd5e473b) (k 8 15 0x4e9aa55a571f2f6a4a575b26a95b3c584c15066abb19a56d33ae9239a8bdd8d238bca48ea626b9375ad338b860ac2c35b4346b667a3f1d35e6a6ac6465a869a91663831ebf3333c6399f4795867cad359b83159a989ae8ecad3583a464f4b78de57ccd298bc453b1236296a3848e96a92a3e99aac305755963a9d9c36123a7096a92cde561c2aba772b496a647caf0a95b63e7095ead4ecb0a6e559831d23e88ad66a12b4dd5a4ace1479971d15ec5494b514f8ec8d8f01080a2e9521582709a24ed6a177114a51d0cb94c5d9af90c63b855b451654a561a3292ac9d3272b6b86ad25331aa99cae6250cbe8ad346c26acac53d5795a7697b1ca1aae6391f95a5f492869da5ea4a5668be63a25e9598ec32bcd74c64a18f3135e2305)) (br 102 (k 7 14 0xef4f1fccf2be3a33e4b2b137a7953928feb7a52d119e26ea9d7c47dbcb0a6ea993b1f689022da8eb44cf9ac446784eae29badea99a34d16b5d2573588aa4af996b7832e6f1f5bcaf4d623171312b33d576229496f4dc9bc5d4f8ea6af91534dd8148d694f55d4d62245c81344f92daaecd65307) (br 96 (k 6 12 0x9b8b99595d2ee9eb799f1d4a445c62cad358ea7b010bac645597654972c52963a2df1d8bbe5071f2b50a5276322df4f50cc729f2b8e85caa72b3463f05) (k 7 15 0x11945df267a1688c7480a3e85a232522e83b545ca7632d8f050c5294aec45172aa9a8add55411f36948d8b010abe2d3733e568b9a30b8e8b4a831f4c51126261c644053150572b79a31d08f95996c78289ac75056aaa44a8d1414f931ede2572547d2341d0145cf9446d224b6d1f4ad4f50a5d8e1444f923e88c14d554885a2f4d20b0722254a2ea50d14464a8bbe6bab5)))))))))))))))
  · exact (br 131
(br 104
(k 6 15 0x384a928611a70c752154d1171a8e1c6bd2b53a998c19489cc755351d292531125297acaa3a232d62aad3b23e2d956a598ab7)
(br 153
(k 5 11 0x55c553b22b494c5394b55d2929cd4c9ca469eaaaa2a5e516629494396be4bd)
(br 90
(k 6 10 0x4a5114b42adc64497721252348ea4f94a6ac34485764458af90c55596ea90ab90a2691a3e969125d9f2bd)
(br 76
(br 181 (k 5 11 0xf9c0ab2b08f9576232d4845497aaca227ccc4525214faf6b3c8c86ced53) (br 167 (k 5 11 0x5bca5114742acb7b0ae270c345dd249fa775318aa90c55584fcb49d5d95ef913abd) (br 195 (k 5 12 0xc91218a8bb1d6aa429aa62a049de7d731f2ad21a909ac26d9e71a525b94326cb75d9294b58b5d) (br 202 (k 5 11 0x484bd27a7ca2688a2a8ea7694abc38d5e5196ed1d8c90a232d) (br 209 (k 4 7 0x9095315214d5152c50bbb29296a98b5d) (br 216 (k 5 11 0x4357159c86d4d4927cbd2a4f93149ea5298a424c529578c5968a32dec75d) (br 223 (k 5 7 0x56c5e89d18b2daedec94a7691a7c4ea5a7715ed990e5ed362ee773f) (k 6 15 0xf948450c34bd27c2cea9abdab6652d2433f408ee2ecaf7c8b7548bb5e8dc4ec879f8b796ac6578c5ab6cf2dc4d96e5caecc5ae94c1cc9b5b89d38d5e28d9e6f))))))))
(br 62 (br 181 (k 3 5 0x1154ed3148d21) (br 188 (k 4 8 0x44440a1aa49f3290bd386cabaa8a6a98b5d) (br 195 (k 5 10 0x13b294452d4c4525c26ac34a9098b16baf92f521) (br 202 (k 4 6 0x6a9c30d3e4bd2c64a55eba9119698b5d) (k 7 15 0x17a70d95752cac2a5494d14d52624a95296b1494a768891196a624a4d53861a28b0d44539a9a92548ab224af7c97b4f08896e64ca54d4ee7e24270d948697b751c28513b9fd14d515296b16bbbf292a985ed94955d488a5345354c5aeec43861a5497a7c85e9c365222949c2855d4d5316bba3))))) (k 4 7 0xe63588627946b718a17a9b52dc6af))))))
(br 161
(br 146
(br 87 (k 6 12 0x56d8b5cd6b2ad0b1766798a314935c8954853a55a8a1775b51cf786a6c1c33f1b531294a9a257a13f4d33ca6a8b3f4c6422ec9316c7d2ac9fa6e1a63b8c31dee6295713) (k 8 15 0x9b27c24d0d7ba16b929486ad4c509d5ea42688893de1ab712e4fa4268a1a5a83f93a9b5eb8c4f89d4b89727c875a9425e9135bb1c2f29e93ab928536498859cd4b4f98e5298acf0b93550e4e8a12b2719375359c98cfca289ab2d257a1ee9faca4753a9b13f4d94c4da9e9f9ac8fb067ba8e772d291a7ee332e1a2be4ca75312633f9092753c4e96a4f92ee31dd8ebb18a34491445214e8832949bada9a26c5d9c69cd3e7e136c517a4fb8c3162e5ea430b2ee622e44b1cd3121c1f53a9b4ba26ab))
(br 134
(br 139 (k 3 4 0x13d4e52315ef7) (br 103 (k 5 9 0x1524b6d6991c6c59556149ea468fd95361ee9b2bcc79d8d625a7ba6d7741) (br 123 (k 5 9 0xa7d05535145aa8268cbd3b4e51310650576719971f) (k 7 15 0xaad0463b454f2762d4936595b4fca524d571f38ea792d4fd3b4e52f475211232953fc6912b293b1f29f3d4d8a0a9f1f4fca7c8ca0c75213587d3b9412d596bb242979494e51d5295353e7e2832f4e4346da526c6a2cb6b62d6e3a9ebb32e46e3))))
(br 124 (k 7 14 0x5ad5b4ecb70e662d2f62926ab0736289f7b84cd14515534ca82811eeb9275762a65ca647d6789ca5ec555a6c132bb26c834eade2ec9720c9ba997248539126a6a9eb1cb46893d4cc75562e5534cd9f1f19e639571318a7b85b9833d14a54d1502314b52f4bb25c5da7d8e3151f2ecf75c82d4ff1f23a9cb1556cb) (br 136 (br 139 (k 4 7 0x4cc4f5694855663b8cdd) (k 7 15 0x28b3149d23474968aea7da34cb0ebc85ca7e9e9988fa5a9f5a94f264b54cd2b3f0a2c7e7f53095a096b210975d8d63d898a469fa646f2d59618a49aad06c712127aa2cc52d2d499a3e96b1556314a2aa6f742d6e3dcc538d8ed1)) (br 150 (k 5 7 0xc7344b2a733f13268d242d4d1719413567a254b5355458f844a659f21) (k 8 15 0x5491fa7a673f133aea9ec70c77193f8fa16d105cccc9f31d2771a17170ddbcaba31cc568a2f4915d68a9361067c75495b447e7e91d155d4c93f374755e4895a90b8b8e347d4768c8438d1f42e9a3454945c555c6bca17218eacb4114568860a9b17a0ac25a458eaa33d236ad046eaf29fad46ed7432d3a63a4e6095f17282d190cf468a8231c5298231e7ead942d1504dd1a26eccc9f9826ec5e3b391a21070b18adad6ca7a833d24d332ec4f58a99aeab92165c97667e6490d8432d8a6797689b1c27ab297a4faacc78b965a78c72f66668868b1682e3266a0b563b31))))))
(br 137
(br 104
(k 6 10 0x92adcc11472259626d4655c7c9d0a35e952569821ec97304a55598ee317b54d6e4f98ef7252a99254b51d27d675587caad8ec5)
(br 146
(k 6 11 0x595534c45e5c67b99f492a62d4ab708b5274892bcab6289718b4954d6e93b1c6494a5e96abd867a8f41af894dc5810da91a53415b8bd70c34a6a4ea99477189b49cc72e59e5362b21)
(br 90 (k 6 13 0x2ae9aa2a2a96b1c94a4e978534c2aaca6925355d37522a28e1325619c8a6ca682f92f471a2a7b8a194c344da3e4a512a3857d35237189dabca2d8e2b21) (br 76 (k 7 11 0x48d31062aa63b4914963cb463c5446d8f530a0a9f29a29312772f8e93b4a52f8abe448d1f4567624667d04e196867aa454d1ce14565e2bccb2dd6d94c345065a98af49da4e51527bca5a4ed314b6ba22491b8e8321) (br 62 (k 6 11 0xa2ca4d51ab214b4c0a4242877152e35852a2a4b7a29ab0d28a968d586952514b995ac57c97a274e390d744e52d48e1a3554590a2b6b246a0939869155765a48c2ae2ab2aba6ea8af92469f436534f) (br 160 (br 41 (k 5 12 0x498ba40a46a92a69b4a4e12a690add2731447d5270a4e5b8c73e58a6f) (br 34 (k 5 7 0xf91c25ba7486a8aba9847cd94baa4eb69c3291f2c5) (br 27 (k 5 14 0xa2a6c9f32caf2dc4b54d4c52155565515522bc9f2aebe70a4e5b984515f2c5) (k 7 15 0x48d2f49c33c8948ce186a932d4c486ca486aea98a8af923e7191321314579424f9965197256857bdccf54a4e32d1f4a4ad70833a5b295b894b1ca2be58a6f0f733d52939c25b9551d4854b5752cf450e18698e94a4e90b54c23e58a1b29296aa6515f238e422a4e18687b99ea93852713ab7314de29)))) (k 4 7 0x96a4e91b1c49d6e57be47087ba6c6b5bc34bd)))))))
(br 113
(br 134
(br 112 (k 6 12 0x9b27ca30bd2649d4d89f65942bb13f4bd8e51aa445d1b47546ad0fe5d9252ed2e2052f3da2aab125448da4ba2aaf24aa5) (k 7 15 0x8fd8d772bc4fc775593e16d96678992f51d5785e94aab33caf0a5558995d99e4a52557d648ba3691c741b4955d86d57d3ef653d614f51f4b45063a282bb2be9f7bd2847ef75953d171dc9fcb92f4f51f4b45291d4a523ad92345cff7bc4a6c8f85d94650af5290995d94650b24a513e65ad44094a5eaac4c8814857aaf4ddb4a092ab28eaa296a8a8a0d55022bdaa2467b2244cb3d7a3454aa9))
(br 146 (k 8 15 0x2a78f50523294a0d3440de49d26293ad257e7ab2af21029b4c4bc912e12b6b9d7e7e5c4ac8da52b8531ae9275b50b3849f9c2a6d06a6bd0409935346ca9cbd4b446da27e4fabcc92ec5152ab50da448f698af5c251cbfd2e162ecb52a6af93c84afa169396a5194a0f652a62a327d7a2d58a13685d3ca7cfd2f55c5c4a5724e94646d5e4a56a0b68dabc972ec4b9764f95eb57089f2748dabcbb13eb56285da74bd28cb54b4af93b1c2949f5e899244446b6a3a5e999eca7cfca51c24d90e97558a52625293abd2ac875198ed1) (br 143 (k 6 13 0xd54f4629c31d4c48e96b2d16b1514d445538aaa451527a09152a5322a4894549f5ac8423aa2a5a90cfd693053113f8ea955651b44a0abaa68bba9a4e5055d57c55b852742e3abd) (br 158 (k 7 13 0x96a634f2d55d0814ca825ac8427d726086aae4ad27d465a853eb697b168154cafccc70ca340a229f55c5c3155652a4225d2d485824a5232956a2ac60a94b565b445a8b54b4af938ad2bcb52ed8ac724693941afa165b51d5150b183279092198a5abd) (br 167 (k 6 11 0x57b1c8ba7ca913e639533f2f4d127e8b98ab2a8a595295153949d238e89f92660a46c55152996898a4e94d151d888c72a62b49) (br 170 (k 6 10 0x2bac745c5198e65b4468c8468ca51516b45e42a2a721a32996abe24296b4452d756b24f175063a19639c5d6b29b332d62b49) (br 173 (k 6 13 0x3567e9ca9a22ec52f4d1a0c754527f2d4451512f4fd234a5418ea8a9c8e13155f96952476224fc94a9a8e9325ab157b57e2b49) (k 8 15 0x4a51d45490a2f8b17397153596522be225ad318a93f46d234be3a4856f4a51d4b48bc57164b5394856525f1d26648d5f8bc572f4913f49d298e96fa28a9ca65a8adfc4462ab2abaa693f46d2f8e9154768b7922e688519968dc5c4a68a9c94a8aad4d1a4dcc949494fd2198833e53494465a25298a72505655be4349a69aa45c32e2e484a15a8a94fd1799d262b6d28a99a7248662099abaa0b1cd198a5290d1622504999a34b534a0a2f498e831667498ad9c59d5d63952909a24856b504a94b511515391a2a0c742956a99c569361))))))))
(br 143
(br 103
(br 153 (k 0 0 0x0) (k 7 15 0x8eded2742c4daa4c51f25497a8a85e95256a6e1a7d051495b6af69b49d0b316826f08da7ebb294b92f427d76529727328d368591a24c952958a26c972f4a354a641733f27d3627e9b5e95356e169398b25))
(br 101
(br 79 (k 6 11 0x1614f49b13d9d8be4b53693d045bd3f5ad7b9d9bc1763b69cab9f94d1f5637c97b4f13b49d97208f916e9e53ca63147f4d9129927e90a1b25112859425293a5498226d56d1) (br 179 (k 5 9 0x2ec739fa6c90a4c39844aa49e2d98a8f0d170adaafa16469361ccbb2ae7e97) (k 7 15 0x13d224d113b7ca2a435ba608a0d6d6b58d332c268d253d53d3b279112829dd85971f286cf54f2244f7b1524e9420f9bda3d0b39906485265d95b0f536db9213471e631324a93a4a49db18731455ece66f0ac5f2c6bd9eead99c7f4d83fa6d06609631367f0fe4f1368598a5f1360f8feb7558ad9bc5f1fd761fc6b1335ba164a94a509525a972730994ea167b8a626cfe35aad2f3f)))
(br 93
(br 134 (br 112 (k 5 11 0xef4f51d3b292264a50f8628d8f24ea6ca0a84dd0bead) (k 7 15 0xee2f92e9561c2e51d3788e2f92f5b2763b9fc1f5599fa5a5e6364a5ee4edb428d952e57b1de821dd424893e90eccb6a76a2a3ba513f972b63f921504b9b6e245ed8f54c9f28240a423b4d9975ed2a6e95a1bceeb7)) (k 7 14 0x89292b69722e6f69b1fc26c773050ec7a9a4eb14b723b0b112509724b49d4d91b304da13b25574ef210a56287f5cc97bd89d5b94d4761642c2968a989ba96c6d27274c190a54475c29396e449ba389272dd2a1458524d8a5c896a3a8ad6c31a7e4f8a7871152dd32951fd362e49b2369da7b411728dccceef90953b8fa46c37a753647542bd))
(br 81 (br 91 (k 6 15 0x2a69f8b9346761a33bd589f18f166b16c35b170b56cab2a6b9ab6318bc264b534676c5ab65588acee4e3b0e6d5a762d95b8591c85912832169693a18d129b) (k 2 2 0x2a50b)) (br 79 (k 6 11 0x13b07f358b6bd8d1859cc930a62d8449ef294950d2e43b3383694b4514ce69b0fe62a16136419feb24fd2113f6297c62be51525c68b05024fc4ea9a9097c9fa431527af925e22ab) (br 77 (k 7 15 0x58ca285b25ca616c2b25d2aadd4c1584e97267b199d2174539cfc54c7b92f3fad8224de1fe7c333dc2b13a17a5d2b7b09d4a86b3385ba28e67714f0fe7b92f6b6ad0b14f1fec75b46e7edb84e8fe7b92f3fbd82e4e67725ece216770a9628d68593a6718a2b0ee5b25ea63e45f2f67f16c76ab) (br 85 (k 7 15 0xe67b85f2d9dc971fc18a77399ee5b92e54cce1dcad3fe2c42c7f25da24aa1a5ed6c5a8fe498d1264999fc2f99ca790e5b3b8ec21c528677c982429dc4aaa58a314bd305ee4b8774994c12c9e5284e2d8c5218be4b9634f43b1dcfe8f070cfc773fb2e0ce68d3c735b94f63d8bafa166b0f94850d4f5973093d3ea4a4c95a83) (k 5 10 0x22b531dc8304ec84d1399ac4ed06c78c65b1077b0b75b1a235c2c93))))))))
(br 101
(br 134
(k 7 11 0x13f27f1d5dd6b1ee49a2b6314b3b11e3bafe48f165ef4a4ed234772eb70ee6887b9d565274275723bca450c55376d099495295d9794bd2545e2ae122e9c93b968b545e2aa914a639725b94b4ecb77b9263de8f5f)
(br 146
(k 7 13 0x25cbb56c9b1fcb696a4488aaacb5628c612f494fd6e1129f284ab70a4ec709d184e14c6ba9f8f7a4af426dee94a4e8595f42d5648c8aaad8a316ab3554a42d6a13a44a6d2742d313857b171ee4a4f78588d49d0b2164baaca531d3ad11454e9739fa5b21)
(br 152
(br 144 (k 1 1 0xd1) (br 138 (k 4 6 0xa7a673f0e149e9e99b1c4f5565298317) (k 7 15 0x27ea931d3d152d145d4d37427ec52245bbdcbb4f58e3dd3d1ab0b4ce2e5e95b2ee920feab68c749f93e5e9a2156c53dcd58ba932d0398fe21cfc5519c5296e79628ab31c55b144a98aa925ab7295ee5154d31cb95dbe49f8c7aea925b4e15054f7c8ab998ab8b9a329)))
(br 167 (k 7 13 0x3de9a62acb295042dce194abe93d14516532d4e4c5a8a4d9eeb2a5214a6f265771d127b9896b1e8f150ab2e4d58b8a1639a20ab285825ac5cc7346523065a29ac73451788911504d112652b043463a88a5a7125363535f231c60be62b3d) (br 170 (k 6 13 0x183693e62ea09a31d574689f3294b44c9a260a7ec0a5a48ec6a2c845ac544c9174d915c2917b99a349) (br 173 (k 6 9 0x11723a8ae144b533b1aee9dd842d6529ca5e8ea2f733443195d2858e9f95d4f8f742da25e96d57d0b5645ed2e2da6e2f3d) (br 176 (k 5 9 0x14d595454e51d4b52116a99c543e55d4c8a15a8f9a0a662d5a33d) (br 179 (k 5 7 0x4cd2f26d733444cedaaf95d31c9f45d8a4fd474ce173d) (k 8 15 0x454dd22b852537f176bf917cba6cd12965767699ac688a5e49d4752d634bd234ccbe2dc8bb152757d1e5745a9a37b25e9d9dc1be9697a76c74fd17bf95f51d5d17d572c6abb069da477fd18f93449d897284abc5b1c9f29717cbcf48aacaae9426ea8abf915c29a248515312baa5e7714bbdb1e63a7e8bdfcb1a7ec197f9da2e91a67a3242ae9a25aa6662d2f8be5e7b6d2bab59295a92726e2e688aea649498ed118e5ead452e4e4dc5e7b73)))))))))
(br 167 (br 59 (k 6 12 0x549ec9327ca30f6ab1eea3926b5aa658c5b8589d42c935b82dc2c934f946494b90115162a52c3486a54bd0def95da6cc1) (br 53 (k 6 14 0x46b71cca313e70aa65b90eab08196b3216d5d8ce39be67e519564fca368839a5a3caed0b2ad3e0da7c92a4faeca3318738ba6cc1) (br 47 (k 7 13 0x8ba1a930cd531ec0af1762926ab21639a7e2b6b1c5cbdd25534fc8a9eea9c344b4637ba1698af55e9b10b24d369f2623693f1e52d4f829be5024aa4a4e4bd92b2d4756b48c3ca7e1a053409bc9f5eaec384f73d98ac7) (k 8 15 0x22e63b27bb22e5cd6d5e93a4c730762993e51cec4c5524cebe15ef724c7527515708939393e7b05b18aaf21df2528f6ab2c63981d96c2b19c73bd9153155b42ea615c7342e7e1257ba5262dec476c6bdad7672525c96386c5c456b662a175327abd98a85cfd5e0f945d0d57a4c57c2d3e4fc9f13f152225b90249be411f7b7b892abc874ea167b16e47a9556344bd42d3f09d8697aaf518bd96edd224af294bd9c25b95e6d25a0c6455350b21e7e9f0408e248db44395f7b86a545b93e2a75b27c3693f7127e9394cde172870de439c5794c92349d6af90735783e1f88e2b8891f4de4faf5769b)))) (br 139 (k 6 12 0x5053f1025e8bd5793e446362bcb6504d18ecf42bcc92b652479724a4b64953d4fe373127e94aa68a8afb3b5916d1b27e7b0d0af24d294f637490fea3) (k 8 15 0xb3af7294e52d46c4bd2d4c9115aa82f92a496af44a9f242a72a28516c2b89c3792cf6b4c8e132f651d48551442e1682122752246145450ca497bdd6b0d25ad496a4a6bab590d21b233e5394a6835517a1f25ed9555316822f56b3d2ba2dacba5e9dd75f24b53f25a8eaa549a087d42d7b310ab2face4fca2a36bb1fc7ba24cf05f4bea69fa750b5e8b4946895949d2dac4b3d1511f7311b386ce605453867ea993fbb2829c93f9786c944ed3f7b98a8581dcf43f8b6c50b70b55946d1)))))))))
  · exact (br 138
(br 134
(br 146
(br 112 (k 6 13 0x13f6b54523e46d1f9d91b4ee569791b2bd5166585a2d6496a8aa8e258112f51551acde48daeaa8dc456555a5a8ebaaa29fca4ca94b54ecab8ada4feaa4fea321) (br 148 (k 4 5 0x13f62495a27512a2b7176546970b) (k 7 15 0xd6a8b510bbac965a8b0226d51595424be4219581136a1484991e72ac48f728cbb46ee2a509127c50d6456499508f395529746196e690c8a45812854a81081285214db1260571b69591fea22b2cace4b2a433b85b54acaca46cc7b889fa6c95c2d4247d2f42e42c9)))
(br 139
(k 8 15 0x4d53d4e49cd244e72ad6aeabeaaab6ca49ca469494b95a5aa494b56d29192388ba528bf2bd035935ca5e2e6b912bec4891a6d4bb689595ba5a7aa4d64a5ad29ee2c57b5c55d23a4a97631ee6393d57d3e6a4acb6997395553d85dc43fa164a5352954f5dd63ad94f5fcc7388b4d8c94d3e92294d76591f4b5292e294ce6db51139afb1213940a6c94a86da324d53894932c71a892b85e042376d32cdd5f83f92aa36189b4ac9ac1c85afd5ee1)
(br 97
(br 154 (k 7 13 0x9fa3626dee5d8a5b0a444895252e844125abe9926e894cb5a564545226b1a5769376c2811922559124569374ad4094b7105d489523494b5119528d4f58c4521d021156158c872e8c7ac66d2d4915282adc49b64a8441c7f5197e5588938d5e2b2a8ad32d5486490eb18fa891ad4224576e1) (br 112 (k 6 13 0x11b4ac8990d5b47c9f98e579467f0c72fd1b284a32bd125708932c95549365189955984639ac28ab4a432f4ed522969dcbd214b52b46d5e2bd56e30974be7e63a365f9467525e2863ebb) (br 84 (k 5 9 0x95a96a359113a892b51762d091330902b0be4a1) (br 91 (k 4 7 0x27f2944d2b13b7ba7f1f25696a535123f21) (k 6 15 0x12a5f9565693252a044a4c9b683a9114a64a849f977211f2324a7df653a51ee8da57972e290e241fd924847f529617cd7c1327fac8f952a5351)))))
(br 90
(br 144 (k 5 6 0x16d5f45ba179527689b54a8a929ea94859366392ac9) (br 80 (k 5 9 0x13542c4f952d511b4ac73a8abe858caa6d0b94a643f93546e166a93ea5) (k 8 15 0x1144d712d09d4a514a99355291326481aabe7f2dc7caa50bbf84bc9f7b91642d761658e1f1aa7c99235b485f95d491935f41c961929b18c4f916b71c6a9a9a442a3355c4a24c8b1d4581585f264904112f91a559216990bed518ea7ca6a23550b327020ea6acd4995446aaa432ca32bc897c9329bb09846494a675491c65d996a514469122b4a92992b2a4b56e23546942c75297022ac751a48da5a2286f6aa643699644a96a271)))
(br 167
(br 69 (br 86 (k 4 8 0x1565b98f130c99aabea896e54d2495) (br 53 (k 3 4 0x544e12dcc7) (br 99 (k 0 0 0x0) (k 5 15 0x42d0720455102709aa4cad22da8a4aabc5da9496a8c5daaca92165794a51b2451a7ab7)))) (br 76 (k 5 12 0x5d8e69f9465789f1dea29b57cb8a52b72b26a9f2a92569ec2c42d2f5d946e1) (br 48 (k 5 9 0x2b489a7696a5eaf31c5798e349426a9f2c09c27d) (br 41 (k 4 7 0x2fc97a0e85aec5dcfcc71c2af) (k 8 15 0xa12dc85e0551384711575d9134bdee54d69514a35792f63ec49a9223896e549c22ec911c4e185e545d95e96a5e638913865212a81544e77910b145b0922b8cd50226abea04713a8a1244716a9f223ebb709f47b9762ec709f68e2a8d62ecab2a4f72bee6244955686c2da1635976144a11a4d53e581384fa291465b8e647c70cbd0b5d91342d5e6385d95e5ba165c4919aa044d502389d438b54f9384fa37149375367197e6392a2855e2ec735b857b02811026aae27ca449d1026aa845db84fa45)))))
(br 181 (br 62 (k 4 8 0x38ae2f927ea5a769ea42e13547c9c2b8a4299) (br 55 (k 5 8 0x1b39fadcad33cc71538faec32d0b5d95a2256e99) (br 48 (k 2 3 0x4cab4c9) (br 41 (k 5 9 0x27e8fadcad31cab23e83a16bb33c4aea6afa469da1699) (k 7 15 0x5da749f0792456e64a9465a84a331c2dd023e52250ab423ed75b8fe67aa4a9aac96a4689a762848938c7f32c4fa3eb731c63aa44faace61c285aeca92b4b25a48f93d91d44a118f61486ee9907f1af1f5b95a6399e33d575d95628450a5c4f89eafa3f6709b5b8ee5097655b2d32371b5244814591f38c9532c4a942995d98e2b27ca655645))))) (k 6 11 0x13b4fc65cf51f27b2f25e9dc852d13b9593b909698fa5a1c289abca9979cc31e568fa43c51454ee568f93b90a5b772c329)))))))
(br 99
(br 125
(br 147
(k 7 15 0x7f38d6b4cc4e912219c62c298cb450ae69da2c9d3f8b72849d2ecbe112239fcdf7f2ea4e8ad2a4b7224b5478b50f95146c7e46c9e2dcbf5f276a3a66526bf6f12e438b53f87f0f88e20c5e3784aad4a12fcfc898a2d449d4fc4f17f222d4a92c89546d3cc1913b7a664a84c91a8b20c7b3f8834e98a0954690f355651d265c6af)
(br 98 (k 6 11 0x5c4205564e9228d13a5688933d52f92468ba365c56115351aca6496935525234aec220ae2289231d12557c5250256d3e664d68e53d3d4b5354967e495358ba360cf4a95a489335953e5711) (br 91 (k 6 14 0x29ea4dbd5b1ac9d2927f08328c5f1fc9d5791e2bebe11e814c4ada7ccc5256727677470fe4795ea7cac448fe478519575b60d47a7c4d23) (br 154 (br 137 (k 3 4 0xbf99f4728ebd99f4f) (br 167 (k 6 9 0x254cb2daa492a659cc5a95a658b52bcab3886a99e512b667ae24aced539112a27b5b32c71255122d4a97199e8d) (k 7 15 0xad488d562d694ed1d50e44508948d22e91a76a2d44afa8e8ba469dd24a39459fa476104a48cb52b6da56692658ad8e9479dcf4645495fd1719f67aca8a55c95526772b1695497e559762555e648513255b31))) (br 84 (k 6 11 0x2bd3112a129fccf0fe4e99ed51d4418a36aa043f9568d26629f33a493f45e624c657110c240a425c6b6b0a9e89be4a4a8a8b87f33ef620ebf1d) (br 70 (k 7 15 0x15f2b6a31c620ce328c8bafabc51942c312e4aa22b529e89906658fe3aaac2d676bba9e9882bcfe4eafd4f38edbb311d5797e5596aa7851afcab242af2d6dba508325513579865a957970895b55e6196a1028eafc83255578903f8eabf2d6da89a3a1fd577b0f95954d4455e4b9466187f56c69244975a95751) (k 7 15 0xa5b0e98cad3f51c1ece320d5e5fcec20cab57ccc509464e99e224cf2755e28576274b520ca12ed560ad9fc8c64ab288cac7cada56c5d3144cfe324cf30cab13a56c44d50e8b51326aa848332cad158c91a49d1d54d1424ec44d53e4ad1c899244bb28cab2b48e2bcbb25cab1aaa10d538a74ad2a8a12fc97274a329e8daecc32b4c751)))))))
(br 124
(k 6 12 0x48d24712a499a768b8bb9e952cb1dc8315b5fccb2da8ed262e48d3b51d2fa796abf0cb20cc5224ad4c8a91ac9f2748b2bcab2b69e2c2a78ca48a3c7d132c8b0290922891c2c52b56a146892b58713)
(br 136
(br 149 (k 7 15 0xad2dcaf38c77284bf11e718ee27f27545352dca95688d2d58a2d57f491c62849d2dca94797e16a8f1dce32ff227113e9099e4b8458feb52dcab30ccf358be2a490a64c33b828a42af27cad71a545ad322bfa32fccf4fc9fe45499993f33d868327e96a7aa885596e6b51c8130e9e29f7b67d9352eb228eaf30ca12d64f250929fdab51d339f91e4f97e1c73151e9ecb) (k 7 14 0x7b52d47296bdccd230b3d255f99a4e91a2e267493dd2345e9e45cad98a4ae30f68da4683133a5a8e9f94f4c44ea9f33559762ee4645cb54c636bf26a54a6253e662754fb3a8e4ce7e4c5ee4fd61524a3d3e4653c5bcc64ecb))
(br 137
(br 167 (k 7 14 0xe166470aa4c55b4369535125f8f18ab6965a8e15272577b11d53672a3a5e32f8755d4b5ee5693dc470b2eb6ade22ccbbda4f53038992a6a84c59c9c22bd753dc8b30d29b88bae3cba95fa55e54db08ad316a3350a6cd4a949d4211a56e4569324a1244a39c6e2c0881694912854db0aa349) (br 146 (k 5 11 0x50a347f5ed2738457b14c328cab12bb38afa3a4eb7) (br 97 (k 5 9 0x14d5252954d6f08f578a967adf472def707f38d5eb7d5c9596f2ae6b2f) (br 90 (k 7 15 0x1611c462b8438a8457c85490a19499270aca5269a2576749e6a5fe762a33597de45866a94a724e57995a922be43bf1279aa769792913250b84c9caec4c2af2bdacea4a43a32ceaba4ea393b49d69486fe52521b78c957dac6cd97b7895a76b7d9d47bfaae5bcfe38e5e23ce32855f87) (k 5 8 0x11d16e62ca52d49d2f236719265196f27ca1659562ceaba4f8f24e9ddfcb0dbd176b)))))
(br 101 (k 4 7 0x1522651d6296e9acac9a98a54a6317) (br 95 (k 6 14 0x24c992d41c5495cd539596da587b38eb71708195c945ad1c8bcfc5aa9e39a4b3b0af17e2ec396a51d2992a771b24a1ce2f23) (br 113 (k 5 10 0x30caf2b4832a6a5a7e9da474953c4c95a5486b2b56b2b12ba7a2f311264f95e4e97725) (br 65 (k 2 2 0x16f25) (k 6 15 0x1ad474ec579224c93a5093e569525b8b52dda327d26264a127cb7398b5274a12b4ab358af2b4b72fcac2a65677)))))))))
(br 124
(br 158
(br 101 (k 5 8 0x5b9825f9cc22e8a1ccda24a949f2664fa3c3f93eab) (k 8 15 0x579864d9473dd1f611ee9fa5eab1ef535cc99a476747cbf1c26b91260a5a28ad26494f62c93982fb1571f35cbe25ab4a7497d4c9fa5eab514e24fd273dd076d1f622f574fd4b58d5e35c6baacc3998a9c5d394d5234cc83518b7aa7175acc37b88948cbf26d775b04dadcbb27ebdcad5b35ed65ed574fd3b4bc5464e9fa474554e9e56d4523d868bdfc5bcc98896f1f4c26084cedf114092b305515c6a62664ce9499a3569b0860e94c95a47d2668b49))
(br 137
(br 167 (k 6 14 0xa5ca51d4e51f4d56e47d5661a76126ad324c33059ef70c9a2ad2ab96aaf09b22d6e4f99e2d55f27) (br 125 (k 5 10 0xa5a8f35475574848dade90c7d2328a57c9c57aaf3b) (br 90 (br 112 (k 4 8 0x23cc526d1b1cc9f27297aaca3) (br 144 (k 4 7 0xaf32d1f16e6594624d5e8f194ab) (k 6 15 0x2ac479964486b1f4651524ca469b32c89b098411265d84c2210652acc23111b309044bd35b0e8455e45812be2b489a8b0291))) (k 6 11 0x4ad294bd3b28a9da4e2731f55d232bf2b26a91a9a95c9d3b32d176b25649d6f515022a464ab4a32be36122a52b43eadcaf478af2dcad9495f47d56c3))))
(br 125
(br 85 (k 6 11 0x53d4961d3925d6f15f328ee2bc8ba789556ccca6b02bb8c5aca9e53cad99cfc15b5b47e6a2b66696c6c2933f8fa3a8d94932e7290c5caba8aa7a7f2b) (br 78 (k 6 11 0x12d4853f4ed3323641ce491a669fa775b51441ab76124e579472fa8a9992abfab74f0955789b5b97f2b) (br 141 (k 6 12 0xbf23c5a9523995a9b24c8b25c49906a31364ac8b45c95c9d265848144abc579364797e56b3c254ad9a8952b4992d58a585554b5365264ebb) (br 71 (k 4 4 0x4cc8babc5b9462255f27) (k 7 15 0xc120c90db44dd249995f5b0739993356ccf578a48e7335d8972eccb5314f4accf2bd2a418bb49d3b4ad3648d2b5f99653d4956ccb168c32bc8328cbf32c762665aaec9728c92254c128c51a04ae29f3317f234ace745)))))
(br 143
(k 8 15 0x14699a5f6912aa3a5a95a5f7d25a304a3a4a424cd354755926739486c25652d4e6fa53d53b7a046296121cfe1864cda48b1324f916911327f0d6b57b93f4e46b24d4607fc3abf61292ada9f8b54e661c46b1dcad92aad2fd76ab27e90a729d93256c7badfb113293da449a7a2e29e9cab7612b7535be669d14996a469aa722ae5e9d96f485616ad532752d9992d2754625c54e564dadc9f28ccf93a3c08941b0d222473e292c31c48351af62a26112a910be4ab85115a92d4c9494b6671b)
(br 167
(k 7 14 0x32d7b35c54652b8a8a478af6bc9c20653174ec2fe5247b162068b2308b292adafc5fa6cada92ab32ccf7b85f996f7ab8a8bdc739f8b5514cbaa25f987574fd5e32cd723d3f33caf9c2af998b4a049d186a4d1461d4e4f2b)
(br 170
(k 5 11 0x1234cc94ac254d712663fd84b5ac9ae3dd334fdc25ec709835b5268aa8a772b)
(br 173 (k 6 11 0x1331b4fd174ed33106a58c368d6b9f92954d45998acaeeb561d6b45d3330e361568dad56b45def2b) (br 149 (br 101 (k 4 5 0x4fa5cb5a2ef715694cfd33) (br 164 (k 5 10 0x15f1696193f999591cd6b6122eacb02a8a4f1b54d2918699992b496a4fd153b) (br 191 (k 5 11 0x1448d4b42bd5345a7ebda3667dac2192e57b0c4f8c347a3623d5e5fad517) (br 200 (k 5 10 0x11b15694b0c23ccf4fec24fe3694ccc94ad51726671) (br 56 (k 3 4 0x99236a2ccd17) (k 6 15 0xcf236c327699159afa7e67ccc678af26c9fadcab33d1612d5799f3330896cccfa4c8af2e73f33d862dd5327690a3c619ad6a5362e46d29517b24fc5799e9fccc99136b527ec345f8e95)))))) (k 4 6 0x1174cc6193f8ba46bf0cf1dd3f99a2ed7)))))))))
(br 139
(br 131
(br 87 (k 6 13 0x9c9c3332d4adb16958e607da5ad6ada676f2fd1e1369c8e68122c9f558b59564dd255b6a9fc6eab62b62fa04a9478dd256528922226ab6549ba4f92a9d) (br 75 (k 4 7 0xc112a2455a60aac4d94247946ab912c3) (k 7 15 0x3faac6495a6085f27c22ca9438e6474734d9fd563546d4a57e5ed873f27e4793aada5256e16a9953088cfd0254d6c38cbf2ae7ea99c430e7e96a56f613c7f1bc8fb7871255492928fd6ec60feab27553a5a8c0fe2f86f8b67d774c45b28c7355894a8d0b6b8ab23d2b56ca3619293555328d7f33)))
(br 123 (br 87 (k 5 9 0x13b1b58c4796b4f0a796eae46cda5a8fe47cac40892ab681368ab355293f96abf) (br 101 (k 6 14 0xab922ab284c3132b5304618436ac7352d221baf65aaaea916a5498c5faa66a9b4619825f85b559dc15c6523c50ca5115a9868b) (br 97 (k 5 8 0xbdaa68db8c4d92e2f8ab3f8d75b1564d952bf316b1aa62aeb71f) (k 7 15 0x1572448fa567f42c3faaec509f2553695a9e35ad4c12c64d8e61ce6a2b63d9ba9b316921369130416d369d1632c78b55a526a9fc52aa6284a59a9cd0213a9b1cc4a5567f2d4b227cb554cc62b458e366745394a7d533689313e609ec3faacee262376faab2f65ac6c398c75354afc478ee549494955f2b6b68a1a4aa447a2c77255564b877255364ad1b58c5356c4daad3ee3)))) (br 125 (k 7 12 0x1424aad452b044aab449c4bab73f7188f8daa6c307722c354ee549167f9f88f55d468daac93b2c0dcc326ca95189aa04a9398d51c64e9ab3f16342e7ec5a567752cfebf272102b791e459fc51ade93558a3254b522ca90ba44a725ab1636a98ada2252a3a812553aaf) (k 8 15 0x8d8fe23f3346dc6c327c25a40a7e94a8d1b5691b5ab5c1529fccd8a4a56acb0b6cf55b4ad81153318da7e54ce32754638cfebf292a5aae8d9369f93f497020fe45ccf166b8adad2a9abf334d53d0a35f93f5718a9aabf3f988e335c99a7f1fb193fa7aac24c9d1fd674d87f49cd1a3e562754f2a57e4acab46daeaf04f4e2a3255c66b95e4cc4da8caf5f99649d354e457a7f31a79272e6add2d31928af4ce570b))))
(br 144
(br 79
(br 146 (k 2 2 0x10b24f13) (br 90 (k 6 13 0x1131764d9ba445233e97e4792b7303f89a7a4fe0f892264788fb989523f136b61c4588633b32c390742d6b9f9ac6e92a97) (br 195 (k 3 6 0x12b83a3e65a236b) (br 202 (k 4 10 0x15e5b9571347d3d4ad0b23f071565f91a99) (br 181 (br 62 (k 4 7 0x4593abb2a4a3116b715244932af) (k 6 15 0xa1719ba4d92644abc3560e71aecb732cab23c5d9aa5495e9196e9915e4a942559966123e719965d9826f)) (k 4 6 0x2278f5f45d1c2b723e95a4f11))))))
(br 84
(k 7 14 0xea5552cbf2bd3fa4ccd230b59396570a3b2b0af2dc9b9f99e8f86eaab6d117632a66acc6662fd321fc6138c895a88352587070992d53395899b0933aa86acce630b093579365196e6593226a52a3a812ad8624eabe1d5124ea3d8ca590d6b131135591e6245a92b351565152846cd6e244cdd4093217e8115e8f28a9d2ae3a48ca4aef3f4ae22fb)
(br 69
(br 136 (k 6 11 0x8127499a4a7dadc71a52a12946ba8c5daac4f5255255f99a7e2049795a4eaf0d7a292b9491e23d56b527e7199699a9693a56c3) (br 125 (k 6 11 0x14a479965a96e4cd1355cd44da642ac57a3d4a2d4cb2dc9d2ad1b4d0cf2bc81a28bb398b7294bb4e91e26abb23ccf71b2438d4523d5e2748f5b9962675f33d235d9571d) (br 137 (k 6 10 0x182af9fcafe3c4f1576f19657d076196e55a3c6196e6f2dec28fa4ed2b3f8814d5c6494d732526af1455254d93a771f) (br 145 (k 0 0 0x0) (k 7 15 0x9b9fabe2f9ae224935799f2b16a95a6292b8c5d96e4186f2949fcd4b76246b0d7875a84487d3557654c9d5b9573f47d2bb582adc65dcfd2f4ad8615e439863b2df8b35c94ddc70a165bd8c20529b69ae38716b19458526aa59f4d54c66707)))))
(br 59
(k 7 14 0x25cbb156279329392e308c45b976430c22d8e64b95425cbb49df69299c2dc619f92233a4e4be1c1f56e22252a3afb5d8bb5fa747db0409d8fa7e675b8103452ace39fbec9d495760fa2eca2c28633f618a9bed8295)
(br 168
(k 0 0 0x0)
(br 54
(k 6 11 0xa32649b284a52fc9488633aec11e691fd2f468fa3ecc31f525508e14c94aaf0e60f81f6a6731c29aa26e323c7093299ca55e0e6449c2af324a52dcaa324a3294b72ec71c94ce95)
(br 49
(k 6 13 0x16e671546ba264ce0eaf2667db049d142519765f895abca347cb72ec9ac1c5dc2e661370744d86226af2753f928bb28cc313ab7305f681)
(br 44 (k 7 15 0xbb0af305065553123cd747eda275baa4ccc57a6a6794a5599226cdd2257660bec1fd5e44d465d94a4db0c2247f27545355113855e529565dc945d96a2eca35594a26ae333cbb1ae206567f578194ddb788fc28faaf32cc9294ab2a8a52ac55aa6bb177253393a186a52758295) (br 39 (k 7 12 0x1566194a8326428df661a4a15431276665d89d57afc838834ca264d5f6274e32964a8935c2dec6264a557a3c384b749c611cc622ecfb49587338ab2a83089a44b8c95b3c932ed5e3ec6f1f5254e864bed8295) (br 34 (k 7 11 0x18699d8c2653b9961c61b049988138ccf57a4e3ed775305fa7443519336085b9c22726a4d96e708ed5e5dd9c8f8b54ce0e3254d44498a76a29224c52b3549df6262fb4cd3d2d6173f0618b739d5d5e1c2afa58b757e66081c89c2af2d64f2b) (br 29 (k 7 12 0x2ecab28c551f69299d870c3838ab7d89929626479ae26cb7386ce49e56af20e899f6c11f692a745dd5e4e8af2dce6556523272a136b5abd27c3851a22e12ed3549c5f9ae39ace5dc2e6648d5324f1d16f11296a28bba9cd5f628c732bcbb61971354e127e97d564a81) (br 149 (k 7 13 0x2165babea5a4eaf252559c73f3049d0979f8e1a587d987571c34b579310fee19993323afb284a530cc193a04154b510c6725d279f93f49f32294a58e695578fb264bf4e8fb1f4c36089c1f65aa4b0b2dce157a9657ce19984c9c2af30cc12d64e31) (br 159 (br 24 (k 5 8 0x47cbf4cc26e0ec30a12466a52a22fb4945593a494b51f52e1f4e61f4515d8fb494ce95) (k 7 15 0x18699c1c3992726535719564ebec98c2c41efaaaa928fa66b584d9770761a4a5c45595e5fcd499294a4a8b117da049990761850cd4a5445f6928245f86ecd571264a5445f65b4dd5266661a4a4a4608e6578aa4ee1428d5f6f19d2a130389bb35295117da4a41c64a22fb42d2a1d23e4a4b530d33838c95351112b3549df612afb2d61627)) (k 7 15 0x9d1545de65872669da2697abc7db0409b3ed129533cbb5793a254bf608671c2af3049d0c9264a54a512495c252672811381c2812d8e61f66196c431cc2630ec6af15f4b0e357ccc7daec89ae68f9972718d4c7da66b1b0e6093324e33d8d87306a77b))))))))))))))
(br 149
(br 79
(br 167 (k 4 7 0x85c9d3f1cc38c9d3555a26ce340a62af) (br 146 (k 4 9 0x18a5b86aa0497b3bdd5f4fc6ac9d1b) (k 8 15 0x524a92fc9da925b634355022ea236915a5ba527f2b3452442bd1b3dcb648913534cb3f8ad23cc532cb7368ad22cab0e64dabccb11e4eadd324fd132aeaf1166ac9d1b116559c63bbdc6e2aca50a12e932af08f45a62b732cc12282ad16158e75767c67a233f116479aae1c9c45c6ca60e6af2dccb0f72d8c52dcda3f92265a2cc36b27a3fa8a1b4911fd4527aa4a8a99b59f42ddee3991693929265815c4a14455a49cafb98a12552e4446aa5270c4e36b5)))
(br 84
(br 153 (k 7 12 0x1bad715e832fc5fb2cd514ab891a145a39a8dd68e3a6abec1b55e2bd532d95338ce68d92e56cd1b8cab0cb1fec2ada74678ffa762d531b8a6b16ab30e96b8cadd4d1b28c44296b2a6a6a70a622bcc32fd1f33ea65c4993854da29ab07) (br 125 (k 6 13 0x132e32049d2aeae38cda5450ba28cd88e1797ea5d5d5f3fabc2ac81ac91a889ab3f23a5151d374a24fd475dd1dd1aab1b13a8d89971936619ab27) (br 97 (k 4 5 0x2bd2746c5799e2ace33fc4507) (k 7 15 0x511e52d23493a366783fa6d5e24433c75ab96c7ba9a659fd1607f3f57d1f33c3dd16af1b8af33c832dccb0af33eaebda7e7ba368b22848a2c7316d1b298b733ccb122098cb3f9575ed1b2da2cc36b081444e151499b59f455d5ea5a7e399353846d1c6be8512352236a65ee44ccb2445b514206ae55145579225bab5174f24ea3889b2d0726c8f4b9c66b8975b95a5f8d72fe36b5))))
(br 64
(br 69 (k 7 15 0x10647a644491ea513f47c131fcd69d2662ba1623c837b8feaf1324792752d874bed23f93544666e30892b51317d5e4e942931424693a529829711e27257224c51fd5e52a6c6295a508af4191eab07188a166ea2692b5c26c83314a52655e6493a60b3c43a0e89992c3) (k 6 11 0x2bc7f1cc5315e509f44cd451fd5e25caf5599e64bec2369b1cd5e5599e990455791a52c94398871fd5ec3))
(br 59
(k 6 13 0x61ab4d73049d2840713849e9f8be739992eab2dc32d8227e83a26a56182d8fec525cc355862aac9b30d5a0c316e9e8393d5f47c7f13b27051afa0eb3a9f4b13a55cfd6e8b)
(br 54
(br 69 (k 7 15 0xe312a2549bcd8cf1427fc28a5256b26a8fa49864986991f49344abccb0a52248f5798665936c51c250a224452e445866b996b5085a641fdc6a524c873155e4d88761ab44cc3b1f51e0fa49abc7f23e52b7) (k 5 14 0x889c2348e1439114cabccf32c57936c3244a11324b9366b99664986a525298922ad11e24652b7))
(br 49
(br 74 (k 5 15 0x30cd70c52d6223f9266790e619114cabc5798664a849d30457932ad13f948974e91eb7) (k 5 9 0x264619ae65ad45799661a84c12745793661ab4948e64793ab7))
(br 44 (k 6 11 0x18a4191eab2ae31666a28fe5aabc9b1922962283b0c6093acf32c315564e9823848d0e11ca646793a3fc455e2b2e12456a2bc8d95e60d64488ca5119d4a95) (br 39 (k 7 13 0x5b99e61899578975a95656897274ab2b43b710b64fc8a579455a47f93a379908f5296a20cd723d565686b1fc9357d6f4915e6b8735b99e23d5665cd4619ae6798225d1b216f75593a5688f4cc971fd5f1573f5b87da4a5b5a4389c21447109ccc88ad55e95) (br 34 (br 74 (k 6 10 0xe6c32849d3044e8a547adc9fa3623deeab1327da4a12685e8c41945079981a986e34a49d3f85141e8a30d7346d6aaf) (k 7 15 0xc5196b5304ab2dc0fea56193316c7f5a545578a524d5630d1b1ad6a2748f5bdc4628cb5a9825596e3042d8feb4a8aaf2ac47adc358be61a36b5b8f045296a609565b94216a2adcc6b28b3130c49c6ee3ad2e661a36b48c11f68a1acc346d6b99099579426093a1ab595ac935588f30d6f851566b99e658935a48f5155e4d96e46cc31ad6a1354b35)) (br 74 (k 7 13 0x7f07f619aeb51864993667b1432cc352b049d0973dd9e61ab43253aa993353e52122972951eb708f458ce398b74fc8f7b89142d2eab13246df6928e124a61a9493a668a20c971cc28932859f62760e5b222858cf83a2c3992e60cfc1e471459864991e438e13984e6618656b8c4cd144cca49d3f883ab285b84710ff112856aaf) (br 154 (k 6 15 0xfb35e367194f514b5399aa2948d4191eaf107578fe4cebe8fa5ea7aac9b0e647adc46e269da0ec31364792252b3ccb) (k 7 13 0xb72531106ef744c94ef5554ed0711a94871888711c8d22b59219c9312260d654a6a874939365b98a1865f4bc719264498aaf0551a6b2338fa8f33ee249cb73149fa5e6795f998ada29312b4b633d220d262abd2f23d6b71d68568fa4ed142f91ea4ad7322dcc509d8e8c9266fa6adc70a31))))))))))))
(br 154
(br 79
(br 90 (k 6 12 0x23656c7c23c738fa969fa4f1114288cf54f42c15b4f9f848cfeda5cd892b5519da3f07075354c241d4f488b77094313) (br 69 (br 188 (k 5 9 0x29aa2c4d115253d42ca5a7f071222d9463595b4f) (k 7 15 0x44c709234d0da871139c9230b2268f95783a7a6588f27a811ad31a791441e92419671f54f8998444ccb2269e9174a44f1e43ac644d2746e1623c89a046b0faad4c69fcd107a291f48dc6244e62eccb6a91e21689a043eab531a7efc41f4aa79133dd07c790e55d272634f5a617b111b899ee83a165ec5b11ea355e9fa30a29146596d4d89a7a88a1647e0e226811acada7e5483a3ea799787)) (br 48 (k 3 4 0x11321689a8d27) (k 6 15 0x1771f48d1304c57656c1d3d47d233eaf33f102479ab2720e719369d87d89a4eaf0af898dc20e811ac3f5d95e4510b41d763995e53))))
(br 158
(k 0 0 0x0)
(br 69
(br 84 (k 7 13 0x4cc2b666c39865ac7c2b63f4f4c499a4eafa7633ccb8f8b732e622b5316f53ba7bec2ae3ea7a62f70e335e9f0b0912d4a32627f9f83edc685cfeae29f911022a95a4b987872aea4ab29dda4a79aa88a772d9993b2da6e92a56d3d3127749a5c1ca7a4638cd523e4e4ba961fdee2ae363ed4f0f2b482a6ed155f13) (br 125 (k 4 5 0x23c679471b29e3b95aab222e3) (k 7 15 0xb0c7c32e6658d5f2beb9d4d274754d4fd458fc444cd1f88d3d0b14f30cb57193329ea4cee5214248aec6131475559332bd1f07038d26e2609c252545b0a52384c92356a38561a7c4c1d8faac88f2aed623c732ae9f31)))
(br 64
(k 8 14 0xa3146245565095e7d0751bd467b95ea9176532969f8f793895579842ec2b52af78f8c69471f8da5e146579525b15e5497b54cb77908d548bcc98993f2ae9fabc9f8cfbd8e644aee0ec328a9f8e32fd4ba4a9e1e49de1c9dcb4a9d2cc3ad2969455a487b0a560e2554f52e17330cf1fc93508af17e5696e25c892b49b57e445795aa12885f934c52b4f210664553ada27612c3a14465a6e87d224dd4682be93715a5a154c1fd766195ea108e47ce62eca34fcafa7c44a2aa62acaf39a9e44cc52afb)
(br 59
(k 7 12 0xbb0958fa625f996a792d236a989854c7d1b8884a9473f83b0c51a7e3564e2ae361765495a62c6c51a62508bb23ed2ab29230a22e34abec54d4546d3f8f84fe231f585f6176ab5148f4a69e3847910cc1129c3cfd2d8394f46e1733)
(br 54
(k 7 15 0x294478a52b4a32bdc63ee3694c444a5765796aa11862856a3edc48fa9e7ba26e1159618fb311ee4aa5e47d314fc468ea88bec21d876b53c46ad47d15e9fccdc62bc2896a3a9c2e3a288d294e147889b0c7d4cc28bee362bdaaa9)
(br 49
(k 6 12 0x28c491d9613051196ab2c31467d22289a16b50b0cb54b83a173316a5095a5196efb04ba34932d45a9d4e1718753868a312c328cd72be36234e1478cb2bdaaa9)
(br 44 (k 7 14 0x5a4c912907bda7e124a31dab2c3091559825195e7d2d22bd1ba492d3060e85ccc3e856b24698888dc4559288c22ae6248bec565c26491ab516aa78a7c4491386661c25291ae315a8f1ee4baac3ecb53de3e89c6cd51aa6798627bd883a173315efb14a70ad6ce2173315efb0f246b0cb5a98488e2b8aa288bec2bdf74f156a29c66ac1c469ba61cc67ea9) (br 39 (k 6 12 0x7ba163862683ad4a4a9e4ee0e85ccc888ea20d1a6abec6295ac30569471f4c451af71311f0761851abcfa17657c1d491c3135a91f0bb2bf0e5865b0742e661535166685a8e9fa37114c5f695) (br 159 (k 7 13 0xd525456cdda2a724a87da56b28e9294e6da2555b374999f76d566c30715e4a8338de5195e9583d3c4b9361d4a8a34a57d9ee1ee62aad1b88858d568ea4e5868a8dc45594ac7ca2aae2b415b91288f26eaa4c97d9592a58731) (br 29 (br 179 (k 5 10 0xbb20e54ad4a58c3abca32ee0e85ccc4cd1315cab57aa25184aabcbf8d976fb) (k 7 15 0x11f56d494c50761c5d9474f2173323650bec41d6a99986444a17ddec41d6aa7a667d94f42ca798713266aba3693bec99aaf07bdaa4a79075a9f69994f26d0720efbbd847c45593847ba16899f630e3fccd5783ded524516a47d2f41ef2ca9074c6d641e6624e4adedf7b7266aba4e44e367b90747d133ed2a2d4a355c5d9474f3ec85ccea7a316a838bb28e9e999f630d3353d0b44c3f92afb41ef78f)) (br 34 (k 5 9 0x3dcbb1f7476d47d9551b4c44791a13851a0ec31f483ad485a0f333ed2b53) (br 19 (k 7 15 0x83a17331f464ad4fb16f4b559618fa41e665a931285f75316a2d4a17de6447d075a8fa53d0742e662ad1b3548d95f537d986a923e89a0e41d2a61b2ab590742e6659df7b71f620ec34cd4f16a50beea6cc9335acb53ec294cf30cb71bc751f8e660d4d52176abb0cfb12e9395e5dad485a0f3318e8c99a9e7d87d96a7315e519ef913055229e839ccc14a6a78f1075aa9e2fc957d873304a7a0e7da56a77b) (k 6 10 0xf72ec4aa2285a0eb517e89a2283b0c83cccad857ac6a7c45594c52afb0e15aa66619114c5f61d096a558630870a556a99898ab250a55f631))))))))))))))
(br 169 (k 7 12 0x8fa0f6b2d58726293a3e96d3d251593554d446665ac5561683d3d3398951565315152d4ce3e1c62d54b592346293b11355f644c41c29314b552d648d0ea67b5452ae21cd3438cc599a367ba3e1374f93c4692a9) (br 84 (br 179 (k 6 13 0x46d1141d1f48d3117152d695dc8ddad478891b91a7616aa51656370e919425ac46b26accc8f95f99a466793a4c52f4ce0e8585ac7d57525237b82d54b59234d518a67aa24ea3691c45f73f) (br 184 (k 7 15 0x85d3d331394c54a4091a6aa22fb11198a7297a3b070a3b22655a4792d507528a528502468b2b1246b5acb8452d58ab6ccc7190f272d33188888933452ad1b2724cd863a4451d2ae9a4c4994ccfb2d5ab49) (br 189 (k 7 13 0x14fa2a3b114e470a9a6aa3a4ce23070a5ac9aa23f4553cbbc6d234b622fb1398eacaac91d234c2a6855b548d20542246d51ab4dc8830d031d51d5953582276d5a89615145ae3ea7a8e5167eb7ccc9fae6afc6d1d11b9f9c72314fa29c68dc9e2349) (br 194 (k 6 11 0x53cb555cb9a66ada9f115550b1c26aa3a4ce230715f42cc533e22469aafb139286c2389829893148d272d6c4a473388899c46ca142d296b11266b24ccfb2d5ab49) (br 199 (k 6 13 0x61d794cd4f5550b2d685c1caca466a95188bec312a7b2eb6ccc71a8a8dcc5278885a943114b6b248daa4b5314fcabc6d453563a4cc395649fc451d3569b49) (k 8 15 0x474d546cac89cd84c14c63aa685ae3eab95a83a9f3326693a373188a2c49e2241d1f4e52d49d33db86aa8cf74cd1bd19dc5e63aa6a229f11f61ab62b71f998a4d14ab2769e4cd5f49d1b9896b11651b0c96a22b51c2b6aa34f2b2a69aa88cce0e13b61916368ab5ac7d5b5548fd3d5729eabcc5ee14598a4f4f5e5332d6164c4a893124422b04b5528992850359234625512763e8d9499995f33d1b98a5b11355f73f)))))) (k 7 13 0x25b073dd1b49d1f246939312ae24cb51f839ee85dac9eaaa8fa924a88fa63073dd0bb5e8c1fc915ae0e9896b556178722283a1642c9da7296c1f0eb514628c8b0b56296e306daa8aee0e938bb28d27918408d656ca4a2cc52785d3c4464693a3725))))))))))
(br 123
(br 134
(br 91
(k 8 15 0x1354a4a4a7a4f69f2d2a6a789f296b66ed14adce455d36c59415797bbb953a795d8ecacbb95ea7d2ca8a9e9ad1c546f6a9a724f86493b591374f95d0c2a7356256d5eef23449aadabd9171e1e54f0fe5f524e21fc914e8bb6485f26d4f2b2c0a9e94d454395cfc44a7a4e51d4954a47dbb3b1928e89aa3a959c4958bcc92752e52cabad89ab2eabaa32b4e5431519ac7c4eaa3297c82a6827ca72c09c451584a9972810ea94d45ba2a2a5cd5394951d4454b130a8a829929e530e248ad48b2eea7b46562573589a2228f515753917f4b928a5cfca8b76530b)
(br 84
(br 142 (k 5 11 0x4e49d1949513b4cd844ae2eae98781061225aac28ca4fd854e5813a828cd52a4eaab4126b11) (br 136 (k 4 9 0x7c99f2d51d3f46d0b25b3726e3694aaea371f) (br 82 (k 4 6 0xff5120561344619a339) (br 76 (k 4 6 0x17512e36922d5075a08e2b50e295) (k 7 15 0xa0a6a610c4246ca510b1a2ea7d44b4b44b1a17619a8d15f672a489351c9b90e8591bb1a9f35a09d45866ab29221c491604d110eab8daa4d04ea329742e4891e4a21f489274c223c892d4e2c08308bd0b276c22d542bd09236941244ea1b49132a0445d1b3d86f22d2e46d174486f22d9ed5)))))
(br 133
(k 7 14 0x25d7f57c9ba2f3f53c28a55da44ee4a95ddd4a20d294dd354451d45e7e122ab294632d448a7c499925a9b5babf1254a4955a97a57cbf55894a2f3f5cb2c25692a369b136975c992528835f8995ad4f56b3c4fcbf1de529ea729aa229b9964fcbf26ccb8e89b5de36bb2b667895916cf2d25aa24974d92522d062957eaf)
(br 77
(br 149 (k 7 14 0x126b5284a52e43f91eab093a2a5aababca28a54e8a5bcafc4c916cf19e28b911cd5dbc93d62d815171e33d0f512d2b0893a0a5245d2924ca5a8e948d8cfa8e5c489a2494b53471e294cf228f925c89294cf4a6f22d4cb33ce243cd42f73b53f4a2bc71398cb2d8a54e90f43) (br 143 (k 7 12 0x4d56a48aec5ab0c5e8bb15cb51fd861dd56972fc1fc955a48edcc38d067e54461ad9b450969a893f496229e93aa516a5c90212491122b55d8b5618b52455614a55b2c832e57ef914a11c8725c5f5b4955d93e5fa7a89) (br 141 (k 6 12 0x1472ad5719e618af30cbb3185f23d3e2da4eabcc38bd6c8bb2f8b1254e6b77315b5797661d9cafaee4f91e57b8cbf) (br 137 (k 5 12 0x5bd1757c5c9425297a2735b579c622ccf619574f28b3b55ca2aaf47) (k 6 15 0x13f55c9fa9ea8cd49ace49fc944d67e9cc7453eb72d29e9f95f53ee67185d85595a689877b2ec768bcb53922eb1a3ab68b2aecfeb61dd3f516872f2f6db8ee45a7f3b)))))
(br 154
(br 49 (k 5 9 0xa15ab0ccf19ebf2f45da569717e9f14225cdd479067197eaf) (br 56 (k 6 12 0x20495aae6394248aacbd224122a122586a527e449ba52ad444d474ed2fa78529f28f14e569ea8641897295c6af17a4998ed1) (br 35 (k 5 10 0xa120c8f2fc9312a68ab467abc445613453fb4aa254672a52ac4a986578ab3e8af249967f) (br 28 (k 6 8 0x892a2a118481192409425ac445797e4fd2d5456a55d046195a6397ed115695a76285393e8af2b4d130c924b8b52fcc32ad967f) (br 21 (k 5 8 0x75b49244992a5b17e569b47cb1c4a9426e94a5fad45f986248fa4b9967f) (br 14 (k 5 11 0x688d144a7ab2da44a4f2428d2448b268d446396a614e4559863e8924b9967f) (k 7 15 0x6c53f2c2689840da296ae81347623e4d1a5a7e4a5493ce3495971444d1a58a0d656d9fda440965a09a32d10e228b65066e45ec62b79b59e9e58d3789a77511695097a55aaf390a52b4b55f93e45d5e45d412d556618bf30caf2acfa22eaf30c9233d2e1baa1659fc584b0aaf694e45297b51508af2ae821e52d5a551888c72d4c231cbf688ab30c57986559f44925c50b2cfe0f)))))))
(br 161
(br 56 (k 4 6 0xb931cb52f421c938fa6ebb226af) (br 42 (k 5 10 0x931ec8725cc32ecbd0f64bad45fabc4ed635f99e6590e4b8a56184b1ed5e7f) (br 35 (k 3 4 0x930febf2bcbb) (br 28 (k 5 10 0x276bf21c9f33caf30c9716a6197a4eb2c27d7e5e92e61836a8b1f5d95e63) (k 7 15 0xbbac69dafc8727ccf25c5f97a5ab0c5fabc4fd2b5a9865e93acb2526594561dab4ed7b56ccb8f8af8b8839789f25caf33d519598c2bd86498bd275962fc8732ccf25cc323e4baecaf3183c5dd634ed7e4393e6795e6192e6589325c9d27caf3187431d3a25cb62bd0e4ad92b189dafc9f21c9733c5eb2cc32bcfe2b)))))
(br 49 (k 5 9 0x1beb225a8e8892eb52bc4999e4b9864ac935f93a4f95f38d5e7f) (br 63 (br 182 (k 4 6 0x4ed3f45d2f47c94a7e9d95b4ee3e52e2f51) (k 7 15 0xb1a2696cdd4b12d9bced3f2b69bcbca5a271728b1f27e8fab662d1395a761d541284d52f4a5447024b8972f494a22a165d449da7e97a2e8f89494b1358d3ba8e949da26b1a96ab91f4ad3b23e95a778132c97a8e5c8b87ca273751d1f4be8a4ee5a9fab656d3b45ea38913b8997e8f85790ec5cad295dd3b58d1347ea37b)) (k 5 9 0x4992eb930cbd11e4bad46797a49976a50ee5e98eab27624ca595a2eaf)))))))))
(br 133
(br 136 (k 6 11 0x4dd3150ca79064d8ee5684a9425fd05252d53f3509b9aa2c49cb546d339a93744e3aa911b5f95a205294956ed1) (br 142 (k 7 13 0x137061a08bd9291699cd435529a7a662fe6e2648b4e49f9ecfc9ba7e2f68a5656b2dc95282a92f53227ccf6aca62accf2bcbf2f45599e539987f2acaf33d1619ea79c3455745fcce4b2b14b4fd335fa56898bf2b73f6589b25699afd5f17) (br 84 (k 0 0 0x0) (k 7 15 0x89a6e5d54595a542548195a7b3f272a29419fa6a9f09f2057e1dd9657c5c4f96e5685fa7ca12b582d1137a8ad233c33ca5a2b4e33f169baf459e8a9ca4e9f14270a82959589bda5590bf67a9b2924e8da529cdc45e93f515066a236bf17eaf24ecb8b84ee6ebf46d292dda32509fa549f9594553e6a2fcab32c9aa45338b8ad4cda246d51237174ccd15164b31))))
(br 136
(br 84
(br 142 (k 5 7 0x1314b48fa67355742acb98f8ad53e6f3f26e65a9e53e26c72ca31565c6abb49) (br 150 (k 6 11 0x12e67a471353c15fa7906b6d9551275f267cdc2daa1b1295b2953254ea27e75c28a5cfd8554d8b31) (br 174 (k 3 5 0xc6acaa8cd49d) (k 8 15 0x1134dea2b523e9ba2691a4e989134c76ac524e99e54d093144d8a49d312d3412634d5c71a314ad6d549a8cd493aae99a362678d27fa56669a266a7a8335a8e148fa4e9ba624fd5746c71c9d4f5466b7d14a3e9334fd7b49cea684c51c87cb15a13093aa88bf1f5852822887a5ab1493a9e3154d89e8446d466b752eaca9411458a5288d5f76a4e8a5a889993362da5a1664aba678d9adb44fe3e999339898544d4f5b48dcc66b65))))
(br 154
(br 79 (k 6 10 0x3bd2d5f28292cdc4966f434fc34541a29639fc7c47d377c92e529412466267c6c57c5c8fa3647a6f27) (br 139 (k 5 11 0x27e4ba62be8ee45aac5597ee30ee688da9fa632946c2b69a4997e5795650a7ec7) (k 7 15 0x65a873328a8da6e6d18c5b9565793747c8fa7863cb8a2d3f0a2ac8f568ab49d1b4d89715e55d341c58a3aa95c69515a5f91a0c295558c34cd25529427711a4894a2b4392d218922c509b62ed46798475263294aa042b47789a6e659361567726e5591ead26ca6b8d2a8b14a5088f1cd295b8a528447a52b5658a52857ed10cb20cbf9f9f2678ad50e624c4cf89a36c7)))
(br 139
(br 150 (k 5 9 0x1564792b5b38ccb2634f17e71c94ad92e98a4713) (br 146 (k 4 6 0x1434a5414c4a7a633f18727) (k 6 15 0x14f57d494cd5752d270c5387033d26248d1b57d4b9ee6489a7b515a4a494f9edd44c54a214c0afac5192a59edb499941989819ed94ba9295a94a294b556d4b5067b5d)))
(br 124
(br 150 (k 4 5 0x1314cd2746c4fcfe9391b37) (k 7 15 0x11347d4323f3f4dd5723f3331b3105798667c4ca8d0e4e9fa6e16aa0b146326d278d8a0afcc72ee4624f3750ccb99d1493a6246d27a2d748fa3691a8a998b48a232b148d9ba4f1d196a1a8291a6e0ff514ce3f3d))
(br 104
(br 150 (k 4 4 0x4c493a473f0bf9892f53) (br 146 (k 5 9 0x1375fa949f314e317e4c93a50b1c1c6c52853d52b0c63a52b7) (br 158 (k 4 7 0x196a4c7d294dc5f98f231315f98f1b) (br 174 (k 4 10 0x165185292744a55a4d93e4697e4a56a4e94b4d) (br 178 (k 4 6 0xad99cc498c4ca4ace9fc8c32e8b1f) (br 182 (k 3 6 0x1234ced2bea8345) (br 186 (k 4 8 0x14ac514b8d4a49d13e6298e6197e5293b4d) (k 7 15 0x5a4a5605950e24c73aa68a51d54d17e290f452ae265504b5628ccad5a5604a69e541c69912d6522b5414ed140b731cbfb48caa096ac52838d0ea39a2af3852ae2b46196ec50955b933292fcb52768b7d))))))))
(k 6 12 0x14313645945244b55d97e55c7ccfac7371734a49d5d9069b99f270cb998864dcda29665957314dcf653c53d965f907379f99e1973133e26314cf8d83da37674fe46c7))))))
(br 124
(br 141 (k 6 14 0x23a9cafd2d12796a3b2b2722d44acdaa296aaf16a9f31c61b3c2d71a31caaab9a83698f352d6aa26a38abc57923314e45492256b3dba2bcab33c67b0e3b13) (br 142 (k 6 13 0x2529ad3d7926294b0c991828fa6294a6b5d58cb8ac260d1461ce4bd84c6faab2e56f31ebe4e4639733110451184715c4c1628c770a4f17) (br 143 (k 5 8 0xac9264094aab0b596a625ca52cb252c3045aae6a98a726e96b3764f13) (br 145 (k 3 4 0xbf17f5bc4cbb) (br 137 (k 7 15 0x546aa9c97d286b751e9b29136535c2536a2556732b04a8eb4d94c9c9389b49d432aca89895b5274aa861a9513456ab794abf45093abf413468a1934134462a8b5da6cc4504b5345995268ab0ad2344cfa8a72304d1545635753951652af8afd74d15066228ea8d156f54c56b3cc32dea295c45a97294de4f35) (k 6 9 0x1335597331159326634d504a7ada939571fd3331e633d1659e92712b5aaab7da6ca45269e98ab64c53626ca965a572d))))))
(br 142
(br 139 (br 87 (k 6 9 0x13b1b15656d374f26631d2f8d9722ae4ec6d3694cac6aa525c9525e83dd6d8ebf129a5929aba7313) (br 99 (k 5 9 0xa92b49a98a6195a54a245691355cc498abea0d34a79c73f) (k 8 15 0x1338f9dd4f0fe3bc4c17b5b65c774acfe8f87b4f92e9b18a99a3c1564edf4d562d1baf98b4cc56eae48a671b26248b566a11249a529f2f4ad2a5c20fe99aac244a94dc6d8abf12b3f9264f856cff3f4e4914cd56e313318a54df5564c57d2638b5c855cd45ca6c529825cb14afa6727718ab2955f2fc549573549daa94b2caba66142a510c97306fa2fc2457ebd92a62aac52a6c5fa84a4a264a97ead71ade8d8812ae52c3))) (k 7 11 0x4dd2d4e51b55ca0a469ba5a9caf491a3696af64c58a4c5235b8ab70870cc4cfaeb1c6393725aa2986824dd795754f4592d2a53722ca2af467a62c76194153ca7d2d5d18f1b92cd452efe57b1e5fccf59d37a0852a2e9e14f2956e54dec98b14e14c84a6fe5799ea7d2c62d164b2b))
(br 141 (k 6 13 0x2acb519ebd28f2b344c71354a93e639a3291313749b5f93595816a4eabcc34d9315657f5b52d270b3d66b6c5aee6ea4f2b92c5ca9) (br 143 (br 84 (k 0 0 0x0) (k 6 15 0x277295bb44284b594b0c94cb4ab27ca2af45252f2473f929ba247519e9519a94f1735162ed22b75120529aea62b186191665957255a5319c8bf30d2996a6717)) (br 145 (k 5 9 0x9f5bc2964acf2feb72de9f84f93b7767c9b256a5ac61fd37295fc5cbb) (br 146 (br 155 (k 0 0 0x0) (br 139 (k 7 15 0x12a71926b525c9d16a4ea6cc50da5a98eb91729f14d3753fbbb3e355294d929a7a62bf29e3d913ad8d54a656a18b9355294d8c7355295fabc5a95ec315d4e66a408a8cad2f4ba7e505296ea62ab12765936898c7a9abc90f5157495ce527718bf2d4af6ab16a5) (k 6 13 0x16a5c96ebf8be3f8a1544815799f2b16e67a4e9a9569f141bd9512aca1355415aa8abd2a25a5394b512678af2ae62c717a285864f9295b85aa7c9d2858ed1))) (k 7 14 0x304af284ab2d42dcabbf95e374895dcc1a78a599245adcda3b90267cac5b9c2a88b59aa7c4a8b25045ab84913694130e6267b1c27cc7274ad30e9a60a62d11276094b9fa6254527174a8e3c5aaaa2d55d2edf5593269a325aa16a56a44ab544af15665b0495a26a1a4f312daa5cfe6a2ae939329b23caaa6a5aafc4e66aab32dba4f65b17))))))))))
(br 147
(br 133
(br 136
(br 104 (k 3 5 0x40a52b738ccb) (k 7 15 0x9b26ecb23e659374f4c4949728d9c6cc89fada98ca4e3496bab4857d74b512e5195eb916b1b4f86f2ba7d29f254cd024dd1b38c40a7d173526e18ad0aa3412a34f574b54ce6a8eaa432c9d38cb9a689ba04e32e66a4dce32e63a2dccf2bcb538cb992cac38d855163e1ba7194b355151db9ac2274e3928b92d65721))
(br 148 (k 6 14 0x2d49ed143753e27cc52be9e2369fca91f53d13c394d35ea6d3ef253c40a7d165aa67351538f8aeb7577b9ac233eaa5067a99c844c54f4f49b6b9467199717062d353d4d5555b9ae6596ad1) (br 144 (br 93 (k 5 9 0x4fd2528ab094122d252653a5c9ab1f13fa293f1bcaf4e972fb) (br 92 (k 5 10 0x4fc9b27cb733c4c4c14f5266789371936af07b4c44cb3d5e5b04bcfc9d305c64f95ea3) (br 106 (k 4 10 0x12a71936af28ca52a4c92d4cb) (k 7 15 0x7da67354744fd6e22d3f4d9463059e26c95578c1658b724d3f33c4aabc45a6ccb52c76505252493f2bd14899968fa562be4a1d4cfa2d4c1f63edf656b9ac26ea8ab68aad354589955615459e8b78f94d294b792a742749928446932955795215e8d1d4995a99247c7712a44abd7a2f4408de4c926af4d89323a4cabdae1528b1bc99297256789fad596e3)))) (br 152 (k 4 6 0x225692365ca7c44af462c5c9b9c68d98ad1) (br 154 (k 6 14 0x1756459951555574acac6cca8aaaabb792ab712568f89a3aa6ebca7a6168accabb6113b959f68f93f22e6f690b98fce4a68a1b4aea172a19c969536e214abd45c9fa88b92a69baa2a5da4dda09a325) (k 7 15 0x4dc516d6c3937ae88b2be9e2be66172af25c9b7d845a6662a8ac125c5bd34dd33e832b26e659c617b1fa7aaa5754f0c22991741958999ecfc65860a7f375bb4428caf9e8e395c5c33c71536e2534a6d4ea2708cfa08459024aabcb732c2555e5298a5cb3ca29022d66e5ca7e5654d4f3754d29b4152e2e35cc52dda325))))))
(br 157
(k 0 0 0x0)
(br 125
(k 6 11 0x18acb4ecf4c30ce4588f4b9254d92627b1d4c52d49546e318a17662927354b63e2f52b13d3167e98b1c71c5e4a182bb98e91b8cbb3163b1b0a0987214b42de6aa6be63ea3c4d33)
(br 137
(br 148 (br 101 (k 5 13 0x376428b9a2b531cc513262a7c9d30c619326ea84b909f25542c1) (k 7 15 0x49dfccf29eb7a5ea189f1dd17a58a2be53545f167b1c62bcc728ca7b8c9aa424fb3cc3a596cbf93e30d9e48e9e6b13e6289526a893152f54ce3579351454f902d15b8a4aae979fd6f24c304c32be9ac992ebba46e347ef635cb730d230d75ba7cc79c68f31eaf53e968b09764cbdbe531578a3619354849f6796e9b1864f96a30d3164d772d58e18735515f24b5a31b)) (br 113 (br 136 (k 6 14 0x15ea8b148ba8267a62a7cd4a0a9e5069b8514f9adf4549465797375065da66a90aa36d14d5a5319ad745766a32d8e908a368d144c55e5194a61c945799e98a472d) (k 6 15 0x524af5ab4ac29aaaad34a6a474509d2be9a4b8bd314af5292131d9f25151a6951678b1a8ea5d345f1ec9733d2319ec12964dabe433522e28caf92cc4618975a95f2d)) (k 8 13 0xdd18e2f94a919bb114c466db530e6ab6aba445394c69af92424daf6c58f68d91126a52a22c3262889bd4f242aaa652d26a529455e94b63c96a2cf13595aa69c98e31d1b534dd51622928c32645798653d7a4a94f63c946392aa7a471106d5754f62e6aa6a8af967d1c32cc3236c533e6aa98c55349d6891b22c6793abd13ad192861dad7b62c479264d93ebd85ca7d2ea9b2c47a8aa993a5166e8b908d15765a1370ec8f9aa2d9b5ec9b0a9a266a4d59f1b13a23cd7275164dd35f31f)))
(br 136
(br 148
(br 150 (k 3 4 0x3454357517) (br 110 (k 3 6 0x11faea433545cc5) (k 6 15 0xb547d8d6655131468a661715ed534fcfcd15369e8fa63450d1a6a2f7518aa2db4a78a998e68d151798d7418f5d30cd145e62297314dcf647d2e53cd729f379f94f4dcc34cd9f35)))
(br 143 (br 162 (k 5 11 0x4553537275766595d8dcfc5d996bd95d30e3699899b152b350ea6293ad129a9f99f21) (k 7 15 0x274a9856a54a9314a53453a1a2c52edc632cbb9b9734d29b6d18a30ca333d1e12abb35ea65ad5332cbb9b84aaeccf35e36324ad28cbb7194153d332d573352c29b9c65c8a53453a58c9d4fd8b1d05ccfd375253e13b534dce3908c5275a325)) (br 113 (k 7 15 0x49446b147524b5108b2bcd732e5630d52236c328c9d32da253d2550e2ea522e519765494929f434dc61cae9a7b1699aababba8aa6a4a57ac231ca535cc32be56a1a5c256a1dec458ce51d3d2a2a2a2abaa6d2543172aea5b2b5494d5754526a8ea5b2b0b995d3d3750d256385d11d7b90b3c68a428ba3a96c8c51535628ea2bf1a4966731) (br 93 (k 4 8 0x4cc0eec715c9da8a8ecb28ea89969b) (br 103 (k 6 9 0x137494c44ca5a9292511d4fa888f2e6672b16b1ad061fc974dd0c4ad1e22ca341cdc545335695e5ad1b20d72d7) (br 78 (k 5 9 0x12d2e3250f96392e243374952b5b94657ccc95a8747) (k 6 15 0x30e6e5c9ba96cad492572526c63d0d4f1263fb2c46cc7958c765a874729e5468632d1b9bdbc4de5631c8b4dd515169e5ec8bb786588f95a2cb1b1ca7b0d8a4ac7f22c58553958fe8f35d5f33)))))))
(k 3 6 0x13d4a5434cc94b5d2b))))))
(br 141
(br 133
(br 155 (k 6 12 0x834faac43b1651a76bf17ed733cbb146156d11473545e62bb9ba1473567c94a0b5e9faeead8bb2fd5728d9f0d33e27f412d61a16b0d5484fe8aa3aaeadd05515e4b59a9a311) (br 143 (k 7 14 0x13f27f4505aa8b3f56e1b41141869a33928290b745a93e5eafa68a833d0dd56d6aae9a251d452db3f56d8b56683352ba4c9a3312624c5459fac6282a896a68cd53fada8eafc442a69fc868a4fe7a4857d2d66a68ca498a7257d4761d419095950547282acced39869534ed479a9a325) (k 8 15 0x61d1751d6f1554dcfc9fabebb27eafabc55d5e519256793127aa2c744c4912d62e68adf290af8badea3c957e24aaf27eb7a8e92afd075b15b54d7e3b95356ebeabdcc5553f5cc28c8990a7f312ab294444d90e4c67627c949da7a9fc344fa4a4fe1abb5fd9c28aaacfe4267a3a8895f16a56cfc504b55767e4b94aaf13f5799256b3c2be7e67afe1a122a2a433f57d17989774c51733e4ae3057d6cdd33e6a374cf9da722fe5c99e4a6b66ed5c8b99f7759d479e95b25d77374cf929672fd7f2bd7733e62d7)))
(br 134
(br 93
(br 112 (k 6 13 0x13f4bcaf27c9292528d1229451a24e23e94217d5ae327e6b13f979dc5052f4f71acf892908a53768b1f05f28b259fa467c9babf27e91ab737) (br 154 (k 6 14 0x514494becb8b0e1d2d494a2d063e28292c7d57b989caa2a2d6ece9b0becb94962d3b5163e6b146a29dc496b6505515167e49646e34dc5aa82bf) (br 77 (br 196 (k 4 6 0x12d2af8166452a232123eb8ace71ab751) (br 203 (k 3 6 0xaf2a6a8c7d5b2fd1d) (br 210 (k 4 5 0x111594892745163eabacf51) (k 7 15 0x6bc4eb0b1f6a5bb28aadae35116d2fb5fa31615463f8b1454e5518fa5eabdcd672b628d11b6b8ca8b164963e2c902bf12aa49c65f91fa8f3c4e8a2c7d575c6a25bd7755d2fad97fc113b58c9fd1d2f8f85f6da8ecfc9faae9fad91f62d7fb3)))) (k 3 3 0x11f56c44a8ae3))))
(br 103
(br 154
(br 146 (k 3 4 0x4fd7531d51) (br 97 (k 5 11 0xbf142529b42563eb7a7ebfa269b97ea315a50b1c389bb45) (br 160 (k 6 15 0x15e5f95bb11e43694663ce4b1a3ba514663aaf2d2f22a6cb455448f95f2beca5656f27cc931ca128c95abcbf2262aac6adc69459685ed16a261146639528b) (k 0 0 0x0))))
(br 84 (k 7 15 0x5146535495111c38bca29244d91e89a6e26dae5f9bc90946638345e86c39926292caa88c73794c6a92ada8931cca3cd92e991455d4ea4a9f447ce34b97e579465142397ea30ac3b96d36c30e29b9464ad37618908b6d75fd5e8b) (br 49 (k 5 10 0xb95e4c314237916928ab9bc531467d22d7a55caf25c735c8612267d568afa7ea32b5869b) (br 77 (br 168 (k 5 10 0x1464595e99574c3494294da51a8aabe044fd5eab8bc6191697) (br 182 (k 4 8 0xf944492af49929451b0cbf132b9) (br 196 (k 4 10 0x9d145486824ca4abd29452b0cbf2824ba4ab9) (br 203 (k 2 3 0x12b22c77) (k 7 15 0x7727d2b25d570beaf28c8b0ee5f97a399461bc2f5792e2b4bf3e8578bc3c9f532618c345decbda4225545495a1308c93e6ca1f52522d3a47d5b44a7bc10578bc3c9f53228d8645a4bb30a30deaf25c7da0932459864ac974fc2fabca322ebfa5))))) (k 3 6 0x18651af4a52bcb9)))))
(br 113 (k 8 15 0x1537f27288c4d6d4944d8830da95495493084715ad7152bf1459da728ea6b6713654a6b1f51852b0cc71524eafcee0bf2b4c79d95d4955e25d86e12f23893a4ecaf90aa4a8cd6fe385514d67b3f15e30dc24f5364e55222eafa3c5297c9f4bc22497a094a16d865aa4aafd589727ea327cc331c5aabcb25bd4757d3f17cbf946af14697c88e15b49caa551aed6c8894a2b49f2bd362bc9756ca54455215f3f56ca570ddc97a7e4b93e4bd8e2a57f23) (k 6 12 0xafad9729b15ee11565f8b52a4a52b44d91e438772d8a94bb0c295866495aa327c549c24dafd1213c9713651afd271f))))
(br 125
(br 142 (k 7 14 0x13315e5f8af294974c52371897b8c899e95b4f45fabe9b91c635d95f58d5b4cd3d27b574dd9f3515f5bd9e5d9c69b15e5f9861824ba62af2fdc63e576e113957a6e5195f4cd7709e5fd5d6f11647cdd9e4dd5b1565fccd3aa918e4aca9272f931c0bf7bad98f17578afbfade2bd454cc9b38c9130cbb9793d4cc359275b4957e2a4579524acac60be445b1d9ec5) (br 124 (k 8 15 0x2bd2f0bf30c9322d522e4c325c8b4d97a1c42a4979aa5a42a2495a54b7a6d5e4b449cd49b56b3c4ce4296a74205114c56d131449c458d5a5198e6a4d52d25f314d84b57e44d6d4970aec4fcbf149a8ac29095120561506b27092198979596dabb1765fa4c6497656b3e6a24299d9485254b19c2b6cd4b596c7c51e8a5b55911f3e8c658e6741283a11c438a27912c6a2ab3511264a94ae114a6195a63b466a19f635b491a6f4537622c5) (br 136 (k 7 15 0xea4ecfd6726e5154c629c661b4491a62c71378f9c7210bb134c55292e31d6331abea436d2bea3aae9bb5eadd159e2a71f988c54dc67a3f319fcd4908b6b3ca523f3111f98af270cfe6b5d12333eda48d3fa485da6b3f23d2333e6eadcf49a8aea43354a93195a2edd19e5fa8eb7a6e3162f2d) (br 150 (k 5 9 0x31d374ad172fab2a5e49a468b86ea6ca91bae148e8248e6b21) (br 152 (k 6 10 0x2f4c745c595230af2fecb356789bcd52571864d1525224a9a6e9fcd46eae69bcbe3e48d179ea6721) (k 7 15 0xe1152bc9c2325412fa64d4e3e5f56b3252371d1464923708e1b2a828bcf45454948ca2d049191c6798c44b8489a357a38c9d1c689a34c5639653844fd3670d06420c3708c34db8c2bcc370ab2a0b162f252725e89cd6ccf48eb28993d47ce30b2d559eb0a6e9e89eb3e3e4f49ea6d7633c7b25d8548dc76d246e1052b3cdd8fd1467c4e4335))))))
(br 139
(k 6 11 0x47541054afd3963cc495ca49d4b5514cc4ce7a4da6e4c53f5449fa4698cf4dd2b69ba566ea472d6293117e98cf44ba472d718b6aa27098b3d4ad3b11)
(br 124 (k 7 15 0x26d3398a562a66ecf18d2fa5aa83453751d9b95b4ce624da56c51526291a95a74bb15d28ea9d8caecc66abbab31f1c24acd151e6a1379aa7c45a3c3e9164456aaf0ca8eb2e568ad68b1cc362861cd49aca51d4491d4e84d93e51cd4505399a937a29f4a3ade6f15f3168a8ea6428c8f9a90228cad2be8ebbade9bb0d9e07725d13350ad14c6f9a86095b3561932cf08f22d739a9264eaae3f13) (br 136 (br 150 (k 4 8 0xcf3753d48ca9cc56f0e195d1c67a426ea6337) (br 142 (k 6 9 0x98a7a9acccad9359894a91936e326aaf95f27536cf0ab638a56893f56495d07024f5335068ac52b6bb) (br 110 (k 5 7 0x44c47cd74dd139ac8426d2b1775d9a8bb2764295) (br 154 (k 7 13 0xaf62a667194a5dd6c27a95b8d1fad95b5da5ca3abe5f9475463e58c9fad8c79ea6e2824598699c7d37a2a560c7a3abe9bd049bb0e26cf27a55d672cb5fae84dd9e71d94c5634a2b1abac7d3da08c72a586315a3310b2ac34130cd14cd5d8f8add055d346633f) (br 174 (k 4 4 0x4fc4eaa4e12a270a833d) (k 7 15 0x565310d15296ae1131959412d5a258ccf2ad3163b142d58e4dd1f2753f15abb70889a4698d044eb45365049faee36a629194a71986d114198a46679c689b1d8a33cb511f51e7ea98b92d692c523e89d4452a269d54d1463a421a37d5068b6d30aa48e19098e0cf275533f54c9b8a25fa26c72ee9fa4652c868b65)))))) (k 8 15 0x1515157a63b3c9899e891319a99e68a8e932be9d28ebb9a263b149aa76a3dbc3766a70d9c33c892757a68c7c27c96b0d1251d41499414d4af9619ad1ca3dbc1329b225615e9726089723ca361c7d376784d68eb7a6ecf15e67b053171c8468ada2357d51cc9a88c73458a375c214b5553e47d6cd524cadac6a9c7c6e99f6f12a639a3479aca4959a225f3163851541add7d31305775bd3718f2f7185e93e92a835f0c761cbd9e33ce1316531d)))))))
(br 153
(br 144
(br 131 (br 152 (k 4 6 0x2255ea8d347ccb4c29aa5caab3d) (br 177 (k 6 10 0x2fccf38c1d8a67196e8b15e6196f6b0b938e9a38ea691bec4b55d4f55511c6a98e864a5375baeca694daaaca6aa7b0b) (k 7 15 0x14d355654f55d08b5e4b59498711294abc46b0ab28548a4d1aaa7551a6929ae82e5613aaca44a52c118787155bcaca16a46b8d12a9ac25555394abc59ed2c3953aacfe6a22eb7d2d234dc9f972b55a67a59450dc655a3eb0cd5114dca8aaf2996db4a69aab2a7a91a5a2f4b514b4d14ba6d955d2532db6844abcbf47dc377))) (br 139 (k 4 7 0x26e934a496a46e32748f996f90bfa19970b) (br 124 (k 3 3 0x5dc749ea6f63) (k 8 15 0x4fc5aa2c6b1767193a37523c5b844f6ce62ce392a9261d518f9254b66f6d1c65453f54d6557d5d3753d8f8a3d955da4a6f632ceaba7e2cb6162ce3959652966f1d1469295f495316b93d65d2565865cfd5f33cb7b5c3fafcc7a7e6babe8657d87157b0a52c5c745f996e10d53768e9fcc6570b2a64e9c66ad872bd514b6da2c2bb33ce3276c613b434f5378e892935556c2810dd556c29d098cfcaf57ec2ab2e4a6aaa92dbcb7e2e16fb))))
(br 131
(br 143 (k 2 3 0x14353d6f) (k 6 15 0xd19a9f22daa4cd4c58bca52b2de2fe6eb0a8a0ab4acd429eab30cb722e7ed111657c5c586b32b6289d5751794894cd52b6782556d56e9f3545dc658494ac34f5b4f92fd7711))
(br 125 (k 7 15 0xc73e4cf2fca989d514c732c9333df233cdd95d3ca9a8b7704999e46a874f7cdbc54e9e98a5692d1ca9cdc2bcbf496867088753c6f2ac255564e97caf32cbf48cdd6294631d77204c52c3353857631c8b2bcbb2fd9f3f) (br 157 (k 0 0 0x0) (br 136 (br 154 (k 4 6 0xdd18e932eccf38c33e9f2b) (br 93 (k 3 4 0x1973f27e67cdcf9) (br 103 (k 3 4 0x4dd532b15257a56f9) (br 113 (k 5 8 0x12b45c57e568b92bad9ec5597e4e95e5f2de57a5d23) (k 7 15 0x2626e92f2b2de9bbe4b7c5c1f242aad5bb292a50d4f56d3d3e553a28d192a747ca6e2fe568b87cabc8b28d3a6118e7ca2e2dca32b4bf4e9ac549f24e9d4b7ac2a2a6e2b73f3e5174ad3a7f287290de3f95e256a92549fb1c20e565fb4457c5cf626f3f534950bf9fb445f9164799657c5cbe919bac5))))) (k 3 4 0x2ac934a49d))))))
(br 156
(br 150 (k 7 14 0x19e9e95f2a467cd65e38e2f0d494c548c2a4b52dd3550c292874f4d5b1a8e1a5d5495dc7cfb47423e3e67a2e9b8e32eccf15e5db163a47cd14d52345e521f29496b811799ab0aae96aaad85513461b0718a67a3e15f17156c705d5ab46524a4dd33d1f86a4b13) (br 133 (k 7 14 0x45d6d38ede92b1e9f57ccf12bafade6786bd7ccfa5a5caf96d2e513b1aaea3296a194352ebe958a196f839f62a57f4b8b97ba388397ea1a631754ca5d7d3b51ec62869da2f6d129a698283c4c67ae6aeaf11f7d89f5aa4a45aec4750614b5ae868fcd5551c694d350db6857c5d2b504fb5c8afd8d3b4c51d2ed973f) (k 7 15 0x2a55f1769fc7c8fcac5d8cf2869aaed2b618dea5864a6ae347c4a53545a7ebb5a92947da3070c352cd183a471d3e4579c65d8af2ed9e8fbec1655567a9d8396d475f63eca331dc64fe3f1718e31eded78c7c78931fc9d57892b849b22f3526aaf71a8e25659ede83abca331d6367a3f13)))
(br 159
(br 144
(br 133
(br 160
(k 5 10 0x5146b055ac6e32fece2cf93aa95532eff0d14da2a3a9dcac51eca51d53a2a6b1f)
(br 104 (br 69 (k 4 8 0x58d1d9a94a88aac9b2c6b7) (br 57 (k 4 7 0x1965aaace327c65a3eb5adc7196ea3) (br 51 (k 4 10 0x7ddb4e320c9532c9b27cb723ea3) (br 39 (k 3 5 0x32c8727cb710ea3) (br 33 (k 4 7 0xfeb190eab2d451adccb) (k 5 15 0xfb2f4711f76d12c531ac9520ce3156cb27cb193a9b156b70e3389074192aa3)))))) (br 139 (k 5 9 0xbbae471254839c64daaccfa3a4db2c295564e9aa949ba58c9b51afc2268698a7a5f9f6af) (k 8 15 0x60a973d4c49eada4c5764c54558d6f07296af9c7674ad1f0d52967ab696952d31b28a5cf5298ea8a5c5651c26b51eaa474a3d57469909b5b9c2bb90e5791d515552aaa2992e14ce1c5ca1a5968a2e37d4a545bc95e51579c0aee25d8951c8fa876b22dbfb1a76116713749570886a537d534a6d8d5f554e14ef4626d9f21caf5dd3b1bae1c3ad455e868fac22d2b0adb5350d4b98871d0d5347d61b1a762226496b912fa38d925adb4bf16ab932e8a2865fac6b096398cd6aa2a244cd4c9445ba17e294e15150226d176d182dd0fecb9e83e96a9726a52e269afb))))
(br 139
(k 6 11 0x7cdb51d14d354fe4ec7c47eda98d444493b291466197354d56b58ab12e63b0c9b366a35dca9a873129aa1a6b637d996e3)
(br 136
(k 6 15 0x54cab8fa46bb4a49d0b0acadf9a33d918a1aa2bb61e0ea38b2dcd6159d8327a92d4d438f8a19169bb0ea0c8d1f67a5345246d720e5353527b458fa8e91a5235d2367945345414ed8c67861cf5771d)
(br 125 (k 5 9 0xa2cd54d578976194b58d46e313d5166a97aa2bb151a2ad6a6aa71f) (br 124 (k 4 5 0x98ac71f1325156a4a4ab61aec4cb0e9d) (br 142 (k 5 12 0x991bd23344a18b3ac6a6dad434d54b83b8c26aa1cf60e41d86a0aecb2a826aca4cf) (br 131 (k 7 12 0x54c379032928a2ed4bb1d1ca597a54cd458d45bda3e347434c4d1d8d76cda56c313aa58ab52dc6d116d35563514b696563551a2cd44d54557d4c55d1dc62a696db53158e3e57d5128b4d13d6351fb687d32663355ddac5352954dc64eaa238e8a515358fa6387) (br 149 (k 5 8 0x1c6a8a528fb84a89c68fa533b028d44c9384a52becb45) (br 151 (k 4 6 0xa5a86e31c6a1aec70a872928b47) (br 87 (k 0 0 0x0) (k 6 15 0x5fdc69499f4127a5b53b7199f6b3443556ba8ace92ac6b0a8a3456b496a64ec5b4e14ee4a6ad4d45526822d6d5b26c1af6a9b84b0ced452f670d8e8e594d594a871f2a694a4737)))))))))))
(br 136
(br 103 (k 4 8 0x4ea1a63a6f2b28c54c8d35) (br 93 (k 5 10 0xa7af2ae9165a9f250e1a28b5b28b2951d1d9ac1c4967a94a8f23) (k 6 15 0x215454944ad2520e91d85854f491a0fa13f95e1fef209bd94f66ecad2341f0645c9e90254c1d23b7b1415f0745c9bcad8b5b13d83a6292a574718a2c657916c583a4729)))
(br 125 (k 3 4 0x23e92a6b17) (br 131 (k 7 11 0x13a98c7c5d8f9344c098317ada869dca44cb425163e718b4e058a9491f38cf952529608c538d29525a298c746aa92aca524e9c64f51f3e529c08acd6d6f5949d1029a96ea1ca49ac7d3db08e34a5a30d) (br 142 (k 0 0 0x0) (br 134 (br 103 (k 5 8 0x1594a48fa4695d8491a56510fe26b1f5198fa130391136ada9e177452a63e57e5741) (br 93 (br 155 (k 0 0 0x0) (k 5 15 0x14729ee31495d6f6b4a8a5bb4a51712a1a6a505252454570c7caf4ec9aafe496872f)) (k 7 14 0xe15e470b45612769ba5f29253470a0acb6156449a2922518b6a6b6b28e45ec77b13d659164daf7231639a96e70961b6d6d4328a70a872b3f83f8e692a6d2b16a8b0d656a8d131f196a99122bcc7ada965aca4d8c5593e6b92e5198f5b53e2e9d8cb27c671cc5a99256a5ca3146898f8e150e5631ccb2fe46e3))) (k 3 7 0xb6af670c7d292d555)))))))
(br 162
(br 144 (br 99 (k 5 6 0x26ea3c8d4d1317186b3ed2b67c4c2ee464ad9f0d) (br 93 (k 7 15 0x2831f283230a3abf6b4c89b1f499ae8675444aa2d795756a23e9b61c1cb5aba61a831d16a45986f92caa8a7a4f6469b97b58e3efb1512dc254b92fedf4352e0eafaa6a39969b88b275991f69bd8e3f11177bd936b1963304af5be8e47ea6282a6c7d675853d49676304aead65a9f763a185ad0d414eeae1dc4fafe970b) (br 87 (br 133 (k 5 10 0x4ed4b0d7505825292b67a9b57182a6d1d3114b459f64c8bf2e56b07) (k 6 15 0x256cf29b2917971aca33e8ea892f55d435452b51cfe9e8cf9493b070834ad9e4ea3a9ebe44eacaa8a5689a7afb19e71c3441e86a9a8f11)) (k 7 14 0x5fe5691a7c91dbd5f33d2f2169d9374ed2345ad6619f633d0bab91f4dd234ecfb1f685d5f2647c9dd1d23c39474ed23bd8cf42c89a7691a0e7d94741e1763b7a8c7191328d0767a5241cc15bd5f33cbf85885946770edcb1821ddec689969f4acfe48d5f1233ed319ab8ccf4a4af8ee67c2d174b)))) (br 136 (k 6 13 0xa7a87133ed4704faa3075d98f371765785f996bb38d3d91a961dcc7a38cf9b8cf89c34a384d9964aaee469bbe553) (k 7 15 0x4d97f234dd760e1639772325dc626b6122695d055167c342be6a97ca4264c91415d4994b8a258cbe6e99ebb86c7cb293a67a3e94a571d12f5dbe48fbec47d65b0ad2bc91f5e692949a20954c9a3592a2a5cd61a04fa6c77a8a6260aed1d4a4cf7ca5707)))
(br 165
(br 144 (br 133 (k 7 15 0xd7053226ce71e7d0745c3f93f6f054a7dae3fa0f5f33cb9a8e38d7350cbf3187dcf60eaf8732aea616b075bd5f4f8fb44d078babc16e895845bb4626b9889284ab17c4f9fca657d1733cd63b867d9dc61c6af274b77d8b6abccf19eaf9ab311bb3d83a2c89a8eafa2e3b8cf57ece4f531839076cce35f8af7da8c5beceaf9317d87755e864d5474c60ebb) (br 139 (k 5 8 0x1c54ab2a4b6d474e118f26aa1abe264dd432fe2329) (br 137 (br 103 (k 4 7 0xa1d9d5f2645cc9457946c32c29babefb) (k 6 15 0xaadfc95e3d432bc2bc8f49d9c70a6b6f1833705755f6794aca1636c5799aa4660a9367b785fef2b7cd5318397f5be6ee30935bc4f95eb7b8ece83d44b79355782c65b2ae6a95aa2af5bdc64ed1d5f)) (k 6 14 0x50e1b6751c21b2938dc267cad31252b7abf1d1c66bced3728f2f3e49bbec4cad6459f62bc5791eb392ea9dbca99ae3bcbdc6544a8cd4632dd475d89ea5ac3a3a991bd6b15e4591e5fbed9f07)))) (br 139 (k 5 10 0xb69fce12924dd1332dc244d4f4466b292a42a7134f52b2fcfb41d5e3ed8ec5) (k 7 15 0x314cfac8cf56ce3a7a632b0a3ca4e32ee4648e769b8e3376570d1474ed3d86a6e9599ef92a653e56fb0e395ade91c7468949a18c72769e9b8af09727ca3ada6260d7d6f24660d3d3771855cd52b152af31d8a18e489352a5474f5bd534dd9f13064c351348d11718a8c345aaba9ac451d5d99e95911305514ad5d3458b07)))
(br 168
(br 144 (br 99 (br 139 (k 3 7 0x7d99689a5ee33e529) (k 5 15 0x58d7762d3b4ae82c3ad668c8cf94c4fb2465bcaf29b7f718fb4ed2b67c4d2f)) (br 93 (k 6 15 0x216b1c7d3157d470994363eafced574dcbbac7234bca1aae5cbecf914722d234bd37b1947ab8f922ede51d37bba63070b5295654d6c6594a5496db11) (br 87 (k 6 14 0x50d174bd2b4ed312531328e8ba7697d8c85a2e89a1a45d4645d3b4bec7b72569da268ba5fab1139da2e97e7c95a5e4bd2b8389ad5e168be1ca1a8e95a7697deca3a768ba5f6f) (k 7 15 0x11720ea3a577f226bbdbd5f33d2f23e679474ecfe42d3b3ecce66d0b48cfb4b84f8df7f2fd5f33eae51d234dd3b17eaf99f57db98f57ccf1478fabec799e6728e91a767f2fe5fabe67d5f5622f531f667cdd234ecbf97eaf99f57c991f51d3b48f0e135abc5d1f48d474eef6156b59f685d8d3bb7a4aa3)))) (br 93 (k 6 12 0x94956f915b2fe9e104995244ca936f8fa769b95e26e8b27c7783c34fb0b5315354dc8b838c73164711) (br 99 (k 5 7 0x19e33e531312e6792b91c44f92520f75b25c5ec8dc64ad9f0d) (k 6 15 0x22e97ca54713ee333c2b71f86a8e9ba76436464362e8392345df27d867cd4b58888ba26889f32951d3d33eaea31134ace186a5e7d93551d2b3e62292845ca454b162eaf))))
(br 171
(br 144
(br 93 (k 5 11 0x5056b16aa3ad69ba47074bc5aa4645be49bbecb9a6ea9a8e70a47110b3bee869d9170b) (br 99 (k 4 8 0x86a232916f17caf89a1a88b8c7d9f2cf) (br 81 (k 5 9 0x1233e6772924d471078ba764f8fb5797ee3226a3c2ccf) (br 69 (k 4 8 0x91dbd0b38d5f33d2f10b958fb44e7697a2eaf) (k 7 15 0xe333f0b13a4fdbc4ae175f33d2f28e2b9173ed26294931269b15c6115327d2b35d3641a261651d6b2870b3ed3b4ad2f25b1327a9ac444ba0f0d7187d93231c2d2f67abc3ecc351d9e9785760d4722e979f69328e9da82528b550517448c1268ae22e893089b49c2c85ad67da5689a7697b8c9da8e97b3d5e7312b94a8e71a166791351c6321686a0e57f3e5fa272b4bc85c5d5e7f)))))
(br 137 (k 5 9 0x26f1109786aa6a4a2e45cc1578975352363ca44a62e9596556d232258ec5) (br 139 (k 4 7 0x1111f283997291074c4c15189f4c52ee320ec5) (br 142 (k 4 7 0x95ade91b3c67c1c83b1529) (br 136 (k 5 12 0x86a62a6a6a6884f9f2bba79162ee6f07070adb438698b2354c679c633d8e4592f2b) (br 125 (k 0 0 0x0) (k 6 15 0x8ba79a335097adaa66e99e53ca7b22a0b6b4991923a3a8648cdd25ecf9da6e09aced7b2a543a7af2aed84713460e33e570d1072ee1a9599ef9)))))))
(br 99
(br 150 (br 137 (k 5 11 0x86a42e35dd2302da56e344d6c1465b1aeb691ca448dc69b97c974c41cca32567dded63a7a5ecf) (br 136 (k 4 7 0x4352145d37123a39479892e67a7b2b) (br 125 (k 2 2 0x2a4c5) (k 6 15 0x1290b0b84d1486aa42ac694897d6d6b51d430f73b1132b17c971754f6debdc8dc617e71cbd375d9214dd2b67c351d)))) (k 5 8 0xb1c8cf94acfb28e67c4c7195e9ec5c71a8e3ed5f4bd9f87))
(br 93
(br 144
(br 189 (k 6 12 0x153504a4cbc47ec74723f3b48c264b5a195f0b5a3c7d2f48ec707107a1a7697abe65c745a91661be4a1a6aafa5e8fbecb79638fabe58e8e51d4191c44a9a52a092541e8e15e60afc4732e770b) (br 201 (k 5 9 0x2c71f2769ba465bc34f93eca3a6b0728e5be770b) (br 207 (k 5 8 0x47d5f1c29196f0d3e4a9abe91bec8fa6e4c523a3a6b0728eaf8cb2fe770b) (br 133 (k 5 12 0x4ec9f0afced47aead654c8399d6aa08b7d0d537dd8c7db0483a76af161435295bd3b5063e8b) (k 6 15 0xa1aa6a4cbc50c63e872fb1d1d3b4dcb748cb39161474754daead6555865ad0c9ba5f5f2469badec7071865a916f926e8fa5e9abec50e0ea3aa654d6b4dd4326e57e6b638fa4711)))))
(br 136 (k 5 10 0x1fcb5a1a7b0d0a39225198b7ba7a3b354dc58e1b23) (br 125 (k 1 1 0xf9) (br 142 (k 2 2 0xf911735) (br 124 (k 5 8 0x4bd5b23f471225ad3ca78fe489415ad0d3b30255a5260a630708b53cb58693b23) (k 7 15 0x48cac8a0d4d4f51c978feb1d0cb1c8d3741ed24d4b73854626a911c5415a8a79ba9b1dcbf153a0922b0b0222c994b89732eb66ec7c3fa86cf4ec51d6f5ad638f94997afea197e71c8c185352dc7f28cb512e91b08e2244b7c0c1ef70d))))))
(br 177 (br 75 (k 5 11 0xcf42cfb41d5b20e61d1c90a0f2f216adc5c4351156e3ea99f6838fb859538ba46a3) (k 8 15 0x19f7b97a770d44457c7dbd933133ecb4c5c7c912629c6b513741e52a38535135b62d6b3ecab8f91f51d3d499131832941ca94344f91e6495f117189a91b5b5ac57aa69b4ed9ea323ea3a5226cfb4edc622eab4994728e9ea531f1c64d9f6bfadf3b13b5fd7c9f858c367888b8d2944d0b57c5a98689ad65594185d1c7dcec71a0e7ccbc42e8697c5d5f2113d8f8fb9ba8e9d883d1d171f73748d3b9088398d8f20e9f094a5f4390c5d5e7f2469d8b74493a498fb48e7a12189abe8ba1a83d4c83a274f20f377199e8592938d071fd3d33d212272f4ed5e8b)) (k 7 13 0x2a645a270d494f917b1d3eca7aa711086decb5a190d2d65ea3917072223f9c254e522d58b1713b2755f0d4d9d9eb9d4ca9d1c9d95645a8e96b8e2631f432774785867cd44d5c667a5285d0c89d1e0e38d1d19f3b1c2fb3e52951e5e13b3d44d494bd0b24e2f21)))))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact use [(115, true), (122, false), (116, true), (117, false), (118, false), (129, false), (132, false), (108, false), (105, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 106 = 0 := hmem (106, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, true), (117, false), (118, false), (129, false), (132, false), (108, false), (105, false), (102, true), (135, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 103 = 0 := hmem (103, 0) (by decide)
        simp [hcell]
      · have hcell : c 136 = 0 := hmem (136, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, true), (117, false), (118, false), (129, false), (132, false), (108, false), (105, false), (102, true), (135, false)] hsym ((closedAll).2).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 103 = 0 := hmem (103, 0) (by decide)
        simp [hcell]
      · have hcell : c 136 = 1 := hmem (136, 1) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2.main
