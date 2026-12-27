import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H1.R1.H4` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4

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
    ClosedState 116 238 (0x1000180000000000000000000000000000, 0x4204600000400000000000000000000000) ∧
    ClosedState 116 238 (0x181000000000000000000000000000, 0x1204600000000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 130
(br 104
(br 90
(br 147 (k 5 10 0x58dc45d2353f444468fa99cd4ad1b32d18e9fac33d) (br 141 (k 6 9 0xa5224c14fc469335bc9fd2e7a4fd5a850bbcf48d5290b9f9453ed13609cc4d5c6998469c42f53a5c4695aa9) (br 137 (k 3 4 0x14b43c71cb52f) (br 136 (k 4 7 0x11e55a6e63a5b3325b0f) (br 150 (k 4 6 0x1814dd59524599829fc3d35) (br 146 (k 6 15 0x544a9a6e638a527c9b25c591a471224851e8e34dcc726cf45a67a9f9742ceda9fad2d6b3a9aa92525691534dca234913999ea3499a7e5196f54da6638a7a6e9fccce628643ccd2f4d) (k 0 0 0x0)))))))
(br 105
(k 6 10 0xe6639564d9ae8dac4a38cb12eab2066622499b0636a70ab15c7346d4e2cec331d1e49cb76b936d92a6558b0add5b47a370b)
(br 108
(br 66 (k 5 9 0x369361751abea943692eb109758a9c53a8ac112725e4a8c8839e946b3) (br 62 (k 4 8 0x93a26a514ab12449531c7b) (br 74 (k 4 9 0x2354a4d94650b0cab146558dac709f4b94ab1) (br 58 (k 3 4 0x14924f4d051509628d) (k 7 15 0x5987a1694244cf420449164a12256e678831aca129d8261c741ccb091eb729cab529426788ea5a89ac27320489aac9ea3b1b6089f2dc772848f638a525d628d089b05565094e1a4a1224478d2912ac8db054a5d1662e95660962294b13051a6512726d4a50912589375b8b729d82639666d)))))
(br 99 (k 7 15 0x2fc5354736aca49d47596624b966ad849a34ada8ac410e8d1f56260cf44b9521526f0a91ccd48124d1a4d4812a854ab4ca2a4ba2a4b1152ad368ad3a84bab4a93e8a3234912a4b36ab3c46d526193f5b9662a4b73e96f25aa925d5ae3) (br 81 (br 96 (k 4 7 0x17e5995a4ac2c8997e52b3ca7) (k 5 15 0x49d191314fd494d51a6a92b6d5f493d7444d0b98a3293d3489a4f2d0a5215625f9f499c74ad)) (br 75 (k 4 8 0x14e4fa346acb51d1f4ad0a5284ad6794ec1) (k 7 15 0x4bcb68faa695a96a5e2dd45595678eccc4ce3b3f25a9fa7699a5e8ec3c33d339baa66ac9c4cca76195a235631b09b8cb399571d4d53144d1943d1b85893a1e8da94892a43f8922b90a878cea121ead6785fa5e3fa5b3344c3f83fcf46d4749539c6d0f53b045396e569665f881475a1266aee35652258291)))))))
(br 99
(br 154
(br 108 (k 4 9 0x2f3a1624815255146a84b9) (k 7 15 0x5f996234ea444810f42ccc33aaa4915694f2a3132fd3d5a91332c2d4ad4c6269e9967560889a9ead2fcc1308a797e9ead453e266597ec135865aa47d2d52715151548a94a82cd1aa950899c553744c44e2a4bc6d5a2a271285415ab8c0b350cf56a3ed2f4dcbf2cd5abb1425c85c84548e44bd93e3f0b954876b7a5a8d5688dc4d82cf))
(br 174
(br 106 (k 3 6 0x8f152a891ab332cbf) (k 8 15 0xa10c63f96eb13045bae45caa4a4919aa80a4e46a4dd2f4b6da2e5119e86792eb192a342356260893a228d2dcd35c93408245205624c8b154972122b12e4a94e9542b68d2dcd35c8bf32d82275525d0d91fc5593aa28c9522848128e49902b1364599064097ec12e511469a6651c621d3a38cb32fccb588b36c8b32fccb609b419e812653a17e65c54cf589b21628d5c9f428f272351934db25d896a7713525198a8a9465c695))
(br 159 (k 6 13 0x12f43c99a5f15166972b6455314edf61fd6f4e66f5f1764e91b71966a7827667154b53946df69baa4234ad4f63646e2259a1e98a2a97d449ba9e87adc28ead585314f5f64f66e0d6b366c7b3ee9f27) (br 164 (br 105 (k 2 3 0x97d3d1b) (k 7 15 0xcf2cd3122697a5c53e6689a3b1529e8aa8e99a5e8da3a4cd655e4b114f32d5599a3696a3b15b68cf2c4b325d314574a2677bcbaa44ee369b94f32e1e97d7c27a56c552d496668ea1e89a6eb726244cb744515569374e531be8ad3667b51)) (br 184 (k 6 12 0x2ed5b8ca2292a3b3344d0f1965dafaa3cbc9ca3aaaa8a89a5e92a6f1b16a4693751d5a88ab22b48aa6288a371a635194e897a8a9ba74989c6adbe898dac98c469b53) (br 189 (k 6 14 0x8c96330eb6a7cbccb4751143c469523d9c71b0cf56e66fb25e8da7713166a6c949da36999c63655b38ccf8992f43d1b9e8a3ccd2d44df624eb356e4b53) (br 194 (k 5 9 0x89a62a9059cbd334e92b1934c3066689adc4c55244d4f939598c9a753) (br 199 (k 6 14 0x8b7dad6ad9965dccc5dcbc97c4c89c3c3ec8f254e344e2a4bc6c589b2679c64dd2f43d1b54897a4a9bdb49d5f53d536324cd0f46ebe46cbb32e4e2b4a9a89a753) (k 8 15 0x2355f28e49c6489adcd328e88d4c354c12b6324cc92a6f1b43ebe5b9a649cbeab31922246d7cd3a9a0451d598cabe4cd254c53744d6e698e326f2757d1934ea6951332ee324cd377d8a6cecfb89a1e8892f4ed378d9158e88d445591f45dab49d0ad8ca6e98df49bcb54da99374648da5e879119ba2698d9f6e43c5dd1c6f2049bdf51122687a228e915305378dd9f5a177472048ddac5dd649bc449ba2687a5e44d378dd9f46a915553497aa6da4f6be29ba1236b1d1d7d8c93344d6e69937137b6aa55f26f2715a626fb1934ea799)))))))))
(br 89
(br 154
(k 5 10 0x2bca329c36a5ad9127519165d95e5352d6c82451aaf2eca95cb3ce3176cb)
(br 164 (k 5 10 0x24b0b217374c485c55114b45d9532f15e4b946b1c4c2359e5b9970f) (br 174 (k 6 12 0x12724e972162764eaf12758d9e60a8c6c9aabb13d67c3c42c8d2a59e5b97e2dd82619c62c5416a9af3f) (br 179 (k 5 9 0x58c9da6f4b27260c3c2a55150e5e9d9f69ba173f) (br 184 (k 6 12 0x272a1c9d314945464ea5cdc2ee8e2eccb52cbd0f19e2b51d5d96e5a9c62bd7e619826b90f4bdb33f) (br 189 (k 6 8 0xaf58c4965e85aeca310b89a4aa1c9c5c9767198267c3c93a7697a1649d2f7d8d9224d52c4e32ee4b3f) (br 194 (k 5 9 0x1434eada56a5b2743c52cbc3ed0b6c9272b59e4c5aa19f27445af3f) (br 199 (k 6 9 0x2e665a87270cb93d3cb1a972f15193cdc679830f1828e8b5304da19f272dd4342d0249cb742d2a33cbf304c338d533f) (k 7 15 0x43ca31aaaf30415f275b519678ad38cd95d982658d9272bb3067e81085a32d96096e5d9c6618bb6a996951274dd0f4fd9e5c96a5b9c65f98660996a90d732d4393a6e24f472965e3061e09d9396e85b64bf24ecf162d535e7f99)))))))))
(br 84
(br 159 (k 6 10 0x17ebfacea78ee46d2d455f617f1b42cfb49e6ecf20c8589cd24cf4d44dd6c2b5866acde3696a1ee3) (br 78 (k 0 0 0x0) (br 169 (k 5 12 0x22b6d5357d4b426d132ed9e559725a982262a0b3d8642d7945551659c735) (br 174 (k 5 13 0x2f6cf8da8a5da1f2f4dd114752d454685118a8cf308a5236a335) (br 179 (k 4 6 0x1334dd2f46c8ac7444513679436991544d9735) (br 184 (k 5 10 0x8dac565544ad14799a268da7315474468a52b440a355122d9e60943699155459735) (br 189 (k 5 10 0x538e25cb3c67a4f133054324ea8b2cd30d3355513d91d4b62a25e8ea5aad1f4a89628d6794b49) (k 7 15 0x266cf49ccb34c8d94699a1e69d24878cf2d4bb2dcbf30cd332cc611a3bb3cc134ccb9ae8c6087d659a623acb33cc334e928b19e7197e33d826591b6aa7c2b4bb67a5e33d725a96e4cd7e46d1d4bd86475964751b698a695a28471c88a5889279894da8b3c53b04d329a4c4faa8b2e6b8f0cb5588eb2d655ca36236c37194d47444e3647972ad22d9e475ab85))))))))
(br 154 (br 69 (k 6 11 0x254b70fa9691a34d3eb513720dae44a9e46d4e65a264dd1b4cd2ac109ba7ad74cd825b9865d9c6ad) (br 64 (k 5 10 0xbf469963a94a234cb4b52ac12844688d4aae419e69a7d5e4886ba7cd3608792456e5f976ad) (br 59 (k 4 6 0xb94ab64d322a455334ab04ad) (br 54 (k 5 7 0x2dc509a634d3eb518667ab4bf0899cd3e364699b29f8da8ac1) (br 49 (k 5 8 0x8da8ac12e47d1826997eb50b929d825f8b72fdc669ab485a2a7185d2352d6c8a76999695) (k 8 15 0x294b724cad1f4445416c9ae719975308d4b5b2569826bcfc5c99e5f97622a5d994679ccb92ad824651145447c9c46c6d2d6c86bc6d5f53d3b49d43699969f0b96c8af28cbb29d82364c16b931698c165852a62b925abb1156b94e89b04bf1723e95acf0d78da7693a86d332d3e3b182574adb38c14c6a63067e2ecbf3042bca356b3ca1b4ccb4f91433d825d8856c9a66585bc2ca691a96b64e334c60b2d2a4f11569996719b22d4214652e4891d4b59ea5ac10d36096a71ab53e59)))))) (k 6 12 0x2bd112aca51c64daecb52dc57976cf2fc93a9e5ba865fb042fcde136bb2d4bfac84daecbf40b542b2afcf5514564ed7))))))
(br 102
(br 79
(br 158
(br 154 (k 7 14 0x4448e8b3cfe422ad698aa4a2aea5a7f1d9bc2c658bf524cb7191e1fcab32d8e5c93f5bcc734e6f170c14c6b656c83a8aa6a49672ac6bd6c8f38e96216c5b5c8f38f3620cb9aa87197f57a086bb16b1d6c70cfe6f1b2d24797226ed72ee3663c9c2d4b92bc5cd2dc6448ab5d99f07) (br 104 (k 5 11 0xad17e699b27195a5ba9452915250f65292eb52b285) (br 99 (k 4 7 0x384b72345aa2a6911b5b1fcab) (br 139 (k 5 11 0xea5adb44da628d8bf304709644d1b63b5b1c67b9b34927eb7a3669cdc5597ecb16ab9) (k 7 15 0x444c14c4b7a37851c66d181304e1455556663a115c0b431dac91549622812869f94323ce3878cb26c8f35e4e35e362ab1d505119b93783c8438d1b5bcb98e9552d66e92a6252d0f50d3b46d074de43672b2a0d744953785a1e19f214560e8dd4c9391d26e93d367f49)))))
(br 138
(br 139 (k 5 14 0x14b88b22b8aa265983351833949d2d2da4d6922692a65a17312744c5aa71aa707) (br 99 (k 4 7 0x53e6b134c53f26292a271b22727) (k 7 15 0x49d2d44531123356ce59ca8dfd3b46e260c1a5aa2a6c4d3baf871c6d6f2acf7356ae524cb93857a4f13a782aeaf1b42d4f49e621574b55e0f3505aaf651a9f358986acd64e8da4a83d4ca48e356d258da9e7ba4e858519b30b3dd2798856e22b69832d4e5530d554eb6b3cd46ccc60f3f)))
(br 103
(br 99 (k 4 5 0x20c469523fb8c9da4e8d8d713) (br 159 (k 5 8 0x10f49c93a173726f4f1279aa5b3129e9b946529765fa9325) (br 144 (k 4 11 0x4dae4e341ca3172a4a0ea94dca5304bb216bf) (br 154 (br 96 (k 3 4 0x48d1b1ccb9) (k 6 15 0xa1224a50c24288a2ea3a52a22505114c50250a0ead098b551d444755694aa91378da4e4bae44de367bafc5fa0ebb)) (k 3 4 0x2628eb552d)))))
(br 133 (k 7 13 0x2d565556829da63214fc1d6aab292a5a8ba52ab2a0c5c2e56f38d378b93f4dd4f8884b95e5dd0d5544e4244d4f5bc29ea5cc53f40cde4e56d3f1c65f8af51a43318dcd4485175cb1643dc6b09175a452983350ad9aaab3f9bc745a96e1c6a51c6891c69714b4d1eea78b946e4f319a93150d0f49e4325) (br 123 (k 7 15 0x5d96b3559cd14fc26c3e4d4d5264c20d6bf2d4d3304b7469732325a3453f4b6471107f2a4d39bc7471ace9285f59c77a1c3c4c57e71935a1c5c16a60976d34fe6f271c68b9a2117234c55b638c14955713) (br 113 (k 8 14 0x26f1748c91a6321143909374ed3153e269c8cb2fcaba8c65916c78b8afd6d1755d3711757eb6c6aa33126f3f8d9692a261102b9236a58fe4b8d64d9168d91cd49ba869fa829ca1e2948d4464648d414d49aa93134ee42444b6a87656358314b5198d343d911a191198a6e9d8971ed318989dabcbb2d45ad9583838812351191cb49ca428ba9656d3f8da761fc8d4d646a78a3294ab27ea59169dabc90a6abb8388d0fea5d0ce19bc7453e6a9098e4861e5367e9d89090f354ed0f8d898cd5594ee6e4c5113464725) (br 108 (k 6 15 0x92c6d3b48c1365d91c4d97e1e1ec9b93a2f432868bd9c8b9dc6a9574f23c4c64e919258db5c3f9765591a4ed4b22cbb5bcdc56d5e4b51d5b97707) (k 4 8 0xa6a6acb26cbf41d1b23626c7f879238398f5b))))))))
(br 104
(br 142
(br 108 (k 5 8 0x2e94aad2864b93612ea550a0e51b0c11f372ad4ab7) (br 113 (k 6 11 0x14a11a952958292a8c9b0a1a1a162866a4fca325d0f56aac4987f25d56cb0972668f5293625d4b5595ac315ac7) (br 133 (k 5 11 0x7755cdd4f3ecd728c9b060c3d3f55b2c9f96f5866649636bf13f9b8a530556b7) (br 153 (k 6 15 0x5e5254f565102c288a4a84dd5293b2c8f28cbf52a4a9d0c14998463a36b09ac5292f499d4b098e9b875255252953a7f09d5f9825b98689) (k 3 4 0x1d44529525)))))
(br 112
(k 6 14 0x8d956bf1fc24d0711ea55a91254889a1eb5558ad2a5866583aa7ea921ca1204c328d8ee30a96194a5a97e23d6e2a58ef70ab2165a9e94a5195a9d11b5f95234cbf5a95b0b)
(br 136
(k 7 14 0x16f31c5f0bf4f2fd1b04b94ab5558ab20447936a52b56e12a4ba26ab28c8f2b58e2549aa94a32dd86d90cb2fd1ea98a92b66e2a4a163bdc2944daad5a638529365595a7f17c55a3d86e31a55f45697e71cd66293a369091b4c67a14ab72d4bf92c2c3a92a839075f93d2054a5495a9d)
(br 64
(br 184 (k 4 7 0x38d4a268a5448a548cb76ccd49d) (br 154 (k 6 15 0x11b01eafa46a94a16198e6b9461129ea8cad6084bc5d2d44d56e30a36085d5697f0b08b6191e5b9264d97e638b731d5a31cad50bdc1cd4a91891a956ed9) (k 4 7 0x4dd2746ca9c955d4e549)))
(br 70
(br 154 (br 190 (k 5 9 0x26290b8d3d3dcd90fa9ee842acc331dc64f47918555285b3891b371) (br 218 (k 5 9 0x30cb72acc71ae5b98e55dbc6198e5ba0f3f16e6c9ee8f4bc7ba16bf) (br 158 (k 3 5 0x7b9b3891a595) (k 6 15 0x1466b9425298261956e314a0d23ca55495a96ed918e5b97ef742c2ca6ca56e2c48142252a1d06944aa26c8ea351c67ba1725)))) (br 184 (k 4 8 0xb093731dee157254c5c68593a4c5b34d) (k 6 15 0x4847193b2524228e4994aa3146a922692aac2254a37b0c5498650946c7718bf31cb726dee2dc5b98f2745d236c8ab2dcbf858a54953b4d1214bd232eba1a6a5b7d)))
(br 58 (k 7 14 0x28c5d2116a1e8a91f41c459be89216ad4559e45ad54724fc4292a548a4528f44d82d2c88238ad45496a79c48528a416ad45a8f479348b7254c714ac1216719b2ab2a455a5fb528cd44991e4d92a569826188f5b8e342d1355849d864da6285a2691b8c3662e97a26ab5293b4d) (br 154 (k 6 15 0x46c285865a96ed909555a6e8dc2cf708f5a8939a45d0b4952a5691243492ab48f57d0aa4da85860d2b52b54627e5092a51c5d3144d56e3) (br 166 (k 6 13 0x1ef374f55342cd90693f8939e9b2ab0c32a4b5304cb938a949e6698a2614655ad4c392a46e31255f9829d) (br 184 (k 3 4 0x19655b8c9d) (k 7 15 0x1564952371ac251069cde2e9395149cd38d91b275535764aa4d64ac8d3ad34ab4aca16ed93dce342c872764aa48d92764298e84526b22ab599e8aacf55d34e5438c9d928a9ace4ec951b55523ace2446eb37d))))))))))
(br 99
(br 95
(br 138 (k 6 8 0x54440a233508d40b329acf42b66a88cc41b5712d5c22051a5c6a32511a5691147559205424c88d2ac993dd5349) (br 78 (k 4 7 0x354fe3891aa697c4095289) (k 7 15 0x32c43a631b2ac469c2498a128ca92b4aa21c44a4c99c291138481266eab28a12b48a384ca11a5ca8e4a2656ae307b2253f4e5318ba5a8ea4a494ab4b5314466e9d8992d4b92b4a124e46f703cad49316a7f38532264ad518995585f22542bb)))
(br 71
(br 101 (k 4 7 0x9922a265c6a9274a11129e9ee71ad4b9) (br 125 (k 5 9 0xaf9fc8954c26552569865ab8c5795a5cb644d55a11a7338d52cf2429d) (br 113 (k 6 11 0x11b2244b22c9515e4991250532b51125aa849d28c439024c92753d312648ea8888b0c993fab491a7698a364c48733c96254f6a9) (br 137 (k 5 10 0x1729320c364e66794661cec9d92c53e2a4b99e1feb66b0cf9aa2b1b115b793a2ddee8b) (k 6 15 0x1234766687a5f3b11533cf62d9177b21e9da476b0f7b58be67a621d8964c4b6cda463d9235453d51cf79d8cf4c63737152569865a84a93a569725a9ecaececa31ae9f5b)))))
(br 101
(k 7 13 0x24e669e9ee4c62a990e14b89753c775b9254f4f2329069d2e425c4aa6444a4d7643a8422a958894222b115053222a976aad4a788125d31455264dd4f4553a041989128aa4dee0feafa1e93265c6a914f4f47b4e854c5e2a4543f9edeeab)
(br 113
(br 73 (k 5 8 0x3fa848913567ae4a307f33d0fadad64d636a90cf455318d916af) (br 70 (k 6 13 0x8315e2eaa49922c972743ec4b19495578e62547f458d6a1070a0c7d1028911295578891949534a8c1c5128a9524c92e2b64aabd42c32b64195eb912a459c2b5) (br 112 (k 4 6 0x9da36a92ec4a8fab522a41912af) (k 6 15 0xcf4c412a98abcad2e4972a4a311651b3e6a81534548fe5789aa848b678a161c4426a631767f438a125d871d088c9e2a22a92c9c5c95f438e95299))))
(br 125 (k 7 13 0x95494d54f4568a88eb35534d5475122553a4c51327aaaab73f524ff1508d26511578a795e95558992ad5a50572d9246a8a869ba4e49d359f897b78ab2dca313ebe2b4ab284febb1420fea12755e5c95a30caf1cd52cf) (br 137 (k 6 13 0x224132af1aeb655cc5230891dd4f2b66a4ca22929aad92744c5610d2a1468ad4b4a14092f1fdc24c8ab6ac54418be24caf2b45f28e369d8d6cf) (br 167 (k 3 4 0x2ecab5ad3b) (br 173 (k 4 5 0x55c946cc752325e8da4737) (br 179 (k 4 4 0x4ed6b25e678bb33cbf37) (k 6 15 0x13b2ac3dd3d536e62ae861fd2f13ccf41841b3c2e2ecab1191b2ecab1793f4bc41b3c764bccf19e83238bb2aca65353148c5d9ef3f33cbe1b27b9765acfd3133cd737))))))))))
(br 139
(br 84
(br 138 (k 6 12 0xbeadb3f4e5511ae1567f13c8f7199638d1b5fd242e3315657d52a9a8e9c3552469ca5a28d5798d3c9d0bf388e32752a13a8b56c9b07) (k 7 15 0x1564c5434dc4fd866b9567f09e43d3c8f1968dafe6a2e452b04ad35c9f91ecb30cbfa6856e7eafa9e879d498a256526aa6acaacde65ae3266ada5a8eaa29d1974c59632cc37197e43cb5a78d54d553a186d2d47f89bdc1473144c5acde6a26260a947550428ae28da6851cde3b0b))
(br 74
(br 138 (br 152 (k 2 3 0x1534d51b) (br 167 (k 3 4 0x1574954d2f) (k 5 15 0x1530579c43118481284c19aa4e91a7e96d256725b55))) (k 7 13 0x1371465c8a3528975696a11e88a94b5285862d4b96b89750d0f26d56e31565c95e9d18625c615595e4b523898ab2e55398935a1bdc4fc7f2be6a26f3156541a6865cdcaf8ec2c2bcb946942a08ea528b52de8da6e4496a51b0cd72be6a6a93549e5ad9))
(br 59
(br 92 (k 5 7 0x594551d41963b5503aa36ab4d0976ccd4718ea7b9b2d5) (k 7 15 0x1128aa3c71a2a8da6c55a8447a6e294855591243cf726d3acb28c2954215626a5c8722c93454891569d659aec105edc68aa164de66ab1acfea58b6292ab27499a85ee16e361c485cdd4935d46bf0d741cbe3669234cc39ba26ad))
(br 54
(k 7 12 0xfe3791ea334c97126cb1711a51e9fa5e568fe51b0c479aa8dabc32dc657a16c113524c611267bc771a2aaad30447ae4ea2b4d52bd121865f9825cb8c891c6a9972f71825797221c2e7a6c88d09b46912af284a530c98ab62a81)
(br 49
(k 5 8 0x27461b8ccb15a4e8a35f9966086cb555346d5e12f0b38cf73657281)
(br 44
(br 64 (k 6 15 0xaaada3065a7514955972a98bf304ad2e5c73d15a57a7a8923a30b42ae935564e19ec2c2b4458e8ea4f54a6aa229d15a4f535565695c5552d34f4c6b6268c1388adbf8ad304a5a4c545593a52986d9) (k 5 8 0x34c970d342d5aab15a4db0c4da0e42e26af304cb))
(br 39
(br 64 (br 138 (k 5 9 0x23698a9e6aafc5f98656b8cd741c56ada939a749) (k 6 15 0x32d074de3a850d61ef3d2744d1957e4791256abaa5216ada667b8e1575994c537156619c25fb2cb99ed542fcb911eab2b5c6294af858ab1a6ad2bdee6ccd456b542fcc332c97719564e9ee579b32d)) (k 5 8 0x579465293a8f0c234d373c982ad22438d6a4e982cb))
(br 34
(k 6 13 0x5598657a844c982ad13a8f1a66195e9b32c1844d1d53324cf7bca5a4c507294399c252a727f1d4f7272939e92d4f475304a54e9b22bc9d294ab17ec33062a81)
(br 29
(br 64 (br 138 (k 5 9 0x13d53d551595a67aaaa9f5b2db3118261dfc2fcc32b4c19a936939a749) (br 106 (k 3 5 0xa332cb92bcd9) (k 6 15 0x9d2358283c741bcbf71912604c138539485318593a276ba6ca94529d4a08c11848915e5fa75878ed543dd0aaacb42e56f46d378586f30c51afdc67b9b335))) (k 5 13 0x137274fea791ea324cd32ac51b04c322683abccb))
(br 24 (k 6 12 0x6b956a797c55cbc6b9461c5568f196699466f2164dabcbc8c23a84db8d1214a9ab8c899e9351d499384a5474d585834aa75725b0f172a9ccdee2fd332b77b8a9b281) (br 19 (k 7 15 0x4dccb0c3304ab718ea499ee545b34911e559ab350b5304ab7194a579b24ea1721055932889c33d1d44d8f2a53553a1d46197ea514a3acd45fb55c62b475226ab355532e49d7b91d5d4753424dd274cd39aca26a50ea52cd4d5859b22636d1834956e2a81) (br 14 (k 7 15 0x26a94692649e8c24488d6ca16524cb8ae6436692306ba6515e5595ad52741c73535471a9533136f2c685cb8c611466b0bf305c67f9e8a53553d4493526aac9c2a535616222a53553a2acb96c8aaa9f5b1827117ea798256dfd3115a609ee6cd262a81) (br 64 (br 138 (k 6 12 0x14f55456599605699eaaaa7d6c2b6db3111b274d557a6252931559827127aa9aaaa7a6238dfc284992955e354992957e5698349) (k 7 15 0x13927aa7a0e9bc7428569c0982275c288981305215c5694e5498e93d274d9aea9428aea529d46c527529c25f531a08e342cf714a3aa7483e1e3b550f72750a566ab2d0895e46121475718e31ac7f294752267a3049722457a947585865a26ab2bd6f7b9b3350e342d13519ae69996184753dd721164dbdc9d579b2d5)) (k 6 11 0x5a95a60956e324cf73646b856d25c64d8e3354898390b38e2642e6e65cd42bcc19a9975d1a652996558e36195f21))))))))))))))
(br 144
(br 84
(k 7 13 0x4ed342fc89a1a6f1d4d4aa8ea41c47a37134c5379a94a2bd376ab3cb2a829196d4cd2320e91c4c206aafb19e83cdc9fa47434c66a2f2aaabb3559491b85414465a276b6a5b135855515e6b9866597f431c230d2531a6b8ca191350caa91b319a941282aab0250d0cc4ae331a689fd0e3b0b)
(br 74
(br 133 (k 5 11 0x1414ee9ab6abb4344d3113fa1ace89a633513b51d5eaf8fe32e1f2514d57541a1ac31d) (br 108 (br 90 (k 2 3 0x99044a1) (br 92 (k 3 5 0x55b55111d48d) (k 6 15 0x24d354451a1414492f3f25ab8adb0740abc99274a128c46942a535c4c4a5578f6ab27e98941a6a4a4d65ac3))) (k 7 15 0x1354b5254dc70a4a6a93727e97c1c4d4c34460eaf5d87722527330c313c5595c659566735c619ae5f1866f9f8b530cfe24c51d1b4492e608c6aca89cd5478396c24e6f2053551d124d4c2266cac326a8e9aa4b983794455e142659726096a55d0d972356d15e519825ab848ea4b27878af2ac7b32cb548d1ee3)))
(br 59
(k 7 13 0xa08b921655214658ea5b5509726d724485d2251a4f48950cd450ad2be93d1366a20e99cd6aa2ecd942e3aa519e2d29eabaa5234a19a88d11a65cd712b89c32509b5c93a5194a5fb54284895d99628ca5608ab23d6e8b)
(br 54
(br 69 (br 91 (k 2 2 0x4dc93) (k 5 15 0xa8a7a9988d3fa1644926af1aacf34c71a1667a8ca532c285c6c314ac1)) (k 6 13 0x1426c8c14288b35194750b92dcc12bc759aae24c8d98ed546c8eaa50a19ab124c94ab89c3251465297ed5))
(br 49 (k 6 13 0xaf28cd333ccb146c32ecc1176899469d2dc9694127e4fd0746e7a85a671d4b6aa08d5c94260a14251d66a2e48923571274993864a17e5d9464eccc98c2daa81) (br 44 (k 6 12 0xa51231751a449825f48d52cd42266b7127a60d336c9554d5c650e171d11a85b842fccb2ed3a3ab54305564b9324e89ba26a5275122d4c32dd366b8e3274cf478bb38d968b) (br 39 (k 6 11 0xa0875154658ea5b550b95195e305573511a4e932449c32509928d724693ad509d33d0b5fa0e898892759647a942bcb5295122ac97264a530d062dc7f38c9d479968b) (br 34 (k 7 15 0x227353552513d184753666a6aa4b6705091b3d134611d4d99a8ca3649d529356a9715264b3f0d92754a98983530d72950716b375251349542142af142ab264a5274b74189d294c32d4b74d8e32dc9d4793d38d968b) (br 29 (k 8 15 0x4ce3a96d5465a26a520ea1a273528689b55252aa28caf9a9356a9113864b670a12ac859a9353a8ca475355292d6a8cf4c64bb70c133eaa41d1350e6a529436aa4a14b3526ad5496cfa317d5c6aa41d4344e6a2e5aa9295514657cd49ab5525b3e3c2465bc7547506aa5554a2da34a14752966a555354b5aa2db4b5c5495564b3f0a19aa4a26683cd54a4ca82b8a222748f28ccb294bb6ad4c559ae304b72acfe1567f19cb717c7e2ec5d936839865bcfcde26e83aecc130c85adcd72ac5b9567fb79671f48344cd726c35d06449365da2707578d997892a6a6a94aaf30cbb678d933d1e8b) (k 8 15 0x2948ed545094b352aaaea6ad51c3250c1224759aa4a4c8aead33552ae288a825a45141d3132ca52edab53085b1ec1a462fefb1d5c541aa86133cd90d95098285094759a833d53d29c33d55465a6f355286c9c6a3aab355c4e192851a6e9d294cb0ca3eaec51ae5ab3f0855592e4e93216a5196efb41d1316ae31069d448559825abec205766c93b0710a2a96ae344d422bca32ac93274c12ddae2349920ebb28ca51c6b50fe97b0cb74d87f26cb7156e3274cf478bb1769d38d968b))))))))))
(br 159
(br 84 (br 135 (k 3 5 0x38ccf23b434c507) (br 90 (k 4 11 0x93a6e2866696a468d97ee32245f9239bbdd0b) (k 7 15 0x1ef4717ecf2629bb8d0b0af32cc32acb71967199e8b8aa3a20ea7996ad91198a93154dd234746f332b624ee3a490ba186aa6b15446621c6459364b9563b9ae5bc548ac460e23b554b48599f353566e7f1479399e99a1698a5e4dd0b576364d55d888cf8e853e6aa6aaae34c54946cd52de2a6d1563f9aa26e164ccad49d2d17f1b718a4afc71cdd9ea3))) (k 6 11 0x4454f24696d544cd574be3aa9a47432227b85b6ca711346196ae1719b3250a3559aa42e37310e21d48a438b3971b6b12a6b8d534c62a88c1cadade7b8ab859b337))
(br 154
(br 69
(br 74 (k 6 15 0x6d4bc8f1c2b51c6479fcd90a355c6d2d5c6448e34bd373f8939f6aba6e8da46e3498e323c732adee17caf1fe165d931285b39911371a36559074dede4de5e17657b8d2f3f8d947ed4989c2d5) (br 153 (k 4 6 0xcf7195b4953c8aa4707) (br 103 (k 2 2 0x2bcc3) (br 123 (k 3 4 0x26e919fcb5) (k 5 15 0x7f098c9cfb5bd574dd073fa4647a361fd5ee30fe978de57a4c3f95f0b)))))
(br 64
(br 84 (k 6 11 0x4c49a52e341dd53a0923aa8f233d474ccf7d0b6a7512fa0b3270a62504c1385714c4aa1c3552354a6aa243a94a234a5116e270943791793854228afa988f22daa4dc5114c51b15) (br 108 (k 5 11 0x112af12e4d946a52ac4baec55977a12e4a150523) (br 63 (k 4 10 0xaf0af93aaeaf8ee27b8cb71c66adbc3b9ef37) (k 7 15 0xc148d0725b1518d579434ed234bd377b8af34c93ad911a392f2bd765243dea7318a844abe17691c67ba1757077a48c1a7971444a1929693052d446864b51183ccc8a9c66b883b8ca5224c3578753791ea3))))
(br 59
(k 6 13 0x3dcd324e7bdec4ddee35c8f2dcd5939fca311e719728dccc6c9ee998f7454d904f41d565ccce9e3653312e7b97c7e53efe378d938cf7478f7454d997861976e3354fe95)
(br 54
(br 74 (k 6 9 0xc3718d57ba1661111719ee859d4469aa8915aa98e1719318dc54188c205aabee28d4c4c338942d9) (k 7 15 0x17ee3196d5292aaa271b0ea85ae444d237185791ee3224754cd0b8d8e39b843ab4cb2d5aa5cd9c44d2349dc69b8e32249333d0b4ce362d4cb6a9722b43d2d45150444a347ddb84d1842891b151d489d1891b8c5f91289c6cd52e6f64f2161d48d2fdc6478ad234b532daa1d572630c193a5e88a364c55b4be2b53))
(br 49
(k 6 13 0x38cd508d678ea46d26858af25d27718732bcd3c696c12eaf7191ea99aa8dccc448eab51aa5ca8c469c23a9aa7f043926af57c5dd3dc638d1e262af57c8f8d88d5c8ad385aa95)
(br 39
(br 74 (br 189 (k 5 9 0x2e43854a8a94360a46e31827dab471a366aa247197707) (br 179 (k 4 7 0x1234bd371b25d8a492d1c609c39523713) (br 209 (k 5 11 0xc2a098270ab54f1763f9aa25d15888c24ddc260a82e30c25aa2507) (k 6 15 0x53ce11c315224a7cc498d04c141c5a8a529e839128d1d4d538852c45552d46241c89288c22250798865956e33dd1570883b8d372e51b60e3c304e156b0a35d37718b544a0fb7)))) (k 7 12 0x24c85a8c7b9fc88ad4aaa9ea1a0f332367b8b946e6633c8f5192f5ad9c505467b90b5a90750e6623cab3fedc67a167b8a33f9115a94341d1b9985ca37332268da8c97ad6cfa322a19e91b8cbfa4a9e18657b8c73354b946e26a1a0f7b1c6859ee28d9f53))
(br 169 (k 7 14 0x10b3dc57b8c5291acf29e384d52dc44a948d21d5e28c7315d3746cb9354de1ee6ccc4e12865e3644b8a152b8d0747a54679c67ba665a9462dc7d9366ba0eaf09b579564397c6ccbc8f4a8ec7b99e146e33dcbb3652a451c6236ae12a665196a0c224f694b62a6cc44c13852a59) (br 44 (k 6 9 0x5291b11384c10e2188a2309122d515709829511542eae7b8795548d999465a86126f313043c9ee5ab852b67) (br 29 (br 199 (k 6 13 0x71d255553ca7a3697c4c71c1d4311b34e667b86e5a947670e323cd546ce2444622890746cc20fe91b8cf7455c238d1b609421726aabc8717cb723ece95) (br 209 (k 6 15 0x8d9a7333dc372d4a322a2fcada4a9e1fe2638e0ea1dec067bdb8c571cd8b2e51b2ad5e126e32e4abb7a5e41d1e23cfe95) (br 219 (k 5 9 0x5fdc74941d1350c5a86e5195f67089d9d07579072f8d99796f3f91e95) (br 74 (k 6 15 0xd3226a3a365c9aaaf17d4f22b2f23c55d4767dc60872955e2bccb4ccdee3a7b166a9568d85db8d1b2aede46e5e09dc9cf7bfaae2eedee32dcfe41d1f7b) (k 5 9 0x71a36699ef33236859a646e665b2d447a8c4beb615e3fb8e923ee9e1c65b1fca3898e383a877b))))) (k 6 13 0x3ca945d578f65fb8d372e457b548f0ea529c26a93723d865ba54418fa4786f17cbb2bcb723d2a45))))))))))
(k 6 14 0x19e71c6d231ee7199e1c667c4471304eabc8e130d3433ceabccb430491a761496b595291a4c5aa234753569a1a517e4aa344695aa12d70e49f22a5ccd2334b3188c546a955355657ba2b1d))))))))
(br 106
(br 99
(br 95 (k 7 12 0x9cadeb2ab61b45d2b6a2aeac4484c24ce72aea744c8995a8872455a50d194eaec2773792a3a50e2e5bd391cc9aaee46f72a2264b570a6b0110257926585314686d5c5495748da88ad9a85ac95c25348d10e57a74ad4d63315) (br 89 (br 87 (k 4 7 0x3d91656b3c3da744eb6501) (br 112 (k 5 8 0x1574715d4d6268cc544565a1532d1eaba4ea3abb051448a62c4ef01) (k 7 15 0x274ad475151768a9154064ea889340686472d53524650d0249d269a98c4a96a2653a711322d62a8d1021acde2a5264b4e246a1c8ea2a23aa25a89d2d4c69a8b53891a2b4b5254712350e4b056c553547632289434d65a3c91a5a95d474932a28aaa4b129e44ab48d2d50e5509511e3225c8f4d4c6274e20e2992550e2751a5f))) (br 101 (k 7 14 0x23c87489310a447c548911d2624d56b112d56d5d588f64ba541744b24d569d07d204875882493ab180a7c1f55d4b56221c3d9127925d194eaec24d154052e25c8924d564c8d12253ab5115968da8e93f22531204973989f25c6e5751d2089323c97259152c4bb2a93a2ed13455c2a9) (br 125 (k 7 14 0x14f5cc9ac644fd359691a4ea3a8912e4c946549567712a5891a5a9f44fac251952830fe4692744d3b348690d3012c45a18c4591c8d2a46e23469208960dea32ac8b2a8459574f20d3f1fccf4886793f355449fc9d19106a91fc8d43ab42b49d2274d5955d4b5622b4a967b445764eafa324193b4dd2344c8726aae9ec8b5695d25cb15194954d355a8cf1fcb1275528f) (br 71 (k 7 15 0xa31cc83123205625194f5695e8b0a322e9e4992c9d93a4f952579ec5b146589ac26ead2bd162d8ad25ca32c4d76b2e65ccf667ad64be777b2ba51a725a89154843c96a31525796a7b1ae9f5b146498cf51d5b0e65b18c678a783c27a3a8e7613a5696b3b258ad2d4d615f6f1acd93dd1713) (k 7 15 0x894c47b16d3b0955d952519561564b21c54a8f3b4184aaecab20cb52fcdc1cd561bc8333e6e5a9ac2ad0ebba76578ab28cb14e4a99bd6c48d76b59569dd3c455655554d4b5624693a9a96a46cab5484d48d2a4b625a3683127518fe439ac4d62a809ee8b22aab568ad3dcad946569526d2025115289153234a85a952f71463992654b3da313))))))
(br 104
(br 123 (k 6 14 0x2d4a91524b84eada968574b2a49691252a144da5d6aa704ba9d6aad09b519524bb3c5292d0f53a09b4d1747d09792a8a9d12658cb56acb1224953f4dd334b52345d3a22f4b2156abf) (br 90 (br 133 (k 5 10 0x49d0f44d1b5952124e89a428d84d1e8ba5356556d3f224fa56cd42754a59ab628c59c9e9b25) (br 113 (k 7 14 0x149058d264e2674991a274d2729da1e89d9452513a6afa9bc842924d014bcacb6d112428b35546846934851e8ba2244d3e95b3510f9187d27636534511a643451475953548dad6753b21f7d4689fd1d23485534e94b122a3c9d3b4dd2344e9b2524e28d0f49f3e43d273592349d1757d535653524d2e49d0fa395b2d) (br 153 (k 6 15 0x9194a8b46c3da5c7310aa305fc95214b51aa18c670a4e9d1472953a7f14e7511a8d9254b53a8913a3e94b48d2745e9a96ac44797e519569399693) (k 5 6 0x4954913b455f54d1361f5565f8a32cf0f46d4f47)))) (k 7 14 0x9f91e87b8c4594687c2c3fa5e28d332326da6955ae8ba4e8a343c87d1d5b1af3396ac4574daa6a5a4e8378ea9f91a5290e4da2c2254a6b936a343d66cf1464ba1ead216154a524ea2a6d6243c8b25d66cb)))
(br 139
(br 95
(k 5 8 0x80a928127c9d13e7b8e68da663fad499a3a2e4a59aa5a46d4b8a966af)
(br 101
(k 6 12 0x29c8b11596a3a9a94a204368ba8aa95625984fb8d72a922a27d569b9669d13e2474d4b5621629b5cb4c9aa9289a6e4545d26f2d54966b5)
(br 89
(k 6 14 0xa38eb6471aa46366aba822602a09c335b695a4e8e3276ca14693b8d0ba694f41e2a28d273651596a1eb5)
(br 88 (k 4 6 0xaf2b54d09f114a991854d354ab5) (br 90 (br 84 (k 4 9 0x9a8a79194ae314e699564da26a1bdc56c2d15) (br 54 (k 5 10 0x8ad25551b256a0f4f0792b4899aaab0115f134dc4c87f29cf7544d99aa9a96a2a9f) (br 49 (k 5 7 0x1c735a4c549714e69c8c26c5f9195b174f68a92e9f) (br 44 (k 5 10 0x22a99a9cd710f53946e30ea4c94a9b194892b4174a51f8a3359b28d95a9f) (br 39 (k 4 7 0xab0919c4529a54e569128b) (k 6 15 0x2b62a3651596941a6d24528b94f90726c26ce28b544914689f56a5a224d95469a2944e2db15224ad1c32d2a34d61c969a4621a47127c773508ba693a96c844e9125c95a45)))))) (k 6 11 0x30c2d023b93ea71d4a7abe5793f0109b52d0b5395e55a3af70559373f1569f43d52e315a0f4551b49fa6846ad2a0cd6dab287b2aeba28cab27e3ad9))))))
(br 144
(br 90
(br 84 (k 3 5 0x136caa8d343aacb2d) (k 7 15 0x44d014dd49584bba7f251364faca92a74556fa1f51692a34b0aaaa4a4a93a2632cd75556141d1345d346b9366597f2d226266aa26cbf9290b2822c8d3555954317f254e889abd0f226a1d2c278ce51edda564d810f4719b32713a5ca5c4992e4eaee9a1c2e32ed79595353665ab3))
(br 95 (k 6 13 0x133405375299e9193e9d2e49111942d3a2753e1029d2e4c62169d2e4eebb0714649b42d6527d3ab312d2767e4ce0e9880da7566af) (br 92 (k 7 14 0x1352e24cd55692a3411e440872a09749a802a0a8a1d155256824c8b42a4da3d17d4d5414092a7d282ae8755e4a0b6692b086ca1699d0eaa5853338e6e4d55d28aa19ee91a67551a7375860226ccf364d32a60f1d1234fd37be893abc972149134ca99a9134c5555c499b28b2aa2809b335aea4a8d08d4f9520955797669c056511aaab6551b88122aa952a47d1a65488238a347252491d0d5544e834d) (br 101 (k 6 11 0x4994aa927c474815292d1f55d535651852a1372d475522fab5cfc3cc8c8ca94cf232278308fa813b92a4fa5d3abb2164749d67a02b3) (br 89 (k 6 11 0x15d4b51d294b2aba4689b96a3aa91074949f57a6e9d25a27d3ad91415544f9c37d1c34d1558cd94b293f254e8e1ae895214a51c267a169d2a63a50d1926ce12a470a765abb) (br 85 (k 4 6 0x13727ca91194a93e54c1c2a52ae3) (br 93 (k 7 15 0x9d09729491274a93b9311354d4b4a61234a93e54d349d4b6324c5239ba9c4754a5493a25b47595334044f9755d1a71d0818c9529d4a8404715293ea0a328ea54912649d3ec1c18d2351c57cd47f49ca6a5b194a93248d4d27483a469554b8c8ca4a9893111d24d2ab7c8c5109d47502a5264a927e861bc9f13e4c97d3112a43a3648a5dc619e4fd8d5f12a40d1c3f93eafd0d6f25a8e8fa4e951a1cfe0e9b) (k 5 11 0x89a6c11aa71947154b8d070a75494a8b27c4093a4fb5c41cf727d3a83))))))))
(br 89
(br 154
(k 7 13 0x15110254552184a956880c9d25475725fabc235524a95a8b17256a5c5690a545522bd725fa8ca09c22a2713869a1e90b0a4db62a7106b388f211e9744c051a56a5ab515a2b52d5a92a25caf28c80a831d5cb645a9724a877292408b327465155684aab485b6915ae8d9454aa9724ac044a953413863a3865abb)
(br 169
(k 7 14 0x4c6162d881234854dabc8b12742d074955e879169d13a20531528d726d52a313a5691996b64879494e5155364e9b96d1c34d2764a96ad425e6f152a5a6aba46ae44592ecb1524a8412648a95192abd3a496ba29aaec9cfb4bd454550f568a7997270d993d0d3f4ed373ec58a8692c3e5abb)
(br 174
(k 6 10 0x4059e5fabc67a2c97093b3c80ae55f3f24e9ba26879725fa8c928a343e3a43e5a475154952da4aec29ea4ab52d5d90f47572d9)
(br 179
(k 6 13 0x28c97a5c97abc28cd98e91d4555abb1494554f4054391a1e858e12a54343d0b8e91d9b95150ce12364a496633f)
(br 184 (k 6 12 0xad6c9634d1764b94654af2294ad6cc7498c5445c4c4555e4592e51a3a5dc949ca6229f274e5318a883a5e6f6857d5645d9b254a8681286a58ea1e23abb1c6809764ead64b3f) (br 189 (k 6 13 0x24e469c2a8c956121e85d6d4f2a42b48d4c8da41bec93a474341c15ab5459b22a46c94eb52e4bf5182e63aa6c9d2d4955e45493a4a8acb4519b31d0bf41d2f9190193a2a85ab57749) (br 194 (k 6 11 0x2db274bd454552522a6cc7449d494c62ab29654ee4aaa92542ca1c9e9a28680c8d0b4c5274555a2170138483d063b3f) (br 199 (k 6 11 0x1274dd075ad6556487916579772f1254b53251cdb2342c2049580c7429a9fa5eb545885a2a80ad52e1c280ad54625d4b28c8b6c9275351341d2f5794545493a2b2d4757749) (br 204 (k 6 12 0xb2962a9216a192e45b6480ad456a3abb085b3cb95791d22a56a3a85d144912aada8c85c3d7617667c9c2b577432630b6c8a393ae115b0142d6b3f) (br 209 (k 6 10 0x48c28d0f5d9b281051c9d4343d0b5d9969524e85a2a8eaa449d6a6c92764c23d6a8b58d2e44d0b3272755c8b5792742d4625a92a464d246ad4757749) (br 214 (k 6 15 0x80ad44fa5e973646797ea325e4ee4eaf23a3865abb127a6afa9caca5268a97891b8cd95954796a6285a2a8785aa1e8d928a1c04a93863b3f) (k 7 11 0x953648e9433650f9688ed0d2742d2abb2d44dd4391a2a858b52be4e8eaa45a880a5e9fad51622a96a4a97ad52e28acf21653a028aad546474b552ccf28c8b6c88ac9d2d1c32515aa891a49d5152952cf23ab92fd5e495151c293a4a8acb4519b31d14d93a163663a8aab57749))))))))))))
(br 84
(br 154
(k 7 14 0x2455a26927555154669a2949b4548ab84912667bd063a2874196aec5daac8d1c2a68ba488911e55a5065a46ad41ed4e4d8a093453164651c44c62aa8aca9b67abc18531ce93755531aeada2a2ad5b54d91a1629b511864e6353b5e56589899d063ab9)
(br 169
(k 5 10 0xa6aa3274bd655144c64f2d14b99a769ca624c65b1522b1b22a87a373f)
(br 174 (k 5 9 0x298b2328655895b492929b92a53aec4e896a8a8ad25624fd56cb24e89a3ab9) (br 179 (k 5 10 0x535375552346d1d11556afa282b0c8d3142d15a6a8a635794563b49) (br 184 (k 5 7 0x10f26f1b20e8ac745064e5362a2b54d44eaaa298d4563b49) (br 189 (k 6 13 0x96d554f23b431765ca3b070bb2bdc21972d5151d534ea196a69d51b47742196e11c491646f2b29911c62a5552f2e74d51448d15a391540cb562456a349) (br 194 (k 5 9 0xa88eab69128aab42b6928cd34145a4aecb93aa2a44c748399e9d) (br 199 (k 6 11 0x1072e4cb2872342d2746d15474287234c5274569a595595353142d13aa898ab68a51cad22abb33e5a2fb61384cb2e63b49) (br 204 (k 6 14 0x4754d5951512351e5a22e9ab122a5b5792354d49d1b475654569248d334bd0b49d1da191d83a633f) (k 8 15 0xff8d514a312fc6a9ea2a6637848a82ad2356a579626791d65a2c8aa768ea9a4b95a8da7c4c5369b912568fb23b0720e9511d3fb3e489469b5d89f10f4c49b96a3a4eaec972ad9606d96a9a1ea6c36a248d2b56a5b48d59493d351d5ccfca6aca8a845c8d134565a4563a53433d172d15b554749e49d154751b4f85d9738d28cee4dd0b4cd0f46d3113b9394f50e472d25b6524f4d0712c551a4a622ee0f1528683c767fa3))))))))))
(br 79
(br 164
(k 6 12 0x49c4da867b8cb939c31d14a37d3496a6293d0407d40aecf72b4d94da8693aa32323ab6a9a968975a8809e55a1b2ad244a7678ad5f9965e5655457335)
(br 169
(k 5 9 0x9b9af2712571c3d070ee419af1b0a7364915a92a49d723dd275d99735)
(br 174
(k 5 12 0x1367094f93aecf71724699ed909392252b3cd9579ee69883a5a93a369524eb95d8bb6597f35)
(br 179
(k 5 9 0x1074dca1aa32346d310712456a4a91b29ca35c97e24480a54b516b6d1725a9234d5d99735)
(br 184
(k 5 10 0x11b565272aa52a4eaca731d24b4d50422ab52fc8eaee367b8d72bccb938bb4551983a2735)
(br 189 (k 6 12 0x24a5f9ae2ecd7a1c8d3b43d1b41c8d8abc8cfb44d2756539808b52eccb255c22b4b5a092546ea335) (br 194 (k 5 11 0x36686a8c8ce11f72724a9da470f46d074c498a2a44ada405413863a2a2449b69a2e4b52fd5b35) (br 199 (k 6 13 0x50d51684939c31d57d655643ed4b32cda4ad348a84d9af232470744d2756539808ad255c2534ad988495555a95e5ca3470ab6a335) (br 204 (k 5 8 0x11b49c809c31d5342ecd72fe8646a4f23093a351d2b6022b495709014566335) (br 154 (br 101 (k 0 0 0x0) (br 95 (k 3 4 0xbb2b4a315af7) (k 6 15 0x2025bd69a09c31d5b54d4b424eac9c602a8a82708f28d92e6cad4ad15a4894ecf127579224b96a518808e240a831d53576b9))) (k 5 9 0xd93dc2ecaf2b4b98ea46a0a0450c8da6d275d99695)))))))))))
(br 101 (k 3 4 0x28298aecab) (k 6 15 0x24c49d1380a82e3123568dab6a9a46b6448a622eb236b5458092546eba2049124b5d3e8448a55747b204ab524f2576ab011379fa9e57d042f2a2ab23cc072230ad2918e9311c501a69414665abb)))))))))
(br 138
(br 99
(br 86
(br 136
(k 5 9 0x23699a46e359cbf27e98a6691d3c9aa9299a373d2669fa46fb)
(br 88 (k 5 8 0x119d68b444cc32fcb64e97434d19d09535770280aa34d2324669a0a919ca91b71) (br 76 (k 5 9 0xd3102a89222054280974aaa925ab0230aa2808b450922b8a031d) (br 142 (k 5 11 0x9196e93d2561554ae9c6a4a763bd3c45e92b315646afcb0ad2aacf49e93d9aabafb) (br 58 (k 5 10 0x3225a9123133d0d349609010a56930aa21528d5a6621a46550cd49898281) (br 172 (k 3 4 0x232c15c501) (br 46 (k 5 10 0x26a4a952c1105510d230a8434a444f582a88823925ad29428cad281) (br 52 (k 5 14 0x304545319a81ad82a8942488c2262e33fcd692408b24a891536e28d) (k 6 15 0x5bcbf5088230922a8a63352a45926a26335489524a8b389092449f644cb348a6220dc4618be578ab2dcc35987d12c5f0be24b04c3404952d8a943a0419455608d930aa2153313050140a9a39)))))))))
(br 90 (br 136 (k 4 5 0x26693c942fe9b492373d) (k 7 15 0xa79129ebec4fd17524d6c4891b9b2c54a9313152bf0b1584a4b0491a6afa292712a4a4b04912c6e28d13d44c48a369a44eb26908f589d45f53d5086d5f5894f60232c8938cb36082ecf6a2305512451b350bf0b2a4cf458ac32d276b2236e2990e392ac24957e49547a788f1f449cdab32fca8ad3359e8a1254a7cd626e1)) (br 70 (br 74 (k 7 15 0x1c659c4488966a10a22274f2ccfb4674244cb33ed31c48b34b5024cd2f4d6e23ed31b28fb2263ac138457a9a4b93e509564ca22d913b4b49de24a9d34e18992d4ed236947121c9fe248cd35117d91922566b1) (k 5 10 0xb32ac21d11386bacc88fb88a140ac4384912fcb140b04534af89a32a9)) (br 62 (br 108 (k 2 3 0xfb44ce3) (br 78 (k 6 15 0x254c1226a90e1464932deba0b7192fee2284bf369522852ab114d56542609a47517d708ea810da54a651d) (k 5 7 0xe1264bb2a4c88b2d3d859684c6ba96c4ca6bee32b1))) (k 8 15 0x182548f6e13644caca8892f4ece1445622e6449538cac4465626c9a5354469a5d15f1a74f22e89614a6c656254a6a685895948160cb44095270c745590e4654f44d02499134a86b1546901d308912e8b33487f464cb5d07f384ca34dc453cbe4b9669517e8158843ac469204aea269eb85822051d4445d942559965992d89b85529d131889320ba4ca3aa170889adcaf23aa6a2270aa53a24c50b2c65a26832ccbf1c288a5a4e94f5cca9c669a1134d2778a684fb2748332c89b85112ea55621754d445356c9b445d351a65a4c8a928622304a15a4b9ac5115869a708e18e840ac4408b2c12a53a75)))))
(br 139
(k 7 15 0x26a22c77254fe93b044a932b50ce4b5394fd313faa4519024a9665794e8388144459cd4719fc59c9d86d913d46d82e115a2ad1b5a9466c856cb39fa4699a4e85b8c2c69298c6d82d71015489eb05c228caf2d4ab6bafc2ad821165493eab5a8d72d49b4c636d30a4d35315751d548ab27d826993d5f56138cab2cd6a4cd3f4c52acb10227a83b04af8e82cd033d708c12d44456a60cf5969d)
(br 89
(br 78 (k 5 12 0x9f9365d96eb12a4b538cbf30441d2f14f83a473f60b8493a4a97a46d7) (k 7 15 0x8e9c2a535c15e5d94658ae3535bd9e60ab429552589821195797654892cf232d9568d7364ad5a8103356797e5b982619aead2d4af4505db64b70de54d3b57b0c6196ad715acf939ee304bf02fabd5acf858d71494595e9db0ccf838d92fcd733e46e30d93858614aa93648d678b565a3c2d4ad4b9eeab))
(br 154
(br 74 (br 101 (k 3 5 0x8e9c2a9304b5) (k 7 15 0x509a62a4a16b8a14b5b25a880ad51970b0c514ad222b56b88f20d0735c5ad14ab69adc53a0e708625194692652abca7149227710e58946851624ea23502d72264ee4e9fb0c4669a8eb85c615b19194b5a28e30faae9c3131a7194c636c10ad6c9425496a41d822ad1b41da6bb)) (br 90 (k 5 10 0x2fcbb0aba7a0e97b4ca8a2252b2c2dc8f2fdae559766c9271af1b69a7c658bb34d3e8b) (br 70 (k 5 15 0x16e5fab4679a646c1129f90ac31f4fe112c32dcb651b8c8f10b7194944d198db5cd356aa4d9) (k 7 13 0x679ae69c44699825ba7c514ab60850a6288b8cd6c6d527515e29cc32ec67afcb75489f60916285696b86b96c9f42da6811a426d765696e5f91b365827088f6999630c226a49342d32a3255d345f55932a32ae8da5d079ae8d3be8cf8c9f446ccb34cca3cc7552a5))))
(br 159 (br 74 (k 5 9 0x2c49f6096ad710771a627db0cbb0aba4a6292b2c71956d9) (br 69 (k 5 10 0x33ce10e354b2cc335c8d050aa53d49596679ae5aa746b9567198658976ad) (br 64 (k 4 7 0x38cbf304a93849d1aead) (k 7 15 0x3ee8a8d93a71b3cd71c655b64cb07d4759654ce346d9e708cb5a865b84fb41d3a274d738d5aa905751d54b2cc333cd95291a2a4b54e86b9c6a95696438d5a4693a6316e2a4f7679862a5966c9b414f4eaa59613aa913abb152c1679866b8c3469b235cab3655a77)))) (k 5 11 0x2651124e4ed278e8f23eabac8a942fd9e698d33052a8d29ab6a5ab51071af3348e228ea9aad))))))
(br 142
(br 78
(br 139
(br 82 (br 87 (k 0 0 0x0) (br 108 (k 2 2 0x304b9) (br 84 (k 2 3 0xb9304bf) (br 89 (k 0 0 0x0) (k 5 15 0x1a2b7cf5394cd3738e32aaa86464fe0fa38b2e4e46b04b9))))) (k 7 14 0x20ea1a0270b0460b2caf2e44cd825c97d4dcb965865b05c62667ba7ac12bdc21c2c12bc652b4a92e58e564609c2751950b266a968d5442ae219485708d1484a90a937e845491b8f0849095293152e13a93224254a33a1264ba21499acd942b4a9639ae658c76897295))
(br 104 (k 6 14 0x70acc7d12e59aacbf2322348124275aa81ed548792eaec64409228d528a727d2aa2b0452a8ab2825d56cb33c8f31cad35cbf9994e50d374649585aa452a8a3a90f28c8b25d662cd565698ed9) (br 144 (br 178 (k 4 8 0x609c33d0c12fcbb9fa46979c307) (k 7 15 0x25b43404285825ccf45d996638af31db20aa810fe2ccaa69234214d2250d45491a4514e509d582304855c8999ee9eb05c35514342d824f5c20ca9f31d7242d0154d146b941684811d507609521ee99a16c132cc770a544dd9e03d8f5522e2a960d5454995915a596a5)) (br 159 (br 84 (k 6 11 0x4cd0b4068abeb2c51602c735ccf1c2638e1a283322ca13286bab5733a8d73850a4a8813050152cdd07) (br 99 (k 5 13 0x469a4d9081c2b32b8abae12bcb91943f9c2950cb5b8fe70d146ca7b6517325) (k 7 15 0x4fb5ccb38452a4bc110a3aa8a52eb4889c3991b251602364a59ba4b7119e5b9825f9ae659642cd9e709966312250982708c12c9431834ceaaa2cdd25b8885b66ba770cf32eaa3068a929b42cd456097e305969294a304a52bdb2810b329582659ee679768b0cb709ae95))) (k 7 13 0x2a49dd748c901549c3450e1a28d4a2945ae994549d49ba76a28f7406ba2a47ba035dcaa545492aaed944b976405529c8fb406bb850fbb78cf549769c8add0cfb406bb7b2ba5cc94a0a76ae8a93868a384cab28e12a4b94aa4b71)))))
(br 74
(br 86 (br 104 (k 2 3 0xbcb8d0b) (k 7 15 0x1ef354fc9145c222a0984312049171840922e399891465ee1327f132552465992eb71322eaa602c70894066a598e34058ec115e54889685825bb845c90b183015e66a11b01b8860c06ba4f8f78b9331fd4363b4c6858285a66d7)) (k 5 9 0xeab281ca033571b04a30b75daa4838f745d7254b4c18d71926859d4235c76560952d1))
(br 70
(k 8 15 0x6c8aa44a7a172a96f52d5d4eb550a988ae24cd014442e58268dd4ea2ccbad2cbac9c68a5c6a55468b3224722b8dd4ca16654b04913128caead1444609b3712e2b69c7012a8d1114a1194912a4d922222982611540d59e6cc06bb3513e459015496633d013667e8506091e5ca7cb3122a967861982811829f11b11e44a046d22d865695e4f84ba9c6d27d73176c8e328c51cdca746ccf2865baacad0b72ac25dc75f20425dc6c39e855946e356d4f50d076c94b574974e4389cecac118259844cdc8f67926a9495a216e60b451726e55a2c205826795e9f2a5a6a5)
(br 66
(br 144 (k 4 7 0xbb2acb330485ae447a365c892cf152cb) (br 139 (k 6 15 0x35cb32e471b0c61b4c5cb6438c8b2ad1b2e4659725fa049f6095a5494630cad2ccb96c95e1c49b2a5372bccb102b946da6a5) (k 6 10 0x19ec12fcaf0812ad825fab4cb089619ae67867abb5514479464d352aa430dc6ae8ca35d564085d8a15cb64bf1c6cf32d4ab3)))
(br 82
(br 104 (br 84 (k 4 7 0xab23d1b26e8d91ecf2368924c49a3333) (br 105 (k 5 8 0x1ac7f41d3326f0b26e49839cf44bdfd4e83b045596e85b2cada66c3) (k 7 15 0x50c9f916b726c9327ca733ca58e6ab2b45b9368cacc8596e364cf9f8509cd390f66610ee387887b8cd92064e1fc7117f0b49e36c10a119519237276ca441c4b746527719193ee6649927678b76ca5c157658c893596aa24eb32acc32ddb2a3))) (br 84 (br 105 (k 3 3 0x1d485d2517) (k 6 15 0x90d14ca5cac2bb3dc9ba02b0a2436a4c585767b94485927809ef7d46420e5148f80a2290ac38717e44a0e2e6024f202b0a4288e84ca484a24dd612e51b3c89fe1c5ca364faaa32cf)) (br 89 (k 5 14 0xc8a42889424d51971b648c9368123cab2dc364ce2693536946b92fc22caf6cb0ccb) (k 7 15 0x28d496cae42e23d0955d5145c94e4dcd4c0a0248d25b2bb2fc8d8715c902c10ad9ba9e47936a1b4c2ed0f25c6d5c9a6cb0c39b8b983982364b7244af304bf4f840aca80b059620f7b27da616e4da16d934cfb32d172108b2b4a1608a723c9325ca327c45a16ab2b5b257972173372bcc350c6c9730726c9f6997e13f71a6e5c84b922a713502405164fb059717))))
(br 162 (k 6 11 0xc734cd118468a042a52240974e1155a4a7e22270a83859aaf238da2752ba4648b9a875a493e296a49d44568b6433cc14fd525984bcccfb4bd8f011494658e2ee7e465a33d) (br 154 (br 42 (k 6 11 0x1423ed2e48b1c63a2ca9344608c2505896d42d50871a6f4166460d2602689d5111433055d2ad8e305a26926e71a36559a2e1) (br 174 (k 6 11 0x31c813dc391a56938417240de5b51a4e11a98449cc16399e349c30115231cd3304cf80914328d222a22d9) (br 54 (k 6 13 0x28cd34f8ee5998e4f13e5c9666392d4679222cc7db8b331c59c99844053353cfb63a2e31c6359c9c46c5cb1cea70aa497116249025a6365c897638d4619ae709b265) (br 210 (k 6 12 0x202d0df48094ec8de4d91c355191a4d04bcd64c28d11a8c8d3d3b57c99d0c5cad34b29e96d04ea15341344a0ae26898281228b316723304d22eca9305c375) (k 7 15 0x112b4982810c2c8a7aa0a32690c26082d20542506fa3cb52c8b32bc941b4a32751ee67af2809b22ccbb176c70c14458ea93a8810755492e93b1cab0acb46396668919344a1408b3344d2345c215640accd112ec7968d45bc5950d9132379a4aaaac83f2029ea0440a32a09a275122e120f43202688c2488bb70e46ea65))))) (k 7 14 0xb72a42ad8263987170c79eac2d106140892349b29e8a92ccc73451746464499e048bd076a345496c8c745d419ea326d6f45498e8bcb4156c130cc78bdd4ea2b685d251734463a2e8930acc9a33d29268b64ab55))))))))
(br 146
(br 78
(k 7 15 0xd10b3689c65b972444e35f8938f2d12cc916ba34165a26b849cf2248e2d11b321889d46c9a5590bf27cd988a64638438873f1372309f6b98e9768ac42e5b22d4d92064244c8f26c8593691a66bf38ccb0e64da9c22642a73191c50b49d064d9274e44d444dab321693a3628f4b46c974e527af88d1fd4342d27998469c4b889a5936ad45a94e4cd5626c6d59b65a2a5)
(br 74
(k 7 15 0x8cb64d332ce1344464b12e5b270996698cb2c4b7689740fe4db64b1619a67089134ca32dda2659b46c9f434ca30f5a28d1c29a8d1385012641ceca24ac51a2028d2c4fa888d7344d9224690b2dc4b88d28938a22665a28d179268b325ecae106d1441cdc69711a89638366f6a3a266d0e65d235a2b1a68302a794fa4aa6aad358e2a6b491b4968b12b126490923111322cd665ab5)
(br 70
(br 90 (br 99 (k 4 9 0x12e578fe4c8d11fe6aadb8cf70dab1) (br 97 (k 3 5 0x4ddc66baccb1) (br 105 (k 4 10 0x389128f26d4a49c73a6a46d122d21) (br 95 (k 2 2 0x236d1) (k 6 15 0x52bdd0f5996e6bdbd1ea989ad2c99a1e3d1628521e89a5c2fe9fed69a70a6b277184b93e51b8d534dc4d8fe85b5ce61cc8b0e335e66459668993e9728c59c3d3f558ab10bbecd4e18db4459a22b9))))) (k 4 5 0x186718e34bb442c5a24f972d3))
(br 82
(br 62 (k 4 12 0x2225cc846d32ce126ed32fccf4d46c9dc81) (br 46 (k 7 13 0x2fc46d6ad332c658da6194d1b5b25c9c32113e7703d1555d08b5b9628d9b5a62c4fe162d332d0a16f5d1a4e132d224dce37b97e242c0a736538511564a4953526b288e6447869a3cab38c9e398e34de4f4d14b4e4859edf56ad1) (br 158 (br 38 (k 5 10 0xd32fccb1b26597e5ac846799670acc30c9727cb72cdb251838b8d1b5a9a6d1) (br 22 (k 4 7 0x65a7c5d946b30619b455d356969946d1) (br 14 (k 5 10 0x8119669a7c6c95e519765f99e70996b30449637d6c946698891d4e1162526b2889b56ad1) (k 7 15 0x9ab64bf32ce108f6997e65a7c6c89f38576519dc386428b1b257881445765f8af67893ad4b72c59670946b30b7a3d4528f370dae313553c6c44aad6a16489285195f4ab2d4b35351115346eb2889b5b2272b55a5195188f08f5acdc1cd6ab4d1442912cb30cb11251b2ada6d1)))) (k 7 12 0x6899659ac42c5a24fa6a5cb4caf0b94656668afa5893754d4927d35acb646c956242d32fccb4f857b0ce133cbf32cbb5986996a6ccdc8c96a6cd143f922519491b42d5ab8c285515a922518b530da626eb733cc32cdb28f04d5a912244b52cdb230c4d195a63d2ada34d))))
(br 88 (k 6 10 0xa9b029ca4e9f92e4fd2325e92c706d63dc44fefa3a89724c8918e719b425d12478b69a44489565ad24f4d5967a4fc855265a48cbad1) (br 76 (k 5 8 0xbeb5a13622446ca27d652ecf480a22b2cb4a4a5b59) (br 112 (k 6 12 0x34425da242ce336d3410a96b44bb3d92e6198f5b1a33f1a3230d730c9a16a5a18e791a471284dab3) (k 7 15 0x514c707b3d142429b44f8f763879215a25d0f2489132d13e7d27e448c7ad8575256634cd7888c74fc972e8c4c055148511368268491277db4927a4b441249b511222d1a25d142909b429693b44ba16949292d12689f2e4c736c469a156c735c9f444fa1a721969d49b9c63467a168a1368fa1cc9e9945985aab1f4699a32d88ab269))))))))
(br 150
(br 78
(k 7 12 0x589024cb122e8eaa69c355195639a26b8c735e8234622951b22a58e68d1432d6625c9ec9c70e158e2c858b1cb34a891a4f3f29a8d12e93c45a213670e144693d4ddc2d11649b8d2958b86898e65c449913341071245a26098ee12ee42b5)
(br 74
(br 86 (br 136 (k 5 7 0x1533545c448ea23562c718e5a91ad91b258b445b95ed7) (br 76 (k 3 5 0x2a58e699af41) (br 70 (k 4 9 0xc2e331f12c104d28c791546134b448118eb1) (br 154 (k 4 5 0x1a66cc0471a6e63b046098e31da281) (k 6 15 0x45f0aba92634d6e918c73453f4668ea2d3463a7e8b9d424c75c282a2ee842dd475758e68a2f952044fd2324d17a6e2431cd1069d258e68a2e9fa8b4d0545758e9f9a2a29756359))))) (br 136 (k 4 7 0x554bb30c7ba66c735c93976d9162639ae91) (k 6 15 0x26a90e84b2ac238d825140460a03890bca244d36535689a49393741e7e4fda217428f555d702e0d35a10d1a698283e5541a494954d074de2e29b4945d224fe02b113f45e8290ab299)))
(br 70 (br 90 (k 7 15 0x1171277051345d39688aaac4adc0949364b11b58256d4929cd9b096590d34990e69c95229ceab288b1b4a945d621a3174867a80b8412f5368966638f73667e1b3554f4da90c44808c1719a66c82aef2a49a5112ca449b288a8f7d688e3152f74e58f35) (k 6 12 0xa9a8e919492a4d1a68a9204b157712154812a47588d54446aa850d331cd9888c74081cb42c68c244b8c6393ecf18e4593ed9608351942046a32af24d0c13290a2a98419445bca92d96891348e0335)) (br 66 (k 6 11 0x1972126e54c5c9f2cc25d6234a6a70b443446189a68cd501408cf35e821c655a8240a0335444ea2251727cd1405c245c69b4562ad) (br 90 (br 88 (k 6 10 0x659a6a9aa4135123e9524797ea4b1cb4a9a49d239f82e89a711a49c9f692d110725cba304d925d262a49749e2238cc73664717) (br 76 (k 5 7 0x5f9a62a58ef717e7098669aec93a469faca90c048b966d9) (k 7 15 0x202c73dcd918252513a0c9c3892260c8ca493360a0e9b923170c7a1aaa9bc842dcab2fcc334cc77b854b4cb332cbf0da9e8ba34b454e13550c9e4d4e64ba4e228bad126a8ba4ed330db231cab5dc44619764f9a638d3327dae23c711f58e4cc39a729395231ceae31a6bbc6913b2859a724bc5d111c647a6f279e8b34d53f48e02e1))) (k 8 15 0x615992a454a2ec722ea3a462acc745e83492928bd3488844ac4812a454c448a225c2384ba444652a4e1a69174fc8bd342a58e8bc44eb551661c73f5e501548972a58e535a22475944e93450d2bc8556c8554482a225791a4721237936461329792286113463a22890c12259e5d9a663d04918c789c04639a6608c2d128288844b0511bc8a7a86a4c8d1380915022ec186e3195525998e4fb042cd8249d8e411862f8c7439368106963c446393f939a614f5264ec791c04ea0d15195ee31866897ef74ccbb405c335))))))
(br 70
(br 99 (k 5 12 0x46d27b891b44f8246f4249d1346f2250d374f64256ea2548731a57d68b8c91952f7) (br 104 (k 7 15 0x1795441a5121a52b8d0f2488ea1d26e71a364d0b2b8f1a7d12744d217192f485568de7424ee31ccab46ef2a48b2b8ca73dcd9c492342d374bd272aca4c6ee36d0e322751a6ad236582ad27207d8dcdd3d53d075252f0e67b8a78da5f1308f4fd4f525c66cc8f422ac71a7a7b9046c9179e93dadaaaa79f6575d44fdc707c48e323c732ad0b4bc859126caaa7dc6ee23de237d) (k 6 12 0x53ae429cd741d522b53e4854d4ab4c225ae7bb04bf1eec3117808a9405865f8b31129560b8c24eb934cc14f8c1484690c3b88d2714452ad9)))
(br 82
(k 7 12 0x68a422c9524f9d489d44d91966993e6c9c238c49dc79d6893424e8db8d3311ef76893e7d093cdd5b19670c4ea2c28eaaa9b23e9b46c9c2698e1908d338cb9304bf4f95b5248da5e88a4e491347d2bea4df5a24bc65c9d673d)
(br 136
(k 5 9 0x50d5590a2e4dd1393d348b9372e4c79395b25d3f8dab44fe2e5d9f685a0e99a373d)
(br 52
(k 7 10 0x49cbb46c48d27a691b56de45349a2530a2cd5b5109bc9dc67b9765391b24cf4525a2a8a42aa84d956d131c719ee85a7cfa2cc719eec73688da4ed11a3171b4b331d5a46c6d2b44593e85a3690994a8a4e18f5b4fe364922e90e667a75)
(br 46
(k 7 13 0x6449ec05210ad60aa2549534f527688439864fd346d1a280aa2ad1a33d10e84304ad93868923a18d81e74250cf5ad53643d11a29ca421425e4d968e845b743215469a202c8a7290db4da4851732cd19e944639b232cc13e8c72a55a13ec156d079ed04126752469fa0e4d404faa88a9254d13055a1352744c93d4521a68c73467ae1)
(br 40 (k 6 12 0x48d274849b4d0b91c6655b7423892290aa24855518254a8a249736d369d438da23c89f26a02156c74845927ce8a8a909453dd0bb6b44ea7d0e3609967096609a75125a33d) (br 34 (k 5 10 0x2cca9404c75b682ad107a0cf490d342ed01569855e69a46e7ae1) (br 112 (k 7 13 0x508b260a66754044dd019f9794064635d2e368d12fe0e609f42a2d130cbf305c644d177b94e5da02ad2667196e938a78987da272349ea290d3447a6ea58b335cc193a5e304be9c479908ad982e32ee373d) (br 160 (k 6 9 0x28e99e8469c045cb642ac8f638ab5493e7d14238e342ccc7208c734cd9808c7608a1406dac6ab48ba0e85a6697a4e31e373d) (br 28 (k 6 13 0xd11c551121544713449b3d0b45b45ccf582a88dcdb6026d1522e4c360aa2172c7364d34f602ad13d645392a5a2249125c8d118882344e22a471226027d) (br 220 (k 5 9 0x3442115b01202a4c9c404d191cbc30507c495a6869b1346c80cf444d433e8daaa9891e67b21) (br 16 (k 7 15 0x31c8b1a25498eb724c91a369f92e83a7c28a5ce26da62752c2b32c8ef58d08ba4e89a843d247426864260989a8d342a4894e521306da6d02aa8632b0aa15e742c88a1a89276095180ab493a5e8d86f9089746c4e34526619215bcf49e9514055a1f53d1b4d92b5266184fcf4ad139134856fd1) (k 6 10 0x5452155491a7e8388b6080c5a2c15e71a305855e69a7d1a25987b3d0b25c9526d14e0ca02209825c8d1644b2ad))))))))))))))))))))
  · exact (br 144
(br 106
(br 137
(br 99 (k 4 5 0x14454b3c8cc552313ab3) (k 7 15 0x29d0713598abc28d365490f5382053292a6c7120ca10f6a757b3c22f3128ea18fa8bc1c92c554157826c714c94241abc4d8ee479465094b2567b3417d7a8aa82ab136928f75389294ecf41d5e51956b9107578a92752d5597ab509b42d7b22b3b4ad5e2beae256afa58af58ca3274bd939162a47122d274661eb3))
(br 131
(k 7 12 0xb5aecb319e265765e84eb3cbb12f53a82bd14e3e97a4fad68aaf4dc09b459a657a9d7629d17598b327ca95aa941c51ac88ca152b55068ab90a927ccf26ca75c9661363e94e9914ea92e5760c44727c6f48d7b1d15d1f4b52e445a164dd8c26cb985aa33122f1d578811c4998fa952e576cd)
(br 135 (k 6 10 0x1195994d4b525a18b9335c68fcc42a257aed0b598af2edc68fc9c2833d5752da19158fcec5cca7a19c650cd349e7b1d) (br 123 (k 5 12 0x24a9994eb92ac8b2f45ead4c745d1b0bd16b5561e570b) (br 160 (k 0 0 0x0) (br 150 (k 0 0 0x0) (br 138 (k 4 9 0x166bb28ab531c60549535454c51d599c70b) (br 140 (k 2 2 0x4c545) (br 139 (k 4 9 0x98a16b92f4b531caf16671c9c8f95ecd) (k 7 15 0x92a6c6b1dc4949b23d5e6999f2b1325ac7c5e942549725a93f4c556e324aa497d4d6764394a5c9255852b93a62b308d21cd2535233e8999a65590e8d988bb2d54a4f492a67315c94d4f45554e4ca7aaea6731b189f9f54d2753da28a2a653507daea7a4e97b250a3acc974fd3548e7aae97ab54ce4f0113252483aea6633cbb274b5af4a51f5872e45e93a3e9735d25ea72ba4597a63cce031d23f1b))))))))))
(br 102
(br 135
(k 7 14 0x4ecab2fe4f8bbb3b2e9b1766391c5598e5309b55976b098e5f27e6b0bb4d9dc8e9ba8a867d064b1309d4d8a544d154c5562e59e46d275dc7c4f5254767e98a2a24b4d24a8ecfd154c55e46d8e25b6d50d3149d76e312a428bb4c89b1ec6b2eca95a9a307)
(br 131
(k 8 14 0x4f5371a24ad149d0af2ed2a5a8b6acaa3cb537a28a52d67a16b3d4b5ba4fd2b8ac444a9524e92da2ada288af2dd7715e54986e3274b91733146841942af16e57a3d452754b4d1ae28f5d4cd175792b26d8642c9b4ad6e2d53345d722dd5d30d335dca4d29375aaaa264256aa5adc5950a55ab2389132194b53454b7da294748d17968b5294951364f97651952e32865491f450fb346aa52a8a9d2e69abd1ae52d3f5b99e28d86574c345d5e574c35d9731d)
(br 125
(br 136
(k 6 15 0x2c3354b5374f5151239bd9442d32418c7af95f4526e57cafa2e7c9192d4f6c79526e4dd23a2e2c9ba8b8126e2a5432bd0ba2ddc4ccbb9eac2a1a168d8b92a4c38fa6f6d2ee638af67a4713)
(br 166 (k 5 8 0x15e5ca35410de9aa46bd2a64ea9446a821757a2ad452754b0b04aabcb52ad1a2554b15) (br 160 (k 5 7 0x13f375232468fc4c5ad9e9fa462f4b6cfd239ac6c929bb0b) (br 94 (k 5 9 0x4c4a527f354bc63c8c9689bb3e6a91c4c8da5e9dc7c4fcaf33e6a92c2c929319aa4717) (br 76 (k 2 2 0x344a9) (br 184 (k 6 12 0x21699a545c98635454d8aba3926e98a7a452d4639565d96a51095559765c96a69266a51559aaba9ea8b65) (br 154 (br 82 (k 4 7 0x11b1126e9424aabc61ad485a36bb) (k 6 15 0x619365796a5d972168843128d10943b92722544126c7716ad1d094215e99a3712391145a97651072508a25d22e8d8b56ea2a919a49f912a293f85a268b9ba47d3d8aa4681)) (k 3 3 0x2bc54b0cbb))))))))
(br 151 (k 0 0 0x0) (br 133 (k 6 13 0xbd2369b24c9f8e64ba369989b5aaac55ae42d5312f5c6a313eb785ccae7e4fe3eb71524f97251b3c98ae6b09367197f2e44c96b274fc8ecce5616a92c55312decf89abc9f84124aae9b55f2663ebb) (br 138 (k 5 8 0x9ea8e9fa8b1f4948e93f93cac4d6d63e893abc8b6188d22c99294a95aa4b13) (br 139 (k 4 7 0x6395f6d23f6349c4b51fbba622bd276ea4713) (k 8 15 0x38c5ae7e58e6658d455dc7c9fa67370a0a6cd752e86495617184ea6cbb8f8cf9bc9c6ba6f230a8c964f2b0d19aa4a0894ad5ec34b49916d93ade63c959e33ca0a2325296ee12957a2c5b9726d1dc55972812a5ba15751ec7655c44974228ae3359896f33e471326e4de4e296562de94d2cb7d5cc71ba98abe271d1352a48d9b936719354fd458fa562bc47d86549726b95edd5dc6395e26caf619324d64acf0d15c66a8ecc6271b))))))))
(br 94
(br 142
(br 162 (k 5 14 0x123179bd96e2ee86af86f5ad23c69c650d5f30e7a4b59157ecb0746cf749c2956b4c913a0a6b0b) (br 154 (k 5 11 0x30d33576aa468ab4ddba4de5b0146c57d6fa5a82a1c4c89a630b) (br 82 (k 6 9 0x1ef7b44c3dcee9e946ab0ab44eaa3ca74555ba1e8ca3cae441d13af8f7b6a862ad135ba4f3709b346268ba171b) (k 8 15 0x650e62653332a0483a1e8998e9b972b716eb6a4e6f11b4da265cc8c4cca7578b748dae6197215132aea82999a228cdca651b4dcc7274aa350c72e56e3789b35cb9919144c541af89bd052b4c6ae2dd23a6889a17413453320ec3aa9d42bf4159d57574afa1e4fd5459a0e60903a51029ce56d62071e20472555273794349e468521654af61457b55b120ca9b21ea937826e99b5aba68995331d56e21eb72a64765))))
(br 154
(br 137 (k 7 15 0x8d2a85a1466b94f1f5bd5f2bcd25bd1f2bd4aa2b044da3268b2626d19345611a3a92a91b528b7c64d15868a5c853aa5014b543de8a09a25526e8da94b9d0b3c172a3a2f6f5796122457a6e4e2869b585ee2a53951c92b276f8d973a5b74a591fd392746f7a49d4b46cba5d469145714491bb2cc431ede3ed9f23) (k 8 14 0xc326caf2e4136bb0a2b8aa54b8da87314ed270fb495439d93f988e39391b5353152d274cdae4fd5e286fb495335cc2c1865c95f317d93d93c5c166c328cd229c8f2cc348aad7b6936374b50ab998fed752871b5d5e5c89f95e811f68fa3c9fb8d372e6761ba67a47950c79f99e60db4b0aa639a6e60a9432aba1491ab9938d89234df426555db8d54b2ae3b9342576e37d376630124e4d95e8da328593742d1b9da8af7))
(br 110
(br 166 (br 92 (k 3 4 0x1250eb0743d17) (k 6 15 0xa52dd2548c28c449528f528d749d315ba47b524a91847a9523dae2c6ba639924a52ada20a637d08f6ba4e295259dafa491ae9895c0d28f1d72aaa96b610a585a0f4518645d196ba8aab)) (br 184 (k 6 13 0x4c47b9f687a6297a76a50de5290260a54b514189a635516a44cb94c6ab6d14ab6a629d9ee7da1e5aaab3d28e91a8247d414bcbdb134748e0e47d517d9ee8d8fb2d61745) (br 196 (k 5 8 0x24b6b654a2d1ca2adc5064a9e91307d89c653d16a4fc1e8a516db7d) (k 7 15 0x131273450399ef5d4953d2154a5553d5c892d746d3eada42d134653d41e8a811754ed49187451d5614089ea064aa8f440651350220a94b9aea62a4aa2294b94c6aab6e84a29475451f899457b9475f636515254f6327d88db5d2744c92ae61648e2f41))))
(br 150
(k 7 12 0xb2a9b0143d1b141b59025953da3a76c311b45d0f4dd07b29a15d47549499be91741d873114d48d4129aa0b0e0e8d9ef450faa2a0e98898d4eca5f62e59646104b72da5b9a4551f54548e831308b4cc9783a3e8ca2e8d8a9a2f7d504b748e26d7)
(br 162 (k 5 10 0x26d76a58cfa0c2d3f46cf7262a0c4c2be8cd1d4348e0e8d9ef3d) (br 166 (k 6 13 0x1128f2ac9d8c8a2a520ea4ad48c8693dcfb46517938fa274ab529174057261893a9699c2d17465ae5566325) (br 146 (br 160 (k 4 7 0x10f45cd7226579ae5cacc19d6f40ad6a3b3d3f) (br 196 (k 4 7 0x2baa54fc7d4f56d13f9da2765) (br 202 (k 4 8 0x9eadaa4aaa4c91967a637d) (br 190 (k 7 15 0x27f2744d3114a4482564e6ba26b95b56622d992bd7546e6267a7e11224884d118413a10fa6857244f4426c89add4a4f6da45d01988fa991275c8fab69ae46676448bba9457ae5662baa4a7aa55b4b967a7e81) (k 4 5 0x2368ccec45eee67c4cc8aab31))))) (k 6 12 0x464beb737511952e944c891a7ebac050f41ee2b5262b190f93d545f5759de244656d98a764653b6bd948ba0f41))))))))
(br 110
(br 136
(br 78 (k 2 3 0xb929cab) (br 90 (k 4 8 0x4d93526d2a93966c324e61a26b924ebb) (br 74 (k 3 5 0x4da4ec32ccbb) (br 70 (k 3 5 0x8122c539564f95eb9) (br 68 (k 3 4 0x5da2c5da049f) (k 6 15 0x102655545508a2a8ca5d1d47d09b6199e5d89fa3ec3644730e64bae453b3cbb48d028b8af4f8bb2bd66a507124a9eaba8145d7285))))))
(br 142
(k 7 14 0x2cca71027d0ea30cbb40a844dd1b60a244b91e499365195e5396e4f99e8d0458ef012cd076193e2cd1b1870743d7667a944fd024f8fa838b35388161a66295358bae45290729d3345c8d295726788aa9d414cd76a9)
(br 82
(br 184 (k 5 10 0x9d173073ecf745d1943c9997520caf4ce022c698b0e2e8c8c322d17899ef35) (br 190 (k 5 10 0x1729f2cc952a413683ae4c31085d972219a8592747980e8454a9a8084150e243debad2a8a81) (br 196 (k 4 8 0x33cb52267da3e8da32c32ec47a8a4e9574d) (k 8 15 0x89a4f614f5455555d4c4b0b5240722d2939c6aeb4d09daec80a3283b0ccf458bb4d5661f68ba0eb94dc9d23d3e26abb2cc23ce6cf4a9a48597667859b0c55aee9a5117630cbb2ae9a2e55317667a2cb31729f34eb49396e2248b9cd861470b5c90b5da0444d31ba94352eda616aaa889b45eba19e8f664ab274879f68ba0eb9a6e842eccf458bb2156620eb92748f4f8d733d2a172152b92ac9da68848b9531b40742509172ec59977013dd0395))))
(br 70 (k 5 11 0x2ac9b27c9a93eaf29c60adc9d2a45493acf10b9aae45492b4d) (br 64 (br 154 (k 5 8 0x35c8726cbb186c12545994e549565b976a102ea5e26b9) (br 184 (k 4 10 0x5068a8aadcb326ccf2ecc317da2aaab9) (br 190 (k 5 14 0xb6aaa3a8f719cfb4fd1741d6da0ae4890da328ea8a8fac125467a74a9) (k 6 15 0x28b4130c1766196d60d14954b525a0974a2945a08a2a7a92d04bbb9044d73554b6827516daaaea92a2bad0eba12268da2e8c88551495274a2ae65395095274a9ca892d04eb89)))) (k 7 15 0x22c9f1664fad4a1255312e405495ca9452569a2566a1663e93eb51664f8faa12549d13e8ba6ab93a8954d4598fa35d3e4a9d4721a44d53eb92282ecc334966b5284a22d46d1c4852545d972752eca4a9))))))
(br 142
(br 138 (k 5 9 0xa927cb333c60aacbb0a7aa87abe8fa3c8bb32a7b45) (br 70 (k 6 14 0x3045c9d48514e46c83a046d2a48b618b946d372aca922c9f699a267847916c326ed15b8cf578ab2e44eb4582a5) (br 66 (k 5 10 0xc726c3aae45c9762235541d8660b22156bb304a2304b95085c93a9b42c551f4f2a5) (br 62 (k 6 11 0xb93045b9825c9d4609425528a650eb651a642d725d9a2608d328ad12bcbb328d12bcbbc88c146ca222c9f3c91346c40ae542a5) (br 82 (br 80 (k 5 9 0x99a0e7ba2e89cdc609665daac85c6c45d02dc93e59872b9) (k 8 15 0x36b0d5d29d331564eb4459ad65d9722ee668b92728ab7689949e9351b5d527a9d27698d770ab28c2a7a811d45da28bb13f40966c327c8793e59a9c60b4533aa86d1d4bca6755dc868a2e4fb4cf746c68b074a2ed3328a59b4517328f45d841d5293b0c9f2cc53966bb344c1aa84daac446babc8ca68d1537c89442049aae5912746a28a811ccb946c3a2670146c4593261a2f072671143e7a2d6b32e53345cca79)) (k 6 11 0x172392a4d1282d49a280a7a18e994ccd1aa9556511699a2e35caf31c874c9134dd3d2825cd14ba651ae679a255952345175998e439365047145d7275))))))
(br 138 (k 7 13 0x995944d56a6d145aec441d4955aa224c9f53d0a2ad4a1948a2a4eb588d345b47d06542549321f5811a69a8884a952c322294c9d135aa349e826e8b4d14583a564ad1a89d95113988b49c9b1525792ad31074d51144d164652ac32cc59b3d1e29a9e91a8b2a461a54b355911186679828d09cd4e6a6d1f502a5) (k 8 15 0x4eb5a1757daea7b115942e64ea2d3454e168ba1e8c8b7226b52ecb93e93f2e6da44d3a9e85bd1ea28d14e9562d555285730b45ca293b0124f0fa68ab54d4528a9d0b5ae9f45464e154b55468b4d4f41f4a21ea7b6d88a94939ae2353d576028d88fa0327858aeb5d3749e22294b3575238994da296d16a8c931aea944c4ab2e54a88d3449d4a88cf64b352260eb1346d1743e520d23ea8ad70b32a752caa8ac344e22514254d22a85dc1d1ba2ca43ac45321114ed014a952c344d1b2d)))))))
(br 138
(br 99
(br 137 (br 154 (k 6 11 0x23d6f4bc7f0b72ccce9693b5785f23d1945d3c678cfa78569428f46ca32ccaba3a4efb0a14a8c14c50a8e8a14c59ac3) (k 7 15 0x3e8ea48a84991fd271253ed5e5592d59b145bab45ba4acd25a60952348ab2658a428aea5a9956d642acb362a4e8c899236fb54b540fab8c647fb688ca56ba54895c9d199696e5b48c9f5314695ab125ea49194bc52d5f27ae92f49d394ad491175d3e821e52a4d749da936d468c52dd2796c144aed64ed574ad2fae85793256956c518a6695a59adc80aa69e2dd871d)) (br 125 (br 97 (k 5 11 0x43ac4992ecfe2c4752651154a6a8ca545b5111a49acc52a8d05d50a622852d266b2a6a22cd) (br 102 (k 6 12 0x2ad422892296ac2811a45866a98956629528d0bb4a895494bb2a4916291e56c440a3115c5523f8af93aca46a641cca3548a155976d5) (k 7 15 0x10ebb1ecb30f8e612ab1284b32a459b14ad188438be3fcfc864fc5f1a47d1ccaa1235d8ff3f4cf3221e3660c9c479815b55916246c9d315152a0e68c90251916953e84fc154d12b2944444aac55922b687b93a358a0959aad68d11b112655aaf))) (br 89 (k 6 10 0x25a4898327202888da3a90a829ab1d045d26c588a0a4c845a84996a89956abc15ea94a8c68c96ec3) (k 8 15 0x6b5ecad96c62e66b9a2c87d2d6b51c1174954e1f3b4bc45c5c57c9c1524f8d6cd479126295a05b569ab1d49caf30e021263d8a64c916af30e0b2b10fa58d330c8b3dad60d580a931d0a94ab0c56b36567723a938e6579862bd1d2664ca4acd30e22142bc91699abc2234d5e52a4790ac382a0c98a4e8cab2a6856b15278e841abccd474c30bb2dd8a56cc42ed8a4295b3d16f258884f932ad80a7612b5ad5f4f13261ced4511a2658a80c760ae3))))
(br 139
(br 102 (k 6 15 0xb5059524fe8583fae2989c73f4cd1b43d8a4456aab0c5ac91a4c66aa68a7cd5272d4a323ea9888a983b0ca7adec496f2231b54df61aa94db4c542e0eaf48c4f622a5a922be0ed7) (br 97 (k 7 14 0xfe2aa94a93142a6b2b114aacd944698b4d0816291b2903094254a3475374b5b084692a6ea0491b8a633508fa7f594c54f628b9b0ea5b4ab4a94b59aa4e2d5a61c69556c8329d531107f18c8d3152724f7d478af18a54ccc4a8ea5ab4d56536a61533349dc70116a20552af8af629a707) (br 90 (k 4 8 0x8891a609aa69abca52367191ed7) (br 98 (br 147 (k 4 7 0x4fa169599c4a51b495f695abcd3) (br 142 (k 4 9 0x34c31f295bce3a4a7b0f11e71c1c6aafb01) (k 6 15 0xb31fd1b2529a8598fb2cd2b408cb2923c47cd447d3459b542f91e95aae9e27cab4d481acabc2a6624c66a888aba6ab2a5))) (k 5 10 0xab718d749c9f508d34d54e4a4e32ac9f2cd5a35c80c9c94a3696cc52a2ccd72bd276eb04d5)))))
(br 89
(br 149
(k 7 14 0x35435552af96e2be6b38d8a26e173f0cf23cd5548e26296e4ba7f4b252718954088b264b56a8459c692b155f2a6960ae71c2d5f9fabc33c49a28ae479aa71aa6354e32191dc982b0e35a913891c7554ec9f57857b14cf35cb72d871b0cb73552f27)
(br 154
(k 6 11 0x10129298a9f274fd3b48c22e964b93b2768b26ca795a44d2d5e182b593c4c9f9494c51914c629aa61a796b0b14a2be4f95f2728b235d8812450115f61628af6792725d86fb24e5396a7da7b11)
(br 159 (k 7 15 0x11114f939af051d49529453e4e91a5e92888c9d3b48d2f4752532d1449d2540d4c2be165aa466ba4e6193b17660c9cc356df60e2c542cb7838475bb0b5b66292ca48e95e49cc52a54a5a9ae117073ec9749d866096ee325a524a4d3d259392d9896b5754f8e881104b1404792d4a1528b2a65252d55ed523a619aeab) (br 174 (k 6 11 0x44cfb41c98c2ca5ac6252afb7a1f3b25b472529db125894a515aaa6a3b2728e97a16b790b2de964b8c141d465d93b879255ec9f2d51353e4f53) (br 179 (k 5 11 0x629758596f294f43069eb5ce5314945bc8c44d0751d2f3055e42d464b97644e1f53) (br 184 (k 6 12 0x6196b2715b294e456cc49ca7a98a2d2315a6ea9b875d4c10c353e5e2b4dd4f66215edd2b6522d4ad5364f53) (br 189 (k 5 9 0x12f1310f97a945aa4b2730ca592e5d92958d874b4c193a462eccf3061f49) (br 194 (k 6 10 0x15b2915ab159450932328da3a95b1d23b0523a9eb54989396e9054465a4ed2d2224c96b2756a7b53) (br 199 (k 5 8 0x43c3055e51a1f1324b2722693b0c42e4e2b51d89a0e4961e3164749) (k 8 15 0x12d13edd1016e95f20ac54665a2d4c156a9a9525ea2a5a888dd988b593aa4253079d84dabca325e26131629834f5e4b54961e53d472f292c3c53e52a3aeb5785a460756ea5a56ca456ac4a5534a2b551d93d24c09822bd134beae276afb19463ed762952527313879454ed4d938a7a8eabc4cbb1773b42c16ec1a7af25aa4b0f48c1baa6a5b29305f685c9e93ad24e5d8c51d461b74d527aa540896d1d3114b3b5352a49caf30ca5549132ed0f42c87cec355f685c9d23a4e8c5bd0b5792f30e965d91329525878a6c94c3938a5c1cb7ac71342d231f6bc9324ed8692c9c6296a5b99e60c3e9399))))))))))
(br 149
(br 69
(br 133
(k 6 12 0x8f558252d723c9e37d3d6e67ccc35c5f23e9e53ea6b5a0e4eca2a669de444749e5bd257f29e9da7313ababc2f9452c4b52fec53555e4a4ab5b8c167cfc53d3b529aed3)
(br 166
(k 6 14 0x23d8a6099e5bccd3f0a4a0359445c64448d55aa694b0c4d62283b346296e679a64d9915fd254058666d1438d294aa9ea2a9292b5c18a6995301a29c694c753b)
(br 56
(br 105 (k 0 0 0x0) (br 103 (k 2 3 0x6aabcb1) (br 91 (k 3 5 0x62d148f2668fd4d29) (k 5 15 0x4d41c68d23c912255e4c952c50812355e3e92e4a942c108d578fab52c43055e9f26cd7))))
(br 45 (br 105 (k 2 2 0x26cd7) (br 159 (k 3 3 0x3146ba775f) (br 141 (k 4 10 0x11dafafeaf27c9b35ccf4bd1f) (k 6 15 0x14f35cb719a6bccccf0fb9983671847b14a9464b7a7b5e67afe102499325a982e32ad5335441e1ebe52e0e97abc9b)))) (br 188 (k 7 15 0xaca0a6a9325aa842551350dc58158456a5b0111a4f60ac126b110cd2549926ca1619264f9563549b30ccf65c99cd55e5a9535156e1025d2347d6091482ac260a4a4b6024d62219aa7a76c52d4a2956b73048a03) (br 221 (k 5 10 0xfe83a5ea799f4b25eb3c6c8f9ae6796f3314b61ebe23b5f4be365babd3f) (k 7 15 0x153354ab19ea919e5a983350e306c7f579264f91327d56c52a6a2adcd3464609aa4a4d562abe5b85b89f4f3ed25a59953ed25d5860abcb5136c52dd25c98e315e619ae30e6a5156f4bc3a32bd84754f62abc35e9eb70be3b96e6bd7c5bc7ccf998b52be97c4c98bec6196b118d9a7a5)))))))
(br 79
(k 6 12 0xd719e2ad6a26caba793218a66b8cd741e96af0af40956719aa35d2f3f0b735cb133cc140aa6479ab2708f354fa2bcd75a8cf2dcaf4c9014464ad31275156ab59277da4b1b)
(br 158
(k 0 0 0x0)
(br 64
(k 6 13 0x26acd2c496b4cab15e4c8d32bd56c515e6994ac1111c7af2c311d44535669ba829aa6999e2bc9b34d8a588c526a8ede586a9)
(br 59
(k 5 9 0xc334c932accd2b4c115669982c516e1a6ab38d8a3351d2037923669e9471d3586a9)
(br 54
(k 6 8 0x30c8318a61ca4579ae4a58667a3c2d8e31b0c5578a12d586e31a66299e618c52d44db0e3630cc5719aaa9)
(br 49
(k 6 12 0x6699e175111a58692abc9926c8291a348f64c8d349ad461ac4ad0af33cd3999625b98a315325a9f647466a3b8f23b791c64dd3586a9)
(br 44
(k 5 10 0x2bcd734cad2d4b113557b0460b3c66aba1f501a6b0c0facd579a62ad8a5896a4755d53586a9)
(br 39
(k 6 15 0x24c731c55e4d50b55b34202932955e3f9a648b14234b12955e69b044795e4b932558c15a94d58b0c20d5e2baa68db3c2944c8facd3555e3f92e5a9a6589ae2ace35b99e19e4ba54c535d86a9)
(br 34
(br 74 (k 6 11 0x1c624d9a38ca56290669abc34d5e3db5ccf15e6994a5899e9b10717c7f1c683578f64db0c0746b669ae619a6ab) (k 5 15 0x18a6a932af24c3e9fc6f26cd734c449ae50936c32c4b533cb7))
(br 29 (k 7 14 0x3924d4a589356689da34a5629a6af15ed719a62a6c5793647b3c47847d34258ae2f8e62f57936c3266a59a6ab07dcd46ab155e6b9a6588d32ad6a34d6e678b714280de419c75718f6a29564dd3586a9) (br 24 (k 6 11 0x34cb52b4dd3541f55e6b88f5bb344d9aa4c956c5162cf23a406f2a6b0c2647566852abc9b264ab629622bd9e162af60858cb5a5334dd11e88aa67195694d358695) (br 19 (k 6 15 0x4a59a528ba55932af2b4b535cd32c42c55e498f63a9a6c103ea98ae8d91ecf083578fe4b9a64b4cdbc85d4445a9a5292c69ac3) (br 14 (br 74 (br 97 (k 5 10 0x2632d374cd25a66a2379097718fea2a52478d6559374d) (k 5 15 0x44888a529326cab2959aaf2b4d734cb52c41cce357b04cf)) (k 4 6 0x23c6f1f469ad4fb1424da9ac3)) (k 7 12 0x2bcb12d4d72dccf136d329a62936c30c529ac34196205f7925c5b42e26314cf809ba091422224c94aaf15eab669621122e8de4994aaf34d8a14a295c61cd62af24cd36089724caf54c5746c8f67898cb457b74cd11a9699a88de4a98a51d4b1a2834a22af25dc634d5694d358695)))))))))))))))
(br 84
(br 159
(k 7 15 0x2ac8ea4e66986405371f082c463e9da1e97a16a4a035b186831ba254dd2b68ab7aa62ecb12d4c533466af2c38d8998fe85abc52ad4b12ecc3558cf6abec55902aaa9e80b5c8893320a80ced1d4bd315368a4e531a98af2d43baedab07102414753548d204a4dc5394888d20535355424d6c2554754b48d3553598a02e3)
(br 169
(k 7 14 0xcba174f57a8a618fb43d9b3314d56e76a3a8b1f29b271ba8dce4cbac26aa9a82a032d08d3752d58955374a5ac9ab311869397b49c378988d3547550a0a34c551049129545808dd14559989454052753c93cc62335)
(br 174 (k 6 13 0x165534d549d2d0d599a4e96ac46aa4e8ea84514ab8ea8eb2a9b0123b31584a7aaea3a9685a5e89919b78a54c557536c2174dd474ada28c32b4b52ecc5719ab35) (br 179 (k 6 14 0x4ec34e771f28a80c748dc8c569ae66ccc46e3aa3cc444d0b47cc534cb733cbb4588338cd7998829aac52ecb753889a76af33cbb7d8a32ed1b34d6b35) (br 184 (k 6 12 0x4ed0f46c46e76a2c7d230e33569ad6b3a669ba56ccca6a3b27236235aa71a8b3115e24689d3d1616e66b5ce3998c52dd4e29e9393eaf314bb7d84aa0ac6a34c5534469431d142cd6188d2956b35) (br 189 (k 6 11 0x6ad348d9566aa8ab11aaa128a71acaa6c04b2a9b612268c861a9efb44ec21766998a6798681292392c3898091f53e2335) (br 194 (k 6 10 0x56446b5446e62a2a031d2769ca5a8ec14b69398fa3219a811024142c27df6a1b088f2ace3516021f6a7945599894553e2335) (br 199 (k 6 9 0x5350b47523514a6c9c4154258a033323b31226a7a3249d4f23693c4d0bb08ab38d458091f3ed4f8885124f115666335) (br 79 (k 6 10 0x91d3ca72d493bec8fa1e85a46514d593a3649df74923691a4e98a762d4a73ee6ba324e9891b48c7dc9e6b99) (k 8 15 0x11944c93a96fb29d3324e91a8e838fb51e3e99a1f490d39aa9a55afa6a949719498d947534409aa43dc651d1f8dd24c7a32ae87a368fa4696a3a98913464a29c7012027da27614c5119a923e093144ca2a76a6c7c89a0e8790f9da665351d4ee3e91d276e535592c4a14c501232aca6228a8180cd511d690f53d1b4051f475234b5311426260298a2335cc888a634f4ed57534334fb35d3199a2638e3e8da469dd27468b))))))))))
(br 154
(br 69 (k 6 11 0x2d432a325098280a945086d4054a4b5830520233ce230d2934ccd5083ca95828d1827513f15b458f9458094b42e63110cd4ed3f28c8f34e3e16b113ee3652cfb46d3f85a469f) (br 64 (k 6 12 0x55a26dd11396b04a12942bd0119cd333d4a608c12a8a534a34292b4dc5f688b3485a4648d4e14562abca329cab284d533df69f) (br 59 (k 5 11 0xc32342e8da46a94cf34c1d4697d986cd15638d4a53b14669a6ad14a46b042ecab2b5f66094e9f) (br 54 (k 5 10 0x50b3438d5e4d9a646d4ec50857d8a553aec66ab4b5176405115a8af33df646d4e9f) (br 49 (k 5 8 0x12d5b56b05126690d29899a8d182569427521688a02539f69f) (br 44 (k 6 12 0x111404c114a6799a2ed5a608695a94d42c71d193c0cf1f88a628096a60d4c5d99a6096b6720294a633f16a262bb2acaf2b4b533df62ed4e9f) (br 39 (k 5 9 0x16a66c44b696a4898305131888a733ce2809828d1d4406662354e40586a510b5a923539f69f) (k 7 15 0x19a61284713048fc44629762ec8d53891285012eccf7d9112356b6705da955933542488e22d6023366220ce329d82334b515ec52ee2222260c14cf1123c95a66a945295a6696a691d44f53222415794463e808c398cfc57976608c123f1123e71a47015a91f2330bae8af2b455b14cf7d888c6d233ed4e9f))))))))
(br 113 (k 6 12 0x46b3429a1cb664512b634d8c638aec295220a2bb408af2d4e298956c520e91adc57956262af46d8a5a96f0b) (k 7 15 0x18a569f48b2d4d7494fb23e16e57a6c6b1366999e7742e9e23f451826695f2954e0e18a4a94252abca32c4c133df6495ae811ae4c5f692c6c19e57c05363b9061259391298aedf60fb62aee0ed5136a7a167d9aeab))))))))
(br 135
(br 139
(br 102 (k 5 10 0x17a54898b150b2a556e313d495c6569dc398f6af02e66297d8c99e2d4f4955624ab4aae2343) (br 147 (k 4 7 0x50cd31dc92a229494f4c616bfacce3) (br 142 (br 113 (br 99 (k 0 0 0x0) (k 5 15 0x2e440ab2529a26a95a5e9225caac8f081559729325c9f2b645a16b3)) (k 7 15 0xc52a43167b5b068b14a9add252546425eb77f296addcc629a66897a5c9aa63d0c27cbd1cc93558f645d3c539a26998e6b05f21c73156358f7435388b1ce9e20da677054a9d8a6897a2f4b95798e8f29ea1816d8a31d74972bac5d0c3d8b6a9ad9734585792252b14632a69624bab64c9ca7ea1d2c2f541a7a7ea5a2e16b3)) (k 6 15 0xd53745984cacd7d1bc815ad1150ca5ab63d9a6a7a78a4cb6c6acabc17a629a7254f4dd98a22a51ba5e9aa354dd4c45995f0b06b38d0b16a57aae9ec534e4ab9))))
(br 104
(br 130 (k 6 13 0xb72cc2dc8d1f652574bd929494bd3b50cacd4e5b1323692a22a50be348e64d8da3aa823eab25e899a5eab166e346d4b1d252478d3a998f27) (k 8 15 0x2f67693962a52d45ea4e18b1319e9dc9d3f94a632d24e5296b112529ca62222ab96aaa4f52944d8ecd17a2d42ccb7ac8cf20a622f8d2bd2442ccb7ac89db2a96261232909d46d4a2dd2e246629faacc766869d4c9d216a5b8cc793c94639a6678cd5b9665e8872dc732f463b36aa19b392ca9c97b31505550ad1cccdaab1a9cd24ea154cd2529ee649ee344697b391565b98259d2426d664487d60a0f7b16626d4e445576702f96eab669533f0c729cab9896e8389159d758a0e648b14a72dc275194daf45b942cd928b3334c12bab39165994946539614aad64a9be93d42d3344f32ab10653ace59841a2cb3558c890339565114edbc4fcc124415a2c975593e22d663eb8c71c6d4b1d))
(br 99
(br 137 (k 6 11 0x1292d697a9e559168d95535424566c5ae95516660b16931d25e9389922d6667983052d65591656cb333ea62248b46d23bd94349e922e6c5316bd9168dc66cf25) (br 89 (k 6 11 0x22d324991ec52a51909953d312d8f69d916af13bae8af92a932709d4c84cb14852564a82a4424a932a4916292a4e8c2b9) (br 161 (k 5 9 0x6291b1d4c52d4451911d4399a5c8e623b5b62d6b24aab57a4e4667683) (br 65 (k 4 6 0xcd4c4918c59fabf1d46527) (k 6 15 0x358f645d34ada76a493b5af0a44549b8acf312245c99a9884f9173f48c89172c115e5da4a8897a4455a4ccc58aa894b54cbb939528cb8c45905475c677)))))
(br 94
(br 140 (k 5 8 0x11d376e281504b14c4928a0df5a19d94a4ed2d8989b4ee4f53) (br 142 (k 7 13 0x29dc68d957494cc5c90b8d8e32b25baacd546e7f311c6559728d95946d232de7f4114a3ea364eb04ad90523725556925059946c71a36558e32acc349c09494cce246c9d60dec4cd417186f6aa3614ee32e4ab46d31504c1a4dc4b5ae298a8260837b8cd546e7f672b21669fa0e811bca1a93592de824e4792356955541b88b90deacb8c50eb2ad8de85b56635d) (br 150 (k 5 9 0x2c47d2b2b68fa93d25312b23e889d05514d941544c193a775324b3f27ea9abacd) (k 7 15 0x11f4bc9c9515065e8fc4c8fa7b270ea49d4f526d253e7228313294cd18f5e4b340d641e50327c08e21659ca8297c4c97c9d49a88a48ff132a727588a514fa9c4ca0b36ce56489a1693972b124e2cce36949d8997351ae8af294cd9fc94a0ab2566ea56541544da66a9a5654dae8b93551bb39475067f31))))
(br 89
(br 164 (k 6 13 0x24e5c95edd0dd254b5295725464e89c9417257ca5bb314e45790258a632d2529ca768991397a5b050c1156a924421dc655a658a2a4b95c5412860a23cab56862b8cb72accf2e54b1d) (k 8 15 0x9ca765466250e5a91d3cb5504adaea5796e19940b15432de3a376632511394a4e16f134f65a53ca549e222951349d418c84092a4469eb91515daf64e6165ce972717b4d95645a971392d4c4753b4c523a7a82bc92946527a9dc492a728ca5e15645a96a7c96264a52f29f1d5045d9ee8ec94a0b0e92cc67f6705aaee86b1956314a92de9653eb61bb3185a763542958a5a96e6ac4c27a9faa2b6a6cc592a7289a5eb91874b5515d8bb58ef685a97274eea75d))
(br 140 (k 0 0 0x0) (br 159 (br 74 (k 4 6 0xa6c452d4c4a79c683a632926325) (br 69 (k 5 8 0x47ca920c8fcecaf1766a9a7071315d95a559625a952e3) (br 64 (k 6 13 0x10b4b49d1ba4e99a528ea6a9f57923a96dac669ab410d55d95657a642bcb78e8e3a7c942e49d3551b8e9ba96a22a9) (br 59 (k 5 9 0x1daa6265568dc7c4dd0d07176e30b92acd546e3a53e0aa9) (k 7 15 0x88ab2ab34ca0a4a19b25504b55c8b9b0929a991f5cd678d85cc45569b23eb98ab2769ea19ac2ad3649499a1a0c19a6f4d84d8ff4d5e4715d89297556e31c647529295115d96f0705ccc53648e9e8f898ae56154cd5839c6a9))))) (k 4 6 0x12d1722835b44e36295571d))))))))
(br 141
(br 130
(br 99 (k 6 11 0x12f4741765f71ab6959f656c8738cf73f44c475274791d3b8af22df628e26cf26a2e65635ab62e5f622d2f34626c1) (br 104 (br 96 (k 5 7 0x13b4743b94e5199f1310650956518852954ec3095529424f56a4653d5e537538b547546d7) (k 7 15 0xc349d1335c62954910896b8c3b193648a8a2aca789853b14bd8e8be35d1d36d6c9ea3a1fd2f17c8f27ec616a62cf46d2f48fd6cb6afa5e8fa8ee8455e4c9ea3a93a7699e14b649d1d4ce162328eacf7727a8e9264fcad355266ea513654a3a35d7a6291d5582fe3c5895651cdd873f11e5193649d1d4f94222d4e29d5214e45aa6730c49f58926cf)) (br 149 (k 7 14 0x2f53d052af467b752d548bd4b66a8c9a745060af52dac92d4a952c31255e98669a6a8cb5c9791e374a53055e718a9619ae2f52567c4c618734d8c1629a6244a127f4154c7433d3a969ba33d3e375524957b27) (br 94 (br 159 (k 5 10 0x2b6b3a3e20ce39bb0caf0c38fa6f2728260c748fcec5064a4967aa4a6ed7) (br 164 (k 5 9 0x9f04189ab2a29728eb3c9d93da2a3add2169bac226692d44a2a5) (k 8 15 0x151584c11516e99e528a760a2ca0902b09827712767ab6529829f1614f63e06eb7c7efeb98c3294b97d9778991335eb7530b59a9355855960b0258d0b4dea258e649ea4aad9f68995116a99b066b8f1194e55960902b0a8250581544511c4af9f699b06a78513d5863ebfae67da26ad98f58d0b217412176122653b066b7b2829ca7a0b95159e2dac335c9f2e6b66e9c5415847d91653a66812b6aaa7a9bb066b7127aa2a72929455456115e4fb066b67))) (k 7 13 0xcf294a2b74e31275464a1bd11a085dc9df6137a0db48d274dd475533f16a628834287dc9cd73691a96830511504da5071b6d5f5451854dd832d14262a82608da1a74a49a8add4a8888b5b8a82baa8b6d17262b7467cb55335)))))
(br 136
(k 8 15 0x95b0ca59773109d4f67e3458ea9d14b4a824c52746b3a9fa8a5a8b5be9315152727eb533d5a9ecd4694a54c563628c758ea231eda226bea835b5b527296baafaa0cc4998d7634ad54682cf2633f9a931294b52825a94a144b92be7ea91314de829f2629194ad10cf48e6e48dc69ea26c714b53a2b348ba565d91316ac335d1245c66a4f2b98a462b457a6e61cacb131c9d3459f2d186679134dc99cad5229d414ad3e132c3a829f15595936a99f895a267194ec533c28b555293f66b0da24d4418d65ccac8f25647d9c91b8c67c4d8f1d1866ba3e6792718a2b59a3357619e6230e4e24e695acd52a26a959f8af26b3158cd749e2edd)
(br 125
(br 140 (k 5 9 0x19e60a46529ab450bd9a9a31308fa5eabaf66a2f67a96cc527) (br 171 (k 0 0 0x0) (br 150 (k 4 7 0x3149f5252726293c5d2b22f29) (k 6 15 0x123a2a6ac527ad537444d7a6a895af6b2948fe294cd44d8a131a9a8e91a7ebd4ad362fab59274156547938cd374254ab1a5a55d59a9e9ba5ed049117a939ba89d4449d4b545755e99a6ecc66b25))))
(br 133 (k 7 12 0x45cd1a4b5c304b95195ee3073559762f8d6304b90e643aad0627cab6b8a324dc73723e6b8a8af49892250a566a2a335b386baf49f5cc2957ae3a4855af45e99ab52c4cf6883bb5c93b8e2f251339a91d495a2494dd8bca4515419aa66928bd495a319) (br 159 (k 0 0 0x0) (br 93 (k 0 0 0x0) (br 137 (k 8 15 0xddb4a4eb1ebdace5446ee958f9aaf4a09625045674a5293b512c57a45cac35ccf4c4a55e9414e99ad113567b1c53932294c561a823046094e98cd5255057a5ad41494a0a6c45952c335ccf9588f2bd2f304cf638afa72b3a5f5b19f790de67dbda31d15f9598e9d8a0aa4c734467982a0cd63b2d18630d2524b412633526b7118692d9d7a2f5412c4c51354b57ac35495f0cfa2a6b4116267c946ea5ac3959256385ecd49ac952d68c649595e3466267863cb51d609bb29) (k 5 7 0x71a631d4b5250c59e85ca62a792d6c3353157a4f2b))))))))
(br 123
(br 128
(br 136 (k 6 10 0x4acd45b8c59a96a96aa4939372acb99facd5d0b362a5a9ed4c44d8a4a91348d5ac713a56aba5aa7b17) (br 137 (br 142 (k 5 13 0x95cdd3b1175ad5d5266aa0a4657e624d66e9dd2ca4862d25419acb45998f45) (br 150 (k 5 8 0x48d8a5696b3526aaea76a99532a891cd4d248cfabd) (k 6 15 0x31a314acaf4ad2d45ae969613727b785ad2ec62b6eaae85f54aacaf452a82acad6a2282d2afabd2345e91aa5356733505ba2cb545e6a4caaa4dd55a0a62dd12a5998f45))) (br 163 (k 0 0 0x0) (br 139 (k 6 13 0x4d54d4f53918b2550d2b18a63983312e447966519a671c9c2ce6a928b95a93562b0ca6a6aa08c5d3c771ad7356cb329ec7cae964aeae38e4e56d4f47e7f1d) (br 145 (k 4 9 0x2e52d1c66aa3e9ba6aa498e55d2d52e571d) (k 7 15 0x29460cc52d17d505374b57ac32e44cd1f4dd675e93b47d45a493726ebd9f93f52d3e11f374fd2f20ce363862cdd6615e6996ec533cb930471a6ebd156628895ba6ac718e274839baa4aea82b395c746193517a9bcfd2b2569ba7c4c986b38ec9c9f93f5998e14ab714aa0b14d395ace282bd244a53166a4fc9bcd63f25))))))
(br 136
(br 142 (k 6 12 0x47d3723e9baa49b94e6788fa66ab18a479a66694e6795b3754cd49399e18b3733cb99faba4e95ab32c698a5aab9359ba6691aba16641cde7ec7) (br 102 (k 6 12 0x33c559264c55e6793749d3f350e326cad9aaa453d5f4fc7f27f1f44d564f95f1708326d4a47c9b23d6ed10b7458d63d956c7) (k 8 15 0x14aa2b0cd316754da249d6f9f98e294ad5b54b4c49bc9c93aa3135166a344b34d51722e59b0c39ae49b2be7ac52269393657854a9693c5c49edaa2cd44dcfd8a21c9126cea45cfa24ec54686896d49d459aa7ec54a89b18a5b99eaf4e868c4d3d4dd6b2d26a4d522689025c932232689749f9726d28a9a9314662f6d4f54a2e4c531d7d4f50a3e8d12e47d117a6a5a3eb152a4fcd11a28ba953a45cd14d56b25)))
(br 133
(k 8 15 0xd32bc5cb7427cd15b95e67b342d6568bb544dca0a565628a57a769c93b93cad3e0816aa6f2b5eca4d9c58a72a8d74a8cd57a256a1906af27ca334e2e294b5244b717a94b3da229a4ad249ab14cf3445785345d7252af5672515e699455b99e292b9136c52bcb7548abafe9fa4f2b183374f9712de9bd04c15e92b29eadabe95aae51c4e2e29420702b88afa0a62c52dc9293a52ae4a08e2b8af42be2e29b05671d1669a9355b55eb192528b3589a620c15068b2b4cc99c5e3b19)
(br 140 (k 7 15 0x47af4478a62fb14c129c304bd2cd2931d2baba5a29eab38d3331e731d13356d578ed8c55d398ea5a6ecc44e66a272a58ea5a92859aace354d8ac32572717a9194745d6524ea8d064a9483155f68ac2a0af4505611c4c13457a62ce66a15b5dd7b53315354a65a15d4acfabd22ca92cd2d4952911692cd5176e8b598eada6f4f48c9ba57570c195a6b454b63b13) (br 142 (br 139 (br 165 (k 5 10 0xb92f4c727a4969ea4a9ca79875b18a93952b3063dc4c19aa4aa0a5a94c4cc5a9e57b1e9493f2b) (br 149 (k 3 5 0x16961cc8cb469ccd27) (k 7 15 0xb1966b3a7ec993f2ba814d736abb169695789aac8face5791ec5ccca7a4a89decb894247d13524c0cf5024fd336088fa2771304564d435b15271d889e048fa2771266c12591f44cb64fd5d55d2d4cd176b2829896353d1f9f93144eae47e675b))) (k 7 12 0xd5314b30c3b7a6e968a52b567352721c69bcd55da094156448d0349b88e260af448cc16294f48ca7a933b5b8ab548c5304bd2b66ac719e9aa9e9b859b7ebbd3c6654550529a7abc549678f33e969696b53eaf2b)) (br 143 (k 5 6 0x60a4ad12ba9aaf4a92f6c5a562b7514fc55a46a1ce64b17) (br 137 (k 7 15 0x24666cd49aa2edd24667b5495aaa9a8cda4a529888babcadd3ccf9c935b789aa82cd274ddb493126a98a534bae82d6b22acc79aa82bd6356d17a52b3529256dda88a0a5266b45492f63f98aa8cae8a2826acac61c5c6a9673593c94958c549d518ba469d8b3376532d) (k 6 13 0x374cd50d2b151628a0922a8b146334d7250d3f4e44a4c7a7d2d86314e350d2b6692b38e4f251ba92cc449ce3334c34c64b2d))))))))
(br 147
(br 136
(br 139
(k 6 13 0x14d50d334fc57d5753e6aaea4a5ed7755d53969bb2b12b50d13579ae4f9a659e2c53e6a6e9a62ccb5969ac5472ed5b0680ade99dac11eaf63e56a795f89a874b)
(br 104
(k 7 12 0xa1a276f47d3314550ea69aa7e1a753516d69b0d333cb34de2c54ccf4d65a54ec64ea7f7b31e6393e598d39a999bdaa69fd2c968a52cccf4fef230cb3584e354e8e99a3f2b0d31e49d9299a4fccf2ce3b0b)
(br 99
(k 7 13 0xece309d578975ca4cb318a8e9cc4cca671b34c3095abccd21e824ae663164a6192c4acde4c84ca74873364a6196c2dcb34acde274cd92a66619aca1a7e11e59abcb930e56186b3169a7a3e967b27ea99c62e566bb)
(br 149 (k 7 14 0xfa9296a41552b90b5266e254a749690b47d3f531a6679873710527ea617280a7cc39b9b4e30fe699625c99a2a5ae719867715e58972475528119a6b898abd729b8c571871abd8609d8295a66ae53767a545a93e2e4c32194f33f2628eb938ef6374b5326a8d8553172e3578c51c6a9a6f250dc53184b5264cf2dcb630d2eb3) (br 159 (br 89 (k 5 8 0x1ec9b5ec1bcb55c93753d0294aecb9d1c2d66f0b) (br 84 (k 4 10 0x475058fae45cd0c812753720cd7) (br 79 (br 78 (k 0 0 0x0) (br 148 (k 2 3 0x6bd3d5d) (k 6 15 0x2bc8333e4ab92d42958a5884dc94b55cc7c10e2faeccf42d1f176b919d3623ebb358bb3b9474f35c1dd76679ae419a737))) (k 1 1 0xd7)))) (k 7 12 0x5696a7919ca597671abd2d14f47d373791f53d554dd6a1e4d32be4a9f18a5c9251853e81176b189b42d1e31e87264c35794335caf53d3e2d6be49412ad4c353c5464a61965299a935476e22a271aecd730cb716a96cd6bab315118b4125a46a3a66b0ca691252966b54ce6aa9))))))
(br 130
(br 159
(k 8 14 0x619a33d2d680adf4f1773716b1fccf53e032b16a5d98a2a6a1a775d53cb1ae6fb4f8d5958cf30cbb5e95d4d501545454b54120c5dbed524a45f4dda31f137aeaaaa78c754d6f2033d26b1f346d229f6f47c9badd3551e821aea7dbd834f5479c8d554d374d49f344c7a8c9413a5ca7c52972bd2a4d18f906aa9662f49aa8b552c294db4d11674f47df6106b70d151acc52ec2bb9b941535992c2a7d14d54de570b)
(br 154 (br 146 (k 5 9 0xae9baa6d4c815f43452a6297ac728269a02b92a337) (k 7 15 0x8d5752dbcb3c468da9330ad0eac53d72a98fb63a6f9719e59ad38d16a689f7472a61874b3ed8f5119e6eca4a78f76f04ad4d452e6d24ec7b1732b2ed8213695af4a92e4c32ed9e4ccfb30dba54c6ed1537152b9a6c7c24a9a2f6824ad452e5294dd6a3149baedf63ee66585374a5a30b)) (br 149 (br 99 (k 5 9 0x53c5999f794f569167010c32f73a51d2a3fc944cd5e51d2261c644b982c1aa653c733068f13) (br 89 (k 6 12 0x29e4313e67a9f9310b4f99f7b14b3ec992d4be2d4fb267264653d4754262d9954e4a5ee76af08fafa9e679254ed5e5b2fe8589930d5e30d53af893204b742d3e97) (br 87 (br 84 (k 3 5 0x153354a14ecb7) (k 6 15 0x1834554cd50cfa2a7650a2654cd54ce32968892964a951ba44982304dd4a9149d93c33cc13752a632666a9b467972608972943eb3cc15ea04b0a8aa99aa9f)) (k 6 13 0x47c5648139a7c8f0b94fa4c9b0da33a5a6086b9cc833f92e4b4833057a4dda254adc5c982cf12a5e952c308d5296a4f8a533d52515a2d3)))) (k 8 15 0x619011444ca04b1c291dd0acc2f8b19296e4951d4656769163664ce578f2a8b7431a9e26c8317ef65993ecf1395c502a51192952a59b049b937515293b9452767dcdd294f88599c97598b352c94a6cfb26ea3c2f1e4a561c294519f29bdb44167734dd4f464a7c745dc977d99ea5c4ebac733211c61226af4d889abe169da965d8bb19e85a765dabc5464a61e649bd2d664b54149426ef6b1a962d8b55192e5dacd2a13753e4a8cacd3e2ec4e6168cacd5229e8fdac294cf2cd378b5ec99a530b24a89d2cacceda24dd1353d8f53))))
(br 140
(k 6 14 0x54c4b57a949aa2635330d5f48f36549a29b5c5171ec6e9476aae296cac45d6d1c67a2f545554c54a65a929aafb)
(br 142
(br 139 (k 5 8 0x519aee31674f1aa71cac31cd595a86a79ae42dc701) (br 128 (br 99 (k 5 11 0x53d371669ba865b166619aca7dac5656ba2a4a9a97a629aa61cac599c6bb) (k 7 15 0x35d7229e991f541495c653d4347daa9b8c52bc5291a5e95ab926e9d3553f3f0e33557b4915e5768299a4a4dd8635c27e4937d3d254fcd4578c134caf4fcac27ea52b68a9b955514c5295724ad3aa928a6b93f2bd2d378a6354534b949505954ac6a98b5d5ad32199aa96baecfd59296af92f2b4d64a374bd25d86b3)) (k 7 13 0x494a90c9d14d54d63eaa87728c6b20e6e71cfca2a6e6a85b95e60a049d23c92ae53f2b1325065653499a78a0a764ab32663ea7238d371f41847d5b9145756e99a08e2b8982bd13f34cc19b9714e53a27e3c982b728cb371a52d1)))
(br 128
(br 139 (k 6 14 0x29431aa8d04989837d23447ad57a56cd45ed7463b14295663995e2cdc669b544c53f5e85e98b595297d655aa5f55156493a0871cfd319ac9423e6add) (br 145 (k 3 5 0xa096a7dcd52d) (br 158 (k 0 0 0x0) (br 137 (k 6 15 0x14931c2bc613ecb358cc15e8619f6bd2354a182bd569313edaa2cc953056b3526b450819a9522de8f4dc60d4d7a51656dd0b531545a0a5e2de9b922a2b748d30456b3e6b2d) (k 7 15 0x564528bb33daa375033525b2b2a69f93f3066a6a9376e9414d65abd08d284b53766a4d65a20571264a5a2aa45b6823754126e6ebec27eb0abdf6bd0a53053f4dd7a569baaead5339a8408eb412946eabb35a284cacd2b2f5aa2f49f505592bb2b17aaecd64b0b)))))
(br 133 (br 146 (br 105 (k 4 6 0x4fa94d52824f8ef2b45c588a5628a6a956ed1) (br 78 (k 5 8 0x2c4d5205412542dc815be82bd166d1282a6a9717) (k 7 15 0x644bd6049aad24ccc4d112b45daa54d2ba29c620499355355e5413c8d12ae1c2d535ae8b5a69494d5ba6689b973355e8bd45dab510a090258aa35318d7b575355e89a9aabd958b93562e26b5d5344c90216682bd598812253eaf))) (k 5 10 0x18add5146e9aa409f65aa67350975bd494fdba534936a8d5314b59aacc9a9aa6ec5c6699ed1)) (k 7 14 0xad4f45acd4dd3542e4c738ef29eaa24bd514fd6bb7c945655d9a97796a8aaa84d566bba46c53549ab75f629f4b3589aaccc5a86a5c5cf62b4b7a8f3554d9b19ed14d93116a6e94a25f51604d11532d6a24bd47b79b57b5914954ef24ad49a3895af4d145ea34128268a62262bd575692dedda8cd429531a39c6d592c4c5aea61ecfb5e9531f)))))))
(br 153
(br 136
(br 139 (k 6 12 0xafaf631caf628afa196db4aa29e8a9aeb3426ea95459a2bd8a5acb42bd86af972a18af62a32dd0cdb188b5b5af35) (br 99 (k 7 13 0xb911e2a4b75c89d68b343a90a9aa34559764ea6a1727554835973314a53546a5428ab6a46ca4aa7a9a8955797226e95aa4ab2dd3566ab45ca3a59d534ae6253c96a4afb4ae7e2bc57c75124fe46c513f5b4cf25d635ca8a2358705) (br 104 (k 7 15 0x1f49d2d535314ad0b508b5aade5a528b52de4ad718b3108d4dce3515911a719528ab29cd362c741dce622d6e2ad1e71847d6e8b6b9262d4b1add2e2dd46cd1625496e5394622c851e44328cd31a65193c6725d1e26e8fb784dd178b1176b56d2b8f835a2c6725ca39fb0c4e95acf) (br 149 (br 74 (k 6 9 0x4952d15d57a7e4b552858c362d643ed8957972335ae2bd8667d3c46b02baa8233dba628c533e5b31) (k 7 15 0x4dd3138e3a9ea0b7115a41d745a90a5298a4de3a2e60aa908ba7cd44dcaf2e4e38e8cf1866299e8ba791d4f52d37662591522a5ae5ca3a314dd9898c5c93a71a6e4a467cdce3275166d03717cb12dc97152c335ccf459a6274a92c4b925cab35ce6771862a59a6b8e38e97281)) (br 154 (br 69 (k 4 9 0xc333430cb533e9e6b99a9525a66d151d) (k 7 15 0x3753d08f9ae71dee9e534cfa28ec3eec6c5a9e5354fa2d4c968a515296d34893769e6b84bd6d4d294cfa293ca78fb35ec73f11e53c74669ae38d19a2a3a6319a6b96f4a55359d3fa7a3a6d1866295a4fd9a5c9ae47d1954a3a7725a6e896b15053355281)) (k 4 9 0x23e57b356514366cc55d1866bcb46bc7505))))))
(br 130
(br 142 (k 7 12 0x5b9865599e5794233c44abc8f548a940cacc0a828092e6798223c972accf1c6ababe5620457c0581305419faf44fc95d3cc54bcee19f2b41897478971ed19315c6c71524a51a5e847dbd995143988b2795251a973738d4ad1) (br 92 (k 5 14 0x14d3743754d38c9da28e39a89d376569e897504b14057b1f4bd2931c63a6a4d4c542c712c57b25) (br 97 (br 146 (k 5 10 0xa5253352dc80aa24b5a25e98f590c72f6b38115131cb7acddc94a6a63a7f6d1c69498f3b) (br 148 (k 0 0 0x0) (br 149 (k 4 8 0x53c6254d50e8a719874fcd3a7c7d07) (k 7 15 0x15ee350d3753ca91bcb71c73531ca29c60dd8764d6f2ec6794e3ba8c46a5d7a12ebd9f85d1f46d26a8d1165192ebd2929bcf5a25145b92ee320ca754c7c9e9538cc1c5bcc75166b2f2b29aa7e5657a564b75ada32d)))) (k 6 11 0x1351a25ec952f42c4ec64688b72a57a5445eb45358ca5e2dd19959015461745047d16562867dd14a79c7354acc718f3b8ca5a162bd31c47a8653d3e4aaf))))
(br 131 (k 5 12 0x11f48d171a29192d48e2f290b8d4d234ed419e9ba969aa8b9a319) (br 125 (k 5 10 0x12a54d153b4c44d64a68c2d2948d2d1aa26b4f4955e1a2a59da6319) (br 133 (br 107 (k 6 15 0xa4a028ea525266e8ba3c44a624391e2f4cd08eaf5353452b27add16498de4752569d3c8e96a66a4aaf1a61f92b54d2e57d7c3995e2bd2930516cf) (k 7 12 0x6799ad154d4923b3f08f55c5c4b9262533f23d565bb163991d5155f2b27e8b93f57ccf95d9c09e8b5b8de5c8f6558475a26754d494fc27a7e339a667cacee345314052b4a45e94667c74b923294a3a54a6aaf47d3c2a5175792b2bd9e5d8d743)) (k 8 15 0x4e52b51430d2b35ca96e96a2dec354cd72e57aa0cd4619415ea632d17ad51ae2dc57986a99582ed41315baa99a8c53545ca6e6a98b3f15f2b0a72b68fb79c65c9ab355e86f4fc9f8de979dcafb1eb7a7e37a6e83040aa4b74d69e9ba3c9ab8d8f1d0b750cc54fd355e8c52945756e3892b62af5358ec9435d7aa498f232826ea7a17a52d645e8af2d4c16eb5e6a5d46ecd446952a517a52b54306bac0b163b17))))))
(br 159
(br 150 (k 8 15 0x4d5434c4a7a4a988c326acd495317dc5caca9e98cad2f1434acd788c8d1f13795c753b22e9d9172cc9491f56d5fa289b21dab415542a68aaa98ad10ea62b0471a3e6acc63a2a48b254b3286afcdca7a8a5163a6ea0466a74a297bacca62307135535318fa469d9112dec9976a5daca29c663d3ca2a6b410c762aeaaaa6b5d8ec04a4a522c335626b2bbadaa2a9e16eb5dbd932d695d75ae38d452869d354549a31f2b73b1a280cdc80a82b4cad2f8e90735d2b8893b5b64b05) (br 130 (k 5 11 0x29eb956d4329e9dcad374d453e6ea1845a8669d3c7d30c4de1669d060e97c749da6ea7a3b25) (br 146 (k 3 7 0xa7a7698c057d4a51d) (br 142 (k 7 15 0x2cca94d4629aa5e9f45269e20d498fa6e8b26e419c64d99e598aba9535519a6d117a9bd0446afa669ba0debd42850b8c9d2e54a2bcbb2cca92f4d16289f11abeb46cb074bc71a960fe4baac4bacc83b4ca7abe171731d23) (k 5 11 0x1af353763e97a4695c043765307066ca66aaac2d31)))))
(br 162
(br 156 (br 128 (k 3 6 0x26b2b42d3147d25) (k 7 15 0x1250d194c4c85cad374bd2347d3518e315a21a26094692a1971345419a9414d6171d4c45ea569a89aa56af23ab2a6a5e9626ab1c57a9f5789c6494a569aa624ad3549632fb1ba0c15e99a6ed25410a334cca2a4cd28a82d18e8aeaf4d18ca630729e9b89da6ebd4acc74d6322aeb1af4c72972b4d62697935948c72e2c0d263b05)) (br 149 (k 5 9 0x27ccf24b4b0a5c760e8ca8e92abc80a4692a32a39f682b1c8ea0a92a32d3) (br 169 (k 4 8 0x1770540431ccda7aae8fc4d3b2272f) (k 6 15 0x3a98a82c75232268ca0a44c9f88cd489a3a82a0216fa7a76a592e9bc4cbb4bd239aacc4d6268ea4a8caf494a029291382a3288b1c33455204bd3163a9aa4a7d863c4c651f4bd4760a8ca22d1))))
(br 165
(br 150
(br 139 (k 6 14 0x14f494a89aa62866d44c594c4c1668127d5e558fe639a26994d3758653457b752366c44669a7072de839aab2a531d) (br 131 (k 5 8 0x17b2cc414d5a4c744c5498eb4523444899ae989aa8ea6f2b) (br 136 (k 6 12 0x15f1ba67ade63cd461a3a57d835566244eee584e331e9f2b54c4c656a9adefb2634711d34e56a9cdd23) (k 7 15 0x12b4ed6f54c5955b2b6a8d245f4e3a7a6f352be9bd4e2653c609c6adc4e5697c1419f4f63a6e68aa653e6b2913526aaeabea9aaf6d1f44ca462644e5698a5f0114f57557554c8dbc68ca49cd9626525351c72b4dd3b80a5f1d04598e59a574f89adea3a5f23))))
(br 130 (k 5 10 0x4d64b0b18e9a97aa49531341cac8b74d62683cad2f1871876334e931d) (br 131 (k 4 6 0x13a27457ae62e53e6e38d37596931d) (br 142 (k 6 12 0x29e68a4b490cf56e9f350b799ec7b394f2e268ad36f9a96330692526af134dd230c1a7a6ea187f23c32912af1695dede94d3e269ec5d2f) (br 133 (k 5 11 0x6159317d3562e45d5f4eea6a4c94a7cdd5526b2953531) (k 6 15 0x56d475791751ede1fd4367a9f1334d370bd2ccc13754d8ba569eaaa294d54d64a9dc041fccf89a5f234c4a78dd5562729))))))
(br 168
(br 150 (br 105 (k 4 7 0x20241c9d82b5c6296ac34ed31) (k 7 15 0x202b555535414d54c422dae4892341d362f4dd61a629d99a45eae53cc34eccd22e91d5ef622f631a25e99f1330ccd4eedea317aa4a2e9a89a91659c4c89a231741c89ceede167134ed072326ac5ec6af22292a0297a0a272ae8e654b14b79524bab4314e6bd8991348e76988bd6186ac954729a9aa4a62a471166b1c4c63e8c99a9da4688a0ebb)) (br 130 (k 4 8 0x11325ec741d494d50b22729226a1a6e5d9a725) (k 6 15 0x89a2e7d98a152aaafabd234a52d6033522ed520edd20f3d13d555aa6ecc46ec648b8cd355014658e5d9a725)))
(br 171
(br 150 (br 130 (k 5 8 0xa7cad0712ea49a2a9a5663c4c9ba5e609a263a571d) (br 128 (k 4 6 0x2626bc453b153a0a2313135314b36393b1d) (br 125 (k 4 9 0xb2a62aaaf4c54d4d50a95062e95aa69ac4549) (k 6 15 0x345530a3a7b5918a6ecc4b29baadd3d1395a6e9aa471126eada46524d14ae271d1a2619aea793b4a42f4d54452957d4e2697c6466855ce5534ad315254189c5c505318ea52889a25ad5b8ba5707)))) (k 7 12 0x4752b1378e883c74e38ba570b0d5859ba8e98e8bca418263d3d2f25c42cab8b97a63abe3aaac4cfb1354f4dd8ba1689c0435d4f5792e53d634d4c78ca5e52454d5f2b31e2644e52304a1b024fa6f4931e3b05))
(br 174
(br 150 (br 105 (k 5 13 0x565a254a3b1f4ed2b2570749494c5d1920e92c0511) (br 99 (k 6 14 0x12b50d474dd254c53b33433e9eb1aeeb79824b8b33062e988c133d319bc4c2cccf25d3789a4b0514f89a56a3a4b0126289a86a3ac6b79354962f11) (k 7 15 0x2b25b95f5666b1f2028ca23531ba67966ada0e7dcdc83a231722259d1d3b0a9d3c182bd68c8b2ce9ea4dbe264651d97897a768ca8ebd83860c937d9562a4c5ad8adc4cfb446f74f111b7d4e2e95abc475312c68ec163e09f4dcd55ec74b383a52929358ca22bb))) (k 7 15 0xdd2769ba2e85c75311bb1923a9aa530522e82c04495314652951e165bc92a3a949534f24a94d1e2620a6ec645ea76bec75298388e9f7355248eaf65e1354961644cfbbdd3c7dcbd438ba56af10b4066aa491d4c51f5850b23b05495015eaec17b353160a92a620cfa7a8697a6f138e858eb64588bbdc4d2b4c6328b889a57197da02c7052a2f1d4d48ea6257b14b53561682868a2f1d4acb54160ed3))
(br 177
(br 150 (br 139 (k 5 12 0x23d073ec61c4422d7b2266baacfba7abe2a45f336b697abc57a5cb5ab67d89788b1cd3) (br 169 (k 4 10 0x2ec9498f1323e66bed3151c89c05194453b) (br 104 (k 4 10 0x53e3e6798f133ed1941c97a6e9da468cb4d11) (k 6 15 0x11348c8ea3244e0a88cd49f089a0a7da22a3a773557b0abd92e5dacc4dd3b35d05504fb9aa4689889a0a7dcd5474ed5e8caf448d194ed477d98648d5f51e92c7)))) (k 7 15 0x42d193755526a4d6526ec4d074c48ccf491a6e22d8e4d5494bd5e2de9bd260e0a3a7a82aca86bd8f7138b823d5e4b9a6a1c5cd185c7414a5caf4bb34e3e859858ba4648d0747e9a17651a3e91aa7356e91342eaa9ec0431e3244d433ed3b9a8bd5361694a9229e61d263b05))
(br 105 (br 156 (k 5 7 0x24a4d517293378ec2c45e3b0710b496569a98f05) (k 6 15 0x1ab1d30cd74ec8ea769ba5e94a4a91a3288a0e8be4c4d5178e9aa98a5c3463e9ba468ca0e88830e0a8cc7ea68ba776f26abb)) (br 99 (br 150 (br 183 (k 5 11 0x16b56511524c2cd69e4bc4c8ca032f48c5255389a2317) (br 207 (k 5 12 0x1135de732b48d474bd1724653d7789a2f7b25689a4697a6e8b9cc89a5c4965689a2e9b9f6cd) (k 7 15 0x2dcad1351d234bc8ec5c8ba8c8ea5e9192f89a777b094d3d2f4de264760a80ce47d8fb26ea3c458a4a9aa33cc1829cc45e3a91a5e89a5cbb14f95a6e89a2e445377db3445e3a9da26415862269bc5cfb66977ab))) (k 6 13 0x9ba5eab22ca7a5e94acb3b56c9ddee3a2f4cdaa8c55d4bd0b1344b651a748b26b935ee4b1309d1f57d2f6264ed3792867d3d2f4de3b050bd495239aa9a4ea7a6aa0b01)) (k 7 15 0x10b41c5e9ba92c4d2f4a49f0bd8caa42db1350d0742e3a80a4b4922682a8288859c4d25a4cb424abd2a44a566b0cb62608b2ce5b1351d258088b888adb0aa6d3e1735113968bdc4cd1ae68992559c2d073ec24ed6c5956465f72da78fb54ece15606cb6518669299b4fadabe3ec8ecb65f1723a98a4a828a1a8f0b23f014166a4dd2f4a6a64144760266ab29da0b3544482b0e94a3288d4e5abb)))))))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1.H4 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(115, true), (122, false), (116, true), (117, false), (118, false), (129, false), (132, true), (134, false), (94, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 133 = 0 := hmem (133, 0) (by decide)
        simp [hcell]
      · have hcell : c 135 = 1 := hmem (135, 1) (by decide)
        simp [hcell]
      · have hcell : c 95 = 1 := hmem (95, 1) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, true), (117, false), (118, false), (129, false), (132, false), (108, true)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 0 := hmem (109, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1.H4 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4.main
