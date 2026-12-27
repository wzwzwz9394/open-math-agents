import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H3.R1.H4` (p = 112).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4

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
    ClosedState 112 238 (0x1000088000000000000000000000000000, 0x140350000000000000000000000000000) ∧
    ClosedState 112 238 (0x100088000000000000000000000000000, 0x20040202200000000000000000000000000) ∧
    ClosedState 112 238 (0x100000088000000000000000000000000000, 0x1140350000000000000000000000000000) ∧
    ClosedState 112 238 (0x880018000000000000000000000000000, 0x402a0000000000000000000000000000) ∧
    ClosedState 112 238 (0x188000000000000000000000000000, 0x140200000000000000000000000000000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (br 93
(br 110
(br 145 (k 6 13 0xba96654a5479297492f2b29128aa975321d3f182388f25095359091285075ea9252e7ea308d465223f9465c9592752954afc2bad55c555565414468e2f65321) (br 141 (k 6 10 0xc1285292be93a871722a35642950914e88fa454a56893c7d3750d4229572c728a879434dd8e909825f9054ed2965aa41cece54c94a428330e3e9b8a3a0d37a18a983996bd) (br 101 (k 5 10 0x12705d12148912a593a533b52c638e64ea9688c3d07) (k 7 15 0x43d17304b9175484b98fa6e4da1ec7232358a4aaa35cde4e5251757e86292c74fd2145d7e2d6a4949528c74a68f2759a9e538a4882b326e1e54d4330c60942a38ba378c12a5215b8a397f8bb590429ca92cea628e4a94b272dca92ceba2bb05295712e4a8af2d556541909198b8d52e45cb1d1715dd63e45e0f3b))))
(br 106
(br 141
(br 143 (k 5 12 0x14d5b49dcfb1a41d31a2b6d0f11a54c845b94e56af45292a4d97ec72a70d) (br 148 (k 3 6 0x27cdb2a4c72f521) (br 168 (k 6 10 0x50cd324c98972831069894aad09d2350d448d352a629b12a1229541962448b1569730708d2b50d4890d5490d1ad72a713141ac6a192658972bf) (k 8 15 0x56f3e446d28798e892b6b8982c0a229d0d65e94348cbdadac43e953b3a86868b12feb7a11b6a998e4351717a86da458d150f31eb7972c691aa6a185fa0a916045c97ec12c511ade34b3a864da7e4fe0e5f971604c12c52345d11ade0cb3b164d4d383a8616288a6c82a9c9aa4b0718ebfadde4b193643a765c5a955488d1ed256ca393b69d88b14471a59cbf4149ba874748a1e54d2390dbc91ac6a9a8627292a6a52a629b26a92c1c91a9c63afeb765))))
(br 109
(br 147 (k 5 13 0x12b5324c9fd0cd31ac2d85c9bc5b18c7315c774a51f51a42b30a5a195b50e4648566bf) (br 139 (k 5 7 0x4a4a1a0ca1a471f14a3d90639a46bf28a51a42b3) (br 131 (k 6 9 0xa1c8d3528721494bda7eb5a869dc7ca1ac751276a1ca49d9254b6d248ef62e4992c68a2869dc8d235b) (br 143 (br 89 (k 4 7 0x8897258d158d14a4996254c84a3) (k 6 15 0x14a989fc6f1ec8724c711dc7d1ac529325ca0c8689a5491a4c53f52d2a891735dd469daa62f54f4ee4648cbe15a9cbf)) (k 5 9 0xbf67ca29464897f5b2b690a9ea197e2ff3e2a4d32fccf470bfa3a873f)))))
(br 105 (k 6 12 0x4dc5452990acc2a4c9cb642264a92cd7a86c7c4b5278f9474d686b589390f53436b62cd359dc3c8f890a5a88d1d4347e96b5ac652eb70714954d0d47d354a8a72ce9614f474a64323) (br 161 (k 6 11 0x525472fd051832118e90c7d0f4d50711fb5b669ac5c505665fa62565212fe6e2777528d5915f4b2feb653d3b2fd4b8f9533065ea765cc849dcdc59afe8f23) (br 145 (br 143 (k 4 6 0x9d2f562a917e9fa1b1921ab7) (br 103 (k 4 8 0x51a424863231a6a46acd07) (k 7 15 0xaa46a32b34dd072fc448b341d35a5ab217a54a329aacd075897f5b11959aaa222b317f55ad848d1c8986e345997e83a6e2ab49436b78320e5f935466b7790a754a325b95952cbfaddbc23519598a5952436329a91ab326a83ad935167475fa0f6512153935235664d50d4860e2cd7f29))) (k 6 11 0x51d3513559d6c59afc94cdc5745b94b5311b21ba95358c564cc7c2e92752a6b171532a4c78f8a54d5670f0a943d6707))))))
(br 96
(br 141
(br 138 (k 3 6 0x14291922bd2fd17) (br 143 (k 4 7 0xa2922a9a7ebd4449e97b21) (br 163 (k 4 7 0x13eb3ab6a71a7070a941d0cbf) (br 178 (k 5 10 0x26a98a7e9eb2c65a0c26b0b430b19aa7ab6abe69c1c9a91654afd21) (br 183 (k 5 11 0x2a75b2ba8b27ca945cd2b1a8bec427b352dd164fa2f6926a8bc3c5e93e9fa2e9128721) (br 188 (k 4 7 0x1454aa7b350fe31c5c8294a87aa4a1a7721) (br 193 (k 4 7 0x4ed4948d112a493c5d21) (k 7 15 0xe269da59f1627f1054453a555634543c4d55345dbd2155d3f917a294387cf44f6d245d2287eac2fcb12873da293db48bd27c6e87923a113d9aabab38c6a99161c53d57d278b858a7b4543d539726a88c84a1967adaa620e38a7a87cd4b745a7e1aca741d3f4f87f1c53d57e2e50e438d))))))))
(k 7 13 0x9d4dcb958c8ba6e93d0d530b78fa0e41d1fb190747e8647ca732ea64d44ec9ca92e5673b0834f686243438fa1e23f4383b0c879569b84a94e7317aab2e4a928eaca225cace3e14ba0acaacc85354460ed32b690a8e8a921162a0a6b453288fa2ac1a549699f21166b114a88afce628a87af469264a515b455668fa0e21f5b4559656ac4a4d2c9a94abf4e8bf4857323))
(br 88
(br 91 (k 0 0 0x0) (br 94 (k 6 10 0x24a2f91b48d5b1f11508d24a25238fa544a912569530716b4d64e87889456368387d4c51591b2c2ea92a3f2350ccb39935236522653ab3) (k 7 15 0x14a88a461dd963197e67c5c20ec332d234ac84a18cb26cd650a7c295962963e5f99ec72329a92727e46a5896a7b274d5196591f63acc295213f94611f4693a50912529dc5f13a6f10a2753d4b4893ba8c93a329f598ab17c9f1c47f0fe59a360e14a7f2ad7edb)))
(br 86 (k 6 13 0x126a2639853112a43946828ae48d9e5598e9126248a6498882a248728ea248aa48798e47d072ce965188933cb382a8446844984c726a9552932b9) (br 84 (k 7 14 0x45c9128428461d0aa290ae21c88d4f42d229512853d27471254a335121468558688d428714eca490a6aa6a94528a541d23284b3468db2fccb43cc74ec442247b48d0620d2343cbe28e6e36e0e545312630528d212459628c8d8ae4eb6d4ebd) (br 92 (br 136 (k 5 8 0x8faa6db17e6591227d4aadc6c46c8c11b1f46d5f49db6d3) (br 82 (br 166 (k 4 7 0x1e8c2ba90a96d048691aa1) (br 154 (k 3 5 0x29d512474128521) (k 6 15 0x5758d2350d27493a729ba0e4855d8f838cf62e5773a9191f43d1748e1a9693b4110d4b523a0e2483a2e918d3a0df44eaba9087a46a5b71))) (k 7 14 0x28f0d5c42fee25c6a29112aa1272c48bf4699e11ba10953a945424f4cfc091b41d0f312d08b328c5d25a88a6a44245b64397e4aa34cf12b51b88968e446dc643355044e58d86a5a1572117e911551a434594848d2e8ca12253b6c8d11ab34283db6ccb1648730c8d17463c353b2902ee856123542b8971488434c212a544345d4f52a49244d08ea4367a852329da08db2cc42c348d2765299))) (k 8 15 0x4e94a2fb2d1f14a5b93a831f447d07308f24e8c72949d65a249493a464d31419391a6998469a333125286a8a8cc8532b3044c7d1b41db6a722e918d3112529274fd37274be91d0d064dd3b43e9e12a929253590446a4a4add42964a4ab6c2ac93a2c3fa25b61fcb7156ea4e97c2fa64184556da361b673698db28c79919194ea0e3e0db52d0f28cab3550ca19fc3b9234595646d06d3839214ec2a81a546a2a3246a0cee2fb6c86a4e83a8a87b4d6623519066c2c8d1b26a46c1d4ea126e1dd2a0509ccc72ad436d8a1a4669a84893e9331f2f8236a6a188dad91fa7b6ccf12ad31436dc8d0634ca3254832748933e0e0be57b6c27d2939a1a2bb4d661ccc7296b3a759691))))))))
(br 103
(br 137
(br 101
(br 96 (k 5 13 0x52507b3b3aaa89f58a7b3560c4f8ff79292aaa2e90c6449c9d15) (br 104 (k 5 8 0xa525d0d1ac4e94a4baf4a709b1f4234f8d6b120e2ba9243e4eb3) (br 110 (k 3 4 0x22ebd2cd21) (k 6 15 0x13a969d43a9330d13a4b8974fc5d2109d1f447a2e3ea453e27d324baf4a317a51b0c2f64e10ab931887af632b329c4d8e2a5091949274657aad09d4fa42598bfb1a9f13e3ad8d0f2b57ab1))))
(br 77
(br 104 (k 5 12 0x9d2148788fb542548ae4a1294a321e4fa9c48ada8ab1c6e8a1246724fabcb1) (k 8 15 0x27d32b3294a731c3baa6408c66397d58cc70818b98e83aa8812ccc7167634887f514a2922b331e72615351234d8793553499122d54448d0f2a54fae42a2a0c351731d724896650ab48b89918d5a878d5244af4f966b121e2c4a0aa693a77214f85ca7ca32bcc30ba4fab62e139a0aa290ae4a128ca72723193eaf30e1a2229491ab92b58ecd1725695e24517599272bcad294b34f90f17244dc55d1726d20d8e18e529669f20c9143e42dd))
(br 157
(k 7 13 0x50a1ebd29c11e7f235192457a6693ead2329ab1c8c887af66a90a2ec322e83a923d894a7a52c1c8395c5c94a569aa6d5266a123bd861af4b13548f4945d2115ba4cd632b30a327c569224fa1ea111e4bae57a43c5ed25352b4d55990f27e42d3)
(br 165
(k 6 10 0x45cd108f1aca75ea2e2bda2a317a8bb0c4f60e344b9318912b4b4d8d0f93891093489ac3aa1e7b46acc4895a58cad5ea42d3)
(br 61 (k 7 15 0x21aaf25c9f24c1076343d7a6e8468c63faf5a253a8c9c894b0739b3a1e5c539554bfaab8764e9e25a94cd4d3b1a2e8f8b9374d593acc5ee6e8fb0c344a7519266192f23e6ab4d1959e6ca48c12e4c39ba3e2450f97e2c689ba539191733511aa1354dd25e2450f46b4566609262f45eacc4c90e4bae4c1699875b) (br 53 (br 189 (k 7 14 0x2bc8d0a1346724f98eaa96247d5aa325e90a3e9192f4d52148e3293acc8aa32afaaa90a46c30ee21b39554ad3552148d66d343c97a8a91a3e939274a541b893e1729498e57acc91a8cd310d97b0e72aa8b334e1f5b) (br 197 (k 4 6 0x56c93941addc49f55497a7b0f) (br 205 (k 5 10 0x14f48c45d1b2f18c7f0c745e5f191495ea1a908c6d357c9ca9269c9d37) (br 213 (k 5 13 0x9aa5296aaa5ae734f43d171a71f139ad9a72759c41a1e9ccbd37) (br 229 (k 5 10 0x8fdc428cc334d9f97a9e9bce50f2e249e7224ead4e5a64e4c7c3a1f5b) (k 7 15 0x25f9315aaa893cbd4f4de7287a8c93146c3137b38ee2b4d559b4c283714e5664198623ea7ab4b3e7c9f1235dd664fb1eb3ce5551679caab8743d464d48d13eaaa1ea330f264d4cd30459b1eb3af5a75b12624e8947d371754f5695f45d063274f4dd3e30eb7dad1f4dd2763c399a7835ce7247e1fdb)))))) (k 6 10 0x3444729c6e9a26098e9317a6098e832e44d4aa244992e4b1468d5122b931e32b311f569ba59b0c0eeb3af5355993e2f453ae61ad3)))))))
(br 145 (br 101 (k 7 15 0x1d44c482b12b2a5d6d2908b22e45dd5622e50d4544797847a5a432709f2b555a794f118aad3c6e258beb1a5228cb14a5159398c4e8fa56a1a6e9c44dcaccd56d5ea42869fc089436429f4e57a568b895abd5892f5d5215c9bb19) (br 105 (k 6 13 0x116a5a3d5b173072425795a86a9c5ca1b1f06b48497a724fa1f4929d324894a5094b4bd5a52d3b48572b3) (br 97 (k 5 7 0x14b22c838b3ada6f3521a8f9c47f23e2c5212e56719) (br 73 (k 3 7 0x4c9425295a6eaccc1) (k 7 15 0x2b483acc358b308c43a5890ace764eef64ece68d035a8d1a830b1355661acb11424e932529ba6a962b346a2c9a916631c47f1625791f15e4e9475b2ea51a433b0bd4c91a4893a509626ea2d67190dd45a7652e9e116bdacd064ec5cac451e0cb1946355172f29f4bada6f27))))) (k 8 15 0x23d072cd5a33c5c83c3c45e3245d1a4dc7c334a186893b5447d726ac35363b8b92b5664f8cd4589f56d8225eb31dd07079415661d5464793e8b5e8b30a4cbd3d485669bc9c28cad5e94717b0f90c7e762ccbd1252e56690936adc9d374ec59a432f0ad5e8b32455590a731fa5b4c92a4248676344b3293751673d4849096343cad599274b93859ac72721e9fd2e5e0bd9b19cad26b0f0ad61823c9d1959cee2e4d55f1554a5314b50f4966b3b2767f26e0e1373b484baa422b697274bd0d24ea5c5ea6cb)))
(br 138
(br 104
(k 8 12 0x91a750d0da3e89cc4d2334d42668c732cb34eca444d2f3a99a27248cec9d8c12bcb369d1d1714e499a72352d348fa8e8b85f9b651c8d6e4ed2f45ca344ebe27c91dc46dd1e4e095b49064f68a3fd1c51ce43fa7da6bd18e6096e16e8319d7e304b76996634d969189d6dc449d95665966918db45c14f5b41ea620e7d2848fb1c6c9b89b2cd51286771348d3e27cb332d1348cce20f5346c83a4e9f2cd3b48e8eb1)
(br 110 (k 6 10 0x41d170bf5997a668b361a2f2311991b2c4458e2fd3d30ccb5ec6c609961fc571846b2257a554bd234664bd50ca58f13) (br 96 (k 6 11 0x29255acf19197272dc659862de26c712765cfc8987b4ee465591331e4e44d1f28aa4c8e32b3049b2cb393c5c27a7f54d4912489a5e9e8d6a4d157ad3) (br 66 (k 0 0 0x0) (br 88 (k 6 12 0xc7136539429f1b663d1c63ab448d8d5fe3248c8e32cc624e23c7d12646cb2acfe2cd1a4652732c619971b48d5a23edb41c41d871b0db8cc8e8e48d3ebd) (br 86 (k 6 14 0x810b41a6aca25025d2527553424e50c4d1b86a9a8ba64208638da46a25021a634d56639fd421567f4883f94236ad2d331cbf28ccb30848e32afb0ccb28cd328248943131971b358b3a26a13a94ebd) (br 82 (k 5 9 0xe6db44d2330ca317e659432717e5098eb70a13f912d3) (br 94 (k 7 11 0x1254e892511a69389f4e6a2610ba92a73311534fd239c88cabec334e8e0fed331d3ea10cb29ca21fcc29884fa72d3509e41a63aa868eb8834ea686a7ea19ca04166a7224309029d41883a387f274ce32c3fb4d3e9904e912b323d076d82ddb69d10659aaca3092acd3936c7f91a366b5f8274a327e4689c6456ee2b189f3fc9d9691) (k 5 15 0x8d08fadcc32bdb65f894a46811c44e55f58c9f89a3265a47414c51b86a2e9921a63a2ea1)))))))))
(br 143
(br 105
(br 73
(k 5 9 0x296a192ac11824db5412ead2ad9a6194b0d14e3592a1d5392458266b44db)
(br 83
(k 7 13 0x2a4a54845494a25906b30b729523869521235529454d1c3a9324694b392363ca0db620ed54b642b91524461e9c8a6a5246952755c852acc86894a92e522d124286ac687a7243506cd0918292f24483908914a8995494743d39245a2c10a55c99aad)
(br 58
(k 7 12 0x1462947b41d56b90ab5c96e99172c107b519075596e60a844a8ee17d075592ed1036b6c591dc83a0495484d15ca6c558bd5c92a459824cab4a0902489425698219b0f124915c487d9d7a0e22a50248ae4bd17acd86888902b930c3552236902bd335b649488a0ac1334bd908793342de22469025e9b41b68eb1a1fa11378b28eaaa72db41da289)
(br 53
(k 6 11 0x972acb30ab25c9926cfe51ce42545cb6d565198259a4453db6a3a868da0c86c3c4489aa88bd30c40a46b9156cd86966ad)
(br 48
(k 6 11 0x132b9354cd12e4191651af4c330486ab46893943c915c99a09159a94992a4975e9866088b30482a1a8daf55a89)
(br 43 (k 6 11 0x4367287af490952c12f6b88ab868ab6d8a3da50790ae422d0f2fa0e3b93b17d274784b245464bb4451cce2f4a528d2235506b304d4a4286b282a5e89ae2895e897af4b93361aad) (br 38 (k 5 11 0x12eb9244c1344265729b16e484d14361e436c6aa90f9c90630522890248ce8b5e952ad) (br 33 (k 6 9 0xb71366096e7f0db434fe3068b3916e2e556689362ac9b59a1b0f0f64d83fa7251ae4bd6d9668307f558b9334bd2861a54966ad) (br 28 (k 6 14 0xbd418a648932b722cd123ca311eab0db484d15ca6c60aa286ab45b85caf4d14361e1563b96654af4c14889b9c84b1ec1ddb63dacc8b30ca326d0607f55af45c97a66c355a89) (br 23 (k 6 14 0x1329b25c47936ab0be29906b730cc12b420c4b4e50f245722dc8f25c9b2ad0f2cdaa0773c8da48acc8f0be47a0eab25d7a2f59a618b3345822f48dc355a89) (br 18 (k 7 14 0x8314a4ca6c479072957266aac2f906b730c68b04ad1462ccab254a51565192c9b1363549b3696499878a122c8f19a9b33847966bd354b93052225491294a122cb328c9b418125168d88b1e4839fd56bd2a446d7a52c355a89) (br 68 (k 7 15 0x305631295988b4b8a93353625c9b2ccdb41d1c504a1204c14c57159d7a2f4cd2e511908a541da25061b0f0d13f8d14361e51ce42ac8f07a495ea226a85590659952bd4457260a441028b20a4aaad7a236bd3361aad) (k 5 9 0xbd334ad41c26536518915596e6190d56ca4272db5ca1a43c834e57a43da2345833d)))))))))))))
(br 109
(br 156
(br 102 (k 5 9 0x53af4ab30db116c5392655868c8d6f7b14e3a93a44926a3112a6a62c7) (br 104 (k 5 12 0x2acbf549139396e24e86459b4a19fc49e9a536525ea445497a5ba874517aa3) (k 7 15 0x99234a51233fa8a51b0ca6b1c17d2241d4d0a95f9472347a6227a832744ea45422dd275988318e61946b92ccc230c98adcab2a29396e63a74d62acc3274a31dc50a6240a0c3191a8ca3cb33a89d0e6c722c8f28639aacc312246acd1248cb320c41ab2a31064b53af45397a4c966106a324428eb644e9a919fc519222fa9d72244b95f852a6d8ed5)))
(br 170
(k 7 10 0xbf31ccd344535724e83dae58e4a54d618b91f48923ca7668ab2dca724cad94e3993ab3689d429d7e4348d0f6c72fcb35c8712fca6ae5a291096aa4bf6392318e89274a75c85191e63956b930cb729d9a83)
(br 65
(br 102 (k 4 7 0x2a73f56c5e987075353114f23) (br 106 (k 5 10 0x4fd2f4a5310bd2ccc7a9ad65eeb6a19438dd1c5385f1cc9b31e8f7f) (k 6 15 0xfe4e89d5f98f471252648b30e8e4a9662949518e5fab6b992717e862de4661d1cfe51cab2ccd61527f2ccea18e928ba4cd1d8d4e890d3c4b53af4a0a222245591e5b967475e85c9367f6194f7f)))
(br 72 (br 191 (k 5 8 0x9b27451a46a72c45c962c72cc559462356623cb3a3af45e9665393ad1) (br 198 (k 4 6 0xa916ed12ccc71aa88ae43f93abd) (br 205 (k 5 7 0x18cb3172d51665c96ed10c639a4650d2959a26bd17b31) (br 212 (k 5 12 0x2fc5c98ed50be38a265b972d114354c23c7758912b348ca35c8c72fca3ad8b956c9a2fe26bd) (br 219 (k 6 13 0x146b92c45cafcb32625cb1c5f9665cb44d194354d2328d722e452234a954722b6ab62cc9a1cd232ccbe23626bd) (k 6 15 0x89afca91525291e5fb1c44d2328daa29d7eb92c42cc872acc728d72448fa47a2644d7e535615d4d54a893aa66aa5450d66b956e8ebd10551d4d94aba544b32f4b750e8a90a62d1)))))) (k 8 14 0x1b54531c63a246b2422d98eb10a63dae6318bf919fc930f62cc9d31daa23c7f6189b23c9529d9a60c49a9c7b6894348cb730ca72cd7a7509ba1aa63447323e46599263446aae45b94e49b344794e59af45e99ac311e499363db1cea2128639a465992616649e0c50db47b166bd3a8bc559164d8c2358f631d3a48cfe49858b44c729acd16e53966bd4145393a4998ed53a8f426e86399662a4b391859916bd16650db4919ec91966a73a92c638fe186919fcea354d14492659)))))
(br 145
(br 97 (k 5 7 0x15b50c8caa6bd2d69da86a5cfca09425e8754a4bd66c342b6ad8c94ba18b1d6d431ed0717) (k 7 15 0xd145c5897e2629fce4912b4b143d7a13a48af4b1b8aa62dc87b34bf868b92c4bd15acd8b8912dc5bc3da2a317e6a85ada286a7e7b16d5313f6097e869a2cda2c5d4991ae262fd2c2c5a33b5b82445b2b8dacba0ed12e458b04bf548a7aea4ca0e2fd2c0b6758994252c5b5ad1a2fd6d3ba195b5ac5f962accfd1743632b3))
(br 141 (br 97 (k 6 13 0x5448795aaea862f543c28b1b8b1c2e49526cad15b8f6157163aa42e6a2a183fd44a3d0d7a2b50f54d4c4654363841506c5b1c6d54cfc94a22252ace0cb1162bda39054ed3187c842249d5e99b0d) (br 77 (k 6 14 0x19b2116722e42bf17e66c341264eb5529415525f96e5094a5691129572c718343c4993a9116e7b09143d6e5497ea73686a9028291a9143eead1) (k 7 15 0x4455359c4a672d14850d2c624e39d1d2f419475654d4ee860fe83274b114ca741ea6089b1b8e832e6e38d69350db321d3b0dd2545f2625692c8749d069dd4d8e1735ec4729cc629ab7632f663a4cb88e6c7863bd98f431a141cea4bd2287d4da21cc530892f8e643a0c39a4c439539d98f43222aadce4219a831cc9350d5329aadcbe1aab))) (br 137 (br 77 (k 5 11 0x1212cc48856878974195ac715ac32fcb112ea6b3440a0a6a9112954d9ca1ed1) (br 97 (k 5 11 0x264234b72a4b32f51286ab41668bd6cb656d163da0c2dd439dc3c50d8ea592f3361b39) (k 8 15 0x9ca1ea311e538573126d5d44694ebad2d664b0588ee76530d13056616293acd8e5f8b3538fe5b14612f4b5ecbaacc962c4a72fcb32d98c3fad631cd12dd122dd2e2f5ba18c51adc6f25cb129d666b2728790f5553911a43d6eb39d9cc5390f689825f9ec90a2e29c7f1aeb63da0c2f5ba5f99a689622fca909d31d6e93b05668b16686a2e2ccc12feb622ec12fe9615253a428bb04bf335163d92958d8d2ea4454ddbce5a293))) (k 7 15 0x12128d0f4fc22e9fa2565435474e4b62b53951ac75b14631cb345f0e486de14b17b1aacaaa8e87a72569629b2fab591954543a385e97411a54af6a245d3f8ca255a5753f9c8b93745ba87531bb2187cec5d6a29c886ab5454850f4e6874b))))))
(br 148
(br 83
(br 137 (br 86 (k 3 4 0x17e65c34bd) (k 7 15 0x29ebcac29eb6d5b1b6518db599ec9b46c6599a6a88d285a226a7b1ac8b2ae49a5e91b6c9b46d06334bd166b3a5ad1178d51b646af47a334cb2f4b70f618f364d92f6da368325ce46694232d62167635f5723367355107589660f24eb6cd12cd725ea7c46a425f846a0aa92fc9d688bf6a96291)) (br 151 (k 1 1 0x131) (br 141 (k 6 10 0xa995320db6499362b5a707272569229fb2ca3adeaf931a997a9fd6c32ce65e8cba992624db63349f2b5a767) (br 145 (k 7 15 0x8326e9fce4ad244b70a95c8b118d9a2a55e4d5395e8835f8e226abd2fcfe28e0dc5b4f9234f5bb6c9311a26a2db6d3b52e9e3448dad8b727d7ab30bd2cd3e9c95a48b2c2dcaf32c4ed4da7a6eb9aab1ab19aa668cda3a724f95ad3) (k 4 10 0x272a3d4d63081564db10ea6518e659cecd3)))))
(br 88
(br 86 (k 5 9 0x2059a5f9ab1731cb314357ea68ba7e48d1a5f54793af427cb307a2868abd838a18934fc1ebf35) (br 72 (k 5 14 0x23431c8723caf2e48baacbe4492e36d234d48d5993e2ce8ebd17a2fd3ad5) (k 7 15 0x4d4a931d21166b916e5c98ed51366596691b442fca1c1d3f6da9641e769ba5e24e5bb6d2154c93242c34fe461ad6756cbf0ca9b8dd1c4493b6583592647a249b8d8898b95b2d3712f62611edb1429ba2c930c63f8e224d529ab2c4859649946460399fdb61fd9655b44b91b645a4665956cd2f4669aa5c9965ec84358e20d6652ac794497a47972a3838a11dcb94b83e93ad12e4cb2f5669f)))
(br 73
(br 110 (k 5 9 0x22e6389f1533968a431341c8b883aaa8e16e45a84a92667256c6c9f8a98ba4323) (br 106 (k 5 9 0xad2264dadc44da26d99a4c95abf226c71b63c91256932b3) (k 7 15 0x19699284bf091898cb34d5612348996bf334c75193e2aa34a0a912969088527e268d2269b59816691decf64da97132ac4e6271b34d6e2ccd32dc893355ed11064f93620512478a3a4251b0cab50845d2366a26439d43690a692350568aa491a624b8a18ba7e0d2a12066aad)))
(br 63
(br 68 (br 131 (k 4 9 0x2861a8ce36d238691e4449d48ae44faf4ad) (br 137 (br 86 (k 4 7 0xc320cd328c30c5ba591651c3517) (br 97 (k 0 0 0x0) (br 94 (k 2 3 0xd320c9f) (k 5 15 0x6693adb4f98e4792e659a641922b928432d3ea30ce4890645946509bab7)))) (k 5 11 0x41946a9a4256b2c5c5316daa6908cbb38c730d3632c9badc6c479972311eb3a6f17))) (k 6 13 0x30d3732c689b60ad659077789a5e8ba5c5caaa36d7e4b8b94f95a4d95626e364ed1b65c1c32d7261952186b95b9423355a2857a6ac8c5199661a46dd))
(br 58
(br 78
(br 163
(k 4 5 0x1074dd2f2b683c6c41c8f6d99b23)
(br 53 (k 6 13 0x2f4d506aacc97376263760e8d8db4dd3f91ce48da468319a6a97a68a7c6395e14689c8d726e99a6ad54ad) (br 173 (br 72 (k 3 3 0x32c50af4d5) (br 86 (k 2 3 0xb9354a1) (br 79 (k 3 4 0xdd1468dae4b3) (br 170 (k 4 6 0x1868dae4dd24659b44d5) (br 184 (k 3 6 0xdb57124c75a4a3) (k 6 15 0x11744d2346c89986a5a769f99697a6e44e4e8da473917a2f57268933a924631d459ce6c8ba7e1bb1341d1b48e737f)))))) (k 7 15 0xb326ea1c1d23374326b4acd773762693a360f4ab1a60e2cccb918ab20e91ce455dfc549337128a55d549f2b4364885990683b6d1b32c9b2ac5f8306aa5e34accdd898c3c4cab50e0e36d4b1747921ccd918179b4918d8490dc3b9b4c7244af6f))))
(br 163 (k 5 10 0x28650efe354bd59a9edb1b69dc1d374bc41c8f6da42a5c8cb3a42ad890d0d064860f1b) (br 53 (k 5 10 0xcd0d136e2683a3691ce46a97a910c345d2346d72334dd355323552250d5491902508e2ad) (br 173 (k 5 8 0xb31222edf492925beb1e8113d5c9aa2a4d12e59a5eb6c54da628c91548e246c8d11) (br 43 (k 7 14 0x2cc45a365326e8389c3d1a441db63da968de1d2f2accb2ae9fa9e65a6e32e0e32e3655a5e2a48d8bdbc536264796648d3b8393b48e6e45d97bf12f89a869b8a934c7165855b0e63d54910da48ce563b7eac1672332d1b36ee22b4d236cb755a5f97) (br 203 (k 5 9 0x36c4d9b6334dd2f6e21b771d98f45997a4895a6924e8baad2f) (k 7 15 0x1361ea1a38b6d112dc5bc8cb7892a23711a4ab4f91122697a4e91d5c8db1ca39c9830cb5c91a5094c509ba668f488933712aeaa284714355a4ed1b32c9098e3d1a4ab15a9ccbd23df891a2e55a5f57484c7272b195a50d4b48d1746d27b893927c7a3488dd5451ce4adc395697e0f5643)))))))
(br 53
(br 68 (k 7 13 0x15b2ac31db65199636d5e559665ea7c6a97a912262ce7e1c48d8b92d2358d8686a91b172830d2ceaaad28692a0ea792341c97e15b650d1b52c89abf3b2272f4dd07b391b48e7e159adaeea6c4d0786ce434e46978b34ed2334e4e1374341e3747) (br 163 (k 3 5 0x93acc6da1a9fc8cc3) (br 86 (k 2 2 0x244b9) (k 7 15 0xb72caf4dd0b2d116e6e936691c47908d26c676899a8111ab917a86a6418c8d5e881689aa911a26a86dc4c9a9b69fc8d1b9ca0cada76458b91c596559232dd076da369f08d265722048d68917345ba6a8d13552355))))
(br 48
(br 163
(k 6 11 0x13b2ccd31b64797e5b8dba19a723247374bc10657d0c5f2fdb64d9a7270c334cdb17e86b391e36c9b8397f1b)
(br 43
(br 72 (k 3 3 0xbd2cc6da369d) (br 86 (k 3 5 0x2e4599a68d99689) (br 51 (k 3 3 0x4849d18f39) (br 170 (k 3 4 0xf665a3683) (br 37 (k 4 6 0x2256f0dd356b65cadf39) (k 5 15 0x491276d91665a3697a7413b1352d3b4fd374bd2746d7a5c9aa6ece4699963d))))))
(br 33 (br 193 (k 5 11 0x46c368b64373e5198e48e8a31c6d5147b390b741d542a4bd17ab9355129f24e8da46ad) (k 7 15 0x2fcb332d3748d1b5bcb722697a0e8d89ad5c5187b9f31d45adce45c8b334d1b32d075528a63a426716645cab9463698f5b44a7c0b645c3512ad123ad96314636ac663d6d3e48d1b32c9faa91346d2349d355689ba4693d5c9a96eafa4f9f63673ab2469aaa65b851a74c79c883aa8ce22c9b32d1b2f4c74d55a32c8b26c83b6d3f97)) (br 173 (br 68 (k 5 11 0xc333e5198f390c75495e5c8f455e724b0b341d545997a63a7c670de2ea4640ab42a57a91) (br 86 (k 1 1 0xb9) (k 6 15 0x16126535444d50a95e9ba6a973391064599651967b711b41ea42476341e6ca1a3649d2346e737f17a549325cdc46a973551395568a6399c59a7c5c9aa91))) (k 5 10 0x2b5666ec4c5bc8d070da48c6c1b7711a58789a5e32e368ba0e89)))))
(br 43
(br 68 (k 7 13 0x2dcb32ac6388b32cab518936309216597518a32d8d1445413689730d1b638db1b45b31c7a16c6d25ce42da421b4c79c99c8392341a6e978d323e4e23e37470b340a622f4cd508e234d4b2cc8b2ae1a2ce7ead17a2f5a66395a2f4515c8b731daa91) (br 72 (k 3 6 0x2268daf4d52b4b9) (br 86 (k 2 3 0xdd354b9) (k 7 15 0x91d4c8da4e91cd53f434519636d8c348cf665a3615293b6d1bc391b979568327e91868acc7b3753f48d1b9cdc420ccb1bad22498e3d09caf4dd508972364ba0da25c8d12e6e24b26a868cd354b941d541289225f459c98e6727691a6e97a4e23e3747))))
(br 163
(k 7 14 0xa9a984e89aad91d31a1b6c6195659cecd30c32fd52a196e36d4b2fd21598b3485a7230d32fe47374bc26283a18be0d544d0cb34d97e1b65fa42b39194356da72717f2bc44a6c5355b44a46470c336efe531b65fa186da42894784d9866dd0ece34521186db838dd48d7f1b)
(br 33
(br 193 (k 7 14 0x2ad2332d1b2269ba5e8da0e46d239f86d31c9d1e9134fd3b4dd2f46ece41e1b390aba8b1346d0748c4e8f6737111746d2313507551666586dae4af28cd32f4cb2ccab44a7c32d0d89a5e9393f2f6369189aad) (br 86 (k 4 6 0x354b918e59a7e22cab86a2444a7e38a6a4d) (br 156 (k 7 15 0x24655cc744c4d3f4dd2f1970746c2760eabb3e9ba5e55db167e4e4d55391a364ed374bd27638bd374d1205115068b5b1b6a9a969da7e9ba5e55e4e91a3655ca331d124d20e41a6e97a464ed374bd2748c48eb69fabb1bab0abd6d4b32e269ba5e938c75be364d64797) (k 7 14 0x48e2ed18bd5170a9aa7f5b23632c772ceb60da518db639a75b448cb34cdb48f2e9f14531ec6670c7b1e342accb48d1bad84dd131345d1b0328d289518b636ad263d6c55cc7ade5d3e2369f56ccf712fab198e55d9f5a4c7ad8cd1e8962a4cd264d52c8c70b96d99691a36834e9232a669a3691a0f2e334b9268cb52d5b28a63a74cf55))))
(br 38
(k 7 15 0x912469fa2e83d15874bc5b94bc387a2b49f26cb734a5e891865f9662e4bd2bc2353ab34f82357a5ca7522245315689fa6b43276a199669a6e97a37671f49aace659a6a5a869da7e2831397a46b31666999683c367254486d05114c6ab5b)
(br 193
(k 7 14 0x11346c55c1d2318e55cc79cac645d1b61cab4f905488ab56a249f91120edb48e7224e91ce6fe24739b8891ce47a1b691a0c6a8f6aa1aa9d4895948d5a274db4f88136d2309263947632ae5198f552b26da2291ce46a97a5917a9119655ab48d8d54891346d23aa91349d1b48e722c93e48d5a9d179395549f24438902ad1224f95a2512746d2328a3d9c86aa0eaa2f4d5488b34f8a956a74735b)
(br 23
(br 203 (k 6 12 0x89a7256d146dd5c9f1368d9b491a3683a44c7136559b665a5e9b8db93a0e2463649c8d91d6c83a2636ee2c39569785b1366d9b5571b6c71064d8eea3246b689) (br 213 (k 6 11 0x8ba369f1224498ead26e8ba36276475518f6309115697a76f641d2fabce491a264ed23599862349b44d2f5185198e9f0a331d3f712d25198f551642daae51ce491ab45ea45135b) (br 223 (k 6 13 0x12750d3b4fc2b6272f4dc89c1c61c5c899869f98f1b22f230db4862646e2e838b791dbc3762691a0e8d94b50ccb4fc56a732f4ed370b36da869d87b8995b2741ca1a271b0d19aa4e46c8eb69d) (br 183 (k 6 14 0x2e4ad355666ec4c55c1c6191a5bc8cb493e48c6c18e33ce56317a34a7c912b6269b848c4e5e44cdb46e2e838d31c48d2de4689) (br 78 (br 86 (k 3 4 0x264d5244b9) (k 6 15 0x1bc4f1dc8ba268da461e91348d1b9c8b31f7522476328f3641d1748d1bbf89b2accb30d1748d1bb8a0c3789e3b91744d2346d07551364e68ab498e6711a2357a5c9aa9124e8ba2691a369f)) (k 6 13 0xa30da2494620d8f6313f710b3abad22358f5514644523ab8db63ce45e964b498e672faaca46ad2229113fbeab26da2351))))))
(br 28 (k 5 11 0x344711a4792e4992d26399c6aa448da7cad1462f672aa8c73393146d3e2f5225f5591c55a89) (br 78 (br 86 (k 1 1 0x99) (k 6 15 0x10d1a2389256732c54a1a5e899249964ba0c9a9a25eea4379079b12e48d1b9cdfc8d905354bd26507710ba829aa4cd544e555a2ad26399c689aa912369f)) (k 5 11 0x28cc72ae5198f3917a5c8f4669725e92c6a97263d54b498e671b69f17a910e2ad))))))))))))))))
(br 158
(br 88 (br 135 (k 6 12 0x16635a974326d6741c60d5649d074e972a28a760e76b1ab64d56f2e58b51686cb1439a94d978b993a5a5053590c4c609352ce4792743658a75588f41ca1b2d86345371b) (k 7 15 0x56d375bc7f1824b9671341cdb11f1b29c49e6a90aba166a9484a713f485356595659a7d824d57246d3b4dd276891b4b4a1c9c60c1c97550fe18266994639264f24341aa99c52d3b36c6793a628883f88f63a7e3683a5f631439093e8890756c9b29cbf17a678d91b9ba5e2ce4f47)) (br 73 (k 6 11 0x142a71965549f43d3989905265114d56d1ee3646d2f26b0f2acb326b1353b044b517899178d94edd2aa236afc456549e72a38aaa8e9c93f1b4bd4ed1) (br 83 (k 7 14 0x4b68ed356d6332c9f4ec3189b36d3e32ce6b986dd1c6096e9f69c6c445058dce42c7375cd5341c9b20ed38d96646db68309b34cdb418d3a3cbc2834d3065e9692f416724852daac4c9d8cd26ac1898ab8d82dd52b9334a4a422ae6a19b05a70f) (k 7 15 0x659471336c60d9655c6c56cdd22297c6d0696882a0c608d3353074193a0f631139b95164541445132969d8cb8db04cd236d19a868983354ec990b360c154193a5b55286839415653b4d51124b4b65941414d14bd2749493a5f358989da5ecb50d5b2dcab26d078dc3c5e8509669faf49fb060a27f1b43d0788ce45b5071ac8f2fcb4aaa82d0c9b8d90f4b67650e4e5994346c96c1db747))))
(br 88 (br 163 (br 145 (br 97 (k 4 8 0x50d5b4dd070a95eafc3aa9a5492c5eab50f) (k 6 15 0x52c2b11e4b8bf3f93edb29e4694e5b97e83966a59ac355665b24e2ccbf41db67312216e54a32c12f4d1598b3ad8912b57e83a2c4897e53a0f1b24d37)) (k 6 12 0xadd4c839826397e2fd37431369308f26cbf18ead8da5e50c2e6866b26e1ec309b87a7697a96b328a3f85ed4d439093e4885eada4f9228f286c1a7e399aca72fe36979435fcb316649afe4edb)) (k 7 14 0x83a37b111b9aa8a98e251135450d1252a0e294972f626558bd3556614a59c9d214953f4c5076d88f20e6b8da7c2e93a4697e29abaa4a8ddc44492e45d67635e89d534bd6aa44528892959659859b2e5e26259b2e3292a0e354cd12ebd8d8bf19652b1c4baf4b389ab45999630d1b63898a8639a26cb28c89b0cad94eb35e89d2f4beaba5ec4d1b689ab0f)) (k 7 14 0x15b24307243374bc56cbf41d2639aa656ec617256b34d107324526a9ac6b72fd361725bb44a92d2304b983c8439ab64da7da71b0c59371b69a0f3b25aa5ab656e7697acc12ed324d5364d694fece4ec86942b9334bf166bd83a5edb0d15484aa2d214ed4b5b95b8c8af2fc2456e54b4446b3453cbf56e322ccbf5baf5b649a369b8ad2774f1a26dd6c334af2e64268cdda723))))))))
  · exact (br 101
(br 114
(k 7 14 0x5646e97329253350c5a0a9a5654d52a629091a54d7f0cf536faacd0c43cae52585595bd4525668ca66b1712b94aa25351a93a6a909832525e458b0c5d339aaca938c5a08a92444cd2f49e8659ab456ae499a5f63949412e45cca6571914d95926b0c543054556e4e9fa629c931978b5534c516644a7e98a9aa90a95591ea2b0498a966711)
(br 127
(br 161 (k 6 13 0x345395653524e4f8a5639051832f4c5259a9254ed494e5354bda21674f9fc5795c3d3f4a44fd629a89acb551978c1aca0b191494ad5d93a620b334526639064dcbc9f16aa321c5993e519ae7f1d) (br 165 (k 6 15 0xbb2acc7242b1ae6a6a62ad9219f93f516225fd5b5cc5fee7219392f4861e484d14460e9319324e429fa0e95a4f5320e90883c856aa3256aea8a87a42c3) (br 73 (k 0 0 0x0) (br 169 (k 5 10 0x608a5b48c598a7f2149c909a31541c594692048d2655990cac97a4eacae311) (br 173 (k 5 11 0x8ca0a87abe18aa0c3d454e52549c515629c9392c65f1995accc3) (br 177 (k 5 8 0x17f59d0719d1f48f9e94549d3f44507589454653f4765f2b) (br 149 (k 6 14 0xc734462a7a689ba8321e9c82668e27a7ea4c748ea952990853dc4536fdab65c4b64283a234715cbb588b12a55149d359e8a6a8b836cc5751e5eb3152458a922cae5ccfe117215168ec3) (k 6 15 0x14ec1b26458de4782947e7314eab14ea39ec4f14e571bc52a8293a7ee625ab4a62a4a7b214a5271a315bf81e94a45c8515b3a0eb326a41d722cd6aa3))))))))
(br 131
(br 149 (k 6 11 0x1154fd29125a293355972a9a52b12c6a99374b0b13053559a633d13318c9d20d3e30d3f4596720c7d68a1ca295f2ccc594a3b21) (br 165 (br 89 (k 4 7 0xab23a96a624d64a87ced63) (k 6 15 0x14712624c8199947171334f58b4ed3f26e2e87a4296a3aa92a651a2c4eade55a8a43ca8c5c7768d7b99892d9d551f521a98a35cb4563)) (br 169 (k 5 12 0x1315451545c48551469513f858a0b174858a0beb4aaad9b169dc5d29485524a5555066b33) (br 173 (k 6 12 0x117b6aa29aa8d630c52055d2bb518ba922bb174e52d4966a4fd3524b51688315915ceeec5a77174b50f54ccd47) (br 177 (k 2 3 0x8ea2ad1) (br 181 (k 5 13 0x82accc30b4a3424cbec5a76a9262c58ba1e96a2a90ccc9b) (k 7 15 0xcf29c8ba7e2e4c19aabea888e2e4c65498a2c4a928d05c9acc9fa928be0cc3088b45174853f468d1294b12b4b3a4259ae4c1182719a89f54535484fe2765566aa6c5d294b50f26b215488baba9aa1d054858b3324aa8a628aa1e8e83066aa0a63175150f495154866773)))))))
(br 135
(br 149
(k 6 13 0x26a794bc59ac4ac8c32ce5e59e7a58ae4629727317258a043c96253a3caca7a9796214d671533d1528acbc4fac6faab1359e933a58b31cd6297b1c4693b27cb94cc5caed622c67b45172a298f21)
(br 157 (k 7 14 0x58cb4598a955a8a28284cbd31465024593e5051568d244f65a98d74416b65d95b5be5e564c1535515ce6698c5c20a53a9547595592df7d47882ad491294a92c4c1558acac505a2860aa3594f573211615256661ac64652113eb9516e6242a5dff46131afa8eb5abab0c84b0d653da19214c69f35) (br 153 (br 154 (k 5 11 0xc149abeb5c9c7358c8bb0c45d2dbb9864bec7670c14b586b1d0c2c53d1dca9345826ea9b4f) (k 7 15 0x1590a91cd3997a4aaec154d25e4beb245527a0b441566898f2f5dd59889595f68ea08399872f82a9b4928a9e945305155751918a60d45312a33d889114c5155289ec456223515466b228aa8b1519a08c32359f1ce9b17)) (br 173 (k 5 8 0x147515414f5394953122ebf91727cc74d8be4bec64bd6b51ca2c164f43) (br 177 (k 5 10 0x5150997a628ccd52724e97b1c9a9af9794993b449a8d15253593a5f4b) (br 181 (k 5 11 0x2434f5fc97a637360cc325a24f1727cc76ea824d4d11dc9f67941b484f2454198a9b43) (br 185 (k 6 10 0x2cf4524a9c98597a74b909b49962c71355bc93e4d694ea9a64d69535724bd355368a5652f5344dcd58f43) (k 7 15 0x64ca3484c312561925bbd9c485a3c99874f16668a2e639493445dc5c9f24251b1d36242b319e49b5636c5ca3a2ea96184b4bb5bdba98cd54d5045b6decdac347a794151d2f93d0c49d664bd8657d65263595052f09190a5f47a1e2c978a092131d17c59cc90952a6b0d4fa1e0c4bd86c1897a0a9ab04b798edd24e8ca829ca6acf2b2a0a8f69536877b))))))))
(br 83
(k 0 0 0x0)
(br 149
(k 7 12 0x9b234c50d9b151911a8c9cc232b28314d0e2c48ca1c73cf894a7ab32c48720458aa587330a58ba8e9a8bab04a92d62222f758a8b354ca0a8b33cf8a54d45c98e4c6a643c451da591d2e5454567a2353d13da3907652fa63c764327)
(br 151
(br 139 (br 165 (k 5 7 0x50d5156c485865cd43938bfc596f9d8bc59aa79b) (br 157 (k 4 7 0x2f64597f8b2df7359c67ab743) (br 69 (k 0 0 0x0) (k 7 15 0x27e57d519985464284b0c67acacbe2ef693d0d575bcbd98b61461b16dd45666cdd9c9385f9f8549a263ba6c148493c56677315131d7da18be8eb33c598bb3dac4264e9f82bf43beacf294f4aca0aa6a6ac10ab61b4eb098e93d451599d6ca8860b3d5b4a64e84a7e4545d6fa3ae2cc5d9e6753)))) (k 6 12 0x98a7e5f2fda31dd9753c9a98e82d6c94a324a64233d3f8e8d182a834314954d8211c5f65d431dd66505294853554dba166a49a311466b68acccb9a66a18feadb6652521bead73b))
(br 153
(br 139
(br 179
(k 6 12 0x9ab04b0aa75104ea34c52a73245521d58c5ba89ed14a0d4d61a88c52a5824b13a3caa2414b160846162c508c8d1825343887cfb162f6c19da7c4ecbf21d3a234a95ca522cce6bb)
(br 197
(k 6 13 0xc5ae952a2a2a9d2afab2b2c14fc8ab7a415211e48723cbf608b348490a0482a7a90aa4d12feeb7d1314454d50c7131519608a6b068a9fa2a750a55653a2fd8260d212fe7f3b)
(br 185
(k 7 14 0x5445aa429f8bf60ae48c9414753556519304bfb0a7454a2230488d4575b0aac88a7a2d515484a6d44c15d6c3a707327c6f21f2e21cc34ec8e4f5214142953a5c9ba5d5055aa42810ab82aa49db44be2a5315fdf44445ca93355064e1564b97cbfbbb1c25c8761a776f)
(br 203
(k 6 8 0x5d4c145461a963060a58b145d58649e9651acc414b1566d6a6d54ae96aa2a42186dd1ba6297c2c5ba33ba96956d4d58545a88345051ce65832458343)
(br 209 (k 5 10 0x82ddd27484d9af61b92993927a18e6774ec20b51bb8e693a3cbf) (br 221 (k 4 7 0x11bb32eac317cb5c9d3b262bf) (br 215 (k 6 11 0xc1d7d87ab5ad7b4fd572b258b0682ddd2728a60a2a2749dcfd62519315f8b551468d44abb060a49c3b9865197e43a4f7d119696eeaba7e5f546eb5b) (br 173 (br 95 (k 3 6 0x2a28aa34a955531) (br 47 (br 159 (k 0 0 0x0) (k 6 15 0x534a59419ea0a58ddc54eee61ba631d295878ee1847df8d1dbb56b594bc9a1d3b03d967a782a7aa5c9c5067abaa52a5a0b57)) (k 6 12 0x28d8f4fcd9dbd936ad0e2f6c7a87771b8c1618d3b577754c4f74ee1b8ed5dad5f64e4e2d6c4a9ba764e7677))) (k 6 10 0x30d6b28a516ea51561a89612446560d8377169586eeb5c9c25887b5b1e61b8e5d6ef5f31e93951bbd5d3f)))))))))
(k 6 12 0x283114ed1d41450e82455438eb1c146b32feb698a9e27cb93464a8ad4c456828ca8e9da534904a6b692c14bf151add2e229e95d8ecd4559a75c93253ebe26505a3aa647676588c153d519aa5321))
(br 157 (br 167 (k 0 0 0x0) (k 7 15 0x5854554c146bddfda33078b50cae64ca31cd7368d6750c8659d433597f59c60aa343678b95dc84286571b5499a9ba98c24b6aa262c5428eb347b5e5f8cfa98b32a49f13d2fb3daf2fc9ea968297f47b9859ae6b1aec4556747bf88ca2a82acd6320aa3166a4ae6b1cf4bfad9173447f51c67a8f212baa3cf68727)) (br 147 (br 169 (k 6 13 0x31531498664c4c631cb92ad665f03feaccf51d1f8b11147a6ba31dc88aae25aa3a238bb0851e2e4b970a0c5e0aa3a52848499770551d2990d0d15) (br 173 (k 6 14 0x57d665766a9f96d68c44ab8a2a7ec3abe67166c598e5f8bd9bc9935d1ae651c5c9ac2452afa94917a5898ac25ad65a2c5d2982a8f43) (br 177 (k 4 8 0x16a3c8ba2d54628cbf8ea0a4d6134b) (k 8 15 0x23d279311c9f8634fc8b679774f049e2d47c9e5c18298a7e93c9dfc103612ac88a428bb1c90d15277302f11d4722e9eecf2e6cd4715d1e28e6797631d164997c51547b496b51f26bbe5ee623f463b91d20a8ee8d0928ecbe4efeb30dd22ebd92da4aba9fd2c376fab5c8490a7f3d8e8c9a4a931749edaca5588b0a8b172cab5d74a2c860a2a31734484d26824152131ed09212f8ea931758ba4296df65212294c84bad268f43)))) (k 7 13 0x5495a58973432973546531063aecc199e9b19e5d98ec1ddcbfe2e8618e0fd0ca1e2eb73f29692d4c9e9ab3565dd5c6e8932ed822ee62872629b17255a52c32fac9a4b8ba182668ab0a534362e7e1595894abea0a5565343a9c8515)))))))))))
(br 149
(br 97
(br 139
(br 138 (k 5 9 0xad534b6ac4a50a59ea6ea4a9b5f544c114557eb2c5) (k 6 15 0x9ab755b41cc52625053d2c529474a54466646ad45ada42951d5a89d4dd8b512d22e4c52c53599aa45c98e4796613a5d23299534b112ca9295112c6ac9633599b0494a9a58a6a2644b6095345))
(br 127 (k 7 13 0x2c54f4dc609525ace43052a2d5022be62ccd664b4c1459530f273291825aa2325272a2a5b19266a2a5b070fe5aa6631cb54ce962d4c5aca7a97c744f6ca4091a4c86d236b2304b920ec58e94953d4b22e5321) (br 135 (k 7 13 0x2c53d2754514558cbcb91ba5c91a5288d368b94095114ac14598f59172a298f4d2ba4e8b76084098f512a4b75a88cb1ca6932b6d4dba62c446e8c737672a292f4f4b1548751a4a5634b125eacce545608a9a736796cd44e8b35a9624598b41) (br 143 (br 144 (k 3 5 0x4ec9dd65654a533) (br 138 (k 3 5 0x54c465634531d33) (br 156 (k 4 9 0xb309d888eaa694a9ab1c9a96397a974529729) (k 6 15 0x16b02e56aab464c1acd45312a35353545169a198aa8a8b4115335162a59512dcc5a08a8a86951734b8e8a2aa7679acb52f)))) (k 5 10 0x5a9831126f39273295152d4745a98a60c542e5378e962476b2a2aa65665321)))))
(br 93
(br 106 (k 7 15 0xf25ca55355254b292948a1a3e41966955244f455939365bd75124fd624ca7427e83a75622c49552d234529658a7a13e4cacc9ad0c83878b320d439f88ca551712a58932b399b047fa3e43d1faca969ece450ed65296e1675d1b48d4f5fe264a53fca4c9cb78ea5321) (br 99 (k 6 10 0x12109f5c98a5a9671d0b34e8b35a9725498b111732cc5498b312b4f24cc734392d4552a90a941993a21972b1) (br 103 (k 6 12 0x8b3943b93672d4c2ad3e4d4a554cab4a9cb4314a32982255214e5728309ecb539244b5485725895a6e9cab3) (k 7 15 0x8b2a559166459525281de662194aa1aa48b43d2c96a3a94c84e5119ac96e4650749dfe09f2e932b910eff4dcab2de3a9a8ab274ff5cc9ea96728a47fcc4ad5291f13f8c98a5bd64265172ae66b19674b4f62228a9b8734e9fe951114e89f7facd62c10e69b9564de2226a16ac4514ea3add))))
(br 77
(br 89 (br 106 (k 6 11 0x18a4a96241cd631caf67a3f2115d474dd909b4891692489ec9d8e36a8a9d0639e63e92a4e9ea4339) (br 99 (k 6 10 0x67d2cab2b667a8e8fcbc68942549733d484408f64856e13d68a7485284ad559ac5c94a5484ea04a956a54449522294ab5) (br 103 (k 5 8 0x4f52f254b112247956949e4e51ca2c4e547a2caf) (br 92 (k 6 11 0x22ea5d6d4747d2f48443cbe1334b4bd218f9acb13943ca424bc97a96b6a8645d19ad9dcd6589cac5) (br 110 (k 5 7 0x51c3c93a588a75b0ab51c8e22f8351d9d2f9ace5) (br 91 (k 4 7 0x294ad25448a527fac4e52ac9d) (k 6 15 0x68aea9d284a52728aa8b2f2a43ca8f3d2525094a54a3f210c57fa525584b91ad14e9426b25ead1525d5454e929515154b4a962ac49525255b94549ca4f8ab234a5395a2b5))))))) (k 6 11 0x344e509d689cab11ba52a2aadad4a6ab6286971fc8510691679cab92dc4e942529524555a4456ac70e641e42a2ac64ea72d5))
(br 69
(br 89 (br 114 (k 3 3 0x4551913ac5) (br 98 (k 5 12 0x129a59e42a479306cabd8913998e6aa52b10cf1ae1e8b95f2f11a8ca5b21) (k 7 15 0xb1505114754b4864ea8a6a184915b896ac52111e7954b442aa6a11b27545356889d4856ed52323d9562324356c122ff3549d8c9ad1f4c8255fea749c7fa4e6b51d1f5b834ac5114749954b043551a236a29aa32cf))) (k 5 12 0x1211cd152743193d4bd214192739b04ad8aeaf12760b54e51633190620d5ecf1aa72adc34506c7))
(br 65
(k 7 15 0x13a1c5aa54b1c6391ed12dc689aab90c72a67a4f4d62a50e43d159789396f1d90b046090294b946098a9ca2a49c60cd44e52d6899e57a348aadca926a549e67a15ecf16ec11824eb552a2744cb04a923f390cf87a3f4518f154fe5e354a562caf49c215aa63bfc638c54bdfe83c7529908d12accf305cab3)
(br 61
(br 89 (br 114 (k 2 2 0x33cc1) (br 74 (k 5 8 0x294b50b7888a94cb049088e9a8c13189d5bb548d119235725a9aacf) (br 144 (k 5 10 0xd6c13164e2146f7f98f1d18e62a942353d31cdda3a3a14a859db5529) (br 151 (k 4 7 0x2971f2b66098e67c3c63c553f) (k 7 15 0x31cc5304b54fc62ce5150c1558a533d8e6aa5224a3ba3f270c79397caf358304a53548e2ac9ca9272c5128264a135c9c2a95253d8c6612c5f28b272bc8218e6798a6ac452508d2a6229ac3d1f41c9e1432729462d2968a8a6e9aa8d314bb4b11d2964e46a6a2a535234f24743fda26aa35352dcd73d))))) (k 6 14 0x2e4d53048f394af222548319fd35465272a4e56095e11a54b45726a88c952950d13594c4363ccc5c9aa63a0e73))
(br 57
(br 89 (br 98 (k 5 9 0x1150ff354c78ea53212bab6a9a294999691ab1242a286b879218fcbc9aa328aa42e5) (br 99 (k 4 5 0xb1173191544295652922b7) (k 7 15 0xe5242969ca8d0e5469555f11b5127a729233524272c9c589ca27296a4258bfcab51632a891747458c464e49c9f9ab04728c24892149d1f39582b71629aa4e1c93d2a96e729272dc5ba7b114d582b908d428da3c92e9c93d514b14e8ab1bc484731924e554d4254b1486665398d822756ed5))) (k 6 11 0x22a9d29c490a7689cac106b11aa88ff0729da2b51a240adc1aca768ae4215726096ed50b13586b2c54219c794652ac7))
(br 53
(br 89 (br 87 (k 4 6 0xead520440a4e62a7ce50319be4e99) (br 147 (k 6 12 0x6a8912747d6097c214d52399c3045b16290a448c97c8ec72dc3196f1f0994e9ca13ab1609aa639dc639bc908ee9f) (br 157 (k 6 13 0x1432423160e878d53063e678cf19f19544c52df0643d454e68641cd5314ff2ba837b25221ed51eba64a4ffa1a82adeac4a4ff5055bd590cac92a97a4393) (br 47 (k 5 7 0x25cab12e6a9ca8d1a25b8b7608de6390f4cd56ff) (br 207 (k 4 9 0x27cb12ad8263c6490a5ac518a96a34e5) (k 7 15 0x11b0726667c5ce52429f86d31c914875625cb9ab6a190e1e0985b67eafa8fc356dab50cd5c3cb61633f4d448d455d51497ce442c86f62869ea42631a28d3166672bfc539ca18a99234b718eab395fe234e52df8e37)))))) (k 6 12 0x12712751c87930d145c874b5ec609ca066c127443638b12bcad24eb51216395ed523ac1388c72e6322e463b04e53f896ae4e53751b33121454b56896e29ad15c8af4b59e4cc939274d666d1609ca63))
(br 89
(br 85
(k 6 15 0x26a58a5c4baa425c58a3ca73188923952c12d4e50b54b9522a582b92dcdd09f608f24693a4b96ed50911e4e54d48d4651e4fb3cc7)
(br 21
(br 79 (k 4 7 0x2c4305629ea432718262a4258bfcaf) (br 75 (k 5 12 0x2e4992dcdd304d5242234792056272bfc7f8679f1cb51d9b3fe6653b065a83672e2caf) (br 83 (k 4 9 0x152d1304d5394ff12caf182679aa77) (br 87 (k 2 3 0x79254e5) (br 51 (k 4 6 0x58d2739411d6218d2a909ca8f) (k 6 15 0xb51fe5310c2bac647075218ae264a51993c2b88c6794a4088d3a92c10d7b6ac2f56d33395fe1b8c1374d531ccf258794f5213964e770ff4796c678e5102554648d2a51e5f13a609aa678e53fd1e63))))))
(br 13 (br 45 (k 6 15 0x1caff515291523958ab90eeb7374314a94caa69aa8a5b962168922c49947b0454489428da3ca7229c972548f12c6926a5b97d8223d5ed50e5478de3b95ecf0b12dd2ec7) (k 6 13 0x25c8f13e6794a790ea4684693c433b8c6274de5393e2873b62cff4bac43ff26a9a672118e2c4b74b8df2f19ee5)) (br 5 (k 6 13 0x31a63c852f254b109f29da20f5822c58a67cec4a8dce51629e93e4a9cb2712a72abc25c6f2be5e47caf49c305aa8ea539354d339088fa528ca228a8c12748d83d8c87e2c9d99f270deff589ca4b) (br 37 (br 114 (k 3 6 0x4a4b92dca5304cf) (k 7 15 0x62ce4b5305151a25b84f9e4a92dd826399f3d0d533ca53cd2c65ccf3fcee4b84f53cbc5c53b33daa31d4a94c848f8a0c3d3f4b5294651113b15b193e4d60e43f1612e48a9d4756d337f95f4ec6333c679bc3199e99a7e4eb1)) (br 87 (k 3 4 0x12f13c5aa54e5) (br 147 (k 4 8 0x72b14dd344d531c909624a9bc9e96a9f) (k 7 15 0x344dd314c109f23d824bb552912e48496a22b1629ca6e9113152123a994d41cae2b12dce56084ab04796a98eff0ae0c69f2669e9dc4aa5dfe728dc51ca74f90f4cd1e4b90729ccf15e7672e2c2dcee152334792e304d533e765f))))))))
(k 7 12 0x344a9609aa355210cd2f3308c60a864b96e530b76899e6316a3447921ce52c58230572305aa12a60a427298c93a2f4367a3ca2a5a4ea2a2848f2b490b458226629b456a07f23666d118c5894d72305aa2bd9f0705b91e23b44953949f3184d48d47a3ed135666a7))))))))))
(br 97
(br 157
(k 8 15 0x97d7acc54d435997d7f2a659a3ca99174f18a5baa2a18a51f57d574dd1826eac460953054a64254499d153933260aa3219ac7c6088eb04b12048b314dd9a93526b2947552a4c1c82aca46a3aa089098284a6484d043164287c14426868cada62ac6b2121a1ada4863262a0b59d095243d1542415b154858a6e973592348aa4254a12b122b1d4095124b213044dc9d62983152a260c243050990d0c47a670f528bdaa4abc8417f7ba695a2cd830943e6b1726a485358fa6299a5e96a5226b1f9287726cbf8a91f2fe2ee5)
(br 69
(k 0 0 0x0)
(br 165
(br 114 (k 2 3 0x62c4487) (br 127 (k 0 0 0x0) (br 135 (k 5 10 0x1ec970b3cb8bf4316663aaeb7a3d7f059cce2e63a7292a436747c9aa4254a934f) (k 7 15 0x14325eb2a532159d4754c2a3935dd691c98347c9e1e5512bedaab9430c52f84b16d2e5787b50cce19c5b22526b31432face5463e6b0c18fa867704b1ae868fa3c358c13b8c547cdc5493abf99840966dd4d4abb061317))))
(br 169 (k 7 13 0xb7b1d454d5174e4374c18bccc4ce2e9ac1c99bfce50fe9a8b92c4b55498e598b322e8f4dc60d4708e428bc1c6ad5bb78b651c7e8672aac26ab8a0b214961e9ba5e4250f8b9515152143cc58f9fe9b24263a2e879fe252a4a6a63d6c4863e8353cee2ae84c5d3928263a2f0f39686bb) (br 173 (k 7 15 0x12f2a54d18eb38ee40a725350553d53352cc9ad0c97ace4d5722cd8231462abab511f2fcb35a89d62d445c98a4456b450bb5c9625aaa48fa863b87b59aaec19984ea6ec58ac5c455434de66ff1094966a8a85a94d4a45ccd55260ccd154962f071368fa5a92a8e506322ac8788a2ae5) (br 177 (k 6 13 0x2ccbf4dd1741ce52ce66e3ec591f4191ea7a6e5f9caab1353963e83dac8b9fe83aec8791e505098b9178f91f4dd7b4bd0745d3623f351371725887cd4c7b59ca45ce541d7743) (br 181 (k 6 15 0xb689f1d566868fa8e97a1e7fc84204a95bd3390a224ce3e286952a61f3513383a5e4863eb30a6aa63e9b91f26aa3c851da19fec72ce9ba3e47d4da1a2ae5) (br 161 (br 93 (k 5 11 0x2b294c8490a6b1d09b90c3d1f1825787799aaea88a9a28dd8489b87c5c8fb1c8ba3ee5) (br 189 (k 6 11 0x59b04b523c1e5094798263953170cf376424861e9ba5e9b0a3a3a11aae42526522a49b8bc1c9c95263bfc8b9fee5) (k 7 15 0x10f28c51e2ce52929a9cb930828e459947074bd0f55e429a9098b9cbab0afccd098bb0e8788bcce3e59d49c18c7329fe25a84a733557497a6683c8457e6690a1294c5f5622f3360d1f43cff26a43e4243d094a62fabe591f14187a5e839ffab21ea2c5f764843061f4919390a8a878a92e4c199c5f16ab))) (k 7 12 0x4dc2954d4466eb9c5c4d5670f18a5a9bb073943fe42a49ab8b8832fd523064d6e6cd8a941c7d8e1625aaa48d23f195985fc5ca931c83acef641d1943d1f2331723e59b1f1672aac59d2145e3e5451f59d4f3b9355b4c52e6c5aa60ebb)))))))))
(br 153
(br 85
(br 93 (k 6 12 0x4c912d50f290a5ab9142a4935445492230745d7ea90c12a60e7fa4e9f2d44485f94a9d19d2d45dba879622a4a55a9fec7) (br 70 (k 5 13 0x4b8e63c8b50693ca44a9a885d1ec994ea5ad113aa8b74a139496ae42fd3a42a42d5) (br 84 (k 5 14 0xea44a5a3e8823c93a58b44b52e4e520a589cac11cabf) (br 140 (k 5 10 0x28626a6d2b4721cc7b49c8ec126a90b54244738ba3ebf394b9) (br 154 (k 5 10 0x182b9524e54a43fd0750d67608916897359d1f638735f9ca63) (k 7 15 0x45c8ba3f7725e94a3abda3f633fc609aa5cd8e5ccae1825c9aa67cb93e27290a925c9aa5246363dcc5cef6b1aa69debc52d7b526e7972f8c1479391cc408f6473957e4452539515ad85f9a3114753b4863f27))))))
(br 81
(k 7 14 0x152b53942747323d1a4d4c6a894b56e8656d2993952d12e42668a9ca4246493a868fa33214e57223f21275175fb542c64e39b16b19fe27489344f652b1c1cd6a5c8a51a4871125694ab16393e28a9c88d9089e2b98eb353d3720c4c966bf26a48a9daabb)
(br 73
(br 93 (k 6 14 0x11f20c5492a7facc5482ea0eff598e64fb14ad2c459ad439b744e4895989391ab34dd3ed5058d8d8b18b273fd669b8d541b1c49d2915d66354b13758e24eb52bc738ba0ebf) (br 165 (k 6 14 0x45d2f0c18ba1f7767c60c9ca9a525f079629524c9ba49d7e60825c9d8e2bd2794ad456cbf5ce4eb39278fdec6a95e8923e94ce4e5) (k 7 15 0x44455234a91ab272fd0f31d6712f4c92782c7c9a8c78ba862746bb389cd8444a72d50d6c754e3e1ae0e7288f54cd52ddac9aa326885d1e4bf15d4d64eb3a1e7f9ad8a2c4d106cdd2fcd5468c11e4955481dcd68f97f2767d8b58c1aceecbbfc561826394a5696b273447f8d658b14a91d82ecbc7913c45c93aee5f59d8a469ac964a4dd2fc57304ff354b75b)))
(br 65
(br 93 (k 6 12 0xa91ac1e4b9484a55988748552c525454895525212a532172a92554ac1182dd1fe87846a562ed51aa59942c7) (br 173 (k 6 15 0x46879629726e92a6098e6a97e729ec414c7939ff6b0af5325e0b89e7292c49d321bc57354bf4693e6b) (k 6 11 0x18aa1bfd272fd1f41c5c9aaa28b9374d549dfe638c7bd86a97c4b58d2731e3e2fe0e7b08abfc8bc9ed6a19cb8b)))
(br 89
(br 93
(k 7 12 0x49d1924e8c9529909d54ce64f9feb113e2a75b14b4347e4e12b175253948632274a52c66a5149d2251ad511a5293e27c7fa64d52360a2329929642c50a539860b54f62447b294eebf04e92a9a9125c9ec733154a225aac7)
(br 157
(br 95 (k 6 13 0x3ddcc8f2f6b38e6938c60d8de3b873358f71f0f66a93a4784718d273987316d6b170732446b1eca562aa24695307) (br 96 (k 5 11 0x8bab7195455f02fa646f2c49fb9a3f2723e1eabead91f93b143d93e53a0eb398ca9) (br 106 (k 4 7 0x1515a4d112f454e447d0ad5a7ec5acf21) (br 92 (k 4 9 0x43d0747d5157d5b49ca925e58a42c5) (br 110 (k 3 6 0x11749c93c7d8b59d5b) (br 90 (k 4 7 0xa52a494a3a2732f515214c93ec5) (k 6 15 0x13aada35272b693a644bd054e92e2752222a9ccbd4b4152d485324fb14469154b52162a94a113a4c94a2658a4aaa44c94a4fab454854cfc48953634b58ab1)))))))
(br 165
(k 7 13 0x11f0f71722eada861ee0e72ddd8b06f8fb16ad8c12f644b54c726b5b2fce547cf72722e1ed4323e4e72abc8f8b3c5d5b50d07396eec595b17e72a3e7b9395e6b0d5514c18ba5e22f77ad8b52e54d354c18395e72a3e4a497a52afd6c90c7e4e4b)
(br 173 (br 75 (k 4 5 0xb1174953165788d7fa3e6b) (br 53 (k 5 9 0x3fd2713a449424692c938d12fd1a27489234a1255aa7b2bc3fc5cb04ee396ce9f) (br 79 (k 3 5 0xcf9dc62b3e57d9ce5) (br 87 (k 3 6 0x22e7b12cff39467) (k 6 15 0xbf15c3955209f2f175053958a608956a98e3957e7b0af5307b20505468274f68d3958a589826a98e4b093a944a97ed5394f6a999c17ebbc5d0f47c94c9cf66f))))) (br 61 (k 7 15 0x67caf152ff0ce1b93e7f91c82a2e9a98f272be4864e49cc79792fcb94931e1f7b1050df2f45d8a3fdaa2f0a9375357fa9c6a98e1aaaf1cd9fb59cb6728ab39cabf0c52a6d65f497a6b7bb196135482deeee93c7c5f9aa29a8a4ac1cb0abe5f95e65eee2228ab15352a5fe8785f2c77b1ca4b1cd9f8f8d5514952fe0f9b18a54897b5f215264e49e2e8794e45ece7297e515515eca92560f8b) (br 143 (k 3 3 0x2357713327) (k 5 15 0x13a4fb147f9aa8d464484c745d3550c4b3993e3bc9ca6b944f8e553e2cbf09f8bd9c88a2b07)))))))
(k 7 14 0x871fe0a9b050f1f50c7729e6a264d58b8a891a8ca4f172ce9389d8f943355fa54b987b8394e23462c444b1bcff3188894abf2c4c529aa460a4e224a92e4a1242c58393518b0759d0f53a7c22ebf5287b43cee0c68bafc5f9ad5b0c6ad9dd434393ec7))))))
(br 114 (k 3 4 0x14abf314cf) (br 127 (k 5 13 0x4644fc8b59c850f41c354992c4a95982aa4eb335ab6a7a6e83b04b5096c856654a0ec5) (k 8 15 0x1211524a85ca956b24284a8b3559dcc18aa55acbfb9e2c4651559d6c30642a4d0c454316b2d08d552cfc6295252aa7672a75d5997d294b71aa94afab32a4949668b908d516654b151d9ac7c5acbf296429a860917218fcdcd1ace9b936ad8bf564a5a985293ed533d46264d526aaca4a425aa5cd6c305726ac7c8ad9d663046ac2423afe3b94b27a1c5ca18952a63ead9154b52157462cd5495989aace2f0f0ac94ab328e7e1726a982b323b4328e6a26ab328ca1947094562e166a55ad5307)))))))
  · exact (br 96
(br 137
(br 138
(k 6 11 0x26f234ec18e6eaf67691a5f59032eb32b2b321526765664697ac45257a23d1b958a4926aeac58f4d056ab2bd58eba3350f4e4bd3764217b634de9341)
(br 103
(br 101 (k 6 11 0x5854543d3e4acd45c91e4dd7a4acac27cc325c9399a4f17484a2ac37909ca1ebfa5a9f9a92aa4a4224e2f6f) (k 6 15 0x27d5b13356d3f2b1425692ebd2a32104a9425c98e25cce562d8a12bcf64ce761ec6b16f0626687a56f2257334e6b6c30f627c9dada2e9098e93))
(br 153
(br 73 (k 6 11 0x88b2a3194513e4aa5f1b8290f3523631b1cb0a6ec5b52c6a3a17f5517f1d658b62c27b31eb7172bea0a2f21) (br 97 (k 5 10 0x2832b11eaaab50f08323c8e96282a6bc1309054d6d231c992a57226b2b476229d) (br 105 (k 5 7 0xaea4ebd13e6a8775ecd49a97b2b2772109f1425ca1e6a2829995a42c5) (br 65 (k 5 8 0x484a2cac45cf6264bd95a7463a24448ea4c89aa22754155143d3ec5) (br 61 (k 5 10 0x972f46b2563ba9c4450520ad5204992f53a44acc539522753941566c5) (br 101 (br 83 (k 4 6 0x13f352f52126f2b16677) (k 6 15 0x58a3c992fc19c962d8a69f25c11d3a870a63997e4b9324d15c95a92612922c66a909ac2c66a5551d8ba5675121c1a767f12e3290544562891594d511415694f9624449d2b4992c50ec5)) (k 6 9 0x58cd5494848b8d5af91d445325ecac25905264bd29295e6cd62e4b60dd6c504d5a4a2e908bd314b19a89d224a93179e486bf3b)))))))
(k 7 15 0xc32cebe2cf172b45ca0a7627eb28bc84af2234911baea7653511476568b89ca231d2c69203590653c6d2d4fcd4c745c95a724d65a4ad4987accbbb1a6365646e6ad3ad89aabb3931d5145d0f0935ae6a45aa31bb7a42c5))))
(br 138
(br 160 (k 5 9 0x1332671f43cff58d5b162408bb32d7a13aac91ea2af5662ce922f481273373fe4323) (br 166 (k 6 11 0x12a9b96234d1e8d9572b2cc46e5659d249fab297abab384b33d274dd1b2ae56bd0c3588935ce36c7) (k 8 15 0x31d21242265ba96890b375a451567fa3646d8e5d1625153751ca2c8d2f959671155d5258e90d9448d6663e54566424bd2128a8dd665646d8f8913b48e569092309d23e472b2ccc726721acdf495a42484292611dd9549e7631acc9346c486668da56ab58a0493a6e8da76c1a5e918ae9f56d909d44864e8796760c47e7699adf21b28b330d1baf93b7f93f524699663fd454dd965bf5a19765d0c842c4cf3eaded0e0ccd918b31a6cf27f279784ed629793b90865c864765ca9212cec1a43654bc31e76ffc49255851b2564ae467f92c91a1e43e5e7f9dc5d93b8da1e47c32e8b2b918a77fdfc5863e539965db3eb2bd)))
(br 127
(br 98 (k 6 11 0x12f48656b319673159415974348ca18a6918e71b13f48c9f31d969092131e369313e4392e4796648e42d3166bb) (k 7 15 0x4bd454853595acd6324d1b21e9bab6a2a4e9f96322c88a824b545a3947b2acca3acac356e561cd5b22c544aab7acaad9525bace7632c659cd5b22c9311e3bb0e3691ac4d32c62921e9176732d8b53ca4d456629ccb2b2baa421bc9f58acd6330e560992f52a58a0ab324eb60beb34dda6121aa8d698b2ca78da46bb))
(br 130
(br 139 (k 6 14 0x4841ec2feb6475baab598c326e4deb6830ef1f26e559aabf23ead9aab35dccc0ea9d1b4cd2f44e95663ab49f4dc9394339a6ebb2a2a098e9bc766690b2cad8b34dd761768eccd21659873b) (br 147 (k 5 10 0x2cd371022eb2cd346c31676698b34eccb2ed394de672111b18a58b2ebac70b32fe762ee373f) (k 7 15 0x2ccc31115ad664d67626ab3558b5cfd114d5773305495a5997b3b9fabad30bdaee7f431a661aaa556672116253ab69ba3e9794728ec515b30ebea3ccc5da8e56af65ed525ec7e6a29c2ae6631ae6a1916499a661cd6ce47d43142a18a75e8449246d4e5455493ebb23ec39f8b4afe4faac4fb2cc30cb5e9476eaec5397662ce64247cb1a4cb110e2fa42cb23e499629cb0d8f1b)))
(br 135 (br 149 (k 8 12 0x4ed411d4b74441acbb618cbb186b524bb598ab46d4eb11968d890d95a65db146595620cab2b456956cb2e5863558b514ab2e5a6cf145ac96753d435ae822d73ba686ad64c5334b19a8c32ecb334e231f1a662a3665869d65675d8d32eee6316c658855e76a0a22b117663a552f59d6c98895376a2566929c97d2b4bd17ab13368256575334b13556b2a3118b8afaaaa7d9c5598665a9ecd18e5888758daaa7d666b33) (br 139 (k 6 9 0x7b17767c4a96266e2e66cb2ec4cd961973355d1eb3ac618b65ccd66c30bea19865dafe50d7f3b91f3b) (br 144 (k 5 9 0x2ccab19ec319e5397662aa2b2b2c5966aa08cf5eb4c8f88f98a8332ca7a3a5f1b) (k 7 15 0x2b73346c282254b14c97ab324c2c566ab99976266b36193b2f5a633cd3314a0cccbba19553148f59d438dd2420ca75596645899a1cc32c57614f99d652f65858a5eab5ac8b25ecbb185563f3351cb3d0ccb4be3626696d6461b367735)))) (br 141 (k 6 11 0xa3aacbb30c32cab3a93f41a9221d2f334b19589fa6abf2c576a9196524b12fd355da542c48b24ca4aad9a4ad3fac8d322c93b3a7c5097e589962c586c7) (k 7 15 0x1491564cc7c2c556b5c5c4e56645a7e0d531d6262ace4e167338bcac8ba3e13f336e91f2cd625f8b30b199c5d45acaec16231cb98fcac67474bb51e66a2a72c3098cae665251716266cae4ecb0cd93b4ca39474cd3f548a4d1497ae4d55988f9973f1375d997338ba5723)))))))
(br 92
(br 127
(br 148 (k 6 12 0x11328d5706decc2cd239330e564ae869d94d16548a4a4eaf4dd8dd44698db1b4c78daaecd14d4ec4ea834346ea256c9da473723d9b271566d9764fd519d8db32e372d) (br 98 (br 178 (k 4 7 0x24f512743557a86ababaac321) (br 173 (k 4 7 0x14d5e93b512baa910627c5348d96899a6cd) (br 145 (k 0 0 0x0) (k 7 15 0x28661cad1d43c598b330e56b1a8650e374729a3692e7f04b50a9acad668da264da9c6d90e90aec4349da88d366a43a10db2ecd344e5a50e4e4ae428de5c4fd4d358973f8b358c9b44d1b5393b485762cc4856661cad6350ca1c6e8f8d24246d3b51e7ebb951215752a35d3352da69113692b4bd634ed1343d2717aaca27215988da0d0f2429127d2f832868da276f)))) (br 93 (k 6 15 0x12b0b195b2c25b212c56651ac6d530cd31669b8b35cd6330e56db1a6a8dbc9ca436506b959971b152091599a661b6c9d9cd6d23) (k 6 11 0x25b2b4ec9b2accd46c51ed229e7e11a8518e9d2a290a45666e8db44d1bb791b486ca1275993661a74cdadac523))))
(br 137 (br 148 (k 6 11 0x11b1baadb0236e66cd55ca48c297b2b45c88d24db99d44aaa561634d37637451454d996545815169248d4d2f4ad6dc9c5991d2af496397d63e2e584b19a94d2c5b72d) (br 103 (k 7 15 0x48caca0a6b2115590a4f1723a88b1c87a3a61c6935a545086e99d6f58522638a6a828e93945e2291a89512be8a256af60d33544c790a5a25a2f4999c95443c96445510c491284f64dd753ab309d4b5664e52d9a83dab69da57395146d0f625a769d15e87b357a5955190b4c9989bcad17a895193887a75515d68a4acb39c88d2f6424d65acb17595aaa568a88c2c74de7226f39a2899b069d87a5a1e642c3) (k 8 14 0x26e6ace5452d31b17b2128697935514c73567213e63a6cc38d8d3879352c65b5b1819ca8a9086aa9a88ce50f46eb76f28212ecd889398e85d5e8cd43d2d25d2124296acd626e9412f569166b13753a121599366992ec553d441ec53b4cc3112a30a74b5b66dad9214ad6911e3bb0c4d5114eb2ca329c6698639ac52e354bd122d8a3aa8a8290a22c524296a243a9254e57a468914ca229d0c34ea4296ac5662cdbb33))) (br 136 (br 145 (k 6 13 0x58d3a8ea8f3349d1b09fc7cc52cd0d6a5761b73346ec633d29aaa8f452562c59669946cd1661131f2ecc56da5739) (k 8 15 0x1764fd14244a91b4cd8f91fa7ce53706dae99b3f4bc9f99b170254b167aed8e4e4cd6d89ca8a55952b34d465b1e1e306b331c59b6e4e5446dd8ccd2a2a299b0f8bccc99a5e2bb333329a93f638fec334d3a2762e374a89ba34eb69d8785db0a58dd4d31669fb6c9d9381d499d467f1f133315b72743d524ccdd1973f1a70f66899b6c36ccd86866aa7326ac7c97c3e732b11f2df7334c4a4b163a8a5db0ca395d95cce7e47c47db64a97e66a0c3992ab7acb731b686b4c315523ca72c3a693f33461c34999b48119a952669fad9bb1b)) (br 135 (k 8 15 0x13545c5897625e10475516a3436784bd664ba9a2b29791c5f67d0e8eb18a358c9699ac1aeaacd0eb6cb156b593665835acd8a5d89b2cd9e2ed3b58d6b59e3ec3061a6c59aad9e485359dad6b1ab6d30cb12f65956adaf6ba56541a486594ecf196cd9565da76b3176dd9a8a1b2c8f59cb995959d63a1ace2f3313665891599ba2459e2c5414e94e2c52162861ac5415d8bd3553519e9ad64a8d345ad9e3369b418f8505624aa5eb30ab58b2cbb27697b4eb6564b16445d53aa2a7266ab74145e672b2b2589aa6ea9a9d8971ed333766b1b) (br 141 (k 5 9 0xd525d5b2b33f2b69fcd40c29cd45712468f4d0c3ada9a90cbc5d98b23) (k 7 15 0x2525da9adb34d1d0adce485335454b5216d92d5054d27f29475a6b1c7c9699aa18db93cbc549224399a334d0a9b2f9ca8a5053f565694be4296890a5ad53351d5364f2b1b667a7e95a5b1713f668a0b033f28481ae8a3cfe8a28ebb33e4323))))))
(br 88
(br 98
(br 101 (k 7 14 0x1354cd2b26a90a56b3242959028da24cf08e2a5214b53f4492d98885484912a56648646ff2de63c5c4b4a9598d0d4565a6a4667c4c184734c91a22cf22b52143c9f6688d1858e0d4994841aaf43d234ad4895d4850b1511a2e8a3a1e5f66c4505) (br 89 (k 6 12 0x25687a2c7309795b1c4598e7908d2b45d40945206ba9aa14889498a88a97ebaa89114552bdab464553348f225153345626515510f54e91053bfd15958bd4b6272128a2265aae8639f69aa9) (k 7 15 0x31d17484a945424d5226a9f25d172a6269b09b25d2117c95a425ec56268b48c4ba6aa0a5eada9a91824cb61ba6644d2747d8ead11a46d1329efe1ccc298a4489ac699a4653cac505238994e9f8a9234b62e23c2a526a1a6cc729dfe29b450faa9256cd88b6c485474dcea4cc89c8433d23899fe561fc2d86e3ca667fb6d172f55a44e1ec3)))
(br 106
(k 7 15 0x12b46c46d3b452a495a8ecd17623ca716e5e99eb31cc8b112568ee44566bb9591f1dca78dc3c31cbd36d662cce62cd16499464da3609f959b636eb6b34dc9b46d7691bfc2cd377fa2e45d2733666226370504eacd4d21523a28bf9693348d9a9083c93aa30f290a6d9f13)
(br 110
(br 84 (k 5 15 0x484a387a668ba0acb4ad2344c48accb708b535612659655af487aecbf) (br 102 (k 5 11 0xab45cac8bc850f17950c8f4c596458e62524cc4d3626b13519569f) (br 94 (k 6 12 0x2370f3fca8a3657917130ada8b12b0862504ad62497c9499246a0d247fa373f28e91cad23150e2b088ac9435175232129a56499a46acd24accfd2b8a8712276146e4279) (br 95 (k 4 6 0x4551144c89a5b350bba28f296c5c3ca2721) (k 8 15 0x13b0ef4515c7323c1dc6f95a74264af89a6c8b26689a8c13ab345d4395aac45d2b99a7e8d90f4cc2ce1e8da632b1fe8dcfea2123354fd2b11694c5c959868a4ad3f44d171865a1234bee287aba89acc59cae2a1e4a3175b8a6a9190b2c9da5690a362c294acd218a9338b91b47e0a1234ed751b88aecb712a4b7324b4f212a8b9669db48c211146d2d4cd3b2b4fea22568b09930ad246acc56a8e958b25da568a26687cae2a51cbb1e642c3)))))
(br 102
(br 101 (k 7 15 0x14743d3356c82cc488a8a96a1f4d1fe8bcfca3a7e8da4299c8c95a422e20ea82db31d3f1b6565415358e264894fd24a6ac24caf499c86aa1476d97aa794f9fa4355358aadc445252aacad3f2aaa0c873a2f43f95628ea0dc549aa91edb17b3f21f21c590f4866315) (k 7 14 0x50d2322c87b0c878db28d5a2b62a9199f1321e519b636d5b1f031d5a976d96e4599e25c8719ead1d5862b5467712b43d866d94612e4f9fedb24ca356a243fd1345cdb22cab959138793e15649a7c61a3645b1c44d1f8a9fedb56a3c48d1f044a3e2a23ca14ba471344425f1556e26ff6d9634ccdb24d5651a9c44d164c4895484459e8ac4cab4f95b4ad1f12f8aa4e90c4d17445b69b))
(br 84
(k 3 7 0x3fd0598a4644b2cbf)
(br 78
(br 95 (k 4 7 0xa398e266b32ad231545d05) (br 76 (k 4 7 0x37acc79194711dc1e62a679868f) (br 56 (k 4 7 0x2a29fa468ab2c32e2a8f24695) (br 176 (k 3 6 0x237155fd135c435) (br 26 (k 4 8 0x28f25659ac65196771668f24aa1) (br 196 (k 3 4 0x20ab325c5999715) (br 146 (k 6 15 0x22acb123659468f0a2894752348e4cd455a45a8b8cf4a8225443a149861e4cab308725d864595651976a1) (k 4 10 0x408524b91635acc7723c6526ea1))))))))
(br 60 (k 6 15 0x89a0aad5854d494bf11f56855986b33e8e24487f28cdb1c51e5094e4ec8b4acbb6782c9135d167491672b4fd9657847d66915fc5438ac24ca4a4553f11c44cc46b65899585665397f21) (k 8 15 0xff15a2e872552365448b2bd1b898517fa0b4524a33c971b651a2e94237bd4c48956931c4ac2a6e6459ac2a89332bd1b89a0b8d1fe46e1f692362bc8b46e269f9fe82d742e8e24fd5d5695d29b1b18f3f2bc2eac256e646208d2c86a508ea164351d4d34d0cf4a8ea323b146ab489ac6568db519c561a88898e64b95657b6cbb33ca31b6b3236918b32ac4a26691d84a248ccecb0e699a2647d662cd56bf48c54266cb2acdb3886da2cafc4865a7d0f4c913b085da547d1663e97f250d44489a3e92a5d2652321))))))))
(br 80
(br 106
(br 144 (k 4 6 0x87a9c538ff1f20a868c266b3c8697ac5) (br 102 (k 5 10 0x27cdb1464f9b6bd1264eaa4a72ac89956c719e4eabcbf) (br 156 (k 6 12 0x47d3317a86b140c288cd53f4359e23695c350f8f86dc358a790ff0c74ecbd67a4662c4cbf9a867a671395a7e9d) (k 7 15 0x97a227fcac95c5c21d2336d2743d1362a522f66610e4aa0a9d2570da892b48d134cd0fc690d20a87a1b51c082ad1324d8f1b4ceeaa9061629354fc2b4ab99afe91a1f171667fa272b4e894adc7f13ac70eabf3150b45))))
(br 102
(br 94 (k 6 13 0x1134ba463d94655a744f97e6395618e8fcad3b150a91e5064b91621ec347a262a48d1ac8b6393e47db6891566da9c41896ada763d90e8693e8788343c67256258f697619174151620c9143d46cf) (br 130 (k 6 11 0xadb151f274892ac97056a2e9b6294e5595edb14528e3e99a428b9fe33a72c30c54ba524e94e449274d517a699f13) (br 136 (k 6 12 0x63aac234ab4e8fea929c27c916d9168981fca2651544f9b46d98648d1343d3346d352891552c510e4699e4e94eaf226bf) (br 70 (k 4 7 0x10f1529f9b68bd34899ff3514689a2b29) (k 6 15 0x869b65d1141b661505694e61a4ae8486a26559fe8ae5462e244193e56df44351b4ae2b7110f3fe566da2f4d10647a565392b899328ba2a34c4ccfd514561a22ee09b49922b0d2eca48da6735)))))
(br 86 (k 7 14 0xcf2ec33c4a3c8bb47e738d273690898f99e5d8f4679765519e5dd748f9b44157667d1467a5e2cece439460f245a375d18663cae265fc5436ca35daa4439b6828db26505a18db3597e2ecdb34c9193330e0a8aa1f1f20a8f176bf2f84dcbc8723686b6c4e63661a67054192f3fd1545c6193a4ccc39cc166e0934890a4ead2891329713acf2732317a63c5626c5) (br 84 (k 6 13 0x88939829054fd3421d2f88a521871b82c342fe22829029d24e86a1ea8b1a4c68aaea2617653c14ff18699c4e7225313b08754a49d38af495) (br 94 (br 138 (k 7 14 0x14d1c5614945596653cbc4bda61d586639614e922951864ada653a1c95966928b397e0c5664699a8c43e562eca78dd9c26e92b4cc39d93729cb34ae4634d3f99c845598630e36bf12f1ad1bae93b1ee4227cb730c8b1bcb331e5713) (br 144 (k 6 10 0x18ebb224cf314388c527289d286926471c6913416ba791655d94ea898a5654144891aeccf315224919e538619e58a5523e678ea4e58a6d) (k 8 15 0x44d0f1775851f1eaba4171a2668da7f250bb679c5614e8c50cf38ac29d2ad4449d3324aa6c3ea3691b64394699a528297e8999e44d8a4151320a5fe256110567a46714953b4518a5d93a28d2f87833e6a91a762636d1b19f13828a77fce46252524b5d4ead246d1343cff9c9b433c5d6550549499a3692ca492d0434e4ab08e29da885957d4ed46d216656d2349d8a4ec7b4ad9f1347c89a568dc3c95a370d3fe7279))) (br 78 (k 4 6 0x20b0d44d1725645a6641976c7) (br 134 (k 5 10 0x236db093d15396d842a64759088dce52182aec5d986af1159198648c76bf123485b6a7) (k 6 15 0x751a4bf20a3ace51519e36cbf44c811b68a1b68da27059c8248da67c16425362a8d03a9334d428b43d22a5d1134d481a288d8a8f37d0408d3135654d414da8a87b5d))))))))
(br 84
(br 110
(br 137 (k 4 5 0x1512a32924499aba8ba4d21) (k 6 15 0x9988990aec5255d4fcbd1c6a2408bb26ca724c89489334e6431b04cf4234aee43271124ea3f170b399a3e35535146bd11799a771d5dc3d2311b2dd2b48cbd33652ff))
(br 102
(br 98 (br 76 (k 5 12 0x4cc9fb1ae24ce8e49d339591b275454367287c448291b86a1f311238d9fe8691e2ba4482ae321) (br 52 (k 6 11 0x12904ecccf632cc39f8c336d174ad0d91c4427c8730e222460a6114743e2282a53710b8c8e2294d8423686a8b11585393dab24fd612b6521ee9b51) (br 58 (k 5 8 0x29a515c446cff435261950d226ff4f90f112624893544d1b4cca3d162329) (k 6 15 0x44d8e2b8924510f4990e4f9b43f8f6619949d23e8b9fea1a764459661a2628f11999118da42237119c89f1a68730c424e421cdb114845b05)))) (k 7 13 0x32d132248f254499a69190f48e6643531a8a9c4453f2252399a745691341a2248d1798a1a4791b44d3646d334b54e4b4fe10d3aab5312451254447c453b2927e9892e36d4e12ec336cfe25d3a15a4d9870511b26e0a63a1ed5234bd44a471f))
(br 106
(br 98 (k 6 13 0xff49d0f699164991159d768725eac9e45451db4a5a93a3688a2edb1b69d9275a66613a5ea1aa6d463621aa6c6e7305049ee35b96a8a9191d88c4c91a269692b48e1b21) (br 94 (k 3 7 0x6d94689a9c8f2249d) (br 91 (k 5 8 0x6da0a89a9c891b689ab420ca75d90543d118fa544193aaf) (br 99 (k 5 8 0x8fa2459a26931114a50559a3689a7414341a1c5f4a890cad434ed6624d36bb) (br 93 (k 6 15 0x27e93a9286a3695a2e27651acd0d46dfe878b329c835112aac94628db64360b3121e3c9b6711468290d4a8db28d0559945255052cca34dc4491a5a48e1b21) (k 3 5 0x40a229d4843a932a7))))))
(br 98 (br 136 (k 7 14 0x6dab25fa0b752144cdb6ac97f4523687a724a5654e6ea1638d8a2db2fd13a2aa34d17e4fa0a3a8f489ab26d939829b417e8293e611f495a66ca5a66a63545d69674bd052fefa9d2ce4dd4928f39075b4b033582a469781d57661c8d7f0d2a289a4e87a731d) (br 130 (br 144 (k 2 3 0x995d50d) (k 6 15 0x1a49953575059e0532810998da2644f0339684099c7d2f49d1b2fcfc972cd5a46c9bc369a46c59c4e73510bab6d222b50289a7371063b6e4e8f975536a29d92799a7331)) (br 135 (k 5 8 0x30cb30dac19124ba1c98902a89e499aa31317b21) (k 7 15 0x12d5456112298927aeaeaa885ec9e8a244814c5518d92996b6c10647b6e8620d2395951206ea26ca74aece872a2258c2aba4e96cbc4cc84ad94d4a51d489394a52db888129abda8a431324e99a43171515152dac91b4e52d97847577235f84ca72bd1d6430d)))) (k 6 11 0x102ad2d38d535a51b46d9471f10528d063b92128d0565aec89a74bf0ff6da4689a1a8788f43596a7)))))
(br 76
(br 110 (k 6 12 0x7fa465b9865f897a5293c550528eff9f9aab31665591616643a75865b943658cb1dc9f669ab2b0c3354cf2fd3a66a5a94a3f171151c4f248912bd) (br 106 (k 7 14 0x9898a3ed356d2348112a4085fa053136cb486902389e48b9852f682b093f96ad29d0614352db0ae24368298ce44d8ff20d0f27d0d539465597a5fb342469fa3696aee1a2ccd346dfe8792648d0f45d136790f4352b46e3e44e6629c4d16653c347d2f58b21) (br 102 (k 8 15 0x26cb72bca31365595a5796e2b4af2ad16368b730cef2b0cf4448944cff45656951fe95a6291a664ad3116e55d0423e8248d362a1145915a6d949118f9495c55d12228a62aeab4c32528dadd8adb12d22b2747db64a65613f55e83151418ad1527919314448f98b058dc342450f4993a67a3e122ad62c5c5397e5589f5789f46d173fd0fac9154cd1f33efa256a0c54c533ee228f1f82c8427c912e248a8294a759612251a757e28d4ebd) (br 86 (k 7 14 0x14119e915644761a89a0a4ad3b391131650d0bf86a1e89d352948d141164b9849d4a45a21b414c5292e91a25686a469b1513b2d21a10d28c555d0846d9882f90e579e50210d504f3153883c95e812480c42136e2a36cc4712a8c517e4b966899963fc54bb33d220db2fd136297667a44489b68abd) (br 94 (br 78 (k 6 10 0xae8a3b11e5810a2c0d15391469c8f28788ae0465a3a82ce4b22fd1b33a045991e5f82cc4d2f25f41644a3d8596911134bd056597e71) (br 72 (k 5 8 0x87b3c6d91689905485135993ec5115599463f976cb08f435135999657946bf) (k 7 15 0x2724aa8210ac22084a1b5029888691e9f20c95c3c5789459aee421165d92eb32bca72345397ea69b462486d3150b25d8bb9092427d398a8c511f636b2b0a73159890227cbb43c86ce581a088ad06ba13b8acc6d247ccf14e5da3e4d2ba9d961436ca4347f9038daca83153164279))) (k 7 15 0x98892b48fb5d0b25faba912bb4d28236d4121d230d0918690da4a3448afa2fd13a69844357e4ad49899815c56113f9399f41aea74515669591b4ae1a235b63cce4c090d27ec2989762e246df50d4c65236d0da08b8a446d96616ae286d069b1503cd651d4091d98cb44bcff1261a2e8fa44c251265aae8aa2ecf22370d82891a869fc368321))))))
(br 110 (k 6 13 0x2269caccaf12b999968da2651b1cbf2eca4a829fa72828b331d1f2fd0246dd48da5689da48da26226c72ee575115645d7ecd) (br 102 (k 6 11 0x196ab10d27cdb44d2317d4e4aadc2b69b8da5691a2633c918a24bb6c9599e8b2464bc354ec5246bf) (br 162 (k 4 8 0x4e533539764cd66db13659afc2371abea9b13) (br 78 (k 4 7 0x8dc4ca4cbcbf4150d26a828d28ea1b39) (br 156 (k 5 8 0x26e93c147509f96705c6a347d47456e36a397e8fa570d) (br 134 (k 3 4 0x20b1b36cbf) (k 5 15 0x99e157120412e598ca30ad37da4b0ab88d3756744110fba84a2a8b2b8d351d)))))))))))))
  · exact (br 106
(k 7 14 0x46d311a32706ccfe62335459aa463464f192769faaea4a33254ac4cd9ab3ab2166bd958b3304d791a324acd3a5860a4ccd22cb334e4f0d1755a6629283364a9eccd354c6ba26725466ae0c52e64b33a89330c19991f2b466962f4cf334b32d4c5345354668b1109335c9b1e4a392eb78f29593a56acd8a166c52a4d734cd1a88b36789f1d49aab52b24493a569299b55588a73149726ccf445b309)
(br 146
(br 98 (k 8 14 0x41426e8e53a67b746c1469f849195a90266cd41e4cd84a668293d2c4cd4167e15b092d4cd9aacc668af27c9b28a57a22b384cac28d3f59e12426b24268a829822b59b0d15d28d573367627e6a9e95151e5644426d464b8cf0912751304cd9f91154c95c268a2a285a8c9595ab315a85a4e4edb232868931accb36c27edfa357727cb1a3a7a27d2b32485b2a8e12bd1659fb069e93f60eb61e4892e4c9a9a16192b2d4d3d19b49d6e6e5fcd73263616f59946af27b11166bd9592b2162ca229ade495aaa6bd645797ac92565a9926bae66721) (br 103 (k 7 11 0x1734240a554ccd5782d249ca6684cd415a559fd9a88cac51ca3d5d454ae12db28ea4a469b856b36670d165a984d8af56eb488a92a5604a996755998ab29e162a73932459d7ca4cce3611bb2b275357d115265721) (br 133 (k 6 14 0x18266cccadaf6c1ae634d73659725cd4e5bd57999492f469df555a98af52657214ec51a7aac99a29aacaa3334f54590c4519) (br 88 (k 6 11 0x4d4de8e245a59eaf41233d65982a5335511539c91b6ba5617a66d4c66d6666a8c84669825a8a3b34b59caea90a53190cd9fa9227ec152459b3666334d75b49fa8a7b05) (br 148 (k 4 6 0x18309464999830d0bda299260aa289) (k 7 15 0x15a4aa72a4ab2c120a568fa5a92ab328460af427e42a292156582d7095a34a521cab66884b2d5a8296a58ca348d924253f514b54857a3044896a2ea9ee2565505473f5443051184d14b1aa739a3905294ad03d946c92b552cd156b3090c44af64ad42d52164af4b9242242bdaca0a66959414cdc5a46c199a9d67))))))
(br 130
(br 144 (br 108 (br 156 (k 1 1 0x119) (k 5 15 0x3054d1f48d5394654899a6ec5579625a93749d969f20c868a39fa928cb24d7)) (k 7 13 0x35d7110d126ab95ead6096a2c4b56899a64856b04b12ccb53354f3313e56aca6baae224c94655e4cd35888c935d3565b1439b56bdaa2ad95518ac915557ab539998526a6bdcce96458aba93532728d2c64615ead15b3932636cf)) (br 136 (k 3 7 0x304d33466667a7b31) (k 7 15 0x33db659a6b394c4d118a6082d49d9e8ada0b15b616a699633d548c51a73d59a662b656b15334f66a315a327066982c515e54982d993a62678a6aab514d6670d21a599a24f535525312b468b266632466982b34d673230b53149f9a93327a99cd53f122669964193f495984d5973d22466a8450de56d2b552505332c4c549da31b)))
(br 134
(br 147 (k 8 15 0x2b4b31962a5921ed8966a9c669fc6699269a24599a69315b53926a6aca9accc2bab632cb9324c153a6632cd3344c1358a8a74ea325553f864d959517aa4d551232cc149ca464c8348d7358d962b5a632da22f4a2ae232942ad66856c856914aa9335923252b2b582295730b09f14691abc56a9d9632d5219aad19475254a9648a319256906a724c1e49d53b6d7a24cdb6096521572d90a72ceee858b34cc6ca1260dc59b6353e267294f54db185394293126b1a46cb1961d94ea326e6591ab35684fa86cda16a314edb2ce562b285a8c535cd234cc6766c5352351d0d92c5) (br 132 (br 140 (k 3 6 0x5958a9e99f352f323) (k 7 15 0x183635555116651ab33f53c305b2aa94b4718a6c99e5946699e2b2a9a9d8ad918fa9abe7a5555d5453f51e5219eaf18aa1a0cac57d539ea825d46294aaacf55994aaf375245cd652f657350c5adaa29ea5235cc95567e4fd45506962bd7319e60b6494af6572116f3359e51895b14d7a88bdaa3374adb25048750d355665323)) (br 144 (br 98 (k 6 12 0xa69e4592655946453d9b9987566e6e9f4fc2bcea66aced4b369f8a7c6ab428e7e439364f95eb3b244f92351936d712310bac876a32cd5e2b28d145693262214e51a343d11a51194c96c97b2b) (k 8 15 0x56b04d12cc4fd9a658a9352c13366632c8d2e6a2a70bd1649b5290a36ccb538a7214d63a8fe167334dd3f49ca46995e689929e88b4f646a294f52e6294869aa2d73446b93e56b04c93355599945594b2b36c90ad1ad966899266d567e27eaf29aa2af6570b14e2355a27c418831ad5e48d166d9b94dd46ad5e9ae1942face9515e756489f28caf2a545246d1a968d04f8933756a159603aa7cbd4a90a792568d465722aa6dcac87264c9132ad32d9ad91666094115e69cdd0b2cabaaaa6cccd5a13655ccc55b1b4f48d9226ebdaceaf266d944656cf)) (k 7 12 0xd719a507264c53da193d51541b18a32bcabb99672b1513665649ab7374d45adb29a99b190a35a575566ba2c653ef695a8d930c9519174324db2a8983290a14a953a5a7a106bfade9bd2c9fcf488a6acd95ab61514add4648bd62cf458d55a499256b364618a42aaad95465333))))
(br 102
(br 136 (k 5 12 0x2554e59cf4c53441676542e7a508db2cd8a68cac2173d5865668d7466d3995cd5450d14d67319) (k 7 15 0xa6a8a68ce5230db4fc58af67a0ada6a76a2996db6c9a3271b2a899299a9234549958a4b667215ad95e5655441b2ad2f4a7aa9128cc2cd112295b168a5448b2bc38af46c8a322ca957ab4a48ad5797ab314e6c8a558b2cc59ec8456899aa8cb9c84e54b46d63471eccf4f63295cd462aa2a39274d52b54d1b312b2a6b219e9354851b33cd951e9b09))
(br 98 (br 132 (br 158 (k 6 14 0x65a6e88a328daf567254b30d751f06c9a8635d7a59cd451e52888c993b6c36d4e5e92a28caf26e6e59cad531b629926d1b064ad664ad4721) (k 7 15 0x26a9d1f46b66a598b34dda2ad09336eb6a3a52bd17a959666d92b4dda28cdf451e6a599a24857a3e91abea3375584aba22919234a47951e6b6d0bd35d199089d12b42af66b652462354159e428c8851c46bdd494ab66b5d11948d293451a2ccd15693a2756d57432eb6a3ab66b55)) (br 136 (k 5 13 0x5452b094d54d7325834aca32ce7b211219ecccc114794aaa9b8aacfd3790a6745) (br 148 (k 4 8 0x36cd14d491891d54d74ae7a9995535e6b21) (k 7 15 0x2b6b28db4fe7b2748c2f5b28c85697ad92aabca249912b193a95b5956d248715b4c9d6ece35cbea8851b6569324791535967e3c9658d95e491964ab46add9c568e24c9d45f1b257aaf519e92b544324d72f8a32cd2bb3aa33da6c8427cb15067e4fe8a13f55523adacb1954465a64b91227990a5735)))) (br 94 (br 158 (k 7 15 0x2d64e6ba36d951434d75152ad85821e3596599555d4a92d562554cb152c95385792e459b6ad14e6dcacc928c9f35db3212925167e9a8a72cd492aa64ab47128aaaa26432915d4d6524a4b3959633252b9392b3264249d214d6330916a549b24a53352d3b4de8a29621a6aa735cb39092b4861311) (k 5 9 0x934faca3493b2954c4a61290952b1155254b99094f33)) (k 5 6 0xcf19eb14f46796253c842e53d60643292669e94e679af11))))))))
  · exact (k 0 0 0x0)

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1.H4 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 112 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · exact use [(111, true), (126, false), (117, false), (115, true), (128, false), (116, false), (112, false), (114, false), (132, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 133 = 0 := hmem (133, 0) (by decide)
        simp [hcell]
    )
  · exact use [(111, true), (126, false), (117, false), (115, true), (128, true), (137, false), (109, false), (105, false)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 116 = 0 := hmem (116, 0) (by decide)
        simp [hcell]
      · have hcell : c 129 = 0 := hmem (129, 0) (by decide)
        simp [hcell]
      · have hcell : c 138 = 1 := hmem (138, 1) (by decide)
        simp [hcell]
      · have hcell : c 110 = 1 := hmem (110, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 1 := hmem (106, 1) (by decide)
        simp [hcell]
    )
  · exact use [(111, true), (126, false), (117, false), (115, true), (128, false), (116, false), (112, false), (114, false), (132, false), (140, true)] hsym (((closedAll).2).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 141 = 0 := hmem (141, 0) (by decide)
        simp [hcell]
    )
  · exact use [(111, true), (126, false), (117, false), (115, false), (127, true), (131, true), (113, false), (112, true)] hsym ((((closedAll).2).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 132 = 0 := hmem (132, 0) (by decide)
        simp [hcell]
      · have hcell : c 114 = 1 := hmem (114, 1) (by decide)
        simp [hcell]
      · have hcell : c 113 = 0 := hmem (113, 0) (by decide)
        simp [hcell]
    )
  · exact use [(111, true), (126, false), (117, false), (115, true), (128, false), (116, true)] hsym ((((closedAll).2).2).2).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 116 = 0 := hmem (116, 0) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 117 = 0 := hmem (117, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1.H4 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4.main
