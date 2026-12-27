import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H1.R1.H1` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1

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
    ClosedState 116 238 (0x200180000800000000000000000000000, 0x4600000000000000000000000000000) ∧
    ClosedState 116 238 (0x200180000000000000000000000000000, 0x4600000820000000000000000000000) ∧
    ClosedState 116 238 (0x5000180000000000000000000000000000, 0x204600000000000000000000000000000) ∧
    ClosedState 116 238 (0x1000180000400000000000000000000000, 0x4204600000000000000000000000000000) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (br 99
(br 92 (k 5 9 0x11a9a952cd2f50515a5a9529a8b592a0af909d24d1a2ee6a54c8c829eec1) (br 102 (k 7 15 0x242948c59ae2e95a1a8d88dc26b689514949298da12549254d47b9765f2a62290cc45493e27d26298c627ce65187f0fec55dc8c4ecbb918f74a4c58b92d4de36274bb4c642f909da3655db51a2b2a2a62bbc95091571753c632567fa889ed6d732934f4c50d2672b9a8af2b456aac9da658a15651d250d3e55315) (br 132 (br 93 (k 5 6 0x1a49117c9aa0aad1358a93591966d513e91966b5) (br 141 (k 4 6 0x26260ac4abaceafa5e1ae7715) (k 7 15 0x1574cc5e95a40566989822668bd3e2aab25e9b92c55ed65b058c5d394cdaa5ea6282a5a50e4a05f999ae2a0939aa5a9bc5c975b48c438e60571fe2a9e9ee832587d21c732d8b11ccd6355052f460a75464545b12234ac5673b))) (br 87 (br 157 (k 5 9 0x282830ec1ee47c95064b15b5fd06a198c3e53a44a8c62acd1b) (k 7 15 0x1271709362a0a119c590ea5a4b3350c5fa784322aa6ccd43a2aad5b11517ece3995618b6759a5e15106d271556c5f224c10c1498de4b15157e2a2f982ab2ce9e232c52b4bd486632b126559469795b24b674be631b)) (k 4 7 0x962ccad35a365db1468ad688a4b05)))))
(br 104
(br 102
(br 98 (k 6 14 0x2364e957592d45593aa296b4d08d24d3d529324293a5496a83c44b2a0e44982a6cb4305565aca488a9af9) (br 133 (k 6 13 0x4f52b46d294c54f237092631129ab495606544526b4cdc8126eab54d1b528a52ae6325095a76a592a7a888a590a369492946e7f0d) (br 123 (k 5 12 0x14546e4a989f284a1aa513649932b707f92a1288a1aa1052c6c7f23d0d4d942b521aa9) (br 148 (k 4 6 0x26cb71d47f125468c6a19369d) (k 6 15 0x4dd6f585450f99e89ea569bc84f92cabac452d2432556d1a22290a4b3356e86294f94d909434f9a89529d)))))
(br 96
(k 4 8 0x14e95a3697a5a94c144c4f95253952a52c5)
(br 84 (k 4 7 0x4ea5ac542c8da17054842ae6e419ee53a170d) (br 90 (br 107 (k 4 5 0x94a7533136b11125989f0b) (k 7 15 0x3dd5f50cb74cc858e656c8924297a369ca1a82a94f914ead9ef234d90b4a4c55989b2cd0e48cec52ab6a68afa953a46ca39f966277254452145d237b9434ecb79989dafa4ea6e9cc9533444a1c851b2373d4161709)) (br 67 (k 0 0 0x0) (br 151 (k 0 0 0x0) (br 81 (br 130 (k 3 5 0x84a3694a630b) (k 7 15 0xc34241c41c48192a6d514e89bbdcfe3dd124989d3de664849b9568dc253185a952d0c3295ee9984667a4f53353ce2a51667c94a9b4e898a950d85af423286a96761124dced222744dbdca68a2599129f8a51a6ab0b8489ea529d24daed5)) (k 6 15 0x123053632c8aaa32c94bd3550da289b0e64dcee42a510d3554a50a5a7d10d4ed4a90a5a910b31234fd06dbb42afa66a592a5a2762f9129fc95374cd2d45d236aa1b09))))))))
(br 102
(br 98
(br 136 (k 7 13 0x16a9f5a4491325113a4c9dc468a7a7532590b29a9842ec9d214ee319c4116e22369fa4a6a2ca449fa0e8da5691849185819ea524f56d4c49fcdd29929254cd4f9a8859ee3395f6946d7d1949da284cd3d2fcc52320f153765a81156319864d906a9) (br 124 (k 5 9 0x4c96b1b4a53d41d4d1579896b17083309023898315) (br 148 (k 5 11 0x1150f211b156655d48dc436907225038110748d036113248d4448917aba8a99cc45593e2be2ec1) (br 58 (k 0 0 0x0) (k 7 15 0x1255c46e91ab4a4a8108acc4c19a8e42d3154091445cb5263255466a5107245d2540b2abe975651baaad641c902b2cb469131998ab8b8915358646c488f26d12244a7c0a45124491da6b28192a9423681575490ab20cb2274b5bbc56b299)))))
(br 93
(br 133 (k 7 14 0x13f4cd372e6a995d424b515952a9a98d1686575459d96f515530db3799c945153552a7644c3498a2284c6c9f912a6983290375363b90f3b4cece4cd8bafa7e102b095731a7ae71527611260d0ebe8d898d9e6721) (br 77 (br 54 (k 4 8 0x6a9234853252c94b523690a47412474f) (k 7 15 0x324750be44a6498a461325f8aa0e26471449ba494532654a811324986f4247d30e994089c6493245484db48ae1c30a75023125255d4f91a0e5b5519fa363b0be6e8a997c513744ea9502451325abe40ca4ec55114369e3e8a58496a59121456beaba9e838919f96f9193f57e369f)) (k 7 14 0x4dd2f4cc51992194fe62d7314c999fcee2c9f21fcc75127c22502224ee368a29aa5aa672121b29262369bb253188921a931dc5aa1caf14a509fc722b4992847f2390d2a892a5b111125aa672138d0c28c7f4089e2c87f3b9f22d4ad2aca32847223899a94b92d4ad2ac9da8c36a84aa15a93224b521caf102a13193f35)))
(br 133
(br 81
(k 6 9 0x56ecf3b22ab3a2f312beb793b26ccba2493b3c94b3a969fc342e6628b953515a32a6a288c9b92a1b4f145425112d6ee0472545e9e4950d46e7737)
(br 85
(br 94 (k 2 2 0x13108aa5) (k 7 15 0x436eeb19fc4feeeb1a9e670be3f96c871295153d1d427989114a5358a9114d5ba455820fe4ed657d4d54a812cecf96750f6625252a1281bb86708c77a794fb195e4f1632b4fe4293a5290e445354a5025922a90a1aa915f26522a2a429f))
(br 77
(br 63 (k 4 7 0x2429da575f5bc94cfd17) (br 87 (k 3 6 0x131262a6a4d3f2249d) (k 7 15 0x9dabf8730ea893b2b50cc3b3f170b95146e4ed3c86a228aa529aa36a7dbc11343929351732595a628ba528d8a1a9f254453145d2946d2b2d9154c53f17cdd2940e123a106d6d2dc9d09bdc8d89d9daee50ede287254ad31a7a7eb087c9dade4ad1bafa9e514915a67e67)))
(br 53 (k 5 10 0xdea50c640922608dab92b4158c69f16a5283713e5f12c9e2049d0be9f2da4ca1) (br 49 (k 5 8 0x21aa90fead2bc9f2560dc4fb39254552b4cebe4cd09113254c69e28699ca54f2e62e93) (br 45 (br 65 (k 5 15 0x4dd1b03f2b4552a4572dc9956eceaf91b9bcec296764b16e3fb665f2ce33ade87) (k 5 7 0x194b515cb71875696e4ea044f0a5329122dcbe9f)) (br 41 (k 5 11 0x27c279d47f0a7a1ad717c4b3695f45cfe2787f13ca14093e93) (k 8 15 0x15c872da3495a5b9425f09158dee4e9dc1d9fc94a1a8dabc529725a93a5793c29e8b8ed5e5b87f1dd5a3753a50a862244705a0417c8627a7c9b837bba7e16f9f2f821a34b70af3b5ddee274ce27c0f1c49e26e9f9dc592a4fe24d5e4383389f3b08c9bb5c33a1caf1d82375f909229d24c4c66e7f15a0c8483f97aa52e4b71b4af92a822b4912dca52d4a113a508fa8122e9594a5b93a4f0fe2786e77498ce4b))))))))
(br 123
(br 77 (k 6 11 0x4c488a2e2af1794a1b4318b8bd3c22f254a535cd92545eb73f26228b254b5318aa1a94cec86935adabe09e771b22e849099888baee4e8ff5b4fe4b232529a9358a8b54c53591a372b) (k 7 15 0x2bc8f0ec531674dd06298aea5292a828325cec2a5071b22a918968dcac9da3627ce65b2864f8b69589f16d06630fe5c93a205091bc991fc63274ad418734f9ac25298d0d234dc96234471c4633589ac55239585a8e3352c65aa568d8da4c39ac6a79514d52d4a5258b9254a5639ba3624b1546e5699aac5291a4c95221a3aa36a5454f95587f5796ec3))
(br 138 (br 73 (k 6 14 0x45cd6bda5e8d881545568d08d358b6634ac4ad1b46d7c45cd627b5b2d6365582b4fb4f2d657351567f1425a95e132af0e6a1409f2318a7a56734fa6c5153195a46b7) (br 78 (k 5 9 0x644426da8d13e318f93fd4495956b70a2a7f2527b1753d0256c6b31a6c88a56a7a1aa9) (br 63 (k 6 11 0x28d7316a9997f92cecc327661d6c24b3b35d063996c83b76b9b16264b5294a1ad9ac284da5496d40a6c6196a92a672b25ea5a7e9593122e849325ba060eab) (br 53 (k 6 13 0x225464896a4c94a50956242892aea28d18c2f8e26e85f1c4dd44a6c8b90930c83ad909b794b2d52b2b4a12ae6735) (br 48 (k 6 15 0x61a241d8be6e90624adfa6c4b16d1b52d2b448b7a2756571122daf6a5a5655e0c5590c25866158b6298c60b6896190646cd50d8875b0b61595733) (k 7 11 0x12946cd504fc945789e495475b11b84b2e83448bc5496e558a320eb64d256318b6419564326a548a92dcb616cc3a5a561595733136398ee4790e4195626c6316c770ce16cc6478eea31254d8b625a567320d1257)))))) (k 8 14 0x11148517143264ad408ee28d43319ac9ba4a6aa8b2b0fe398f2608c140aac8694f42499468a51ba813e45c9643598d3621321435174952f4ae8648d094956e10990a4aab222a1a4a496d6af9ad3b13788a432b999334ed234ad1b222a0c94f9ad90d424ad92621ded8d55c92c84509fca7d1490a125164b33a8a742c6bda4d1a16cabb6895a4caba1891a4d6e2475b49483236969313e55e934d85a8d749a349b3584d4dc830d655a36469174da4cea48c618d62d93640a24fe3e54313292a343793292adc839f22ca6d3b29))))))
(br 106
(br 87
(br 89 (k 5 11 0x12b0de1bd02429463389b479069d14f95a864acb553e16931325693a53d264daec2748d92a2ec5) (br 94 (k 4 5 0x42c1be9a6d20262962dd18b07) (br 64 (k 7 15 0x9ea6c831cca31443e919b393352d2f54d17928bb1cc6619230c945d9f44ea3256a6b09266761e5422a69fa5e8bc9462a33671763307f4d933419773b0fea1138910de8ba124ca6c6725e8da4c99926831ccbe5b4d75150928c544997699c1c3dd3a868e6628fe518389bc7f1f576a5) (br 44 (k 6 10 0x3b95a369314a479cca3193499470b1264898a5c9624ca6c99972a7aec4ec3310c5f8a8bb26e0e1332b2edba63) (k 8 15 0x6286a6a35e42284bf1512b5ce2a5d90c51256ad9069d94624d3627576dd099a4c9d5d8934dc1c2b8be379064ed2b21695a4c9624e3612d4614ce60e2932449d926c52e424ce2488fab1265364e4f72168cd3d3b2e5766d031435354844997c431462a4cc4865697a4c7f2edba2ee0e2748f1353148d9592b52e168da4c959333de768d9cc2d4714998a4c97258a6c4da8c30972bb368ec1265d9424317e2a28862c5535434a2a772145dba4ad353149b8387324c4998b1b28c53d2651c2c498ce378febb0fa244c52d5269a8de429329b369144ad2699a165d8858ae46d07499463b1063194620d264b2ecda4f)))))
(br 107 (k 6 10 0x1cd623a912858809b4fe9b2cc16a75106898a9352128d13284a6e0210946ad68c9ac5b49a8c4d93e598244da2c9028d57c455294ce768dc6440a6d469d) (br 92 (k 5 8 0x93063809cc424e2264c62d499425364853346d294fe16bb126374a5858dd29536a3) (br 132 (k 8 15 0x2054a9f913254b4a1a029bc8492c552324a91a428b89dc95354fc9ac5d1b4861653d494de6614a274994d8e6b0a046124a9aa92918a89da9e399235106b24c7f5297b3524a90c2c4fe4692a424d62e9b80a8c8713616683a4612d152128c51ccd3a2752226d5d2330d1f53224cab274405128aa8c9156848616214fe8c8e2774cc8695a3eb328127d4abb0caa244e9c49980ac24050b90901a086d57d0b0399b64a8bd0c4f2f49f58922b5) (k 8 15 0x13a5e91a64a8c495467f0dc852b2919929914c588e28093b9083e933154e43fae34528a51404494994ce772151a9459a025893e162a08b12f6b218cbd918bd9a94a4fa6c2d89eb39dad44e98a3c9121d53527d6a20523325324552110244a74a2a73590dc40a64929bc5993eb54cc14e4a4c9254068a5ad3d4a2c45d1d5353245927c2ba049084da7502a53eaec1b5329a82d8ba3fa37594d56a277154e52102d45cda4fad54a13627d6aa54ea1c0da4fc9492d3d7651848d7681325325a84ee4a99932bb45c9d91aa32d54a91)))))
(br 110
(br 97
(k 5 11 0x3f9675f314358fe9b10d4ac7656c968d956af1729989f8e6a292186a36c9264b58a93b4de02a3)
(br 92
(k 7 11 0xa2a147ba44af0daaea74b52169993342e6a28a8132682216a33dcaf5ec84234a94c5eea896245e7af90b52a52b14a5ec8616588b50aaa8a1646c951b193217bc3492c144e95e6b9352675d35d6a90a6311)
(br 107
(k 6 11 0xa930428cc12d53b3d12b4fd3ba7a2e92854abeb14456b1529613b19485159da57330b635899c8d219d92145d3701126b7aa69ba3645c832cd5213a3fa6d6b0b)
(br 152
(k 7 14 0xa50e62ec5dc2d23a78fe124f98ba8245d33485012c4bb52aa4a7a2e45cfe2ae66538999943c8f996a0453a4a54c6cab5da44295522949929d3329e92aed22f7152568bd2a48f4d8e62a4753e899132912a54aa313626b1548519a293b4789aa826d2a4bd8d88ba66a0932a913cbd55abc558692055932429d3345e2a80a5aa6acab126695c1522c1)
(br 87
(br 157 (k 6 14 0x731ee632667bd3d0724b5b11aac93252a8cb30ba4c91a37a6a18cb364a6c8aa424161a5686c41ab64d8ad2b125455eead92c2cd0e53936bb09b2eecf1b) (br 172 (k 4 7 0x2569d2570d23cab1355462a96a4a4ae3345) (br 177 (k 3 3 0x50d3f2334f) (br 182 (k 4 8 0x13f50d33222a5ab6b5a665d9574f) (br 187 (k 4 7 0x1174ad3f4cc4ce3286a428aa0b45) (br 192 (k 4 6 0x4cc99d054d4142ae2e9f9153dd5b95a674f) (br 197 (k 4 8 0x1ef2b4cc90a0a4d5218aa32436868da6745) (k 6 15 0x5d9f4479569116aa51514cd2b8ca4a415358a8a0cae42574a72d579495418dd1499a56868436f7436ed9b5acab53d5b52ca09154d65f2b4cc97c6e8b95))))))))
(br 82 (br 167 (k 5 10 0x139465334bd2b48c92a72a5a7e99a6a95a5e4364745) (br 172 (k 5 13 0x246bab4a73254641232670281544b14053a2ed2254491405465a95345) (k 7 15 0x2d45a9527316a54a1c5193a54a6c859364e52129c7d4cd762429c923251f49951952267211c4b14056b3b0b529e4297a6691a568c90129c80ad490d7533a2e2c4ea029092226546549235a90b26c80a8c912ba3ea66bb2a495a4654ad677812568c8f94050515319202a8c868b771194bd01445219989d5390d1f31b5aa2f6d14e4e92254885c852f46d6a4ca2f63))) (k 6 12 0xae859ee3de823dd320c63790a4f9cd4ea9115aca6a918bd39ad442d015e96a4e91aa31f2409525a82a4fa2e92244d648148d622050d4faec8a97642856d768148890a0437a8c8519d3ac9)))))))
(br 98
(k 6 8 0xa68fa9b06d48a9ca512624d4e4d89329e8a1671552833a04b348abca29221b47f2448a9f345578992f54a9d)
(br 107
(br 96 (k 5 10 0x9d46c204f93253a45e528dc54a506339966b510ba096a4c5154b61305) (br 84 (k 6 10 0x2944ad31ad8a511ab1a488dad49d389174ed07150b59697a4ec5b27e9b86c044ee2a95ccc5e93a5a95a8690d2d5670b) (br 81 (k 5 8 0xa52530d22a28501369664fad41fc898a9264eab4b9) (br 78 (k 6 9 0x7f12c8ba2b0b46c12cda40a4c95a367320a42d7a509929b10656acc5ba8614a5e9c41fc732bcdb254d93e26d66b5) (k 6 15 0x58c1458af449966a5126ad08a95c6b56d294050b224af17a2c9fd3621c404da9b2f58627c8759ad44d843acd6a91)))))
(br 96 (k 1 1 0xa5) (br 93 (k 5 8 0x9d46c0a52bd4e9b4ec552d080ced454d97242c1cc647f26d4b0d) (br 78 (k 6 14 0x18c671bc9997192a0ca8a867310b8aa7e7cd1449a1642c8951d3c07ca8d4f159da8a11551a433b5164a5ea6c7d106498568da1c13715578da3ba44518259b55e1be4a5ea94869eeb9) (br 72 (k 3 6 0x598daaf468fb0d) (k 6 15 0x28a8dc5414f3b42caab68d243820f3b51c54b14a5865c8b140479528fb0d08db0c54d4540a1a24e36af8a91b262a396972ad10d85a02bd0af8a8fa2bc7d8688dc5485528af5e972f7))))))))))))
  · exact (br 149
(br 87
(br 107
(br 88 (k 5 13 0x299fcb919c970b51f4994cf224cf4692a926e8615c9cc6497260a4c13b472057a6989d5b9929b) (br 68 (k 4 6 0x4e8c194a36950f6699368dd6cdd) (k 7 15 0x10719231e5ae7eafad48b494fe60c5424a56ae4d5515292528b49ccc56c2e6b35f61d771456697260d3f3e0b923f3ec78ad304b923e9e9349f76c189f0b0b9324cd204bd3d8859cc5642c649724097a7b1d8c92f4b9218b51bc96255a612e7d2646f4984ac5492ca492cf4dd4d9214645cc2e669d)))
(br 131
(k 7 15 0x5aac49cca40fe36b34dd2c4d5325324588f62cd5045b84b1629ba6ad14cd1364f8f645ced6a0cda69934711f5b618709aacbd1d294d667151865c992172c52759a3366311126998fe44893504c3a2a6321)
(br 65
(br 146 (k 6 10 0x544858fecd11585ab65a6cf3b0c79dbdd2f4fc56d33b38a6d9d0bc7894d9d5b5ad3bbfa7e2cebfb3e933de5f452e69d933afafe7ba7f27) (br 153 (k 5 11 0x4c58b33eb3ddc8ca174516946529444b9b3d648ca42f7145c7c9c85a233f0b3b1dc266a4f5f) (br 69 (k 4 6 0x16b33f5f216d5cfd2f59c62a82315279da5ef7) (br 55 (k 4 6 0x1fc51d274fcbe48519446cf41) (k 7 15 0x8a9152747f90a173b3349fcc48aa1a85a7a828618cd148090e859ef27202588fe938d59ea224d50535485da4ada4ea6a6260b1c7f24f2128eb3a4e9fa5f4530888b3466c34bd4149fb545242cf723288d9c6e28a7b9629ec352941527485111c25e9930b22860ac4891ba6a99a97bdc86c04a741)))))
(br 96
(k 0 0 0x0)
(br 47
(k 7 14 0x8b15f53e2a94916449154354d7b93acd2f429e931fc7685b4c262a2a5ea7b362a69a02c309d28e4ebdcaf9ee939fcf61fcc3258861fce669b1c1328116a4ea02632f48b10245ca456c2d924954f2423fa648b216435ee352167badc9d668405295a8b537a4c2f0da4095c559027f698b92d4694e43749f1ed6a5c99a9317a668931b4bd5aa75aa9b)
(br 41
(br 77 (k 6 13 0x2c4892cea193b25ebe93a7e4069e57d3f53eb65727ea7ab62f0c95891262d1c1f4b51edaa6e9725b929668b398d92930b124daa5c96e1ab4d5e51b4658a66bdc6499a7bb3e9791e7f) (br 69 (k 2 2 0xcd14ad5) (k 6 15 0xf2494b93db343dcbd314933db541c35f1fd274c54d484873db1c1ed8e2c5aa669cc44a523f9624658a66b0c6392766c6c8098a3fb4c255862dd9a6a89330cb99ed8e4b)))
(br 35
(k 7 15 0x8b18a4c9425aa1a56b0cbd2422195b4488b36b341da16d31266998625b1c6388b218daadb543e56aa784546a448da954954921aa29561b12aa4a4ab76684aa4a58d9c1ab35a629280c54f920289648b10fa1b516c524d3f6a87b8fe44962bd29ac529a90b341fd165eb25ba9b)
(br 29
(br 71 (br 106 (k 5 8 0x314933d8a11b4874d144274935a96224c9d668e162c54a5) (k 7 15 0x863da4e7cad45ece14d73e51f1ec3947bf90d7ba5e4cd11a7a4ecd1471ec436296244889ad91b435214559ac32b62baa0d1d3b4c55f4bf7e4ed27c38b52e69e22586d308910c9e24b4d2655b0ff154c4f63387b4c49624a1fa2451d33d98fe5bc5531398988fe93698892c586c7)) (k 7 15 0x484afa7eb52f27ba2d872b6989454c62a4fcf745d749393f6693f6a9a7252b2a2a620b561d3a57224b1ad9b712cdf95d871bd260de1bad4add7541a388924c8b15c6a9bdef672be928a08dc8b1bd25b3b0fc713b4c4629ee49d9d27379833dcfe33ebc4ff7ec38b556c9361ece7b8f7a08b3d153b49cf7928bc80849962b52e5aa15c178ae39a4c892759a116b5649a74f))
(br 23 (k 7 10 0xc719a63b0c6319a6a98e9319a5c97a628b5709867b0c5294931fd9a699aaab0b56a9a70b29e0dc9e9f52606eb55054fa387d2d53f61c37ad87d0dd2553c16e6d2f4952b8feb5c18b52dcb93845ab145ab55ee9b) (br 71 (br 99 (br 61 (k 6 15 0xb530cc1843ad9ee4985c6184c0b2b67ba1c7f0b56297b7b93a498fe1f3229496a4690e3f88c1943d2189c279cc92a66164655a9864b08d3e9863f) (k 2 3 0x5ac54c3)) (k 7 15 0x12a7cad443602a492a1ed1badb0c264b50d2a296edda5e7f8aa5216b1549d1b7b92949cb94951b6293a1c512cd16a6687b24eb64cc24cc645ad49093acd8a8b55285a973274bb543185490c2355a362d4730fd36d3)) (br 179 (k 7 12 0x4b252629ee499bc6486495e4a1b4c92f5ba5c9ec3e64a6e9724a8b4e0e7e730f7254ae8b1262629defc4bf26a1b174f22cae630b96a86e9926312c7b1bd262d4499ef2556cb9628dd448dca2a62970f64b94f2e68e506b63f) (br 167 (k 7 11 0x8aaf222a57cbe7c5aa8a68d4562f3f0b15d4b746a29154450dc9af74706e1f8d3324de2c25ca1b9f514af5b19a5ca1a4168abd845b14c9488a3a0a575ae0c64c7b1926ae0c6a957978aa1a326c1c568f2f1478698a5c9156a88693a631ec8b1cd9af7) (k 6 15 0x56e775f5dd273dc668bd254a2a5c9f17a6499a7f1ee9798c5658b49d454ed432b856735a8cfb0650e5e9dad5273793f4ed0b3dd160c9ae8f9bc95c6f19a6498d324fd3b2be7bc9e4b7f)))))))))))))
(br 107
(br 167 (k 6 13 0xcd2f4b113ab534c2e60ac18585164b0b48d31445196c8b52c4c18aa7c27d6a6497a58881275b29b4cccba8e9991222a8f26db2c3) (br 159 (k 7 15 0x57caf88dc54d91c2a1aa329df9fc6992e430dfa96afadc8726cfe57151588d54c5458aa522dd2757db38305499a6497a7f19c9f4d8f6304a9365860b67f30c9b5b8d357d2f5b1492e4e622ad34b8f61b297618257061dab6a49ba359fd37470a2c552517d164392f33) (k 8 14 0x56da261b0f47216c39276707f5b9873727a85a8eb9a6f2705ca7ab5abb452d6ae927594c6ae9d849d5eee63cadd658b60d3b52d776bc85ab649abb579b89360d512aec3b06bda4ab5c2d3b93a7c2e4c12f4b54b9865b8f60b52a4d34b8cf5914a449992547ba69f3274ed1e12e8f1f8306b24951193a770b26e5cb6447ac26ac553e11e9517a5a97c85d24dd1ba92925c5a744853361cdc4ee2a5dd3b85a8e9ec34ff5f)))
(br 99
(br 65
(k 6 14 0x127336bab59fc2249125cfed1494b911e929722f24e709825e9565c97c6f1739b89961c6f5aeae93a7c62d7749dc222ae19d97716f3b49d9a25cc15cd7c50525399ab3dc6b43a772f)
(br 59 (k 7 13 0xd612c6b2ad373fb0d251ee454973fa645f1bc66a62aea4a61a772f0d5315c217d9a5c8e1334932e6ee1ec975dc5f3064e9dd7c1728f13c5f3988f6189d3043dd1ea93d8b9304939726099a4f1bd2612527a1acd17d574f) (br 47 (k 6 12 0x1ac7b2768e7ba6e93a3cab15749cd69f1b22e46196a5ca3cf61ee8f698e64c4cd5586b4fd3c2e435a7cf61ecfe454d96196e4b88ab35575f) (br 41 (k 6 13 0x6197a568f62784b232709879711c5cb4d274787334d3f4f1fc49d1e23c9f34e9e29e939628f61d7c57d1e4992f2f) (br 35 (k 5 8 0x559864f0fc7f1bc93a7c398963dcd39da4e1ed1b34d2212c8097a6c9ed868f) (br 29 (k 6 13 0x559864f0fc871bc7f28a98a765cb1610c6b619ee1123db0e6e30c91ecc9d8962d8e6619737b1865cb4e9e4c64e2e4c39783db0c4b4ed272e6be8f) (br 23 (k 5 9 0x11525c93a765b46c5cb4cc31864c515478c32f4de3f92e2ad3e30e5e6b) (br 53 (k 7 15 0x619a2929ee9ba3c930dc9715c6f24e56e6eab957d7a7c4ed27479264b85a91f274fd7c23d869d90e3066f2f172559864654d232ada246199a56c553147a5e1f4b54f893ad4bd2b531112478f66cb0cdf4f) (k 7 15 0x48cc3186939724ea5c2b44f0cc3f12d9a12cbd7093b5c8b52e4e61734f59d2f4394d25d31939012f4b9365867b24e499a71b1c224cd30f636ae473a78b72c4364b1219eeb91ce763dc7f24c7b92c736694f59c49cbd0e5353125e4e5b)))))))))
(br 91
(br 175 (k 6 14 0x6ac23ac959a59fd8305f70a4c372e44792e1587645a0ec5b0c669b2c5a6c6685f709864dddc99a8e26f061268f17c9f2715b27b2f3b) (br 159 (k 7 13 0x9884b619fd274ec9d90d61a4f4719a5c992629b255c2c172cd304e62f9873307f27c1b8be4fddd9a27d7241515988a52e67693a0c42d6a4592e314e14e99a13149d9a4b9c24e9b25f7b868a830b51d5b1f817c757b912adb34d94fa6c22d864da7707) (br 79 (k 5 9 0xf74ec5cc9d3704599b6b4ee4e8f1dd0717f7bb069b) (br 160 (k 0 0 0x0) (br 71 (br 223 (k 4 6 0x18b2fec597d310fec305b7b9169b) (k 6 15 0x12f674dc6899a70a6273216c597c3f92e45876c312eada0e9b12161e9a82a6a8597f30d6b6dd87a3af623282a1745e7947b9a669bc9d3b0734c7661fd86c58b0a9aaaabb4793a77af)) (k 5 8 0x15669ad6458d3929867712da3a4e5dd313858b49dee24a45b352725c6683))))))
(br 97
(br 71 (k 7 13 0x455274851b0a12256a568ab2958a09e9cad4a12e493ab60294b4c973445653b49d319e91541537486ba2b293ad4c526e93a969a485075eb6429622928ad284a5224bfa5e7f8a846a94bd2d4a16ca52cd) (br 131 (k 4 8 0x13686d1c6b4ec988acca5452ae2a86cfd5f) (br 77 (k 6 14 0x1292ad1b49c4568f830949568d9fc8b25efe1527f1bceeb38b525c8ab4cd92fcfc2b2cfaacc1c6cfe364bf5f09734c5e156b0c55212b298c6d0d3f94562d31c18d934cd72f19a56d47699174f) (br 47 (k 5 10 0x7099a266d915d16699dc6f14a6897a4a9a65696a7f0fe80a1c97) (br 41 (k 2 3 0x979ac97) (br 35 (k 4 9 0x2aebdabe7f63c0eeab3fdfd4f1bc87) (br 29 (k 4 8 0x13d2f077998ae1acde978b527a2c97ab687) (k 7 15 0x19cd30ef2f15c27ed957d2f34cc13b93c9789e8708113cbd34419a992358a569122b5a6549dc4690e2f559fc6f04695270a4f83152a8a4b339fb1e366938d73f65efeaf86f19e5e2bed91ac9e2c4b50b1295b2699dcfe8b152649a697))))))))
(br 85
(br 112 (k 6 13 0x266859ee42d6acd2a4254ad5ab4c5ab4468ac44d91e5a93a6899abd21a6e97ab929e4d94f4cc99c551b2524fc2d9a41c8f5ab1497a9e4f96ac1) (br 152 (k 6 12 0x3054f19b4111f331824fc9f4bd0723d4f6690e48a2c8584fa5e7313e47d3c9b629623349125d215ca6433433aa4913048723d2f419054aa92d1) (br 102 (br 167 (k 6 15 0x147274d91834cd4762c4fe9c5ae64d5516922b52a2649f6ec5499a2b2526a254dd8a89f26c5f92c2c9fa2b0d) (k 7 12 0x17f0fe4f8be838ef3f27e278ae9793f3b90b2fe7c3b8febf91e4f8929a2c52f43f91eb5aca6c9f91e97a1c4865e55cc141d3e42d07afe2ca3afe51d439791e4f847a5e4fe2cbf94342e7e979cc574d16297a27c8f5aa6c87ace0485afeaf9833dd3f77)) (k 5 9 0x2a4c13646e9f260d3ca7ddc1dc8f6295a3457a16ad32a4dd2f4c53657345))))
(br 75
(k 5 10 0x4bda24593e93ac5312a4a09251851e97aeea293298ae482a2ac1)
(br 79 (k 5 10 0x5f23c9b49d4f08b14c9b52b144ca9ea0aa44894ab124e8d91633e9321c2f1fc8691ef74dad4c1) (br 71 (br 92 (k 5 8 0x515312be83a638b2174f21c98c9c2a56a415329b) (br 98 (k 4 5 0x529525ac9cafa9280a4a9b) (k 6 15 0x7b93a9b49c1cd0762d5f21d4f7094f668a53e64e29e9da8a529b47f49c93e1d054e4435ee6ca52d122d36b5080a6d6aa9))) (br 69 (k 5 7 0x17d7f10d359bca2cbc7f41c57cfe4bcbf9fc4bd7f5a97dee9b) (br 67 (k 5 11 0x53f26d7a6d07093ad69e6097c4f0fc4ed2741d6a609bc7f0f73456a549925884aad4ff3f) (br 63 (k 5 7 0x3344559a9b1254db14a114552a7670ac4344e12ff3b33536b5) (k 6 15 0x29e4f41c9b17ca7a0e0979b495345c225e8d2967693ad42656aa92b46890256b25366f0c113d26379dc338de83)))))))))))))
(br 107
(br 87
(br 141
(k 7 14 0x28e5a864cfd634ec5ad1cff150b93767a4f51592a329d11e23cae1a62f15eb63253b49cbd3f92d1733d52519a3ac44498f5dd6fada965fd5ba38c12249d93c2c5eab65ca923067a8c94722294a8ead953af139a3a2294a4a98f3c8c9a6ad952a8efece1633b4a49eab6a4a1b47bf830632bfab747bb8b3b4747b78dd2df5b27a92d2e2ea7)
(br 133 (k 7 14 0xa2945a694a8ac953122a45ccc92a770d4445e9a660c649ea4a6aade4d48ac9531a797327a94d6e9627a319278b68e661ab8f536871712544517a18a7c94d322e964954b9d8cfaf4c98c88aa0d4f50e675f27a4c62a998bfa0da32c69b27a9aa62a0dcc6a93d27b77439085386ea7a82998fa4caf4d322a52adcc18cd1c498b124d4a448bfa9e9ec9549a68cd415259893d2e5015258327) (br 69 (k 6 12 0x7120c950ae9989db075f52c20efeb9cfd173fc543548f4357a3256a2667f5b90d4a51260c0416fc5d9d2757e66b1a9ea5a2e9317a242bd99a525a98213d4cd1ebd325534a62ea7) (br 61 (br 189 (k 6 13 0x5c94b57d434ee02a8dbc406429a9094164e88a334722e88a4b5b08f2f6027f13a86a249314390a324f64a584c12e62ea7) (br 157 (k 5 9 0x10124e8cd1d2921b5b0b53353b152020c6b51be2a7f16a891251b53a51d7a5a972608a32d69ea7) (br 77 (k 4 6 0x3fcfc9329d4309d2267e8ba875b) (br 147 (k 0 0 0x0) (k 6 15 0x13521292d0c4560f4b53c5b4b7a5258f2f3513e2b34dcf50cb9e7ca1d7e9640515a7c5c2e4c12f47f809124a5254ecfc9a95fa188bd6d831fc892767f9b))))) (k 8 15 0x7f14756d3a5886f2dcfe4f51953a0c233331bc8cc95064b1063f8831fca7a9c766324a19c5751c8318ca3a4e9fa0e7f182a71d85a94f154cd294c4a7a6b25ad86320c9f15a8c4f8c621a8a93ab11153791e4f8b131ad4ad5b94e12c952348f1bc9927da614e6313a328fa429aa56a05922b640a8eb124a86a2ea713ab09aa86c057a0fe49c559a9b067518a78cd304b98ba8e4a68629a4c9fa9e20ebbb1ea7c5f164a6867326622e7f13c6723eb645c8fb9a8c974b)))))
(br 159
(br 79
(k 7 13 0x46cb994646d3b21dbc0d39e96c894ed07418888569d96e6320c875188ab8460b4c4ec6c8093b373d9375b0a5236024e9b24a5274ed1b56d823657a11a4db65152759a6b0ad6aa7a9493a6c86ea4b153649d669520e69b16ca31ad624184ead4cd3657a22ca31cd6e7f)
(br 47
(k 4 7 0xa1264ad22c1ccd62d9168da5c12da6418e6b7)
(br 39
(k 7 14 0xc12b4b54685aa353b318689aab1334b53f8b51b280b04b99a86eb04b97096f51d3b93a8c1c293ad4c151a2c1eeb63fb4c34c7bada6628cb51ecd33595b3f9514d5276cb0c59d435ce96a3a6628c7f9d87f19eb6b7)
(br 23
(k 7 15 0x2a4a12b699861d6d731acb92b8ee4382043f18cd69d8c930cf6526375b2d6a5a377341cfea334c2d8f61493fd6d678da5cc182a4c3518566995c6c99ca9a5eb659d3b5dc775ce8e46c30cb52a4822f4c336951a4abf5b50cfe9b)
(br 15
(br 63 (br 97 (k 5 10 0x13b26c46d2936536364d75b14c4dab6949b3a325286dcd37) (k 6 15 0x2363b5cc6b68ac4a933441e768dad42b5a2669925e8c92f676326361935b46c969b0cd3253639a1c689925ea2c56b4c2f4d6ad814c7f9b4d8bd8da5c5ce9634c539d85b28eb6b7)) (k 5 12 0x35a662b8709ad4b2a51b3b85746d0ea334c3e7061865719eb62d4ad2f68e9b15b4dadc97))
(br 63 (br 91 (k 5 7 0x5cc41f76a1ae74b09d20cb75b125ada0e5fe973b) (br 97 (k 6 12 0x13b129c1ac69da6cb78e69d9366b12594929868b18d89b344992f4b1244a934caf5b25286dcc358a737) (br 75 (k 4 7 0xbd399ac7b03f14ce69b56c689a66497b1b) (k 6 15 0x4d96acd2a4365335a952d122a4049b22d6ac9152319731ac0e26d2956a9b1aa52a0c3e50751a74a93644d8e6876884da36a8a4ea324592b119a495b2bd09522c7b2656a508d1528a56499a12d5ad3)))) (br 153 (k 4 12 0x13718c4495cb635a8c51dac771cc832dc97) (k 7 15 0x50c2b34c338f65aa6c47076b70b52f536b5a96112b51526089b2556a5ca8eb6698adc553d137293658626c4dd6d6e5710c27aa4c6d2e5188e16d3b09b5cd6a68a8cd32b868ab69b1cd4b5bd1c324cd304b95189b3385c95aa33d8865ac9b398e118d4f26cee69906438a326d866b))))))))
(br 167
(br 79
(k 7 13 0x2b6218c3010d6ad8869d2c4588a5859535854548d376c93a22d52bd07b92a5a4ed178aa4e91b4c436166ca2a455523656acd19a0f72349d8b2169ddbd3a62d5b3e4c5a77194b52318b85c9e6e4ed2d45ea6c10f93054b35af648d17ad94b3da7616a4ec951149ca512254cc482b0616b9)
(br 39
(br 97 (k 5 12 0x9da9625a3c671bc731dc56d466c9ec3d8b699a1c999b28b10d9da2ea7) (br 105 (k 4 7 0x12351d3756c8cc2d3b1828b) (br 81 (br 147 (k 4 8 0x5697260dbcd76b1ed7b) (k 6 15 0x34481589aa3556a669828d05a9828d358b6dd8f645ae6c598c8bdec649b2669825ccd43456260972e104b5a33b62d7b5898319)) (k 4 6 0x455830b046b657a6492d455828b))))
(br 31 (k 5 9 0x3586785a6ca70d62da164d9254642f6028ac8d07146398b733c397b1ed0b4ce4e8f) (br 71 (br 83 (k 4 6 0x8b0d39d8f645e1c3d9176f) (br 97 (k 6 15 0xce368f296b3ec3a8c51a143d9cc4314a5e95a8b0f69149c3188a9c36f458865ad7b39b0e93ad4a3a6e80a4ed3) (k 6 14 0x16cad1123a8735893a6caf4cd24e5692785a2c6a9226699c5491609d19d4a98a0eb1224d96899a16c6b4ed72a3052a0e44a8d6216c6b5ca4c5a926d3))) (k 6 10 0x18b52e668b1ec6e95a2d45ab24c38a8d5324c334e022b6bd2b4c36c88aa4ab5326169b1829321a2d4c14e85ac2c7b3997b1ec86a7)))))
(br 175
(br 47 (k 6 12 0x19f22b57056cdd8b85c9c20a8ac2d5b608b6459a69712e8b95a6999a6899215cb960a4c3f9a63384c95a6b0eda34592ec322a30e969da4eb7) (br 79 (k 6 11 0x7b22cadaf69da964dac422c3fa6d6a699830124ea5a2ea195b9b90245d72d919a6e85acdd5582a1a888dd8b8b91b2bd92a330b04d95a83ad4b73067656e2f15) (br 31 (k 6 11 0xc330ed7a8c99a172724e99a5c45c8be7c4964e8be0d3608925d626cb44cd22a99b254615ba2ced4b45d334dca5c35864ed6e7f) (br 23 (br 71 (br 77 (k 4 5 0x146b3ced1711728f1727) (br 133 (k 0 0 0x0) (k 5 15 0x20ec5ab6a5b0c2718d466992e6b24c2c4b95194b61a4e2192e4b1465b92e2996c93a767b))) (k 5 9 0x326763da8cd310d51b0c9da4e8ba86c19869b14693276b7)) (k 8 15 0x86a3ab73b4cc9da8e49936618b12e42bb0d462dd0b2190b69dbc42d33458b13654724d33518a54dc893e47b2d887270b933515519a6364d36199c24269c2e8ea990b938a322cc399a5c4ec259ac9b519b20f69b0d13d946d525d6a2c4976989b2d59a09d58a8ccd08b4d92eb56487b04b15e4e9da2ea1a6d7a121585199da3d472c3271533315b9da67452763dab7371155dd5b9dc358622d4b0b78ed5b51ced6e7f276076456b73b22c2d4966b518b74982bcec9349d434d8adae7454dd0d61825a869b4b89da8c1a24b09c635192e6b34c518a63596c6ca2a99a2c5ba4d0b06b59e763f92685aa62d45ae8d735ed3993a6d1e1f)))))
(br 183
(br 79
(k 7 13 0x8ad666a94a831b27a8aa365ae32136b5bfab73b24288a324dd0c306365350d444f9948b0cec84d2d1b908a0b647b14ea0a12c1354d32de3234c7cadd1992cdcc5af6b5a3646d6216aa5224dd236c16c9114260220a88a133752525858c13e6532727a9289920c7b62c92c2c92c6e6eb5ac619a6b27a4ceec4953d3d8a3358b1494b949d6c9edcd8ba59254a52da99534f64f17)
(br 55
(br 73 (k 4 7 0x19a49da6999b2ad29cc1) (br 97 (k 5 10 0x374a541d6a609a70128e4ce0f150e25b94b1ada654a9c8d91b5e92782a5249d3792a2a54a0ed9) (k 7 15 0x15a1d88ed1927b9a2c459cc294a126495858a52549945a0c404dd35493a768b254d15a8459a2b52859245501274d95b95222e92c0492ab683b657a9b28683a2e549928705b1cc8b5a81db46b9a0e8b2167320c9b5b81ccad6ca6d7a8f0768ba8605621d1569b04c92dd06304dd454c939868b04d33588ba8639ad4bd2dd361ccd91c238b04f6a7)))
(br 39
(br 91 (k 6 14 0x16c2b10c4b30ca7169299f2608f930527c5aae14c3bb3a0e5af4652ee68b19c4c916539cc0ed16a3) (br 83 (k 4 7 0x698fe6b0ad1b0663fa2cc1) (br 161 (k 0 0 0x0) (k 6 15 0x23c8b2b48a821aa53e5074e9b2d15888ba8e7f49d8622ae15ed352e7275a92722ab566972a3304d3))))
(br 23
(k 7 14 0x16c6716a345625ca8c49b4c12d463d8e6218435a87369b0c3da9c26cb6619a6b71f25497a204b5186a914a7cb44821522f456a545489c588ba6c8f19a30d4768a4ab5a8c6189d28cf6a719293216b7368c32a4d534c6a8b24a9a2b5324cd2de9228ca730e662de0e7f)
(br 15
(br 96 (k 0 0 0x0) (br 63 (br 131 (k 2 2 0x28e9b) (br 138 (k 3 5 0x2333b4cc99c5d47) (br 124 (k 3 4 0x2dca934ccd) (br 110 (k 2 3 0xc92f4c3) (k 6 15 0x4cc4dae74d14e80a676914b9b91b495336eda3614ad52936a1b2f7713650d97bb944458b6358e6619264311b529375b))))) (k 7 15 0xc312c498d63388b12c6728d4a27093138d9214b534ca95294449986430ce26cb64cc9621e4c1386b04e8b28c4b19c5b5284bc98a52a4cd21da41871752d6c5e986dd1a666be434ccdb3a2f15266a393707)))
(br 63 (br 91 (k 6 14 0x62c51d43bf92b0b4ec92d2c495574856b4cd1628e76a5a955b0d38581b94c8345a24a5ab6f9276a3c5499ac6a5a8f07) (br 73 (k 4 7 0x2c4295a648b2452c963d91e58a8ca9) (br 97 (k 6 15 0xf28daa31515a68cb5210a580a6694a2a4ed251d4624ec75228b25ead44da2c912a29a9362954d93b641ecf9295259baae8bb4c8aa1aa9) (k 7 13 0x26c5904592a9b5ab34a9052a6d6a54b441ac45a6d6ac912d27483ad4a93648768836902a324592b120e364f646d5b45d3b50c96bd0ae25841c895895a40b4433335468f16a92a1a6694a56a2ed30875a9a20d9525e8b51b24caf4f6a7)))) (br 81 (k 5 12 0x2952d225075894e54b44ad04b359279994e254aec316acd20eb9) (br 97 (k 4 8 0x8b34c4cc3b1ec4b10d1616227254e6b5) (br 83 (k 5 10 0x7324c7b1535e82d4a929b1641cec7ccdd6e8b07ccdd16d3) (k 6 15 0x5b0968b1cd6a13abd24d52569629b4cc56cb60f99bb5ecba0e5368c298661d8978b24f734586c962a5455074185b42cd34985749c5b4d8893e51541ce6b7))))))))))
(br 153
(k 0 0 0x0)
(br 79
(br 199
(br 131 (k 0 0 0x0) (br 147 (k 5 11 0x8dac73d465315ad734945a4dd64e16b9cdc42f2eb9892c2d9b9bd4d43) (k 6 15 0x42cadb6e5b17320e16a59268b21617c6c48da62d59a5b9fc384d32deb6296bba2d5b5391b49519858d52f4cd3f93c48485c666e4d84f561859123f9b3354a51915b60cdd318d9379190b26e8757)))
(br 215
(k 6 12 0x54c7f0f635d6d1b42d7f2b6bfedcad894a2aa756c4d5414a537cfc2e3646e4656e775741c61ea691a6f17)
(br 223 (k 6 12 0x11b42c4f4895cc7bad891cf6362535b5755785cdd0726f1749cb1a8642cbdc8c5aced43abaee30f5b49c19d0e2e286ad6ec609aa6996f192c73d5ce6e4ec9345e0f7f) (br 231 (k 6 12 0x4f5554c64e62da38da475728646d7b26a93c2d4b50ca5c8d3babdfd771369da870713d2650762e9693a8717) (br 191 (br 131 (k 3 6 0x22ab55ad2324d17) (br 155 (k 6 11 0x56a9c7f2aed188b20ee6a1c2c54e16d59ac5b1ec54e4292d2c22ec148e7a5a5934c6171b10bbc97953a4b3b) (k 6 15 0x1635cd430a9cd55b4a5318d8173354a67aaaa9aa4c2e4e5354552d319185b972a709b56e7ab59da87572877703707c7fada4e0dd87a983349e8717))) (br 131 (k 3 4 0x1b38755d17) (br 147 (k 5 8 0x16b46c3754d5acb5e5e7b0b082cc52585d4c16aaedcd8b85a3620a92c2ea737) (k 7 15 0x9aa5298931ad8adcd529c5b471b48cb1921b985cd4ec19263fa2f1620c6b1eeb664d3160dab56e362631b18298ca4ac8d3b9b16a9c652585cdc94ab68aa46c5e5c1ac9391e1c4066ecbddc4f525a5a36c5a46b1b462645cd178b46c62eba9ca36a5c2e6f17))))))))
(br 191
(br 55
(br 96 (k 0 0 0x0) (br 63 (br 73 (k 0 0 0x0) (k 6 15 0x4a88db65435ea6c4d9cca920c22ed92a57aa734c8b09b5a92e419165eb243990645adca391b4a64e9bb0c529525ea865b9a6cd)) (k 4 8 0x14eb72f4c34dd1721649a6f2714e9398697)))
(br 47 (k 5 9 0x12725c20d3b5b92e5a8992dcb522c97618b530d1741da6216a5add9a7f) (br 31 (br 63 (br 131 (k 2 3 0x8ba6cb7) (k 7 15 0x5ec6cbcc8c5b8a326d6b3b50c2d65a9aa52324b7334a496e69936adad67614e36a92d1ad509919352dd3185a874730c9da463dad648d364191e16d635ac7b4b96e61a87270839d9861873b358b63d8c930e362247b37617370a4c6eb6b5a4e9ba8717)) (k 5 13 0x51c28c7310cd32dca7a3e1db74dd1713b5ae8e2b88685c9c46e8e53a4e97)) (br 63 (br 131 (k 4 10 0x4d6b74755d635ac1bad74b22c4dced17) (k 7 15 0x10b9aa522f6631b0a35a9a65b93661cec84c8c2c4bd2dcc38c8c38a8a4ad6422b6a4a7b2d22b3b17a6ccd49eca63616f3b24d354c6161a64792e5b94ed1ad50991d1d4316a4e95219868ad480b24cd519a625292c2d234ed4b5b89da966b5cd8642d4320d27371478da16c5820e8aa4a374742ef621747b98b523c8b344b730d259d93b9b89ba76a6eed83b1ad6a1c9c2929ec6eb69390b9ba8717)) (k 6 14 0x61c6d2314e2b92656d7b03e4d8f62d9a73b146219a6539871ba3e1db70a7376173745c46d0ba3813d1d0bb584324ec69bc9c34d7b26d4b17b1b30e8e51e4e97)))))
(br 131 (k 3 5 0x49c8c0d697ad93747) (k 7 15 0x22b0b20298a1642d3241d6ca58299873d466362e53134e17972b622d4e5185b94661d6d1b22c266b6b9a1747316b9ab74b3f8c333cdd8714dc5ae665d73a991ba3a6f2713d27b1bad925a58518b75b5cc4f9ba4f171294dd318588da634729c94a6234e8f0b4b84dc2c279163da9f3e49b0f67))))))))))
(br 131
(br 87
(br 77
(k 7 14 0xb140480a2a8888aa22a717961e5297ad48b45dc2c52eca393a5e962629724b5194a4a3c85764d54f4bd26d50995d8a753d17628264b1a297284a9e6d099a2b26955ab4c22e53a4498c3c53a8d213192d087a74ad53a2e4cc544e8fb0d355214097ac928e2128bc54fe45d214a53a1fd8a0b94fd3b0d86a5ba658753c4be430922d76cd)
(br 93
(br 83 (k 4 10 0x14a5e9524e9723fb74c534c8b) (k 7 15 0x112254ad2e57331a1c4b2ac671fc374c13268605a4c8b1564cd634bd3bc587b1fca7a8299a124caac97e2e862849525c9da878bad97ca7a664ca12369412644a91269c24fe27866c8e933185f338c9374c34398b5cd6353d2f458ec34cc986a52121a29ba54a553d232c56a8a12649519c9727d7253))
(br 69 (k 7 12 0x10d1bac12dc9494e4789994e45d6349b84762af461cd292987f29cddb9b14233332528c94c68e66498ed73628b124d6ad508f2c42f88e3b99b0c4cc478a64fee64ed067f8a814e67154b52903b14e663fc458acd) (br 85 (k 6 14 0x14719a3f86291249a5462af49f2fd0c2748939896355263f93f8b10f730c5374b92f4952f8ec28eb3ded1753ca390e8bdaca3d2d534cc7618a589133324c23266b59ff161fee68f19a83) (br 61 (br 157 (k 5 11 0x23d9a2f9725e88364a747f40421b15294b56492961a9ca29aa3562a2ff1594a86c5) (br 165 (k 5 12 0x384c534c4d5338ba8e87d6d7319a698e264a025c9124998a5313a479723168a8697c45d8aa7) (br 205 (k 5 8 0x53d0c29e873321e5dd0f3f96f43f2e59d0f69e864ce2e22e9a97d6f20e7f5b) (k 7 15 0x17ca70c529e8e87a2e404c545ece5256159e5e63d2f43d17b18a7a78ec22666178bbccf2e3f8c553d0c53dcc334c999a8e4494e831a79fa868793f50e2e8c91943d1522aa0e9c334c3b7a7f179992d434b99c88333edfadecb8cd65f1ed3ccd1728b432baa0d1e535b0a7a19064cd0f45494adf174fc9a94194d1eb7ab)))) (br 157 (k 7 15 0x183330c599a3c471152e667a350c2752950d9a64d1c60a9c1831546666a0a1253a0ca1ab6324833f96e5306ea54a151ca64788cccc66c25064b0a71d8538ece62b266304b953a8e25a8613b3365d474047f29d066306e8ed925c8dd6084783641857152759aa311599a6297a5ab0a5229e1ac3) (k 5 10 0xc64aae489298c12f91e932861b4998fe6a9629551ca67319a60992a3)))))))
(br 97
(br 151
(k 7 15 0x29c5a9ac98e0da34cc2dea78ee8b998d93594f8b0a7c5a6c252434be9b14ec626c4fc9886a6cc52a535c5855c550d4a6e699aec21c3306ede538562ac760ec73d1b16258b610e3b21a94dcd76252bb5bca3a9eb7a9c6f23d377b13329d454a62a29e1b3b)
(br 159 (k 6 12 0x13d4d4a2a629da72399561ae67152b62ae2b2d19a6c96a15637a553b1375b524ada629697e2b290d3ada7a07e278be5dcd62a889629b8698de9128cb1ad6530d1364595717) (br 55 (k 6 11 0x16729d36b9ad61ac5b08e8b99dbd7f23227ab64655b1ed7b99ad74f2dea7aff37056f0e33d4d2d4dc53c369f3b) (br 71 (br 157 (k 4 7 0xa2c54d94cd3114e6cc6529) (br 155 (k 4 5 0x2deab1ecb78f64a5a634ccf5b) (br 153 (k 5 8 0x5ba2edf8b08c5bf16b59ac35d6c22f16ada334f) (br 167 (k 4 7 0x1a72d5ad391466cc65310cd366df17) (k 6 15 0x15acd10cd31d8af99d9f25d365bee625d9f2436f05190a489377b33b3e2196a4beed564651121b2d4a6b61ad194c6d747))))) (k 6 12 0x14590a5a86d1d534dc8aa1b3b064aecd328ad98c8ab54d3b8a91929e1a8b8a2c651545eae2047351d534ecb928e4ecbb34d4f0d45c9f4f2676f)))))
(br 93
(br 132
(br 108 (k 4 7 0x151918a526cad55632d52668ca6315) (br 105 (k 5 8 0x123b7d6cb7936b1d1d4328e8ad7c8ca2b4f09529e2a90a472f) (br 96 (k 0 0 0x0) (br 83 (k 0 0 0x0) (br 94 (k 4 6 0x9a9532313f191364fc8490a46cd) (k 7 15 0x2944866a812645595a2853a4d9731109b2a55107f4ddbc54d3c4da7e461fd6f53c9f545338c81fd014dcbd3f1699acec9fa76892c32d465338a87f2a49f18d0ee8e51e46a1a024fa6e4213f235cb5539))))))
(br 102 (br 153 (k 5 8 0x21d6f1fc96a5e62c3d2326b150ee45a7e2fadd21) (k 7 15 0x13f4ec51e422f61e4fd4788d7428c9127cfa22e464b61e98a5e7c86a9f52f4c62b4f25286a6e88a2a979639093148511ae90f485234c515d184d9124acb4d32acc92872a19d2f27f0e51d3b48d21b5923435154bd0f26e91a7e9e9913645864af32914a6515ad52acfe24690a6cc54f8559fc9f28c87a6d6eb5)) (br 152 (k 4 6 0x34c4c9b2c532455cb4bd) (br 92 (k 4 11 0x1ab23374c94d5394cd0144486ca46ea1b21) (k 6 15 0x16ad32328aa0288b1490a0288b648c89b5ac959093d4853380b54354a73766a9ba1e99a5e2674f43e4613a21f2d4d5231fd3f4be1a274b594b244a592c5202a0a6a94a3291b5494b65373b)))))
(br 105 (br 102 (k 5 9 0x15a5a9831516b2909b23d155696a7f16a8905f14a4c9367f5591e45b14ad88b17d3ab7) (br 152 (k 5 8 0x454a52e4c591e3da962a5565c99b53c87e2d36c5) (br 112 (br 106 (k 3 5 0x5891655952b5) (k 5 15 0x12921e51d4b45d3f4f53948455cbd6a588b56496f152b45c9930d)) (k 6 13 0x23288b14b72d50d4d5154bc5a9a32113d1239a932589ab013642856197c556a435155b8a54558309252485094d5aa4bd1753d8a4a61ab9)))) (br 91 (k 7 15 0x15644c54bd15620c8b2ad6317d2a569362524b22c9b4488b28cab17c9b4eb3487a469a8ab2668b26d5d6683996c8b2ac9b4ed6ac5232848a52e58a137214259a26ca524294b35093062ad90d93159a1f290b34932c50996896ac4cd4a61ad11154d4bd22ab5709829889b66972c9) (br 81 (k 5 9 0x344cd17238531244b9649b24ec8b1bd822f5a2a7) (k 8 15 0xe1294b909f7097254b146297ad1172c920245e129888aa2298a9488a5298a6d8a3757268b640e73b52c4553a94a2dc21c262a2d370e18a98a9d528e12f52d346125cb0415a45547435218494ab56aa625c887a5ee12a531628b54b4a8c253168827e3290a1e2da4fb148793ea720e2a4cd7f4fc9f4bd216eb84d16089f22c3f936ad3049517721ce126d5a5ea7443e5222c339161be2c4b5313f8ce4f9ccb7a668b93f4f2629b888b52664596b6d1169525add8ab159aab)))))))
(br 155
(br 83
(br 79
(k 7 14 0x29e3bb150504ee7aa7ad5a62dd7a60845a365db649d3058a315baa514a549565696260a1c2adb26086ecf57322f4f1dd8ab90952957a5896e5c95a5aa0a2b44f54a9195ab0ad5a64b50560c243752d2d50b4a51760860c65314a4b542d17629a6e1)
(br 151
(k 6 11 0x4f49290e82cc48bd3c4854b3b0a548db26091762992435a6b91b241662a6862aedba2a4d360b0c54846d2148d7b3513325415b2494ad4b50d69c245ccd190a5291a2ee1)
(br 167
(br 171 (k 5 11 0x364d3358c53750d0bc9aa76ac97d764595685c645d91723) (br 123 (k 5 8 0x4d43165a92c442f4d124e4a54c2ca6a226e9930d0f65bc5f13d7645956425cf4ce1719) (br 183 (k 6 11 0x1a73b52c7b22cab0bb2f4c1346122ecab709724f1565d8f62f091972d33591ea59561830921d3b458f63f3164ed23ada966f) (br 27 (k 4 7 0x1a725434ad87e4255baca7654c652d) (k 6 15 0x109266c5aec99aac4ce4a8cb468bae70b262b1ae74b0c542d35424d392a1a9682126993cfa426b254aec7b22cab212ac9530b4ee3252e2f9f)))))
(br 183 (br 55 (k 6 12 0xbb15260b0c915146096a629a2ae90d61b84619a30921270a1c46494a1a91b8676439224ecd984986485254a523c586096a54c263673) (br 39 (k 5 11 0x52d5b2ec2f4d1324ff3b2765597660b842f4ad6c96a5b976708b52ac55adcbb2b5a660c24b9) (br 31 (k 6 12 0x58cd330ca31626e98a8b06c99262a2c69a0c6b1ee761ac8334cab7085ab4420c8948e7655adcbd848d32a5867f) (br 23 (k 5 8 0x18651cec7b2ac4ecd32acbb708a92dcbb34e1234cbb2ad867f) (br 63 (k 6 12 0x1cc1adb25d88da463b22cbb69cec1adb2519a654b0c628f6359565db842b4b12d4b730db2294b556c9d2a5a26989dadcc3368bb3da4709) (br 69 (k 4 5 0x1ba629a73b24669ac709) (k 5 15 0xe1294333990e2b906618d651cec35d2c30c771b0e65c98a619ecab))))))) (k 7 15 0x1a655a164f2628b6dc2638ba5ab67f216425163d9cc870b0a32d92aca33f8f6c30c3399264ecd6859460fd163d98b58dee1a2c5375050d16ca421a37727a91e2c91d8c73a2a9420cbd1cc6b34cbb2d54b3b129bcaba42d7368a2ee10b114ab56993d5e9c22ee8ba9492a2296a2f4d4c5a30931624a94d2cbb4653b358949534bb9b0cfe0bb529c2344e12ee127f06b5ccfec317cdf7f)))))
(br 65
(br 85 (br 67 (k 4 6 0xd130460a7c5f1a263cbc8f) (k 7 15 0x7f19c8b2449d13ec114346d474cebe4fb1c50d674cf17b313354d8b42d1b2f846316a19fefec7ade1dc7f2de7e4fddc3352f2e4772dd3117c70be44c4fe97a27169f86acfe63d7d6f4feee8d92ca1a364f86299aa527ede33466a4a8d972c59fa5e73)) (k 8 15 0xc59fd4356d6f23d2f088a52ad294a94959a5892545d8a9f2debb91e23d9721c9351e361239da3c9325947060dbcf74f90f3b2d9310de3053184a4b3b35894a8e57cc17bcecf662c3843721cb635a36c799fd7a7c35b16378709729f9d896478893fdbc33e9f2f89fbba775fadb1c1ee9f9dafe8d93b49ebe46d232026d47a8caf91e3993e424c1212334d352943989fc5f0be9f13194a4f3f1b2629a68f8599b50cb6262d12170928aa1c94458b4c952152a465188964c92a42a53052337dbc6c9a65f06999a92a436f2de7f52a4698a3c458c14c6169f121b4982b3d7e760c712f3e5f5dc3791e42d3eafceeb6b7))
(br 53
(br 71 (br 99 (k 6 10 0x271446d17d4d4c47ca633b29ea69869da627b1351fcd3848c38c94f62cc38ba524a61b5b1f2ada631b) (br 105 (k 5 9 0xb5334a504497d6a4ca4ead314a790eab0ad8094a4658a296ada94ab2d5b2c3) (br 79 (k 1 1 0xa3) (k 6 15 0xf7668be33e2d4f21c0fea52c4b5242a7a333b2ac45cfe5a6df4b0fe21d6db270834b645295a55b159ac324c9d0893752911949dba44b64cd61a46a3)))) (br 79 (k 5 10 0x3054f21c68e4a494a6308cd386823861218b273790e3858b4ee9ebb) (k 7 15 0x4593b12cc352942bb0c652d86a318639b4c629625d8e652d86ab156c704b21d5609c8d92d7661cfc0c15597645ddd279f93c1335594691e2c559470b22d3b1563da7645aec9f4f14f5d90e4592624d8e2ecc7305872f08714a8b29e97a74a15d8276ada7aed464998e6f)))
(br 47
(br 71 (k 6 12 0x56d8b46d6a9313e4596ac52e42d9013149d27c5a8fa66af4b93d83b62ce6c707f19cc7258669fcd331cf645b0c9d89624d2785adc42c7611812e9685866d2c7619a3bb1e2cfe19a3b244ceab) (br 161 (k 5 10 0x3dcbb2ee1eebbc5a7685d7c6f1ee93a7c559334957669cfc3f8cbc95772f) (br 41 (k 6 13 0xf6284c94988b528de3f8a53567e5dcb1d3c7bd7d3ebb176c310b9f8bbafadc53d315da96c70e12b5772f) (br 197 (br 151 (k 3 4 0x92a9ebb0fec3) (br 79 (k 3 6 0x650d8de31aecab) (br 63 (k 5 10 0x19a989c2c534cc9276a5abeb715639b1cafaecc3) (k 6 15 0x294569723249d285769321c2948d254992b516c31b219e8a19b254b51999a4257c6edb85dd7c574cf3eab1767bb1c24a935d9865598f7f08c494c35da76b703b5d98e6f)))) (k 6 15 0x439424253ebb30c2429d2849f5d98e7b3368da16ab1cc5b9165598e49576266c1afea9ac6bb34c4257685aa6a5adcc39f8de5dc499570b52d3ba790b4eebe2ee5e3b)))))
(br 41
(br 71 (k 6 14 0x1ee6cad424eb55292241498a42bd6c9727084ed2792a94952b52d435a627c4b3659a49adc0f61da1c4badb161ecd38db1c51db28096215c96262d98d89c8d263c04f6c3) (br 151 (k 2 2 0x2ecc3) (br 79 (k 5 8 0x13b9297729b5f84b5e24a84c9e7e49d3fa7aecb7) (k 5 15 0x13f15d767f18c731ec870fed324cc313f5b8fcc71bc24cde6998e6187f4f))))
(br 35
(br 71 (br 173 (k 5 8 0x1ec4b46d3b10ba7b4ca32dea78968d8a13db0cb7) (k 6 15 0x1b27bc6d234ed3342c1ee8e9998e6996e5593b53e96858ec0fe7c8cec322c3b04e4b58e96cd8c327cc73da3685a4773)) (k 6 13 0x5d9569f9fc5da7685a7c6f4bc5d9861be7e58d4f1bc9e4ed4b60d633fabe978ec2ad27176c348cfe278b7378bfaec7f42d3eaf9314952752d0ba78a7986ab31e5f730fe3793eafa5f43))
(br 29 (br 71 (k 7 15 0xb549cc529693866912b52b52721cf66993b1ece6c722c1a691dbda39d843a59261a2629a6a51a73185ab6b70f79da96a30b4d8d8b11870a1266e2d732583e56ad13350eab08d9cede5bd73218f916fbfac6d1ced73a385719ca3ad896404c73d96f53c7b10d169982b8f76f10d3351d56c3) (k 7 15 0x10b0bb42e4e258e62ac631ccd360cbbb1885a76b728c92aecc7096ab45efe7f04b3f87fb185d98e7f9390b84a7661d7c9da4e84886216ab52cc134ca346c43ac6bb9f93c31685aec9f4f0c315a45952875d8f64998e42c4b52d6e6f0c58de4b21d4f5d916398f69d986a598b66c7b52d572f)) (br 71 (k 8 15 0x6393e7b084a627f3de36ab4cd0b133619265ba760e66982cdd28e1612ca334cc31ee699633f88c93558c318693cccf745e2c4a4c5618b70d913b26c30cd2c4d96193e433dd16cd86ea621ef9309f164b01995d161fc3fa2c962627f218a53e44333b0c45c43b79eea3d3c21a1d561eeb790eab49cd38d84451762d2d9b46c9d3d8ab18c7b0d319d5631a1d2712cb785dcc12c872da3615f3dc974f2de3de9eafcec99a1cf618a6396c16a5ca1cb69346c7b98a639267b6984b46d465b8968d98d9fc528876f19cc71a60f8a53f82bb159a639ed875b) (br 161 (k 6 13 0x16e2d95685a765d9fd170fe7bacf5f13c6f1335593e7ba16318f669893c95335dcfc10f255d8e6a59572f) (br 185 (br 133 (k 4 8 0x259fc24e4390d7621cf69f2acb7) (br 141 (k 5 11 0x2ecd128cd303768f3e8babe9f13cc71bc66d5d71d6567d5f5dd773f1572f) (k 7 15 0x67d3f4bc9f21ca7818f3f4153c62c9453ca318e4e6f4f89e22d3f3fa5e4fd2721c6f152af98b2f24e3790e9fd5aec30cfe5580fcfe21b0d27458f6156219fefe378d1c9c6f2ac871ec9945d3e97e6cc9a9aa78de2ecc72ae5e1bcab4fe2c92a1a94a42b19094c5832c6f79f89e37a5e4fa9f4b))) (k 7 14 0x1b8518dc5b4f89ebb12c1fd4f27d763d9a70b2ac4fd633f89e37c6d2f13342cc1558669f260aac874ed8e28c8b5d9261eeab18d1b14631aec934f85d9874f37831b26bbd7d233f8ab1cc559260b48e5f8b)))))))))))
(br 161
(br 83
(br 104 (k 6 12 0x14d56cf90c94364221f254cd2f4868aa50e6978c155ac2a9a533125a928b7d1cf745cfe22eb54c4b13069e21a4093a9897b25484c145e5f0917a8698ae1) (br 108 (k 6 10 0x2752f43c6ea4a9ac844d632888dd90a5f454a426c8724556b092fa2a533111145e9e486de485179786ea63254161eb914f4bd175e94f1fd2f929334be0b09) (k 8 15 0x94a432d294949092e5454f56a529474b4a7c65114a60a14ab91f244ad64a2429aa5e92a941b576a593655a249786b4c2d65a9aaf44a6622754a5c8bb578609564ec6460cb5292530b1f30f4bd1770b1454886aa4ab5e84d906b5af55b52c5e9ec9d578c515e52c34ab2756a2bca9222c55c85ca7c48a94ab0af2961a55af5762ac27d2f43ea64e956e12bcb960b742750d4a5766989d434814a42b5693d925485ba2ed2e5e903455784ed1492a3290c354a2729dc65214bc4e8ef2d4d45698a80a052928e80a1694c35c21029108148a4361305299888b8dd4da9e9895aaf5bc1de4294a2f2f24a86c3d72c9)))
(br 165
(k 0 0 0x0)
(br 59
(br 77 (br 91 (k 3 5 0x5dc3c425773f59d5f) (br 85 (k 5 12 0xf9668494fecd214d922ea9989c2c525c3c90a699524bae4b1) (br 93 (br 132 (k 4 9 0x1694fdaaa513f6aa5ce14c498b34d3) (k 6 15 0x1c4d5435011aa629b2354c53677ad08a7abe5fa6aee5154f49dab9fa627c92f251313e497929847ca624b8df4135e53e7ebba623654a295313852e7d)) (k 4 6 0x2c49f334589f2c519aa927eb9)))) (k 5 11 0x13e2127f24c8bccf1651eee43aac5b13f3b10a4e952af8fe43c94cfd6e4f92f0b))
(br 53
(br 77 (br 85 (k 6 10 0x66a12989fc8719ce3a5cd305f374ce2126698abd262d13f93e17c7f43d2f8b0676690e428fe4893a5a92f0b) (k 7 15 0x13f57c94f1d770ce4c4fe4b8b537e2c37b0e949aa5aa120bc7bb1e93a7d5f43c7fcb89f57d3f43c3717a319bc8e24296b9e87aaf5f49d2f15b5aa138f3164faa697e5c9fddcbe57d2f5dd3f11d0f09fc597c571092fa7e37a1e9716d415aa40a527f21e8ca6294d6c9293184ceefe464c7aae5f5dc86a1f3f4ee9ebb)) (br 105 (k 3 4 0x4b3fa5e97) (k 6 15 0xafaae8ba5e5f5fc639ff16424913349657c60cfeee0bf0f4bd0eab24c4e8fe439825052524eafc2455c5c6f63a7caf887ad8f697)))
(br 47
(br 77
(br 91 (k 5 9 0x2ae2ce894c55e4950956d0b9fabecd2ae4a67e466bed92ce9390b9fabec9) (br 85 (k 4 7 0x49a8e85a54629a68119a5aaf44895e9f) (br 105 (br 79 (k 4 6 0x2b7bb376bb0adafa7e39bdc87) (br 64 (k 3 4 0x37d0466a63091ab17) (k 6 15 0x2d418a5aa534d5dd5b3e531499722b4b93154a19aaf2e51a0b6b5294b9439b45a9926297214d765295e95))) (br 79 (k 5 7 0x56cf7224bd374d50ce8794f5de7e43d3fdd98b4397f57deebb) (br 93 (k 7 15 0x1bf4d53b4bc2046d2f5ba80e2da323285e3d675fc384bd669926c92f43cdf41087ae902829b24fd4f2bca6354a51b8d924c873090f49cb3aff4f2cf3f37c946a9921130d2e42887221ea681668676ca6444922126631b4bd3792a4fda353d0f2550e21cfeb51218693a5c95b2953f6a9c2205b309) (k 6 11 0x5cbdc435ee266524fe16cd0a692ef742c9d5e89d4fd9a5cb544950b37925298c2544cd8b96ac525e49a528582eb38574050b24cc6c9))))))
(k 6 13 0x639fc934cf1657d3f51c9fbb8c52748924c7f578c743aad5b15b4ed3a4f90e2bc87558ae499ecad96c3f894b34b9314c13255e45cab43c574990e2bd3e3052e4fd6f0b))
(br 41
(br 99 (k 2 3 0x17762d6b) (br 77 (k 7 15 0x18a809925295a11d2f43c84a776721622285a5edd5b75f4f5d9bc19717aed67978de87a5c87a1c6a8ad238a3a1e475d9fc3f94f32ed7a1ea7eed7605e98aecb94fdee43a7c177474a466bdcc5d791743c1798af7cb84be5c470b8238f64be5e5e18a3d92e9fb5458976d3326ce3dd6f0b94ff76bbaec87cee9eaf10227fbb3dc8e43f2e56caf4feceb7) (k 5 8 0xf69f15f27d0f9db1693adc7ba8e3f90f1d8c5089b3d6d9b65cf6af)))
(br 35
(br 77 (br 91 (k 3 7 0x5d926449f2cd344d9) (k 7 15 0xf7404de0f87e878feb52c43fab4b912751d6727e84ebd8f5fd4f37abe2e61e65d0f06e873faec5a86724c6f2525ceec9aa22875da7c335313f93eab094b3505386625e94d6a9922ecbd325122f4b92eccd325baaf)) (k 5 9 0x43d3157e764faeeb70fe4fa5e1824f0fc9f43aac449ba158c93561622556af))
(br 29
(br 167 (k 6 14 0x13b0dc276ea629f8933dd0b3d87e51d0b4bcf73990b2ed2f33abc4fd5e5d95c2bdee3df168591942c85cfd766f12f5d90b3de7ebb8f687) (br 191 (k 6 9 0x5de169dadc7b31c37b3684a761ab0985abc578aeab13159c84cbd7628a6abdcbb3f956277254a52129a98a7f2f1aaf75786f1b3673dd6e9b) (br 179 (k 7 15 0x4a5172de3153351e5e87ded9b578af439ec4a4f756d4757ced0b1334947d45d9b57aeeab090abf3b57a7eb7162628b13168e2e4d53259b49862ebd5f7b8e14c5090dd3785e1f896af5d8495174c529ad8c59dabcae6c8179ec732ec9f8bb51d5e9d9bc56d3b2ed5e576995656c2259a64abd5f4fcd95b84a67ebbaed0e9b) (k 7 14 0x1264498acd92545d098596b43e76af1bc43e762dadc3f93d2244f5790eab31c485413dcb54241cdee49c5d5e27e93efcf73f96e2ed1716a5dadd8f378bb2bc674fd5f0b884aecab51e5e1873e96a84aed0e9b))))
(br 77
(br 167 (k 7 13 0x276dd8ca626f4bc86972670de87a173f5dc404809edaa66992334c94482f5bcf72de7be2c87cec33aee2baedba192b9217530ddf0d6385d166242d679fabc85892a5b3f5dd769f0a524b4d3e577bd8f79d8bbaecf7c5b4c0fca399c9316f76b3a5e4bcae438398bd3390e2dc2d3eab) (br 179 (k 7 14 0x62a527b9bc97a1e2d55d3355923294b848cc2531129b7cecdebb0cd51cdd4e898ca52634cc95889dc94b545d8a2f4b94c4cd315ee125505ba4b98c2b0fc1b90237a124992c4c53b92a824ca12575dabc27ebb1781e43c7e212d9a76bb37a1c4b84b15c9366d5eab2228cab69fabe112cd3155eb7) (br 191 (k 7 15 0x42e7ea3a1ebb0bb878deb721ea3a5c9f0d55bcfea39af2630943c84cfc9fa12575d862e42879274b521384d384aed2e0ddb1b167f51d564850f1c266c255f2f1ba6a9260dc4a69a989ba631cd5e698b920c732bcd15b8ae9f92e242af34d17978b5274af4a4fef7) (br 23 (br 151 (k 4 6 0x51cc2a7698e5c4b909d7aeca3a2e71f2eab) (br 67 (k 4 11 0x848c6bb378bb3fb1e8ba1e4f957af) (k 6 15 0x21b0f27d6f16f27c93c3f7e2bc9fc3a7e1fc7b16c635aa126882eedec78ff2751cde34e2faf71c2ec672df5e1b839ebd5e3f87fafa7ef706f2bf5eafa7e17))) (k 4 8 0x12ebb15d6f2ac5b9a70f27c4b9eeaf)))))
(br 179 (k 6 15 0x2527b945ad945426de24d173dd47e1b36af15c56c8766d5ec76cd770d5ad70f4fd0e5b890af733263250e67d45d5e66d3f57eeeab16c48529252f751d5e2536f5fd5f5b8b73b27e21e875592f0b) (br 191 (k 5 9 0x31c252af32f77558ab3d84fe12af15c57ade16331562da772f092abd773da16f7) (br 23 (k 6 15 0x12f145c5a6262e1233aefaf15c6096287052912cd354c9306164a56f2662264a84a2faf3d862a7acd55abc5e9828591765d562da7c97057ebe162d8af55adc4ed2715cf62db4c4c4c13e52f55a76c7) (k 5 8 0x1123092e439eeaf15e5592f2f08721956398c69f)))))))))))))
(br 167
(br 83
(br 134
(k 7 15 0x282b5414a52bc87a5a91ac4a49326853952499529191014d62ab4cb469cbd5ec90d391a2297ae425b15514a54d448ca54bd3abb2b5925c962e125a5aaf44e9229ca8a528da5c9624d5254bd5e4e491aa4b55eb747098b2654ad108a9baa32ecd3969522ec6b29522928918c836b4caf2a65ec3)
(br 92
(k 6 12 0x294b56497a61939274a5698bd504812c5b3251358b93d91c0499a6211a54b64e1326471114a4e95a5e983090d992a2305)
(br 85
(k 6 12 0x629a26e97a43d2fa2a9498a6c5da628c97a689a6858989a65ac561e2d4d188b845e8d3609c22d5312c4c168c248a827b656f55c27bdc73304918b8bb4943b3dcc146666c3)
(br 78
(br 132 (k 3 7 0x5295256982d1414d9) (k 7 15 0x25b194150142d1548cc3ade7bc952f0d14064a87a3249646979331f5854068aa524685a2237499a7a574956eb04d109e9f5594b57660b14bd8ca5e0bb99a8e2fc54c542d2322b2f45cbd34e02e10369ec629cc80a8e8ba7297a6c4962a52c2d923743d936c95d896a4a97aec9b6997aaf))
(br 71
(k 6 11 0x8b1cc7b42ca516a48952d1364384a545926294d93d8d6c512f3589da1e91a95168598a57b4c1c235c567697a968ca228b836abcf6c3)
(br 162
(br 43 (k 4 6 0xd1364af17a68952e1424c3) (k 7 15 0x12517b22ea6829094466aa3cccabadf230c934c3dded4b8aa0a96a472f19269c2c62d4a8495eb58c92f4dd858f65ed0b4d817da66ca948726d0927cd6619cc529c25ed0534f3551c73998c934e163850952d5b1ec9b2ee461f12f48d76a594148d2f5ed36344f634e1626c5e9bb0b1ece62d0b54b5926e952408a5424e15e8736c9a24bd863b0c5324b52f54a57a12618619c2c52b4a5186dd2f50249))
(br 64
(br 183
(k 5 9 0x45480cb4adaf73315f25445471c252a4b0f45caa9234466a8aa0b61)
(br 190
(k 5 8 0x554dd1bb15414968af929314b5258b931a38bdc550945e5e4961f53)
(br 197 (k 6 14 0x11a56c5460986dd2f50505d8d64595f334962a84a1634622192609b3154265e4f52f5ec91494d98ba1f53) (br 204 (k 5 9 0x12d11a56c54bd1826c92261b744bd318aa6a344c59697a92885b849b364a530dbb53) (br 211 (k 5 11 0x99a4697a17152ae999b335414ad95e45a165fcaea5b8742d252be768b92d4cd2587a5f53) (br 169 (br 135 (k 3 5 0x9da7b2d1c257ccd25) (br 151 (k 3 6 0x9d937154144dded17) (br 139 (k 2 2 0x5ed5b) (k 6 15 0x96d6caf41457dec8b1358aa7a4ccb13147ca6b153dd3d4065a82ced091866ca1257c951126692a230b26288a6747)))) (k 4 7 0x7ba032d2f460922549b2dd18a6e9a66cc5505)))))))
(k 6 9 0x62c6b10b4650f9da94193155bd0f9da6c42d926098a26da6af0b56997a68c241b2d31c4a9314c3c6676c3))))))))
(br 59
(br 96 (k 0 0 0x0) (br 77 (br 85 (k 4 8 0x58987154342dc5d0f4fc21f31435256693b0b) (k 7 15 0xb92c50f3dd7b51d3b21243f1649616bd86f4245694a7d408cd314ae3342b4fa84a041750257b0892a02c924693a4a62b4ccd4e93b1f49529496a5ecd27e91b4e1a0616ea62918da529f3254257206f8acbc2964b094b54725b3f42c84c9c9dc6428b495d6129dc8daabb080b24d9354514c42d93aa548c6d378669bc7d87a8c3dc8123e2a82a4a51cf72e6768b97b93a7ec3)) (k 6 9 0x18a5caac9f2c4a3266559424951945d276c93345d27519a6c306b9d821cec962daf6a585ccec1dae65cdecf6c7)))
(br 53
(br 71 (k 7 14 0x22b0b5acb6b519c8524487a8e99b346aa2a44a8c45d27117156c8d95a83accc893652543455a971749d9ac310f56c7b2478b2474b42d6a629724bd195588aad50f1235a9035b28480ab440ae4ab4d88ca8f2740586d32b6dd9b3b7a1ea394d4c64e232c324e661519aa7a98a5b1743d473d90f49d33c5a5e2e45a98a7097a5c9ec5c9cc6cb0e7622a7ccd4c5244e12e53134e96c7) (br 79 (k 5 8 0x79244b50814347cae59a5e8812f5b24b51913db783eddc8c91c9daabb) (br 85 (k 3 3 0x12f43c43ccf0b) (br 105 (k 6 12 0x6f30c97aeed1b06ba98a918fc5f0be6706aa1ab5324ad30cbb379230dd5345d573dd0f2f8cf8b1762d47ca0ab91be1ea391543e7e0deabc8d3f2f8cf5b) (k 7 15 0x6f2768b19c6c92397927385513661e103014947119b0d27417b5b9192393b54de1bc8e1169897a6f3e46d2b887a4f530ae9dc8c93e0c879eeaba7e4fd470dd0f356a75b06eab8c53661e93e2cbe364d7a472f1724e97ccebb13f49c1b28152aecde87a8d0b)))))
(br 47
(br 77 (br 85 (k 4 7 0x3462e9343d474fc669224e95f0b) (br 97 (k 4 7 0x1051ef0d0f72d61b3b10d19eb73f45c8f) (br 105 (k 6 12 0x4fc408161dc8d0f0730dc4b19e468b9778b3dc92a2a8b9155da1f7b1014f48caa2aba1e96a638b0de1f5dcec9cabebba624550d4650f55e760b90f86e07cc55d8379f19d579191543e7f5b) (br 104 (k 0 0 0x0) (k 8 15 0x7519266a04325035318a669929d12f48d9a4b52f64c34d90bdaa72f8aa8e85a324664e91b544a96a127a9a0484ae485c349d668b513acd7086122cc96e88b2326d2d5aa1b5b2870b65297a3a861439322646d16526670931ec8b2f48b9165ab858a54d0d2b71510286972bb21b0b2759a24e97d14a3aa25150d8a9258588b0bacf0f13a409f23748d45a444597ab56486d0dac524c9d5ec9aa0a96a3293d144954749d0542d8a204995d92645d094ea44a3a4e2f53a49ad5aaaf18a449266e9aa1025ca1a91b342bc8b40972c523293a46d5365769f))))) (br 85 (k 4 10 0x42c4d433a3443d1633b151999a162be2c23) (br 97 (k 4 6 0x574cc7b06ccce964b08ce2e6621b468b) (k 6 15 0x21e33d6d0b62c184932e5aa2b62996a7b1cc52a168b6295b52c8b66862c2da6af0a56296a9f028e9dded5f63e663b60c9197263d23516675b52cd1ab6a3a969dbdc533d85b52c7b2bda6c7))))
(br 41
(br 77 (k 7 15 0x24a96cfc9fcec9349c14a44e653132502335193261a56daa6f4bc5721a5ca5e670649ab272d248c5d7743f1618b3f51c2e58b0fad8c91936924a64ad50f9dabc2e4479722f51cf7ad92356cf7c59271bcaf19d76d318b4ec97c34de1f91ec3) (br 97 (k 4 7 0x45d4749c5be2aa3a1a8ccec4b) (k 6 15 0x6e9cc9625ec185ec7ac7973075f266a3a1f5b19a5c98b3b3d8b12949910f6e9aabd18acd458c569abc859b20bd8a22d9a9f0b6377335cc57972258d343d6cf6c7)))
(br 35
(k 8 15 0x4cc4b28c5b2bcd330c575acab42c2e58e6997f68e762d9164cd5631c9316cabb5933a58ab2be163b1567b85366b1749edea38ab0e18aa62449a6af85a477305a972499ecd363862b4c9342d3e16d4642cd357899a4b6f12c9998e7b61d6c2b59a5c8bba8f0f4feb61132743c378c6879ef5b578378bd473dc8aa3287abe762b6af4ed3e172cd112c935616354cd5192743c4fc8c42cde4ed3e4555ed510f9690f92a3227e470d1094f892a1e1e2b8ce1b47957ae5760f78696f47ced174bd8610e1f95f2f51c8ba3292c2d569b)
(br 29
(br 71 (br 97 (k 6 11 0xb7cec5760d474bc8cccc45d2549d6a4cd1656d3315d5e698ad63c048ca6697a4e8bb64364b59d8e145936b1) (k 7 15 0x2d5b2bd384d516ad110e07936cd1ee5893524c809b4a522c3693abd6a8f94c5720c6558e615d3644bdc4d956930f64da759aaf316a5ab615b91a769392549dee45ad45a916ad4d9a25589da8e87a5a93ad55e15e55c5493bdd9ad3069d6cb60c75b3dc271b27b9ccad9b2a39eed39d89399a70d349aa4af945451ef6af9a75b09dad9b373187ada666c9ef3b1eeb9d2cf6c7)) (br 67 (k 6 12 0x24a1b65a98a166653132485cfe4ebb84e9bcc9919511024f61a5c93acd3661e49d2362e5ebb21e7ba8cab) (br 55 (k 6 11 0xd54993acd10245b2480af43564e49e5e42db368d739f93143d47ad84eb3455eb6d528ad991aecd115b5ed3b5a95e6492324a5be46a3a1f5b5ed8b5db4c455194093b125adcfe1ac3) (k 7 15 0xbb2ac51c5e49d235db169dcbd0f1767b9624e8bb0bc3e138bb1f8bd91545d19ad8b585a74f719269a24f619237354859ec4b49858d1d8362c933dc6ac2ce62c48942cbb33916af0235ee498a34eb34bb11a2888b5aa8a51b5443eb68595b0dd76c95798b5598657))))
(br 23
(br 77 (br 87 (k 6 13 0x4451915b24cbb87a1626b5b2ae7e204c928d7b9d90f4fc6f2510b93a76bd8338f7bb05e1e519f469873bdad26ec1787c5c28d9a5d9c269c245ee2e9ca8e9fb1685a6a42e4eb5) (k 7 15 0x2ec6316c730635d87e3d8cf0f28c2166787aacc306712c5b0fd7620586126a399c3f558bb30c3f18c73c586caed6955e772f08787e875d9466195c434d556d6a6495a24acd364c91c438a745719269c3449f16adb55760b281184a1274711b2389e46a9f546464334d32a6769fc35866f0c5ad4c52e5a6518b7a4ea32d4d361a3c5a98a5885c96c3f18d76439569f)) (k 6 15 0x22ec1a8eab18cbd9ec55c2c17ad52e44eb34d33d83dabc87498962d93e51828e468b96d3b34d8e112669b2699ed474ecb161d6c7c94a4495b4bd8634e1613c3f1465792c9319d578b))
(br 77
(br 97 (k 5 10 0x15b4bcab25e93a4a8c92f62e8a1bb2d4953f51d194be1a6f0338f73b22d272b9a68f) (br 85 (k 5 11 0x8f0fc9f43c2e4bd3466287a728ba320ae3dc3c5b92c2c7b93f7b) (br 105 (br 123 (k 4 8 0x4ed474bd2745d6a49d766f) (k 7 15 0x6f27c67246438de4789645d0fbd88f03791abf0fada4c0f814a714093a5b0810e29d2db162b06cde316569aabd9bc9662c1c501409bc7e434d50fd3e4bd0d2e4ce12d5ebb2f667d8723c7b19caf60eb747)) (br 87 (k 7 13 0x225012ec45e024a9721268f514b9275bac50c52eea6a28f74787cb14f72ed724952f4e92f86b3422a7cd146e9f280a74b91bb0d18a7b3184e9427b144894089d2d57a40486aed3b42d16c92020c992a6b3b45cc5a772f4062a24b152895b2ed0b9f8c5119ac992a3ac49d23293aec936e92722e3eb144fe4a8ca4e9d24cf6d5) (k 8 15 0x4fc668b7092d46a93a6c90e8b18c8491605645cfd0e5710b49d9a628716c9922173f51d2f16dadc8c6699249a286e97a812b840b7501b08cd14632912dd1c53a25f1551d0b49c93b26adc64258c60fc57ddc8daa354e107eaeb3462d491f8c9356badd869bc49527a98cda286f4e896a46c94941f92a92b361a5c886b248693acd0ca4cb14d92e4af0f19a08c2b0ce3f21c6f6a95d3561a19d721c46142c1318a5b0fd029f)))))
(br 173
(br 97 (k 4 9 0x8735505194b53122a8cccd4722a8ca1b3b) (br 105 (k 5 7 0x14ac515a5cb1c4ea0262abcf71724396a3da969315e5a9730b) (br 133 (k 3 6 0x24a8ba3249b5531) (br 81 (k 4 7 0x12612c93918da13912c7) (br 79 (k 3 4 0x2e52343c93) (br 45 (k 4 5 0x15a433dc5aa4c106469895ab9) (br 157 (k 5 9 0xb93140b8b90f8b918d33138f7258dec713c6298f5f) (k 6 15 0x18a45daa45d5f66a8e4561e2f71751d3321c1455e5a95a5ca8e8790e4f1bd8e22ea3b1487a66cd04e90c2724e2ea3a66c7cb9312e6467b15e848a918a31712af15e512e4f663))))))))
(br 185 (k 6 10 0x14b62cab09ad2d7b8ba4f6f0a5abd162f698c5d56f7156b5d1c49cbd6a972699254453145d471166755c2d23) (k 7 15 0x15e259ec5b27ca334cc315d6b2ac60d5669c2c4998e4cd8645c3f28c6883888aa692c9f3304b578ce570a32b88c935590f24ed631ca315e764cd832676f1621ba66ccc9e0cce631abca304f99a2e878ceab05757946f727cd3458d534c33b5e49aae178b))))))))))))
(br 173
(br 71
(br 77 (br 91 (k 4 10 0x5049d91aa69db34d127687b649713b17d9aaf) (br 97 (k 5 12 0x24a8c915314d98d8e2a3a9b5f28e62e3c8aa376f12f670575196a4b8ff17) (br 81 (k 0 0 0x0) (br 79 (k 2 2 0x57d0f) (br 105 (br 141 (k 4 7 0x63e7a8cd1c4e926bfabd6f21b5f) (k 6 15 0x28a70ca5314646287bafea3abe878fe6d344a95a8992a481579733b54c05bb7afef751d0f1fd6a404f75c854b44b92d5251fd8b23)) (k 5 11 0x5497add16d51553276363fa1e4c68e2f676cd1254a5199da2ed5)))))) (k 6 14 0x1a623dbc7f51d7f2bc631a2a330c629724b8be4395e45d3b51d867b1475fcd3579ee8b93eb7c6c15e9dd1da65197a3d9a26ec2c87a8e69a2e439866b))
(br 65
(br 99 (k 0 0 0x0) (br 83 (br 87 (k 5 10 0x274b970b14c10918ca8e859ee2b36751d6f8da2e59d1799b248d93646cb9a3a1ed3) (br 63 (k 3 3 0x10d27484adf1b) (br 79 (k 2 3 0x4313cd3) (br 187 (k 0 0 0x0) (k 5 15 0xd31a6345473b1a68704ea36bd1f4912dcc14c509518a9424912190e6f0863f13b87b1e4f))))) (k 7 13 0x528ce4f952c51a2b1162c921eb90f78da169da1e2f50f28a98a775d61c4075eb3aff793e85f1459dd9c2e5aa66bdc0bea63fafe4f6cf3f43e4a334b934e123153f324d54262eaf07f668bd51c6f45d92a309f1bdee338f74886499b3f57d0f5192e5055eb7)))
(br 53
(br 99 (k 0 0 0x0) (br 83 (k 6 12 0x4258530c61a374723661bdd1724a9188ca7b3babaa6a5a668da2f6f1ba629b24354a162608c121dba62c64649630d709295166221a6d205730f1824ec9b6293b52dc29f) (k 7 15 0x5f4049714ac52841fd9a70a12b50fe87ac43392eb911ba3884a37af306a9a764c51bdfb1e5f099294812f4df7f9f95738ebfcfede2367faf88717c571023188e6f25e1ebb11946ebeab9af24a84dfca997e7e8797f55d0f91a7c2bea3a7fbf0dcfe5fc473786f25e1ea3067ea62bb1e5f1254a4ff7f9f88ca1a7faf888a2a86cfd5fa3a2ec3)))
(br 47
(br 77 (br 97 (k 6 12 0x46c5a91b20b292232d495765d4995262a214cd2d58a49492c34b97b92546db33f45c869729289719e36435199da2f5f) (br 139 (k 4 10 0x26a43d691fd9a5a9725e9314d592425aaaf) (br 145 (k 6 14 0x212bb29d2509493a5ca1ad1ad57927a969b341495a61724ea1ab5504a2c94a715d770f31687a7cb7) (br 141 (k 6 13 0x9ea52a4a6292b8f3f09d669725d9412d59262abc92a135f0a13857652972568f75a98a6ca7cd128a70ab2988afb3aeeab9254b535436bed3098b24f75793ea7) (br 163 (k 5 10 0xcd36531129669aa6cd0487a2ab52326cc24d12168aa32afadc2ec7f8788ca62c92f55ea7) (br 135 (k 5 9 0x1a39b57c8ac353d4e5254c4324675665296a633b) (k 7 15 0x21a49579425358aa335f5fc0c96ac95294c55f671114956a4555a5c8b55049dc946cc25764f892c4492c550d5b894ad5255050957cfc4567e4fd5c13192a8284aecd30bc1bd6a4b9723155e1b202379faee538b4abecf530f75794f0b))))))) (k 6 13 0x7b30cbb266a5a8e8596714552559a3c6d0b6487b2ed7f7ba2e0de49c6d4b69abc324c534cd95da9685926172c9364d13dc3c498f69f))
(br 41
(k 8 15 0x17657cfd7751d0f30d5f45c409aa54c91c351b21e57924d52052a2bd1b3548145cc36e884abd7248cb54fc579874745c5b8ce4b8fe57bdc170c32be7ebba1691a2eafe0c5c9868717ebc57d0b54d174f95f1098db3f4745d5e02f91adfbb67e1f9708db4cc32ec4264a98a373f37b1e425194c41bea68891994c6d471aa62cfd1757892a8e8da2eaf2debe126af3648725c4c68ebb87d9c849862b93b1fd4b8690958e3627972434b928edfaee6ec6d8f5bc8d972a5bdd3345d5e21caf38434d364a5c24394a812775320a92ae42bcbb649a269c361e0871ed0234e1a5cced4b0a15beaf1b45d3ea7)
(br 77
(br 159 (k 7 14 0x12943d4128a9dc945dc251709dadfa31bd1bae86f277a346d6a43d1146e8284a2e282e12376d5d55f0de3f8daa491bafb0cdf8dec3a76988876188768b4cdfb0e5aa128babc5faf10594a5a10b3ea5b5d345099891b455354b468a5b099e9314a50b426028b8b9222a8d15811a668a6b3b4264b7f0949b297619254c51b2a2a3236c337834677254c56e2129ec95314a55e2daa8ca53942d5f4961f67) (br 135 (br 139 (k 1 1 0xaf) (br 145 (k 6 11 0x9dca5452e49da8a7097a6e941669a30d0d19d8d13759a5cb463353ba0cf45d5494b59a67e8b2528a5053d5ca5331) (k 6 15 0x6698b29253051a26e99a3354d1ec9794c351106493266ca676a8a9a4ed2da4a8a526729ec5496a7a192699b2a734676a095d345419cc642ba66c55059495d32a8a5ccc525))) (br 79 (k 5 12 0x1b94f231ec875dc6742cb7b3e53cec5bca718e468597f16ca78dd5c6be36cfd7d17) (br 175 (k 5 12 0x27b6765e4a96a321aa4ea1aa367cfe3396f3b35ecb9351872dbf9a64d52d57c6d17) (k 7 15 0x8f23246a72325450991d9c4a6775754d0b46d1727685a4626b1b48d0ba39ee4ed0b46ede275090b52a636c38b9fc27b23b3a168d93b538425318d9319da4a4252591dfcff9f123a3a168b853b2eb3c8d0b54c37c6edf8f2624440dfaf65c8edfb3ebf94f470af6f25298837d4cbeca64b678d8d5dfc4a50d53b2f9f05be7dbf92a62436524a47bd7d9c8cdbc92bde7629d672629aebdbf32eb3e3e2eaf)))))
(br 79 (k 4 7 0x3650f46c3861e8b9ec632aebba3631b4c93) (br 135 (k 7 13 0x5b88f3b62c871fc971c2438875285e8da2bb24c1579ec232c93055e1539db843163256a7aaf5d98c233152d4dd434bd7097221a5e96a92a16c93755e68a8c2044f9d90e318fe176af58cb91da16d315e3d90e93) (br 87 (k 6 14 0x2e421631cecbb46e8eb785e94b1922aadb3a2ec915a9294a435c2c30709ec938c95a9eb145c8a2d1d6f8da668bb745a9695d90e3f86351e36b7a16d3) (k 6 15 0x1099da468daec7094a7b24c3da9699b0c0bd70ced0b1f51b518f61098dd1d8648deeb7894b0e2e7f246b7a178f0c31fd76519264f))))))))))
(br 135
(k 6 11 0x26ca942cd3434c9125415724798b0ec8326d56216a5c554d4950594cc451d36859528c9153258a136459572f699a34503e91b318a95a5e96a11f316ea924a61ae1)
(br 87
(br 105 (k 6 14 0x1154848ae6d7b27a9c8c3979154461298c6c4f6374710627a80a528aeec45529cfadf8b172831d856e2c8720c565d8992c4c94dced1724a31898aee3b5be363171b15a8eb9a2f4b) (br 112 (k 5 9 0x3142249d90a0245e3288b74528250dc916296a314dd5d983152530d) (br 110 (br 97 (k 3 7 0x4cc77195458b31573) (k 6 15 0x45d1b43422a99cee32276aca231545d474bcbd4db2454ae4b52764daec455119e9174453622aa2ced174ce32c51928d972c1)) (k 5 11 0x1111368cc94a28a695b3b51d338ca92808ad1cca598c544da330d))))
(br 151 (k 7 13 0x62cb9aecc59768b1a71b0a8cc5098aa0a4561a92e1c9b1518aa024ee4a8688de4d23278dc183154a5239e91baaa924f5014a51586869d14699733b1a668c24c392dbc8a9ba8286cc567a41692868bb22e03570e1234a9c585eb64e11c254b44c934d36454dd4044cc36c63750d4158697) (br 183 (br 71 (k 6 11 0x736c9a62998651cec34cdd36676519274b1b2619ec232d1374c534e76246b7464a934e1270a2cab) (br 141 (k 4 8 0x609762eda6468c92ed362a5873b1828aa4709) (br 165 (k 3 3 0x384ddae67b) (k 6 15 0x5a5615245bc9642828dd86a2a486323e6525355791cec8aa3282ad24ee47470539d9228490e61b165dccd17)))) (k 5 9 0xee972351cc59a24641f3470f3b30c2e50921cc399a8e21d638ba478f))))))))))))
  · exact (br 141
(br 138
(br 107 (k 6 13 0x1625499b3948d3f1ab174bc91a4a66d953d1866985fa7ab15856a66d64288d533ce24a90248cd4e1) (br 137 (k 5 8 0xcd384a72c4d527697aaec714754e6aa2a4a9ca5ecf) (br 113 (br 139 (k 3 4 0x525554f539) (k 6 15 0x619775b2a33b5855d0c39ad2d551a10e3712066b495142866b3f26a70cf42d66a184916ace5251764fd8e67a8b23)) (k 7 12 0xb1384bb0bb66b0c9aa8a92a7a91a5ed32922f9a3928cd358a3a6ac730ccd41863d246399a4ea0d25b988bd245f4972e233354f44ecef1608d488c28c90258b54e11c25493acdb3afc9a848a6cad6a8d551d765f9866793aa7))))
(br 113 (br 93 (k 6 10 0x13b48c31e468e8e1546762be6b3f0a99fddc2a5359f97e66dbc2a5359f95e2d59a5f98f472729ea324d99b0f) (k 8 15 0xa92148d5882966a8eabd5a29d7ecf3842c4a55795a5fb549d9c2d1254224cf2955a5ed3f17b9a9b545245414e52154b0c505394ed21538a5578b122c952a58648d356b8a304bcd53929ebe36a9452d6491ac427f3546962d76887f2a57eb51464d44c9aa4ba6d5e12e52abd23708a343c87a42af548af294a94858615ea53556a284e12a57ecd0751519a9c28d54846932a92c52a4d55a4d4a95a891a76a94d51d66a72c7)) (br 93 (k 6 13 0x15151c31c9fd18c7358a6cbb16bf19e91a7e978a8b1d7f7314728b51464a95f92f6756c28c9154497a7ecf384c324a70a6aa8946cd2ce4fb4eb69b2ce51ca993f5b6a97a56d3d2f66e5f986a7) (br 103 (br 95 (k 5 11 0xa526c9f07f28d3727f46cb8a327f161eca64dae6a9) (k 8 15 0xc5ae75151c2a5794f58eb7a3c2a58e4fade2e4710d5579a25f08e478cd344be3b05f5793a549464792e6315e3faae9f4fd375b0d3ad937519164b93a0ec4f1aa9ea8a634955ea709b30ea6278ad318c7a429b29d7a57d3e514d525f414e4a2cd5214dd522a52e29cb2aa53a4ed214e4af153474dd464e541272a398c71544bd947356693724c6b28d8f130a75e9255897256853af48d2bcb930c2beb6538e29b54846aa4c3345162a23a916a94e94624236aa4a3136ad2e59ad7)) (k 7 12 0x6b95ebd294b92fcc30519536754c635ab448992e35cbf34cc79182a57e831ad7328f6726c63cde7e1a28caa4af31ca0a2e5164751adac4ad94a9fa76345372d4c72fd3a02bcd5a25cad4bf30c2ca7121d214dd4a4bb4d4f3d)))))
(br 155
(br 123 (k 7 14 0x17ebb2ac89d2c519565c98618e7b20ca32ad1e224d1464c334d4e65d6c8eaa290a268c89f54eb6a515f50ed21b4a55a6baa2a962fccb31e3263cc74665e5063a89d34a791e2f88b52da25c9765e97e6188f65acc126c7af95f5199a5d8a544d214bd525052d44d259a83d9168323da649513a89452a73528b758cb3c9aad6af8b5ab6a5cd56d2022fd7e3aa9a424d65b3f) (br 93 (k 7 15 0x1cd3b30c80ab667d8cb1e7c5395bb1e4c669974b34c56ec65bd9e58dc256d966692f6accf163a8afc4717c772b6cb638bf5bccd32f3e29d6332f261dccb698a28ff510ff012567f230cdb1ab656ede4767e4854b4fea29e9861fd2f698a8d8c3fdbd9f07) (br 163 (k 3 5 0x4ed6b2ac9ddbd4b) (k 7 15 0x1175152f1592e6568d651a7f2344c6998f1918e51a7f25a8ac448d2569845d2d4869665a76d39e93a5493d51ab6a727e2969cb5546709862475b3269f9ecae96e39a728b2ad8e2b72369c0454a2656d3b0b35cedeb18a358eb61cccd45c8c9dc4d8e1dca98ee45c1c9d8f645cbda665a7ecf))))
(br 145
(br 93
(br 105 (k 5 13 0x2cf5b58c764f9169b09f4dd3c4ed77adaa3431ac679dc56e5ecb0a713c6359eb650ea307) (br 103 (k 6 11 0x32d5b0be3bace4bd3b8397e56cff7b10e2c4b9334d511d3641cbf334ff6d28ea4a8a9294f59e7f5129e5f99683cd4bfa9e2ceb66598f19) (br 99 (k 5 9 0x384b9346386e659a86bf10f5997c355664a97a772ce8aab69787787b2c4ca3a70861588eee3) (k 8 15 0x96c1d4f2de96a9621e13ade9bbdada9ad6c83d45152fc53d36d18d6bfae61519fade9ba18b78fea793e9b13e8797c6bad897a7e4fa9e9b23aa55987f167bda86a7ade9b464bdace4fd6cb7d460e1fd195fb542548b4c93e52ada9aaa212aadd0c9db3e7f14aa927e5eed2caa6d35465aa5fb8c9da9e2b4a52646f25d63538a311d3628d66294b12cd7e0c2e32fc8b66b844d53b4f8be5f99d2fed5936b4972992ee9dac65cd24c38fe4aa8b1d9f9732da8cd8d9759d435bd4b56e5e1375b136cfb8e1ecb))))
(br 105 (k 6 10 0x495495153b276a48b531e9e32e2e5165f15136ad9ae478d509b9aa34b15a96e639970105f4da0e26d4f1ac7741d620814da776718c775c98ecf) (br 102 (k 6 12 0x1469fadcad35c3167f35d46bf1965fb1c2c6ad2fd46b793b22e7e09f5ea7e56a6e1e4ec8322d8ecf21e1c267932a963a966b99652887b2c9f31d6a32cc752d7ee3) (br 99 (k 7 14 0xb3d1d436ad9328cbdac6b314f8a9cc41966cf096344b12d54739966e3226519065994f4fdc6a1871a86832ccaba9e93152ab92e8aa8c25d262f96763ad8e328c4192651d6cb350ef659d43146a19675bb596c5f85f96a56decd5af75b718b1dee027b07325ca796f1589966678b12d4ad62dc68b13a5a9aa354b58a8b57188c9732f6a27198480a2a772e562cb) (br 81 (k 5 11 0x405152c5aab52dcbd1ae54afce112d4fd624993ad10b32d96717e632cd361673b8789b9f916cf) (k 7 15 0x1aa67b8cbd96f7350c4fc9f32d6a5b8a95e8e36899e8b052c8b2c56ad132d3e5fd1e196709ab014565e16ecb2e4bd09639936d5b78d7384d12aecbb188b32d9e38ca3adc3f8d62d5c6cb196cf9fa5c1aacaafeb52e4bd2754e5b9c26586aad4e109b5ab2dc61455e9625995a52a6c39cec8b162528fa5cb2d9f0f))))))
(br 139
(br 151
(br 128 (k 5 12 0xaf1acab2f4b52cc4da864fd4b54b2cbf30ce10b9354bd9a8cb549c2a1b1c4fd5ed7) (k 7 15 0xd30a56698e5aa7430ccd458cb384c33352e1aecd2ccbf30d5e30cb532da653d8f150a516b59a6a5a34c9d14ab531e7ab11636688128586688d31575a54a8aa7f7313661858a6dc712ec32d8875b52d9615f20eb6bfb44d35384bb361c49dc5af644da54d2bb5b52d6318f3fa18cd3444d956a5b4cc7a782f89643b2c50e6a49b1d66f7))
(br 142
(k 6 11 0x15b29450ce16689d639a634d4f3d19a8098e32e6b3f059d3e6a52d35a0865cd67ef70e19f8a327ec79a935a1abae30b332d677b9c739)
(br 150 (k 6 11 0xa943c345796697e58a8c468d19aad446962c714b54eb64b94f136a7d6d5352e7e32cc759bdc345195e962a09c33d1812c5aaac93f2c34b70a6b15) (br 76 (k 0 0 0x0) (br 154 (br 113 (k 6 13 0x2fcb509eaaca75a9966189ead468ab4c366a5d4f0cb9fa9e8b1aa5a91630cbf66865cfd2ef71a2668b56b9665fa8c4a95a68942284a9468c32cdc2c7) (br 138 (k 5 13 0x51ad5aa708d7669a6619974b297632ae6598f5b2b6a8a7b3f0b52a5aa708a13859a6998f4f) (br 128 (k 5 10 0xc334ccba6d2c32e96b356ca694b4f50c6ba867098e5f9973f) (br 123 (k 6 15 0x63d3c65d2d5716f56ebe3690657b5ed0b26a52969715e5fb4a57caf2fe96b794babda44b9465498e61996b30bd694a52d5a2a8d3452d5fa1a9f3f) (k 2 2 0x34d43))))) (k 4 7 0xa6afa5ea82f729aa09aa63b8d3d))))))
(br 137
(k 8 15 0xb519a6ad7d4753c5b9ae67986a319a679aa65bdc334b36a9ae67abcb39c22ae8e1cd7d3869ec71355a8cd35ccf5ed5e1ae6595e4559b4b4b8cd59d4f5185b99f3b4d4ad9574750d8e31c6ace5438786a98f43524b4aaaaf8d1a594ba7cd4a8a6aa2a874728abbab6a6a2a4d59f3b7bc95410b1b294b50cafa873b6a90f31dc22a4b762457d9e59ab73b386b212e59bdc4492ee30af31e9e9d8fecfa095f2ab3b50c70a028a8af334c73459f4f9acb421e63b3cb318e6599e52d34d5386763dcd5404e1a186abdca6b8c9da8ecfa08d5504e196c846691522aab2b6ab9ac4d62acb1c2bececadd1c9db3d8e26ac745856cb6c58f633d012cccd4d8c726ccd45a8f6f09b1fd9e63dec6399b57578b6a8e24ca551d526698ecf22e1f2f)
(br 131
(br 144
(k 6 12 0x334b50c3a3a9c28296a7ed5a3a7a619a6bb1194fd536aae2b2a7a4fcd72ecd5a68d18e85ab54c3a0b8c69a8e5dad6cf)
(br 142
(k 6 11 0x85294b966a749ca7a2869a9a75b6693f6197e10238922b3a7f2f4edaabb09da86af35c87a72ab669666189ca6acd30d76e309aa84715c4d197868a946f4d676cf)
(br 140 (br 105 (k 4 9 0x1354e5415d9a22b59e3867b2f2d29eaa343) (k 6 15 0x15b53d57679c25b97e6b986af58c5b9a30f26a57a1ea314a56d3b17d7a5694f087d1d5558ac2a7cb5515053b4d5aa618d5275354e5c6bb)) (br 135 (k 5 7 0x14719e5b9a7410a0b544db4d762954559547678d33367b2f) (br 151 (k 6 12 0x2f69fb56b65f98651d9abb19b3d0d32eeb69db3c4884eabcd7669625997e6199e26ad530ccf5d86d52d692f6459fd452d5a715) (br 150 (br 154 (k 5 10 0x176d52fcc334c6999f4104b9469cad2e35a99a6999ed1) (br 157 (k 4 6 0x1a3552ca5bd853d56d43) (k 5 15 0x2ed6f2bd4bb6d055f6a8af6b8bb2bd9e2c4d54899a355a34728343))) (k 5 7 0xa7d5c5b97e6bd2c2fca1a5aecd30a2334e2489022fd42334b335cd52fdc33f)))))))
(br 151
(br 173
(br 107
(k 5 10 0x13557c224a72c57a4d59e5cabc33c664b4eab3a3aa919e8ab342d62ad3)
(br 89
(k 6 13 0x1bcb65aaec2a57658c3c5ce6a8c952cb16ac317b1ed3b26a52a4a5b5790f5db3c5a4915db844d4a97b8a6bdd3d5ab44384b9b188351c6725c6f23d864395e566765d88d5769ec7)
(br 83
(k 6 12 0x34cb903b232c898ca96aaece116754d2ebd07f69b0c4f71ebd936b3aa6cb06a9b55f20deea3b442f69b1ed5e1ada6cf)
(br 167
(k 5 9 0x3dccf2ac7b99ed31a655d8d4b17b678ceb197b344cf22ad358c761aa709a65799f7b5daa69b)
(br 161 (k 6 12 0x68dfd9759ccb8c614abb2c547b3a6c878bb2c487b38ec4719a689a6531967099a558bb6185db34f7578bb3dda6a597c5d9a663a966b18e2bcc77ba8e809a683) (br 71 (k 5 7 0x2646997c874ecc3054c55a631a1e2bc5798c6f14dee9b) (br 65 (k 5 7 0x21c61dec4316cd305f3f92e17d5e1aa8aabece59c5f54da69b) (br 53 (k 3 5 0x630ec4dd4d3f08ec7) (br 47 (k 6 10 0x2ecb130cab2f4b90f7274356f669abc4092abb1d857956cd15646b5436b2cd19f84a9225aaed0f19ed3a98970bb67abcc69b) (br 41 (k 5 10 0x5dcfcc754c6884b8debb2bc1db4d376711d4b0c6a9a9797) (br 35 (k 5 10 0xfe33a1e6795369a6c4fcd354d36ab24c16d4d679128aabcc7) (k 6 15 0x872c6cfb1627aa69730c4052e52a2aab157c724c1765c43926cb9a3670c30aebb9f8972ecaf54f2e14166aecc333d5743c6a99eaf04ed3b3a6c6199e9f93f1fd7687aa634cc333c5da1ece3b))))))))))))
(br 161
(br 163 (k 5 8 0x6a97e6698ebb2dea694b7b05f4950f31d7655acd8b) (br 128 (k 4 9 0x13f3dcb509d2d4a99f8a9a6b2ce130c59ad2c7) (br 123 (k 6 15 0xbb3ba940da4c95e41a96f64f68c6354c5d8afa98c6d1a5cc705f21d966198eb31aa1767754cb3528b34f6b29ad346a9029aab33f) (k 4 9 0x135bd8c63b98f6915eb32d34d0bb87a5b3f))))
(br 107 (k 6 11 0x1012d49fb36c5b2632d8bb78a3aa6c69726a2c53f54a8f4b334bd916102a3a6acf4f6a65582a56645a7f012c515a5abc3362ad3) (br 101 (br 103 (k 6 11 0x7f0a5525528ca6af7126598a554c3c59d735eaa63dd86970bf5fd975cd49548feb693b54e3254e6abb) (br 123 (k 6 12 0x9ecd4a914db1a6d190a95b55f0bda6a7aa0c64ee2cd1f730a0d8cb6cfc52d7ee645677af2e7a3152294b313315b9a9662d1557e779708129549549a69a858d6f52ab29ad353d506337f) (br 128 (k 4 7 0x52d3f05fa94b3548a525c5f65d36bb2c6c7) (br 138 (k 7 15 0x2fa9ad8d3b52c4d4a5d08934d4ae55d06465337306d356b24993d9a94adb959294934c96f4fd5341eecb1a769f98eabebc63e8c69aaf970571b499b19635bd57a997d9dd9ca58a2d8d354f44c963534ed4b5d98f8b) (k 4 5 0x294b31a65396b6926b3f))))) (k 8 15 0x6999e45ded3b52c639a22e77b1a2ab19ebb52eda354bd30ccf3466a1769db1cbd30cd17088b2acbb4ec2ed3b639aa9517e32b3087bd8d655a7683176578bb1b4af679c2619a23dca9b3d3b1176355c9daa6b194a558b55db34e134433d15bdb1ea9b4e9e9b05ab557662547588a51ed72599c25e9a267a9c4f5474d91521e57e2c7b1636aa1e69aed7b0a967a028a9773b53d9c2d6e69d89b1fca94ed19276e11c24db3576ab88753d631ab2ee2b3b63855b54cd276c7578cd4fc59952bb53e96bf)))))
(br 142 (k 7 13 0xa196ecd31cad9a67095b52d3b658c726d66bb0d538576699a2a702ad365496f3f4ed961537b57cb734cc73569e53966f709b52c9f94a55d0d9a7094356966286cd354a529d9615aab688ad63b8cadae629ccb9d926cf) (br 146 (k 6 10 0x354b31a7510d152d396a99ae333c26ce1adaee56d679f95167d1c56e86a58a2a875b5de8e26c7f67d644d996b38d332c9ba1a9ea5a8e3868b4d) (k 7 15 0x15b28b471aa639a34f28ea0d0c6399614e4d99669d6d764fcb37ba7a56c6aacc1775b669c6599ab3fa98f74f45ae835b1b47b1aa5b85db54bd2de8265acc6acfe865042ed39adb26891b431eb6a1a5c689aab35dc31dc6598ef3fa385d98e891aa65acd3f9d8504d1a3a6ca706b58a82e34fd7f32d9f2d0d53454e355666789ecec505773f1aaa0a76f71494f4f79db3d961436ad0431cd1a3aa6e1535c721))))))))))
  · exact (br 130
(br 99
(k 6 13 0x2e4af30449d1b4790646e264951d237197db3c13a9ba0c9b97e732ac1527e27a383f95347be9310e6cf3049740ac425c60c4d374aaa225d1ed91f6ad996bb)
(br 93
(br 101 (k 5 9 0x584d5514a2cdc99a6e4665e968b54ce4f5323a98a676721e9bd24a2a5b35) (k 6 15 0x585125dc7b4dce6810c439a369bb624df42c8944b09844d967512c4ad931224ad7d87b525315393f9b9190de4fa6c98abd66d5166c114e4db0ca123626cad285f61dcd9514a39b90b4d51949d66cf))
(br 108 (br 159 (k 5 10 0x12f1fd372dc9d8b99eaa2a3c9d334748ec2c9ba92b3ab67d885275274da171b2b6a7a870f) (br 154 (k 7 15 0x2931b2fadcb52bcc65271378c96f214a3d2e364dd6993dc48da4e237134b527688d1188792d483c123255a37b12321a36f2b74b21636969699391b4dcb928883a12369398493ad28dd0496a6635ca78d8b7a7b3793b045bd4b27a89a16364de4f512ba46ca325d274cda2544221a2dca24225a2691b4792e4425a551188823090325) (k 7 14 0x595615145be5aa2aa28ca168e8a8d2e4a2f6a793e4baccb8ac2a8a94a7a6ecf26ec19392f4ed2d5053d87d7499a364ba1e4951d46537aed9c68b22c0ac2309824f5694954540896a4f7764d6956e8e495454f5374ced6495454b6fa49d435c6b24dd3349c4db2240c954b5310f97a7a9da6e99a164ccd164551166b19290b4ed374be3a1365393ecf2963749))) (br 104 (k 6 12 0x5e53722cb32664f5498da4e8991d4d53144d1946d830b2f259a5c53a8c1b485234a19e9354b545bc9454753130912b2b3c29d2eb1) (br 101 (k 6 13 0x4cc33ea233cc233cfe24e96a3a89b3d6743d12a924e3f92e87c2ca9a92b10a9a172760a66b3a1e9d12743e164e962b5) (br 107 (k 6 10 0x26d5ecf04dabd9e971ac4f55eb385b1b47f4ba7e8915e26ec18da9c27e365253f236939564b28ebc931526168157ac48d93d938b3b3c895dcb35791b4de7e9d24a53a163053f52562b5) (br 97 (k 4 5 0xa922c9718247a8c53966af) (k 7 15 0xb927e4b966af08da3a9f9cd7e5390f49ca4a32899fd364592f15afb20c4d95a54d124f94b1305e8da16a704d409125cacd5e14ea921e3fc4c4dd6d2e5753f0855753f40aa230962af4e9132b4832cc5f91b54c8b4fd3629d372fce652aa546cf13f58ad44494246ca32bd0b0f651aa49bcd54ec1))))))))
(br 154
(br 93
(br 131 (k 4 8 0x28280a6226ca990b54c130ccd) (br 89 (k 5 8 0x3648ca4745304cb3844f99e70cdc4a95e2053670912d5) (k 8 15 0x63a84a32149f0c3294c180a166ca5446ebe27f3d4050b8ea24b9a9e8c8ab25c9f236af4489f25ca925e4fa54ee1aa66a24fa2464bb1c4b912cd13ecf508c32bccf56bec494b54b52197a16938692d4e12b47d1b29894180a048ea24a96a89556e8a0ec954952142e369b12790873b484aa2c979996a1275ba5c4b8e63fa8491a7ca963867a84952425aa949f9b8e12e721183655468a202b2aa24b5129b2d4a96ab2c408b5449524652d475214ed2346d376c94248d1b608fb4ed1b4dd864dd2312e5a47f4dd12d528aa69569d87f9bb0dc242d231f69da6685b54a7cdd96a7)))
(br 103
(br 99 (k 6 11 0x1374c676b5af68dab68f25e8314620c7328e761589627c9756cd68dc4c4b8e60e68f284c35493e4595efb) (br 96 (k 6 12 0x419424fb2ca741c1cccd4f9075194f370ad29ca327cea15a75c684a4b51d309b2b2d1442d21538ee29ca39b96f56e271b) (br 102 (k 6 13 0x25c46cb94d9865f84d1f51ea90a224ed91fe62acae21d444a1461a08a92e6429f13626d7241826a4b1b20512af17d1e8a23ca944091e6c881366e23fa8c3fa6e2a3372a93746d4a22d371a972a1) (br 108 (k 7 11 0x49d194bcd714a5395e51a044ba4e9994625d2728efa8f1214090a56d14538851e5465995a2ccad1e55ed512327d2e39a661e493a355eb932629e9635ca72c713b791393c6c56501529725995a5394737) (br 87 (k 6 10 0x27b214c54112f90a62810615e490c05023cb54bcaa24850345106599254f842906409956914442a3536b9131505734d89b22dae63df65389b2e513908a74fe171b) (k 7 15 0x153354a29aacb1134663653d1393897464f726f2726f1bab8733dc89a329729289a329bc6cda17e8ca271b226d511f373f819512cecdd6d1133126c8dafc30c9b7b9aa8dc65079094b121b2aa31b4fe8a524b3ab71953d0799aa41cd395f9664d94252519135011278d9ab134dc39936a7236bf41d52a3))))))
(br 123
(br 99 (k 5 8 0xab28c56d1260a47132b691a3c3d94655a46bf18223d52cb) (br 106 (k 6 12 0x2b49b27cd12a2809a34d15e5f9965f29b850ad2569b692d28909b42d25ad9174cd2d42d2527cafa1a5c5f9973f13e27ede978cd2b57f23) (br 162 (k 5 11 0x9bd0461545211215397559b4459b04bf24297a3ac3182e11134b982cb) (k 7 15 0x4bd275993e5396ed92fca9384cd12e66952cb052a8da229d82548a727ca31ccc36c8b514ec1658bf27d9b3713f9ba7a998cb197338c919336164862644d3793d4c1672f1dc9f4fd3653d4e9996330c739b847ace2629499a2697202b514ac9942c16589f4dca55a53f53497226c1668c12033f187134cdc2ab))))
(br 128
(br 99 (k 6 12 0x14713f262918f7279ba0d4f15e4f946a78d65bd7b4595b17c974c557132463daf6ada3c89a4e91bec24f3d2254f509722248f5a8972248f2e5520ea3eaa4832855656c7f4fb2c559425193ebf) (br 96 (k 4 7 0x6bc9cc30e69f94632cdccb14e59996ab) (br 101 (k 4 5 0xab12347a8429ea655972a9) (br 84 (k 4 8 0x13349ea65597291a6ed7) (br 90 (k 5 10 0x56db28f13f2cdb2ab4dcbf2b69ba0ec309b49d12d5384a1) (k 7 15 0x955f49727cc22cd316457d53a82d51aaab282428c2b9224c3133ada462e4ab15ed554d37a08ab4dcb2ee46aaa69bcfc8bd355b48c99a9a93a47a546852a5c32a4a52abc44a2efa226ab54d3796b646a956e10b926c7312aaf295b25f986509c2a3))))))
(br 133
(br 101 (k 4 6 0x1fd6a60c9c93952669833311e49e7e97) (br 104 (k 6 10 0x27e99aac9fadcb30bf998a58da4e9f88b59ad46ca8c486fab78a3a9a36cd1279bafa9fade27d334fea6262a4b5ca32fea74fe36c1) (br 106 (k 5 8 0x4943491254cc4411455a662611126ca628115e3f8b35fa7f21) (br 102 (k 5 10 0xeea793644a7c5f1f73f13646d12af26644afc2fe6e7f) (k 7 15 0xa5a4ea7cc55b0ca428fa4a9215353153d1753931308feaf2d254a9a56cb35093d5a4b390ad42249b5a91a4ded249c8dd6ca1da53fa08ada7f411885cd06e249d3f46c569066211bcda2ea1cc4c222d3f3ec0d14c614088dcc53f90b6459824f3d25549466369ba8a9f1194c636a2abd4f6bb04bf)))))
(br 108 (br 153 (k 5 10 0x5353f5256716725d4f1949453d6d4f10653d0c5395efb) (br 163 (k 5 11 0x15192a5a8c98ea4cbc6ba9e7dc9c2cdaaa1adf134dc52a4260a7f1b) (br 183 (k 7 12 0x53ca7c642be266b8af5385559b04bca9ea1a929e98448e969f937938d74dd1330c9ba9e36d124ea7a4646e32a193f2dd279bd0460a6ea1a4a9e9439f92f4ed27a6a47211238da7e9391b5254f2ac53a9e5d24646c4ca227a511883c912b55f4824f6424f68351) (br 83 (br 141 (k 3 4 0x34a90a154b) (br 87 (k 0 0 0x0) (k 5 15 0x2a2309a4a565d654f5b74594f39b0e4bcff4b55c1fe9648eae97))) (k 7 13 0x9725e9ec9d5711f6331c60c6c9ba262cd439e98719c9749cc746f2e2e656cdd4f5248dcf71a64c9f96da5227212ceca2a72731ca1cfef26b14d4fd414849fa4779157519b936a19234c565899fcab87fa58fb9f93f4ed57578cd23c97639a511abeaa25a951d2a82b1a6ecd52e375b))))) (k 6 11 0x11b1168d883ad52f3323653d5346e66c10a9306668dd6c5498660a8c6b97e619312cdaaaf14953e675122e9da0e97a4a998ab4dd8207530e6e17a42c125e365188db5cbf30d5f3d)))))))
(br 142
(br 82
(k 6 11 0x28abb28ab0a0290a7450a32c12a4137915a64260a3250b3cb8ac24f56522542285822936590b345a6e28c8a4da5918089b994a4e4642232a760b6411e4ec2d4326f225b8ab28d3721f458c942d1)
(br 91
(k 6 12 0x5992f6f635794cd0b3dc689833d292909a234468a43a11a290e2483b86ca3dc3dd8e6c9af21346ea75216539767b8d780a54b88f246a32509c22848d808d9285a325)
(br 145
(k 6 12 0x1192a4e15ed432362fcb37b94eb292767836b54c12a5658088d49db349202999254deda53d3793af6406873f2da7da0e9ba4e70901a1c84d1)
(br 172
(k 8 14 0x125143431258da2e9b0d16a9424aa4b271a319145a0ae260942a927e8da2e1a2d549495939334f6865757145cd18c8a1549bc508d1285362a925938d18c861304a1548541a2d5494959393da18d18c8c1285522552524a4aa4e7f50d191a250a6ca91428c93654aac22602609426892746ca9466ee31d1baf98c962710134499d052d2cf69465aaba89b2a5434668a27f334052a5264a812d28ca5ab0895609a226d915a60239)
(br 181
(br 55
(k 5 9 0x87a4ebb177330cb9f96660a0f0108f26ccb369214492e60bdc8ca4ed9)
(br 28
(k 6 13 0x1915a52d46444982c88d94065a8c9a45494496a325711b31eca4292a92a3426f5d5253d2e2b0abb455d480c96d22cd07224ca365019692546a3281)
(br 19
(br 64 (k 6 9 0x316b7a6e8da1480a16baa54689825c55db4a5aa0a33451372f9193ed2e4496683b544b96644942b4a3325) (br 85 (k 4 6 0x1833317e9b966f7364bb) (k 6 15 0x47b2cbb11ec728cb30e114501644d1328521e9a53c9014ce5a516828c942691a2b3a425268242c551fc9b464d257)))
(br 10 (k 6 12 0xbb2a4471551926cd9145494c79f8c72fa1e7524a8d0d731cbeb7a9e20ed50fa95215255789b41e1e2cd075f89518e6b9a26cd1444a6e59c947e166f7404d92ed561b2af2fd8681) (br 64 (k 6 10 0xb7a6e8db2a8520285aea95166839825c55db4a5aa0a33450ca3dd33a090b26d27b49333665a3463210c97224b341caed52d2508f73650b4b8d95991325) (br 70 (k 4 9 0x364bda3270b122ccc73ad948525468a0325) (br 85 (k 4 6 0x3dc9b9ef33404bb136d9) (br 43 (k 5 6 0x34567484a4d0423a86504a1858cb344a14da3269) (br 52 (k 5 15 0x289b220a02b09a2650a43d34a7926680cb4a2d0519284c7) (k 5 9 0xc12e4a12a4509525124e54a33a112e808da448c76096683b8490a9341))))))))))
(br 199 (br 37 (k 7 12 0x26690a028c9a2d525468c94909a3451ee44a664ce024ce42609a37127a9ca5a999f687a0e4e53f4ce3765142516d2494853651a8c899a55a55d4b4d1480c96be2ea92cf490d14a2cb561c48a4a8ba526769466e281) (br 55 (k 7 15 0xb91ee6c9696460299b5499a55251ee6ca9699a8654d1440519345aa404d1929014cd2a4ccd9a2d343dd215bcd9345014cdaa4cd2a92933364a9a2868b5575495452669eb869b8309ce95912bb69465aa4e6ea3464a1b35d59d2142a8b7128ab091e32cbf3ed8e50d724963765) (k 8 14 0x1ee80a66953647b9b299a028cb5525266a19534514945eb648512495459f9756952d235824060f5f090d14a2cb561afe244a9196aa4aa295b24ac2a8b3f15ec141ebe232d52552551460a0f5f018b4a3296a548cd157527f2513899a55a54954527e5f95f5f61e0c4f5251fd27b48ca202e11fd4349e5a495428c89ba1eb3225071333ba5abda373f3188cb547ba669523345293253d850c2c92c9ca94646777272b6b0a92a92a28449972a30a92d2533516d2293255857546a3371))) (k 6 9 0x45d3b484d12de8d96f2e51b5c70a85266809334b519c28f741d01baa549692d49ed249d33267432a6828c93946561b8b54aea922d35d526e325)))))))
(br 146
(br 145
(k 7 13 0x5dd0ca7add190a3588ea449ee5db848da662d4a1a757b4cdee669b2d1137a8a9e276a7dbcc74dd45a686bd45aa50c41a676f2e4c7202b89a39946eca5b4b7696fa1ee809b53370cfca88b14c551385aa515023351e5cd4f2fd8e234b75ca3749)
(br 151
(br 82 (k 6 14 0xb90736c916328d9c88f7644654e9421cd275a9762ac652859a9b14e8997e67afaa2a6e7f26e558a8a6ed92893d4094268c646695ee1) (br 172 (k 6 10 0xcd0e163d9c2c5513669ac293db493b52d9f5d17b19b0f4d9696bd93938af31e322cdc3530a1a68e1598d12859f49) (br 163 (k 6 15 0xbb44d4b16dc3a5a9b921516e689a667da974d1f7af296cf127b99274cdf6b39af3f17d4deba624e19fa975b24f31) (k 7 13 0x5d95e4ca6c4cdec80a63274648094e25d3f7b87ba7e9b49d196c8c4a6dd12632746450a6571be859a63653845753693a337dd99bc1767b8af2eef69b1376d27a809ee8d1ee80a7a98c9d19be93d57531517122258f3dd33406e2405c281))))
(br 169
(br 99 (k 5 10 0x1655c57d1b2809774d51c44d6c89a5c7dcfc9391b312a28ca4ecf) (br 102 (k 6 12 0x14ad9216892b652a74bb33c224a5908a2509a298d3426e4240b544e94a205315d99f711274da865bd6432d76e1) (k 8 15 0x6327e9b49ce11c2b32dc57d2eada7e59b5c93a16cb16244b0c2634758a669e8b1204e12dca5858b12046bcfcb32953a4489b11c58a437d24230a626f5648dd1c27489b8a4298a04a567986af14a61853d0252b3ce130d5ea3040abd663ed1b4d9272be9fa4e85ccd9613ecb70850c2c65a6f2714258c659e33d86bb24298a025756d5a6a28c9622057b21f6d1465da3687c2c9badc90a6f191ae8cc9efa2da8593d8ca4f7dca8d108267879215a25cdf46120493a7e99c04be99e40ac551c49894654927e93a6721089289a351404becc44c49bb5ac69a24e8cd1cbe9748c9bc816a8b750d51644b124e99c06b2d9)))
(br 133 (br 144 (k 6 11 0x6aa8b4b5bd1b4cc4cebf4314a515025ba8699bdca1a370f172b79ab272f62eece35d934b9123354a43d7f2bce12fcd135d665166347) (br 104 (k 5 8 0x398652254a9d21e99a363551ba48b7b8ad44cede9b867beacad926e55a36cd) (br 179 (k 4 8 0xb529ad926ea2ade5161e8d89d3651b1ea035d) (k 7 15 0x14d5949b95d33d0f2fcefb7102a398ca3872285013854a4ece14096eb30d932efa1c35d5296e9f1025c9aa8d9691476aa6f275bcada7aa3a870f46ebba310298836a1e51a8591404e14c6bb9906cd7efa4c6ca384a3df4a1d96bb8f2027096f5151b14270d26d638501529015b98940e14a38b7a68812dd66529137b29253d4356d6b52502524cda396f71)))) (br 157 (k 7 14 0x5353133c44cfb49e9a598a152a362352767a635d1377ba3693a662cef613a5aacaf74cd1b336e2d1127a694a67a6259a3749169335713854a3ed134ce9a44d6626c8d2de8d97699c65276794398c847da365ba4f3f) (br 172 (k 5 7 0x14d3348991b16ec7a3d9c678f72872725b0f1ee57aa313a6d74ad99e598c73569b49) (br 175 (k 6 14 0x44c939455462659d319ba676b1679ba8a4e972a52669badc89a669b98f345715256731d9e151a6c84d15ed714491350cc74b899a6f4d5289bc85675266259d7b526b63ed5b35e7f47) (k 8 15 0x15d4c551515191218c96e56d4b5ed4fb6a4f7d2939515b4b94a598d72ce7ee128ea79472634f52ca3c85498794f9f9f6172639ab4344c6ad2e4e15d546b6c1a96a1bdd271f6b9cfe6e28f6d06b95eb72967f692d34956e674d19e4ea0226ce14654a4cccf2c5015dc9656d01be899bdd3729c63aed015b88dd9d492369ba8680a7f5d17667a634f2369bd6c87a328da6f51a3dc48c8a2a33675755b53efaa4b2a2a2d7b3d3f2baa4d6d31b88b37094353c2ecb91aed5a198e65a9f271b29ebec49eba7d88d5b4b73867eb3cdc5bd45a1b169bab73314f49d4b7bab6a894f67c4e9b6b15b5ae8ea5a6629b0fa190f9f9477d8a1a6290a97478996d5445db863765))))))))
(br 150
(br 139
(k 6 11 0x385825798f6526e6594eb55d427552469497093d8cccc4f6b23550291ac4535238996656d965f8b516713a78d1334c72b693b2e7a344c725632f71022656b20559af96b5f48125d5d8c94b3564ed9)
(br 144
(br 158 (k 4 8 0x10f41d6514b83a7687a8747276a3b8442acb41) (br 182 (k 3 5 0x18951497d94e12cb41) (br 74 (k 5 8 0x9b4649928e9de245268e525197b95f99a034d2be8caf365292d4a2741) (k 7 15 0x2664dd497b9b2d55948510ab51131aabaa8b5f466fa517122249d4069a232afd845da02afcc6ca52682595c265070a32b0a04992a4656aaca5b961595015256bcd145a69c2a09614c4e1b2874a4aba708839d5a9a0961d290a133615e6ca595475068a7d))))
(br 159 (k 5 10 0x13d4c54f2cc97d0d0710131d494dd6a0fbc2d055951d2ad28f751dab27196809ae3869e4068723) (br 174 (k 7 13 0x24e89d04bcdf4b58d93dcb1a096e5360216ea3d0519ca94d51d19c4ab2951594a9f69ba0e36627750e1978d1505313861e5ad7d564b789d94839a2988c713646b6426d9ef7898c1b3cd9293474c64ed5) (br 104 (k 5 8 0x25545354af96e70a8616ef733e2628a4abdcd98c84abdcd951e4f53) (br 169 (br 135 (k 5 6 0x11952460d3c6c9aab30d5538d94d967431824ed9f13) (br 147 (k 4 7 0x30e4aa5e8cbdca08b5bec04a1a9f47) (k 6 15 0x16f6569545a7abeb0ad6abccd4750cbe9c2409652553dac870d94d5a3cbd370c752ca380ab60b544d34972cdee1ef1957c8d26d9f13))) (k 6 13 0x14d3857d4dd2751c23d3793a8e384c787ad46390323102639565a94748eeaca8b7aca5419b7b3dc58aa48d162e150e466c851bc92351e4ed512f70870c8d0facabf45)))))))
(br 106
(br 174 (k 5 9 0x4c52724e90e84909434dd394c64f6b16990a6e9cd1d59226a19c27b94944e36596621f64345) (br 178 (k 7 11 0x83a63213448da473f524afa86859f44668e466d6aca469528eb5afaa0898d4ce150539346325051991db4c4a2e99a624853121f33b59214cf424c5691a319a382e489bda6c8d2a444a823f8514c55246db551466474d) (br 182 (k 6 13 0x15198a6ea4c6c98c4ca99a319293231c28093150519b5931467424c52720268cbefa2ec9ba667ba0317345452029ca873f16267af280d264619a85a274920f3fa3ab34d) (br 186 (k 6 9 0x98c6c98c84aca832324e98931909214c74249d21be93124f49514a4a6280c864624f4929280a63213468e24f495a6b34d) (br 190 (k 7 14 0x2631749ca8a4e8c812464724c501dc9515890170c8c152a8d043920a62309a280921465c26f1274c64268931a4a7e384b1cad1c9cd64a89231ef2f4c70a485312691348d19568989a290c6498c2cfb45) (br 166 (br 172 (k 3 5 0x12344d275a519) (k 8 15 0x83a672143d1349d3146430a024cd31365012891940682465c2202a4c8490c9d3126e909a31924293a729ba3298c5c96112e11448c8a2989bc464df410a93146426d6a8c9a490a4e98a3246682752c4939278ba628c9bc4e51519119b0a922d7022e6d2a2c85311cdac988d18ca4248531464dfa10da418a8a4f414c5198b9a2a2883b64cf44cf74c5014ce42584834ce7e4e45892ae12a49fd0d27a4c8c5864298b6aa4890d25395aa8a29280c8545b48bb24670953213463347)) (k 6 12 0xb8cbd53153506429ca6698a336b12134553ca96ab4b5a48553a091346ee3472268cd64a4ab29fa8323)))))))
(br 162
(k 6 10 0x237392ba85a929fcdc8cccd0f23687a8f3128e52cfb46d37be90f52cfb46eca33ccb858beb3e77212a2a19c32f)
(br 158 (br 90 (br 147 (k 5 9 0xcb5bc65d84598b39bd251b31cd10cb4053a63a6f211c232efa9b98e8d8c746f0b3f) (br 141 (k 5 7 0x42d12d72164eafcfb1690ee929b2b25297e35d0f609b2a7) (k 7 15 0x5bcc70a72ee0e9d9ee1b36b1c2a51be2e23c659769d8599516d10d35410210e5124cdf4a38725b8ebd516e3854a37e940a18e793646c9445d59514742a0a24a08a2a1d48cb31e032118f3916b524cba6a76a0a0235cc331ccd3848d8ba17330d1524cd32cc790a730f21e21e9b57d4318ce1aca6e3850f2e8586b3174df661746f18c8dbe860c3d5150ce14dd4a31e8f2f))) (br 82 (k 7 13 0x5351b6148b93a9897290a37651e444aca46d3baca9a3ce9410260a035959465982e1d299493aeab297226cc142c609fc60b84ca49cb7484e13cdf421ecf3dd9a49d1b5d8ab46d82a10c1a98da4e959ae86952161502c4df5656c985275a5182518594ed654d0494ed95a2304bf70855b049d2ed9719) (br 66 (k 6 12 0x8dc648d8f232d178c8c1565512c64f7d17d5662eb3aa7410d932cd18c9368593350c99a77191065cc6ed6485314bca0c6e8e1b3192e54337ab36513148527beacb75) (br 178 (k 7 15 0x42d3b43e8e2fa9d2e8de80c85394c52f0bb525c285c6c8ba424c559aec64304ab1fcd790a669ca629786f1762e0734e5829d28cbb8c9d44696250ce137887c851b4668e466b250d193848d8bb8cdac5d98e5d10f3dca32ee33472dcea55) (k 5 7 0x689af214c432d8228f49349ae68c9c1447928541408df17))))) (k 6 12 0x1493455345c48772a08f2c2ad25ad472872332d95590c17b9b22de8242cd990a629526e3669244d4990a62a513765a0e4d9b2505ee48616b5)))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · exact use [(115, true), (122, false), (116, true), (117, false), (118, false), (129, true), (95, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 96 = 0 := hmem (96, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, true), (117, false), (118, false), (129, true), (95, false), (89, false)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 90 = 1 := hmem (90, 1) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, true), (117, false), (118, false), (129, false), (132, true), (134, true)] hsym (((closedAll).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 133 = 0 := hmem (133, 0) (by decide)
        simp [hcell]
      · have hcell : c 135 = 0 := hmem (135, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, true), (117, false), (118, false), (129, false), (132, true), (134, false), (94, true)] hsym (((closedAll).2).2).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 95 = 0 := hmem (95, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1.main
