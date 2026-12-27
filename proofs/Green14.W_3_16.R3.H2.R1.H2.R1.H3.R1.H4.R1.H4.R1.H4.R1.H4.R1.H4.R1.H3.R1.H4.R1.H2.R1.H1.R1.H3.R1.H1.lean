import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H3.R1.H1` (p = 112).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1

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
    ClosedState 112 238 (0x880008000000000000000000000000000, 0x402b4000000000000000000000000000) ∧
    ClosedState 112 238 (0x880028000000000000000000000000000, 0x40280000000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 108
(br 134
(br 109
(br 150
(br 133 (k 6 14 0x4c54556539285211aaace45b5099146b9b266260b6a9511aac9ab494a427c6326ca3a5a62958bb6a97a50d4994ae44d84da8c93a5aae93a56a1a8ac5272a2a92aba8ecb) (br 161 (k 6 12 0x14798ac2a8b54172d5b7986212d5a3aa3710ad256e240ac26094262b246498250860b24d598955b0aa36505b314974f8b9b29872918b05) (k 7 15 0xad32c2c72724ea8cdd4e4a9424d99657d274c55a8319653088c645cd450629dcc6595a9315f2b51a5d4ad446ca4fa8c6589b64d5149d0629cbb25ca89aa831cec60bb64d649f5c467d945a9765cc449398a5caf54651cb90aea3b2d872b)))
(br 132 (k 5 9 0x14b20ca1a1abf27484a1943310a5a9ea323a94d0c57d8b5353996c9) (br 138 (k 6 9 0x1364a54d2f56a46cdc42d53ba90bc3ac62b582c927a9c861ca5314f539a1860d0e4e4e49cd0e1719) (br 144 (k 7 12 0x2e64998761cdc2ea60decc561d519bd4c41986c98c1546a626ebca9a98aa353b5c9c5cc9354e6e988a9cdd3d4c6a254d1615a935cc6360d2ca5a330b1472a6b5a8f375cd5f5a937508356a2b5284c1a58c98ea79305932b) (br 162 (k 5 9 0x49d1788a3a5ead430696ad986a1a4f1928493a2f05) (br 165 (br 147 (k 6 12 0x58d5b293434ac50ac33d4c49ea92a9a63ab0bb56e6e9ee1c98a7413eb5b14cb354d15a98e2d4a15c88328c935dd44a9a86c1) (br 130 (k 2 3 0x14344517) (k 6 15 0x15a4ac64a117a5d982c96144ad17534bd475abc0865d8f0e476a245d1d4e98232c9350da242d515dad555))) (k 7 15 0xa72873728e8ba87192568b96345d43446329ba545b54395a9e9ba3355414609aa23aaea9b374a53d4c5435a86199caab325507d50a2298a744a66e989e5433059216a5194f394a44ecf543829394dd3d1639b8b660d0e332722e82882a0ca98bde64c158e873757e4f57058eb6356a6a1c9c2d64e88a2e8d9b92e252a1c9e324dd5f50d3913993a8e9ed4e0b51)))))))
(br 101
(br 165 (k 7 14 0x11a8ec65230a93451a28cf22bc9541c1441a848cabe4fc7732650a7d672bf2b2326294ec658ee65ed6d57d2720ea624f534742a4c6af8ea8ba3427479349422f95c4091a8727d4649c3ad7d1991b24468f2419429312d49e0a23646415233c90650841db451d7c9eab727075286a77b6492699) (br 133 (br 145 (k 3 4 0x14923b45262b29932d) (k 7 15 0x13f51d9546a65291553349561ad495ab6ab841cb4ada3b551475f9f93f4aea62be41aa73f98893a5553a4851ac75f09f96abe8ea5773a3b240a1c198f5f5349327d463c90ea389fb26424a51d6699f19)) (br 145 (k 7 15 0x57c31d425655fb0a433d2d2b1a6f4d2caaaac6b4a7aa6d4cadab2aaa9b2b2325955593d244f64e8ccc4484c99ba63571214f4d78292135e9a49e3a27ccf22d1794a56a4a635124249eb2b29212d63a0a116c834f99f2782d144c64e62a324dd93092a2af98a61aaa187494f60ab2951949932d) (k 6 9 0x1291373349561ad49e9314a850d7cb6d56424dd3d9393d848a34f4af9429ba5672c90cf46aca4f4afcfcacce4c1986b9d1d932d))))
(br 97 (k 8 15 0x3252312d54aa33316a4eace27c9dacc2c2365612f2b11195aec4bc2d439684d4a56b2ee464ad4348d2d5a83b9527117d3712d2766288a12952573d2469b8bf216489556d2350e322d65dccd2d4fd4382b1495a664cd0b96a328295f25cb517d5b5a425656a1cdca1c6499c158a9b095152a348592564c94c89bc84a333652255aa4b5432533382a8448e563d97618b2d2d5199084ae5b2127895a66a1cb44f97a4ec8c96a8691c6422daaa12d52a2f44fa3a0e2855350246622b528546b9) (br 133 (br 100 (k 6 10 0x965f2457a5aa8caf0e651a46bb1313052a3585e9528352498ae29518156469336e27128546ad106d7) (br 103 (k 3 5 0x123284b5464d1) (k 8 15 0x48d1913952543968a4c84cd918cd48e332925aa5d6413f5c98aa32ec93a59294e5458c92750e471d1464d9a2498d75c5954a65aaa9635ce331115a6297212b5d93e831064a9a28b33441a8c5d9265198a799188aae4c535c9694662a4d2e12e9348c6692a4b9726ba0c41a46bb033908975c98aa38c8bb35ccd28d6abd11a2b4a33152e2f4ad5a942990915788d5691e08348d76a98c96a4b8b5498bb2d53650891aeca1628ad2ed8ed5))) (br 145 (k 8 15 0x45d5318f1d0c7c5a8641a344252d5ecac0c6a75e8bd469ac20c955ea643f8cbd4d4b50e564accd314d735a7ccf066a9ca135d927b24214e6be4d7d17c90a5a84e5c84e258a3154b51509bd8832d4b90952e4a7469055096a9f33ea251464cf5298c8c9264d511a64906569a25c98c3157a648f66ab1c5385090ea7adae62d4c91d8d1284d69f93aec4863254a5a20c91121424915e99aad2e5468b0c55e99e2b4a1314d727d7693) (k 7 14 0xacad7631cca30bd51ad4a114b4dd464194226d8ac912196888cb54db98d52f41d51aa8cb69633cbd4a445d3e44521469329497a6aad66e15ad52f5274189f2f446a9c9526ca6a7a90a525eb160a12d4853e9ca93052648290651ca5422a4a5b5e9b9077d64ca12e656e6e4852da5b159333))))))
(br 130
(br 104
(br 101 (k 6 12 0x147464899072925341475230a1a5953a2a529b9b6404bb9d93752d3b54e472715b51e36b5a9651ea623b4b9b94b93a524754f5354b5252991c844ee4f15) (k 8 15 0x475014ecd727e458834655e5a849ee6734fc932e6a583aa34792866e485452f529456aaa4ccc484474cee624e971b14225333524d61d8c52848f234f8bd1ae3ea351d23699a3ca15889bc8d1308f54ccd9ebb03dd4d632f2b3942831074312a41a4d6a20cc55488d2d4a1609471eca1a0ca10a196ca63d8914752631a26c525293a3a9daf54e09f52f069da369309326e83549324f9436326e9fa968d91b9ddcc8dc4d76284a923a54a0248a9d9edb))
(br 101
(br 109 (k 7 14 0x9f47427d1d8ca0244ca364aa449893539421fd6310d3e49d1554d6351850a4ca344d52c51195498a315264a9324e8434d93e46c6f44c5f50946c309f62a024852d2529698a9d50b0451cfa242c91d49ba2694a7b1d628c511e322c6834647531542b5) (br 144 (k 7 15 0xcf5bc9ca535b28296e4da360caddcc41b474713e6382958aa7a932d49c3153e3ba3a45cdd26d1a7253c4fa3a41af7374e7061194f916bdcdd414e4d1c9d474b15551c834766ea2a72a08556be54ce6375308d508a15e64e5485d9fca9a484696a66ce5494de3223b374a58b23) (br 99 (br 88 (k 5 13 0x48d2a8da8abe548e293cf406d528fa931cca728d1a4b51b4a55f3faf693a84256728aa4f19) (br 76 (k 4 6 0x4747d4046f28409886519069f) (br 73 (k 5 15 0x27cc98cd5393a268ba328ea369cd2c4ec675f0a152c8c3154a549bc83) (k 5 8 0x284830a32758a458a72eca34d952a518a144fa26d421828bc8c31d4ca320d3e8d)))) (k 7 15 0x227394a427e36a12469ea829ba3b791394ee3689a8294d9caba6ea391d4de96286472d28e9d93d918a8cf4952a2a12a3614057b27a2c92a4f54280aa4919aec58cd20f0661af662cb09934b4de269dc667208d59ea33d16216261a367b5f14b5844693f3da8a842227d9e92a30c9f50aa452f26c1ae664ad6326268da4661b165a8ac5d27))))
(br 107
(br 144 (k 4 5 0x232c35ccbb0fe8c98b23) (k 6 15 0x2551b0b14ac8c63a8858c8ebe62a3245aec96a46a1ab6c30c644d234991612a39aec5dc8c7b25d1b588b1519366495325a8da332361b1c61a7651a469f186918c58d84991eb12951931576bd))
(br 98
(br 109 (br 144 (k 7 14 0x27e8ba4e94a9ea6a82a3a4c9fa522ee4e8ba9ea0a9ac315b9fa829684dcdd472de4dcfd2756c9fa4e53c1b46232b6ab73f45d4117737b99374b54131d2c8eadaad951334a19b8b0cfe9e53d6da6860cde96a38c94754d52e4e28683530a0a357f1dd26a99871b) (br 141 (k 5 9 0xa9b364058e6196c54d4e61aee63d7c27ca72ee76a1941454c79fa3b730b996d26a1aa74b) (k 7 15 0x14d5041865da8eb1d6e7ea1a2729226a9d44a8c5c4566e9eaa31d11d9ba829dd2ca5b06d1a76506a63989354ec60764dd2d5d5eda354c62e969d8776351826e6e9fd6d8628c51d8d7b23aaca834b296a896e872708ba3b4bc988bd2f0631917b98e628c11876b98c74bb1ad6619412a2a0a531d29727a18528e7013256327e9baee272d))) (br 97 (k 6 10 0x9b44c94a273346c918bb8d75b2ee91aed1b2b64399c5c9689b26f012b6c90599bae6bb2ba66d566626eacd74cd4754d4b64721176bd) (br 77 (k 6 13 0x9fb6a7e96cde425492d68e9663ccc90abe16d53296a9c855f498e6a1a671b28c5285b52c9763aa713) (br 81 (k 5 8 0x115465294dd1722e9f98f3317fa59769dc8c32552aeaa66397b13) (br 93 (k 6 15 0x5845297a499524facec704aa96ad8762f8cd5f16d374988eb24a52f4c789a673f27e46d262cf2d465378994b4f449cde664b51991c5c2f69fdccc752ca5d54a58b337999375354b4b64721) (k 1 1 0xbd))))))
(br 83 (k 8 15 0x404a92864294a2a93ccc142c7a58bd45a76464954f48c98e9ea935513e54a857649c8c2d8a6a18e699906106c722ca8aee93a7c734cd3f5d88349c6c26d92355762035527eaec6480a337962c46952a9a858e20c8b474c911a54aed7b13202a4a7a1946d508a13e93a44d5328d2a193192549ea5a94a4e9d9f489926b99acad88356c53c1a76b9927a993b4a54689a858e48450e7264a3b19192b0b0288cf444592955e8a156caddcc8cabe8d896d7d375ee763fab71318cd1b269dae6a35d8a8a227d27a44ca3bc8ae9c48150687192545da856adb) (k 7 13 0xc12bcb509b20d26398a949e66bb1175dced4328c549335164246e5a8aa3293a6e152bd98f3357d198b91726e86c32a62a52d4658e4e5338bc4c25ac348485334cf325525285cd4b57e771b4dd2115290cb5761134dd2146e357d4b582db))))))
(br 138
(br 140
(br 109 (br 157 (k 7 14 0x4fd471aaa096b5f0b558d7319e1cb1b0ebdb0aa4cdc4d93e4717aa6a826a944a09aa5a96c2d57d588ad256ca409aaa09943aaca40a82a697a6f2ca809aaa088e2f54d378b625b1364c53d8f0e2f4b52c4a74b6e65266e8d14616c33227874dd4e4d941534d562996c911350c93538a723d464f8c1355368097b629a297) (br 161 (k 7 15 0xbd23541334912c4b5574b394dbda92aeab458afaa0a9a9517b5255d56a6d0115a51d064893e2c4c327c47196c680a72202289234d2f4b15053d49d39469294e56ab9282a6a525eb141d4819497a588b12d59ed1) (k 6 13 0x4a53f4f5390cd62b1737306b1987272ce60d7330e7e023a7ece8357e8f1b28c354b196a8aa6a8290a7230cc1a0c931969cd8e7eada370b149506be9486aafa4f6e2a0d7e7eada3713))) (k 7 14 0xa350c6aa83132870b2e619a58a7c9585893037a7d96a39d94d256861ab3b89cfca3a8689d7450c975893e649aa669412c4b2a9aa0b1d2b4910b499064ec20d5a62c2d464a56514e639925acec569af0b5d8314a789906bb18a938d8b931586bd0b131ccf85a3616a5eac57612a5a99ab165b446aa829c85c996c364ca6a82a324e7e4dc55e9f4142c6aa833f89a4f21))
(br 100
(br 94 (k 6 12 0x4c6869398aa709bb166631626bb42c9889da26bb54d4336c96c2d8aa320c4b98e36c6b4cd0b5191b41ab4d7) (br 139 (k 5 7 0xc528c518a362b6c2666dcdd5f62aec28c739da36cb) (br 99 (k 6 11 0x29d0c836da66899135d946a714a589065199ad7286236db418e69986f898afa6e1636c26ebf0b42546ad) (k 8 15 0x619466f196832778725c61a8773162b3d05372a6998c535d8615b0b518c542d764fd4f51d7365857d4146a5440c2c40b162721043cc4bb2c52a448831cc9893b4de26319554c50664d7ba1a6c85821af6791cc854db3c54d934d89733506a71292ca92908714aa8d5a047c4c8328d3623642a544db1a42d746da1ab6022d29691b6d1fc187554a95a9ea63272aa35af254d475ce622e767a4c2d9650d1354c618ad23e1c4265a8ea6290dcc406fa16a5196e76b383f8ee47a94b530cad23d7c50cbe476fa4a6769706591e4dae73f5353d4ed466f131be9299dcdd8adb))))
(br 150
(br 139 (k 4 7 0x12e9328d8b3b23661ccd5f) (br 80 (k 5 10 0x4a4294c5639b436a2c9f87a3fa04a19595358e952538527e93abf7110b57ca1c9d8f49) (br 90 (k 6 11 0x19b0b4f4c32aa5688a5352ad689529d02505312c511c2931205614a511ae93151c62ced1bb8b6cbd) (br 70 (k 7 15 0x51a673b2ab0b50c223554a913264d562a7a3170a56b1c85a864453d63d742c5413058f490b9b089cac692aea22216ad60af4b0aaa8094e163594454d27b414a895d19374f501d68c55e94342d1bcc89f25c992f4a313e58ae4a71414052a5eab71e405414470a50561446ba15b0b13e9cd0e92db) (k 5 9 0xc7102a3524952168b1469e9aa9b13662b0c262aa89362cfd4985a7c4ed8e5e89b5691350d8adb)))))
(br 155 (k 7 15 0x898e6418c549862a86435ec629cd366793f51b6d33266898bd45e76bb04fb6d8a4db0c49cc56da2e68b2c998c549d4361996344c550e26a102d5264fb14636d83cb6d095182b6a51bc81629165891360b6d369981269fa949f2f4a36d936c52858697) (br 90 (br 175 (k 4 8 0x6295a4f53b59e82db0b15db44539866baf517) (k 8 15 0x10b1b64f97a68d5458d419fa6693e444f92a2726f6d90b50d332eda25e92750c90a3468a2f1d13693ab68230c6da6cbb23e6c4a511267318594d4f533938db27caf46d36a18db4cc6d937431430ba0a0c619464d890a629dcfd4158db6971b64fd139095324cc56897a276db30c6dc2c9b0dba9a4327a0e1c908c56d88e99b0b315a23457a09f2ed1d62b6d2145c8598ad1a0df46291185a4ea18909b70b50c90c9e83731636ac9d8f38746db65ea2f69)) (k 6 12 0x4e52924f2118e6892790828d8e2ec936893f0b3175aad09b588c58994690e74b3a2e90df457d2ab390b90d3499a9293a433d))))))
(br 128
(br 106 (k 7 13 0x2268b86695a9ec85176d89ea771b4cd1749e82a10a76d94544c5d98689cf642534a5c85099b8db4f4bb4250b8ea4f1914d4754a2ecc34f93a578832669daed1313d8da328ea264761244e42db5389eb0d0b182db1874d50890a36db4cd1342d5ac90872ecc34fa2eb5) (br 102 (k 7 13 0xc30a5858cb314b9468ad146529528d6d99e444a50975295e909523cb15872d090d345d29a5196ae215e5197254a6f4d5c502aca8428495618a544596b527e18a5ccb53d6d9968999e618db30d1a18adb33cc388c6485852952a72324b49f85ab5b645d86c9) (br 98 (br 142 (k 7 15 0xa39090e9f14750d3721f063a83fd7521a6b6c6da56848b8a9adb4ae5a4c92d4f9214b586970a348496a431321d52132a3484874f8c38b895a6f8345c4b5213f8a74d6db2430d5230d1b21d3e68ad4064ab4b9306ba2c902a6ae2db2a4c796a4f19) (k 8 15 0x48414b8dd0521a695a4ea844dd27a098688c6461a42b50cb648285760c546234a125c73618c34c96a95958a31470b50d330ad5194b4acad3e11a4bd357132450b274113f50d4f4ed92a0c4d0911a2ec9d2a69a3c9322953164a831b193191324eada1f5455b5674688d8c84faa4c129d2f116d8b8d1c8591a508ad64d944998742d4651d5753d1b25d863248d99b434d908a525c5292e9f0dba09464f92e991b7114658f2d)) (br 90 (k 6 10 0x4dcc914b4dd53210cf265532b0ea4c8bb43a7c90c5c5d93ed11ae32d9228d1330d450c94459e6193295958bb4cc51cad3e12a4093ec915a990c3548c34fc76432d) (br 86 (k 7 15 0x21d4d57cafa178565454aba36a1290acf754286909ba4b047f52b2484a4f1918e6090b49d421164fc84951764857265d351a49c5493e8d25e8236d2127c8d25c954c86d9d5492a4c7514515b632d524c8b94f8db27d8523d4352a3463972978e8a32e260a32db2a44384fcc53636c5952798a9adea6db510b98e14d284a54cb0db27c954d8db4854665a95932d) (k 5 11 0x27ea55c82a551a6a2260a951b2d21444cdb22e9388354b2c8f528bb42844d0b52aa4c16bb2519))))))
(br 136
(br 100
(br 101 (k 7 14 0x8b952449f48c9528bcc4a52966d92b465534c5299f95f52c5f90828cc34acac9f186db29685c8461c5e5a1d49f54d2125adbb2852d3f30d274aa272b54d2114e5ab6eaa2c61f69698a772da6b148c8c56da4210ec52953f1d) (br 107 (k 3 5 0x2572d47451c4d0b) (br 98 (br 142 (k 4 5 0x10b44c7710ea6b6c4ac9f51976bd) (br 106 (k 5 8 0x4fa2e90aed0b0e6db1219ba829692b4b62ec313e619b755) (k 7 15 0x30c94a573f0a92f4db1f62661c841365dd457d9ba97330a395a424ad3f48666484bd898bb39921859134d92b45d8653cda94e89ea44115489cc5096dcb427c5ea24959b67353e5a2fb3752c908e6a7cb66630e1293db43a821d1a4ecb5b69092921d3f652568598652e26a991342e422333f48484adb2d6d97b550db4ee5a9989bccd674845f4b5874d))) (k 6 10 0xdb28cbd1134ed335d84e62629aa6956d9473d1aa5e9531528e97b13afa4f3106aa0d734eca36d86697a8ecfe2719))))
(br 140
(br 147 (k 4 8 0xb1b46c192dbcab6db30c689973b) (br 156 (k 4 7 0xdb2f56b2d51465986cd26ea393f59e971d) (k 7 15 0x27b2d32c354c32f67eae86bcb4d58b9a31315145d3157e7ea093f545419b85dcb676db0659071d0cd659732d4a67e09f9fcb4d5544d19dc2caad6c14e65c748e91a58c4e7a4f54d9ba760bd5199e4d93edb4ed132ec2357689b1427db6aea26a718acb96d2c1b661a26c535e2e163476be9eaa2a0ab7135ad3b09544d5b62c2e7f45)))
(br 90 (br 104 (k 4 8 0x4851312149d3985873958c589c74cd) (k 8 15 0x49c8996a2ecb35ca2a626b94e66a541dcfa4d93e4a95247a621674ee5a66d7c59d7996a3aaad4596186659372d5545ed7daf3d19e2a2cba4eaf9f461a3cd70c34f84f93a7d6dde493a2f3196827cdba8933cbcb44c5b667d7e7a4f4db4c47d6a89f25aa0936db216afcc4546969babf3d8eae48ba4226c9385941242a0ccd1354c2569a9e99a4dd3294cad176189e8c396a7c42d4b968a7a69219eaec28d6330d1396aaa4b54b4867b2b25a348e224cea0e246d554d4f6425548a5e50254c75b6c5)) (br 150 (br 98 (br 55 (k 5 9 0x26c9328c99354c336cbd1464d831a9a5ecad868b9b697) (br 50 (k 4 7 0x28c9332c9914695af4c3256db) (k 8 15 0xa330ccb42d132e4a727643a94256268b9b65ed7c27c9908f5db6cbd518cb42d262ee6689d2c294c3266563b92b4f97a14660cadb644d339f8bb30ccb36e2f370bd27c1b5193619b2b42c9b619b69713e5793631cdb399172645da7e662bd86136c336d2e470db6758d5d4d528f3d908da335134851d1650228cc342cdb5e885a97212ce95af6aa14a23dcc9b57c2caee4dcdf0a44c9b30cdb4b94436c5dced0b51926254c745c992f4db8984aa9a4ccacbd45d3f999336191336c9f9aa9b30d2e5b))) (k 6 13 0x13b6bace52af444d6d5299a5e8cd2f4eab91634ed3344d0b30c9759d72d514e6b8b949ca75e84bae5aa9505e94a8d4a9ae65d542f4d55c94f31)) (k 4 7 0x53b6ca326cd12e41519ea9a8ecad8ac3)))))
(br 153
(k 0 0 0x0)
(br 142
(br 140
(br 145
(k 4 8 0xb59caf5090bd27cb12d4cd9ca4ed1)
(br 133
(br 156
(k 5 9 0x15d2a55a8d27497286aba8f651a250db65ead4a499745)
(br 162 (k 2 3 0x6598b3f) (br 148 (k 5 12 0x5d9866696a2d5a2658b9524cb428bdc298b3f44c6598b4f) (br 160 (k 1 1 0xc3) (br 150 (br 164 (k 3 5 0xb3ac481544d5) (br 99 (k 3 4 0x4c54d54543) (br 109 (k 5 15 0x54ad4bd3544c696aeaaa89a7ea6a8e58982ad1728f0b13055a9b314cb) (k 4 5 0x136629964c4812c5533f)))) (k 4 9 0x15515a4e97a3c96ab934489b14cb))))))
(br 161 (br 97 (k 3 7 0x479064593667ae4d7) (br 109 (k 7 15 0x853549e8cab52729bb362393da5ae6ad151539f45e9312454156a0c5567ea8a8a9ca128909e91aa75e99e60a3c6096a9b085b290949daa2348127c9fa52a333c5450e3a91a9b5aae4a594eb992e9ba26c527229e4e8499ed1) (k 4 8 0x1452d52d2a33f0bd1e5266aa2d7b26d6b))) (br 137 (k 6 15 0x54696a4a629bc5c59696a7b1cdb05e9a2cbd7d8d98b129b95f625819e9494c6a24f52dc19311aa62cf579546e2a0cfc5442f4eb4bb284f6969bc5cbd36d3f5a859d374f697655068b39) (k 6 15 0xaa91eb3a628314d8b32d9322c98a4f73162639315398a22eb565a4c15a5894e936da6c27e7e8b98e5547d4c48f26c5aae4cb0b99ea6e96a62c56da8c172234b556a8c4c55a6894e8315a62a4db6bb)))))
(k 6 11 0x30d4b36c569a21726baa262aed1b30d1b2317a568d748d866da5c2a290a7c90b6cbd628cb2f55ac9))
(br 144
(br 140 (br 106 (br 92 (k 4 6 0x5cc96b0c51d869fc2c4f5415dc4d23) (br 83 (k 5 10 0x27eada6edb13e8da4c5e8c7731cc5cd06bb0c9116bbafc4c27d7723) (k 6 15 0x9bb0d0b1772344c27c972c4af2f4cf68cbb49983a58adc6d4bb985d98f7360e161a35d99f5f45c6758da2aab418981a51a3c96abb42e46ad))) (k 7 14 0xa693e61a34bd11b48d92a686b9632330c61b6c91986a317d9193fafc4d7b3d29a324bbaf4b1a385693e6b976bd3254d0b2ab4b935d7a83162cba585cecb4d3374714d49d2e36193655c4296a7ab4a735eca5956b624d729e8aaaaf4b297ab5192c589cb46798629cb935d7ab8861dc56214edb42cd730d92cd)) (k 7 13 0x3242824c97a61a36462b4a559529509872a75f28249d2c974de7ac5534cd0c52e5766492e6db54518b92849b315b649862caee6b582852a38a6e5cb14d761895b159614162972a49868d65c62e26472d))
(br 148
(k 7 15 0xb1302aea8aaaab4d72e4a1a7e4fd13a2a36c516a6286da16659873fa2a4eae95daa93f9eb34a2aaa16355514a13055a50c28eb92b6862c542aa8a326cadb3b6d5d45d6a304b096260a9caaa8a60ab4b95e9612b422a84c162cb430a36aba9fa2ec9335379e8c95ea46a28db32d4348e5b09)
(br 150
(br 140
(br 106
(br 139 (k 2 2 0x2ecc3) (br 164 (k 3 4 0x15115b0b23685d1d4d) (br 159 (k 4 5 0x4ed0b29b4330c2ec9b30ebf13) (br 109 (k 7 15 0x17ab944d6d1023292a2bf4342c98d1d555355a5082e93e831946f136b5285722e50962dc45c94fad15a50cbb4eca5a268dc2c30c73696d63c9774718a56a634db8e8c2855a2b57209598b2a66ada89ab4a128661a26b9316e3990b1dc6be9da1689a3693a9f8f) (k 0 0 0x0)))))
(br 94 (k 6 13 0x9320d1b30cbb0712ba8bd966228aaa4fd17a288d0db45eca7958945594c960ab416aaadc4514c41e55ab16d965899498da9c6da2eae8ad204412c52ab9085a8cbb24c6d9874d58662c5) (br 88 (k 5 8 0x12aad095b8d55450cbb893e6bace8bad412b71568ad8b98f65) (br 64 (k 4 7 0x1b6899968bb2464b149d) (br 178 (k 4 9 0xc508fb88c250982ad64b6d17) (br 100 (k 6 15 0x62ace13ebea9b31184a13055a66b6c0bec2e62ad334c56da9b5d0a1568a1986a88c3715a8a6cc47d62aa45d93e61c5d4915ac7) (k 3 4 0x3145ad85910a351)))))))
(k 6 11 0xad2f4c952c8328457d4e4d9065c8c550b6c2832b62b0c6295a64906cb0a330d5f50e563157aa4c8c246c925d8a0db286c2a0982c546862aecdb32edb17))
(br 152 (k 6 12 0x5062eb292e5ecf411bb293e61af4b517a8bd35412c67b1914d2b51764a46236db1552f6377149caa82d261d0ee2a3d7e7b3f45e32d5) (br 156 (k 4 9 0x5c4911925e861a85552d4d12f69a2c68acd) (k 8 15 0x2841b661a86c52b4bd9e9aac90a1b249f4fcc733407d64b158995cdcbd9e9ab27045d8a5ecf4d564c6c61831cbd3451a50d158a66c8c21495554b55753fb884bdc56259c93b6cc30db68af429b2746db68b9379f97b3d6289da6edb48cd744d0b30c342a1644aa98b6116162b22612449ba4685b469a8d29a61af4aa97ac496ab11634566853b6cbd04756973494fc4f5415367f370cdd0c7358db65cd762e5872748dab19)))))))))))))
(br 128
(br 106
(br 90
(br 104 (k 5 8 0x444852b44862699a368591293089a3b192260aaaa42b3) (br 99 (k 5 9 0x42a6d1124ca708dc648907a999e93a66a844d976ad) (br 89 (br 149 (k 3 6 0x47545485134d541) (k 7 15 0x2369da66585514cc14267059fb227960d751714d9768da764cc99c2cf49fa668daf7132369da27671724c89dcfe2622289164995e60a66d7427b06b39835d5673c9325c8792667a46e275304cd153389cd42e6665d93d4ce3721)) (k 5 8 0x284850f2932ec618af26da65dc5c5894e8da5615aaf4449d6191930d262e48524d769f))))
(br 105
(br 89 (k 7 15 0xdb8aaaf314651d4f4aba8b352df3f49c84a6a90888cc51d27f2149ed60fe4ba8511c58223314960ac1d1c4dd3590b3ef6293154fd21494a1445b75322e27f37a1a4f632925095e22c9b2ee7e292b2a2b375154d4f5354fe43130a9a7f314f527a484e983314852750892d1d2750d5f1b0bd9a551236cda48608ea9d314b93343a90a44ac497888bd9127f509254853509d4d9763a91d5f33) (br 109 (k 6 12 0x9308d9093a66992628c18da846693ac3121ab848c849d3351b5089127515224b149ab424d5abb10a46ccd50a22b9) (br 139 (k 6 14 0x8357a22b90378ce811cc8357ab42052e61936a10f61926092c44cb15095acf1724e8e6432266b4d89b4186b4389b25d8627f4b50c9fc6c90a369fdec73579dc50ca1a269b5c9865d95a8b) (br 68 (k 0 0 0x0) (k 7 15 0x3055124e89a33454cc8ea6293a4b090af46502649824c96226c9716733502af0329b49118502935682555e3f91e4992ead192499869b12a9e99ab1304ee30c9715a46a3a668791948d4a97b06d65368953babd7219a46abc9319ac12c4668ad154f28150c844853f27582a699a2429b25c85445722e49d6197624c66a855a8b)))))
(br 100
(k 7 13 0x99a7d2b4849531c29d8313095a377339937454a4c84c19990613662c849d30626bb0c710b214d98266c2c5d8af8da1210647942af1de422bc9b2e4a1446562b4bb63b0c31cc36693712e4f9362dced4921498c462a609490fe60a845ca164205b538e64d9773b21612db)
(br 130 (br 109 (k 6 12 0x8aaa260cc44299a60c649ba7b1d0c1336d28cc9414e48b354b1225095ac5166c12ee76304cd92c6c4fd575354752545a98bb516965263692a6321) (k 8 15 0x33cc7090daea29398a3052121488a4ca131d494d85954990cfd4113662ccc5095ea0c9d3d8d9734f4284934f63693cce86282a2aa246b443693ac1334b698aa888d1fcc5b9a4f339dacc515269e93d58d2757a92234a898a93cdc93d2ca4ae6a596ca499483998999454cc6096e7eb322a608c146b4499c5caea924aa2e6099676bb0454c151632b345e6e9d9155154b9888a982c550e6615f59cec48982d14f4c7476371304dcce224cd1b8b859ccc26e66d1c6e924cd13638ab95ea4cce42c3)) (br 140 (br 133 (k 5 10 0x4d422641b074b46c61d1e7a9289ac4ca4e0e7f21) (br 137 (k 7 13 0x9dace925edb65067f1530453d3b0a1bdcfcc78acd453e6a2b5739fa7a26e2dcd6774552c60c74a5a9e534b9d7caad667e15b453353d9b849dccbea7b6535a9eafb819ac84a6a8a9eaca167c3945afacc66a8adb346771b) (br 97 (k 5 9 0x28ea4c850922a2b357514db9aa7a93d0c93a431b) (br 93 (k 6 15 0x115afb26cd93549ee6c1ac61631549e6e2ae369e526151425b64aacc3c9b64ae4d3d2d893544c132cec35d274b036d1a90dcc662cc8ea5c6c4963683) (k 6 11 0x142638c7568ad66921334a158866a84d16086326d72db27a4fd271735267eb2a7b218d8a2b353f2c49fd9d3d1593cb448dac6a2aa2304cd9f897534cd848b4c54cd545094fcf250b6e76b3))))) (k 7 14 0x8d93589987151124cd14b5935524a4a9a9aa856544656a19279d8b1a8511424284b9a898a93ccd436189a98b214cc9ac5626304cd292958bdd6cc54ad43212434b243450b36093661879215694458b156d97737))))))
(br 102
(br 82
(br 100
(k 5 12 0x2ac7fa488a368474ad0c8f09525d863d90655a844a8774eca16da9ca9146d7)
(br 130 (k 7 15 0x24296d2579304792432919653942688f2125c4accc32d51266450e1496d2673510a4ae696a36362ce76252b345e260892751ab32b4c76d9875f0ab4ed53598a7285b62362e6889dacc8136cd138d0c276a1ccd6655896accc76d9fc272b3a9a5268a7e90c9c63a52c50638d32d067d2636459dc3f85a58cec9dc4467abd6622c8328eb359d96438db32d8aa9) (br 155 (k 6 14 0x2564ad6b14ea39ec7149d424ad6a9da8699acc1fca730733599099d946a1aac4aea29395289a86568a162b0c3ca7244a5262952db) (br 150 (br 90 (k 3 5 0x9c91254cad21) (br 85 (k 4 8 0xfe51ce4909b729424791914e56665aa4c1) (br 75 (k 3 4 0x106db28cc3) (br 65 (k 4 8 0x4499e3faccd729cc3112538fea1) (k 7 15 0xc70e6859fc84912548a37306e95854cad0b90859caca742cfe30d8f5f1474b084a2566659b63882cacd0233d096198a609395c54929329445425b18a5392a6b8c35099452d099095228d339f98e6f0c563850b6d2b31d0b3fa6679))))) (k 5 9 0x8934672bc8f3651131d11b8ba43290a965a1650ca34cd574b)))))
(br 97
(br 101
(k 5 9 0x216939112c50995cb446ca36d9662c55990a4e8bc64adaae4e6a68ba4f05)
(br 98
(k 6 12 0x4668a4a6669b93342e5b211372d52934d5599882cce26a1a3717109508b12a4a396a22db2be5352d5096b2b)
(br 86
(br 87 (k 4 8 0x25245a3a82c84b345c5ab1b2b) (br 80 (k 6 10 0x69d1455494155154593a47ac44a68a9296aaca2a8124b4d24a96a2ac9149486320d6831749f28c8b54a4f05) (br 150 (br 52 (k 3 6 0xa3abec9534b2ca505) (k 6 15 0x50d331dc23347514778da6685c848291655d242198e58b6c63a1258a9b2b23a326caa6a5282962150db3798e84962230c963a9a82aee58a123112a3f)) (k 4 7 0x36d0b1a68c893c55924e51d485374ce0b49))))
(br 74 (k 5 8 0x234815646916a8cc441a4513088d465274552d8886b0e44d15d92a1) (br 71 (k 5 7 0x8caae691dd11086af22e4593e234b128db64b656a1) (br 68 (k 6 13 0x58cad1b2d15e93a5b0516ba19b68dc649695eb512926694b264a3267a968c9328d33252d196ca4a4812c68a145178a8b15a91924296a52a949e0aa1) (br 65 (k 5 10 0xc8a725aaa4910959accf928814468a4cc909ac4d15c9d33e0a2428d54cd38a96aa1) (br 80 (br 75 (k 4 6 0xc72a47b0531dda68ca16b1) (k 7 15 0x28a96a2a9286db4eca49652a692d4562246543242a949e0a8b3249f11321635a27214ad1646d2144d3345c9bd4d2b5984e8d7054955222c7728db61ad3e8d14daa9370f32d9292d4a555152d3a2890b4e2a5aa04494b5456224654349c35aa60a0ca92a2a379ac612751a91)) (k 5 9 0x4cc4b93a4fcb44593a4b93e48c149b96ba18f651db68dc6431d2196a6695a22ab122b5)))))))))
(br 100
(k 8 14 0x96a6ea9a2e90a674b4ed2b0a72b4a16393e2e4a1908ad286570b17349c712a43f8e254cad06284af4b4428ea4a96b2ba1871284a95192b9d85092a9eaa4939532b9982b4a12065aafcac999465095f210d72868699946c72a616ab04faa4b12765a3b8a9234b152d1588896a4ab10e68992ec10feab11b92946a98caa1a26a9508752f623aa4ab3052a12b4ee5aa1a2a909fc8ea4a8ac645193f0b13a4a93e8d5c88e98c50a77190e64f94e519430b04727e5a1fa7628d42a956b6c3588e3e956508af28d0b284b5548a96b9722b43b8ad968c150c852a14257d2c5b46c4092a8eaae2e1472509752eae36a425094328546ad10a50b0450ac41a542ab14b50d0b5192d2851155ae5b6d3)
(br 109
(br 130
(br 99 (k 4 6 0x28d56a1226a70a354ab4c5) (k 7 15 0x9ba5a9482151b3f8d939475254dea64e4a15cc4e94254cb6861478da6e28d69929459692d3fa3425b8329c7f46e2553057468aa3fa869f9dacc3992e5583f93a449423695290a349da36ab5989f21cab65888accd332c87196ab68b0431aee8eaa6252851032d698a10d32d4eccb548871d51d8c851942a94fab42f7199da5244492a52a19fa2a252a132e4227ea3a876955ca34865ac5))
(br 105
(br 136 (k 4 8 0xa1589465595359cfca2ce515) (br 142 (k 5 9 0x42455d739fa368517216254a8d8a4fd6128a9fd0d1b59cb44a5025695654982589a349) (br 166 (k 5 8 0x102519563dd950b03facd42429a22cc953b98a8d) (br 70 (k 3 4 0x156a14b485) (br 64 (k 4 6 0x2368594646d0b94cb515) (br 58 (k 3 4 0x42d5d1509d22d632d) (k 6 15 0x1423da1745315252ae96a9211655a8492a152db292531515c49454b455554c5456fa145215424498a68a5c2152ead22c9690a3ba8ca92aee2b108dc95453142a98a69525152156359)))))))
(br 140 (k 7 12 0xa3a772d4f525276aaa9232d494ee8a29254ac65b290799699627eb8abb2d4ee52751454f515589373ad654d26e5252d342a11dc9bd64a4ab3771423b996a4a5b8942e9a8d062966a9304a3ae25198eb4ae65a65863ad32d32d2584c7457e7e4b5899dab61073f85945a593b166aed167311) (br 155 (k 6 12 0x88ab2a692da1a342ccc12b52e5592950aa42228d5645550d665395654983511292a52e3c846a8d431cd42c5) (br 150 (br 70 (k 6 13 0x242b9204a92123c952858951d48545569485722e58b4d152314792a69b7d0b91e69b652428eac453ed2a5aae51a8b11) (k 6 15 0xa311158a3acc8a1ac6ca4facc7d02bacd623da3c952b41ec54a8c62952b358a9c859522e8a314cc11ccb3889494469a31451d0c94c2d62a11428311d5485cc751b53454ca686476a2ab)) (k 3 6 0x1468d4451b47543))))))
(br 103
(k 7 15 0x94a8464cb9a4b2d598c6a1aac8896294ad45a956a328651d2c31d2ba18293539ca8692a4f054eca4a432d29290c65671b2429598e2933745d5346d3b16b2b59895acd5b41c4c2d5464192d45aaa8cc2c5088d956b3166ad256922b4c509ea9a842851e772548b24e12b2d2bc91285538da26b39091b11a4ad2c7f22c458a659a8ca5aae2ed3)
(br 79
(br 101 (k 6 12 0x13b4ad5646d66535114a6263c88d217114a5072d0b196966a11461473b5997352cb14451d4a6271954c93946ad966496a62cca39d92d4a62705) (br 133 (k 5 11 0x9725b432274b15f5564d5308350c95a5290b1e9fcce5aaa97344632ab0ab4657225cab2d55aa3) (k 7 15 0x1aca710a4311a3594e5318c734cc15d75a3882a6e8d236c549e664b449e0a8ca5b1ba1882c6ea6b308d3152782a5a23293b1e96ace373b2224448d54c83156a9c764e2d58a548c52a54314d4696a55c7458567112c65a4cd43a592d8dcac464f64b58f9d8a78d8c595c4c57a8e9694e95a2c9d8459fc572773365e26286972d54b95956a3)))
(br 70
(k 8 14 0x4595ea98e6cb1424e9a254842b44892e468b5d2e57b4c8b91e6b92b29d1607d37b2d52a322e5ed839f97b5aea61a77ba19374b6765aca490a50c152d10a969433b998854ec82a85194b63622e29e5b3b46c3ba8e3f94f53658b2a232d28656b322e689491a4a14b44735c8f2224295149e76508a1aa96a5353b2c5294465b335988b2a46b23c9535c8891e508feb30a6cce22d169854cfd5b10631b4417c8769946adc5d3b0fe6b9a6b36584fd965094e4a917213461616651a67275448eaca5896588cb45990696a875f0858896294ad4a194699d2e56ab)
(br 67
(k 7 15 0x9742da2548b945b4d2b23ca72169da56a31175194e48516959a2cb2168da66c793f5153950d3b42c85ccda21a69da6641b44888feb928552345114a8761a25c9424ab4c205a651b2e2e34d3b46ca329d161471d12a54cb656ab)
(br 64 (br 85 (k 7 15 0xb356d4b46ccb24e3aab63fa969d99695d95891a632e0a7b18959ab69d99695acb111339392b32cfe48515555054b48b1213fa36b3345a62cca335d52b10d342a969695e888a3658969fc32e5a712a4b51533795c7412ac72532196a9648495345a70b) (br 105 (k 6 15 0x5c9432145ca907b3b8fe9683d8f2771fd22549125092e4b636b309759a2c245163fb2ca59960d66f45a16a31424b93a68952af) (k 5 10 0x1124792249d42b320aa3054c6c4b2772b22d6685a5c2848b25d3b59a5657cdcb5))) (br 88 (br 89 (k 7 12 0xc549d430df1b0df332369724e8da6646e86a112da1a36ab1a28b93b55c9789a860f35f1bc3791eab25e371913354e0a509164ce864b9569dcdc286662144ccee911227f13a6fb584b0feb7d4d13458a3a7f5349d962de24666771bca9a5e362667f2669746d56d31431453b12e5a4b55650d432b) (br 105 (br 104 (k 5 15 0xb91dcf652cd6c5953ad9498da5c7d2b425aa62ba241ed2e44aa4cb12e4e8fe8b12e3e916ab) (k 5 8 0x3d996a30f635a5c7f11728d42559215c9535ad134a48ba5282c85968b08b2ac44abd962bd8aa9)) (k 6 8 0x6b539729718e9295e95a84458c72a4b585a56a31424e9223f919458a12d546cb0d1a1a66518a31cd1632d52ab))) (k 7 15 0x12d215654941725acad21254a931e5a0d296cae9231ca934cb3214a728d961accb2755f1d1969da5a2569092a5498f2d09d6891660952af146cb8e9d44f71219a5aa5933ada7665a56b28a113a4b94e5090a45cacc7346164acd319669d2e3b111a6658939a425a4f1b34ccbc48b334ccbbb868b4d3b32eca4b4af32e3b05)))))))))))
(br 104
(br 130 (br 153 (k 7 14 0xb129cc716a17479214b51925aa6e7d2764de4a526a28d4f95a23562bb18e588835dc6c2768d314b52d92e9b9065253b52962b31829faa28d88d504b16052648515a48c18895eab2225788aa436d2d495125b6a34abab562215152d592d3) (br 144 (k 6 11 0x2c54926ac1927325a649d61a9a92302aab2e8e524c92be7f4b4dc55e6ea4a52b58b2aa6935267e5ce2e2e662cdcd32933fa5b6c57cc5a3a9e54c599a62dd2477214629a659abe7e2be4b1b) (k 8 15 0xc132436d6994a2e9ad0c15288b6e4a8bd4d4b092d6db6bb0aeaa456ad64a2d54594ceca6aba18258c65599a8c58ec4c515416584f91b45246922155d60457683510ad2c50a2ad76634a52b4bb48d145b55d29682a8a8a54632b513e6daba2368aa9aa223632c19d8cb5263a2825769b736052951ccb169605825acee4b1b0a0abeacaa693126abb9b0205b468fa56a7cb12ba56aae764a54113eb995ab184696a3ea6e9f2b5673b5d8afaa6add14b38d654e8b4b4a4a9aab352a69a8faae95b3b65845d2d5b50c4695a8e8f24756ab1325a7272a6a08ad50632af9b9a89a36294158979277192869d93bb694355d3ba6d266a50d61064ac73b5d99669d7469a869a9f4a2a6aad9391b2bcbb6056554d5732e3a2ccc53245754d2b67641aeca494d2b6328ec4e6f15))) (br 138 (k 7 13 0x2cd332664ed5b50d33a0aac58a4257e2662ad48da6e8ea426793b4cd135d8529a4af44556277274851365b242d48333cc98984d53f132c56655a86534c98d9216589aa8258992ad315b719057a74c52b48b22457a55621af5f45c5da1d261264e90a4a98ab14c8b12b43092695485562ec8952565445b6d3) (br 142 (br 90 (k 6 13 0x4a6169313f34d6b88aacb3216bb15e59caca5962cb16313227450aab2cbba5a1689a6e95c8424ee6484a2ac5971b) (k 7 15 0x2869da5aac145b995e88a929d55d044e93222292a752142562d328aa8a1293c642764ac92922ad1932596888c126e64c84abc255a8d0ee4995e24caf4453a9509349e3257893152b12ecb3264af698af64a22c504dd262be874b5055642592a5)) (k 8 15 0x4850916650565445b667963451198993790a6695a364851b4dd412c566972aeb2a2210a4396657d15212a562d33249496223254a531311388926bb2cc3e83ea1d025691124d1a2971132cba4a9332be42ab10e4a9432cd4189a42cf15f4de2652d3790a9452a7234c7946854a527dbe8a2ada3e94b39464794eac66ab5085d9e322c4ab699929b8d324c772bd1e0b136e771934c912bd661414a4af8dab62357685c642b562d3109485b68da16999a6c96290b34cc919295175b68aaa2865a23451551ab1193215a865b241263988ecb58a42b54dd4b25))))
(br 100
(br 130
(br 99 (k 6 10 0x1368cc4d1b106398735594624f3361894c852d6d8a94a51989a8426cbb89aa654d136d8a18da9cd7) (br 109 (br 144 (k 4 6 0x98a8cd326e9fd4c5098a65d6c69986a9a7f1b) (br 141 (k 5 9 0x22a96e342a596a19a632d8a32d5a2b4bb42da454e777b) (br 138 (k 4 5 0x2eca525a9dab4518b688a9ccb) (k 6 15 0xa12148890b69574c127ea1a7634c569965085e2b94a32f2eb79775767c4b9864e93e4d996539776989a4b2d)))) (k 7 15 0x1432d2bdc6d3313b54851902a74cd362a49b4aab64189694d475528cc4c1658aa890a4d963335d9564ccb51b48144c9516abb8d81ed5ec569cfc5d9566985aab4274792d6a2aeb166634d3b8a99623b3d50c4d9965dcec5098b338dc5c2a5275098a15f4b2669b2acc535d5b698d7526a60a949cab5695b62ccd8604fd1e97314b55b4a5962bd492be59e8e99b1e52d3f2d2664fca48eae6a997669cfe3721)))
(br 138
(br 109 (k 7 12 0x12d5248d2751127627c9d1d65a888238b247a550a0fe9d468954854ab90638d2a4d0d1b9686d28e76287574b45a492369473b3b8ab92438a324f9b4c712da1a8c47c850aad0eea1a620a534e241df128d13ee9d0492a6e8dd4c46ac676162a0ced1b50ca18fe51a7e5a26498ced5b88b144c536568a362a32cb) (br 144 (k 5 9 0x4655f9faa654e6254e6f1332c9388157937aba9333) (br 99 (k 5 7 0x2924f65b432ec5093d59e5a4f4bb359631b17b4d8a3a1a3313) (k 7 15 0x4db4d3b32c32ca19f9511473fcc8a3c78a344ef628d3346cb2aa313c291b50c536e63790651c4ece4f52d2d4adb893d59ca3ae91328cc3a9899cfc9da4a7c55946146af2674955c5dcee2e810a315962ccd7655a362771b0a350b4e2e95))))
(br 98
(br 150 (br 109 (k 8 15 0x1430a6aa3114251d9594b8592953c9fa19194ed371972b42c95d0f3e51d375550b10e21d1e3ba7c9da16cbe1a8c30d6328f0e69cb3a7f4f2bb6527cd251d4330f5d2994d545552c651cdd3b51ca3c2c4fd0ee228cd350cff69276a6aa2a5a8628684a168c9b49da9b699f93752d43b8e34a194352ee2c7b0a17665937135ad3b50e7e50ebb5718626ea7d7d295362616ba7d35478d9474c61614ab0a9b6527d4f34e9721) (k 8 15 0x216cba8c89a96bb32c4cd695d84aad56989913858c61644ee2685a554616a95618a6a6eafa96bb12a89962c33699612a58b0d4b32cee30c9b32d032b042aec9b89a8669a1644ca3658b5a5861ad461a7ccb9593352c5a93e65caebaa91424c5a91f56dba8ae4cf1e1466189a794248ead4a68c45c99e3f212a12152a42cee23ab513f89a66a5d3c509463f90acb5494b44c15b4d27adb331330b2169bca53f21)) (k 8 15 0x2a4812fa952a223612db45c4ceda56c8484a964a53790a4e0fe9faa5272d44fd5309262a3ab294ac3216589faa4812128d96b174855e152c2cfc9536e231d16d90833d2957d37429294c59657c863a13e3692b215ad944fd3e4fd524ed375451b6da2e4dd33909212435727e5a92984a4e51d2990b2c90abe3b5d22e8484ee4b092ba8ec6db627e3ba4e94a6e57c74a190d54a892b5451b92a66214772bc95ab699c96434d))
(br 142
(br 86 (k 7 13 0xd4cc42fa3c9695e98e4c55abf67196578a1aaece55ccb2fdd463893ace851fcab908698cc5f60d9426cd342aae6595eb5127ab8d28495724e8db0a89b1c69cfc49d463f96b2b217219692d30485262bee1565a4a5436cdaa488f59cab1fe424a92d25490a5b49608cb84a94b28ee57aae93a1325) (k 8 15 0xcb13647e14b919631d4f5525693a160fecb5ccc78dc941b5535245556735f06a6a5321136a18fe5cc5d3e30b2d544c5a6e98c844da16cb196a76d890cb5110ee88a9cd76385d95651906cb0a365a6c8f4dd52a521230a42aeb2d24f114e9ae424c11dc9d4454e952426393e4fd4b49eae1a6858ef214fc469363bcae5a2632b31cd78889f274cf5781572b4853f9696c772bd4e44c5391a1947d54c852b24220d523bc5d96b5))
(br 90
(br 158 (k 6 13 0x2bd3e63ae42a49531cfa4ed336bea44a98e5490465a7699db49ba948983e91a2352ab91b457ab47732e56256a70facb294d7548a5d7d651534727d29909331ec999cc8358d1315ac32ed8f2d) (br 170 (k 4 7 0x14e9f2555325a42a22c745ccb) (br 150 (k 7 15 0x42d1309b2352a2554b2ca2616caf5385ca54c336913254af568c33b8ab214af29d0265cac89a9617da9baa4a9597552ee232c8f21c9535ece1972baeaa452d4f4debe4959527e4fdd4572968e4dd4794c845589b85a26484b16191329d76c7) (k 4 6 0x2229da5495a2ea313a46ac48590a6595f21))))
(br 158 (k 7 13 0x12123699a772d4dc93aa741042d955732ca19089dae294aa6ba2b294d74954e8c7848848d245234b8afad2b2aa09d442946ab84d9468548479639314fd942a47998849274b94296520941594d284a5428d8e2166d6d92aa52568da669dc965aad) (br 86 (br 166 (k 6 11 0x95a66b4a3321275090d2a089f23541429214fd2b31c9fb288d34c9b1b669c6d21424caacb194a92b4ed3392894d0d4b2d) (br 174 (k 6 15 0x484cb53ceb751b64f9374c643651414eda16557159662209728486b1f82f94f3add5b5594d25950a951965793749d3fb284ae426dacf4753d3f96963216a34ce7725) (k 7 12 0x28e57aae9dcc4a3a6e4ea129dd654128294a7608b75ca91a0cbbadc5955f5413a851b1c51b6ca3a52b8c854a15f959279fd04b887959e82afd252a36c99cfd2b4864b2d095cde42b491323244cc1496ae33f19518c3c4d25b4b6cb3a4eaba96a7b0a49d259fb1c5051352d8eb4cac8da5651d5752e1694c865b65))) (k 6 10 0x424a913b4cd41c6a356d21299a434d2768598e998c74ce569f94729a9f952b6cad3342e432d11731d332c9529d))))))))
(br 92
(br 98 (br 105 (k 7 11 0x26c9aaa490d4c8dc5cb309b4a92d46ccb59915604914262eb109558a644548d27542349219683bcd51d4b552889118bb0c4d49ad2d1b4284866b4d2757d508b12168d91c44d36588b151d944d9766194351d3e5a26f2d88a2adb) (br 90 (k 6 9 0x8ac4c89a42b342c44e2250aec8a90b3a8baa3125969965091588b0c2cca396a223b94228d869911589a428599643a96cf) (br 80 (k 6 12 0x2434d24246c541e4995d96227c1bca6db0a727db67b10e57887ddb0ecb13e639526da6e2618e4db6e861b6959364faec97618990996dac5472d1116190e0dec31dd1a9d) (k 7 15 0x11d42ccb1353aa82408348a240cb63adb25a65b0c96a3ab125a485152ae999475b6432dcd915545272572dbe89da3689ac661cb70e50cc306dc6aae9994d90cb6e629a90a5258cb6d236cb130c29c9b14abb30eca65a9f2daf90914f594cb6d8cb69e561e52a424954fcb68228699cb69644d2b25adb11318d3e52a66bb30e6e8d12d8592d504b12651946d663d92d2c4874d92d4458697)))) (k 7 12 0xd32ac971339aa346190e6795644d2146861957354c91321e52b50c332cab5aa942d32d4687530ccb6992e55865a22c333cab5a8db4e92125cab2d54b1d065b4d1956a5a5a861a672d52c9488889a426dcd51d4466e14346d1a63956db1339a899cd54b13968659a66da77355963315))
(br 90
(br 98 (br 88 (k 7 13 0x25b294644d529505253723ec16da28b3f4ad1b12642c863a10b9a9dc4991f6709b5ad0b699973f4ae5aa9082aa6da4ca328e929465031711a4b51d5489acb51747632952268590b51a7c1f6168d83ea4d96c7) (br 97 (k 6 12 0x1374cd15898f282896a65194a967352668aa528cc5c8992b2b15296a3a4682ed0b9acb4cb285328caca4b53794894ccccb46e0b21) (k 7 15 0x34c9091769d2d434ed1b4ad0b152cb2424a952b303e9d5414a51141552a3046d27138ca1621d295d936308e2137134ac8da56b342c59608ad2ed4251882c4d1b20a40aec445054da4ca354a7c4ed1b499966396617c875192d44485226b346d0b08726e26598e6bb1aea32853e99))) (k 7 12 0xd34990e57b2ca12b44750b4d849a6cad6199e414c355893085a4d56cb30cd758b1c4685694223c4d369589b52e1626c96a8586444c32bd569f1624ca568599e2b4a1618a169a5413b054f91346d2b30d213a9392247913665c84954691325a8ca531b2273b32d26136c34c91d4d533126889969da6661c1556b3))
(br 98
(br 105
(br 109 (br 150 (k 6 10 0x11346c28d528ca528493f52d0b46c8f9123ab4a52185692345895acf8991d42519a595d8dd3c8c8b1484a13065250e136514f4fe265763673) (k 7 15 0xcf234b111d5491a5d89fa42a9519625f040974bb28cb12fb4e398ec8b9325693a519dc59a4a12694b05519fa42126b12ecb384d9498a2e899299291784a963b86b1de435724248952b49822433550499a6aaabe93a46a4a8da12a102a52992a7454c754d4567f11)) (k 8 12 0x28485af62be42486a6a9121549829515a4a952204952a41b57947172a6b322a8e95a968775ed671264bd4d3f4a83ecd5051459fc7426596578fb2121665a264967eb394f32e432d5496b25a9b46ca9a36cb5996542484a2a4251b6d08532cbe484ea0ee40966cbc9a4b1d11b32cee45502ad8bac4849675ec632669b9de42256baa99292172d49d0909728e5a46d26bd95e50c84ab94288a375354888acaa1a269b62d1b2ee2ec3))
(br 130
(br 84
(br 80 (k 4 8 0xad1b52108e658934f9872d2749693aca95491) (br 75 (k 4 6 0x15f1326cb315e96a36c30a396a22db) (br 55 (k 5 9 0x2c4499465989f96c4c54e66a1b0c23b5328d265362228651a7c4796a42db242cb) (br 45 (k 5 10 0x90a668d9874f5eccb08ea7c1b53f2d8999e444a5a868ecb5216d93b2bc57a6e366591b49d8665) (br 35 (k 5 9 0xd25d99657c4d534ccc307730cb396a766595e79) (k 7 15 0x29cb321c485960da5da4c7d204910c30c45d474af499e487b988db2d110a52ec79498fa409224a90f73cd89fc4c65c6f0e3325a8892d4ec1e5272765a8636d7624296a4d5350e364d55d27c88a5b3f46e262c6674b1664452d899116da7737))))))
(br 144 (k 6 10 0x24c7732cc313250997534b42652650a5a4b596284cba9849a5adb5dd2c285652be7e94c6c5d8956196733) (br 150 (k 6 14 0x36d5d166aea64634a34cc9f13389b1ef222699d489d3062293cd53f27e2766b891b651a669f96663ca4176aea05716d846b04799f96369) (br 138 (k 7 15 0x1b94451a8e8de91304a10234b69f294b19d92636e2265942990c1235a92866a4d48d1bda9ae88a4a86da44612548126a8eb04475b6659866f14d5f53e67a86b26914245d3b4fc9da368eb6eb2182b31b481276ab996dbbc9e49a966659379da4e27e3614d545418da6b3b32db663c64639b769) (k 7 12 0x1023792e9f36c3792e528495114692f594889ba4a8ecfd278c888ccd2746ccb4c89d2654230ccf36cf35115d99a2e63a362669f49c25d3f1b5984a535469429f5d99650d4b153234c74994288cfdb6c1)))))
(br 140
(br 75 (k 7 14 0x25b4b56d8727e90c2c85d0d3b26cb346c8e90923b2d5344cab47dd091a2c42caad475629695247a8c39acc6a29a84a376563d810854695aa6cec5193e598e64dcb484922a110b52e5b11c3b6c4b626b1a8e36c9ba1a168db0c9d) (br 80 (k 6 13 0x9ab6c9a9332111794848c84c14266a26a93c86ca6364a8aab48adf4514a99fa2a4d6434d135184c1a29521a4b163894d14b19fa424fd212a899c086da87352ecc384cb49d) (br 55 (k 6 9 0x1526393f1303cac49f89a86b312146c2c4d93e56946594a1cb4cb162b2a833b3cb6caba8e90a4ec3) (br 50 (k 6 11 0x30e6a99504aa922b1534811096dc74205b7150a31b522609024ec65ac7152831b1332d424c16d9098b851a2735536428d) (br 45 (k 6 14 0x4748123a9909a3e8bac310a2264394659a7cc345c33a128db6ca6c8522242993c84f922258fab326c3babccf608a1b42b32bd028d) (br 40 (k 7 15 0x90a144ed1113db6912744893a611466d9a45688ea23734dd4b4fb0418335114596d8ee59a2e4aa42990db4890260b3cc30da90a2e4aac49aa3a8a85353240cb451a96cb4edb64d5154257d4b51d5898679) (k 7 14 0xa1966db16663b3cc315248a52408ad4b56249e3a20490ac49f1263ba5a57a224f103a11a51a09693946b123acf30c4ed3f46db690a2e4ed1b45d3e8dc38cc2066a8e96212651a7cb10a396b6d170cb9aa4e96c851a1b64a9028d1172551ab110251a7c661324ecd4b1474485b64aa347b4b13f45d21899650f32d2b7116d846b6d179dcdc32cc72bc9f13ebb899172ed1336c6dc6d66b190b46d8647)))))))
(br 80 (k 8 14 0x1151096da438d0994a68a4fd3354a2aaaa434d24294935b28db92a9a24440a6aa9264794268231d218aab4548a6a048d5551b425b69d1524ea9a1b6b2ab49d5366f4b075534da2c90236e6a9088111a3ca2b990a59aa9b212f3a94cb12484444b16d98e69b48a294334a6e52b6c6dcfc9da6640cd463a7e528aa42a7c52b5244e8b219486dceca0a6b2b50c90b0e125c5411a509143a2a132929e658999d52921d3e61c449090e515b61a54367921618aa33cc398a05532d) (br 150 (br 60 (k 6 12 0x102a9304990c3274ee57a94b2a9e608fe21c996e4a92432942569b6884ad23d2b7424ec9924c3f214afc3ac45a5091b56236d214c91d1a5294092a8d) (k 7 15 0x15e81294c328c368638a4b342ac408ea51ecc31299fa6ab1c88812c53346cc3a78a346cdb30d3ea907327db6599212c5861cd4699042ac4a9265b64ad87090a56d966176538ee28d669d29b212148ea22c11b690c253223a69b4860c86521b45924309255622828e99edb27c216424eca5028d)) (k 5 8 0x26c4ecb19593649acc57a2249b0cabaca4a62255d1d90a76265895a62adb))))))
(br 130
(br 86
(br 161 (k 6 10 0xb9c6d1334c952a49ca7e9692d4e53f548854b52a474b4ab29fc6ee2db22a8ed4c9cab2a2a328e939273454a952b8c5c57a3294a269da5b35) (k 8 15 0xa931c99987211a66195e24d632bf131965d956d330cd7671a636cc735de455976618db698d32ec69a2693ab84db6c9729c6daecab9d8951b6a948499cd65a57a3c6584ba4ccb6d8932ecd349e9652c9734e2645d53999359dcc489889ce5290e3599a9134a71236d1731ebe4d55f3f84852d6d93e694a51a4489fa7cc79393523661c863211a4fa4c8db0d3354a8426c91468ea4ed3351c65d4d62227595949a937534f88da67536188ba6b3b4cd56b3))
(br 70
(br 107 (k 4 5 0x2ccc32ec36a6a4aac49ca52a5) (br 80 (k 6 11 0xa90da4ccc2c566a4d5256d88cce53f4dc65d2d33908db33c49294994a98554e345e5654853fa294b2d) (br 89 (br 74 (k 4 7 0x9926c9317661abd114b51d) (br 38 (k 5 9 0x514852d8fe24894932911fc8a1b6b0a252918d7430cbb4995e659a696a6721) (k 7 15 0x1955651d09fa2b0aca8aea6a90e76b28e874c2ed44b4af5967e6d9274ce6a90db44d56d0f294d767688aca57a3b5516d0d22aa3b250aa8ed56ba30c9b27e61abf324ce4254a24176694f9214d5265493223d562a96250d33618369dd1d488bb23d5e0da3998657d7457e6499c84a9448d44d95ea29214d4d24e945969454863a2bd2271))) (k 4 7 0x1fc7114b51e426da6b552422adb66b))))
(br 82 (k 5 12 0x242cb23ca70794e4c72566a9f892a85b6908db4d52130d532d2751d) (br 74 (k 5 10 0x1753e499862be3a24cd34ea5ab30794f9624ba9c464492a58643a5aa1) (k 7 15 0xb3594d71561123baccde47859aad363294e6b9b413eb3368aea99626b9342865daceca69a2657aae659af1d284548b2a3b69aea42485124ca6a1123886a26acccb286532d29630d56289a62147f31c1a49b9d9864d65a889bc268e25127688a5c5895665b4d662c49f2edae237530756392d46db654b0c8731254986ab5089f54d4e9d)))))
(br 82 (k 6 9 0x2364fd1a2528d568a96594f2d24a223254a65a242b8acb2d4555aa10ad32db6ab1099aaca14f2d32c54aae3b4b) (br 86 (br 142 (k 7 14 0xdb12658890a8b4964589425295a51a3ccb422a9aac52136e5a21493a5aac9286d9dc36cd29495293214cb4684a9674924329424a99686d9666910a92ca439288f2d305155d6d9632da18d31e626594a4d169684a4f19) (k 8 15 0x85a6edb21c266b336d17255a6b127e58c64b2b12a1a4e859214e5493c96569a3244d211b6751b690d94698ea851b663a42a4ac65214590acb2946cb49992b9ba3236c44e522aca12a4f29c830f4294d155748632849d433d568c97f4b8f2b1152208ab36cd236cfaca92b84a365b352122353166539424722e8a23489a92a90aeb19119b2cdc99cb562292bca7284cd55dca896a7284cd469c483cac52d286e25cca11579d92158c66b315)) (k 7 13 0x12661aad1934c36e5a264ab69a324b53734e26b325446d2ea58de1525992a96ac5a6d729c4747f4cc9512ab2b4d666594e275425595736d11113286ae954cc50b1e5a31c277355994e58a542c52146a5aaed963315)))))))))))
(br 130
(br 104
(br 153
(br 105 (k 7 14 0xaf0879fa2e35a4d112cc5548d5596a10aa5d95772ee3315d53be9219299abd0ea56d4b4195aa51568baa62ccab444ea2f48d2cd762ccbb1e4851495052942d1442b355ab10955d92e2aeca5ed3f1dcf62b8afa987d2b562c9) (br 93 (br 98 (k 5 9 0x8d444579265a942122694a48946a7c889429914d1f50d168b2a5b2452e42bd) (br 147 (k 6 14 0x1770932bea2508531946b0a623a849a264c94a9112f54e4d54d9295b496769f09faa89f98e3c928a14953e9dac62f4af1ddec92a6e41acc50892c84912a4f2284934eea248ec6c7) (br 154 (k 5 9 0x252aca4aa4e7446eb6a4de489acc92a530d27ea898355) (br 84 (k 7 15 0x46de446a2529149679491f51a226236d2c4253114ed49b698d5d569ac92253663cf13144af256545308af94963c125289a4a3053f98eccc6af294962446dba50c24488db69639711a2d331525295e4b11997352d37898af304264ed49318b159deca094d3eaba4ed49469576061b51) (k 5 13 0x33c86da4222756a525909295268a2cb294856a12a4890659962c7a4ca1122acd5d3b526a28d))))) (k 8 14 0x1625a9935111aaa93ec113eaf1aa5889126f4727c833d8235514f9223155125a5c93c8c49c9748d3e635225b9d9492a45a99a549e41353f91ead49b04334a550a76234a549d442c51a889533f55acc4854991858a7c5095c3f4b8529325e9ab550a7454c5546feb8a7cb6235432a4569922dd248a962a0cec8a962bd1523199eaf5592313e5b15eab3d85797a2f556a745506544468fe831223e95e9712218b7f4f96c59a7e2cf3663b1258aad271b22e46ee25c5c36bd37598b3418b31158dab683b189da4d4b4dc835699313)))
(br 138
(br 137 (k 7 14 0x28aa0b0a33cbdae8b332543a4c64544cb14ad3a7a8262aae55d513166e2ca57d9d570c9cab5667d2687291418ccfc94a9aa4aa2252a6a836717664d253f8ca6f3b093a1a7ea893f546322b57d1f51d2f58a15f3f69cc42c5418ca529893154cad9269fbf94f59d5f56d1b4fd69b88afa93371374f8f658ceccacfd764fdaf35) (br 141 (br 148 (k 5 10 0x5fc3894ebd28a2ccabbd9956ada663d24a3ab693ac6cb06594e53284bb4f89350d623da833b) (br 147 (k 5 10 0x5355b57571276aed45431515754d8ccfd3527f61132bca3247585b0a8741) (br 142 (k 0 0 0x0) (k 6 15 0x58e92af949a3a9eaa963a6c64c52925268eaf9499daa73514757e9235cb4d1e6b4329b611533354d9da87510c4963199aa92b0cfc33b494ed5a36a9b41)))) (k 8 15 0x2fed5176db1734dcb98c6c596d76931735de0c0febb49aac4a4b9cdd77632aa5255aa388bcdc8cd24a75dacc6d82daed264dc4fb6c97c19371bc97b1906162a08e2931268355d6c8b94719fa394e5da2eb31678326e379569324f639db2c93a629a8a08aa33c8f272225ea76c5276a4a8e7f2fea3cd5b75324e2d264a92bdcc4a2a8264c9d351933fa9ac6262cb4fd7b8bb4c52535255275589ad25164d527ad8554c9b29494fa832945c526531d1574988329d375ea933110a649294c57a4c5512aeaf27293356d95551cc958e7743)))
(br 144
(br 145 (k 7 15 0xd3357371553266f5153d4d52d4910d475773108d34ca92ab515dcd421b3726f5b5da9caaa3a2b264a33655466ea7a9aa5a921aa58af31954456aa66254d519ab3c4d576598bb9bb14afaa269ab66b95134d9daa8a8a3464b4c64aa69232d5f2ff572be6a2a365157575266f29) (br 141 (k 6 12 0x13f505350b6a3b735267e0fa8d156731fca934eb6bb1355e9414d4a7658d350553a4d1c57a6a508d3ada8ec50b39a953a0b3c69947675455055f53d9660f1e68c589265db4e922cd5f29) (br 169 (k 6 15 0x4d441b3cb115a64935a384fa4c7362b6c6299eb3019d264395ecb25cd72ce8eb2a7e93ab615f4756d8ad3) (k 7 15 0x314cb0adaa2bb33d296d8a8aec9f32ee68328e60b0ea894e67b064d527d184d68e4467e93d6c1523fd6d475d9374d5476294749c694759e51e53830bb4a582c3aea45e8db651c52cadcfd7652c2b16d4edbb9a4c6282fa4cbd445762ecc5938a4cfc98a7ea0d1c9fa92a2a4f65293512b6b2aa2c5a5b4cb3))))
(br 147 (k 8 15 0x59a7c9fc74c91a6c189bdcd5f5ad4b91ac66ccd36d857cfd3516db9a47458d9835353557676bb192b49595a57560aba17348d271b4ec91a76bb27650aaedb34ea266b145154b4c535918cb506a62a35358db62ac2d545306cadba19434d636cf286a2a6a27e9dc64545a65457b91d1525277355d95158849a6adb54d4348d1b34d8a26aa29a66593f36c8b58e76bb33e235b306546c62ecab15a4dd76b3166b1b2e766997156c546aaa2cd4a2aa286cc5632aea8cdca2aa258cc9596bac2af73b91951514544c1516cac7aae9db6c56c5aa0d265995ed3a18a1b3ad5af4aaac6649773b276a0b2e3729) (br 141 (br 148 (br 164 (k 5 10 0xc715a27c8d37e6142d1410b5d5c4ad4768abaa444895d42d44244c75394531d62cd) (br 157 (k 6 15 0xab30eb1abaa7ace9f1ec286ab609526695f5568ab1af65b4c54d55fae84faccbb324ab3de6caaac65d9af8915266aa2b150435cbb59b073f) (k 6 9 0x48c3367ea19693373a56c4298266db4248a76092266e768abd0b4b05513346dad68e29e91ab79da2a82cb))) (k 7 13 0x3035151d492d2baa8e11b6d2bd81a8d04284bd5d941679812f39d5868e336922feb8aaa6bdcca99af8f2fa66e0549a8cd451d49a0c7433ca5aa7519aa92544bba2c8c46adaaea9a166b1a87195268e5256111a66d45622aa5754da093f8cd458b3b)) (k 7 13 0x24d4b50d5b049c951d464bd4458adb08ea229329db636d5659ca44d6322a5512d64a58e2e223314de96bb18a98a22a8a2e949b357c2b314a91522a5619aa62b2aa373252ada976314e94acaa8acd773b19aacaba36cb334c4d53b468fa6b9328e992bb19ab1a885464a62e32bb2a24d46f6d9a6c5176648bbcdceeb713))))))
(br 106
(br 136 (k 7 13 0x91484c934c8b98e9d2a29394796a42a91a661a26af2f469ac44cd152c53e4cd3ba393336cd344cb12d576418830d2699b68995ebb54acc20d5559986458c56da843246320cbb6d9660c76496a41aec9399862cfc6498b3389a9cd7) (br 100 (k 6 13 0x4ee6250c5533484b126636ed24e9224b6a28a8954dc77284af9089d45632c50a8cb53b2be66418bb8d8af918c754e26293432775344db6a7214d7) (br 140 (k 7 14 0x4f68a66d24db15b5d89bd458a64d2547531a39312c4a15167b3f09dd453d9f8bb52cd3868c56dc9c6298231460966bb6d93f29b418d9315253791c8446cbb2f5639da7a93a6e2ed274c58eb888d9773ba48bd524c16da4315) (k 8 15 0x22ab330d4b48cdb2366d91d21abb599420eb33177470eacf29d5a2e23f92b3323b510956996747055565265097b5b62aa44d89b4ed512a56645a462b426d5ab3698d349c9b2a4d72d5761365498b1b52c62c8cafaa2939525aaec96866d24991e55a12a691dcbd59b4e42b110d4944fe5b31448c52256d284a3cc50d28aaeaab794c8b6a628eabac5284b3548914351d51499a8e6794e6bcc6d251c2266250c56c225a57b14d729ca1494475279faa6454a16dcc6b225a8eb14a123a96c944cd43969ae48a7e92a3b0d28e489768eaaa5094e6bcc6a22c515126b291d9692357b14a1176a735e42c1))))
(br 102
(br 98
(k 7 12 0x12328d33132c309f409424882dcb4cb284af90aa42cca99a93b9f9231cd3346cd330cb390ac44b8db26a9ba8e39c859689865a7c914846da34b15987721c5b1a4b332da6c1286619235195e44cd3ab9374552951d9613f4fb12db9dc6499a2a44d332b689996c34f8c328481304a5a262cd6b4354b99a46e22ccd3a39af11)
(br 107
(br 138 (k 4 8 0x58982b3276cb236d309faccd332d626099313) (br 78 (k 4 8 0x5253f1674fd1ba891b94c6494b04c9) (br 163 (k 3 4 0x4ec2cc4bb4d631b) (k 6 15 0x129232699f579232469947119638b2e892b4d632cab52d2146f062ccc74a543b788db2ac432cd35149cca562909fc2acd344d635b))))
(br 101 (k 7 13 0xc114790ac4273515149da8f174d52158a4f191631105254756e729aa4f1958a229d22251cad145424358213ea121ac1538db237491231fc8d46d4269953214485691b2b64a8ccd48dd2446d5b2158ca46093b4dd3536e3236ca190a2315) (br 86 (k 7 15 0x8a896952db4fcbc95f3594b0491152a12646794e8a8db1fca931d0d28652c90d394ac45995648d2d6983fd0c6db4d9214248ca53954d2469952182d34d471244a115e43946a9678fe30d1b25ad35894e8ac8429cb18daae93850ac4c327cc7484db8a94955d274553bad97f34cdba3890a37495cc4d1dd572bd9f19) (br 80 (br 89 (br 79 (k 4 6 0x7f8c91aa71212aa228c8feb1) (k 7 15 0x4659fb729d1518e9a91524aa1ca5332cce414f398ca262464b8d13994aca44e2a50d0d99e6c549255250d9cdfc88a2a589828cd8c4a6329998219e94a2a9190d542a52233d538d9b74703c8e6408fe17928cf2247f45522269234cc52a454e2f19e9987b2ac8d48a8e4b266a99b68d9524563236e2283)) (k 5 10 0x22c5891a233294cc8d4f916ab08d4fc6c48c4c48a2246d2d648a3948a354c94d0e8edb)) (k 7 15 0x22c2f5494661aab2331b29645913132320e2c99ca52909228892d4448954b6c4749f1c5629c89fa7225a3a4fac494b0458983212e29499e4ce8e41c464a4549da6b2916b89a362365ed264613ebdc787b13f1b3b90ab9842d45794a5479dac4a3a529d95ea944632444a933e1ab3))))))
(br 69
(k 0 0 0x0)
(br 96
(br 98
(br 109
(br 144 (k 6 13 0x2e60f237b2d6d4de96935ed6b176445222aab252b464fc53b9d6cb9aca659428888629d4c52d1b4982252949ab4bb16eca96a22d3196b3) (br 136 (k 4 7 0x275512350d4fd151772d) (br 140 (k 4 8 0xa148a62ad5f55d4351d) (br 152 (k 4 6 0x4eca115a32e3b152772d52d27) (br 168 (k 5 9 0x21a9f5951d12d5750d4faaa4b63a22a939fc5b5a5764352341) (br 172 (k 4 6 0x15d51d6f2bb1556c8e93f4b6cb29) (k 6 15 0x14750d0d96a7e554824d4e24955550ca489096a4a71224a194aa44b53eb292726b15a0de493a968aa5b71093ced5732e5286a2692a3aa592524527475299f91d96da4b4af2594a14b51d4365361)))))))
(br 103 (k 5 6 0x4751348c48e4226e2e86b2c446424b52a86849c6e2ed3) (br 82 (k 6 10 0x12124669c347731c91a869990d5d91b26c8132cbb899a72925a19696c84c74a63a4ea1a991a624c7f1a4574749f0fe5799576a9) (br 79 (k 7 15 0x15350d3313199898ccd3f465365063646eb626e2a4b51b25d379493726ce71348c0c1cb716d5cdd9b9982d8deb9ccd279da4616a6926451e6b29485198dacca9831a5a9391a34d2d1b499664a5319192d45626cb15e658d2444991124cd6432e528c8b51d2449aa52919a51a1132d1b465c349111d2453248d1d8c91d44917444cb34a34b61a49aa432d5f4468e665c3542bb) (k 5 7 0xcb46469997173128ca54a911d46c9149b1c24c499a55a8e91147522b3)))))
(k 7 12 0x48d1310d3491e5590a5eb4c4e87326cc72ad9edb13a58b0ca3ab68a92352e422a250c8515a9867c8cd344d535e8ab30db686b2c4da2624254943534347344d962673f26691c850d5da9c91a2626d9645586d7))
(br 94
(br 100 (br 107 (k 3 3 0x32c4ea2aab) (br 98 (k 6 10 0x14c4b16caf07f69a76486462962ca7c6999aec9faa7131135d95d54e76a31464c5212449db29214663a446a622b3134b6c969138aa364de42cb) (br 86 (k 5 10 0x368c24094290a66890db1accb5198e57b3c1fc813c8c21b4618aa42a71296d996698fea9) (k 7 15 0xcd3b98ac34344c9d95227d1d918a689aec465b699a2636d23199534cd2344e4a8311926230902b0d0db6998d689976262b09a5539da8c9991d46d3b4cd23a1aac2949f2a576464a95388c95293a5331185114e8a7464a9678d34662acb0db5493a90a2a48515274875193350d56464408faa91532145596a1)))) (k 7 15 0x992249fca49126240a3a96931588b8a4481aeaa4225315843512525b492352d33bc8a32ec5730cb114a48a25424cc8d9b6a194851a85322b4a99634727cbb47553212424091236890a652548961237214956226491496d24e93f46d215486453717d22b0a4299aec6458865a7cbb5493a488bb32cd336e2a1773336e4311))
(br 100
(br 107
(br 134 (k 3 5 0xd32acc348d29) (k 6 15 0x11b28d3b44c2f2b130cad3588dac70646cfe28cabb7858c6e8ead91b6291b4ed5b8ac5c4fd8ab7ab646e8e94a2b212324d8fec7))
(br 101
(br 134 (k 4 5 0x28e94c846d976a5ce4596972d) (br 109 (k 5 10 0x29d4d1322a9392d49c9da5a76a327c4e98a4d946c32e651aac314332b4a9a983316e26a7) (k 7 15 0xb10aa9d294ad2969ba8f2d46ca5861d466ea3a469d9234f5674dcb79774b54ca9a46cf2964fd1d3b9c8b58dab634e2b1708ad1e62939472629ca4ea328eb2a72ada4ed320e963276511d98a9293a6f5156d29918cf51d394a63721)))
(br 98 (br 144 (k 7 13 0x12d284af4f8a152cf6255a733088ccd47698e650d6c51e2257d4c26cbb5ac1dcbb96a2250a54889435b99b0cad8af56d764b55b2bda72313796a22508a1446a62854d52cd351eb6db0a7495619695f1b) (br 134 (k 5 13 0x44424a94a7b3352cdb8889b30d5eb50a3b6cbb48d4b9893150b02b0ab234cdb30e232d2535d) (br 139 (k 6 15 0x5b6661766dceca12be6292a3b5113336ea34b133475764d93352da6919335457358d236194b6dcb499986a8a866d9a71557452cdb4eea2aec651b) (k 7 15 0x13346c2cb0ca35c45d9865353d52e229d94251d594a65aa911989a36619a66d054cccd34d89f51a969d9dc8d9a681142888bb30cd396a544fd4b889429d89dc46d24ee2a2863614fa1a969dcc452e633f13f59cd3a5a771196b6c8cd745456992a2a99836ea33f4cc6dc566353)))) (br 80 (k 5 10 0x1150fa36a1a90a2a91146a90fe54a745da8638956a511330d0d136db4e90a30d178aa4233d52ad) (br 86 (k 7 12 0x465552670d2728aa322bcc394dc431c9f45d3621a9b2a54b6995626d862a4146a733e86a5cb44553d34aa73b25aa5a4e776dcc426691a372d214772bd9e538db34caf8ac844d9869d9191a642c850226d2a4f98eb1) (br 87 (k 1 1 0xa5) (k 7 15 0x164c7434aea2a951b47d1395d6a292a7463a7e14695495b61366dcc525908db86cb4548638db86cc52952486e0438d846118f511368d9b7219696ca49139f946574a35491ba98899a489a7d536da5b3b13a25a9b6393e9193b525b6770c74fe66276a354db62a299cfd4954e2711)))))))
(br 136 (k 8 15 0x34c86ab68ba773352d3f45425247b6d2d4fe7658e9626c4dacd4b9988b9669a9b72d4fe269f0a9a589b2ce66152949132d8996946415194b0ca599c353d2a31348dc48a94b90d5496a2a2d69dccd6669d1c4cd154852245502448a911a57a449d036cceb6549226dc849a98e90c55422a4c745cb9a6f3352c5452d9ac4c9fab614c4729e9689b6c2f9734d6664fe26c35a896a42a915259b6c99226c369aec9da26d7) (br 140 (k 7 12 0x4353f46c868c6a350d9fa37512749f8db33e9630e3691c8430ccb4f99e1969f28d8e90c546d9131429db6e7e14257cfd8667850a7d415dccf30e3636d1b48e42a91868e91b455216589fab856c85155089892a4091a50a83152a48bd46769913f46ea246d755489f204b331e2a2b642b1) (br 144 (k 8 15 0x96ab456c74b0b3a9295ad48adcca246392a31d5a4fe248dab691ca44754a5893e6193336c474b71b48e5a46c91cb47e266c314b49b6d2323a918feae46c94c748da7cee28e94c7461ab4a8ab694a7c8d93ebb6594b48d1b1769557aa4071495a633a36932bd52912ae24d5230e4aaa65a255472ccad27c9495a5d93ea965a6426e91ab6a5a7d761552d15a56d76aa92b33618528ab23658992a452922ad1ae4ce8f2d2363652d514fc8d2b52d46db6a1) (k 7 11 0x2af695c5352e35d23b514345795150a773326650a868d95e58e773f23ab88db5753f43682266a22ecad50cb43c9225aaa24b53231cb34b6d245c992d535bc9472451d5484f96651c9154cd461cfe52b1)))))))))))
(br 132
(br 106
(br 105 (k 8 15 0x9b0ea25acc4452da5966b1a46bb176a1d6c4891a5d9166195346d662a4a52cd1e2972121cb15ad5b46d0d2cd36cf09947566619925d9625295e478db2cd371524c4991746d631175b5d8b11e4cd2425ea3a8baa68dd1ca98ee4997a86d6d9e17a49a5ab13362aad296439115acbd36c8b85324d7a4b5b74b24b6350ca0c6e8e17a3ad1c5ea44579664daec86b26ca0914a95286966af21a59d95812d691d5d11a891b8a8a92ce3baa6bd1925dc34a0a8693b6eb6c5) (br 145 (br 97 (k 4 6 0x62d646b951629272115a5c8b941b3ccd) (k 7 15 0x1e6cb592cb212a2b120c41b3c244d71ae6b4682bcd12146924eb6a8a36425458352d6f11b5b4a890a345cd654ed1b5b13b46d443ca4256b3eb2282958fc5724c578b352d275115a59972cf418a5abd3b4b59232562bb)) (br 100 (k 6 13 0xaf276a38d125cc729e8629ee6b1888a2aa731cc639b6c6da0ca8a2aafa6e12146d4f7339857a5b2b46d06bb09092b2b36d1b6293a46d76c3) (br 140 (k 7 15 0x8317218d1d53851d72449325499aa8a9c9f31d06db13e8e90651cc58d99e2aa27e8ba5c9fa3b6c4b164ad9dacc2e6afb06471219facaa0a6a98a0e3636d63a58731366395a931514a8ca514472a2a3b265b6d962b39daec45457b14cf8d8db35cc533686c3) (br 150 (k 6 15 0x25425c39d1d8a53976314a9121598bba393a53a36e6678cfb19072b52d431723c92152e8e50c59d1c9329d2e419438ab6c33e56c3) (k 3 4 0x51cc530d15))))))
(br 104
(br 105 (br 138 (k 7 13 0x1434dd1116745836ac4cd8d88724cbd326a62f47724d111b5b64c5372dec3a6e8dac67f24e34669b65b22e9b937556861b6b3a9dec2a6ad15b8d6757d5b47d315622ad9a314c924cbb2e4ab6dda48e85eada56ac495296ce2cca9a95b745) (k 7 15 0xbd495451b69314358d390feaba4254e4b471174968f651254de8f455e94a246a1a362b68f356694b5546d515214dd254a63a242cda8ac43251d24d626094a24d5256c4b4a55a36c58a4d0e23aa535c9714ac12a4ad4791d05ea524c92a3ab13255e1c53759b1424a93a9e11b47a5cd44e68f1b48c9bca4a5a471d5e8479265794259af4c9628c936e1abb)) (br 109 (k 7 14 0x51c9d23a58af45dc34cd50c9ca4e24d432cd8a9299a8a9022c659a8649d1ccf31450ecabbc557a31492a42cd58862d0e3b1954c9d84eaecab398a624abd435154185b20ccb16241a7c4325c73a984fc55292c4c547686c9) (br 89 (k 6 10 0x2a2b12a227a4251cc56693b486532b13b94aa624ea18ab2d43062d1c58c55518d8cd48596a1c646798a26abd2955131467aa31d5891d5449aa5698a6ec59086394e44963293159b23) (br 101 (k 5 9 0x3351d21aa8aec5892192a3a48d6786b3c0a14e912cd152b1919932914264a3315) (br 73 (k 5 10 0x8d2ac5f52c56d765399e9498b2354d4311a4191d455571b) (k 7 15 0x115a199f194dd4b256a1a5267a2a830a166a8a4a866a9c894845eac6524359f2313b648c50c9b9cad1b39821b4b559932b41867a4551314c7048a357a6499ea88c9628bd5163b4b1355e98a86a3a248bd27cab11a9dd2c83a2a1c4657a3258aa8a544d57a2f4c962a3b21046d157a8eac646bb))))))
(br 73
(k 0 0 0x0)
(br 98
(br 100 (br 145 (k 5 11 0xa7a8633e829dd9498a869dca46597661d6d555444aecaa0aa31d256968adcae7725) (br 97 (k 7 15 0x4948ed4d2d49d1728e9b86d9528ba8cafa6f212ca6593f699e93f485372de90cf5699284b92b8128f731295054365122cb868bb484cfd1d6f3076596cac9ba2ed305f25c338b64b93f47143975bc6b6d92d5bd364b65657ab74327a27eca579971b) (br 105 (k 6 12 0x65d4ca5ab62f6372108da533d9092192a5aa909bd2c255375346c47236cb9ea2a96c5c93a96ad89b52d5ba1c344751521b2da1ab6a59434b62e3069899ea3938a18d896d2d6356d76db) (br 161 (k 6 12 0x2e6af92da583e4d88614e634b94b25d3edb2963792e5b4951fc2f336b997c9bc19154b72e4b53b53895dcc8ca5c4b8ff5fa3a8c73) (k 8 15 0x32f3e36ad2bdcac9fa568bced1b17b23c974a8ee8da764f9cc5392e65976ab8b9a84b132c9f25ce629b6c9b12b4f54b4ec3fb2e52d3b4dd4e4d95e6317a5488c12257a9cc6331cd96122338f23696ccf2748532ca3a6c4390a9da7c4b93e736dd4c4393607d8f16cc61cc9b21c8f27c663d89fa6f8368c9faa29bdcc57656938aee0c8ee8db39e9274f6a34b1514a53d72c4b95d8d9612195a7e8bab33d2629ea7f65456a61533f54c16d771727a96cae764b89fe0d4768c9fa4ea3d4c4767e4fd5312e1ce7f4795dcca3a4f7b25693a9e8ba8f6313151c979e86f5cc9f25e2a5948d27d532c494aa64b3b09f96a7622290a332db2aaa8e9274b5172cb2124f575a67a4f53ba8d2db6a3))))) (br 105 (k 5 11 0x368e2baac495304991b64792a59d1c5497236ca9589331d1624cab4d7) (br 109 (k 5 14 0x304b101e9c44d29d62929524a890acd82972aa8e9bc7923a65c6427e5aa1) (k 6 15 0x972841524aae6a11e48d95aae4ae5a8c92d91b0d1b0cf1724b56261a5e568d858a36468cacc0994f94b231cca330d42cb))))
(br 96
(k 7 12 0x8a962d330c43652ad95330cd38ab2ca5a8e58a2a4a9365da9c8ab5c928a3a32b2accd732d6208d248db32cff294e8598b191aac50952cb5388eaacad29d9e224cf29c55aa62a6b36d9967f0c96dd5e2acd)
(br 94
(br 100 (br 93 (k 5 8 0x989946da470d2467d23c41a469534c2a48d418a6919a6a1) (k 7 15 0x5198e27a98d9455464a3ab69ea532524ea52328891b155381fe62ada7a88a9d2a1063587f2988d2a67aada9c51b3d2950b6c53aa62caa36792794a2acb142a384c4a19ea528ed0d7348d4e28e2aab322b8a62888a128d9ed3)) (br 103 (k 4 5 0x2a51ed314269a32b32468d9b6a7) (k 7 15 0x232a11434ecab32e5a2ccab50e6e8c8a1226caada46a720434f0a4dcd348e4a225193a869ae4a735c9b9a73d1869ea866a24b2d0ea8eb4d23b28d330d23adac42a4a54d656a1935584a12bb254364630d234ee5a24ab9284b2a4a8969ca423a8b32c9ca3a6bd0cdb46da636cc34ee5a2c5715863315)))
(br 92 (k 8 15 0x196888b8a435f4dd239292596a94928bb51d3a9510a4a8c792ab44ee2e146479fc572c4bb1733ba2265a744ea142c52a8d25aa56d896a22db2ed1b63c542469da68c72ec91a9c9d52aea48e4a0a527686ad996db8a8bb51c6593a5dc552b0d1b64293226f25051cae6e69cd4519668d91b69a873d26a8e8d392a7b2924669d6c17cdb51aa6598b369a374758865a3651ac4c90b164b6d3a324a1464a1aaca30ea96a32b30b38ca971b09da5b2955947235395b43496a22a9b6c8cceccb18f1b8a858c8d3b12d5591d91a32b346c2ad1941aa659b6c2b456aa51e4355e59b4d9ecd) (br 102 (br 103 (k 6 10 0xd32ac469a68c8ab4648d5891d4ac26912752b552b31354a54d444b236cd3465062ad5b52d5326a939532b4ec59c6d5aa1252b29562ad1954d3b598b38d854a1ac94654b2c4b32adb6a7) (br 138 (k 5 11 0x6194634d57430d32ae86b335ccb29ca996665b6c2c6326491965cec50a6a31d62649a71b) (br 148 (k 6 14 0x295525766a46cad43032d375887f53a84509f66ab093b1424084fa847d234a958cd55d928a72261b23032eab35535435850d918a16d9379dcb436d1b2ad4e6bb2496a42509b69290d36d12d3) (br 88 (k 7 15 0x1192a6a58ab326568da76ad24a4f92559a8459a36a7236d71a64b5115989a992ad509ae222a1186ab236d3658b332d1b53cf48c9420a59a992a15692546dae494a555430e6e69a33359ede44ad3d52cc934d5a34cc95091236ccb46e3292a476f29234d2d3267b651b630cd39ed6c52aaa32cd72ce4a2263a35ca9a7c69cf42ad7121e4669c966b51) (k 5 10 0xd7324a14444b519639561d4c7518a12a5662ce3691996a7))))) (k 7 13 0x1251969546429d2a36d231a6cb92a942b6a9a549d12b116d8c72be360c34ab6ca52da69c5d9715286559525da46578a714a92a75150bb2767a8aa55970d1962ec28d8e5db6c1b4a94e92acb86a2aa104fd1d5b5892b2a4a5494c7678c334c90c967a237474a63a196559a6cf19655a9e1a254b146d3b32cd38aab49e892cf55b56a52868c74362ad7)))))))))
(br 106
(br 134
(br 138
(k 7 13 0x57a92c958cc11a25ca3269992b18c993a5a8bb6c28eb1c6491304d125a60b25b61b645a0cad598c9305a743262929354f53f27f218c8a8d1cb0cfd2708ba3a4e9fcc65a324c153da70b0a3cdc285a7419099b33)
(br 153
(br 102 (k 3 4 0x25660912b3) (br 165 (k 6 12 0xb988932a4a4291a6e222b935cad34496c856a152af2d5753044c5216295285cb592bb2a648460b2488926b55da6c3a95a172ad556a617721446f62b62ed3) (br 158 (k 6 11 0x1230835da1631a5eaed71245556989f4ad5550c84578d242d42a4b24177a8a0c97969926995134e6f11) (k 7 15 0x1833154496993110b32b48326e6ea0a5a3252d12eb362883538b520d5b49a462a323123a8af693ad4b9aaa9ba46a4a5ac924664a0d7627eaaa932d2e24cb240c6835d987238582858ac912218d3f5caec3a97250992ad55430576aaacda721))))
(br 159 (k 7 13 0x5a98a63912498c74582d4c93aae496b14cd61c2c30d7268896b0d8b2b050ab4ea217215752d474ad58d8a2b526d32cc9e95a1a6c9ac661ae4ad34616ad85ead4c995aec5a88711649c84953361610639a1c952cd76a7) (br 144 (br 133 (k 7 15 0x13645d4c931420aaaecf58ad32a257e7aa7ab627abd302adabd65a5aae0c79ed2d7b55e932313d8caaa64d1d2529224c21ca7bfaec56aaa6ba2c7717649ae669b6cc7a589b31ece525514f6ae24c7330c8ba3cb4285553267a4f6932715f56c45afe5dab72354e7a2e6afaf6aab0d9354e8e48e9b2b) (k 7 15 0x1536b33cc5152939111532d6785c98254cb52362cac6490613d1a89e68a34ad86b94ea92e6a22e6328325ab5326462a323a5aec4b5232d48395839af72b6292648cb532576c3119418c6598b354d4b629274f5261074b5db6c48d8a9e89b9667fa986497a56cdcbbad85daab5b4f64e2b6a9304a14992356d9ed3)) (br 165 (k 6 13 0xa7136c955450a62ad35e5b0b21747064cb4916db1422c56b6cc741aec4b5772b25b23096ae57649856cb58ad3) (br 150 (k 6 15 0x20d76464c1545316d96345d1c2a2b298a315729ac64c9305b6678336e232702c890319585510b5a38b564cc4c1859a7430a9284b988992304c91b4b598cac505926099b23) (k 4 8 0x91a56bb0bb4ad2360952c51930b2333d)))))))
(br 145
(k 0 0 0x0)
(br 140
(br 138 (br 104 (k 6 15 0xa111b56d3b22d5abf8a127c936bac664c4c6484f93a7913ab532626bb1139aa6292c2c1cd6316a98c4cc920d768713f4de27211264588324d321f47320d2e25cc95383ea4c5d2b53edb) (br 109 (k 6 15 0x2ec4b96a27c873c90246ab4830a497aad4ca245993e669628f26c41962a70c7569764fb14539665d9622ed5a4ecad4d92d1dd3eb909f2ed664d88d4b58ac11365254e5698ac9) (k 8 15 0x9fc4c8324c8998ab19268daec89a7a5a99ac310617256c4c2d5425ccf4cd61858ab4c5698b15daf45ee7e989495366e4b5414f52728298a4f3f8d86bc4d63619274dd4758da658d3f1aeafa6e56c4c5ca7a5896abb9d92d49d3fa18792d45dae24dd4f4f9062bf3b6bc4d7330c9b906d327eafa8f1b07f1b562a0a8e6bd0e6ab3113568ad419136b8bb6493216ad732582588c329cb366b1cc6ae264869cfd6722e8e525732e6c9af74f5acc6ae2bf9ae64d7c4f8c95c67f5b2bf572ae4fcc1326be9acde2721))) (k 6 11 0x27c8322cb330c9da26a7a6edb2773517655ccf4ee26316971709ed6d516d966618b354676274bd334a2cf626324c156c4c6264992d4eec6a72f65aae4d185cfcad99e2a2bb60ccf2ce7727))
(br 142
(k 7 12 0x2272d4dc5a54f5ecb55c932d31a6264b95ab0460d4d6da2e63b2424caf699920ee9f97a57b4cc98985c98ad385c848d99285b4495a964ad1342c989a34b24293d556a30cdb2c2aaad65a4b5374f5151064daa689a1c58d4b5da275f648988eaa925c5ed526d97ac5152459b689a6ca9acda711)
(br 144 (k 8 15 0x6dcf433cc595933898c524d8613eaab15b65dcdc1a54218a53c9f9ea85521af1312b469b689accc35c830cb35dae436cc35ca84f2126a117685aa5062ab0b0c595accdb4bcb4344f229c599aea13455225a9b92da5aeccf1870b5cad485842d0631a26a7344c56d8952e44b62631a66c5345761375067a96b1462906bb45d86c913d4b5524f52d64848d1ca3a0c478fa62aecc95c85d9073354d66d327e628b922d5a6484c972a4cdc56b4c62a62c96d8c557cd72d4c9176ada7e64b4e2644cb52ec619065db24599265098a284b9569925eb4e6627ea7a8f5f61d7d5cc2c4c956b4e1715) (br 146 (br 136 (br 105 (k 5 10 0x12718b5342c9fc4c314cd51d659faa6a4a6b33226b3) (k 7 15 0x95a1636cbbb990b4aebe44d0b18f2b27f332d8b92a569328db42cde22471216b9226859b6a13c92b4cd0b418a15e479224afaa293a16b95a862cacc318f0b216db4bcb418eb496b2d49e564f67689d044f5692c44fd66cd95a763153d455b6162b55dcdc1cc836da6620cb14cd7642c9699b33898d745d86c9)) (k 5 10 0x509066d96a2b4c52e456906a1305a69bcc42633b525b62b4d72858ec90c928513a0a6ed1)) (br 150 (br 136 (br 92 (k 6 15 0x42d2b44cc0953611769da26859fc51ca125cc99d9868993f4d6175714b4f5765398a898b34da16618b342cc35092e648b34d4bd69ccc5da2abc9b698835d763f9125399ea92a2af9a666d767ab5) (k 7 12 0xb354ad4d316214a61aa5552c566892626db2425d5241992950936d89ecac9f51d3155566a112661a2a4cd474ad3585895cf4712d576d718644c9330cdb50854912bb69844b04a54684f9b73f226699866dc5c99cad92c5)) (k 6 9 0x294c522e51db6b90db5896a266ad6990622ea4ac5422f51736d73310c515a5ccc456d25b64cd3b8b8a7282ad2858ec9)) (k 8 14 0x18b4b8ba833322ea091369a6f35064ccd4b3367b2b27ab4cc452c989126489aaed0b24e97339e9a75d15d325495a55995a629ad542d4d3999335266a4dcd352663452825a9a6574b5aa8aa966d32d68b27062b4511305b66189e9865ca6f312268db451142d424685ca6e58cc42e471a0b45115a9410cd619771724e8d8b998927277314458a4c54956b6c4c54e5089b5055ac71768da6689a16d16485eab4c51b65eae4184bd56906a1304a397662c446db25a715))))))))
(br 77
(k 0 0 0x0)
(br 134
(br 102
(br 100
(br 107 (k 4 7 0x2428ca728893a4e52d445a70b) (k 8 15 0x5a912b28d32ad2a25499146af31ceb0b27290923151564490e4c98e57b3c34e229d0d39098210339305214a65a486e610b34d2996c86ca48d4b13adba490b28c4ed2d2b1868c9c4c157ab442eaa42e4a5285588127d070b34e2a24a9d45572a115b4cd29466464b56526629a4641af452e67112caba84acfe22555234cc58d2e199073f52d4351e5a4e86357a8e16302b29c491285115749ea8f4b10b50d6551d493896950a232d45496c85b6a7))
(br 76
(br 97 (k 5 6 0x284af2a41d6164eb2c972224451e233114b52ec5) (k 7 15 0x99a86a733d1d11d5591668c8c41aa69185c92b2d35cad5ccd12845cabc99c455620c6b1531dd064ba9d470b0306ab2d62260a4294cb49fc6616a5aa631462c84d127aa4ca52d91b2ca1853a22833147328d3e286a5a0c7315663bb86899656a0c6f25c2e4a52b50639a845c95a65ad61658d733daa6db))
(br 136
(br 103 (k 5 9 0xa3a6a9ea732b10695987332b2aba4ea2a7262c2c62b4d19) (br 98 (k 4 7 0x25adb32cb334c5a952245a696a32c3142a5) (br 83 (k 5 10 0x9f25adb25c4ac94cb66659aac545274d566519522ad966dcdc859b636c915196719) (k 7 15 0x2846dae454a723c96a609a60eb3f8c8b52851907569a3250af41d65aa598341ae64fda6ab18e4fb6c4fa757227319689af0b09caacbd2956669852d564eae4d714ad3859873312d2e6668c856e725ccfcd74cd4f85a5729))))
(br 140 (br 142 (k 4 6 0xdb52cabae64fd96a2c2d23) (br 148 (k 5 7 0x17aaad0d4727a36cc3a1c9c284a9306872d0c321cab2f6173f) (k 6 15 0x1a6919b6d10db27d2353851e722af39a5a8b354b55f5ad2114268a437148e161214b68e35cd1afad6b8c2e2a2ccb951ca93059ebd))) (br 104 (k 6 11 0xcb0af8593a539152168ab2ceaab10b29d563bc742af3732e528eb6c34c959973724e65a4323949522535552d3747672a50cb1fe522aa8eca4559970b6992b51d339ba969190b252d390891ca6b2bd) (br 144 (br 142 (k 4 6 0x62da4952d4bead25aaa4c1) (k 6 15 0x96b12b5122854544e529455426992985912489ae495155c952bd08a8d362a86524898254a0427c4aa2abd5c9d45398a1a6cdade96ca5494e54232d52a5)) (k 7 14 0x14b25a6992275115685715097133c8940922bd474969234b50232ca22732da88969a4751a64b96a42d33968bd4b646810811a65a65945722ac55ae45ead45e90b235552210b2767248b4ca1cb5231a662a5a5d214408ba4393e5597aa9295432912d5e94a8e861a3b4342d331396d986658b334e6695cdc9a92e69d5455e862ccd342cd799cb4a4a8642cd79995519cd796c8e52c1)))))))
(br 109 (br 138 (k 6 9 0x58c9345c9ac9c9bb4c4d5575952655d0a26ab0a63652c6649a57b432826492769d4c9a935a1a32939a70b) (k 7 15 0x2a24a56b372ac28765476525da16d33251915b54d4742cbbab8b6286a9a17574990b51d295e867d4d2b4a50b6585da6aa7a575b54c95a9f0b4a623392a2858a8aec8e8bd8cc2e734b1a6678b35d9479cd14c1ae669947a98d354e4e09353d1d5326eb7aa298a8ea0b16964e551554a9a7293a634b2a69cd1e165450b21665dcc6798a6492e39d4ca0ace5721)) (br 144 (k 8 14 0x26f2929ccf13f2bd92aa8c5a0849a351d32493a3262af646bb1415bd7698aa22a2bb99d2c5a852c44af2f55616a6497abbb98bb919172b54c9ba8215ea8b3d334a4c591aa609742886314df371574118a94c8e56b30b3678e65394d2f2b2d045dd449ba9b2991854646cf24ea654c6496aa8aee968ab2cb9a6654ccf4cc99aae824a4a9d042f5265dd2d6a5454f52c52e9eadaab4149d291833316fa097b2b91852ee6c994b5066691aac9195ebb6486497b7360c469925ec8e330b1525a95a4b8bb2ccaf25d7a2a4b53d8af25c5aaa50e25d1a1225da84af2b5260b59fa4aa0a630b5442f4ad31967330555e96b2945556126579970b133498fe44ca43f85999c544a4894992e59b154ad3) (br 172 (k 6 9 0xc52167f5d28f4b10e6299e52c87614438f365495575115350d929b9292b4bd6990b5569739123545766299f45) (br 165 (br 101 (k 3 5 0x58c9caca93aa2bb) (br 105 (k 6 15 0x2ac9c85a95b394c52349d335594a64c2d5111a4e95e569422730b56d655e8a92bca164aecc50af2a616a8a66629926b) (k 6 14 0xa12f53b3308895e56aacbd1425eaa2b532666b1aec9350c99aa3230c917aabc65119c9435ce62918156b5294c588cc6663245099331584b2d464e26691aac8322cd70b))) (k 4 8 0x475319f95f4c64f0b4e469d0c939932b))))))
(br 138 (k 7 13 0xadc9d353156a64956db13b5a94264b2c36cbca7294d556a20da360d56484b136d930b0b1a099a9bccc5aa4e1265a98a64c84791265992e45ac44c94acd16693b6ea64c5351314d6ce4e64266d1ca3d4c589b62d4c59099b3f859375f59f13ab6e45411474dd415298b2127241afa9bb3666d3) (br 142 (k 7 12 0x26a9cade1974b89a56cf13f4e94a23269aab3f2aa93d2d6a15669cfd82668c95556153d13524aacfd2b9084c67f1934d4154d272634b9cc2cb193f698b3a9834d53a0a6b214e6162be8598b213355d52e5747) (br 102 (k 6 12 0xb19acad4599aac92a8ea294d515139998b3728e485334a4a3a4e6758cd7495622acaf496162bcb336d8ad32166b85348b36e2669ac70b9ca4f19) (br 146 (k 6 10 0x324b4d6d5d4a469d1c6994d152c529aa3ad68233d479bc846994148576a3ade67a53450d32cd8a678aa976d332617270bd324ab2945a93a62df5a6515212566f33) (k 8 15 0x4a424da64b942795142cda6c1214a3a8b3710b51ccf2c673190934cd875d96612653a674b266a6c85561425391b0b4a5b615f4d679626a581514a2ca447966dea627913985a8e67962a2a53195ead42c56a951699c8adc64b94a48c8f2c0973395a88ca5339a28d317294ad64e34cb5506669d216a9a6e4f94b484b15aa944fc8d275815a92760a66908a39aed32cc2d5212853ebb12149d6f4a5764fb6e8ac5))))))))))))
  · exact (br 144
(br 106
(br 145 (k 5 10 0x464ad1275e9926ccf49e95a85a4ea8d9438a825cd74aaa625d9af452a285cb44f53335) (br 133 (k 6 12 0x8caaa8b4b4c9137670b94589e5a8ee26cd7b3af74b29664d4d4f2024652d5c9822b57a648c96192d53cfc6494f27) (br 169 (k 5 10 0x5995a50cdc5c97a60966418b3aa8b380b4c494b9ae91a56846a6b555469a5ead4365363da96c9) (br 153 (k 5 11 0x13f5bcaaa6f7b09b69aa2bd8a91d8d32590135daca09a75b1922bcbd445a6bb26abdb474b) (br 181 (k 4 9 0x13f478c947c4af6a894d9fd2d17) (br 185 (k 4 5 0x5e48bd54d72ec319274b) (br 189 (k 3 4 0x458f73713731b074b) (k 6 15 0x1cb68d5727d3f53c8caa31749c50aaabccdc4589e9f96aa793e25aaeb04a924e6baf4ad147b3a7eb527d2669c662831934c9bb733549f3649cc74b04fd1d2766e978b1a627e6e29b3f49c5de8e9783))))))))
(br 94 (br 142 (k 4 6 0x5e53d4a4b91539ea625cb4d27) (br 146 (k 5 9 0x1272d25cb16bc919aa9af5b11665865b4cadaa9935312da3a9f0b) (k 7 15 0x2ab475b54d5755723256af29890b34d19aa9555b56b4b48caa95b330b91d4da96aba2e4922a9b2488d3325374658d4b52a464c91fd27234a9428b6a4f234b6ea6a4caa5b0b4c4adc66ab3d1795b555a5a9e4c64656cadad6c9adea7a5a6cc8cb29b288d2c555a69fb12b6d4e7b45))) (k 8 15 0x2ce029c95a4adb46928595131ae8fab6a9a569764fae452e16aa8b6aaca14045592eb99a93529a6ca834b0c1a5aaea3c2d235a898aab0b5451942855537b6b12162c127ccf9aab51946848d37b6a6aad284b9405194acb48094296d1448e1699cf44992e57a5a33c9aa8e8b9925cd6d6a3248b067b2d5764972b5a994753e172509bb04d725e960fb4b2b4a593eb95a8cb49c4da4ead4b5116489fa6e9b2da98d2d894f55149db224e6cab6471d)))
(br 88
(br 110 (br 150 (k 7 15 0x5a480a7256d5c8ed153311926d4645952cb15628596b50a96596ad909d255452d43bb38ee26d168b952cf0389d51dbaaca5292a92a3254b24b689e1365d4e5255a93a54b4c858f25a95e5164e8ca66699390f552bd26a9294ab9) (br 153 (k 4 6 0x49c9d97b2544488c5d29) (br 147 (k 4 9 0xb3942a1ce448d149c9225ea4ab1a3ab52a4d9) (br 162 (k 4 7 0x119475292aa9ec949aace94a3a92ce54b) (k 6 15 0x92a6a85a3294ad4919294451d2ad5b48da634e86277254a51147536389533909b8ea1688b6491a5285a3288d441a71d4d555446734b))))) (br 94 (k 7 14 0x6ccb5190b92565b7506991b85969826c85c92b2dbaa14969821832d8c9b3652d450e5a9ca524b53f85869cb6221832d8cd5459e325088927e925d6621f49524f1929c8d1314ea867b45276999394b5a6272d3aa8adb4ca99b8d3515339197548c998da3e9465ccb51a2444a923752ec9f217915a85aa172d49d4548e33251315a9692d65a6c92da2869d14a2cb4d92d64e2ad6354cb496a98b4e731d) (k 8 14 0x34c7d14699922c93446491a99ae44b94a64851a74915c84ed15a26c8528fac12e488aa265b44d94689d50c55a443453b454ac74658d91465ca94b4982851b29596893cb494a2e9bb28a1cb50baa896b249693a48ae67a99896a4699b0497284d19a86d4cc85a1446b2c9392ab449d5545e021455b6032d51e324889696527255398e88ed544aa3c42e7293a5a7d6464a4a51923498c949ca4e5dc75a22348532c10b193e9124a88549e022953192cb48ba724e5971d649b2b5)))
(br 158
(br 106
(br 159 (k 5 9 0x15151499cb56924e9ba2e45a965d97ad92a26ca5a79) (br 147 (k 4 9 0x1013244ed8356d63b3b1e45aec48d765095ab3) (k 7 15 0x1114949b93b42d43ab8284ff3b42d23c69371379da8685d5db1222b8a838d2482eeaf3b50d232d971645515056d2e6d22ae9bd44d350e6657c591bc9b5456d50db32d05d9fc3716cd921aa1cce5b4b28630cbb3665b45)))
(br 110
(br 92 (k 3 6 0xa928491424a8974a3) (br 101 (k 5 8 0x13b52d2359d3526b7911a69a169ad5491a2285a6aa1) (k 7 15 0x2f9225288243946ab14a92aae50aa49c8a11865a8889ca452d11e50aa5564454ebd12718561444a75eb64549114b57acf4d4b3af250aaa49d7a6cabc27eb3c9d434d519ad936466d6274ad858a11ad56c3152156a5ce4a94b57ad3)))
(br 108 (k 4 9 0x17642b24a52bccb30c64a6f1d1276491abd) (br 92 (br 142 (k 3 4 0x425692b4bd) (br 168 (k 0 0 0x0) (k 6 15 0xd8b3242952b8a9230a02a0cb509024b333164501505692765a54a1248ab5351520e3712542a54a99ad7110a543946b2cc65abd))) (br 86 (k 6 12 0x48d372a42a54246cb412b2d4ce1a428296ce31a7f2d9383fa8250ad32d4cd399181f4f331214a92857a5e454a5b01159274a596d050992a3ac9) (k 7 15 0x4b539424b289cb42a4ae2a09432d4254a2832d4252a46c35512a2b4c744953349eba5553711169a87331768ec9e8a2d2795554b1314887963542524aa248c3232b665a97371474c522c6aba248c2c90a191a6e649b445d4252e6288a74514a5699929ba4692aa6722ea29622791a42154b38aa4548d3910f2294a92748516593311463586f164f2565315153a54a865abd))))))
(br 81
(br 108 (k 5 10 0x8e8c986ab4a7264af10d45d5547592b5088cb51d4a5ba989312b4954ed0b6496abd19250a3abb) (k 8 15 0x47556a52662549d55c34a70a5aab0d129275a664c967223246a44a1a28c90faa196af419692a5aa5284958690a3252907294cb4a146494c957aa91421970d2142865b2721a8b942bd1524ea12428855ec9496a7284c7592ad2624a9325084c64e859015c5514c6328bcb4bd17a65c344b53380a8298c9592b54d422ec932d6a6b86bd2c969ae94d0d538e89f35cab2626bb255992898a2250cb48893a48c757ab909e1daa64585b284a929cad64885284af5a97221655936b52e5a624a8ea33716046158485a849caf248c4450a6645ca57a42c2a50b48902a0ab3254449a94b9bc7485ca486c6596dd))
(br 74
(br 179
(k 7 14 0x5068add42440676b18376036552551a5cb4afa9652d275656396c341ab012b4a0ce64f3514b5653f51c52d92b1c9e5a1572d356029d9279ac2c96a12a78d9a392d9d92d9ca6b111434fd27a5ad6b1aa71d085a034b96a3a202b1cb51da1a8e28b2d9fa821925c9456acb4dd9d9451aa6ecb66b190b98df3b2ad5f96ab717)
(br 165
(k 7 15 0x2b4dd1bb3910b50d3e11a4fae70d53d01d1a7f2d13536551505394b647334dcaac4413f39a1a8e53d359f94596880d0e6f1d1421169faecab86b165ed3fa1c9ca883fa8a5aa7da39695117a6acb67f19)
(br 76
(k 0 0 0x0)
(br 193
(k 6 11 0x2aeb1adf095453f26a3763a86ce4938a4a1a85424dd4d6ae645815c551c6cb442e5a91a2ed923a9aa4623b27a89235567249535849632cb57404a4ab2d0ae280e3480ad65a22280cb5b375)
(br 200
(k 6 10 0x4744056b2711d93d4486a6a92a233326a92a464463b39101ab901c6880d5cb64056a4d54399cb4a3ab64b6caa8c2491b6484aa29f925476723169da17572ab8d13bab96e5a99891c35b359)
(br 207
(k 7 11 0x1511ba474dd93d14d91ba91aaa9bce492a2e88ccca3a4e9da6e4de672d24a9a94748d3b50d0196aa24951d2aaca8eebfc8e722ca85cec80d0c45af6c5a875b93939325114949aa7292c8c92d5469a6aa1cb66775)
(br 214
(k 7 14 0x3552d112b2a0325192a297a6cc3425ca9648ab6197add24aad28b1d0d348d413752d466ca434dd4b5191828491d4895275d08d128519232476c248a8268934305196894275c68d543493a228cb751da8917444a49732d4651d4e896c9d1945d254760229280cb5b375)
(br 221
(k 7 13 0x88a32d525a56c941fe5aa2a6add24a96af49f92396a72929433f9669ac343768b1d3024e52d91923998d540509504b6cd52d93a2221a6eae6a0a0288ccd2d8b88d1aeaaab4b3274b2af459ad46496b0d9285ea5b43495558e88ec9c9dcb63375)
(br 228
(br 186 (br 67 (k 6 13 0x4956347409a6d406ae55d932d9433f93b50db32d17b455448ea8a6ca5ab1ce44d6aec6af6a2c9c9194396a8333) (br 53 (k 5 13 0x5265a84b54c136480cd4d12b46495a54b752524693a4abd286b5a471d) (br 39 (k 5 9 0x287274cd1145c4356a2f50d69c951d24e96a1699939476a32324e2e67f19) (k 7 15 0xd7276bb15599a469daac99a76a9a6ccb1af0b25aa297b4e5095148ea44a911986a86465426b966610b25097268a324dd08aa972a4a32c1232a4d0493a32a11428eb448c94248a82689371a1672528b0d2834925b19b290d4d51da8925474d52b60248db233)))) (k 6 12 0xa6a6a86a3b392a48eaf64771a3faaf0923b511956956549535ab8b72d272a8ccc2edaa32da21ba911852d2157b4517a6aa1ad9))
(br 186 (br 53 (k 6 15 0x60cb541405394ed0942d114d45953396aa29a8dd2b6129cc8c6e97a96c9c86a6a91c645ec9493a86b5a471d) (br 67 (k 6 13 0x58d1d0269b501ab8b650cfe4ed436ccb450d3b96d15512468eac66ca5b390c986a862ad432724634d3b4d54396a8333) (br 39 (k 6 15 0x69a33254746350150cda50cb63f9015acb44065ad926a5965b4554496a3a54d5f50e473926a8e93b92c2430cad458f69d93643617272765d93733) (br 25 (k 7 15 0x1334b5451828491d489521a696af450aaadd474c24b4bd474ad26e84609522a5194888ca84d72ccc223a96a928cb04b0a8491504d126e34a6a3a92a1a9692d8cd94a0a4688a2e8ca3b510c3325ba6a95b0110d45e5a4b646d9) (k 5 10 0x24c9daec93aaea7abe5464654676ab2669daa69b13f86a866bc2ccb))))) (k 6 12 0x1014764f4526a569bb3326a8ea1b51145445556ea6a86a3b3923a868c36ec248ca6e92acaa7a6a48d3b42cfe5ccb6292d5434dd2f68a546672d2465565a4b51748e1ad9)))))))))))
(br 67
(br 179
(br 132 (k 4 6 0xd324e88b248b92764b551d15e64996dd) (br 156 (k 5 10 0x6ec9d5545d311272a55f55676a593b52e872d4d46e9931d) (br 162 (k 5 9 0x4051d28255af6b9a76bb086a3b47a5a2e49e169da872d) (br 165 (br 142 (k 1 1 0x12d) (br 140 (k 3 6 0x375354071a5e6af2d) (k 6 15 0x869ae5d9fcd9afa82a6a8f2d0d93765a6ac045554796c442026ec9e5b3b0bb93cd486a22aaa6b31))) (k 6 10 0x4351d4d4c1364a3a9e659270de3fd8c55d5e7649c4fd1e1627c5a4764f9a6ab55cd9a1cb48ea5b51)))))
(br 186 (k 7 13 0x85d74c113b53cfe42cb66ccb5510bb93d143655a324cb6e9276ac24324d956a1a32dba4b555595454957b39246aaa5a9a9ab33136658dd4750d23cc624e48e34bfb27453644b53991a4fa345aaa26a8ec9d394cef642cbfaaf23475194f927a9d2d29) (br 193 (k 5 10 0x4ed3551c49e76b1a172d0dd92aaa9ace493a724347d23e5a3b92d4e50d4d547475194faa74b) (br 200 (k 6 10 0x135212609b3271ab512f4918b653cfe6ccb442d01928dd9ace492a6b332468e9a35ed539391d9c818eae1b9b3a31dc5c9763fa7e5a246a3a4f0d4b6674b) (br 207 (k 6 15 0x13b4d4ada16ab8ab2ee769891da1c9c64ce49dac72d25a9a9ab331365848593665abeb9c347d62c9a9ab3123cc6246aacb5432468ece527459234751903b5599f27bd92342d31445194748cd1d3f4b) (br 214 (k 7 15 0x364a7aaeb49b32d5446a94996d149da870917b92a8a9ace46a95a8bccc2ed0b24c9726ccb86893dcd8b57e624786caaf2d4e4517472745927278af2e46aa3ba33b86e9928ec9d394cef62172d48d1d4653f4b) (br 221 (k 6 9 0x9aa8b2721a5ec8c93c75190a491e57e62631df46aacb493a4a2f4cba28b1aab3b48c1df474b9686ec95551bb454d6722f66759) (br 228 (k 7 15 0x2724da5a84a672506e9557b451ba5ccd496a6a8ea1a324b96e9331bc593757a7526a4ee5a99a1450d0d93a6a8ca624ee5a49e66d5122a29b248d1d26a8ec9d19bd8dd10b96a7293a2c4b51d49d334e61a3e89732519576624798f4623ba33b92d42cabb9ec5b5ebfc8d1d4653e49ea74b) (k 7 15 0x9ac8d1d0bc98f46278dd3251dbd8eea9c9c8ea2298ce49385d9564fc3647331b22ac319b4596afb12ae371fc6a9bb450c6d9145989ae3b4cf465149e68cee4cd4519391a7688a3285d5c8cac7474fcb455d0949d7b2464a9a8c92e63a3261a2b49d2a4ab15653952c913596ae5ba49443531b2af292c9ca5a3a67cb57a1a64da4f254d6664b53549492ccc649772728e93c65ab59)))))))))
(br 60
(br 179 (br 148 (k 0 0 0x0) (br 139 (k 0 0 0x0) (k 6 15 0x2036537549546972d4e50d0609774b93a133514b9692d5061a9ac2c505574052753e5a9da729ac4449d11a5aaa9acc42ad2d0bb80936b5376971d05a8feabd2d4396a8237676989753564f19))) (br 186 (k 6 13 0xad4749d19254b749692daaaf4451b299a142f4dd16e72ab8dd9986e9fc5b4ce5a84c95351499692d8cb54a0a728890d556621b29996a3be8c85a6aa1a7d3f9692d424b0c9e3a30493b54dd8cd2d29) (br 193 (k 7 12 0x12d25a9cd5496a14919558cb5437672a4a6e4dd499389bda65b2515a609bb351ae28e9cc34c64e6f62172d4ed394d53725a9ac75194f85aa6eaa8d13766b1d15d9ac64465394356a435b32d9f89bc76a74b) (br 200 (k 6 12 0x3745eaab0d1094b55a869ba5ec943055a4e9bb352a28c97a2f65a9fb54466ca6e8b2a7ec1374856d65a4b56a2226099f2daa856a1ac13766a4452325a9ac65ab4b) (k 8 14 0x6ed54568aaaac745eaab0d084b255a549ba13a54ce52d5e933234614058325099cb5099293f8cb5433daa6e91d60cd45297a1b25ea965a2b465a95ba2731d2669cc344fcb56a2869fcb519aa84fa7f2d25aaac65aa2d4344a15a95a86b045db5433d6a65b766b4b099d565a245558ea1a29291a672d435aa1bb394b49dc264a3766a48c9ac9ca4a6e9896aaaa6b1d26a93c642daa4c34d74c746aa8aaacab53667f2da5eec569554e61a8e92d465aa3051d9a9392672d4250192909505394453124f191654d7465aaaa262bd2ad3e9fcb49892d5aaaa9ac7697ad25a8686ece4ab8b63fcb5334264a4e533aa9275451926f2d25b336a8c13766a4b51d2153519649d374c535458c7a31ba4e63a8c85dc764f7b222988cb8ca3a9aa7e979f)))))
(br 159 (k 4 6 0x9cc753149caa90a32cb43455a4f9bb35) (br 79 (k 4 9 0xdd3648d2865a99af4bb0adaa9aac9) (k 7 15 0x23c5fcbb91a322fe67aac9b2bcbb9398c4d9962b4cb5589c2f5565792e3b05dc9e5a80a2251d435063224f2d1bb199d9199a9272b66249cc950d354c63a47612476736715e659dc2bd1d678635d9968b))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 112 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(111, true), (126, false), (117, false), (115, false), (127, true), (131, true), (113, false), (112, false), (110, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
    )
  · exact use [(111, true), (126, false), (117, false), (115, false), (127, true), (131, true), (113, true)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 114 = 0 := hmem (114, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1.main
