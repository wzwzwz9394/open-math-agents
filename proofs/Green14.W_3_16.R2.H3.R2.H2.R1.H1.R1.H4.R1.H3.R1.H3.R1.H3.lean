import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1
import Mathlib

/- Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H4.R1.H3.R1.H3.R1.H3` (p = 107).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3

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
    (hk : rejectFast e [3, 2, 2, 2, 2, 2, 2, 2] g h c s = true := by decide +kernel) : ClosedState e 238 s :=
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

private theorem use {c : Nat → Bool} {R B : Nat} (F : List (Nat × Bool))
    (hs : Sym 108 238 c)
    (hcl : ClosedState 108 238 (R, B)) (hR : maskOf true F = R) (hB : maskOf false F = B)
    (hr : ∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true)
    (hb : ∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false)
    (hF : ∀ q ∈ F, c q.1 = q.2) : False := by
  have hn : ¬ Goal 108 238 c := by
    rintro (⟨b, a, d, hd, hbd, hap⟩ | hns)
    · cases b with
      | true =>
        simp only [if_true] at hbd hap
        exact hr a d hd hbd (fun t => hap ⟨t.val, by omega⟩ (by change t.val ≤ 2; omega))
      | false =>
        simp only [Bool.false_eq_true, if_false] at hbd hap
        exact hb a d hd hbd (fun t => hap t (by omega))
    · exact hns hs
  subst hR hB
  exact hcl c hn (mask_fact true F hF) (mask_fact false F hF)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem closedAll :
    ClosedState 108 238 (0x400800000000000000000000000000, 0x480204000000000000000000000000000) ∧
    ClosedState 108 238 (0x100800000000000000000000000000, 0x480604000000000000000000000000000) ∧
    ClosedState 108 238 (0x80800000000000000000000000000, 0x480704000000000000000000000000000) :=
  ⟨
(br 114
(br 112 (k 6 11 0x16aad49428d6154d29978c392c6485c745691e94a5a8ca3a55d332ecc33164b13266a0a3a96a3225e4b0f172ab97a2f4b12d4b9a99764d9134e52910a5ea535355a471b) (br 140 (k 8 17 0x5e952711866399a5ed44ab947414845ea045e95e96a442cc995e95e23b1342d7666a8487a16d11355590e22b3548541326c19073726aaba6f2d2d333858d160ca326a9e97a95a4e99c4d0d67955165a5aa699a829bc2ca391c6c4dd4f29e9aa8e361671b496966186797abb48e561265eab48f106bb9372e4c759a469985aa642d1b86cbc8da9695899ad2a92e446b461686ce411aa12257730d4a09aa514289b489ba364e956a12eead29e710a550a256628f7712550da522156b31bc7916649a5c5a9764e92ea55c8ab2e44bcab4b5729bc2c4d54728d42449232b1425e91a5599f1b8a899ab4b521699a36b986b2c2ad1b5e88d906b32f59e688cf5d8a9345864dcab54d9612f4e726b325c5b5654766ea3a5aa0a945466e8da82b1a3a928a996e149cddc9ba372385893ca52d1532156155af73f4c51b89c4495a26df) (br 104 (k 7 14 0x18a456b6358b12a4af33d368da56a3067cdc9788aed3309da52549072388a66c30bb508a52ed1b0b10b5d95e619722a685ac4cf314c32e646a5c4c26e1691aa689896a42d523e42a5aacc942153f9daa68aa162a4a526e471161831932b1315292b4a92e4c3116b0a1d470f) (br 92 (k 6 13 0x2ad2d47d1b156a1c4cdf48c919466196617aab2cd1f8dc3c0ab968aba5a4650b551b898cb505378689dc4d2f4ad2947d372ad27285bf3124696865aae50546ab8aa1a999bf39) (br 148 (k 5 13 0x24a98933232370f37d2d1112346aa0cab37d864b95e30cab5e99a5daa521) (k 8 20 0xa1cdc63cb49b9be4bd375056a0a98f9233b87a5ac32cc286419273b54d42558a15aa5a448a1a73374cb2c5166ea38b3a08a2acc9da5e4a50e2a18b379c8a1987372d65e28aa1d85554965b0b132a2826cf2a1194712a539aa95543eda3e94543d121134f1ed1f50ccf6293743d5a10b4ed0639cdc48d061a6fc6c938a149454942c518a8996c4c4c96a0d558d2512408ad548e2328a93e9222d5424a8ad2a43c95291286aa2a29fcdcd5514c79282a692aaa4aab46c2a556a2c4d0b30d8b23091a254a18693a8a86a247937d6a62854e368aa5689aac88ad42258526e2295c8d622761e4898da2631647114cd433121e9196a86a4a62862c8c50d236294b2d43d3242c89a4b1137c97a7619f3b8da56999bf3750446d4362a632343d422aca14548acdc62a63231236398a494a361c3d6321))))))
(br 111
(br 116 (k 0 0 0x0) (br 137 (k 8 16 0x23ca545586399665dad496a845e843ced17b785491e66ced4d476c227697a2ea1265aa0d52d5155097a57accbba2e97a8c8aaed731913e3996e334a96ad04598bb13254912a11e4508bb5c96a8d20c979686aa84a958545234974b68258451aea5d96ab9172d58c84fa3d4569c445842cd724acbb5ecb5424b8b98c9274ae1e18b4523c9969c241868b93e32ad473336c25b9410a15b99b192649110651ad5ab210579ee7697a2e2245b9ec3d912a727ca995227d3a9749841aa4ad2d4909b42e542499ed86c9) (br 149 (k 8 16 0x10ea35c98e5eaacc932ca0992c32724f4bd88a424e45e99b194849e98a5ec4455a64c93dd342553d485562ac4252155a8d33ad95b69a242a669a775b55a5e4fa5c87a6e8e9a6156632ec4ab0cd321c969a6a34be22a0869c4642a512946696127446429ea96c313d88a336350d560b556c8635b362870625b478fad6ab51843b0c10d56ad90e99d7d474ed9617b1169cfc55a8251d414a52f33632939198f8d5426428e92d30d4134d2f88cc434c4bd865692f5a97a66c6511508535478ca8d2f3357315) (k 8 18 0x28490c5c49c652743c8a9194b52957d27495213251d9d92d3248c9933b8f93b276b328ca54561e4bc2cd318ccee96c325c90a624549f86aa6f2128d422f532b38c89f4c4b721ec31cca35c9924848ac65315dccc26f1f57e128a91d0c38ca3b1f9d93b186948c354e131fa5a662d44b642a10b959a66a6c651115696a3309121ada9ac98bb2c297374a53326f3b2ae2e2965a65eacaf4ad3348aa63338caa625e99c650f29b17648c30a1b154555d4b94cbc97cdc2546b28ccd598c9a6c5d0f84931464c5424a11324ed8a21d42a513b9790e35af622d3))))
(br 105
(br 116
(br 132 (k 7 15 0x22248a34ab26e869562668da5f15196aa995652ab450af13492b38be9563ac4a4a224aa5ac30ad6195e4ba8430e9a49c97a36c72bcaaac62a24d2ea91114c90e55962468872969f2ae9a23688a1a89556b6214cb2bd614b4a124ea2a37118aad48ba36535155a952cd) (k 8 15 0x505254a4ad9972f4fd4b152a5cec9fcdc2ad925494a5a9972318652842d154d2329d589214651748d6a14ac32b4b125c9331caf54ccc2a68abaa4a5aa67391269795e11a55a7f1f2bd6a47d354a52f6188b91997ac4a565c544295257a76242af1564f94b1f4ed6a112af5955715f3f25c6948d3b64c6c2251a5595a2a5322953b2771b237454fc8d27e2a6472d2a69b91a4c93f2715646c556a2a4152a548c898dad44ad254c52746d8f15588a92acad28ab1688a54dc5294544a7e3da632711d4c5275f6568fc542865668a632d6191525a90ad59711))
(br 115
(k 8 19 0x2ce72991231ee372123690c644893250a3290c94a32b459a6214d5a956cb28c51ab52f9392f8ca4254d432aca325e5e9663d92ead8fa1e28a36a7b5b5a4894c44a5374cd422f4a127ac998d3428e62a2a7299a7b6b2629ed944b91290d6417a559334d9894d44d4c4e57a56cd45a8a329e632f8dc24242ab30c872456a12722d0f4fd2136851918a32bcab26c8b44966b54c8368c24cc8485242439026193eb5508484509031b4c922b552842932794bc8da1e91a56870998d9364791655a8c12e53c6d0e9392390b155223f0949d2f569210875490ac52bda311146668a1142266a1a6a531b84a4212b5aa86221665acbd494e44bd298dc252111b4ad6a579665dc455215292a7288b0c48e3697af5a31525e65a3623ccb5e94d46529485520af2a63693a1e91a3cad32d9209791d51ad4ad2bd525dc6c91ac6afc86230d)
(br 134
(br 100 (k 8 16 0x274a72a4b509f48c972724e8ab849ed7a2f6ae17a7b34847a76ab1532327d5e1779ccec9f4be3e17a579ec8748cce0bd2c4f7391a50947ce28bc6c90a464e51e4e4b12a4e3252aa928168aa8e926c55943cab325256422243d93e91a5f21a289ca051311b4fc979ca32b10ca46cea24d594a93b92c853a27692a37231269712a91acd5227e9196c4f9a491aae772bd6a4bcc31269717a57ace12ad098a32bac6d6a12331275595268a25e8bc6e7227e98ce497ad64e25e7b21c9327cab25f5f16259d3fb0a3697c8e424bd6b57c6325e7b21c9323eb5a4eab0b15999d98c5e12cb) (br 88 (br 136 (k 7 12 0x8c927554c5495535113b53527ae8ababb0249ea210e55c6e7eb5089166b2554554e251c6d52a4d14ada62232a0a1595194a0952c55549fa62b58dce428a48d042b4893ce954a62a4a4e4cabe88928c6732d6b21) (k 8 16 0x2f2ac94b9cc6cabacaa327a456b24f5279ca92cb0ab21c5ec8c3229e96a5b6ea85a88859cceca38d842c6c7b0753b9789991dbab2aaace448a3ab2aab512948da669ca5f1556893a7e8dd4446ea2baa66b54e45b6462965f97c559719139466765593e91861465151565d9364f9e49d5691d46c8d9272f237235184be767b25e871339da4c9f24eab57c8cc8d97211312cc938ba4e8f91722e99a4ca6c7d5a57eae2675b1ec9b2ec359771352e5e21ebd14d2cd3155d4c8714d8f90e1257b2f17a59a63178d83f215775745067a4d8b54d6333123ead9ec28d4b4ce2e2565eb31455354b9994552e5e55c559709)) (br 136 (k 7 12 0x13d62aa41e6a2ad166b4aaec093b4dd27a88ab49e7eb51195a93b49d3f4f4ad165535d11326d2f16a5197f3895b1b5484f58aa92b43895ab516a79aca93452369e922236a9b482d49f29f52a918d54a6f27a28b52bcc70b55493f1baea2451a5e28c54a1d7715293c5c5ecbe364bc879dce427d8a1e54a12346e822b6d2c51e55209b389236295aa918655a256b21) (k 8 14 0x18649a2e2149397ab48b96a63c6c30d5a9122e54d17558f2408ce122ab4bd1e504810f291568972cc7b65af4225312d4bd25cbb29e5e4bd5a27c872ad178d996c51094989a4f9095e96a4249fa2a24e132f25e3cc6411291cbd862d53f211264693f575681753b978f24aa3230c9f90ab67215691af53b2bcc52b5218d9150934ec9727cb356c851b9285ac7d65045c7d8646a2ead23630d5348d1746d5a7715697d5cad8d6a995663a4d46424489094ee832f122409155e95a454b384c6c8a967394950aa9))))
(br 132
(br 97
(k 8 15 0x4d96aa11614c47b50936bb29c44b14c908515647902b544a324892a2aca991eb54a542156b554855a253112744a633962a8c50a2a27aa326c51a84915a91526e4da57315553d1956210a894545954898ac47b244b0922892a4e2284b12a64b53949d2f4dd534aeb68908989a569e8ab4dd633162c442ac9aa8b29a19458893518c2d9d4bd52d2b286ab1214e535506869ea6ea594352e5e4d5294be267bad893d6d7b5ac2b12d5317b4b0a4c9e86acaac26a89324aa1e91f4bd13429ee9a4a5334dc9ba2699c7d614ac95ce450a3e5ea332f4462aad)
(br 151
(br 152 (k 7 13 0x2cc4492a194950d4a2d35115082a90a6d24532bd31c50932638872969953890a8576c51664591b4d9462f94e264b326ca73791a26539244c7439434fad427d6a50899214cb5989953b24a2a8229745519456593256d1150e6e13e43e6cb4c5e364ad1b50d8eb1) (br 138 (k 6 10 0x544af98eb124c27c93568b56683d8c21a92a56a857a126ad25553610b121e3646cad5e8e6498bd24d1e27d634ac939b98f19) (br 89 (k 7 15 0x135645791326695258a2488964105625a99a649948d922a891bc8a8296a6e63a529511a589325e8b132cbd2b88da267b31840a14b51cc974fa2e52ef2ad0915e99a54992264bd15c6327d1756d844f8cd25c89a1c4aaae7b0c933c5ec2a10ad54d0252e8a52e6e63d2419d5725c73a985999a265d56544efa44c65a1c9f1ee369b98f19) (br 166 (k 6 10 0xa15e45aa247b16a514b556d8447b2e5dac62ee9646e27191295a57dc089ba52896a519a09534dea2b0cf4adaf647ac263a6f49) (br 173 (k 8 18 0xbd2d4bb0b13283a52c519ad1b22d12c509b22cde3192627c934d512ad0b1c8881444b2b088f2a49931ca32b4a72d49bac5133d18a2b58ea9d246297a588bd2c4c7498569cc569626f126634b84467a895b56128549438d4334c52d53e589921962d936892ed2623c854390c095aa4b149b15129ea922247d4a4c516349379445e8c59487e318ae54d2946cde43a925f058a52309224a622899e894a26f2b0942224713155331e926d292639926684992264ab58a26a488ca42ab44992e56b14cd525425188db14a9cf549588a114346d8aa4c84912c5767b) (k 7 16 0x4989619a335746d6b126b5d8d4b44c65e568da969f21c489425898e5188f24d5a53899234632f4875a89f13ebd18c8717645a4d2e24c8714e2596316d213789b4990e891a91b32d4b2ec862329321c5a9464394e514c758a24a2162c5334c914365a96bd2d4bb2f862ac4c732462942bd1324697a43ad4db691626394644d5a1cc8f8d65dc6c4a45e9b9935344d2e7b))))))
(br 139 (br 138 (k 6 11 0x2c5962c69a88a8450ad4a9162aaa222c5115572246d11c2895bcab5610cd2d4ab1cd9614b4cc499b956b1569474909bc6d625e99b31) (k 8 15 0x2a4992c2a1524952a7190b1658cb569435eac24dd215e4a158636888b5cdca34a59a1e48cac42b8d22aea654d37524952851958ad456a36c0ac244e22bd0b14867a8cb369a8929a24e8612ab124d762c31b4442c5612855a9ca22586374d5e8a9b2ca346d9a629ec47d33898bd4a85daa7432ad622450f4ccad9c96154ca2ce5835cc60cd62b8af5ddac3363e2b9774309f9bb06a9a8a94ccd9658454d152951858cf4ad1539bdad6344e2208958902254ad5e489658912c57a4855e2b53788cf45a9526495aa7d844dd29b0a9ea126e56a7a88d5636b326e5593d16aa2ce5612c255a529bd0ca9a5255dac58502a2a53330ab5156266cad96514a1a26ab4a54610255ad29bac45aa8442af455a529bb162210b6567581444bd3243db3a1376753cb3658c588d5488cde3731)) (br 163 (k 7 13 0x263271164f5615549cca55627b5b5349ecc51593d0c157398fd2c2ae86a5cdd330b0d6c5d96b4d10c55a66b31571556862ca5274c6231313188a2a2229bc555756cac486224455b95a9a9ba9699a7287) (br 169 (br 73 (k 7 14 0x2229ccc4ad4641bdbf5859617b314f6231f1969cd3c939274494198d0cc9aaebd858922ab98e55976cb444ad93cdc49d969cccc28ccd4b95b88aae2235b9ca862c450c453998cac2b511ad8214f6ad444a3a6862c44db0f) (br 61 (k 7 15 0x49c398bd830ad8d90c7f0911b6deab898ac55993946ab1675855513f312ee374b1390862b97727a096994a228e927aaae696d0c32d112b4c7adb065dcdc4a942535432656250d8a2ad5a13155ac6220e2c551c7c589425e95b534b3568b1889470f) (br 55 (k 6 12 0x4c44a99a539525698a89196970e625c815899ab304f4c63c97698a1636214972cd5a262b12368fa573d888954783a8e62792f1f4ad96ab) (k 8 15 0xe69723643d1fade3c0b43583f1f4d0d6b34c45bd7314f578d877a1a6e10b1b28d430e6cb8f847a24b387ddc37ecb8fa869b847a261f5f0ab23c8317c733688f28cad21862996a32ac734b85e91eab0be9991e0db2c7f20c9b448519569b97c4720c7359a7c1aca755862962ab988418e69f598fc1ac7317c8fa66538863f8e6224be9fa68534816595695a7d5f0cb558ab8fa6f774b91132ca31cc47e7aa58a151aae624cd664b27a106cb10d2b26d5b0659dc9b1ad6223e9bd367a4e696ab448731b443224a5848c6d1f9eaae620e24ca7d665726e56d4f55569464128b310c5f1dcc63646d3125e5618a5aa8c8da32b12553d02727e369711f9ed34145629ecc425d6235a6e87acd5663)))) (k 8 17 0x9383171eaf13da0a6abd27b119b8aecf46b5beae175c2ae35b18ab0aaa6b2ee9e4dd394d63260d4b26aa6a5288946631b27a27a575c6b6c19774311132cad282891b6b65d919254a38aa632b11b50d11b7afebba4e2456f5dcae55cd71311350d1dad943a6c3c4e5564e652222b5d6c4a6b7392229ccc515958576ac6f2ec2ae8294a9a15689ad8de8ac7e8622b2b9b9454dd2b9989898a94aac47d2b55aae4bab422458686abcc5564ba57118984b69a8ed0d2b8794b11525cc719e2251a8625d972b22b374cd0f43d7c32e8625d314565656d554544ba8644529486628acac4c54dd38aeb8b1e1969715b151473195dac5ad1295c3d5693))))))
(br 136 (br 88 (k 8 19 0x22b49224a94645496b535bc58555243494f676b587b18a9321eb65dd14515212a4b59d85d9673b8b86755e562a4b5a9cdc8ca4a0ac214ad2651744902489bc5f07715a4c5a90a48a1e861b4b31a256987151f94d56c958be539133f2ceae1264897c3f13c772b6b792687518854946d24521117a1ab7153daac0f7235ad5629a11966aba98894f4d1464ad272909ee7624cc32aca32de8795855d4cd6c72562cd3f9daee27e59aad2ba993d5555350d2b8b8a2a763e95b3d152c5284d10a99ed56471b) (k 8 16 0x15928c5246242949269214c9228922e618a930caf214a311a9944cf4909464ca84a2840a44992a5673c8910f2b2a8a9296a60d2948b0c5aaca92a64a924e4230cb32d4a951ab42d63e9295b54d1b1aeceba85190e618a352aa4999e847556474879da2e28d86a91868ba448e9129990b142a4995594e1454954642aa5151461533b90a9586214a94555a5789193228c875288f28cc344aa4909b444a158a2773f45576d124aa29125496a9ca2a464b51e44291ea93443da667a4f49e2b648e373db393b59cadb069d9a29eace91d047b30d0ebd)) (br 141 (k 8 14 0x9596cf4ad31525061488f24e99a48d1723ea32b55329057d4d1748d3b64ce42ad122a729476b64ed259f89d97b3d1ac7928ccd91894c8d1d2962ed12768f88bc75a249682b129e536861666693d5893d345927b13d5e56254ada689bca69662ccf71721e76142688ef8159468cb53b0c92aca52c4a9578ee282d196cf647210594f73b1f81fd83334f68fceeee1833dcef1e13619a5d93d133dcecae19a4f0cd8327a2cd6251aaea60ab2bcec324ab9d8fd8f60d6b3185694a489a2bb31c8f26c52966ab3785bc86334ae998fe53ced0f19) (br 146 (k 7 15 0xa891396a8a66c8c91aa69acfc61c5559115335463d91e2a5332915a1ed152532368d042ced191a2a59ce42753933646529395062ab112b2b4516724e692949445597e462a661d35133269c99b233d95345d66c913f95a6625b4d37e96cfcb3a994d4ae2f1902acb3c5a9abea8b43afa6a95a2f21) (br 161 (k 7 15 0x151334589a25492345d4616268ab4f60c350ab4a94783d962ad4cc8451642accf44ac2ad5a0eaad3d91f8b5f53790d041ccbb28e42a4cd44f6469f8a4c8cc3246ad9673b45e43392468b8ad588a357c1575b47cc329d4723147176885590e479865eb4673150d130d5351cb45993b293232bf3f2cd5a4748e8b39d9265353f618ab30c9391a2ead90a5ac9) (k 8 17 0x4f4b113a324b12a58e49e8b21242a4cd48cc5448cbb4ae428ca2a5ac8f54ca491a2a8c9232cd15339214f4a62c6d619c535ad290a68924655acd320b19a97a66c6456b242b33b21cc39fb4459ccd8ca3b6b45459545555499dd6c56a7a8fc8cf63449e99b1d0894fcb359d62669339ec651542929225150c91ee7721464912a468919449193da651f39162516429494d4fcb356c9099aaccee73571532bd138ca52232c345d520ab204991ec87ada3a8ab4491a7e4fc6456791d6d4f4ae2ab1282524d12be468bc84a9a2e99c6672a3)))))))))
(br 102
(br 109
(br 135 (k 7 13 0x45c3c8b39c937586324a5464cd1748d1f254ec598b3284a512eb13150a1ed3f25cb32caa5166715d8599ec5319d5e25d6f12ebb4784b5062c5423d90f4d4a51748d471b04a9e57728c51a0c8d44933234a3ada7e06533946832349d23d4a26c8d16c4494639a0d66b7091a76631452e1bc44a5c8d1c481285662528c8eea11423ca055e142af28d7247d3b2bd6ed5) (br 132 (k 5 8 0x14f226368584298b1b4a65e4bccb42e5aa10651d6aa2c4bd2350b19) (k 8 26 0x11942ca5c7d2318a388ba6a85ccb42dc644ee325497257c8c214cf1ecb66596e478ceb795e130b18cab25c8948cb125cab2370b350c8599ed5b2f232d926f60ee44a8448c648dcf867a851948c50a4694a3291c685ca53232854b26e9da5e4971acf923193683b95244a849723e97a5319058a84852bd4e67c8d4625c794a4b90a33b8ca44966a14deaf1b252ac91254a6e47d0b9689bc6d0b4bd149182471a11ef647d294bd471910659a87371194a71a4ecafbd947238dcfc4dd5311a48a9d0b33ca39185494648d55250dad58ca8a12e51c6d1f4665b3908953d424a4a92848d9189d92e4dd4b850bda7a5e9bc8cb9a464ba6f3f8c823d1ab9142a9525291e49725ebaa4a8dc665b3309b225425b8a2ca5491c4a93465a0f4c52bc514b45898a651bc6a98aa19189e85a478caa5285372c325059a8471a6afa9eb563321)))
(br 115
(k 8 19 0x2d545988da3da471b1fc972a691c3d2707b8d96f1504cd8c8329a55e63538dc24354b7b1a2a16f1b2045ce16738490b4ed06356668b16e6aa66935241330922a91ac484abc5355384ad5172470f8d909a18455631b2a484a4687ad666a310f8ca2a9496207b485325e9631b4e4b784aec4c52358899947195254122f218aa5208f585214c97ab50898d976b7099254975a93e810a31fd122f8a3275498aac612cb)
(br 116
(k 8 18 0x225424b8892ba6561449a5d6655d3f13b451fcaf5e8af5bcb45794a5497327089508935794a5bc8422ca39ec5ecf645cfd2746d5e6792d25d665c96ec927e4b9925ea4e5cc8c194534adaa478d523e5a9389dcb6362252b9aad45c93e90966548579669559459d545968290994855093149d21166a19692f13f270bd2bc8727e82389431b13ea696f215ac242bca948cbd2ce5a6496a9092d166b584c5c2525796a5bc4e5a2e4b391c5484a4a9091b11f8dc85155a8a5a37094966e09d5791b5096a5bc85930b)
(br 135
(br 81 (k 6 15 0x13950d3315238a12589a22ec242892963e57a5b1b1298dacd06265095aadc5b9ec0a5b5c7d2d8da1c5d8a1172b58dc5c54893285495893946ca12d5722a5294e4469074346da323) (br 106 (k 7 15 0x5bcec2329ca3a94a428714e359ee76252b7a9a2f1b094a427b9dc4c24b41648a92865250d3d90c8c5fcb79d929486464945492250ca41ed665bc648ca4b2189a4c08ab027149aa4990cc9b49c915352a526b10632675529566a18c818c3759c65921c44c993190b32dd92950a54644d59a86430b) (br 89 (k 7 16 0x634fd1330299a27190c985c841bd1721d9250a125346f21e321ac26f93536766f29ac9a77a70df9b17a4e5299de3c85b1e87176b78c94850985ddcb8a9a5e8b7c651d4a677531929292594a432324a90c5cf71b13a5e90a328912151a46c4ec2c5c90b649948d8ca833384daf48d1254da449d13ab92a4e60f6418952e6768bc6cb6b7) (k 8 16 0x4292a49a873b4cd171194cd62a191568a12b7266a18aac252d48519324794990611236d355b455212eca55bc2c56e16192455a30b5b91e9b1335ba2e24299294b74544b632a0d3617250996494168a43232521ed6b27e8a91b2b1a284aed6e1a2bb9d92991c4c4fc2ee3250d3506a182c5134d0e6419eca516268a12bb5b97756d334387b17c892962e324a94e52910a50c86461214c9195e96f4d232a50b12a4a14b5254869a29f194854a4252158eb64e52191a6e1646521426271b))))
(br 132 (br 101 (k 8 16 0x21697c5485554991765991625f3761c9b91c6f57d2627eaba4f2f3d90e4f82252b99a3690cdc9aa57198b87f0f6598bd8aaed57132af2aa2ccbb9bc6e16a104ca5485b08c5449152153610a454ca26912b109d448b2bd22a42a845b9125e8f6998c82f4c597aeeafa16a196a0c3495e59850af4de3a9020bb85a975320cf6102bd4385097a97cac4cc495c97b5f03b97a99205722ecc5508a159c2d261324ae528da852115e814fa5c5cd322196625c9b266a18a641a2e99378c645d6209a2ba64b11471743881236a118e579762bcda0de439cc834ba645d936b18583888b6291b2bd129908f44a6c4491e952c56eb5) (br 141 (k 8 23 0x13367cc4194856797b610a9679625db155327d0b09898a6793e43a2ea31469b2ecb3a588733d0b4b84cc7cc5284af166bd4185095ea32629e972b3142bbcd8872dd1d42d17c88850b367a168ba8459af45193285c7f0e1bc8733cb345d0b1c442d159889f42e82a10a91b517475465db16fa05ba1689a0cf45db14b9b9ad43159e85828d42598eecf15f1742c54add6b55142554a120d361ecb7598af5dcdc58932ab8b35ea3e1625cacc8b28d3e214b32f50e11aa32cc519671f176af1663c976bd5b8147154d5665d96aa10b7519371f2f59e2bca12f499966b716250a14aba62bba66171907b25c50b3d368984aa6aa12bc67a14429c51710a5eadd66c9) (k 7 13 0xa0899216672f52c2852667a8c4ce5f615348b8f7432dc2d5534fa2e2322665a45d6abb252679622ee3213e5cd056a2ee5aa3978a3324b55bc4c2524e9128b20e6625aa5cbcb750d46b31065966226b194b69a24eb64b54b4de5ea1846ccc53632af20c2ce663d95ec9116b52ed6f0b))) (br 138 (k 7 16 0x1232d4b710691818d662955ea115e49ae457b1e59ac5aa2748d2947114d8da665c55ea10c758a2405d2cdc5352f48958a443aa9a31d7ab9658af24cb32e443ac56f190b1ab31b31cb92a63226f195bd0465a5e6a88b97acb232a5a5ad55c96e2aa9b90e8bb2c65a4abd60563310a98ca46465236596f2111b8c942d1) (br 144 (k 8 17 0x125069996625d3a0ce9927491224a92ccae236b132897398a932d8e2664bac4a96ac648d8b165c8c232af29ca92c5aa15e992a4aba9ea6c66362331b2648995258b56964cc8c9531b91842c6ccb5a682a10a58d8cb5898e54827aa6ed63296a471b66431e338b272a1a376f205322c4a95b850a6539050a26351969a9ac653d6aad411258a15399eac22152a50a32135191f418d615994254a55aa3547d254a11364192a6aad4a94c9312147b0af46c7b31ace4a16649b553325c99898b3098c6c9d449193ee0457c4d6ec9) (br 153 (k 7 13 0x68c64276aeadb19c2acca096f59d378ccc459a63250b34295e6a8a7c65972353450d22d7a56c297a224c2a9465a366a96eb32366acc6323549954846d43495222dd435ea57315a52364a824c54d48da32d) (br 156 (k 7 12 0x26ec948d413442e37759859ac551504d1a6955214d59893791c64578ee65a771d1129884bb14d516a6a9644c51a5aa54a8a833512ebd5c952494894644aa3244d84411725a966ada46711172f6365c69657cc5416482dc5f98a348948da32d) (k 8 16 0x91ab68ec6cb70a164863b264a5c86395f2524b432dc2d4972bc5b31d364596745e7b1b095164bd658af46daa5bae65b310cb508b9389225445293292a8531578cb14a4b93a992e5760b338b5464967250e259b2c4ca45316381bc9761e62a693153cbb39d8c648a5535315aaf62769bad57bc189acc5228312ee1b0eb993125d7612e5dad49141d4c5e97232512488b51b4c9a454231d622bd52b30995e94f579375fd4f54d97238d84cc945994a5469ad52dd311761cc43a98509b4575d45c952af5984b97659ad49896c98a45060f64caf4af91c6e97190a531c8d4c5239288d48ca120c98aee3609155e3652c656ed11314ed92ac89297a5b8bd5ccc559969529aa3b45))))))))))
(br 99
(br 112
(k 0 0 0x0)
(br 116
(k 8 18 0x8daa55d2569eaba93ad45a93793cfc9196a16255cde37450af1ecc324e4e46d7a68cb42ac975495a2656b2122259a362f4cb127349626197ab516a54a0c8d9b893a3690966b5a08569535514d5ead5358c84fe56adad4adaa65a5052d465311312be828cc6c8dcdd570925a1165898655cad1b2a22ae7e33a372324e4ad2754a372d88c554b16a4ed4f2229aa964fe7621a5e4bcafab2ae4ba7e4fcc92be5c888c920cab599114ba9c2a485448da3de0c5a97a57d6e365143daf4b3a6f1128b3b10e548cb6a99249c864625d1948ccb1165195f1b9991946c2cc972e4d565927230cb24e46ab8a85ec6e130d)
(br 132
(br 141 (k 7 16 0xf6a7ac64ca0c47d124a902489324e888b155247d5aa32cc5cd7b56d1f2be6e15f37b5865cdeceab82a557414544e6831f5dd670bb5591b3704d1a5652bd670f3268656d57b189ba828cafecb2bd5799c2c5997625d962b45a97a9897d5458a54d045898a4455a2a55e3157b0f16a5e95a549471932557530cb1763da164daf63258cb5976a6ace6e2cd932f) (br 133 (k 8 14 0x17a5496a62cf48fa628ea325aac462d649b9219684ba6259ad535456322cd92324973dcbc524bda1aa64669a2acb54644ca2d1254d334ba2a29a58a4297c7d662cd5ead1664c459a2aa6a63370c59bda44dd7d6a12e56966b5a089ca6295d0495a6337558bd4f44bb15319689ba5b4d24296ace9bacd6987c442549d0da44966991123292abd5a8258e6991ec39ac6872cc62a4d2e2c37755c3192655d671f2824865b4312d465313c8c5aacdd56cb) (k 7 16 0x162a3286ad1464f6d6a39414b6628ac449591f1dd572f456d3f8f97d2b16a8cc555a087a2aad1c63eab4bc55a2c55a2a98cae2229b0f46423f0f5693a54aad46c325e4fe1e1563da8d4730c61aa6a3ab42656a87d0d2f95aec2b63e97acc4bd2e5aa862829bdaca6d7ca196a24d6313258a8d43af8589473156ea72b37ec7c9d56cb0a34990e23e5eab487a8d8622b194b48ca4d9733)))
(br 133
(br 138 (k 7 12 0x30cab25c56a4aa4931525131110f2d56321133ab996a495e524afac8c3bba631916a25549224ad889975548f46c2adaa8dd64ad8caa42cd2e2829591843a3ccb2b632445198794b25456b0d6ab925a458f65d8a5962d546c712b556d1) (br 135 (br 136 (k 7 14 0x132b93452517160d5fbb8a93470a2924aad4ada6ad35915596a928c94392ac6afaa65556354d198d94391d9c186a934461ddc5ae4d4a2a45aa64b95982ceef5357d435b4a9abf4509b30cce30d1e8dd8e464e69b3d092d1522554c54646a9e4859c84ba4cbb30cb35496ab113b9e89747ec692a36b382396aa50f74d1aa5aace869589ee4d1b4ac7b2a2a4b1eafada4e549a2d0e4721) (k 8 14 0x13d5044e5455464659c945067b2d24aa191256d249e96aa4891a94bb628fa4495a48c3eb544767b39059cee7a8fc6c50d5b6d15b4949593210b392859b551b224ad126c51393155b4927257c9642b111b90891c85aa121a1ae75b243239c891c866a156549771b15b9ea8661a473996857a3e58e5b2392b445d9393453256ae4484f647b26bf8892b4b12e69a5a4ad1872bf26bbacc5472a5cadb4d9c80d88ea51ed4d2ce4a1974de76969538f95eb326e630c645d8c59cce3719)) (br 150 (k 7 13 0xbd1392ed6a6a98b1118a4ce32a0aa42d459a5c4b16a634c8f64789188659a5d9629576b926e9792fa084aa97674de624f52f8cb244d8a994c631532355976d10318e64f566998c82cd6a548f319254916a98a4f52588848e3688aada22ee59a473d1a3314651f0f2559a28cb552f4959321) (br 153 (k 7 15 0x8750c6f17a659a3675fc464de1fa9a68d5c22c9b2cd238c99268cbc1625691b5a922a514aa9126569629708d99657a656a56962b34c63246682196319265992eb12a646688c32c424cde18c8ea5acc9724a8dcc48dc8d9321) (br 156 (k 7 13 0x22445accb1b0f31131399862ad674b166a5a5c4ba622cc97a5ad4325124b966a6d04498f624e9a618abced775994b98c6432ec612665a23634ad432c777c9a5e524afa5c8c978445625ceb25ad5b9ecdc8faee57d2cbdcec5062258a4252d7b8c9932f5995b4de862c488a4a8ecf45e9972f91aa71b) (k 8 20 0x1192e4d132450d2f2bb3d88821d331950d3d25491c3535476a21e497a6f1198a821575348d432ed6212f25646cb2ccbb52d724651d64ad48c97248d4322d9268a7427a55c449bc654d52d4113d506232f91a86358b0aaa56c45252e452c65665daa4399865989332c1edaaa196765a3650d0d58d2b525478891b54aae460792ed62529a254aae82176246cb264ad46d253cac4429164e96248cf2d51aa56aa48d9253cb444795a2c5aa23cad54a5e32224971578da5eb31cd2311f5992e91aa42ceb1a3697c8d965d986b11664882ac6732e7a95a5f634751b91c456a12ab348c4ed3550d669593b47d2b4ba6250e46d52c6ab9672f2964b9672512f5995b2cd31a1a471b64c842873748e224c51d64858952a4c8c91d048da5e166ad165614c5aa92b264345))))))
(br 136 (br 135 (k 8 20 0x5d4969521e6425a8b5c9a95860b558952c326e9a4b8c1a4247b0e7e0b533a863db0d673b1264b5216187b59ddc9f8c324d432cc61a86599ee76ab29a9f927c1ace23eb127f599ddad5f25a4b5769f94309329c8f528a94f52da6a7ec326c4dd4d3da86ab0f6a1976b39dd4ca6a2a9f8a324ed614aab1ec9b28d77a98932ac9b9d92d484b516a5c8672b4a354d3423c652d6ee438aeb5a873f2b2baa425d7071561cac4ad4e2c5214990e8f8c18a790acf430ae53a3e7b16229ecf6b5591f24d360b91e52646a3e096931ed4f2b1638f926ab26d462ac539ec9b28d67230a78959ac9b1fe9d56166abc7814c43a9ac6ab29a9fa0c8b26cae0a6ab22c832ccde2cd83bb851aaed60a0acc9b8fced835dd0e1663d9066f28c9b136a195c4b96a53e0e471b) (k 7 14 0x29aad62478f64d8a951a5f232eccb24eaf849946354f69daac5a9aa9b162cb91c8490ce43d8a98c88713b43acd6b5a8835cc5893254cec4dd414663e2c72e53acca3558b1156a32e4cb0de55952a70de1faee9fa4e54e5c5994e4d99657166418f64d9fe471b)) (br 138 (k 6 11 0x25e61ccc8c92297897c659692a525cc8c0bd91ac4a95de32b5a6255c6c235464d88d10a5e91a5aab4d528d862e52646447d2d91b445791f4b549494bb4acad68d0d570f) (br 135 (br 141 (k 7 17 0xc91624697aa18c92e51f2eca71298f92999a1d664cc7b345365a54d29a9fa0c3250a2dac68f94eb314d2ce428ed0d573b1664d88c92a59946a9166b123e5e95ec9077968a1d6d5e69e3ed15585899268aacb337d4c4850e0639695e5ed6c1b60c5329c4355868b2e572b64313642a9c9dac4f629d8310d3341972156d12a4b9518af4cc37a9d6723) (k 8 16 0x163345354a58350c534a550d56add4c94dac162ad4d4d54952d4a4c92e69a29a94b36a360d6b9f8d12e4689932d14a9f9661471fc1b1f21a1b0c2873f535860fcc350ca3598de4fcb343ccc2be424f4958998fca42154ead95e315272109ea3ed12e5472d9c8a30a751b0649ae7210b951cb6862bd2d1572127a8695e49966c90a32ce42b115b47d652732d5591f61b45aa2bc9cc7d2d27aa5d24b30b1c7d2d618b1c7ca755b4447d5268ca64b23121464f6053cfd8659a4620cb324d2b48d327b9c8599164dab4ce4a51db591e484909a2ab4d48b2cc59aec48caf90ce48f4b686286b5c8d195fc29ca594a3a8694d2d4a590a32272bf99d6b50d52c3090b0d23338f6a1acdab3b)) (k 8 16 0x61cbc4e4d549587270ab4be421aa5895b3b24453677278c972cb2a251a52b5a62122a68a5a9ad54c9ec2447b6a93b24d579323c14eb1244a96aa8e422972197848c645682cd348cd8441a332f588b148c85292e59692c8c9ba460de65cbc930b165c8cc39089195ab364ccc13759a1c8c972aacce7629c59a6651a1f3620c9b28f064cca325816a41acd0f19136a92b919484b93182d4a9505772456687648419471913b1b566c93d89db26d62cc27491658f64d9471915e5e946a91963d946b90f62d95e5eb264618358d62834c4c92a45895264accc1a62908c9ad858a14bd53c8c5e8c998dad571b))))))))
(br 132
(br 93
(br 98 (k 7 14 0x142b724d0f226ab36c28a966d88da52a12e4dba094b5055622ecb44539968659b8a1a229ccb4a7cdc6a1865ea84db2e46daac873117a4c65225ea15a53f96850d1bada7ea19b9064445191e44d6e5684988a8451a65567b13932cde5e8f643d0b44d26444ad44d1b559b697) (br 92 (k 8 16 0x12a932bc5043799e774ad421d63230ccf5a92e9b836d6a30a66a124d332f28e8b87717d565a9b62525b57d4b093505426d9332d2d4979788796a96cad3336e72a321e5a92b4f49542c99d35434bd2657ab48c90b216ab33cdbb98244f647d4d0b45cdb2b55e132a123251aacb5b291318d331cca315aaf3bc6c9785596a4ba1f3d1425aa628a92ea322ab126e9fcbe562cc59cf4b14be1612e9fc3d3726258c2c87c5ccf4be360a12659e4b966b557c5acb627110a313a8cac48126497b3d4224d0b2552e25e3c8d6cf42d6acb) (br 88 (k 8 16 0xe30b24c42a6a534bd9894daaa92515112151522e4da5697d257929a49e868da235513632cc66e6da8442cdb8d93d4c497456229c888caca1c6e6e142899471b05f5693251d0c8bce696ab0be04eb2ca331388ca2147f17d422f4cb8685e8cb311559b956955b49b95749051c5cb76597b0d8a86f2ad2e6dad44dd0d9790d36cab519154e55a5b96f2ac5bc2cdba68979566dd943d9566daf46dabe36214bd1669f994a110a228aaba9e49796f152d597192228d9b630cb736ca9a868b88324d43859866da274d2228da266dd6cf644d0b24c90b6d2e23688c2c2f5552863688c5cdb59c3c122858d96e29a55c6d0f42cbe4cca32dc99ab285c6d118a851ab285c6d1136d2e43566e7) (br 94 (k 8 19 0xbe8688990a418cad49743ce74444b8f622e61ad61a2dd0d5588d96e9544e1e2689710b8da224ba2aab3e835964411f4b0c4e3212aab4655a15a954e5ce9121e9695673984464e7988c22145b996478f64ba54ad39d2269262888adad27b25d312722e9330d1f455a7e4b99e8aab44c8eb19132e7489e41e6325692a2328592a995a8c3878ad55a04b6a325a8caa29ce4ac50d0731524568ca61a562ce1658459cc637372c69fa675f14342c65b0cb4b0a6ea9a363cc665e12e4db2c6706641adcad26445d965b95a4c9ce79a588ca5b2f12d3ba5687a32b721e9913545549a0a1e8cab456c462646ccb2651112d2d51e2455f5a52d184b58891724d96156a59dc8313a7b5b8492d53361236e74aa842de1e8c9025591b509cedb115868fa2323cadd1b4454222aa143d5a739b611ea1142b536d9ea9) (br 109 (k 0 0 0x0) (br 84 (k 6 14 0x24c9939c3a9024c95673ad45086a739171d4811ceab2356b151ce186858df4d1d4e745c812ad6a4322a11eb720542869ce5109937a1673926b3236898754563211e88ab45191328d1ea14356acf) (br 80 (k 8 15 0x33d155243c885ba9134468a50e6a15989a5773446c25d535456934108da8d134d6835504f1e5115265e223451943ca153590cdc2274d56cf65992f0f22a46d465d485454f2909354bd1b89c64e712e4bcb38b845d972119693a8c466672f06351a672b12d174692665f13296898a38caaa9b8a3b9c6c89c459e26e8dacc97858cf73831cbd1328c9539c9589d89a365f11b4cc56c4cbf4d26a4dc8f4ac5441946cf5b87717c1443f1d65e8f22ab707e31a2aad22b1112b1bd1e51a22cf39d86b5) (k 7 17 0x444e723212eb8ad5554562257893659cead06917d6a879ce4b96625ce73d8b5618ea951664b8798c84a92648a4311559ce2372110a91032c64908b36155447d259626f214d555524d2889c425d962ce22ad1562f9669515552d970d0cb2f92e67966e75aa64488cb04b91628d662ca1a56b3d0b2dd96262cb96a6448b9d6a9d15646856a631105f25c56b3d0b658ad88a656a81))))))))
(br 90
(br 109
(k 0 0 0x0)
(br 116
(br 75 (k 6 17 0x4349d2ac8702be3689a5a93a24852568254932585371064dc6c9d5084793a832ad6288af48d12729e2257942b9) (k 8 21 0x27a4db0c51adc872f443ac497a7293a3646d4b57ca2cb5373693346c4e2dca32bd1b2ac6a4cd2f46c864ac9cd845ccf48da969b9b4a33f0a346caf9fd6c46ede4852f46d13a592dc08c32364e162af1fc99a8c8b49e9a22caf28d1b218af44499a8d27085999468d8bda58c32364f69e597f4f51128ca949c4d916579468da4f69de8ab24ec326eb732d2bd794b22ca0a5a89abca346c61a5e4c96246c9c57a225189d93d37424854525e9391b2d071444e69b8b34dc992f46d1925f2d1632721699a5e93d370a28caf46eee25655b0ccb2569ba66b79f91b2bcc328eb6893368da4e9c90655893b2e962bd2746f0e4befa556e64d52fb48afaf8b730e325bd81585112ae5b15097a7e43b2d1610a9caf63657946b3))
(br 137
(k 8 17 0x11725688847d5250d05198d91ba5b3c52ea64e94b4be1a2a5158d83e46d6b4ae1eb70a59b4974fae44f98a56842a247726411a8931495a58d6af29b0f5b898a576b143988af2eabda0d4c5797b351418fb3e360a33127e98d04a0a7e9713fa0b3c90da49f95f5f24eb794e5ba2e67cb622ab29622a4cadc878d91b112578bf0f13c62a2aa333d568313e4689d5b91b274579926293f5b943a394f4112e6293a8d27d568b2224b92f4445593ab745c2c888ce5185063f1b4452d4bd9e46cad2bd2d6484d5566793297c6d115eaccaf95687a9615f43e9b495cc55a171f29a9fa2a59d5d5a47d5723d2713f55d2baf95723a4ea39788f5b9555bc156a3a9c9e22c3)
(br 133
(br 89 (k 6 12 0x12aac8b910a54a5636a18b943a65210bd2e6372f0954bd722e5871112f48666338fe18d9727b558d95ecb0c339d2a30cab39d0ead) (br 75 (k 6 9 0x2e45691e4d9cc4793256ccd5313e4d90e8325e909024a97a439cecb1622431b2b4c665873b2c35a42992b4e6ab) (br 138 (k 6 11 0xe718622d6e1ccb965a5f331623a9562228350c4dd96ab9173339d6e2c49552cab39d7a5cc6c32cab588b72b696af) (k 8 23 0x578fe45a5e4f4a1464e78da148d95e99444578c646caf658af55986090a24a15b97248556c1996a99cc659173327a8329699b0f5e15e9cb2cc32ac11254942b72f4ab32d8354ce6418cb22e6661ebc6a0e739a86118a6b72e496a42ab1398daae4cd5ecb21ec3c98730b72b4e70f18caf15647a0d3332c2b61e2db0c4e22258a2432c8b2acc34497254a3c5c98c5ba5e56a7a5ce055539c8626ea9adc0e6b744cf55539c4488f2bce72556eab08da6f3d2551273a2cb92428d8fe2e55ecb21e97a96c328d348d8fe5785b9565ed34e6a994d4187f106af658a5d3587770578e643c8b31aad124d873112af659875b2723251939c4593655e4c90dbc97ce63660d3d4855e0b7c6ea69c9cd2f50d3320c39e36ab30e9731))))
(br 141 (br 89 (k 6 11 0x33a1c52d0f554671711a8b98c5ea2e51dac8ba7c4f84fd2d19979475310a6596b4385b5cd379783318e422a539455190a1b58674b51b3cac9535ad2a43a42ab) (br 77 (k 6 11 0x1325798c97a427328d331322856e5e962549b45e91a4395632dce20c6332e478d6739cca310a8badea5da56e8911a43851aded64f9562dcbd8b8a373c54439ce97) (br 101 (k 7 12 0x20c8b2bc730e62c55927f4b2b68fa8c9755d4c8713f43a963cac64f47914ea62ac81265464755399b3ca5a4e8a899d054b4dca252d2709643a5c99cfeb32f0cf306b3c56aa449434ce6e60d2f28c8350d53a5c5c51ab2998a3a99158b9534ce5ee7) (k 8 21 0xe725c226e64448552c6b4859e2f62e739cc5651e214c610a56cf44c8e2b12552e2193f18d555d4e756457ab2888895e9ce7917a73a54e7530e68b955a99ce15d1f57d0c4c4b95590e1025585f54cab54c7d6527a40a631110298a859e4e5152ad6e25e5e19f571316790ea12d6536a633c3f27c8797c7c5babe9609fd058aab08128682cf45ca5adee62b31549c1095ab8d2ed218aab21d171522048f2968726542cf2deaa10e4494e26542b71524093252c47aa44cc9d42cf8c8975351730abbade1e10d1573a8c3163e3b97a88a2e579171521571f4462ab751a0c23a852195e47caf418af8b88321ed652d21679ce2ac44a2a54adcb9ad28c8a147e9644556cf39d468b)))) (br 149 (k 7 17 0x19e9722a9f8734ba1eab16e2dce665855a5f3fa19835ae668b09d2ee12a0499678c521ebdaaeb19479fa628ac44cf2b44e67e8a99eb723e8b8862659ecb50d56a312e43d5651a6c1474f6c24e9735f4dcab13750cad97a8e5bd2d16115abd7c472ac55ded872be4453950d573f08fcbd395c941b0a8ac599ea9956a1d2d462d6cb12d52e2a9fd0d399997525aa0a63114e5439391157e1ec3) (br 153 (k 8 15 0x24f4318b39d16ad8a1b17414646b39ca9d2d4623d372f2e6a1839d469393e5bad87625f151d4408ea8949d164dab4458e64553f97adc9fc3c50c7f28d5909bab9475f61a3a5045185150c3f3fab28eb0ed630ea65ad1d54d6e46473c5439f6f4b272a5a8aa9d64ac90e73a5c4e94b454c35ca8aa9cb48ad0e5e24297a3cc1a1c9b23a7392fc1833b5a2c0e640916996796273a8c589925b8b798a2aaf8b9bf69c54d0d51a42cf2824bab2a1cbca58cfa98971726ea9b9e4ecb08b16d174855aaba8633d462b2b5a3ac354cb599e12d533994657c5d9610e8ba2ce725c990e7278cfaba7e13d0e4bb2c19c8b17d9e438c64f972a397a1eb3) (k 8 16 0xa316f4b1167f17256946a9c9c47e969fa8e93cbcb5b26bda7ea59670f16e2dd5e50421ca6dad5933d165ad4622ebec312e57aac67adc2bd566196f53a585704495b4da98a3b5b3ce716b2b95361b1e73d0e4e49c6794650cc328c9ea984f28cb630d9b36ecda878354ce619ec35ad835cd9b28eae464b9435539f92d1bce74b8cf30e4f4b97860d0633c670dd66a184494233b3ce721d4615d152ccb75794393d2e2ecb))))))))
(br 81 (k 8 23 0x6dc3c50d110a6d04b72730f3595b53d3f43c5e50e3e8bc6d562ae5a8c8ab264b75091b9988daaca1465b62ac9d1b5d2b92cc0da8923c8a8ea912149529a90a649d558ab418ab4ccdb50b2cad1434455654d1796a1e1218faaaab27d1716e31a2f0f8da6623e8b9178daad96c539c55a8a86846cdb448454752a3a62a44cdb36aac5151236a3a59c3c36a2a59a8455a5e7490e49a5d725688d8ec795888a9d25ca843a62aa997286c641d57274aac2ac895c95b0f61840a5247a852d25cab678899b64451322f1b52d12ab27e6d12b44cdb55cb489abea39b697a0c61a2e43a3646d566da84559134393ea5a5e9988fa22ab4be366da5c23d42444c355d5352cdb111a090a50c6d56cf629cea9) (br 78 (k 7 19 0x4650d25491559ce479b64cc6c244db55932589ce46adc8dacc4657ae928442d0629a666d9d23a632cb1cead1666d9d2b9045e96cb2c6a6a1855c6d1723d0625d362de6649931858ab20e26c90b920c9336d1e22c8d19ec92f4e72c4db5b9322847925d1919ec939d5a15eb72c4bd2e5d2a9) (br 75 (k 7 16 0x12cb90b3316168b1629b0995c98acb196899ec042ddcd68f94c738da2257c5c98a4ad4d9634f1b89aac44cb38895a99a4c8d95a499625596688b9cdb25a999658c8ab4cd7265ba4559b6156c52bcb12cccf2f622236559b6c51d4e74c8b910e5ca1a930e69b2cd5a2e4a2a32b2af5d2a9) (br 72 (k 7 15 0xc55696e74a842b63274a5a8d08f2f636589d23a4c333d16ab059c6c8b5b91e2267d284c567b24e711336c5f9f85b9ce4cb245bae5670f11320e364293244d6e262a18a641c6d920c7434cd130bd3255683858ad39cab4986320c934cca12a4ad26621b253617b1b444ad5984ce629f86b13d66c92328317256992a1162a192a4c94214d72ab65898adccb6d8b94b5d2af) (br 69 (k 7 17 0x1cc534cd138d91e2268daacdb2626da356e42c55943138895a2ac6d74ae4b314274906cb39c559361e52124d1339d318596627c7b65b242d68bc6d569991146c226222427b45e375b2233185996c50f2469ce0f30f23442a84e76193f2bcb3749b61668a8fa43e3246adc8f2b4e95c8a12ad9e23224caf2855a1ad0a4c9ceb333d9211123d568933d8aa9) (br 87 (k 8 18 0x8c9927395b1727395b4d87c2c29b0b5b95aadccc284b9535314556e262c5262bd262b9888a9a3ca9264c9286b90b1484f62f9832552198a7e8a98c5e9925b932ac8d64aa427306b1ed3f6291e2f4a95b992838d93f14315296c9d346297227d925bd1e10ac92a4b148532263535bc6c908b92dc2e4cabd96c4626ab04a9631b12b112657a999425495a2631b4cd929b192324a92567206b85a2ec98da2244d115cacc56a42409324a8955c84354c454ca9fa4e8ba364d98d621e4b18c8999688cac506314479b498a7c90c2c7b4fc35acd924846b2547909b20c63a984352d37a1ac462942c9086a58a6254e6b955b2c4c91e4285eccd6e4652d2ad96db1174745ec6d2155842a6abd32e3213545d7a4caad33234a149cb332e5ae9) (k 8 18 0xdb046adc5b1ad5b2656641895a3264ab5864d9b673873ab4db3f8a1465d3331864193674911559ce6dc9c19e5c9d2a120d666d85ea84792c536284992142159e9b648990b7398b159a267496c544a14296e479d345192589d321559cf1b0449b6caa154539d7a619115c95a6488da26ab30cdb39e7e2dca6a72479322daaeee0e62da260e62dc6ca68b7139faac9b0895bb0ca20733250a8991e4caac9b36eb615ac32f8868e66d956b70955b95a4c9cec90a123455254935bae5670f)))))))))
(br 135
(br 90
(br 109
(k 0 0 0x0)
(br 112 (k 5 7 0x12d27319484b5aee9d90f3f2325ca9485aee2590e97) (br 100 (k 7 15 0x91acc4864659aac55869619234d886dfc9ce4d667390b39eaead16630caf2ccab39d5b430bd2428e9228ca1442ab55607942932895349743491ab5194d886a3263134874fd13599cf1b12d12386c8489c65560c6269ac8744d2159986d50e644d1d4355642d3630d13226aba688fc4d2b30e7eb7) (br 136 (br 145 (k 6 15 0x21c1bd726b25521039aa4996297a2a6398869c95e8fcf5675caac132c5355568311b4accaaad8a2ad72a339c2ae7a518a32ad6220473514d52ae42b3b0c9b) (br 133 (k 7 16 0x12aa4a335960430d1e4cae54539c466b258a9290a7a2ed7273a94579763993661e4c514a561aa641ddc5c9ce04e219ccaf30c9b1ce8ba6857aac7330f260e69b29ac3bba244daa63990621ce7bba5c458bd3188925ce64dd6c354bd2e50ec1846d7287ba8aacdece27ab9358bb2e52a909ceb32cea49595c9cf15) (k 8 16 0x50cb31664fcbb13d52a7e47ca759d4c9de0c51dad5617b4d17ab32962e23244ab2a2d3428cbba9a773f0ca2a51250a956e4fdcf1b1155b9ce22a9fd0c739cc2c69a52d4d561325c93fa1aad162dcab2ed3614faf877c7a2eab12d770b945d568713f2963655add472b27e8a828d729bd34332b93556f5191e872f6ee5df1e1b489294acb0715b58b927a58a42a509b2ae9a96916bba24aca433f2428face767389e972a52253f0ceb31622ed1f60e9b2ba985f4b4a512da6a25930b7c1aa673cfc8f976c196290c543face86c3))) (br 92 (k 6 11 0x50a3e30e762bd568b8c32acb385b5447d2d2bcb3558bb295332ce171b0af56d3f50ca5c8d562644c9a4af5997625aaba3e57aad4628c710d2ad23d8739) (br 156 (k 6 11 0x91e1c91cfc9da3f1b39c2439346ca359861a42baced2b9f96da6a2a48c64628a32dcbba4a1a0bb34946619134d45632b1) (k 8 20 0x10250b0d232951739c28d274dd4255ab4478ae3293a1a489b0a6e21b1330d0b54adc1b50a7397621a449ce434e752aa56f1b0a95ba4455e1a2b67a4ad2350b54558224a152a7e8ab0c455864bccc52d8653cad1345cc9aea28513abacc95a26ab6a8c30d561a1cab51847a94a108521c8b23d4a189434d21699c548aac2c0a5a30a4228d42895b90b54c9f9aa5eaac134a31847123d4a508a52867e28d2d28512b78d8bd0c32a54a8aadd23191462b5765350b2256e285aa12155a262430b45c874cd13599469fb54bd27e44842e4250a9489a6ade3214d8c912b750e929918699a2620d195d946256ad8c35597673a8e861cebb1122c9524c8aa8592273b1451852add0b5d97b198d85651544d1d55a2f1942daab1)))))))
(br 84
(br 93 (k 8 21 0x386be44ce1bbaad3b14656b0c4eeeeafb6ce70db39d7a55485255625c8a995d5f2373b30c28a3d6897ab736ce79f93b24c88b0cdb39c5898a6d97273d34e1d78c52c4b939c51a365b9c2869cf3fd08ab2233b30c0f5a25eadc2babedb39c6d83d5898a5c9cf4d3872646ce7236850856896273adc8d9cea33870a4ad134ece124cc336ce71b61e58a555625c9cf4dbb85b90a4c95c230f4e74345e8db255625cd34e1b498357cb74ecdb17258a426dd34e7ad9b4445569d986738b12e4afa76618d12f56e73cfc3a90a629cea2a439310aa1a2251e145c9a2484a388ddc4aa8a4298a73da4498b1a69cf5b384da5124256468e0d214a51739e5639d73ada965654b2c456c86160f2ad28ce79984669ab728cab49543899c3151b670a22222c536ce14c94620d1136c2bcae518924eac4e15ba947384aa4ce756972b3) (k 8 21 0x1ceb1a5c5f2253350c5b9ce8306b47ea6047ea673a5d3f8db548aadc99113433985b98a5ec2c2fc7d0612e35a54a52849d234910b13c9023ba3c23d8a8f97a8308f35a3e530891b6425e9928526646ab0bd2e6226a93239cad314b93249556464c861699a4c25d929b09fad68a94ad546c852655624e76345062ad160230ec37358232b88d60c4c9aca6479064991560ce6ab14a8b5b847932ab20e47131922956ee11ceb30995e9725b966db))
(br 81
(k 8 21 0x39d198dac444b6c27426cc67912c83918ad8a1a262a4eb062763f23559ce23e894fca55ba662a690add5f48e261233cac5b6d105593aa54e56ee12b455aa63d9263549908923c958a939435434452296b06245778faac55a4e469988948c6ad1165e7296b068faae360b19c9e4a14b49d6d92d70ae44694a0a191c84855591753490cfca55b926998d14862624d1770b14b312d4b94a89a86998afb06c9cac95a9fa718364e578f1c2c7d0d4b1651cce192a87130e192a73771431b11b9f92d215134b94b535582f89e63d2e70aac2ae575f31925445432564acee0a5a9b072b2fa96a1a26ab3d89d4b4445293455646c555b15646a94529671b4cce18b8b14cd391219fd0cd3b1ebbaa71123288911285435c98b4d0fee12958646d0d22b194444a47b9fa2ad129452b1452b856e48490ac463d2ed1222b96d9cebb)
(br 78
(k 8 16 0x4c9b6bd284e12b4d5025daa4caac9b36d62d110b1ccf65b82250a9392f131326ac8c68b2f0b5590b26cad499c2c90992ddb6b92cc2c4db2a8e13452d2f4ca2f6ca0fab1344e1429495a51926529252b9162598f24b957393855a73834a723c9224c9a25c9c2ad4b4e7a184fda32925a9c93f295562769fd47071910d589326894b213849da676b1a270c5c8ca5a4aa4268c2c9f92e52966db39e36484e710b45e4273ac4911ce96a64a522696af4465625ece52923a96a523da2a4bb44db9288aa841e526619ce4c889a95158ca72b12f4db3856ebb)
(br 75 (k 8 16 0x226932cc4584e2775b246429326b42d5617290c2d26599c38f0d68588326d63459c25991f0536a91f9287b2145360e372342ce1216708f6735580f235ae4832b4f6b5c2cb338527770c52e6162aeb5c2d2618342d1e1aa42d2d2129c8d56496275f0915e966db12659956e711138521298865990615b11484e1318bd344589a28312da998c34637133d8d13844467a42a96530338da4aafc4d5627a9096311162ad5ac58a429da267b49809d06999671b1ec8f6d90d2adcebb) (br 72 (br 93 (k 8 18 0x11bbbaac8db6ce718646d5716290c46766d894b4521444db2c56e739532426da4c90d0d1339eb60f28ca8692b44db444ad12ab115ab9c293b52d5346d1336ce70db49a2673d6eee44d3b36ca18e66d92689aaaa28ab5b39ed27b121a19b639a26499ce24c6d9c31150d250ab18ea66dc6c6897a58adce79f9b4186791a529121204f24ac455a39d324f4955e8ad8c8e74344295b19588792c5c22aebd2c5b6a515a07c7749da2465625c8909632b56c564b94dd6158a4343889c315058a34833d8b9858b1498a16d9ceb3) (k 7 20 0x1aa799cae4c9465594840fa92a1a50c8c89648119ed6b22286a3c9950c5324d722164ac44855e96eab192498c641a2c2557a6496e9b22a52a47330571ac8f2143e91e458d6631925c94c835586497a299ec831b4b7225371b2b68f8b935893b2519499061925caaca5ced171314aada7ee1029c8c4324d725e96edb12150d131213da271b64a226d8995c95ab3)) (br 69 (k 7 15 0x2247b1c26da94d52b4709561e58324c1ace69992689858a5d7d6b89b2450c8324d4d29616998b72b5c216ec934626c5113368c2939434ce72b91ceb30558f647ae4a5494ad89942599c31512156a5a3690a04f174792cd159083cc850aad5083ca86326d890a26b9ced6b36c6193b3d8be6dcfc2b481559431568896c6c6dc44ad085d646b88c5572226a54fdc2bb) (br 66 (k 7 16 0x2c423ca16497b2310b58a321630b64a6693050aad254b5928cc4c156b16297a833441e5211ac89648ab5ea6c346424868a96b84db09939c6b44d92b31b6a2a2a6051d39ca523673acc999264a91e36e7ead96739232a1a724e6231527345588205495e4f32107990ac458a2688c655a628db16e6dcfc49d6d9ba8b15688589b443642a2a95c2bb) (br 138 (k 7 13 0x952f4918e629ae458b54b712185a4c8896e5697a9b4cc35468add57132cc2528cab4f223c8cab45558885ab6959ceb10b13cab622254a726ca1a843cab495ab648687116889524caf1592c58625b592c617115caece1) (br 60 (k 8 16 0x15dbba3f3d59d5924d13384db26c2acdb8f9378149c2c495234992264624644c2d262c4952b444b2536708b76dce4418c9316464987349d23898c948d36315c26dc844795a4e4b92852a4c9b6738b90d12f672869c290a3c70962b716268a64da1ccd120c8125493264db2c4e71626d8db4a88a32893a2a4a73ce48c88da22951326551525688955ccb4f627b113144cb8488ae44d893588ad4358a70c854abb) (k 8 15 0x44a7e52adc479324991248d3670b24db0859ed3244942b30d555b146d9ce869c22c4d13d87b20499314db3854a59aec13670ab4a1225926287b598b3385767309b6884e6175724c9b2cd2a23eab24e26708b9345b61562dcd564c2c418e69cc6c9da46a5a4f133849b2ccdb9082545d23e2238a86b913f30cc588a868da4ad116e61b841371b143112656225565495a262c8458a5a5cd145c98a5e9c2254c5909cf395d9b407b469423891eb9314d1385766a870b2444accc539cdb1ce52a9a59aee427f)))))))))))
(br 138 (br 112 (k 0 0 0x0) (br 90 (k 8 17 0xcb2831319697c8cafa6f310afccd624bd772accf8d8b688230d4a48ac64719282a889995741544af8da4698a26b9159504e230902b883494b4b237592369bcbd135092218655b54439ab1b2b4cb5c8a5ae6722a24ccaf50b2c65956d52dd621966a92e9796350d8f8dac44aa7289a96979134bdaab99885babcbb25ca5a8297a6229a2094a98b5632a10bb8ca1aa990c2c4bd39566365d95e59d5a2b297c6cbb2bd7225e589731b2be62a4c448d93f4be96aa8b912ecb46e4643527135526962b2caa8581144712465a91b5457a3eb915eb7898a7c64974bca5ccc50c6d2b29257d7c99a3697a5755858a2c9d1742d1b237234b622e911b4bc919871158911509529c8a92dca144642e7) (k 8 19 0x16e8daac4be661632f2e45eaaccf8dc6455854ab4a590411e9b8f2a197af41736356a363d93946d0d479965b831b1e86dc54d57cabb692b4952f5355f2aeb2b10ad2c6c2be973138c85255950850af55f8c91b55ac465ae662262569e4a95245b92646cb94c56289c645a43e3ba0c2b69646cad58a26ab68827265a3d0d589a31916256aae430b08da865ebaab246c46e6f7556556286ab9092f2575996c4488899c654148495a3711588b12557ae7))) (br 115 (k 6 11 0x2a53910639947210a122c988a2954c9222554d2ac97295622c5522c4a556852c858b112629ca330b) (br 112 (k 7 17 0x4294288a8c8328a429135292e98cbc29497898b558a7b53163276a64cd731194456aaba66a2d4e9a54d13c985759f6ad2952cbd37b48a3b58a50b14bd4a8315761d4b1328eee28c52cbc3b95e47d4d6bad844eae51a537753d372272f1476b98adca589723c732ae3c94527cce5e5dca1e0d2f19696cce4235933565294453f12f2f89b3c9ea425188325f5350cb128d4a1975350d9f17) (br 109 (k 6 10 0x2cca53142f51141a665984ca72d129447b165a971211de5a8889733ca54295e5eaac9b8b95142e65b9323cca17b2d10b413ba849291a2457a33cb35494227e59a9b39485625c8a92e5212c54b19) (k 8 18 0x27b3196ae4a91225c9520a550922b52b4b92a4f20c74d1eca512254acc5aa733158c649892e59899244972dcab26659ac42cd6a50aa4ad8c919534a92ce820b31b4974c96e55c649550d3d314a996c849ca4254e3226b194dd4137a9ccb662d11332ccab9ba82216cb28cbd2b429555a8a7214ab742cab2f56ab18c834aa516f658c85bced0b5a956b1908ab20d3b4dcaf09dad54ab493b9f9666795e33d392c57b19549194cc7328ca0a32cb0a9a44732a5568babd730d2729085299e59aa4a8a729925e51ae4558a55b8a367dcd6a506d258c8d20c9716a3dace6e2c4a32dc2dd6a9ccec5d56ab4a723dcbccf8c89ba828ca5a2792d504bb5914a3d92e98e0cabaee2ce6f3d16a4c4b355e322cd439bac425ee6615774c497b18e612f736cd672f2869ea5b2185c4425e5599eb4ad62290a9713)))))))))))),
(br 108
(br 115 (k 0 0 0x0) (br 102 (k 7 14 0xa0a4a9f27a9bcfc8ac7c908c238ac28a890ae2a08a29f0514f976521673748c479ec9ba468788891a0f110868d917211239ac25254c847a7c9b2cd7a4a54913747a372126e8d91f1152ad4144d11c56a54852cdd0718e5cc8e22294b58aa349497242c7f26d3e6394654859a433748cad5289aa1292ad4c74c91aa1) (br 138 (k 8 17 0x92c45595352911ab0a365c8ad94d2ca591a61963732c28d9736928aaaac26088d445735f47c889621115ca528d9b4aca22c493e2e5633d2534d5285891b529b45d3a8acacaa6a9495a4a8dc44fa14eb122298962608b1595115c8a1478c140a950a4a4b91115ca3613e32dcd5594a951a0ea52a6a6d134585319a96241d5594a345894a94d34469f52a28a94adcb146c5cabec12d4c756b4c5294f47d1a53d1f236fa222d34d4b326ab958458d14c79e89fabf4953ca6cf51f56c8ca289ed151b5284fadf5759d079498e0beb72ccc131cb129d5b19) (br 146 (br 94 (k 7 12 0x13f47c35e54d6d4b42d2e344ba1fc8f4fe573753c20d4a3d89327c4e93e83598a0d3e4650427e1695a97374bc649f91f49e8a2b85292e8f15ea61ed4525d233991948d412c53a504b14863623c9d46c90962689745992e91f2468a42588a66eb5) (k 8 20 0x34a64591e42849b4d0b44096a20c9748cb934cb59ea941423c9022497216cf54a296da550f2509321a650a32549625aa3d1b2e54a5d14a24226aa10a15b98658972d325319aea94ba2d5190b31e4a15aa8290cf49a6512946d629a8d24c951565191a65c92e5aa335d2c4aec449c955aeca44a6ba4b96a58a2291e3453e6e5664654a329adf42e5a64b96a8c93f47e5234d1988db461890a22b52a49ba32b747890c652340d354a6d10223c734a56a6386992e8ca3cb926a4dd29a6972b5369d4576225b8a91b562222b56457d2848114d9ea9f372a2a6c8c6196f19529f448c9758a6a3a9321f48c942485113456a658fa549628f15950962b92054a8514d1f4cb2e5a69189192eb12656a950b708f689a6b18c92e09b3692eb10cb368b26897d62642a52656a9d)) (k 8 15 0x2929ba9691923aab043a9321862ea94adb8a849fa9a9ba46aaa73610afaaa9ba473d5754d5294d3a93d2b5454cc8430cb7b688234861dc52152a8b190b7569864869a4f53213e5bb04b89727146c249ba9e5365656cb35353f4ed4f9e8a553d458cc4490a3e8585067b21919213c895cd5238889ac8d1a46c5b936938ada7545a1c853914d48e433526695a369ba964ad71445219aaca49d114d521a6a8a91c256a16a6d4cc45d3e5bd5331d1bbfa3e8314a3291b5a934b798e5f0b34189d224815292e46d6b6d16948d6aa3acb3714f20465a994753d1e6396f51d1f8d88f2966f351062fb6ab2893a3e834cd4e9b883282b59ad1632bd)))))
(br 105
(br 115
(k 8 15 0x908be5a96e6491b484ff1f242931524fa42a71412451247ea290a7a2431f4992148d4e0c96199a5ac7e370d086c853f52d129c91f9ea6649c1c8da464d4d1486661824c96aa79ea1b090ea5f4b546d295165651446c813f9129f2a67e5151d4a642534af32cb8ac230a42b53345aca45a95e125391e4af408c2c986c545b9825790915e8faa493a72999928b9a822493938af49637354f96a28a9bc9d3915eafcce5629c93212ab13723c814a64eb7325a24a54b5846495f1b5061b0b068c365290a3a99a3692a32938d14361612d5aca452d6490c762a9d)
(br 134
(br 132
(k 7 12 0x505265057125ad11525bb066a15b41234bcdc489535022469aaca9332caf8eccc4d54d99d4423ab2a350aa296a4b5251d449a465b95fb5a542fe462fed68529296ab491ad66659525246b52b6a2b1182a895e46d3359499a56a2c8c91d344f7024cf2f2f5884cd39a6d2559335022d644b0460a066b15)
(br 138
(br 154 (k 7 14 0x4fc618755a99a690d25492656a3456949668ad152578d2a5254cdb0a04a7a8a53d17b5896d2519d6822c9f8f8d2429fccb13b46afa64a3293232a7528a4a5b4f41e521fd614a67ec1089334a916ab93a89f528b9224a91851a14e4f952a55158351) (br 100 (k 8 20 0x14e952d48d294604cd565454fc4e99b394663e2f68d5a5393369226ca728cb930e7613a56c5c450f22a93aa757866d242b54eaf2931fd885687a3a92a6693b8113b392768f927428111a3349d40e44409445691a6114a46853d65494a818f816c6b2b88c79cc5cd8a73254e8a32748d224c726c46a556a10e63a4a99a728c9029d2d48d30ac44fe468da3e9693b29b7361ca6d2d5523f954b57d9c83bd3d071973f10263cbe5229632c12be8c893a68a6ccc4aa9c28ad4c34965e4ccc3838aacccc34967f21) (br 148 (k 7 14 0x4f97ed7b3ec5ace67ec74b4cca5a672b15b9d91957ae648d8722e9ddce92525394ed3396d3c5ce929da5a2d52529665e0e4627655ad72399cfc99ab64b67e95c1c4696ac88b5ac8b5be9594ec8d19657956b9aa89d2b6322c65b2f) (br 70 (k 7 15 0x3f8d749545691c45486d5cae216a3fb2d1f4ec8fa17496092ba88a4ad481304e34d052d25a9277b9066e225702303494e5515d41b54a5adc4821fc7328c4aad43d2a4613e8a4d354b4b72a5244ee920cdc551c4939544c08fb71be97213bb6d45711265bd2595604a52e6cab1) (br 64 (k 5 9 0x334a92e4c8861d66aa8c8a5beac44e84d95695ab71f23f3b2bd4b4d) (br 58 (k 7 18 0x9e91f32d3ba693bbe89fb2d4581145494b9996b516ba594f56e7e9ecb496ae69d99755ac92d13a290f495295b96444fad70227685d66922db2d55465a921dccb5492fb6d66c241d2f8c85ad6412c5d2b6b32d14b19ca949125aa91732a5a2472f45d6b59467122969fa7b592cb51466fa53d3f5445ab02a8afa8cc7c775945a952b9aa28cb2d49a6ac44be3e3492721) (br 166 (k 7 18 0xa92549f3122e7421c493b8c842549d1944224c7227ee2c107d564412a224a7260952a52b495554ca1e83dbea324cd2316e91c7d490da3187d294651c53e4d92a44abc466fe1b67acb5aac4568304713f91258c7c28d3d60ad25ca4c58b2d4a512422337f6553d608ac995555f539465625d0654653a4a84b2dd235a860dfd9528c53ae44e962499b49533e90a7d4a69) (k 8 16 0x173211c445d2f4fefeca88b30d175187914572c12aaa293f4ed2d516a24be325569249497d549ca93913225112f5291b91ad429e9e83a5f19b8ac49f848d4a4adc5637d16a2d57d465692aea2b0832865aa9b519146a917d0b4a53681f586613f8611dd8e5ca8a9512fc7ac685ab445d3b53c1bad69cc965a14717aaa329d2fe3094612f5a6ac9fdfca34f6fa2247f13e5590e449365b89663e0451912635af2a26d9512ca31499e9469f196a952ad56359))))))))
(br 141
(k 8 15 0x20559276b2a94578d29db24acd44474812349dacaa54292d5253b53cd245e2212e52b255e55c88dbd172bd3353ea2a70fe528776092d91888e0d979f89bddca0cfc4b8bf4bd4f54c8e662bac0a73334b4c1b792d088d05559f9453064733b28accb4af444b3a4b33ad8a0aa73f5655b15b1fcbf27e9e4b557cf95bc78a4a77655667f23276b2aa68bab257a94918a2ad4919f9236052d5b62f11a8ac48893546895649562733b4d44299a89528d62d45a97e893a8b513742a72a5172973054e2a69dacac927e9dd6434593414e8d128297a224475b5b2329ca942d6829bcfc96a82c158c7c64866a7c8f2bc8fa2257a26b655d1747caf267110b5346e69b95759e975b22f93152544d14295e4ce23691863f8f64391e5595f77529574dd6911f61ddc774b89a89f25eaeb2a145de9e97aaf3b26a64c7d830b)
(br 144
(br 133 (k 7 13 0x99a56af18fa5a2295a7c9d99294a729ead24ecc98c9534ad3b55e831f13d4acb8ce5418f864a72a555d5b9d92b99a975f59ca091d5054595939a58af2fe67070afa5a92a2861a4a68d95922ba68a4ac91d6fab8902274752269a20545a09412ef5552e532f) (k 8 21 0x4fd070a9aef6548d3b655924bd3b498fe4093b1fc81b88cb4ec54a4e9a12ac9695850eb552d6822dca52aa30523246a52deae9ba4e3a29575496220b5968fac924ca5445133314d15c9da754199d44112b5344c3ad92f4dd3f99895274c215a652d4ae1dc9797e52a74d64b4774443ba74ea4ad234dc9fc1cfe1bd8f20e97b441865e3fa2d272903fd5caf99a5216a92b2457a76a5474a98c25cca65ea729229c4b99a1f52daeb26a619479464ae8c29fa72c914b959d93b54efa13a44d4d3b4e473b889724d3909d9c92627cc34b89d224c354a949c939b9a3269152399d69a325020eab54946692e60a545ab44608f20eac9a2864a74c12a4adc2a068217295334650cd649864f96e2dcd2b51739c92e66a9652514650e6ae952b5152a513ea08a549b36231f))
(br 156 (k 8 18 0x13552d87554b3a9eafa2e9b95f4de3e325554d6aea4b044a70a6156264a6baf14a1a2a2b0aa55763a6493794a837714a204c18ea829ada495a3e20458a54a95291f2c4a247cbf5b0a9344c15b89ec7d4945a76a88a89631f1dc9355d494eca2294bf4d1962bc7f2fd5f4aeae9b91d505358fa929712f466ae5ed2b2d35b4de3e30d1f46676892525063e4d6aea4c1c0b15a90a92d055927eb6ab3358f8951829fa0eb520f35336525667b2d) (br 159 (k 8 14 0x524bead48d15baca743591245d3741cfe32d6b4dd3b41ede30c5aab32f4ed37adca4a9a925dcc0ac4addb545a085aa8ab1ac95b32e520eb5b2ad7b32e6b1f16a3c922528c960aa24b9376695b4dcbb96e8b9fe3e2d5294748eadc304a95bac2a691a94a04a8881b4a3a94a94a2a4aa69451d4952d6824de52c94e89d3044965a446a24445d204c9ae9826118216a56c44c36f2ba4b551308615756a4f10291a3a8894a97a3e5f95ea9055c8e82a894a4ecad9ad2b2ae228ea142b4954d86b2595695a5d6333) (br 162 (k 7 15 0x23eadacab132464cf5110c663a565f8a9214cd152aed3466a6a42b046192637a6a972228eaca9a95b58c4ed4ed29ba942ef5b4eef63bc8e3e0b15dd4105d832fef6445415c569a9c7ebe57ece4753553463c8e9e2c51f2bd494b48596a2c5235299b1183896a4ac941cb4a8296a3b350c72359e5f33) (br 165 (k 8 17 0x48d074ed2b5f537a8ac44bab683d64a0aca66aaac94d453c97cdd3b608c7ad94f91ca45a52db797ebfabe979252cb4121735536da0d6dda5693214af25e9bb2ca0a529acb7525b52533551165a0a529acb73e2d2b6d94772bcb6d5d492532dca88b8df6f2eeaf0d6bfc58c9095dded2a8d3483abe97aaf412ae97ca70248d0b19aa48ee57a5b2925e61a1735a79652ca42d744d52622d41429965bb0448c5b87ac15053a504e29ba16cd8e86bd82bbd3c60cbc96a25235367733) (br 168 (k 8 19 0x1623a99a2c56a92d043a99b3d2ca92d644ed375899b112929ba77291a2aca53351629a8b98894a1726894a9130452a752e25c7a25c9e1354a5223ee94b9308911d457ac42bd6261b1248d37a6a6aa5548a6a4c6f2dd29444c89714a632aaa96ba44571505354a59a2bc54d41536ef1fc59775947519aba96b11535250b5919718caaaa54a7024dd575348baae85936bf23c8babcb2ae2a6a831fb688ca471f9d9654ed2319b2915266cd69f33) (br 153 (k 8 16 0x838da44a348525444926a514d4650268acaa0a4a9d13b21488aa54a27567494852452e2aa9d83d74aa9114d4c20c2b6a9f6fb490a2c28caaaa0a24a72c55222242952a550507aead48c8caaa82c6ba95194b54d5690b1525294a96b813091927a555169dc745952661ad69191dc6ad3414d50a47c859965f05f978c94d63e294ad224de8b17f674b94152442c75351448112632d3b475194ea94b154b04196c23055d25d92276b1254752d4c9a08613052357445a5e5208560dbc60a5c48aa66a5a51748d0788cb42533559445254851851c6aa9b91db4a94bda2f2326e97a5d26081186d214b696443d60a471d4952d3249ba47290c94b895594c960d053a13d52a9f6922294ddc2dcc94d6d2a0a52c141e164a48115ac926a94a9512cd) (k 7 12 0x9d555952d6b2214b5a0ac429d592455d5a99ac92468399b111956049296aabb2ab12476da096f576b219ab5149c0b2e4b8c6954959218c91304d19ac7c5265e56d2fa78c1ab897d6cab32d6b9b8b531d573367654d6b32e2e505354dd2e4be0e47ccfd3d3b56d571638b9a2cd25e4729)))))))))))
(br 132
(br 102 (k 7 13 0x5f2fc4b982752629286d55e6e12e91ae4ab4c56105fafa9e5fcde6622cd127e7a9309aa6288a568bc2e6e479fc237355361689088aad1b8b8a7a4e97a4c6b42c7f2163fc44409568dd6656099a0511498eab927d1b0ea85aae6b15) (k 8 15 0x13288ab6a70955168eadac451622a0cf41f45c55daab128d1596258f2d53463588a11a4815c446d1a96902c19a85cd2db0aa31708da49492054257a5b3526b7129296d642ae2e5493e14e9f2ad8f1117229b494b589237115c58e5c656b156c543066645c68cf56228b4d25c9e8ea588d28c942c1858cb2dc715c441d8e8d902c10c13a90250ae44f8a2cad43575495c6aac08c6b12569aa2e172a2a4c7f18e8b8bf1e45c888fe49a2e5896f4a1493a926a1446f252545a6a16ad8ac7431c9b4ac6358c9444556535114f9234ac31c3062e95cdd4554e8e2a6ca446b63467b2d5892111a58d34ada245953e5b91ac18588b98e49d3f110a95258e4a93e2a49527e5612ac727c9ec6e2eb109f88ae22dcb95089f234b760cd62ab5))
(br 136 (br 102 (k 7 15 0x1968a948e6b48979ba832114a1036123cb912e8b94b6f0bf95ace8bcde66486521a29acce8a5e461545474a64e23d234a65a9346c23e9f22d6a408a9206664a4812e51b8b854917334945c86f2bd5717498a922c8122e45a4cd627c96c5cff15131545651847554a8a4fa2a8d84fad45c9035f16b7d5a44bd06424cd2746da30b) (br 90 (k 8 14 0x29ad12a4c748c52c8458a433f0a39b47b2956253c9ca6ad2ad8c23460e23f2746d334f5294491b3f899d355b09f93a954f3526a909a224527574ab11b5198e5f91a4d956d12469f09b41d7e4faa5624cc90a86894f55b48d4f2d1728f9564ac529d495a24a7156b1548c9294b94a429d16ab9085495eab46e2e076ad22ea742c46e7e8ba56b123e85a368b93f29545949fd3e41c569578114941cd3950b4225424395229d3e619575920f452e58f15) (k 8 18 0xa9152aea7b2111b54a431d10b908bf12e91a6248e7aa70933686548ca43446d6150a4fe8a3a868a14bf2a8c248ac65aad11729c935c9624f9451266d1755d1871d54858b1c6194e9f13f8128a5cc844f91655502329842e5164f889638642e6428b93e63840d6531475213089419502448892c54546cc931cb9368c422cbea4ab65c8f429d16294692e62e4f9e429cb9458b12ad8e5508f2256e619172e526a95683caa4194792a72250a5aad3e8b93248ba8a4f96d163492e4a763952ad42858926a922c9f08b3a8c722c7348c9f4282da16a6a044a1847a27cf20b2c70e68b2a8c754ab51b15))) (br 133 (br 138 (k 8 19 0x9d94236ae52529f4915e4ecb916298ac369a794fb393b5264e83907978af4bee62e49d2aebe9502c49e3f8ce93d3d5f2bd2a7726645a046595eb2a922a260d351a1cc812ad495894946d4b4ed394c53341e3aa909de1ca4dbd9f149a296b27958a52c52997a7c1fd452d45ada52a2ba53dec32d15692d5524bd4f4f92b51d4f41f0e2bb7b1fd4514b693349ead6fa26295292a7a5e9f13f6b4a6964ae333515e659459d8aba485caa497a2c9fb29074c5199a892a0ea4a548b64861a67278e94b94c8426a6129c371fed25aa42af852973551925cda42049f57b34b5c0a9652d471733d253314ac98a569e96c95a6269172770b6368fe5aa14b4972c6a425aabee64d51d4a4631dc52a3a94cc494ac24e9732b496ca4acb3a9f4b05fc6cab5a8b53fa437314a589925ada4b79575fa48a7aaca79dc4853a9f4a59717) (br 146 (k 7 15 0x34423ed18d9274e8d12449da3e4895f1b548a915947535b4c9e724ae8a0b154cad352545493ad1998c4932c59a29d2ad4546cb94d44592ac990a949585ba94ab68a624c54d28aa5908b91846b9389d8db344796e559274853e214a164d162c475549270a4a95352364ec9d755152d4503c8d29d514ab2e4a952a8321a689f49c8b534f614b214e6b6b5) (k 8 15 0x60b45171a29accd4546c4a55b32d4a4c902b8992a084eb2a6889d284814a569aea9541a68a9da54d59cb4d849dd6d5541c8b9a3319a8aad74adaab41a2c84a689d4d6d2505173459a11752da445d49b4a54852d2374d5822ca65c5c8b97ec10a54c4c195aa452952988bf60b453599841c9eb06572724f35a29355145be2e9acce724dd31344305422673157c5c2a6ba2a6d29ca8b498d92b06094a9f9e95f575dcbeb1eaaab75f2febb97eafd24a98a5a494960c5c2bd49a9cc4304c31febe4797e52d4145d5f0790c7490a3619321a28a6a0f274cca3852a534d305418face2831fadaaa83c866a4e4b495244c6e32b5))) (br 138 (k 8 16 0xfe49d2449ae42d542409614b529608c39894528a51b0c94a8ab523f33958932672bb885aa6735b3860992931929dae9a521c6d28460992931fcb516ab1a48c32d5331332d4c93f8eb359fa54998c12acb94cd1647ca56189ac7c954a4a12bd6b21162204772544ad853a0b1b7921c5ac295266beac27722d495581de3e99a2c4694a9315c3a902669925a98464a743d956b15c8518ef655242d556b5dcc559172d94c5c25ac33a9262e5272bc2263ec35288924ca527449dc51a285212d2a2a429d116938e89d2acb558aa44bcab99a2e589173246f4a92d11ea161916142409d47f24c24d2ab13e86495640ab4b14750a284891fcb131e284932acb6186b12069a3899295468a5a563d9571715e1be5b331f48b4e81052d4e92a55b2442b0cb12856ac7) (k 7 13 0x2251913a8fa9a9a8688ad8ba42891165762e930b58bac45749790864c75b6ad4838ba7652574a918e54ad5214d6332d252a2a660af4a8bead90729448c92469ea5b294eb34b58f64d8345a71cd3b2b8fa960959592b8b8b1114bf2349968a749fa928bca48fb365a9e9175045b94a56d2f49ca6431d)))))))
(br 102
(br 113
(k 0 0 0x0)
(br 138
(br 115
(k 6 10 0x45d3685a4e435215b96b292daa8d644a51b33e7e4fd2746e56909292ad1b8bc445aa3615e5aca45f95f1b8ba1ac9)
(br 145
(k 8 22 0x5252511b31d4fa4ae29f93f95c742e51ba4a873507f4d493a8a5aa489340b548d8bf4fd871f46f4254f5de8e99a3e2ae93a672923c4fa434531cfe1cc97156c74cd1b49c8651d5b4cd1f24295a8a27ccb639fc9a16e649573f61c8bccc4fb1d2746cae13f9491e93a7c1cca34fa434531d1b13e51a36ab242c930899a9e4092b3f4f44f9fc1fd6a84a4ab324e8f8ff172b699c844fd464bcacd613e549565fb1cb324f172af2b4852627cb34ad2167c4447d1753ea253ec228c974cd1b52935408388d228cfe4499e49d45810c24cd4f48d8481485aa31c5a8ab3526c99ade5216f815c4c1485930d242c38a550ad64d4d584863cae4b13)
(br 150 (k 8 16 0x3564e97cd49aa527d25ec723a938fb2b4fd25055cd5164a4fa1564fcd585254a95a860cd6662a2a7a66b0943356388b1f4488c2b0942b54cccfa4864ad47d2633395929234d518e57ac75118548e044f93a44a84c14c62f071426092b292a13063a4c5aa2acc19ac242547f9587f5496627cab1577b6392b4c45bcf4639525ba527f8b88dcad6d5849491d55d3c63a7695d0e6a31c63a529525647aa447a87354999f112b2288d25b94f093388f22d5125689348b5469a8b0216a99a9f35b085a95691604b722e9da275194982305930d) (br 100 (br 165 (k 6 9 0x2758e4acccb52931729e5aa66496425ce2f0b0a52d549388b748929525824cd2590c3449c534ae4a2bd6b13) (br 170 (k 5 9 0x13348493af699a37170a52fa81b898290c34186662bd73255498bc1c92c4ca895e30852abe42b5) (br 185 (k 5 7 0x12746ca7a2c5a6228da1a2b65cabd1b85c5c4eebeab885a575f88a3e544614855eb5) (br 190 (k 5 9 0x86a7ea7a2c13b0b5792686a3e88c5c57e228f9214455eb5) (k 8 17 0x22d7514d2f3322297a3e57ad497a1a8fc951753c5195e63aac31e66929638bafc2e4c7516ee3d8b94691fb2897a2ea4dc4c125f218688b254b3266abc351785888a3eb545e0e494b589d7c4849531d0d99a9e49e4a5bd7b31d278b8af5a8c125f212cb1116a8bc1d13166b3a428bc2ebfaf24e639252d5062c733494b54b8a32bcc755933495175f831d45bbacb1122f0b2d692c4d0dafe9458e66929118b93345d0d30890a2f0b4351612eaf5a88be658b18f6f514ab22e9ac3459a1a8bc2c5aa2f0744ebe8de6ca7a2e236221172b2cd2145e168995747d21868af58d0d31c85dac83a3e938df7923e93c9486a4e85c5d4f28a86ccebf91116a794f45e4e4b90b514d599aae45ca7c1d13639814851f8691f45d4f10790a2f2722f3f55ca2a1b330bbcad1788a0ec7afa3787))))) (br 95 (k 8 19 0x57a664bd7c8ba9e998934ed0ba5a344cc9746e16838afa169ab4228c74c08a2b2a3a8d44612a114a3aa224690e5b93eb515e45e7e45d0d9993363aae4350729309a5e9488a7e529112954218d3f2951a4cc973c8b75a907426979b2c69faae5150d45e66212a796b2b45d336388b92f0b41c6aab28ec26979115757a664cd2e2232b4ed334350763899aaf094350ba5e1c4fd4b8b8a12bd1f4456a2ae9323a9aa851184df431c8685cabe174b8b849957355651d126d544612295291d5112348727d6b7315eab917999074ed1127cab63884a1a8f1aa3aa3a4d1aa8e9e4a5a5da44251a45d4f49457a366f2d54a41c958de9ec263b55) (k 7 14 0xa123cfea510d2a54a891d48d2522e46396e9116e611c485dc45296f219d8a56592927cd52955e27c5d0fea55088e9aa9a9352de1a0be8b25caf85a26930832047d2555e5954245d09b990dab9969d077a492f17c8f499967555d2d11))))))
(br 132
(br 133 (k 7 15 0x55440a1495237351fc1fe4e556ae8da661aaaaa9b570cf4beaf350cfabd4ca9d2d1b4cd2f3726e27caf4bcaba3699cdd2e52d1b1ad373d897a5d66ab07b2cd3e25cb326ea5d35553a89eaaa37c6cd54493545cd53fad490a3a4dc9ba5e663381dcb357e428ea2f4b1676f57853e833d555254de36bf24a8d89b9aa9ac9d1b5e9115484ec9d1b6892746e2ee7) (br 103 (k 8 16 0x141145313049095288946569821255493abd2564ac851949a9eac24eae4a31114f8aa44552ad9ba5c1249bae41fd57a0a22559a847cf4614dc8a11f355349db29653285d2649e93a81428a92cca39284957a9d1254d57a549468f96a845e91b59ace26e7e9589b27ca313e88ab44eae52e28eb389e97378973c83fa4a4ba6c59982a35084fd2cad9ac5e9465ba6d07232965ed5b52e4626c7b2f73f95a0e13ed54353758d075184eac26aa1a9b52c3f93651cae661668d1c459aa438a4a9b8dafc293274dc9bc95235e93e5197e4d58256a1ae7) (k 8 24 0x79284468d18eafaac8d1a6d542e51d46d1a1d4cb4d96f6526e2665b2512f5657a49d2fa0b9c31e462fd2e60863c8c5797e974c6a226e5f9ce97bc89ba4e73a5c73b05319e86597273aa45b28d27065254d55492b34521a188121cd54d8d146a4e73a5cb70bd504d54bcc4a18bd3451a938955b97c49dab0717a5b9cec14e84caa4712dc9795e7392b5dd7e9198298a4c9a4c473b042ad8f2309fa468d49cb72f8b749e0e39d829d2b873c8d311ab07304738c79193739cd598a4cc211a5590eac8de9725b073049f9972339c45c5b25c55b1d7e378bfb7923a791e933592341cc118256a5c8d1235586f4bd2e9339cb53a8991d450a048d21c4bb54e72dc4dd0d60a629192b1dc50b1cbf4ba4cfe12a93952bd1375ea3487264e72dc4ba462bc9b5f94273a4d1333)))
(br 141
(br 136 (k 6 14 0x974c412e59d6e1ab8aee988b594a68d6e6b3739c5494a5195a2f2a8cd4955954f4dd3d5082cd522a4a12653685d057e2833542c9b49d922a49b49e5a14659aa4a3a9e9b49e46cf) (k 8 18 0x14a7117a4f98c6a94aa91924a9ce9b25a0bd47d165195aa91c66e23a51966a926d7e26cf2246712545052557a5a5c6b29dcd592cf11f33c4592a92b24a54755139d3619e73a6ca5b686f1852522d5928281264a519f1d39d529d2661730d4c5292834f24b4747d7e25e4b96698d0556242a0c352947d255a82fd7a25c892755f0d26b1f4c5292ab256482f53e9a99ea0d5d1d49c5b4b95fd6156e5eb38c15deaf0d0c92fe1a94d3c67a4f2524f31a585ed756724b3532647eb647eef0d9b95b15f31305cf0b2667382247b5faf477284529669987117c9544abc98982e785c5c9a8226b6989832d2d4ab3249fa63378f91d24e97cb53712b92b259f13))
(br 150 (br 136 (k 5 10 0x12349c4dd2e91ccc22cbd2ccaf6484f92aad2f4af4b92b41d335f89acdd422fcb72ce52cf) (br 137 (k 7 17 0x2dd3e57a5e9325f5b11a93dbc9396e479ac4f91e979d445d379a9a290a1a3055b48c97499fc93a86649565b91a9d097b590d54c4ba2c5babb0eb796b1fd5e4a64ecda7e1cef616c9755caf12d3fad8af24c93a25962bd3f55c7c28c50abd32b58de0fb3f5452947e8293a4acf) (k 8 18 0x9a9a28933d4908b9aabaa49562ada31f1339a98e68c8c649365b845ca4d52ae3e28e919525bcccd14e93322d9f2117e4b8c79198225cd5116c9116958d51aa954da2444946458649aa8948e662dc5ea2444b267e6b1362d9964589b22d12751694b93391982938f88f9fc895448fade7a4fc9b22ccb2bc9a93e6494b4cc732bc8b5b936891232ce6a5ba5e4da4e522dc20ebf24683aac9799897c4af45ba833d0978fd640fa954953626d61184aa9e9214e559585413056ec90c15baa3294e93315e608aaa8a92c844a95ec15b861144c19ab2499afc2a535208a260a5d9f0d23e4e99e24649a6e97ca42767f1f33e1ae716b5754f1bc55b463e2ba60c9d4b53d9f1d27a738b70c12dd2a22cb726a26528e8459573f112af4ce3e0c149cccb539c9196626d126093b2919241e66458d19f95e60c7e1b17))) (br 153 (k 8 20 0x974c4a533d290959a2a2cde2232dce94c2d2326ea9c7c4de2291c7517222a5c1c9589b1ad2b649565a84e942abacaa8d353d4d6962752931e4628e91941b6d94596ee5aa94d516d47d575253624d4947d6ec90cb2d6db290b726ca94eb7a2acb55789b52ccb60e54aaa46a88a5355538b0449274148cb54d9412d523295295b953811565a847d2a92abe9b64d8c6a8b2af4d591a9648e8213f504fe6ad7d2352c4a8eac2a4ab76496b3b86855cd523739232564dafcab8e8b2a4673a751f8b90d39d3711d4b969529ce91a4d2910d505696493f5fa529ba4673b3e22286af1ac92a7a4f525af8cae06aac92de57a5eafa96b51174995f45cfe24c9b675114bafc9eaaa4a68695d061721) (br 156 (k 7 14 0xd131d354fc276c94de172530a94ad492c7d234c49aa52e747485a5291a3b172468ec1c49e262826aa530d8f92522d9e9e9ce8e91f274cf83883ca51f8b892a5c13f4b45aac2b912b52fc5051727b2564941558a5c5d7e324712256aaf26a8ea5245d25648895ac9e1721) (br 159 (k 6 16 0x49c224c125cbf284ab45d11a0a6e4451773a0e26f1141e4f1f08fa5f414944da3e73a531790a269d09bd052590aba4dd2326e5046964a4727889ce324e725c73a2c9bc961acf) (br 147 (k 8 17 0xc931cd105ea770b64c949b937688d14d62617a32cbd3466ea0c2e4aa10d19ba4a64c7c4a49ea563ea8227abd4ee4ac98585154d85d063e9bc84354b9858a6c2d1f948185aa3974d9b9730b92ad432ccf94c8c6792b98aa64c5a224ad59a8d194b9caea421662652f2b12f534d4d19bc746486aa52b524ac98592973c5c9baa640972151a694a4ad2e98cdc509ce8126e26a623aae6161259ba84a291ec939d9e5354f39e5291c4494af2b5a9e2169ed555f52d1f5aa4688a3b07) (k 8 19 0x1931f48d2941ce74748fc4c49c44cf11347682504891fd6b0b092a2ec92d488cdd4139e3e5fc8f2fd1f5b56f26c48ce7b1cd65247d2b41d1322d2567a8c1165b22289d7c88a2683e1c5be3f252bf171164cb0e92a2f7b0fa44e83576491335497a2283a2692a2ec93783e91697a2289a0ec94950619e4493a92b252e22e9d1134452f415584c94792963a0c2d292be92a831f45d112aa3ea2f0720f575f90d47c42d414f61a2dcc9398ae47a2413252a26ab295a85ac1d2b4451773abc8394354535434e794824cde2f93eab25e44ad4ab9259796ec916a2aca12fca0a0cb34e9171f48922ebf24a3e93e832ad26af08924d5e2acb59793e730d54a56a22c932dd296494763d5f1dd174a57e7f12f2846b1feba5f92f284af2247f5a9574be821ac7f286adcbe4a97858c9494bf24b1339d0767d2c20e7f4d652c7))))))))))
(br 132
(br 99
(br 109 (k 6 10 0x25aa917e9ac545cc344d483aa65a23cafa6a97a7e979195649551113355faf42ae461627f4d57ed5) (br 138 (br 140 (k 6 13 0xaa92b32d1e89a5ea6a745a9f457a5a50926918b54369a8d2b44ea9aaca042be36494cb2b52d9594d86b5429d5a5a9ab35) (k 8 15 0x1568d9755e50996534a925ac456b3abea9a8da7a92c4451ecabea9aaca3a888ab568b15a86b4cc274d549cac0e254ac51d4e9aa56aaebebf256978a124e2e30450a4a49afab1a691749c92afaa9ac854a4ea1e454d0ab58e85815844ad49a3cc5aa2ac58a74ad354a911a4197f610b14a8ab275522a55aa18e8a10ad23542a9354710953a89f1ec6b15c34a251a49b066a284ab30c0aa36cad4292ac42c2a957e562a60e4ae4e8b92b9aad453ab6232d14fa487f2245a95a51ac49d25e5face562cc58c35258d856c44ad94e8d3d841ac59604f4692254a6a951628ea744451a9aad429d1aad55896cac7b32c832ac4cd1a3ac342fc9f588d23a9028ea7526152a1a4eb10a949d63a112643596a4d442d563811222a4ad30d8449a05ab23)) (br 88 (br 158 (k 6 15 0x11909bc9d1b4456a49f0a8c91b466caa2af411abd114d15aa7449e6e2735f50d2796a3259c944e6bebda8693a331d28a5aaa22d6330d15640aaa2ae8aad) (br 168 (k 6 12 0xeaa2aaa6d5f47d574156931a4af32cb56aa748d24e263235a5271573724719929191523fa3325a2af4a4956ad0b296b41496b28b8a0cfcb35368e4952623254af4b2d2455a4c5ab2e470d) (k 8 17 0x126bf2b66ecbd7d270734e497469528caac2e90249a232b0c1c490298b2c2bd1154a331b1595065aa692b2549fa632557492d357a232bd4452da28955155a09e4795ea91fc46e7319247276a846ce5932d6bda3695aa4aec661b4729a93aaaae8549199cabb47868a950d274663b8324a25d39af9254b5522accba192d8ca4e45d2711a5f52554a32ab2be6b13faeb26c092593cacb6af6afa8693dad1ba3de412c3b1acc395af624caf558816595f2fc2fa972ccc14fe5a4fcb392919869195ee8b2b2bebda4ea1dac5f65aa293f2ce4aaba3dbca1a32af92632e468888c9532d1232471992af54d51448cb5548fe4ad1b8cb5448d52af8bf994d58cc368f6512d1a2afc9449af691c751a25b47a18688bd2bd7f2559c2f68e659d5535b))) (k 8 17 0xa7a5e15b2c9ba2d4223c7f53c65cbd522fd5657af42ad7a95196958b49bc3f5597e5195ed50cb2bc57d35656a8ca2f52a5696a2fd232ac991525f94657b54ad2d6aa6768a196974fd311972392865a64608c2bd8688ca5c92942a9968b5102439264c9fc2f6325509f5ac9c4657a9296a8d9ea749baf624649a329717aa12d59632cd653caf8d8b7af69cd7d2f53d562d52f0e693c8c53d7a50a2257c6c5e9ac598a19791ba7923afaae8e2467b2ad1b0d653cb56593555cceb62ad9b5ed5b53caf4bd7f2be97a9e48ef6246bd285112be3747a88bd4b50d59555514465372ad7b3517a68c9411950c7f60aa250d642254d93df5474d57a8891a55ad67aa7))))
(br 96
(br 115 (k 7 12 0x10b24f3d0a746e7a152a79991746e1613f2742d9ebd13333d0ba0aca750a79ba8b4d27e49d1948d7a4dd5346e2e59ac453a1616993a2f0b51e6e4868a0bd2b4814f94e2f55e5fc2c2bd4f470af53cce3735) (br 94 (k 8 19 0x2bd2746c832848d83d9069722ccb1969b11a9f2dd6a10665c648d4dd0aa285aac32710637c6c93d2c46d2768b03374b4938af1fe369709d93a3646e6aa15384ea5d272bd273d03fa32caad4855d56586824c368a11bb2a8b1923426c9da389d2e92725ad67ab11194fca91fc8d4b83f1fc6f4d8a12549b5b8a396e9aad5231bc319169726aa15385165e3f95e972852614e5f1fcaf58ccc9393549c4290d9aa4f2d24e0fe90aa4a79acdd2e514451d41d4554bcd6322468d8a92de6f3524685232436468dd951a11622c9b48e373550b3c8d93a1a23192e89cd66e46d370aba8e838d868d5e6f358c816ba5a7d2f9ea9e4d6331b12eb5a8e5ba74be96ea395b9acdd6a2d56526f35a6841c64b544d3da28af26e9726ab2a863b0b21a4ea36db) (k 8 17 0x25c58a3458873514b1214b94b94248c4bcb43452f192ca34a5a4ccdb42afc2dcdb3a8d242a853a2365c90acf2c50b06daba34a86aa9690a9d46850a752b1d0979ba4633d335097e11d3466ea2b3ca796cd48da8a2c57e29691d5c9332d3a5086929a8d15222ac65a2754d8c8b14d4652352d2852b1504990abf4651b28c4990a97588d21268caca65954858e89336d4915e1636596aea652329185fa0ae217da536e3a0e893076fa45857ac6ea8519eb2854b3cc233d129e9136dcd495a6697a9eaea968ca92292c4cb46dd2ca4b13230875e50638c666a52d23556e20ee49c8d19a6c551a0cf4f66a449495362ab8a828d11b1d232b1568429964996f2305f2dd625066b2d4ac342168692ac309ea2a8522aa122a5cd952d3a8d69f050acb1b4f996a79a91529a5352315eb74a93f0d589b6b5)))
(br 90
(br 109 (k 0 0 0x0) (br 138 (k 7 15 0x1511c4a10b948891084415c66a13ab72e4e28d13f2e4ab5151b4f495a8b25aaa4673a6a27cab2873596c444fc97514ab46d2b5489d2ae2e1154d29b7d1965b98c65dc4a691a9586923444b74fac44299657846a1a85246cb13aaf3894b46722c0ac2968cb27c9699657a2d2226ca317d4965aa6996a927d62d5) (br 133 (k 8 15 0x57a4f4728e3912ea6921514da5d44457a7293adc555198d9565c88c8f668af42f6365593e689733d08d2bcbda594b2bf4a4dcb993aced249c5eaaf4b4ccaf1a28d068cdd699397e99c469a4ad130d19baaa27c6d2cc97a5e7b1b141485115e94e4fabeb73516d2b6929c96268a424652151d59a68bd2cd21a28a6d4459d94899ab5449c5eacb4b2be9a29a4ad1d274dd2e2f52732c2f53a3fabd1159c9488925a6ab64b966e7) (br 88 (br 158 (k 7 14 0x8da4e9741c4ba0f4925e147969cebd4de4e2f5118dcfc46d274bb0aa491b9f98c2369bcfd4954d7a2f54954d19a6a226d15f26d4349d7b2b0bd0e4f6889ce1591caf4e7445128391b444da3196f1727ea6a0e3452e1397e889075ba7c54519ac919a396f0d) (br 153 (k 7 14 0x15320f1720f1948c54d675252e9191b2468da6ebd9f84d9568db452a48ca4a229754a5725159a9acea48ba41d4da3a4646d439fa568b94d4b552d51a2938c648d272257a59d52e72bea68a4c1d3f5368e1564daf52d32e460c6af4b56f0d) (k 8 18 0x1fc293ab32ca39196f0d051a4f2312cfed539c46e4aaa865c8e1a73e5c8ba1a5ba2273a9c5e95e152d55f49fd4d37969534dcd5aa8af4b68a46d4917ab8a233f27ea5a37232934d9294b153a5ac6ab91996a929712341e5aa4a8c63e469faaea4c6c52e7e83a9aaf8691b49dcf472aaa69592dd1113f5e91149da254d1e4a2351b292a328e5babe1a12e93d1dcf8305e9970d496465ba221ced11ce4ac344fd53a594b57a4ebd13f41d4d49e5a11a9749d7a49dcea9a3de44953945d13a385a656a9ace50a7f47444e74baae24aa69cf4741e4e12b44ca6c9e8e73af4869cf1717a9527d5e27f0d5a52539e376f147a6813a6ad1e573f53d2f316bec8c91c6e4a51e8a4ad5345c8ba8caf9692345dcf6512539eb291a222968bdb44454655d494463654d2ec49cea915f5f50e8f5b))) (k 8 17 0x44b4246c7949f12ac893a6c8b9fcb7508a190af40aa5b8ba4116ea15ed04909229908c92f61442ace6b1b5e9ce4393e089be949ac91b9aaf64e1a25ccd5412451a45d6e26a73c6d43888a32af1b2bc2c2a9d2c9b9387f1ccb7d5e364847957af51110d42834b44712465a5783fc6c88abd7a8d21c57a22e715346cb34baacb7a3a9c469aa73855e7c55d1cad1ce6a91b1b44911ad84bd279aaf4a5d1c6f44445a34e7116ab4b89b17a6596e73d9cbfa5e939cf7b45e460d23c9ce1e642564b712f2d16f2539d4251d895c45d48d5968af45e922991215e8448f2bd68b553b33)))))
(br 81
(k 6 15 0x13519e58d0448c81679566197e8524c1428d444816793e53926ad08d6784d20c8558956568972ad863b9265cb542e62a951625fa2ae736c4693a419ce5f9564a942589b65b972af)
(br 78
(br 84 (k 8 19 0x106899956d163456148536c408954b955614bf514da8ca4612d32e6e8ca0f5551432cb995a3765678bf2aaa2cdc99a6f19858a0a5b55255456dc744cd0bc09a26d867a5abf12136e5aa117f372ad1913f36e66d886536e4218521a28909b72d465373aa5c58942a89b695c8d7b2529ab294f4dd59928ab32c658b932e463790249a5d07232969b48999896d054d1254dd7e0ea9741d7a5bac68e2dd47538194354957a3a90258a5c42a4a8d136bf67c3440932ad04b5252090230ccd7a464cb2ad075784c632af8595a2accb5896610a96956b12b5a2126103194dd7a5688f1c53758a5c6f15e8d67b5424db614555c374cd0a2ac8336d5e534db96afc9332cb758850ae68d4082e88a46a8471204b15c496b6e3a4b55d45dab1512d2dd622c5023a91a42d7a42cb3345aae7) (k 8 18 0x1cf0d4ac26c7f11a96a326d15677869b6bf2dc952163f93d5351d266a1a423f96f2d25a90a3b19b288c8e49b1fc452de8a2362cd2b85936bf1622c64e3f96e909b72d162a889b20643199286da6d2742c7f4a8b8a828154493a825b9852120eb173af4cb1cea11368589b1de2e10c976d89b49c7f0814d8ff331cea71318c9cf0b36d7a12145d7e73c2d2d454db5988d48420d664f885a0d2725e4295c649093ee7678909068bc64ab36d96d51ce4b9421cd7ead09342cdb1c57eb9))
(br 75
(br 84 (br 115 (k 4 6 0xa70fe48a66b117a59c2d15) (br 86 (k 5 15 0x4d514654352624d12148738989b22d4e26f355148f35616bd0c25392645a2ab934467afcb3) (k 8 21 0x33c910eab129c96a3a589b6858a3acaa8911544da3f9312fc9b46642526665752d1b53317f210ab3c5fa6e8cc2ca736e6a25e8eaa6cf26b0b2c68a544a72c44b666d889ba468ca5ab15468a42e426536e4a09a1c8c24994e6dcd52d43436e6a96a1b2110b4994e58d14a8962969b66d2a98d484194bb450656794e859252e83f3746c2c4612ec344d52536cba811626d86aab0651bcab2d8e6673aaf51507e578fe2469baf4d130cb90afa5a364dd1d4e0ee53cb45389a92840c94a78c91b1ac8b29c8f9baf49392b2266e4de824cd278c927096485379129e46cb0ca92a561272b5866eb909b8cabd9e4b4930b6368fe4b5194dd2b99af4b32925793349d2b96a6ecf5884952238a6258cb4a6a6b1948cb98a84957a5998665c65271331fd7aa49273785b5458a1615650b0cb98a9b695))) (k 7 17 0xdb0b35fc2c1e63217a3ec653242b3c1024c90b26d0abd32e32a706d9aa8a23cab36d0a890891ab2d2ad7a2257e8d245150d52161a4f94559440b54178ab85a157ab1162216bd4550d5fae4a10894657a599425c859a4d7ead0589b72d5e9969509b42c892c57a59942e7))
(br 72 (k 6 14 0x17e65b549517ead2845f92a56942b90599fc938a94e4093217e5b967655892a25a88a34a15683aa468d16257aadaa1668ac2cab116cb35458afcd1739b6a9) (br 69 (k 7 15 0x429123ca9e326daf42241b5023e91a3ca9d7a5bb9c95044c2cdb5e932ab1cead2844552650ae483a62738e711d5e92a5694273a24b91ce57ace161315e96ee7234a12cd4e1aaab464e78a91d435151f496a34237194de6a96a4aa1679b6a9) (br 87 (k 8 16 0xb136d7aa0a6a5495b0d17a548a98a95a8f14167b540fa46b54836796e33c224cf41c2c429aaa71aab290a92a357a10abd454b732cd55891526c5ea34b32dd5b191125156146e164348f17a9b45d622f5b621663d0b589b6bd4c885a0e44af4db5485e9b6935ca2a1270b2e4499728db6d150fa4790a4c883af5266dac5aa16c469524c92644c2d1556afc2350717b311ed622562a08f5e9ed15858bd266a8a7b071725bc5526113859b6bd2645e996b145512ab0cf2fd5aa109f56a42869425891b45c599130b4cc93a1a92a42cf10730892b15e9152c4935f88ac2d6ee7) (br 141 (k 7 17 0x13355c2fd9f4929c9f9234dd1992a3a11e92a34bf30ca124a8ca6d9e234a1538ab4951d859416daf4a4a6b150a12fd9e44a6619e44a7c8f26d7aa29198694e234bf4662aad2542f632246b346956d516285a2ae7) (k 8 22 0x46c553722a56afc65b9ca12562b57e50b3cdb19e2feae9f9b62fc97afe5fd5c5f86a83dbc73cfc46b3c4a27e8a92aa12fce73685e9a25b98683254ad25a91a344957a5ba2a56afc4aa84e736cfe33c67d5c39d1e5f99f6f11a36d7e509ce7f09897aff572fc8c97ecf10737a9e5f99f6f19e9b9cf3f0e79b861a344dafe1a39daa6d9fc562c4a733c91a7e4b66229d122fc8d2859e83af51510646956d514e49936ad39c6e0df6f23d3f2fccf1065097e739b67f2185e95b1919e619b68d09b52d0b36d7a8a95abf1aa5ea166daac6197e55b9c9e2e4b723cbf16e4797eb142c5ba4cdb1264d89b5fb3c56867adcc3469b61b683af57e25542739fcb633c91a7e9899ebd45455b549539c2dc752857a8a92a6a9ce7f33ccc4d485465254b57a285194552d56867af653a6695a168d6a8989670b4cd15739b727)))))))))))
(br 99
(br 138
(br 113 (k 5 11 0x26a8c95293324518bf29d92578a8ac260a34715c9524f9b69d08b44d1729d925f986ad) (br 109 (k 5 6 0xfab12e4a90bf3fa3a2c571205529d15e5597ea8a6ad5) (br 136 (k 8 15 0x7f29d1a50b0c25d1b4aca161a2e53ac4619164b96250ab4235665c8c35891b2254e0a757a7f9b286a89459ae1c971168da7f7307b45d7c4a94e20a632d56b242b51a54aac308de5387b1bcab29d3356c8c46d2b2ae2e5ca66bf122a292b41d1b1c48d15a468afa6c9c5caa6aa1fca70f6bbacac90c95c9228d2c4abaf89f5f899aa256a7a312a256a7a431621f956671531b918a1a5692a7a9127b9524e9fa56e08b11c7320d2b1ae9221a52b8104f1a6569ed665ab5) (br 134 (br 100 (k 7 14 0x25492a72a4ac45111256984c120f212724e7224e6e253ed20ee5397e91b68c1308a4dc52958a344e56920e3b9136d469c45396222cb353cc329cb1468831c4ca0a746a44b13693b60457dcc57d5d2d5a9aa56c6449891254b5236e2568912d4a715545194952b58335) (k 8 21 0xbfad42aa9d5f94d5555f48d6a7f1515a98c559234ea5a4b97e25aa4a766592d951854d5aaa499a9e5652f535235a95b19096a7751585491823edc4466ca19624b8df6da1f77aca8825c7021972313a93489722d49dc8c49afc97a4695c669a8d0c32c4b52b447a7e99c8c9da56bf2da5cd549fa8e95a7689d2c91a5b89468aaa968d254ad162b52fcfe1235893a8d1a4a3ab291ad4ad8cca42b4a72245b65a3092253a32c34695607d22d175ad13609728d49844c9727cad30d1ac1182a92e84f986b5584952e461ab4eb3516a112b53097138a420c6469232266a13ad522184712b25a8a29148552093af9fc5aaa4a787199c6562d5)) (br 131 (k 8 19 0x9fa26d525499ac4ad129214ab2bc61aba8ba663f926a915654a75aa24c8d4a83a8fe4ea84914c55a27425298a4d2ab289f9a95a8d15b4cd1a4192ec36091730d632d030d822ad5b1d11760ca4b196d54be92d25a95c5ed60b0cb53e509d44692254942c33544b4694f91a7f9a83fab69f0911451ac32ae5211796dad8f5882acd2a2ca4b5ac6aab50ab2c4932fac7a6ad58b94b55666234b15aafc5c91e5695e4e9562922dd2cbbcac6b2ae2e45c96cd54349e6625a42a5c4bacc4893aaf2ad6a0b1ad8d625e668d49c2cd5a6361b2426b3350d1355899aac7bbd899a3d5544e9615b3365cb5186a7a6649cd67719) (k 8 16 0x2fab51495be9a95cb495b25712ce95dacc7b5eb7d64292a8d2e5b3548c968949aa6f5a92db58b529cc36492d326b252d7f61e76292a1a572d8ea475711a9a9861975d4ac4864ad524a53a4cc38c8c302758ad6aa1195564a5aabd5613a8f16a53abd9291d1cae895a4ebdaa3252b4a3ad4c329aa3a875d4d6325e493a57256494d545432a2a1a6b5d9692b496472f09aad525a5979277256488ed645e4d5b0a72aecd4c94965a51c3fc96473f))))))
(br 141 (br 109 (k 5 11 0x6d2f50d15d515254b4c13fa1a9d08b94f558e85caf4993a8fa4286d25e4aa292aa9) (k 8 20 0x4ad372f53112e48d6b3325a4b51a5acf5354744c95e107233048b5ea3a6485a92ea912d445574ee8f1928e91cd425d5230545356329ad949a95a68d6c0461fa5cc12ce8eaba2e15747a794f4794f23f3e5793f515388d123a0ab29d17a25d4f48cc12cd4f194d67a51d111565a92e51c25966bf13fa3a5cd5a7a3b9672316b113f8b54e4445233f93e9fa5cc612c4ea5ab68fa5c87748c8c214974b55d195225ac451b5114b4de7e4fd2f2fd6625aa5d1ca765e462cc53c8ef209fa894723c198212f772fd3f0911f6a2a294f23306ca4b549544afad947175111472399aa4a393752c47ccefeb3aae4fa5e4bd66514b53258236ec992ea5d449edd6471958c3424e9ac665b2925e1525fcaf26f3fa8c3525354a8d6d1d5892716698b553512f254765313)) (br 147 (k 7 15 0x57632908b541972a4a5b3d1679ea429accc575355265a2d46b48c91cedaa8eca4545624982d5634724e4a9a95a8e88ca471d4d66626aa9a7e65cb65311050cb4b55895a9aa5299c5ca59114bc25d6b252b4d55892d24cd517f2be5a2ccaf6ad2c274a741c9396898cdd4b6aa2ccb94c4c8b93d25a9ca4288a268edd44b63264d14274b18c993255e88ba232d4753556b8cdb) (k 8 16 0x5accd2b4a417a64a3a9d246a73f92b4ee5213f3fccd2fb689924693196a754c34246bd246c93566626e99c8e7b1945c91a56a195dad972193191c4a9157230b2a9b774c5236aa6a5461a939986aa1a712867f66d2b4d65307086acc89306de578b52b54526e6aa3b4316a499ab3594c4c5481ee2eae94e99a2698cd429d52318fea1c744ccfe31cf454c957a4c4122bf44d1d5094e4f95e7f50c8ea624ca8a48cd5aa86b6c4448ccf5254757a22f434d4a9569b6e3))))
(br 138
(br 87
(br 90 (k 8 18 0x2dc53a9453b541a4a752992739ab211844490d0e248a757e25c4663632a8a8388d869fc24289c346d32a25921367b13aa50696047130a35aa73acc598de2365c9aab3469ce0c9284bf3facd4a5b98c12cfe244852b592324de1aa86a9c4d469ce46cd5182318f6508fa7399448a3d4a1a46d1c4529945723cad5b956060c6d2125e1a968da56b24a52dd128b0692756e44556950ba5b8c12451a4e837913aca322e9fdaa1064e9fca1142d513d3291a869cec152a229f16e1364294ecb2342357e29d9651a9442d0653912c911a44adc469ce95868c92dc5ba54e78b8954348cb54a544443506b74fac4db) (k 7 17 0x14f16c3ea44a31223f99251a2caaa967196538d29968c89c7671c7a332d2b8cccc51a66aaa5b171c65fa3222f0b2b70d2251329d92102c96793ead0ee408f6519b6499c616724cb199a9f0d07f32c9345a7d2b1032113d99b8c4350271a9e32465420ca8b5151b36c2d64a94252719f51d4c51a50a54529124092b58a9a64a8a24e932ddc6e7))
(br 84
(br 90 (k 8 17 0x1565cd35355f46d4b42857220c9128521618c3515232e50e5b9215585692e368fa9f46d2d2ae227511123cb92ae9a444e796aba450a1485116191e5596e5d1ce14571489613091b244e714eb988a34146a2909228892132d11859ce2ad1b2c30d2351227ce723438a430d1cf1b12186b0cfea512e6593f5bafa1cf3f0cb9f9b549a28a35591339e3618665dfc8d25c39d6ea31ce47ce75fc6d3386ac450a424345d588b1121868ba46a14909342c61acb286960b151a66b0a428dc364664450d84b1089104c2388518335958b2a564512c5230d0b1488830796b54db) (k 7 20 0xb14861a71ccd4f29c36e669719603f944812c49386a4271a0c99a9e7144ccb5290d48453b8d3a56c64a111336d3a1f4db46551654ad23241d6441718719f4b186cb45c86dccd1b25ce34e8772154f1bd175295abf126474ea09d586aa3cc7502a2962a6849cb49d2b5c6e7))
(br 81 (k 8 20 0x25d2a4ecb4c946499a2e5388d274a52547722e9322e99aae91ae71f6492e5741fd163ba3f332da3cd3cc329e322528d049a2cb346cd4c92743eb0264a565a1f57f0d13a868c333ca7649218ca4713053b26be419424bafab9aaaa5893a9689d753329e325fb8c91b6c2c53aa291771a36e704693a61a8ae212b2756e1fd366916e4d96c855889fced5747c85908e27382bea59070d41cfe2ac9e691931f444359128f86b2f91e5b0823894e852848894260a42e74592d2151f0e2908b72b4ff0d1353a8b79494b071731139c2fd6e3a91a6aa74348b642a227391eb14f911090c34b934acac910d4a59288a342e622a52a290942d539d6618228a42c94448d1925b93e469fc5ba9c9d4a9b6b5) (br 78 (k 8 15 0x254db21a909c644cad36cb764942434e336e5a73a2c234c9464e7458919cee34fc7d93a374f045c9ce77193e59a1a8da9ca59ce6d91639e3636e4e39e43170bf4b4b2c651b2ce972325914a4099296a2c95869192fe167384dab6a52b4b929cb771897136bf4b45f916b76dccc738b72ac75354e25091f4a4cb284e7908389fc2359696a5d1b16e47d4aac92d32c65c85928b39e1a2968b49d1b1079fa2e86cb493a371f39d3e25c50b54ab196a539d661ce6596eb12e44d8fe197214351785ae258982c94a9b6b5) (br 75 (k 8 16 0x24cb9172c34cc7d15942d5571886a428b27c8123ee38c9b636c9f9197ea50c91c72d4588b38e6622d4ead1864594e29d1d186539b6911f531968a791a540fea52b4b329dc68db9c444c164889285860da46ac47f42e5630260b248d356bf91ab107f224e239cc2186c20d32d589b61a4fc60a564219246d1b0d194b912ba892d83ac29094252d271431b85b5419d2d37a5e8da7eab39d66142348e26091a529aa889d44694a889aa7f39c86956b14f885444e719238a224a5211cd8275242738c186966a7222649ce559aa89459b6b5) (br 90 (br 109 (k 0 0 0x0) (br 69 (k 8 16 0x52d5f0a5379665b846d2d554f91f3b0d26a8c427cb72cc91254d2aa93438a151139c39d92528e74b4ad2967395c3595a3b9489f22673b0e3615ac92768f9cea50d2659ce28a361a2dca5478599a49695aa132daa7f16e4d85c9a51f4453e558cb26cabb990d19634a444160465d842e50d42a3f213058610471584c14463630511569d45586a9347d4b46d26cab25473c3586254d626c952ccab8d8d556a243fa5e23d0a2948f21c9f5086932d554b62224e56a3f21898aeb128d9a51f24260a14cb869cea7) (k 8 16 0x25483a46a59cf290c93086a258c94d67a27c7915d1b0d07b26d3d2353ed512a8f09b5895a539112328690d85a227539c85891c3632b10b186a16889ce7f4f844c35111aa89a1622f0b44f36354c9305112845e435134ad4f8c9fd665b53542c434ac6c2c47114ab8ac250a22b38d85cc6d2a6715552ce74f89b2b458a2289a1673a7e3612d4652339d3f1b3188d1119a8a1444e785c6d2a730b1234c34d8c34794e4a48f5b8253074451f42ce6752c485a9c444d68f94e859ce4f2164d9863d8e68d9136a9fd3e3248d29489a16d522285c6ce71722e58626daa7399d672727e3ca5a2d8ce192b15863606541936478e7539cc479628691a7f21673c6d2b33))) (k 8 15 0x1a4910489dc6336e668dac4b908b999668da6c45a7c14e5fc34e3998c94b4a14664e1930d44e3610d38e5a8d284b6a2653b2516ad1b68da3203b868c329dc6409b67f9988145cc936e4e49cdb338515354a66629e370d4ad2114e49b8c4654b4fe1a94a362b49b29c9371b248d972a145a948e8b138cfa98829cfee35142c4b729cff3316c435873f049a9491869b671a2c539cd1b6492d508719b7332666dc9d1b91a548ea8a49ca74cdc6267174ae36e7)))))))
(br 147 (k 6 12 0x2d6268bcd4253355a8bd64c2ce310b4d51748e829bc74aea668b96ee704ecb6522849a9628ea2e5792ee72d52985c6cdb) (br 150 (k 7 15 0x45cad5151d0a2af4ad474e74e91d7184bad48b476530723e192b52b65313095554b564afa152972d45aaca5968ac9a086994c345ea1adb1214d652678cf5e66e4a63e2544ba465897e2f5613489546d942350a2a52a654b15a885246b52c4d251e8b410b5539952fc415159f3516a4a91f9ab261a324a94d62e2f545434956d9cf1b) (br 141 (k 8 20 0x14145c5b56345e97350975393b41a6e0d15ad5d5edb49113d5ea72aea95592b66a5f53717a56cd68b1929e8ba6f314a40d15292a9aa866e143172bd7f1d216a88b7da5519a852af54954814ba1b28e429ccfb2944a285399f655293b89151576ca8d204516cab107d42b2aaaa8b4114a6795a46cd6322f49f12f4ba9c4692eb112e51b3e4621565195454d426e165953a67a94a28fa20d4f1ed4a8bac57e0bda0dac5057a43d1d235f45068ec7afa91ac447cb1b8a9451616515125393d52cd56a19ebd2bca0c7c3e8d2d49222f49da289db292a4dd4b0b13a254a55954160616c4a342d4a52757a294b58fc649dcd5930d17a6884fa964b95ebd2b47d2d298d766a14eaea6735a28aea964bcd67a4d6722bb7f63d6f25c99abcbf8e857af4bf17a9f8cb9c6793526ab519ec986a6294a324dd298ec4c2fd235ee3aa2a1adb) (k 8 20 0x9d23264a8257a670b4fd174dc57b8cdb0539124e9b6b5a5a468c81c8a20e4514b8f31914699c8c68afcdbb29230a22db65d0c64ba48c9197f65348db13d4ce964f6aab516b233424f71228c669a5357148cbf4089528a4a8aaccd3f9193d51d7d48d6abda0847d6a5fadc48d4b5142e5228b415f5730abccd3fb6d55231124ea7a2247f4b8c6a587b5f2aa2733330d4a2831f5ac649f8a5cee6657adc16b574b8a509744ad55e5258b58d3b99c2cdb64c345157a2f62619353297452845ca52b5859b671cd42dd3a9a97a2531336d0d9b8db1654ecb78694271cce463445bccd1742cdb38d7f1d07b4ee32a5a3a23b7b4ae0ee7)))))))))),
(br 105
(br 113
(k 6 15 0x13b28d3329e99ad69ca5f2360c545b92f608c12dca34ad394962a46553211278ac74182a0c95238aa3ac922ac526628d4d939931124e5ec3413c6b484a329e47c8d8309)
(br 144
(br 132 (k 7 13 0x14e558955da64a1026a5a9ea651144859a65115d94eb50995aa6aa911b99a7a44576171a98f65da37110f65da96a2d063ec10389d45d948cd1f4b588b4483a4e97a3646d324c5295045b93260a263e24699a1e9bb04cb25255a1b071072dc6f3068e9aa528fa1f1b107a3c9576bd) (br 134 (k 6 10 0x16b1f48d654a4a53144754e475295d9291d461c458a2ba49c459a2dc8f23eb530d7aa94644a51f97a724e51d519652ff1f45491ca4838389dc7e3647d3d4a622d1) (br 138 (k 7 14 0xb728c4a52a41c1c4ad3b4bd7aa0c948e94a2dc8f1d57aa924a519523a902a0b344cd6d4ae0e4a596c51466582f4511d652a983a2462c648fa465f529958a948d9b1112997933b0929519415148e94aa2cac52cce0e5064a26f2b4a54528a94c8e22d120e929234ed4b4ad2549e6e24697af492a46754468a246bd5c45ed6497a6e93a6687c76c2c1) (br 135 (k 7 13 0x54c75414d4a1a8a596362ac8b116cb0bf0632cfe2ac7722cd6c50a922d8a932ba44552369a245859983114ed1d5042051154cd67aa71525e9112225baa492a36a9ac232a8ac19eaec5758a358fe49888aa54e564608e655d04a9cd460c748e983115dd449ca4a519821365dd4d452ae222a711b19350c39ad0e3695866d6460cd48da72bd9d860a0f532a660d0c9ccee831f) (br 140 (k 0 0 0x0) (br 136 (k 7 12 0x47ca72dcc31667d03ec6d4e0fb1b099a9a2d2b8f891a6e7346d76c111f08154a9cbb9e8bbae91b2acbb8ead4619a2438d61972347d079e89a4c860a4683cf4ba16b1b1772341cfa267231525ac6c5aa0f612ae3ac504f932a91361ed3eb52bc83aad8a305234984c9564fc6c9723665a572353976cd) (k 8 15 0x23ebd8d956bb0835dca4750bfa4b5916b435ea7441a2444853e538351c578ab32d3b331d427c7ca3a3a9aa46bb5eaa45d87d4e9124e471246266529aa7552cd24c5a8e21232be52ac94a97a3a9adb438dfc51d51ac9339aa3a16a2d11e52cb54b144d541025e54a354e5e3fa7f334e8a514b4fd33a9d053512e51c6e3e17d1f246a0a6b4511d9fa3f1b5d8a51969962b045eab291a829a8a3a672b1ecab15ecf8b79fc6c7f949261d45653a3faf4a2839a56574124b350cd4aca63e5445297a712528d97c5651d4d696b1a468ddfd8ad1)))))))
(br 132
(br 134 (k 7 12 0x534892f65e14b3aaca9eb24cd15abda0c7c5b9962972f2bf392de3e838912dd0732e4729282192326825ecbc97adccb9192f32e4e1272f838a6cdc3447564cbe371507b32c48add7a122bd1d55a5499abb) (br 104 (k 8 19 0x1272ac5ba7288a4699a5e15e49d6cab838af27c8f4be3646d373fca44d89f147a6a35712ac69222752046691a4ba7a55cd4534979eb24a3d4427e9a55ccc23ecec2ae265ea638a5e5793f298d91148e1ea72b2224754469a52c7dbea5a5e84959a4de7a97c44815642968dd35315ba468398659ca4538fec90c144af6a63352d25abeca4bdc28bdbd8c90fea1a5e91af6bb1f2369195d3348dcf6224cc54ace2d52db8b269a46c8da0e8fac6add344f54b8da0e7f4cc40913235e94f19a51c6d2f266afa9e97c1d2794c545585a9424f8ae3f912bd22aabb24ac90f39479662cd0a45457916539266b1925ea521d4c9249314555640a5455855a345d94929454ea4097acd5b8649e46b16e3d9421ad6acd21e2246d250a129d264f8ca47a37112042253e59af5830b) (br 154 (k 7 14 0x9f509168d1d5110ad255128112630840ab51253aa42054513f1b99827c818dabea79e8a595a3599a9e9d44a974690da3592a5699aaca7a81858b35db0449c8b9493e13d60a6218d2e4093156d3f1b48d4e252954f456966579ae16c929a9c95a16e56a84c10e62b95643a44a95d9494cca795f4b2a4479968723698a9a94a4a54cf460996cd85a5ebd) (br 164 (k 7 13 0x2ec8d2168aa05452acad0fa3a8518892f2346915a812ec995aaa49185ac448d539118a912cd23693a7a91abe48eb2a692341e8223683d1c39c8d7615a4c9823069a2ae82c196540a5449d6d21ee2496faa0d2c60902a8a833d85a5ebd) (br 94 (k 8 17 0x46d234bc46cab66a8a2ce9628b655067b0b159b4a8b152369ba8a45966bb1364f98653523504506eab2a7a48e7256923a6ca51215a60c7d1b43c1cd2a4399aa5c8d7657d0f0c166a9647d419e9f432cc166a976f10ea985d4ca7a6e9e8a8a8353286a9a8294a467f8f9394dd0749d41465232468dca576574a0a529523292a52cd2caa085493ec14a4b3a9cf616514919fe2b8f246a8a2a46cab28b4b29b75859232b32928246c812ad9a2af374ce970ba9894a1f5397e14a0a4626692b3487a668fcf491d2e1647d3341d0f4649ba1f235d93d505238a9154ce5f7b19251ca1d06965152920e9bd2ea652d294550e2548745529ac8a68f654d968da4a60c2c60aed156692754e5f712369193751d455053d8592350491cdd762b2b6c6d474cd2f4dd2319aa595b466de54c2c2be3687aeea767) (k 5 7 0xcb12a65a24a72ec2649f21ce642d02c123e8794b0ea53a5616c9))))))
(br 136
(br 134
(k 6 14 0x5a99268b3494cbc0b564851986875499b3d538a73a88fad4912b4c944aa212ecd21e160b530d0ea93342a4972950e66a458a245771b)
(br 89
(k 6 14 0x215292ec890a72250a8aa8a3ab449c91224f0b2ed6a99244409569790e51aa448a2a548b555a945d946ad0734a54e42e2a4a512c914e4d61629c2a61f0b49d15408e6c1)
(br 104 (br 147 (k 5 11 0x26d1f4c4974555627c81609294556e11e42b14b75ab3449a5215694a262aa3) (br 138 (k 7 13 0x324c1149248b2449922bcc31b4ab2d47d3c8b523655ce4c92e90b4ad0f3d2462673d4e5455553f8d90f95a532f21e8f899a5e630fca72ad298d8630fc874a646a314e499294e5491f471629822dca49a55209360aa4eacd) (k 8 19 0x214428e71b10a4b8a38db0460aa4bd8a75a9462bca928c62aac8fa4683a163fad48db04539565796ad4b1254a6b8199b3466a0e91a3e28e376927a9792342d9a4dd83632c28f95616ab4946a71fc66c2e375d13d28cc518aa927aa396f4be66cd8da0e3349e95248d9b3385839ad40c37548c7542e36cd94d5c4d63e9188f93ea7099668d6c58dd1491819a54a8b3d5e532334ea9aa9aa722497b1466ad3298dcfc4f61691a3e16a609523ccf499af6a298a94cbc47d4e94a8c99a524de3e85b3637391168da5614ab88ea31a4648ea71b22ca9cae7a55818c759ec6d45194abad88da8ccd2ac750a79ea263e2d48eb04a911a4095657b358a1534c672549833d21c55b36170f))) (br 79 (k 8 19 0x305352168f956478994d47d256b50c1958429cc8356e7e9aa9c99a3e9aa5261132539d50b8db3453912498814a4ab23d1f131304a5539131b9583a9131b9f9e41752967abcadea71575b0a53054eaed44294c195a6a103955367f331525596a30ca4948fa75192609fc898d8b516a21cad3585a1c8f926a326e99887858cfb1f1b5f4ab33e57cdd5f95a3e4a4182873354e3ec6c5363694abf3314d5c63694cad1f9fc5411f95a6a9fb149ac2c94a4d9b27) (br 154 (k 5 8 0xc33041b58b2f43899b055d9e88da1ea7225462173357421cb7236364c4c123d8f87a9d9aa9) (br 149 (k 7 14 0x20f334fd270c19eab2979570f09191e38a9d0b2be37a1e4765ec530c87aec87a5ec911e39a6ec1439370fa3691a47d762048d53ad4ad0a74a67a3aa5ec93c824d5e879379f93f218b28fccc9b9568d9362cdac2354e85ad446c8f53d759aa9) (br 169 (k 6 10 0x1478d93f2bd0f5da176b04f50f3f14e55a16cd28e378721e57a5e56d3732cbb9fabf332d72709ea671b48d4e8f9775d) (k 8 21 0x12f1d48945636559773330d0b24e878cdbfabe619dc8d99646c735d89b08728e364d9965ba9c2650ebb5a95a0835190e97a9c93648304998da0e87a5e99a1d8a043ccd878d91bb5ab6a712e4390257b149314e5aa6d9b3f12f23e94a6f3f99a2c3151f2ed0b5a91653827c6d0f47d234bca361e3c4c96a22c94cfe5e1833f0c645cbd0e14e4991ec92d5460ab9998c7722c32aa6a9cc58dcfd9b8511b9fabe47846d0f62d265e30cb52b4c93c855b151f24d0b668459d49347d477b10b27ed1aed6a4585ae7f1b42d4e48d0b0a78da16cd23ea3c382ed2929cc98da1ca361dc4998654aba4cce1e26d0f9184fd2f28d92579965b98614647b250e4fd824fd6aa70875aa2427f4d5b50e66b16364ce176723643946478bb102a75a95a0878da9d1f42c936484655156d314f6364cc8f87a9cad9271f42d9b5d))))))))
(br 134 (k 8 20 0xa8cb42ed6b2722a9cab224f1522a859c54d12b15a5994a5ecbd4d8aa1642e5a66ce6e225a9cb156547d0bb090b47d2257545335394b4a291b41e7248a4e968a9b2b142be36b0a72afa0e37a4e45a9f0b17aaf95f2f65e4bcb3a7ea5aba61c6d0b9dc566241d6129e9145429a895ac9e522547110e51a5e913349d97a9796e56c93a685ecbd4d91a0e85c544f4cd8f98a4bd238ac3e82c910e2f59a5192f13940a6247e83153152942d931908acee3ea9a4e1470f0c9a0a569cc552747d299789c99a4e5518ac7c96a9b0b14666aae4a47597c9c8aaa24f63f0f5b93542d31545413252920c97941a5a1641c5466a3e8ac3e0e1e4cd2a69d862cbd0ba6a6a8ece44be7a9daa24ed2f8f8cd85d6429aa72f67aa893d336168acc636d1) (br 131 (k 8 16 0x11b5e9e53d13247a1c9528c32ca32b66645932cd27e139309028d4b5125dad4294752651d5492a59897cd5314750f23a85abb151768a8bb98d257a524892a72b051a653ab30a2cd5398f91e23a9d23e1e8589fccd0b23d458aaf682c12161cd29499298a88dc2d1f43c8da53153157a1e42d93647a1c61a4c45652755495359b245464a91a3ea0a629488ea4aab292a8a7491a6645a1729969255052b47d3111f475255594926aa0d453b2da59292532da291d9f88f51c66c2d291474a64a95a4697a3f339c8358af518ea3fca49c9593365228e6b1f0fe3354b57879478630c6a5abc8f55c2c3c95b1c53f1ec8f2bd9ac58d9354b45199b1f3161e2929caf52f14b4d2924cd2f5e94a15f3385d04a594697c74254a38db240b46f4a93f4ad0b4cd9a4cd4697ca62ad1) (br 135 (br 140 (k 6 14 0x8fa2aa6a3abd09947552598bb42d7a8a9922a4bd62a1c6b5d45449fccd52599335ea2b2f18298a3e5291229c9d59a2aa311f4550b649322751f4557acd) (k 8 16 0x42cea40d248913a40a7ea2aa6bd17aa29032b08aa5ebd2653aa2acc99a168f9412051b9591547cc55e94519566c90c510e2659a97b057a274a2b24ab59ce45d9414d54d46cab9582ec8f42e36c1514ab5e853977452ad67312aa3294aa697a4c93f8e830a7b350732054e750e6668f30b47cc523e8598b1d272bec55920775d98a53c6d615142573d53a3e85a2a09f2f21d8ac92ae62a92a242d3b9c9335465e27a62cbcb70d6a2986c11a6824e52f4690b46c7364852551b0ad6c10a3a499b1b50d392663058b2f9a8c10791767a4ac6cb726655a3ea32a248e729998b2f8e9232f44e6b264a9c4ce731d4d44754f51247411d49aa827f2831f27a96a6a306824f6722ad9b0b9284495264a8b2f216a2ce44bd39a0a3b618a90b2168fa2a62d847314e62aac6689aa3a9da9e7a29d1d2f6668f9674ee171b2829ad1662d1)) (br 140 (k 7 14 0x12b2cd4560a722a63646d7a8726654a728d9335eb34564b75e88d9024793e43af44ad0ea5608bd294c121d5246d92152c950499a56bd15164a52a0d259a2f48b2cc2f6f72b978c9192a9047d4e45926c954a82cd2cd4715) (br 141 (k 8 18 0xc94944a98a54d2452e4a9a8b793e8fb04a998af4a5a929ace42a6928fa6b292522bd2759c57dbca5c7cd6152a5264c92f49ea96accd51d055dbd7fb3a4e8fcc4989128f9323dca52a264bd32539474f22665aa7ca72ac94abc5393e55c7d9ad117a494c364946314b530552959655351d4ac53a6692860ad4814cd7a2e2a6982a73155217b4753656c9a482a5925ecfd2f42c2a4bd9fa5f1d05ea7ec99dab25663b494ae6209f5aa8a9fa6661aa492986bd0ad2de7e97cac6197a92a865213b5ce9abe93b9ea5ac912d64ce4811929cc7464866dc51d9caf4519474eea36927361246a3a76aa99a334a5a694b28d9252c93a8e3b492e252a5e85828cfd2f8ecc4a4a56a5a4e9f8f649d3f19c7b668b54ce5e174813349d51ca5a315) (br 138 (k 8 16 0x15917a892c297ce44dd335bd454c57a93d249ca92a69498eacc9ca3b2b10b4bd23398ca2569fadf394089cc2d234ad1ec917a528b364a7295a8451672256b7ce49ca9b4964aa493a5e4e52532d2f9594d2c2a920489a4ca49790a47a9260a4a4952f4a6660b593fa5ab7492a6c2c1193254bc8e8db95e99d6e6ea2ce428e4a9cca6464a52795855d344dd1254992b0cbd254c428d3bb8ce52b8f8524a933529a6adc8519b39099d24a9b0a4a9cb0616d1) (k 8 16 0x12526b4115f23d3764cb411f2ae832b96a3a5ea6492a928ea561ccab4ae5b312844cd4d98aa409565aa667291295a93a598c99699a2932547452cb58216153537609932d47492cc5294c847956954f4cd0d7295bb44257594d64a8ea4652cd14d652345494d4a5a1c4a5a2cd13764a533d96ce49485067a9893244b04a12a43a912c94a52a2ba98cf5293c84c912c14b51d2929a9a33d4a4d64c5354944e8ca40b04c914f32e6a29ab768ca59a2628eaf53526a98d24a924aab8b360b44a6ca69727)))))))))))
(br 102
(br 113
(k 0 0 0x0)
(br 133
(br 104 (k 8 16 0x4f8b557886338b627d22246488b644a7eaf1b2ae57cb42bd6e88c543195e8aa464186e2bc9f218b72708913931c8e360991d4bd919cea64ec3c889fc968bf13e6313e278be3795e732a6368b648a0e36129cd8fa19457a6a0c4f98e4e41c5395e2f9ce960d64eafc4553f6f1fd4f2bc578e2a7a9e668b266879225b893a1eb7368b750eb6444bd264e215ea697f1b43cf6272a08f7112de2a2a641a871b4b44ccce0eab12d57888982af8a85584c6a6b794d3498a464a5418ac4498a2b251024eb064e14caf50e6693) (br 134 (k 6 14 0x514b519683a2b2950539272a58b7498d52c224e6267ce64e224a715e5fcc636c91768a91548e37191372bd6f9885ad3c62569aea9e5ad15374a5514d64e09320d2e1225ade4c59899f279ca8311) (br 139 (k 7 16 0x264d52accb24c63d353191b4550f39a8699853c3d276597632d2550d26b12874110f65a864dd4326b316bda110f98e4d855dd5b4563626454ac4816ac242ea6a378d5204bd4d533459962c48127526212991265dac6b24d559a88a9b072550e82c123626260c6ea6262b1a968ac6d0f39a0ea1853c6e6650d26c90bd182a98790f58e5a13ecb50e6719) (br 149 (k 7 12 0x15e91a5b5718258a5abb20e275826589ac64c95065b33262204653567215b32e6260d4c55df424cbb32e6737356222ae1f98c7b24d93272322ed826485ba9ccb26cadaad525049d2a62a5ab113252b0f) (br 154 (k 8 15 0x15aa09430911b3561244b04c909dc3d4f539064b887a6657a9c91499094d87d55aa409f094cd527715e509562af094cd528119249a9639a8a20c738da5a41e66245572ae48c6d2d2ae3fc248398253ccd528b212305112b4ab41ccb99854db358ce616c6d418c641e668b2accb8d89499e9da0449a7499aae4e9f2324671aa8a5255d4348d252aea5ac6a1a46c132c16d435797f1b84929a29099c8cb13e5f9971b998b109d6092258942bb26cab878830cb356c73d48d3352e4ebd) (k 8 16 0x98b0498b254146452cfeb488babc241dd3d84a829c8778c9930f116a59566598d2d57641c92a528ca8b1f2fe362accb46e66196c13252910d3348e4e4e51926cab87d4c48d5e4b9566587f2d576425314652923294c7cbf8d939504c9465538792542421b2667d4d2393a2b8f262a0a1e4c5625755116f4d29b39247418491f46d3343d924cca9c6d0f8ca2b851374cd232474184891c24a99c9256496b12eb4a9b47325238ca2b7b252919235d92ea597f5bc83d4cbf8d9191573187858d073154c1935341c952948e4e8adc42ed574cea61124ca0e5ba2c7b32cab2fe363555332cab87a2b67))))))
(br 101
(br 132 (k 8 17 0x54c97a0e87ac42ee9fa0e60dbc17b4d448be60a0e571ac20cb6878b551d6d631b05353f9e9cc9eab75328e361471b87a9d230992a88e3884b8e64591ebd5495a55822d7a8893ea90a354a654e4d4a73f8a72a4548a73faf4b544888aa4a722e3792ead2ad2646c3991e41956498b641d463faa48b90e499568108ba36c122507518fe9f0ab878ab39a4e3faf563330b72a53a48d2f45d4e0febd2a4549365ec5c569033509728ca72f5332144899c9c9aa429f89f28c6c55cfea58b699a3626a9f43498aa547232361fe670758ca48b91622e8d944614c57a909412f5172530d0fe8b4c89913abd60883c5c43d364eaf562bb0a98882767ea95892313a39cfd7a28c9326f23262938b14fd81b68b138cce2e2c491c6e1b15) (br 96 (k 7 13 0x1234ac28c67589772709f53854994991e519589771b13a53899a9d7a2a454ccc8ba42812f56212a9d46d7602590699aa51eb124c9d12e4ca058b0f17628cbb588b12ed7a88c1c485195487f4f9211452325719247275457a22e3aa3d2b46e2315) (br 88 (k 8 16 0x12748498a331b5dc8da835b14796a42a0a3294c8c25648c6f8baa43fa7cbd4365248c9f4368248d2b0dea924693c363248d3b27f334bd2b4951790c545151b3562e9fa6a48d159089dcc5234561a24e91a6b315e88940899cc51524240a26924850d2068222a54cce330f09b2aca3548bcad69945e1a46d0f4097a4f839ccd1b2ee530715240a1a4f92f53d3f28c7f27c814ce460ab24d3f549025f878919023bad41a99541615699088bccc1278ba3d2f54c6c54a6691cfcd1cad2127e2a4cd2343e0f11) (k 8 13 0x1235052943c5ea6a4655b8784cb160e12345e42bd8a81573390a470749c998de5bd6a4ccbd8ac6c9f9462b5514c5218ac5c99c6453a2f0d94aa41367323d1646e1a106b721cab4a8a7354ab28d3e0faab2dcb51fc5b837a356aa70ca8691e45c8b49956c55486916539464314ab4996e6aaa4e215687a9c7f24cbb3c8322655f4b554b150228d3d484b722e25c95cfc8b9389748e362a51787b14485524a93ea711686aed3311))))
(br 93
(k 8 18 0x2224651aa130446d2907350cab4ce424ad218da6446d328a9e44ce7e2d4a18d8f291889121216ac3c87a64a8a369391b5ba6b114558214329247331aa8894260c5c449824c889286431b23650cd612951828aa321566ac9c4dd5793ccc9998315048c7caf95a2e90c6e221132124e9acce128b14214e5bb54572331b061a190699a744cd174e93345e371560a5213ac14a60e1ab414c5211e45390e4b9322dd3ac128447d824c942879212856b1b1328391b5085518d271fd833384af4a3a3691a52265530c55b5328c951464f31b236a9c84595299393d4a64323888bd1e45ea6b1b84c3494945275534a6669d93f43e3646d191324eb04136449324eb56464850f2d6362649d60c244d6429488dc8e130709d60c557a2128db55071178d926959de1ab1)
(br 145
(br 149 (k 0 0 0x0) (br 73 (k 5 9 0xd145d0d43c8495250e2e45e2a86a1f5b242549a28b9178aa1a33d1f43d0d45cb74b2527b) (br 81 (br 138 (k 7 12 0x22e90a04953442131b4462e909214a61a25eb168c9c27f1b589113a88b96ab1408b12247f4f8b553d0945d0d64aa48d91b548b1689093452f46e1a4ee42b7053c6d2f4e511548b14a5114962e8d1624898246d2926d5286a4319) (k 8 16 0x43d3927cd1434909a254a2e2a4fe8c88941e1a88ca48890d485174651146e52a724246e5250d0d4445fcaf8da969dca5a230653a3d3f4bca5a76c1c3c7f5498365d6b1fd3e1524fc6d2727e27e36a5a7729b2897a0f1b52ca1c3d272aea2a9645e4e27e3729adac44266a689099395259d7ba5a429d89f48443d625f8b3a770f4fd4ea98d96b30414f095255b4f66a54c6e2e22e4fac4588e23449f2bd1a9d1fc588fea9838624bf4fc9f54c6c5495f7b1ad271fe2245d3b8cccc8ba0e4854388884a1e9390915b849929fa8b414f5299aa061a4452a20c8d060c9eb646a326b4ed214fb3c18b434d14dc267e42517436969990d87a771f)) (k 7 13 0x1a30904316c9784ac425d631141c344f26495221e4325d07588c941d214e5133d21283a7a9d15209968a2f1141f0645f2e25eb644507a3b145894e29c6d16c53ad52184a3227caf2fc9d3160f29097ac43b6897a2fd2fbd8732bd3e24a5392a689ec2fcd62b9672194eb72b49719e7e4f61a56d9729e2f15))))
(br 149 (k 8 19 0x4449745413e87d6d8305e8793ea747cc625c531991f41ed7631119890f83d4d431078da2a08d8a95e4b8e6c512e23cad8aac49d115398d14ba9c2c63e628429cd4e5315e50b3ec646d2149d0f23687c1ccfa9856d316286aa52975899f112371711f43d626299f0713788a729489f47e368395b1599883ccd292368cd1d1f20e8ca2e9d1074093e4ab3e86ab14e3149d21e4fa9ec629c628975393a67d8d5622e87aae867b12f2bc8fb1aa6152689424ceb6a4a6ec523e8ba3244542a72749392150aa68c922cf55a2c23ea795e678cf47c9d338889cc9e1a2548baa61e93) (br 85 (k 8 17 0x525174d662266b6262d145d213d8d14d5214bc450d0d145e52266430707184a1a4cc7149468a6a8ca428ba1e8697c519888310ca31a28797a86a5eb626a929116897a9743e9a2f4a91a25ea4281212a5a86adad68f85e93eaf2456599a4b352ae4cd5eb786e2192f474ecc78bd5793f1783ac48b95186a1e45d0d43cbebb88b16c83ad87343c9920cf60996892a5e98d7b1cc8b4ba9c10922e6ab9a2e730e73304e3b93e45a0c344a11ec919a8d12c51a5ba8e0e41c231cd2e9d0af5898a4e854a129c971a4c453b2234d14693a22a4ca5a258c834cd7a29c7312f2bc9f5893aa31524a4ad62cce2e2c4914e5193461b15) (br 69 (k 7 11 0xc52744e98a53dac2de2b83163218ae16a898f8d66294e6322283a2a6289d3797e57a0c84a1a6286d4bcaf2254e4ed4c4c9926a91e868c908d8b917869d62a305334a443c548d0ea5b91b1f11aaf23d4e234993553aa3) (br 65 (k 7 15 0x13122427d624e97f0713f1511f1f89d3797e670854fa5e8797e5b13f29c51e129294f1f43c7e970d52154eaf2522dc8f91e8789983912a91dc83a1e88b4483c342647d2de22868b712c6b83a7d6213e94cfc4fd528cccd2516240a22d14362a1624cc1c7b224c12bd3a09e54d1e87909192aca9a94c551122ab726d0f9faa4af09e8791e57b454ea3) (br 61 (k 5 10 0x6713a6289fcf4c54554e45507a39cc29cc53994c15f29449154e90f2bd4ea315ebf93aa398b43) (br 81 (k 8 23 0x4d4265a290a2e2a6928cca446497c24ea112c94a51110c54ccc6b8ba1a68c540bb174a5351dd210e26aa42a90ca8ca7e121935b47e1a2672f23d1f1324c5a311263212229f4650f1330d4b85aa7ea90b6cfd53334940e28f5493f1f9374ce5e1c55e4fc5c94a22d112f84a3268c362a1d4689529089f23cafa4a4b2910fa48e292cec63d1e5793f17838448faa949488a7692a7c9905350cb61dc5d82b113222431af6974351545c249aa328b392c630964f2b876224e613d2e4dcfc94a2a398b61de7c60888cfe2a86dbc4b87d7f07d18475438b64d87d4b915bf8fc25e2286a2b1f1822249799897ad8c125e3f0f0d22b8c91a50e324b146a3d520713a9124db248d0c635adc994a8448e6359365092e42ac48896e8d265a2a715a284953460e2c4996090d3462a9d) (k 7 16 0x1b494a2431a1e88b074d25d150664a62e53917e5917b584ba0eb10b7445a210c898bc5427d128ac7c68aba4ca2ec5147b786d2248a9cc3f97a3e21a1e578ad4ba9cc65ad1f23e3398ca7630da1c4952bd1218a5383862a2507878663151f14c86132a721247c799fa248698b3112958a3e4e98b0739d4c41d62494959eab641d11a39074463e4451741d8a41d3b43))))))))))))
(br 132
(br 96
(br 113
(k 7 17 0x5dd0c51e96b58995daa42649d5dadc0d92631921a98a6d2c961468bada862fca31473d485bb29aa3d0dab66c51d6cf628c991ec5193ab75d892b26c4aea50547b08becf69b4b2ec7b35c9c26aafd6d5350c6b29aa9d2e4f3715f54a861468b1acbb93ccc2ed3a3e84b53554b0695177212c4ea24e4b9ec6b2ecc62ec7b4c93343c8c50d7693ad6177273d847ccd9749d1717)
(br 133
(br 104 (k 5 10 0x111274d52042fc878890221cbf2dc9d2a5aa336338fb3d2845ba54875ea2ca590f4397eb3) (br 139 (k 7 15 0x24cc92d6af91bb991b536a659a873d102be8459673d64a826ae0c46cbb4ad9c3252a9a89540d6423eb32ec934ad2c87976a192aa593c46d32a68ea2ce6a1965d167352057a2cdaa8723633a4e8793526a9526aa0af57650d4d49849aed66b108b498a95d966bf) (br 94 (k 7 15 0x2251528264d744b9762ed0e2ece63d9331cc39a5516599332ccd7672faa091b50d254de6ab3aba4e5432a6a6504a9624a9a6a515d96647d1527d0e24e8da0d354ccb354cd73d1231cd2a43847cd60ac392443b4a90e7358c8accd1609f4f27257e3d7f17d6f43ca9c7c8759d2c49d3343d1e4190e26b1b49d3e12a4495a549327f0655052a4c9228321c9d11241a5d7613b0f17d1f27d66b1) (k 8 20 0x9e95a4e9aa5fdf52d46410e7332439ac6a61b4be9f4a5a932d6a86d4f49ea650217e58a653a23ea4d2d5915a8713a409aa245762761e4bac4bfb888b4cc999cc6aa5c4e9aa5faeece51424576ab94b4f55e52d5793d4ebab3152a58bb27d62275661113561e9bade5fa9e54aec6d29ecb204d397e8b17ecaacc59a7d0e2cd2d2b43190ebf11b4eada3695a96d9cb4a5b591674bb884396e4fa7aa59d44a952b12cc58b569a22d9f35))))
(br 141 (br 101 (k 7 11 0x4d44dc819acf5592649a8a3548fe9388f1fc3fa1c3fa7ca39989f21ca349eb6b1242b69595342f67a9ba72c9bd955494a48c39bcf66a8ca9c2a4b19a95b91a224653217c7f4650ebb0bdbd91193ada5263315) (k 8 17 0x17a50cd4b726421c952a7351fe7a316119073d5ba32a7097284a99ea875b1524d4fe496865b8a1af43f93aa9a39170b63faa6b6b110e3b906152874e85f23d2f399674fd2e1529ba0c54d6cfe2f4ad8c84ecfc8f43e87332229092f5e9a31f0ad274b12f5528cc542066a9983f91e9787d9eaa4712dd195389f4cca958856942a93451746449e2ec98a911534d18fa8c5ea2e4c9118fa2a27499153331a31f2231551a2c58a226a9335168e2a4519114ae54284654ad3456dc66a0fa2653b4747c88a8612b959acf6425654b163cfa6eb5cf454e1e5155e54e7f331161429526eb11acfec789b9fc9e1f8add4d3350d5e49e7e50e3f4713da3d342c55952d5e90a2a99a7e87c8d7a4c4a494929eaa2fd5952eb7352224de6b3d454a6aaa99aca9ed0c52eb69ec9e2ebb)) (br 101 (k 8 20 0x1528c89d5166b3333c9b8933254d4456b15f4ecd667271215d52f14e448a6d14a34dd624eaa4711495553aa2cd44eac3279982c253c3d3a398de9bccd7649c9a9c4634659e1473349e2b170c94455222ea2ccc2a47f99cf66b07083a4b355053a29aa950535a29334be6f5b0a32ed1999890a9624cb30dc67a8e5f33939332233533d5f83d4c87890a2f192428bc9c8baa6a2cd6664844e91e9ba4ebd45c45e67196789fa93198ac8c2c28f4dd3f1bc9f4be664dd5393824c7f99d144d53d486de9d5861e16f4eac30f5da4743) (br 145 (k 8 18 0x68a8d352f452499cd49a9ad4351d6c56d539aa865b85b1a31f11756d02cf4554635850e2e3b95268a42a31ad274b1a25e9198fa8e7b0b7a589cc652704b54887d254f93d2e665862aa386aaa64eaa53549c939aeb63dacca1a6a1529a8a24c9f43d5b45d10e58a42bd4b4e607d54966732b854966732f6fa2cc83af454a6492df53a2746791f33d3abdb089aa549a93a8c94e5baf4a1a32a3a3eb3053cb52a1eaba4e97a9092d57546a96a8889aaa94d4bda668899f2112a9396290af66ebb) (k 7 15 0x1174d445e6aa194d45cbd93d2d19099154b5e0d4d2f64e31a326b13a27552274a79a8bd43d1f45e328b14654d37b5a8617a732c53544498b5454a33372c256a74afa7f438b88b9165497ad5117a19469d87917485118f93511659952d558454a760ebb11f41d0f5d91f17a4e92d4452145e6a47d178ca2c6b11fa290f45d1f4ea6ebb9993347d3751c54a6a515a352537a1c5e96c3))))))
(br 93
(br 113 (k 0 0 0x0) (br 106 (br 109 (k 6 9 0x2325bd042457a534bd5891950d332317a50d32465631713a25497275623c933263454c92348c2c94a4707) (br 84 (k 8 15 0x83a529d574bd4342763688e44a4a2e45d5d5897a5ec91c6e1b750ee4d91248e0e9996624685a672d25a86994448a28d4ad9c10a9d2370d112bd58ac288d644d9125992d0f48d067234779194487acd2b4b0a213b335150f1fd62194e20ca5e984379c6c2889e44ce6aac88910c5f2ccde49a22444b324e16871664a6465391f51e5aae899c8d31267075e9474a61b210b732c5691b5523e372151243d2747d66a3) (br 76 (k 7 13 0xad282595c485d7449e66a0a62a294749141464655883e89a32ac4f22c561186b243af493a5a50d0f47d2d8c936267234a57b2111950c8d26d0b598c717090a1e46936b391a370d0859864626694a1646c8cab2490a26685c8ed6184852664689e8e2b50d49a5451d0799a362f6168b) (k 8 16 0x2222166a950c28888d4aacc1fd2a8b14191c3459a7424699d04c21e4a298af45183dc8d1115643cd52a0b7b3aea953184ac5d1622c0f29d25f1a96a564212b1b07b4ac8e1a15acb1752754b28b4a5d47a2eb234ce82951964a9e41e63633e4699c849a8de875ea444e95651828913234445754db4ada2dd0f968caa0cd52a282968513eaba959081d5224492e499465352a27c8c9a92b1b17541d1b9198e1a15a1aa4a7f2ac244ee3c8fe328d6970f2489568321cae95d6342e8fb7548a24288aa8c95a268ca244fa2447f44a6c44898984a2644ca15b234ce821885f0c2511e81f8ba510c20d8523d2474148a54419191353641d2a9d5e9331264ac9c93aa2135855468663292a6a4aa1c648fa6c4290e419264e92acb12a5690e44935525265252e4dc2d66b1)))) (br 88 (k 8 16 0x4b432e46888de4452a32c9531c5c26ea2a2f4d0b43b1949a0ca4395689455076748be353d3e94341cab968950e68946aa45fc6f53d0f47ccb91923838a6956b8d1d178dc34db21e93a166d83f9524cccd4b21a94c8cdb83892cfd1f04391a0e4b84d1fc8344a663612a2fd0d0749425c7f2e885c3d3f9187f44c6c46c9337236572168daac2563683c355a0c27d1063fa64ad1323c95a890a2449669513244aa41bce61ce3686a444d523928832e8874ca7596bd) (k 8 16 0x83ca5235048392b170bfa68999ec444452a48a345593a50922469dc888892751ab3246266370d36ca5ab29e9b64847f12a912328591a3fa8448e62ac895509434664248a643f95e45d2342d32678d93f142b8a6290a64db132919289d12a2ea84db1e46da444a49da1936af9b6998389490689535314d490c8c41a4646d2aa124609b8d93a55d0c8352d2a9112b0b12991a16db5b91b1cc9d13da09234ce422d4615051998a64217231746f4c9e45b8954d9212dd3a9165af43e9295953d4c8a32649146846cd228d6e4c9345392a44a34469f6226d8919b7071331b09d2adb6b716190b2d7aa925298922a08ba45a224c942275662342b97f11252995492329b1b868912644fe528da1a55855a86b27915215d0d2ad22aca1c4a51b434ab1e5224ca557aad))))
(br 90
(br 109 (k 0 0 0x0) (br 133 (k 7 14 0x8a9f52d58b2c8b2fca986d2253254d254589925ca9a2ece089a9a466b2fc955b85f916911e499204f625493ac53d237536588f32cb755af453911679536597e13b2532d7ab3081445160ee4f8c6225168f8d88d204c92c50a22ab129c4aa248b5b91b2bc8b3d85657154e2233d1592a868f24a7b2dd5659b444c499c54891ecab8d94327aa1c3cb5c9c5bd8f49d1e87c6d9717) (br 141 (br 97 (k 6 13 0xa92f52116d2f67e4a52f4464286c7c9491708d54cfe224359250c545251717e8d5482691aa4aa67a1fc974a9022e8a92dc97a3f6d5461a9088aa3ca9265075eac45e91a86932255629d) (k 8 18 0x14b099a3aa52756e46246a98392eb10496468f2dd075885ba0eb1b1c542c51e42826a3c952657a25246b44bd2556e8916e5690aa70d12257a438b75891a9d097ac8ba919239488d88846ca559445024549d4f813eb18aa7a8f91f29c9527e234d25e5793e90ca4995b8994457e22e68a1b1506d52c738ba1a4ba9c5493e24e5bc551f86ac592a30434fea38a8a3146869fe3e1471547cd6246d12248ba8d4e14244af48d28c994e9ec3f93a14268c54344a18a90a54a9c89275468b2520a346a1a9741d62205298a9115393a29c9d1ed7a2751529d6eab29a8888bdbd2f4fc7f948539564caa47f50e6611298a0f3d1234fd4954ae241d2b4d24683af50d5885ecfcbdadaa8a4f170a3588ff0d8a8991024aac53acb)) (k 8 15 0x274b125c8b9fc58a3f0f14b59ab62a415a9d93952b3458a72742874b8ba42c3518445438ba4254b0cbd345573309fca54d5045393a0e192a326d5f2a4ad993278b98625244a04a95984ec5c23d6253aa47f0cf4546b274b18b92f446432799853962a926c2cd9e33cb399c9c45cb32a66707a9893ca4879fc17e4e87ac686cb14349d4605892d5293892ca6865ba8e9612927d215ba8d5b21e5bc9cd62dd474a444a8f4349cf622e2fc53cfe52a310d45d471f51d361369d14b93b3ca75993f2869713f454ff2756d0f1465992ecf11793ccd9723))))
(br 81
(k 8 20 0x2251ac32acdb4d4bf2cc5f9671105b9f69a1089b888e211b1b36d0ab116e8888da149d2ad62599b6af13699a364592915b41d339fafe8fc6c38a9b0d14d594973450d565298d90d919967f8a823e47d5499a3e8ae24da2193f4bc6c4ba1ecb10d8aa3e5fd4f4fd1f94c8c21e9645996b3538970fe91a2e4f91e87b2c5b22d262369bb7b4d5748510b2d1948dc3448d0647a0e4b9668d58891a3f5351436ca5b60fd374cc7521c4da87177188ac349f34445c9f3462a949631b50d3322a94a6653a86b336d5ec90d12b7292524fac435a3333919568d891a9c8d9173324c86ac4ab0a72c48b99acc4cd4e1664d43562cb16291add522ddb6d5)
(br 78 (k 7 16 0x4c96e44c2c26d7a5f9331b05ec8daa97891b55432262e1124cc8d6edb2845e956499b6b12b491893a4648e2e9accca70b19687a3caab2942d9648cdb2721a962cb1168f2dc32d0639916859b6991334a50b658b14d956d55eaa44a60e5882ac9336d63073891e11799acd2346daa01e6965facc93858b3999562cd234bc7f247176db54456168f41c1067b23d7a5882c4e3071ed571b57b44e3) (br 75 (k 7 16 0x4557a64c8c8316264d0e3667a6cab13d2c57a64c2c122bd5bd3f4cdaa979a2db38c3a8e69a90e4692a46e1a32c9b4790b6d9c6242cb21639956db1b68f14e859b645a657a24cb332d5a41ce314c8f20e4caf56214348d62bd22c93216b32ac2554e85b2daa41cab2cc4cca759a36d523c83b6da2a9) (br 72 (k 7 15 0x478fa96a1a46ac41b5964d966952fc8738c1331b4d96e559964fd336daf4ad0932c596558b121e16d50ea4697e649aad108aa6d625385e96e6493e49ac45ba548ba66a1926bf858b1454a72965fc2ccf24e462647b214a12a4ad50c4ac2cd159826d0b2357ad5344b76d9c6af) (br 69 (k 7 14 0x26489254a12b5072f4d1068d2c954f6ae254bf45489478f64f45ea556f0b17eab1122f4950d55e94244a0e161130ba985e94268cf5592fe66354bf55c6c999268bb6ce314e659158da166d91723dc61b6cb13655a166da0e8f1b6b721665ab4995e91b2cc5bc2cdb6886595e6497b332ad1b42daaa9) (br 66 (k 7 14 0x19e992c48d85892aae8db0b65aa420473355668d90b495b611ab109f58b2c7547c65a4c8aa6c4562f0b08d5890f2bd26b315edb38d52c916e0ea8babd2613685aa566091a0eb129d1a508b11e47544c6d4b26d862bdb6d1) (br 63 (k 7 13 0xa9c6c8308958a17431928599f231a28ba4c296d54e64650e2e5bb6ce316e4d92685886a55966d899b6c6db2c36d96c35e9c638c4da16499c687254bf5687d194752543e9c45108cd359683932bd588b741cdb30da2162bd3252312d4cd6253a16cb24daaa9) (br 87 (k 8 15 0x4499f5327d171a28ba4c649425495a888a96a9a2b32a64fa2e17e35b2444af4d159ccc3547b68932678a93556e2dd7aab0a9aba4e16cc64f8d127d26216994441b4494359244ab4a12a442d3254b546ab45672305fc1c83a6d234545f588558be8f1c49920c7b2b4b7448234894c8f656af4344f6c95388f156418f6bd2b4d52463093e55adcc92fe171b08d4c8995e9425496268891a5290d2c2c6af435bc2b94f3f13991ccdaa1ab235b8a5a72d59785e962d527a998bb6ce3) (k 8 14 0x4a9aa368fa45d7acb36ce313345493658cb918954f42da66b12fe16719b72705b588da2f5211b54e1aab144889484b125499b559632e16086a72c489345861965baf4d51d556102a72648327c39a3c5396268b0d0b11e5e9aaab2792f48426cb690ac46596e61a24cf1b0574fc5f41e36ada462cc8f99a3e1628f2ac9b1a2b38584091218d2347b2c8313256996c326d4e099b2ce64da16c915b42d925b499c70f))))))))))))
(br 135
(br 113
(k 0 0 0x0)
(br 93
(br 96 (br 106 (k 7 11 0xb23693bb8a7e2266ab326a28cb18c93598a22a926a4d497a084ca372b4d662951123c93292a620be22a1c799c8b18caf421c4ca8c4ca54549124cac6628ca23171438ba228e859a9c59a2c99505179d8a1d051195867e2e3794f3d33e4721) (k 8 17 0x1590c52de42992f29aa2ea917aa692da08bd54a6b310b15ec6490a6b39062d25592248b8b97a1f5172f48596e9ea5a8a9d45ec74392252a12a1c947271630b5994354d2b292449c4459325eadc4c8fa1f94341d8653a2ea93164224d595d420c7724d525e966ab9965bac46b166a193ba9a572128e324ac8ea6aa92cc9090ea9af6729d0992ca91a948592d54ac62e9f89516e52962a922e6a0778d163bd1b49ad14a28b4ac9957a3153595862cfd354ac4f57d2b5531722e7711d545459ea2e2229a9faa695a6a88946a9065438f2bd9c8b1444a34fd6716235947354acac8d68b8c951272a4cf44ca23790c352d6754ea29aa8662c5c9ac96431b)) (k 8 15 0xa520e2256e4caf4434ab5293228691b2c91a72b713637a3e995eaa45ba0e14a49b2c2963683a3e9921552c522e53c91966a72465994b1733f5d9e8a745d2ba8a3ed515613a959097b49e1a45d3f5850d2ac8bc855213acb08998a0f1b15286a42992b57a5144c84c8aa57e5e2ea9053d279ec8d321324acf5518ba4b210599e49990d05aab112532d1b90899438992b5620a74cd6d5650ea95d46b152a348490a1a5e93354ac5aa2a4a162c642a67e48e2e909232cea6b794354ec227e4e656a92168b2a3171779ea3f218d8132b1a4aa48b287174855627e4a9395767a29d464764258aa41575929e8babb3d2c552890b15491690a45aa2649111b22caf90aa58b11))
(br 96
(br 89 (k 8 16 0x2eb335451f12a3ec2c9ea3b1512a464fa2eac42c4a9a4a7e9aab42f62a29e3e4447510c4d12a6126a6b8585d1344c9527d232bd0fa5e95a815886d1f4318b654ab52647cb124c8bc2c858c2359262929a56d852d1d8a74545eac42c64ea5a2a4b9528124d1465a16b69355689accd4324eb4c2e8b6f16e9a99228c8b538ea10ca35888308e5b9ac1b5264b0ec5fd578596e54a2c2543f50e1653abc58a8d03531129c84ce83494e42aaf499a3e99099d06924c872b19381c89758947334551f8c86b11d35a32992f4950674192eb18593b2728fa2b2b14e49ab69ca3f231254e4d64a9628cc2d6e1d4992048cac5529d14e52d5b26a93cad434ee7a4d55356c5bcae3e256931529d24ab10a34ad528c92bc98a6a79982c62e50e6a95cc468a3a9ac44a98acc96569ace459d0e58c6616d5) (br 133 (k 7 12 0x1928f4acd527412b6a96c9753932a905d5793b1709ccf54b5396e14e4b9e447a546b21cc62ce5323d1b17a95a5ccf236b5abe6645c8b9e46b16e6792e954185b93b2b45d268b24e1276714e4c926635496718ca72c57a2c49524ca78b84aa7a58d1656cb) (br 101 (k 8 16 0x8b93a97174e43c962a923b21146325525897a152ad15a909746d5b464cf458af5022c4368fa5697a811d93d24cb131515248a322c932bd149091722eb3ccd3b50e8b6f1262c4a74b67a8a8a924c752046d22d8a4f493277153145eace4c5198bccd43b7898a331716262cd44d67a8ea5aa8a2b21b0a3c2caacaa2a2cd52d454e212a58af4a29632b3f98a152c30a24ba4ca7cec9e98a8ac8cafa769a889126a99e9592a6a262d0c61a4649cae422869392ecf58cc54545e953334ae3219e8ea7a812a5454acbd9ca744d67a8c898a4288aa4712222f48b9e94b354654e2de9da66570e29aa320832bc5d52359352f51999a3c2a51e7f2a2358fe21ab691a66a707d54a8d6222ea522e41ac58b1b) (br 141 (k 7 14 0x4aa4b215654924230a8d391865b9065e96956549324a59a86f4ac11a5c7f26aa315328e6a428de835484ed5754edf3552d391aaa2a5aa945a9c5192b1534fd5268a2ea320c6b22d4f331466892128e6a24335a9a9a14f2b344a9adb2188c7c20c971fd525b9214968606c5ea24b5a8931465259993f54d2b8f8a5c5c0ea3d5167a529213e83aa25231f4a596aa54635ac4c5) (k 8 19 0x26a9396ed145c539628ac8447e9645d3f9daa44ed439e9152eada47e3a568465354852d9fa733b22f4b22e8a4ed43b78689ac8ba989e99e8fd0d33316a185717c67232872dca71d88619c8ca1ca72dc7f28e7e19d2f29ca31fd438b8a3a9ceca5a768b8da5e92a7b13b909a26b25e839462a47f2de76464a92ded64cec6a98a92de968b4e899a728aced6b2426b22a7b22a8b47b0c67a7a12a45a5c546fa5ba6b4b242a9455394e9212a5150ba21d151140933455454793909645a0454a7458a66d7a3ea72b)))))
(br 84 (k 8 16 0x56c5897b3326c9348c264d524cb758b062deb24c6964ac2c14ec93c92ab3146919364c5664362a8fa1626c45a1d8a45445d963989b1cd1f91a6645d23519174bd8628acb264b785957315889b47c91c550b12e6593685b16722251511243c2c2ccde439025ba9c85aa22aca3236a9956a29367a455174ad3f11252c6cfa30ca346ac42369b2ad0e1f562c5888222b147d471b4ac8b2ac5596f0b2cda22465189561956b116695a225150d19e47151024ca4688b1488c7e42b5) (br 81 (k 7 14 0x8b46414acf29d33455a2568d158886b3cb14cd156496f232ac5bc6c45c65a6691c551f14154e1acf08154d0d67a2a53acd92909212cd42112cb46c449921f53d1e48990a0491a370d589432864e64e5bc8cab22222f51588b14e53a22f5150e668fc6da2b5) (br 78 (k 6 13 0x2d417a8f98b1b2153641cd55584e55985b550726cb559986d11669902a93685b4499559262dccb20eab264d15aac519) (k 8 19 0xb104e5511050a3ca2ad14d5179e97a22d17a592a58c2c93031a16d12c59e5b8d12c58a4857aab0a7a2835a5e88d1592529155689919e3591253a2ac9398735e8c94644e499544bd2959e3a94ed11a24acb5216a8cf485514551986acc18b1b4c862a662e14f6154d6611b5ea2e314cf86b2c444732573365a2c46d5326d7a32e2f0b10d8a88a9364ba2d0d62b0c0e51f45461a28af1ac431851540a1a4494eb36494218a991865994ea19081cc954794f1746c32e2e88c2c98b0c1124cc452aab08f30c9b2b2ab4ac84246771cd96619570d0960fea730c52a3d9685844c5d21435568123683a161cc4b0e69b30ca765844cc50755af5622235316e47cb14ec58af5174dc6c42e86444b7b1a7654c738d847c451b4bd0799aac2ae2283acda2b5)))))))
(br 138
(br 112
(k 0 0 0x0)
(br 93
(br 96 (k 8 17 0x892a45ea5685c6449d3f246a5a768fc85529582b62290aa62e11650922735e82ba5b49162a94a88cd5d254e53a12342eaea94e54d5049532cdc9ba3e4c62ead8a6a3aa945cb31192dd274eaf6461069193abd2cd1785d8412abd3985ec65494e53a328ba465495c4eaa69194e6821cd5b42e23450a8a4e99cfe22589194e42c63293cfd1f5e858c451d958b12f462c462f1b18637a4a232a71be469d91957cc59991f55e565446314a88aa4c58b888aaea52de4ee3) (k 7 17 0x289223888d2dc8faaca291a56a7a87236a311abf8885197f1b584ab52855c4642a91864845d5b94aa110e8396e246b732e42285211ac878caf4db27292b8c94a8225244a562213a9590883ca5218688d4356514683ca42ad12428713ec44aea1b2154919434ab4c485a464eb2c8f95f1b25290c1d7a6dac4839965f8cb1ec852de422a6324692110a56a425faa6224e4b7719b6c5))
(br 109 (k 0 0 0x0) (br 87 (k 8 18 0x2673d254bf285110b18d858942888a71b33e978a685caec616ed127d0d2f50b486469b10b23533838892849d56acc4d96e09f948c6d12545294258a22938c64d91a5fadb1743636998a159a8c859074bc62a171b484859990b8885bb4546ab1a21612c64f1b4cd5f8ba4219e52926b8b441cd339ea96bd27aa592a5f8b0ccd372454549c5c515272b85854c8d1910239c2d2b23285a976f598752f424cbd294b7a5a669188bad91d95c9dc6c1) (br 84 (br 96 (k 8 22 0x2549d0e6318de8f324a517a52a5c0a7338da4e4ba7c32cfe0a73f47c6f092a28aec79cc7712a2049fd6d4e7f8d865a0f610de8f93f47cfea292b99c6d2e0ff1b5bb0c4b8e649d0745d9605f9f92e17eae998261585f63ce6b78a715c9e37a3e13ab147c793fb0e368307527d11294f29092a55d33484329027f2748961a2c83a4623c9d65a4c6488322c8123c935288ba7ec99687f222909d63a2928eb251123a47926a54a94b4ec8b14988a3268c6c52b2cfa07545e36c92366923c64a468ca04525178d90247c455aa312e4a96e4397e25d27498b392b334ad1765c2c3268a4eacc518974ce465aca34ed2b8b85ea2d2b4ee4ee3) (k 8 20 0x2c49519e369fb2c1fe4e4b865c45391972910a33b46372317a162a38ae628fe5396f1b49c9765a467314e23c958da5e9f8fe4bccc8d8e6236668b2964d898949888c2c94a4bf14ad126288a5283ac48e8634a56e898d85354a53931544d114e9ba928118592344a4cc56294c6d219d93f0b164c6cbf9990d08f2161a3eac498a228d162a565a8c4395a4694a408a394a424a494cc48127e4ce2e8fa4646d2995c45213f83f8e6b721c9b4cc46a8c975888da57112c52141c9797ead32c9762b0c11e4297e33c6cad9185ec6ce64b85397f3345858d8d2308fb1a7a4aa471b17aa794f3325d970b046d473ea1ab16896e1cd1b25ca36591f619331cd5f27e162c51d20443a4258c458aab10232d4eb3)) (br 81 (k 8 15 0x2049f1969982c64f178d8a0c34959191b4f95126d66c92464fc8446d3357e2e59a43112468d966a117e9fa4e19d2d5b94d1628e9027f4a4630714dd2558c9c528a51fcd2888c69485bd1e3fd25629b24697a3a20444ac51d9d93f4bcbf27e52b78d89d2dd5659a66d1107618a5a772741c7f465964dc9d0add85454ee92449932713a275664eccb90c66462d5194953314a88b44564a52c66268a2252cd1585314464ebdc5e36116cd92522e9699ab632677272dc93c5dc6c1) (br 96 (k 8 20 0xb99cc67a9e4fccc9ea0c4cd4b46cb54b4539e69244a72d117e93a962fca799c5c9bcac12352e9361565314e55125e93c65674fd7a0a68dccc4e9627348e5614a5893f2741e423148dc2c9993f2748e2ecb1274a93e49c8b116192bf93c5cd152c9785a4c2f4d18dabe9191b5b89193b21e3697af41de47218cb0c85849d25190c94a95a4f94249d164e16f4545881102958cb0b4b82aabd2c51da4a33272328b232974eacc4592e998b752d33918ad24c8115abf12640a7449acc22d663faf44b916a5296b1ab695ade4e58d235ad3b4ccc527695c9e2ee3) (k 8 15 0x46e5699a2f2f2fc12b1b49d9629ca5c2ce622e5eb2d1b99941446462542563646e561ae1673237234d88b4bc9b2949716e35a548dc35861170b25c6326d2743566c9484242c52dd8659a16a10bd47a0e5ba462666293707444852dd862dd11859114bd072231b136c355848c9b8bc9c4bc8f4ac6c7f48493a370d2f6a8a4e4ce42bd65ac4254792c4978d8a597e5896f1b3989f8de4f97e97c6e4625f1b11b859cc5fccd1608f8d96ea5a7685d8c46e16afa4f3355966d1))))))))
(br 109
(k 0 0 0x0)
(br 141
(br 93 (br 112 (k 8 16 0x5fcb545275211173f8a995b4de2e7fbf8be95889194ad2847317c44ada56a1c9ba6e7e214c126c99284ad578ad56d4910e399565f5faa4445470fe439373f5497f8b8a93783f9829faa6de6305f1219fafe5f94c43a9b061cec64fcc64454d4753551d2b99879485068b12e2a5214ad0d22e7e242959ff5e1ff3e4f52b4854d4347e48428cfe9085f3fc78be45cde28cab21c8b48451c357e771164d894a2e6fb7afe1224ba3ac12b55ebd) (br 134 (k 7 13 0x8e91f6aa647d29cc328ea8a3ab52f415298d654d4c97a2644ca47216ac6417e4aa656a4f521294a32fc9917ec5548bf28d5a2fd3922e9e946a9485ab1104adbc5f0eebf4fc43a2e559322291f25cc623e4ca24974ac456a5e888ad4bd90a32b1) (br 133 (k 6 12 0x444a1095b793d57a3e13c8b21d351957e4cc7d5884cafd1f62929295394456f122bf5aaa460a8a5496a9ca3e948b147e32bd06f2fcaf2f5621fc54d433f87f7f286af2fd8317) (br 140 (k 4 5 0xb13545fb146098a58cad35) (br 139 (k 7 12 0x65b14bf2d4d516a3b97ab118aa496f3fafe22d7e20c4b18c7322d5ec105fc8d5250c57ade9faa5512f4b558ca4908a3485524f46f448c329a56a57512429ed0d3517f276083eaa495234a15892727a908b1a891693cfd6f1bc4a916bf5a88713c6b2bc294ab54916bf1239ec858b11) (k 8 17 0x6aa6aa94acbd061a4abd186c59a9356aaca31499356b22d4c32a261b063a266af2666a96abf91c84bc87132c5ba46b5266c3a7abd12399b5553292569a982247331dcc349454a46b59092523eb53049998692c857ab10b14f4a3b78c15f95e2fd3d16a528ea46d44a8ab43e91ab12a22356227adc9e933576a258b548ea9aa19511d4a55fb14234a55f8f223563279f8b5aba50e7e9eaa4b118262962af95854abb3d9a88ea7ac5132b535427ec38eada2c4d52d67a304a548cd5aeaa4265522a56a629aa6d17e8f899aa67e77908aba7aa8a4f3f05b91246d45279fad41e96a46ac4ab11d9f8aecf4a8a151f608b558c84a8a4e2429ed454349e3e0e71f3f91f6095f2b0a250cd42a2a99faa695a6a948a922491458fa53b552b11)))))) (br 112 (k 6 15 0x27ca31864596e51a2e96aa6a389528d1e51d3e97a7f3d27a1bc5d5aca58ba66a68bd56e462f52b2a495cb68eb112f4752327e428ba56c5) (k 8 16 0x314b11524849f2a58a2a49f58c444d67a4ee3e2a4bd5887f4d4b715162552534a59a8955ba9c1324d0b67d548a69f45d2b66a21e42242634d4a940ac622c303e95aa96193f191623f8a71cd330fe9791e5454ec322e2215293c458b171354ed620eb358f9352a49fa5eb708954a6a909a24d4d153c7c2653e938269d4a523e7d54ac62247d358c9352a45a8fa5693550c1d67a528faa988a4eb12762ea308f27d354ccbfa9d5227d3d13f675e94324e539ce2e4f499afc27d1f25d0e267495faa43194e3988897e831cd339aa541ad06b1aa6998a73c8b7b38af295672dd2a13e83133335f84c9ce96d114947d394c67a2bd1f4a873a5af42673d2b29552d5e43856506318e67921d3e13e8306198ccc9d5fc5d16254b99173c92a43876732fcf70b)))
(k 8 18 0x13349cacaec51cec5d8be9da6f434bd251c63557624649666a8893cae3e47d4c95a46d55145db8eba28a71aec8b32c6acacda26e47caca1a6e97a5662b8c99c8eda176e34fd334ac5d9c699c8c50d762eccb99adf179e835577235bce38ec449e9c65f53754ce3a18cf38e5e15e9f9465dcdd4523e22e11163153d33cabd3ca2d05171526293512a88aa47152525315ab335d8b74942dcc51c5256aa8abb958548c65ba2c23aa958cb74ea5691aed8613a9328cb326a5498a4d6c33318ab0d8c314a90dc6799e6627cfe4cca951d4d4528aa9cac9a98a5dc8d9633d3348c9f8652f55f5319e8f18a27aaf67d15c30709d27e6627d9e10a4e9273331502a291e27e9bd4d3350d414ec55d76c5a76a1c8d2f24ea1a5f2b4b445a7650d7717266a1a5697c7c4ed3faba5ea1b85c719))))))))
  ⟩

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1.H3 := by
  intro c hsym hp1 hp2 h110 h127 hr hb hF
  have hs : Sym 108 238 c := by
    refine ⟨rfl, ?_⟩
    intro x hx hy
    by_cases h : x ≤ 118
    · exact (hsym x (by omega) h).symm
    · have h' := hsym (237 - x) (by omega) (by omega)
      rwa [show 237 - (237 - x) = x by omega] at h'
  obtain ⟨F, hFmem, hFq⟩ := hF
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFmem
  rcases hFmem with rfl | rfl | rfl
  ·
    refine use ([(107,true),(130,false),(110,false),(127,false)] ++ [(117,false),(118,true)]) hs closedAll.1 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [hp1, hp2, h110, h127]
    · exact hFq q hq
  ·
    refine use ([(107,true),(130,false),(110,false),(127,false)] ++ [(117,false),(118,false),(116,true)]) hs closedAll.2.1 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [hp1, hp2, h110, h127]
    · exact hFq q hq
  ·
    refine use ([(107,true),(130,false),(110,false),(127,false)] ++ [(117,false),(118,false),(116,false),(115,true)]) hs closedAll.2.2 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [hp1, hp2, h110, h127]
    · exact hFq q hq

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1.H3 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3.result
