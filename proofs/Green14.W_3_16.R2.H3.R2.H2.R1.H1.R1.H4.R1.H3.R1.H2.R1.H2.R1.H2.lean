import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1
import Mathlib

/- Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H4.R1.H3.R1.H2.R1.H2.R1.H2` (p = 106).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2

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
    (hs : Sym 107 238 c)
    (hcl : ClosedState 107 238 (R, B)) (hR : maskOf true F = R) (hB : maskOf false F = B)
    (hr : ∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true)
    (hb : ∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false)
    (hF : ∀ q ∈ F, c q.1 = q.2) : False := by
  have hn : ¬ Goal 107 238 c := by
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
    ClosedState 107 238 (0x100400000000000000000000000000, 0x880004000000000000000000000000000) ∧
    ClosedState 107 238 (0x400400000000000000000000000000, 0x880104000000000000000000000000000) ∧
    ClosedState 107 238 (0x80400000000000000000000000000, 0x880704000000000000000000000000000) :=
  ⟨
(br 113
(k 7 21 0x55ca757cbc338c34bc7c91a322465a2268ca9292d2c2b4a7489432d5784969696abd1e50c8cabd2e8fc9c93c5cdb3840772bccb52e5e91c550d51d193852d4857e3850d44d192bd2d4cd218f8275925ac552144c8ca72af36ce193aed3723e95a4e49e4630c96a473149e2e23e95c5636a28ab242b53245dc8e26e533cd7)
(br 117
(br 108 (k 6 14 0x5dab265cdc559769721cabab6a9a9659a9e9da564952b9fa5e9f092acc9f87a7e51c9cc313e5e92e61aa717) (br 107 (k 5 11 0x12709f5aab6a39624aa532b4fc498fe44d5d5393f2651325b2758b1c8d8feb6962a894ecf) (br 135 (br 139 (k 5 10 0x59962a155c156a798a428e93ebd29e56c2ce4a53d3d8a4552956d0b275925a9624be32af) (k 8 17 0x2347f57c19646abc9f928bb8e88eb2d1f67aa4252c5274bb5793e0bb53d5c9f1736153d63e4a8ca369ca3aaf15d2a56aa14eea6b311f10249c2d3d8e93d1513b965c28ca56a9e9ed7662bd21633d162cd9723a3e91a5e99485ae677176ad4653251d3d47d1d48d292869bab656a3e5155d49e7abd23a94a7a5eb3c5487f464a957886bb539470c0943473bae651d812867a8fd0d2746465a6f2f54e4a47ccf4a4a1a4f3da0c849d9565084f53ab34b843acd3e23a45af4972d49109f4e90e5195260542286ca3490a485094757ab3538a727c29c9727cef1f13a1de7a56d944853f8f934ab96c4fe3eb29a44b93ebd26eaba8f3b5d850cf54716a5dca51f04ea63474a56645892a6347bd89d2448b2a51f4a4bb908a9236cea727d9612e43aec9f284a313d98a8a8ea12a723e35aa4a514e5ea768fb159ed1)) (br 133 (k 8 14 0x1670be4b8de3f91eb334c688bb5e95213aa1aee4269c7c8cabe37a5e3b9362ae5097b4f16a6f0b550840cc5394251d5ed7d4e8f91f2cd1f174fca7a261365f23c7729c9ca5298a5f1922a274a72cc55a3e62297358cd3c5e96a64a3b138ba7a4844daf4a953c6f29c5397a9f952c504a67e8cb166b17324b58fabc53d5e6697618657cd5495491f13a45a9ca32a4a194e54946c311f4e93251936bb688c323cbb9091f23f272868f94e93c85094757acf) (br 158 (k 0 0 0x0) (br 137 (k 8 19 0xa9acd214a459d1c344bd4849e156bb49cee2f665afe46a6ca957d274f91f1f4bc5896625a8c956c529e92d1d1f53c5c5ea8e14ea3af4a3a53218f94714d2f5559c84dc967e8489caa68196b148f962c92d62eaf0adcbd6755c96a4a95a7297d3c566b73f4dc9face46539a7aae9be5c92a569c95b97a6f8d25aaba9e8c92d8be0c2365a92de56f62a4e14e29cb12bc5d48e2ea2b151950d2f027ea6a4cb54e629625ac9e52162a925292b2ec5272abd0d27a3895abd4f0af4b6864b6332f16b96c9e2ac7) (k 8 19 0x2a4bd2c46197a5d9dc28c8b5297a58a0c1173759c9355d5258b2c958b1ab90e9b28e4c8b124d1533d064b4bd24c8a9de561224a926b112f1bd5f49aa59659b1c49952518775d9865883b996a90cf1dc8d54a4c951629930c54aecb50eead2cd8e8f1768aa8e20c8f26c5e976cb51d9e970cb5d8cb2f54f26d3f17a5892e63c8d1b67a7c91923a38bd524a4a6b239ba36a70a7b14cf2c68e9f8cf1fc9d24cbb51cb10ad22c819593e23d8f154765e33ca72ce36af02be6253dad2966aaeaaa34d5596a9c968dea7913372752ba38852f426d199aa56af13557a3c5eb1cbea6a2be8e2634fb2cb58a4c53726d674ae6629cb30c798a5f4f15b6455e42a5aa4cae2b17)))))))
(br 114
(br 108 (k 3 7 0x14b30c83234a12ad23) (br 138 (br 145 (k 5 8 0xab16b8999ac72fc2fcbb2a59a2eca99d9732511f4a57f17) (br 135 (k 7 13 0x2624c521586862955231f3b4c6a253d2949616af13154a7aa892585aac85952b91134ed31334b12b68650d4f336be4c5594ec87a8a3ac70cb19641c4d5e5891356b3c988a509f53a9f3b2e6a24c5214b525a1a3abf) (k 8 16 0x13112552a891acb2ec1ed1ac726a46a86928a1d3d634762e9d898cd636136a5abc77284a1a975718b59d7b4d8f6495771f2b73f2f6496433b0bb98a1a8f8accee4aa3a7245e6b1bafafc6197e42eae4d498d0c8d63971204a12c71a4ed133344c55e5cb2c9791ebb2568da76bf1133b8911fc8b65891194bf57b0ed212146d2b858fe46a6b69be897a7e9da568fd0c4aed30b49ee629c134af53972c331c2ec7b539864d6369fa2ebfafb242855e5191353913568af29d1a44c46a9d56021ab49b488a240a628d136ab1514c54e51956c96188d334545220fe9157a62c90393255ea1136ab2f25869a38aa5961424d906af0f241ab4c32c4976785790a51b244bac4ad1e4a92ad7622ea3cc53550d3f2629aaef2b46c9b5653b0814c62e5664acd14e58c7456a369db0d7f2d))) (br 134 (br 75 (k 6 16 0xbf137a492f42d962fd5e8f9494a52d26d1bacb0c2acad2fcfeb4871368c92fd22879415848128491ca89143f160e2409fd6943c9122f022447d1b50f22eee9590f1b491acb3432cc3549364de171d) (k 8 23 0x2349b42d292c55117e26d868589b6597611a3fafcc72eccb368c73250f2fcab1a861a350b2a4ab2190b234a928cfc66a268e8912c4b543c812fc85b246a2a35b3696d2b713474a226d0b12bada274712c5d97e812266f11a85b277a2daacb0caf21654b351317e87c775e13f6195f635649f977134774230c9f2fcc72ec6193e639775bc98a147c639625dd6f0a3355917687c4d1dbb96356d5927e5dc4c5fc76d2498959373b5648799258977134769a7b129a189b2ad768e99a4757e2c2bbaa2adcb48547d86891925a8691379daf655a367f2768d14eb4a6d7e17e93276aca268e936a7658c92fcab5da94898a3abca92c53750542a6889abcad2c61e294b12b4bb14acd15ac34757ecf)) (br 133 (k 7 11 0x32d2912258aaca10b99b95e94a964a586b51969b893cde7ec90d14dc53d5e25d4f5cc95970f113515965a49eb0d3f64830d92975d9135599e87c84244bb2c46582fa04b15ea5e6e50825e7a9bb2e1f1d) (k 8 18 0xa6a7f4f13d65c9ca8a6a93cc464d052d09bae6aaad4c9a6b0a55a6267c4c9a855b0cb92be9e2fc9ad04b5286c65052d9893f4c64e29693a7eb531298a9aac9318bcb6269bc9498a52b1a4e286c724acf89c8c5f96a91a524c65a4b52961891ca6271f2868f856d7ca8d544dcb45fa872398850d6a98b2cc948e4e2869a9425dcb45da4e9b94ab526a9398e5db245d8bd294bb67c8c9a936ab89c842ae8247d319698e24a9896b38d7d4152ca5a8298cd57e19e4d49b4c5572d0a94d5573748e271d15652a6e5a9426498e4b59e53c4f4a58ea9e26d3598afd2b31e2f1b19a98a2622698973254742bca565b3cc7af8b9534ad1732515d2b525989379da34a2a772d34ab7c86a22e51329e47e262bd9a5cc9492cc44c56f90a2666cb6860cd474af2e4913464aa8a822e51d988b52be5acb2b5530f)))))
(br 108
(k 8 21 0x465372cc9ba465599669a862ce328a9b70924669a866dc9c142b328d9a32d43938cd1fd5624294a1337234972d5192048c92e5aa9586698b105ccdd2e91a2abb4644da32ab1374b9565a9419093d1e54194a2a4d49ea8aa8a951b2c6a2a37158cb0c45c5da567723d864893629b254851993b4cdb8f9269f5553b252485292ed9a0bb34c69a1e4ab9a790b62c9e8aa9caec47b4c92976598fecb26e5363f2993a7623f2724eb332cab8c85a865d45764ec9cab2cd2f0f12e46d6648a566d810f2545d2b49d2f3745445656a6a86599354947d9b94d4964e8bc6495837cdc9f45d066596723156d38492910959aad1516654a4e468afcdd072304eaa68293a428aa530f668979dd4f4555b1a68f11550a32b361b1c4856a9d98e31ca39391522b0f2424d93e51a4eb531d9a4553b5cbb4e7)
(br 105
(br 112
(k 5 9 0x29c96a362d54f1722f0f12d8b9179f90285a1e84a66bf)
(br 109
(k 7 21 0x4951d4552325c4d842a9c8f5c89922b8724325031976afced4746d438aa62a753d335055e8ec7c5f8bf5ccdc132af2442be428ac757e6288acc572a7c5c485158e84fc935f94f1b28695c5d5ec70af5fbb4a6842a9ca32acc72e45c9324a98eaf8ba7709)
(br 115
(k 7 11 0x2b53f1f15b4f8fe5cb2c5d8a92ac83a199e8fc8447996c727254aa21766499ea718e57902224512055b41968bb4a51f90825d7691a7a57992a78dc344d52131e6624699cd521236a8c357621f0d22d2131d9f0914529d092a53322e6a2a48b9f899aa49595a1b0b)
(br 133
(br 95 (k 8 19 0x2aa30d0998a9295cbc61a673f16b426629ec3c4f6babc93911d1969d871f2128aa6a4fd15a48cb9091d4d5214ad190b9988a3a7a3295abc99a128ca42cb24284a2b4947d024c57722490cfc878ff1527299a1e6693190a328492b323498aa04620af47d027f14a44a9c5790a8fa0c762253f204a7a4a95abc84a2acb10aa79965ad251f22949102a7b2cb9a56a7abd1f27828e9e8ca56af24284a2acb2fa3aacf4947cb20a18aa125d4d46f24295a3252d0953d194ad5e257396454fa492165a3e81318a7cc5194acb524248502cb08e65a9e5ad251f36c5c2e51d5892232d3b524276a75cc9759d2b97a7e8bc550224442a2a4899a818d93b4fd1d9093f28d6922e57e7f15484ef0d) (br 135 (k 7 15 0x9daa6b38a71395164a9527abca063e2a495156771fc49d57319573babd3f65c84165a3d3c57cc53753898c952929515475090a38c73119d18e9f154fcee29cde2d9471524092b4f39abc99a7e20519a79ec8304ad3d3357aad9717) (br 103 (k 7 15 0xa5244971dccd224a1274a3314b10852851e23a8ca4a9ccdd2b3b8ab9dca1040a32631ce9eaf539254ad198fa7ea908f9ac8f90a50a3ca74c64e94a324d53f8da543b8d6146a953853d4e9ba56a9336660b92be9ea74fe2b0d0af2d699cfd279592b4d53fad97928a9eb0c9927b2517661c663f21) (k 8 19 0xb92950d09761ab69d8a92e6622554a8cc84494972251d145a499715548499968f1bd2f13d98a9a52c7e43270d65092b3b8de9f93f6585f58cc31972f4dc52c42c9c5192277a48b565942abd3d4e186ab9625096aa720cfe056a329ecc54ec309ecc54eb93363f1708e13f95a1c57bf91e2fa9e11554cd456e322555b21121ad9970d10da793d4e48498a432b12b525254253365aa423c774fd5295d3c17d1525cee9ea9ea793893a2ba32128ae2c09d90aba9ca2b4755cee328ab9ea3249d3f4569ecb29a61a2a1573ba9e8ca74c509784a2aa765dcc830659736928cb58aa6641a1262cae2e43461ab627a812568a29c7b1de760a37d22fb96945d93a95e4429194c9989172d6332109ee8e42a9a3a0a8cc553909dee648657274fe3eaf))))
(br 132
(br 139 (k 7 15 0xa6a94a4c8ca689b968ab1377b52d1b539134715e4b842a04c75f88b2325fb2c85136af4b54e196a7309434dd2b35891a9cea10b434dcfe14e66b2c5b17e66a1513332ca5966a9692d5568e999550914c66b6532cad2572d9191d52b14518fe0814c49aa742863d24d229499b144d9067f296a1936a7578868c595d4561184b14c5964c451d62b0cae5b15) (br 135 (k 7 12 0x16d234ad53462d74b3b3c17652cdd1b49523a894d116bba6eb3a9432d4e5faee2a58f239988d89635916b3a9c772a299acabf67c34998c56389daaf3767d4c438ea48ea2bcaca29cbf31e8e1733718d40afd9f21) (br 147 (k 7 15 0x9b32c0a697d25434dd1991a9c9713553a7c2bc1ea5ea714c6b464a7a3d522a5339bb3c9993e9508aa673b51c6b26ec1a8f1b53ad626f3b4785895e5a9531522a91a62c515e1e8ba3ea3b3365b1c8a899cc49715a58c558e4553e30c34926ad2e4465521c5154fa6c3490a51eae969ad9f2b15e15f511d57667a8f21) (br 103 (k 8 16 0x1362f7975dd6727c8db1eb656ee6a712e24caf26c9764ece63cac4f89f86a56bf12346c8b27d4e54c6346c8b27d0e48cee4ce6a59e561334bd739dab68da9c6b0a3349263ba3d8f4f06327ca931eb6b985f26e56435735f886a36a721d5d4d48697c6b1dc1de1abf0ef2b11b538eec7a7d5ca489a24d6330cb6246a9d24ee2a50d6050a48d1b23695d46ae4d50d14ec70bf8d8a6b9a5e41945556575125690e5c91a5631ca9b7de6769685a545b7ac616f0f3b1526388361ca79dd5c869a454aa686a14a995752e572dad949214a9a9b2d99cdc95a6e46549bc8bcd252dc694d3a95b1dc3bd3ca9cdc24cee2992d12ead4d91f2b5487715e8314661a3c91906b9a3635a9d8f47) (k 8 17 0x4951d2628aaa2a0903351369f14a2c5618ac34545315389729577210a54558b2b29e156a791a362bd332c579486562b6558939da5a46d5b3181c6371556d5ea71ac791162da3c4b9194758a4c62acb1263ccac5469e99857a9c6b32f0295ac65ec71390da2a95a5ac5435b14a4981aea36b1638c59584faee421636718cc704b98d2b27c44b1d62b0c5418c3b5bc9f40aee1a0892b48da5c915892362899224ad2d4b18a91b53b1e8ebf28e246c54ad214f85dc8d2b29b3386923276a4a5b470a991b14a493925ca9658a996ccd8f37)))))
(br 134
(br 142 (k 7 13 0x99b3c99cbd173b51f2673f2674b2f2acad276c3c47d2ea68912548b1e4a9529da2c59e1378f9db3f5344a4b1428aa3c952a514e54b3e1e17ecf4cc14e85588f33d3b6373907787a3e498aba6f3367830b3cbb8db344a57e4cc7b4bd296392926737678cf9f8cf4f61e30ccb2fddb21) (br 102 (k 8 17 0x26f334a432c775dcfc3bc548d95b48e6eab9153b8c34cc6f4bc7c224a51fd694fe6eab8ee26e8f20d434396948d155fc3cab92e23e87ae495295763fabc8f95b9b8ee879572428da1f379d95721c774dc99cef664df524ed2f43f3e4dd1f43cab92d9bcef2a4550fc589b1dc92c7c43e6e22eaf3bc083ea66d9b1e815ac99a4ca522eee2ceaba6d0f1ac8f1dcb3aaf1f4dc27d425cafeda4dc47cbfa0d5d2526f2d4e5150abc7d372fe8237a4b0fac93726eabc6d1530eb4a6f33a7b3c998296811dd7e8f9fe2a1371547d1317) (br 157 (k 8 19 0x90a952d10e59d5e4f89f09e54aceaf53c54892665de369594f539154e521b38ee4b52b46d21abb3c26695a1d7e4852d55d9e4acef3f2429ca668d852987195248cc849099e65d7490a33514e4bb99f1b15363eee2c35fb3919c3ccd4122aa8c8d4e2f7154e4911414092664c84ef1f0a548e421872167a5b370a7ab6a7c3b2ebbaae9b8a89229c9a790a9d7714e47a1c90cdd4a17ea1a1c67d5c54e2a6794aa757c3c29d334bd4f8a8f69f99e4dc97a369ba9d86c713752d1b48e429f8cf55d5121c57b1e66244852a4549eca58788911b579133f33e72ed) (br 97 (k 8 17 0xcf3b41dd17b1abe9ba831f122294b98aa436511f90dcc102b98aa4248d2431d174fd232d1654b65e9b9152d52d8f9158b831cb58a92254a5aa158541a7e544cd2d8fa568da6e63840c562e47ddb8b16731e5e76a6e59d2d4de3e4562e23e99ce55d1b48f88129666a92d467a7e8fa2f2d12f47d4e3262e63c54eda7e043684ae04b94284ce9f812e552488812e440a46fa2a450aa31546d215289091f4be2aa72bc53a2ac76485059ea6a525fd3ed676ddc8ca4ab2a9219f2f4fd37968968ef4f8fa2e1da8ba3ea122e76a3f7122e56e3e8129e76d462a4bd5119e8fd05178ddb49692d14aa6a9e3e948cf96b1f5d84da84af5251f12a47d432d25b39679da09b2fd432f4fced27eb8cad1f5449fa568fa062b59) (k 7 13 0x8587ce46d21e8faa4b5054c3ca350992546d25ac541568fa5e87c554e25f152d57e5a5331b458a67156782fd621dd7676cfc9f87b9cd34638bf589262a71b56c9b43d4e2c57676c546384bd5242a2aa9c6d4ecf578408db152d4a917e7691e46cbb53abd4b4f)))))
(br 118 (k 7 16 0x29e558b629636af24208f1f4bf63d6cf69f85f95a57953213152952cec5690a4aa7e96a468a9394556b5f8ad2ad232958b1d02248f5a8f6a548e772707f5091a4e87b5794652896b58d62bc9091ea59da365482fc8f90ced1b4556a0a13d8daaf22592cd) (br 99 (k 7 15 0x2624c59e94812c891bd236592d48527312864a9122a5f56b48e764ed264e545455212a5964fd2333c8ba424ecc65a23d3b43c7417e17d6c574cd292f9293683ea52cb0722eafa64a3cf607727c831f53a50b2c62ad61ec9965a3c658f6bf8a84a4823285e8cb2c15d967713a12c394c942bf58816c7b8aafc9514f3dace2da3d260be464dacb56c64a431b232a1aa61bcb165c554e54d6750d9eaf) (br 139 (k 7 18 0x14a429728e92d939314755ea70be3694a05750d3a778aa6658813a77a3c548a95ce64c53d485291475453d4cd2998853d1a42a86778aabca54754e0ef4715c814ccf60c52568e99abd564751613aaf2c4575bc2f8fa55a9d3ecb059e8eaf22d96830814cc6315e8e94aa720d9629d33bd94748c813d96b51d23206360f78329d3ebf) (k 8 16 0x58e4b47475574dc8733c41996b9aaeb394a1f4a59b8bf20c5d94a8f43a7c4de3e9ea6621d478aa0443a2c2ee9bc75293ba8e43a542634755d5346d5eb1942939314fc5c976cf9b8bb33c57ac68ea763252a4fa9eb613b27a8b5c9565a83bced769689310e0ec7740aec9557a9c29d725aa0e860bb579925a88f66973450eea096a61da753a6f3b29aa3a4b312e62a64fa9c992d5419dc9e3e2a4812ec9d08b5296a55952a71fc4c976528dea094e0ee9d0eea7408a54a49d4aabc4899a2f9255295e55a7d9616a92a952322a4e93d19e8ea47794548fe1d324c4c2575634c51d5e54e6357933ed65151da0a057f21))))))))))
(br 102
(br 112
(k 4 8 0x4749347d1727e4797e8faa65da2f0f)
(br 132
(br 138 (k 7 12 0x11722e11ac727c6455e5ca9317af89f31d17b4afcb504aec28d2fd17408a238b2208d8ba4e67aa48ba054998cb44ed2d32cbf49d1730b020cb4ed6a2a4ca2891ac733cbf3893f4bcbb12f2745c49afd0323) (br 133 (k 7 12 0x9357ad53713149566558556628ea4ab35784bc5cbd28721495970f1251968190a6a9ba5621eafa6e95c95352431d5e9554ac8eaf49897295abc4b95ecb8bafc2cc9baf57e4de1ecf1355ea7e54a2ee7) (k 8 18 0x24d96a9b0a9e9594619695a4d565a95ac7196af0b528d8e9ba1e294974ac2f92ec708d408c2bd4eafc639162fd3ae704991aa92658e8b94a5a95a4d9462757e73a24c30975dd474dd0d408a8cbd3746d6615a484512256a559fc3f91c2251323cb35a9567112f4cd7e6598d8e25ebf1fc9b4f94724238ad52d09765a77339384350259afd1b2ad1349d5e086d1d65388c721cc699d0c90a6727878cb26cbf73aec4ed13294b33f8c63893655c90a6b2715c672941a566c7095a3c596391223d7aa92ca3aae42f51e0d6c749e26618ee30d064d5275993649c9b1dc8357cb51a48c13abd2166e96a3c8317758cc39b9dc4ae5a93a6d2e504794b451972528a34f9668d2569998c4dc97918bd999fc2f68eb390e2f52e9b0a526c8d599c57e079598d659ceea957d2715293cdcbf8785ca3c8356c56c4c4fa269b2fdcecf)))
(br 135
(br 118
(k 8 20 0x11a328f27b096a3a94d3ca927e773d94b5ac99c2e2a1cc7752a8494a9a8aae49503f94a7750a0c930b491a9e9fc6f23e8ebb8339fcafab8859fc8f9b88ea14a91b47f0f685a36af438a11c5218bacc92a7a14d5b555611dd3d57a5c50849a0444a85665488aabd725aa7c44d429696111b42d425ad3d3d10b1fd427757a8c4f6422af1d9ba729991d8ba46045a7a85219490b243438a840a42a1102a0a42b5a96af5964a14140b322ca435b29e6b29e9be2c24c9d59a4644cee5abf12a4191e4692e14fada372d2433b549322cd3a5189d28d7e2649d152b327a8f2555e16647a87214556ac7)
(br 133
(k 7 13 0x17624aaf2e4ab6588ead69928ab1c957e32d525ac842856528a5ce4f219289da4a93c856ab33029884fd9657a5cb316b4c9315164a51c7524d6abf33e422bc6112e5197657dac30a42938eaf4166bf2ad42166a1b9aae08151d2eb31cca32ad7a1154a4b997f212853a9f8f297658ab17e17d4f3facc1ec73a18928e23fb225cacee6770eea792125d7ecb57c5ce7)
(br 147 (k 7 11 0xbb52d3b26e263294cccfae8cb28465abecec726226325476ba4cd1fa9af447c67a635d61d3219f3d27b474a51fa08a6a833d39d1f33c4e99273aee4a2bd1f2ed6b2104f57a52a749f659ce14fa3a66cb39c7f579465bd2313d5568f4b4a56717) (br 84 (k 7 13 0x21acb0638fecba795a55a74af39c47a2613a96a7ec72e5965183ba9ecb558484fecb24d5e13fb8a6290c9498ae290c5c90ad567151612254f65aa651c7c97a6e8fa729891f44e5a1dd85908771ac448eea5ace4a4ca66cf) (br 161 (br 70 (k 5 8 0x12139d310e73d92d1e4e735b3d331cf1f1319faa68b96345d3b4c64315) (br 56 (k 6 14 0x294af39ccb172bb0ab4ea2a5799e5d9125ab1c950cf2ee4298a5a8e9cebd0755da2a448bb1d59f0d13d929254368e4959ea79314862a5aacc485318aa6717) (br 42 (k 6 10 0x9317667a66c755c5fa7e8fa4259a1c8a95e679768f8b559a5ce745c2061a26f2553cb5598971dce75ea2e7f) (br 35 (k 5 9 0x89a9e73c34c72b6a3a7a8fc8448d135d9973f0915d99e8f9178a939685411c9e45d996af) (k 8 18 0x8aaeccf22a1d8f6358ad0be56acd7667a66c724224d332eccf638c7598bb2cece870b34399f570bb454cf4ccb55fa3e5b495595252d51559a5c57996e7267170e712e73cb44b90e739e473abe1a22b0d5989721d3739e7e21d474dcc4a5ce723e8ae964215f154cd3739e2e7f12e738b31ac32d2563aae73aed6d9e96755c978a87b678e78fa668b87393f2bcef0d1b4952ccbd1473b90e4b9ce47d15d2c85173f83c2249d39d791cf655d8b545e2a6788725ce732e3e9989ea2b2122ab324273af49b92d4b9ce9f95f0d0a18aa669b9cf173f8748f9672cd0e33cb34b93f33d332bd8e73a2e13725ce796989505393c95f0d2677122a5aacc4ba6e73cfc9ea3e8a8e757a7f2145cfe2b06b2eccf4cd8e33eae24abf2cd2e739338b8434ef471639f9634b53f90a5ce722a99a6e73c5cfe39))))) (k 7 12 0x615997ecf24c6792b3347c19ec7aeae23692a2d567290892546d94a671706d5c58ea9902494b5599318bc54e72c69da62a79ce9994f44e2a2cd9e8f85dc848aacc67c34ada273f14f5fd7359c5cff5f))))))
(br 133 (k 8 22 0x2b2afa628ea520518fa7e4c5434fd4b8b9db9113ba5a36b1a344355f3b6c68ea842b73f4bd1f32d8650ccb47e2e52ca3285db7d0edb18ed59d17a5a365ddcc58d3ba594b24ced57ade4ee7e5dda425e965da3658c8ec6e2ea399e28f7945e7f55908aa97b3f4bd173b54b29f1b99afc1668bc857e4855e8f8bf76ad41339fafc97a5d57908bf8b9178f812e3da6ca1579865996b2176b2428f4b2cd354ac8d96613b4b46d33579971715eb2a7665cfd7e15ea58eeb9926bf32dda2cd9e1475792f2f15e1733fabd7f1764c545782ba98aa6b3b9a2e2ce9e95abd9229e44d6aafa5a3e67c9c5990d5fa622fe3a475318b9da4a49793cdc9b97e28cbb2be4ee7) (br 115 (k 5 12 0x22e42cf224bb27f1f4e49485798e2bd72cf90ab62648b2bca92ae5a8fc4d1b45d33) (br 138 (k 8 19 0x1fcbb04093e59cbd3626b2f3185aa4aa7cbd333fafc9f89aafd5b50e6628f23a78a94d6562fe364a49aa9f61142488e3815c52197b1c1123fd7d7e2429aafcbb648bf91c7c488c2548e240852d5e4baccc7077bd925a5afcfe2fcc714b50dc513170fe2d3254cca398f4f9184be6a28d364ccfea111f508f351136a8a6452542a8a4aa996b3c2bd1b639da13f5a58eaba5e8f9496464e4be52a10af93aae29f2f49d8e41d84ed18e76e04a9cc427ea1604716395e76ad65a26aa3a5ec747d5627ec755c63d1c63a7e9ccbca7a426396b2747ced918bb30c9d11a31a6a52d2d48e4ec747d9313) (br 139 (k 5 10 0x14335165132d2bd2147c518599932d4c4b557a4eed15ba893625cbf2bccb8fa370d) (br 134 (k 8 15 0x17e2fd3597a6e9c92151e26bb0bb63a5e9325e25ca1c85135dabc156bb30c91afe5a2955f1f1570634aca996aa2c713b4ad1f44e5aaf50858d578fa6e95cb52e2ed7e2268fa569ba848fa6e95a5c4dafc48d36a18a154aa3219f844d432d4dcbf9cb3c48c91d1d8e2ee7e9ba3e25c7b31d5e2868fa569ba849715a5ea6ebf6792f4dcc717ecf47c8fcec5dc76433323e11326f0e2a73626d2b4b84ba8cc7b995b53d1f44c9baf9471dd4f4ad13aaa8452966544485573ba5d525452d9acdc4d92f230974dafd9e1869cd05512a28f99e7118c5f95e67a6d771b) (k 7 13 0x90a620db4d5dca7c8d312be4e24ec74ae5f29091c9e528dd1c2ecc993a371f0c792a6e9494747d37909259384a525a7a5ec723aa7a53370b3506532796818f2d4de52a13c92d486464b49fcdc96c8d06cf16a648989219fa36c92af2d2d55e1469fd5d7751c3396b1b5992d2cd1b2e59eed)))))))))
(br 99
(br 112
(k 0 0 0x0)
(br 132
(br 109
(k 5 12 0xc504555e2a8be349febe62a6abf17f5515753cee1a57a55d3f53d9723)
(br 138
(br 107 (k 3 3 0x12754432e5719) (br 140 (k 8 17 0x65cbc4196b3b46d3313b32efa46b1a56a5b2b0a3ac6b2a1a72a6b02b092b4e6a30d29aaca633508797ae628f1b50d874cc7b22cb9cad5e2b2a3dc42c68f91273814c67767069156769693b2f93b4bc59d5b4d68f1b1474cd1ecbcad5e61d7c8da26c0859d9d2b56c86e0496a76a6c4e5f570e24cd0d4d52b5fae64ac694d646238a210238a34de32996558b1605515856b4f1616049d40a62a88e22cd2b2f7134192d20cde4bb3cbda369da564b96b27) (k 8 16 0x13f23cf6298c651956af0a35796c4696a2a9229324e8689398b5922ea3e249d24eb118a46944316b2c4927589c72227493a1a54ac7424088d2b4a198a93ac7022a50d5249317e81b0895d1caf8ab5498b1744ca9c9d3b98cb41cd494ecee4983b926b15865a2c5965445fac47d2a8aba76939dd2d24ecb2f89d144a1a561b5065596ab111a6158432a04d22fc9f2a4ab2d4b0aa34d1029d0423b932349c52323)))
(br 103
(br 115 (k 4 6 0x56a3c8c9629aa4eb3139576b64d67713) (br 75 (k 5 10 0x2b48315a41aca7708c9a4c31cd7a3baca96a3c3d86949c910bd345499bb0e36b3916a7) (k 8 17 0x1a53960451d5b4be267309dcfe2699a564ae4e185392272714e912a45491673919134cd2b48e8229a869a4912a4a3a5eada672d9ba344688dab68d1dd2baf81753546cb43caf47710e939b834cecbd24c739192f46d334ac46d2ba7c8d5f2762fa5a61cdc99c9c8e0f2bd1dc469a459abca213b49e6e8f1dc4ad1ba3a6e93c4c469275789922d86b32d854a3c5197c772cc96c4c710af23d5239a34ca26e498e28f2bc772cc93a5b1303b958f63593949e3645a34de16c6b1ec34a565bd7b89a6697913578ee4998451e2695a6f3906b5ee267341c644993b2f47727629a363babc9324ebb8993b24cbd18a3889c96e32258d7134192d23448d599daca6911a62952930c53093a21c7b4ed529ca4e45abd660734e676359171912691b148d8d63d8d145a34556b693a6e68889ae6af24e36359bd4f0f)))
(br 98
(k 8 17 0x28d472569bc6d330c254c5c659262f4991b4b12b4e62f8aa4890f0e634cb4bd11a9332eb643f0a2b65d2b693bba248ba5e21e8bd6ed65f5655152f5af065aea21be662fac0ada732a4bb49c93cb496c949cd168e232969b47b49839afd199acc426a56682a3c4d3755853eba9c9771b4bd2b4b45da72b7c7451eba9cc5d7e15e659bcb5de58f5453351e1f3f0ee9d84e659262fc8ec652d43cd224ccb11d8ca5a93a1e692587724c8932c969a4aa25a93a1e6932cbe1c45151da0aa298c6449d270f061144714686156afd5eb311d554c2275769c9594d52d4764e5255b4ccb297aa2a5b4714597a4e87cc49fa1f893992d5949d475252a8cb4b4bb4e4aca6a96a3b271315e8e22d8ee732f91324a2fe6abb23b390c29aa4a8edbc4e66a8d49cfa126831e43b89d49afc5393e56a352323)
(br 153
(br 107 (k 0 0 0x0) (br 83 (k 7 18 0x4b97e7b2ec8b2ad3b27645956931192acbf97a9e24d598789793b2c939635dd4f4c49349d3b8c8b1254a212675224ad2756a5253b5343092e9cc3493cd51a4ee5a6912e55a7665893c64632343fb2c93cec91d244b8f69d9772d3497c0da98c644d6ea0c8aa8d24258ad57a5069228d27234b5499967d29249c58ad5969685fb452691096aed1b4b956c309d87a9e2fe9a51e62af) (k 8 15 0x2c69e53d3545a3c4ecac5e95e5495948c5d20562cb13925d3a9aafc2757e0e254a75965704eafd5e5e9ce1ceb165984a6858cb4bd32ce74b895d1c811be626b1969591e469d41ce972a52790af68b8a99f88c984732a53949c9739d627f1525ea76659ce891ce1ce8f2fe9a535414ee625a4549225f97a4c984a349d125bc914e4a949c739184e9525eb2c469624e946bf10ec5896834ba4c4ee1e5a92e21e2f64e8ca5c738f29d31298902b106f4c4e673aa5961977f09d658e649da465984a339d7ebb)))
(br 93
(br 173 (k 7 19 0xcb2ee61a3ca4afd9f64d2e988a72fc466c6cb9185fa1d672f0b348e5f4f25f3b0bd4ecc259a621a45f2464659f0f3725a5f9573f17a2fd271b123979569fc4c0e32d27639a269327639b2cbda194353ebe28e90af686cb49314e89af4cb8c8cb50d3744c1ccdea72cc2ce5a49a1d530f236e7) (br 178 (k 5 10 0x14359c8cc3d4f46ca1a46a79672f16659d4391a7e9d8a9c64a9878b38d90f4d51989d1ce7) (br 183 (k 6 12 0x11324e9fa472d15f91a1e93cec93a2749123538d689af4e71412fd0f48d194359632c5a956a75e95d4d5614654f43676a49cf51) (br 188 (k 5 7 0x21f434d491956a93029da5b1939cc5919af89dc6eea48d254852fa49cf51) (br 193 (k 6 10 0x29e1a5665fa6f2d0b34b9565897f492869aa4e2a95235a26bd39c5555d43527a488921e8c9525596aa75e89fa9f2326b2f659cf51) (k 8 18 0x50ca92764fe5a2a57a73a24a19ce598e75fa26b124e39e3254a74938b390aaa16a589534d5b45d29ab6a4aaa9529d5750d658264552a4a28c9565aa9c2d46930e6ea7a3c34a3239b2d7a4fd23286a7aaa86ad491a1e9fa5ebf9d89f9671b49527173beb2b23a48cb2b4b32fd1b73d4443caea6b274fd239687f154a95e8a94d6927389aa1acb2321a473918698da1ebd21aaed24659665697e8db9ea3a110f4fd234de5a26abf9d87f154a95e8ab2fe927389aa9a9dcdd41464e727673c3ca794e59c6c2d4fe55a32348e723a8e5c87a4e5356d5749d4650d65848d699aadaaea9b375854f435195e92354d2fa48bf73913485552469fcb4a8a6a939534905aa9c8f44d3f3f85644d3f2a952bd39e8f8d))))))
(br 88 (br 173 (k 6 10 0xb6abe4895e73aa4b48c2a9aba9c9534312d39d2e2f4af39d5259d539cc64d725eb594d39eb24bc97c951b4acd74992b4bd6745cd7524a35a64751) (br 178 (k 6 11 0x12354edec0aba9cd0c9590e4895e73aa4d721a2bce735d524ad2e2cd7f54d6953523b79539cc646b92539cd75eaba5ad1748e9a2f4d15255d35cfa146bac8d2b4961b51) (br 183 (k 6 12 0x25e9fa5693d649f9744ee4e92a5e95a4c155969dad293c8c44d3f48d569392349f1645cd62d32349e7649ed6464b323323233894fc919129fded5f50c579aea949e5747) (br 188 (k 5 10 0x4fc39abe4895e73aa496a734335c4ba731915d536fa48d6ab4923aa8a925e32739af51) (br 193 (k 6 16 0x6ba4c93d64939745252e54a7293c8c226599aea9605935746bded56938d6c5927b595d4e5278da5747) (br 198 (k 6 11 0x25693d644de9a930914b87f9f9745e926a4c8cc0b26ae917bda4e246abc596935859c9ed62bb514e5274663615e6baa55d12eafc9e5747) (k 8 18 0x938e72314f2ce3695a5e939ce6ba4c49d266b96928d279192546d2349eb2a712ec0aba4ac5a92e8757c9139caf35d5235caa5747395ea92ba55a186baa4732369727f5d32b393f859a466baa44b6568d9ce971569da37398c8b548d0f15795a369739e4f4712f49d2bac92f35d264fcba4fd1752486a4e934ae464fcaf0b335d52c094daed44550d754abb7b1536d57c2bd52aed0c35d523992e44f6eae9fc4b8fe35d531916a73c9e8fab07382b595f4d7d58ba35e46434e735d261574d5255d434d75392b10e4895e739aea92f68da57192d648f1693af63d8e78d9fe8fa1276a9927a6a2e16b0d29325556466b91744d234652722e91a4f8b22f7b21e91a4f3b27235d528ca4e73c6cafa9e57cae8f97))))))) (k 7 15 0x58d3744d871270f272a0a629094f5ce5ad595bc5854decd7918b7abcbd5262e9b90f48cd72d64e7b2429896f4e4a9919232d62693cec48d6956e929d8952a491498619358135d135e8b357c6c898aa9ae69a4869968954998144d7aab))))))))
(br 107
(k 8 15 0x25ea238a9d2912e2168a9c8b31c53a48ac42cd4e29ea7918fe48cb358a5319097a9aba27491246b558947b789faba9d13aaea4c4e43d9669d246ceaea9e7a2d5234fd3194c9c48c9158a7a46a524e93d29d514a64f2d048d656193846d76a2197274e51d24f1bb88fe9f9274ecc3989294ed4725a9ec8c4890216b4f4fe468d29f5fa48aea7f278988999727958c393a95ad57904ef46a740ae2b6a574f30e3315137a8a26db)
(br 109
(k 5 9 0x44c246621fe3a48cc989c841fd3550cab57a468ea2715)
(br 115
(k 7 15 0x1a2a0a328bd6c679625d97d2115f474af4e99258c9495232548ab1ec6b4ee86830b33153a4f9224a97a54a66274b32a5764951958b2c448f624e624b89359a3c4659eb2a8e273474a64e8d8464955995ecf2a643131766785997acf244a92ee422ee370d)
(br 134
(br 142 (k 6 9 0x14158467b1ab7a84768a9464ed87ce47697e276a94a4ed87d744fd3d33d0f48e8621e91b3cbb5490f2fddb21) (br 137 (k 7 13 0x2ecb11472bd524de5acf14327f352a646161a18e258cbc4e54397a76a90a19fad6a7cd44fd42cf968a1a6b3f53d57a5c544e62a16d2154248ae31522acf46896d0ce25649348c5650ecf29cb151c9f8ab152bca3a45530f0cfc091551c5db3d374fe8721) (br 97 (k 7 15 0x14fa3cb42848325d59a3aa4914f429d2b5484d542b34ac37a9c6d96a3229d2b4bb3c6496abb09aa849197a869f853c5d3f1619691657cbd1b50c13525979dc8dace9e2b69295f4f958192a197a7f8114b50dc5519d9db1515f4ee5e76867cdd3f56c8326eb38da5721) (k 8 18 0x22aa12c5212434d29ecf11b5aa5a284a1d84b18a915534cf9093b549db950f242a428d90f28eb108f5891a4ca4c538ba37927951278b3b62a9f90f679f429cb124ced8aad2a68ed9fa4424e1e24d1b29d66a699e9f850e2ac95f42ce1e8aa4cb133e9e484b346d1576e045454353cc98a87d246fa53847c5417f0f4ae9e539ecb34990f678a6c652921e59c851576ddc4be769f99e768bf2cc2871564d5b53676a73b4cf87a2e4553f22ab306fa7a1ecf3b6376d03d966a72c4ed8784ed3576ace3643d9f632528c8464a950e77154fccf97887ced3f33e5a454b14fced33e3633e5759))))
(br 137
(br 138 (br 135 (k 7 14 0x5e70281684204912bf026d127ccd841232d274afb0aa42b53126361a18b132f6127731625526cd9d4c52f5164e2b5294c58b5d0ab57a76475314a5615d6bb850a996942a59819d8a1a632d29f872c375aedecb2a7624f7353d61aedc45c55d2a6ca286e62748b19c736595b3168b2accb57d9c30361142ada1892df58d2b54d8c8af5d64f210cf4851a494b55498b3f) (br 145 (k 7 17 0x4fd27b9b12a390256a444ed142b56223519c0a422d4744967e3393a4112d2764e4b65ea394f4967e4b116b594953a4a5270258a42551259f99e9397c19291a7840cbef2b596a69162b08da5089ca8502958c549e924fd279aa427d) (k 8 14 0x26a54a364ead4a496b3f28ea155d4f1ab5793a2c6369fc9ccf1475e53f53e6a4bd4ba194955c9adcca7d2e4ec913550d4258828499acaa498a9a8ed0cc52b215ccf2eec3359faae29e9fa72c8962b0aa45bec294a7f43156c515db995aa785496aa16a448a3b7db0cd65e296912c4c0935a4a52b09575253fb9929a5a844a4fe5a56197a628d2b294a5e9ab264f2d057aa495cd542665bd286a7a7387081bca4a50f0f6f2c2b7a6b2d16d9ca6253e769ac6e5e61d3953495d3eae908cb2acb695b870c34695a4ca9a5aa4b4b55c5bcbea52a6d153952e4aa7a749c94fb3a569ac6e8e53cb8c9450ad452e9e92d9ca3c864f19))) (k 8 18 0x1594e65f19253354dc4d5458cb3d3115d5999f254744e69a5a868ce537a29672b259a47395ed5328eb52cb69928cf2ceba28b25576620af67aa467c642bca9ceeb6c58e9555343453a34672c528ab8c66530f192314cf272aed1e1e18aa1c3d6f8ecfc94929315354657767a6e988a9153adb1454d9f2516529d9e6295f1906f24d8a33d4d8ca472928656ccf92cfe1f2d0af15e5d95ab34fca1c8c75a39262cd3a29b0f5053721e9bd1d230d65dd0c26e96ae29150a8f35276a6a824d54d17aa6d14988d29da3a6f196792355d3726acf43e53210a6a8b194e5314d5230c95d94967c868e1458ca4747628aca6b2d24c52d16af5248790f46d0e61acca294d4d65a89087a6b2d524d64b5458d9768cb3d31121a58b65d9456ac90a8b4b16a62962cb2ed224e5453ec8e5327))
(br 87 (br 118 (k 6 13 0x549621224e952ad1947d29c8fad9ec9ca5a90ab26063a9dcfc204515665a8da8a94a4a50d45496422fe3ab3232a795715) (br 103 (k 6 16 0x11949411c5d4e56523a5cd399888e2891646942a7a5b3623331476f6b5d9c8ca7a9287b46c9da34a15388c92c7b16d075b049a9d165e696ad8b311a41a9cf743) (br 73 (k 7 11 0xa706f5491a6496a7b119234f6bf05ad9c2753cbf3da3c5ac8b4ed4e1ecab2533b5f93b47c5462a7aaea5a8e9319485b22d3b8a88aa327122a4111681b8acc5993b4752730eb5a7b31538b328eb9afd43534a197f3b49d1d8aa5321) (br 98 (k 6 10 0x25a205274e8ab5486b31122430ee1cd7e8ca526d0ba234872ae8e156cb29cde20c5b22d03150c2288e23c841a9c2f10c8ba4b472969dc548b4090eb3) (br 88 (k 5 9 0x3693b2525e9da6296a3b431395a90a4ee2a456628bc64a7a9aa18a165a632722e53956a9) (k 8 22 0x9da5aa6c643da4e53d27235672513990a9624a96a34bf65a77311964795b4754e13b171848bc851d98a7e2046113149e8ebe993214b52513b1d59cf498a7e8ea5a11d98d9c45d4f538cccc155144c23990b51516629e853acc65cc64e29b515152d8cca40db0617f47a594b1782f2d94632e660a92349131a524790639aca53e76b592c54d1d45cc64792766e5250e767b15a5a91a3da2c51d6b468decb5394b16ca3103331c8318f64ed0ca794f538a79da3429d969dc9c495792d64319218a3d2c5b28c4845d1bce2369024315240ccc4c992263214694b5ad3b22d021c4da1cd52a72682a4b52353b3d8e623516a711a4588d1f4a14eb2cae2761b1562f28c65b064315d332e6b2890c65271c48d2a4f6b591953d43287539d883285160de8d65a9cc315)))))) (k 8 16 0x9bcb54304dea6bb2a63dded1796acca11669bcec9dbb429b255853914d2ee7b214a5969692d48d29a78cb1424eaeb154b6862a72d4866e768c0a5290a4c4683d234518a89d27a49d7cbb11a5dc9ca990a52cb1158b926aca9a9189d33cbb2a6432d989154e52d4a5372ba648a728cad2ec53976712a64294cc4ed9da449e93b53e2a67a664564e274792f58a8c9da25a9d997271265d8bb5899e50e2aa90de9190a498145526f65b1496bb52220ca1a32bf27eed098a046f24d8ac4af656d154ce869393345e322a4912649d314a32fcb376cb48c91554a850f1d)))))))))
(br 132
(br 93
(br 115 (k 6 13 0x4863254acc90b2c9aa322cca92f5494fe8e50d3b52535adc8c9aa929fcdc27c9b17c6bad94756e6e5fc6c4d89d54d7350d3753ea205f5fd492bd674353e8f270b393a1e2fe364d6330b0a75497f33) (br 103 (k 7 14 0x89a3699d1d2f15c51e26a79dca3a3699a5e8732c29487b7a3699cdc6897a90c9c4ed2d9b85c93749cdeb3b986f594d60f247232a8a1eb60ee1b8ae1bc6b43a6ea924268c652789837a27375dd2765c3c8ca160ef21434d12f59632cd6344bdad84e986bd4b4cb56d1e4fc2ff3f57d2791a32cb4da5c4e9194d49b868b12168ca949d26d660999a9c51926d3e23285a5a4da74858fe4da45a2bf) (br 135 (br 134 (k 7 12 0x15b5942954f3326648d374cd1b496a2710b3a3a66283214e53349523a885f956a75dc871def62d551b69fc276a71accbad8931dc2b4c2af5994a28f2f4ed2db293ba895b296671913721c89a3a892cd1e294cb2cd5e225232cd4ea9) (k 8 14 0xa0a76728e9475955192abd3b137a1a8e5798ab2cb429eb64f95e5ae9a29c8f2eee14b88129c40abd662bca7286c2ab63295a972a3310d23cacebabd12d439433ba6e4b9474dc57a5d7a51c574dc47a6e873855259c974dc9da6f5b4fcfc17e598e347a185f92e9bacf4331829e8e7b48c5796a43acca5548aaa5b5b53413b475790eb30c8a8b474eb4331296322f53b5ce4e05e94a4eaccbfa3c64a394e65aa6ca2cccb2fca6aef5b1734ed47a6d0c9dcdca6d955d1965ec949195b55a88988bd92acc9da7ecb0af2acb54ed4e59d9743102bf85c840e1ada171d658814cd235648c96a3e8e670d1449d2e4fc957a27eb59d8a9d6cbba4e970d28eacd3148d214fca1a3270d943793f3868e91b149fcce5ad1)) (k 8 18 0x13514b21d668a842a1a96c851b28665ccd2f1936cab06d922af386969990b4ccdb9f843acc43a7c99aa30d36f0e1c2b327c5989e4fe1cdbb792f4cc5465e9da67433150b13ee122a6da16709deee3450d0ce70a7cdb5390b4cd4138434c8c32e468c8b370cbece25c3b93f4bb444851540a9c4d5193149b9793f8d9c29f36ebe4344fd35436a28aa166d9dc5991b4fa1a6da1c869b6a7a793f13f3855aae890cbd3b9692d4fd3ab31662cace3ba7f0d25aa49313850d9fb468ebf0cb23b4913b3b4b5a21a24ea433b23b494b5665451918d3386951464c546d3f372869b8b32a49f21492af56a4556f3165a1fd2d2d4a6a66aac863217a8a90ab54652d3783bd25c224319579b727))))
(br 90
(k 8 20 0x11542c26a52ccd154b916a5852949484a9aaa6b3342d1593a9c2588bccd4e45c7f4864e4fe1642d2e5cc3c58a2a3fa164eabc5391214a318fe4d92d955889fa2eb15862a09924c9b0f86a4dc9670ac40c64ca0c8f1fc6958a429d0288f6449624d3868ea70ba4956228a9a9a479909c30b5e8bd0468ff33136a38ba360cf3397a1ea724ce127e436368784d87c35999c2b126a92a9b0b689374fca343d3ebf24e8d92623238c3d2f2372734893529722363d9c4b9579c2534bd29a4e9c58114b9794e4d62e2bca79392529a5ed0e1f2124e4389b2749346d7e87b44e1859172bcbf60421aa72755e5fc652d3862ab305eafd153f91527cea44b0c91849c7f58af48d9463a8fe44b468e2922eaf52b244d18589695e37a7cb38ab5cdb)
(br 81
(k 7 16 0x974544692ea70b38791a2569baf4934bb3ce10678fea745c9f4692e70b0cab1721a2a720e66e735c316326195645495c2d0d0614c5412458a56d6d4e9314554f175f9174fd214342fe165c845a166f2958ab32c61e1871943e4e1134945f8cacc49d1a9b1354850d8ca9c4ce8e83093a1b1919566568fa19d06243192b50d53c3d9e49cb0aa2989230b2c45fccdce6b9b6af)
(br 78
(k 8 22 0x25d9670c3c43d1565aac59a9c8727c1cc8726cf20cb8c9199292d505194daf4a54dc872b52e46b3c4d9565895a59b9cd71314fdae25c8339c7f0ee8c9ae73c2d66234e71ce9b13683049e328d1e485a0ea654e5a105ceb3119555063c91a929362334749e2629d13a093344e5a1c440a0cad27c774b9cf2121e4b9cf3f0ada4b19598fa5690626d2f2b09b2cea69fa564893ed76784b92d49e4212e52cccb18bc642671724259b3e328312e24a7753c8ea43198596299c3c295524f92aab35d961c41056665c3c3c8c31913e4aaac91628e74cccb42cb694e6593305f25d3999a6ccb1964dc2d15409cf1735c2ac9b9f91735e6210234a6c934baf43893f45d2b12e8bc861635e2ab35f8546aaaf93353d3f319175b4fe454b34dafdb6af)
(br 75
(k 8 20 0x4b4ad12395a4c49e6e5387b56e1e2e4a74d8b3a9ce6bd10f6794e8b893875a0a32cf45d36119879cd37859c21279b90d87b3d1719e1ae1e49c2d728ab2c45c9b85a2a4faac4dc6f5393e28ea49a33724e1168914c652e4776455d9bb2d2d1539b91b3ba5aa725a9b679c2c319649a1eb311b49e162e4ab99962e735c5f9ae11965a8f3346c5e8c63bafc51d7e459970f49c99966e735d4e15b4e5670f49cd739c6199622ecb8791743d7e73861245aea7859271668b9725f9aea78a8cb4ad2715b42d27539272959719153ad90d65c3ce71315457a56922d76784354e3ba56cf0852548124d7a4fb5c244f6319023993642d19214995ea1abf588539651cce258936bf32db6af)
(br 72
(k 6 12 0x4b4933161e939ce53b2cc333cd718a16262a5b1709b58c3446936db5f95629cc521abf13ecf879ce255aeaf)
(br 69 (k 6 17 0x29cab30c5997a2ce1e538c31ccbd2e4a746b3c99b9cd70a767832e5f575dc8718aa71bc9597a90c9d178c8b129d3f33d062cc6590653b3e1e3155629c5cc55ae2c4588e23e936419aecf73abcdb) (br 87 (br 109 (k 5 12 0x23d518b9335ecc63885ca3485b6855e632f29ab3d1d6f4ed2b4ce6a4d899294b92c67ebf) (br 107 (k 5 9 0xcf13656932b319f3f19f2b454678e25c93258a7c95) (br 115 (k 5 11 0x2f451cf69894a5997ea70a553ccc9314ab10b31ed33ad906b594e2ce962ce162c536cf) (br 85 (k 4 7 0x52b15152c462c3c5e96286afc93) (br 95 (k 7 14 0xbca66a70f699a4c53821479529737914e614087f8a88f0da9b265621ed8b1714a0da9b5892624d814fc4c94b615444da32b18ac342c487a4c30b166224d173d8b13167ebd09640830a428d20c8ba048756871214c5529368a93221f0b45526b3) (k 8 20 0x4ec9b1318ba5ec545533087598ee1ed4e4d98acf0abdcc4d8671dcf75f22653d2c1323daccad26e8e2b8ee43aae5b14b2971b4ce8e2b8ce4394e29eae6f679154ccc516662a2653b3d8614acf42cc56591529c4ce2a499632b2f499c864e4cc294f2c532cb18bc6414e8ab0c9328298b14b18c9969f8ad3148689b4cc6d1dc8729d5a6297a58c659e8317a485264191b4ee1a51ca75e4b131565898c6a16a8aca51d2721c81469655293ecf28e67ace9390e44e1a930de2357211a5e94b194359e294a941a9c0e51a438de2b51d52926c5598a727cc533c6299e831e5970f)))))) (k 7 14 0x17270b2c65aac13c9387a3643d7270996a70e18794e9f14ec317239873969271fc8697a46c6e322e4893149d9262149319c8d43972b3073498fecb27c438cb39a9e1ecf196126cb9983993646af4ad32cb95390b59b9cd7)))))))))
(br 135
(br 90
(br 112 (k 4 7 0x5ea2e9cafc23ebb2ada28bca519) (br 95 (k 6 13 0xd11269f3b48ca5a49a42147a7c2c9d14390a4d66ac8b346e1a76abc4fe1a2756625ab376886acc19d3759c8486cfc86a7e9f0e651b4442e4299a46ed52ceca2a1657a44468aa76a16b9) (br 118 (k 6 10 0x15b9dc84bb94f2d0932768544e42508ba9433b8ca2aa52e44f5411669fced1349e422949cacc978c90b2ae2a08559a7f3b56d1b2ae5aaf) (br 101 (k 7 17 0x23d7f235664595222c7351d3768a7e484116a790976b32a494a32928e614e852348959916d193849c8b90a32d114e225a2b32a53fa2a94549665e8b368a7f130a7899bc90a2e86ae4344b34fe267f093b44a94354a22d3f45d0d21abb5ca5c12f93a8a89a9c52a764216689a9cb18688f2750d8b859a2ea722e9fac516af) (k 8 18 0x47e4e29d4a89c841731f4b4574dd2149d1e53aa447c935c88f50ca789c34246a789b444faf44550a22b5345e5a509262528ca4e1456121ad10afcf435434d32113676a7085cf48b2433b5350d53a840699da4e50a9c7f21e42931268f52850a9c51d1553a1c9f89829e768514e4ba16a11279ea1a1164f92f2146a4d72b309359a3e29cb38981056153a16b32a49f47d72ab22e939279d9160de71071105921ec72154b92eb1ebe94f46d1337a349087b4ed1b38a9494a4a8ca5a4661a90a854e4951914553a4f21858a190ba7a768992742c7fa2d1ca2df49fd6442e2a2171590a953a0ad85a8642e4e4655b9da27210b94862a20c3526af)))))
(br 84
(br 93 (br 112 (k 0 0 0x0) (br 115 (k 4 6 0xb322d331dd1f16691a6248e42a7) (k 8 20 0x9ea71fccf1669f93f98a2a2751b0c5310fc9344913678d14864e8727c2b45359838a2c9f3ba3e62996062c64774393ab3243314541c5323f90a7b53abc23b3f96a2a909134761a2bc6d33c7a9121a56921496aa4353149521a08cf1eae4658b347ccb57a944f8932f45d1bc908aa5ec9d1d15c3791677578a7a32368f68f1c4598da8cb14d12b48910d476824764a689167743915484a8c34ad5c919435212054a7911343845ad7214551d5789f5290d5c92d19622b314e49bd063b3f2269384393e45abd2744e6215e42a9c8f32ce62b52252c84bd11d43b442e4a58991f8ec34de5115e2a9215c84795e6f11c6b438470912748f21cde77225199282b8deaf244578fea521d324dccb1ae6621c916896c4893f485722cc3715c1bcbd4592a77578af1bd1e651722555e2bc8fae443a251eab))) (k 8 19 0x92a1a8aa9c53c2c0eea3a867f07f928de45c8498a3aa7c5d0d8a90d8f921077466629391d2869f1785850e63194545ec73a39428ad3c98a668ac7447c598ff47468988aa8d3d84652e9d5e55b47d0222b3144d1d37943211424bc354e45c8ba0d62cb098a5b19475278b8458b68151c65116439bc92916a524d66c52f43d8ad4c926475314650d2344863296a628e93b86d043baeeb3a4e8b10b3ba4e32a33255984a8e29924d338f8598e645d4c1bcf621c9914c952147b3986f499172111637c348d87718c713d8634991686a5c44d215993b8696b2348145a854e5044c4ee44d274c63229d6b27c8bb0c842046f2849753947a0ad77b4cc285414ea3b711313b8cab9d9c1bc971e4ee6151f584cab9d742768ee5cee44d454c521b088e8ce3bb9cfd96cf14e6291e899665cb9c8e8da59a2a2ad8aed))
(br 81
(k 8 16 0x314e139c13b93a3b539694a5c9ceb32544ea5a4950b488fa24448a7f2d8e9193149693a48a9e264b5c2d1079545253e9c273af4a89ce1f4a539e323456b1665ed44e724a8994f9909f54e3e53a6e8990c73a764e29cbf2ce17211ce48a3a5ca270d14a98a1642c85a062e2428bcc53f14e499ed7a29c938683790613d46933151b5925ca9c5c97a5fc2c468838597e9d26221c859bcc9308a2c559843a4e2290b4ca4a45acc21d2559916831071f226b3919599194a916464ad5ea1aa7678b344dce2cc4b539274aba7ab2a2afc49d1347e2a59ae5daaf)
(br 78
(br 93 (k 8 17 0x113286bf2555f23c1dd133795673b14e105f8a8c95414b86f53abea6056abea66f899515c4b173acc12eb32548f2324ba9d5e12eaf9f8b17395d4fdc2bd272aea766589723293a1662c750e19265ad296cc53b1563cc7522192a71f48733e262631d465c2d11315dd5e9d9158e94a899ce12557d14899f53b0994ec9fb5cc492a9487166e78c92539d413445145d579223a8fa479a23c8b6166af2952e739c64e17ea715e9721d3725e91cc4915dc53cec5063e9b96621cf22d8a764859abc874bc9c14e4bd6d15a1c74e731859a9498a4aaf15e529677723e25cd165967271923c9a33b4761721) (br 118 (k 4 10 0x9088a409ec6d25c932ac55afcb3) (br 139 (k 8 24 0x53d1d14fa593185a36c50a38a697a7f1553529b98312e655cb393c84629143be8cafaf6a598c9f2067acb9150a79ec9d33b393dad849e43314b6aa42d5b2a257d479eacf27929154e5331921dd3d27e2aa6cc4a3a6325a18a51395467a4e69a96cc63249519bb8327734ce2b3159d5b55425f7359d5b98c9498ac343272a8ab719b683b93e40a34ab284528dac9a79192329712aab2863acb07318c4bd3f53e168c919b6aee776590b46c92a2a96a050629556237312ad7a53d1b52d662aec6196a7c2d19156c58eafce7) (k 8 17 0xab3b92ecb39c9292e73837a9ce711b53a8242d27929cecf0ee4192ebfa9acc40962a0a7e504b18e93910baad7442d1faec766216298957254fe5a8c93f73af418c9da26830f68d539424a810b1ecee972854e4c8fa816584cb2cad4f8772847d64846906a75e97b58c46852a6289a34832854e2b4df5d32aa2a3b7914724cd2a294a899734b6632528a8ed056624c51e8a4ee2a32c9385a3a810971dd329ca4ab35f9cf21))))
(br 75 (k 8 23 0x27f1686a4422ca2c951d90a1aa539c869ce85ae4294e7a889685ddc47d1942e3a2fc95528b32fd0b5c9ce870b12b5a25eb845c870a6291cb5a25e8689667397b512a28aef427cb339cbda890c2ce4a6894ebae64295965e9ce8b90c9c2ee5a8aa1627a92a9aa0c64a9a9aabd0c55cee599170b22ac1a7aa3a522ee3e4f5294556647e16498cb67c9c5d90b465665fddc5997e49d9f63176678b322e161f48b5953da6a8e22a49dcd852fe4b310a749d398a99e859419e9154f6631d39e422148ea332d09ecc51d49d4e8f94527b5b5a57724b31475767383090aa71ce8367c857a0b38aa3e99d0c45a670b234b19f8166858c92290c74e72361a0e6bf19223a7b18c735f92226445a94912551d6594b15142d2990a5a8a8c592c9523d22cb939cea78b9452ccbf21a8aae5daaf) (br 72 (k 8 16 0xcb39c2548b679925f9cf210f65588acc5294b52725b1d1214752926293a3aa514a633b92a45a9c8ea4eb1659cf171151ec9e97ea7659515892673c344551a559266285c9ecab24d92ed0e23f8774dc87629ce708e713253a4a739fc5292a715444591d4f5322bd925395d5353d929cf2709eabd7953a4a4a9170b908e10f25f9c29f2d2448891b52364a9c859c2ab688b939c1c6265ca3a73d0c324ff6d23a7398e1abb) (br 69 (k 7 14 0xc1a6622ac953c5c8b8ff3f4846495a22a7f628712f4c58584087baf8c9bca348a90aa120d4e10f214341858f4bd1aa749acc14ab33baee2cece5ce4e2b87749d964850d1218a90a86a854ecf27296a4289b9c64a2a45572ed08e9ce8ca15665e9a2868bd3453f39c73a270d968cb1325c95a4a94a64acc9ba3d1329ce790854d0253a6258acc24aa5265664795a53c84294fe31a330d3862abb) (br 66 (k 8 18 0x21ce72942fc9f39d2d4c92d39d4eb32548ca3627ea29fa5b210e2294953f91d8cc343e9663c8a71a556bd226d1384264234b954483284e75392d545324b6835359873acd2a4c52d167195e84ce73431c439e728d46458ab29697273d449da262e69ebca67158682fd195d93d679ce9919f6b16667a1a43420596a54688d5e84f50d599268d5c8a5418812f57e2cd424a9cea713dadaee474e7b491d514e767a7f419084694229cb1529ec832ac8689ea1a8e97ea5409424a9275884f97c6d4558acb21607b52a34952f4b912765a8483539154b58ab339e2e1394ce7696ac68ea16558b13268abf2a294b15daaf) (br 138 (k 8 17 0x1e53f3f1253c9259fc84899730d14e8695423c990c28d2e46d538a753d8a0f223aca9910247a9d7610639a9d252642854e4cb3c4c8eebb2ca2354d4f64a2c6218fe8d474469b54eb39082864a4cace7e0da3ccfc5dc853e14357eba2be772bab31b57953a673b1562c5774f03bc954fa1abf138683d8e655cc45898b1d434a58f629ec93f94f52c5b27d8ab30908e2338c28d1f4a123d4e58a1a4fb2e2e2729fc2cab1431d514234f628eabd6cb6b5a164991f55ae4b376abce1) (br 144 (k 8 17 0x93c2d1f1cc4ca9632e4e9cb3c3da5220d4e494324bd469424aa9d295982649553a52b327d26738770eea72b420ca153945bcc64569454363341494e76798423b5b534f65156652bb451ca3a7319308cb28ea7398a793839b3d274991d635276d61615da2ac78d49e3e42c9347ccf514e719e73c9ea242e521323ea8ac929527255da6d0af294e7095309fd3fa18a18fa5c984e2324ad2e4a539ea24ed3139ca58c8bd2e494a953b4761614e64abce793857a64952b4b939ca5128bf324e723a5f9ce2fcc939ea23aa526d1890b172529cf510d25e9cf1b22673cb47a2549327ca524851c8757a268e951939ce39ed69904cabd5a4aa3a3e90e7383e9c5734115e528715c88746527899cf25344f2bb) (k 7 16 0xc5a9a7e86a1c9f324bf39c544cf4c902568b15e92a39e7e50499d8529544b1868c54cd292c62e5049576abce11434659e62926768e69389f1b4511ec2549362a16b333c5c8a3910cf408a37122f6129459a4e85a2ea19c87349ce729e939ce76ce6a214139e5ab325a709cebd10e3e9c2d114a39e5b0d17a39e5a709a3515d8a0d4cd13b4e12a270929584e19f9a276cb68a79)))))))))))
(br 138 (k 8 19 0x929335d24f3d57acc97a7e59afcab464a9058afc58b24ab978ab3263e67867c8d4b5c840a4258afd4b1192e57f2317f2d25ea394e8fb26761931f33d870d2425592d4c4b14850d2431f64c4c24b2f4cd7e918bf17ea7324878fb6c0a559c9d4e24e5c5278bacd5e30dda51d4b45ced5f8938c2208e24854eb31215999717648b32a448586ed8c81623c972af3b49f5f95614e9f926af3b4bf1614ad5e61599774f09f5f95e11335112a53262e52ddac312fab92f4394e1b68e32cc317f5f324a948e3f3b868b305393aa11c52159986af0a5a472759a1b4724e649633f05d95e9f2a65a91c7c4866a49d2ba58a1144712465a91bb6262843894295a92918de9f0a19f96195acdae6dad4e1) (k 7 14 0x23255abc53a329ba7f1f0b549566475a2bf12e5fb3c4ed354fcb94757e9b93b4dcadc6461cb63e2fd194852d2a59f0d0a75497a5f8b8a42a72648b86b9c4dd9e9392d2bd564359214a9fc7d6b131669f892a5a49e329f8f92d112a9274bd73b845457e9ba3e14a8eafd8adb))))))))))),
(br 115
(br 102 (k 7 18 0x48ca0a424489ca9ca3504a160b4c50a82588a35c8da919194cec22c69224e999a68d9ec8924f23948af2fe422e59e4947914654c854932583131194cd2189a568dc5d514c4cb18215ec9968c92a298cb6329992d545254646499731047d254c65aa72fd6951b05339c85196f1931e1f0b) (br 105 (br 109 (k 3 3 0x13321490aa2b3) (br 134 (k 6 12 0x2a446e233943c2d2c527287acd53214c51904749fac92253c84a94a58a23a8793f2152c8559a8454a6236922c9) (k 8 19 0xa7399754f49ad647aa5a4ec11828ea46a90a9a389eaa63a4facc59abc50927314ad2bcf22572d4cd134129618ba3a3ab315293a96c190d24b89660a7c75524ca964face4267ca424666a0854ca52593859aa535244715065a608c1a4b2454a469fa724c8459568faa5662cd8e246a94d49aa426294f396089aa5aaca7290b06822cca72b4c127b3964c3c2a4852052150420539485530f599124854267838aa32d4e59265c65374c4315522a54952ca34bd82252b331479292148724acd2147aea4aa889752eb2b4a84f2c1057551bca8a79609965395e62a529118a4d95e6392359aa6420c5549a948c8672139489020a14b94a874851354912c5152448f227d2b50b04cb8d821d1e53b04ad2bc91acc909129eb161f11))) (br 109 (k 0 0 0x0) (br 99 (k 7 14 0x13111fa18c6418ad51916245264dc6ca8a8a9ca42cb2cc5891f56d2b688734a95a2b489519269991e59c3c27311485312c4c98d9670d11154a8a46d2b4d58264a628c860993590a38dd2c60cf4bf9c91d4c454a73199989eab2a5ce4c94c454c64bf96a930b) (k 8 15 0x4fc4d2f09f89a5eb347ca3ccd3b4ac57aae4d64ea5867a3f2725e569d966ab09f20e2659a669dc5c2c6c64e52b246862c6a61723ca6244a453927d462bc53a8d061cc8328d164f498a22912964b94e5ba7a51ce4c985895a5f11326271b16321d4f50d2349d33519418993e2c695d0ca59623fd4c9ca22959168310ea314328e730b26a49c85a0c4d5605f92a5a9da47391759da6aa0a469cc8492a47115984cb0519246b92dc8cccc4e582629625c99249923496228cc2c49a33131723048d2b4992e67254a228ca424eacc888c125d4d9c89724e428ca824851989aad5f0f)))))
(br 114
(br 108 (k 6 11 0x474c913e9e9362471d2250d5ca26bf14144d0d55a465a97ecf29aada5604dc95429e953413263a5291d42d0d2fd72b7) (br 101 (k 7 17 0x2ad2f454b54751f21a5ac6c2ae622fcab9cc5d0b21a23699cde424868244a844ad3398a869494d25e4217c7b2c25f8ee97869394850d8d90d2452185b242e57e4ed5f4b89ccb525a594212eaf2fcb96489593abf2862a3253731cad8da16d102948b2bcad2feb2a12c84c542b52fcd23892d94848ced2730cf20bf34da5022623e95a47aacb5296969465a97e56a85129c857cdcc74b4c326e93afda311) (br 133 (k 7 13 0x474cd2e4c916a64abc3255e9310631a4649a5c4191aab96a2232d5ba6c8796a4da9c4b4b92d55ea31824a8a94e4c15b8af649392c491304a15caac4b523306225c90f48da243cab2d52d90992c310d88a929c9324348923d822bd9243d232bcc96899ac7) (br 97 (k 8 17 0x91b442945cb053f9da47294946898291c842e523244c92468787d5f992d11365c9a2c1948d8926a4ae429cab2bcb964ca491992d130662525312ac87b064a254458964d8c9428c293b44c190c4c3252548e6294a1e909531d16a55853a448b2d4ab2bd9290939324b55482d8eeb2a9257b246f2ac9b2e5830d2269ba825542b6964dc95312264696a1e5a82cb2238ac2950aa8eab2895250d16a87ab4a7548a52a4418ca15e63a0c659d8f226d9f231234e9124688528d4abf090a3ea54fe7691c3da244c2ac8d44c8cb5344a760c444461e5f85ca3f633351d9182e4a55fa1ed14c52189c5490a22df) (br 137 (k 8 19 0x5cb248d2d495ac64b55543d4355e7629323b5abe4aea6bf0aba66b5afd1635a369f02649f6099a5cc8d423051a5a8b5d2c53111486be938f6a68ea94c8d470af2c4f649cec688f25ca5290c5d7e9b09f5f81cc8533676bf27d26a717e2564dafc95b051b3994e243234b62a142bf42952a321a4c511508a94d96a18329122589423ea9b315c9314a860a84484c18893a56d2421b21609e442ca4445424da5252a249898214ce6208962a95ec92c41163f9835714ca398818cc4c194ae57eab136528a3689312844dc8c50afca36095a2a531304ab5a99acf17e5c992df) (k 8 18 0x9cabd0f2e4df2229e9726fc74284b94857e26c912d59e63a3a6fcc42232d0f2b55b85c84c4a9256828bae5422e61e5aadd46284a9334c71425191145646c12d59e6fc6c1455753944a53311423ed2452d2d98a3b252b6229e850cc5258b8a12e4ad4962a878a52d48e8c998972b704392b112c4c998a3ac737e360c73db4f1114988dad1d2e50f0a5244992c4c924e1a878b9d4c8324d6e4359f1b37e764a491c54df43e56ab))))))
(br 111
(br 109 (k 6 12 0x23b2b0b766a3a6193257c645f98a439226195f110cd515668e94a166d3579565b98a5fc5c4ad292dd9a9a9195dd112cd870f) (br 113 (k 6 13 0xb94ec5f9869dcac25f314ee5657c65290579725ad1e332709f5c9a6599868cc8c5c52b8cc85431869187516f2b20e331f11995a4e48a7315) (br 108 (k 5 8 0x17e89cf5550ab2ce1e2ae465fae49199a8fa2695252a1) (br 137 (k 8 20 0xd348ca12fc3096a388a92e2831235f9525396e5acac8a8fa48e629f1668ac3d421c41a4f68aa46a13c85495ea129c1a53150ad50213659aa5122fcaf334a92d5322d4abcad3b2771d43d631912d5aa465f8a32469f4750f8c84fc651da4ae46288bae2830c329c92448f2309532b27d4228c5f9a65ac749f5889b28cb327d722d444b4d231108b26c8cdc53e30d114ed2395a3b2105396f3b3d847c64da2fc9f4489fac71949e464ec5091e489725493a7b1b523618466ceab93e8ba46af2d491a9da6284b9464204a1a49818ca2536c9) (br 105 (k 7 19 0x5799a5a84da62bf29d3b2acb52ccaf5089d99aa13c8c32bca7264b340c64c5166892442564fb3466a1c2ce7695a471d2be324ed1d4cd232bd812331f45662b12326284fcc545509315653b448c5284892c4b548c44628b10da4ba9cab22eaf30e32878c526e3ac9) (br 97 (k 8 18 0x979669f8f6ad88aa9a9fd3d632d6a3a83272ae96cc656a5893966979d52b9d84ee424ee9697d1c4fc9e471922b0f21e4a843d427b4cc8325699a6c25ea1a3a4e639072323a91ace32a918a27e52a628acad424094749c8131cab91c4448e22285529117e9489199c9f8c91947d238a895ca5198790f18a368919894a8acac5fa7649d572388ae46293b14193a9e4ad0f9d9ed330a1a397e5ca4e63c8e32369235a63ac9) (k 8 15 0x28e8faa64651f4fed67b3161bc7b29ef68b0918899a50a5a8fd2c87d6c2530f14b4f62250a7cc95c8b91d483142c92d55e23e4f55e50ae4b5488832454aab0ee4b98e294a1245569314a284b16695e25a57a7c459571d22245e530f5cacca5b2e8ba8e15e2e6c62ddad5b12987cec52d2d664749f4dccc8ea8a4b49698e9eb191d2444c63e54531968bf4ed2717e5892a48cc62228c912a542b90918890a50a95562c49894e632427320d372b)))))))
(br 108
(br 92
(br 134 (k 7 15 0x28cab304b3081284afa5e7e36893c44a1184816791260a2a28551306d2bf13e5092e5b99644d7f4b2528d844db557246b2a7a4e8acdc60aa2c0af2b48f68a92260c7b2462294c8c23a8b5b89da26b755853225670f) (br 138 (k 8 18 0x26ab1d05294e4d8b029ca3aa0d25d90659a9394a552604c1504caaca65a4f342237551487e557db089aa9359474ca0cb611af04588e244d4fb0ab4b4a6e596827d163636824d6729491d4ad39a4ed43069288a529b92987ea4a4aba506269aa2294a3b9d152ae9414dca0a469bca693912229b93748d8da09134de5226f2b48d472b54147693850569236366d1326a91c750fa088ed06d22b6c228260935851f6b288840934ad1f673791394a5492af735f5695f8c15a911335299b866adc94ace1f6d) (k 8 15 0x89afc972d50f4dc9d96b1b29e2a74faaa6f231416797f2725e9395591d146452346c99ad28dd66aaa48aaaacb343cbf89a4e2228daa29197f55a294526f1f066ade6e8f9670f46edb2915f516468995d95a3630e60a7ea2d7e522badb92a54aacb52094525687c46ea5069299cf449e1e8da469da8a2fd0f2ac49d299ba9f5514f95a3691de4accf622a4ce491a3689a1e136a159cd45299e22c9e962b333d5619eab3c858cad494f52e25c88a4c9f26ca328288aac45a36b35a8b72aca310253d422b6aa3e87da0a5c4b9b44f92b498a14589f55b3c4089b88ad2895f89398c5f9d53b2ac8fb3cb3918972845aacc9f16eab2fe1f1d)))
(br 102
(k 8 15 0x2cc9f48c59b24bf24a8e96a13e8ea1f154ec93c8d7e5489bca53b19c9297e510cab48652fcc251a1d661944596651afca52a448d418ea42b567a84599066496209f3250f5093a51afc8793ab32de4a14248c94b7aa9f42fe4a5acf40559ab0a36d04a99283894315a48bf9e86499e5fd042d50f2fe833d152a10c940ae22fd23294a92d4c9508e3498ea2443d2959892acccf508bf51859992a14f6425290f484c9234a126ca333d5295)
(br 137
(br 103 (k 6 10 0x28c83142ab23c9fa362f94a55acc2ad42c12222b4a1a0911226962b4893494ab514a548731dd565692a19c5728e8da3a8759b4c5b8fa33a4e4ed0ebf) (k 8 17 0x21d2f08b257154fca55691243d550674394a3e8e6835088b1ed3b282506c2a159adc449064582b56e97ad2309128759b2411e8dced2f43aae2b4a12956eb50792448515a86aaab55b841b048916e43acd929b06f20d0e33955494b55ba8c136c127a8b4391e3faae238732cc8b2aa2cd5a9e91d44512868b3ab50d45d1c9490d90a57830bc599164893639a4ca315743ce71f5baac4ac9b97a762b4b3274a128ca5a76a9aee97a6d6e1269fadc775593f3051526c97a873b16b15c7f4ee86ab2b61cd2699add0e93afc43d1d4392222c9b52c56a7a4492aaba3860c44d1d0e3049b3baaebe0f6cb916b3a364da1d5710e671475995c8f18c1fd0e47aae2baae7628e871fc8f18e5e5dd5749d7ed3))
(br 142
(br 72
(k 5 10 0x4f52334c4bd5a4e94a21aab25d4654b1c34d5a65ac451a7a588294aa42cf61e97adc54962c9)
(br 82 (k 6 12 0x2acd343c0859eacda65ba1e4b9f447c592ce462c4796992187ab4162559665bdfc7ba4a1e21d2faa88192a842925d4859ed0556409421759e943415aa1e89) (br 77 (k 7 19 0xadc89422eed3be96ab3056a1a928d57d12d66c92a2544a240a23550b32ad0b54eaba115f59992aae144f5a159d046997e5596a21cb7508afa9e93a66872dd0b2ad2e192428b23ca8541444812fda486a7abfd6cbf9b44b98e5596656cb3699ec50a7240a224f682890338c693ac4a36594725d66223275dc5725d7e1499094697ab4a963c8d15) (br 57 (k 7 16 0x13e428debf1eccb2dc2257e518f2447aa4e52f4874a2aa2aad15a44b24519966796643cc95ba7451a645f8aaa4a61444a34f566d085f8eea1164adb493d17e64ab6b634c973d8bf368ad214a0ad4d3678c3ac669a73498a89ed04c943d1287) (br 52 (k 5 11 0x47c7d1325496a2fe1e64c35232223ead240a52acd54878993ecf42c57e87a4664c9489) (br 47 (k 7 14 0x1514a51f1275f8eea78bf34cc997d24142c9264ca3b8c7a7823a8599324995fc342523aa838d69545509324ec9454cf41426514288db5155f8f60f6a1a0a1e1c54148592ad0a1d25254f6825059287a242b489214992042190a458de13b4325c4e8ff2f49a857e09fbb90a37afd4613e45906bf34d92504612058e02d5fa841843d50b24812144294699275662820f2bfaaa849d14238b256e7d) (br 42 (k 6 11 0x87ab47117e879a73d21e5f9a667c945f99269c341e4c75690242962478ad2c5322fcb1518513253a7d) (br 37 (k 7 13 0x991b488ad47b29292a1aaab24566aa44943226925664a9ed0433d3b868a1aaa7a2ce4ad30bf8691292a7b0f0b34c805d2e338abd15154588b454f237afd420babf31d460f251a856e454b3264cb10a3f8f2a128c8f58845946a11c52117e919774b9a6312426119e449e5d527290e94a4c555a7d) (k 8 16 0x51c9731cb7166519125553a6498e4fd211e55a58d3c4e94231d5a58841a856f3b09327ccb5f98e5189f1ec9328d5b272b22b53d88855837906b3678ad5ba8450ad68208e5999e44db423875458ce652aa44e6423b3341293155f890a7ab727cc724e9e88ebf8790d1f45996a9399e3b97ea16993f15a938c2971b450902892aa92a1a43525224c2b364a1c0c986a64ca388b23245199f4f24ebf1dd4228cab282b345451b3c879ecc95685aa929ed04c943d1213e45a84832cc5fa8c4856669b24c707950adc4f916194775091e51ac42cccf5f8796487b69889878c943faa4874a8aab4fa370835f98e24ebf31d461b5155893b1a65f992c713a5759841ced6e2aaad992639967b17e8929eaa9129ea2251acc2ccc76997ecf4550e41)))))))))
(br 147 (k 8 19 0x504c921a9ec8c9aa4a9ed550f2362e3492924090440ce4b15461a2829ce349d9298b15e236d12f4eccf9286d2661a9ea92156971ec8930536254a12242852e448f660a6c961974d2253f155508e29e912c133c820b550b4cc7254bf16acb28e9b2fd6490a234515a38949448c12d4a932aad28e1a55192569626096a26d7e5187b6599e691a62ad7e64a1e31c90aaca31563398e4bafccb4d9cc5f8f621cbf6599e6384dafccf50946588a123cc733ca3609f427aab4a9324793a4f4a160946569622acb14a5922ad234f52f2c5963051148d9e91149569455092a257415a5554dc559624fc3e4a31ca93065215687c94892b622a5) (k 8 17 0x4a4888ad94cf456a534915aa4d5431cad6992e0b2792cd57252d4a4a5208756956cb26eb72ce4a48d25aaa845064aa4a7a88a242c52a16e5988241c455a50a920b220a921a6f2ad29aa125642254a12246396ead5545bcae4a5fc8d2fe46ab4950b72d55a4acf4a5aaab4a729b9398d9951937f4f6424de472527a9c9399193792a372912b20e7a4ae4a2dcb520d5b111562faaae551164d3d598f6448c94dc41d554710664e158254d37a6955ad8aa9ecaa9931b91c35362b48925529284246c75595a25286b1c8f609425892f4f4b15ba6d233b))))))
(br 113
(k 8 17 0x24a5914b3e90444cfb9105385247791c56128448e2657b14db1222dd3b41a562bcb39b9271c4aa9a24ba56b94965a5aa4615f236d93b49d931b18610d50a3e5ca2341495371732d48d2225c25d7292a2693afc939873724e61cb52395a722566b116bf142a30a72dec652d2395c4c3b8ce9b96e99b0c529728b8b94355a48c9c4ad6d615424892b24573454e56a434b90d2b6ab25cab4914e45b8d15b52543522bfa469cb055f150b58ca429ca3646cab4e4cb889331b4b5868c529cab21ac92fc6499e5aa6e4e09f5a94e55a6e6224e91a7e99a368ca2b2b16a96a6355223470b53168a9f52886b04cf32cb54851b18254c45222449ca8f2312243515afa471b57931315574ec2858b1117eaf18a5a95e4899295c9c5792b93cfc28d82152871bc9f315925a95f3316a678a3495826295f1b13e95c5626d3)
(br 109
(br 105 (k 8 20 0x13b48d1f5995e61b344ee2e8fb040f3696654926537466765ec5d9993b4c466a3b615d466d0e4630d1d4c497252539628cb365630caf232cd4c63f211174baba66919264a4a77234ae675122e287234dc9dc7c5ad939d99b1790d2c8f8c125cf2a493b57e528b8a4c5d1f99d143059a5789da3b2191cfc15f3113d5995e4ab362e86a3233461a631f27694cac595355353f9dc8e433915e28c9f112a72329eacc4654258abd9a485316284ba8451966cd60c6c9090a9c85fa868a5892213ea12153b23e50acc9307b2cd2350abc27d42b16691627266a244ee8f2309f50b05870f) (br 102 (k 7 14 0x972865a5434bcd209b4ae92a1234b225c8d9ca532314d508af53d0a0b32be9aa120d4abea7a46c6414eb92cc8916737509292e6462c45c9b45c96333162a329a46a7b218cc6c58860a8546284a36185b25d6e234b11e5190794a541a783ac285292f71615218ca84775781dc9748d42af4a8b1a46af24cb709520542a35c843c7c930b92055e429268d1128ca0c2149344a32971378ca85670f) (k 8 15 0x1671b16699a5c2853352d3f2ce76618a7942af988a7abcb32e42cd5f3b8dc8c8fa56142af26d319189bae4a592e42a945c9429babc528a157973238daac5090aa289dccd4a4dc98c8d5ebf0d294ad2272b193a90a46bf244516662949551ac6b713312f235f8fa48ca35091ec1102b35789755c94aacb70abce4abc849d5f966488a3c8ca3cccb360821ccc531cd6eaf9d8a1244598acc7d9348c508f3295a4c2256a120c892ce9620cb39cb0586019d267b3ca7f3948cb32ce9ba2e23ea330cb32793d1e83c943351b93c84550ab228652b4d14b4c353d30859aa7594455722246b0d4f1673b9cb05730f)))
(br 133
(br 102
(br 144 (br 140 (k 7 12 0x51afccb0ce1f4953aa1e4babc2cad48792e20c9743d5e5198e20c97598834ad96b10b24a90fb394d4f63e20d8d47d712bc934e566a912e65ace14e5f9328b19630c43acd2333abc48c9a4d54d9fa26a322b33a3859cd49fd352529a9aa8f2d16661cee1e266bf2d4b132e56a12764c88d5fee29c94f2d6b24ec57a77715467a6744d5453d1a54f5959f8c689a565a2ce4ac9) (k 8 20 0x192650a725cb36485390ac99e9224c826c9d2cb250f1c56215e42afcb1bc9f414b3d8792d2cd2e91844d666197e44d6f3d64a54648d25293213b878a991a96b4d3c5f99220d0d1f4ac9a564a915e65a6461b252a25b590afb2a3ac93281de1e95d64a9264bf16b44d664bb264a1534f1931324665cac2d2af46c9764a1f25ce891aa4afae2c9d48a7a4b6916948cc6c0a26c92a72252c476bebea9691b25691968fa6487a5691aa42a61e304c322ea2a76b364c970a03bc3eb24752b5fd8428d4f26c935f9965896a990c1455865996aa9bca845092211d26691cad7e5398257a84c74c96224457d5e3b926373255653d4d57d9da3e2bc77214bf2cd1fa5a467d4b445d5e4b9065392629d6661a8450a3e6192d4ed1f5987545d6e956485952551592919627d2768fa567331)) (br 152 (k 8 16 0x3244d5922c4b932673191372bca164c745396a5989a40b5a2294329cc32bd1b50850da4492c845104590b38dd54a1ae92350c9310649adcc32fca114eb34a8c92441d55e1d4c95f8753247b59a04488743a99295923ad23a2fcea48e643aa5664922951431ed5e5396e658a159965722fcc32cc5998657a0457eb44515e5b9665906a9e939328e35d608a6a36c094d9cad37117230f0464a369ceb4509925911450e66332d15e968ea95a7228f374654b065135032d5c850b2d815894b08926539b8cb58315) (k 8 16 0x40cb53343c912c4133614092258c5420c96a34894555229c791366184ba4d668faa4e20ea8d849accbf879c5722548eae44b46f15e974a972172972bd66a9a884c9716065b470c32d5075525aaba7e590b330eae51a7f1d18628d7f2b12ebf94a9f906959474ae2b332d64b495518abc54a71468929586454952949a92aa357819ec39327699a7fa725b4d0979f94a4b742c0d5c3d90ea359c3c5aac6302b3879971b508a132cb31968f967390b365ae6aba569cc551d06f55c852851f5998e578af31d470f58c6448e4a17eb95453d245252265a24c8527657a4a30d4442a3e4fe76b128425d3f2cd6111bb8e04e216c7f4cd4225cb3a8cb632244b92c4498b0acce22cd6225a8da4ab350859a85871987b2457a7658d3b9684d4ec654f572143b1cb62ac1)))
(br 135
(br 96 (k 7 16 0x54c953d4d51530a29aee3ea5692a7b211594ae4a96aa29ec4447d2d4ae4ab0a7b392236d0a92be423462a4286864a605732ce2aaf9c93913792a7ac3246234f09790ad2acaa29aa2a4f622485354b5116294224a8aa227d224a161d144f461b44c590a72344a1316233b03cb0d45566425164a8a8691e4a988a9468942565635165a4f52b46d2354416b3d8fa47454542a5399ecb622b9) (br 99 (k 8 17 0x90d6d4d0a73263254a22b309f9e6724e9528a94396a7648e3e315252468ab4444a7a49a4a62a46222768fa5ad16488fac4d1166af11f9c9f632276ad1f4c522a9ea2296a76d190c7454a3a40912488909673b589253148918a31676a92869b8932ce76b18888caacbf1565fceda2a50a94f4894962229d158c86d23254a948923a3ac8d156884a95a92acc6d2248ec8d92c30ad14a4895ec5548a95a512a88aac467215a48c45392bd620b3578fa92c859345) (br 87 (br 140 (k 7 16 0x14ea92d51511555c7b5366a92a7a5551155e72998bf444b92a4c9598b35552616b5355d6355d3c5fd5b16ebca2f7339b46998b9324bf498934193d16a87193212543dafd6620c9355cec24216bb5acc544aa94b35085fc55a217eb364b0c5658125c852fe5a604855a8974fd1f2ce7210b3d2c5531d) (k 8 16 0x12e369469fa4659c74aca6e58c545a9622458a12579244852d49295a79508204f7392d46d52c53c8c9716ab345572172599869288325d8b3d0f24aab4919dcb154c44518a39684f6731d4b67e5285fa7b1d53e4626b4f4745894b5e69f398ab445cac26295a26b232ce4a2471d68a5ac9143648309a4c924485186a917e995086496e34922a132854932a14a89cde464a73616289194a9fc749fa6a5ce734f5649fcec4e63ab1ab2a7d6da230c95272c55e4d18f848e863258a25ef2324a95996b4f0c52b552649a33b10ade981ba96b1d0a76296e584411659232522889620b2c92c5793ed167a2b2b8a9a9aa729ed3c31552aca7264d164b21)) (k 7 16 0x6194aa9051912204456b48e8568fa96a99eb0ab38897eb9159aaa84b12ea58888942b329cab2dc9c9a63a0a554c74a1398a303f88a3e5088f49accab5c8ab91eb3294acc55871923a3c96248b240a52cd4264b0e3321))))
(br 99 (br 138 (k 7 16 0x1193042bd7ea5a5a8c8de4696a6189cafc5fcdc5fcb42bd3258c64319328d3384e57e5596aaf444d13a94b1a32d488bf2c51995cc44e4b12452b9895b450b1989529095a5244ca92bf2933709d5fcb5a31d) (br 144 (k 8 21 0x15f2ad2d2bea6957231a254a9464a72568e288acc29e1a68b045983c9330d0d33d12f25254d16488692a68b252d3a892d641961a2c92a699c854acccb26d5a1935f464972fcfa19c752b58343a56156c125d3f4885ab046488e9696a55a2260acd862fc5596a4b8965fcac2ac979696a91122ad52cec5fa96919565a86090ebf25c60932ab2d67248cb54b6564b49cc8c972d5222452b5884e96b390a54ca5a61cacb18c8578d258c347d47d2d1a24a9628513324d369d09986ad48691e6892a911692353a489825ab0d9331123609625a92357d7e4465a6a41cd5e8fa97312634926259c9448d5e61ab593450851e5626893124cb325ca4a1a4ada5925a8c92d4ab674b4a731132c446beb39399fd26465246529264a625fb465b1d) (k 6 11 0xad48a94af286136ab91a5a5ac7426d5646835a256a2d5624ccc455911224c5488eac12624c65a8e896c7646d123a2c55ea2845a8659d2d1d122952c52f98b244d8b1988af1f5925694b19))) (br 141 (k 7 16 0x262b92a456c651115e5a8f296a462d5390ab4dcc5714dc689424394e4b96a9ba46af2cd060af96a0d23258b714f9c9a2af3a8b908796cc45592f392d5371564b9425aa669b94629d3791abd2226286a6c28b2590859c84b14f66296898a429b2ce1a09a9fc850d50abd92c1) (br 96 (br 144 (k 8 16 0x30c578fe8328d3925c3ca724ca445188544434872ac8f2af4188b2bcb2264419e6e23a852d439db52af1974fe766956457d1419d4328cb34cd5f319ca56bf2963aae2959222d298a934b5c461ce4918694b38ad45b9565f93d56d43296a6a873126345a3883618c556531b8862abcc33a8519a4629e492a7ac32652255d3326651b0e572d28a9898628a989165998747338b1abca7a8b3f5fd4e4b899488a4cc4c39ca57231226194b2ba54af6a4a4aa14f449545a59429e90ad29f454943a596f0d2feb5a86cc9223d8ce5b87d8bdbd5e12550abc579f452cfb3d436ae1363e906429522a542af2763f91757acc50a569ea1ac32fe662fd2b194a5cf49d98648c367e1a53115e7d24448a852ec9) (k 7 12 0x58c752e5130eb11147a59565851150c92a874796a6f310b8a8e929032d4de6268a4499a222864bcb53398cac5790a29288cc56a28aaf15eb95f8516933115e5cafd912c5754be6e1495857134696c8cc49ad665a5164739)) (k 7 13 0x15124497a6e2e49151e9696cc4a92be2bd0664551a68b2ab861d45313a8c34c6e228d6f55c974ce560d2a11c481143132642d2e55a2e4a92c6731913391a9630d138692352d5a52e620d2ac9629cabca52e23aa5658a733104bd4d50d1cea2865656a72c38cc842473f4dd5752e9248cb930d37c292d5a5371234b2be6311))))))
(br 135
(br 105
(br 136
(k 7 12 0x16966529112a92528c88f1e52154cec9eaeea9a8e574c12a677590ab9eac2928ad4653d9dada4eec657539454a92ceb2af0894a45197f6d628c52b523aa91754c62b2e56aad2b92852ad6332713b9faee496d291885574592052150843b151929c51ab552284894f582c317e2a6aab098a18aa99ea4a2c6331d)
(br 140 (br 97 (k 6 12 0x8731c4a889d1d574dd53226a9d35427b0f21ed9a42952a5099aa76b22c89aac94cad431514e5683c96b152149d5a452cb416aa42c8875493ecd50a242848f2b4f633512c9) (br 139 (k 5 8 0x3348919a54a9412c3f9ecab0f6879dacd3319b2b) (k 8 21 0x11d04ad3f3717e57962c3aae7713ea766853b354a29b5b4ae4e272bfd6d6b2d66b8e95753113ad91644d565ac855a50e2e6b2dac8b4b667470a149c0f1dd7e4591e0ce9eaae9c88f475998e49cb32fcc7bb84496d1b15e2857e7b18e5294e8b0854f4f6b3438af19cc715e4494a5a97e5094e22d66870d8668ee4193710a9ea1d665684eabd8e19aa154493c8539204895f9ec4e49cbf31c2649d579522704c9028f5796a5f94e22d66871983da7e56b24b50ce26e1fed29e9ec8b43acc568a5135520f645accaf58b1c0bcf650a66bf1f85095e5a962bf31c0bcf6abacca7258528e6a12d4a72b44c87b1cd425393abf31cae15aaf20c8b23cb311e44992c70960b117a6653afcaf2d4c993a6e23d8e873183e90631cb54797e6d0332b4bf579ec2c4bf66a243c9122fcad50952a549858a7b1d44caf295573b))) (br 144 (br 146 (k 6 12 0x17b0cdc4e8ebdaac44d4f515636ad56bdd7ca2ab251e829a9475ce876b15f1722666a6a3362f1b29b2b) (br 134 (k 7 18 0x8990e559225492a5894254454a72af44e7e0a93d8daaf44e9a142af44c5095253a1cab598a1166a9529833b09ea53134ed1d558de49d7c27a45c4d1dafa7c47e862a6764889dcfc6d64982c32b655a36589274a53f5093d49eca2a4b129ecbb8ec769c3bddc94c9e7723) (k 8 20 0x52cec64932288ea40d6c8b0912764993ecd3b97e95e7461a2a9593f534b3305234ad92bcad22bb3b5351d48d2b5492b94e1418329182c9156a920866a65295f8a595934539130f68ba72549273b578a915281246b4a9ac96183daa499489622648d1554aad276ad91619a7723abf4af3a0cd4ca52bf074a94ac9a05d2fcf6af192c3244b10b1308aaa5569642bc696488fabd1d3244eeb2b5244c11269193ecd5099451d1d165152a448a3b2919a99509c4579225894a2bcbf30c349234ae524cb34c927491166a950a5414a8eea6822951d3c942286d2cc8a6aa4c19484148d3f2cca164852b0294a72af091abd529cd1491a529cb0d1db0891aa4549b4b3306f2c5132bc99a2ce722bcb12cd1d1663b95ecd2460f2932bd4a59b143d966ad54813e769fa5a57c8c4a879569ec3ea3a5a99ab36488fa727d4b5833d))) (br 148 (k 8 19 0x628959ea4a4f61a56aa4161a08a29692d2cb22951464aab552610a3565535110d645252b4c2690077499052a2958a568634112a56985527910a5689ed056127b2d45551549c42dac35148710aa5166615499a25a8aa8aacaa4e28912d4a91e5795a2473d59c91c4d8a494c5274a92bd9266a44254c954852a2aa9388c9a88ad48a642269da568727d8615ac3579551eca79153babd9a224ad5984968a96c4c2fa1c8da562479717c934aec2cd6494aa1045567664a9b5d1cab89a2e44e7696853d423891262a7b274e52208acca1aa1529252769596153c43a252b898f211655a568729d46a16184966a22843a36174ac2d47d52a11614d5428913544cf59ac1) (k 7 15 0x2a7031330c2a5428fc951514262a6b2d23e61a7666ce447d2d929254ee728ad649cd445a93b5b6ba4ee724f4b55d5453342b5624fe7a66ce63a15ecd3051f2ae8fd149196660ce64a59d1302a52acd2bc9131682a2cf43351d516c2a10cda0c965a27a9ccb5250892ce730dac862ce5254b6a2c9)))))
(br 97
(br 102 (k 8 15 0x9529d252443da96178b39d89d49d1221c9f95a842a54d5d535948b212b50ca494c7e4a968368cb294b6aa4a67ac11234ae7a2449513b47d3752d2b5092b619493d5ae3a2468fca494d2c94cae4ac919260ce44ec4ec9ac290421c9adab0abf14ebbaae9bcac5fa5725508a5d3cbf4acfa0825f92395a8450de52a254710af4aaa67b2112a2694ea0899aa6399ec9f8b3296674b137a6aa69aa832b15e23ca721e7e4dc3f127575994b3b5089dacc952d41ed6652a84e20af3d8862f94aa13c87123f410ce5993e276672c8675493b167332d946a14485494f3b52d134ac57d3450a245f1634852d4fca0dd539536761ecb79983dced33a5acd9319) (br 99 (k 8 17 0x13d4952d2d29cc3457854c353d9d89fced238fa5b290b347d5a214fa4b49da3e95ab5522acb52545392a4ed5aa91c491868a9244934b52b92c84214f6448b559a6652ca5a9a5bb26bf921476733b12a56cad53191155685932929b08e22551248e7a48e4a2562bd1d9ea5489464a70b39da56ad54c4488a4a2b2c1a433b52d532569dccca9abe9ad0e7ebb88b10b3d156afa767928c88a6a94d2c3e91e95947a1c864614e6b12c8b08b8889a57aac2a6223490a6f1954a246ab20c95a3f218ab4429cb72a49d152ab16ca30d254a34651bc5195279689662732d16e4793a539462a67b114551214eaf1352d15244c45234cd2b928a94848b2bc44946a723e1ac1) (br 90 (k 7 13 0x10d09315a695cce4498d2a912bb093b2fd4b0da60caeaa454b3568ad4752b9e94b49cab91c4424f3944e1a96b24479112ac915697e0b2412fd2b2b491966a91e5432125a9c890ced5344c4b4ad4b2ae7e27652e56a11428b1428125a89444ab2a54a10e9b9173b2ad4b4cd662674b24e99a428b2ac2be41a84b9a6cae2b19) (br 84 (k 8 17 0x10e558f21572d4ed0620ca353b444952925691a53114ed2d215a28912544aaab30ab4ae5a23f294e6762831f8a8aab0a6d15d3d88ae4449730d016a8a850948b13ca791295a2a871e446a8e5264846b03251a3154a50d5b42d2e6821e4894aca388965535450832543642a128649e4699a3210e5bd0d475dcbda8a2f6d1555252b54da1dac16f7b89d4c2b4d143a269eccca6c8cf6454a5304bfaccb5afe2ceae5bc4ca6a234314e93aeea3c8c88afe1f96eab86caba86918ac46542234792848356923689ec59a86536464ba589e9667b16e17cb33dc4c536429ca222947b68a7b4348d16192c546441b442e87b2450ead10e9512a569e417cb348d5a4aa3452d132434d3d833e9d934457f55c998fd43599214450d6092791a86760d62f88aa1c5e8ca8448cd64590e9506b47d0e13a0d56af) (br 81 (k 7 16 0x256b294916a12964a917190899acbf8a8b5a7f133dac6a988997f15a5915a194a91b44ab226918892bc3384f5b90ea1142a7a588f29c44d0d53d2394a3e52e42a159557142af446d612944c7c94c4444a345c8b98a9113095f65c6721d5722c43dde9693a86562bc2242f1fe86a591f4b51195a1d56c1) (br 78 (k 7 11 0x1152152525229e464e496ca62a52b4490a7e968d19da671907b5994a3462a1ecab91c448c8674eda2a18d13da04454a568895246ad88a445091348da21ed2356a32c930a0d28d5a64244464c853992849d43294e6aa252448bb4b5649cc844b6522cc4da2c1) (br 96 (k 8 19 0x1272d7330b95d6824ee7224fad1a2a2a5775948b8d5525888a12e45ca72d15cd2b1289f29caf2946627693ca5114e4822150d2dcb92cc8b23414f43ced2b949a288a84948b25ca949e4e5454d5152ed2c8aa3e9689cc953526b15a1aa623f294b676127509568719e5614f2b52c96cec9e4ac99cb5152ed6426a2ca84892572512b4ce5a92b46b226b2511550956d10a6b9a59e495a461a33b4ac7994a1a2bd119285794ad12065b3d24a495121755354186aab295e5422c8a1348a13c89eb0b29435155c925436d221a929722eb0d2eb3550ca6c2252a2a852d24e96c959223e5793549d43294b4a0c56b20a1429576d59d4f561a5a4f2929694c9447d724b6531568c4c5394a1399e83a910af2dd29489f48d295a259929564e245539b089cb44714ae4a21494e159111a8a90ab4d8468a57255088fa9cb32861b21) (k 8 15 0xb09854321048e4a3095aa1889e4104bf2b4c23c93b48e226918a9fa1a55d6622aa6d85793162651ca79189e8f3214b51588a67294e4215429ca046047949c5290b4b90a660f31329625a148b2ae2b190a1d1c6729e461e481214da10691a44ad3d8284512fcc321106912522897e854654a50c8ca5245c4c465295094f4b22691aac12279a5ab490956a52fe2ad104690a7b2764590a89a96b324e53c8e4248c859c88596848d1ead234f22147d344da22c6b1e4869b4509ed22c9))))))))
(br 89 (br 137 (k 8 14 0xcd22d4b2a4b519b2543447e4a8690a21cbf57aae2ad2396a76c123e47ca14b50e10f3b57c6324c9f48d5e152a11647104fd6542c2992652fd3d19254ab56a4f471255791265baa52566c844556e918a7558ab285724b4228bf3b4389d9ec9327c2ae539733b27cf74707b52c8ba392651e7687578a9a7d77167ada96bbc8c5392691aef3b15eaba3e9d8df47152608c15ca4ab766ca49d956a389f15ba9a36a5a9cababebbcec9dd1c9686749add9a08f538f73b21c9f10e4fd1d5f19) (br 145 (k 7 16 0x1434e6433b056942b0a1a2ac846d2d59254a22af0c72d5525096294a940a99ec4539222a0a8d6ab914f3d90d284c59d93e2529ccf56729e57a8d72c12769c9395b5256496123ea95552530492a3ea19493b50c608af4a96238cf642cd) (k 8 18 0x27b2d4342e63a8aa4b3928e8b8af92e8ba8f3b22d1e45d4627e4ea5aa5b356e1755a59a5acef4e1612c4a16682df2ea3a2ecd9696b3bc9917c48af47d3b2e4cd9c97b52e4b1929628e8724d17578b0aeb472de76193515047163ca44a572b194ba79299d85b66f294f52566b044e95288a5a1212c8cea92c54a464c95a826e8727a56a5a429ee768baa6c944429e424a8c74dca7438f68baa44296aa157843926a90a6cf4aba9a768b89bced174391751ad57215b28cc74f10d2850f3b1ed5327c4b49dcf622a0a6a868a5d3d3d94ae58206520d0e9301b2df36224b1304b73195729c2e50eb749d7cab94f0dc732bd4e4e5294b8812c58e4a56f530612829fb245ee82a910ea12c6326085556319306728e977284c194854c6495286433b25290c5d9b1b))) (br 137 (br 85 (k 8 18 0x21c94d5c854845ad615fd579484f90cec43cb48fa5a909572973b4b4854849e0a521e968aa5a772429694a8545adc585854362a24781495274b51522a928b92869652f1a8f8a142ca42e6536125296a4a9ed658258892b052d2759208b584918aa3ab90b92462aa5de4c91821f459515354b62b29565a257c6893b4722ba759c629824f4c164a1c8a8835f8611cc8564982324c1c39dc8a9a260992b727a92a46c28bf23c9531585b5c9e4252d8149c5cc54c090a8aa4f2d8cabc13c8b5c891a2a4358248ae52520c584b92de52a125494b1450a7a62b2448e5a8e8b18a967284c547e522953facb4423e7768925345422dd234a92760c8762c841eca54556e5c9931957aa48c95a46460a32b920d5eb5) (k 8 20 0x7313c6d45448ca52118a669628c932464549230d246c51213da4643a4e4eab5920f729465155cabc489428aa422b55e5cad447d7355d825a91608b5b9ed5e16ab2a2d4b119288ea15e6b9490e2bcb545a56b70a11a5824296a4b14a284af6099a5a98c55d428fa42232b72e55e5499a7bb5850a3e96a42c12d6ee3028b0c7a36af5cc8da575747ed601adc3f129285826696a631bebe0a95098ac1112b92c4d1466a6334852d43c90612a7920cd63045f1d8c18d823d1cb7458ad3dabd3e2d4b9172af498689ec3f27c9309394d0646a3142142b727d2d6096a06794a9ad3a4e7b0fd5e23253ced29485232dc2ba4e43abc8b2749096ea30b72c6325cad526bf)) (br 141 (k 8 24 0x5153d88a3e50a6a96a1ab923225d724854f4ab34b50a53b866b04a55b850972b73d94e17241942b759cad29d0e4994d19ac12962e29c7715ba799b170ee239277791abc28c58d46b9608a52c41ac874dc9329ae414d72591924f5855c99488946588a348d4347d72771924e4c15c9f4a8a728e9626489ece458b25730d252589928ec9458a0c589322a4915ca542e4ee146918afab2469bd6e9e28f2ea118a5dd57a7aaaa184e4a58b952d39ad6755cb706b29a5c83d595b2b697df88bab763cb97765cb70c691a4a97c1a6e48c7358d972b8a53f94558d3b8fb4458d53a79bf47d5320c939dc655eab14355aee1a25395a52d7d6ba28ab2bea629cb12bd2624ca792629f5b24d56af9182249149a46a1a967616ed12aa92a1a62aac6295a68c4435a873b2ab2d8e99ac7) (k 8 19 0x1115cb04252a190b3449e9645813c9d475dca383e3f88313a9c245725f906773d85b222909ed391394d521a19393364b6b22e2e0489e5723e92a629066b0f24196c7b22d3e49abc24d2d4464e12d2758c5dcf74f24d5e3452d47d118e8b166b1c222a9aef2716eb58f6a19073b638a528d7e5a94328cbf2d57247c689278890a49a4454a424c9a260a944b89731e762433b3ba4a28525a2a4e0591dc2f25572b49524ec44c9296b3ca450ca36292b21a79251828896264b14444b12aa7e51ae4959e85712760ed75b51c638a3a394749f0653d27b3927a5d0ca1d5449ca1d6c93e0d472a8916ad469fcf43167ab3b068ec946392e88a52b1a771f68abc1424eb24485154c9064e92ad10560b8f6b116250c455e2654a0c9a7ac6af13957cec1fc6b57c9d82444434aa9fabca35cafe46ab))))))
(br 105
(br 138 (k 6 12 0x17e61c65212a4c132c21cab8c858cbd4148e4246541548a147d8363182306529089f45d63711278c912b8a527524e61a2656595549122a65258ab539) (br 144 (br 96 (k 6 10 0x12f53d3144c49d4a61a629f0f2914a444d3b49e537116630c91c4cd20aa36d2d2725cfa226651f5221dcaea8662c932a938fa48a9e1f5864ee6339) (br 100 (k 8 16 0x44c9994e26f5b4cca79389994f27318b9c9d374c5262bc93a5259a9a98ce5560f6599269b03d9d42d2aeeeaf8f8872ad7389cec8d853c4d37559138fd7c47ebe9f13f8ea623571d26d279dcbc12a5ad34da15b52e76a6c9cada9b1f3da62c31414cd292a96710941c6a7e352af30c57c4c691f51d4c6921a51d2268e8fa612c22558dc08d291508914c6ca12294c9d1d658c289c61d7c476c2a6aca351371f893bbabe4f195b0a62a49615aecaa69a67723) (br 88 (k 7 16 0x2371d4c51323a4e51952e4e49e6e49cc64754d27248c9d0e4e556998ab8f8ab89cec4fcad8da26244ad47d575f226167134dd3347ebe9f127244ad9d939989434cca49529bcee3b2f29a5589749c612a63a2951926c615692323) (k 8 16 0x2946916ab49e4b8ca43d92f390c52d48314e6295e9fb18c72d4606c6acb0d13186af2529115e4899f7f5689dabcc349e720f69b23c952b44ecd288acc8996661a6691d04a4da44a98a569e44d8cf56ad4a0afa3cabe3aa916658d396195e52c642bca546452936579e42bc755d4f3811f430ca5ae8f20cb4a6908b619363d569291e53e4a4691234ed7e10e431643d629e63a14a3cab461a629f2eb1d2482ca629f5c45999eb8ab42475d6052754692294f2acc756a1636195ebfab49f186578c33b8af4d8c36955a21c9b5ac75521eca54c4b51a45a9e45693e6196aa918a29497b8ca522a1)))) (br 141 (k 7 13 0x151224a92baccb12bcad31d0912a63a57ce4a88ad5491218a892c673270895aad3132a21222896ab1226733113e48a76a8a4e1a662245274f54f2769ecc672c111dae89d967911228ede48fa2672277396089da7a65ce450b0662c913e41ad2569122b552648c953caf4c67319) (k 8 15 0x11267c64911129199f274445551d948c95551d9388ea04a1a48abc9e6212294aa51d88888aa45855298ccd5752e3369093b2662a09424c6222aa64961605418eca5492c423aaaa8652c896327077224ada4a531154d7489aaa9d949293136493b169b3aaf13a08bfa7c91326625240d3635c6d25c6933134abaa6eb4857542915d6ab2914209b5a9a51f28692286ea14349b494928662c993b042c64e9891d45c33c952b4af31e32589552b31d3165327548a5a77112c5414c5221691235594c9d3b4c48360d44284b193a224888ec4519b4848c444452993aa6ba09ec75522d4ad58922246ab27a892924ec920d833f23aa798657ad21ed9244a524896260891306624bccf136489522453164877444c360d4c444cbb5b1ea9a3a8b99f430b52c557246222253f535925ccbf6093f33d4dbe85aac4c98ccee4f39))))
(br 99 (br 138 (k 4 5 0x49d4732cc315e5292251c892458723) (br 141 (k 7 13 0xa92942acb54ecaf548a94cc745a53923aa95596a2f27923aa991923295274489faad2358c449ca433109b54857aa6724496226c8998a4e52c640995596e9148d3626d12629465982a5394d98a59cec9ccc506c10908a2389833b4c5362733b1f63a255221232dd829b0a949a46b357860a6c9149e3ec9) (k 8 17 0x27f3b59b249cac627f3b0a759a876364c7d111c4910c98fb045496a44982305214c59254633270ab234b1464c95496a3258249c93d1cc91933115688c74a5ac73b0f62b5631f581578c92c662528b14463ab3147294912b5528e88d24c8b2acb52a47d2449564883244c960b0e4215624676c32c74f15e9dc745ad43558b530587279fc8c608b52546d09b2b642a9192912245a90644b058608b1ed479dabca7982c3295314746194a8ecbc15e8352c979d94b1f59ccc1565aac6423c92348848d6948a3b214e622cb))) (br 138 (k 7 15 0x3ba7cbf2c465d1d7111b5c99661ce4a948c89a46246a5ad24895a691e499565429c91314a48c8d532124e989276593149e3628eb928e9bb0ca4c9e471918648d2f17261d04a0a6ea5cc6c62521569fa0c4d1bb884fe26978b5c4e67410abca6274b4dc53d27a492794a8323a39412e49948455a6e91ca52230e72c1) (k 8 17 0x266c316628253a6e48d8c45b2586bb8a3d26622ac94b0c4dca761b243257961a4677230b1abd3328d864feef1f0ab1464a4411f531558995ad2e8e52ca4cfd6391979525296a4a9a0947296ab506e248c4595e51952a54c53e2acb713394b0d2229652f4ab7a2c16e4f48e962dd232ace6af0af22cd2a964c4c27d5eaa8b52ac594c51f9c826e629ca4255abd1f6485049ccc5214dabca34894a272286629f16e915c85c9124ca4555163a5890aae8339057cc45bce5214d92150b24cf090adc871fcaf64972b39d850511485569f0bcd0521446e2b1a44b50a9a0ad3550fa4895214eaf2866290b26271b13b9b87d2944da44cf13e488a164b0e462866615e6199e30d224fc8d4619e4fc8c94ae261a44a5986b5a5291b26260af91a229bd8d71555393263727)))))))))))),
(br 111
(br 112 (k 6 9 0x4cd3f1672f4ac9992b24e5267c7527223232564ac5daa6231f2523f97e9e9264dd2b5d8bb21d9f0d) (br 109 (k 5 7 0x4cacc58b1c8d2bc264a52c56662aec59922418e64654926666bf) (br 105 (k 7 11 0x5c966a1c850d4745da8f094449ca422f50d28eaac861227699c850d8c93f4d63a4353f4d52188c7c1031f88a3a25e9099b1f8c9232468e84b20d66a715643aec88a257224719295332b14e9a92f21b395c92b51e324d6230f) (br 145 (k 8 15 0x1724a9dc9d8b635a9c5395e8f2fc9aa2e909394750f3591f2d9394769621298c3d3513b25d8d39ad8b94853d2969ea43292329ca631f95acc4756629c9fa2e9092125ace762d93d2631f4a6567314e5f89ea9d29274c5599ec435668b91f2fd4f29e5793aa33d8b62cc774d451c5d5316eb6486568317e2235b1aca709984a4288962cf4f4a12569cca566a3a2c4a95e4797e6789918d29132cf59a4c52ca72fc691c61242642b08bf488918892915f21144969847111a4f92b612457213d4ce4288a544a61296a8d520a277093adada24d2ab322459ae49aafd62bb) (k 8 22 0x90dd42b266131f46429e125ca330f26a5754aa0a33172229ba3211d2ed4b59c449fc663e2fc2c6b92c4a95d93e2fd21525414d6aa465414a63ab38b859a2f1150444567194c61f3323e2b6b95893a4349f5389cae499284255338ca422771f45c851e533445215cac42e4994c4a12c63f290994e63ea4a7a9985f45d4994a7423294a2290a5c9f294a92bd722e6fe10f4b94a54ae4afada92c513b535298ca228e87a2e5394461e4e95257a9d6629c4aa42b33d85393a23298a5288cbd3d485671f17262c5d06087a62b1a8a7a90a52b34591f2c458a74484792c572bfadaa4b14a74d89ec449913d61622b94642ce225291f43e62b12628fc85772b)))))
(br 132
(br 109
(br 105 (k 8 17 0xa6d04ada8f3114b4e69a2e97b2915e3b8be3f93e17c732f51e23c57dbd5762caba6e8655c9f1575bd47578be4faceb617646a9e9e5eca0a62c6d75398fc8c51d9f15ca327c5f5996fa1ab6a78be97ac294528e9ab315d4e69a890a359d6c495435554d4e6bb232a29ca43318fcec59d5eb7a8e4788d5394f4ee3ea1ccc2668fd35775a447d3723225726498e4f96e55836ae4af3254e11a9932447caf634dabe91ab92f5671308f579762ecb753889abc4f23d6717c98a7251c7d670b) (k 8 17 0x2e6b39f84aafeaea5859cd49fc64b7b38b74669f235ac26d4f4664626b2346566a3a7f5b15745ca3a3c4da9e4714c6b17c51a96b3919835bd5b24e7f432862b77b4d4a1cfd2129ea1d2c4da6a5bd5e472f2cead8bf399190bd8ca6ab353c59a9f5b91cccad95b238a3acf2e28e9facefe4e43b65c4d91e862873f2f859ebc5f35a9e2e49b2cd1e45c51d3d4e48c934cd7f0b2520feadc8e7297a42554a1a5f236155b5a494a5eb3296de2de9cd3446acca599c4c28cb791833c8d7e23517598b3a18b32fc53c5d439985362d7311a2eaba4eafc7720c2feceb9acc2bd67438587b2243d9234d146bd2349d12346a16b308d4c91264a9c2eaba4eafc4aa422eabab98faec9f97e32d4f26a5dd0d19287294862e32d5b2fd4f99a5e5746d2749c8a9946bd294e69b266bf8f88929626c7))
(br 105
(br 143 (br 134 (k 7 15 0x15950429c9351b3ec698e2874146d2f2e33b44881244b9324da44d4331ca5a27411773b3dd6c649131e495488612447b225462b264cee1e63d345c8b92a4936498e5da944ed0225ea5d04a5d451290976b32a25c902cf12d4092953522122bfb249f2eca6a5b0f5568323) (br 144 (k 6 11 0x4b97653ddc28eac94a992a576c2acc296b32acbb4c94e294815752d3344d96687af572cf282aaa4a1f497a7614e4541556ba5065a2829523ccf5eb045f4cd575519d89151e5f31) (br 99 (k 8 20 0x89d7481324a90972ac9f448ea2dc9f3f926950cf9da36830d63da3c44a624999e9b0bed751267acc4499260eb44aa5e898be4191e59e8c33d315688933d66564c924d2b99167ad98247936598ad26cc167e3ca0992224a93255a1ed1e2b4a5324a94d8aea24cf59e1456956ad98215b43ece89598ad2acb33059f7b19252851a247533c7f2bb2f5690b478a34d8ae94a40a24af9127517a5b9fc934adc45652ab386b20d469790b4bd1e33d662a53753) (k 8 18 0x539763aa546b11e35d9c29ccf9d8963592785936a32674b14f2f098a54b987b3ec6a8a2e489598aca5f4525e9128d8d2b25199b0f31b33a98813075a4cd0f6345da62b194644e1ec6d77462ca44d04652fa8ca8353cc848d44816c49cd04679763fa8b613071e14528e44cf93ed8a8a2ee1e9cd0498a837d4670a545613054103ea24755968292ac2a8982dad76f66457d112a8d04a5ab29794753b8951535454c57d0d4ce4bbb286d44a1ea8d0497b1a51a6687d4ecebd)))) (br 133 (k 7 14 0x2fe8795ea720c53ab28f08f43eceacb2d1319a44cb229ccb44d1e21ccd98aa447a2623d528b29e65afeab961544c1446b2ba95b53e96444c1898c92b5472ed0f266569925dcd6ce4c5274b513ae8b8ac2a8a044495331444a3976c1a4acc5c8872551e334a3658951e48715aa3598c891a9130626bd15e678b3c3d7f44c5f2bccf598950cf5692b134791311e898ba44a566e2b49aacf0f12a89aa596c7) (br 103 (k 8 18 0x29d0d51d2123c9084fa6546b30a359d3c0d74f446de4ee5214159a1b4fadac656d6b61d9358d4f10db3dbe464a456acd21a5890ced4baf84d89e5793ebd2cc5388d59c84c7a3c4c90a46a58cd21b1352ede434c794ab7371662ccbd2972131e273316754d214d91653a1a19d4f2b56613643848a6c7d1ad5e5195b6713c632929aacc5e95a4796660b1ca08e2b0c36272f544489328994f264a52ad1e60889c34bd5c95b53c2b6b72f52d6d495132f4a4a4a89a4299121a3a725dae567271224c972106a52f498a429913257956b95984cacd0d4854f0f) (br 93 (k 7 17 0x254a927d4e57d96a1cd53b15290ca409bad9976750e6a9da536f054d7c9f2bd6f9aa773713e5489b90d1c11b5eeb6266de29d5ea7a56ce1fd4fa58bd32d4f66a422544aca45eb35219b8548f250e429b1aca7242a1ace8f2303ed394e9b890aab4f5bd3765ad62a4bd20e37332425689152d214d8549326093f2152d664cccd2532152d97270cb5e96786a6a2ceb329d0e2f59a2a34332e430f) (k 8 16 0x4d52131c830912acafa395a649120a7c8e92474c465a3d520c18da6291cd53e2673520c9f574cab4ea6d4c55996adabb0f59852d8259a46978ab8796727d138dd1e420d698c6ea286a9c3793652d265997a6394b4ee6a2825c92244c34bd4d6464d4c799a424c4b34865e13e57a5ec713665cd5218d8acc351115b88cd6261125c97a57a6a90c8d2f21a9aa23133f8246473506d15caf91c3491c852f1315493e90c6d4f29)))))
(br 93
(br 145
(br 144 (k 7 15 0x11b16f4da6f430ce8d81fcea58a6d37a1a648da873b1434d96653af4a1ab2a08b4e3579286b0dd5595061a21ace99a7f1a6aa1374396a6a53e8b29166a797e94d944b565a7a6e2fccb53d375d6324def64de4e9accc5bd3f51d335d6322bd339aa4ecf) (br 134 (k 7 14 0x10f28c2fe4e4da32992965199ac9146a918d65afe5b9478da8650d6b2def613644966652f44f519272dd3587ac44a99a26ccb47d435ed0f589c48c9475550fa195bb5d042098d5a465d0c254ad4c97f27308999897b5a50f3889552d0f4c4a354d84ba8a1d6d6232ca753e960cb4f9375b5197e26ca7136bf52d9fa38b750e3e91) (br 139 (k 8 22 0x50d3753c0ff7f2fcaf53d0f589432fc9f2bd4f9494f59d3b5b17f4fed259d31d88b63faf6cfa1fb52c616294dd54badeacb399a4c4b350c57a1f67ade845d4cdbfa1ea797f97286b393753e538d27e9ba9eb38bf63c4ee4f7f43c4a58d2464e8cd3eb783286a79774eca4d8d4b53d0fadde4236b1ad8cbb387f43d9aa5dbc50cf2b189ddd5833356724ebf6bd8f2bd4f2830fadd94b5b262ccbf27d464d57f3392727f19658cd28e6ecf0bfba9194d4a92cccbb38a99bccc5fd6b20d365d63259d4b1e4b154a871f) (br 154 (k 7 13 0x12abd534cf2665b6529d96d6648b6790b19a834ccaf5eac458a863116d236a1af562513323d97a539846452a549c46597ea1982a585ea93671adc167555c8a4420d495eaca9da522cd9f312b69ca8741) (br 94 (k 8 20 0x1338f8c158559a18cd98a97532a6988a7208565650677262bca2ca5ab2519123c92746562b328650d3785a4e8cedcb489ba2d275d6a7ad17fb4b62c68b18797560d4b48a67a314332ad246a828ca4f99143ba94366a9650ebb8f127465622c4f23349d18531448b1548aedd58352d23850b1aba958f95d50e6e146b158458a9651a453623341304b128d6628d4f7b2d251b1a87a662dca94c54342ebb6708b0f527589222cca760899c64b749e833f085acd3127f43588a6aeac8ac54b654a251d33a0ac24c54310b2546b4dd9ca352d2214635a62a724e85acd8349) (k 7 13 0xcf92e8de14af4cc5197e5356d07a3cab49dc2acca395e9988791694dd55952c2352eb995aa3cfc4d91b6759a5442d4322298a6d675d28ea18b124e5799e9fa8e5b14fada7e85a8c32e4e5f56d2b63246ccd4559d2498a2251c96b04712451152e7e2b2518caa5adb3f444f24fc43e7e9d5889fa76ba25a4eb04914453115a4693ea3222bc9e496aba4eac692a9))))))
(br 133
(br 99 (k 7 13 0x9533c4aab266946244f21464992a892945f588b1254a354b2c24cfe324912f99e9b28612ea324c734a9430ba94ea6a1a54be1c479324914dc7c4a84995449275622c5613c8b3cfcbfc3c4ac7d5264acc28d4a50c4328c933d8b1989662768ba9592bf) (br 94 (k 6 13 0x2c46ba4ec1196599368f9ae15a4a92eb135c79224c12edac304a2cc4b3a991b49e929fd1c9ba9e5985729f494cece52533a58c166cd44894628d82549aeb7) (k 8 17 0x1330bf60a23431646691a56a9b310ab4a54d489f4448833789613b495299220e6a14d529929acc452e6a2354a64d0c518449a8ba6494a7d14b1f35d2a19e4d9ae91224c907b21d7e4d9066ba54b228699cd4d71737d12e60b24c71717e3b9064d95359e6e2fc46d335f94e8326e2e6ba2c175a1a0c594a898a0d5a4c49fa6a4d146ad275961464d51491574ad275360c15190f315397b52c2c7164d89b28ca74c9073f8f9aea91629891f5251722294a3f3f2da327076f17347f264b525b5949496866584e8a4a51123e5b583b7d145b68b8d5ed271b83050f6718288d654b0c2889e451e9e67ac4b3a7e8bafcd7999110572967e5264e6f2524a67ec793c2148358a223c932cf2fc29532ba9068bc7d4625c88acea312aaedd55952c2b52d549724c87d60a1c45cc29aa22792fea19968ba6ab135e1eb3)))
(br 141
(br 107 (k 3 6 0x489624495b60af517) (br 95 (k 7 13 0x3350d1434c66a3258e3355d90a1a5f191639168692a31d0d6490d27d72435174c9ec4cc9328d3e276421cd332a2958b9512151f868436864192691484b928cee4444994691126b163932a52661c53e458a1a6658cd5191fe421c47f49e2ec1) (br 101 (k 8 25 0x50d6eac9920c998aab5f20c575266a8ba2351222750af90687cd517445124d53b2f95b52ac420d125292e9d2765fe4e8ba7e56e1fb5058aa35f2b687a0c579a9538beac263519aa9a54e2fa10974ed4d3f8de56e1f970a5588b3d7d222aa86cd54da89538b8cd50d5b88e342873114b378b95932676a6e0c56ebe20d5f5367e878a4cfd975dd5f50e76889352ff3b8bde448a6257ed250c87cd6a2889538bdbc435559da964d67eb3ab2a1866cc56750ea6a6a2e88849e7f3543ca9a4f17536b7651679da9a8b85d242919accc3c87a289212a4be2274a3299231ca945d4d486aa1945f12297929693266329) (br 143 (k 6 12 0x50ca34cc3348d4a9365c93fa3a53210895693a99a42a90c15bab2a392194af4548cd64931295621069551d29445124c511244b156b1c9fab616248aa33ba6a72294b2aaaa1cfe430d) (k 8 21 0x1e5469558c930be378a39fab449dbc5dd3ba1ac6568874722e45ea245d519495331e8e1219aa2257e775115e63d1e6e62caf58cafa7e57cdeb64850d2a57283066cd511ada520659fca42466a88a9b5b2fa8e27c860d24c90e7f17c549bc43495488953fa7d120bd484c731a7617c87430be578fe830fe37a8d2e60c51a426515b51cfe235283f946890879aa9a9d97ca514b479ba6c5266a4c65251a8e26a5e9ae66b184ce6a8898c94a1a98aea99a542f666cd20d4b0de87a8d63ad955060a4239ac625cce6a58e8f674a50ddd95322e5e952ddccca31475bd789f43d3f2b21f531b3ccc431367320c9099b6328f4628ca39354ed4799ac68794767cb95f2433320ca3c59531455650f5d6a621a9666d6c8326a9da52a3bf84cf4eafb369daa6a6a5367b9866a0d4729aa3ccc99a8e6ea7)))))
(br 101 (k 8 16 0x4d49f8d7afa9e35d9e5fc9c94a32989ae90894dd52117f4b2eb5b35e4f4314a2e9922ce6aa18a4963aa9675117551ac659d6d2950e4f3b286a599e32652b793b2975327e94a96ad9af4393cdc52d665f99a6397a4c6424866a26b19287272a4c98b9af33296afa7e939732cc98a9eaab0659ceea225a9399aacceeb64ed5f60d4b564d759d3f276aca9a92a82486226bd446bde4889ae90dbc9ca7e92d9535a194128717296accd56735e670f) (br 107 (k 0 0 0x0) (br 135 (k 7 11 0x15b51c68d2a5c94e4fc4192a2fb1ee6564c92dc5b9934da9c7c9face5c9174d4a353ccc0a7535cc6b8fa66add2c32632bdaa293a8e9a9194d488a82b3a2e9aa8cb3a4e9aa2e7b99acc45d062555147c8fdfca3a3eacd6c8fae67645d474d43175951c824d50651ca54cced6743) (br 139 (k 7 13 0x54acd630c7ada3e534a5dd6a225b31575522831fbda4ea50a996375a8ad693974265758caf69395d336a2c914da896758eb73518d4a9065c866c7ca35384a98f1f5f9195995523e47d661eca35397f75336b632464dd452a6b9d1929ae25a764c5f84759a6f6bb3ccca8aca594fea7a3e64a6a18ebf121a88eab3accbaa6aa8a423aa0e6743) (k 8 19 0x18ebf51d6d531255f8a999e5fa8cc7adacc1dcbf33d2951894a7ccfa9cdc2f966435215fd0c51aa6a1898d7452ab3530e2c897258922b0c345298267b0a98c86ea27e93ac6a3182ba99f5324263ab2a3993431582867786d8d7b2cc56585326a28ca86566de5bae2bdb1c668cf3056f56eb3531829899e5992e2cd59b798f2121a6389b2357a5995228d6e29b6b4e6333f41886a43192a5431524f893c854559a8747048e34cd86b2426d6654a953258ca918c9f5cc90d0d6714a64d4c67ab6c7afc7c29f2152d353dab6518b331d215fad60b3a3d26869b8aca83212a2b5a4aa0cfc92921254bda0d4d4d141908cf9fc463f33))))))))
(br 133
(br 99
(br 89 (k 7 13 0x266b108fc4ceb470af33cd0c7e26ba8c12a5463057e25aaac4ceb391964b450d0e39b6e9dc7eb22a6a3a866d4cd8bb3895084d1306ea4954d5747d275630f2269390e4b852533224f327184975887522552ad14a4d92e4a8c5a67672fa96c4cea1ccad1f5621d526c9) (br 101 (k 7 14 0xa92c425d63b7abe1eca55f93750d679f95b2fd3f25ca5cd87b25ca5c68732a52744efe0fa4eac4a3146bf44eaa91022662a18b2a966ab2898cd274bd5fce454c37a8d339f8972944b9bede17c319febe2c57ead27628d7134493baace2a6b212651a259a27e4eebebaa66891465b926a511e3b97d630f) (k 8 15 0x2b56266c7ca395b1322699a5426e35ab52514a35a563e2cf255244d2544ad0d1e2246794aad34626a314344d224a93a1f48760962274c151afc08ea38f81489aa32557e479ec4a895525461831f28caf33c8f899cc2c43a992958f82563e898990f1d5134781c556948f6913257e9307f17c56abe2628c5299256c4d1e24cad2ac9d2c57e8b2724e5523c8e2409114c4cd17a674481c537668f24a94689aa4d13a87324aa319f13126bf4884eaa55a23e4a9465fcc5691465b95f3f0ea972942fcafa18e67f24d929b)))
(br 102 (k 7 15 0xb930494b24ab13558abaa8ac227ea9b2c9b136af2ae8650ece096a9ccb555473f13f5391159535659570f4ce6209d5bb2c8722c9b136af2acb204195d5b63d4ea326e3ea935c4a5252c689a873557492a5371419314a55d3a9314d481306721624ca9c892e42648198962cb879aebd1022c48126731568a72fc5f9469b648cb50cab879af17) (br 96 (k 8 20 0x51a544eb44bd1065fa2612ea723c32afcbd2ba47d43548a7255434ba0d4649868afd5622e4c5a2bf2cd8cb197e671724aa26688d12f522750a951a364fd1712a7311622e4e578f48548dfcb309511eb3c4c9325d16162899d4835397e344a9558aba7e9999caf25c1bcbf99a7e9395e5929658933899d5674717a52cbf17ab6997221e8636e2a6ab2d14fd3508927546b39689ac4d752fe33391265595959d4b599192e525075329398cd3d4624ab3255622c45992e57926952f8a7a6a96acd6756cd1358b1565251174b90a54ade9cd3d062b2baa9643946b32a498a32bd26296b44a5c5c25d663d90e3592651d9d1e12d22b2eb358c932ac5f1a26b117baab283a18a6a5ab32f4d18fc3c2c49596afaae8fa1f66a0e659cb4be974ae9f62e2548992b2d5f552c909d21e93acea629cb38b92d2cda234526d7) (br 81 (k 8 17 0x91324b1136cf226b90aea0eaa555914b479274b99c88f878a564b444667256a1ebd0ea878ad214a5234a76485ea05115c8794b50f14e5cd545cdc4c968acc52a5411ea72cc756496e2c464b13312f22dd125e5b5624ea949b4204ea588765a14e49b2555093bc912949620ecb73a122688c92acb7ae9b4b1c68689632d2aa15162651e519a6afa3442e37968502988cb2dd624c5a32d059a4652a05a1644b13465b8d21eaa9937d2691f4648f0699fa2e4db2424c913691255c914bb2c65912b35681549153b24ad2ac5387559add1a2fa8ca6a47a9cab2dd7aa9) (br 78 (k 6 11 0x951a28ba6c6896e9317e6b9394cd5543da2b315944d96578ab0a51a96647b2d6244cb15b90e5e9aea9) (br 75 (k 4 11 0xa1c5cb303a94eb323d1f4a97a2f56243aa4d7) (br 72 (k 7 12 0x2266bb1a44cd71e8d7be8d7a68c698529968cf1d4d74a4fad111e22d7e6b8612c4cf41a7e17e898f539234d74daf46ba8619e8b4190a5956f49c854dc5c6594e56c412955e9992d64436b24ad4a90e589aea9) (k 8 18 0xdb1321d4b2c459d5c162735994e55ccc5396e55c6c889a250c499343d2f56224c58acece25696166932acf22f50f0f35c2dcd7548a5254d7688d13244c95a33cf227d2c4c906439ac36892a2a664cec22e62268c4c9513249afcd759858c9c791623cd2d391664a9ae730956897a8b96c23479254bf5c9326d1665ea73450ea5392a589aea94d9311eca533d56af09545d3617252b447b4984aa6ca72dc4a97a58a26cb1964397a98962ab35d527f14a6b889ae49935d664a86bace2e558b9344578b99995959e1f2d0f22c4754a65a3d07758a5244e742cd6243df45661f5d12a439b443a34d754a141ae952144aa94c96889fb24cf2f5323449f94b473250f5885395a46b2489962b7262bd35d528b))))))))
(br 101
(br 103 (k 0 0 0x0) (br 148 (k 7 15 0x989212f646b10a2398f6b913935d7a4c66a8ba244849accd3f91a5e48e264ccad24d21939553359d5b4ad2f6366baa48695a8d97a91152448cd498a999a5e4bc953352135e4e19a3ca42a98ba5c132790f456cb458d54d754a74548ad0a958a82cd2ad1298844aa52e599aea32ea99a7612e93da5914c453531afafe5fd5636286b7c45534ce2e15c412ce26c7) (k 8 15 0x64cc51914aaaa1e5990f5562f0d1666ba746baf44652545d1246cbecd24e89a3645d5a26b234189f14e5597321aa8bd14f1787a724b4ad2f496acc8793e5451156a72aaa742cc954b93e254cd44d4e7514e899fc888b353a24524d144d113a9214c9569307f4c51746d0649d4344d1b04d1959a4ed54aae353e4889acb4cd246c1a74bd8792d5f56d64ac5526bccc43d563a90e155111c47f10290a22a921eaa9559cb44914e893a7c50e4ead2775558d2f131a194659ac649925adc3c55493988cd2a51252c6c59a329692744d1baa8b34c51b4fec655519167354fd6787ccd62c7)))
(br 141
(br 77 (k 7 17 0x66947312b6a1a5cd70a366a24a505eaa614562af9185fc8d5356cd79f8f652829e46af50cd74b9124993a27eb12a64dd19554bf50e472166d1cc70b14c4bd539ae2742fac4275a254a9c4fc945ecc4d744d5e27eb14445892644cc521668a917a8927e989129363ca414eb128d7a435922a4a510d2f5524ba2441926898ad294bd2fca67f1124b94a9d639ae07144992c743498c859b1f) (k 8 14 0x4369aa72649d1a25f98e90ccc5f98f1f0f64498e90ca4182b11629d41860a7460ac57e152d1484b1899132fe52224b112a5c9625eaa4569729718e9d334535a25cb063e6b8b126423333aa8fa98a3ec153aac2a4af539ae2c45c95a4e963131396099a66c98c3d5f4bd5248e6e5252189a9c8c8c14e8fe49afcd7998af4fcaaa4aa70fe4eafc3da431335e524c443a5ca53042b264a9cab5497e554c9608d1274bf63cec909a3110bf6399a90ca468b5e3ea3))
(br 107 (k 0 0 0x0) (br 145 (br 89 (k 8 13 0x4d49aa424a97268ca48c9554d93e46893d6d4b22c8d0ea9493e56a6d32295a2cf11a3d89498d4326da29d26a458cf22e32a729a4ca76408d14c47948453ab6a3948c916e4199287d1d6259d2f56c27e97a8c9553962c914eb9998324835396256a8c68ccc4ca770f8faa4458f64096e8c8a4cec465279fa1f4d2f5624b4471474e8dab697a9cc642554e909624eaa456c954e96327998a325d0f27f3b14687add434663ec1) (k 8 16 0x1ec8b57ca51f296cf0ada76bdaa49d97a8bcd49fc654e24457a744ca4d7e2a42cf3b56d4b1befea7a7ea713abf0d62d9165894e3dabe5208be243ba5af645d3f5ecf65ee76a922ea993b4e67f190bd346763d8d6b7182bf8f82ab043357e56c647f18256c9c8d1195395aaf67a8c28eb12755e5b8a3abd4e2fed3ab693856b59274365ea5abd9e8f857ca5790569065eac4894459e33c9d2c55f5b47d4614ba3abc45cd12f468a233f8fa8d529b)) (br 137 (br 103 (k 7 14 0x43443c994fa1aab2d6344f6a58294fabca1ad155abc498f68c94e4695b52c7b2353268acc5fda70ad6b1a2cea1a8b9672f2d23fa4248c9c45d2256d2d5e9b086ab4bd29d6244841b44a72b44890656a6d5ea315a46a3247846d6d660d646b452626a4e94ad12c43fa2429c9c58acd19558ad2ce761410f48d5e95656a444e93e49d1f48b4536c713e6895663a3212696b464e344a74652747d46c1) (br 148 (k 6 13 0x54b458114e4d9561a290a4cab579114859a4e9ec5b849ed2adaad7b4ec8b156932d29b6399a89192588a5d1d892b5522b43595a9329d5eb3) (k 8 15 0x1664855666c3c465664dabc5384fa2e4b5a2ab1178cada9a9194d4a951a9d8217e4794e9d2b54a18248a8268a8e9a0a963982ab1a26697aa7449191548d25aa924e1469cc65276095e3048d4c9529d0ab13ea76098e895984455263d24a3b4430489558ab1eebe0c244b04d1a6cd42ce8f2149ccc2a48514e54b05564d9272321cd3b5bb1d4b26c4eaa5662aa47c9ca929ccd0a755b0460a8c56a941ce32939160e71921f276392731d4654ace66b11665596e9da66485534b54d938a6cee1e24c559369d8a918527ada244494451cb74ed5b4497c2249d559264da9424f43ad91a5496e2a4b7558a9234a0a9ab79d889275752b4c94dacd8e17e5894eab1465b172539ac2e4a7559cc8b9ec831a29318ea58a987a66504a94464eb360851926893059b1f))) (k 7 14 0x2f6978cf2a69650d569dcd453d16506b69dcfc9d89ca8319544a9ad85465e88d6d4bb3d4c97a96adaaa24c7b50c589a260952ab4ec97d6d4ba492f33eaad6d4ba984e926a7d1d4355643272b6a1943554bf56d0656d4387854b1caf56856d3a53b053e56d4327d93172762c539326329389dd4cd14fd2145d5229aa91554349d831f))))))))))
(br 105
(br 109
(k 7 12 0x2724293a8f13aa713a9cacc9da9e2e53122499489114ec9aa774d2229dacd319c8a723d3b1f1122e4bd3144fa3e5793ab39c82050aae91f9cace8b131662cd5b47e732303ca8481265662ce8e3da524d66213f572bb434fd3706b10ca7c38d25da334f4ce4629c8cd3c3794e4cace2721)
(br 134
(br 62 (k 5 10 0x1272728fa454111f1315052abb6691f3690f47d22c94645097721) (br 160 (k 7 13 0xc5ad97612264c4d593363f394c466c6423f6723b592467351067cf5514a494c4c1859e9fc7ca8a52452a2949765323e2aa7a4894aa75c8b94653d545291671f11f30aba66a9d43211469799a898b8abf1f23ec54f5924e46496667c4ca1c8e529891f4a6432d) (k 8 16 0x2a32d1715cce50f4c48f99e5dc8487a4685c6466a5a87b24224a527e7266843c455213f392a4cd508cd98931444cd0cd8598a8fa4454ce5924e4b5d445c93f85a3ecd8c885a5e91a7b4915212f6164522b88e3295444ed6b85a47311319fa369ba5697a3ea7c6440a524e4b8ca522a8ae65a2846794a81244cd16644aa49ecc45499b1987844d8a4ed239e9234be524fcb38faa49ea528fa54a523e9e8aa22643b3b3d54451c7d5281111a8923948a58fa4427e98aa5694e67a67aa2294cf4fd5353d2f8f92394a8642a729ebc85daa429d53514a491908c533c5497694c9d232d70b8c8cd18b5d1315ae168ca532d0bb4a64f390bb566b68ca7b0f64923121629215da5267c9e228b)))
(br 133
(br 136 (k 7 12 0xaf54e66b32de67d2428f134dc54b2e66c726a66a62183592a53d2bb13336672b0aba1ca35491663843b2caca7a66cad3799cfc2bd4eb59169a98e27aab99b2b2aeb799f132573799ce43e8a49479aa571352e6644d2b9299b2709bace87524a3538fb1b) (br 140 (k 8 16 0x4c5812c29896729d374ad1360ccc2628eccd837517a4ed3395a935126a999314ce56a8b34565753365698a762d6a753e6a6392b2f4c7525356249aa936149667451514a89dba8ba26a988a6a7439462a5352f59a175518a3ce983d3aaeb35ad372f6336af2b0bd5493a66b2e673f0a99f97a63a669a93322d9a0cfa7cd52b89ce44c481958a92cd8244e6a12a66cad13314b32ceac99a51a26a90eac1b2451a2666ae6d612a4399b3f0a9608e2255673354598b2b2b257494c98e4fccd16b55d67674dc66aa32b44e6630460accc792cb45390618aa4a9d5265853aa63e5e98f1b) (k 8 17 0x12b11395a3f354fc8fb1ca921e4d5494ad139992596acc9aa5ac511f5490227b0f4cd66a725a928f210e66a26cacb49accd520c3252657ab914b27eb795e37abf6b5742958248a6533968a5a26b331ca4aba63c767252430692b3928a58a266ce66ac912b31e5a2a8c79c9226690f49ca2a1e9ca4e25549998b23185ba54cd314da29cb740cac96a8a51a724ad3f999394ad254d61eb316647a6e4963ec716647afa1a489265421eaf58224ca52641b4a59697abe87a50a1ca314ecd17552c51d4451935654f54e2b91f4ad3566851a655f4998ac954cc423e57abea952525538bd272b3098cad49ac92b498cd5a5674fe6a33646a9139c695a8e99ac9998b311332e6aa4ccc59a268b2929993847e7ea92ccc722ca8cce5b29)))
(br 136
(br 141 (k 7 13 0x2264195a65a7c898c52995a65b1c22453509724852f62a3e15a9eb149d89996a91835690e2a5726f0d25c9422753d565131229189d60942cd0e24098252c853e11a4e8da2746d608b944a1c6092e91c851312350a6257d298fb344da26a354a9c6094219ac92853e7d) (br 135 (k 7 17 0x304910c9668f229d0e51a7c14253996cd28d3d4fcd419ea12e42e451aea6a3490244a9e72284cb29cc2368a749c5393ec52ed821832f28c794eacc928f222cc529d4248973211336792b62925304c5325668f996c70632ad2f1668728ccd99891c8499ad6ad9768728d4ea9) (k 8 15 0x4fa5f4933c5251965a6f3f1374fe7a5768e2cccb99b4e0d257a9cb32e5336798732d374ce532109ea7f2b52d4e2e682928bb0c1599524f98e5f0bb4ad2fb18dc9592cc19578b06b60e86479477799c7c15eb7abf69548b4a8264a8f3552457ccfaecad8215a64a7ca9668539735d1429490261604cd14ea990867b0447ab657a3ea9334304b35feee2cd9e4a6d291c86962cccf31c6099e91c868a19e8fa9d4114e94a2c2ad2933c819a9354bd1619f6755d5d47d66294c133d8e304af2cd1f33e4227b574dcaf33e57339cc4c5da4224255b1459b3d29459310af2ed666793e63d249799b5314952e2665ab68fcd432cb9669494e6272b0cf294c589a9259923658b35cc866644ccb32447c8b89a973554d3f52444d82b4aa29ccac47e269f0c94fb3447672a497321a08b31429d242bb47e4b27)))
(br 140 (br 135 (k 8 17 0x28c46d9a43a9d4332c112c12752a12d5d99f594384eea71f33d4612d496b75332d739789d1b52db8a2654ca9cbeceb30a351c2673b8fb3465afea1cbe7e2cd4fb3aa4ac94366a5e47ea6b8897acc8f44ecebd11349672a290a24ccf3153f609924cd52c711f33d2a3c91f33d9a33e2649c732b6852ceacd453923e99a725eb36824e4852a4cd97cac8d956a99139d88da56a72ccab17789996a799b3b2f495956939982f4ab4ed82a0ccd76266a0acb134bd8a26645a4a53a5f393344cd418998a53b045e96653ae59e334a3272a1d3ca1a73335063f3527696aa68d8c14fd8d2f52d628599825cd1d7644c89d1d9e0999dde54f2c6a7cd4be99b418f852b04b92a497cb6a321) (k 7 15 0x33d290cd2a43359f610a167e049d89567b049da0466a8b419a860cd57a30541a494195ccc4ad4e18ec162a531b28251e56257414be6694c9ca795e26491af52d628938c29c89f66d1d9e53c6094a4ad9f475649c99b414ee6721)) (br 135 (br 144 (k 7 15 0x11f509a44e94a51cc524aa099b1f2473d16542284d339045b3c4ad16c5509e4116a129ccb9c853c7c61546b2810c547ccb9ca44468fa3157a668bd10ebb33462c9d82990a12accfa0926255760de9cd063e24c598dabb2565da36296771f4c867cf51f2f64a2848d2054eb9116499234ac95a2d7611362d1c7524c952ed3251c9dcf5511239eaa297a8e6f2a29e93ba3cd54e0b330676a71799da663ea9) (k 8 16 0x33c33cc52eca79a932928590c48196acc2a8c735a8e5e5515145ae56a1a27691815a67a66adb592e66a48c44d2f4e8c5a691f33cbb5e99b359c95906b204b351d2ab94fcc7147449733527e639479ace65a2723c9329f13b9aacc67976bd0c54be729fb1e3ac117a5ae5a4fe3a26a8ea9c3352f9accd72a91823153d5451f95a7e21c635c66a27b2b14e2ce3e5d98b359c895182b39289ace55d8e91f63b244f4a34f8a72b52a24429caf5db366a18b2d4e5355998e08ea5e66a9d1f9da36a1cfc66a7a325275653d3368291a5f2b2d266b02a2cd58226aa3a9c56d2b53c7c99916891354aaec97b155331)) (br 100 (k 5 8 0x2522cc60aa52b999298da9c4cd419ac7c48902a4a825065650566c5) (br 148 (k 6 9 0x13349c9caf52d2cc264a76784ca8299b3ca75c8a12658959c8418f2da7942bc838942a78d82ce6aa158666143a795e8fd1d8948e42a9) (k 8 17 0x8ea9b354b44cd9e9599abd11d51e6a31e5a4d64e224c50bea725a09d9aa4b3349d7126aa6d9d42c79c84e6673549d66023e669d9aa7b3914293b3d7a29c93b3c4d6733311db5a5e92d1e56c10c19a98e95aa42969cccd4518b2746d823149154d245395e4fb268f87914759a826295e6109d9c8d32519aa7678a79183cb151f1f4a7529471fc9f23c3eab21ca544e56952d27998fac527234a9c28cab2998a53b3c4ed419c94bacc7d8218291a9c29d42cf182c51e56513960c7d49488bd33427d4e2859e27ccf628cd49e664ed592963ec14c8308bd49d322555e528419229914c95c953655857984309e566cf0c2505332acdab494a6086126566c519e9194a28caf30566a75c8314af4cd1c5728e8b0ab629872746f2bd6627d823accc4795e51d822be46a726a52c9b53c7d5321)))))))))
(br 102
(br 135
(br 101 (k 7 15 0x217312ecc4ccc4d55263a1b610b2a1a1a44845d524b5324ce326b97c96a326b9068909f2ac7f20d524ca325198ac49fa5a4fd3260633414e4a0962b90f29c93327447a9d17549022ed0b5c93f45d23589af110a754902489725d895a265f28f23589af21) (br 93 (k 7 14 0x20cad9114c666918e617b8c8f244b04b9265069512698a428c8e66490b5c906770170fd1b28d3e418ee07d8c9123cb0451b2430956b926290a652b1f0b988888b1d1758ab44c4999463991f44933190c948c45214a91b1cca9a2e304892e4919a8fe46ccd234f898b2499484a9a57198681071f11e3226662c14857aa724286a22d7) (k 8 20 0x67a9d1f11726a5bcf54e0a99a97a9ca1a4fd5390a9cc74463f1b14e9da3cd7016ca6a91dd7f1ed1b10f35539025b98e04c5394467f1f26288d9d5d22353549194e57a29eadcc62ea71ad435182854ea92dc23298a223069ea750d5216f195ea8d066bc2c4994b4e52b2a4bd609624cc63c7cb11cd611ed924f4b1093a65724f93a6395e53946cf19f1f90833e6a95ccc6798eadd1e33130c18fafeada866b853ccc9d18254ac4304b7539331f2629ca423194314f338ca4e469aecf95898af4a931d1735e1609f31d9f190a767c8626ab)))
(br 144
(k 8 15 0xbb88cad3b32c9b97ea7a864a59650d7628ccf12729d7258aee1b232231f0a9d1e7e97a622ee460b1144a19fa9d33574c12872388c6c47e566585ad53a3cfd514c6362374791c645599623e9733d230eec12c5771713e4792a5b93328d4e11999d05534d52627d6214b55a9c55ac68e52d1b49c938f825556af52c435562e4a157c9c04238ae481444b12855e9b1028692a4fa8c58b1d9e2569ca529d15e4a59695ac44e5464e52b57a9c2c52953e4f472c628e9609f5793a9b93b3e471325651a5e8b8c18d996d7)
(br 141 (br 107 (k 3 5 0x2ed82bd43517) (br 137 (k 6 8 0x324714644454e142a79493a7b2c4999712865217264a44a19c8b14ce328911f9ca2217aa724ca32c632c1) (k 8 19 0x1195448ccc428b310aacfd464dad6a9c7d5f2bd4e4c93f54e66267314b6baa923226692c6535a888c93292c7caf609392449949533989254ce52aeaf424a99a7ebf47d9258952c717927d5d9a855cd6d632d4725255cd666408a728431a665589f4ce5335458aea2c4892a54c83aba9c4a8c15593f4590265cce5626228e3e28d2b50a9c51a566595e55ccd520bb9997c549b47b11637a5d8f110bf948a99475b50d370a398afd922fd8230494a7a2b54655996a727e919829d094f351a546fa29cbf649235c96229d82bb88c5c64942588c946428caf4d95d9b996b115d17e6e5797f0b45a3e55c45976518915ed5728d2e3dd6c465390da4bc454651d2624f262235b32d1fa9cfc88c8c2fca36c6165da7b3153858943194f48cce42c56524616aba7b314c864aed0b2e5511314f5515dc462f0d))) (br 153 (k 7 14 0x14e65cad2926a95c9c272c19a962649359489aca65b1348c63a5631c4ad968994ea985a4e91c6429cbf32d2996894a8c94aaccb89c5d1f19e8b98e12a5caae5685a46324b12b4b947d764c5232e4b165c44d7) (br 156 (k 6 14 0x216a91135395695c7c9f23e54b1c4d52531e171902454ec9464b9858cf89c34d705752563952c9304b9858a950d3b31d3f2ed2b8fa322628b1f62222c990b985a862251f33e274f869af27) (br 159 (k 7 14 0x1275053129e8fa4f2350c94a8f111119394e91cac4a50d9385d96291adf118bb2c2656245d921365fa2c7d889721974f94886a56a7264c108fa9d52958712c581146b4cc61a21a23a9c86afd374ad1663c64147711cd5398c5c2c30d2554e8bca65b0b286d7) (br 162 (k 6 12 0x24f295854930449d9ea3c64958b5ac29ba4ac99392750d2594ab225495aa53531e330b0b8a8ecf306265da160bf32d7667c5d4791c44d7) (k 8 18 0x4accb4a4aca7aa39411414dc5cbf53d432a4cb949432a663230bb91a3263c7c4e895a2ca958b02b09172a5826381134db1c5c45aed2b22e92b1e6230ea731d1794c2c24652a0a3208951ca50bab8cf464a963c4cd7088d754f8684a686a0c462e479194a445e5311658a497254eb6a3a3e65c46564a6763042571753e929292b51e32445254b4a346682cf1933d1964d5113262e4c8bda0ca51f898cb6b867a9f352d254a2226e95dc55f2654f4951764cc49a8c98bca6172713b93a3e1835d4cb88c9e5631cc922e92c652919288a532785d445e54f4bd1f31c85a471749e522eab096148ccf96ca62618e8ba565db26826088698225260afe4f0b47e6218ea3b3d1f30467a3f2b2eca7a4b0b162cb28323889af4b))))))))
(br 135
(br 96
(br 93 (br 107 (k 4 7 0x2dc2564e5b98b2b46d0b) (br 89 (k 8 20 0x2674f5ccbaa4b4352d4756d23272d3ced412665369691a76a1cd4a1ab78f26abfa3ea5a86ada778517351cf6aba86246a59ed5750e6a5edec88a4aa0dc42f66a919314d617670a7c651185a7613e1543f43a8e675325a9284c8faa321cb1256624ed358ca231729642ca92b31910e4aa979327a4af3c88aa38b0bba73d85495e4ca1c792544a8fc53bf9254d49ec451912b31a189ece4a898aadc6531abcac316824d55951e761526294f3d51e4721) (k 7 13 0x1528328649a461168ba664ccc44d6668b93222e6148447431323c92b486327d41a548887d2668644666919721192de569541883909ac308de959329095210635ccc7d494958fe5497a9924b214ac7c9084ae42a94189f8fb148d96e484951aca619886232888fa98a548d9731553119a1c4d50e4d4994a9166b998445528ba1c6b257214189906d1d50e44aa447c6b9d9dc9551888a434f2be46a7))) (br 89 (br 133 (k 8 17 0x1431d494a1cb4d71426ba5a9292d254a135c8e8a43912459b491d4f491cb459ac93f45d32535451b52d35d533127a36a5a8e95ba1a4ac92964393150c8ed3e7e2b2a5c96a606b13e4b3d12daca1e564954b9a92b6bce44d65a13a81254a396ebd4d52e25a99d4d352b69297317b7823a2ea78ba44a55854d50a4749d54a7319133a28c0aa2852fa64dd5459e891cf44dc68da10a939b6da29f3f34455a7b358e84aa84514653b11) (br 137 (k 7 14 0x12d494a9286928a6a773351e7335272bd25a9cad3532672b14e629395e4a94e947b4b44a99399a854a75a36104ece4b14f66a5b952a3d64548b72a54e2a5622769aa833d4752d6289eced4b8fc8456d3ba389dcd4bd4ae6719) (k 8 18 0x1352a52718a62ca9316ce8b2724bd522a8c662a4e3172613997a9aa0d4ca349cd13591749cf75b167d3b262c62fa736797aacd724e4d48bc9e7a29d2f25ab14849ca4f3d628baa4e9cd051135e3e23262e4c9ec9ca92b29ece4d799cac49ca94d67a0d24ca9d5b2e58a27b1154d4d35e3e22f1d49c4f62297a9b3524f254c4d799d2c545622e58a504d71f4993463e18f5b2aca0d2cbd09ec46da5ca4aa6cac9c94ba0cd4ad92a5cc5cada573f35e6743152939358f9279e8b74d58a29f19505313248c88fc65319fd65474d4d799cec8e98a9a9279c8c568ab213d62a872b49c62c5d35988a1cfd2b54d178884993953cf453e76a5d1e4323))) (br 85 (k 8 16 0x45c5ea2e8f29f67286b398e6b56c689331f1a2a705342c4323c42a9c6ba985f4948fae6862a48f09d0e4633150b6893e6b2c4a7998a93148f29cb9498bd9894c51699ce427e4c97a4258aa5072b0d14ac2c6575b418b9264d18f895ab76312641a1d3b53c6c0c527673354f952272a75e89d22c99a5a17d16c56391d4b4274bd9aa7a314632a4b713a62cd63a96ce5a21419eb14b916e62a9cb10a9bbb0b1f12768a4a53b3e4251c5497a93a573333e3313) (k 8 17 0x13d4ec16354d4e63ced118dc7ccf2468f8d73318b67cc8d8caf2da57c8d4e3bd9cb696e57a4f4f19e58a663bd0c8fa868f22ed704b51d43962a754853a1c955366a5b9ae09595c955b47d8e2dc918952c656a70875398f6717f12a7b55d4e5bd3c5b8b14e46b53a0c588d61ad4e4b8b15b98e29ece8f35d161a29f94b9a95b29e9752e2ea714b043a5b8998aa49753d9c4fd172a50635d0c29ece276a72e67e63c7d470b25633c6346c93cad3e13953cd4b7548a925519232c5638538f695a373d1328dd1d1f9094b26ab3aa690c7cb1091d2e428dab29ccf49cace8cd6c152539724fce5419a82f66b3968ccd4646499caca929a8ccd443933210a0cd4d199a8d1713))))
(br 99 (br 100 (k 6 11 0x4e43acb4a959c2c10ab39695248ac49693354a169315b4951f85a8d1b1194992d244a958c4c1e491358ee549390a2588f32d12a2faa566bb) (br 104 (k 8 16 0x3314e66399ac67a0c2ad4bb6ab62752d92867db57f47d5b1625f19e99c965656d1f17cb6a3eada5f339dacc33cc52b73359a2c41a4aa31334ad7956527968968da929e68a244a52a4b7166af27c679cc13a488c6ab67a0c59a2c2ce3e9e99ea39c862acca347c46848aae6a9392751b3e4313083558ee56e3e45a271b133358ee143392724487d3c9629d2b6a95995b4949523d4613ab31dc8f45c2c4492e11a3197c555988925d3e5194a255135484c51e4aaa4599e40b4795065a2e8fa895892d2744c67a9aa3aa91524ed644eaeb1111e5b94a51ce616cb) (k 8 15 0x659065691e62da465ce45a4b4d653a48a723144959f1346e4298a849289d1714d6a36915ba913b894e5228924e4b867c4d2542e720b32ae669d42cc542a4319242968378e29d24461cabb48b333c97bcc84f2274910b75e5163ea2f2134855165454b496a46620a35da2693917494ced45664acbb9f92e52a7432d13a089d2f64a8bc849992b8ba4b2d8c85697a911f48b8aa92c651144ac462962ada568982cd6d23ece899138da5f1912b89ce41d4ab515664191e3885f49c9c8a67514462aad9632d3d2b4bb316da256419d48737c466632cc523cb31662cd765898b1116297c6450d968dc862ea9))) (br 84 (k 8 18 0x12a8b12a4997d5b12d344bd5892a3da9d4313a6289ea9c1ed4e45826a2e5f3350c538561d9169343a462b31121d1952e169092ab346c53a668c98a464b1498b390c4c688a64590b1fc9347a26ab0a74cc9945d2a29cb35182f94a8312a0ee5f28b2c8947c9eaba9686f868eeb35893114e2cd1f4c52a518b34ad1f3cd2ca5e4447d772cea217298aaa3daecf4b8abe545554f65655d642756644ac622266a9a9cb30851bea2b09515a5359894588d645992d29551aca22790b3a1b2d98a8a1850d2cf17a8a22a305f6588b45d335283797acb44a3e59ac6324d4a8a6288a8c98a235923629d313250f4b12b4cd5d88cf45ca321bc8b889e6720a755e76b352d6727e938994e6764ee2e28ed64fe46cb2e641c6c314b35756b4caa24c5232ce2f432472b13128cb3539331f90aecd7) (br 93 (br 100 (k 7 12 0x4c44ad44a0a62a32622e4951c535151958cb3162f319689acb6322ce228522265a561b49543535969e40ee871ac4d566a332d0a1b430a23353c8b3494cb29d161e4514c53d86ce42c4c598a4a2548fa8cb19683691b3122f1d2572d16335a889f4ae2228e7291) (k 8 16 0x10d12a48a1aaccb414145cfa56a64d748a5b4505e9224eb2cd233ca53c833d974349d3295a3e6b89ea652759c8410d30862c09b4711e65a4ea7214fa394b3b2774145e422748548496a6aa88b390a9a265178689d1557acb1f44b9669094128e49a6517869213e97a2cccb1c4932dd3a951354e97aad588868f2b144c640cb27cf2acd74954e8a2acc9535e4214e6bd15211ae274f29527d394884ad17a5962ba89fc49ae9ca4513110951e4566a26d96851b2ca714346557a093228d2353c3448c93658cf8f94e9f13293a1ab3a9e8ca3e9591a950991e58a4ae32265174948b9e51ab39086d2549122e53c862250459a97354ac5123a9eaba4fc449123a9ec844ad3ba08914c92153c3672b9)) (k 8 20 0x246a723cd715b2c519678bd99886b24b14652149c4c6797239a665b93a629261729c90acf15d67ac43990b33418c5a791e13949d9e62b44b146424ed11428ea659f21899aeab0ab688d1479738b9314657a45eb627248a2c7b2728c9728324e561a24a97aa324d4e6bc2c8c9a2344515193c8d643946751a292a622e63288b3c67a4c5c872529328c9a2a710b9aa1a98a228c933505115cb14d79c911141445695c90b649a285368284c6cf2729ecd4146438f2aca84bd264c935e730b29c5cb16ba27298a228cb3ca709ccad724ae963c9a2c50a9d6d71466726bc2ea21136294e1e616c92e2ac919b0aa23152711e82b90269af0b4c94a5398ad19689ccac7b0d63d8629e52f9593d28ca59e6164ac7b8989ccd511546f212f99a7aadaa26306b2c8f30bacb45192168ca64d74e8a892653a332b11351d175cb1642b3)))))
(br 99
(br 112
(k 0 0 0x0)
(br 141 (br 137 (k 8 16 0x51d8a99a3ed1325190a6a4e6615649b44a1445196292f24ca3588d1485118fa9494a3223e5594652b4519446720a555b45114e847d362a92252b44611bd5223e9ea6739446ba4e424eab68a329d16294a32a9129445a2446ba92dfc6fb4a249c8c528ebf18a9311d6058a64a335b4584e527a3a2c4ea7c9125e890bbaad4d18d8a9309ccd5695658aa3d6da29296251c222852a58aaf167139d7d1d5e932fc23ace5fcbe66345118f9332231f2c546c1) (k 8 19 0x1191465295a12aab09ca4556a504d35a8c9d689420af3a93a5290e931ec8eab249e7298aac4de72a3609628cafc28cb72bd224281e4c92467219129d38146af294f62fa746d246723d0919c9128568851b44af54a329b0b714abf688969533134562495398cb2c58a4a9494318c4d9229327264a8da28cc7c41946958a39b99627ebb2ac4198a4f9572b1299f963afa5ecb15ed9b16bf10eb1c7e66113690cb3a8cb28ae251a533f156a523a9ccc44cd568fa16c1688bb18a27d769b14a3da6260afc5d9832b14a4b8bb4ce7e98b2e2f1124258a326489350d515e449d1c35a5f5b0f2518be359964b57f0b286534974fd7f56d2656d471f15288a42b168844b453d2ed19484fa05faecb1a8a7b11344c94b62f0d)) (br 150 (k 7 13 0x1194e65665c9c315a25496264a32a09412a4c94bd399e850d12d1504b333e523463e3053d12b99acd2947c4ada260a32cf90c4c55e2e928a49529151d1d164c9688b5b25492565f9971712264b452598859b5e62b049b9965c4c95f851204c9899719eb4464a3e98c96720aa35b46530b) (br 147 (br 109 (k 0 0 0x0) (br 134 (k 6 17 0x64a3339484a90bf157b4a6f1350d3b4accb9ca6211262ce5222a4ab2cd4b50d3b32e520b1549d51d27c91a891390b44344c92a521899774f05991e65c2d434ec88cad528991144ebb17) (br 133 (k 7 13 0x11d1493263ad15144758212349325a3250c928522689490fa45d339eb258226ccb27ad11973354cc44dda2998c114a60cf51392933344a35566a3046458265cf66234513548295313064a99afd7524a54a3b3d44d933910e67913ae85f997494c4a4a3b374ae665748997e8ece48eb05a2224c93055192c4489a6a3251d27f39688c95162f29) (k 8 16 0x23a64a545f297494948f91f6886e92a2e3b91619e950754e95ab14e44ac85255991f4dcac5999e628c92a68e8f91f15264acc59a62bf99aec4e852a7e989a4591e42c52fa8a25394a52224258a5f33548b14a5a2cb0d14cd17948baa24a588a322da9ea9a2cd8d5366a92b445c52bb6867b4533c6c451923ec99c84ada24ad6264acc345759c8d2a4a5258a32cfa282749166623692229ed2447e22a90a1b3d5547e2292ce6ba505472c57d47d3d45c26d5e519430fca314d565e962cf2925496b9c8af33e56b3908448f36b52c47afe5bcac3ea2e445125347d45d8a27d2527a4ec84ae93b1168aac27c8917d8a5884fdac5f8d72f2dd268b09f2fd563449f254d62c516a324a56cab9c88f13caf95992b360c4d3b)))) (k 8 16 0xbb47499b2cae89f9e5494a62edb4ec689b72b46468c3462a8e14254aad2632ca35888118a3090aa12c67a26e3e6d857a8a85184a52869aa7449a5224c8f2be668fa2ea9464810a3d0cb74653a94b268fa844ee8eaa8a93aa56b15988c9529d286750b7464fa4e97ab10fa999474e9954ecac9c16a535b4aab338eb144e58a13ad145d5252d3ba18a99acf4d0b271f6084893a3b966ab23c508731ad0a5293a0d6d11bd2659b148697a7114319d567f23413a429234328da229a4a9b0d123a5355a969d8d14dab25751d2f53b306722453b6653d2f653354659f13)))))
(br 109
(k 0 0 0x0)
(br 141
(br 87 (k 8 17 0x1f48b2fcb10872568b1175d3447d628ae93e3e94768b1495a4254921428ab4f66b3313eb149c4c44ca799962a345c519622c49528d4e1d868cdcbd23849cdcbe344d6344a92f517a181223aa652620d5624546d145d7f0b35c27e95ab7331bd06254ad45a2e15a62916830ad41c5e6e26e8b262cb92f174d8a911a95538954857e1928b1365fa646492119311bca9c2a62264a5b1786a4a22e95314ad0da4ba6c4d6868697ca717286a2ebf858992c5aebb) (br 93 (br 112 (k 7 16 0x2b2888b14f533a387d25c8929444ae4b12753d9a8874f4b195a7cd70d79fabe5f96f2fd3f45873172a34fc5c519571fc792c4a34d88d4b51d52c4d49f96a8d7221d5a6baa420c892e4ad35d525f8d751c6bdbc5f12251a7cbf96c34a8929475194e88347cad54982bd) (br 107 (k 4 7 0x60c45214a5192c4609229496299) (br 134 (k 7 13 0x41cfc9b4ac9f1314e59288a435d192bf04890b3912ecba47215c8858c92d4c51944890922c4a22a323e3d91a9514639906c1a1d522729123e43946a964a9c146a94666218a49993392a531489620fe4fa7ea9097a3d0c4fd23a3c649fc7e429912242a3228e91a6543444b7246427d04f97f2d4f5925caa227e4fd453d2fe2317) (k 8 17 0x4951929d3326e8f86f658182d9aa73f4de62afa3ea32554e2cf3f57d3727ea799aa45fa6e29d528b05452a910de5f9972d648c9549673154319159662bf6097232cbf94c5c94a728c8a750d1f60af40e6b1a469f5389aa9e9229e5629e423795f4a52b4d43898a469625cc866627a44982ac9629f26f211279fb1ebf8df2b4588fa54ad314cb15952d3d28e6221c6a28d5f4d5214a63e62a9cae94e9998a8b5489b63d3f57c4d9bc9f2b69ea661378327d63316a3371214f89e2a4decb06f4d90e52d214f67e486be4f53f434ac0ad2c5163b8f24ac8c489ee8a909272953a10e459fc9d49cc560afe2f11)))) (k 8 22 0x398fea749c9092f95a2c8f88fc854b4bc79b18a752c734ad1fcfa4ed11a245aa44f89e494a11d6de3465e8f92513d4ce72b4827d8aa1ce6b227b3552e92d14644ccfe8f8c529cb147c7f4f93d464ef2115713d274fa5f2b14e8caf41dd1f68932a955824e7248a3a41b449503e1cc6e9389e1d5269f5f855ab6a72c46893ec547d6e314b14cc2f8a69f09fb7926a70bd14ed155cbc3fa4e8c862a4b4755d1990afc484b15f93eb745c4c2fe6657d4e588bd1629dc863e17e54ccca70a927495538fa68c7cb188a8c5594e20d2b62c5c2469bab73f16756e7ea320c931475f538a75587f2de861a2a32ae3e21c4c8fe54d27559631565bc9d161644b13a9120d46d1193175fc2c1328cc7cb151b5c35e568b97ae1)))
(br 107 (k 3 4 0x2eca34bd17) (br 137 (k 8 17 0x29cbf1fc1ccc62d8768ba56132c51c51918c7f4f9525eaac1fd565f99ca392b52ca99994bb78688854fb1445ede9990aa5b3cb12f556af0c52c44cda28ba747d22f3d5f4bd5582753e5e8ee8baacf61eef60ef47a58b1314a08e73d95c9c49a56bd94e48d472deaba58af466ae23ca127ac59389f1ec6715d5d52d4d53d4458a388fe23d5224c9d2f64e2f52d8caae668b18a538c54f8a72651e5fa3e1331f23c9f13e6b0d647e2d7b0cea39268f9eca3d2c5898a27e7b2b1268f93e4e126bf17eb798b272ae4787e5fccd161f48b08b4991e4fb141b5528ca6aa757acc5f9564e5331567f4d527464b74e9524e45496f1d2454e588a59fc9ccd5274659e09d939ec93aad3b52e3ea3) (k 7 19 0x2e52559a865797e8f8ff33166b133eba4aefa4ae3b2728ca7a6e24ab31f4a8a8eb2ae4c59582a6ba9ecce3ebb0b9524a74dd771715da393f2ed439e8b399b7227e5da873dd382ed3f9ea8e99acd2629f272f6a1cf5468b99f23)))))))))))
  ⟩

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro c hsym hp1 hp2 h110 h127 hr hb hF
  have hs : Sym 107 238 c := by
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
    refine use ([(106,true),(131,false),(110,false),(127,false)] ++ [(116,true)]) hs closedAll.1 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [hp1, hp2, h110, h127]
    · exact hFq q hq
  ·
    refine use ([(106,true),(131,false),(110,false),(127,false)] ++ [(116,false),(118,true)]) hs closedAll.2.1 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [hp1, hp2, h110, h127]
    · exact hFq q hq
  ·
    refine use ([(106,true),(131,false),(110,false),(127,false)] ++ [(116,false),(118,false),(117,false),(115,true)]) hs closedAll.2.2 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [hp1, hp2, h110, h127]
    · exact hFq q hq

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1.H2 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2.result
