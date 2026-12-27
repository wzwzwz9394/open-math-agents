import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1
import Mathlib

/- Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H4.R1.H3.R1.H2.R1.H2.R1.H1` (p = 106).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1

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
    ClosedState 107 238 (0x200400000000000000000000000000, 0x880504000000000000000000000000000) ∧
    ClosedState 107 238 (0x400000000000000000000000000, 0x880784000000000000000000000000000) :=
  ⟨
(br 115
(br 107
(k 5 10 0x12715a8b0c549cb72651640c8495a7c95a4eb308127d62599762057354d8b17)
(br 111
(k 7 12 0x5dcac51d334a52f95c7521233232569fa52919352f53f33cc78ec7d530a52c63e97a5657d4f2431f51c95a4254ccd235d858b1caf6796f110ee4191e508b9aa7374d8a354d33ad93e27d3352c4d90662aee56162bb3156717)
(br 133
(br 89 (k 8 20 0x29f3d52c6b15ab12864a69e26a94c5e3e22ea78bb4b13559cd644a8c87ac468a9f3dad8af1e45d14f8bacea321c5b65a94ac78e23f354fcd145c9face2c62f5bda93f61cac90e9e96371304ab16253cde50c972de1e57d6f4622f1f26a5ed553d0ad518f258a7b5bc885890f3f59d5345efe4d10e358c92ed7f588d1575339e8875d4b14f72206b68a9eaecf487ac6b65f1294fc6fa794f5ad1647d19445298492947567574bd23d3253c6f23e661771f2534f17b318ba5421c99cf494ac67e23a8fd6499cf66a28d2d688b4afebaac4a7aaea38ba0c969064e5578ea8e4b6ba4a6a6296a6cb5274ce2eb3c4c5752d6492da392d4ed274c4af56896c4d4b4f6724a5175dd2447d5f2bd4755da29aa2e99a7e4fd1f5fc8f28d0627f1f4751945e1e0991587e8728d76a7) (br 104 (k 7 13 0x11ec12f49e92a4393952d2d50e2625a8bc4c8b3591eaf08bc4c7917156cc68b9166b2555e9b09b23d5ea31464e91d226831070f60851c748343d52558a324d135792244d8aa71464594e21ea750d1f23a9ca3d82558796289fd0d4f17c918bf37246a757b3c21d135491f50d135584aa6c8ba8e6b23d5ec7) (k 8 17 0x212ad1b49d5753d0b1538bb3253629d5e6996f3f13689d4c588324fb4f61d6b10ea795667a52a714f0911e3594f334a8a74253629d3362853a54c526d173513750e469da6687a268f8a599b2343d271529fc7e6229c66a97319c9392a56754e7a27254d749ca9c4ea65338e93f2dd499488ea72a714e8350c4a53953c7cb3a96c52129b9aaf498a661294d54e3ba8c63ad8a329d06478af19a20e6a94a9e9e474ad324bb1935310c635ccb9a0d339b8baafe56c9b4dd4bb5a8c732c6830a553e0d738f9292bcab89c5c4e626a48b5cdd162b2588d71f2531308fc4d5a8f07324d2a4b51f4a6269b8487325aa2a328fa3a94a4f138b96322f37126558a92855d59d1f134fe66c7)))
(br 132 (k 8 18 0x46c598b126e58c6c92c4d4f472b641a5e69956a1a6e2865e9a68cd24d1898bd31c9faccc94de2e32d3734e473324a4c53b2cf358b99320d635be6ea3a6629d4726e46bb14e59aa229e72988294aba1abe7f34ca925eb5d9c59d5a609528f282b325e3bab246a229b63889962c7274c128c91a6641936bb1365492d51632b3123295765996260a22a78b8bd152c7324b3688439629b2a40ac3f19d6699d451950e7f1f04dd1f58a97174bc9bc8d36478a317ab121d4e29e1e09ccd646afaa2bd65b3c53a36988bd32ca9325a254d3b4cd66224b12f51f4cd8e2871f4cd1b4be7e4445dc8e2e52d5946e6b29) (br 135 (k 8 18 0x13522f192429a84fe7244add512a4b4a733553d1c92aa68ba5629d412564fc949595b4ad7f59aa717a8898a469dc5ccb2a735486de2f51748ca9cd521b28cb53d5b50c54ace8ebb29658a8e97853a1e624be328989d1f454ad259672bd57642c511a62a32146ad93abd29cb1315964d492c853f16262b2e863152725eb1aa649a875195b3c608a9629a246d7a11e7919c50c674d57a62a329d21462b0488aa566344ad2f4b34f8771125894e8c952b35187d23a91a65255044196651a46a72b4c55d8bd2a45e96662b4556162a7344c567c7c9a9210c1d0d7b88cfd534d69e17acb2cd1353ccf459355351d5659553c46d615354f9a9355859d5fe428e95988aa4892ba60912a7ce54e4d5532f521a09596655d4fc9c939b89931d54cac91254a5e64cd454a73216888ea9aa0da4794e45db264b3d) (br 157 (k 0 0 0x0) (br 139 (k 7 12 0xcd135ada56bb12b66ca428cbb4d94e95b3cad89f33e57330c154b32236f24fe325b65219abb64c7c95a5eb2a8258d41556421559f23a6b4449593e51aff2318ac99486285f59a3d5f1fc5e9669f0ba52a22ab0a95896b628fe4fb1d2f99897a6ea2a6c8d23aa93163f13) (br 140 (k 6 13 0x4aca716663a3a95ca48ea5f334841674928694a929ccad534fd35998458fa46df4ad33459d5399a8a9ca6b6da78526669ccac4a96266cfd35539292ee4b11) (br 141 (k 6 13 0x17aaf9a6a196e2bd1f62c843164339139538c532cc968a6692ca44ae534d0d14ce532f27292a569ea662de531d09f2a5514a51f538b129d2945853a3f21bcad62b4a1b2cd32ae6711) (br 137 (k 8 16 0x3c9532155c95a4697c9c4ae8297cb424a9cd3cafa3abe476de28f21496caada5aa717a4798257c992f5665595f4bd2634c304b388aa54f3324e91a561419396f47286a0cce422573d96ac4c4853af649accc968853a73534cd7a53d4116657b44b1639632cc96a4e99a7d5516654b2493d1e9219b4f4cca09a24dd4f754e44ed0e4217a59a9c9314e89152b195ca49c8aea5325141aea8a93a527d1522a6bb33638a928cbd3245489f4e926b329caf95367689471a5392a4a3d64ac99a4998e58ca51190c7c29da24cd5963a56a989cd069a9195f53cb32a4a728e564b6d1ee2bd848abca964b44aa992a3d249ba9e97aae4be7299cae524e4549895a549b5a862ad3d122bd9cd1ca38d15052dba93d9cca4a38bd4a67295c8e42c5) (k 8 22 0x949929ccd43067eb314ea929e538a7a0a4b210893252992b1c9ea3ea393d4d5994a54958d692a3574fd211535d538d311aa7bc833d2969af73f45894acc908fb4354e9e21d5f60ccf1215893b3d51d8713d4f9675b3068253d671a6a1cfd2192cacb6a4a59cc9335399aa4258cc99f91f4fc4b9264f91e59996b6ab653d7c318a769e545b51a31e0cb6a4b290e269b3e57331256395290826d9e4eabccb26a63ac4ad2a6572f29ea08afb2e66555354fd39484a98f8b12ad9e53e53271625d86399a3e4852b2a6521a72b4859f23)))))))))))
(br 112
(br 111 (k 4 6 0x1125e92a2f543111131d) (br 91 (k 8 13 0x13a5094f1146d0914e4d88494f1d09b6794f114644a4c6a194e5b5254658b0f4a853c953d4c44f5318ea1e9554cd423aa12ec94a6a8db165e44d314d51d938a754cad15d51652b8b153587af49aa3a8d91b4651d2b64e88acc2ea3a9691d2f52d2b496ca54e4452d26243d1d8c943292b53a2544f92aa12b49aa1e8ec65622251925a5eab5762aaa2af4a12ba56c951910226ea344cb1a79394a65f2d6291d1225db46247069b13ac525e66b26535cca728e5dc8c588952c53755d4b53b4d9f17) (br 103 (k 7 16 0x10f5391eb511143d4e509622c4cb4466a95058c3c65c7d4e4d8b15092547d0946e92294b1162a7254bb26e569f13d5082693aa1256224463a254a18792584aa4222cd1e4774bc9f5d952588b513eb150854ac43d861936a9d5d931ec73294b53bb354e0ee42a2291a9cb12852a294b129cc362c5c27b1f43d1746542d9) (br 135 (k 6 11 0x31461a8c9f17a2a559204bd28cc533586a70a724d5229d7a6c93e62aec4f88f25d52314a75e9b2cb) (k 8 19 0xa1424a3a829dacca91664784e926b32f4a52ad2a4dcd44450944e8e2c6773f09d5996a5dcac50a32d918a5e9b21cd1f44d3e2f55a1622c4d94389517cc71f1fc1fd9a589bc16d1217a675d8bfaec7e2ecbd519626ca369f59851a46418b34f95abb364a147850966c52b586163290254ce9f59c7da7175349aa2655ccb2af13a39474fed63d8b31dc9525296a128eaf55f1663b93e5ecd5564d52b9188f10e1791e3fa0c6699c44d4b21eae33862a326f518a947aec28d7344c6691aa63f22691913334875992c0ac2f19d3f17d661f858acd1e51a465722625a6723c872556658a7cab9462544f1ae3e21d9a5895ad31ec518bd23d9ac38b8518891dd2b598ae6988f618f7174266e27e3f91e4f9869192969c5d1f2468bc4e4ea7)))))
(br 107
(br 149 (k 8 16 0x1152473d0bb2268e9e8a7284894c6522b5312862a2d59e53d3f12a45b3d174d8a124667a2e9b2a91733c67a7e4fd374f515206468ba6cc625244a351515e5ab3ce36d1319499e525318a8a72d5419e8599766096aa0cf4448da4acc49ea2aad4694911b312a8cf4547d284ad252569419ea2a59a6cc633cb326256a34e35f0632343891b2914f3d51d2a45423c912748d5a93651b3c5cd0f67abc8aab425d9ea745967432b2589318a93b4e67a4f4b52c59f272829294e1849b19e498deaf304b11634f093348932ca9cb6a5e4b68eadc252a14344d473786f3da7628c7b49abc4990e2791ead081678cf2bd3f49a9d1656cc948c51a471514691a268dd1e2e2bca7a7e4fd4f94a7b232bea7d4ca4aaf2f1273b21c9cc5d8ec5) (br 137 (k 7 11 0x88942b755d1b16a64cf49eac4a39be43d5f50d2737ea60b7a3a9cb12ee7eb33149ea2a9493f51cad21c9e95aab15b2f629534fe4e6fb1c2856e938a3add766f89cd1d2718d6224aa10ca5692aaf4b58b17) (br 152 (k 7 15 0x1be62c84cf4f51517360ed651906a98a3cb4774ecaf5d8bfd8d7328e648c7530da9092aa362983095b5dccada6ea394751d8c1bc81b5a8f536792d2d6af292a10b263ced618ac5c2bcc533c46a3b158ba7b2f4a484aa6a392f5da7a948af16d4a90254481bcb06c527c4092a4fb3c628c753b8629c37c0977478b850cb753d1cbb316432305da2aaf0b28acec858b8c590a7b0f) (k 8 17 0x14733d1527e4ee2e63d54aaa242bca18b98e90921a3850c5d218aab4969be2853b1437354c832062e4b4969bf214a896c5e7e18d531472b54d9ca2a94c8d2763b1449cb79c9512def246e12122c94e41f6724ed931713951e4693b1d8a0733ca724cc5c63a7ea3c8d760af4b62f395e49f4259e13a18b4f63c8d2f43cb394c9451c51aa656b162e14f2b58b179d86f8ad255461625da8c4b33c833187f2dc9b37d6651cc9a9c5d299b85ba6f1724e5e18b17544a8a553f4a45698a4db1c545478b92963c9647491232054eaea8243ccf2ee4a599bf4324697a4e236afcdd275994f4bc2d4462b4c51ecdd27639bf3d))))
(br 104
(br 111
(br 137 (k 7 16 0xc717657e0c4598e5728d6b1764b18c5da4c6298e4ad4e5d9218a8af4fe3f2314e5da669f0bb9eab7531315265e4fa7aada66afaa74112f4c9126489fc8e3e99c744e499539528e8a75e9920ea249dd7b54c5650f675d8a122c8e976a76387721c67126a757c2c51672176b9cb521ad9494863e27cc5324bb9989cabc97a5abb31e1717) (k 8 19 0x9993d8a91d9d91597a432b2569ba664f5574be2b231474ae9251d9297a46565230cf24d5e5189b5595244947645762a58e952969792a712b2b3a7f3710eb5a4655a9cb38ec7c33d3b8f851a66a4c7d4f50d3720e5e31e4fcbd3b9593d4bd214ae471917a3495e9dab656d8aa38a34be2a9992125e909c48aa6aa2d6c44952bca563e28d9152d2f28ab1b063994b999671fa49674bc56c8f26d46b9a6659a471f9b85794659a044ce5659df48f9676b48e33171274fd235395f4bc63aa747a194749e9e0c618cdf630a7638ef7360c63b46c7a7e31d0c2d6e60bb7324d83558de730a7a58de55a8cd18a353afe9fc8e3f0b))
(br 133
(br 137 (br 99 (k 8 16 0x45d2755ca39375bd578babc98a3294cbc90a333f292a98c3a3ea5cfe62324a1c7d27152a4a7264a873f90a333d2ae8fa7ea392984a435d1424c89fa5f7d2845f22cce2583babc9fa9cab4891f1bcaf45d2fb180ea427f25e6b15e97b1455cf49eaca41568979ac9794a89648aba871f4dc6f2fedda86abb7f3f4bc9baae5f5dcb44dd3f45d5e4fd67ce93f498af272268ea44a7b3fab85c5133f9688bce5312c26bd57bfbaf4b51d4316350d579cab269e633f4f63f1d28eb7843cdd5eaba4e5c4bb32498d1e5f15) (k 7 16 0x2b2a755d4928e9494f214c45ecb32fa50cfeae2853f9b8b3aecb353cb4c79662cda35794b4c4abcdd3dbd8d3a9c9ed5e7e4fecf1d14d4f515ab8a1a932d4f45d993159b9314568f2f49c9f86f4fca55ae5a4652f485314a4146a98c262a06725d8912b54a648bb2ecb55e64ca35ac0df4d9cae248976a3abcfe47d3f1314089d3794a508a196abd0e47d3f25a5854d54e722dab096b394b6ae9fabe3b17)) (br 143 (br 103 (k 7 14 0xbb23d8f26c6b26ec72ac26c6b23d2a62c6ba488fad88e976c726f8fa195b18e6b23d43c198c4fc632ec3ab1e86535cc2ac8f4a94e4ed17bfab61495391f3f18cb9902aead6c7a19cc4b4a5c76ae2bc8f17c716391d9b89eace6b2ad4f230be3597614f1d0d653a44bbbd86729f1e18c6b474910ce47aeece2449b94b1d2ee2ea3) (br 99 (k 8 14 0xab1ac57cab50e922f86bada6e632b65592d5955d474614d44a94f3da194c27b8790aba9aad653a6f730ab4aab653a920d647a54558ae5f27a35a9c96e44a5d6ee650d3d4d51dc98a72ac4a94ec8ab773c19cc5392fa5b0e11e9529d49af95729d562435d23298cf53526e1ed2b1dc98afb0f7f4bd6b2ac4c67a8e94f93d19395c5650a79ed744a895d1ab653d549bab653cd6e6931562ecc92b4e224e9ed2caba48abad89cb5e874f42b50eafd5e6e53acca392d4d6b20c246a56965240e90b6b585439e92d4d65f23) (k 8 18 0x2b69bacc9b92aa312a2fa6ebb146224938ea722f61e9091d2d50e04d378eea31ec3dac629a8651a540fc8f59824ace86b187751a1d76286499668748c0e7235d92249a5556a709652d6351c6f299363995628c87485671715bab8ced191d8b90e1ac5f4dcdb86f2aeb61ecd64d9dc1ed4b1bcab3b90fa313755c2fad88e2f9363598c56a3a3f87f1191e56d4e4d5374d94b1bcd71751a7eb984d86f21cab5187b28cab11837a8c66575215253d319dc3d9564dcfe861dc8f0a74c864a8d218b9bc8b93d9b98c0ff370cd871bd835188f9ea42570bd9b8ad2ee9253a1d663466b26e3390e6309c2f4a74ee7a29e9690accb1cfd26173bdcb51d4d5a325e272f6a4b469b98c14e954dd479e8f2a5cfe46af))) (br 155 (k 8 16 0x7b28c51a9c9559c5393d184a78e96726a49a1d3d25576535234f672c711550c4fb8a6a48d8e9ca2f2f26a2be5a2be7a9792a51896d64a1cd54d4f63a4f672cf19e5392f57953565294e63ab289aa536d2b52f8a8b2aae97a37352ae97d667b0f21e9aa8e4987f13c6f23d4f1429dc3c4ecc364e2eaf49cb59029a949a1ace91b3d462728eb3cb32bc8ec3c8eb1eb20c6a9b3c147756795e28d4e5cca14ee1e93a1e9610f476ce30cc5ac8c3a591e3bb3cb30a387abc12d4774618aafc9dd59f51c5cba17acf146a597387a2eaf143b3a96bab1d2a5742caaf31ccfaea2f154d49aaf44d90e47a2e63d365f31) (br 158 (k 7 14 0x14243e8ec0834da5794a57a499819fa5aa74bc595812f53f4b54e4390f93b3c26b0f4fd4ea3a5eaf0879fa8e97b1c55d2da1a92ad8bb4e69e16747d3cb31355791d566ae50a9e1e55d6721d4343e5e4bd8f19) (k 8 16 0x4bd5398c5d574fc23b1798b3d2712f25662c71354fc9ad9e2e6795b4a61e22e93a1f212c69506f20d838ba4ea5a1ea308f8ba4e28484a36bd87d9e6228f31087c8662ac8934ad6ee645ccf13563cad93a7249e8e9fcc692a706f10eb7a2e37b1c8f988ada42c5a631757843a32c72be7e939294ed3f28e156a723eb73126a2848f46e636787acc2be6a94a9a4d49ac8490d3567256624e4bb17aa6a422453953963b3cc59e14f2159c95a391951c2bec65351f17978a6a9e4e4a447cd56545426a90c5d6747abb3126a9c95d51d3545662a787d3cb393f53896c75394650e4feae10ad1cd5394ec2e71d214bd5951553884af6cf3187a8e554ad2ed3159d0f51e5e475212725da93190bb8ccbd5751d8f43)))))
(br 137
(k 8 15 0x1290af31d6791929a3c7c5f52d2f63ea6cfc48d2d63cdc3148aa3e94a1c7715f466e295a735722a94cdc92a87475792314a5d95656b14a9145b8ab294a9b4322aa6c658f2f03bcb57659862af48f99394cb55e23f2d4dd314a54728f572af8912d62a33392ce96d854e5b462a332d6392d4bc54abe4ed1cc99853aca45398f33a6c5c3b91f4754e11fa1953474645396d57d27a3ca50e32ca74a56b46c6594e54d7655aa49ea4a8d27b2713d94c653e0b52f52765982a73142ae86af8772ad5262aeca3952b384c982a92f54e3198aaf9183fab6a3a522feb3a1d474dd8aaf1674dc77438bd4faec51d3e379125db2e5f0f)
(br 135
(br 143 (k 8 15 0x28ca713553b2e4ba4f431454f573b3abaa1855a8695166cb9ad7c4f5374fec663d3f57e862b2a8dacb5dccabcac32ca749706afad743146c48cb4deb3639ab3c5195da8a869fa4e2ea90e24a1b248dce66b470b5a8695cd59e55865dad1b4ad5b4f893a6a9f2ad67412965f4af9535d51a7a9f95914749d46b1a86950a6398f613ea34f68e93b2c5999667cde6b3b0d1dad4633eee34695a8ebe32cd1a56a39d93d19e6594f634fa8e58d5f66d775ac51cec5313f47c9855a8c6b29c2a5463d94ecbc189f29c9593ecfb98a331453aeccb60cab39855c9fb1ab68dd1c518ee4790e8dcecab59ca44753523a9ad652a29d9145494c94bdabf7f50d399e823d51b3a8e7719ca198aa7a598f0979a9529f0ee2a53e55d9c9aa7a8acad4723) (br 146 (k 8 18 0x59cb3a8e55acccf23233d5b4a547608f284d2ca3cf52f25697a869aa3250c426a2ada2b2b14a91a9cb3ce8c94a509c693723d2b18a5399ea3cd48aa8e67a5653c8c598974ea5f29ae88aa2ea3a829d1474ecd529b6894aaf6d0a7b2a45456067a27c4555b62a8e539771725626686a394f23568a3a6e59aec10f67a3a464a946ada7aa70a353a6ecf26f298eabca5a7a9799e4a44ae5e9aa5248d299e9744d123539671d579a44b88babc97252c39b93d4a51d48d1e4a52347494a3491cf521538abc8d174be564549eca566a105192a90a7b350a3255214e53d9ad1c4ea3a9ea4341678cf12b51b0e5224ec317d4753d51d9e949198aabc67ad4ad286bb9782a59f5114e8a8aa994a4518f38919f4312f2559e9e93d94cd42ed2933cee3398e46cb) (br 140 (k 7 19 0x4553d19ebb81575aedb4b4853b15314a7ca48da873d578d222a9e86b94b0d0a27acf2525de7ac365cd4636aa8aa7a13e55acc6299ec3d0d2b286870cfb6a7b379acec556569b9159a8cb4de7b2f07d2b4be95b456289da8b2b4dd9e635459485cd4e9badb652d7299ac5c658a1186cb4ee7a08728d39284cb619573d539372cccb9493b25c41cdc28d5e29542a72fa9ab2d9f1d) (br 155 (k 7 11 0xcf14f53504565895fe5284a42b0cec5191e65cbc9dc5c18a94cd494c549aa83455e8b392acfa96accd4b3b3e4ac5eda4a5595045bccf9aaab3b2c6658cb619355659f2fae8cf51ca399e94ab2a92dedc992accd63b31) (br 158 (k 7 15 0xc948c5b6d2b0aa335152b6992629bd2aea9db55946e6a91ca52128667957a3a76276a39966913b6592ac928264aa42ed865599e9dd666a12b9ab0d5921d7f2accf46c5d51b9aced479484ba8e83181b3a9c0d264d86cebfa369cb2c486874f1432f53953b2eb3a772b9186ad65b396330d3bab93fa3a4ecb27f5b2ae65cae5f31) (k 8 17 0x4d43fc751b23aa3c8c4bc91a96bddcd3fab93f48d4e29690a5f354fe8e2461fe3acf25e91aed15b388dbf861cd52f48e4ecb28e9d95f9791a938a353d6c9d9472ecc59092752d474ed4652cbfced0eb313b4be8a50433cdeacd566250539ada4214aacd54a2ab36d94828652a5516ba32caaada32e62544d6cf17aa7131a8b1413bababeaeaa76d32d91ba96d576b255539a5ca66a48d4b4ec5b66a94dd49ad852113b38ab69a9972f8acac51567bea429a8aaa8d214d73aae947919592375d948baab3572a294a2aabab290cee574f25eb8ab2aaa829ca6a8495b12ead94e5659e58567a3c74a894e90a8f2316db28cb29e2a5f51d5b68f3514b918bd24ecb97d166343))))))
(br 139 (br 152 (k 7 17 0x4b4abad65715f8f0afc9afa1dcafa8a762af354b496894a395167d3496951a695a09b392b47d3721c8f27cba115b3db49de752de492b47da746c6790e18c8719e8d4b93f67dd89ba925397f41d9f5a524a75b57f47c5d94e29d9e4fd9f3e55a8cb5846aecc32ac215368fb3c8723c8fa7c62a2a26d9eaf25a2157a56a9d47750ad4b6ea28e628d264cb6ce9523e2b641df62a94aca324a4cad379aa9b2f) (k 8 18 0x56d512744db3d332caa889aa8c954feb699a9c43a66b315e4ed3946c17e9e4793e58d9e29d5f75252a3eb46790e4f95e2f8b353e7c4f95e67993912b646e8e9caa3675197559d2a13ea323cb4a922e8cf248a753c664555b4cece474eb5769c57b3ea793e23ca767e4c475554a6ae2bee65b57b890afcb555beace5cd55526a3612aa96ce6964a4bd5854515158676aba525ec75350bd9ad265f2b2a29984e65aa49759da8c9529e28d9323d9ec4a734b4be573714ea4a761894652eb329caf1152466e48d4ea3b38a3246bb2acc74a8b358c4a53bad8cf2be6e28b7d655152f52d596922b48d53a8c2ecab518c695ba8b3146a706b274a75192d91abc4b54e8d1462f4d6cfa58ab33c4f8c56798f6319e4393e5798f9360cbfab6a4cce5f1f)) (br 99 (k 7 15 0x50e3f1d23a1478fc750f67067c7e3a9dd648fa5a25aaac7d37aca672915d4752623a9320d439da92454ad4a5964749686524599ae999b3a576312783185af956a4ccc558c7438fa9b2f09523a96c7ca6c66b224aa4c7ca4a3f2b0cf8e8fa46abe56a9b3715256b2c4dd4920ccb1b88332ca24f8ccaf99e55904569e42b4ea55a565f23) (br 143 (k 8 15 0x12b4cd292beab175bbace475599bcec24ca323b4357d1c49a664cd566582ac874ad8a8c936a318a54e0c18d0e55a8e95d0d5f2f28e2ae9f8bbb39dc8c99c62d1cb3a7f375793f51d561434655e5497b574dd9632c979dd4b59d3747c8c3f91a8c952525565981dc6bae93e4bd7f9583b98d77b3c8c932cd5e9710e57e96359375188da56b5e4c3be0c4aea2bdabf632cf33978c54768e4944bd2554a331d9d8a898a8caf6a4a572f2ae33a8e9ba8ca3d2e4613751ef64fa56a314baea56874fca8d64d194695cbe52cf0b327e8e51d562c71d4cc8ea8d9e152a8a32a188ce557f2352b4b15d545674aaca96d64c7a8e46a7) (k 8 22 0xa8d0d47454cb033a0d7f494cb8a857ad8358822792a9710647996875d8bd63c8e97a975dcc9aa757948a955d49a3cac31656a4a331b25e12f25a78aba732f98a8e55d3b4a465cabd3d7f14c9b32c8f69d2ebb865a7697b38d9ab33b5248e197154753549549438af21462af54933cbc97a529192fabcfc51ab22ff572f5734b447a594997d1e5611d5dd4795cbd598db3c4d95f4966aa9a8e566762ab754e52552e5251c95d664633cc54554713b526ba4d57a4d5198ecae5e19ea398b2f256373728e9f8a3cad374654614647cae3a28e96cad19474d653ca3a329ba8e46a7))))))))
(br 101
(br 108
(k 7 15 0x4b8fec31ed2351c4753548caea83298f93526ca92ccc349e4a8ca7d5312549c8d4656a28cbb54854c9490c658616a45c6562cf16a61a66918b593848d5b33d439e94366a430f1125694262887534cfb3a872f12f3a99f279289790e90c966ea3821e4a94cbd274de26b7)
(br 132
(br 143 (k 7 14 0x95a67114a451a329284398e9fd5412a974f90e2b49563d252588931496533b04fa535712a97252a7958a74de7e1269b93aa727d7a4b49d911baace950614f9271318a8ca9288ac58f23057a7d2e9b89da7cbb21c69a8725126c54c5190b14fababf8fa5fe5b4963821d3e63ab427e8b5d2751d95896d25313157b2f15d2751d4fd522469da52c51957acf) (k 8 18 0x13f919234f97b2f2329893f46d19315315497acf22a6293329cc54552992a62c70632654d25e51b3c2547da5a9b299a853e9697ca55b0a39ab3d3e5992f29a8ecd6325ec3c25d4658845c54c52c4629624310ebb09d2c53e12e9d54a3a22a91a6ac51957acf978abb3e7e2ec12e32936bd2c4af1dcb693aa962a4a31632cf9b8b11525ea8d4e162acacf232473f0ad4c5195d98a15abb23e2a94cbd8e4dc8c8f2cf29cb10bd91986b8aee4d6bea0a762f55d4965e5453b57d55bcb1492a8b5b05d2758a48ccf4be4a98b1ab684ba5ec55eca61f2b2464384c58e5eca56e998bd15d5d919b89379597b1526295a4b29292afcce5e4ce7e4a61f13))
(br 137 (k 8 14 0x15f2be7e90a874714e92a424fd21a3a2ab7093abf3d14e5dcc42f51631b1642b3a4a28662c95219fc8c4f4774c56e9193d4c53e57ca3a4ebdabf3d16e91b16432905aadd675ecbc4553d57c4554ec59188ccdc7727e5f2b0a94cd292f56e4cd232aa5989f2bd6e27d6f2beda29da6a1d1c2aab129e8f672662dd23a3d3c9185d9bd23a186fbd8a0ac5a72f6386356d2f54e63d5525149aaa3296ca497a8aafcce4e29228ebdcf52590a7e9f10e5ab0ec7053a7ebe9317a24d3963ace50e7f234be3f11) (br 138 (k 8 16 0x49ca731d422a4691e5895e63e3e9136119e33cc79387d5b49d090a7cfa5a94ead14e63a263f4919e14ea91e4ad324890891253e1e4a75e9f63f3d14b53ccf9392b978c7918a72eca92cca4952c78fc942b49f978ac8a79e96290c8d3b24a98ca460ccf30ef625ea2a1cbc4695253a4e9f9591d8f93b1869b94b536424fcbe325989da3e892573114f29cb395b1416ea9618da4c94e5aa9e958ee47d3e31ec359c666a2f2a794f2b6442b24fb0cb529e573d12995cc57b0f) (br 140 (k 8 15 0xa7cac2dccf46c879fa6a33e572f29e99a76949294ce56c71494ae664ad4967a53270de1125892691b1ccf5a92333d4f1f17325f4358d6e6194e9b85b6cacf12a538c3a78cf5364b3d2d6a79872914ea7c7e6a23e931266794ec320c30d6e57926588c32c54e5d8a767a3f354f84966a4d6beb716b3b26e1c4ac99b299a8cd53aa227b3562b0d6626acf4ec28d4b33652c318692a6b2f95861a4a67cf51f1872f0c39acee430f) (br 135 (br 143 (k 7 13 0xb31fd3f0a788856913114c68258d1b9aa3a253214753f125b1cd68e24b354853fb5a7c2545dd2795a4d2e579354ad2113daed1c99505274fcec2249588959988255524ca73359289f4853f2245aa8253cae52277352f63acf31eb395ab58c659c63152539629f2f66a4944aa8666a9c5e99e7e14e94cf498cd65723) (br 149 (k 8 18 0x49a5d3749c671dc54a7caf0a149e222d4af9294149e625dc3b8cf67c1b3c27254a6b239ea9c2825aa4a9755d37246a79eaecb113d9893d4be4a14f3d556237913997a62afa9aa0a7633c504893267b314e66ac50cf9aa9aaca962ceabc8ccf4a93524667d357192a8255c98b2e974de5e55e7658867a5c772ed872c458a9d2788d449d99e929670c592ddd574de5f5b13b33e6a33d8a0ca4a9133d4c41d49d509129892aa912a989c5510c333d2363cdec518a8524a5669f354b88d3149aaa2629dcce1c495284618b59acf49a95297aa259c9461a9ec5ab89e98a254a998925ab93f230934a9622a546cf14666b0d4e2e7775656330c53e6b3b4be6f29) (k 7 15 0xbb30cad29c2865253976b7252448c959e7a264ca16e4f9465798c48c935bca4cf2652b35222a3ac258488a534b59d2a505293c8772dd439786311d274c59792a5194359cc59eb3c62d34a893a992969eca66aa90a69333549d3e4d49a9e49ea54cd5b8a70d6aeca494b3586b327a678c506554932cf97a2321))) (br 143 (k 8 19 0x1232a4b3123246599a66719a4e9129295c13b5d5995e5d97a970b11fd6641946873ea4e0894956691a5c2cca33ea474749e9e242bad551d4d4649133d27643c96821663a97a5da5c199068749c9797654967a5a47259987f27a8d112d349c43a4f330c95691341243253085092abd257231924487b48e9e53ed6a0a4b4737a7c24697ab49194e660eaa94a49194c44a52619291d52449d2644a46a149454ab56ac70c74fcb334d2624cde3d89119a4eacd33252b8b4d3e18e5ea5250d299fcf45ea7f4549646a70c640853aa45918d2120458a7d4226a5e9627d17aa74cd2a2a4b544a4acf) (k 7 15 0x4a4c198f2f04a8baa1cfd52cf2f6a88a7a19525552526aaed269e26aad9c4508a3aa933a1aa68e10ebb13b2910eb1272b39355dd394ba8ecf97817aa72d67a92a53234ec3d8954947b48cde21cbe2553e57d1d4f1a65a9521657694cbd8f2b14728f3d5259f1b0aa89a9fa82a7d1cc35385552d50b0d4f2554167a66484c70ea43a9c5b96acf92a5327))))))))
(br 98
(br 146
(k 8 17 0x14e9ba6a67aa451a52a59492764eaa45f49713a4bacf5d2b552af29e91a565f2b1472b54914a5494f5795b2b48e5e2e255b2b2f14f8fca626c723eb31379a8a1cd64697a564ae2e2dc5ba964bc5d6648d2f147a18a9d5d419b89553cd455e465ec8330d2355e5f2b14e50d194ae5f212ce9096d455419b887254a35397329651d5cbdcbe57170874a68e23c3391e8da6e95a1c8ca5460a8d218bacd5e27a22626b319f2b0952a54e4191e252b8a9b7329b37599514a53d27b5795cd419f5795cbc5cc94d5e5689c8d260a323cb730e6e21c9553c5c33e46619578b8cf97cac4e62f2150821c53aad29a3cd44f66a90b3c6793d9ac8e3f0f11f5596645d2330cb387897a9651a433726c909469ea52b325e94c4d6ed9)
(br 137
(br 108 (k 2 2 0x25eb7) (br 111 (k 7 11 0x26e41b1cbd4ac9598e968bdb28bd8aa3f2325691d0498aa6555494e4c92ee4212a4d94e52ce4bb6386522b4f5ec2c2ab65296aac7d339c8892a695ce69211695ce68a4b6825243ed5585908b75acaad945dcce3317) (br 135 (k 6 13 0x8cabc51e7a2dee62a653966b751e9ebd2a45ba3e57d479e8af2dee617a50ade9f21286a9aae1bcab5391e4a5314244995e509394c57b215bc8c90cfc29e472b0ad4257a2be572f) (br 133 (k 8 15 0x4fc9497a5493d53d671f17a9f95290abc4dc8751d7a9fcbc379194852949e9e67c94a8f575ae3e55e7e4a4204bb325362133156d145f4a5a6c648c855a2cb32f5460f96ba9d54234abd4ca39c8b3196cb2d5793f081568818cabc89438a55ac649ab19250a3502af47c5c2bd7a55c852845365a5097aa4aaf3f09b9b85e254be47abc9493f90d3e2e1425ed3c96cfe4e4ccc397a5166e55c5e5eb7094e3caea137f0c24690a96aff174784895a8f93a8e1365255a4ce7b2d272a1cc45d95a99c642365a4997b099f856a2ca2aab0929caea133f5bc918a79bd5c2b5459c8a9ce65aaa9231715d455379ea474757824655abc8f458c21f45337d748ca7294ccc9889b948bb8cc5c96a2b0997854cc57156549262a4a4eaace521113290965391a93cb469d4753cf63ec7) (k 7 16 0xa3a9eaaa5ac728f3f04fd5649b1e471f02ff5563ab48d2763e4296e18454ab6ad15a8ca628d2755e4ac9b2a4a72dd7a556ca2feb5d14aaa62692dd652cb4912351d6b5896ebdae86f48c45a94b5a4652abc4a64652a9cc92caa496b298649aca72ed362ed122ee3255e6656ade5b1712657849a62b8b1d498fa2e4ad1e292c718e951496390e56af65a4cc56a8ec72f56e13156976a3b1ca94ae2b2f)))))
(br 149
(k 8 18 0x9a952cf2fa4ce6a26b5b96c5d3f22b2f17159d835294bbe99217a54a8cb12564631d5524ccfaf8bd31c95ac97334cb355c98a8b23a3851b3ec18cf4e6961d5513c9631755682292a3254b15751528b239d98517552ebb55155c9aa2acdb652464adcc45eac24a88763e934597c7c8495b2b54531e52d362e29f152566a29f4d949754d44194e84b3c2bcee4b99e254b153c8e3f0f0a5a5f39454b6ca62e2932f25e98d7c8bd353b4a4bfa6e53987238cb7cd9)
(br 152
(k 8 17 0x29eaf17a9092951d3b48e9f0f31c29f0b9cab26115d8799f1b0acaa456a9f4914690ce616152acb0f0ba38b5c3c59c6e524d4c791a9c5ed045d464d56729f8a3524c99690e516ce4d52d90894993452aa5ece65f174cc45d374bccf419174bd375d91748672204892a55a12a54a5e53cc39ea9b351359e840c2cb760ca15958fa6a7697c84a6a6e56c5e1f1909ac3e32a4a528bc544befa96853c5c57c933134748cc96865a94a545794e54857c5d2a45d665ea8c9fd2c6392a2457aa4cbe3f0912185a32df)
(br 155
(k 8 19 0x55535538a937ca42cd73968b9cb53f9ac5c51d23639662bac4d84bd2cea596297b3aad8b923b6a7e48d59a48a4ced895653950529aa857c5cbd29cc733d5f51d594bcacaab2996c252114b5ae2ea0a7697c5445d594ee5a8aa6a2a51718e5b935535674be2ebb18d9aaca96a7aa68c745d5b7122f7f175b894a25b1755cc7a6acaa2a7b3985c6467a7685a120c34f5539aa9ab30c35ad099acec535672926b674bc9ea8a951779e95aa2a9b3f0a59ac84a6c5e330f097ce515484c92a4a3d2491adb298bab222e97ce632df23ed9)
(br 158
(k 7 16 0xb343d2d26a949294d58e31d9e24212f5d5eca61e7d0c72f549272b2b32a4c84379272985841a1f29565499a8a943d3591a9c48e53414cc9782bccf156d7212cc5d95a67aa4c78f9214ed2f0a72de9e61cd61f1909aa5f0f5263263c542173f217218fa2a59b7cd9)
(br 161 (k 6 13 0x242b731e172f2725498ecf46c9f98ea393f48f0e29d2dae8a394f214669e2f4a4accaab1d3f848c72ce2b1f49c2ab393253b50642848ab97d4555e8fcd54d49c30e6b3b4be330f13f31e168cb7cd9) (br 143 (br 108 (k 2 3 0x1214650f) (br 111 (k 6 16 0x2f41376d5cd7f16361556721dd924e533a4c5ca925a99ab2a3a5e9dc848ba7e63a425ea9f290bb28e2eaca7694a471924715058ce5552ee2eb3) (br 135 (k 6 13 0xa2c853f13f94a7284d1d3b50515252b6a72b0a32ae85197657adb0b29d5f51d3ba7a833526ab0a2b23) (br 138 (k 4 8 0x22e5e98f2d515330a0c5d1ba4cec63a332f) (br 132 (k 8 17 0x42d4529c91a7643a522932d5965ec712d46e929529267aa4b30bdbfab629d5b2565a2b571146a590ea0b5a51ee32da48c4cb49697acad27225f4b5afa5c54b2d8c8ad624952f70a28cb1246b5993931495054643df451cad4e56b52541ba97c21e5b67546da234b6b2347171b08a58ccb6cb172ce1637d1d56796cfc59e2e638915e9172f52331c954bec22c4b356541a48b3ab25ece4246b1595679cd24b3d845eb464e4bba4cbe8b5d064afacaacb179c8cf2a696a2a669fab23272da389c997a4d7463ab49d9d975a084e97596c5e5355) (k 7 13 0x1171f56b29cacd74a7a765b575a2ca4ae97a9f8a4abf5d554aaab4bd90ce4c1aeaaca7646d3964cae97b6107dc6e16433522e539024fd6663a364e4a74693a569554e453e728d2b68b192329489767d73292810ad24942a52934715ec98b851b3caf31c63acc486e6b095a8ca9ed62db3932529323492e6b0a9eba27f392b5190c1db5559ca428c99317308b1b26c1906698d340c5c53accdf2d)))))) (k 7 20 0x52d495153b48d39b28b39993f4ecad4ceb62bd6f57cad13a568bace5554fd3bbe8b127e9d96f215169b4f2529ddfc29d0656d6c4d53b47a9f6785c5c2aa9aa9a99a5a8dd3d5b9c9394d88125463c252341b3c4d69e1773584cbd2718e67a4f152522566a2973529f394a53f4856756c4d44fbe93a955985094f9cc5d3f11aa688d53461abe9f3529b2953c3c45d66a794e91b7c4d61e9fa4e5b936d9)))))))))
(br 133 (k 8 18 0xfa44a0d9b63571147a4a7e90ce49892abb474b2ade4b4935251e52c4f44196a220bdfc072328fd123f94e5dd0c34ece2f9168f9f88c92d426722673734d5d8ecfd6fab8446fe7f156446fea4aaf3fa3894ad4a71299895a50a645c529c7894a65092d50e5257150e8f371325aa1253aacabafe47b4e3ec726627f3953c9c21c9b2ae3e2f96b3f8286fe6737931474bb12a50a631f14d9c976a3d3c2331d51eaf3f5382f916c71dd1f170dea48ce569929f85392737ab94d69c995c68e15a4adf5a928e2d4a751e9263e4c538dea18f82df4b9ca8c9ba9aa3a73931a65eabe8f85e19cbea786f21d4e4edac29aaac651d9c856ce5652ec9d96a535723e2eaf08b9b8de848a12b62e93884a2f391565eaba4b5572f62f1d0bd8b91684ab449b244e62e88c9e7e10e94cdc4c63a6495b1749d1e223391425ea22ad3269eb7) (k 8 18 0x11f4ac4fe8e8a829ef22c35351e4aa0d5d719ea421534727d5e2dd7a8f8448b2db45e8a750add5f9e89ed5e4a55d1b625378cd4c53d2a50c84af97a54cae530f0b751e1e93a3ed937c17b554954e5554948652999b2162b8a525dd1d6713da3aa6539773f23c51e52539774f6395e08343b1cd31273096a474d319d275391eab05eb4d27a3a7c43ddc49e9249d3329e4227d1e27d5f5f8f9bf1109b11296a9a6495a8db6851a7c7f2bc99a9c56ac529698892b56e25b338c893a5755494478964fa8ebb2ba5749d2f47d13aa1aa8a5a555d9685dd163234d4b92ca415e94d15094e6dacb81fcaf56aab394a427caf29e8b254fda64a6bf1f15a47b1e9fa8216e5dab5492be5d93e9fc668b338885e96a5dccc50c7dbe4651d495b317)))))))),
(br 114
(br 112
(br 108
(k 0 0 0x0)
(br 111 (k 7 15 0x4c54227da24c5725ecec4e5595f9525a9725e93d23cb95dc8c5d89cac2a4ae4a13465aa28b9948a1344959ec2d1f5045f962548bf1e5122dca9282b14a82f6d2c2af2891499da5e9ba3e9713ba392d5bcc44b53b47e629cc8d731d17ed7) (br 82 (k 0 0 0x0) (br 107 (k 7 14 0x894e47b30427692a8844aa349968bcafd5f50d4d4be7a29a4e95b574b545988568c2bf2c4bb304b94f673231824e53191c9d411764e9625f8c1139a4c8d722fcb12e4c14a8c4af2b4d5d3b2af4912a4ece44ad452d988bf2ae9cb04b59e8b9262b550c7428ead9a45f8ab97c8c5ba4844a7b4950539968a6a47494e50a17e97c8d431b) (br 91 (k 8 14 0x57ca6a9298afc3f89cd9c8b5fc8d3529a9e95a5eca45097a48e5b17173a095f94854b3a66a5b313049ca53238bc7c25226afe922564da4d7252702524792a4b9ab8bed244d97ec8cc50a292949f4b95e858a92c6a52b996851aee970bf4bc63a4a832335a5fb2f315093d2c29297236d6c50a5ab4851a855228c975ca53310b58f8d24297ac18bc742b69712f1f12f3130572538c10cb314a897165312e542182bd13e31c7c8bcb44ba864b0f) (br 95 (br 148 (k 7 13 0x5753d099d2626c0a4c6196c163498d9dc1b4898d92e9faf53b186bba769fa471f13f5e95627ebd61a3f0f1235ec5c31ec0a3f252544b71a5ad253da69a54f5492d5824ad134ed2d4f495b489351d0f45d3b47e631d) (k 8 17 0x14730c971734d266173812ee92a08939cc8cc497252d6ba4ab29c85767f494e647131499ea469285189ee3d53b185f233054d9ca664953d0ab30d5348e7a30e4e51d5395d24525729e92325d43398dc749da4ea0a724aada05392a89a8e3d794e67a5155747cb927e609736117224d049d94228e473992c5c47d45b0a824748fd064aacc3c9c856d131b5de92225799e89dccd5150491b02aba7687d646908da978144b32a8d24a89633992cd41d4b12929cc8d358991f4ee2e87860aa258912b92a25ade4508d25c8ab8e250a252644cb9586776908b93e8124d2351d424f6d339058da4c1aba722be9330d3548e36a8d263b310a2d25594e646989494e5594ee268fa1e4e62e29ab94e4195125d889898b13349a50d24a4db4b4a72dab42a8969334a144cc63b2d)) (br 85 (k 6 11 0xa317b0b0ff1b43c5047921d7209691ae57a246b95b531968ee4a91353c7423d5f4bc9f8e9571124bc2d1b5694ebb) (k 8 17 0x236abaecca2ee5a3ca2446c60a7254913575dcc4a309f2d69a226b613f8f51c939891f215825ac7910b49ca52e9188917d2f47d5b4c42169e97a3e9722e9f5dae42570b22d124fa2e45e6225b0b23f175ca3c489464f89347d729512e5497a4f94612eb5388692f49321c46d26975c89728c34aae2a57ab9448a327c498d2b94a88ba371f43d2f0ee670ee6f1173d8da449fc9f5689325c875fd3f23696a7d1f13e8fc7496a3e4b53f1742c4b9268f93eb9054af52d47cb98ba5e26d9f4be168f097cb51f2f4978b88f224978591f8dab577252844c48f97a44e5b258b84b983254fe164e50b4bc4e6271d47d4117a8fa3b0f2fa17a8192c5c07b1343e4b351418e9358bcc429b2f43e168fa822662e2254d1ed6d0b9c7cc63b2d216305694c63aaca2e9aca586a7))))))))
(br 113
(br 107
(k 5 10 0x2e66e6dc844ed5f27d7e619765cc7ca3a2a9791b2b1325c97e544ab26d8723)
(br 109 (k 4 5 0x1b2ab48461973370a15ca764ed112bd8723) (br 108 (k 4 8 0x2ae965e96a6497f131424a97e64a6f27) (br 111 (k 3 6 0x13a5f9865dcc537) (br 137 (k 8 16 0x2bd4727c2674b548fe4ecc352d69304bb9aa4e4d5114c53b091bcace50a62abd2ebe57d351529ad2eaaab0b09864a26b554092560942184c1949a14a56513bb68afa6d2e62908a6956a994b9da8f311832924f219bad45784495331204a14856a49499284b507d92aad8249c9b5c8af2e53e11e6f2bc9f2acb55d89a9535524e5113e651bc558de4f9e49898290ad5872303089f57aea8a8d8e62862a1451c4fa8fc94ae95aa6cc5150449f48f47e4a246628adb445d239893192e5c98a2a29b31456bf892464f9268bded1a08d4094a9e9f440ab4529c44e96a4c54a8915e3794e5aa9ea10fa5aa4ac19a9471868da3f5f22e61a73232473793afc5088dd7d4b48e4e534aa534e22daa6cc495468a125552c9) (br 138 (k 8 17 0x15737286a4a4a8da564b4bf324509928724d2f2564daad37a794b0dac925f37b1ae46097624ca0a84ab52d3748ca1afcc95c896a833d5244d95325578992e447ea254543a0ae33d52cec64a6e9183057e5d956b91a47d14e558fe9b14b4dec2a5bd8c92ec25065991e48522c8fa4a7fc69494958d2485cc94da29f3d525952654145c9bc95225864327127292b693455ada6d23f2d2f57217a91444b8903255843697a40ac2b9448ab24ab6af24094abf1565fd848917e55ae4fa121204fe9a8915bafc4da6a93aad5ac3) (br 141 (k 7 13 0x186764b4ad61d542755d2f4ad61d2448d6e649765f8bf61cc45cada2d43f8be53d3337ade4fcb4aaa9a4eb24afade6197723096db5912e4cb37afe6225ab513196a5c9dc8c37afe4a2e42a65b3149e5717) (br 139 (k 8 17 0x27b2d09d5b976224ad2856a13ab72b444b244693ab512ebf48854557b690a9ea44fb311924da1c4a95a96a7a554aeaaa54b2411a54d551250ad499a73232db412ca26859284adaba732d988286aa64a46a093a96cc45bcbb4c65b3da2a944ace657d2d5050e50d36262b757d5b2a32b2bf43a78a92dd5f50c90afcc948f1629a96cc7022fcc948eee28296cc525b68bf504c9b18c95a5415952324a95cb496a84bda292d28291aa49b50e76b927625c55cfc4da7c4b67e7f2fe6256d3b58e9e48c9b32d3b8f85bd154f58c47d5265aaf3b928b515d4e4b2b0a3ebf17250662c9a1b0c494509729ea9b31a093b445924f5254ad734ec30d4d4e6635396890a5a9ccf4b90fe4797e2fab65ccc64727) (k 7 12 0x17f372f49b92f48edaad29e61a469aa425154397d5493a6a998a1c9e6e97d242b53352676254ad618a12b64f1f13b5155e48cab618ab2fe4f2528a91a660a11f68b415e4c3496da224448ca38b24a9061095655b97e6493aa1ae826acaa52a444c94651275b97ea1968af90e55d95a10bb1c913792755b31)))))))))
(br 109
(br 107 (k 6 12 0x115306769f94d50579989731f1439bc852915b3f9314dd1b0f2522347dae89f2749b1c5872311f27d3d53e871b) (k 8 19 0x2793e3655e8d22e959b29b37c8d9be6c8912e66245e7e2e49146cd95289b8a8cd4acdf06f9732b8b85cc5e5e9a9b2234cd8f8df8da9450c86adc9b295726f8df336933111746d9a5e9ed42264a13652f411b2318334bd44a522f532a73652e2945a6764894a98b04b111a4db34bd5089b5c9bf370bd9a91a5b8244d2248e23c9122bd328d14a4897a15e8d4c9123fd449897a6195f350913489d94852a44f2b765a6e2bccd4792a2dc52913312665189731d32af0cbafb3542252cb47c478a56593b8fadd730f15a18eac932ad528a12551f23d5e16e5295a55a84b1224c11424ad1f5b88f9f43d134bd4f5833b4d8b726c273174da6e959494ee3ea16684696e8347c9b43d8613e50a6c4d91e95a3eb71364784da854d8f9fc3b8c38f90a6c9427908f4fc9f1bcd94da6e3faac2772b5bc3d7323))
(br 107
(br 149 (k 8 17 0x4ed2f33c525a2ae96b2307b33c816896a4c8cf15c6f21c931124a9326094f435da6c4854367a5f1b17294b2cab16a538169265769b4be47495044da5f1b6897260db44a56d65a467105352d50e9294c8d1b68a344999e2d6b955a364c4b965c9c5894216aa15550d1155dd2eada9a53c865a8be91ae6422931522a2fc852312691ac6524e55926d4f2d521608b99422da469bc545655e67ade9bcb45246d1ecc148d26679365cd235dc84459269dca5a30b) (br 152 (k 6 12 0x26cdf2c4b91592e4df9d96d3049b49cdf88b0cab182909275c94d47471589420170ac6723d362b51a4be4ebb1762151a23e57dec7731d36a368c8c50d722d4ad55622cb) (k 8 20 0x49b4499304b90a8d25a22229144a524c9825cb0c6897294d2c26cbb9d96d37d8697c6c5268a2ef499685f692d15e62260855d45a8a86d1949732308ac452f24d425ca52cb24e6f90e9797222aad524a491294ab248b44991a2c1286b952d86558d12dab51594ed6d49cc6344c146aec52551485594a5a24c98218ed12d49933d469b0ad6893260972c3172b6aae461a349504c1484a4a249914dac93991a8eb19219dd0c22ad10d191956a11a2b1a4932aca82609736d2229cc9cdf8d92930412351eda9dd262a4ee52d185888a2aa129ab965cdc42d2754672a49272471f949be48d0b57c7f5452750491ca4df0c39da3691c7da33d13697a4e1749498268c44b9619562d2aac4559525214e5278d89324294ae49795731cc39c93b94b0433e4294b46162e5970d)))
(br 104
(br 111
(k 7 13 0x12b276a09222463e93a23232629fa9a4f8b51e48d07b9ab25379d851ad59e09357b244fad44fac4b92fc445395dd464fa2c3e93e2fd5e5caee462ed352762fd773916233d772126e2f1307b5a82be5b13508894fd9227ec99585a9265d99e88c4e470b)
(br 134
(br 133 (k 7 13 0xaca22af2c4c12a2c716e2a59e5d89b14aa713c915b58630ccf14ec72ee2693852a2aaf11557b1c5294e57ac454add2750cb45c9375552d94ae222729b49274ed3f4f52b4b4528bb4499f29ac84d95e93ae32d13389da493d5525888bb55642b50cb20ca9619228993744ca713b49e5e23eb634b2c899265191ec7528f614e88946c32ed1229f69615792d3752cb71227392e294ad293cb55d4f4b4c862ac9) (br 151 (k 8 17 0x8fadccf16e45cb752921348b71fc8d3e90e4851522a9fca5222a464add722868d9fc4895a15c6333d5e5caa4244a92e5925a94387adc4ad43948c9b28ea3e90e8d988a1a66c90aeca56a99d2c54d4394a732d93b2c5ce7693a9ea18de12f3b08552d2f4314b4bb2e6e8f89d890cee86b6ab32d41857c831aeb73b0fe2985bad89637a964594b5cc8935d0c9da9e2591635863d0e96772f6909464b52745521a1a36998a75a533a5b2c9d996a5a373714332cfe469525bc7d9257d9715f4b46d3326296a76aca43432669d93b5652d48686a715922521a1cde1ec30b7264a96488db25862db439697293893ae56abb) (br 136 (k 8 17 0x9ba6caf13b33e6e8b8c92fd2d50d3752e4ecb14a57a8c5a9524c4cf578a94e54ab6ac693ccc6799626ecf112c1296a0a6f314d89b93c6c2bc7d6496a18c9b03d9169b50e62bb93960a7f3b136528fa9f29664977175f83fa7e7b25a5f1b434a95961929bdb54351d8e10a60a6ca932c9325ab50b12953693afd9f13152938a52a454d2d2ea080223fca68622e4ea51f494aa472529a1a4e896482732d1455552d414292e57a957ec3) (br 148 (k 8 20 0x1375acbba9f1f24e3dcb450e624b5370874b96b4b938c313761a3f43b1b2c30e860cf65d0e4e87a9e8b1860c3a5d0e4e93083aa91a53e829696a9b0678c7732bea8b12b5b0d636594ea78cf0c951d59a1ad692b0e6e17e5ab2ca750c61cde4e32c32587772253f3063e17ecb29d4327e60c7d265049bcb4b54dcec9da3e8ba1e1869d90f3747d1765a8c5ad7e4995e53d259da5a0a52e56952d7e52d6a64cc46794b3b1932765ccc9da624c73b2b1866599e25a7f14e4fa342451a96a6c46a5b275f93b45c9f28c9894a3fb2ccf31d6a1975f5ee1e23e5797e65d0c7115e6596b270a61eaa59313296a0a5a24e8fcec93c4d2bc38b94c513b88a196e93b252dce982bb) (k 7 12 0x25a64cec5fabc54e5b3149c8f95e4cd1f6493b8789ccee5ac30bf9d89b9899e63931b492d49cb99c976277415a45fa8664ce5871b13fa6a36aba862e4994b6a256d71546c243cb515f4cd36a1ae4bca9aa90a72ed6e2448f5491ac998846952c94b45f992aaa5a29cee724e64ecb1529ea9a24ea9ce65a196bf30d5b196c9af97150e9713)))))
(br 136
(br 137 (br 100 (k 6 10 0x6533a2368a9d11a3ea924fd31cecd4988c31f491a668d1c4adc9e8a13b6956d311f66b6d26ab2a7f7d2d2b8a729a856c9a4aa9545b096917e50d6d23b6953235272a6632d) (br 95 (k 8 18 0x1c69244ad4790b6a164415f0c93e61d7565bc8a538a428d2621424f137836794ad68794a4a5cea7426b794e542c888babf791c51a142cf4c4a54edb4485394d4fab69214693b7d067a764fd757d14a988c637a2e8daf98d5764e11b314e6db730a196ca1a6ab2a527d253791c6ba2689aa73791c475b68afaca94de4714851a09b27871a5846cf2529ca953b6928abcafa9288f929bcd7caf99f431c6ba2ae9b1c48d4e8508a29d2f214d3a8d24a71b684ed152193c8ca283eb52c2d1535be9354e8b4d1452e36a2a4f35b6cdcb685d9345dac6d227667d0d8b2853114a5d4482849acea4ab6a629b23527ac89ba353549e7250e532d) (k 7 14 0x1129888ec315ac72ec0e465519262949b42d865488922c2ca623ea6d0b09251aa5761465693e9b18d8e1869f13ec123ec746c8c26d0e4584c65a9ba1d7612d47d0ebb518fe0f27d26d3e10ebb2954e57891a74af27ca32a4a567885d2c98cb52363ad4529624f8c12a536039a724d2755a60a6c9328d8e5384b59e9b22d5e274ad2a4579532d0af294a92d4a367cdd96a1))) (br 146 (k 7 13 0x5fa3f3b07b9da8e4fcdc2a487d8d9649946af2c612d43a42b1b2caf49c9c9ba3e152a4ab294b2ca3578a95264f4319e5790e4de4f331425aa1e4b53793c2c25b4323d3747cbf5d8a1a7e9b09fa1ac6bb0af5dafca19525bc7d379d89bd0ca9143aeada568a996a6e6285c8c94844ab34310e67a523cccc8ac2e1e31a9da2a94d0d372871f9184c552896851596844a529d4b57ec3) (br 155 (k 7 15 0xa515ac32929cd145d997270a1b2aaaa2a6a938282cfa1aa617e64c550f9db2d3311a549772303e95acf4da4f1b043e868da678354cc613a30d544e8ca3ec56764ed334389d6795ac3b6819f6561a8ea9d0d5f14361cec61abf33286bb19e4ed5961c6e5b31) (br 152 (k 8 18 0x95294fa2a47f4e9414689d99f0f286a9c5eda2864a54b0f56a5a52e4e4b52743b2c5054358e2e8fa6c18c8d2a54a439365da8c28345b68b690f3b33cb7ae854c3d5a224c92a65b3304bb3eb626d5e3b91e63883254aea8a96851b3caf25cb5236b69b5d8a1a756d0a34d88a64cb44ea34b75f82ecb75fd5bae95a9b2a63e2fe4e286b731c4eafd1f52c8c4a9068f88d2dd6d4b487ab59656c276aa149423e8a10a6da46afc27d232deba56ad454d042a62e31ccb3197963c5b1bc9767cb5371b2aa468a949d929184d6d2c91925ba4f551934113b9a97f2fca7a196f0f2868fc8eba32499a968d0c91948d87ae6a5d0c4eacb4156c7708da5aaaa09955853aa726d2312726d3a2751abfb689b2a459553318a99d99f4349e5a19653a3f0f2868fc8d5ac3) (k 7 15 0x9765a2a499825194152d373b4cc5d82ee8b4968d5b9dc8d1b15e99a1cad894a72a0d7494aca4ed144696e54e34ad658bf5053691a94bea765b9438793b516822349d2fa4ed157e292ada873b58e4613abf4d846a95522770f5066ac30872dd962d57614e32d55416195b27)))))
(br 138 (br 137 (k 8 14 0xcf19ecb0cf5369290afd4b4e414a48b3d5f50cb44c5499e85253961926632a53a96b2433d9633e630f067d0c6b1f463b2460ab626d358f8fabf09b63a6aa1a494d55c2ed5e6399e5089b5fd26d217e2fd429b53467a9b3519ea99cc8c50d4d9e8a6da5796a66a286b2a9b692fc33cbf49646a10911566ac9a482853656d499a9532352c5266a54b267243cbf15246e7ab68aac998cec61579676d23283d2874d1735d5f826de5490912c4a5a1afe5a277354b55f879272a52d53593290c3579465259e59d432873915f52686b3c8529648af5fc9b24c7f1373f584a5a46cf192cb0cf91abe65c85430b) (br 152 (k 7 15 0xa1112bf19e5a5870f504196b4a973b5c55f9e822586939229d2ed2bb6861a76bac905d9973b51d355c67a32ca9b0d35b68cb4952b272a7c6e5a46ebe0cb2ee7ac914364942a92768217f3b13559541a1b2e1f172d25a54b5b42ed74b8b433d6489eb2682276b89925ca82cb2ca64cae1e11254a72cb4ad432f07f4d52757d92878bf43cc9ae95b29) (k 8 15 0x42cbb2fc50d379197e15542b68d2505494a50b4890f3b21e5fae45fc9c26f2324694afd0fa18b2c309acdc9ca825fb0d0f9d92fa585fced7626d0f17f39192508c161d5ba08c9284ad536a29ccee4625b352e5418d93b52c9d9432f17ebb46e9e46e4f1f0909e45197f69286469684e62e2fe52cb25a5f9969b24c63894cee1e4ee6e96a470b1925f9572fc34b252d9da42bb5792f21e9b99f0b28c9315ba89929b951659513261694a433b528526daaea7ac94b432e7694c3c47d6f232fd724d50b325374864f2b))) (br 133 (k 7 12 0x10f25aa6ced4f49c33c5794367a0e4619eaf29cb1304cb508bb49d6a25aa518f3f15e9fc8d931331aa891e25b2744c2ecaf36982b95a893ad66e040c4d2796b3c3da7737224c1508b716aaf26ec319e57a7233d431391865b0e1f25) (br 135 (k 7 12 0x2de62579732349496a464ed438f8a1a529197eaf2471f92b0c26abf0859ab0e4230c8fc965313054a755151cb7988555865ccc65e4c4b9a0856a7a67cc52519f132632f9089e91a96b24b91865ca97254ae2e44c2753d15b3361a562753d4ad5e5c8cf89c9652cb) (br 141 (k 6 11 0x273552aaafb25234b49d9969692d2a4b9988b92664227abf4b67226ca72fccb49d432524b294ac67811d7c9acc44d53bafc7d7e50a5a26b2d284b532460a7a98cde4313) (br 137 (k 8 20 0x4c547262bf4e45c830e3e1186a989435f09b5f98e631c4c0846b1a5896c9dbe98dc4a9b4315e67b2aa94d692162dca9b434d4c4cc6d233cbf09daba5b31ac9310aca6d3b4313adaa344eaa4accd6732309ed7d9233e6e19e6194b793265a17e5799e5dd7d392beab979184b1969494b4b1a6a7b43159a1a9a9ccd46197727918b4b253724ea1c8e8e29a969872ed4d9ed0c33cbb9eacaabd7c1548d648c14c66e13b794f54d9196150d4d96a73359dc84919a19682c6da9e9529ac8d2d9c850e7650eae57c8c2fe46a12d4afa462a91a93b244d91a648c99acb6431714a18c3ea6c6798263a36465154d4f41876fa19768fcb57e184bb49d6a29a91a8f434d45549d922af69194609466399e8d2965188fd2d455d95e2ed8e33d96b52be9a9454cd391874ba18ccd3446a6b5d98afe4b29) (k 7 11 0x325414c52725b3b27a326be2eeaaa0a5ac30c94e662b1a4f330c9a6a72536872305cafca0d7d96968a2a7693b2e9628c65ae5634ed27958bb15e9c9522731f4b577312724b6633b152910ad4b4a1cc53b5d96eb99188f85bb2d1f2be864e4af9dafca19454e5414c53b1e63e274af5fc8d8725)))))))))
(br 101
(br 108
(k 7 14 0xb91731f23f3d16a64c4c8e9365c8a8cd48e93a9e99ea6d05562965ca85611864d972a6d056a44cc316ea699e55c745ba4e2e683175f8a6c2d414be6f251414dcb592ca45a99226f27122a6d64cf9485359327979295c8bf142c98ea270d09d0ca93a3ab55044b936449225592abf4de4a44d372955a17e9bc9d134755b33e1b11)
(br 136
(br 100 (k 7 11 0xa5152938836195f551124eafa50b0a5f52d152a14767f13167ad8a2b0d1d9f8a18a88d5b53328a8ecfe274911222585586ba2dd352a63a1399da66bf586da4d48d2a48baf299db4a1a4e54cb51d89cc49f94b5054a2466228657617611224a54b8d2268ea626f28693d2cee07bb0b0ab9d6cb9927b0cc4a60a33117c8ea5c46a4ea55f844cbe36cfccb0d) (br 84 (k 8 15 0x4cc2750b4cd8650d3f4cd9a4fd0b8ec3c59e96a1d04939868ea16b5057ceccd49e172d0692449b2768e9374b2956a284b51c68249c4fca59d99a93c2c9de965b0d18630d2e9988eb0d2726d12216c328d434cd9e53d274ed298aa7e56c61cfc6196acf2961b371358796aa0a5a4dd2715a44c3cb5a594b4b4b59d894c3cb54dd2d9983b95ba126f6509b9bca61b3127ea5a6252ebe5289899a57936a1142452768230d2f9b85b6624fcaf56b0d5f0c34cca63295ab787c7c19f375089d4cc61a67374b5561c43f99e478a655a445f262691129b2956b13) (br 68 (k 8 15 0x4898e4ba6c8998d510874892f2723449d334754214b8992e9109d2b523271371d12ec392ad48e89350d3357e4e23b494948f0e35524e2351dbc9174e5272d8cf4ea8626bf13f5a5395e5555092a42c5a5229fc4c48a26a1c9cc392cb442d870f13f938c224e30a72cf5a542474c349e4b371364d52750d334892d2d42b49d2351d5fa5a9b92d2b4914756aa189cc415a41ad6aa126bf4bd422d45aa2e97a8696494c34bd294e66e4a61f1f) (br 64 (k 6 13 0x21aa143c4ec941956a09733d7f2547c1caaa26acb31435421945924a98af2a19b91f879a414aa18992a8685e4759f92ea1929e498a1b39) (br 60 (k 6 12 0x2b50f2d4a49362b59a52a844b885b34f60fe49a524eb352212294a5c6d4fe8a45497618cd4555993c941d64eb68fa30aca528a5488752859b0d16a488ad10e4d922a1678a24b4be368a12754b13) (br 56 (k 6 9 0xa123498976b52ab0d43caaa6e262a11431524849868b233c98922b589d24568cf89a6214ab54b61b29) (k 8 17 0x262b543466a545949d569152764a2acbf86866d948d15646a7515a4964988bf4de1a4950d468ca4c6aa234ab4b88fab4bd2d22494b0d4c4655a866a1725878b492f0d96ca45299e5e49d2831592925868505799899e390be67a744e8aa75454274f627425989414dd314359e47d694de2a49a49414dc50d27988af6794b130c725cea26aa30d9ca849298611aad2d24da54655f80a6aa2891aad2aa28a54655589733c5d097a493b30ef298ab56a15a5195ecf29424ecf25d7f250cf29627552aabc94a24e45b3cb4cfc9792ad44be960514e91a8eafcad45e262b51d5a889a7565aacc46794a98866a2b695e64b372b29c88b99e5b1593a8c2454857e49d3baa8b54e5334966f0d1495fa6f1f5084a91d3354294c961e69)))))))
(br 100
(br 134 (br 133 (k 6 10 0x61432a5649d69b0cfd15286b4a2b7124e539430ef3f27e57cf5864f56a99a2b2107f28d33509025851590ce44b8c0a433d0c3afad3619fa2b49) (k 8 14 0x48493a7b49115a1a962d6573115961937988b5a4432ad64e4dd1f4bc5351593875294b9b1dae8617f3199a562674349c61d7c93d1c872ae27292362972f25f4326696a375f626622dd72b695f21cab2deb34129a999775345ca573f454549564391aa5a093fa49654553d98a7243cbf4ac54a8693a95211495cd67af9722a54a2455d2d52193cfca1c5433b5f5491a5ba873194cec9e95d99a362829ca527b12257a5ca0a72a50712565226969605399ecc42867ab08ee95e2552186da2849124c61a5c5f1b56e57c5865299d2e4f1d24e5a50f2fd711dca68915b85ae255293cf487e84af85f9e88b790debb88d2e712b8c56622672744d71454456864cebe87cc65222b311436951598b12a92628d57c68d152ee62c0adcbca636d12e2555f528bb5bc768317)) (k 8 14 0x17b4fd6b9d96e4ee531d4ac2e48fcf6829c84cd7338a825ba6b2b989334ee431726246a524f5314a53793830c8545d279e8aa46cc54d9a88bcc52127f391179ea524a8ca50aa63b13157586924fe262855525ab94f44fc659ea9250847a94af5cc4e430b0a4a432b11da4a829691a9149ca5509294844ae3a93c7d7215e45ca7528af4fca55094f25a4ec5d222ad122dd275ccae621234910ba4a42a10c385a4eb908da873b9aa525589aa4e63234a961cc62715))
(br 144 (k 8 16 0x86a5c4b9cc8bc548aa4a8988ac4e6a4352d43e1759169456264564e791138ba8e86a3a8aa76a0a6f3922696a5e85d2450e1a9384b67693c351b9484e51b16f2ba0a6e87c363a283294762a21f29899414cd3b4b443cb5a19768dc9455a5b138b92b49423d4a4952eb516a25cacc564b0f85ae4b2af24e93f25c7349cd2294f244d2f475374350b9c85bc352713743e1b1d0974fd3149d3b92c5c8bc4c25e4a8ea26294595a9252961f0b5ca043992e45e2a26b1324b0b43515ac8a525d1549cf24bd0ba484ed1b86a569284dad50f4ae168ba5c47e2e89cc4a0a6f1510b309b5729112d8690d495568ba264a52f9b893cdd0b8a94345c9e83e91e974564b0b87849e3b0d4951f4d45253d96a4a86c2d1726e27b2d4e6d287c4c8fa1a4d66ea0c554299) (br 148 (br 76 (k 7 14 0x7b2945ad85410c20931bd2e8ac3522a0994505615461b4910d48a833d21e5a9c4544792361e4365a19ec344c9b5aab48e99a4354a953220e337b4a8249d1347e5a12e1854b0d46c2961a92c2d135a889a2a7f24a52c2e1eb9) (br 72 (k 8 17 0x5ec3c15a66c950d4761e511866792543486c761e6508697a4a9c46587d0415a9e916a0c951d4361e830bca828ba5c8386a3b2d06586a6225c7b25a3d9d4cf4a8b4c752d2f512ab0ca26245ab53d2251d2f5419280b4512dc7f3dab43d8d45f13693a5c751c430d27474834b994a586ad41acee9585561ab510d67662bcc3c86cb55a25aad2092524e89c34ca8d1434c64a0c3a5a369592b4cd6f25879258585fc950f898878a33110b4b5264396e978692f2170f2d6a3cdc86d0489cb62ab9) (br 68 (k 5 7 0x4548ec4c87c7c22ab9106a221e5591a5aaa66325) (br 60 (k 5 6 0x1155cc945cc343d92e6792525686ae62a6121a71) (k 8 19 0x46c955552419b0d2088d52d046195e14147d871d2884b9459a22c8d52a54ad22a2154a12587a1686a5d15294a210897454a518ae487a266693644e3a1448d12b55d05378690d1a96a157410f48d25482274b55683f8aa5112ea916e75215733114a5c8aa96a428c42549d214a20c31bc9586a4a4eaae82aa906434ad4684dc34b95aaa42b51a21a92c3e824198964a090d4c498a2666a349d254a58786787752a555620cc32952e14b0d4956a51cb717c87a8693a168695242a5c5592e5f96aa50caa0a5b155c98492a1aa49692d493e454914b555c846a54ad0548ea3fc3ca7cdcbf288a51456aaaae45aaaa219888790f4de62a920886a355521ead2d409e1ca56972956a8aae4c26909786a2644e2a11d44cdf0d45441a2a5c99427698ac70f86a569714720c9b2e44b2dca586ad55271))))) (k 7 15 0xa0a84c386a3f310af9873186a4eab2d52d22a8fc949594152d370bfa5a829bcc61b1d0b530d5f50cb786a4a30cab1c4b78ec3c4b4a10a9448b5286f29ed7d7b98c4c5e54d5fa3a8a94d9692516e2de1a6262a92925a3cb450cb786a3a92c3ca8d56621536747d615551549d4f50d254ac26d4714d3aade1aa1a3e8aa4e50e4b31a0c5c92a2a86aa222b372954228556afaab0b))))))
(br 134
(br 95 (br 139 (k 7 15 0x1314a4b1324df222b59119391a12dbcad21825b5e673112e48897248ca466cabafcc5366fc4c4a4b94e4c937e26a313331d2d9cad26485bb045c962a53266226ccd49e224e43ba5a50cc49cb2511519bf1b2629d8a1d05314a4b14456d4d943225314a4b1446a24c4c9468b5939bebb11b4b53164ad2b0912a89be26664a633b37c51992a59bf1f2be7294898b248920622c3) (br 142 (k 7 18 0x26f3b262a0a56ab162cf30cd9226458de6785c962750854f9172913e9f9168dcec58a36cf28d360c74dc6d3f54c8dced4b1364fc8b89ccc8d9364711248992555593b47cc91558626db22764842d5129ea4294b04b92c53713364c75f18652db25dd449d84b9d4cf28c9e916ab4ae363254947d1b4458627645a56b4a5c5f24a4ecab9996a64b054d33db2b713b44586999b25da564ce9727) (br 136 (k 8 17 0x1311d499921a1926cf0ea3185aa426350d7b15f50eee5ef5e3266293133af95f69c5349cfe76089948a11e4892c4c6224ea9b4f852a6cb1678324df98a4d171309b2966227ccf1fc37a6cdf89a8c5b9360ea9b66a4e13c774fd5322c224a533cde18c912549f3e89153a6c528f24483b9f5828d0cf2d99290a6727899beab053c4d1b49d8249d926faec4fc97469315e52a25a6fa829f9ec4c652a8da44a4ab2c92a64a94326768da5d2213393936914490267b0c4ed369389733d86d9) (k 7 16 0x58a6cc927664adcdf0fe4da4e4f99e26d5628e519474dd7d431572760851d269b1fd2724e4daad7224d4711a9f2ad2764c4c08fd052d4de873b27cab33cc624ccf4d889a4ec1469bebb1215c5314692a505714c410a28a3f3b3fd4490ae298c9c28adc2086298a6cdf5c85aad33171439484d21fcb737c3fa54368a24b9beb9488c91316498c9b23512c309b52d3f4de769398667a26d9)))) (br 92 (br 111 (k 5 8 0x4e559544528da4ba6f214c461a668fa6e95ca517) (k 8 19 0x23b2b47c568b6cbd1714649d5d734ed2d95aac4ad569b25a25e422532b29d930b36442c26e2b292a3394c65a4b4c125a8ec86fa2632d24ed213b96ca6aa4a5395a6964a454936a8a52a9929a1cde825253b4b449a5a9b56c9d8d296cdc4b66290c4c9093b94c7d6a052d7d279da3685a9c1fcee858d28313b14e528da2e85a6c4a517afa4e85c4d56089bb8b33b52431b3b52d1d49d0b3bcdc2873b2d891504431646f2d34b3b82a8ea9128d26a713f85c4c1dd3d2268638b12b696e93c7d921219da5b434dd1347e1e6cb0c0da4984e4b98241cac9b55a3e6cabc9c94698a424b4af24ed2486aa4a5395a69650c9ba08b4dc4a8d0494a5e85c849da922a55149c9b49a5b315a88991c3918c4dca785d44c148531504305465aaa556187295246315e9dc5c98a7290c9c1dd3b2bd2d908e215f4f45d62b8c2d92bb)) (k 7 15 0x45c2761f9268fad50f6190f25d5e5b849936b52bd76176ab43d6329156879432116e0aac344d311a49b5a92e0a744c9b61aac85936cd13f4c5864d95653ad45aabc972dd222ec67976ab5889b24ca318eab2bcb750c44a5a6ed9)))
(br 95
(br 146
(br 137 (br 108 (k 5 7 0xa130c9b47c499164dd0ca19428fd7c619119da5355) (br 92 (k 6 14 0x9398a2b290bd95e499429b98c8c26e535909b91a8e57cb552d5594d244a536c14853929a2c5315c6528ba7290d0d27) (k 8 20 0x16ab4a3a891d49aa3b594544e8ea938c2255825e44d274adac82aebe2ba66ac9f44d4744d89b3994b4ce6a3f8c293a451311029cab3ea244d474cd045956b5d7d57b7a462635fa5af69a94b9399a9188d2450e468ea6a93ce43f8613351a9a9231ec9f45c12b551c48e1a8a718d7b1dd1702f46c44fa147235ad111fe3f5f08d226ba36a9a9e87d66cd448e8e98d0d8329159608cf49cc1a4a732129266a3a24e5b292ac93a3a8f219e8b93c7349d129b0ee4f834de479224751c5367b04ec8d268b0b6184899aa4e2253aab13a16c9d39a8e2258c5b9c8609cc6149d3545d3990a8463a6a6095e3f8509cd56488579c5760e624da5591e44e87398d24c117a4ea3a276bb2922e4749d4ae5288aeca4c843c94296ce5154d8a4ab24ec44c14853945e4eb1))) (k 6 15 0x277314e52912257c449da42112c188972bb11191c550f4cd1b276a1a969489d544894a6228aa1e90a36c312345d355b541618adb0656ebe6193e94a6dab1ad6b1864dd2e3a45e9e30e4ed9))
(br 149 (k 5 9 0x247154a4df4850f46cd91364c52d4e5293666a939bf13) (br 152 (br 137 (k 8 21 0xc3036a6d2750d729c88d64c5c4f48d5359335028aab5d5bd4b508b28ea33d3aa12b6b21429d2b4cd2ca48f6eaad76924dd436244ea6d279c86913a49184a4a2e913885095b590eb394095d4e54b5e4454dc8d11a2048d2ad369d4b4ad15a2b65a91448aca732d02e9a6d2ace75352736d2665a94a9d176ad58805d9573bb4aaa5a94289aeb3a3a9f40bc391d6ba8d335822668ba34c31867122e99c9c66a2f3564c441169da4489568c918535304652b59a194892b49d8ea6691a9aa4ec1aeca44fd1755911305466188bac45ab049996a539864f48916a42ca53e14242a7cc345899c45579fa2f5f1794f572b6a222d51760a53894d89d95f52ea71b28cb530cacd75179ac745689b8e83d95f43e868dcec8dac2ab27e6a30460cd446ca6ba09b8ed7d2750c5ca3ac961c54589425c986df) (k 6 10 0x45c4e53b2ee22879bf2317b4ee226fccc519be2531137d371b13587a2a8da42949be24ec924e8920622c3)) (br 137 (br 108 (k 3 3 0x4d45698311) (br 136 (br 86 (k 5 9 0x7d47c3999a7f24e3095430a345a912485272748d5591623546a1176b1) (k 8 18 0x122939932d5f56d272949126093b5d1928d37c488f24684e8aaaf4ba8ea448d4493f48d92609bf490b1a4891948f24490252592711826f8df0551fd22ae9be890a329cbb27e3baac2d88a93325126fb06927d2fa458b4a24cfa4d843052316a8bd54df4d8938d88ba666fa6d1b398df2aa6fa6cf622e732153937d462469326d5b4592726c679833515d939361932726c8dc48a55266b555586523a9537c96afa5e93a6fd5752324795643d8b52aca367a46609bf49ce8ab16acf2bb2337c3495e28b495a5396f4c93eab226d4a6fd57225751d23b351172d537552464da2c42a72a30aa46936ab37ef24d5274e54f1394d94717126a7246b495e8b37c9aa661f4a76094f4cd9e28f5d919bf49b687b1174d8f649946cf0fa6f936a507d6794b5919f491373ea5a5e93a52ed2309be8912655b26c2a1)) (k 8 16 0x4f956a798735a4972c9046a4e8b26cabb595f2ac67ad6f213693956b96184d976b9234c94e45cb12b4860963559c9934309f9426094ab9aaabe64c9e2e4f4c345e765541365a5e93a791a44e91ac92ab391333c98218d933d162b09559ca7aad9ac8448ca593a6a4687d2358249c9d5885da369dd0c91c9ca530572568c916148572589834323c5c9f44791aad8aca4304b122a3e982589935e5815bd1550c84c9af8236c4ac2b5a9d4f30e92c94f44ed813267a0f234a8539bcc866b1d14245d235ca92df))) (k 7 14 0x5395b112d51722a2825aa8a66d244d92257d5622949bf23222969bf330a388a1e6fc6c9ca52a484ee2eb990a3614b5ca36c92b5218a9be56caacfd232941473b5c52925291a4a2481123a4a52ad88b0c52c9b5c89b9e942d9)))))
(k 8 17 0xa942c54a3c08954c754349e6226d0b49d3713f2390ad429e1693b2445c8b5fd3f3f93f1fcde8f8a922d3e4c4225234b51f54a171d28685a4ec114342d7693c84d95a91548d1d0df0b1c59222c4c62a5298291aa54387b0c60a92909b21dc6921461244c14e4d954891455214d9253664e484c18585887729c8f909830b11d4966249582a95daac42ca955992af053ac452c85925a8a526d42a4831c8d3b28662df)))))))))
(br 113
(br 111
(br 108 (k 0 0 0x0) (br 133 (br 107 (k 4 8 0xb70a15f9a2618ab9dd6f1f48515) (br 149 (k 7 13 0x1210b9a791152662a29118485be9e84a8aa6d1d5e0b23ac9ca8d3d63292b2c26be44509111a7a8a84d56d2bf0ab2f4c31e4b5b388312c75518ab2e4d12de7a1062c96ab91e44ba857e143314ee432d122a4abe5296954561554a52468a4445c95f2d9884bd21538ee519564bae4bd9d8a722c6b25453afca528caf2aca3ade12d326a949559092d4866265d474bd57a28b9485313461323) (k 8 17 0x295424c912bf14323212d3292b50b72f4c39696a424af5f896a9f0db49a647d4791898abd0930d0daa99c2a4792ad866897a698508f2af0f2c35f84d15ea75a9d491a6a8aa9e455234a68a485236195552d3928ea797f1114ba3a432d28f234a662a4861972b995ebf284449354a572b528e1c521ac8a6d1d3998830a52b92249584cb4a3c8e3e2fcacb0c4fe5a94a473186a0c94a622955993a22a3824f2241a72a3994328a241df4619e48d28e9712a223634e69230ebe41a8696262a3a729d90690d2cb929d6a11150d3d4e57f1f4ec5fcbd0d27a98943211724c54390a1ab5aa8a3cc44ed3d98c850d15f98a1a9cca5a64c493cf417c2fa5eee53d4e5baaf55131435435ed1e4691))) (br 147 (k 6 13 0x10d2fc8d156bb13143521a9a9b2b51ca3a76a12d49f8b2d1cab4ee5651cb75dc642cb2ba3931a999f2d273371164c5434f6f6c58b7a591950e76434bf2acb55d93113186a7b4748a7323) (br 149 (k 7 14 0xaaafca5cc451d295fc24b52129aa9b2d061d1ca5cbe63191478ccec2975148572529864856d4be2a68a1a5453952d3d2731f2aeba986a5c65219885c9572dd4798a1abf0a3afcb730d2a7934425586a7d2c2647daaac298c8612454baacac1a9719a291913f30d475063298c848fcf67723) (br 151 (k 6 10 0x15f5551e62a7a6f112630d1475cb1a5dc6448d19455722acbf48c91c66629d8bd0de55aecbf2ddaf1f) (k 8 18 0x1092a6b5cc44bb0d3b14b50e12bf17ea11532bd634e5472fe129dcdc556422fe6268cb4b50b5142409772d619294b6130d4542546195f473a93b5d84fd876310e499566199f312bc554cfb5ccd07191532ed4b3795352c9609127556bd28caf2a6bf49824d5657af455aee761569da8499618274a343aee8e0b35ec775097a4e93d4b52b6b1365dddc9fd1d6ed70b79ea8627ac38ca1a848a7a773730c5fa7b3117e68888ae489564d14ee6e2fe63092231f2122dd870d0afa2a769889f19d3b5cc66aa16f5553c4653747eaa48ceca50bf486aa68c271a42488a12c317e6898629d7a17a61def368b053aaebf45aa75b0bd57d2961aef4b09f6196a5ca3e849199fcee8e2dc30e1a2e6329514ea3cf4aba8ebf26230e33215d93130d3b26e98c25214567323))))))
(br 108
(br 95 (k 8 17 0x524b197664c9490cf450d1f92a7a9136c2ed5a5e85093a6f4948b45eda554dba292522eb22535512a9ccf4aac445bc542b56e38a4e69aab2536d222849aab4db09122d5b25314aa10f55314be4f49aab4db314d22568d9172f4ecdb11b5b90ea5c7c92a3f173989312797a1c49e568d996b74ec9dc5cfb13155456569aa52535354ee4a53494a42486aa53535b6ab44fef21f53b5754d2b6aa2b54da19672510b4ee3689a574913a5690b1155693aaececfac59b844ebe32eeeb721c2dd0eab24b0b8f885a772510f359394d524955144868ab9b162f09) (k 8 18 0x51c5a976e105da7e7a4953d5068a478c523e122729dcf5c31727a70c9d1336c1f49d2464a9e98a6d8aaa721bd574115a5dad4c9236959b61bc610c2a5558ab2ecdb5a99215544c953d1c4a11f5a72f16a648b52f4d397d1c699924d54752e3f3f0488a652a8452ab47d36e82998db5acdc2c7254f5566996a648cb5ee6f1789836d6aa585acbd9219d5623ea12ad331b6b59bc4d3623f25585494f44867aa4a842235f92a2e99856a8659c94a152682c90fa44d215694252ad428d1b446b243a2690a7a19255c94532d587c1aa685cdc23cb350e4a9e942d336e4e29689a42ad09b91b21444914fd5b5516a7d1929494b28d219b9139f92134e4f2513e28d215589d2351764b1612b7))
(br 105
(br 139
(br 95
(br 132 (k 7 12 0x1764894a0d28d29532890894ca225a9f44ed22419762351588877968914acbb6585926ae446949a6a5a951454551ab6abac524620c9f2ed2b3b96b48ca516e764c455c4db5d2541968810ca1a92a912d5970d) (br 112 (k 5 8 0x514b509ec9cee2da76c14e4c590e938a12e4b22e4bdc68df2d) (br 137 (k 6 12 0x555755352926e9da8eb199f28b5721d3f5d2aab1a8e2b28e4f8d24f0f62d9969d9cc132a19e95daa89d98a4a62ce45ed1158eaa9898abb2e6af97a3a98b58d474591155e564457727) (k 8 16 0x5550d4b52117a3fa225147f96a426f5dc3c84ed1d113a85092e7918e562749525cb3265760b7445465d8955396b0d284869433d0e2869422ed2bbbcc5254892b1d488942913ec9c4ad395089c93e2d1653f9d8bb9433bb18bb1429710d4dd3d285192ccee5a1254ba772da78951f4a13152522222a9cc35372ccee364b496ce53d02da24651c43f9692d4e596889bd775866212d444a1438735392e1bd472b12d2853b95d8c4b6574725a4b4d21e4c188aec2c9024aa768897750a464ea505da468aaeaa24eca15a89ea449892f552ba3992e8309da659688aee4232d112f4b6a4fa312192e345e966362852727a9b93d989644f5372ce341fc733051a29d124592249d464a9be5a11152a532b097658ee88aee2ab9))))
(br 103 (k 8 18 0x89146b72acb51210bb2f5e94e5596627cb1a72aa92188b1e123214f4a3a3af4a70a148b04ab0854face769b1475f5119c89b12a50adc92b04b548c9c106a4cb49da4f334567a0ba35a44834ae5e2764dd1c98a76831472dd428897a9190ae49f8b59029b2ae6e1376b62e8e889399d85b96a5ea84892545e96e4f94e1bd11558bd446567d06d21488a8ea95e9565389151ca960a6c4d96e55a56b999851cad470ab44672a3a6e4f1314962854b047d8684497262a1b49292869dc27ca3b5a8f3b44626314f226ea7a2688ae4c590c2416f2f968f2e1) (br 75 (k 8 17 0x59a1cb71fc5bcfc9f0b344a32629422769b12732e1a35942910a7304c92ee1a59894c359d235455b549a198b09294e14add41a4cb1e4da1b6f650d493868a2746918a85444cb12270a54de384711d49110a709423ba54fe15255966871e4e14f96f19233cc4e10a725592419fc70a7d476725aab859942152b94dcb53922315a292d4549f22b4f9d92d25a4e9bc4e9fc9f53c85aaaaba673f19696ce66210ab99235ce5a6f53ca1286b9cfe4e70cf49da469ca121724c47d4da12cb0835ca132d136a149e9e192a3976b924498ced279f9112853f21) (br 91 (k 8 18 0x6f4f42750f2f28d2113e13946e626f4bc7f438871e53d3989692d4e68a8acf495c592f1bd8d45561b685192a97cb515b184c50d4b6372f1e4954f515a7a949c96728d3d958ab16d1b6493d51c53d568db26be29298c2d1b2869986e3ca36c997897a7a909bd769f851c34951f4255253791b2ee5e892852327122a3a564f53f14754c8515a78c951c90acf4fc0896abaa7a2b3dc5915b69454fd33486c6514a92ce9ecb53348662244c914a9e9472b93ae420cbb3f8de2ee5e32d2b2ed3e28a5a9bcaf97d2f938bb5eccb42e7e4fd2b0fe2d6cb2ee5f339c8bb175659434f1965dcfc65952399769f90c4c378fe599522866f1fc9f09186dd42465b9112786a6f834a841992378ff5f196a4a229f53e262d655a566485f49d235f2369f51a430912f93a7210e2ee4f2f142a34f65ae1) (br 67 (k 8 17 0x14346ca344ccb02ce6286c6ccb33f43b3946455274c67a708cb89a426f0532431b55e5a13d4355e761666f13d0a2ed5717d9650d3c98a26545394b51b51531b788da5aa5244b953c90cc73e7084c5569da36c93845c9c291276969c2bb9393b42d1b4accb216958fce110b486bab9a628d8beaf2f12221469444e15d956222429c2bb2457210a4a982bb1d4e15988da9436922b94c49894709649fc5d8895e9331531b4bd21152508f23e94e29d923247d4093d2568f3b4d83d9368510a79079455962262242aeca928a8da6265942c5528ab2cc5499631576315676725521848bb32c65942c51395159284aac4468ebd0a92eeff21899c29f) (br 63 (k 7 15 0xe1294c910a8aae414a5cc44772ea122168da9e9889e45ae509909093852a485095c4b98998c28c95429c24c5093865a424a344e226f12f2792f89aac13c888ee5d4f479255365185dc44968fc852847928c955287728d218488b1ec9b1cca3294a72acbb31509899c29f) (br 59 (k 6 15 0x2543852737a8c938df134842e4914ed279093b5192a28c6f49e2670cfc51854a2a9fa36b183daa4911cc662a4bbbf9193cc84954d873486121f49b176b59367316b09899c29f) (br 55 (k 7 12 0xa5245734b442521599091cc912157711226848be3e98a4a9462ed4acb14626c7389af4e112a213134f4e11722da8c95a4a421c32f10aa348455a565a24e98cbd0917313484a38892116a9ca4313424a325596a7) (k 8 21 0x83132458cb278a6324b6519072f172849c23f17c4a86597ce61d4bb384434249e0ba89cbc5c9c28493d06631211c22fa8c51c4e7e26d3138422cbb270cc93c4c2fa8c8d89b9da6289896b251b26d3b939c24f9795c278754592aab192409335be2219325464c5908548e65dc867a4a8508851f489284819d93bb188318c832f166659765a9e442996a32554a2772f4f49fc869e2d4791ed212545d96aa54889106597a88d150d2ecbcbb81c5523e92240993952353d4dc8448a8e621e4bb2947d28a910c9b7ce49d2325ead409ebd29cb53e8b5272cb1973f0fcbb4d84daf4bb3251139c86262146295d8896b130fa48a8d218489570a7c55a161724d9c2572163f1c24898c469924c8bcab978ab2f8192414464225b314950d464ba214919e8a14f5213c92a9b18a5da423e8a15a8b5488e7130bb2d62690947093853e67)))))))))
(br 103
(br 112 (k 5 11 0x449424e9064fa572d12f2fe56494ea4f922496731b42d0d0bf92a1b09) (br 133 (k 8 14 0x2f2c3932aea6aa2cfc28aa12552596a728acdc4ae424e4918dd3c4fd2233919908914de5b311064894f9589fa5ea714e6f2d498c965a25f2b8a892a4636b913f27f37958c5496720a75797a9dd3e431312b5790a9d892a9298a444b6aa834e49da5b2b9b9592734b59d4f486af0913196a7a63d5358e4a11e50a2c2e8de8898f364971a4245fab2baa435316a929253aa12b314f579233f9c8cb85ea451e89c94122b7b4b4eafd3c4ee4a9a8b996c265727) (br 147 (k 7 12 0x1674fc5350d5dd563db169f93f5deb7390aed6d4b9fd1c428b71acab23d42436225e8ab18d5e44499adf9b51c88aeeab51cac59a7e1e53f44c84d1c84ddc438bf5392e51d7e564246954d86cfd2b9c98f4fd231b) (br 149 (k 7 18 0x2f51145486a434f152a5a2a97d1488cc49118a5654b3e94955d1a86c2429c8757941a497a9d8515215ed634cd5e4576f6b2d76f69c55ddd3b9b884cdebe594ab09655e3d49293412bd5f4ee7e484b2a77454fca2a7e84e4ca2a129da7f6f111258674ba39114565f13) (br 151 (k 6 13 0x13e478aeaad3b33d9c872dd4713729d3655a77150156cf33558d66322ba34fca7a8a26e53a7e2644d3f9c9399884ca7ca74d9134668e1d5720a751e269f4fd231b) (br 137 (k 8 16 0x133488ea5ec852f49ab6f499c98c4e56e3b133b394e9f0acaf4c52bd11145485338c9115358a4cd219edfd3e13e3ac6c834a4aec84596d733aa84fb46bddac8ae0ec60af26d3e4a515536ce26c7bbddac59e9a8ae9c1fc9b2ad3eb3b0f779ccdc4cc99a6b454ee6ea597b63c9f8d89f8ad7c8da964d9062ba5aad31b58d4b5145ea229d89da37871bca7c7c85393b94b425331d85396e2455f1b26c2dc8723cd61d93625d2c4da9709d1831676a5ccc5094e5496a1cd8b1b0ec1cca38dabc9b4f92109619b369dd2d634e56f0a2a755d2f6764d84b26e9733b3d1c26d4b5e95e51ca79d89ca6a4fa9c5164a5554d90a6a9cd1c4f9229ccdc4e68eb78d84fac6a72dc9da365bd1e6626e53a7c62ce62b3f) (k 6 13 0x4ec515154455eaacdd39051642c893b496b2af8cd1c86a8f4f09f4e58a484c14e64a86c249b9369c8ce9fcc42425fab3478ca2aa7a121598ca9f4733ae49b8a793f255253184a7e91)))))))
(br 147
(br 95 (k 8 18 0x21ce110e48d1b849c2b313c5b8f67754c204bd24c60a4287296165062242c3d55e12426461163ba7f0b27f5b46e2629e5a88733a130b46d3b2593d585314950970ce42d290ce567859c36324288b429190b48d1b899c22331b24b0b0c5378f643c4ce1a390d44d1105cc96168ca8621e2670d1ee244c3162747b19d4a48e192a7a2628691e57d430b21686b85234583ca5247c2d1348c4de160f70baf9254f68e919dc22e1691a3627db898c2d2148d254ed1b384386c70d9f85a932ae8bda7c2d09444e12373948ece21a5c93952d1198a4ab1a8f0ba9a4496a7684a1a5a5211c29f94aa30e12c9228f087384c61bb4e51909384f221c6f4799c88a5aa697ab7858632624b28c5bd1c57abe8897a9bc2e2666c7092c938dcac2cd3f9daa63189921a8498c7b919c2bb) (br 87 (k 7 14 0x15f60d392ed4724d2f1769ca8f3b11595ac63a95753cb75d855ab69fce49fab76304e5396e43aee5e4fd83a3c4c5aa5a98a7a89931434c528492a632121a92ad45196a3d21a989426292e72565110792d52d9293f89d1cea44d3d121264b99294e4856a84da45196aabd7d2d95853942b512a4caf44fd9b51d2b98942b948c2c98a5a9e9311194365e33a366f1325caacb75d8b951d224f67323) (br 75 (k 5 10 0x6f15cab24d21126a3091afa7ea38914fe1691891d3c5f5fcce5d9c2b7) (br 71 (k 7 13 0x4352b4252585b048b3842452360aac28626519c2b51c2b3156439c2bb15685855c4ca9a7e59c2e7242d4ba389131e2b51ca7a121ec2e560914c5563dc4c84c2d920733b8bd9f95f51c7395c4d76465c2b7) (k 8 18 0x17495498932ad162989331864c2c933983ea7063979464705996f2f4851328c1f5395c2b864cbc5339a9e4bce1498c626d564ace14bc5ca12c95b93c3190b15d165193648ce149913559133843989649a7f2b14644a863e9724a9c29121289b24539c2bb5b97c22c5d98d532cd4e0f9473848997270add2b278932dcbe670915593a2ac95528bd3e9c25c8e61ac7d5186732566254a312b2150d89947490e12465e4a9472d04f97a425192a70a4c4ae262e94690c454e6f04c65655c4d1b2ecb33856e1464ad7cab3840b63da44c9af97670adc93378aec2d1317644d0b48adce19f9dc12b0b3318bec98d9762ec7eb751d534ec4356ee11670b11b3856e4faf85987e1931b4e4e127adc5bc2c8da274754e9e13ca597663192b3216d1a36b39663048b2e4b32ecc6a754e5e87)))))
(br 95 (br 155 (k 7 14 0x92ced310aed1c919289196a530924a96a8b2b29a96ce53f29e84a72b8c5433f4528f094c50e4269e27c4193ea6c24914c4aaaf627ae67612257166874bd2b12295a7e9357c6c2764c9f45beaa912774713bb7b272b848cb19d2f2dc4ed2952a7e2a426732326a88a6251e7228e9dd745bd2ca3ce6425f49aa636f5b54b2974528e98a9262d75395361218290cad7116a4bd1b95a8495b15634e62b13) (k 8 17 0x4652d0af2772f8cc6c989318d95e9cc349196e5790e27e9dc8d635cc548a90d8da434f24a5396e4555d15d9da62515225ca9caaa72958ea972de7e4aca5a369121ca5b396716796a373faf8b3c6d3f4ac9f97315a7c2c5396e61d6b2dd572ae9f0ee3642c97946a70838aadd5716e3da771b9fc4c53d319792d5461a4be3285b842773f27eb92961613b2967f198da2224a9aa722d54d13e5bc945ed06433f89892a5f1b4ec4b67f1970d1d09)) (br 151 (br 112 (k 4 8 0x2aa5d93f2d4ac53d9fa497286c6d2525b19) (k 8 16 0x11558c48a8e8dd14444b54354f8dcc48a91551e9e4dd5751e8a989314ad3315dc696abc98d5e69e62a630d26453d4129cb786c54a692d535552ee7698c6636af26616953a9eb72645b8c62bd3e4c865add4e45ccd5216ea115d5bcc418d6f335a87d2d55d4cd82554c927d2b0a6a9cb55bca5354444f85b97688a6a276becf3322e8a156259cb23d9660db314daaa56632f636b79f94f5aca74dd471ab5a511c18d0d54c24ea8e94adc4fb0e5391b27d6e17a9493ab7b3917339c85daf44fb2c2e5231428c97287b389f2ed6e27d2b4e66e2ed4eaf8ac4c2ad4a5ca2627ec7a453951c4953959b1e9f93b8ca57211372de569cc54a2ac69dabb2d578af4552d47890a5a8aae4a544c9f97243513226635a913279212e4cb4571e197154e53151e561d52145498ce52b59abd4f0b)) (k 8 17 0xb984a62af1464aa425f2bea394763d5f57a1c8ad3c998a5af6839f93fa78be5543e96a8494b4b60d7b067258c64894acb4f8aea3771554418bd4fdfc24483bfb5e27899b2d3eaf0be27b1e46d3f4fb587f192cb192659acab4fc4cd65aa8a964c6d15af852a7caf13346ca52bd3ecb52e8f1329e57e1227c8aa72dfafea7dad4757e26a9cac8a92184a62a78b529c9caba9ac249cc56272322646e9eb79154b45497298c24b5579154b67f0b1778da52e1))))))
(br 132
(br 107
(k 8 15 0x42a5a90cfcbda96485865b88d2dd5613b7b0b617b1e4ea458d91c7c969218fcac4fd23506929ca42958a6a47315052b8f8b956d494ae5b1723e3b90ab289d2b56e62c4c91acae10de4fd6ecd93e16dc1896b7a3abe2acbba992d0d19fa5a9cc94a9a8ea7aaf319184fd2c2aeb5b14b755936cdc8d6f9b855a8e37a96b71392ed4b6956d5bc8c234a35b8de4f99f5f24668972c59595f2ec378833593f275565dadc5059138a6268b16264dc48ded8d51d6951413e963badcb494b5be4c278ef7f129a5a5652e9e18cb31674b9b99c3f17eafa3c18490a45726888d2b49d6788aa52c89c4d14853962d5e16af)
(br 87
(br 103 (k 7 15 0x8fd2ca59e53359c2b63699c8490cad270ada58f30b26e95a8e938c18f8b749c20d5b0b304995184dda31b5252747c8da4f0d3c885a4eb91414d5255550298922ad2722dc9da393ed1436262aa92a6aad90ad493a56434f227f0b49d469089ccfd2b57d3347c4e52ba58b651b26c3931b794d99cdc95a732789aac4445990ed14c66e244a92044bb463e15a559371f9389fa3e99a4e95d2c85a6b215ca1b2d) (br 143 (br 95 (k 6 14 0x91a369d90e09c77af9fd471769d8632ee46498bb55a344395f4dc4b28c639d88dced2b6192b2ed57270774fd220833b89e59c95494c4b9a3895496722cc118726356a570b12a86851985213c8e2c5) (br 145 (k 7 16 0x2d4531fcab1374cebe435569d8afa175715694add47a58ab4ec994a73e34a59c347d314d1c897b2fea3d5cabb4e4bb0ea3d2f0616ead316ea57d3b0fec3d2ece7906d5d541b68972355a094a46aaa48e39168581504d1968a09a32d276ca2f7614cc59d5e1a4ccabaaa2668f4b92a545bb0e9ba8e16c9fc2ccbab90b5a8aacdc9f2ed5713) (k 8 13 0x21a9895a40adcb31555252a86b0490ae443b3eabab213f57a594b998a8d564221d9f55d0b56413f57c18b299783cf966a7d2c2e56e4da17214ce5a971726893b5de1a5069a4e64a283392eee643525536be25cdba56b755c3e92ab696da6a1b41aa8a8d54aa93e9cd7427e57506ab6d0b93148e1893e8d27465a724fd35159b860c35312964eb44b91e4358bb4cd2e5ad86950855ca8caaa625cc865aab0b2989a22047f569475c8aaa5aad1f4d29670d1a3253c8d14c47d494b92e8d13043f91a932ac3f956a3a7c41add462dca5d1c9f57c56a72b6a8f372bebd8ad5ba1755898a0d349d129aaab4aac945bcb642b5))) (br 147 (k 7 12 0x1474ad39296b730c2bf4b959769caac989573718649a8ebf0c51d4914e45a97eb34c66e17f252e4d12b259d245fcdd31968ad4c4c512d9898a89d1e970b2569c859697474ed0b30d6a51c489865dd7c49a829bcec98c2d7f1b26a204d12668daec5da461a1a3359ba622b28997f0da3a7323) (k 8 15 0x25a4b6529fa2b4b1565aa5aa6d644c5a24e52b55c4c2450e2452a305452469631e87908a6b44ad5ac6c4ac4196a63256abac92990929256ab89c8c9b862c95134e4ab95b4ed7b4fd5a488c59ccde4630c87a3857d7b276afcfe465590e8d246a5cd411e5697655cfe46c59593b11a8730c471312ce6e37926439fc9ba4661b1636244569237f63c315319b9315392f3f09ddfd3f63e6f1b25689865cac8a92e5aab437a56458ee4bb1e43a466f6f2d623d4d5ae7e27256cde36a5d7caaa962445b6964ba2aad26262ce465cae6f4f2d6b6979554b3316364c4b3316969fd1e16bf))))
(br 93
(br 139 (k 8 18 0x4eca495f539064f95f49d2e9ccb446a8a304b6a4e979684bcb4ca28a4ea5a973c92da087f23d0623e3b25aa0a3f8d4fd9247c8f27d5609f86a8b232af3e1414fe1a46c8cc90b749c9b4891f3fcb72250d0dc1a543254d434adaaad232cc964682558972dd5f0955b91f1f4fc9da7ca4a1a93a7658d274ee57ad23e93a7f91968a1d7d8725c7f1969fc1a8c9da9a9885ad563e96c84165aaadc659558fd7c5ba3c9f5a94d5550d6493b524cb2df554352791c4c62a4ea3ad25556921a4ea9b492569d98b8f1124348d2754a439738113a62d94ee2629dd554d594d204a97343316aa8aded7d2f72357c57d43316ab638f84492aae95b5517262c54a0c9e225350d658afcc5492f72b43428e6286c9e5abf) (k 8 18 0x10d9da5a435972313e65c4ce12ac91a5a7092315f91cb48751c91a573b5fc9c4ba46708c93850a1931348e221c32328e5ab72467094b4b5232ace13b921136b548ce1a3811c95afb24bbaace14387f244a34cd2104ab148351d0e1229b27c9d5dcc6a68956454b28c93c4ebec9146908b8c3531344a2484c652d1328ebe48652b513f525334ae966484aa1c772445ba097552d2196933254a352d13af889a4341326ee25ab9d64954855f5054bb5aac4aa2633f591ad4f52d135593f94c8c928f2e15b88724443a044894d99b3e2672d48eea950f2cf84ad4c634ae674b2d44a902a318a40c844cca3485924cd434854796a462e50d2cd6a70a7d2e27e27d1c6725c55314e11475dd224b6423fa1c63143316aa93a965749daf8324f6a199690a1cc655451d7cc54fcec57e4eab1221ed2ea3c8d7f1f))
(br 96
(br 103 (k 7 13 0xa3484899164dc9151a42a0a1aab23649d1b898499f50d51a42b523e959114dc85de48f0ef1f9291b45c4b9471faa89da48972ac996292746e1abf097164a38fa4e8b88fa8c8768a1b2d055afd3392a1ae1) (br 95 (k 8 15 0x7f5c98aa3222b5926244c99dc6c4e4c98da5b0b276bba27231472de4a9ba422449d956c918b3951e4625a9d8c545c8e560ee94adc9326a5558b3b8d8ab708b91a4c585cfc4084acfc4f1dcb34b8b5a56b75dd5f2ac9fabea59573b24a62c2d461472887eb728329264e121c274a325d6f5f0871c6be274b362ced0b8dc7ca196350d1b4ee1a12a7f234b742c71a48774444d5c95d454970f44b4ad8b1721a1c2b72ad3b18b0b48cce2c286cacb23150d9c886c549d4a522535614e4afc959327) (k 8 18 0x25a47d334fe6e64a8c4ab0cab48410e5494b2452a31642485671f0b38fc2ce14b848906534871ecab2ce671f3850b44cfe25c833245a9c31f8d84b9394ac775596a64c7ce1106649fd46243575252d2428996b42d5952d134869a2972d48cb5486520b9484be25a8d1355c7e7e12b331cd1b4fc5a95664a8c50c7daaac24e98a64c8464c4e2e1c24b4e12d6566716b391565a964949c24ea441470db293a8ab264eb71467092d48cab25a86b24e1938c9192a321c86992954862ea7)))
(br 81 (br 90 (br 112 (k 1 1 0xd1) (br 143 (k 7 17 0x2345ad363d9fd0b1bcab02c9027d9c85e1a3394da56224791f5212050664adc8f14a3d8de0d24bc2c7f8b926112869656ebf12556a5602944d5a1f4ce3a906692ad1a27689d55254b61620d6e3450d4b4aa2dcbe548694e42f11332cd2ad1d48596e8339b3c1723b0ba4ec7e6b1ecfe2b47d299569f) (k 8 17 0x10b257494b424d2b9d93e5b84ca045151d2185afc9fabe4acc95b92e4793b24cb75fc9c4696e2a90d5488d1fc8a90ab72a6261a5572f89d90b4b5052d938a0a973f2cc9f152af94e3f8835bc4ca5a829d90a96c9ce64c51327689cdc568ea9c8fa42c9c7385b3c08f33e8e1a4854b56e52a2496e84b6a9a86d44a68ba3ed9529276620b7339470e4ea891f4c925ab92882572d4dc3fd54d252a24651554b4d265ab4659f4b94089fadc7f25d6723ca4a562a8be3ea6ecf27cbeadab2a1a96e445459e4b4cb2b6be4f992b2dd513688ad4b64317))) (k 7 17 0xcb52c9329d2733cb718b5d5345555d5362e53ab427e99a42b94362e9399e2556e59cb40855ca5a83494955b9966291e2e4c54f99e12244adccf86aac2256e8d262869566290e2b53e93847ab50d2554e5bb24e1)) (br 90 (br 144 (k 6 11 0x53423eb9d46aaa28fa5958554531a691796ae44c696a088bae651d418fd448f9d48bae68fca6aa33d279a847e53554c65aad14db295a19e539934d3a856d2d374ea5b25) (br 95 (k 8 16 0x89a474b3f832262408a2205311e9fc199c847c77488a2172931dd027f8a84ee2e919fce73f1869d88b9fa8ea58488b9958f69da347f102b78f92b22ccb4ec488fe5bd8e2e20c912b6169702e50d4693a77139aaa1a5911a86a7d22264910fe651f44c9394548b48ab43fa8a9aa968aae6822b422f515e55b551f41fea30d26ab926ba14950229a9dcdd3f11a9493a9723e8b9ccaaa8aa6a1b3998c6c113c956a5212d568cea3a5689594821491f53a4c99c86b6ab0a2a5871a47d255853a47ea247d2d27662ad12d436632b408a6ada9aa5a98ab5394ae82172674aca21314b5292c916ad15a3e9731534ab1a9b0d13240c9523270a71355a2c9253ea92e1) (k 8 14 0x11b9ba8e2b65670b3c51d9f2705c9a270dc52e4acb38d95625c3ba567319c568ce649067f2ad6f1f0c32ae3e28a3fc6d1f67a7c43525939c215b1b434e1678435255bc9c52d6f1b077488a2409a2709fe3e19f2722d1e1cccf22d3e7945c5b93e4553310a9dc5cfe0ab15665ccd6e479fe3e27cb727e8ba6e7f6782de7e4799e7fa588f1fc4e4ad3fadc9babf1f0fe47a3e7345c1fe969bb3e4e0ff1f29aafcdc5b8fe3b8fa5c89326596275a21fd86cf16e67a7c4dd9e93a9e3632d2727d1713))) (k 8 23 0x11f59d8659956c1a54a6a5b2124e244fe21c15a8753c73a58ce6b1ec4fe5acb3072b1224195b1b2372724a98a4e20e6f0b12a9b92d50643174b8baa7e9bab290a5c4bd2ca5ccd1b49e4629a8b812e9695c7d1b43a2627642ad09d54579288823892295127b2af28ac359212298a1a5c912971fd5625b1f70adc7085c8ca5698b2163490a273f0970fd86bba763256e91ccc67384439116491a70c6c919c2629ce3e1725698b2144e2e9f2368996e59889a432721a98a7e49e2690c5d9221d064dcb322f2110d4add5594b9c2a70c58da6695a4e8b90b96862c85334ad2742d2da5a8213f1b26d2b42c136978fcb50e13756a5d0d3ca2618b211e513559c2cf)))))))
(br 138
(br 112
(k 0 0 0x0)
(br 93
(br 107 (k 6 11 0x5e97218b3f26da22452136d8637c8c48da2298de619172b2472f1862e51368c7c96a924ee3e959494aec717) (br 139 (k 8 14 0x27b235a5410c92922ee8fafd2f929339ea9682544ad2a44fd2e4fa6e5a27e8d8b28fafd2191cec96b36c393d326be57d2d29496a1d214b95f25e53cb4a5558914856a243255253da0852ac33d91835a94a0a473b102389832d24a6295b1110d529cc88a457f272228f8a32fc4d4853d6493b5154f5253d32d1fa089795f5457f4f49e5a2768daf69f84d4f68a50e4ebf13e9fc8646b908f27d1f25aafa429fa474f1929695727246b4d167ac3) (br 143 (k 8 14 0x1230cb5c8ab67d21578b53b8af47d9c44d5e44cef5706f558c38c8bbb0d928713b17ca3484875c921619232473b30d5e9711955a5b2725a9185aaeaac9acacac6289e464a328748586494d11a32d234629a24db24b6c6448a42b526654da23996a2d54b8f0b50eebe92b0cc894957d924856b77938afb244ce82ab16a55d2c55c8e26b714f4950e3b9564f94f918a52e42cf41464ab52a6a91a645312e48ad67655e262444ca1c47946928a6506ee9d831a95354caae4ebf) (k 8 16 0x36c15e992d4919d891a28475cc8c6591e8698b130db5f8b3aaf1929c8c95e65a6a47a1a62afe262bc29d5e2a2af26ccf4f12b57d1457c4e472f027521a7c8d19578bd23291abccb89adc4d5115f8c65795f5b94f979861e53d1ad21294c306730c8f2de7a2834b4f52f484c38c8599bd0d1748b468d148556af242a71724890d2ad5e88afe4623d8b434214d1a4aae434ee464b55eadc91986344b94bc97c652355abc55e5ebf899b727))))
(br 107
(k 0 0 0x0)
(br 87
(br 90 (br 109 (k 0 0 0x0) (br 147 (k 8 17 0x91e04a129694946d124b4126eada3f61085d252317ca7868b79292357d0b30cb789a3f7f08dc4d59a4a5eb0a3e47cb75664a52e1bc523e4a5418d886d2d3756ec25b65e2de4a90edc264825c8691f54218c4f22d222471328da290ea434626a494d86a3f9b24a868d116ead8f9593aa337112f8d95f2dccf2ae2621b4b4b61619e55c4d1f26c436b30b3aa336314ba48be5c8b7172ab1afafa1ac360c2b546c9a4acf898bf44d218597716f5f17ec34d6372b) (k 8 16 0x4d89cd8542a48aea85a256c4c3e942a348454d5f4fe2691d9c8d93557d5127f2b4e64625d1b2569ccde16bf15716f4b1728695f95c6d33a79511374fc6455e5aa5a9e8c840c66569bc2e763450b4ad255868a53d2b515399188dcdcb72be9a89149a165b88ccdcb74fd8c53a6ead1594d5024de3656caca0a1b3989cbc10b59af3374cd2b4fe9613b68a8a5ccdd61297254351997ace28ab1cdcb751a422dc5085ba16d14e4fa5c835adca756cdc4de6a5396f4108dcdd2f95c6626cf2ce44d3b9b89b92ead12f3925b6328296a6e474ae6a15a689727fa890d58549277252e5134694b505511dc91a273725d361a292cbc7948446d5a15b4125f3748e72b1c4c31a9a89a42c35b9630772051b2433725d3e95cec4fb0e331f))) (k 8 17 0x2fc9990d61a9f1f1265b98645c6c9799f0b1674be6e8697e1872d27737504bf8f90d494bf21aa4a4b2d1a33785941039295425ccdc85afe260f48faac8d25c85afc30e1aa7a3f2d5075247c89a173d05d50a8247e5a4bb4496acab90c353e5a8f97ea0c37362bf1f23589156b72825fc4c968d19bc2f1a09dcdd6385a3e2962686a82a125c8d93785afefe9148c30e3e57d7e234939cc9799e8fa4e90e4565436320bf89a365d24ecfadabba8a4728a48a6690d3d659b92747c5b28d339689fafcaba232f47e472b21689a3e9ea9a26f1f26f135592e26f4f4957e2370d534bda092f47d3d2f64653e5b391239797edb))
(br 84 (k 7 11 0x30ca52e44962609ea16194a5cadc21ac925e4e8b972a704b95b3c24e8f9ce2644d2161891528912948d92e51c7d3e244b753856a1ac325690a2625d5ab90415e55a508ad4b57291678529732f173674862eb5) (br 81 (k 8 16 0x13729d193244ae76858c98b96ea526e55abea5a32648a72dd375f89ca573752cab2fd19679414e4bf3263f130a750ada9285ba84ab6894b868bfbf8cf2fca74cd17959193a845966a116593270e60f4a5968969ce56b936c9ca1607f2363f3b4a53e27e2e5b827eae5b8bebf13f5bb3c4fa7227da256cdc3b8be6793927cc95bc7c4e56e649a45ba96262367d1422f8d28f91e53ab4c92964e192b74d856a571747c95afc22656a5b1f3f9269f5c9b6b5) (br 78 (k 8 15 0x45c89afc0d6b1cf59d61445db5422aca13e8a72ad2368a444cd212464e9d9211ad862dccf89cac29d3b5095630ca54b97e96ce40fe90c9d2f47c9ec5cbf50a4ac936c15ab72cca7112999424c8cf29e9268a464e16e890f27d3454a15a8c942bf09193a664fa2e6b0bf4ce4e4f92e5b8d75912732633216189f29292ce467936284675b94f1b0a12f56e53ccc33cbfb18671ce5664c9c1f57e4f8d68b899b6b5) (br 75 (k 7 13 0x18c812457e45d4e5ba946794e5162e43ab229d2546642c322e10d29d426320435b452214e55a44ea1c45f90e90a85932723e8b8bf4886b2fd2d41ae44f893a16b96781f5024c89f5089f48b0c18d0b9595ab9102284814fa4e48a957e17285c94bcab4a12469395b6124f1990ad4db) (br 90 (k 8 15 0x18652afd2f055ab56e4794f1327c4ed7e478cb44d6f1f0ad26f634e62661b3d1719e9b84fe26b78fa5691a2f331864bc2ccfe2961646cdc47cee9b8cf675fa2e23e8bab2c34bc47d392b4fe534bf47d2f4a4cf135b8932cc8bab2c313e398ce58d2b1cd6f136784ad72bf26e6793b5fc4d4f1b0a71dc5e4a189923370fe858c6238eec345d7e30d1767a2c5988dc4d2f5b91e8b981122a124b415857e44d4e26c4950d5fa9697a4291b88126b92455abf09347d514b55ab7bf824b0b48afd1f0a748523170ab29d2285b3c1b55ab7b18bf59d2117a4999f1347c7319f1b45c294e62acceb70ad46e2690a9e5626cab08f89a42a764c9cdb) (k 7 16 0x11b25a9b95691a564b56d1347f4652522691a330d64c9c8b841d8c8998739324fe26e8cd8c89ce52b32636282afafe9ba84ab48c4291a40a363fb2433cae4eb727e2de3639840b264e24e22e5d1947d45a85252dc99116ab48864ced45236489027f0feb1a57275287322c4b462a78e6911168dcad72bf11607d4b48d3f8ce45a8422d424cafc93916ab4891f4cd1744c5b0b71b959374b4bf9cb3cdb))))))))))
(br 107
(k 0 0 0x0)
(br 96 (br 147 (k 8 18 0x12d21abf48ce116e6194e678b75fa2e2fca12d45fa74c52c9c32b25c2db1953e8a52cb55764a50e5a2fd234b672708bd57447ce1a3cb6fe22725386e249497a972d4e4e1b18a2acaa0c64e1445394b55f0f2899c2c345e567522670a2222f2d5c92d48c8d25da262d1752d133864a544b548ce186a4430e322dd2e91a2e5394b47cb34ed5f1bd2f48c86a4a37c5d7e70aec88a6a29a5fd1430d4e5acb6321f51f92892abb6586b24a6862a535351c9ea5262adc6491955a6ea716e2bd1fa3afc8fb3e262e73d254b9314bd55c5d99319919251429d97b411725dac628593190bd4ecbb325399e97262a33238b89124ac948e162ba5ea6f2588c84db) (br 150 (k 7 13 0x8f2deb2c325692857c7d8617f3f4be8a9dc2d232324dc8cd8d864f5374969e49537466771721a4dd470cf47cea5dc643466e5d8cf506571115145e6ea1a4a8fd3d722dd0b26ea7a56cf4bc24572a49a295a4b17a29252aaa7a1b2f33c86a4b179d95f53c2dcbdaca42a7c7ca7159555214ed0b3a922cf0953f8f290c5d860b32e65e51adcbf33dc31b) (br 153 (k 6 13 0x9baae8fc4c8fa8e9b993114bcdb48c14d509937b65cc5466264f67717139a297ab2aba92a9a7088c99270add4723264a1c8c992a7979133852f4ee3e4dc95c64e16789d9fd214be2f1b) (br 141 (br 103 (k 6 10 0x1bcb52fce11865c9c229286a84bf38672591215091a5a97e554b944c61a274d13f4968f45097297574fe8b2b8c9c2751292754246a4a44d175a85b91b135f9c291) (k 8 16 0x5743e8da4ea9ac308361db441abec7922959b664a7f451b74f07f50a3252e562bd8753c4fa3a72489926dc4ce11b636c5748e8e4d51936e6e4650d4ed1336cee16a9ba3264c4c8ca52a5246b92928697ae15b9134349da1b193250e43489a7686c652323286ad4c953cbc42cdb4be761358c9b6aecbd721194396f2f36c6d90c9dcd54b8986f2dc899b65bcbe9e26a5b9b7132266dd154f0912e50b9d919ac8a5a6a934bcb7899b73fa3892a6a8892b8c9b6af15d41aaa649226dceca6adaaeae453d6f30abaa5a726dc4e6e70afc536829aa1a0832456f1342d6a30d3b8c9136488ca1aaf4b84dcaf8590e48cec92a9aaeae426b3fa3aae9790e1dd3f5bc4d7e70c7c9795d4a45f92f0d4954a5754d495724858659d2f2fdc317)) (k 8 16 0x19ec316a6199e9acec2d55e9f93927655cfcb75f8ae93261cdcb53242658a5bafe3e29e9b97aaf29e9fced1f67c4c30c8b9b9760ab2dd5e7d276531bcc38fa57112332f36c9796325d392d5198f85c9164392e57d2d7e64c2c61a262326da773f5fa5f23045e56265569e153575968a47d729d885a76b1b0c48906b94b84e56f4fe267d22669227452aa9117e4ba76b951913232c324a911a48ca4647d115fae57717))))) (br 139 (k 7 14 0x59d2f64d7c9796ea08f243a426f12db394697896a1c64972a35052137a9c51a42294c35ba0c8692d51857c9f53e624acb6ce4b642970de0df674fd724f92726296a1aa727e5e4c642b5054dd61a9285ccc6432312d4e50db385c95b2d4365ee106944486a464e9d92550d215c88d1fd2713a1dd279687e889966f988b51e4771a5c2bf) (k 8 17 0x26a86c652d0919d8de708cb2e4913853e57d51465b613a8b264a72266f10ee148c8ca1a488c5899c29f2be38a32db97afc5794110eafb251936e26434bd23286cb496a724893a5ad25c2b725e61a461a261c648ca8686ad5230c6c90a93b946e15b84bd4f190de3295ae1438b3a7eb74b8c348c8ca5d5e09677595472bd111cb59c965fd2b4d54b3859f36eb3cbf06cd99bafa76872767b5f9b72710d13eafc4d92186b748632226772266718648827ebe7f1a5394bd2189add6a1e4a3aee870872de5b2f7085aa425bc6511296e14b8969524c53b90c655e1c29f2439b63c9095e5192c4f9ec70dac4668eb3a4e43ceca3aae1bce143cbd7f1f)))))))))
(br 111
(br 112
(br 107
(k 3 5 0x2d448aec974fca7)
(br 108
(k 5 10 0x55c919239c92344d06958ab23e1e4ad3eb9172b112b59b3427d2a21eab28c94a7d72bd)
(br 80 (k 8 15 0xde40a8e448a79894b2b17a5997e2dc7b12aab10e4a8d69f53894af4d12d441acd3a27b312732949895a62bd2545caa4d185c445497a68c9c48a7a9ca7e689299595314eabcae169ac8c2a483a38d14d6722469d2265648848af4812a4d185c7c8589da7e91c7c9aa9c9ea6ab125f3342e72112d12a4bd4884ee66b126644a9d3f130a88d4952528fa66a2a5b2b2528fcd66226252cad53b6844a7ca92fec20e699a8eb147c98c2da30f0a91dc9f5b9a65997e16f295dc9f4bd234f45c96e4fd1d4e17e6696f472530f27cb3498a322495922bf2a4ab256d31135f952d133495ae6170d) (br 134 (k 8 16 0x2fc9b2cc97a4648c44932ab2e49f24652ade8e14a4bd1eca2e4b361477ad923a8a9c1524894ab734ca4a22cd2cd4f3d12d4dd2b15b968a93b97b2f445123449b2fcb92f5331333d546624f43ba26a7222b92fd4a13e5ea672f24d6629d335448f4f5132225e926b31325394abf25ab991aec5292a4d897a2691a0c89a7d0f5c99a48c328d6213134daa48f29496a229192344626b95d8968969d4cf5527c19e5e4dc6789aed66cf0a95394a2aca71dca513188a92955f9a6156992a5a226d9e6684c48d4b5122c95554a92a73457a4b5234c4a8a6288aec594ad730b0a953841aa48d1c49187752a9d7647893598a75257e4885492e48c97428e221d12a72cd7a2ecdcb4ac8c44d4a86ad89f43cbba79365fcb54904f9e52d2351285af57329) (br 104 (br 158 (k 6 13 0x98a5696912468bb4e92b11263270b52753f4ae224ae5a9dc8c5249588c7d4125a52569b185baec83246e222cb79ca7713) (br 133 (k 7 18 0x9fc45815952d24d1f15325f2b98931c2a9aada7e91d1c4752d47cadd1d0f9710e3727e4bd59a395c5d97e6797a6725e23e96a5ebb43d3f1d491438bb33cbf2f4cf7723e9f896aeeee7713f51e5a4b6228ed9c5d9369f8b52e4ab15d9f57091518895591d4e5315d9394fe4727) (k 8 15 0x474c1a5eacc8ca98d6399470f24648e12879134dd2726aa9c8c54e47092630fad9662cecabb16d17a4c8fab925459a46bb8e8976153156cbb87d442cd7626ea0a87775349da8ea9cc63a5353f9595363d7b275354fe469385dadd2f4ee264c55b87ccc4ed2f2c65a25abca9269276a496c7724e3a16658c76122b2792669fa1c5995b526672f1525593a95888b12552f446462db2d0a92d4932c50e2b89b2cd6e9bccc4996f5b077bb8ae33911b3dbe26cf05d956cf4c61e4dc98aac4b95398966b71622c52a4995389a962acb324f06cf8e8559665db3d530bb156eab1a12b7888a9a668992695adc8ea2695acc4dd62ab9d89b5cc6796f5324e8e2fd8356513918ab1498ea725da56b34cca9a572316e4c53659c4e5f1f))) (br 158 (k 6 15 0x4bc1665fc465e9bcfc97cd44d6229dcc4a4cb4389125dcac548974c5665fca49ac9c4453f5989595a6b230bb4e5669591116658a55531f1765a9530b) (br 92 (k 8 19 0x6723a89a2c44cb49182bc2d2f4a498d1cb7295232530f4451642d3347d032b2a2bcaca94a22136cf4a4a310e91aec32a9d533505396228d032b85a3e89cfc269129fa5623ea79064db3e6a0f5629515196a52a48cf28ca72ee222252b112790b24d9069591d44a54b18f82263e99c74832ee26b325aa492b27e59b3c95aeca788a4e4ae1e2cb2d089679771189a7c8e895a244b5131d94a4e919311124ba9e1e8988ea8e87a7e972aca91064b952a78f89fa9c959ae1609a2154e12e792aa852547b1d262108951ec3c5914689a7d62bd) (k 8 19 0xb14a4899629f129165595254ebd13294acc2c4cd958b72ac4391d8999abd27e920ea959564faf4cf9f88ea27534fd2b11d8991d2e9464752b4cd9b495989f2ac2268f9345b4448524e92a9334b14fc8492f2dd8789acd361495392255962bd2cd7e892622769989d2d63a2d6233159888a4e87a27314f9f49aa2210b9ca12a0e348eac4b2222a0a9b2b4fd12444e256444da57a4ad3f11f95afc88acc5651234af66228ea8a673513150509a3a1e88a1699caf5223aa9282264a998cac54ab284cd73a23a84c7ccf42f2263489087e863f315444263e9d26aaea7ecf42c4fad2b1c2898a564f952b7155498a6a631f44656bf0a7448d242cf284af48ea128892b273318f99eb3bc85f96259cac56531aa8d284af53fb691109a358fe2fb1d44c7d5b12e2ce3f5123e9d12b8fccc47d66cf05920c915e95267c2e9295))))))))
(br 107
(k 8 18 0x2a62a95ed115158cafa4932a0ad28ca73174a42bc678f903212428aa4e9123298c450f1594a45e98f1923299424c98fa6287b0c3449996a4e16e9db46629c8918889dcfc29da2508a329e2264d6d8a27ea14c422526599311268bacd76d11123c923110f6c99e85194e49a7e2d566d12129ea449da129918e2dd2f4eda331126a10a2acda2314895e54248c44525096898663b263e4fcc71465995e4597a2dd424ed2616b1922569978499473b22d3ed129297a4468b262b13096a7a7b225a21154595f392f29907ba8a3a8a834a54bd2d6d22d6b22c887a4ea19cc49906368a37b53d324b4a1347734ec8ea9696a5e8fd2493d4d12d198a522249704ca5471206422a641a86af286a7112ab6889d63cc612648c7083539325ab4498a2aa122e84b26270b)
(br 109
(br 108
(k 4 9 0x18aa5099a6e8ca86264dadcab0c350956bf)
(br 133 (k 8 19 0x4450f31126af27ea2a669797798c4ca492657c244e942c327e418a74b9174bd1d4a57e1424a54e62a957756c4ac818999b3f226be1214bd1db4a5ca38a7afa9489cd96527b574448baa295a435fc895b5dd3f21a8ba222253f948974fe428eda70e4851d4cd35be94514a44cbd1d14552ccd35b9b249f8f6899124d6b62bcc342430e5e99c4d0d28a84c5d1d27e97a6a8ec457f551a25091d5398e5d8a526d862e64cd7388cc488c74b1927090932854a36b0d7f4b16e6189fa62b72c4c922cc389898c4cc328ccd3250647849a645794745d8689a844b8da9d224bb0c350adc0d623a5d4d4fd315794288ac57e44cb1274bb28d8a4c45f92b57a5c98a2294a24485314a67eb3afa95a66b997d4ed31119586194aa1595115f9a30f) (br 135 (k 8 18 0x52963292ed1915725cb71ae7642a222ac27c7b4c49758b3451b0cb191e99906a550cac276c5988d32ac8366cdc9d96e2dd0a2245f14b3b50a6b1303c87e55cec5b0f23fa856e628a19883c9175592e69ac4952342548f2948d25e7658ca52550a49a2499a9695a761655d434813b86e238794a6ae1e4a39b92ea16684a561abd6d532af2b073abdcc30f839597625f17adcec938485bd5c9328495a2a8ca622856e33a6f3b0b761d379d92fabd0535899112644ba849361acc619378988489924469899872f4ac989872945eae25f1330eca2570917397c4d0a12ec353c94a6b312e24c9864c66b1350859992c388afc95a729a834cbd3b89a22d1) (br 137 (br 105 (k 8 18 0x4c4509675f53cb9cfc2c4cd2de2a2de7e2de620e699274954245f3344e8f2af598b330d36136b34c41cd6e5999289508b362cec9ba9214e2bade99cfd57263379dd344cd2b14e2cca75bcfd5753d379dd04598a0ae73f99a6e9a8890fc286be6698a5118c5098a875c6621d4accfe331104cccd5722542628c1b2eb7a662b8c23fa841fd428907321542b115e953142a95e3ea74429421cd973b97e57a65662bcc52fd5d166570bdbf17e5b90e57ccd6f9fc5c255666199a628695651958931489931d) (br 140 (k 7 14 0x4ec47712409422bcb7a48c557cb79d8af2dc5798a5b93e35b98b72fca33f27aa7a7257c57c5d779fab24cd3f53d3d4e5774de824fe9a8e9ec5383c902a15b92a5d8a4a857e891175c55f5355927f41a4909486ca4cd3757d59c09390af9bd153f888b12be3a16ca14de76b32ca535414f4a72ccbf578c92367715) (br 100 (k 7 15 0xbea54348f22a86aaa9ea9227eaaabd499a8529332fa08a4d34878e8af2e62aa954d4fc8913f2251657ac67688a9c8688b274af53a6c4e8874fd3e4c93653829d3b151ed5b4fc995790d5fb4421ca749965524d226d0a88b1440897a2e8b214af5293a21abf204b1448f6a1) (br 95 (k 8 19 0xb2cfd5b4ad6b54c45e66a2aa68ed5d4f29eb5a6261cbc4d511476ba979862e32f54d3398d5456e2e95895d767e9893197e9456d2b8b93197e6c4c55597a6a8ea239122eaba5eaae1c4466690a6ab7aa6a7a569893197df49fa9a8a98a294af4561a2956d51491508999894f4bc97a3a8914257cfc97a7f31aadcc97a3a989171428b9872f47531a0da4226660da8adcc5d94ebb8ce524a15bcc4c397853a6509565499a84eb0e892ce235f0994292650855e5e9ad351157c9945d2223b3f4c4d24c48aaaa5096698cbd1147517578795654929aaf8af98cbd1d2665dc5d4b37) (k 7 13 0x44a9a98a7eab9bc97a229aa628313f95a5f870a52269a59a7e98cdc4c9391e4692654a18717444f626eb7334b144dcc4dcc38b9379d89ba9458a253f97a6290da45b94a62986348f24c93d2641d598b726e4391647c5cb144d7c41a7a44931b9a9f55))))) (k 8 18 0x3ba229b2467684ac49d2ecb709da6ec93b8d2a51499da3a5793226c2c67646b34c3444af8c8771370928a5f1cc5b077215624ab3426c9d9da931d19b11146468734c93aaf698952945b2c49919b1155acc5b9661dd331fc9badca50a5224ab4db2425ca54db16762950e488574cc6b03b91e7350d0d4b94ac9136b75783da6d2b07b69a7e214730be7fb189ca567b089a0a06da2047f23676b323c2c4fe4590e4792ea508f449214b94ac931c5994aab12e9f94a59abd9a4ac8f15eb3a5d4314b959064da945792e4ea96b361a844b9195996e2dd56324ab0e6972cd5e4392215ec94663a0ab5892a46c6495b2612d115b12b9cccd5e4cd2b52c5098356d332955e34d8d8656c56e6a8ca5290a5685256226b7492b6af84899abe3abf)))))
(br 104
(br 133
(br 137
(br 145 (k 7 15 0x2566f1722f8fa4895e5095f265928b0a755cc74598c324a1538de5b867a9cb749d466b08bad8a331ca72991dce92a7314652c50cfc9aa568ed3d1f538ce5351f5baae7b07315d161473f1172f5b8a7aba0c9887519caf244632f4999c8a7418b58e8752049964a4c49d5f55c7a50cc547d1117e41cc4d255d4f50e5e2ae832352abb) (k 8 13 0xa71ec8303d8e906a313abb16e5d90c5d944cf29a11d3d912555767e194512d56949e620df7d5ad59112418f71114e93a4ca3afafc488ea2da2aa6339272b8a4696a1172638ce29abd2e65633d4d5d8448868309d98a9b1d13628d0621cac988814be9abb1315d94420cbb51b3d6a11ddaaee5d9548fa1b731764ac999fade2ee3e2257749ebf315f88f907311319c9ec20e622a8d289112a6a7e4fc4195e3397f5f98cad432d0ea9d92baf829a5e52eb7394744eeb7494493d4d49da2e289134b23aa4926289135f2725265aa5a12afa048483a9327b22696af9567e171afd25354e62ac9))
(br 134 (k 7 11 0xb741943230ced1d774be46bf1214d6469fa2ac922ab4a4648ea24e46367311ac83fd548d1e4b532491a9a67a7e9cd6642b926a4fd1533c5f8e253ab723908b925b5b07d51926a9cfd4d33e732714e5c829d6a5fc44bd2869617eacabc2d5712ae8e29e4e9b0895f956b99692b2ec95976bb8ee5bae52717a50a464731) (br 143 (k 8 16 0x29a6314e9328d431270e31d2e512146ab24d8752cf62aca36787b2245c95ecfb9ad42e56a8d2849c91d3d91223aaaa8d4311d425123da4e7e0b55c92a53a8c532b7b31124a8a15f692932b7539885ccc6e6bf11d1644ca2546a19264c5765353f4c4319266724e17c5323ca79899ebb55838c74b90f667aed6a177092e51a49caf50cb4968a35cc9352cf620455a96a354d43146a1cb67ec922217c5097655abc731f6622ad8316e638ae5fa54a89c455a9e3a50d5153d4d51d4b4bd3117ea59473f25f2b54e122d4a38c92fd6e53aacbb5cc8c21d092e59e10e4892b5c8c7d98b5c9a8c09a5eaac6f286c6735ce622629114352d56a9c24b9918a72e45cae73127296d6cf612b98a8d5350c5cc8d770f) (br 158 (k 7 14 0xafa1f5b4554d27ea6a2a90c9d230558d2629525aa85224d972127aaafc5f85f33d4ea1a57230bf53d4391e055e2d4af2849b8890f52e7624c878ac87a4aae2995f883558855aae451d2795a86af0b4d1e569095993a6e5b31) (br 161 (k 6 10 0x14d4fc4ed928ea1f151214be8ec3a9e486ae63c8c9c96a44a9e4ad750b5a3d9d3f16b219685ea7ea7c76965f4b54ec426ce95cb4a1878a795f875dc29d164be56c2aa74731e4731) (br 164 (k 6 10 0x296a72842854f2d22a8e9760cf27456c612727b9947454b3c9ea64b666bf1634cd2149e9650d3c9092724ea3d7c9398d335f9274fd4d47493aeb3126284c865a27f274ed1d485923265f2b) (br 167 (k 7 13 0x1398aab6a6d7ca6d548ea128885b97953e1d9f4be8eabc8c4e6b691c3caaa6c41afe5c8aaaf495a3b7d2fb8144453aaa5cab7732aa88ae7695f8bf5cc4eccc88a4283a584dafd4b5081edf4a5a5f552565112b97a42a59945cad4a19196914488976652d5815cd3b2861f31) (br 149 (k 8 16 0x88a3a89057b3abd444afdce624463a5553f848afcc509b4afca3a72172892d4a12ae764e54793a3a204834cd479f85e6a31d58d3949e9a2674731d270b9d1d36938ab2d57284d9c4497e2fd062049d5add45097e5ac86632d28eabac64e55144a3a1225797293ada8eb26b1a8c834ce7e24f6d475798ab242125ccee5a24f5b9ca6a8a8b996a96943514e53b98c3c444c5ac69a9a4aba8e909ce1248890a5a8eaaa97d1c97d5c8eadca396f8b25f6d58d5e24297a9c90a5f4711d55a9ab75c8b4aa2a6d1c2fab9da4b4cb68e17347b7c850f2e64d71e88cbe6323) (k 8 16 0x1567b245150bd5cc93558ab9688343e4626c51cfcc70ab5c92245537675a8911ecaf50a9c969474ccd651d0649d366052d444c0a2287a5b932b353ad95f51d3f26a27e9143d464e51149d6ca3a7e834cf8e28c630be9320c9398f2324f33dd96326a63c8c9fa4f534cf5e56d6325ab4a96afa4f5327f3312d90a6b23cb8bd98ea9d1d635bd2743cacad33f2c687a475bc58a3a668797c4cd5348973271214d68ea9a6622e5e3b94754e4eaf28eb7a6697a6ee628c8354d33112d38b92756b2d444a15cecebf)))))))))
(br 137
(br 77
(k 8 17 0x87162a9976b70bb2e3533a8c652cbf1268fd4d0eb5c448aaa688a7c8a8c947ea71d06497695c55319ba969693f4dd1f56e2214164c549bc7d198ecec2d9334f51517d0620cde2dd4120c5ce2a9ea669f2449ecad42468b4ab3634e52b167194756a24449aed394ac45663195f84f6322441a95443516831514d4ee8289648a9d6cada3e99d344e6b69ecfcc397eb39694d276a6cf46d47c2654d18cb724e728cc54aba3e47f4ea6a77319bcbc5cd874de5e27c992e5068e8de29d4113b352451acf166999020bf59a7f3356d621235b111426b6891b44ed579982fb2491adcfc5fa3a4facd8a041a9637d6d9250d6a5fa245facd7656c5acdca123a5dab72d112c98f89f1d4831bcbb474a08f68d2459f17)
(br 89
(br 92 (k 6 10 0x3fa7caf214a919e4662a8310629d769588b4c85dcb4731e53e33e328d2a691a3aaba3e152799dc3c0899d9ed2f45c6f5190f4684091acf4f4a74553eb5) (br 87 (k 6 12 0x13e830f2bd4b41ee2e8e849aec7b0ce6b918474d6958f7193ca7441aa4991264fa3a27cb69d85394739ada56b507b15d768b9462ed3a49afc4f8f64ea3e48d4ea1) (br 132 (k 4 7 0x3144ed8a5891a7d21e3eb3d1f) (br 47 (k 6 10 0x2848d16e832fc19e3dd6c9cd16470f12b1d5424696a2ed7e164991e6d21ec8b4ed2b2ed1d8c8a14661e7d) (br 42 (k 6 12 0x8e916b723acf4653b16a5fabe4f4cf8cc5c8aa3e2829923e9ace559486b64e68a4eca18cc8c4653b4c9624496a4591a4f8b5215194e87545cb727d427d) (br 37 (k 6 11 0x16c8ba0c9f98ebba3e9391f8bc8c56c93d16465163a8cc3cbf09f508a14191a22e9da568ec656a5f88fa853b22e4645d5954d4d48d3b4752ba58a14661e7d) (k 8 17 0x1355745a97e4f4c533d1f91a76265492fe6b3145c2fe668aa3f1d21e4ae7e2643fa84ce126b50ce42926830eaa12fd3a458465234f90633a1e6b4ac5b22cf27d25a408a1234d6ae9532dcbf48d3b4d6621acbb4eeb22663a13f3f0ae50a745099c284b543cd615a562d9e4fa19116476ba4771243d232fe622d4a143c338a14e93b9f9173112b4e886458fcfa230acc8cb74ed3545eb68e88926549a28bf43ee219f17476324fc5f9429d19c8b0ce4fa1e793e8b45b99e9d8626b759464aea7f4503e18b3a8c93b319185897f458b93b2de3a19c5a8934197e50a743dab69da573f067359e4fa3703ca730f286469d8992862e5b85acfc50a742fd3a6710f20c67359e4fa41)))))))
(br 93 (br 139 (k 6 10 0x534b74ec810ee22290d6d3d41c8cad88d678ad98a9e95e8391c64274a367a9a244a944a46274912a506b522247c89a6889b491f91b242bd09c484e94723224aabf) (k 8 18 0x9f4c4a1a635f16a87b3c96a1a1ae325a53d25b394251243d3747e6226e5ece50f2ae49a8698a7b198a8b516b1925b0f67cbc5162a9890f244af6799b22a67e0c2fe5a4b24c259265f1198aa6267abe5f4112d47e6a2831522b3564897a752d5acec5ba76978b74bd3b8f8c9193412830f25e87a823dafe2a1264893ab520d1967c740b5afaeeb749d5725b2f4eeb68f8a9a769e93b99a3eb52fe6213a348fa5cad59f1128a34a428ca1e5f86731c468fa4a9524889157adc1f4af5ba765712c1dc575f90620d8e9306faba9e4ac2faf86e29c5f2fc4ebb8ce22d6e434ee43ea67bad893abc8892657a5a464a35f15e49a6457d3462a569ba1e9896b3b9e94f43c9da9e97b1c5acdd27678c92bd6917957a76a9a6aa1ce519083578cf218a89aaa7370ef5725a57adca731e3f23)) (br 69 (k 7 11 0x4fc5e9324851949c8c91d0491a1f3b444cb8631ec87538fe25f395c55d1ac4fcc5273d0b721c7b628fe4493a3250f58848b149d19233ac5275b0879793e324a19d9394654191852592a72fc7f8e82dcd6c928498abaadafd2715) (br 65 (k 6 12 0x16731cd6b792330ab5c5eb6c51fc4fe2e4fd6e97ccc3d87b91a9ca992b97a4715123358b5464f61f491a58adaf52d87b3c19ec727cd60ce53abd091f4abd6cf656d3d4ce9693) (br 61 (k 7 15 0x48a3a64adccf27c5bd5c6b2fc5b95c3599c5b99e5f9dc3995e3ba9c10ec91694c622a9cad0f2456e1ad3e6793743d1f4c447d924fa6e95c46764551f266c943d1916e8aafe3a454ada3eb718a8a93b8fcdc4492a5a9424695b3151f6491f8e90987a9e4633d2b2451d27e2ea3) (k 8 20 0x4f453c7d3333c43c3b21e5f4393e3b8af15c8713e9e99e7729c9b97d2607a3a9224fad50f0be1d926c9234c73b19e21c7d2fd2605f59d4657a1d5731c5718964a1e575314998ea745c9f1fc4393e7714e639d96c91a2e43e7615331d2739081438de91926c90df0f2dd6c4dd170bc57588bf6286f2fcc5ad9179988748d4f2b24e1f5092bd6e2828ec555f48cde23f238b8244ee5e95f154f87d2bc91678469b4890675a91acf17b91a963798c679dc2850e3eb1c57a7d266b12333c9f09e48ccf3b98e4fa4cd623e5b24c5a91a3a92264a3b231924563b5f2470f9d8454d653adc6f21c9f4cc99c5e5673)))))))
(br 135 (k 8 17 0x28d6299a3e53ae49123f0917284a6a2e467a6b0986814e5ea8c9ece5115889eced118aae45e94b4bd8b099582de562fd59638ee2fd4bc79514c70a4c6f686aa61c4a73dc242977b31d56a9c7453aae29cb1bd8ee2ac99a999eb98fc8c4255b8f8b9244ab50e62212a796e4ee2e97d6c911b52724f1525ea1cc6565548b27429d1795a1a8fae44ee5667a8e86a3f0949c52e3f1d919312e4914ecbd23b5123a9d97a429229d027ccfb3c750d4ad2398a772d99aec4651f4ee663ba4627c8d10a8889aa3ab733e3e9ba1a4ee6333266a8a6a61d4b58d358faa68ba1b230bd4451558a6648d3b8f8ab4bc9f539772b5c858ab25fa96a1aa696a1a98c8c1cd8a17e62c8d3b8fcae12b3) (br 145 (br 143 (br 89 (k 6 10 0x4acbb2fe9bc74a70d63da768e9575fca7958935dabc1bcaf4bb2e8b8972ac99338b22c4cf224998e976b9) (br 93 (k 7 12 0x95063538a9d466e3b93b8b89dc5c7713255a9caa156a73391796ae4ac93a98a44ce8ca258be3989598ea9aad191bcbf8e98b0916e49a5e4dcb727b174bd56328de1ec6f2ac2459fa292aa3a7b1724d7eaf) (br 73 (k 5 9 0x388a748c74a5a6ead92a1f45fa44734355355c244d4971eef68684e2ac7b9f8bf1eea6af) (k 8 18 0x5798d928ecec258b99dd2c12257a054e1625fae4af8b831a24c516ca72bd6e16cdf2b075324672f87d2591d9da6254464c25314883aa5458a647912c9125c6728c22e2a98c531f47928d628f5783248f3c8c9474915192a8927a51c541e4a38e99233ac572244b91424a9222453a51abd7e244b953aac8685ba8c330af4baae630ab4ed318ecd50dbd819ef653aac9e29c5ca628e8fa57adc6f1874c6f651a76a584352e8e2fd4bab96e53aae56474911bcee2544453b19d1267ae4911624eb06a5c262e6b14f4c656849094c5222d5592fe3a2246b28c57a622561222572b115e5ccf438972bf122a7559cc0ce7d4f4be424e6488912c46729d7212eb12755e1732b0bc6293aaf0964ac74578f4224a75c8b757b245ca2a308d64ea45467b)))) (k 7 17 0x25ac5858a2b9160cb328d3d57cac57ac29cd0c57a56c0cdc598bb15b5893aa3946629665dabe562acb34866f3b0b9254bf95a961732b52e764ee6f631729114b28cbf2cc57a76bb17655a974729659b165651cc5a18bf4866f091762e567270bb33e130d)) (k 8 15 0xf64456615b939722be3ab399c645fa969b8ea4b51929c4b96aa594657cdcbf8e89697e64c75154451929b3723b1716611ca719e98a2b195588cd449d1665517248cdd6a23a7b22490a331564cec88a2e4247b1b455b3ca893a84a33311365eace774b22e2d4c99dd0d771f2622225aa13315353f5593151cb592e5ba8e989475dc742ac9751a872f8c855a422dca72ae5f192fd66053aae62ad86396e9b53d672f14747a582a7314fd562dcaf59c765a2b6b123b33276465395253ba6c7c2ae129d8a4c74af49d3ba68a4c748495f5b4ecf6bb051d1d434f56224e5ca12892c6c595e9d9ed776928a5ca4e4766e4debf1517e9a9025188a9776d11a55d147d9d8bb315159391f4563a2ed15156b15c858956274b15fc7cbb15e4db156984ace2f2b)))))
(br 134
(br 89
(br 108 (k 5 12 0x11112333c27d432926f114bec6446dacd24648d729799f4f26c639594b96ec322313) (k 8 16 0x266a1a574f58c95c2495a96619a711565532b290a134d17652cc395ca420d9a618acd8cc353d722e4af30e525456184909bf94f58466a7a61c45099582fd4b84d4561445772325288cd4a58ab4a9425f89f444a91d52b6691128529938aa8b1a4ea3254bf5d93f23252a08954bcbf5d9754bcbf62cac4a6a238a8219b515c8cf40b4e13171a65a94248e620a96299e8f8f3231366194a449935f4cd5cad429c774193695976d32fc524752f54e1d63ea188896c5d2724d2f0bb91b3d372b6a716191c7cc519e62a3ed32fe122842ed5522a5dcad72549432390c4c4ad3130d33668a15451704f96e97a9d43292465e959969422f4a19a8a12f653315c84994e55d6c536b7174d551256539765e9269698669ca428ccd91a6e6193589b3c91c7e124acbb34c97ccd414a6330f))
(br 95
(br 108 (k 6 12 0x21d67025f02b8ae522a8a23591734f094a7aa4c548948d2254d2f42c5148c89508286c6acc8c89a8a22cd14244a2313) (br 133 (br 100 (k 8 18 0x18ac31ac831ec2aa5a3ca4cbb0899f9594d5299194f5652e285395262a8b11f9485389b2950981a492325d1529642b88a12e489296221d117c289a3388d22446ae516270d63d9265d8c52e489458c42bd865d865224c517475458ec22d5e96891a4891224a58891451912358f6418791fd265d8ae9873f2b294c8c91c55164f0b944e42b89215c6b2a4923144b9224a58896425ca59089713689296226329249c8a922b9334a4d3d1390ae214a91a46c2288c26d12393ac6aca26c7) (k 7 12 0x27e8aa44614b4264a7225695e9692d55e2245d912615465b312726a4c253939454b254656a111349e563caaa4894b49d5f556724e4915569245430882830722b8c222d4e9111fa7a4e89cac57a3e96aed73211392b2a59a6b8a46912468fcacbb5cca43a85f25ca59caaa4ae524e555a4835a0d2b262bb5c8b93c9131134c5065dae512254194a14595e4ad3369cc4a512bafa8f3f5545cab294c8d2311)) (k 8 16 0x11554d1f1358f8c52e656c312f8fccc8fa6247d1195aec30c5cc863e30e3247e12a0a6a88b4c9897ab99311065a186c52ecb984942285921764a92250ae448942c90bba7ab31114d4a4792e6a22a32948c263f230cd454fe4498a5d9152ee4e34c47e464d9a689091326469593669b142be4669aee131708b284c397ad2acac22ee2e918bb3158955533a0853cf4554c99fa471f2ed33889332ee6213353977112845dcc450a9261a47155c95330d692aa8a977239091f23f174d61313)))
(br 83 (k 8 14 0xbb26c8fb4c294a0c8d92988c9908c928491b4ccf88c4c2bca544e464b9a6152af2449b26489932a56484893252b264f0b1564bc7733da626caaad49c911aa8894897648511959114ae62d311257c632ad1625d5f5c4993b850d7c9940b2451d5f9597651d4b47eb293cb61653d5508345a7f470949334f90b24bb14f90a634312fa7ac698a6b2b0b72446351a162657655c7e46534454a5699425355f10eafa9aa95a8a485b5f5c49964c2c5289144a628acbc9f13919da64fb3c28e7a5e99e1a72b27d5590a122449f98977238992b52d3319f1328cbb0ab959466999f2951c4b662acaa2648a394c8e1eb9) (br 80 (k 8 23 0x8fa9e98b4c16f2f27d2148e2b13222949924f6622fa463252e2acfe1ec971ff4225ca54ff1a5a5492a495ca6ca58d310f4a7ac698a46a2324a8c8e2a0d68322a52964c91289b18693c7ca7a62b1a4f2b17895ac6d330cab0d6c91c9395554725a91cacc9218c9268699567b1073145449e56a1a9e5f25c559fcae28cc32acc30b061c8ec648e9e89b6423ed352c94ac32385a1e14b431158bcad0b43c8bc8c94a2257d1152e162230b91a1f4f0f642d0f5069f8123e4dddc4b616a8a46a09675d52f9491f88db5861930b50d2b47d1943c87c8d3793897a52c334c969a70b26d379891748d491314f475b1922267414f6565b53f5f5699c92db8c4422c812a65e8b91748e822a6922a622c9222a6a824acc991c862644db2c5) (br 77 (k 7 13 0xc34ccd344434e131749c505211131164c4c48481245930b36423e88b25272d586558bb25a8bb165625c6719e7723e9592b669692ecc533e13176989792f679111c4914262ed3112c92d6262ed111ac8925c48a56ab11a488e23f9764497140b248a8fe5d912b5858b4a2aab465b2b9) (br 92 (k 8 15 0x91d0d374ac69d5ca9a96a192f54d159592ba6a8e0eed34ae524cd2b9a9592529e92b5112b19cbba8c642eeb2314cf2ee9e66c46471f23e5356948d15958294cf8fb4c2ec89adad32b181a5c8e124ad9a2e32b4464f172aa57a46698af2659252d233242ee632da1852ce5212ec53da644977552acad94a9fb24a6a7f4b2a29091293cb494c8e3e2be4851f9199248e234f2236325b2704ca144b2ec5996cc6570b08babe67cf52142531918f2246bb2431522e84a4690a22c5222896484caeccf1768aa7caf2ce8a99aa35a89133c85a2a3f91762a8c57a54679865b91ea5699573250947c989932387c4c256bbaaca36691f08955cdeb210647a7cc3232b890ea3a7a26d9) (k 8 16 0xc319296a4687891cae1293a6f170918491912d95a6691b250f61c7c0f6c38fa6e9312b5264e24696b0d192470949e3e24709464c987aec424c333c5dcbe3e88909465118bb4c90a22244b8c5d0922f41484a0a432315e5d96e3893e3a8c31ad5244c459222e5bb24f209f88a44792052111e5d95e4f91240b25a60cfa0c253187c4c15244a5c991e64615247b0c28d86a544c52aec296224091347d22af2dd92325a70b226d9)))))))
(br 137
(br 98
(br 108 (k 5 8 0x50ce51d5653b46464a331708922eb35f94a1b4a92959311) (br 100 (k 8 19 0x2b2a4cfd1513250c8c29a671d272b4a126b5994f622a08519975dd4eab9154f64e4f5559bc8c454a59eaab0b4764222b2f22b0bb892f4751542ece247114254127b21a9889454456431d5352fa49114553d56c619030b2aa9e9554f515535414eee24eeb68cc867e8b2163689d44a46177232953f0b7918a32ecc3528b715d135b15b52a4783292b89494b4db7914a44c2d171727e998a5133afaa6979869dcfe228a9158e915256a0cf5539184f63229c8d1d9084da94a6a32894fc29a32a2c8e2e9f10b534f64ec7b42c6d13e81043a0d731bcbe36a4ec39f8af4fd534ad1722e9f9a48ba4ec3918a30b6578a4484ce26e2e93b0d4aa9) (br 135 (k 5 8 0x15d4ac48d7a14f234ee56b91534125a2c6464ae629d955a0c2456d655065649a3b19) (br 95 (k 7 11 0x4992384a3b4114148e128ecc5211394b5192c9230bd459a70b3a8c72ccce2f44e61699c85198eac45e88b34cb331cbd2732145d631117a4a8bd25642123288f2a0af495848754844594b171234c6aa448a2a0af622911168b89e638aac44c0aab212c8c733851986bd31cea48d114c48b22522a1) (br 105 (k 8 15 0x52a1c5725485917570a5ada7a295098592a8aa9c53c8d37142448a3292a1889232571158a129f13e4f59e4ac5314e951b422b5f53aeeb3aaea7a2e16444cf4dd158e83192a6793ea715e4aa2b3791c84264b1222892b858a125c95f3723ace33cce33c58a7d4eb31124f9191132f53c2fd5d0e0be478d687bb895c450bb39234bc9db3c9f9baf44b5624894257c9cd5444d14599133d888a10a54894311a4949a085993f3d09f52a7f731728888b50a6e9b9082550291ac48913f110af28eca4fe669eae499a86321677730aaea432313e5eb3d1f42e1317) (k 8 15 0x1629d8c290a833958c484eb231629db6291a42a0cac4ae671d0c74ae6259531a08992169eaa6422448122e5398ea98884f62e5e93d4e6564dea711222aed656914588c241fcca298b74de56444999ec845ba3eaba6f315c8a9152a6a8291a3a8125e63a47311845484297ab991a832117a4a8bd429022632f30d2345d53118ca0c519364e49cccd654f49f9392f6622a4bd4494b2d09b9fa62b4cdc5a58649c8e2242c9b94b171319694b11065646729ead298c8d721eca50f6b494b112570b0ea4888232a9e4f8a330e57239093117c890bd8a912a48bf2f2b69f89b44c5c5c95e4fd2b6193e49c8e32a1))))))
(br 95
(br 108 (k 5 11 0x25e8ba248ca6a6d22e36a6b5b02ca74892f56e9aa3a4ae5e8bacc97a3b15) (br 89 (k 6 11 0x176143238ac649a976aaa3a1268f97b2f48d359889e9765bc5c98a7b2347632b10671d63e99a560eaafcf51917b3158c444c51258a1e45d7709) (br 99 (k 6 11 0x4ac8bc6417a598594e8f8ce3ac4447d175d85da26170911224d4245e32c90fa254a55d8c63992f4451d17b2323a64c2d26b1) (k 8 19 0x274b1212649070b14a5793aaaa32248eabb30c2c662a0a222630b8484c4a58fa5b0b30d414451d2165897723909111118fc86a61353d27489a48b923a85a4661c867e246888f6b1274bb0a15396e28cbb93c2d3330e56224752c49d2430b092be8eabb30e2e95091a9e560be43a9e421fc7b8b85794f214ac27512264f7174bc8724d7648517123534874bd7248d2f8c912bbb2931525092631116284a22af99229eafe9d4e2c42a73193c450e13f57e5ab9cc45c913113270e4c56f2b1422e5312864e2842ecb931c388e338a12e4a4cc50e1d498a7e2fe9d4e5bc844fc89326729088984c5e1632430d72988c350c8495a93198aa2ca6a6222521139aaa92989125cc4414e8b9890e096b92864222e2249ac4448b1246630985911264b14249894e58ae4891122262258a4284c2e3e484b14662abd))))
(br 83 (k 8 19 0x15e27e95c8ccd2bd3350a3b1913b4fa72224af3a97a8fc44464892859aa90a967a3f0912a2256e2559e16d4b4f888c649950ac411b0b3688620c9b5286326cf61b4432947b26d6e20cbb91955678b72249da1e43e6a97c547b0c7230f6bb0a10f644d7d711f8c92ab2b4b48d256a19d84c4d288b4d4b4b52320c8aa34c64ee6a088cacda4ad4ad32350f0b4584090e31a8cbb26ccf5489693d2c490c551f9193b88a3a7b4bc4f53395a3a8791a4189ecac88a3e834747e31adc358f65a91a87b3d6625eb51b48a9fc8a99e9b22c96a229ea468aaed3e48d151069593e8d11a8cc3c97a468aa848b08a91644c8d0650c2d7ab9) (br 80 (k 8 18 0x26c4890612295de53d98a7e4ac7f9199252c2c3f93f150c943d462bda62556e22d364fac4d92429a8410d6993075f0992c8ce3a93e5715f4f94b9ca1e7f24c8ca4295a1e22e9796e51b4d639ca63331574ce6227b1724cc74ad238ca436f09b4ae423aa821395c6433d4ae3212b99c5c7588a1f651114e533958964cc9b3aa1f5b5885c5638b9d4c9a7e9e926834ad2303a9f54530e7b114c4a943c9e8390a4fa4d8f2b14e834d3748e724f54f22507110f245d3b48c3d3f906b9106619269aa772143e3e09dc3d633152541091cee7e4c5239597aa4c644ae47218a93b1d51945db2b3) (br 92 (br 108 (k 3 5 0x20c26d0687a3b19) (br 88 (k 7 15 0x146459369f19d1d13612a4597b3956495c85112c88b21caf2941dcf643a6cce2cd5d4fcbd2573122b21445198e8b30f643a54a519e9590e9b5d87726c424da791764db3c8921298912c88a44d8f445cee4a97a9e8bd9894522d30bd3ca5a849165d92b2f5a64d6628cc3c9f94a8aa6ab88b222ca59081ae16b2a2a8b294da2764387b85a468ac851911317409334553ec9) (br 103 (k 7 15 0xb347426f3b52c7b4fa3a27d22b513b52d3e338f648a344f9194dd230d7172dd668342c3268349e46236324c4912649f25b1145d1925b215aaec243654f4bb20d1d8c9228aa6c2bc872ed32479150bb4749a9e9131721d36528912f29e8c32127a44cc5194a8bb08e3fa231715c4c9dc5292c4a90a4494a4799c3ba0c2666e33a2f1d2dd662bc915eb4c5493e968c35ea12a9a330f) (k 8 19 0x2d50f20cb72b6d309519cd63da768ea1eb309a9e92241a6c3250f519a622e8316b1d43d662cd7a890f648c64c5ef225e8ca632d4ecc224ea49ec8713b88a1317449174bd2322e61aa6aca9a97a6a4452d91a2c4662e465319798691e4c48e222ce428ca633b43e7a243234bc97a46a92cc8c961555114665a4856b170b348c6b21d164bd23c9a773db29175348ba56a6a2488a9488a5e87a76b34c6662a52327284a22ad9614453d91c5d21088b4cb58baa6236765f53b91a1eb38faec5ea9234e428c93b48d2f12357a7c91a5eb35d847e62c097b2f48d13151314fc519ed15224bb2948babda62ed770d644add279184492d49d76a90bb90c5d6a2465b9ad17225930b)))) (k 8 18 0x998b9a12a454a758d1841f532895e59e0cf1d532499947d0fab0a26ca4ed2b08ea05715f56b485325bc5c54a92524bdb8a7f2f999214c4899e85ec8e2b190cf2ee324696a16a46a951311232879a6444275322054144c6454cc59e22479bc82bd9e4997a4e8fa1f51319b28894b5234c50f8fc244b662099d54abda4fa4a9133122244cf5a623a9597a2f511137330b2b892b3d8b8bd4b642d38c87d1550f03ea3b174ad2135921da923594854b4932f5110525ea271240c64f2b102af335a56f5263a7945c8ba0e32d9))))))
(br 98
(br 143 (br 108 (k 5 9 0x8ca964bd17b190fb6b0c61d6485d3c91a3287ae4a5a4648d195c46151a5e1c57f1d) (br 133 (k 8 15 0x5e98e4cc245ea4263c44b10712c612a48b125662948731092e6ab6519d2b9092948542113092c57f2d2122842e6b284d554b4b6422c4af10228e22a3ae496c257a424b1485298bb4c94931262aaac309445299584c612bd4a4a1ae884af67e17b115650212a831e4a1548a163c8c8489cc44b12128896295204a995aa64445fc24bb63c3c91850a8c7925a91ac67e28c794b692113770ef3f56e2e27e52aa52d909494aca5a7e96c8502c9) (br 105 (k 8 15 0x1194dd534445c9114665e26ca514cbb908489929b5882e696a35d4af4f4ce8fe4cac49dc848eafcbb3bc5c9d9860c248ae45ca84b1247098b93742451e771790a542e4af14e4619eb90ee3fb0caf24c4654690a3e762233b48d2fad85193ac353c4998629cee961734b162a5a42519273b2591d0af61cbc90a5f3b12ea3c8c14e468ac5e565daf412a7b222a55c8e218471484f22249b2548b9e521408379372f1365290290c5c8c903234c839a649529ca5a768ba5c3d99e9b11288a9562b3) (br 93 (k 6 13 0x978f661a528b96e2ce232b4ccae98e8b85f1ccb7518bb2312a9eacf0f14722f2384a2248afc26e96a94894545fc8c91a062e106a517c7b48d52c9) (br 89 (k 7 15 0x2334b26c22e53c7633334dc30c5b8972dd872f0b184a3aa2c5e332b02be2230ae4711e4812a494a6238902994181327397a7a5183796e73588b72b05b61d2d2f23094cac476a298c8e1290a2248d62bf18616e5cc8cc395c3c95a3a30d23246a494f2b0675c94e658c92b87a6f3b) (k 8 18 0x1ec3dcec5c9424c86f54cac9d87b1bc5cadca396e91162af958bf4ad4ba9857a0cbacae7ebd012e57090ee2fae6c65787bbb909464a10eec99dc5c2a4b18494a50b1ca189e97e51c5e4643cc91299f92f4f6468a8da832fc4b85ca8d7a9090220ca35492e5625eb3af53d2045c942ce932950a391aa5211d8b192a54a66464518969e96f234b4ee5fcaed623264a5a55d472de4694841c8e2f2bad92b12b8c993111194b657174a45485f9472b4fc5fd4c775e8a32fd3d8bc8cf622e8ed0c28d3d8bc8cb64f5590a1424993a8b31952c4654b48c2b8b923958f64654b48d52c943e76c317a638bd2552161a4c8ca5a4e511484a14b4a5408da25c5f29488a6290c646c632a14b5520f240933192fd2a9b)))))) (k 8 15 0x2cd72698abd4539505658489561cac2f48520d72578c920d4b09b4b99f431323c906ad854a0686b32fd862e4952b6832fc970615c93254897ae5612a502a08b988962b39589f4dc578a292b4b61cac4ad0932586bf1864846184a0c2a5869b89f20d7257ace4652d7f15f4348d2b2fcc32562e4af59cec309022cd2b4dd622664a686b34dd2b5c92b64c741bd7d5999291a8e48d9f09698a093bada244197e7b1924197f230af4197eb35dc5c5b9422fca3cad8651d4da78359463cace7653d3b4d8bd59c3ca0581185112fe3ad9))
(br 140
(br 89 (br 92 (k 8 20 0x4ec4ee3e9e99e4eccf2be67174fc9d9335599ea5a8615f330b14cea24499f3b13b8fa6667d0c4b8b8cf29d29a4c7499a2e831626795e9f14b255331a6becec69c462e45e42bb08312e3e8ab0c2dc3396eb19794e3d8b3aaeb129d562236725c25d6253adc7b9d92f5d98610241c7d334445ea662dd6b4451f0deb2d349dd6d294ccce4fac41be5ea594658a22bb8bcac27d1d4ae2e45d77270839c889184cf12e52cbd40ac63a29e9dac412d635706e118e69d962b71465896e2c4f655a9e565d8276b1426e6a18b14f54b8f8973913e94d8c8327a90962bb0a2a971f27d62949772b8bc8c4a676a692929d152ee5e6181bcabc79335b93352d2b88ac434e223bb3c88aee2f0f21e95a6e4ad3991895c467643c838b92330ca1a7c9eaa30f20d45948a348cb7117524f281167a894666c443cac63ad9) (k 6 14 0xde49cbcc34a52318717061a4e9d8b88fa7656a125649c4450a244ac9fc8c44c763f090d34dac463c3c142cd91a225551145d39a2891b0e9e8e936d9)) (br 83 (k 6 9 0x50d3355ae4a331c2aca39589792eab5cc7c21cb7485729f92a4fb4c9595e5e84ac8355af4bb34d7323) (br 80 (k 6 12 0x30d3334c8b95e90c8d0f04bad29fc5da68791f095c5cce64b4d3f486468a986b90951f6464d84a902a7a772312354947a4ca572d9) (br 77 (k 6 10 0x16288a552115651b1c276ada6667c5d7633cbb4ad156181dd3f8f8c958976212bb4759f1769ae42dc41a04478d6bbc4572d9) (k 8 19 0x12114315667c7e77171062ee4220ca585b9566751c44956c92ee771f8bb4c5d91f23ebb8bb0c6988f9624eb4e2e909565da6663afc6198e2553b112979062c52a9089dc45528aaacc312a548ee8aaed721925fb4ca34a55b4cc2c4ab5cc7c9d30c102379ed115c8b956d3b42512bb8bcac5f9114ec5dab699c5e560bb3dae4cf45587272568892b5899233c25ea3a5ca3588f616eb128d2a41858a5cb725556619772b5c85d9872b548bb638c916259577090bb28d5f27334c30a5a7a830f467324d330e3e52d3d15e36afd215d92b12aab22c4591e55b243ba7c8495eb1a4e34e76bb5885dc7c834dd9eb98bc8c5f9a6618c31175d95b88a5299a3e8aae65663c3c3e96266817aa4a349722ea2b086d30a22ab1115596e61aa45596eb107723cab2fc8b8e91d53d06a306b23e5623e6e4a547a1a7d7228e27e469dae52ad9)))))
(br 108 (k 5 11 0x2544dd7743c674b851d654f919128aae49ea928a86d94b344fd1548d712c5731d) (br 92 (k 8 14 0x48c5d9624dab7314449192721d5669891aacd358947535235dcac2250b95a235314b95d24919a6338d358cfc455a6918a35d986224a12c484aec2ed2250d245dc452a224bb2c458a929536c5c2ee1688a2e8ac84508fe16e238ce8a9175894e57c8d335584395e8348c6349c98a7e4ba5a91a1e1b4852854ea38595b1234c92a09b4f4b94251d175789730c2d1522e978970fd17858c6b111742d2e2c5328969923262918a3ad8f635923559fca145586bd) (k 8 15 0x34c30a6539958d35e98e26d6731095273310c33352a9398ea185a2f210f20bd4dcc798aab392969bca495aaa9bd2542285172f495448918f24c52744a932b129525375092a0e6d349d12bd4851748c444e8972ccd348d623c8a8c8c594c8d328f2b449374b42f522c0a2269a6e96a26922b28925b49b08484bdb5c2cb330cd32225e98f475342ce969bcbd290994a6565897a48c8e630908948d8e90849e1653e46c7508dac9)))))))))))
(br 112
(br 108
(br 132 (k 6 15 0x505292975504ecd5458c87529a99224cd86894a1a88a328da6a8726aa38ee43b349aa824d6daaea1ab14bc43b0a4cd1faaa1b13568ad4650d65b3d27) (br 134 (k 8 17 0x12f2b4c51195c98ac334c30d2e9ba660f245a5e5ecb13b4cd29b39294389ecd45dca5234b89ea9a9acad1b1593369f23ab8bb284ad2369f14dab972b3cae5e10f2944d3350d574ac4cd579aa532f12f3b8789a93d4d4ad8da1f2f44413fb0cd6262e4ad88a9b334ed5127aa784bcf6c69dc8c66b22b3a7b1915a8c8ad2cca1328ad2e49e227731dc5498361466db2911b598cd4bd3d33883254ad3bcae8ecf186659a727) (br 148 (k 6 13 0x12a56cf4c50b59eac25c8a8a5ead2e6aacf0cbaa85697b554a98b0f0b1a3aee14b4f68a99d1d9e4792e2847529aa2a7acf9fa4e1865dd14cf143a3cf62e2f452d5aceada5ecd4baacea5d361f19) (br 140 (k 8 23 0x2833d27ab152c27aa699d23b3850e9e4e54353ebe12b0639cd56b595535357759d0e2d73f4ed234cc58dfd7759d2e4fd4b4cd1b15a9ccec58c8c88a6aa5caeae09d899132555a4ee96177cfa77575a5334fd1352d9b3527691d3457c834cd9ab3d149aa76a2a369193ba4cf68e19b5551ca3cf5451755dd6225456a859a4fd339ecd49ea9ac593da2c8e3ecf49c14b9aa7293a7d9627d664d4bb27d8629689cd48749da63348989f4eafa52d1356859ab48b30cbb66cd59e2260cecf568b52b4c54e97b3549eca20c9f2b4b124e4faec5db0c4f9965d95ad30b32d4b132cc19c883a38b323c975d8bacd48356b3e7b172966696733682888cf45cb9314c319e65976b12f46797a61d2c67c4c569626197665b366a2ec52d139aa6693b2cc5b28b199a5e6eaa5cd5394ad2719e69cee9b0f) (k 7 13 0x15acb2249513eb92fa3291ac51351958ac316656972d30ca2b456df495194274cd25566792d67a12b3d2268a2cca925e9eaa2ad516c228f3d04156cbd394d44a95b2baa9232da26aaa5552f56cd5455cb3c5cac22b535aa861cbd6752d8b0f)))))
(br 107
(k 7 14 0x4345ca1b2d2328516e4b917519731119e9f9234fc4eb3cc115a929b456a2e2e2d2bba4667cb433eae96a22c186856511524da308cf26d0b2d12d34a45a2bb0245565bb45175dad44499e6096a518ad12d62a228cb053e111629632b42d2a12d5952e45b3c8ed447f49d0b13f44ca6a272f4651d4ae9251d0b96aca2b622bb25a2458a4695a58b1a44706bcaa2b28b15447f5aa8da309)
(br 132
(br 103
(br 104 (br 93 (k 8 17 0x19696ac486c4cbf25a2332d32eceae94b596928687132c8316a449522c53b4925a86c4f324750d2aa2de9399e293c1dc5b96c31968d2274ad25d962b6222fd264cd4b2668da972f28b4718689c3c58a5e43a97371189798cb327c96a22498e41a2165ad2513434a2a66bca16a8cdca493796d1c65aca88c3c9f8308cb2c99a1f2d07997a271124d3a2750a1fd454cd0f5481f4a93b8d3492156513b2d5a84ecb511568a98dea386f94a472d032349534924d1b6d12d58896a1a852053e599164792647c935589f25d124b55a24d1a22687d1c879dc87a6737549945892f43d0e21d2f2fcce2b96e24d1fb392d4466f2b07d2ab1d2349da4843a26ad27ca9274796594525f1d8f9915a454d5d4fec244eda21cbfaaca4a3a7f8d5242dc872ea2447a765a91) (k 7 17 0x13f55cbfaaf471399faae2dd3f23e962273f3988d224cb27c46ab49b56c94a273f548b71263dad50a7f11d3c9a532afa469354756b1b03715c6b51c771cc674f96e5295630cb11dccb2acb754c3c0e6874f926558b719c8754a2c4396e0e52d6342513f9693f9da3f291d56a9110e5895a5ba921e596106979ac20e523aa1cbf11f8ea5ab15aa5c8991b25cee1ec8b2cc9a44d262ccad21c5991eb144d529d)) (br 84 (br 86 (k 7 13 0x3351321c4ea5259d2f112cdb0827d64cdda92f33489a672233488a4644c4d2f928a0b354b266c69124ec4eaa2af674be8b3f31a4e9911965255d11aaaf213b4456abe9b4a8a52c8afb8501a22a264b3507b2345b2ed1b4389329cc31942048914f1ea087ad346d9a97cac4d54151ca0ccc9b94f29969334be7628296b35594beae4bd970d) (k 8 19 0x23ac2d24a4a9c46cfd3523c1b5334759a89962b325a8eb2c25bcd29c8d269961623599a91a2695cb51d594ca2fa6530242e932d2364a26d3517621c974d8914ad4e4bcb165d273a25a53aca4d5149691b25c89411e70a474cd19ab29948d1e6f21768725c66a264396ea71255da3ab30d6898f2cbb091d4b48d2cccb12e334b144d6610f574cc915154e65d26aa8928e4cd0e9b93721eae4b82c4fe459578dd1d2b2ea97c7496a6649aed66478d313695ccc2256299a5c4ee5eab9625bc3d4e23b79164ab893879dc97ea487dcc97d85970d)) (br 134 (k 8 15 0x4ac2fcb14594739ccc95c6c99986898a3a9d6244c935fc3c568ea2b449acca79989b2fc3acfd162c4b32b6360939da5aad09339a9c8187b348e8824f9623591e4d89f5f83b87713d2696ab48f2fc49986a718c5fa2c8166a5c12e5b9685f13f13429265a45291a4dd32852d299cb4934d89b9fd694781e54a46cb4991323ba6e46a4d660ee40cb55a266b3a94ad05b5450e9912e4cc3c529329995b3765aec529625b9661dc935693b9b93b4ad1b26aa0a3b37ab8851822cd772d1a4abab65e06b27d6266a9c4999a5dab61ed3) (br 89 (k 8 14 0x9691243926ad1d45289b2249356ccc4991267126338f31b11a2499a2c48fb36aa1555d4ad45b088fccd375164a25a8fd1d678c88d264b114a58b3692bb1254659a3e8f2465252ed623351a2253262a2c0b7474cd455d84d48da4b351246c4dcb699a8abb5698a9d07b29cab3e87d094cd165024c84397e8999a4d11b790e5291d4e20f2408fa389d43e8e43ca269d8c9110819f8b2389fc40933354ac21d3f4ae3e88aec8fa231b56ad4588da6685bd1c691dc97cb5110b1a3d5d372931f9294947d2d2043ea241dd1f4db34b525a8fa96322d42dd3759d5753e7697a5a88cd45889b66d4d5ad3) (k 7 14 0x14f130974498a8cafc4498ab10935fa32204995691eb511192a32bb2326195a126bf12696c648f22296ab56a4e865c649b09165937255d98b35061d1d3e16e8b4d9064788b0b719c994590219c8759d7666afd122ac9f0bf34cbb45a6c8f8c8cd09dcbc66cfd17251a67705ac95168108f52d3f4e52f45c6452c855a99b0f5394b43d3346d8a2d55b2b)))))
(br 95
(br 96 (k 8 16 0x55492a334d222a6df56d18aa29b451ee240a932d2663f9268596228e4b8ef2f5d90b2ecb123ac593867252589269f2228f9264f82da4e288ee6f25a9f4465e85aee7eb3051b1489468da948c5554629762ed634959d74a3a168f92d5b55d1748d62899a53553e9858c89f24e97d25851124fd744f91487a4e639292736813e7193d1d2947cee4cd0b47d0224d570dc7717685a672717685cbc33692b6c7d662ab6d3355d08daed1493a5297c752b2b25e24e87adc968ee42a7c9da5a6690aab21e93a4c498de43d564fa9e8e12f49e9296a462149143d2d55927475d9235353b0854f92216d768ecbc51e770f14955d3ba696649c9e6621e93a4cae927aaa833b17f2ccbe4be2653cb6530d) (br 105 (k 7 15 0x94ab6b125694cbc52a9295a9c59935bba562c4a797ccc52511599332ce1a95aec5e92795c2c5269a42cf64a4bb42d4a1495364f35add7c94a665da162a2b10d265aed0b97d3c4cd194bd6556d624ad4f570952b5259384465ebb12f5da77332230b4a5662d685a4eb14a4a4a4d7a294b395d1c0a72c4bb8ca4a892f66a2773386a564a53342cf64ec8151d0b1265dc354aadc3c4492e2ed662ce571f) (br 102 (k 7 14 0x43c19d125292e2b45999aa2a710f8593f99a3e5dcac9fa7295a923427f1b5335251d24d2b8f91f24f2310e28cbd762333f85acc8c8671644954f0f44ac228ea724d33a4af48785b21c568f64b94b795954e15b33a88932ad23545770d) (k 8 17 0x49a528f88ca4e7e29440a327b53a7c48c9758a162c48d5389a0da3da46b18c8b2bd11949acc44c26a271f4992743e1627d1d43d62d12562529342d2b59ab44bd1291919314a3a924b48d89a8631926891126296a5113597a322272f47e92a525e971124bd4b2b4f89327d0b5944ce4e9196b492571114985a4695c7c314b8db5414d55d96a3e27c5124a28ad6932f5989126cab0870faab4891a24d624da244896a51d37230b5499364091224d1a62acc59a66218c6498b12464697688c1ad631a1425b06bb929b58c72d0892949742897a24a525cb396a7ccb23647a4c4294aab25a658cb97c8e1abb10f2b52642cfe538932ac1f5124352d4891a4c96a52496cad0d5290d4ba7c17d22245231746942c6324c672048d44865a7c934bb44a3a5e4b53e51c9788acd76a3))))
(br 135 (br 105 (k 6 12 0x8f21b4d1fc9f21a7b0bd4fd6ca518224e94b04cd30d5110a2d8eebb86899aa30d5488cada86da42252a86a52a8d366aa7155545254666a176a51ee1acb) (br 101 (k 6 11 0x331a24b14a4be0c27f07775ac6324c4b94ab71a30b21a8fa162bf294ccbb47d0b9f89392ed1494bd14e5dc36b616e4bb44951764bc354aa924a29e6a2173f5757a2c48f2de1acd) (k 8 17 0x232bd4368e8f885a5694af45868f0d6092b2256143416c8d44932ad54a9c20d2e85b44c507724d1147d2b4f8429269f2a64f926439dd738681dc3ba329d97a964893e1f48351a5d7a12f9fa6a9f2324b8491162b214deade4fc951262af4a925e559194ac97d96a62f5195868e50d1354d933b88ccbcc32334796c342332f05c5d10a0182e873157a4bcc310ebd869537f152a3538306324b92544af4a93562dc351e0a79faa496c344395247af4a50ee2d848906875ea5d5a1119ba269f2da89a6e47cfc28d1259d3706f2054796aa2aaa8a28d338ea3e88a253f5b0ad957535dcc64be66298439563197d4626f2f52c4ea1ca36188741a5da2bb23e6898a3054d29425ca586a56225135eb148f17a4b952ad25a8897a23ca99168325a889c52e8fb4576b7))) (br 91 (br 143 (k 7 15 0x246cb08c95acd4ba36938516928912a528f258ae2b3c652501fa5d2958ab5a619a6283fa25529749d86b311d6694d11966a2723305762ccad69af4254892ccad698a95dcac12258a5d2b16289c8d7626e89c8d6ad1) (br 155 (k 7 13 0x92b4c9396a4352d444bd69886b4c972759729135b4a22a0925a6a46152ad0b14b92da6a46d194aec27c8693e972d36f095d457a68a9323294c15db1425d4d48cc110d4ba4a52982a6cb427d2e52a4660c44bfd257617aad4954969d1c48d5212ea9abea6982bd2a48ea9ad11a3235d856a7d4f1fda733) (k 8 16 0x8b1fd52b12669d05b93a9c25eb31514ae5ead588224ad97ccd4ed330c91a9a1a32f4b8a08d1b48adbb97359d5391856ddd2e434a95292525b0d2a5832f57e6648d0d05252e91b44cb14aad97ccd6fa783455197da44be674d152a511997a22c1b2aec34ca3304bb86857ed69cd566a226bb2d5a20cb26d762a55a8ea570d494535765ab465e3450d0bb4ada22ee1b2fa7ca434432c8397af49f11620c714944492238d245ecb51132e5e9713534454d7a68cce5f2329486b0576c50a716c792d64e4ba36628869dc8122c9f2a5354ac8f12e44e46d117a95ab46897a34441a4abd22c9f4b90d4aca9528894950d29cad2969a4945ed4d7b17b671a3492a4a4a5b0d4ae462830d09b53e1b2d25719494c560cbd762ef2b2a452a9aad12f588fe2232f53acda747))) (br 143 (k 8 17 0x8caecab08948848aed2e25d7a1772f44d565889744d6a3d94ad1052a1c68c4d76c5254ad09512e44cf73f49d525ea56246a28ce9f91e5aaf52b047545a4a572f4495aa95da9c1d51d20cfe0e29fb343a87a954ba8a18c6291e87087a4a572f5d89544cb5282496228e8258c6874ce968996221d592c6d651440a8e5e92f25266c52671928ad14ae5ebb4facc5e8bd4fc952b55225cd12b44dca7166498d697a98a5afaed3e2a499a7e56a54bd66b2c224975392a4bd474ed531128c92a588951e4b1a9a7d6626d19122952b57a13e85accaab0656d3) (k 8 17 0x16c59a167f25e50e8ea908925d2ba3a8c3f92bab9225187125616c108eaa61a56ca4c512f5995227ca94283a9124ecbc2cc9d97dbcc55450b0b597d94a499ca48feafa8cee14a9acbca194659d1cadc8c21ab39793f830b56698a89dbc9aa9aa0d952924a95c2e5a3151912318cc342d9a35a2613e894396c9793e33a873321a209238c98a56a8cb55eaec99a161224fa2432a550d21644ab4975490b27c975db2c6092f24d3b30e1a04ccde319a69265cbc9f4ed0b599851dc3bdccad9a885b04a52ce56d3))))))
(br 105
(br 134
(br 150 (br 103 (k 8 17 0x5fa565ba8420d552ee52538d2b10d2ada5e52502b91175045095b6921f99448b221e8315a4294375ac8a5286322c4a1a4b344693e5896e5291e43d2b27c42a04a5539135cb0412692208bb2b4494aeae15b2f2774f2533799856a6f3387aa44ad4a4b85ad5746d0e9bac6bb0b15d9d430577711629f4ad362265b9264baed2b27d1e2264694a58aec9f4ad661a45291e5bc4c6b0d2b124d5a2c48d04d8c8caa4a52a510e479365b92eb92b57e6d) (k 8 16 0x2b4cb4dd2743ca4952153892e5590b5ae3492e4de5bc5c9bab687cd54158d449d9635543f93ebb0ad97a7ea78b8bbad3174ecbbad32f1675dcfd7e16997af6b797ea78575264e8bd548c95a65aed6e5a45ad139dd6cc12cf3f2b2b38c389e4c9fe245856d3055ba0aa65de769fcbc1ec6d9f9837587ca497a762ec2a549978fe9fa9c54a7e2e17695a92a926e97a2e9112f53b056e2b29132cb1d257f3d0a7b4aee15aa72aa56ac456a9ebb5b935226d988717eb660aef2f2eabbced31878a9a1f2f4ee7e9bccc9fa5e4fca72aabfae256cbc4fe5e878b8d9a3260ddc5199645a9c2b5559f8c15de969da57170ad4ae7f675bc48b1ab4c9caa8971b4b12cd7656cbd7f0b)) (br 141 (k 7 9 0x2259a60adc9f895ade6e938a93343ca8250ac62f511826695249cf454d2f59e1e222b79bccc5463a5a53e2b49b4cd764bd3d4ce5628493879192a4aba672b0a154a931d16256966bb43d9a2e295a3a9b25495a1e89ae582cf) (k 8 14 0x129334c10b354d6f5b84654e5cadd8215a65976b716ea766cbc06f44576c197888a16c148aa2bf1414455253c88b3d82292a9c454166a173717e4f91eac8a7b4b0a4a53ba6ab62ec4bd6698a9c9714e9f1762635f4bd4e4fc5d52535292ed6342c9583d465264ecbf27cee4ac914650aa713e5dacc0b30b8e976b96094f11e99d7cbf2665fcbc539633b037cf54e5f9515dc5c4bd4e5657f0b66c9c4f98250c56a575715ca7256c1679299b8ad27c910a72f576aa922c19789f2ec9da92488bb66982a71295652266afe4f3f08994889588895397617b5b1acb3a4cbb27e98a9c4994f330b72b4b950926aba76cf14eb113e4a6b229d4619e65a9d635154893ced5725e61894dd461903519d858ced2633cbbaba9cabae5820851268eaa54e276891a4a524d5a2a4ad2c5424ed2f214a1adb3ca0a5e9dccd9b0f)))
(br 136
(br 135 (k 7 13 0x13f3044e56a48982bf15a9babb591e48c9124e8c3225428728c27d0e51892a7d7e4d5259799b2b2aa4ce4a2a299cbca33366aa98aca1c794bc92b367ea91462249f509725690b47d3110a895faf44fc5fa5ea5304cd538c1a88cd4a5514e89f14a56afccd5d8ad284a92e4c5916baafc793359f17) (br 141 (k 7 13 0x15b2f27d5f257291fc9315a95aec959661427944d3e27cfe27cc31cc9b4bc7c2250e8f96e3d91f2ed3e47d7abf03cad54227ea8d1c975f95a15d475425694ab50f29d1362850ecd4b5661364f8ce4b8774ad6ea113644accb91314f66a95ab552cf02dcbf44cf5795b5312b4b95d89715a9f4e89bcf49bcc4a2d2496ae59f17) (k 8 16 0x4be5249976bd4d52b0a12d49d2baea2e55249519368b92a294d85554666a2273f57459a1d3e21ccd4f53728e9ed5c36cfe56cf05a9833f599134f84392e4faeb3f22c81475359793f55d7abf17217e50da53119aa5aeb3f27e9da3850dc5ad2f4624bd60a244fc9fc4862d697aaea753927e27d76a99e9692ccc12fcb0a6f3f948894d4595513348ccf5024593e57535d093d4a79a57232948b397a2635a0c50a33750d623294d2e266d67c5c284ad4e9772b5760b7a9af42cd6e4bcd63e47c9f53a5630777a39492f52b9ba7e12596aba9e8b53e95b3f12f55cad5d912b327e8eaf52b27e9597b1f5f94724a16ebfaae4b06d3b59851d0e0d91325936b397cd425abf2b54315a5f9372f2ee6a59a7c2249b5993f1f4dc3352f44d5a489762fcc12ed3e13a9f459574dd4729d673f27a9289312d9ba3a6e8fcad9f33)))
(br 146
(k 7 12 0x95c9ccf05d9dd3b2f582c9c5c9ac4c60b0a9886359fa4d1c132772862f5767a6e176b730d474f51793c6c608c114297b3e2e2ba9c972cf9ac3ca497a21e7724cbd6093f4acbd5149a87732e2e5ec3c309629ea67271665ec6d9a475494f48ba1ecd1847913b3b926c19c92f0da938b6a9a6d97cfc2c567494ad0b09f149a39b44f6e2a4b359e19aa5d1d3d9f885d258317332c08922c59a60af65b19)
(br 148 (k 8 17 0x1971b1313061e93887a4d0b5fa3ebd16e139a7db5131372865a87d844aa1f554f6d246d0fc28969beee608a39432d678cb47e63170b5ae947a88b3534c193a8a126a196d24292cf8dcac46d435e8bd4fd27a6a3a27a9aa569f2cd172f45ea2e93da56a0b2c5d4993a665d61f454e93d2668ecacb321f1724e4da6687af5820da14da3a1e6d9fe64369824e8a6b12b5d1cbb9fd249f96e2ee1e8fcd4aa8b717659a9547a493f51d4b5954552575584da2d2b7d69755866b1717e569720c56212f555b50a5a89b2853a60af65b19) (br 150 (br 140 (br 94 (k 6 11 0x2859a589461634747d3e42d0f1723c8b9425690e5cc3c8f8a14e89f2b4c15dadc15a7585a3e214cd44a7a1b44ba1562bf) (br 139 (k 8 18 0x2849d0b5a4acc599b4899dc9f2262e8d6810b15998244cb14ed943044daea6d27cb35f860acd62166cf64d779787766c7c13a6fb8a922ccda1bc72be9160b236916bedc4ba5292f1aca314a4484d0d582bf21c97acf0f15a529424eb3c4ea5d030b16b5fcda5a9822d62b0fca494cb732d7f5f8d61124b96698afd0e2fd465aca4969abac57f1ac8728f0660c33d3fa48cfb893f9a9dcb893f646929aacd9a4fcc1a5ace33cc14c56752e734704153b22899963865b6aeb4ce58d2af47a4b5a4e4b5ad4a5aaa45b345eea6b2a96a4dd4a9cbee33d) (k 7 15 0x15b139589462fc87ac4a70da5696aa6942cf2765f4718f97ab2a9a8f3313b3d47c67a6619acf9d94785a3f2b0cd43d39678cf2dc1066d2759e5bd1cbb8b3cbd3332e8f3f0bb0824edb4cba3a670f1125893a97c7d3f351478593526b3f069ab88e43cbc4cd3b418765cd1d9e2849ead49d5389d1b4524d29a9352d9432f5b8cd19a5fcd44f92e5dd4e5244b5c56eb38b7a9cbc5fc2e3e4ed3d47e4eb3))) (k 8 14 0x22e87da46114958a64524752c4ca214a926895aa4995c5350cd67a174929259ac73a06a26d24ceda72233c54acd5bb683513428eda1aa745eac662a12565e837a8e40c5d2b2a3354cb122c8ad8cf2ed6626d8466d444bb7ab4aa35522651aa3315481536d6792eb4c5c8bcc672ad19eada829c88f99e5ecbca31312d4c133e2e5eafea22d3172f52b0ea2cca926d259d2939112ead9836dc6885a8f1712eb32f562b9)) (br 140 (br 141 (k 7 13 0x5e91f23eb2b3d3395d153d28a12ab72cd9a9c844d4b9ca8a66d1c66ddd9e2f4b52cc95976b496acfab82d53eb5986bf15a5d93ecf9f91f2c44eb3c5693a65a7cbd87cd419e59b03354ae72608b34ad9a6057a16ccb4fc5d902b493f352f67b2f) (k 8 15 0xa4ce4a9b34c12f460cfd2b28a66aa619b354feea54eae9c8c12f65f1f09d0ad5a93a9f9a88ea84a49a4a3a7f4559842eaebf969a1b35454e656cf29aa29815a4528f629cad2759f3910a3693a1871f2768f942cf16f3366a545aa2e6a0bf66a730b5bcbb2a6a0ccc514c1aba731f23e99a7e5611f50b34b1274b53057a4ecb9594a11395f9835895732c6d2f59a15766cd56551722b3d1c5d6629fa5e4fe726099e33e3b0b8bc3ca298228e5da668f97ecd1b4c1514b5598a697b47514a2c7d3d9f89ccec5ae8a5559f9dd1ca5a3eb7c7533958a5d54a5d14568cb4f8cd514b52ae9db054f3d0c19ea24a28bd9eaecaa8a3304b59eac42d4c19ed962f27)) (k 8 17 0x5997f490b960cac27ede2cd4e5d8a7ade37a5e1633453d2e4fda68e3682e52f0b3d93d2e5831712f27d4f1fe7a4f68e499765bc5be9e9727a7f0ae3fa7c3e95a5caec27e7a60d1e2e284ad24cbb2e64e2d4c113ebb1772724d7e22f4f27a5ca63571359ee0485059a545996ea1c08548eeb730c9f16eb31bcb9318a92cc9f89977491479aa564fa4d9f1b19e9ba1613b67a3f3589ccc9898251cbb42c4a95a5c94750b3c4e52a5c97ac18b8a9255552e4162a9b4aa28fcc66b0f)))))))
(br 102
(br 136
(k 8 15 0x32c86a6a95aec27aa956a4a8c8a94e5199a8ad4fcbb8689fa2e56cf139495199fa5e9a9195661a5eafc4f4bd8c83aade4ea7a67c645dce4ae4e49d464bbba89caef17170cb4ea3e434ad47d7616656aee2e14a3ec3459a1b190ea1b5335156648a5412ea945d6a529561572d545a3a568e99c5959a848bb3212ea14b4b54c6722d6f2ac92b43632ad6781d51d2b56622c5b9591d2b61a12b392b62ecf1669597b1f05ac64609467d2b5662461a1f4795e50d2b62ebb5fc6c0c21a53b191e5399a827e9330d5a4a8c3508931dc9529e56cf2ac67adc29d2523e7ecb5482766aaca5b192a5255e84ab0ca90cb8c95abb1769d0e661a865db3e2f0f)
(br 134
(br 135 (k 7 13 0x931123492d2b5522c93f3052ac32dc2f92e52b2c24d2d5685ba251953893658a7319020c14fd1295a32a75eaec5b92d32cbd5dac4538a3a76935f93129ccb5b96232ca72f57733093529564dc54cb44b90254cec549128ca4c6956849a76ad1a4854a8692f24b6d2b0ab23487321e32770ee590933b98c3b93549aa54e1524bb0cad0e45f8a961a2455ac542cf) (br 141 (k 7 14 0xf24c8465495d4da51d1c911135125f335f842a672f25f172b4cb5baec26ccb5bac456926399669185997f1d16e5f9d52b232ad1575268e9595a8be34b65644cd051917749292bab039f2ae599038d2484dcb9cae829aa3a93464127818e977491a485369892ca98de51912d2cd7650d2666cf) (br 153 (k 7 13 0xabe7d675d54315aa392295cfc292a3afe7e53aeccb246b2aa69da8f4f0832b59e2cc9729cbd5d9972f12e5d85f99659d245697b192a65eb74dc53848976539fd6f25c2469d92eb7458f32f65951495712ca5e99650a8629d1332ec3694c45dd2498a925dc657f27) (k 8 16 0x96accad32c6589ec9c59aed1e9b81fc998b8c6bbb787faf855a16524a3ab719265772797a9c0fe1febe2451e1fe172753819d2d30456d955b42d4f2797893897c9c8f5ea9d76c305b9385391e4b551144ab1e4fe498cf2725d9610e56a24794643ccdc22d4e56c9d515dadc1323cd4576b2a7a246a3d8c45a57a521c4392655a46bb9382ae8ebb27a59c9d4b9793d4ed4b2972f13bc4ad217695da6624942cb2ca59672d4eeb32785afc4195a2924ca0444933692324cab40a67f4da2c292a526c93448f2b35db3c4892f48d0b2ad76116b129296aee2e07f0eaa3244ad4ae4ea714ebb6193b28f2d2c76f595791265956f2465abb5449897a9d9191322baeb5967c3a97695da49196c2d7e1255694155d7613525a39fd2b0fe1fe8e959259f3f))))
(br 146 (k 7 13 0x265769c9624e6171716e4cd7e1665a977494ac50c5d3767c6c9ca6232e2e5ec3c9fa921129edc458d262e2c57a332608b32f5768922e61139a492a9f97b3d17a5dac533938272b39aa46cf25c4ad9e952dcbd49e362a6a7142cf0ee6794296c5d2b09fab660a9d1285853a257658af61f19) (br 150 (br 140 (k 8 16 0x26a9da7e85b3cb749c8595352d559e8a330e8e11660a9c52ae2a3a7a8fafca3916cb2ea8e982b70c622ce689b3c67a3fad2c9131775b0c15a672b8cf45b99e61d1d1fa4889986bb27e679874747e6b1714a1fd1b679962257e5b8499133f27ecf25ca72dd271624e9572d4b233d3d2d463174aee217e67d1c5894abb4ac29577751624ece429b6fa3ae25d8b5294b1276ab2f112509624ec76920cf47d5a19e8fab6aa8911b8fa665d8aaa24411e4932859e9d1334fd1b67976b19aacc5da7a182bb092c38f91328c5ae8e8e88929d76b34bc47e8e9aa5ec38b88bb2ca108fa24655394285b0e1e22444a6c428f2328b2cb5b80e645a9c9b2ceaa894f57ebd) (k 7 14 0x42cbd43cb8833d71aba1e8dc5d522b6ba9597b3126a85a5643d8922ea9a576922e54a666219eadb2298c5ea35522e8d8a7a5eb7b12bb2965db3ccfd1d1f15b52d6f5da8e8fdac67c6c67a3f134484bb3cb147d4349)) (br 135 (k 8 18 0x15b6104d285528fcc442cb12eccf98c5c133ae96947e6a8998af4187470c407a97224ad618f69d19d4e5596e19c4998655c7d7e4ec224975693a5296e53c7ca1678498c24495a8fafcb732e662eccf131aad1cb8db45b9865d99f4518735162679b62e0c38f8cf85a669595858a3f3523e3ba3d1709a3a8a744afc8fadc44ab2a29829892f9fa9a859313040be5a95d8b9faa6978fb0c1123eb045508f2dd129d53aed7b19) (k 8 17 0x17f2b4e4305439e8bd35295276ad644a1a8a72176a3a7a8928693171961874728a59aec2cd768f9dd4e2ecbd5f8b3065286d218a72cb17abf458c32fd330c159c7d2a05aaf48b2554e9cd1ca3d142ecbd53cf51f9f91f2c4bb4ce5616f3d27e2eea5a9cb79eb2c9edbc2b67b5b28a9eafca49454e68e56ccb8e9495c4cb9e8a75053d5145bc969186fb5a5eb35eaec29d96b18bc64539765267b3505ecf42867b7517a2f577458ba56a6cc416656aee2e938a4a54c4a721812a6aea2accb12d513a4a8424a665acc450ab59e2a29c98144e9256a62cf2ed7e13554d971f2f52b12f5eaed2712b24c752f63e25e91acd76bf093569491769ca934529256ae29c8935dcd5661d4bb4581671f9ae354595b3e331b))))))
(br 96
(br 147 (k 6 12 0x167172dcb914959a5628c4a4bba492696acca4a7b2b8e9654f442aec9386afcc3129618a707753aee1a07728e1abb5b92f45d8a28d4329a51ec70d5f93b42e570f) (br 135 (k 8 16 0x45cbd21a5ea568b8ee9f22e8f18b979065188fa7e26a712b45e3255c6b2528ca5f2d1472948141a673b24e1a1072f5c8b9894cb54f0d8989ba4c31a2649a9d2a2ea4ee5eb392a49a270d25ea5cac53c5d8acf12d88820e772f2c513868418a73b58e2e44d174ac44e1a8bb148f5dadc96a22252b2a4ca0a6233e5f5719e9997594929a38b92c729a8cec8993b5dc4ed29498c651e95132d897ddc5cced130642fc793b4a547b1cb61a4b51f12651ced2f42c86ca52524a4cd0b96c465625a92a1a634449da234313962a5285a8c42c96a7a8651aee2ebf2aa92a5a4b57214e9f14e96c5c899464b97685a3ebd8c9190a79da5a5ec5e3a4b42529528d12b09478caa295a9c2f52d53aec4ab3e1ac3) (k 8 15 0x465250e286a4a2cd3e26c9f8888527d8a5cc5c1bc7f2225265b2f86886cbd3e21b2f27d7a5490d25a9cb1529495118ba3eb70b5a4a5a88a321134fd1d7147444cee4baee1a2de564f455d2b9ec45251575fc975d94944d654468e95c367e54547254b90851dd770d27298a5b3d23a96a72c52628ec952918a2e577118b93f4ad4d4b5258fafc4e92627c86a2eb75d9192dc2d53e4da5cb95352d4963ec314f1dd2f4592a314b94b44aa7a5c98a3149f96c762e16b3d2e67e45c972e4955483bc5d37928c0a2749444447025914725f1a44d3db493799a7c2dd175fa7a97cac9b8719ea265884f9dc5725c21693175f8974449344d72bb86896cac5da8e95c3632cf)))
(br 93
(br 147
(k 7 13 0x1a29fafc4b54568add2b0974a6b6b489f5992d25c95d34b3167235f9494f53749497ab44bb2d6f1d2cea28a1d153949451eb651e632d30e2e95a9a22f6916b57cb751da225d438bd6d4d8ec3c48d315f9191e56e2fc5945c9917f494889717a8915151d4f50d37b494a53d37ada632d878b72cc4c50e29c79c7a6e52c3d530d)
(br 150
(br 135 (br 142 (k 6 12 0x56d55194c41be525c92f5dc736ccc344d9e5dc7344cbba9e8998433d2e5becc94ac289ad8abc4e62d109743a9ec98e65198654eee29ea31ccc32fe6267c5c5dd47546d251d1f5459f35) (br 136 (k 6 12 0x38ea7aee61c5d2b0d15a4a5a9a5662d339fd644d5172f547751b3514a54fc9733d0e4d4a545cb9a673fc58d1314ad28692cfccf619174d53fbbcbc18a4d2352b4f8ab68a2ebf) (k 8 18 0x1474a4a392e28b479f91f29d5944e9a67cd458a7e4fe5e858a3cfd4d2d66abd28e5f9474f9334a494cfd2e4bcb7ad84e96e8730d1367a62d1087678bd29e172b13143a9e3984e68e97ecc43b764ea574f51987171295bea699a5e618bd2645e90e5ca14511325e97c44cbf29d123c932912a2a3a66a911e2e53e5f85b1d54f23cc34b9b6d24a533c9897ca454d7797cccac952a79414a6ef4752937286aca6f2f2b2a7d1c2256e4794e5454f4bd04bba9e3994717ad897a2f5b12f14ea6b9926619171994f9bca429d675dc9797ccc59d29b6a8254eb3479f9171723b9125b5815f93720c7724d5a870371cd624cd7e43a5f771414a50e5ba6f132264195ac3678bf645131865fc5e630d25e33cc38b8a8ab6e8959228a92474a38d045cc5e1b25))) (k 8 17 0x2b53d345310a3378851dcfe97977294b34c53f0d2569aa9a3153d13744a462ca9254c365e1130d2953148e2eb727a8ba569a94745d2f302a8d244de5e89a7b6914f5890e53e5e9ed5c1b5515ca92b48dc2ce5ea3a6f3386b3c988a4ad299d1d5731e439672f1512469221d72b2a7a65c5e1abf0a7db468cf62e9aca42ff5233cbf27295c5d37689696248bca479c88e24489722426f6d58a5e89b3c8bafd7245d8a17eb794f2feb62fed317117ada9a91adcceada1bcbf268a92d4ca25f475cb3d37a49372fcba99e5fc5e631d2b2998bf33e2e9bc94598a2a97354a459a1a4ccc3a392e53eaf2f67825d7a2161a6899f2f5bc64679a25e94d13e9764cbf294b333e6a2ccd12f6531f))
(br 134 (k 7 14 0xad8fe91c5cbf14dab97a65c3c08b2447f3b97a49ab4cb5b832d629ea5f5725e43a269e89ba9f134bc936967853d5c932f48d82891aa352cb1a8cc424c878d916a8b3ca587aa42f4cb878a88874dcfecf0cb368824cc3d533f05ed1d538789bc4cb12dd2f12629d965ec3d5333) (br 140 (k 8 12 0xcf47c9f13d6895ab709ea4c694459e4f4bd2b56f691a28bc3c42859d6a9f25e3e5b88d2b53d6786895a5ec6cb39552b6b25fcfc319265f89e32cd68b1a25e90a7987d144697a8e92f2f51f1a29597b0f5accc2b59e5b8cf2dca3a283450e3c8d151d161e9d29a9e8ad4f65e1664192661d1c978f84fd533c96b470cb68a5d9e3452b5b94d14765a228fcfd53126aba228fcac1731132d1f6791d556b647547516629fb4498a7e679478898b65c5e1f39) (br 146 (k 6 11 0x5a923492f4cb2725ab3d3704b658f25a8792d57a0a9bbd45319a853a5656a2e5ead49fd14a88f2a988a730f) (br 148 (k 7 13 0x26aad12f8b8798faf45fa929adb5651315268b5d07d344ad5a84bc5cbf46945c8cf4b6a3e52d174fe6254c68952224975e9469d09d2d5a22d4a35edd5511e6aa2ab4b645751e4bf9ac3ca49960b55bd265e5f94128a5bb2e2e4c4972cd7a112c516b311968fb4465b031787a731d0989a30f5ea564d62333) (br 135 (k 7 17 0x57e7ea9a2f392728fa57512da5a5315d4bf4bd398b97aa985ccbd592fe7f450b9989514e49c89d4fed331aad7499aa29fa620d1a3da5995e5392e4c55453397aea27e8dd1d3354546274b52f4b93c97f3518a2e4990cf8f996889115ace44ea3e5e622894c5a21728923e88b445751f9acc5521129d514a8951689e4b5262a95e877146cb2d298af62f1d) (k 8 13 0xa9545391a25c8bda4a63450fa5c98ac2985a299d1f4c55edd41a5914e952469454e47d564f2a8db45b68b65266a396d4c66b5d2f29c8894e469244bf4687a372a2ab2894e47d3c8795e4a3c8951245454e579564689e4349c4ad5a8288f25ab3cb72b5533d13a25ed12b56a3ca72344ad54859a253132c4dd5259a56b90939aa56ad1514e545136924994525c9d65895ad622d1678a912e988c55b8b32e59e26d2462a144f99e5bb2ca493aa296a54af62e1225ab452b16ab3292389723c89a428a365c5d7f1d))))))))
(k 8 17 0x8ca0d1713eb92a421cb12352e09e8319c43a5e9788b4423e42cd43dc453e54a2f1d1112153e3ba7e5488325c85445a2730b16895206b29a84834f839a1c975ca2c9a8f24755252cad95a4c8c8d14ad1726b1d678fe1fe3e344bd85812e8b4ae66cf17b0b88898ab20f2a11f632bd29a8ea229f49afc4b8573d92609d9ac6497a332b25e3d97e58c5ca9678cf19f172a55b534bd8ea9c444bd4752585885c5d4ea31729595a5145f4ee34c751168952ab1628883f9eca55394625d2b4983c850a3f294e63a22cab44e32d10d12acb14bc8b8eaa51767adc8ca3a33d1d4e8508734e55acf1454b5391cc9767c648892f1f0cf5ca328f9fc9d0a8a3f3567a52a6c753e0ad45e3a50b3cb725d3f549192757ac3))))))))
(k 0 0 0x0)))))
  ⟩

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  rcases hFmem with rfl | rfl
  ·
    refine use ([(106,true),(131,false),(110,false),(127,false)] ++ [(116,false),(118,false),(117,true)]) hs closedAll.1 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [hp1, hp2, h110, h127]
    · exact hFq q hq
  ·
    refine use ([(106,true),(131,false),(110,false),(127,false)] ++ [(116,false),(118,false),(117,false),(115,false)]) hs closedAll.2 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [hp1, hp2, h110, h127]
    · exact hFq q hq

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1.H1 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1.result
