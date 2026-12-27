import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1
import Mathlib

/- Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H4.R1.H3.R1.H3.R1.H2` (p = 107).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2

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
    ClosedState 108 238 (0x200800000000000000000000000000, 0x480004000000000000000000000000000) ∧
    ClosedState 108 238 (0x40800000000000000000000000000, 0x480784000000000000000000000000000) :=
  ⟨
(br 118
(k 0 0 0x0)
(br 115
(br 109
(k 5 11 0x29ab0a86b72cca3cbd332fcd11ec549624947b8fa92c9)
(br 149
(br 134 (k 6 10 0x29a4ca3a9aa82cb29a4c9622c499a0a6b0723e46932a6a6a9ece469c6c2654f5d99e9e8bb214cd33d622eccf48d6b11) (br 135 (k 7 15 0xa92bcd1334b5324166a7504b59ea3290ac45892a909528baec4f66a8ca42c508b3467acf0b32c4cba6a5e83a4a1633d53d2f88c549908b2d6da41d1b4a94f1f19650458a7a9ca2a92cbd930ac6741d26b98bba9888b2d5745d4154d675b) (k 8 16 0x52cb1126698b556cbc67a9e2c529474c9ba8b197b2cb19a699c6c2b4b52cd928ca532514a45d765999659cbcaa24ad64575533d4bd8218243a2b592552f5685d98267d65674f52f5a8cf4a51f16a54cf45695e54cbd9223ead4a4545194d517609224a91aa72d447d354aaed9a0593e91a569329519b2119647933d1b2612ee6b19363043f23ce6919269f27a32ca721caf26cbb3e91aa912e539439f9570cecb50d4faf95b29e3e4facd63110cb334b59493f23e6613ec12d42d6dada926b38f859b24cb2d62a19a484d1b6934579c4cb628a9967171354fa3f3318a6596741196b55885aa558f57c8fc5c4ee3e49acc59a723dabd7707)))
(br 134 (k 8 19 0x222cf11f88a3abb17667a64246a349d47245965f849d465790a5ac459e49ccf2dcbf2d53e32d1146c5a9225dae649add2a32cbf2dd66b123aa0a0e174851f48396e9f102592cc42a55629d10e5f89f2cc9558a94445768fa2a448a757d094ec9915f539274ca12cb1474452765a3eb51965baec83a3ebf58aa45d94e4ea2a28c9747cbb2fd62ad2ae2eccf4c8ea4fd232a33949d3d8891b4448145e6a13e9b1fc4cadc8d96e65c6488a368ba0e6358b348b83cd654b4f4a92fe9a29466a9d4f45e6a1969ca054d2968246d0720ea7aa562c50c52651f4563614a46b14834560ed1) (br 138 (k 7 21 0x22c52992b5314276cb4a51141ca33eac48895e928238c6a789546895af87f24e4e1fd36a31469f11f23683a227f5191e4993ea913e4a952b11624fa66b516acf081a893eaf952af649114957610699cbc99a471b126b9a670762c5c99a1e325114962eb3083946a9a68a32d4a929a9ea5b1b133a6ada2ce5b0716a59c959228cbf52d2f0e292e1571948b52fd1b2ce3ad1107444ae93b2f58a3a929a321) (br 132 (k 8 19 0xa6c6c99c8d0f0b12b65f112c699a328fa4610a4a4b59e8cb304993e89b4e91ab125297a1c0facb5895e568b1649e45893a5dafd524f4bf4bd19459634cd1f48c98a529eaa52b3f176979964cd8212f9ea66a3b04bf548caae2a69571b1825d99f0f27a54ca52d0a953652a499f234648da1e94a468ca056232240ac4cf64829d4d9ea66c133cc945829ac12fcb728d622dca36a9931b253234fcd427b474cccb4fd714d6522ee4a2a31151d418fa1e8cacc2b4a3534a9162445354a935598eed520eb55d899a4c94a66a8ac59213a2748d23c8544502b1162c92ecb56789fabe8ca5f331528cc7c9a962cf60c5c48daa508d559867b554d608cf1f49d174694f54d5a8cf5357e16a5fb3d92d1) (br 155 (k 0 0 0x0) (br 131 (k 8 16 0xbf2bca5112c1324998fab105f957335766a24e4a88866a7a5597f358fa7c47e221331b47d7154e5253c1be369493b2ae3f331aa8b9aaa45a8bb92a1e50cd35b5355fc5f992609a6831a7252763566b5d8facc17e66ca4994b48d294d54e8bf3358a505290cd3889a2f92a59cd5318f84d4d32ce524c8f29d24e4a87b4498a6a545634b54525aa2a8254d2e3e1673526b115895f1c47f2a49f8cda9d45352c6a9d152d46e521622ae6a54a7c4facc52e3e5467ebb9993312699ca5314d58b1704da54b32a5765b87f2a499b2c99932bf2824cadd6214f94a4ab712abb1328bac59a2cccd688389a77f282529636d32d8b21) (br 139 (k 7 14 0x98a829aa42c54942cd53a8aec4be3230579a4a4a23b2f534d5496a2cf176929635b0cd2353553492ab2bba885896acd28a91a429aa7ebb948c9af6aecbd4f4fd835cd6348d9e2c697a4a91d15355045ae32a8a6a3dcfd218f97323633722c1ab3494852f11b5ad2fa4d9d6127e97ab35b2d697c7e6711) (k 8 16 0x58ccd39153291a6a793d4cd2954c8c48c8d589272f1a6a1c7c49a4669858ada498da56d25532727299a4a9793393d4c589523344fac53d2a63e2a65e0a9ca956a6ac5290a927d6266a9e37351762dcbb6694a5485d9f56d28299a3f3d102cd58c841f4ad23562499434d45d9a7218facc8891f8e88927aa894a58d245bb242368ea46a753e7aa8a3ea99a85d92653c752726b1f2c5662d4cd304ab2cd2511d9e8af9aa7420cb38ea46a7135475315187d286b9a7ea5c7523579565a8a32bc9964b3c6aa3660b15a23344d51d53916a0a4a68cf4629966697658b3c5898b1f90c3c2532349c5fc7ca8a52a922e7e47d2f9a96623ea92ce1f19)))))))))
(br 116
(br 108
(k 6 14 0x1464dadc7d2e42dc9992ad5454f427d2726d4a2954124a9ea629d2648d2256e2dd1f285964d53d16f255a8b72354355572cd27a98ab4b1)
(br 109 (k 6 10 0xb6aa4b72344aaea46b044e972275931553c2fc7d9994e2e4af26cbf2ccb7928b722c7d33c5f93649c94a78ea944cd4a31c9695eb726d6229e3ba7a8d22657add730d) (br 134 (br 103 (k 8 18 0x1252bc2caa99aae4c1344b11355c9631513547434d95828a89727c7922ca95c89b28d6e57962a50c152962689949aa4a11a4faa751454b1529b4529a223446d1a8b5c9d44557268982588b9304b12bd4a7d0c15285393252a357268962851265797e6088eb05592dcaf529254ac8fa5692d044196ea5282aca6572294812fca7688a5204a91529f58a744688d58899aa56e4d453c75822352b5ca5427d7e5c9414f452936a3ccd6ecd) (br 138 (k 7 14 0x119545495153b0ad53cb595a669d92b58d344f4b52c69a4292b7d1334f53b5885bac56b7116a53a2f5917e8117e17f2b2765fcce9abe8569625fccd25b285a9173baca942dccb469631a162451b4a34a75c90229e53ae4bf5288f97e5b9d48932d6b35) (br 143 (k 7 17 0x9911a55a242d5125ca945f8b932c99539ac14ad14456a5c97e659d413e55a3481a08af3055952832eb29ea833f8ea74a2a928ea6aa099647541136ad264cb6685663aa5274ad5f9fc4094a44aa24c936085b2a8a9292b115644acd483ae69595aa5265726895e14b352049ec74a2d058265a4c4a92b27d3345d65475416096a5249ecdd7e2554127d72b1) (k 8 18 0x16a8d2371d0a54291934c12a6b3b916b79d85bc7596968c132cb72ac6094a559bc5694a7f22e65a0e63a3d273313744ebe4451ba795e24ccb16a5c98e6f13c7f25a65a3c1faaf4f999474dd1b9ea9c222659ad8329d6a569374ed2b6154aaa8a7c8d2ba2a5a11e4b9564dd7d071fca294a4b70aaacfca4a5abf276a6d3e664ad3746c46e22a4a7665ccede2748d294214935285f23d2a2549348cad63cceca46d2d2be2c7119fa9f33ad9654cc3a9854529c7d09f29d554fda64ea328510a3aa348c93e4d96eb59e860a2632cfea7a7e5797f5f0a559d446595e525414dd2b5faa4898959697e57ade8eb1)))) (br 132 (k 7 17 0x1273354414953966a89a45b1dd8e578a7a9d96d511a88a8a15f4792ad417e65c74b535666a8a744a9664f9512cd476a96a3563ab10c73463a92a6a5acf46aab2a6a228eaba4cee24452f16b59196d5476564b5514bc639726aa3b2b4c62e0b358ab5712669ed35652d465b5692234752d4b911a459465ab566b150a927cb18e9a2408a92569d035aa656b1345aacf) (br 131 (k 7 15 0x8d1f53d0fa5ca525899245d3322c5c95e7d52897a63171725998e8b172639f55a1925996f174853a2dca52928b9522dd1633ac6752c49d5ac544e88b8fa955891f4f48d535114545992ab156cb44a9661424b9564f95e45d5a54c54499564f95f2923296ac58e0975998f2947da2224b1275414f48b98f194d56ad517e16e5fcb4a14ec5a95b1f4cd3d44a9a07526652469aa64cb43465a50a774d4f53acd) (k 8 21 0x2c4b91f458aa6324b733c9329cb1ae95d2cd534fe8a2c4c93e8b292b4fc5545a6a948512595aa69f92a8d1920cf29c755c9665b97e64c554b354f52d0bf34cb72c4b352c745744d255625388fa2c63a9c7d064d7d5b51e5690a5a99a3f178a93d4fd1f8eab447d3d538b72944fa2e2355223467639d4468fa52a2463ac62a2353d1368ca7aa792ad44cd254f44f92a5694a55c7d261369f2e491add9ea9b349289296ea50cb8c8cb3264ed52da49d66a198e5588f5bb34a291266ad6522d4a91832d0cd3b94e2d5a23fc9460956579971d8f8599aa8fcb48fc75624bd4749c3bd2449ca95a91692cac8f96592c862b13))))))
(br 109
(br 102 (k 8 18 0x9dd0c9dd446094e599c4bca5a28cb34fe76b746455d6f5ba8e9fa332929eafa8e25486a3a92a72a09a3654288d8ba60d953923aa8a3325434d25345b9370dab842d34a0c36920e22534f5baeeb3a8f1b4353f4765a4cd2550c8c8ca82464b78da8b2f08f97a529183fa7cb360894a5f2d25e91a14775bc4c28b2f4e4a346e823e9a22dd1992c3c639725152117294c953911a8c9372f5190d8d95924b1d23a92ca5831f) (br 134 (k 8 20 0x132a6aeab0c8d0f4e4424a74756e5fc6ca489ec8d622a31b14b2344e9a132baa9aa4a1292c8d2d2929ca4b1f9a8a5189999168923f091e63ac114a3a92a10a44a2aa8c6c21647253051aaf88a92a5294192c8c50647332770f27b135b81accf29eae60c8d6b053ea2cbc8d5352eae498a7d8ecaa3a6e5fa77250b72eca727d5f5ceae13f5792ccd392722fe4b1f9aae44ee4a31284cd45c9355dc9646213352472587a2623f355654d44e7223636d1) (k 8 17 0x17d15152d334e9354a4c1b6afa624a1d1d4196c7c5b66b2125c1299ab2ea8adb5759491a531f648b2b028fe7c91a5297ab6a99ad8236b5747d730f1825488c9565997e6d6152120442aae57aa69a2a569465a24ed43545922865bcee8294c6c99a123e8a752813f575b6661d6ba84d55754d447e120ea691148d5b55294c9447d1b48e6617e4daa5294664aa5608c123e4d64aa51ec8f28c8fcbd131524688550d4a96aa31b6485295e96b04c92ec528fe54a769691b1b14a2958228e5e92c7c232a560c4da2192a346cb72c42a52932489ab94a32489294f6c14ac7448c8b5291a324b94a8d15053317254a747d23a4ea145ca346497258a565e0b942946a917e4cd927123e7f5b464973514642757267a346897258a5636152cca42a550491a76c9052c8e9a29682d128e9da564a12a90a942092a8494a53ac56f15)))
(br 113
(br 111 (k 5 14 0xb331c9f13d51c6f2232f52d3e5353292a429fa324ed5351e4e26422e5eab51e3eb9) (br 98 (br 108 (k 2 3 0xa6c5d1f) (br 91 (k 6 12 0x24c8551e272524a8aa522af0d4549fa8ea7c9647091bc92cdc4961a8aa273309197f251bca14ce2690a332f113485194564aa7a8251c9c274a342851d24ee48d2625f5d2354d4554228ee717) (k 8 15 0x11928299c4d1725e6790d45e762accfa48a533cab49893226ab578a9434af23e86a122472f899218baac4554d4f5565cb250b2523e93a428986790a58c347d8b886a333b21c47c5ccf12786a128ca268baae4a4ad3b49d130ab51c8789a3f25ab925a685296249c4c8aa571f48468a4b192928aa4b179781de2b1f4ad09a1a8c48d255582ab023eab2ab8a85595f2545612157258b89317f255361a2bc25f138f95e49c948f9434345c57a773923e4995f0d52842a9b0d58ab4a7a6626a86c8e1210b458b91325e25f1f2be2725125ae91a4ec64919262771f4396744d258bc344e88718e1b35529194cd2f21b1f0b5abea0cf63e94a4a99c2486aaaa6a5e92c5d9ec1))) (br 134 (k 8 18 0x9949d3344c2bcd32ccbb1d68a9a8a3528fa2947d33d0a2a4af4ac4489a563ed344a8bb2bd6e4c947390e232a4a4ec932bc898ee4995eb706f15483498ee6445926a64498ee57b3d2a1455891465154134af58a55250931dd2a9289a993e88989a9eadc9933c38a350a14e91a2e24e26b70b792a6a4990a9923ab14e92722618d62a58df232764ca4c99ace23f5791abea991f1be8e8709991a6693adc4e5615891f8995f53ecf1752b04444af24ea22feca30495234bb2fc48976b726d62ad4c4274a594689ad6a533d8247c8fa4f4b44e4a2b234e2651912a533e72d1) (br 138 (k 7 16 0x4f5498896eaba5e24645a133d45cbc882a4cb64a9512a8d12aa4a94494bf4a91a5912d2148d5364a71224939423f93e3250a5196e1253e8daa3214b752895468a322eb74eae4063a1c7d1348c91c9c4aa35564991124c45abd3e29ca55b8b71274ae7691a5e5bc9497c5c496468bc2415711979172d92f49a2d92ad052ae4c72ee5e1732f4a84e8daa32145da564a45c4da4f2f24f2525e93a4655d0d5ad1) (k 8 20 0x1258ba26134d14cb044b56e5f982c90fab09424aac4d90508fb196092a226c12acaf2cda2649b217997c8c97c9c4652724eae4e50a3449d5955e21d5da4c4c54a4e97c7d1d25e51ac6aea7317173111a2d99291f45d113649796e92a86889b31daa80bb5daba931345c3ac44d91139596e9ca86928c1345258ca226cc768a23f193666a25f1747c9cc74594b91864b113665aa5143446da61575296c29894348d334ad530eb134753b2931709a3ac444dd6e8bb664a50d112269da2e2dc9f4ed176cc96ca1a26ca947512384a268b9174edb325ae943444848b7899b325aa8752146cd542dcab89a2e45db284c969a49d1122293c7455a56286a6c968ea996e89c24d99e93b4cd2f49c49d51a694d2ed6e2c527535822a3372dd2797a224864b1711a4d8aba196f093665aad)))))
(br 106
(br 111
(k 8 16 0x2532b4bc4ed2f95c748ea5719097aeca795c4488a3a9a9a24d49518e59c451d9d84092b11262acc768e23349255214d4b1b1d2b97c7c90a7a47d274a855a8f3d21d53486530704f49362abca52d4bb16a5dd4d3f1472b1525296ac727e5f130b3639462acb344ca35a8b327ca52aca92bd474e89d1d592324fe1115049d4b5134915e9d9332ce3e4bd219b9218395b4ce26d12a29da66bead688c65762231913aa194890a5ed12862a14aa331c4e4d2268b63ba7696aec41a261ec8351abd8b1712f486328ea2257d2754cbb4bd1d89a6a2ec951464a90299b145d98b190a52bd332849562c4e2eb7)
(br 131
(br 139 (k 8 21 0x12b2caa6a141cd5a59cb48ca6b3b256a12225091396a6a2549b2a4c12cc77285254d4609672d166af4e859b34af1525b98e57c4d213fca49784aacc9f11a9b6684dcb5452a48d4669627caf1254ad9a4aa42b34e8ab2bcea2cc1c46508d66cd12a41b04255663db1c44666418ee9b242af3fc7c4ccc6218a68996630699cbc1952d5b49131a552144c13e5eb7a7e3f91e571ed0626689a0f5e47c8e20f0e2cd1356c978ff332671fa59130feb3296b18f71faf95b51d3355aec96a9a334ca4d4cd4b512129b6c65352754d3e89d136a4cb52a232cd5352d5093b4b54d2855ab113e3fabe4d4152d12b52535acc734cc469e6964c4b757d7b4d64224a44a6268a6a831cd33978ad58c5447cdec3abe284a5abd3ba9ae62975b29671256955b6662524a6cabdabc55a84ada6694cb626c5) (br 136 (k 8 15 0x14925a46a54aea7e87a5b3d26aa49428c9454ad494be4a25e90c9490cd5459985496e9aa2d194946495a59a76558ab5bcce7a930ab51e7a4ae5e254aca5ec132c84b1d265ad434cc4fd662ccaf9a95263cecff1f2325093d465454d4c20ab9987b3d4b490a6acd37860acc951352059a6092a90d15553e92d2b6822936d4b4ad8488c9429f2a56ab10589533d448e290921525424acc70c3215693d4acc74bd2192c54848a61c4ad5a892a66959a9471ee56255252a64209597a76afaad8e0fe871332d52543ced66bb) (br 151 (br 73 (k 8 16 0x5050946458a660a725424995489f21d173f2542ecb14b93155906af8814c67e4655f2833fb8919a4858a5d31a995157ebac72a647d15a891a23e8ad455244d1fcb91f456be4954d4b465456324b4ad3064ed112727e57d2d5dc184b184d5c9e664ccb151d29a988ac66c7210971bd969da3ea58d79629752c2a4ad2c596a995f0fa890f47d2145509afcac65a9247d77ad92d524cb256664fc9fa594947e5621cb1d193351d3d2c6a735) (k 8 20 0xa4a6a6898f6b09726c062eccb4396344c37830c52c52e2c58e22c9b57d4c65cec8f98e578a92bca519687629763315a5d95e196579066f54887688972bd8e3f12e459066595e2eccb4392c66d6b4d91e6896b4cd766395c4cd76658c530418e246a695a266b628c543c9921a3eaf08325d8e9592a54ac4de632426392a0f315277832442b55d3186639d6c5497caea8e98a0c2c44d20d8fb50eeb4a8248a4f4924e95a18344c7254c2504ee46d0f4628e8314c639cf26332c72a48b24493d044598f159983790657b1c7718aa4a7e4ea2c952a62618a588e491a9aac3452b484898a9331ce3e12e57b26b1a0d5315f131cd3a4cd631cc4ed6b68c9758e324d9528344d629f089ac699aeca0a74b1455525052518a58d4ca599733908b150c65cce6ab7)) (br 157 (k 7 15 0x12d12b31eaa8aa5b5925ab112d9faba4fd25a998e95b34a498e95cf4aea662333f57ece454c551d534ce962cd5350c5de3f3313c27d6a45a6692a1e7a0c587a5693a2c9914394b454f4cc62a7aa5c952d4a892accb51ecb72ac59a744aa5659aed9a23e9fccc8ca644fad56335) (br 160 (k 6 9 0x57d2b21e55d4caed1cb72869598e93cf4bcaaaa4a7b2113d4b51262ac443ab24c47d4967a3155d4b53d9096335) (br 163 (k 8 19 0x47d2156d4b125b5a968d956b32dc58a4a8fa42932437322a8da425bd0cb792d9fa9f3324a5ccaf2ae4353041ace3eb7abe2f8b322cfea9845aa67f1625f0ba346e62c52e2cd8f41abd2606699b06b354c99a4c6d1dd213447e15e2d92e41a4c960fe178be8fa4ccb2b8454fe58acc55d8f4b55f47d66930a9335665098a5896acb0ba6bc8eaf3788b2bcf644ca7d4ca9a673f22c54a3e1bce246a7eb355868abe7f16696ae6998e33523eb9942afa6a96a345a962a94f88aa5b494d459aad3f57d734856f29) (k 8 17 0x89a66a1d249ecfcd117320d3324cb34a93f59c8b27cb3439193156266cd4a4a7eae84aa34cd2c466c9d3d9ad645268659a2644d3e2934360cb30cb598c69f9a93f5253d2b69588d6fd5d426e73549d7c2d6522ccc75dcd1575211765899a90cd5574d29ea1aeeaf8b324c32d6bb7a9f3357e6a18d0f2ac55a1f295645ad7c336534d9f93349642b71259e8b12caa8ab6ab21ccb2dd8a132a6a4cab53c9f4fe661bd7357c4eb2ca10b3659429f2bc4cc9ea84af4fac4c51425786f284af21891526b699aac4c6129285bd5761cdeb9956afd14afa9b0989a1e4f5259f89fb464e4fc9f5fd2199a4e5353)))))))
(br 132
(br 136
(k 7 11 0x5653f23aa0a7250e5b2b056c5d531529ad1ccf95a875523eac8e2b3915257551c6ba2d4953e9594bd2b5555b492aa556ba3e91a48d532674925e91d8555568b6ccd5596c4c91a3e25663aed2947ca8a571533e5e33d8730667c8d0fb38ad133b6cae2725)
(br 142
(k 8 13 0x267171265799696cac51ccf9592b8ba1f552ab4325697a462cca3247375555e25696cbc872ae862ae31a6a9693697cad263bb4428e97ab656598a5962c1a6697ab62e2b255696ad9f84bce3510cf4dd7c97954630ee4a9375193797aa47f0c791a5eb8a569fd0da31f12b499234bd8155c4fe5687b2ea231cd15ccaba872b45e66266a1a5f2b31cb32a2a2aab172973f8fc6467851b3ca72ed5e4bc51e47572678143d2656d334a4328facf65867d2d7131ca1cbe3f25)
(br 139
(br 143 (k 7 15 0x51c51eeac8a2697e346255b9d2b6a5a2697df44c5616297d4da332d08132726d38bad7efeb0ad65856b2d7752f945beaa36d2da262c55b47f26d191d468df65b652c2a48951dcb0e256f62952a8d745f5515ae96bf8c50a95d98a59a8eea26ea31cc62a0d33978ad4bd63152ea5d54b44efa2c5192f96b5fcea5d6a355) (k 8 16 0x275152ab5d23258d346049a92a8d2758a2753725f4d6883462a62a8c954bd5a2757d574ad53692234952b49d5352f988b72c4c54a62629a97d44c5555358cabc28d4d4be622552b33d2fa4a322ee267726a44d193e947a29318a935293154e89ba26c54651aa6a14254ad0f6d1518d12b4a63194756ea65994b998bca8f754e6560b7a3a2aa328e99a566219225e892b56e62ccd298992f8ccb44b585628af4549d5754d1a2ae92ac8a272d9886d4b513536aa1a2aecb54d4be9e4bd135754da489d19ea7a5e99cb497d363365))
(br 154
(k 8 16 0x94d5c51aa618eaecf115546af5f1a2a49292566219eb12aea38c92b53ca7d457714ba7a544ad9e4b2312945647430a5d5e5292a874711967a4aa38929a32933c639a31591cdd3f0cf51e57330cf2ee4a456322fb25a495d274ab264b115d58ecacf5348c9a315292a6cce4696cbc27d46b3a7e13eb159ca38ca4a958cf48e6e4de8e19e8acc5372c72b97c6c5cd526896219ea6cc55534465aaea6c96a212ab68d121e4ac52c492aaacf13abe9625dada59c66ca4c56d55465d3d2b4dc4aeda68a62a6dd5592c6530f)
(br 148 (k 7 16 0x97d155549451565226a3e5cba85d1f627892ab5f546ba5742971f55ebac6c951a2cb135d559b6b443468e5bacc5491668862d7468a8e4393e67db68a28b6d57662157aed1eaa2756d57467b2e4b2b1755955732edaada9ea196d32e625b56513acb928af53d4322697c971a09a4eabccb596ab5308fa8e954ac79256a1cbdad5b64b3f1374cd2f46da29fd342871f48da259955a9a7f2d) (br 89 (k 0 0 0x0) (br 160 (k 5 7 0x315310c58991f58b1c8fa5aa8cac585494c58e9fa572f) (br 163 (k 7 13 0x16f1318aa18d15263e52657250ad68a63155352d302b9a5a1a34d4949f2552da484def6498eeb3b449fae892a5ad1266a64dd2513f4954c49a5aa1d9d8e0c59792a89c94abc7e7e514a2d7531524a4b132524aa1cb65723) (br 166 (k 5 10 0x2b492a268ccfc9988ca6e60e931526f514ce468db4425f154cc792c646c7) (br 169 (k 5 11 0x2a267c9533262b6a666556d265339292567c8c1a325beadb6515792d746795b27e2695cb555) (br 172 (k 6 13 0x23e87ab42c31f4cd5a60c9933e562fb1fa4c8c1a31f596472d03a952c50469d68ad118b7d43e3eb799ea8d742b56d4b6565b6ba2a4c7a4c5555) (k 8 17 0x293251499292b51aea2a6271f2baa4ac4a8a8a0a989962a591392c7ebac5149518f258b3c344369564c99f25ae8d151489cfd1a264cf4ed94a59633312b2ac58b1ccab463e47cb167a672d1522972b59d3744da225ab3b44a94dd652c69263c545c5768fa664cf3a52462cad0f44d3123e67c96fa2675747d1a2fab8d252b4e92b465390812c55a4ed271a15b1f33c8dba8344c76295252d13cb971afa871f18aa193752d4950e3e4ad232dd9ea8c96ba29268aae0932bda2a49224698ec52eccf92d740e4916f57d6897d9fa76ca2268cdf5655c42865d192519b6ba574fa5757156b44a8a62a294f52d5749545be95158545b8cae2a50d9d59d2319750d5f8fa264fd74b899e50eb7492868ccfe5b2f))))))))))))
(br 137
(k 8 17 0x12922d674fc2e6ab96690a4e52a0d4d6b252a09295dd41496424f67eb714390915b38d1a99213451f9f898aa4d157c549a3152e73d95c8c116a0b155f4665609d37956af15ebbaeda32f2c2bc8adaaa922a57992845e8aaeacb611932d5e4565459fa568bc654925f2599827cab9fa435f5acafa3263cbc246b72ad439f8a489f8c9533faf93f31d2baba9e7a122ad257195245ba8693953470b35b9524fe333d58890d156d4b45bd554916e54c94548fe4856f3d22f195d95d3343362f1922e3ea32958b72847daed552d15f50e8e97cf44668b259491708dae95a8ea7a45edaa924697d0c90a2f5f24ab5c9e3f11)
(br 136
(br 140 (k 8 17 0xa74ccad266236a71c4cb20c96a8a92ccd632529ea4b239f9295953da99274f491c95554ae92182592c44cd627d224719aa7c58946ac85456297ab2aaa4b3f54d358e91a47d5a2c69f22c4594e43cfd7b27f7159d534d429d259feee7aa926645a4a47d263791b49d1f4f81c54e49b35562a6a749c58c3d6eb326626745595251799fcf52f91859aca97ccd2593897a4733247875e54f246a78fb1c67945146c8ab53558a5a2352dba896ccccfb38ad16256cb65e2a287aeccf149614a1c48a8ac4bb47d5b454b45889a38cd59b17) (br 146 (k 8 18 0x4f4cd0955d99e8a84ad23a8acacd4f692690ea8a8569c4811a4c15947d574754553da4964a196ea8de41b51d2b54619f676452a2ed1f33c63c565e5948aacaaf0f48b28a48ab64243d2319e9db7259a4265091aeb72a2a54a128b499eaa493a4295949485178f91731cb348466a43892a5764ac9ed262a792564ed8328d214bd172428b98491a2e6b15263a2e758f88d0f24695249863d14eaad15a591c62ac922ea1a7695a3e4ae1e27ea8b0f174ed3322e63c8c9fcad0f668b4d44cd50e5e4ac9ac3e7b29) (br 158 (k 7 13 0x26c254a13796a53aa4568b51fe924a95150d4ec71235dea248d77a199ea3cfc3f93654c84949661fc7764a424a4c9266a8d2512325494acd42367244a524bcb3a4915152cf459471669f2ba90c8ccf5389f484b322ca9152a7ca845a6c8d11646a9ef227d231492b4c966949236b35d24629cad224c954e544d91b795a889524a49f68227ecdb3d8354e672b) (k 8 18 0x96cac484fa3241b4855d6576d12b3788a309675391622c7a0fe9aca4389a4c93ed752a29cb14844ad4553916958e9475e55196d540f31d95a5a2ba8e94e45a552daad0c90a7eaeadabc93f8e8a093bb6af31d4e44d91a93cb6562ecb10a990ab297c7eaa4853f1159da5e91cae86ad0a8e54712844da867dae959b695a14e3053f6b52f448e24eeaa1e942a8d7493921a284ee8b5f50d51ae945b69f497ab25aab48b96a538a7568fa389294ab363e306baace89134c1aeab3a427d0b1c1ab290acead8a84aaeab3db4b2b366b49))))
(br 139 (k 8 15 0x20d9314b92991ada8cb348c1ed8b919672b4dd19115928fa5852a28d5362aaa6892f29a9199b315082355e66d8d932cd539b8c52be338126a165614d515989154753558d532ce6e544c529b294d6337313f4554254d6765c6693a538d15b4cd94a2aa1928a6a8331ad89d2b498a86aa5053524266cc69e2cd534bcb695aa18c831907632cc8a9677324aaab8ab5d4e6f650a6cc54f2c6ca8ca5618b314ad1dad9314ae2a8522a8e935314a0a5e90c56622ea66ab731aa890a2a66cc69e33c9796315958b316eb11069ba56c51455555151b06a9b3e333b) (br 89 (k 6 12 0x1294d424b2955d7f50492a333549d4c8fa2a588d15044c6528ca7a890ff150d23baecb14389eb2d572648b25698d05273b2824a64a25353504b9a5265c754e4dd628a88cca51550676b7) (br 104 (k 8 18 0x47d3f23f352b237ad61524e89560cfa9eabc3f16c90a14a59218daee779ab3cb98cf0c71f9ad7c13d94b3d5e2ad4242d4c47d2967abe55d81216a74105d294ab5083190651b3d5e30651b36bbb3d5f8fc7452d59aa92b4862a9e8609922147747c8343a8c31a5c4e976af0af41946cf2864f54353e628faae6a56d294f494c651f146a9aac465399a94acf8ecec51aa628c8f25c7718c9fa32ab9d8b618a4ea3243146572a6bb13d25d1d319064f5654ee8651b3c9ea528e93a20d766f5786f428ac90252b3c6f27a56aad432f26a5b4a78e8b9dec632cab9d9e7a94853c55294f65628c5d94e67a2a94a7aaf312a19292b4f4c894ebfd6495a8e3f23) (br 144 (k 7 16 0xadaaac5455294588a99e8ba19359e92f3e93b4a57395a3f5d08cb3cab54e6a47d2b9492b91a9cafaa64d67691d3c47d796291f9ed0423f43678325818aabc8a93a4cb2c58d1962d94b2b3cb2aee5e596a725) (k 8 16 0x9294e9329aa0a77632777325f430954bd3d9293d94c8ca7a7a4f4892dd4e8c8894f48dc656a25e714c8439469eb1433e7a33e5e651c51f929611dc32912a1a6ea71f44a54f3d2529bd3c33d2947ceeb08a9325299e864c8cb7a7c952b352a24751997a829d89ea4c7320d73948314a7988aedcc8da24774de529553c596628ad0c6294e5aa82a7898d754f4acf4b5a9f1927a5589d9797b60d27259aa2c12b299aa5e29f358c94b13d4a6ae33cbb314a7b291668c5349cd64b53192468e25093218a38c8d355392354e9e4bd232849795acb92892a6acf5049ea2a948cb55e4b2315732a48a8acb2b64a496ba5a8cba0cbc5696b3b5492f18b354649ac944c923928c7c965e9da5502253731259ab3d4129e1825add6533b0cf0f22b5469365929455199dcbd172b))))))))))
(br 103
(br 108
(k 8 17 0xb750d112334d05f946b5a685d3a8bf36851afcfa2d50a1f52b2508fc942de4b235a85192b258ba74889294d44fa831192cf42a475478f64194e4f9326882dd7eaca7b4347d4745d1622c8723ca127c52ca14ae4a9929cb19f80e3355fc94a72a4cb0ba9ea9a508872fca392851c94ea2fc894cadc2fca392b24b14e8449a2b52649e942b7232989a33946851c94d152c7428c93946b529cc92fcb992925052c7523929948ea32919c4892e56e1765294e0e33549d6a5b973254f43c9624894b1988b34539125c8bf29cb694f578e9595945ad344e96b1d16a8ea67356593513598aa31d9289fad4b1546722c4bb2fcb926a2e64e548e2951192dc65aa67e4654f45923b1ad6230d)
(br 132
(br 98 (k 7 17 0x1174bc2351b688ee2369654854d746d1533d34468a352d9789ca8cb1a672f8bcd42572f54d4750424d811c4a32bccb97cd5524949ea5b2f4d48f46da225e54a8cb725f1b8bb246492546846b044917539494711ec8f46c8db25a23466a47d3146e2e4bca346c37a6acb27ac154ca425e464ad1f1824347d4289aaa30d455198dc8c57c5c2e9824ad3742cbd52b1) (k 8 20 0x4aca9b06b990691abd651825b8b73b963492568ba468512b97a46cb27a998e25cc442a4b75a9622aac12c56512b47d52b527c4e91b9bcd67a4d45493e8bad4b18c89ab042af191a48d60ad5615353923d1b68c74548a12bd1f6888cc8c214a391a1e4599657a2335173710a94653591d9c42942c791b21491b2ca154d4c22e6a32ca14455246a332b1355462349085284afb690f46c91a15492be6a8cb456b254b498888850aa63a9aa32b52c488962b995911a491f4c62e23a64a8c97a1494c95a224b2b45d1b150c15185badaa8d04995aaea23499346b2595151966096eb52368d5893d28cbf036a14af46ac4d116e3b85496eb16595e4e5258fad63a2a65195e65c6d0f16a5c96232d7546d25b291b8a892d9d4f99c8e6a05493eaf1a5626896aa4c6d6116a68973391625ab062f0d))
(br 136
(br 102 (br 134 (k 8 17 0x14f0e24dc7d2d51d1708b3890a6095b5dd7f5bc8ca6b3f53d478d8771949b0e2bcc662e14c9b2ee56157511654756eb5a2cc193ccc2549f29d72529564ad171ed7629d2545d6e9324ea7ae6a3892c9e76265192a2459c6564ed8313f738d8472ae2ea30a28e36b93a8e3076b5fc1c6d690c9e7e4d4464bf5aa4b279d9350e35111660c9e668313227cb60bd2b1949b2a319c796527d0e908e20fb4916479564991c50226c4521d211c52b2311747d2b5cad29c9322d4a529cab2e56d57ce2294a32ec528cab12ad3763) (k 7 13 0x5a9632b13e8baf2254b6cd656b922e0e2959aaba25ea09633557657490954a4b99a89b909354cd4129cb595cf4b2b228e8f697a1e4b50f48c4cd7e8b959434d4b7061134b945a7f27132819089b14699c9c7f48d3e09b5595b4ad6d87b0f6360c55a8c7316f238bc944bc28d6a4cd7e5ccad169e826cab479333320c931828ba564ad332328d3f19)) (br 90 (br 134 (k 8 17 0x11f51cc1b8b2745c47d5f21535388718c8af158870e243c6c43a2d5245d6ea31468ba564311b59d4628e4e5ce565334695a2e8d98c1564e318e28c9195191918c8ca8c958ba0c4754127c85518b72a2a958844c749f152b14a89f132b146541bc84a946a09635113b2c6a35f4663e29aa923b199ec8c65a56464b718ca927d625dd794749f2c52a46d2b20cbb5f85ccd5192dd5f48d2b9ecccac895a824fa8c95a4b894cd524cc27d5323af829552b122f67172a4cf66b63) (k 8 14 0x2a33d2a32523209ec8c8b42ac2bba3ea949e4b3f12a5c93349e4a153258ea9a3326e592a4a5232ca354c7e7a23b1f0a38fcf53e4bd3329b1b27e3335133a49574cd3549e4a26a99935a8c96ba4d49ad8d7324b43aa9552a349152a8a4f2512a5fae62a2e51917f25a682f2a34a93f552869984a93f5191c949f93e24aa991a67198e84bec69995d4cd411dc81a198c9f1424492a5894e5d91e42843a9a7d284893249551aa67b2b26a556568c8a896f631cc2dd19ae992a32564a4969b17)) (k 8 14 0x256a0d551916d4b52a4f8c18b96523ac6adaa68db514a552908755b496cbcbf485732513e23a4e5b8fe25c852dc41abd623894624e5bc84952fcbb17607d224533f9368351ac54a24a45c84bf2c690a54214a3a4ab611f6321c2f4aac5520fa47906a30d28c8f20da79124693293e1464d54ac4bf2e427cb71ecb1bc89ea7c7b2c4a9b191d24e9a96f752c432d9cbf22854a7b2346d1f43a55830d0e29693545c1b5a95b51d5482ed752d4754a4fcad2a4844f8ae8aa3f9f52d4acac9acf49395252c7d7212b4ad5450c6d08a439f52b4907d4aae495cf56315)))
(br 134
(br 139 (k 8 15 0x13547447e3ac8a8cb88f234dd416c6921442cd51d369524aac42828eab293b984aa4c8312663edeb1a8d790b6dccab51d1e762c5414d579968b9ac69aac69210655a6ea3106b1a6ec18f866dccb147d4999ce49d95ea49654d51d09ba4a565787b9de0d622c66316126d624e96b2312d589a25a9cc2049f589525256a68a8eb24ed49123578952d6922a49f2567696ac428d62c5346ea0b9a089b53e92852927714a246b74c9632d089298ca3ba9f3b66c6c5b9a28e9329c9392ecb711a0da8dac9a29a952c515eb298a4ea9249b054629eb09368cd244284d304b72ecab5493e2dcb73b11b2dd0254abd634d26a8e89a92a4eb044cb0254a928fad4c5518b523ac1316ea133354759b25) (br 154 (k 8 19 0x13d99933b492b8c92b23f33c4b0468dd4aca7a51d622d6eacb15328d6a32e824f4af28da22a75751ccb4ee671b282999a339152265826886134673252824b54e5aa2a2c666544a796a950992a5195255f43ccc49a3ea32928c8815790ab10b9d5e66a0b34a899a4a94658dac5aea229d6bb2dd53d6095145533a68b1314b9077a8a2a9e953b5ad4abac29ed04629720a48158a7b33658b1aa6b59a2a0cf427d4ea0d945ceaec5a6f152e7338d82ae57da6a2b2d9cb3d24a7a56b92a2a4a3ea31325cb364b23) (br 142 (k 8 17 0x9992c8d0f1692a64a5049b52a8c4e895ccd5d49539b3a542553992abb7524a1354a2152abf14ea0cf432e4687923112a52dd464e4a9166b20614c91a4388b5108d1bc552dd32ac9537916eb3a249d4a8b0a9aa9232c19e93320c772151f5fad49fa765784e96aa909d549f5966084295e65d4c9fd6457cae369c865294b51d854ad454a949e2d585594b24ccc60a92f94f1b32d3e26533085918c699c6c3194e99adcc114e99ce52ab1126318ee312992af69465756093b575414ccada671f9c85ba4e8524f3b8d85ba644cb053992b3428cbf5296a15ea52d67226f3b2be36304af2d4bf4e64ad1) (k 8 18 0x46d642e93242ac44c952318ef4116228d8a1dd6b4d0992556375162a08b52e53b24e9b6b0955899b6116a668b5254a92e496b451a28c87255213354a2bca912ab53453214ea3146531245d19c5aadc994b4af16c9f88a278a92e4c6408ab4a93e8558c6c4b55d526ce8d99a52599264a9153ad46496a33a12e266ad6d6aeaa4aa22565a8ce249edf4525192652db296b1b588a8ac367151b3dad9f13ecfac51b102b0b345aaa33da095115e524993490ab1126a31633da6b0418a3aaa45929a6918a7929b192e5620a721495a2b5220b0234abab12e6ca10a4aac49f09d2a446a5562b52e6b211a26d2b4aac44ab0458ad532152b15b55130428d523ba7ab513d4091a3bb1682cb149b399a5c89952454a924ca8ccda08b52a56952454932a4a8e9b25))))
(br 102 (k 6 9 0x994a53d48c14e85126a4c944a64a7723b1f9aa545e5254acac9a92a9584dd964a1cd7354d2b3b9835cc631ce3317) (br 142 (k 7 15 0x272b5454a513532e4a5395146c2ae86a9a473f5aaa424651a36a1cd41dc4d9a8d24995f532a68b92813b355aa54712251598b244aac448d8251857943254dd1f46c5788b8fa8d4a29c8f942a346d6a8ab4468852b04b1276b58c97346e625958192c5c6896321) (br 138 (k 6 14 0x246b291a45e823d8a92fe532504a9a20d88e91abc9322f6513795a2f3b25654d5d472f0a0c865e919234ed318badc4c51997a462545aa5e64ca4314b93265e5192a53cd4b19592f48e42cb) (br 98 (k 8 15 0x978a32de7b2925668a42c92c44a67a9ca434113d94a7698a434d0a354e52a0851ca541958a52532b4a851ca4c950485688a590c94aea8252440992a4cf42ca9365929a22a4d18c8d153642294816248d8ee5bd4c2dd2a2546d51a9668a344aac6533509eaa638946c92952913659d539e88db0cd64a4a656594a74bc9eaa52b9882748d42c947146cc12729eca5a290c8c24297cd66295a3213aa6abb496048c9466090b6525252a864b17) (k 7 16 0x26ed132c57a3f191174bd1aa6cc445d6a649025353548c2dca9c656d5a993292e9231175a97268a465d3a88bad4b9344da26a91d350a14a5466b2f16a659532908551c5cfa0b95aaa450b451746c94a4a6e2ca8d5b6623252f05aa346db28ea8f86da8cd4574bf9aaa219268dd6db2992a54609925c82c66a95182d10ee9d943175356a9d064ae559525192e6afaa7299aa7613f54d52959a3254c6473d)))))))))
(br 100
(br 136
(br 108 (k 6 16 0x51a2659282b2c8466ada3ad755a4895250d2a50ca9528955ac94246ad2bab52964b455542b55d2a4a52d64a89c742964b35) (br 88 (k 7 10 0x8b93f6d5242ea5a4693d5561247d498ba5495a428b98e4a817d8e6114d098aab48492157495257091f55a2b54b1d12a5488f91f9e88d83a566a8a81a47d4acd6924d5155251744ad41a63fa148f4f86f28b171f49f5c89f28b1728a3a9f55acd) (br 138 (k 8 21 0x4ac9089f21d2f4cd174265625e8ba9a99cad2149ab49692b56ae4369212fd2b56d241732b56909aaa9230d0c90a564ae120b345dad4f4252b3d1268b93d8495b070b345cf2549264b45d0bab2ab52b2505bcbe7a2a4ba4d65a254c724a8fc5d6522e2e507606432f25f2b12b458c24ae127b569d44948b4267a4d65a8e8ca9542d22eb947495c255a8512d5353395884a6644cae7a13d4255b2b2ce4a25572167b6925a2a5ead2e62e9aa3453656a094f50eda4ad1750543aa92b1b45fa56ad536925255525430ab60e2fc4a92345cfead2ce9097f4d0ad4aa5e8d2e32d0a93892a5c92145c9556a5a7592a94a691a56a929e8a35c82352a18d8e5996f3d04dcbe575545c2de7b4944ad44acb5a4a7adf) (k 8 19 0x2fc8d1255997e45c6f27d7248e7acd16527d9a5f827e469dc967aad0bf5693e9199a9ec74df12144d2f03aaca99c85134bd5b1f0f251a3456890ab47d8fa564a9a889a6b254ad1f8e92d47427c8f4be4e91c943053e2991f2b1722a29fc5d21928b0ae66a8ec7d9a4ac90c7c958b928cc11364aab63ecd15b1d9e9be931be4ad3f4f41564da5f3d5acd463a561a48d8bb7e3e89092a547d49895166923a8468fa9302cd27254ab355552a5a4493d2356a4f5bf29))))
(br 145 (k 8 19 0x4e94cad236b5129929f40cb4a9273d47d2992a3a8a8b516a952666335018aa9a4cf52992d4c1533d4a51f928b18ea273f060a7b292652a5295a66894aa453529a495ececf64a21cb5254618acac4f54f3ea6a8eaca8a93321057eac4d95d972ad8a4946b8a89946e524742ad5a4c947254e63ed114992962293258ac5c18f258f93a13b25256639a31f8ea5225f2b4d4c71714a6572524aa685165ea6ab4ea2ac56a3642aa5354eb462a22ead5344d91a5ba756a2b51d2d56213a46c95374b458cac2755e2d47d2755613f8faaf254552d56a36d10fa4e9254c5414555aa926a8dc5d8b0903ead4a5ab4c52dc569e456a548fa8e4a2b4b115a44add9a21e8fc963ad9) (br 142 (k 8 14 0x13f45c9b9a29593f8fa2e9d1174eca44e8c79e89d68c548aa7e639334a51595857a3ead5552b8ba4c23697a56568ba3e22f2b6455ab1141486628b9a24de7a949624a5179282ad464e95a92b463f0f27e68a431322aa1a2649889c5cc74ae3e1124ea6e89c7c89a4ca0a423696b156888b8ff1f4a64adf23ea6943958a9a8f4316b4d16acb16aa8ce66224e9f13a5a8548b28756adc4ae7e93cec5755a2dca5c2c5e4ad9) (br 151 (k 8 19 0x2733d4965646c8f515a2c55352d257151a68986158d4c5415655a4eafb158fb02aea9a9a862c7d1596c5c4cc3b92ac59696a24d4d234ad11a2acd34cd5b1f15641a673b18a68aab2d8a896a771513e39a4c8fa5a9db164a668a8a9495a2ec5062d3492a748d6055e9d9971518b3d1a245d214fd8a9ea932d162cd94c1c56d3b629254dc9314ccb9a295cee2a44d491496299649c941265190f2b4fcd162cf492a2e909a315336530f13b4b44d94655c7ca4a5692ca42e63f3326e9da4a95c562edf) (br 154 (k 8 19 0x12762a5a5253166c1d3d50d372772b1465fa7a9999a54e1e27d3b95c9424ac524acd83c7c83a6f210952c56a41ccb2dd8a9699b1b252a09623062bea591ea32bc5b2aee64a46747da699b14b50891d49d8fa5258b360f1710722c8dbaa9a0d13165aae9312e51a10e58a15894e949a6c1e2e9ec54588a1953074cd3746d2b6291b5362a4c4c15353718a58abc314d15560e9bcb62f092428bb648fa2a92a52df) (br 157 (k 6 17 0x257153348aca431c95274a92dcb6a362a5a92d5554d54d41628c4b36a0c554d98a72668a5c5462d1ca599b1f929750c55196e5fc94cd4f52d94c1c4552541d2b47d338bb7c4fc9f53e4aa2a52d9) (br 139 (k 8 21 0x14756d3312aacaaa90c7c9697227cb14a8bb93e952e531ae827cb12e90a95344b94e84acc51a2a2a7db555525214cca4aab414c4a0b455b150a5b4541485338aa5298d3494a668fa9658ad444931485414ce3e4c55e272a7d04692344696295156578a323d1ad196b1451c951464aa971596941a4a5218ba0ad74b8fc942ee4f91b1f2c52996a4acd1212bd074aca4c9444a732d62895a4ea3485598a9259483f14689ddc689728d8fb7c1d5138f9625ecadd3c52cb18faf2a3ce545628c54ea36a696a564314d1a5ab2aaa9ea8a52999515755553e62a0c1c2672d83a6eb72aa94a66969a34d8ac2429649aa3494a64a29290a4e58a82ad149bb949a091b258ac3c052c1d6b4f946a949c3293e56966b792851c958ad9) (k 6 15 0x1565bb152d242958899469347cb52dc47da29596ec5928d12de5a27b2d66c1c93827cb3a489f2fe5690c1e8e12707af96f152d6314cda996f0f0b727e4ad90c583a6e95a3edf))))))))
(br 136
(br 85
(k 8 16 0x26a4962e569be53cdf86aec8b847c3626a726b1512a2b4569370d4654e0ad26e1aa750d07464ea11659a9e7a9493524a8395b1746489a0f0d5db344b53d234ad24e2a6f9134f521454a514a8aaccdf53ae421d1349d1963966909172cd199689b18e31cd323cb93aa34469725fa14938992e51a2648f5493695868c72cc9388698cb99a837acc9f205a614e9f2ccc72651708ee161a434b99acce3246a144d8538c242932ad1f4b94f8ad1f502639d44850a368b923cc79a902556691709923c951888633c34a39125392ac71190a4851a41a53f0d3ea2e4098ecd5a86349ca926c90a2f0718e90a2e93936ad23463ad62ab1)
(br 82
(br 88 (br 138 (k 6 11 0x242146b327c9595a86b912b255723cab453ca72a4b595d542e4fa41cda1f69a2e55b492923692a28c855c91a56a3b1f) (br 102 (k 7 13 0x3669a2baa70cb2d14eaedb48a4189a23a655b483134d936c64c2ada8ca8ab2abb494d41ecc153a26418d29c83c92234a3ea78c88395d1d537495e5394649a1a465464830d029a82a6d251307f214874f98ea73c9b2ad) (br 142 (k 6 13 0x2d51230b7922672ac841a264a8fa5aea55954c343ca72a1043a9cf2ad1064ce2627cb331d1f53c64d9) (br 108 (k 0 0 0x0) (br 90 (k 5 8 0x8c89a54c341a429869524f9f42a4c78690d46a24a1) (br 154 (k 6 12 0x1330a936a8b514662e3a88cc5d4f9d9174cd4129d6f830b745e66b7917b2ab64ae8f6725a4cd2b56e2eb59492e4a6309192e4331d4fa2dd4f91) (k 8 17 0x3692ab9564a8a8f39166792babcaca59c646a4232acc5d4fa2a9b2729f4116354e2e83a26af95593ce44e555595595162e3a90f2d3064fd2dc2cac465a5517073ba886397660a4e1e4b95b8b946953172a231cb946953411825f9529391a7d11a610a4c9d822cd8e4696ea7a389323cafa7c23e265c8b327cde1672744d4eb72be43949a6c8cc98ea5b8b716f5f13daf1365ba3d6f4ff062dd935475a57d6f4fc4f27f3e1a654976b764c75c884f89ed32e6cf171919f8de4793eb7abea797e525815855d22f414e6ce49e4245d6f51d5f49cbf41d67a2cee660b94fd7d232be91851983a98b90e491338b9d44e4a95662e45cea5677244ebe5fd4456e8aaa8a2abb33c8941d68a0abb45ac94590cee3f0d))))))) (k 7 17 0x29ac24d9330d1332509b19669be0ea309e4912655a44d2137d722048b27d6a2268cb352d37e52a710d4659a569526f8772a51d22444e7e6fc34a15aaec43d2392aaa9a8cd47479485135693544972d91171d490a5e9691a53c94df5c95b15))
(br 88
(br 102
(br 90 (k 6 13 0x1364c9b49108ec7122869b2428da409940f62e947191462e8a4851a4428d30d4f9026c9f44da4e2148749d8e40a2ea1) (br 154 (k 6 11 0x11f1b294c642cd734906d4f9b227cd95cdb4599024d1733d041c64b94fa42167198b9027d22e45e922e459cc8b9c487d151beb226d22e810fa5ca167245d3d8c89720d32265b30d) (br 178 (k 6 11 0x14f50cd9226a7a8aa1db4515736147c31c9f365733d0ea31e7a2e569a2d24c2abaa48652164240856a7c935991f8ba8457d4129d1721c99428d9172ac9b2a4d45893a93d4746d22ea0d6469364cb0d) (k 8 18 0x4ccfd1736632a48a745c7d264d9869729f21ac72045c9428c89f484c79e94d6c89598f3d366ea409493653d2728ca7a57efa3ae161a434ad28575504998e9415354756d3d4865a284d94645ba333d13da4dd51d4b72a85063df45da491d86a426c90d3650227b3f07d59983491858caba27d4f41cc1a4c5c83c848c852208a1db5722bb1926a7a56b1c56a04d90d9e295a2e8c22c8f227c6d364fa408792dd330d228ae87d11ab9284da609142a2b4b91423690a5cd2448d3b63a2e6cc643e9030d128854344fc5d211649da2e5bacc3c90a46b1cd91a86ca0ead23eb9272aca526ccf49fa9e639511b62e45cc7ae9b3193221973353ca745e3245d41ac9b30d32917484c72e42b459a4892009724c9b30d08d5c8f2aca533d0838b73349d1f869332ed514a62e6cc64eb45))))
(br 90 (k 8 20 0x94d750712a4ae122549f2de52425292dd126ccf421c7b2dc9f9e85babe9da533d4ad245b8c8d75a3535498b98e4f9b31911a54848b061768db99522a5471f4cd1b4ad279d8890cb29d8f1949c4aa6ca88cb9fa36a99189b2049514e579511ed1ec706f478f6518cebb8b89b14644a0421d4e5f91e4fc2f46d12a91454f64626c54a725b5e666955b84d9a4410e64da44348b714932951f53e16f3f6cc34a1053b1c7d8c8a68fb19549b22a454a334d1b4d913e7d1023e9b2351061a12e53b1c86a0443aa512435c121b9108986a765b018d124cd448d86de466559868b6436f3612129c9522def29dcf52a2ba4f90e93b1c49d8e81255431d14358c44cf6562266a8b93d1f54da489b2dd4315) (br 138 (k 7 13 0x8ba5614f2b2c92b3ca12ad0b6cad2ab904ad1d3b53657550bb3696d3e96e23ed3545271764f9969b2dd5b4912b29d5a1294acad212a64653d419d9559796f4318e54a429a8a929ca3a5f094ce573d2664bd5f4b52984a2e1f44d9a71756c1c1f5091d51747d722cc4acad0756895a567a8d) (br 134 (br 86 (k 7 16 0x4cab28c9b2911331d1042ec8cb051a4b97e1f4a745da64e519264ca2ec792656e6c919089a4a7229ccb8c972453644a25cbb30461132653646b45132308794649932d5413e4cd152d3c862408a7185172e4993689f21d1751cb7ca88bd649922436ae70a6c86d31eaa751a69c8d33c91a8c97e5c8a70dd6e6ca14564918b891309b25c8bf3646d1953295) (br 66 (k 6 9 0xc72ccbcac2d33048323cd491e8c904598b7369b2b922e4393245c872666a304c6304bf5492316cbf4f56e95) (k 8 21 0x2db19227395758158559069c5ca74e51210653a2519c1ab389364488822663a1293916449224a915e99a282d10491969b2515a96051d104913674a65122208d38e8d9105819688c9822bd32249526c9948c8b24d232412264194e32a7254a32b3a7a892e447d073650e4e4b98b854209125c8945b8af26e2e35a2e142b717a2dd4538872dd32a08412e48a128d91b2914744132cd4319b24e469364514d99d8a93650e6f9988d194bf31ca91065f9396098e54c75590c15d673452e4549a446abcd94c8af24499a8ec7122b911e3d88e5b8b6bb0f6329524ca72c0b062e30469244d945c46a654e9517248d1721d8e2dc87225526c88f2dc7b2c690a6416c915d9731716ea74a9d445c93599b2548a9364ca3a8a9136469b254932bb0875486f41c8d4cb049391ab910e4fafd2a7d))) (k 7 12 0x31d214fd5510a3a947546ab2b3645565659a7f1f0b33668a3a90aaac64b6aaa2ab5112aaca8a516db3389a8630a5ca5561121a3aa355958b3555458c9b32d28a9092a31cd9538fa4ae12a092b484afacd3b3665b3d)))))
(br 138 (k 4 7 0x24b3d4b490a2ead23492a2e9aad4df) (br 111 (k 2 3 0x5d94eb5) (br 148 (k 5 9 0x2548d4f4893641332553925499b220692125489944d304992d632cd) (br 108 (k 7 13 0x9b250a286a148691735488ea4091944d3d46b34494e2c8af242ac232912aaa64a9121334bf92a32899259e9332472529e1a485138e8cd5049f19a5fa86899371d4c91346ab424a8cb35594f51313ebf9f90d41d194d517495164d513226c6b5) (k 8 18 0x254868ca5c92a34e9292a7a27c9989b34479132553e2659aad2661529f45e46878a7c8cb095b5b246599471b11d1a44ca7c8b2cd9a2b4a92d52a2e6433386a8645c8f1bc435726096b5f056b351d4367e34f1e3790d476bf4789845ad445e1a495354f966cd5649fa2f138c93f10d9f8df8353d4727e0959fad49fb34b927ea789f4786c8c5a99b252be4784fa1a5991a4e52acd30442ac284ad67f132470f9ea9c29d079e90d10d5993e4aa9292a2648d1744d4f330954854e0b34891a4aa9e2687a0f3d668a72644ca7a40b355a7f27a5490a242a75690d22c9521b1321b175aa2409992b35192262e8e837a64113514f64699a0e1333f1be26b586a421c51d2664f67f0d5491d45d4213f89c95172468384f6473f89c3453e468389b8bb352156883a6689a7a9521a8cb3582bb))))))))
(br 108 (k 6 12 0x119505314a69acd0569736519aa69a4899ec9f528a5206824658541e53250c58c8ad9dcaeb169bc656192a733526246672ada26296b3c641c4994e94252e1456e9689ab64b1d) (br 111 (k 5 9 0x142bb13f294544dd4a89889a947592a325253749652c52a43154a9a932b9) (br 135 (k 7 13 0x273493495e49c351d13b51aa643457a9325ad92591aec206ca978a348d1a21a9bd96822329ba4a57a8c8cac6632929ca4323528595614994631c34955888d29486ac6b6c52329b850a928ca9ec52a45095eb592a3a095a4c9497c659b292829aa6eb189babd654ee5e524c52e64b15) (br 132 (k 7 16 0x8d2545b2144aa4d65589762c4b50854e54158a9a9ad26670d042ac69257ab441d7229aa0ac4bb56cb529292236a6ac61a20e97ac55a988c4a9a56a5eb15cc548694796a2a20e8da5e8d9a93144c779491b13649a5e83a269558b142c4af2b4b586897cce331d) (br 137 (k 6 12 0x15e4294222e5ac52d42c65a3b90acd0a55058a94c941277358462ab477a6899d36924c5754753757a5a5cca0cb5492e7339c89695ebb3164b0d) (br 134 (br 138 (k 6 14 0x27698a665054967636851c4ad0b531442ac637895fc9aaca4cd1b58dac2b31b58dd425a57c6d625ad845694f162ad5c9234cd8a2a5335ad34a094d28c955c96b25) (k 8 22 0x5258f24d2d13b2b52d16b49d592354c28ed6a9a468dcb459a473b2be8e4d48518283a55265452d2149353853c753548c9c982b0a369acb72e276a495f390afd5b2e4ed8f2be8e53c6ca3926a9c1f1a0c4d46925c92a692828520e932bf060a39dd1c9312aaf236b0a72a0cb6f20952d676692e6a9a145469a83a4ca9abede51c9695a48cb354e8f1b166b9893a8d3496c1eca5352d46c9da36a9c1eb6b115e334ab49a4624d46bb25a5796207f3ca349511b350f24299a3f91e2c95e4aac5262c5353181fd164aa3457a94a7ac546306cb94f4fcfe53c6c28ab12e4a31dd7552ecb4d079bca6a5cc94564692e5735269aa093f8d8b992d1e46c51624752aa589ab3423b3624da637ac459d6341165526df4b839555fc9f23cbfcec58d26720b63bae69ddbc9da3ca4cfe3624f494ecb2a76afd2e9b33)) (k 7 14 0x1334852f8aa949912d4a912468955c84fcb55ab117298cd452c94c115f09522d1a3ba4ec612a3ba4f062c6e65ccab52c6f23c5152650a2b6f1572f9992914a949dc8b51892d95815cea6c522a27d46a98e6b526a2952d6292d5d92d588954641a51258d2652cd)))))))))))))))),
(br 112
(br 109
(k 4 6 0x2e4af2f4c312f5c8f66197b0f)
(br 111
(k 7 13 0x495210a14957a24b4360d531128392e52aac96a5292a0d7268895a4e89172a5495770b0b0969a4a25772fa5f26e970e651907075c8a4ae4b54a840ae4af2ed3524cbf98a4b1d052ae4d12d452aec978597e27e6a24abd344acb1ec3abe53aae51ae67713)
(br 140
(br 151 (k 7 13 0xad28c2852e4f88348d5e2152d2bca15582852d25d0e55a1546b915a518992b4a352855a14a12be6254d439f95391aec578a32b6d226aa350d3354e7e46e464960ec5266214ad48d33558e618c7348cf648d76bd2a6918a9abc77418919bd0b5d946c113f4c4d1304ad5cd65428ab4a4ee304ad5e892a5c94cfe5ac3) (br 145 (k 7 16 0x23c2351dbcb429e9122daa9a7a61d8d21a4afc59e92bdaa75f05cc9539a4cfc569829285fd26378f18f478de5142854592aacaeb025dc6cb95f98f54ebe54cc12a6b95167f570949dc7f54ebebf93950e7f7324a1368515a972d57e46cad23c5fbf8c1af84790b253067ebd25227b434e4499bf3dc1caba9855cf65dd4cab2794520eab4a4ee55d6748430377cfd0d3995abcd9) (k 8 15 0x5050744ca2956274aba0d7cbba7e988a1a9e971b33f4c66ac3133366baaa9339e8c32d252a631b4e4298c6398bd524d14995641c1e6b530ab2fe369ca4a266a1af4d12d4c583a7e4fd869882ad255c9a24cd3d4957a4958b07186c127b31a0d1ca9a8e6189f51c6ca1ec3609562e4a5172bd524d98d821ebd49b04af92ca454cc32669f608a3986c12ae4a139b997351d1d2783c74529a2629863d9331732b5ad2910f9595d99d844acbec9867396093d0c125eef434e55a51c5ca8aa489f5e93357b064a1726898b394852506f5797f4fcce0f0b)))
(br 108
(k 0 0 0x0)
(br 142
(br 131 (k 8 17 0x255250a39188f4993e55a84a931e28e4624cab1522d916bf17ea7a5ea327cc60fe9793e632464dcb8af15e510a431a564593e27a851e13ed9a4c43d278f09f4992c49974499bcabaca9dd1c499429dc8cf22969310f499ced6b909f48c8550956215622ac851268595641a473b2d7490852849322d57575cb54a99232ad725197eb513e1724f9c44fc845b499234d89f51b0455972398c6c19362be461564fd1c9ccd52351b1427a62cd56b2047b27a93a9887a4293c9893a4293b994549d1b48646bd) (br 133 (k 6 12 0x2429718b231ec23e463dc9426cfa9594f9e92b55d6d4952a07adcb223cd85126284f94c410f2894ad72c127628a5a2b64b6928930447a5d235c9494a9494ee4a57c7f2544492b4f9e8b92d542d5) (k 8 17 0x9f2fc5fa3c4f5354cd2d4a5122e69a2ae931bda12aea5a67474d6624c52d4e53d91b54156a3d5d499892e91c949e94748e9257d6f126a9afe7617e931465391e7b30eae5eb0408517481448f64bdad7d4d46f558a155cbd1476b182419bc51a7abba63354ce5e13ea9a27495dd295342aea62fe26973068e135988b75729e2d48d978a3d057d2350b4926a2a51251d7298cb4215124b8f649582bd6189b17a5c9768f17c6f050a24a9dce92988899b8a9d25319ecbc55f1e93b6e157c097749486ce55ea6bf91c6c2aeb93154957d254c556524c53049babf25126afcc58618f4d662d59d830e6262a4a811476b4d65f0f)))
(br 148 (k 7 12 0x4cc9ca673b25e57926292bd27e9361c3d230bd4ed5a4793d4ed829c8c187c8427b4d4e52f5693d60824e56c2b04b912e3689360a46bd63c254b96096791a9b491454e53360cee4b0b27aa497a30c5e983472ce3bc8e4b1b) (br 150 (k 7 12 0xada932f25f5750c293592965e27abf5dd574be469ac6c4de76aba6a8dc4c50d4597c2c5f9726aa7e4fe4644caca925bd2f4bd34b5a8f5b1ec478be37a5e579724be8b23858b5ab32f42e1e51d4d4c423d67bf9575fc8e3725) (br 152 (k 6 11 0x2acd52e5234d5492929dc1c292c350e5ea0c3c55e471b15eaba928d841e9b534dd454f51b91a6a5353d2753754e7721) (br 154 (k 6 12 0xbb316d2aca736d64489236d12b25f60e89d548dcf49ca9217ed583941be93f18a5ec1ec290a6e1768f069a4ab254afca6aee61a7e36535074fe1f25) (br 156 (k 6 11 0x51458e8b3b57c91d1c4f53b5268a2bc772df2b22eae99c2c46adb4114954d555153d918af5265e5b4aaa934d5f429efaad4953d85c849eaca5b67627f3b0a16a9732392c4ca48a4c8e4b1b) (br 158 (k 6 10 0xa08afac941a4b054d13bb19262fd9f4fd2f99c1c6aa6e5268a99a829fc8cc7a7691c4c61a471b16930676a1aae928c14961648e0e48e3721) (k 8 16 0x2c5724c952515334beb2514b9a4cec58b123a93254899ced8f12b59d823d93383d5eb20ad60ab6a6d5cbda890728ab0972c156c99d36930b0d597a865666e998c097b59a2a76545330aad758183d16929fc8c56d61267499d94954647130af2f549608f64bab62f55726759584acd265f0f1455fb1f1b14583a86a6a4a5164e21543494c149e662925b4ad579490f70746d7b59107aa8bd92a045797aa5978a2cbcc12a655b1652572a2c1d1b29aa1a6f13918c12b4a4973252daa49825264ab2c4c31549a6c3e77212464994a46c46d72aa957073153a05c9769da498aaad35452e96546cfa46cc15e8b697ac1534aba8b2318a46adaa697b074844bc60b0d7a50a9230d07abc3ca697d2474da494248d7b1b92abb41))))))))))))
(br 113
(br 140 (br 111 (k 6 12 0x4f8f64392616b9ba24a723ca155850a7c932be8ebd2fca3a8699a3ec313e17d979bd1d20442a5a57ac65ed65564cd4750c9747d86b9) (br 96 (k 6 11 0x9490e37a6647d3f23caf4cc8c27e995da56a5cbc3a90e3794e20cb90f6a5a7a4da8532931262688d378b23289929d42bd0974ccbe278a92ecb98f8fe2f4ca1fd0637b0c9ba4697a4a99986db) (k 8 19 0x6293d47463d7532132bd2ccc72e4e22babd31cc53d858d1d49e7a9917a5d98e2dd750a2acb92ccc72ed472f1865f8475566da147115632906aba6572585715052152451abd8a2ad4723d711c561485411eca092290a657b2514a156a56197618c872fd8e2951d2ec6d31c8d4c8bb31cdb50843a257954448952152890e4f250af62d9764d9c4458b64d974619566708b2ed12509227b1552ad123aa14448f250a657a13346b7ad6b3a26aacc31b4a8a4e99c7450952bd62c444b92f5fc3f57c994fca327d5607b3c9429f08f9395242aad7a156bd579492aca1156b95984ca4b23226ab36d761ec9327c5dae4db6384cb0eb5a671315f250a355ae58b07))) (br 95 (k 8 17 0x171484c1928c1a0a9f3b1815c4c192892b54c1a0c8c244a95689125cf6c32b69dabe0a951eb69db0c9da7c61a76ab15f2be5aaba736b9b89322c9da7c9db16c38f855a5a5e8fb410c53dab627ca99d97655c944bb0e47110c34c52588c7428cf62b4a355858914ab4d47f49d264ecab1ed3e27c6e4444f9572515695dacfa09d2a51f2524ad50972a64ac1308b58ce3d91f2537937053b595625d7c631bc7b2bb53297472969345845956ad1164b9ec93a6ad561c4c49d56a398606598aacc347e22df13b23d3ed9) (br 145 (k 8 22 0x51461d54304c715abb469474dd5f4d95255c975158b25125af892aed5b97d0c2a4c592a6661cc455b1e3f93e97afe4eca62f4c7314b93e89526aad2e53d2bb394c8a92cc9b4d463d9f5fd5f5f6ae2f4bb9694b1ccbba2a3463972832bea3a721675fa5a5e4a14255abc9aa8a93cbca2a4f7f99c1c8390799987214fc92a6a9c935544a14e676c592d287022eeee2af254ce62575314945dad7574ce231f26e4de9298945928638fea28c5bcaba994c44c581a5a8b2583c752b142609aa8885c98aa4b05112925db5682172d52ac1f4713151abd92892a925cb04d5444ad222ab61c54a8a22254c52b4b917983a733d25655e1d3231eafc1d39378c72bc972aed608f1f57a608bb63a34cd97fac8fac51564b8fe48aa4afa3e9fcd64a304d544460a2297222ab61c4c0fb5d223254cd82294bb6a8b12958e5c986db) (k 8 17 0x294af10e6cac4d52ccb91465c8f6589669f1aa9ca4a29f3b1ec8b27e2252d3989b0c90b6c4ccbd1f62293a426fa5627651c7d278a9b24bcb32e4d52f49f27622c7b4ed3e5ad4f97c449d93b4fc4cdf3666e454d937c8aa566f9b341a59b6a10bd525579289923c8d15963e62c54d52789a562d2a2c1e3a4952f4ae2a6f9b614248972ad354a324a5ad336296627d871122321099b14b3294c3889731d139629865cc4c88b7cdb9b8a30ad35447a5c4d2129e929625396661c44db37c2f49136e4b07aa8d52ccb92f499c9c49e4a98c4483a7b2137d290a16a94647c54db4ae82ab1664198e5c92e56d432bb3b9393b30ca1a4a9ecbca1a5f272772b8a8a5a672f25cc354e3e9085ca63078e9254c55350c41eaa558911e4a992af49ba0e98a6692906c715255a66c38882ad723c92aa497a46c75116f8bb2e4c36d9b32d))))
(br 109
(br 145
(br 97 (k 6 12 0x4449c854976659b9022ecbd6a8a32653a27e368d111978fe49492cec994652daf86a9736d5dd3b8fa0c2f51152efe3786aaf4774452d978d5264774ed2dafa5cb98a94d5129e9370f) (br 153 (k 6 14 0x2b69797314c5b5790e354a99729b9aa8d9cd3e265665fc9d4dc8f4d88726546a1152629258c9e492a2227c87b1636464c526d1e315466aaac2f4c54663617a66a2519a99319b8ab2f5aa8d) (br 146 (k 7 15 0x9ddf4d546d29664a8e3c5c95663a377b4d49b879265aa8798e55a52304cf2f4c52acc7cb8d52a4994e529e6a6c8daa2afa8646a6a4a4d52acc74dea4468b9548bd0796ab34c74d95f544b93be142cd7a444655f49caf556265391e58e26d35545aa5b57b282c58d85eb15512a573071aa25ea91565c953816757a33b0f5791546e765065b3d2525c535505591fd815a4c75e9635656d5762319) (br 160 (br 48 (k 5 9 0x4dc3ba7a8cc6c5c8ab5e9764f4bd63c1c54eae8d98f39236a9a6e63c45290e246a6ad5) (k 8 18 0x12f26a4eaba9eddca9db53b159245355b51a4ecba4e93b9689d9eefc6790ea394347eee47d0f9d89d4f6b2272a5df4bfa8e87c6edb8717bbeaea9a93aae9532f48d276da9dab3a32da237973b8c523677b98ab25ccf83883aa5434d67a244c71fe3241d366f2da4e96d0d6ba4ee5a5b69a2f4cf2ee7a2a29a9dc5592f074f5191aa9b378a44d90746e6246edaaca762349d535352373d139beaa68ddb44ea7b591773b4c8dc46cee9ea324d8c5354c72e60e276ac9dc628ca246db0726d191765ccf5324525e2753d4c94b4bc478f231a7e99b689fa66762e4d59894c8da5e46d53889aa233756245cb54aec46b24fd15575554d44da0f63cf8bd6b4cd275755f55d233154d52dca86397250af4871aa8daac6aee48de0eee4445cb5488df4a3a96a1c6eda1aaab4dd1b9da527d)) (br 174 (k 8 20 0x30460af49ea6a3cb55290ab54d3f4b529b9a0e8cc441cf0e4fcbb4a587518a3c6af64b4650fe79286ae0fa5ea845793e47a7e8c994792ad8e4a53d879734dd072729aa7a5cddcb8a236d146aba1f3beda649a9aa94a224a43ca527f31d0f4ce8c88a6a948814a4b96a91921e63a3c5c91e632ec8ccfc8ca5b294c86c5657a6a93f4b622948634fcbb4a44a5463f92d464651e4ab63a1fbf0972ad1e318f25da53871293fa1fa34c8a49aa524662246d0726a6aa236d0bb51aae87cec43c7a1188c9f49dbad6532988dc6a902949294662225373273074f5194c914355194e66ab8a2208d609725e9aa588f48ca1f7508c57ac9354a5110b9c0a529fa66769894c6aa52466222e4508935713ac72230f4c9848d9aa94a2241c9b31c31a527f43d326f) (k 5 10 0x2f48d27232cd58d0cb752324666b6d27441d574e511639728da532d11a3ca5b4d))))))
(br 140 (br 136 (k 7 16 0x25b3f13f9ac1d394dd2f10294a8aaca5e9bd0ca9ab2b6e4c83a5e9b896d3d5d30ea78b1439ba0e87e0c9792fa1a6f7b26e9792d4a52f4de877320e8fa6e51537a1dac4be1e83d8c4a5374b4912aca9316d223ebd3349f5999e4bd3760c6c0e2cd30cbd598bd5151213ea11e4a2a358333) (k 8 22 0x5953d234c514f4593d4c94e2358652e66a522a2e36d5ded69297158e66524b0a4b71a79332e34fd696319d26561b8ac76d45525ca8beccc90d3d63c49613053d29699c9515ac8a72874f0734bad646b0ecabd0134cfa7a8e9fa8aa5b0eaed4cb383a7230e5e9289fa6f53b5897cfd154dec641c41d4750b1d4547d37a1846b04b34fe67350556ef71614acc54cf167498d915526864fd1f99899d251f9ad045294638a4a608c69471b4dd9e9f892cf455af55d2ba92b36c64fcc2a66d09739fd8f524fc9fcb55d4cf3e3352dca925304cf4fca1a3763c59253048da6ecf4fc4967a2f71abe99aaed8f02304a53344952e55af6b218266c6d434968b29)) (br 135 (k 8 16 0x8da0ebd23683ac490a3646b549b9374c676b19515254599937554aeacb49315458dc44afaa24dd649fa7a9b830d2e3d9671196a43530b130e664dea63156d8d8a9a2c6084ba94bd65a226ab0c2e65a8fa429923696cce774d146a6986a9851937078fa2a9ba6641d37989aa14a8399ea914f1dd2e8399ec58d8a32cc96cec47d379d9876b58d532c23b8a9a5e9f1b4ce23411730d24c995072255146898994894f458ec256d639ea0f412836b27a58a8288ccc2ceb699c955213332a0ea91e4c4a645eae54962cbc4c896a648b5189d35586b18c318659c7d2f4b6a622cc3354c110659986abab32554c44cbe9614a60aa55d29f4b99cd45052d9e8a625c834486692f3b4cc58d336593260aa6be099b2cc1afd2c58596aba2251ced365553b5ad3354c9eee4516457d4b66b29) (k 8 16 0x651dd4f41c9c8d23153254a0f110998d852c6ea6a2a1b3b27254a0e8acd49ca624d52f8a8a7c4450d5388a3d451ce5a1454ed4388cde4a4de522a262cde1a24b2f4a419f434be6f3b90888b146791f4311e23ed251aa4bd8a35497fa1cde3623d1b83a5ca0a6a107a7a8a9886aa8b07295319dd04a7a8a98a5b352263e9b94531d534cc4699a47d7b3726f552a69d93b9b98e5a68b2d888bd262679671119e3ba9e41c9733ca59dd05470a9aa98b2f52c4cc67d3d8aa1cde364cc4f66eaa91299a73351259ba673b90a8497a52262a9cdc5166f2d2c69bcec59912a0cce2209e9175ba0a9653a4b2f8a892cbcc1ae62829ac95473b54c28e76a9c460e2673526e4211e83da59f10659dec659625ca6ea34cc4bd4fa0a0e44a22aa85ca8d3354897a34c7a5db428d6367a9e5e8995ad33978a926533146999073788b1636ab))))
(br 106
(br 136
(br 145
(br 104 (k 7 14 0x8d2a52709712a6d589825696a2d51a54aed1b1525a91a49c2c3391e33d299296d2b66e4ee3e33e364de169b25aae83d93e499775f2f22ec9744cec2eebe96ca51a23e630575f83e9f95f5f0f72924acf4d8ad1153754a8ca193654a4e26e92a6d2742ca92b59e4b652c3) (k 8 14 0x23aae91aa92448ead533186950af6085ab05127d1865a88d25cb554af258ab447c51a0e8fd042ad0b20e6e51a3f3323e89ad692a11076087b2b451a856a15b3708d43d5aa947c5263e9bb05861392a6db372f507a0d5449ca955926234a9518b4ab254cb454c756a2ac54ced29305862caa95e48ed26833112a0b24aa7e6919b4916956b3a5e94966ca52216b0b0b294aecc338897335151d48595a4a4bd38ac4f2162691624a9e5021494a4794d89ba8cbb5fa0e7d25295136596081a4794dc2c46a92348f2ab22a398ad1e52ea3509311c425ccf388b29b254a11314d9423894c38a16771465dab45dc1d5325))
(br 135 (k 7 13 0xa95ee6ed12b4ac9528fd0d33089564a94a67699cc4a1c942b64a4959e4c5861065acc44999ea19d8cfad9374c53b12554b0d2f99b2c2773154a4a4cca965aac54830cabbdadaa9988c328d2f59d3b0d150552bccde6a262c333d53a18a1b0ccb8fc6c998688a956b0d935cd3354e6e2a55914f22d5222d672c6b263c96870b) (br 160 (k 7 12 0x50ca94d44f90e6f955345311335fc359e50e8e9b0a91e5434b8a91f4c11e56a5fb0c153311f4549bf0d8daac2c539131494cf3456a55aa45f9526fb06764c50d1f4c119ed18daec495423ea1a28525434f21656514255c56929c85ea1a96b3cc31255091a9323699aad52cb) (br 150 (br 80 (k 7 13 0x33c334a99d9beb599ea9a4c2f5268b1369390716b31449252d49b49cf21bc712345ea4d529cb2c4d4a999aa64d4a949e266faac346a69996956ccf898a94e513a1933575553460e1534344d3392c2caa9a228ccb2ad53989bf1b) (k 8 16 0x2b456a2779046d655a8697e5925444c65b08b225d3f49e1b293226461ab086545662196ab2ecbd2c883a62ab25cdf4952a2628d2369756aa421a92a62b55484ba7f0d949c48995244ca937eaa838b525cdf16a918688aaa64a79099aacb525d22c8af21868994e5aa44dfaaa9e16a91a19332d5795860e16a6faa6622d4c72fc5855653936518b525c8d6195a678df41d76a986a2450ca392933494a75597e1b43494a368c08d2895e5315449a14c344490465262710e3255aac44ec6321d29618a941d760cf5491e42d4ebb1be97a668da8c85a6d6a14a930cf89a8c9b1bf3322a9999e94c6c4e52952b0d7e33c9314a54b0c4c4da27d2f4a5071b37d2ed1)) (br 95 (k 7 13 0xdf24c8b276b58c6a3aa637926bb1274de266faac45936678de4f89b559bf1b236a9ccc25d4a2b48d24abd2ab0d15a4aa6286e1c92a6e8adf499dcd6937d22c313e5ec42a8e76b5ab620e98a4d160fa28c9b2d5a258ceca19bf471bccf5d858c4d562ac8b37e675f) (br 85 (k 7 22 0x44c9c6125cdf20e9aa6292aa483a4a98ac4254d216515a493344e524cd0b44d4218ca126c8d3c8bd5b4952b53118f0d17aa12351219ead92e8ac2d514d49b588830b52c4c32461a5e91a8aa6ab68c289272a899426d915261a5ed556116a49e1a46ada66cc432ac247555235124da54a126725549bf37) (br 80 (k 6 15 0xa312e1e9537d0613ed7454936bd37c25e92c2e86a990b18e668d8cb346264f90b44cd146cf6418a1a8f1b1973316a46e8663a670b4d93344c7b519bf37) (k 8 21 0xcf09f6094a295225e88b54b0c2a5862c4ad29d465dc6c61aa645c2c54d3f48b2cdf2266f89da7ea8c359d23665a275d37d06262a1b0c54a86cb262869bf1b2a6a1a0f0b4b8ac95290af642ccb4cea29889fd3e930d12e4c55268ab45255260c7492af4df9b92725cdf2c489b04d112e83906a90bd37cad448df3c91d2f4df54867ab5312630d2f4df94cdf3620ead494d11864da16c117ab1c8843aed134cc5dc2c448fa56a6260b0c4493b4cd0b54b2f0e43525304b1344acaa456a4a3c93f37e925253f54cdefa10b4cea2a4a630d47498d14df1214bd1b8695a68a8683a3e98d56e644d0d2bb31216494a8c348d474bd5493332d132791d2f485b44b15dcdcdfb484d9bf0b28c33e7685962bb12e54b2ebeb5))))))))
(br 104
(br 111 (k 3 5 0x5a972579430b) (br 134 (k 6 10 0x87b0c7157d2716b565479d85f96b5f49e266257695ca4294cf61976252af2a4a731c41a669b48496aed6b0b) (k 8 15 0x8da48c6b694d6b59554a6a2a535ac89d4f673231399a8e23fa4f210fe5aa4e234468febf2d64b2917661942aa96a5446115223c934b43baf6af4192f3cc8c4d98245a8413cf61ecc148d272a5364ed2d1ec47a5b235dad64b0b2524d63692a5608d25ca951c964624721898999872585c3c90846a6a54c8c91a572f26a9385c8f24b933233184196b2397c857617650c8c8d242b585c1c9da824de52a59298da56505294e45cda52113654a8d1b30ca69494e6da2a49d5b64a5052d9e87118d0b2a626831529392226ca941a4249e827991849c2ca32631b4bc4da3626ca951c8c8d91649d05422ec50a5ab48915b4f22c9129b15148576899c527096cae7254531145133529aaea5b295f93552d2948d2b253131371e52161c2e1f15)))
(br 144 (k 8 19 0x4952350485a4651ccca70792961a434e21c662b511598a164c65a5692d9292f48d314f44d49385a76a3a5f254ccd216a87c2d2f48cf21335596b2346d13246a7c2e929c9bea11422d4978b54ce1691a84d26f88596aa137cf242cdf9ca048693329d5a26ca74a8cb46c2f65a87c2c24f079996b2325a4ccd33537d429117a42e1a38871a4a462ec9b5684daad0f4a91b48c9aa9291a4b1313548e7a92c3c929474d4932965a2c4bd2d6470b37d429924661865c4d1b48cfe4552b226a0a572347d2f46d0f41e8648c91abf0744e4e25c9eaeea51254ad2e4ad4a50cb54953383cb44acb5bcb0e999872329e31e974564b0f858566169da5297cb5372fdbeb92268d91b4d8b51359da370f6191309983a6289987235d8b530d0f859bec1) (br 96 (k 8 16 0x48d354c45049190f1d4dc6c4e64648d315096a2a63b130a096b31495861531d51c3c5091a4b92395a6b0b0a5a56bf43cb589a3a43c87a4f1d61a365d93616731d2b4f6472509da6e4a2bf25a49125cad50f85ca409f4fd86859fc506768fa8ca19b8a4a565198f250a4e5d3d5464b4112b92973299191b2ae51aec4a64b135f9315061f1512744d1b5f88fb0d1b5a929253134ad1b8790f2d55f24cbb49e5e85c34df) (br 148 (br 88 (k 6 11 0x15f23535564dd2e0aa8e9c56b25033e1654aac5d946b5156bf92c4c20cabcad3346d1328d1f92c3c1e466aba56a76651464a2ad0f4b54ea0c5449e26999139584b4de49aac52ad6170d) (br 76 (k 6 10 0x30d1b4cd2392aa425c5f16ab948e4b0b091ac2b8aa64b130e22d52d85a4e25d3f48a823225a8b5b0984710652b52e52a449da66959774154c34df) (br 72 (k 6 11 0x24695a66a9067c3cab48d531346c918be4b9235cc2c2b64a4b692389124946194e92c4d2b5c88d27663150fe126a9b2d33197134ad521733b4cc5cc4e4e2e44bcb48d14ab585c34df) (k 8 17 0x524952b4456d64351552a8e91ae4df15f5ca2a2a257c5320aa61a6fd046f8918630f26ea096b1d0651461ea0a6e5ac3455a1f1537c87956919be4154cc44690d2a2989be8d3286794a4bb2cc32ed2a234972d55a14a36a4f1348d4346d150a9af8aba8c3c8aa470b37d72611728ea2a8fa92aa899a5685ae61a6f8df1378e9570a30f4de1a8a9be43d5548cdf20aa662434ad4b4b52e42e61b551728e8a986a2a6fcc4c269115a8a4ea18b548d71859be18641c3cdf106659368594a196a5869beb51964d90d6190d5a9be97549c442d270ad879335596aa950ec26f886a4a8da468aaa48d26d4349cdfa09e442d275ca7a28695a93618a8a98686694d4b5695c8822e4e30d29286c56a216aa95449b06543d531543523989be89)))) (k 8 17 0xbf43e4b134ac2ae2616b07455135d89aaac9b8dc748d97692cbc2ae4a498b55d8ab8782af4ea2c96272310d85aa26f84ba2a92c2cdf2a28e9bf2f9baaa0df85a3b5124e518feb1968a5c551337d425f8c7a5aa9a570b46c8595261c564621f1516a93c34df096a6651aac970a52252d89a1ab513361a369da5f0f22a89abf3754854a0f2d2fcc632d1b544fe4ad136fc742a62612b54c4e3a8da0f239880b51fd53078ecc4246a98ea5ea1a2b0f0b5332a4abf2f4e552a8c3682b9))))))
(br 103
(br 108
(k 8 14 0x4653123293c6d5317e4ed4b4ae4650d238d87b4acad292c105fbfa26a4c6c586ba9e95acb1024196a2e97aa2c9633291595056a2b5258c8a0a92b526a92c663693925918569a2b525d614665222cb348e570b0aca5285aa3251358da53314f6960bfaca6a4991b515432524b31a09254ac8daa331918a0c1d392a32511ec14a6331d276458a294394c951baa95583a6224b45584d146d31a093f44c7b15a8eb2c5accb99a868b2530b46e32217254653146e471127649d3946d292050b236aa16b112048d42c88ca6330d)
(br 136
(br 161
(br 141 (k 7 12 0xae99a712eebda1659b2ca2ab251d0f59a174915732d474ec93a77a34585fac74728eb784f3b18723bd8c31ec12f3bb7a8c5097e9b4f945464b516b2351d673725a6688796ad4aa559a6a6a5356d2b4cda485adde67310974dd466197e5d89e3b9774f96713) (br 148 (k 6 13 0x2d4bf0faa7917550b53366e5fa474929a9693b42cbb89b442d66e4fe4644d335fc945546591e51976b5176972fd5a44cbb106cb968bb25c4b9946f25aa29e4bf5e8bb66c6466a9b31) (br 155 (br 71 (k 4 9 0xa125c8b20cb3a7ecb28c51c8d1327ebb) (br 57 (k 5 7 0x145594831bc418df0f2164193665916970f689976bf) (br 43 (k 6 16 0x12d5b4bd083878c54956a4b6325fb0c619962fcb543c3d1b69a1e4bf5ea04132489624a97e7b28d66138bb27a7e4d93e37ab499a8a2ec6f26c9f568adb6865d7e5b31) (k 8 19 0x27e599362d6ad88d5745837a2c7b9db0c152569bd86a0a5ecb0c39d9971348c619965ccc32d5162d56622ca2ccece9ac2c4c8995087e65931344b4935555044aa1e791323cad48a8f43898a449b69a68d7b59d3f5e85f5691366a046585d45541a688b2bc9b5e95a66859a6c61c2c265868b18685a5ecb328440c637b0cb34d8b3658cb19659e4c2b4ce165d87c26d6632d0b217a33189e32c549224cb0cb6ab2a2a6b0b458cb9f885a666194665a2cb399691a265d93cbd97aa698c658530bc3761cfd022d196a689b5e8a32ed5a6689895a68ab2791a4459612b596a90c3a2a6b19328ec314bd5650a4b56d16b4d2f55244ccb938a98a99a45492a6a8aaf45a8f34d3350249)))) (k 6 13 0x10b30f132fc89a164c5132264fd9641c6503610398debb4ec9b919555f85098a68a64896265a87963536620b39190b4fd212ce5a99928bd33426681d193e30ecf0b1a2334d132ace3345))))
(br 137
(br 140 (k 7 14 0x16b13e4a5314d567a295d51527476a29cd1c4d542c9a729499b1b28a3493eb2a3a9aa6227e4f5f48c9a95f96a3abc851d153951ed624e4b977454e55151d8608637d15354b5a33716647827d9c7727cb3558afaeeb35ed9661d835fd7b5cca3dde373311e23d376589b9ed1d30d760f648964afa6735585573f) (br 145 (k 6 12 0x4f87627a7e50b146327259aa50b0a35a8a35fd86b59a3370c32d4a4c94d1589492271a2ecdf45092c2d565da7729) (k 8 21 0x4a5473b56c94aec92a66ab13146d3b60c910b350af56a51d674ed3f20c8da5c54aad8621aa94a64b550ab62942b08c123b61217874d4479465dac4216cb1ec8fb38c6bd9065d9bc58c8f20ca3b393e59a7fbf152949125ecbb37a6a224bf58ec44a57659947a32e62c47d44a6a5fac3795a859ad4a2af65ac9d29b59272ec4faac6f0a9559e48313e1d8c69fa5c1fd2251952bf618a305332cad39946478deab20c27d52b515f2452755afe661ed3b2ecb511b9d8663a97697285a3370bb32ee649d454d50b32ece2a2aacdef64d5390d1a6959a2aab37b5aee515354debe2aa98aad0d51539ad8bb32c629525fc34194574c8923cd142a61a6897f290af9229be4d0727d6732e165489f62aae7649ca2aab375dc5558b3b8d886a5351565371574d5166632c939ec92a6665aee9da44a2af67f2d)))
(br 141 (br 134 (k 7 14 0x65983731122cb1b3716c28ccb2cc612ed27b98a92ecc1635272c66e2dad45a9bc22d3b61ac64ed469726e8c92a6588f0948528d520b2329664dd0454cdc26cb49558aac1464289e56cdc4ce6eaad3456acd520f647947375fc5197da213cbb1dd82bf) (br 140 (k 7 14 0xb2db54549cb2a8b4f15a399165d98630cbb608f627d464d24eb79474bd77293575bf165269e30cbb2165dad723bf8ec645792cabcdb4fac68da264a15e899946a143d5a2ccbb669c448d83ab84e6db735feee55e5e9385d9876d5257fa3ade5f19b63d41a7a1e12f4f97a4e28cb33378ba3adecb17ab6ae6beaf6aba9ea496d292adb2ae255d2f51d4f564acb0298a4e9cdc65a17654b0cb34c66b37) (br 164 (k 8 21 0xb78b562a6a93d356d1355aa66ad15791a7697c74a0916cd19a97d3c3495226eaa479a222cb30bd5f9561654287a6c286d6479a3b31664f9160f076278a14f874b79522b11d4d8e6da2cc4f238bd12a449a2a93183b2fc7d2da3e97a8e99aa9389a564d1d14230e464ba1f6d3f89b30c399868b09c3b13c919877b1425a98c22d7f55186d162868c3cb5284515425596ab316a68c8ca2cce165cc61dbd63186b1d3e4e68caaa825ab0cb3276c1d8e6b37) (k 8 18 0x16ab328d331865b5215ee665aab45893ea0915549455ecb5939395054d85a6ad1139b68ab1ecc328c399468b12e879565a89c3b2464f1425596a63c294d475212c3411a579224a6a2b69516f6187612c2b6da5792d2ceaf3639ab14c1a7623b574ed5d5355250545b4ab22ae9daef33685752729da9a5e6831d26661a827113b8ea9a4cd5a7fb68a096b1d1072e23ac6adb414e5454b7124b5419384b56d336829d9996a69aa928a894e58a0b5346af375154d19b414a66b3115b4bd3b2b93562aea14d6896a8924e7917b2baea5b58562aa442f0a54b1662ada90d6490ce66f5509ddecc549e5a2f71d31527534cda08509624d956b363c34746b9a670b28b2711649f46c51315b54d18698a9a99cb555549125552d455936056f2c697b488ea6d0b31489266f37b18a316f659c866f4f)))) (br 145 (br 131 (k 6 10 0x29b334ed2f4e450692aa98a8c906315192b4764753b92df41ccab2271a245412644cc953649ccd4e56224cdf45) (k 8 17 0x9b2444da169930a4d97ea92a2a6a2a0fa5688f25d32ab132a32d4549154e6d69fb0d8a07ec8982c317b41aa89c9f45d0b35096aad0adb6a4e2ee774d6895558d33153515e462ac6a8d641b91e5d9a2994fe4b370cd4e58a26d2768951665593164a4e525aad14176c4d7cb5d450b928ad3454d2f525aaca414652bea3a9d8cda2861a665aa2442cc555ab4a0947999869b2825a976bf13693a16d12d73b9bd242b4b533522548b320d0b4c946cc9676149cdb5272aeb690bacacaa4a731d2a29fc966e11e1cc8f21aec2648659aacabc2c306d62aeae2ed0b479469b26ea3aae1dd1e6fa293751d3f59555176b2a174526f2794c645ed5b17b9ba8d361cd769d8bb47899aa454c74cd2b49b4653949c51d15564ee5331)) (br 133 (k 8 15 0x55a42a2cec9da6647cb49aa82a6ab6abc3c23ee64092e21f3330cb55685ab0c8311e57d7b31ad73362829b0d332cc999669b0ab59ab64a4ed41534b568cdc9da8a9485496d389a256996c318635ace6f5527699845b15552b4b3166a126a58ad4979bd3c878b98d6831566295a68b0c5a942b34ce6f4905496b2f4745496b33a0899aa4688c13471a37962b59b8b54eca2ccc2256ac31325a91268a0e5a12f32e6eaaa5ac325a8358d2f0d0b329aabccd5658cb34cd6a2e75f5ad5b1cd9355d33266a2cee5b072de5995116661d152d4e66e4e4b9d150faf82d6e7371731ecad9bacc2ee6ec3ab9575cd39173aba8a9ccde9e10727ca15a9a260d745eaba4b6b232c8f8eaeea9132418e260b34599354fce66719) (k 8 16 0x4fd672ec20cbb9ba1f83142559465ddcc51a0e9ba1f631565fa1e9325aa892d0a996c34bf5254193a6220ca355c292590fcc1bd8ed8f1521063f628973fa4e4da7c2ca528b9b8548a4aa499345173787b0c26f574bc672945f8f25e9064c94a850e242932b310f2cc93548bf20d0a9ca8ca145829a0e51afd0f0a315d0f9ba844deae2fd0f51b0c8f4d90f9d9a555c54cb52543cab947374645096212a448faa90fa91284cd2950a26ea926d3226f1926d5ab323d5607d53563559194793153652725a54652d868b34fc618d28ea82519baa45696a13194c3c98a32ab54919525314488f2ad4260d7413caf945506d6b368e329bc9c9b8b38cce59733))))))
(br 148
(br 104 (k 7 15 0x5663241c2c91c3c91a1e8d850cd3138c90f5045698247962b50b55691e608834cc661690a2b494342fe2a44e1a87a1621aa3304ad2d49a264ef3b2269e89794aad21689976998c93386cb428d065a88ca1abb4babc578a520cbf8aa42a0a5a04cd264b138ca1a93) (br 88 (k 7 12 0x44d1b14661a664ecaf176bd8989ac3d438dc9489a3693c742b4388b656d24a0a6f3b07191a1e5aaf42ed32af92a430b051cec468a3492bcbd9284ea9a6697b254c68227e4eab49512ac128d871512f495391367643cee2eca35793344e5b0d) (br 96 (k 8 16 0x9fa5a92c320ca30b556a7a95c8c9dafc9994b4ce2695851c4d3348c99a4649b0e6b0f0994ce272117e187256261e93c6c44ebe43ea293c746594695aa68d8bd0f61ee569328cbb50c619471b12b1dc361a89ea9b2e2719232a79194c68246c5195ebb32c659441468d20d4191a1e6921ebd9282b48392c8d3115a32c650f61c5420cc3879254f48330e461a4bd32d6a2bc9726c8313ec31614d6a6cb8cc2c49d961519f8ef0f4dcbf9d96ba997626ecb19719958bf2570f4de262d465c66170d) (br 144 (k 0 0 0x0) (br 72 (k 7 16 0x49b2cb330ca34cc51c8c6592a388b525d875691f0b12385c6c2f56a23ca3918af2f61e5fc4c13a9eb2e96a9854a82b368d7318d5328e562aaa924b4b3366654d333368a988c7a8252b2c7123c334bd929491c45f8d90663d534ad962052b2965e99858b324ca30a8a1e51dad321dd53618b34ae66cb0cb4c9315aa671b15e2a5265e8ad2f4a965c96271908d658bf518499bc7d11a5fb0d5b15) (br 68 (k 6 12 0x44d0b4f4b5ac2abaa69587151636102a88a92b4bdb0b2c408e32f1031b8585aea22f6c2cb46e2632d1b44e63191530d) (br 84 (k 8 18 0x9d97ab5147232fc266cb40a82988e20b3a5a66cb4ac4ba6d5a32d5724d470f1311dd8987c6c32d1b92a6e4953d4c6271d0b34cd9656946332cb2f557b9ad628d3195aa61c541525318d85448d6595e96994a491e65a3698ebcb0a4a8dcac49976bd89c64264cd13b3364b413285e99b25a892546c6132cfa494e24948f12e71b0871aa84696a26e04309967d566921026699465ac27d9e92a5442ed0f468f25aa044bd855a504715353946e3b0b24a262ab25d968d84c51a495684b97ead1312f63296b2cfe0a5a8a6238a82cb879414c471205471517e8c8acdad25534968e339a8889a56cb8ada8c3c65afe85a93192fc30cb6c225d2d266859574e676cb2672f13365a5e8f09395a8c85c968221ea0a32cb2572f496630d) (k 6 13 0x1595be96cb166999472b54cacc6c668b08f6ad5c441194c22d4a55151d388af2f502476830b2a2b094a5e8ad334bd9285a99a7b2f68632c692f52d8dc4c99a570d))))))))
(br 142
(br 144 (k 6 10 0x2171b28c5aa9f071895d539a0a665aa842171b4bd0758a2483a6e898e22f58a247072471343d3750a1a9913d4ad0da0a666189749d6ac1) (br 88 (k 6 11 0x43e4a5261a62d04429461471b60861a671b4e52589851ad46f0a4cd4c54ee372553e0e4dc99d050f86a2b31) (k 8 19 0xaea6692c8c42d159ba84a7a66bf08da866e4f6465aa561365a946a9c6d451ce0e29262ac29ccde2a4dd0787899c3c65986b52fe1b410973a8995a99a41c8f5285aa64cd3298a3e83aaa4c51f4bd0ab43532a50cb2bd0d2a4a5334c54c98428a4a69a893352c8698b6126691a973928c91a572521707a084192e47a945450f46af43b97a57996b512e4796a5faa4e22270728d2f3c92f41c83946294b54c9c44e59653c5183a5f514482ecab89a3d3304ead55d4cd2589b2c4fd970f19687d5c49626aba8c4c8f665947394bc52c8f62cab91aa6316a9c8d4f8595111e55d2c55c8d5389c1d4230ccb4952f05093e51c94b54ce2683a3c32d338989f2f6167319695a170d60c6443450c4d3965a5e44d238385aa271b18699cdd1509b2d47b30ca38dc3c8796a8cc358331)))
(br 133
(br 140 (br 94 (k 7 14 0x1caa271484296429718aa88728d1164c96a3e84e1168f5284ca6e46a114a48d42790f24b8fa5dd3348d1350a042266595aa1484719aafa891965691e52a462d4cd25d32910af2957607d91a84974d89b27d86c10792d586a1a66a98cb26eee2ee26a9) (br 160 (k 7 18 0x4f50d1f4c54c94226525688a1134cb23583592b29e8734553abea446595d4f542a5182cd2fa9ea1a668b7a1a9908d65b0525acea4578e2928991a6925f4a5574a9cf50d65e7c526fa266ba8699b9513260a925799627a66a6466c9465b06b381272928f650982344a130692185351c4a52849109146a7ac165db432d8a2754248899668a9a663d906a130c4ad3346b2d8345) (br 82 (k 8 19 0x10d2b53d65a5a5788f2ad42990ad5799650a044349d4c9526891e691074dd2f46c4b9764db2d32585520de992b48f688af60d64548ee899a2508cb1f52d2bc3ea8532244a9344d20bb65a0e8da64a934457b06b3c512d4e55148532489a2548cb23c68ab6b22bd83b92b2478568fe4b96a66a853260859a64ad3055e244b7a86992a5b929e999444de5e9ea6759658aba5648a648f4e65bad0ad6595e2bec23e8e246cab23d422850232d1232c811c55268886b2caf60e8448a42609a22b539968ab23d4395242389022ad1b23d422b47128522434af609a3890ad509526091e18256b0d977d1428d9521665aa852d2bd3247982106994cc60952b530d9735) (br 76 (br 178 (k 6 10 0x44c5a956af4b4cb0829eada3ea84688c146e6e1bcbb284be4bcc141a262a240ab440ad441304c510259a859759) (br 184 (k 5 9 0x10d4f4a111a2e9a4050979ea4450b342bd229689165ada509574b4cb2a99b35) (k 8 19 0x24250922b52a4d1304cd142689822be468d0af488af408c5908774b4af689825d16a69d6b5dc83e3d5e2ac55ac262a86ae3445692ea1a4a5a2deb0c945f0a18db448f20d132278f69ca4e0c89dacee44d2d1555d5b54511f77227af1070765cd4aca5eafb1eb59432cd3344c89dac59e3d5eb9868abe5a18a60d64acd14ba8612a71e38a44556586546cab23c89abf8f2368991f6b08bacb3644eee22ea620f1eafad66f20543ad0568da316594254d214ae5a20521344c12e8d13050d46897abc48d335098757143494b447906899dc54ede96952cb9ae842cc732ad0d57ae63465a5750d4d596484d2194329bcab0de8f50855a84695ccaf91e5465942968cb24469334ea4372a2445698b2130457b44ba55d494b4af0c1168aa48b2e6b89))) (k 7 12 0xa1224a919666986c1142388bb32cc3609594b5a28d07115a8d50896a35a3710e22455a658af1cd823903895aa12249146952235824503895aa1469a2609444692d2bda2609745642d155962bcbb0e2b51f443ab54227ab098a56b2caf488af688aca8a48b2d8281))))) (k 8 16 0x50a569ac9450a46878418e6919878f26eb0a8b670a14da7ca1cae4b4108129542878578aed65699aa9a96cdc5b49d5095e9da5b4158448d0f8d8a12d53ab0d249b96da0a5b3992b44a096a273595953350458ad5a255c3486a9aa4861a66a0aad8f4d4a5969251629a9029e97a52d054225a991c4ad156b4abe61ac56a49458ad450d06aa0de9996b0744cc39184ea84b568868a672330cb5608c134452562345325e9439ac961f21))
(br 154 (k 8 15 0x95b45334c40b3b1d045196683cc5398d90755a6f2305aa8268c8ccb83a4a9bc8483cb455a965da86157531565e9431b1265797a344b54ce92bca874523731918b0afb3354d43196d7cac61966cfb2a366b360cc35ad33c5c6c30cb38daa63436d95a87812968d84ea8db32ce577716165a568dcc61f1918652d45296a9c1e321832f576b5c668698a9a968ab92c4c485969c9194c4d14e63634656233372ac5b6329cc6e4715) (br 157 (k 6 17 0x30cd18796aa9315592ae1b41525390d14dd5f3161b314b4a0a628ac9462a4f21058ce54d68a8255a6e8d827ac149569a093d34693372ae2a96a624dd1546e4323) (k 8 16 0x30c8187b45334c487c84b693aaeab2a1aa6294ab54e662ce564acc350d33a09535e89989950556cb0cb526665ed4cbb50e0f190cb2669ea9465aaea4d041c566bd8cc6c186a52f4c14859630525534b134656143194e460cc4b134637151165588cd2455a148ccb6361865052799aa719266a9b059627255aa4c50a324e831995c34292994e68a989560d12d576a98b555c1c83cc6429b90f14d41e93314e4a197661b0426cc583a6f218d8a2b44ab4c418ad1a6a872189837a9739494a2aa68d8b2d2c6f26d4a127a4931abc6ca5d1553a089b2cc284bf4d9671b54d7b078c82c5a261a4a4957a3469a5457b49e8337093cde829cab214b595b6331b2ae2b23))))))))
(br 133
(br 97
(br 111
(k 3 4 0x4a492aab2125b11)
(br 137
(k 7 13 0x10d344529071948c5897260a32b50be58a426888a94b192d4ab5685e9271952cb548d822427f65d7c569966f272609234cd5b8881fa64549224cc4448e325596aad0812e4658c8854694b5ab06ae2323f1bc1fad497b584bc448516aad4544696a4bb04a62cea3a6e5b4cc8b2329196b7f1824293245d7e869f0b52ae222acb55699612e8a982534f89f2784bcb4bf6f)
(br 134 (k 8 17 0x13f112649ca14cb3648894a32e5244a2a4a4978fe4f94b112a52e6ccb42f93e3f99626497a369732e5a8311b444cbc28a54a511bb91b32ed2214ad4484bc9f41c448532d8232e2a11ac12d8b345494b04ca304cb379b22c2a5d7d4f07548916306432f4bc649d83f1332f29a5994e22133112e5193663656cb346e4a137978de3fc44ce485190fe4fa5ea0a3311365824dcd91b35f1fc88972909829ea332f65888b055ab504f88a324f91b2b49f5c888972915488ca5234a232f5fc978fd5f0c64448194a7d3217254a232f5fd96ab) (br 140 (br 96 (k 7 15 0x13d1327d2b51d234296be50d254bd5d4d652439329307d2b51dc192650463c76be20c65235329496b570938ea6a9484f51d5c98e851e48d2d5334928a43d434bd4553f06144a5ca88d1f51d4c8ad57653110c6138a7c7929474329128d2b5664749ecb08d2788d2f893978a52143c9c454a253e24cb326e1e0e28d32844a043f9947327d2e25d6abd13ed9) (br 138 (k 5 7 0x48c6c3cab4d11255eab25295ab926a9497a52887956bd4a572cb) (br 145 (k 7 13 0x1dcd90a9294bd152ab4291b5ad430863a9122fdfd32274852a4ab2d55a9f0d9aba3623688a7cd9bf91b2ac9e13f1b2febc156852fe8d952992b53f8f0a54295a6f05ecdd321334955cbd8d899294bd24d5a31d1b4de232f09f0ff2517b2f4c8bd28729569b35f) (k 8 16 0x11d344b9364879b2cb08325c5f9795f3fa6422c934ca22659b217a49cbc559325ec6cad2531131e43ef6cb3654a2b4cb26465a2254a5cd92fddc29532132489b2a5888538ee6ca959656a248888eaa489444d96595f252c5b032f4c897296b99563f2368895a1f0a54297a25e22659b2214a52f511364cbc793ca5a424b97c569fca79118da5e575834bd73abace46e970f252be92f4955750d4bacd7eee2b4cb364970d96595a529fcb3abeaba36a5a870f14a9491b88868c46da26e9946c68c4492a6e2fab6b32fc9acc474bd549b2688bd4449357c49c3c4ea7c2457a968d243c7f2d49f889269707f4b97c0fe975e96a8912f3ba225e926a54c8488e25caa53907f3b89e9717c5287154972b30b0aa55dcc9a35eefe893659769)))) (br 158 (k 6 14 0x12e21e7d2e4524bd5661e31d6a91c953512e8798f15a0b0432c87a46c192ca42ae8296a6b2112587a5a94a42d1) (br 146 (k 8 16 0x4ba64a4a524cab425d32b5132c51159b91521eb325d56222b348d153324ab2c2cd6a4eab652a91269195a48c97314205294b966919c4352bcdfcca6292a8515687ab622b14e42152e8aa46568b532c712b652b917a58896a5d322d52d26623210de4f8fe2ce9eb09362e45c9664db2c930f2bd252b08aea298e5cd24ad15a9498ea2c445c95b218791112eaea4ea5d3c52d5d27a4e4ba6c3fab56a43d5f1bc9f01b94a725aab646c111b5992d16654a3488a6f2f63c6f25a94d7e462829aa148aabab6c4459a2b2d87b442ccc15aa46d9) (k 7 14 0x65ca4d10cb549626c90a5856d159a68fab69395ea269222a5298231c6559c3c97c8c22e1e979324faaca4ad55a43d2f17c4c99649e9a4da9e6ca5c4ba5e2fa9f5b1971513f23628b329459ad260a2b0f08d4fc8cd968c44304ab2a4b52ee22a084ac453958a52197394a5721524cc449cb2d8b1d)))))))
(br 94
(br 108 (k 5 12 0x27d4f13e137a197c7b27d4f23d2f1948c8ca344d9664f88faa912b5) (br 140 (br 96 (k 8 22 0x4a48ab1c8109f49827d8e93508f6514136357b55c6d5d9374b25e4782668e889e566285761f5373709f929323e89f2ecf20fc8c46d66658a42ec9bb2c9b47ade1fcc7206be24cbb2ce5e578cc0eb2550893294409e54e112a14c8f41429353c9b2ccfe2ecb324cbe2ce5e5791c205263d95e24d334d9670f08f43cc720526099509cd1b43d665d94413ea729427d8e47a8526878a714d9621e7d4d96c27cad5997623c3e93244acc9b2ed426508f4d89b32cb32bca92b49aa864a26cbb2bc6513492a86820734a55e9307f2255ead284128f235b1c59942bb11e87926448d69b2a4fa0e4651f46b1fc3387a894ca345d9264087318c9b2cc93538891953254d131ccb307f3994a933ea5c3389eb78654b848e529bd2d1b0f432a5d66137b793c59a5d96b5) (br 92 (k 7 14 0x56a7ca729442a4c4295a1b54527e8689897a65072b5269709929c8b46c8f4b9cc2651b4b95a13256a5e0e651774ba2a52c3c22d1e8d88b4c91548ce6a114f4953946d074b942b304990e97928a094a2150e974cb2c9992e91847c55232ce4a2468f8d89288145a3e0e494a74cd5a21e47c9596ab) (br 84 (k 7 12 0x389231146c669225ab2c1a5963e93626ccb264ad878995a9229715346e96af92e4cc57c4ccb55c1c5a8b24c8fa1e4bb24c5138a94a195649b163347d29ec624627150b52bc974d88f2149123b414ccb5558992d57723) (br 76 (k 8 21 0x295232faceb8aba66a3a9d024e3ab32ed3b254a491ab4929044994e358e64f8bb215667d3141e83a1286a3e84597d2f1fc9318e8f5289b1ec8bbb84d93ec746c8f8389b2ee4617c9f59a84659232cd071b57623c9f4589d27c2f93eb31664fc8cf25799422cb3448f2116a12cc8552c3c32c6347abe49507578511cd2946ca123c9d0fa52a04da53d255c54148e4224ccb2ce1e488ad1029494a4ea4c9f3fa5c5951d59820acd412594546d291768988848ace6a0e6478ff11504914b8392824b4460e2746b0e64790e97aec9b91a348393e1372b8914853a4f598b31e92e23c97658a0a235d52d3653c91a3d76b5) (k 8 14 0x17748d6f3348528252a5c2cccb4bad44094a918a2a36b3294752de48d8d268b53a8b54498a7b888a72d49314e55a2649a9525081295165da5d150931449f9296b234789f4bc3fa5e4f9c45f44c978fe2f99c5a89317e4a388b54ce268f8384d54746d6624d2e24e2b25294888935994a24d2e8aa9c1365393d4a59a0e5d92eb5658911767d53d330b31cc97bb93e24b3952cbb25e0e8aa2c4962a495339194d5aa1))))) (br 136 (k 8 19 0x16d2ec8adcc5156db591d2456dbca668908559aa699d3c132b354ca2a2b434cd43611129c952a4d543996b51686265669194599ab45592d49ea625a97a9b6d5168699a46c51611dc290dc712d5628a8508fa60e15612b56dbc8a12b491ccb1205dd4566a1cdd0f25a392a32312e5d91e25d6369314177233058e2b66eb0de53221e91d14cd1f4568e25aa4456b065248cc13351d5488ec8c4ce1eaa9979193cd4a3a35a4c94df047a5d33494c59695b2954531cb364c60cdd42494af55855d2579554c515acbc9646113494956b1304fa858e4091e4b94155847d14810a1498f65db1c92aae46524a493254c956b07) (k 8 18 0x41d3d4dcab1572511e55c8c50465c768a368fe1fe5a97196505564bc548e94a04f91ea14d976498f3259192552d2e4ac4d5442866e95cf4a19425d8e6152a4a6e4628aaba928dc8c4b598a125d2725a0883ac248d0f9ed062ac10ab96b7c9e94d2b47117c57c9f13695a3479918938784dc8c25cfa48cd48132d6ac19288d0979295ac12ae2a0b32ec934b89b5a957250914e46992ab562126659670f4b44ca368a8f247c8c1268f2ce4a8ea3665aad726fca44498a25e9332ca3acd7214e999be932953506391e6fc1d15498839be60a2a93c789337efa41d1537d0252a6b41509252446f907495734126641e82b15592524a6fa84c15a8a129238972992ad332d513918cb286c14bc4094353d269ac961f21))))
(br 88
(br 108 (k 3 4 0x344a11824fad4b9) (br 85 (k 8 17 0x1332a64295e41d1563d04a0a6689c8d0f21eb309962ad4132952868291aec48d32448992252e8793343d5223c92a267b579414cc91a2b2524a99c1d0d247136393743d1359892a1a4ce0ec55a9255754f50483a4ab508f83c35760b348cf6349524cc9491a6ec509992ab459a2b4f25a59a4657c4c99a9f070794e4a959a0f0d66c44133579c85653c9f299254de5e8d8093909bc921b923414cc99a1a28e4bcb58123aa6c8d132ee4299838af224791128525c5792e8aa1e91913214792545487c855ab91128d891a2ac72cd5a24aad44d2b264569330d668ad46d72125ab8b6a2a42bb2d51f29) (br 90 (k 6 9 0x1072228ea4219489948834ce1ac111e368f691a869588d9ec6d92b4421b2f888d1444a1478a14353228441cbd5f53e0ebb) (k 8 16 0x143113a2aec556225c90ab318e8d91e0b4412961a24abb0bb86a4c334fec793227a5eb3888d1436521332120e94a4d39125908b6494dabb12588a52cd3152f2d0ca8a863a6f258892594aaa4cd55448bb2655a6288f1272f688bb554d14451d102516ba23e37250afc447f2bd3659cdc2bda24c93e27c7f59c4d060cd23cbb8893a8dc94c524a95a2ab90af92ca45c98b41063e0eb93068262c852f23166264cd4991d2965a8a89941ca0a6e8dacc932a6495028d91ebb1264bc9359b1cc588831d1b918b348d399bc9408531ebe4cacd3b2ee6e838c74dd1b92cb449622a0a931568883a665387163d5b92a572d0a74aef299a9f1d27492a0e17662c1e3b4190a84909824a49d46cd131457b0418e949524ed65811a5a24a59a6088528572b31724852b6398293928336226897260ace6f0f))))
(br 136 (br 72 (k 6 11 0x1192cca996f4bd156390f53d6647ab48c93292a9ea937c83b1a2b66a379366f86163ad426c7b2149941e4a29e4facca541c59c8e321bc9f53e1a48c92cbd4f26c8cc3d5acd) (br 84 (k 6 13 0x20e4494acb20e4b64652ccc92a2683a9e41e2a44d5c4b9129194a8cc3c97a1eb323244d072323ea5b23628cb44ad441e66ab8ce133252851987b3420f414793744d874293246507a7a4a5aaecdf) (k 8 17 0x5699a592aaa4a273908d6698a4955d4cc6f1f646b49671920e09ebb2bcb315ac732e32a518a7507d8ca0e4358e2468394ac7569662bc972b59614230a532514a83a4687ab4c2a0e4ba463e95b190af2c95aad92e83c359a1b4c7464ad254bb5a93744d1924a89c1d0f32e8996a5da1e47c8c39a2632c775aa1e9762a64579662b59a2bd962b58e19a3ec64928eaa119495435492d463976ad08f839132d4bb4bc8f91a1ec54c9a486a32334b316653b1c8b2ed5a334cb2ed151d54223283a26a1061455135093d0f5289549cbb5a9e4348f2555139c8a58c85ac34a14945292f370c52b64b2318b0f18a3e87d56c65328137c6392a568852b456b1d4213286a671356c9520d5e5987925d962329188525d3e47a1ea7a644ca2647a4e57ccd8a53d4941c4692e3695b19176639370d5a9be89))) (br 144 (k 8 17 0x86a7acb2de4b976b51965dab491b144cc4b8da59cb6b291a1e13e28b0d5353d40c1c4784990a6310a3eaec8f4ca5d152ce8232d1b2672f282506334f1964f266a7885a092e5aa3d0f528167474ad7583a9b4146cb6a773915f2d60e8dc8d0f8e9392724c95ab0cbd1b94929555beb914a5a8cb12d5a4b543d23ac8b323e8299237295c9be9115aa084cb147537e6a2362aa276d27291a1ea0cf442ade5c9772d2b4df528a4a4696a9f0729e91cae3aa1) (br 148 (k 7 16 0x8692ecb46c7d1968dad4bb48d252b4cd21a0a52ce1aa6d3d414cd15979490938aabd3b9293b4b63622649a5cb3123152959622a52d457124465a055a6fae45c9225a8b54e486a32a553487a328918f87abe97acc43cc25052315658cb496361964a8faa52d449a6ab348cbb4c9bea9) (br 140 (k 8 19 0x32cbb334ad194c51763e95a5a8ad1f59ab88cd2d4651f63b5104bb2c615299a62d042150746889c8d32036a64a74286f20d5ecb20e4cacc65a3683b1c8da0ebb52913133234558a2ec459669911337a1e47a955aa116a5295a1b4b30de1b49e878cda0a94750ea5994b1d509e45d8cb1132660e8aa858a19699454a55696a811324098a5a88115a6396623596a1528cb2ec91b15072d63a89059b2d234c94109d2b59699528a526475668cb5aa442150283899c94978e9322828ec1c30b41244b2a514a46a6a8924b156590f224a159859912cb5a8cb2659a11a8f14a8514a992d576a920e91899c1cc0a26b348c8699a91d0532153331968125a3c976a12d452e7ab6a1b415285aa82cb15f919672515732e4a5aa5a55cb532d49a0c1e3ab9) (k 5 11 0x1410a541d42a8a464ec62cde831d1418ecb48eaa248c972cd69a0c948ec54df))))))))
(br 136
(br 97
(br 108
(k 7 12 0xcb26c8b4ec9f24a86a625ed274d4bd9bad4791369d93e4c56a8d24b4109fbf8bda786596c974de7f19232928de4de7f23065206ae2249b48cb38d8971f8b317c972993749513435192e83b9664baa49b2c4ce0a33124a8c9372326e91a328925d46bf)
(br 145
(br 140 (k 7 16 0x5eabac75157f2fc5b4e656549495659b899a28aecfcbf27c6f47e5213ebd5c4306ba9392f292ddac4cae25e97d0aea4ab4bd0dfcb015d5c5350d3e5fa3e59eecae999244bd54e2e5247d8e9b0978f8d116c8325cbe378c797aec2f6ce43aa64a4876a494efc4498abd4f8ae96a9fd7945c78de5955d264bd978bd5fc6c10abf4946f4bd5a5297a314892445fa7ea3549bf63d4716a56a7c9bdfc92cbd32ab) (br 143 (k 6 11 0x151272651cc5acd64da76a4a7e2875b2db6b59cdc554e66898a9bab65dd4c9d96b4ee86494aed26a32907b2ec9b50d1a4196ac7) (k 8 17 0x2a47d5456d24e27c6f2acbf4bedaad2b227cbb44a72224a31745f912712b5524fcbb4cb144b92726c7d4ed295fa7e97b44a690e35ab65da7621d36559535353b2ac4f8ad5fa5f375493910fa690f1b176ab10e55977535158a27d2f54d452ae4e94cc41575fa1f4d21e369d8c52b556a298e948ab46c26d3e5fa5f6d2edb31528a9762fafa2fd3f25ecf7b156d3a365dc9c5dd4427f1e63b5f3b9bd2426d3e27c9b5c5295f8bb9f94597a7623663a8b4d4a53b0b3c6e9a9da8b0f4be6343132a88992fd8a1dc9b2fd52162dfb6aa198aa92ed51166bcc54a8ccd3f9b84ed63435b5513168a4ecab2ed15177511fc9b6395d2d655977511365da774394c94948ab4f8ab50cde31d8b4ec54a4eab9f84dca9bd9468154d2912d5b2ad7f13)))
(br 137
(br 140 (k 6 13 0x294b520c971274dc8325e36459569f10622cab4fe3c6f1562aea625e8ebbcfc46d522a55668afcdf) (br 150 (k 7 21 0x9755d375dc50e765e55d4958730ea6d4c18b3b98efc65aae8da4ea1e9cde64d1b4dd2727f364dd872ac68a5d5bb599b25eee3449927dbc20c971a24b9bd77b797c2f628d3f3bb7ad7af07b469562acb54fe3c25ed625eef7f09bae76b5defe4192e7f13531e76bbcfc4dd3f2b8bd4a4ab4f8a55a5313795b2af4e17b534ff1e64c2f63686a5255aa76f61c54a6b8f2dec7cdd3f9d886ca55bbbafcdf) (k 8 19 0x37c7c2a4df6f27d3f21a9898a28a40a1b1f31d8f1fd7f18f3f448a9b095a69d4763c569bc0f689584ad37dbcb095a9f176b0cfe6e315272a2bda4f3731ee62aea93049121a46d514cd3f5493f5dcded26fad426f3f1f89e2a4deab11b22cab93844d54654292e1672721497c39be62c4de9a9497b1b56c9bcec52966ab37d522b4b512ec537efa116a92aee627645956a937ed226f3b56ca997a94a771b1224992e3389356df454aad7315256da56213e59a2cc1c6c5894a54ceda2bf)))
(br 141
(br 111 (k 0 0 0x0) (br 140 (k 7 12 0x20cb52da3eaa49116a43cb528d52314bd4889968a5c4c92e689ec4a5526153268929d79654a4ad3474224e7158c4534337c99712a4d14a4bd12e99bba9410abba455a49c972456a2457a264ab11a56ca48921552265a2b308d6850d4b52954894aa56a252a92ad5a628c54a5a33121e0cc4917d0f43844d75654347d4c8b3d757d292ad948a2a1e5fece896844d55da4ca57ac1) (br 134 (k 7 13 0xc526ca92937b277270974ca9eca94f295319dae32d2da96da454a4e96d54629362653b96d04448fe4c8194e24cac489549374b58a5154953d554b64eb515262a4e2a49e378ad4faac5ed270fe6ea0956b889ba834d4c676bf) (br 143 (k 7 11 0x27d8f2cc8b1274de922a55a988a92658a262aecd597b4ad4688c52f56b41129a9ad69d9834ee6e5ad3b2d659cded25356d5747d2f682bf1492eed14c66a152ad4c6da2a73b15a68e0e86137c7aee97152a4cc58b0f) (br 161 (k 6 10 0xb7cee9ebf97f2d0c656a9a0de6315c2713c8b31e770f19325e1ea397e17a65aae6f2fd47b793e25ca498ab5346bd93ebf31ab791663c3e7737) (k 8 17 0x23aa2a9a998a9625299dc3cbf2af670a9a8b7f6bd0f9996f9da4f2d08d2aea2a9a8ab46da34552b08bf3464e2a57929a4caf2d19a8b4dec2d37bc1aa4a6a82a2cd52726b2f989791776d6cda55ec5f86d4f96b59e1f4d152ac95997a73312731562cdc5fa5e2cea3ad6bf5bc62cbc97ade3f97f3549e6f5b2dea0956c19535fa7629b834ee1e5065e4d49a90f5bef651edb691529a98a5b5126949c7910f9da4e49cf3792dac2ae293d6493ce66f5525abaaaa2765faa72d504b7b2ed0af30fbd8bf5049dacf0f62a4e584d11716895aa927731116d18995e6f6c549e6f4f15d18b415a8d1277555f897adea7ced678789f17abf21e5f8e36d1fc47446db51226955345622347d2b6ca8aaa4448f64b8d198a2ac5115b5aaa689773517ea7c9e6f49))))))
(br 157 (br 135 (k 7 15 0x4ccdd452acb6a6a62c8354d544dca956d842a48acd66ed108a912a92666ec5063c543462a60da4975366f4902ba5f7b09c5262aa6a2c96a9b539b845aa71f4852f4081fc7d8f4323aa6821c9726dc954ad2a4dec9aada2be3c15d5268a2e6e5bcbdada9aac6d1917375583c912529a2608c76d1c4b115a389374329335639355765331) (k 8 16 0x15293c942a4a597acea7c34564a98689793f274a54f29254a6a62c7cdfaa8a2d5573a18554df97a533f55d33989491e4992a45898b7d4a64a47cdf4c533b4ad424a8114ab9c35298fa66bf15155d8252a621bd76544a5548609bc3f1fc9f938651ec9b68ca7d4d6722c9f152a48ec5eca465a3e1f8be3f93e97a9f0d4b927314a911555d532f06298ca954cc797a4e3f13256a7d565bd6763d5327ca322c51a86475254a6ae47d29a8a4ea92da46a1ad10abbd9272dac57f370a96295a4d527688a78fcae639514d5153465226e97a4ea529e99a5e93d6c9795b93cfe1a34454a52bf18f2fa188a9e5592d2d112e9fa64a99285b6de5fa9e2a6f65be8737989bf2d)) (br 101 (k 7 17 0x59da747c7e2b88b1166367d1f3788b25ca79792fa3cdc5bf4e37a5ebbd144be6e2b6324de5b290aeacb295163226e1a464dec381950d5498a4d94b1941835b12c394986a8b195a89f8de6fc65254c556435454b498aae821bd1f4fc3fd1e6e14d9495614a8b4fcb31ae6ea9055aa63292a635d87ccc9ba5aa092d2ad3799d6c97a3e4be6e4652d0a721e3e37a9e9fcdc37a5e6faaca7e1e6753) (br 169 (k 7 11 0x69ca355d2f13f9bb0e26e6b62d5d878a322d7f6b0b59b8bd5fd6cdf0c549d579b841a9453cfc56ace325fd4f4fca3989beab21e8faeea694924ec3cdca6cc6f643cbbc6537b5897a7f374c6b64dd7743) (k 8 17 0x12f43c94845a949793eb3304a2ade87d351528a2b97f3f9b845cdd2931e3e2cca530497cfd778cdac0de2be0c5bcde7b262b1d1c98cbe6e1ed774be8a2d70f63dec948bf5ac6f0634a4dedfb66b5dbc5fad69f9b85fa7e7ebb89ba5263dad8b316a0dde3e31e1e9b063cbd7f4fe6e5de3ebb17ebb88797eb316d8ca1a9ba954dc597f2fd57a384196ab35050f9782db0e37c654123e9f8df37152939beb5112529830f0a9344b159a7e5b53752afed608d2d88f191bc8c8df4106f8ccdc54a4e6fad41bcce4657b506ee6fa0c294c69497abf18ea28a957417b58a951a870f4d94124ea3cdc1529f8a43b20ca75988329d4b1909929cb110a2baa567252fed3aaea39466fcc557331275658312e5acbd479ba8a4b4bf2ad374be675b))))))))
(br 85
(br 88 (k 8 18 0x26f33133791335b18a2fd4d5150799d255d1852a4bf9b862cde924ad0462ad45aabb55059568f2508a4a524ca6d072b59a5a98e26d7e132a4d64bf628c5254bf54c949995a4cd7e515292a64a4dd454958a27292b158e5acc483854a14ad999332148797e4ba6d3549ca99294e24a86a3532b310a3d932b18bf49946264b549ca991937504b5436a6bb059b3497224b52fc954d8c624647a653329cb5628c554a4e9a84a98b410bf43e469d8df3318a63ad4a7988bb4c5415554d2ccbf86c6c6397a15fa6a62ad9672755c59ccc5e87f3f0ee31ade63853b14a94f899b15352a67f3b15eaead659d4e5a18a56d344ba9c5acc457ef33f2629fcccb39b8a913e54a7e47b1462ad462953259190714c2ecf65a4a91aa4631ca959c957f13) (k 7 14 0x1291e4a09239289a0ea49c8d3346cfb1924a83a2646d238c8f2ad37c4cc91a6737a48cb1c8bb83949899139c847c4ccb2ed1b48e321547b18cf26fa840df134591e3c99623437b2d8e6f8978ae4f95e3dc645aa269191c9b37d22892664dcb510a94c950791883c8cb55d88f19652a47192163622c91495332d4cb899bea9))
(br 82 (k 7 14 0x86b44a71294f88329cb54385fcc5552b54391a6c4d8d144cf653acc1239c90a54a350f2368991e9724689ad5a260a8c18e8dcc5552550da0955074290d44113426f3b438f689c34a15aaecd907b0f6cb23d1246c89454f22aaa11e4972fcd95684c8b34ce6e8393789a86c211e4d976932cc32d264d9673346c58d374a494ccd9659a372f1669f11b4a5768992659c8c4bb6632bd) (br 79 (k 7 18 0x1947396a1a56aaad13052550418da24cc8c25da24c98e7918a48c91c6d52b509dafca148e26931423452e6097eb31422d4bf2fec797f238da6c8695ad90bf44d23358a12fc5f9ccf625f3744cad1424c9131937e3648cbf0a737e267b4ed26458b58c6730e65f96b2316a5fca42d53358e6e5f933464b591a869da3f1b4d845c64ad0e62b91f2541db2bd) (br 88 (br 151 (k 6 13 0x4c96a7b1121329b9ec6f5a9375092e50463afa54c951f28b311a256cdc98d4e46bb4cc5aa5a91a6e18f374b50f26f2351c6c9b98e48e364dd5ba1a66b3) (br 73 (k 7 14 0x18f1f41d7e9688131cac9324fc799498f2518e949294b64b3118f0791aec252bf17d764dacd3310d2f52931cbdb5699afe760d1a9abf2d49576a384d676bf29eaa2524397abb62d6b16794a7e63cec5dad69da664713246d90a391a770f) (br 145 (k 8 21 0x10f4fc2bda25a96c43c5f2bd6d6884197caf628fe6096a7b11e51c63a888daf8c718e3bd7c2bda2a08c75a9464c98c5f98eafd1c68a822293227a189923e4e54aec0a725264319423a93294b44f61cc46b1d76b306339902478b518e524ccd1264334a5660e24c94729205769b0b3879475fc6c23c3291ea9a3687b1483152b5304c72b5462fcaf1134693fa1a4e7b5d9291cc3db1d664b046b44b64d8878be57b4468a84f64196a43cc72fe361ee26344b52652709b5f95e4de7e8398d7626e63a53254cc2349b2a63e5fb44995995c27f371cc8123d2916b530f6c751847a6d0f8d9375ed6b1fc94a6d1b5982b6a21db624d9531f152a89068f0d15492e5f5da1c24a8107c3b132570f67323c47b1d7643e366f07f2fe4a83a62d9) (k 6 14 0x46c2ed5b46d6a5096713364b18631dee62fe8620eb54b4a989ba051b17e5795cc7a1ac67b5d82d5378fa9e1ee1f1b51a66129afa7e5798f2d03b5bd2e5495f3717e96a6e9f98ebb899b33b)))) (k 8 17 0x732cc9988ccdd671b11659abe9bc4cd937c18ccb26e8b3d8a79bf3750d07a9a664de2616a4b9827b5d8bf6ccec41d4327725a08a9cce328789fa0ea149483a7f191074fd4257afe264ed3644d5325d414ed762fd0f4cca9a5265599b293276234971458fa7e1ee6e6386f47a841269944abc50ad49496aa95d88f0de734a4c74d821d7750d1e9b1bcbf43e3626489030912993d8961ecbb439cc398f61987e2590f37049c6736a99772921f1b599192052954d1b4ddb3232a626ea9a045731c54e328f88b54e6e22ca923cae1375091f539767b31b2e864652657c5b1bd412be54a4eb543e664dd3f54cc79185d92f1948c7b22ca0a6e3dc7e3626e225298ca4e6fc6d3328a5da372324d672f))))))
(br 142 (br 88 (k 7 13 0x8dd24c510711d56b94a45ab0491972d906293696c6e6294a422e4ab12398c94994a5210774b5539897294c6c8792a92b062647c4da5e92854a42858dc3c2350a3baac8fad4bf8684b66294c6cc18a8b5434b92fdb2c3) (br 85 (k 7 15 0x43d1348cdf10f46531145236291931a2a4364e6fae45044ee1e8da2a89ca5396593196913495238c843d969ca2692a4719429194c9bea913937d72196c537e421971341cdf506322a44947d32d2383c6465c8542bd) (br 97 (br 108 (k 6 12 0x30523020c95495a9729891b41025e3e278ff6b1bcb565852b2c6f304bd9c891d0471544c192c645052551a36bf) (k 8 18 0x9ca4b1337c5ab0a628792d54a9f9bf3313f2312f8c8a326412e7f13c6f8cb2d1b8984c596a0a5f513144bd575ad9651a4a89aa71987a2a0a598ad489a67192fdbeb911562aa2939bf2121e17f13434b543d4612e44d0d5acc5966f84dd9699ad4bf09dad7616552d4cd962d6cb1c64b0f28c11b0f4dd2d65a4a4b5331346d1525adf9489993332a4ff464fe672f12f6b87b2ca3167574e42cd972504bd7d0f4fd9632cbb51a4b131669892e89b7d238caa49b8c72e64626f3d1c48fae5252364d5599b98e0f2a95ccc454d33af931a8ca49bc861e2973354c8790f1735f4fe963d8972359613c8d5dc4c738c9270fe505315493b1bc974d91b0f1724c9123ba9224f295263eb52ca8f897234b565c661a5f541235238a9bec1)) (k 7 19 0x454598b3879235862a6fd0413f49a85512a4599964c96ac1899be0b5c1d2660c4cb32eea627f1354e6613f49966c132cdf95859a1ecb37d2b978509171326d3e28abb1395ad3260a4a5a9671391c649ea4a44e321bf192d45ad85254f5832916ab08e22470743c5aa6713509bf2120e265666fa36284df4bc4860e94a269325e6fc650f65ae430632469195a91b23d7ed9)))) (k 8 15 0xc50bf9cab29ab445cb05310a32ccc78f8de52c6b2ad3e3f97f2915a18e9ace5492e58217f372e4c76893915a5c9a3250ad3464a7b1439289da7e26c194c549c9a24ca7a55d82304ada68c198a5f212862e4d156a722e4d1928bd49c49a925eca4c7252b96087b2ec24e522a57a9ac945ece41ecfe52d3ec189c64345292925ec653e34519c789dcddaf379194f5271a258973375f9192f53d4b65f1b14511b51562549733111b51682506faac91b9ab44bfaaeb3aa2afa7e26d2627ac1265512a4b95e93f296b38fca64a346b1344c14d455c4e430f05cd5d825fcbf8d89b4f4d126a651bc792829ac645c89b51afe4ad9)))))))))
  ⟩

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  rcases hFmem with rfl | rfl
  ·
    refine use ([(107,true),(130,false),(110,false),(127,false)] ++ [(117,true)]) hs closedAll.1 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [hp1, hp2, h110, h127]
    · exact hFq q hq
  ·
    refine use ([(107,true),(130,false),(110,false),(127,false)] ++ [(117,false),(118,false),(116,false),(115,false),(114,true)]) hs closedAll.2 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [hp1, hp2, h110, h127]
    · exact hFq q hq

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1.H2 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2.result
