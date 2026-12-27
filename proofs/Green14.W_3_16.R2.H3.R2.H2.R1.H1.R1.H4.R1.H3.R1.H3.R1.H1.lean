import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1
import Mathlib

/- Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H4.R1.H3.R1.H3.R1.H1` (p = 107).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1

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
private theorem closedAll : ClosedState 108 238 (0x800000000000000000000000000, 0x4807c4000000000000000000000000000) :=
(br 113
(br 111
(br 108
(k 3 6 0x2649385a6e42d6ebf)
(br 131
(k 8 16 0x12aa12745093a9f2342150e4b546468894aaac2ac9f438ab51a431916b55a16d308921d212c290a82952d649a44b95592150894d0d335ad5f51c57a530b69959276b58a12e4bba3d2d218caf424a94b4cf232a822ae5a5082acc238cb48d28485942d35ca9424ca55591a508a52432d46572a9121504bb2455650827c914392a51aac4390248a3572ad07d234952ecb58929e545ac90e4aaf4564f2b355887a3a162843592aab2bcb328cc74988593342d572525b1d07920d7a439565794663973192853e2ac49a8e5190f1934d32d10f29092951c49d476195e6897b0b4ee5a157274a6be4c521aa9274a521a08bb23e9da66a5a1c558d65995e5dcf46895e5647d4f5667948632d5)
(br 133 (br 106 (k 8 16 0xa92e4af172459a26197a2e4d1274af30cbd9692f52ed2af91f17ac4a6261cb6aaab09d8fa422552f4853d96a8408b50ae48d1e49b2249d17286aa4ab29e5a57a5c509314be224ad43b58a8caf1eaca8e4f5394d5314bc3bb46bd93d51ea71f486964c5454e52f50d3548488a868aa1b5fbe95313d93cc54750c98a869ca6a97a434bb99094e52f4a51152d0db48a12bc7f08b50912972629ea765a25c2457298a1aaf2dc458ee4bd2d4852aa1aaafc81) (br 104 (k 5 12 0x5b95e5ecb48896e5c95e4eaac4f8a3c96964a932508a12656e538b7558bd57895a62a5a6572d3) (br 86 (k 6 11 0x22c9111a87a388f244af5296e2452d49afcad8e2a4a5aa11265baac48515aa95e2ac8d27c97a5951605314865ab9) (br 84 (k 6 12 0x645455fcc54119129e632d28361554a586528e715f8bf96c9444a34a11168485ed2c4457a4a9575f2957e12aa160489485114c65ab9) (k 8 16 0x95a968f94b5061a5083c8ca50a82a528345988a09e425522c0a74b72be4a23e98a85252beaabf16eafa8223c48a4cb7a5aac4e8e29292a4596e579254c4895591a515552433150cb4a494950888cbd2d52d29486622632f2529152e1a48451e9642a464ad310e11292a2e5e4a8d64f92247d2e0b79ec4443a96979114a8852f642a109da7d2a3d8a12750e4291a52a5c30d316448943a423592a4f92e2553557aae5a455454a52f50d31494468ab50d2c5095e3d91a5596e2854b7d2977324a4d525a5a436913a4492a4b95e4687f25c9d5296e254a555cb44c8991114ca347d4598e22d565792f555f8b3a7a9093d4eebf2b13b514a2a776995cbc4f65696a434752c57e574f13d95a5aa5a528ad248885ed1d3b96a962953594a433109d5b94e4b95652c95a6b9))))) (br 104 (k 7 15 0x24a4aa769e89e11d39978972dd4654d4d1533790e5ba56c1c750d1398ecbc5ecee96ab1092552f52e6ea105daae7aa59464389eaccc74996b5b8b924caf2f4b7a386aa2b911750d97c642f51a5092e52d3d4bc4ad4d572d) (br 106 (k 7 15 0x263534a5592aa5ca5298afc2545f4892e30ac2389030d2a711285150bd286da1f4a5ab36d5fce21028889950db5815669228e43186a3a5e5516e671573f276a396eaf5c855cfc635ed3341c6455af609755accbbcfd7bb59515ac9b426a6a386354e5e15eb99dcdc9094d14290cbc9fa57478c85b986a397b512a61b2d) (k 8 17 0x4bd1909543aa74b4dc28c9d5fa5a215158cadc8ccec4850aac91913c8b519912265e4388ca3a852fa5b995754969622c4518d7e9686b4b54b12264516bf1168710f7b2251a2254b4b52aab1425584aaae961571d96821d42559654ba15754548aaea6517e9d8cb0c88a5e50a422a6a189522b492628eae47f2be57555f855d85514c444891559330d4dca1a58aad44b94c5212865a1114493248921b2a14509d43290a20ceb551719790e50a425fc5632bd1255592298845a7eab5c94212a32aaca123a88ae66e17331434a196a9455a6e4de222ad6521cc35d632528aab0b19434556328697246a14a54957aa90714c63a8a82ae971d455721c4912051a26240b031d4266e2e5814c521968a54b942ad))))))
(br 108
(br 112 (k 3 5 0x4844858b1742535) (br 105 (k 8 18 0x1310ea4794e60b443456e478a16084597717839274c622a50b2608e2989a210e4eadc99304a726c8f2220f28541c7b588c8965bcdb5827d0d689962d152c94222a52164b352243ea544465683a4e5564294a6241c9f4a93b1bca7a0e8757c5493aa9ad6b72229fa7c53ed6bd9765644fa7eb12fed26488b14a54aeefaa0a6f170a2d5d5f10e47d3e962cc9d194955f91749e4227cbf58c2e4a514a513260a232509f57d62889c5551132c4ca2649d3c91aaab4492aab318e912bd142294bf284a951d261bca12a4bf31d375ce2e2f51130492a8a88a94a18589092a991ec8510b5f94b114fb14549a20dea52f50b608a527d0b47862c9452cde222cc893448ba956f15) (br 100 (k 8 20 0x109226aaa63111214d89f86a851653e44d4e28693cec6f1ed6b57c9f13e4dadc45abe9bc5c25c9f5f93758a430b5690b0f29fa7ca722221c9f1a5112c72a22ca706469b6a12ad4a885851afa829bab53a4445d28c58a9689ab44455a6092258a544d8fe1c9527d5285696e519c4a58bd536ab312045f94689c449ba9a42eab2162c9457c9f10ab72969da6f0b5689089e89ab4a51254255a33afc9da8cb762cd44fd339da8e5b888aa2c55245255a5298288c96be29245e4b5fbe97952531b98ad079305a14455b252f488a4ac5b484ee864c69a83a4aad1465f96ec50c250982a5aac748b88b94689a85414855a242ad2f56e45d552dd825b52b10995a3b55888a518abd0a3a0862afe2290ab64b15) (k 8 17 0x15f42c9f13ec5217151439b91e2348ba956e4f83fadca527d8aa1474bd1399aa8a446aa19422e88a6a998589937847c5d0e22e8b0e6b149888aa5352fe88c2d3e16cafad72b42d6ead2226092242d629592828e3e8ea4a4ae22359119d92b20d3747e169f13a56a568593e930654cc5c52cb623b0915a4ec956b95a16b762842d3b1cd264ee6aad1174ed5b11152a3050517351bd5a314a988a3416649ab48da588d95a16b72562a0631fca9328acaa5272c4821749a4a89baab314858a57c58923694dce233c944f90b4ed17b58de2168b8de8b2447349ab426e879dabe4ed3e49495c5527859378bc4454e3e9ba7e2cc9d2d84ec949995849c951585add7abf))))
(br 105
(br 98
(br 131 (br 132 (k 7 13 0x4753d1ee22ab08528511558f60c6ab2eca9326462acc128d268f06322d56609774f13c5893210aab26c8f4988eaae2260888aacc7156935c9bc519267f0a092199d4d132ae88b1e42c8d5614193aad4b49a8eaf) (k 8 21 0xab28c989a25092f1330b1a3234289d368b1264d11565e8774ca74f34512357d2f4ed44c58a3ad94f8590baf9455754f5065e91ce41f5252228b265562648b49aa456c8b222338be47c2d234984dac4a537b04a6935aea3a8b9455652351c8bc7431d52278c29fa4e5de3c5a523c7eac85a5eaca8e51e4a8ee04aca8e8edcd7a23c7f4fcb60c791a16a3a2e2d89f4f5fc49946649fc8bcfeca1268f1fd3fab838a4a8f24aa5a8e8bcfcee22c38a262f54d97a7e3fa643fa5f17509415fd171fe221424b98c225566f2043e8de932aa5087192946b157c8427f531f9392752123d4f378af5bd4fbb89b2bc888bd445161d8d58ed73b3a7eab1215598e5e2232f438a7a5e87a38bbb4ea3871484deaf2ce63aaf4f2ce63cbe465cc6f1367f4fe2f33)) (br 133 (k 8 16 0x14d6298c94a1a2a142ac9347aa4688d114b36b3e4ecaf1b8a1a28a12bcbd63cbd1f150bd3264b210a9559922347d4f50b0911e549258aa434d24e848aba8a2498f2514792c844865f154251f3901ce4a9ea6b454e9522ae498935ec964211e97d145895242b1d572fe3793ebbb5e8baaea7a5f219c93d4d5251347d2361299152bc9a29c8248b642a344d5626d042953239ba729aa8e98d142935fa3847d5d6395a633d848bf2c6929a2a0cbd278a9094952724b2f90c4429e95a2e9325c25c9349e22abc25624e89521d2f5c88f508465624e97293444a190a2a4f426942889b449a234555c23d26889422dc554ac1) (br 139 (k 8 21 0x49d0929f211134decab9a933d26689a431d17e3f93e4cd3f49eca49c95c56929d855a569328495d24b9aab3b9ca8c1494f8ff39455272872151d34518a2a666610a34ceca18a8992f6432f272a08a4947615062a0a949a664325029a8651a7c54d7d2f6056f2ee8a2ec5be66a89773d8482acbb428c984cf49eaf6729393d909454e44ae7a85aa893d149ece4bf4869a5e42fd7a46b1b85272a6ab2afa476d1729bd842c72f2fe6e90a475517f4910a339473d1465fa5f2b8a828c7e2a97e48cd7154864a51442afa64a833986c441be66223452e6421fc6f849274cd218e9219284db1ca312b499731a4819d93b5cd424f623151764d9473352884a4ca35ac3789e9b4ad62c1) (k 8 18 0x1574ec27c6f2be6684d1c5153909f23d7a57c8509a3ad62bd5642515af91523aab9fc94a284fd1e720a9458963da7c4ae6eab8489da7c4ee8e7b59d372ae4311162c11255051e1a2a1156af5198228c478dead82faee534f8561d88f2649f3186359f4656e7eab13e518635592c4449912ca54f946284bd28a36c45568b1674fd564590e6b2ce9faee672f054c364a4ca3a2c5829c94527b3925e58b06222be89b44a7d85414dc13f4cf3a63a3c7b5ecbc3493f4994297b041ecc19e97e4ce5f118a93d4551328299aaf119087d4d5494745950a49a9211eabab8f655d3255cbf9bc945d8a3d16dabe85dafe3a8aace1f4c9a36af1118e509365d952222bf13d62c184c8c54a4a6ad9b17357cbf09c5745acf5b11659eb66f31e5ea3886a2b2f22a86c444c8962b88ca6a994252658b064727))))
(br 94
(br 138
(br 112 (k 0 0 0x0) (br 137 (k 6 9 0x71284214fa379a2345414ce5eb716f3909d9c4d15065e93c942b254cfd274bd6e13322e5e8748d8ec1) (br 145 (k 7 12 0xa78c74871ec0b0468a6696cbc68973112ea389193d86142a6e2569552499cdd829c89e97ea5d15599295f59d7b49e226b14946582479a22e50d33a2e982d1233339793734533888acaf663b04ced14ace04a2ab6ca972a5a5ec0b449bc464b9f2322c242a97435b9491c4d14652f609595858112f38a32c13464a5555b49c8b9a34927697c96235d) (k 8 18 0x1616042d8dad124246453243253465e8f0d124d1eb5d3497a9f390fe63966c12ba4bda230a724ad3749e4a4dd5da0adc968a2a77253465e93c442773d0a527ed32f68aba4f5212fc6dd5fa1a6695cbc3c8d69097e2b0e2b98aa35924958fc97a7b6b1564f942531a244925224d1389742865e3f99ca1a6e15676939ee220de42a6f631762ba7bb595f4fca8a1557432c64bd6393a6f0b01b9bc7f53cbf4bcd613a54d7c7f27cbf4bf132b5b93742d334ac4ad41525114ee7a21c792544fb393397a425501fa548d5996e498d14e9538926663a437327a4f66e38a9292d758317))))
(br 150
(br 112 (k 5 8 0xb121d2f2424961a8ea3c86a4a90a6e8e92f8badc2c63290a3a8592f4961ac1) (br 131 (br 144 (k 5 8 0x2e4a59776551441adaadd5449b1e5b95685a2f25123a597695) (br 88 (k 6 10 0xb345c914ccc71664d8671ba4e639bc45d332a5365d98e4f11713e5eaf9766397c3da5eaf89b24cab8b89ba389f3f19f4c646a3a16af) (br 74 (k 6 9 0x14368a1a71284dab3ec496b42d17b9a8e9112950cb7488ba339845d8612756e5087f1bc8b599234fd2f45c934db045c59148885a2e7f22c9d26d822bda285) (k 8 17 0x304a919488ae4a10f6379161bd231ed3626caf12518b1c8be3418ccd4518ea2a66a5d3c99994b32e8448ca5797cb9514a09a3251364f1289b1ec3d93c6629555267255143d93c832f2aa2bf0b51d2334e918c24ea4ea7cbe4a42d1d48c38a324a5a244cbe92175230654eaca3a9134b0ca44896da42d472d288cbf22554650714e8cb253444e64aa489d635275e5a22761a32aca194ea44d2eea64555465312976d0eca5d26ce635474cd2313f31d3397abe5947791a8f4bac8c949448b6a2a491466da419f426d82989967a6b07f1bc5f23d8f2af5f918a7a964f09bb79bd57a3959147bdc8d734ce2e45d4723e161666752c284bb26d168b8c659dbc48d334da2e318f64597685a965993e5e87)))) (br 139 (k 8 16 0x28471075494b13da4438954495226127b2124a5daa45cd6b2ed3b4ce5e3f99c263911265493f551d44fa45620b612ac4914a9912944acd6a3b467a64d915d43f93f3d0933787e2787b2ad2b4fac6222b325a68b14f49ec96724f53727a85a772597a14445369798164ca912ed685a564f52b525190a4d147d97a230d27aa4a325084f124f4858fcaa94a13b982cc956724abcd3d375544ce5e3fa7f1924a71524a1ae83dd3c4f56737dac938fd5f09f3fa3b0488a5e928a52569d1acbb2ac9f378ab5cd3342c865149ca7abaad660a5ea518290a9a95c6911272a6aeab3a1ca6a4a9511155a165dcbd0ab7) (k 7 13 0x10b2f13397b05751826895753d3335c94550b12fe4a93cc45fcaf5895726759aface4957e494b931e7a4f54397a4f114851d27a8c897c34b94ad494c68225eb710a528ff1112f5b93a59b05a225e4392a8552c278fe47b0516514a0a7a5be8b2f2d3634ec4bcbf272b1b498e1ce8b272960dc8ba2b164be4eb1852ced8b5b6bb570d14fabe3451e5f8c148566214c125d1ca596290cc64b0b))))
(br 144 (k 8 17 0x41a269be55a93853146470a9a385312860ea18b6d9672652aab95d485a469c9c2a19392662e4e4bb51e0e950ce6091e751a958eaa32ada5cc4452d264fd565b9332acbb52c5069f5b978a3aa77b29e4f93d6058f9fe2c9fa5ebb2acbd9554fd365d9574328e98a833b8ba561a581104a08f2911692c2c95f4a3d5519ae8a3d2d55369f4cfb12a3a54cfa8e31aaab91474ee9638cc616025d2d55cf8911f53126d1d832ac9fc5ca0cee2645d0b70c9416f0b4ad27aba869c95d5fc7f4fe0e5ce2241cde4589f41d3f8b90745e9e7094724e97a9f0b41c858a952cbbbd8e61953f191625c92a5ec9fbcd543a93b414dce192d1441eca88a8a45d3348d374ad13446aa7082dee69baab1748ca5c1ce14467a12a30c1d115ca631d) (br 156 (k 7 16 0x2e65dcbc89abeb7a5e4f9565bc5c9ea631d11757d379ec4415532b3b735f541978672dcc18bc348ba9f2b4944be2ea384c556a3d4e4b072ba9ba6292a2e8ec8c509a2a792b5b62e1922c6d30b4dd4192a4645d875f5334dd258995d4cd2583a9a889074ed434dd234cd118e9452952526692e944aa4ac9193872e663aae99a4b7d1592fd3ac6a7a94da61b27) (br 159 (k 6 10 0x494c5a7699c5ce1133929831324a94a2697a8e8b95393c1c938f644d275b94549e0e257450aa35a44c716f33609274c6a30d22e95a4e86a2653e0f1d) (br 162 (k 8 16 0x25e28e9f89af69bc952916589c754f0a95bcbb5055506bb5a9ebbabf2397c3409f92983135668ea1acf19246a7a5e2ad230c791b132f53e4a25e58a7b1146467e5e98a9f2386c1d2b2deaf8850fd432dd3e9785bc452f25f072de54b061a3063b1723a8cb84899c268a2e989078c868a2e70cbc5b9c34d24634517384b197a9a386aec12d24592f2c5a248e6670a33070bf8b9a31186a6e2c5314444ed042bcb785a228c8bf8b9cc52cb14f6168bd3c5c6bed2b1298992c39a162579b4c34e1929534bc83a1a88c8ca7abf173863b27) (k 8 19 0x1c2a0c3511246958b2c2d0d4651141e4f2506b9290d4958e24aa4a1a50b1f024bd6744cb4cf4da5254d4ed3d06fa3c952225f17444e144c274b129565556928ea524bd13a0c345a61a889c34d0e1ba9524351993cf45d4a9919074751944e8eb4c966648ca490d4667b2724ea3ad325ab83796ebaa8f250dea7cf51d19f869255053d839c289cce96c11722e54aba8eab29314dd114650744ce1091cf60e93a2670cce4a1c3192169ba228ca0e70a272512f8ca268b9c33360aaa17e89c9ce1a68b2c6483a2627b0749c9f2771399c9489a674d4e892a4ea69831338429f3392a8298aaaa6c1c244c792a530ba592f5d5592fc89a4e91a2270ccc89a0f4b8ed7448d278c9235d6224a860c5ce144d118e93355c4c64f4d089a94655d666aac461b51)))))))
(br 134
(br 112 (k 6 12 0x13b5d126348914285ba14774ee66c10b75850793d443064f450c12fcaf2ee4f3f02fd4b2f6094605b5290b2f4ad275ad175b8b716ea9292b2a82c192cb4162b74a93f09) (br 104 (k 8 17 0x6065a314cd0a214c24cd3f554f2b10a341d2596a4496d4441e5a92c24c1046a32aaa168a45c9da3232a2327608859c87127b114948590e9d97f16e8329e2e92a1427b1721d3b2169da2f734c50a4b9244f50a55071162c6c950a538855795664984518a35ba4a9110e4a65e9e9465ce2ec19692f24a5bc5c92c8d138aa94515624988d52824b2d8ba4eb12acb32bd4655c8528c28cbb8b95643cb5338391e1268714689c5d829d) (br 88 (k 7 16 0x1171269ca5ab70952965a4b52707127a2a5a123335552d2a673111470914f639462932553e5a4ed4948d4f14aa693a6394727ae9252fd4f29eae45ca753ea257cafe1d734649392f92a9e25e88e262f2da2892c9d4fa591722e83cb67e215875f49524a294958ba0f2d9c821e2e3191748cdf2f22f6f0df4f4fc97a0e8b97e6622e91d7c8b9274f0a4d5e468bafe12c1) (br 100 (k 8 18 0x12db293b4b67a2a451204968eec18aa542dd8259224304a92452a4d12d424451bc8b4a95428a34b04912a4899687b4948f9d9741465494ec14e6766514625449a9d82839b445d462a60e7512a6089102c934774ab065a12aa727d072ad26305399d9f42acee49c9f2ac7b28e7628d2605d28ebe9da2e43b0531968a2b04818aa7493a728986321c4be5a1272fb3c5d1360849c5d4615245d832d24e0ea51824d5554ed7528c98cf65a22e9192f3355e8a0c18ba0f339c939272609532f28e4f11) (k 8 16 0x10e8b8291648ba165b1dd2a48cb4488ee4951534d2442cfe1766f1f53a479220b685902955390954a14134714e92d2155251a35111258ba5685a465bc3cc5cbf4ed6534aae2772f54d4b25f234ad271239490f0712f4f4bf28ebb1722e95a4e83a963f0c69d92f2fe2e6996830b1a6349a0de46a1d3a8acbc12f7f6d55b3e8439654e1746b26cf443a774b2ae93c4d0a4bd2b41d1706f4be2e8392f91ccc5462e83a5b392a226acb2788a945384ee172f53d2b49c93a970710a548a393c5d4a49d2b41d4d9f8146a58b92f45e0f2d9c8a712f8ba5693a46a58aa1293)))))
(br 138 (br 112 (k 0 0 0x0) (br 96 (k 8 15 0x9ea844ed2d285494962e8992f85a551925a17f5f21d3a31240cac3ddac4b52abb8b92128e4e14296a55218594989adc10ec79285fb1e86a289ee354531e7e2fe6e50ca4c8d2d4a4b59169dcdc4f4bf28eba2a911dac962e2869bc5e662ec96a773322296c8e5e29e7f5152f0a3cf89540c5e562465f8d6c74cca3938b723ca7ad6cf91e5ba2e7f22e92a769ca234507b9ba2eb591ec7093cf5254658f2f8589bcec9cd2626a5) (k 8 13 0x24a5492d22e89d352f4952ab705bcf442d662e85a4e26695a4f9122523978a95fc44b29124984948eb29131752a8c144b587b89d348714290c5d6e2dc8724d469d1174bd6e22f2f51917a1885a274929296cf67225ac891a711449d4864a8892505cc952b97a7b1110a224958ba8d4ac90a695f8129b4906b368f3650fe5dcb56e12d5bc5d2729cb92bd4618e57a3c4a49f858feb728c16c932ad465bc5d135281f51742e9a173499e8551ae5ab714d4b56ec924a8890b97a4e5189296f3d111cfae72d8b92589a950a2942e8f2b32ecc922e5c98e5395e59a4ea323d3ad1))) (br 82 (br 150 (k 8 19 0xb1182bf4f52f0f6ab91e9792f14c5d1827b0b1afa5e850bf4bd8264a3cc62ca4aa76cab0460ae4ea1668523cb715fa388f1feae3592e4292697b043d96eaba5e49ae50e55c2c2475f4bd0b3192f63c3f922b31525d966489a28b4385190ec12c44392691a16b93a8c92e557070ab979952ae97cecab85a5693c645b98e27a7e97885a576f26cc729cb7acd9349f3e1f8a3244c72ce8e566620a7a15a288a833d062b488549c9230a6e54d64d3a76a7cbd720b35890e97a150713e9ca8d926052b49c85ac69d8c724562978c75f93b51d7453d621f92aaf9463aecfac4a34f67e4fcc75fd1d8317182245629eaca5bc51d953d8b825d275fa7a43a5eaba3caf85b844ec9f4de5e98868cbd6b1574b45e0e95868c1ca74ce471d) (k 7 18 0x24ea5aa422e8524d11aeae444e4ed138455d1183a5670a262453322e9ba3251a0e70a4c85a2683d5c70a333b20e899a428eba595373691b11938934ece1465134ce96c1070c1e9289a7641e2222f4f2bce193d142be2691a0e1c33b8bcfc609a270a0e8990738667391424ea0e41d3324e50a23455c9a22771748c50d335cc2ecee2e8889348cb728e0f27609114c52548c50e2e91a2327346731d)) (k 6 14 0x25f2705ba15922ddc2688e11d4952149dccd2d485822e4e134533485324ee4b1725e99c8c498f65b8a2946d15587d0a355b448b45e5a3052d9c9c22e48bb24e190c1c494b909997a4ad13066713))))))
(br 132
(br 99
(k 8 17 0x132655153519325182649724f94715107648c92476b1935b2ed6248cc168c3429d622229f2657e24a9ac2c871152688b21e229f2652e42d0745c1543192a6b230f49f4dc910839473596a2aa108791a6e48d3e976887b1ac9697f0b0d685c7c24a9ea928fcb53748d3585a5cc36089ec5442d6242cea9a94348e2b2d246938afd1d3785a272517b57d6b9689ea4248623254d51585a6656e0e89d5c032a7e7a589465fd7d4d2f6879296b286c348d138ac7c56cc349d2344c5fa270b8aa3aa164ab412699859362b48f41c42d825d89a216c128d1a4dd5a9aa3a9950850d4288c5c9ea6a4e952928f70b1434950b8f90b45d13889111cd429f13e935f87b41c9b050afd134857685936999188fc2c24b0b8fa4e89a2ebf0ad85a0ea12ae93a72a19425697b25cf624d39445791ded6494c1444ad49c56cd6172358b14e1)
(br 93
(br 112 (k 5 8 0x5ad5357cab30d231aaa38c6618d591c9c35556a39873f) (br 95 (k 6 11 0x1454758a869722c6afc7c691671111a93cb5ab170d52753221ad527502355452451a43c8c4a89962844922d52653a50911222c5569522351d0b6ad5caac56a1ab1) (br 150 (k 7 12 0xa907156a2a4aa8486a5c252ad475a28d27a3c93d8aa1a2b53d4eaac2468ba34284b317c9799946d1568d149c2451a3c9470725cab4e61ab112345cab30d5a2362ab911f618b716f1f468488b651c7d215596b51e562ae4e18cb723591079afd645bd2c46a963cca451696c8867acaac98c864657d8f51c46a54a30c34a8deab4862ed5) (k 8 15 0xb71135bcf48d30d3511f8ba27152e499a8a4ea9a41e6a4467a3562a3555a2be1a2b5724fd6f15b5f2864fed65b84fcdb1e618c50de48a42d5a9c7c8eabecdb06bbc1e96ab14268a425c92511f214af4464ad128461b0450cd55a27477524af235111695153348556619331d0af83a92a1cd418511306b2a1953256289544c7921cad25c509025495a8d1434452562a265caae2a314992b4a92c4a48c32c5138f95e4bb061a4d50d26aad27ec18952569fab49daf97d5b55d222ad4355759095abc772152b670ab578ee5250a50f1e2bf338f9254344db295f4a4ba4349d2b52b4b0af47d11468915155713485ab23))))
(br 96
(br 112 (k 6 11 0xb12bca325a86861a472d92925578b142ab449cc326693c8e1a4ccad8ea544752a56a744b9369989357d0b33d5e2bd5a4e820d2a4d90aaf5b946c516e5f946d5) (br 100 (k 8 17 0x47c4ab0aa2d85252f238aea0755f51eb5dd67a12f0b45f0a4fd0a267b52468b926aa30d530aba5d2796c2c99c8d1321693147a7af69ca471f20e51a664b64f119292742d114b66a24ab14f63aad14b3fb1a44eae5188f93328d278b95f45e169523e8ba1665157444a1859d45b9662b4b250a144a8ca50a367a2dccf23e969469fc5c52e7e99c8d13aa92d5954d07596a22a6ab442d5a8524685a228d9288f91f5b9274b62e85cf448ef22c95b254ec542dca72c81fca35ba468b90f1f24648cc643a2f2d1165190e934a82dcbf3f94e459469514655114da47cca55c91d946910e67a2f2d1164b8a92c52b1f3e84399f5741d172aa8a93f92c7c2debe4399e8bcb51a20f2d12667d5c22ebe4da4f1f56c340b32d2354d2ca4b6f2a6b2355113496f36d5852a38853c94fa17e89c7c21d2a469232d24e1ad5) (br 80 (k 7 14 0x19f10e67d5d8a85fa2e8592789c550767a7483a460de5d13c4891e870e6958ab0c991268ba16918a5a567f4cc3f9175fa8c94abd6e44c9ea3a4ce2e89a17375a48fa27551154763e99a4e95a274b41ca289a46d059ec505d0b516217375755552cbf11744e6e5fc551d0af85a3e83cb59ead) (br 95 (k 7 14 0x57d466295245c7ca5af6898cf958fe9aa86930a3c7da7a58deafc9c33d134ba1c16b33d5f51c7e96286a33d8498eea344458d4b51c7e56226a5d7d4793adc24e964ac6b1ecad1aa49a963da5e7e1ed4b9384b2644c95a6b57c8c2c493484d531449c564e0992552d92972d5126c52b55f0b21a969415ed5b25a8b42e4e23e96ded6b56e7f17) (k 8 16 0x2dccf2a6938fa8c67a2ca38b733c8b8fabc24d4657917370a9ade3f3319f2b16e4ad9e83c9c4d94645a7e93c5c3555e569630b0898f68d5b9365694e136539fc0fe33d2d6ead9368d998c509e3f9668d1964e42c4696d0d0948ea935251a57d2918d0b4ad6e950b74a8ea489266b48455d1a8390a2666313654d7c46ca47562ac4992b55e23424c994a96290abc2352a4356290c9cdf232562c5264cabe57ca949c5aea645cdd9e3551d434b161847a54b933c4a94b9290e90b5490a9623f572cd4b4856249ab4aba4ea594b2da8ac55061642d574d467c56262d6c38383b952c518d51533469274ce3a0de632cd5a2b53a4cc95a975741e1ab1094a55138aa1ac3075234634a5831ed2a90b564697)))))
(br 81 (k 8 19 0x22e93a26499569289186a5436a1433c9f45d925097e45d2747d4341d4b227372fcda1570719325ae888aacbf3e8a5a3ec920f41193252fe1ac514247c8f12b8fb3d0712b8fa0e9308b4ae3e83a7c4462a62a1b176491759867b249f5fab447c9724c36c448fcdd8a96ac43a926222ab24d8a56ae455a7eb282db24971726799262a1a46aac629732b26e3e12655b24cf10d55adcb989b54e10954c50d33c99090a631f3c8794ae825064ec512a6a9224d5274eaaa96b444e58a4eac4a08a0c9daa8ea5ab91535dc3cd058a5897296c1d5616e3a962c511141d8aab22ab9508d52b4c55f883b150d2b5c2af) (br 87 (br 112 (k 5 11 0xb727425b3d928ea42a424aab4d105892a90a164a13ab79c9274fe0e56b14bf) (br 104 (k 7 11 0x44d0709526d2e20f4b37a263c85b2449b42d6e22283b149d58c8c4b4915b88391d5bd2c3ea242556f3762a1a14d4b52ab73144aa5ab96a8b4b152d0a59e4955653762a5ad54eaac16f3919cab48d8a47a0e4e92344d5aa1) (br 106 (k 8 14 0x9b42d07079629325989748573230f24950d2452a274cf4c50d549322a47d0929c4513ca75751254d53a86a55216286d29a9512a7d10b96a823ec8572ab19e598ab0c2a5c8d8ab380fd56611c4812e4b31253ca1ac54aa346288d5c82452a54adc21b41484f2c51232551aa684f9ac953eae55713226bb86b56d2713a4c97248aac959be462563592711a5c98d57234984ca4e8e2647f2449bb4ea5a9e6726e89a477f0fc8f11e1bc3f33c9e16bf) (k 8 18 0x11d55a5a46942b719d2a5fc5427c994ba465fab44693e23e9fa6693a5689d2c5bce49c8b785a3c516a64d472c1aaebb90d4f521a0c1d11559154d50d085559424693aaeaaa2b2ab26d4b86a3b0723a42c9d2c4a15bce455d2b42c248f254a668f41cb7588b1144a930854d2d59b08a5a4ca94ce632511a8aa3a93c44ad9183f2465153545442d1f9ea16235711d88ce42ae22446724999c358b685a562548d11a79222895588ace51150adc469265bab66e157111bc47a34932b57ec5)))) (br 112 (k 3 3 0xbf2dc9396ed5) (br 106 (k 7 14 0xb922e13699c7c8fc5cfe858b751d0b45e4e23d0b45d16c913626c4fd2d5948666216c993c8c629724a93389a424349d23516ab11fa5a86459362431f558a3a567e297219b91f998954865657c6324d4733e4e1e446972175869525b21918485722e566648934458b5725a6294b64a6f6f2976326290c9e1697) (k 8 15 0x25d2724e39adc7149498872bc9319e93a544a0af2c8aa33d25ac8b42a89036d267118a84ecc421475b0a040eb4b8fa6f212429326290cb499a4f1192ab42548d8387f1c4955b838c7d2d56c3424d1f9197e28690c7d231e444d439e84b99e93975358aa8450e3e938d2bf56849a5c3892a9ea849ec7e0e484988c290abeb2b2464d5442d924bcdcbf09352d2e999574ce63239292b27abec2c4caac4192e45d2b44e6e26f3d1b55691ccc9aa4b2788b144b82fe4a83a232713224e0e88a5d8a25d3ab10955b9168892e21ca727c8b11688afc439254553e975691141d8ab9))))))))
(br 99
(br 112
(k 0 0 0x0)
(br 144
(br 98 (k 7 13 0x15aa12fc44c9ea8aa695b41509574ec77446460c2a11dc56a3b115f89ac7ca18ca64508bf25c42d2eb905d5b54d135828ea84a94ca4c859429d8994954f4753341e969b9251ed3b22f4d8cac45154d5b53d12f3ca7e4ec8d429ba4a2169910b24d33251ec8ba4685a2aad277115f81e62e5fa17251233cc1e32bd) (k 8 18 0x6db04b12e445c4e90a9acb59216d96b242865ac360ab460896aaaa5c2d0745c5cc4593251462169e88b29ca9b691192b2427288db53d49592c35689ba84974645b55a42aaa92a32c919293609b7151115ca6241c48c6f2e60ea6cf5434bc619769da2e37a6e99a4e97a0e51e172518292c563213b254744792243847c953e4654e7d16d9e8858e9656844d0fb3d928858aab48914e56ae59241d3925b552aa7524696aab7520e88885b0485c45079ed148ba0e93a271d13b2ee468f9174bd112e64e85885b0633155088ba1657c95231253c95248ab44555a7b13b8993909d928aa9385a468ea6447d2785a469dc457ebd))
(br 150
(br 147 (br 109 (k 0 0 0x0) (br 94 (k 7 13 0x41c8592383a862867292cf42867b751074567a85d9c83d2c8c86f64883cf50d465253c9171ec6f27cbc23c9326ca94690745cb92bd066b222aea2e1bc49c5c7d29d1a45c30e7697c1e322b542b10319172585a465683255b252e4932c4f642e22bf) (k 8 21 0x13d284bf28c4ed2907b1bc8f9ea96b7a5ca104d2be4abf85a3e29d7b52c9b918bf8b946c109726cb985a2ea915a45e3a4893a056a5c9d2bc1d52e4295ea585c954f29c56c5d1d60ac48592f52cb125ca35292342c6d4742c5298589726e4628e2ea514a8ea751ad114ea48e245e4a8c94212945e5e9ea349715ea36895222ea507a248f2d122ea6a751d5888ba957293058b052e8b9a22e54b8ea2a2c46b8686f23c4f52cb156b0c25e0a7afac4792fd2f85a228c92f2fca38ba3f25528c12151128e2a5157559460c953545446aa4551175286a2aa6a8a9b41c62230e0e519d4295254d5827d1863d875839469d8684967a41e961453b9784294a9aa3c972cd2f5884b93b2522d415fc2c53a9ea09a261a772319f52cb12fe16a6c7c9e96215e5e51c5d5ac9))) (k 8 15 0x27d7b25e2b4c1cdd2c15b2f1eca34fdac51aae93087608f610f4b4f4a156b0c3467204fae69e8fd0c50d33a7959abc9539438afcf5594cd57888a534483324a1aa2bd978bd17a3d9f4531bcbb5f9b72327227b3b4393d359462db5b5465e1477b4fd5b5f8bf9191199c5c3053bab9a25e8bda76a5acf373593b13e5ea346f13b1ed4a4fa5d0e5f8a6adf3b8b850b3ea555c529264eb449d8a0cee96cfb24bd9784ee7b571575ccbf9dcbf162772f5ef0252cc948c6093b64cbc97c5eb30b))
(br 153
(k 7 12 0x33a333b1929bdac3059231a332f1829da22276c94dd5ac30ce47a7611e9b4397647d4fa5843a6cbb97c8cdb232464c997a6e6dc4c13b9eb2582888d610d47ebea1b265e518a14766e2229dcf6471728630e0e4be269b9735bd5f25e51a22a1c662e52c5da9eb12bc2ecc72f919b727)
(br 156
(k 8 16 0x24a459325ec2d1153ca9a4b172be9da268b88bd7c7d2b61a56e3a25e5fd7d7a13b0d4d48513a3e90a56c972244c2f64a86a6b0bbe80be26d7e1aa5515654d6e6c922e3449dc5d8a9a861c1e3b2318a2fe4b410c512f2585a3a89cdcdb09ba8230952c511625f2352d1360a82a514a89b0c9ba9697a26bd50827d0f2342c43b0d2e21a9290b8ba9ea511760a4c92a22bd5f850cf51d142408e242c71368925b52554ab445d825191647d5b0d024a958127a69568ad194898ea1491a5e8ba2645e16549469d1555095a9ea1a1c5892b64abd649b715)
(br 138 (br 109 (k 1 1 0x123) (br 81 (k 6 10 0x2f69f5ac9313e2fe4a68861544d164a969fcec305265c93b27f4364943172be2b8c957e2f2712f49ad64bd3f13) (br 136 (k 6 11 0x12557e2e9b9258594357d674dc5dd3e473d0c591a1618233c8d0b43d644dd578594321d928ba4693cbc42d17649acc5a5e183179d97693845d2519c2e56d52966c13ddecbb91892cdc92c9e16bf) (br 96 (k 8 18 0x11637a32a129d251163794ead15b0d0d624ca14397e13b64d4b26c7ba7a6e870f685afe46494a1324bf2aea5c8e5e4bcbf1ae4e27f4b18c9bc2d6b04ba9625a4c8742eaeb5cec49ad64fe772f1ac4ba2e26137235ad5f0f6b588724c3dafe8697cee3e10f234dcc94bc4ed0b4993b4bd424be3ebf8ba944392f0833e88a298de879184ee3293cbc9dc8e261848b22697b24a185864a469ba1c9bcbe2ebd14391a1648d1f42d0e47c874dd2742e961169da3c9dab645cfc45c7e2614aaba2685b24d6c3) (k 7 12 0x912e4c534497043ae49f2cd4d68902c921a2764a434a1464488de4694164c957a0c997ad661c4d0ba6838a85194968644d4b0fa37c8d190815297b256292f68a3c5e94a6291f57d2745c5ea3f2f1a240949a097b251234bc68a5f1743d0d9224491a2e85a1c85a4638a3e23e8b2be6f2f0bd3265f135091349d0b0c943a27234b88b16ca12bc2953b8ba268593b52d0b91af447d16a6aae92b257ead))))) (br 109 (k 0 0 0x0) (br 96 (k 8 16 0xe2beb245fd0489d2c85cdc89c6446646274c98391957e2f1d22e10a8fb2485a5c85cde4aad0a3af83da16b14bd13918c3276a68a2c9a590b4ed1348c91a9e37d2d7e1873b2f64dc8c689874b8cc3422c8f1bc833cae62ea260f625ac52f44e3244cc342e96494ada090b44e6e29e53a2e61c34ad476464dca2c651d50af4378ae17e9e8ee3c8d2a528cf614a2533d5154d4448d275434111741d134cc649797e89c8c37cdd262649ba332553c85c5d62c5) (k 8 20 0x27e8caf4d1314a512362a5ca14dc52b2442c2c4a15ea4c49d5d4d4798624a9a98a8f3885051d4659262a3cf652d41464afa32a0a6f2517e8cd353248d1fa18d131457632bd2174b504a13260e24d17518c3264b93155a26ea78c953e8b254d45760e8bc7448ce30db4a749782c586a7946c9838a368a2211797a0e9d6295a5e891c1d112fe1b511464293a2232556aa211a6497f0d11a64a6e5fc957a494ad4d5722324b9429362aa4192bd0bf5eaa64a568bd464972fc54b261a91)))))))))
(br 138
(br 112
(k 0 0 0x0)
(br 87
(br 96 (k 8 20 0x8cb3d3b23295adc488792969dac73d4bd218cc2c85c9c85a4e8c9bc2336b60d3b9f9192951626ed18c71985a0c22d9e1aa75314ad14f97a824aa36161170b5292b5ba845ad9e529572956b4848f85a5c6794a5b93b42c46b3cb70a322d1a7369cce8fe399e4a18c8b5b3d2f130971e40713e9acbb42d064acbb42d422553d44d2ea5318632b89724e4de66a537826c9531a0c571bc974084ec6f2d9251be56632ec3186f97a26d51ab0b4695742d3f4ac9fb069489fd2e76d54981ac2b49c486669b2ecc60953fa434b26cbb9f9213ba0c18d3f1df3e4a6baa113f1dd2baf89544e528d5b89323ca70bb9f8ee1ad3b49c93a6cbb3189652d2749a1683137485066f05b2447f3e8ad928de26ca92dd1999a357b2313f52d2b22e26af95b0df2b2ee4618cb322ca585afc25c88a5e379331fe4a8d9197edb) (k 7 14 0x6f29cd14a58391a269db5429cad23493a326f91af45c86f13a48b448b6a868c8d1e48e22ab11a5492a62895c8d132b456902d53792b0d58cc4ca611d1b52d4a9124889541a3250c8c559428cc4da2b71a254972db))
(br 96
(br 133
(k 8 22 0x12f19ec92de6791eafa5f19126bf2be97ab32d14f279165d566b39494eebe24652d776485756b9acf66f4f17c495412cc7f0b87f6aca66a83fa950e12a5085c536192b3d85cb0c7f5f0ea3d90246857e2663528a5285868f08b1f49d3154214242a54794854e1f55acfaba5c959164ad9ea7890a2d67a5d8d1717eeda46a592329aa0a6eafe4d4b58c649427317e8b34e47a5d22296a0a6e5fc95614bc97e19232fc255424459222e934eca14457e919fc5f906430a148cbf3f93c50992919cc6497e8b34e970bf0fefe14a7f29c5fa4c735b92e13088b24bf0aa56a84fe20c8629c9e1ec534592e2511144d925f92e3712d524932f64aa6a22b0926f605665b3d2551352d0a889269708ba58ad42a6ac927a958ba89a5ea122647abe97c8eae222c952ca5a265fcdd412ae97a2323a2923504c9193254ae4327)
(br 139 (k 8 16 0x4dcbf0bf92ac297d6d732be5fa6f4326f6b0a148536b5c8c5fab290cec5cd924febe4ad5f4fd9b4ed7e50d3ba08c4aa2afd8e5a2564aed763cfb2616e96a843d9261ed5b4ee7ebf09392a1a9eb26f6a3057ec6a15195f2773f64dbcb98cf26e86a4a3e9d8a6cacaccf65a1398ea5b3d4866e47c8fab72b4dc6511f4b6b28ea8a9dcf4712b28e91faaa76ad145af96f0d287496495f292add64445499ed153b91ccc5197e50d7b1eca1a4b3b276bfa093b24a68a1a9eded9f28e5a2669b0bfa1ded0d4ee47271724a93328d5a50d1f1472d5091f1fc790de8d59c9ea3e9f93c2dc7b23d866893a13a5530d424b4bd46a544cd1a870c350c86460913d97f1ed2f4190e51a957ebb) (br 145 (br 93 (k 7 17 0x2dd2a489369090e4e91e6d8a521d2123c278ee9d36cde435252e54e314951869d36da2831274e8afa863aa52c329c2798c6f0de875283ccf54b485aa6da5c53a3e478fe4bcde2bad129d6e2a49b2748516e54a54ad6189705ec31bd4aa112f3190e5b97a6d9414cd4f29f5f59ca1c9c93cbcdb37a344e8de1b9b6bf) (br 147 (k 7 16 0x30cb3266159873b07f5b9665f9ac4795f1bcfe97a6c3f97e159ec57c6b2fef6d5ab62867f23cbf4fe763713612c9b539865f90c5ed36ad86fa5a7626c5f9669db1e6f53c41b0ca73f93cbd92957d715ed9b4da961674b258bf30cd67331ed38deaf90231855efeafa7e5fdec4f6be439da66cdb160df3b35a9629761445434da5cdb) (br 153 (k 7 16 0x479873b0a7d5d2f5991e13a9e8b3a59fd6e6b0de1bcb3a1c8f3fa6c2dc6f07c8f35936619614bc9b9fa762b13f2cd674bed61373f47ef6ad8c31be763736cbd9b64327a4dafe56d3b566ae166b3d7d57a7a3e47a5e1fd3b9f9b65b10e4794e1bc4a487359fd6e1fc8f1bd4f619b6670d6192953552147936294de1369552c794858623ea78c6b3dfd57439374fdb697) (k 8 16 0x286b2e7c92ac38d515212f6cf922a18ceb5c7cdb05f8f2899ec576bebb977bd9ac57e76958d65b52818ef63ea951a0ad3dc94a764a962fd1f4981acd1bda9634656a54387f47c7b0ed8618668a94b32fdb7571a26187b234c924cc3bd92529c2548d176be7b3549330cb60fd5f486966d8c318690a6ca74ac958d64d8fa2433b1d4bd6187b2dcc320c9b53dec619363585392661d5d7f9d85bc945b97aa79596cb5a864d97e1365dc5319cb690a0cc90b65ca5d8624a5b1acc35bd2c2bb3b92b6cfe142b730ca726c1ed869736ce73f)))) (br 147 (k 7 17 0x29695c7c4dd592fe56a58486964894699a2c6b16547563bda267b26d2b8fb3c52c95c7c9b67adc9592b26cbb5b8de4acf60d651976b78995722d2b5cd634cc2847925e329b9931361d7c3e85ecbba1a9b41378a32f651abe7b0a3bd9673733e4a6898699cecadcbcdb) (br 149 (k 6 11 0x1465d9875f2dc8cb3cabd2c618a363cbd67a77373369bcbc9dafc9f94b33e6651890b0d338c95f5f8afa7ac312e51b3e5b1f) (k 8 16 0x9acfc23d864996e25c3546225cbac324c9da4acf2dc7336e7f1927e6d93f51854cfcdb45a664cd9ec9016a965dcecb792916bf16355d46b5a66a59166d85fd5cdb28e7737137929a2192a3a59764667e325191de6628d4b2f5332b8bf52c5fd928c8ef333789127f2107b4bad65ae97571365ac4b45ccc9da6ea5aae297414cd25102d19f868cff1e5ad8f14ca1c949ba5a8ca96d1278a145a8d9e27eb5921245575ae968b27ea58bf45a8c5ed211d8ce599192fe7e494d12967751ced2627e39cdd351fc4d8ff2d27e3593b3c90e90c642d690d2d574b8b5a76b34fe664656b26cb58ac7b45b25860a1a5a6e3ddad770ee57d6612ac92fe4a285a2a3146bb8a3b5af69fccc9fa32bb5bc7c5ad574ed4633cdb2de662fd7618b4587392a8268a8cdb8a790e8ba59675719b5ad173331e458f65baee3f2f))))))
(br 139 (k 8 16 0x2225b8e2ad224a32549d1aaa92945292ab92b6b1a6649e5e9f93f53e3e11f274fc4792737a7e8fdeca34ce5a127969bc2a65a99a5e68a3d1fb488f1bd1faf8892a4c5344b91525ca2268cb6aaab0c3abf435251f4b57a14690d0d3d62972a130231a660b346986ad434a8a8254a22c513a27556d1222a12e67a29ed54e6ce18b114e488a72a5494a92b49fa3ed12e52a47caca8b5f4cd0e4fd4f90c8c14a8887eb95688123546478b1a7f1f48c93a473b0ad91c4488cb5aabf) (br 137 (k 7 15 0x5e9a2b728c16f774ee7e93a3e5453549e5e2dc8f28c37a3ed54952fafaac30caba09735536c97055b0cd129c53a35aa4fd1f9c88faeb5f1aa5492f3f92892cfe5f231a26d8a6d24bd4ec559869991668d5daa23c5ea773f49e4a2dd463443794abd2853b97c641de4a1aaab459b6bf) (br 147 (k 6 13 0x68a4aab12c6322c6f1ec6aa4ac34ec9dafc5fa22978b3a7846a42ad444d52e54e0ded54449ecbe662ae97a22ab2ae88a55a227ed52dd1161c8cdb) (k 8 19 0x15f296d131e2febe8b2969097e6f5dc52d3f559a2464bf52cdf3b286346768712d6a95a88b0c50519688634fe4a61aeeb70db61a5a30cdbaf921354db13d4e36d1e688a1d653b276314b94392a5652d6053baf8912cd3ba5c94a5d5ca5aaed129643b1ec38f9575face1aa6f16d254c3a191eab96e4f4452518cabace9e49424a9e9e5865fa426db54ad2e46a972a71399e8b7246966db467f230d528c9dd2d5627f415ba322dcc396859aab5f36c4f23c354b7346f63b9671f59d4f14f92cfe47330ce24aab2dc7b0ad21556258f68b18f6e5982455650b4488a2d9fc793f36c4fcdb559368c8b750b44371b6598bd9fa9cc7a5a6d8c559cb336e666f91cbc90a5e4be961a2b730e5a2e4445564b942c329e92af66f01fd1a54ab4a15e972a70ab25ca1a592a5ca229e93f4665ed19186f22d7f2b)))))))
(br 94 (k 8 17 0x1332ee0e9ca233d0af4fe7b611c45154d0d5559e8499373d2c64a6a8a72a4ea5144ed645d1324eadd233287d37849c94d51bc4e9aa652694504b24cb74189d328df2510a3e8f2d538c64ad07faa883a26a5a329bc9c4aa2c48a8a187234aaec91a23339e93f233332da8c936bb9692d8ea84286b1ab69d96f1748d1d41d139f93d2271d99965296a0a6e8cc942764abaacb4d5151d93b249392519449ac4912753d1f63283893a4d2385a3ae1) (br 106 (k 8 18 0x92934db0caa852536caa4dd232fd721425cc8d5524b19a296f52d392829b9b649d334fe466f63247d6141d114e71a551274fe46aa91136d9245e3345117918db8c8b324432a8592853e89728c15542429b6691665396e45cdb519f428d423792e919175fae45ba16911e8af22f3736c57a7f231175ca8b1928a489453ea82c92ecf4245375097e2fe466489b9b6a124e4452f2322685a2ebf1426db24fa2269ba166da843795e97c8c6db24bb5d17e8c9926d2824edad45e326d93748d41352a2c667a4656136efa1418bcf50b137a2ab319b293d28ac536eba33c551a46d99f599a889a4c9bcec9bc7e4a9d186464a096e67a769cababf23e9db2626284bf23e93b262e6d84be4a61a2f1985d342473d12b554960e514b92673d4962e4d54b24aaf858acc2d1f45d3b26e83d16332d) (k 8 16 0x2daa12e52d36c859c238470c5d1144e3a4766aad1274cc83a2685ea489a2eb0d64c8ac36d64a6e4450b2bd7e55d2f2771741dc32508ea852e23aa14d93a5149d47576246975c88745d462468ba82a1146579424ec6485a22bf5b851afca123a26a3d5b54d1351d5084d275951f6322dd7e1529791a65262da56cf5454dc89a3a8ba16bf172a2ab319679232164b9328bafc496ba4953724b459ec65624949d4f448e7b0724aa2c2d17475c2c5)))))))))
(br 111
(br 112
(br 108
(k 4 8 0x10d94a56bd2b5132264393eb915a87a26cb)
(br 93
(br 82 (k 7 17 0x8743d4b0b988a4e9289d878b989a6aa90b91dc8185a232114743d2f44c4d95e271266595e3b1144d8cec3ac657966a6164cb2bece9584bd0fa99464be672d1976334cc622643a8e8524ccb2bd162145b194cb2bd022265f90ea7c2d775ad5322651adc933bc3425e95c3525438ad1072f08943d2e1611250cbe2207e40c3531494ad4464254c9311254c2e26bd) (br 152 (k 8 18 0x5ad25351524e9730d25e2a626acaf497a969ecad21226869522a4a1428ea25ab9275aa2a4a15e9472ad6a5f042b4535484bd2a6f625e89b444f484a92f6a642d5f54d2f3b9134588597e560b08518c7754d716891d43e6a146a918c7720656274ad86a42164a9565295e8645e93a32942568ad2d4a128e269b9965c8852649d2d52517aa11565a93ab92f89c43d474451d68a6a95a1a909594a57a3521613ad1a48ad2e61a1ad7a908b9959532a70b12fa9946d1a87472f90c689526a97a508a92f4c22b499284ea1a2d54d53a94a7a6d1116a84b46554932d5275a24bc6b565135e8a92232f28d4b4f6565d42172d19d2f22d524c972d5868aaa164289) (k 8 17 0x2e4a123a88b45212f53d11d425134f51168899274b986835cbc8744d7a90868a7a4c942569d424c6d195525c8771a53a21c6b5eb545e9114768e2fd1385a16d212696b545521486d145853d3aa8a25b0b4a53d6a90b69d789ea22d1434bd48444daa34893a52d551490a1616525212f63b69d089eb4450af497a1649c352109342cea4a53d6a90b42da72642d514a53d4ac94c3442d1d4290d4f529195ab694870a3450d48487a2289a7a9ba528e9552164369bba245ea420a397c354715397c4497cdd3305cb561b2949cc1926a9c4c3a89342c85135b)))
(br 133 (br 149 (k 7 17 0xc92bc5b163559324f94e630c7531ac5325e9e9cc5fb4c5fa6c13e5b6988929e86998a72acc61a6a727caf458bf4cd36a50e67b14e4d8ab3449b90a5e57a7a26669a246b5f8a55ad341164da268614744aae661ada617a9db1f5f49e4214ed326ca2d0e5e9ecc42bc9b34e4211669d243d956bd28469abd7e2d67b07) (br 104 (k 7 12 0x286a3a769e941938d5969134bd27ada244f9361aa3da2c9d558852549d5784792aaf27c7f275725ad344f97e4d8932f45527556548bd5795a13e3fa54ad27485156d55c889a1e979ed6b3123aac94b5666299a1a54c2fe6698c34b91265aaae4307) (br 134 (k 8 18 0x1263992245a7c49a74a7a0eb93540d68327c8f5e9aa2269749aa418c734cc936ed12cb92751ec29ea9c2a28544a0e51d2f5eaac55926ad14b5d5265c8a5444934f95a53b4c07727d7b2160e6620d3397ab29eabc9b055d1d4fa98ab9989926c57a94ad49897a94ad6992f89afc5345be429ec1e66abab64f64e59d3da3b2c44d6b2529794e4eddd4a25f5b44929c293d505214a6d2242b0a8333565474f5274a60ec9) (k 8 21 0x4f9965594eb925e49abcbf2d4c925e5852517e83a9f491275fa5e89e8c4a50f53d275fa5e89e6516112288f683a2c9e4bc8385a42a128bdb8bf44d2f3b94b44d3e2932f52c55926bf2b713c78a12548924e8ea525a65a1452d2d66292942475094952b49c294b24ebf44c5361292cbef663551594adad2a6a6283d26e214f25035554954489a254a5494c22244d1c4a12553a255615cd4f49b3af4658bf4493a499334944a52e21d3f4b24a4989a2c896a4d424a4a9569724b53344afc92a5498a4a496af135ed4c5e94b55c32cbfafdbd0753d27478569925ad4d0211299d7d6756d57267274ec31ace4fdbc49e2c838bbc1e66b3aae55e77535583ca5a9f2fc8b15a4a94a0f2951f4a53783789688a2ca91ecbd324a542a96892b264afa6b14a56912a75c8b520ea1ae4895245acf65321)))) (br 83 (k 7 15 0x2dd2116e97c3422caf498e695ac6a1af4a90794491124d4a9f0631124da7d2ba6ab64ee7e2575f4ee625cd614acbe24d2f3310d2a52749454c4d214256e27d565695e6589f2a4975acf486896c452b1aaa2ca51227cbd434955292e4ce4e928a4a24978e85257a8925cd33261347) (br 148 (k 8 20 0x17f0d4f42ba99a5b2f2fd7a116bd16c5fabc77869339384197238c36428382fd7a3bc361ea5256262655ed145492d1a5725082ea2cae91a479224f92e509e57a1224baf57ed51965b9aa1aa9aadd52354790f29fd2c99a1e9396ebf5e8bd2bcb716ea34f87d2229da953590a4c41d3125d5a3c9221955215b251951a2fcb73e9aa2f4869945e97e5cb55126b10d43d4a6aa625694216e529ab0d284a2cc57a6497e6585190ead2bc86adc494a13c90ebd0912bea69aa7e3b8b745afc6496e9da7b21499d41dca152a8a1730d2fdaa2dcbf499fcb517a4bcb712f1c57a648cb5ca949796f7516e5e9d443a7a51cd61a28d3d838cb2dc97912a2af4d5849312b63a9d) (k 7 16 0x5a96f134ac649a6689970d41c97a1e95a4e27ccb28c4fcecb78994d4c63a8384b8dea92845253b90a9689ab2bd276a3a3aad0bd86b4c28512aca92d111352a9a4492783b2488a829d8c94ed2783a3aaf096a631141ca4a5b4143d25476a64768ebf04e47531bb91dc9877219531dcbe54c28e269f1dd1211277adadd2733))))))
(br 106
(br 133
(br 135 (k 7 13 0x1350b950d092766a96aa48493d4ee22c70a152d2d418e616bb3a7b2da197b59e66d10c934509a184aaac45a9cc60fe6622cd62dc4ba2aa692d44662ab39831e7a4a99a7316a633d9312a5114a5095d85ca1253e233118a4ea94315295cd345cc55872b2aa5c8c963854ae4c99a8bb50c4f6622fe9ac3959a31f) (br 100 (k 8 15 0x22c7925694b342de1a931a28307545c4c24c4be2369868a124e262dc3894e9b2d2ab95a2430d3d97a729aa9630d5352e5a94881998559cc631574318a4eb0d3395850aa4c752e3e971211c5112461a27b112442e8f297caccd15e349428893a4492653c4d1627b1f44c90c358e22248a5689b14899947154a942a542408a49070d25a4095ea1314b9908a9486b2206a22bc5665a86a6a24e42ab6889dd7c54cb653071176292f689215d5675669216350d3330ebf2b9e858ebf4956539899394f535565295261b15) (br 150 (k 8 17 0x1712842955944e1a62834b2b0725ca532a52c4d3b50c84caa92a6ae2284acc349e94253ad5520dec89265296aa14ccc5390224379cd2aab17ec8a2e5652d5b565492a6accf4c5225518685d2dcab5e8972bc6b2dca7116358f6bf2d44354ea9aac5794d2946d2a5565aaee4221a8ba57515a54d156a121a95cc672243074f490c3652b921a58d1326cc39590db490d49cbd15693aa45ea8663110b92a48995a26a691f4854b29690aac8318e90972bf98c249ea86a4a261ec9b20d1f24d4344eb656d4950d1347cda2275b1b54347eee1129354cb1a672b2574307e148d713a6857a6493274b726c44889368449b4510f58e5797a5493a4cc934caac558f649936a12be264a92755650a0c4d9062752155ad66214257afcc72a412d324e91a5aaec909474d521a19064d55999aac2aca12351611a4eaaca92858e3ba4e0ed1) (br 95 (br 165 (k 6 11 0x7b1329ce1c26662a4d44117134490d44cda4c51747c5096a8bc4cf61265ea3eab2d49aa860ed14a48b8a1224972dd16558ab22c973587747d76b911f98a2709) (br 180 (k 6 11 0x265391e4a1a275f2bcbead6a393149ab24ad5925731aab452908b26355a48ab25d7a508aaaed5eb925295a270925689a1b11) (k 8 19 0x2e4a54444c9a284a34558ab3d92661a84b5256448a9ac641a66d111657942b944509988b9425334b85ccc4ac973214269a24c90ab2d183d545ad5968a522bca15c91388a124248925c5251f68a125ccc42e663112b244a6307aae944c4a15c95168a2284884ab25ccc488a24a1a669741eab9b2622f6be4d4b957e422f4939496b564aed55a22e489346224c6139105da42af2f4a15c96b51d5968a1251e222869ea275b15320da2888895457284cc4b2a134d41eab870ea4c49cab2a4d7da22bf310d7213457226b5b133afcc5158891384df449a264e549aa8af2d4a12ac83a4cd1939b693150d2ba491f41eb64750626b07224e3556888b262ab1168927290aaabb5c931116a8d7e22222aacc5132266192ea1cae1373))) (k 7 11 0x24f074f50d4e42f5a24ccb993a5e8fcc45c9432918620cc350c5cc1d163c8b9346a32111f98c2450a22276622a551284539065db44b94492e4860e08344d123d898aae0ed11631e553292262050d31cbd346a23cc869613ad1294992a5112964295e5ea22ab07990aaa94b0ebeb5)))))
(br 137
(br 138 (k 6 14 0x10f4e676d117eb91864eb2416a2ad05123c94143e721465dae2d12773f29a9fabe98cac898c922ac8a12fd59465722830d4d4c714149b4430e7f194ad932f17ea0a1e2be49b44b930d931d) (br 143 (k 6 13 0x13b0bb88a421a290c5d2f2ed3b9bad456cb324cc33d92f45d76bf27e528f661b24b5835ae661d6c9caee2e3263a97cb50f06bd665db4496a7f2117f09112c98b8c916a64c76774b) (br 98 (k 7 15 0x458d654e56b71429f2ec4fd925fa3293b0c4fc2fd26894c4a52636b0da4494b5b4585f942a3959194c4a514abf5dcbc30ca55092b4fcc36493d4cc99b25194de233b0da5f94a5b93e3f84fb24a12fc7f51864a8cbf3194d41c6f35851afcf614a9fd2c7b29a6b4186b60c5fd6d162fd07295771727f1d) (k 8 15 0x2848916b4d566ac926d14e53127e5062f191174bd3b35a222766b5cae66188bb45211524894b115a868a125ccbc4d71290abb175f8a0a5a5bb44b98784989359b44a516e52c5c52a2eb94ec68a433505caa4d12456a5fa33119eaec9790687864adc5d926b5c44464c95cd3788cec192934494a24c9f599772f9ea3aa7050acd3f4ae3298835acc4b4bc4fcec876888c9426486496ee619a1f3b0bf43d669fd6c9ad2d262dd2f11d5b8b743e7697acca58d6935384b62268ac64ead53720e98c650f0de49afd7733))))
(br 97 (k 8 17 0x26259a5e4eca14bd8e5ea428688acbd219590d4852b99c644ce325cafc4646d2955263a1ac90bb95a669d8a4c64952e5093263b4b11d4d68695cb49da664ed3398888a136d2229511588a5e42529445155dae65625288cae3286c3c5a97e2951564a5a3149d12d43cbf6293aa55a42847564d34b329294a2315958c522284aed158689f9ec205092653a5cace331725617e8ca2c4998a9b2acbb28290cae5221290aec939a909464c92e63a3151f24ea64845d97eaca43294d6662333d09194d64b92567707) (br 93 (br 157 (k 7 14 0x5ca732d051d46d14855350d5737167190ab565a294a330726294a42a590744539aa8ab19459c5d2b486331f1a24c89d54a525ca324e4b94a5194684a722bdacaab1e86321cb7239192e451a86a9aaca227298a528c9735110c9acb4b64e53d4c529464a932c3c8ca424855951d2f2de6e46696265191a25e967511a24c9664326b2d2761e4f52f4864e26f1527a8fc45414e4a8a5b2112159c662e21e0eb5) (k 8 17 0x272a4b45294849ba93110d19bcf42cd1568a422ae231f1110bf565214451d37c7d1524d67192233122f2711d51e964bd4b51d7e173379572f2dd478c8a396f1d96896a22a3111a8d8c4252716a7d2a294d9d4636d6d331a240ac2a8a829491f525638cd3484a224456a28d4b8c84e95ed1444951a294a32995facc88a5aa51695c9a3158bcac2951595890cdc5fa8294cad0916699c662e49d0c889118babe9785ba5f5b2954da9828eb652a2b112f7064bee61bc5e9ed66464b914aa6a635114aa6a632d1a29d9985965f2b2325ca131724e870f0bf2a4b94a4b58ba1e484a3a6a21ed68ba53435592b51d292968c97294a43179992707)) (br 89 (k 8 17 0x10d4d52f54c94a2a4e8a79a8888d72929c5cc565e4a533a9cad430b743e22a6866aac9b24d838e82fd563fc46a60aba4a1a909494dc655b4b65e44488c652d25b53098d454d3274953e325fcbe564bc2128c93a6f204a52dca797cac5bca6962432f4d44252197a6a94aa72ba1c7ca5936444a116a508b98ca5b1f4f4688adcde22284992e653334482e9029accc688b799c644d5a33d1026891999895a6ad19ea64a917e4ab0aadc25294e9110d195ce49ca1b0f505434a5212e62b17040c25314d5214a63e8a85ac818c97294a2a90c5e6649c1c1215592f1922268a330f52e3e9893e2acb7252318afc467a4a8a91d48966842adc6397c3c9f95a0e1494e656a0c546893254a762f3b) (k 8 15 0x50a8c6329a86ab75315b426225097b1750c52495a69094b5b358d53988a5a53474ee7e4b50f25aa354eb71f19298a7694c1c4662ec1a2245d5741e533309db24b544858d12a34ce6e11128512a30d663173434ce1e4663e83c5494a66464a11c531424d12f4a92563e93894a329b92a50529426b6b4a247b10f4dda294c54a58b91d505314a50983a745e93d4a5835ace64f6861cc9fd0e3e2a3114a51f51e66a7))))))
(br 100
(br 133
(br 131
(br 160 (k 7 15 0xb1a4cd34cc8698e2a5262b50d495566985691262c5cd124ac7436b27913b5662e9a8a15492b4a55953e1a4348924ca163cf424ccb34c73a9949195254f49f2a456b44a15596d636525654f8694330c9363c843581d8c739225652a70d31d263d8bd18c9929499aad06284a94d986bf142688a11cc811c489346c20e693a989c93e68912931cd8f13) (br 148 (k 6 14 0x13d19aa115ebac85512c6494cd4eeea2fd3aa8d7c1c536418a1a76435755fa9b26b18a12fd862fd27871494d5339097e66df4a7a7aafb4c50d515fa7a1524fd0e432d) (br 144 (k 7 16 0xacaaf3347d5b53d5351d2b4d41029332cd3126699cea62bcc32a4bf1528fb088e9843a9135326b274f5565957151d59868795d55163d541d4cb44c6b3148b93e935786ad5ebdce53d4d70e50d3d4d6ea49d6753d494f49ed0cce50d3da89475252b4f5a7691499593d93a2ea7a8e34e72a1d7c89a4ea1a6a2933350d3da888ba4da74b0ad2853d558e65c913639475661b2d) (k 8 15 0x5ca6b1333489979594b944e925f99a9edc42f4a931e2624c7b26ca930d7e66a845c4a944eaa66a7a49c5272325a59174aebe910ab5c61a29485a489e2ca9ad24a19e8a531ca92e45cb0c8bb4e26142c72722461aa91392250d49906bd5f99b610c54d45d585214c2b2a6b49b09131e4cd408771728127ca948d6413da49e44f8b8d644d679599a45d494ad025f87344cc311250a4d8f51143a58a89e526274c7284448fa3a89ca457aab5f8c789855d2c99c4da6d1))))
(br 138
(k 8 21 0x94a725fae52128ac517ed1069c8676998aeb12b8a7321a3ab2a28c745e52a8933878bd484c7a09b3250d1a0a429c9b225e5fce4d944434e8e9cc8657550bf4849b2165668a6a6cd3c998d99594131d89186999a72b4a642173214a4d93cace486b3491494a5164d9b2618a4d7d5590a5e2e59a15d52542a8a82689b2bf2832f2566cb342fefaa0c864b43256ac855b471650ca1c958e54511a2cf4a48bd5f5355c5591e5494085c559606bf394d522257734bd5f68d9324aa7a929ca7a9330c30ebf3329e9ea92d39085a4914865f4f4cd3552652172b6cbd3d485a24d52104f6b6c594e92d8d455797b2f12fb1a8ab7b0f570cb526c73315b4949b4d65f4fa09b30d13d90a5668a92b9a825053329299a829ec84a0c34142d31ec8ba4a669ea1b2baf89ad24d15064e0bd869a26390dafa77415645557a9dce65f13)
(br 82
(br 187 (k 7 16 0x1295f642a492196a6a8b1499097e66af50f2a44e54f5fa7a66865488bd5083caf4142935eafccda89434cc24d8ec30ea49aac99ae643250b945acea9a6a8b9522453a52d2f59d1725e8b9129363c4c8997e9499a24cc344ca9ae699a2661cb499e65872bc18d26578b95eb4e4238890a2600d7c34e434b48897a6a94da497aa6a3cb4999975f88c34d9) (br 194 (k 8 16 0x24abf24aa1a1b4b17ab3a2eacabf133342ac995c832aac53a26b9434c231cb9435359e8ad27b0d2e65232c4fb4d3318f1327a3298e3bc7ca7a270d44854a5b1f44c949330d196b962c842fe4a95a1a2262666a52710c24e892ac2790a6bf4ad8b9492590913484bf1133c97eada48cd2425fd25134492b24b2111253c4cbf5c9214e5599ed444a4ba22cc711663c7d4f9092b30d7e4f59a4852992a8413e5eaf90d484ba1214a65f0d3c97ea78bfa499a0c795d7c86cb67a25c932be5530e262530d52494b153d8f93d4bccd87c44d9) (br 201 (k 7 18 0x18e90ad7656448932d43126548cc49cf42a52192b0c4452149aa70d4ac47e1a9597ad30afe7d6b11351458f669c4c17f2ba492b6291d4a5722c72b9e894a574117e66a53114861a13f4318c86a4cd30a1a495290a1ac312790e245957d566435d928a715f4593e31a5c7b34c4eb0e27694ccd9) (br 208 (k 7 13 0x113a4c5c6d0b94a51622cdb210da5656d90a26668d32795f45cef0d17e66a1a9589334e26bd10d4992124c9d6189330e26c705d2fc794ad13628e23eaa4d9121629720c59097f2ba48a49b48fc84a99e92919b1124eacc8561869216250d2f490d764a29ccb18a4eb0d8918a5393a97899b369) (br 215 (k 7 11 0x18921b7325c4864a52e3e86b0d5317e9324a9ea5652e1a24d7ad321a90a768b8935e8935489363c4cd90cb89961484cd8689b32c5e93ed320c62a7a86a4c4867a32e565fc4d2e0c72ad2f215454112e50c471218b41284a4a6b511426290d3fc8511619b369) (br 222 (k 7 14 0x66a430d11786e0d3d49495a7a92a1ac354c3361a9ea4a9312e31c97498935391a41846a2cf66440b235871312990a6a48466a2c4f869914a57ad31a70f3649588b32e268688b2accb25e8fa0c629429321a3197a4fb4c5498e4fa3e97c4d2e4855954541445c56ad0fc48a4a227d1c490ae43aa84c52230d61897d256d4f50d25669a9c8da39b369) (br 229 (k 8 16 0x49c5b43cd30deb38ef4b126435a661a8634e7a4bcbf62d3d2848698f2192849b0c7b34e266704995e8b63d5359e1a116930ad86a86ab5ea561f4712269e9954f2fd2b548c32ac86a4c7b63e7c5498eb522e30cab24d525d58e30d169b3649aa3ac4a5266895ae513252c4a6b3d2fb492caacb2aa3c3462972316ba61c964212b4b67a52d3d4b61aa4c870244ccd3893d25a95a52334e253d1390c3438a42628cac4c96821729e98f2152461c9457cad135083c8329d4614a59a5fc3461c4c44d245fa26c5889b369) (k 8 16 0xcd53d4359d4b2fc6391e0c79097f2b44d245b48952642b91212fe56c52c2a49654d56d53e42a88c5a0cf4a4896db4415fd4932e8258c9330c9ca52cd2fe2252c5c94f4f2a661c9d5990c341e4bfa08a2c8aa21f4b931642508acc855150471284c89425d2fccd4b8c1987214e7120ea9e98b216c5614a471aec945399631d0d142752e4c52a29d09d864355f27c88a1b2f47d2f133649aa428b8c745d4949ae64957ba99352fc6d31ca9619214d52d43c90aa325a1892c855359d494d4909b5a62e5172a4c79e9412229325b212f6b3a2f832f75312d90b0c22e5e22c4f59e964bd7ad38692124ea79e57b58d2f2fc1f52d458ab4b57ad354e5625ca72bc1994e570775689d4ba4c4ba0c459ec86921434ea628914eb0c8697ad3899b35b))))))))
(br 173
(br 68
(k 8 18 0x1dd170ee63a4c96a429d99b5315590aa654da2d313622eab29c9b59c974192f52ccdb1921336a61066b1e4baa8acd4992d116b3cbda70d364909a2ae8eea9a2e45d066cd0c41ac6a98ad514c5499a73d22e96a4ea2a9e272a0cbc7959ccdb19961447d2152159d3d335a66ccac4e8b9434bd4b98e5794e2bca72b96e0deb711853c348123cc74985722e63a4cb625cb718e933586f57c4b25c4b8de933983797e8b3d8a2a1a4e922579425392e8b418af23eb723e571eda713)
(br 54 (k 7 13 0x9d2ac81186a931c3b95b0d17e56d0d3d0c7205214352655d2f39906619a71307555b06a989622c6b898a961cacd909390a6a6898e2bc992dcab29e1a345219e862af481434d120c5796ed3899210a25f9323ac4ccb959b27b) (br 47 (k 7 16 0x19449a2c772fc39b443294b688ef0d1a2868ef3d116278eea99071f15e5b94e5fc4c5599689cacc73644851345aa68f8ee1dd0217e56a4cab5e82529316cbd2ac4b45952ad4f497986778695312cc318713958c3638bf4adb297) (br 40 (k 7 15 0x2ac1ae568b15a5c8d24e8ee40c344d6aec18af4252295aa41ae2649b1c434ad49956bd17eacb6417f5313d675e8ee4851624c831cda217e3ba4c8b13ad1898d19e8ab32cb726c93868d144e56639b27b) (br 33 (k 7 14 0x6f174691d4c32ac930775693a619725a9570d16a558c55ca0444e82c1967ab82c8b635c4e56a91861ad5649b1c1dc83458bf2b52655af44ad6747d7eacb643b97e4d9164bda21dcd324c8b54e1a1dc931a65fd4c8b8f8d122e7a0bd4e96e8b34e263445fc4e56639b27b) (br 26 (k 7 14 0xa931c2b61a1870d5490230d8e7521a95ca424c3f8998669cec899063586b334bf2b526bd27a5c95aab36466a428688b1dd26a9866af4d139877418d19e8931e52154cbf17a838f84997ebd1d43f20c579424591e4bb4e264853d3343ac4e56639b27b) (br 19 (k 7 13 0x868e665ae69360c49d4c4f672c899639d0c2052655b4c3a90d2055331d2669c4c55b0c3cb641d6a62f6e6495214d4d154cc74f46696e53c35262f4814d497b4468cf44b9570d6987517a688eea9a4d3b0fcd3899b27b) (br 12 (k 6 12 0x21a898b99aa568121a89aa695aa42b52686a5655af449b1cd91250e70d44d0221a53a64ab688ab2fccb2a63ba4c73435135ea5624cb9639b27b) (k 8 18 0x284b924a9ea2644cc395a2c2272b45cd495aa61d46f30c93459646187e499dc958568fa4e94e55a4c694589b22cb212c9330cef0d10d61b06b9a86a9906242754ed67107538991395aa4898d6418a12fc39a1aad49956bd10d4993624e2644c7961b1c31d7ed9066d4d6713cbf5e89326cee24cbf4584ea4c736883ba0d532e63baa69325ed3868498933bc342ae4ad19e897902d358cbf0ba5fa2c699dc4593c2f6d39097f530cb5ea0e3e0972fd7a4c8b7274ea8b20c4bc4f23eab9dd5e5bb4e260fa96a2c813443e97f1326ccb9584d97e93639b27b0770b72b408812c8775ed534acab548a9a4d2b2ad7a2ac9b639b22a6b397ebd2a70d0e649acea9b44499dd3d0ee49aa71f09eb396e1dd27134acc7364f60b)))))))))
(br 180 (br 61 (k 6 14 0x18a495725faf490a92b9a2d3527cc74f462aaaa2a6a52d2f9296b0d19a334bfa9cac498ea6294e5f96b13364459a2638832da5f1c4a7524b986a7a18c908f2669ce561ac750fc81899b289) (br 54 (k 6 11 0xd913e869b217f1f5eb14509b2851d4344b9b2a3a4ed0d13e95ca4632f4d9628a15654958511a28ab204a1344a2c44d93a810c84a11c4d1565113650a89) (br 47 (k 6 17 0x44d3d284d90815053a5087a268ba6691a2857a6c88d0ac943b97e9e9b2509d440a268697a6cb145e9b28513a66aea4368a6c8cd364ea17a31a2ccb24cd9429133658a89) (br 40 (k 6 12 0x172c70b5286ae62c842d4b9abc345493e63e0c30e4aa49726586b1cccb89cacd318a868c55caf4d90e241972659499e862a0cb5524b98687531cc52fcb92d62689) (br 33 (k 7 14 0x22c7132e56c5042c849d9597eb9152638cb34e573d0814858a5c8bf3354238c949096a4d53e5498f130ea6297a5c8814e8c344d6b0d3641ccd35c906658b920ccb366862ac9d31490b22baa5f2b514208f25bacea5ad6922e4cb20e7a2ce4bb6a6ca0c2d5077f1c5492e61a12e1fabcc727ca120c4eadcbf2d49332e2689) (br 26 (k 7 14 0x344102bfebd06539730d12f8fd25434f4358c629d1651c6b205a665cac358c63a8754089320c7f133645f8a9972b0c96422e58e17f252e66a1ac79486924867a34c6598669c84791ad3d334bf95852483415c52118a5ac445a99a710f281868639529acec4296a6315e5098e484cb4455275899b297) (k 8 15 0x8544d0d6557521a6cd14c52265ba7666ad45c945aa92b2d6924a68629d492e4cb9e9b21c549314b93661a0d63aa2c810fccb89e4c89a8a8698a3356a1270d4ad131f8cb43ca72263fc487124c8332c5a98f13358c5196b51d5026cebc5c8a72e61aa4a864367a6c99624ccb89ddc5154f505594a5213661a365422349d2f4d90c26ca423e942389d4508ea6c97a668564a484631dc1e5024793aa915951552449724ec3420cd3908d65f92631af42e97a9f3658a284bf2acc715650a7c5c912bd3650a61c1cc2b0846716e4288cb55117a4fabc9d5aa5c4f9529097a6c90d24cd927c631425faf58a3666a2fc6caa4bd274a13a8ab31c9f2f4d94291330d6a29c31956b932cd9242b3a963157e6c92f5ad24948cb959b3430b553a925c9973d2da53a92629730d14e6996a65c4d1227))))))) (k 7 15 0x2aca192665956bd0d7351524097255c8449986c7346bdace1265faf6a64e51d10239a7321277674589d54890d2cc363a6a31e5f132429aa2650cc32851363cf417b2d43e92ae85f95abd9a8aaaad292ca5acb6431f25e8f9395865a29696b14899d496a97252d6422ab2f55d5325b4753d1f8895754d4f47c35936aba9f4b94c3492a3ed9))))))
(br 139
(br 108
(k 6 9 0x22652a0ea1135a894244e82b0ab41a55327e6e56e2683b14658cb4ee0e21d41184912854a5062b2513932c899f8da4a60f19)
(br 137
(br 143 (k 7 12 0x14b4eccb13d1a29d328509a29d2a89d9a90a3a9b461a5e2a661a3a8b4ec9eb2e7e22eeec513a4357b49d6c22ca99b98e86937434b9628ea544914ea942bcb62bcb521cd64183498c56a1a4098e9345846a9a574bcb72bda60ae37a2c8724c45abd9689) (k 8 15 0x4e475344116cb509a33f5050726a48a82a50aad24d14e8ea232284ada0ade9d23c5fae60e24c4ecee7e32d3b2754b3320e41d412953b5b0509a25ca7b074e9370638ee2ccf69292a8248a754b510d639906459961466b1cc832ce9d942cb2b652896a5a7665a4e66890cbcb8d327ea9a7b974493b32d0d11e869028908f44de5261262fb2d3bc19754f465a773fb78a5a8d2b276a6902cb998b8a92a9ab2cb52c9dccc498d630c654852f998d12973db7d349094b9f95a2434d1152f99a24da15a61a7acb5ac5b1525eced2b038906a321d3f512a248a82908a8e346f5df06275268b528a08d1a8a753d54c69946b98385b0a9519ac3594a2da0c44a7e52a2c2428b2a54a83b0eb6c5))
(br 101 (br 138 (k 7 14 0x22d464997b3730d1f41c27a90cdd0d4f97a3bccc306b397b3b9baaa2833b9ea1b731a68e97156529446676b1165e98699d6ca0a7a909218f82b47250a8c5d2eec59e46d2f66f4308747c9f4347764567519494467b2b) (br 98 (k 8 17 0x15d411a53d4ac9d8348728e88a2e90228d523bb0c518d693a58930fc872669ea1a9f30cda4ed4b4844f8c73713ea9cf51f44cfc4855350cca9ea1a204772f4b54493d5652130c8890250ac28ca42653693d5652117c974d1421d4710b238a3e3aa244953e8313395a4a775183095c6930c69a77413c92b5044ee5692a7d1d4388ecdd1f90a94b9828ebf535cd6b69ab62a69f0a14ea4c86972a3a58a31e484a533d52d1d9589d2e67707) (k 8 13 0x2e445ab4ab286632f49ea3b2b41c75146235025ead495a7b4512549d35a5a860fa79484a1a3a87529128385290ea1ab4a14f452c34839131999a4c28c7917a55906879f886d2d3b838a321d4a242ad2e443a428111650a42bd44c7ca5a864dd1224d47154c352a0e119a594bb6a76acc1cacd3483a1a4deb33f09186972a59993707911281b09225093f296e2a8d2c13cd32f6c24893f296e22f6a3598f86d2a43b916912528cdc4434ca8c95a44d04b8a6b512867a9d))) (br 97 (k 7 13 0x1163bd2cab5ec27493a5af6ad9574309d1ac938fa4aadcec238ba9ca1a5252918b11959b456a1a63888a2d7217292ab72b2e69688b20d731f26695c358a25a8fb144b63f29284ea25263c7cbf4352611751504914ea94245518fa5a5088faad739d91f2b72d4ed8a2fd27072764ee4a888c3cecab5cc2ae776356e3e09d9d93655c7d07699492e51f998c54942867aba97f494a5119591f4ae1b15) (br 105 (br 138 (k 7 11 0x9ea9227e6e5caac9ba3e83a6c514b9bdb16b58574bd1d5049f55d0c2e65eaca4247541334a0d9d2f293219b84fcde7a5064b3b27627ece2229f1ac7566888a7e7a13b9ca2294dbc88b566b2231f97a3b2b) (br 131 (k 5 11 0x13a3b21c3192d7b16c6b2bc296962d95e930acccd269e889949675645f5fd254f53aab1029b) (k 8 20 0x5a8eaaab1242a231f16aa2ca450aee498754e98a3148523e49a5262cdc8fa524d23e9498a3491ab909f0adafa58b64593683448c50854498a4d0ec519263598a4dcdc62ae44e284d10b5215458faa29ea8e94a24449ac7526ea487641a4c5796a5cb146a3144bc9f1a512629357f0ec3193e36cdc4acae5b9568eae425936832185166e26a2457a0c62ae4a2155156b5515131f23ebad44a2a6b29314bf4d11fc59364a5474f51fa58a9a3b1f63d11bd88fdb51db995351ed61371fb19294953d47e865cd3708fa24d64f90e49aac9b9991f496762ad6b11d8fa7a28d8b4b1465788ec7d3d55d0d3b2fcfc0c5348b65690a572747f21c9b0c2b2b1f1734744aac1e66e50a1a3e912334a356a4d160de9090e890874495a932bd7a2bc4852f28e6e22e1a92b14930fa41a753ea5))) (k 6 10 0x97a3a2f451a85119491d1a53d11951a872f8fa24a68762f9339ba4a226b61cd5b4960e525298a89b1f54a9d))))))
(br 136 (k 8 16 0x47d0d2321865b8932def6187214bccdad93626c9ea428955d4c5c95697853ae67a2e5294de424bccd5ecee3ed313b4ccbd8fb2c0a18aadc97a1b1f6993e17a8aa66266bf1f4a9a5f6315597cec51a671d8fa24345a699a1ea7558b4a325c9568698e35c7c6291e5593e63c55872b23e5391f61997272b66588f25e761ec8725e9fa66ada4c5b93ed332d4e2f4970f64ccd641895d4567519161526b49893a9a7c439165393e0f645a7c7521d464fd5b49cbc2e64bdbd1ea9a6e2664594e9f5ccec21ad127d46418a703335a4d16b70974f85ca4e5fa2e422461a43552c36293731c9714aadcbc24d16adadc9b98e5ccec97a76d3276cb21a5c98ec38fc4c8989bca61a1ec6d14e4fa2451a5e32d9) (br 151 (k 6 14 0x26b1f4848faa61231f5061ab3a429fca49f23284869952a108b6998a53af4770bd2dda68cc7e532b4cc31ca98fa4224c316569d9a696a331f94b0d2704acbf2f58b51a4a325353f47d33455a313) (br 148 (k 8 19 0x4fca531d534d521052a9b5363cb0a433f18709a594b8ea32cb09f4db16b59570727e66a329084fab213ac358ece66cfd3531cbd83cec8ea5a8c99a90a6a33457ea7218389fa5a27ea4d4e971f8693ed32960b786a3b532434769a773710d2fd214ee8217ec38c8c354da73315658d6d4251d619a62fccd8c9535ad332bf474eca993b4268299aac0f297087659429dd7cbf61c5fdf58a13e54b2ca12fd3a33acb5253ba0b0cd383cac2975330d965ba7613f3b32e0e99c9c4d6764ed414cc99d4c22d152fd42c39593d077a9a570d19abd698930f2c365c3c6595a4fa1a0ef194344767ea68bd4b94b4b43865a1cba2973b30cd6465614341cd0d4894254b143da0e9d087a3a764fab456a95461f4a12b448c359a41c439264d9324693a51b0c8aadd7e23e9bb149fa8e9bc36b2d9) (k 8 18 0x2dcc314baaa93539095315fa9c86a2514b715149d4da2bc96b2a33b34cc3b7c4c14a9bc8535141486773f89ccc55d332a36b0d498f49a895f2933731cb990a8257d0f4dc7b24cd368cec9a9a290adc62b0e271514ec18a330ede30b5f30e6634cd1484b732cc38acad2751c545214994748551659a62dea3c84a9618225572b30ccb44c68cee2b0715d334cb44ca4a332b4d6c230d132ad52464c344d8e2fc9994b335a652d9689af461a26c7a894b274a713f456765b8b7acb4c5353f9daa669c4da31f1250e69dd24bd4d45b94e5ea06a2308e228b190a541c81544cb2518e4eab682d9))))))
(br 97
(br 108 (k 7 15 0x5656709756e3eafafc92d2c31e624942fb0b4e84ed2ea65ccc57e46c745f931525574eca5c7d2b23e95aceafafe172912547d0743d7f172262669dcc48aa9a98b1e8baa73d87c442f57e45d2b410b931ee22e4c52f6a29888d17ec52f622446821e48728cbf18b11949071ecb343ca5af6bf8bc645face08ad850705b3ba953d2fe832543d4d47e2e8c90f2fc4c6968fa565fc2e52a1) (br 92 (br 98 (k 8 15 0x993d87b90d346d56c34d7a96ab3074542428b20ca369a1ea51a687a5ab082f5325493e81586322334b6448cc4d0743e6284896c1d2745e431d12b2a63e93a1e90921425198bcbc2d52d8fa1e23ed34b495c650f8bca448529529324a495a428ba6498a52908b6a5698bd5950945d210d21c8de5bcb496a96b2a2e90a9529508994a56a4744be56a5af51787c2c8f8ce1ee2685889af421d7b0b27a89c848a94b17435a64c44c53f95a7ad8a5f1349c89a57179683dc4c34c834acf7178c84ba2a5290225ca554cac95d4c4aaf48cc5e1f11) (k 8 18 0xd34b50f98a128cc7c8ac5c87a3296c4445d114663f292a290a229484ccc497086cb47990a6294a22a54557e4684ac8b9887922d1790a2294a94528da8aab5a659c22d7f2b45e1e08f2ac9969a5a419295445f5fcc45593f1535c2c4c438afd198fa4e4cd15878bf17e7144e0e4c44104594431435359887f1ac8322ce248afc8d09721d7ea5a844bd1322697ce6564c551b8ace2961a263350f2a5a4b4c2565d4749792f3598a9a8a8bf4bd4b0f12d9aa963ca5e52ca496a6a4d49fa59355361f098585f9c4610a541ce2d3252910baa3a52a143d094662e9d)) (br 90 (k 6 12 0x4a4478e6b0a52c5121859765081e52d4850785ca5172170d62aa42658a54a0e598c58ec64295762949785a2a1329527caa9a68ca1e811614aa42a12624baa58b11) (br 86 (k 6 9 0xbb24c2dd4794b145f91a879664a4bf2350f85aa46288797e55af61659c242657a252c583ad259c64469072ce3290a131d) (br 84 (k 7 14 0x29292c2c868bf328bf43e6221d2f216bf50ca40eaab4a5432120f190bf2354143c5992a9296a42848714c6331d1265da5224d428cc444a6224448ba23292428488bcb6230d22e8ea529d5f921117a0a5b29445422f51d116b3a56a9a0f29435174461e4fc8fc452b49d1341c9d8bf83c5e32c5) (k 8 15 0x11931447c7f2ed298ca624a85ea57194843d91927e0f1762a644c92117a909229762c2c599765584ca1e4b83991ebf4aa8c4cadcbd12e9f1c48162c442ed151d4c51764fd8b090815554b4b6c245531638755592144d2b14762cc42fcd39890f92cd4b093549e63412634d84c2d7a2ba95a6a8baf44ad8a3ec865247d332ec949293db1444d7a94c1c94ace322ec2eda687c7d2b177134649593e9eaa690a7e8b88ba5240b4d0f8fa3217eb7a8a4fa3c8189b1622a1085b1d263aa520cb95a0f29628931fd0d09947a5286889a849543d02c518a87a4622a5))))))
(br 94
(br 133
(br 108
(k 6 10 0x834ac4a87ba5a5c8f24cc7094cc50d4aed623f31535159aa2221a835b84752998a755f434b745d26bf)
(br 132
(br 166 (k 6 11 0x4856130ab0b45492a252d0f4b5414a8ea34495ba953a290f52e6b312be4c4a2d85496165a2e48f585a65268313) (br 152 (k 8 15 0x1495cd53116a9a4d43112549955744ae5ea5a2745127516273533543412d6a0a22a3921498a0a2313644a4a834b48542485572d2962acb399a7320c9332ec65d424e8a9cab72f52ccdb992d29666cd541a1c3c8990e5b8a4a829aa748f4a4c7498c724cc62e6933591325263a4cb73d86322d0618e9320d4355afc56922348f2499a2514b94449a122ab2fa9aae48130855aa73526a39c6849a228f15a4a90a48d1465ae58a06b5ca8aa9cd6a2515955d447972c525462a8aa9c45125154b54ca9973254d652d3) (k 7 15 0x90cb50f17e96c944465aa5a6a69c4c4865a878a3a5e96126c1d2c284d12e4ada5b4c49afb0f4b64a4d541a1855c3c90cb4d3958445354bcb44bd2c4ad8a56ac34134e275b14232c94a5c32d2f2b50d8a25c34cbf43d2f2b26a55d0d726885f542285219aa5c813464b6924e9ca5a515410ab69d6e56c295315b69a1e5fcac9ce169e4b45065e5fcae9228294da6862432d43eee2965868269d6e2689)))
(br 104
(br 85 (k 8 17 0x7b4c51541c4851d3360ea6888d55952d5259886120541705118ace48fa0e59551275159ce6498a2a839071b47b56d4d456738909d83a9a98a2a2929a8fa0e1452d13a8adc54122b1198911536db6922a9891d24531263693cd24525253d9494962a2965f99b3928e1ae6a49d260e491155b8ba22a30a546d1c47911646adc98a06d20ba40c1c5a8d7315351529e926912234a3a408a6a3b7754ca9d2c2dd2a1a88a3aa2b61988692461a1a51d22240d865629aa9cc51d2463e890f6246628a87925e5fabc452456510288a1f154487b225153354eb9) (k 8 17 0x7b27d0707f1acc54c8af21d2a5b8495a4b90da992253abf09d5fa8450d72a9c3c06d2250f471d41458f51e72a0975354ea2212c5d4d5114c88f5089116c51c77358868f13a479ec489323a98c4295a4b57895a4b53090a6288a253256ae50d5b81cc7b4ecc48691e8923a2dd358691f154fb4c272b48b244a74b726289a0e9922aad69890a9689913530b244a748f508989129d0a144d4d0d5a84ea9697cc51554e1ebb13a07398d4d0749445d1fa591f97a744964227e968f1130d698d34690d1051d2365a26426b074542ccc6724c6921b5329d1224e9330d2dd7e93))
(br 92 (br 101 (k 6 13 0x5d2954798a22948a54d51190a5c27c774b91e8323444d394a4cd48414e5613a1d2ed3111b3a4266aad0f) (br 85 (k 7 11 0x419ec14c87a889a94cc4445a6a5a5c4bd174352569c54a88ba409222d2204cb7d1031d988a8d2cd312a8a94a6920642454a594834d0b2b263494351f88a244f83952c5d4b93147469a3a294d240c8452a2b2944984a188b4bc90a7298a22979699a2634347d0d4ce96a7) (br 105 (br 87 (k 6 15 0xf639906428ee216569723c950c69145c3d89921496891124891a28e6b4795c90a5e4892ac52628992a5fa529d) (k 8 20 0x16798a749513aa509629866958b67f1324291a1fc794a95a63122569ac3f8c6770a124495222993f8d67b090d3d13434733f89acc5294e9113580ecfe3093a7b17c73a980f9589090288d7cee1ec4e0774acfe530ee7b0f69d1ac661327f2b49d1f86b1fcc51214e68e9aab44088230a94c6970358955595aa63192b18d21cd92b18d53968a3a9445d4a7f23495244972844b9ac1ac5398aa22092250a757e87132448d64e89d144f614c6b4382995a3593b3510e4e4c6224f646d1d115fa2c898c688a529088b222632242a695a94fe3c92214d424c95c871ac9d5fa3c439064291621512469152252a4895a0fe42a24a54c889254ad264862649a4ac5291a4894256c7d0f4bcae22c852b49524499121529224ca52893089888628a64d624444e56b39459aa1aa9cc4a5a1e96ca53ab7)) (k 7 12 0x13157c318d23d96e895a444a526128e9a96e94a746b13a4394e419214bd3e21d1314a9ac842953589ce52922641931a9c452e1ecb7445292225b8f68910e9496e9d1ad7e4a51146cb492935a18a525c394d6264196e468258d73551cb716e7b5fd2c254e647d314189897e8715e870f)))) (br 136 (k 7 16 0x26a4aa2a246aaa121e4bda65fb14133af92254a1e87b38a99573311e94b4d7e28539264a913459194956694531d2997cc4879315f96b4f0d39097e978a9a6669afcb98bf69cbe63491871547954498cb542468bb31d6a22d2f31d7e515574bd6169c4c5f8a4da5552733125257b15a61319498e55afca2b361f1f0f25a91aa095baa8b555455afd5214a57952bf234bb2d5330d) (k 8 17 0x4950720e194a115398a9286a2696ab296089a5a0e875d996b513158d1fa592b9799b0f4b45acb7458d641afc8698e479066592d5250d282b2a572555844aac86a4abb5a8b7112ab5f8d31132d5053514ba39a64c56d1552622469528a99aa3c9aaaa27244a95474d51f610a499d69092512271713598a0e9369935a0a041e5264484c4a59c8a73ca4c89458a0a5a69262aaa2a891a7395d99a195652247554aac2250e4f8794e46929c89459965d89caa244afc3c8a2549132d505264b551179225519697e8b32cbb898989132d39b1c969415260e3365fb4d4195ca5422bc8b14a2ea6a24c751e4a92255634d4139a52a14884e489638a54d444a4d1640935948f64ad3139906a12d44a542bb14d4d66283a5694b4d3321))))))
(br 136
(br 108 (k 4 8 0x98a570f0b7ced178993e66c645ba2ebf) (br 137 (k 7 14 0xa2c64954349daa6978de49a1ab32944bd2d5092d5a92f69d6cbd8d6b5a760d72f4eda64ed5345ca5659761a295a84bf34eb6c50872dd76a70cb4ec6b4fa2e978e64196e12ecb56d2f2dd3b49849ced2b32d4e22f4111259a351d4ed2f5dccc539965d9219d96e9793b13b49cbd2e45d3b26ebb32d6a097bd8864bcb745b169356c52dcd7e4ec5b9665797352c5c9dae6aaab65dcbda71f) (k 8 20 0x93454bb176add253b0b39998b19153565219ba3223aab2ed192fe671f22a18a5dc66664cd3b2eea686973112ab166ddae6bb34468a6e5ca933b2a75b2eaaa96a1133b97868cbeb63aa2a1733b3f9e44bd35bd9355d90955868da4b0dce764256d4eeb7211ac2847720d263f8d6cd03d896891d43db16f60a15c4f6934beb6bf25e46a3aa9a6f338fb4c4ce92adaaa9da3212a6695390cdc2d361555979082850d49d859ad3049b36a690a2f3353d198fb2c5296a8489b9a7638a98a2acb52b68acbd7654cb332d210b9a25153165e42642d31a62255355afc34cbb3165e66c663f2b2562ed192332b06597f539ba77338fc9c9da5e22aa09fc94a5aa71664554eab47c2accd8fd4ca0cce566292b4c51924c68a571519a257535fc7cc56989890e8c8b395a672f23e4ccb395a5576262aaa929aced174ad970f)))
(br 148
(k 7 15 0x4ad3b262156d332d72849531f1a665c3c8c9722865fa6639a25151422757284ace5613799aa4a1425215d8849534b15284d64296ada3e8941d52849ac5ca2acd26e2256a83c859618a33542777045b5436913f1ed072cca54ea2a2a2a55151558491448af62ae450a66a58bbd4d5952e3f210eaa2a6a5c98b0969c5c28298d2c6b8c99aac97e52ccd2a2a0afc8d15a8cc3e2ed9)
(br 151
(k 8 18 0x344a948411a30a864c6a71f455a290a120b7a5a869dc7cc51ad72d323e5485caceb34fe3290ccc6994d455315cda22d76f31e32548d33458584cad270bb4ac8fa2b372934554da234d7254c4c1ada28ca424ad434eed244d25bb93750c5a96719a694a2cc435129c8895c8b98c94d9093bbb85593b4b50d3b0debb59b4c8c9a223268a25a65db0a4e5195269b2b0d35cda313242a58f85dc4d2b2e521ad82ad6669b4513434a913ab909d2e566276265dc666627ed32955b4cd2b29a52aed8a242d3565394cd2b12b4ce7262ab290ae62b17)
(br 154 (k 6 16 0x4e4990bbbba7e839398a91f2ac999a655a4d47175565134860ea69d54e51f1ac5d48566bb1419c8b2484d3158bb45312a469a269999634d1332d314e94eb9059c5d315dc245fa2ed9) (br 157 (k 8 17 0xcd06692abac7da65dace93a56838c7aecb72329389b444b996455472968999b1f315a655ae44ce32a94845f6c256aca62a8e99a2a34ca4aacc74de3e928b31433351c50c7c2ed422860ec58c85d93e19d0c8cccc46a4c4dd194ae9a156cd4862a4967ed313a95a2a5dacc24e66ad98a8f91f9bc4da22d4ab1965da271954846512242d3464c73fc7c90c548ca6e1bcaf1fc8769a1ec55cc5c31e3a1265999b1d87a6e4751a2cd2ed9) (br 139 (br 108 (k 5 12 0xa59e5673341175315a9323ab3a5b36bdad647d33adafc8ca34a59168c8f70f) (br 138 (k 5 12 0x4acb18d63d906499665dab62ee66d11763dab7410a1a85a721) (br 98 (k 7 18 0x296c1af6b5abe4b5fd275bd1f083a7e4c95a4fb4521424b9a5b4c20ed15acb9425a645d4c8f906465092a4b9458d32dd0d5b1a635ab73313e52cac4c95a4854254a1287849ecb1350d2b41e32bb1215288744c9548542a09522861244c54626c8d3559485078ca1ecb) (br 93 (k 7 17 0x20e692cb39264a48ba44cf68929243469a5b132929ccad120d290a255bb491356d2b3d859d4b9ca1b3347d5b50d2b44d218392b4cc699265096b1348566d12a42555b95a26345494369a12ad3141596264aa850f598ab83c2441da659a86958acc1e6650d33908beab249acc5649383cce2719) (k 8 18 0x17744d0720ead93986a26d12a4598cb9fc644fd072947b698a9659092a4d189840a5b092a4a110e5f99b1919655a1254eb2c48d356d13bb8d2212d356d133dc84205a689b45122ee3d8d25557232d532108969a570907b49b44c232c5588d24d1da5849d2ec6d31a65ac4c69cacd61a695a5b092a499a571910969a27213ac7c52909344b95989399842519458c4aca8ed2d9b212a2d4cf635c7d6b699072948cace567f0a0acd2b0bf1e5669fa866632d13059c64d665ccd72465521a6ab56c2cc83a3286aae66ad9ac2ae967b1672b0a8d2d66ad8f695c4da24652d44c4a9972b84a744e49ba5a9fc649ba5b09a5a42a190946656464b94dd2b998b94859747))))) (k 7 16 0x68a125cb4c32d2ba3aed1515d4fd8355aa617e84a3266b06a5909a9aae565d82ae56a1d1c24da22e55684d4da62e4a965c7c54e6665c3c689525ca2a1334555f9b93fa2b452122a8f98ab92a56e344b947ea7130b95156e21ccda3a1e1165bd4d7ed9))))))))
(br 91 (br 133 (k 8 20 0x14143c55926a91292fd130911f4c5a64561e4ad3d16a5fc4d251a65aa5a5fcc6a612a891ed5b4544cc9334d2a568bfacf1d446fab79552d4891d55d5fd775bd67a9cc4b4a2a98b173d12a2651147512095a6ab6d31ccf622d2b2975398c7c4766236a2b25558888bf56cab4ca2427d6a489ec96cc51586b4408544a64a7698d32a54b29d5645e1e06d4c94e12a2a90ab2a6511448f6d30a2448f70f0891ac834c8f6bf2623087d44aad1568ae468886a531113248b45092757e4ac832a6d124e1e23ad15ab144cd15129584b9a5cc41734b98a729ac7c98a3e5cb352b878d1262959128b4548324d6745d7ed9) (br 142 (k 6 14 0x5d89969a5689b4487aa4a5054932b31ec891123daec89cfd1568c5c454d343d1368932b51a68991f257152762eb90b551481889725db14504d18c97e2e55343e22d9) (br 148 (k 5 7 0x55a9699889454ab95c5c4262e8fa76c521e31632297371ed1f4662ed9) (br 108 (k 5 7 0x89a56bf14b3366e2651116d7f17276a993e3da840f33b17f2b26e2319) (k 8 18 0x1094540ca8d5984d49959ccc264da3db4d2612132a1a55d34815051210235d34a6851eb68d20569a0a2423481a6ab66d5d83aa73358ab44a51332653b44c8d255262648d2550f53a2a47c28d2147d4246aec8a8851a4810ca3a94e998f899468539331f4559ad322a204bb11259a650a4699b0f08d8f8bb47e5695095a64a12554e28519234955d89ba84bf8fc4da2277334ac95aacbb5491552c4425e87cad53176a9a673b0434814494ea3234a18fb4c1135b146329033b4cd76222a0a25a69f85dc45358ac5c9aa7e2ec9bc7e231368ad4455a2444a5598ab085265a689c4488a048d11acd4493d46446c7cab09969a32cd11a66c3d4e4eae422d3221ad125451a846f146bf20c8b8894a090a851943d021a295c4d0f22ce686c445aa1e8b8be9929576c5))))) (br 92 (k 7 13 0x83c7caf0af408da568812260e2244a9369a8ac7451c811969a17f071ac5f29e6a8d0e69a8aa09a9aa54ad459222046f1ad714745512ac7902654d55e9909ad365643e3e21e99a5662254694f62b1111a3450d45da65f8d145e1ea588b27d4e10a65943314550730b34a5) (br 90 (k 6 12 0x204a906919aac8ea44abc34a1f1f408750d63a93b071ec40a2493aa74d4563a296544614a99b072251a47c41d6c549023a840a552f4f513310894e4cd98a929ec5622d1) (k 8 17 0x17e9511f4aa647d4349494143e22a926292c242951549a8425b4d8f94d4d6569284ad044cab32d030c748dbe91db0a1b4b4860e23a2228fd4d329519454a224093239a1b3549443d2a7598a2a26a2a52a4ea6447c75116931e52a548934ec74448d28f9421e509225268d049a673147d2a3e8833da2b115f84d6824465a9525a7d1524d424e9aaca6a95275320ea93a2a95274a9a663a1ed1588afd5e282969412232d398448db314944c8ea40c1d1549a545350739833c1d268d0a0a048d50840c1d31455269d6387b4550711523526bf2aa4a89527da61ee8241d5250abd9ad110712a2724ca560e43aec83b3463d6c334c78e9b51568a5284912ad)))))))))
(br 112
(br 108
(br 134 (br 136 (k 7 16 0x1464d94e952644a867a5552c909b28cb94ab046099426d2a609b42a4b94a8ca7d046a7ca3635355c9d4bb12a5c9a6679825da149fa9e47926378f60b9b3cfc7f1be463067624c8f25c4532cbb6793ead0438f73f131486ead09068f5388d1ed5a5484aa8b594d49acf4aa90b214faf41fc5f9da8e378952b2a7a8e460951dd4689cfd7f53c6f619594853ec5) (k 8 18 0x9ed5451b1460a6230d2e378c33d90e2559ecb2922b29ecfea628cb10bdba88a2a8cad2b0aaaa1e8e2ea752ea38a555527ac5618a3a56955559f0720e518a713e67ab456af41651ab14a89f51cc362d3490a7a4a9622b221e7a58cfc5f1bc2ed4d29e7eabb3d5f658afb2d461627f2b6a49734f33e0e26d2128c9f99e536a29512a8527e37b1583231926296267895302c55544f513aa8b1555134298b6129298955316c36b608cf1361ed4e5c962918b167b04a3ab817254ca462d454d51549baab2951866295a5c8c560a8c60ab641a933d52c5d50a3a88d4aac60f3b153315850ee965885448b5692a62cf4afa1e54d2d1356456a337f14d3149d465239fa2687a6f751469e98aacd8428e4687a4f5765cd41933f61a4eab84fcfd4da399e56d370ee61996518f73f1863d98d51e7e7f17c6f1877f33e471b)) (br 98 (k 7 15 0x9d5153790a2683cf5390cb29e7a5157f90c8d47091d4e7a31e91cf64317272a6a3613aa6a8d3d2b51b8ccd41654951891c1d279089b1bc9f4fd619e8a344d1b26e87c866b2908d2c92a9089fabe4fe3427e6eb694e41a6ca2a6e6f13e1e96a51d867a28a4dd36c6ac33daa85aa552106d2d536c6ac33da689fa9f3d2ab212bf139ac440959eca49bd4d3e4458627b29a3888b0d4724e6a27ea7d164709) (k 8 14 0x9ea67434e4ab972bca7a9bc6c568678ed438dc648da732927a8c95aa1c2433cc389a9aba9555364218645a55199ec445364222690c66362b495848afc4caaa9b218890755d1b53455d82a6ced2314a4489f26cb54a899a349f56c4488cd48da0e5555a514ad88cc483a9a8d9074df2213e5aa6a4da5420b04a2cc4ad88ca45345296ac1444adb68a6a236d2fa260c147b3e4fa0d332b54f1915147929505354f8c1a382facea8a551961c267abd)))
(br 105
(br 134
(br 133 (br 150 (k 6 13 0x17e57a9412e53cbc8f2bc9f52a62cb2ee55eb698ab4aba5eb28a5a932f24eb2d8458acb575292f55e8ac11315cb32c4931ac8bf1dd31a4c948995e9e860d14a2cf53b4ce5e4f45ec851321eaf11) (k 8 17 0x24eabc1d112ae48a9ab49691930720483a76675d107aed2c52aea92885b49494aeae1968897a2fecac68bf596d2a521497aae9510a4add4a9aaea6c9666c112263eae41ed2534cb55d07555252aa81446675120e65a5e182b4cbd5f4de226494929a65a4a32e5fa115554a6232ed25cdac619765c95b5909360a4ac993d1492854992ad20ecb07324aa949996c14a8c118248ab4ca51460996126c932d5a5c93e5796295494da14b254a922e0e4492ead3a858c9475254fa0fe47a9a9289783a4c95aa64fabc31aa64fb2c2a569556ba55d2e5dc454a1932f25e88e355722260a0f7729a97a4b4b126b15e8c95345e95e56cbc53c7f23d262a4935455e61c1c58b2d3b21)) (br 153 (br 151 (k 7 15 0x17a56adcc94445ea2296952a5136578bd325354f827a2ca6a0e5310c5b0a541d16218a66f2a66b2bc41d1635a8d6e2e4c92f45b93e4baa50e9d0cbb389e3184ab053e224952b4a55b90ea70961963312d162788b20ca73180cf436956d35b3854a149d32d0e03345b36bd89631aa6a52a629cc75b534c15baec4252a56816aa4c148418eee9fcb49b5289fcb66ab1) (k 8 15 0x14d4951126ad3d5c6fc7e2fd5d2154b2bc1c3fa7ecb22215f2510b11518a64d44448ba9cfc88cdd968da7c57eaebf8ae15e0e6592554ccb46d3f830ab842abd0f2fe0e65a4ea77720e69eae3389b8fd3e6306783a224fc7f6593e871bc8ea0ea0a2252852ac4bb29cc62ce8552c87aa4bb4995720eaf67cbf27d3714d94a5a8da3b4f12d5897f0fa993517f5741d4f49f3643d0729a6584f49e0e92ca48394b354470617ac14c4a699692ca4abd04a694b35446beb70fe8794f2270fdb89e55d0fa9977b39575de7e146339975f5dc662dc22d6f4d4fc9621e9fa4c7e43c51cfcae49d0f2ef3f3184993a8b13c6359cde2df4d05f22d962987f2c53551cfca6d3d3f3b)) (br 148 (br 132 (k 6 10 0x83a4a954dc27cb75cd5aaf13744d3e9796e3ab2d2d083dd4ea5d4932c52a32d079aa4abd10f5ea5a8d) (k 8 17 0x32d6341d1115a15b2f38b1243eea556c253ca4c9e0e0874ac3e9a88a4b5d0a95294d4aa4a2776f2eeea24ccbb48a56156510f68d2a369477517ab29a365da64e294951b569aeb04585965260ea695b53d774dd532e6a497ac345d3b87d44658a914636b065e2769b4b16153507ae96153507a8969608aea7465aa454976c187cfc959465baa661837a7e3d93eaf14a4ab4b3b0aa4e94b49eaabd97832aaa5e92a56cbd9654ca6a7ea498329e772fba92b49c61cfc274b15e8959bd5e65cbe0e12e54976a514a5daf623211359f94a4b832a25652b6469b4aca5d3f0da5dd692d385ce8b4c9c972ec51aa46db085daa7121b55aa5978b59bc5d5f41acc34eadc22c971b4a927cbb2c4a79788b2f46d16ca9b0a9416253cbd4a456091327b2f4ec4bd3b52aeb3f4d6232d)) (br 158 (k 8 18 0x14a3da63174753b55c538cb4eeba32ca74ee8b2f25f075344a95f514bf9d832d862e2c45db2e5ec11492bd962a56956c53c6417653b059d5854aa2d24a294f59979894c51956676152b4ab245e92a5a08a95651988cb42c4a732e7649d1329f3b4fe9a276a9d5e8283a232108bcb5215292a9a85baa64393e61a825162ea916e6595ec916e97a2e794642b76955d528ccd53a45cfe2dcc315f2f293172a33544512484752b288a3b450de43a2ea5169244a554cd5771b09acbc96b0c4aa5ab758832ac52632cc12357709) (k 8 16 0x56d314fe6b6b5dc24e95c1d314fe6b5f27c43d2b4b66b5317d6449d9ad344d49f8da26959355364f1d26292a56a0a6aa59358395946e7e939253053596c5c9892e608913069aa5a7e96a433b135475116190e29a88a24c126b315b892cc4890932dd625fa26c18b817ab732d1197a2d3f04f59c37a2c571163397e0c25ca711653ade5e631961972f3192f4270687326b3a7e25b8f1dd675bdac24296cbd0f4dd6f5324e9325e8991b9fa8a90a1293b0eb6bb)))))
(br 142
(br 94 (k 8 17 0x9534519304a6ac2a18958d99643c459872783a624852e24287a55196084b983452424261e9549a4a0a949d614ec1c97304eb292624b98225cc1498eb3319625d319293d888a91ad82424794c4a913ec1268932b911309255a44793e5496ac13a92d484c14e94b31e2bd9288c860f0b0cb41e1635818d2b9793e8bc6cb90ca43d2a92ca4de998214f698b2c4ab052521e5cc1d2612a5493a4693649b0456982974c48dc1e8e49498a14ad32d074ce6ab11523ca321245a93a7928b192a4a28b52151198da42a4795252998d6cda49485243312f84858685a3d2e25c61a2e85926ad22690962569263c9c582bb) (br 90 (k 7 18 0x49d394840d63f8922bab6b7127ada0f351763627c952a283b453a9b84ab05074c68eb105bb45624852ba688babe0e5252d60895abd0f5254b4ee632909d98983330da53557445253d92145d824860f0b24227c9560a9c45d0f52d394b53348662484c3ad8b730cbebb) (br 74 (k 7 16 0x1552e4815164241e2e68c2c20f214ad17498c125cea4ad173fca44b8da42982b1087a2e9332c856092ea70cb85a2e4c44accb2bd2f49e52524cb2be7b0744c29e478fe9325caf83996a6c2e42344a34d5170c132e162776d5e653219c9392a4508c3549923ccf42867b4707f5099657ca636534c12a490a628b9a3291a35b29d0b87897c84d14d6669d) (k 8 20 0x90a74569c4792425d30a9e9174855a6d13a84a8a15ab4b0aa6a0f6520ea2b44a2cf49ba37319092141e2e25b3141e5665083c5c3d92e60a2c810972aaa52b56a3213a556897213d4c64287a130709f3453a7b2429732d5427d5a3d82767b1b0ad5da7b21988ad4644ea1236952b183cd5251a29a88f32cad4b890a13292c490c2e0e2e53d13e4b51b8b952223554f642ad609d456a928c9a212ed141ca94ad1732845952bab047b12685c1cea1ec4f5474ec1e6a929f483962152b12ed339a858ab498a0f4b4be563045f1b50b1ed078ba143050727656275a221658ab49ca5b3141e2e8d))))
(br 146 (k 8 20 0xe647973211822f92198a0f17051a4ca72ed5aa91625387a2c4a756a7c85a528d851a4cb1548871bc7b4a4b724d162321ed5ab124d3e6d1264b4b10f46d1dc4f89345ab4a9608be42cf64b85c93f214d456aa6b642cb1839d45485496ab923d161ec974f9f42c50b4f933424b154a2e8515a15a36cae124253e8ba3415ab125ca79a8ad9588d972b125f330aba76ada291e15ead1f5730b90a5442cbb54a6a8b92d4f888cf45da1f3726642d2a58ae432caf2a48b27e168f46e424fd2f27d351728dc8494c5e32a51372e6229a895c252d43c84d4d612424267a486a3450c14ae13372e45c98423d37608c1947516a6a4c2521ada0e7585883a2e934653f0c12a5270f46e524cd2d28a5a91b96c642bc9b3991e9ba372110b24cb760c25762365cc843066e5765251cc18dc2562bd) (br 94 (br 154 (k 8 17 0x51432d6294cb5795950f25a21cbfa296b334f499a5225220e894a55264cf5795b4b927a5ccc6ea2ea89a52893456d554b9464924f48dada689732920e89abf33a6845e0e87a26a6a37292c4a6a32989123a92e52aed5b21089254a119644ab465a367512b6d9488c95b1b13d54c9f8d9ec46d5b2925297c1ccb58843a3c932b4cb2dd77090612b93e2bb5b51d332942e6429e97e930f6619ac549d6522364ad179ba8b2f068a632f15d0e9090f49d4c56b0d7711) (br 162 (k 6 12 0x11150445d1b41e4293868adb119688da9a2a9832d2d63225e95cf6132923241d1190a669392f4465b0b27a22285cf6424f5418c89756d4d27aa4a32c184aec909174ed0b3444fd96a4983199ea5e9d) (k 8 16 0xc12d4195825296b1b4cc589722b67a4fe6624cbb1222da2687a675518365182b59489fca49fccd3d9d8b296b2951e2e1691954aa3cbe172d11b97a829da268ca2e859132165b89d2c62f071174aea69dd0c24e4ba5432d126519685962ad83ca5371295b98660cbb2c62f1b9e8a55549b544b52169d893c1d1394a373da6c844842a54b2d21f855344865aa894d87d54b5949214cc4296a15d4b2d5d8a9ac29b899cbd379492f485732d85c44c294747a52292a9a524450b9092a12b5332dd67a42cbb5a8a9cf45ad8442d299eb0485b2839b0507162950c19ed9454e1658a8eb2a16ba614b5595290b124d2a2c4bb5acf69b09))) (k 8 15 0x4f9771b4e4a727e83ccc4ee7a9993b9494e5dc845aa1695897997298b92924d0b68829d5b3542d2b0cb56a7297c5c1ed3125d5ad14e85aa5685a7c56a73171292e56249857a8d1b4eb454a5342dc93b2994228ab4522e8ccd453a16b512f50d1b569d4556a2999179ea167d0b73a917aa97d2de8a45d199a8b7233355aa7442d5a2b53e8b90b2b5a254a96432d13129576153291824b93ea7093548b745aed0b0da4b8f685b4429a6d17d763054eb5043a9d0b2253e2169993ead4f6424a4bb8b9a254a965b112369ba525397629d194cc4fc849aaa4d14acb5152852365b09)))))
(br 132
(br 90
(br 109 (k 0 0 0x0) (br 94 (k 8 17 0x236659aab246e463dc9448e4aa134491a92d52464b84a9a250a5c8d9826ac9d63470c34b849cbb2f3d8978387d609272bc4bcf69713ec12dd4f3d1569186aaad3d4b942246d541cc158ccc1e4a9152b1bc8fa4952b354b72c91126cb7304c8af260ac52a29d42494594aca1b0907355a3290b5902a3a5c4b962b5a8f4d48e4a2852d3453d889494acd16a840892a4e759e99443d4e5892e7d29258a55830b20e608d541da225e46e468f41cb75084ba6a8ea3c99a4661c1cb708122cb79eb052a9d1196aa2231986428cf8cf2f4fc2ac9d68a325097c51918651f51134448d1355906162a1465868f1a23eb552ebb) (br 104 (br 133 (k 5 8 0xbf6a91ecf2226aa1e7b11d3152d5daae57a4f23) (k 8 18 0xa39f45d0a1a3a671d28eb2a6625c731ed0ad516e2de8f2d26a5bcf42224295b530af55cbd474b888a37535ad470ad55a372f9f88895eab46e0e5f5952344cd2e9ca4f1d55493cd493a8f2d91b1423ac557aca51d2f2dc5bac65a2de9ccb53527e95cf6232915e9e9aa4293d96893aac7326a445498ea7b1b628355632d13996a6a9ec46526b23a46a7a25e7b21d0748cb7629d44f89ea5a8eb14f65b9fc8ea6a96a4625aa31cc4e5472325d0e15a51abd2d4f827a1f5720e20546af15f2d55a74429524b84bc6d0f3192d354b79987118cd62148f20e88a6eb19ece646d0f89a460854446b21d2ed541cb723d060f627897ab9dc5bcb44b91f1116eaf55b3c23d562748f15a5b91f2d16e4591ea115a96a1447c459e2151110a5091e8da22cf08d1f622ab4b82769a8ea8a62a6a516ff4923aa6c4497a8e93cb646bb)) (br 84 (k 6 15 0x12d4d41dc7f1d44d1650b29eae4fd2396c94322aa9f4521866aa3acf2eec226c4422d9e428cf5ba0f491111dd1b27d9e25258622cf5dab422d9e2dd7685a8423c855894e95) (br 144 (k 8 13 0x14d51442eae88a9aa2d54889f433cab42d5eb28bb889910bb88ea4593ecf4858b23897667d24b297642c642ae2ed2c7d9aaaa4e848abd115695512aaf5245dc44aaa22a49dca4a229f8e8af27d49182489325dc467ac50b74bcfaa6895206ae2a6558d35785867ab59d5f54d4f453565a9a670b5793da489f5f59d19e62a16c092e5dcf49eaa34d88c94316165d93a43afa9a93512ebb5596e4f549165a996ea6a6b19678a998685a672f4a44f482d48e31125e8ccd4b74fa472d) (br 149 (k 8 17 0x49cbb10b4453e6199e27aaa9ab114b67e83d2430507a4b0a45216679293552d9fa0e5918a5884f4bf45cccc367cd430a8b679494d6d2293114a67e6309f2dd8a4e9620ab92957444a138b14b183897b15292c67e18c45cccc3679b4558fe5da16176530cd9e4cc571ad291d47f2750b33d3e7708b5393a0c68b30d9e19e5dc967e83a052311d2b50a8895e10a57a2250b147f147398fe57ac60e495294467e4fe4695) (k 8 19 0x129969ab595f4508a349e5a94d1c15f2567a524ea043155ec915aaaa9a122c59e86d26771969aa1fd4f110b7664ab4a5622d6c0aab1d4f58a284af2b53a41d4d1463a9443e96235861b14ea970ad628ea2bcd67b039a365bb14f67f12e515292ae662863657b3c968ad57a74a74f89fa0e2d6c0c752ac509562cf455ccc96ca49695ecf2c87b095c0a72c548c8db3cc6057ad90726d2ac514b8da4e2c52f474f48d84fb15566a8af331ac4f5338da6ea291e6a9fc15cb74458a7522296ca4578c5969429d1114ba668d95ecf36862d6d47236a2ccd3d24f2908ea6695588869712a6b13e7f18a7516e6492e2453e9d2369995ecf3b853cf5334a45090a57b3d025d846d3e2189f83b147b03d88a4c9424ea7d8a9713e3196e6b1d47f29c57a968d8d65fb0641ac6cf2ed1735)))))))
(br 96
(br 134 (br 145 (k 7 15 0xa346d2724e9327414690a4c7fbc8bf3085fa4d122be7f4bcaf2f66f2dd624eccc9296251a425f94925e92a26a2af52da3aec49c833b9272ecb718e664ab14aba3631436ac66624d7e90a26cf15e4ccbb535274fd965ea5b2915531562c8a269096144e4a28f0765ecf5b) (k 8 16 0x27b1d32e898c65dccc8eab6134b7506675f26e3167a16e4fac49eafd13a0b3c5055f4fe7a1274167b0c95a1e9ba6616e64ccc62b0aaacf6835326e92a7e9386496f2152d13157a996e67c766613346e3a951967b4d16f8d9075851b29cbd95a7a9b90724e92a7b650b6a4abf23d263793d67d5c92a6f4927a58af63a96d1c0da54dcdaa4e95a24f075352a41d6162a4a534b5d958558489962d54957a28d531bc0cd0f4aa4ac333d964cc499935324a5eadccf578baaaa89105c16a489d84cb96ca41766793a8d1446ab1f69465025144eca4c521e8db3c6188367aeca3b59250b16a93a4a98a92d258f2937327ea5a4e2766651cb446d7b4fd33b3a4a458ae29cb14faf557a38bb28cc318aa2a4a2a8c5428fa5e92a8325218a5da2c9f999333189bb99866f18a67962bf5b889af4af0bdb2a8a9d33d932f)) (br 98 (k 7 17 0xa4d1c94a4c61555969499ec443554529d3719429d175d614620a345b55534dd1b25e9da4851a2c8a236bf194b228c5194e8b3191122cda0e64ed2471237253bcac8888e91ad54f4494e73754c266af39a232946c9d95a5449a5e6782da756e24a935644eadd114f84f9cd1b4dcb22365192eaea7cc64bd2910b1148cda24a888de4ea7c932dd233b8634a485a233d555454952b21) (br 106 (k 6 13 0x8d11b2526694d542f64a6513e4ad254a9c44cd2942d2a5e9f48886765a8eb0a28d33aaaa45491a85a549f28a46a5abda48351f585b0a2427d2d95899cbc5d44cb125f6522695c2d7b19) (k 8 14 0x85242a4a556d584243a9644cb5252a44cf51912a217572671192897a22abc95559e957a28b4a55a551448d96b9aae88d556d14585a7aa69622c65f2590861926a922c9794e58a7c55623219fab485a8e8c826711505299fa7c4f68aaa9554f6421d4654f52192aa4a29554f70a17e58c2d23929172b56cb4b083a96294ac3759690b51c99c76324868a26e2d30bc2cb545a492917699d4c3ec84a3a5e88d2423481448b2484ca54c2dd75218c8ab65192469124a51b4ad21328aa8cd167a24e95c2c486ae9fa66217374a46793893578324eab3a74af2c63615f0b1ec934584e9265391e8b46caf5bcf4324a0992750cc8b9eab52a4bd1d12a21f5390a2635c2ca5a7e93a374726e90a268dccc4f55a3ea26908c913e8d4aa4ca29232dcd6908b746e26bb15a4a92332923be88d1952d9ba36b111312295bcb52b0ca64abd))))
(br 93
(br 103
(k 8 16 0x23d532508f2c49b42c6cd126490a564d48f1965a1cc8f4b5119292d32caf868cb4450d4088990b2d435a2ad1a290a563b88dac4264ad97996a915a46a044ca2c8db461a1630d273354ac97a9b2112154a2cd18ea7426c44e5a49aac44cee429269d09d9690ab11136344d2c49d96ab5116885d4994cedab0975aacb565444cb13744da265a2423a5b2ac8dbdb1aa2922998b349222a4c955231a4761e5249332e66a92641de5a65ab61ad5)
(br 75
(k 8 22 0x2ac932649d10e6592624e8e1bc5693a57aac519969318a47b0cef0d20422690aac912c4eeb0a324d89b4089ba272f14d6b26e8994f430914365b255686f22692ab636156c549411a612455650ab481888248b6ad33827485a4ab69b90653a1a8ca247d2b45cc8308e662da8a4111248a1c2ad5320c8797a966b232928c54e9e44495d2152da4ada8ca4a56ac5aa21cc1a2691ad6439266f65887a4209aad2f44c15e4355c8c8312287a42c31166f47af424649ac42fd533198643a6c0d72f21d7a5890f3b926ab6a8bd204852bca1888bd2447d2344d5115ea1a6ab0c918e2459bd1e0ab62a3446c750d518918a66f222872ac931268895e7124649c4d5ad1)
(br 145
(br 94 (k 8 17 0x2c52129eaf8a197a7f9904e9379f19d2797891279479f984472bc6a90a2b6419966b10665a165e2b48532d621ad0e4fe2625f0d2b4d122665b153546642891a30dc852d858a15a399899cbe8a5153531642191624fcaf2d8af58d3fa292f57d6349d3f908b3cbd3f2be662724e9f95f4dd5160d4742ef60c5a3aa285cbc8eac6d24bcb19994931535466423505065e6123cafa8925356b6232b9cbcaf99b0e4954557d3311e4f61e8e2bc8f9392948443926509573311f479f97c67d274fc2756e8da22429973323699d6c9a942a6d44a2c2e5e32cb74464232c24956998894b522d55892d4862651) (k 7 15 0x32e1a2ab0d58942475a29d494524cb24cee2242d94699a8b49234a4a44a29232d445a223aa2a564d5558508d51a8a99922d1164650ee9692665c352554b544853f4d4d515f2526a35548af24b2d32e1a474472bda2ad25a92926578936588d27446aac5ba4cad23a56a849ca5e5b95b2d23b112bda2c5))
(br 166 (k 6 13 0x21c9347a2265af45e92968b542748d6a84189a89b44ad25a8e92d46d6943d339ad2451513a3c641966b3d5e8ad9085b8ab26ca76a95abd1dc56a4c6a8d55e93b4916e49abe1a89) (br 159 (k 8 19 0x58902539323453a194cb29d52d51a2c51354a64a8889121c6330c936a996bd2362a71b2a76b50c2fdab1155947318d9b26335ad5350ca9c4ca32a721226354992f8e253902ab1aa4b06b4398e5e1a294b54c518a4ca928dc3586197354454749a242f4be63c94ddc6315c87a9abe4a5864e68e242bd888a31538994654e42890e2538bec312c6315c629131c4a744aae5e350892534315d1b18c87a988946e8e1e45b1aa4485f39b261025fa1946ab05f2155651aa663978a9cbd9346cb2c446a942628d55e97d86432366589aa8ccb6291b28c9332e1a5ad531434ce5e519478997eab15c4bea66325e40a5288b0daa51) (br 187 (k 6 13 0x2224469256ac25d4ad9eaf45ea049e903210c51f65a9e93a2232d4f57ad114e2b4992be5e2bd131de370d040aac335ac87ade630514349e87a1e5e2aebe50ea64bd87a39474996f61d875b) (br 194 (k 7 17 0x4dccb4ad8a42c872c52da495a8c9752b67abd27a4e9aad118a5895a40c84979ab0d0418ee27aac270fd6b2e6518cc68a1a8992cb99466309ea5a1e8797935146d14856721ebe26e4b61ea2aaea649854f3eb7a972f23d871fd2725e9bd7d875b) (br 201 (k 6 14 0x4769250a5a56a32b0899cbe1a5d56132cad9eaf496aaa9ea1ad11aa810714850b97a2c5648125a9ec465eb589ecbd5f53d37a995357c6aa7b2f439375ad262a6a5adeb3cbd875b) (br 208 (k 6 11 0x5d63a9aa1688af45653d5ea049e9032125aa293a4457a9eb442b63a948ad97c344b5454d5aa9e91b444856295a2b64211eab24cc332d7a4d42d90a57cbe1b5b) (k 8 21 0x29c12d2e88227cbc35a1cb1a495a21e42cd57d5955d42d456743565ecec74ad8c9455752db08ad9eaf45853d5ea048ca92aaa7a40c841947d96a7a4e895911a4cd52d4f57ad117ea793d4dd1313b499792fce8b9a272f30efe4bec21ded62f4af8dc341cc9613a8b13db7198835ced628c656648f354911496aa7a5691ebd2a42b65f212d62165e57c355617a6a95a86cbc29e5eb7a6ea7d4c67d2797d1cc657c89d1c46c5127a962f61f2f4394323ca332d26146484bd4f50dcf8a7b7a9693cbc50cef5f0d53ba3c7f61d6c4bd1b2929ea1a770755308f5581d43a165b93d2b5e911908bd4f52143516354b728d1b42d11688d5409134cc56a8a1a25eb14ad888776aaac13e5e65a1c49ceec324eb7af))))))))))
(br 81 (k 8 17 0xb70cb25c8956ca4435252b4d19496ed510d4f4ad619925ba9c27e24e464bb452532daa3eac4db0c9224a13453a4aa4a1a32f0ab9aa228914e46806e5f5b1ac42ccd7755cfc35a67071563072f1ac2f1fcf64d51144a0e9f09fad89f9f85e1566b4fc752352a3fdac9ca82889123da0e9325a8e93a86a224be0eb71675eda29fa5656d333b899a56ab1d48d256934ac8d8a11ac51929d29c930da3d91246a7d5aaf) (br 78 (k 8 18 0x24c9f42cc32dc2866ac284b91250ab4994e67a12ead1f489aaac222561266922b5a26dc744bc9f43d292555620f3d4a485618851f4c312f48596ad679a213e49a46cb0ca9958847895559864fb2c13533651329364845ccd1324cab12661c1c8924e97a37235bc3432a1a516c2517126d88936d0abd266679965b8c32c4b74a8cb568c309358aacad68b544f9265b9a20a99e963354ac2dcc956c8448d6e9515a8391e5892ad1123659a25bb6e3a1564ccb120d9f3519f8f090b3ce63790633e664f8654d556c9266949624ce5f2319e9309b214892ae6691926b716e68b6c5b9b6958688d2ac6f2dd2324c48cf64192141d5649b44658f6a18e61ad06498b72b67a24c3315a6b90a7c55a0e91a16379235b926956287b36c9187348cf647c6c0f777a993e0f655d0c834ce5e4ce47070c52151210d2324d2a6dadd7aaf) (br 87 (br 98 (k 8 19 0x13719642abeab12f0b2dc2ba3614f8da1e6b4fc571fc97aeea7aae526564d45d9fa1ecfa994c29e5e6893eb58d14ae162ac215561b0bc571acabe5ca71fc4b87f3da7c649162b53e68b3d0ba98a710a65aac6f1a2cf42ee67319622c6610b533993620e219c49784e4fa14214954fb2c9793f831937755883a6e9f26a64b272f1575b25865cfcadaf92f3789f214ab32c8b67a1626c198a6ab33d6f3305d4e492a426b2fd5a10a35923212fc958886897a17c274593e4ad4c4fb3e0e1272161a55c1ccf5ba4c688ee1564853724adc90b2c87a3639c451226635a7d0b24d2e434d115686add1167a0c3ba7e94849c345bc752d44449ab5a24fd1149c246b699c6d070653d926ad2dd7a41cb732d2b23) (k 8 15 0x49b24db2fc20d2367952499b6b116e48c6d29d969534453a46859b625c9536c8f12e6dd6c94cfc6da5299c8c12b85a14ca869b67b9283d994d12542570b3291268a1622106b11bc9f12958c8d338d824ea64fa5e91ca44993e97963338390748c4aa4b2924687b6d6ebd04b91b531749548cb7324bf4989f0d697a424aa46bd324bf3452b8589342c359ec3db254e04f90ac925c8d39d4d8326a68a5e27cd139a964953590ccc4d90d4d52d908e635c8c13ce67b06b9e83491aa9204d12ea4d9ead)) (k 8 18 0x23644a0ec310a3f91e8391294afcc90a9a46cb344c32dd263249721e44cfe4951b47497c352e126974f96ecb21a32d114363621e1ec31254463699865878e64ba6d9e22454d964352d87b3c679269753892c84d185ab436a164b91210a4991e48d965b92eb129c25d972986a54db236879b623ca2974baa8b895846d8a747c951b11f11216ad4b854d4127d4799a4c6590a5692ea72c442b6e7e17e4095b254446591e970db9ac9c495631b91827e66932c60ebd0ad4990f2467f61848c354510e3ca26935e89348d6e30cad18649a5c97a6723246cb2dd4e41d23524838da9522424d2e4cd1b43d564db446a4caa48868da9749d1b43d12bd21eb75892b15abd346164bc21c9b8d889ab4cb29e1e4bb0c9293389aac46e1a68a4a24d5ab709a329a292ac59ed5)))))))
(br 135
(br 96
(br 134 (br 153 (k 7 16 0x52d4d17f41c6717eb73252d949072dcc7532825e8bda9b0665c74dbae2d1af6a0a5612b652c6a75f2966f0bbd84cb2ef4d41c3320e4b296baa26574596141d4da9a7e2a46125d6f49cc637cec4b9625fa265f46f2dcc9a08af32e3a2c5139db3c4aa265f94d22658a754a29766274d1af6b38c6a537846d99d9b36c1973206768b28abae8cc1dec939763baf6631525dd4d6e274cf19ecb28d932f) (br 148 (k 8 16 0x31458525a585eb0ca3979252e74d5b70652d2758e262c4a5a545b902a3126bf44ea3a51468986f4fe5e29481254bda59549f9259ba62495511a69241d134be762c68324e930c2a3579b43298a4aa74a7af292adab08a52f525a4883a5449b54bd276a38d0cf30ed658d7314cc3378c5554d518c8b29cbd1aa93a552613a691dc932bcbd5b89ba9693a552564dd45fae624cc533cc3658bf4bca35785d5bfa69aa83a5461cbd7b6919e6188328cc397aea4fc9749e0f2116728cbf1bc9bb59672fd13b085bc4ca330e5f2d) (k 8 15 0x1135cca323b5324c51926a9c5c2de82379868b92512637cec4eadc5ba76a4d4cc4d3449c5c98931cca931d58d442a7515ad650ee30d7e8244c204951b50a9392e9324e96d6c639d89358cde24c6322c812545892b6f3125ca935b8b9190bf20d6f535cc4b4af5ba8d1397b142fc90ced26b99864193b89abe54490a273ba995b2776f277936049da5c3baee9a2a645ced1b292b2936adcde3a186b12fe2e232a50b708c33b288360d5b52ad753052d4f42435ccc91065f96e5d997131524a88532d3b40b0e5ecf))) (br 142 (k 8 14 0x41a552f44c4aac48c95a5552a89893588950de49ac50ba4af44198622d4658849afc53992a32c55a283492e5552aa36b16ad4a8cf42c3b872b15a90b4b5aa35493274b9a3656a2c53a544aa5e5fa058a079419872f25441ae650d26b15ec5c1550b6d53aa290b25289929aaa75914a949644a0a5a64a270a253495a854a732942eda216851146d254b55c9291d4b525e6184aae59e58a535556865d5544d3a5ab3c56aeca1972a6c2e6215eb74445caa6a290794a6e8ba4c255075ca6e5918c4ea3677117aa8a23c8835aa058b21) (k 8 13 0xb94a7025dc954d0ad929ab171711646d8bcb428cbf568ada28ad4a92d6aa92a924a3c92abd24a4b517369172c8a69b459cca7e22f2d53525a488ba73252228ba7ed5408d54bd2d1ab3312942e5a5d26685a4ab112996a7f135ec644994a6853ace9a1a68932955a525558881354a58d34529f4a6b1445d4d4bd116791132d658596262ab64a1635128a58c2d7a09342a162959e948418c6d2b3c934b849b1513126ad5da2ca8a1694af45c93a30c9356aa65b21)))
(br 90
(br 109 (k 0 0 0x0) (br 142 (k 8 18 0x5842a36b2dda28b97ab129c399070b0bd4a49d2c4ab978c6b44bdb58b59572f54eee2d688aaf269d82e903291fca73d92185986970b75ad5f2bebd916ab30cc1987175d91752521858af46c64af4a7c5d49948b75ee6731031906b78b82bd16b7688318a641a26b79085b933494ec852bd921435cd339797e2dcad1ed2ad1186bbc862244d774c489aca8ce8489a87972da92a8698a338d2764e4c942a2257e0c54931a8de468952d7cce6acf15221cb1484bd2a6523f8558d6418e6d12862994341b26c1c8439aa4c367857a23210e651b458b07216524c54c56e4a53164a22232a4dad8f1769994e83add113257b4d) (br 144 (k 8 16 0x2159e83adc67b25111a219f2f4a50b2e92f25a8628d4a344a945d295b885b443bb16232d2f42fd172f54d545762bd7d22e57ab52d5359e1f4ad5352d62897986b2aeecf26ca7316221574528a8128a8f10247dbc88a5a57ae429b455bc8123e866304da97451764bdbc8f2e6862af662ec9723cb9c99ccc291e8c9368319ea6ab75313125d0a88a5a5eb0e17250b934531535764fc5950a57a23075358a2bd2d4ed110c92650a9d95e88aba4ea5b65276888ad5749db2e0c2b4af276ca9da2379678b6d351b41e5335) (k 8 16 0x135354c54b425f339698aa2856b3c2c60e9fcce6a4d4d54bc6796e33e372d94a16d124a5cede494d59498a50c56986cf4c617171295385bca576589254c4d585af496a6a4d57a5492a25f2512fa9a8661cb45e9a37506d2962e959a2a34d497ab2a692f512fd7629a51aed070bd4394f2f25e6ad4eab4ec7f9994d4b45565aa293f2fe4a2fe6aa4aa4968f25fc5c21d2f2fe5a4b68a5692f9ab4425299cd55a2eb25514d1524da575353e95d4d545a6a559e0a592a5b2b1454b65e26d7e4aaf44c65ad18584bccfa29394665ad11399aa8a46a5467c5d8b11))))
(br 84 (br 93 (k 8 20 0x25ea1972aab3c894c65aad295390652e54a33c5fcfd5b252d61315850631e0c735cca4a7f1397897c4c93678936189ba4b5b2caadcbea628a92a5ab48b7a0cbe66266cf144b5a26a214649987311539792d6aa2449a949b93a61926cf8b93f12561cc46192689b06bcb3c96aa25054b54ed254e7f339a8a329499a2620d263b97ad507db095acb0be5e94b2594c34242979425f972cf2aa894c467c955a4857a1454499e52a632f2dac2ac298aaa92d65ab1117286a9e89a52b2a6685a92354569aa896bd0b1aa92ca533988d50854457a24cb7568b74e90d45daa89ad842c34d15248d9425e91a578d54e8f296cc4da32cd556c7d11144af4be32cb726416e424385b899429797ead25e92c342b5319699649a22d52fa49a359f1d) (k 7 15 0x9697ead254a50bf0936794f215694b2513365a0e4796e4993226a8bd2d830499363bd0d9e948a7214bcbf5697b1d083a54b14859e252c9b3e5e54d2955858cbd534ec2949597962cf2dc2399816f3397a429d13397a42cf29855ac49d29d064ccb15855749c34db)) (br 81 (k 8 14 0x2dd3a2ae42969270d13a68a1b1d4941da5610a6b1175b558ab1f93544445a9422d12226b652adcae2dcc1ab6a58b855a2c9549b143da9c5461a475a2b111d558b19788b4ad6f3312f545254b61adb044ab48106d8e9aa9d3146a93a40a962e4b41dd3a48a42a4864eb694a672f96aac931225165ea49264ad3196adc96b2624707172a294b0e1a56c63156974c488a4286cfc90a237757c4451962aa28ea1ac321a989131721a98adda2bb) (br 78 (k 8 16 0x4a4a7126838935b88324d439ab144cc5596e49c85494a89524c818b89b0b142cf6559cc6294c47a0d33688b741d7b1d1a25e85baf4d190cb44097a5892d90c6490a9633c6f45cab3990746d0625ea599c4c95a6596f2d998cf2c4952f436add270d0c5688d16a8b3a272d5e94b1ae8a232d532c52512b72bb312b6526622b5393552f67b445ecd4a1986679262872f98c5e3a0c545cb445a943152933d173510b2245ccc4cf458db1d1194d51d6294a8110a4d58ad1236295314656e22596bd908af2264a4c390962b745c57896c4cc35b8b730d354792122c4f1b4812bd332f16e4089e4b5a2368ab23c89add173b86f2ad172dd5e2dd494657b1b0932048b6796e24e2ecb86aec12ecb23cb786926db) (br 93 (br 144 (k 8 15 0x1294642456d46531458cf25d31689555b5494c5195ecb48da6e10aa2a26926889891365555454d444a725c99e8556c7446c8ccfd31408656444c9732d465164b97b250a0a246d5b9866795b20cc3978cb94c34061adc945c9d48928b6517256c2d16948831e513409295e9299a845b3d652a6adae72f4a61aa526a07a852446d5a52d888ab2be3612d36ca51908138a2689568d12253245d961e49126c20d1324d56569224d932895b8afd05172e72f1173c89944cc3652a6559268bdbc5b9964bd3946cf3291964cc2d4ac5) (k 8 18 0xf2bd56424ea6619355ba2f0d1172672f869aa2928cccccf5466a98861a6697c364a94821c8597af5353447922ebf8888bb14d52f63b450898dabd94868ca6de9999e8590b958cb8b895a36abb3cc3236abd4c564bf59ea661dac4dd9e5655554d7352537ad8ab2f6a9adc6f99cbc5a519679535dc974fccf9995330cb7614cfa8cd42935b33d6f546a649c5c12667ac4b9294a76a8a0aaa9bcbc53d855a2946d33d6e65ca61a16530d33978c38bc364a08556aea62b44225199790a2eaeabd1315e9aa689e4bf888792cf191b531132568fa4697a62b45494d449c5e3b2d26a968cf25d3f928cf1e4c58e9115153531529475a339)) (k 8 17 0xc50c54194e998b749c34db11734622085afc951b57a3cc464a18b199a842d7e53a5e4aaf63a4942dd0ac529c97b3e1a6dd1492a1642c42d7a869a27997829ea699cbcd6126c5127331112b52f5e9a28bc2d7e2666296e529270d474d1236bd5884354d49666a56dcb4a68f294a5a928d18e9b73917a54ca7020ea75b29c874314c7314354d395b95383a4c224a5418a620e854e5264be0c56d564453b49a2e11d2b50d44d6d6f791062dd0720f73498e765628b90b720525445064995324eca4750da8b14a184288e28a548149ab443506a1926a5678cf17a8312ea5a4f635cc56ae6730cf83a72316229394893196c50a9d0e4a49ab42954d4c64abd0bd314e6418bd49cb424d5a5ec761721)))))))
(br 109
(k 0 0 0x0)
(br 141
(br 90
(k 8 21 0x8b3b9ec852bc394b43144aac4cf16e924ccb14295e96cac8ba4616e91b14ad2e467963318e8c555e7a14a5ba7c8b968b192c8497a5a4ce4291c6456a3212a9b9e921969aa525318ec444a8a3a4a91c643ec7562bd0d124652cbe5a24652cb62e4b5575367a4c45c93234d5d734f4629a32d9a848d6530cab5c98a56a144b99e8b2427728433d134dd5a5c8b9a4942a915228a90d5c909a6921a65a2dc3a95a5b916cf50b4456e9296a7a67c5e3a475351a28b852c5d2f90cb44ba865219e91a4e9baa5172ae9b8c514b2d5262f21928bf4bca4a7b2127a9698b170cf48d5a26a929891d5c91d50aa497a2e4b5351c847aac91adc9eb3eae4fe56d18892f0cf9a98a534cf4c65ad125e91c863223a8525ed5246b723a928d1274a928519368a9288c34ba3d7abb)
(br 87
(k 8 17 0xea32af49525e4957a16e91c352a1530d4652952ac495a7e8388328d3315e5eb584fd4c5893ea320e2e434adc5e4621451a470d106918a33f85f174ad6ec523a9289f48c8145d2b6291d0e6c54291a22d2a12a54d63909627314d238688b14d231ad4acf10659e6649c496ce4f0815293a779184967eb7acea79062e4830ad2797883b587725eada9f534fd3391a1452a644345f41a8691a3d560a24a54b5311da9d0c52c8cb5842af4a5275064d4a54352591a866f14a398de486464b8b8b1081224852449790a96978811ccd6ad04caa4d18e9028c858cd48186a748b89aa7a99c352529866a5678a98bf2f25f672cf4f4dc4d8fe1ac6655c8d4311268a3292935888912a62c5939ea4622e66a586a3a26ca5284459e46b62a0d6ebb)
(br 84
(br 93 (br 134 (br 94 (k 5 10 0x27a0c4d44c8f10a6aa5ebf91f234fd3124299b0413b2f37a7ea5) (br 101 (k 5 7 0x979bc4b23c3791f1726e909214591ecf0fe4191eb7) (br 136 (k 5 11 0x4fccf6a95d13499428fa4b5692354a44cb956a1c2a24d215aa5295b371469ea276325e8e98721) (k 8 21 0x132a54d43f94699b5436a7411a2348f2b4a2872262f695895beae53d6fb193a90856d136256fabb54a54d71e4cd2109d294c223a6b57c095b44ee628cc4adf57486ca7703bb049952899d3d3d05e1ad0e776a9351dc754e87711896a94d527463490a32dc995288719e9790f2d6a8fca292f999469096321d211f84e95b4113b1d2c4a0982aeb545599e97a36ae5455d51461da5594878e5a55111a3ca1c2f4dc24a7452c87720f2870bd3727521d58b2aa2ba982b4864609122f4dc5694a872ae9d4873a13a476a3575d4c1282a8d744e94b21c791d4bd355855911d7f52c9aa4a20e828ba3b65c08aba4e97a7ea9d6c5591ab944ee619e61d8c5894648a1d3748490a765a27411220cb4dea511e4d944208a6518eeb0936832fc135253b9065c86f21d7eb0a369285)))) (k 8 18 0x594d15142265a11a37a249b9e97256b544f53f6acd4a508d1456f4fc8f9ea625693550af4978d6899462657e4d5174384f4b167a5f3506b9a9b5332929ed153a28a42a669d4685a541a4e75b55e5851e44b51245ae488cf46525a3ba22d119632ab5aa524ad4f45894256a7b23305314cc32943455ec7456a925ec949ea625c9a2222752143b9964299496a2242afd5a13f3aa8a9acf42b63a9ea6aa2cc4a2d257a4c54a27f4122ea54d49faf64b21)) (k 7 11 0x11256af4952943549594a6621455514953559e0cb4aa7428c9a9e92ad558c745ea668ec94328b75292a294953548ba47512a2ab94624b4996d1d622dc4fa465156e9d9984d494950e63f92f4b93ecb1331ce5e4a97e90a2c4b93ec367c3430c9ea26d510a4a8eaad2959f11))
(br 81 (k 8 15 0x4b486a424e62228f2b14b0d485170e445cb3114f86916f4e6231727cf625b0d25b17485115b90d2dd1791b14458c5354d223a86c5d2330d964fc86a43172dc9f3ba740da3e95a4e9dd2d32d65494a586886cb46932d3eb10a5274810f24697ed54942849e3f91e5fc762e4acc325aa298290c44619565ba144191e4b521275568b8a7a0c214d597aad6e619dc1f92f3b877558773c91a630c32dd82908d54293a8127eb791e59c6397a2ecb8684f1dc5f1114858a6a95a2361ac309d8e83bcb61a8884cb149d90aac86a428e8c71723a8696745e4698adda2bb) (br 78 (k 8 13 0x9f529025bb1412aa2a267abd1622b4b92c64230e561419e87a948a264a54715ec746497230d6e25c2d924b93254a254a516f335e9630d0cb2161aa28999870d969aa16ea2ccd7a2f52b94a47191a24f56d524d15e92326b2f5fd6f09f3f17d8a1e57d0e6998b733e428b06f23d0639a8661c5c525573b942d1292314d2c48853c8c194ade26a42a2465344a137889284d147af63a10a5098ad112f62c84918c14865ebfade48c90cbd7f5bcde9f91ebd8c88b3444b906468921c4838c8c53c9dc5ba263590e12499a8f19226893b8ad409a2850be478776789e408cf45a2e5bb2c2148f4485b90e89c4837da4a53c88f8caf61abb) (br 93 (br 144 (k 8 16 0x4c48ba2cd1156214cb4450210aab2dd162662ec51326097e4b8852fd5616e8b9828b196813455b1d18a65a829b865ab62f251865b8852dc995588ca147712ecb56c3454cb1096a9aa49dccb9992dadcbc33d0a6592f53d3f3bd041d4894f4f253d454dd3d96c461a9a8569dd11116cb629411071792a941234be6e654945b98242a0d363c894a326f5686f1b422481a2a6a2b51942a4a8f27a9aa4a915586f226ab18258b0d2e45d2326662a532f4fd4abd) (br 134 (br 96 (k 6 11 0xc50da2c8c6850a54f59e5ba2e8b0b129692296d22c6324495a772324de5e3ca265fc4420c9759d4b44d4a56962cb27a46562569175296ebd) (k 8 19 0x21549444cb1123caf48c91a56867d652f1754b15a2c916bf3450a244d12b4ee12f5296e916588962452d25195e8529325c9a28514abd3cd144dc37998fe44531544314adaca25a9111a8ae45caa349464da2926d464a8a7b4525e8ca6f33c0852a24bd344b9043aea65b54ad36a66d26054555d492e498c644498a5e9a25cda44a5242b4b1369a2b9026996d52b48d36a6519189595a54946458ae445842996d52b4da991e8371fc32d5a4698a529b4aa2273313247945605335a5315251942996889b4368fea2a32b4a92449dc44972d12f4c2013458ef3319e43a2e919fc0e4752c53d528fa468cb629b4bd3c8acc8d8556caca945654a7914a91a242f5565293656933690ab2dc9b25d7a6294ab4933490c3b4c65232d)) (k 7 17 0x608ad6ac5d4d4d417ead3162f2d15a6289b2c4ad3162e9ac74444134ad1dd116a9423e91a629b65a42922d125e23569488f225e47d6452b327928a99ca4978f3699689b294ad6081aa6d51692948f32d0d52153656b063abd4949782a689cbcda5bd3d48a672d14ba793d9fd157a3149690ad5089d353196af5a319))) (k 8 15 0xd5095215251214fa1b2d0974fb2d5a2223b90a9f30c9726daa22e0bf42ccd2386b54991fc7b5b90d25c4bd3d86a2c45845c352ecb52b3c54c25a2c9fa4e7b399111dc6699a2621a9f4ac4453f211364b996cf48c4d997175689f33cbf25c67d5c6797e4bc444359e10721104372553e27d3f48d2ecb528658e62d8d288a7c32d114fa5d720c689a7c4fa5e830c63c9069905b3185f90e66919069b5bb146294a6a88323cb708da4871494ee9b30ccb8685bc84a4c34ad1064ba946919e2670d484a541a143f89ecb4f94910d195124ca14cb4aac41ab1925d13255114853e2555a2325ad478ea1b65121a4a3294c9486a324bb5562bd)))))))
(br 142 (br 93 (k 6 11 0x5e96e9d448fa152bd869724b5411455a85081448e2989174bd11568b94bd3a750de9189ca062e5b87922c45a230d45d2642d173190d45ceec5) (k 8 16 0x30c314c388cbc86b07232a653e8691c2c91c1d1315167aca9e94348d2b858858cf83d0d730c541d4c22d0a9c88b41d374b8a925cb6930931bccf8397397a2e9b9cede54c9f2dc9345d0b21723bdabc2548b62858dbd3957a8c8b91741e86b9aa627cb7298bf1e5554a52655e2641c8ba0f435cc4da0f5321a5e94d1b50a9ca4c6294d5e20f174bc8ba5e33f46a1abce645c49a268b3f889d5c86d3d2f41d2e514750934aa8a228ea41a74b52c449b15474b095a69621e58a948a72c4c5978b14bc97b1460d865b8b197ca60e4a4c54e4a1cf62e2f4b52b4b928a42c344a47949b0641a46c585c9ca7a5698a7a9384997a48cf22df2e13a58c8eab572ae65a76556cb2f2fa55eaa5545b9e6ca85169abb161a2eab298b0d0ea5698a5acf62255e2733)) (br 134 (br 151 (k 8 18 0x53d852b49195aa549452a4e4b97631ae6444e62dc5d4454691b14a9853a0ca357851add7620ca3939539f9872922213eaf49c88aed06d1911c989749da3318bb618a7a8b272be470b022d4a835d92e9f8e691986cf06320d234b8a5a4e54a0d5e06624a4a9b49ce617a56d944aa237516e5399f552144e94e25c8167a9467c9488b151625c5b19e37a2c7349d9623246573aa97e17f6532aea2fd8a92db45baea92aaba909b5cd19b6e7c464b2b329b52cb15296d4ea4a62e5418d0b20d4a88e2c2949d3150622cb731d3c528335ba47275d84eadc58a7d4733) (br 136 (k 7 13 0x4ed0b48d07095a46af859236798b5704f9cc8525c4c96ea94a96556897494855288562ccc62a5231b1e54eee4a4f64a6761cc9dccd136783da66678d297214a9919873f09524d8d9494a62a8c2b88a3793f55e466798653e16bb) (br 146 (k 6 9 0x4dd4b4ad1305fa4c9a14b3f55cad679622e52d62ceca5a661e5915f5499394d5058f2825ca937dab9930b) (k 8 20 0xc948c5ecac4994699cec33d4b545339da522769b2c4b3a16473f27f5f0c54ce7630ebe31545918b94a549144b2da45272ac2df6172729699a7e2ef336784cccfbe8cf2c56e33d936527a67e154508549d6e28c3d52d27c7b167660d1324f7b6dc67d9d2b2a6c1a278f04fb2b2ac2df49995e49c9d52b261615ab133d4529ac5282349412c58a53541aaccca2c2cb9a9f5b91d5c6798958b2abeabe34aca48ea656cb497b510c4a253dbeb22d4972a4a3264cee9a5f4bea46a2993578592794dd417364ecaa5257a13258f2cb7d60d772ca62a8b7185933679869f893aaea0a570baf8629655d4c58596f3353d2b4fea615554955314e64bccca4a7a5b987271873f94825e8298d5ca319633c832fd73399460ef5d5792f3315599a629ea8a61c9e4707)))) (br 146 (k 8 17 0x64ab497a22b5222c50c536a7a1e8fa4a96a464a9266c911661ad55a4bd7a810975697a2a54a490cf4593f9992f57976570bd64a2225c7f33c97b3abb4099424f175348babe93cec8b8df1124e5ea4e7a29c2f47b418e62b926af162538fe97a0e9717a56c9e164651129696a2c97678b7444a966479564654647125a88ab5768f22e889572f4418e649abc2b6ae97a5c41b07278592d12ead678ad445764f49d94a88a72ad4b58b450af4cca33687a538fa09f24ceb0b33c24ceb332aaa0a5b515681aea2999263aab47d4a899a16755e54a25b1941d8ab915299899ab4a5678ad2f576628bb33cc52ee9d932725929ccf62f37) (k 8 17 0x11132d1711157a7e61d5c2555e9f82deae9fa9c8945a4e445768f0a55954e295655da1654d6a812aab29074a84fa7e89a555544a748590b48e0e2bea7c2eae5253f2ee234509fd162e49e0e89a9a4fcbb88ca42ee23372462d62e5e589c8a92aaa82081c89e54185a3222e83adca548d3a164492251948d5a0a25ac2d232deda8889195732d11525396354b4093b5315ea4996595498ba7641e465562345196b2a7689a0e2bcbb4fcb588a93291551329cad622abcde7a223534a4465915b52385a2345a6b149da4694a6e253552522153e368eec54f425d8a54a944a58a9ead44a67ab6af62255d3f0174b7a9a2d9f2f2f41cc5bae65ea1ccc22eaf3d8c95b0bdb7c64275456295a4f4ad5e95357858a32ed7b2333f15a628c59ec462f2d))))))))))
(k 0 0 0x0))))

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  subst hFmem
  refine use ([(107,true),(130,false),(110,false),(127,false)] ++ [(117,false),(118,false),(116,false),(115,false),(114,false)]) hs closedAll (by decide) (by decide) hr hb ?_
  intro q hq
  rcases List.mem_append.mp hq with hq | hq
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    exacts [hp1, hp2, h110, h127]
  · exact hFq q hq

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1.H1 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1.result
