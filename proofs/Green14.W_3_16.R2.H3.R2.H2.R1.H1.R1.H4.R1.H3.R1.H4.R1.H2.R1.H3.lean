import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2_R1
import Mathlib

/- Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H4.R1.H3.R1.H4.R1.H2.R1.H3` (p = 109).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3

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
    (hs : Sym 110 238 c)
    (hcl : ClosedState 110 238 (R, B)) (hR : maskOf true F = R) (hB : maskOf false F = B)
    (hr : ∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true)
    (hb : ∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false)
    (hF : ∀ q ∈ F, c q.1 = q.2) : False := by
  have hn : ¬ Goal 110 238 c := by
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
    ClosedState 110 238 (0x82000000000000000000000000000, 0x180704000000000000000000000000000) ∧
    ClosedState 110 238 (0x12000000000000000000000000000, 0x2001807e4000000000000000000000000000) :=
  ⟨
(br 114
(br 111
(k 7 15 0x12f48d715657a2acaf2ecb326683194c5294d54d474978b8a32cb2dcbb30e5291a7a9a9292862ea909b53ca712748d3244952b3629232eca95b88bad4b32665396643b159609962acc9b61c4426ec52ee22b1)
(br 136 (br 84 (k 8 19 0x14f2dcab27ca726cb308953a8647936599892748aa62a7b346499b5d53455a371db4857a5ec3262abc5f8622a9d334a191e4d96757d893748d1746c59d5f3e2d73f57515544978c323e6f57c69374d53f45557bd9242b4b12dcbb539365986f6591e4fa8c25c94956b32269e324cdb58c93162e91196628a727ecb26d8647c8f29d1b8b9fc9b91b4a4ab4dd9654ca324d4e2ac994d966b509d2b6c32bcb12d4cd3254e156a1b14cd4788f2ac9d2d52930d664fd5f16697a7fa514d9733) (br 100 (k 7 14 0x2c4519764b93e5894277186579ac9b93e61a0c5a92e58986c51375792a62a3c1f66e2a34d948a6c7c99cde3612e3db151942e1a12ea31d897a6eaf12ec547a9c59ce642c9cabb4554d1e2332f49d0b8688cc354d94acc29c975a8b5618892d48f518734a497a170d23d66cb) (br 88 (k 7 12 0x29c4ba6c31936b3112488e63f846a650a48ca14bb1425d366294eb511a56894cbd1b61adc45d29253315340dc9f4d94f3f2f93747e2a1fc5b4bb3423e5f98aee2269a21a7e8ab1c53d064a9158f8995995ebb) (br 80 (k 6 15 0x9f5d92e4793653b14ab0a762adcaf2cc9524e4b94e5dad44d8c55389b29d5e55b345696a47cb728c8f26e62bba7ec7) (k 8 19 0x16e4790aa70a78c96e2cb1459ab28a8b32ecaba694dce8734dc8f2af1a194ab23eda25e9725e93a16b38689729c7f2acbb2159d3e88d91e86adc39b0c9f136af0e6bb12eab66825d4e29cb319cab41a6ec54ea6431e3219a5bca4a24682891a8f27532ad16f16727234976598a2ac9d12f4de1a2e90d329564eb14bb4cad456846ada2e93a8695ac54c96f25cc713a5d90d5058a995a85bab4932649d27cbb2ad9a690cb25d6a6698a21ab72bcbb29e25d4e5db14ad2d532710cb5a82cd96b530c854c847936ab27c4b95aa731cc32ed9a792526698a29c9b25c9f48cb7254a32acaf31e3221a56b141964aadcaba08f2cd2d5328118e5796649c975a8ea2cc9726c7527d8a176b523c5f50d6156d456928ca9a9cb153289))))) (br 133 (k 8 15 0xad5ec94b546cb714e8db34c728254458da5121aca7d0e7e11f2b91847b2cbb59ae4669575356154481659438daa4bca6624a32a5a40dc486a5a8e996518b392d0496a4b5116652d85724fd433917a45ca75292929571594712725196ea1a4b414c8a51fcc74d51d13251a8692d04713c8c514a91ae50220499448bd19a5298a5ea651b488a317aad2dc6698f252871b508915fd7528c7f4cca8a5a99d0c4cd7a8ea6b3914f1b54c64a795e2cc5391e629664cd2349d42999c949545411465c91d49d6652d8439aee1ba9e93dad5705fb0902a0aa3396593750c52b2e36c9) (br 138 (k 7 13 0x13714691a5251c7118a811233f8da51d05325e54148c6445e52aecc4314b316663a3e5e0431bd1f97a9c8f2cd464a49fcdc599463fc348ba3d9645c8124461aba8bcc636c922e5664aa09372dcb34ae5223ca364ac495a9262ab2a0a469292f4956321) (k 8 17 0x98b14b3294c71665954d5e54750662b11279892e59ca42656952941475664752725e8ea4ea5224a0a4ea8d36720db4d136b394ae4ada3e28ccb46e862f3394c51a2929946c4c9665cb2d8a4a5310fecb93b2443596a1856d44a8922588a923693a66b121a92d469a544b11fc9b49f0a89151a69027b15a6593646c43d35529704d92e51b2c4d8fe5d946b92c4c9a1ac699cfc5689f95f434d64a8dc8e522d4754754d334bb1434bd5a23e4a8d946b1097568e251a8428ca714ec523c47a52a965b266214e5cc951b32e431712b32d314de828ea5214159d0c64a53531466395d5ad4f5665a93d6d31978a3a95694c63626c8f20cbb2a298ab43171f4aeb698a7f2f2d62e4c912247946a9a193f4bd4323e6695b2c9597291c962f19)))))
(br 111
(br 131 (k 8 18 0x932fe53a6ec516abb09bd1d8a5d8a1a6ea6a6b231234526a8b9032d17156cfca1a571d28651ea695c86522869daa729a4850922c52d4cd13f1e48b94a6b21476722ecc52472998aa454d2b4d6468a9454f5434dc59971259315c46a45d714d4c24d4a74ded2a99310f4a11468b2326a8bcb456cfc4f976a2c944dd61b18c31276328d67ad8bd2749593eb51e6a715948314b26686240ae28ba6a2d64b29a89154b52b4942ec91214adb89aa2288bb14c340891ab571287472ec9fcad7b29a0865a4b474dc9e8a75d52da3c8cbb5aca39225dd2c32ce62f93661cac9bd0e42b12464192a545291e4908ceb15f966698894e5250899c850a7522b8892a8577290bb20d3f94a9cb10a1589124a976103232468353d1d7a9e8bd30c4fac59b09) (br 139 (k 8 20 0x2f4cd32c136834dd4259b142cd1d62a4c22d42106a16295a6aaec4798e6aa6eb794d56571356a2565553552b9997625c3f96a9b16a9d2bc658f4ad8fe35a66670592059a9a97aad34ac88cd5c6325aa44bb949514acaaa57332ec50ec6b89235153395977294d682b10bd3551d4cd8a5886aa0cbf5d848cfcbb48d4559d33163488b8b14a11e4af2748956a3a5dd0c32e8aa5a672b27ea6cde529e9330813556624ec5274899fa9b294f692a91514cd3d456aa419764ce3b21086912670c49d2aa91a661275b59c8f4dcc7b1a56a909d59a6495b0c95a84bf0a9958a63b9155f966bb62862cad6318a912ed6212b4cd965fa44599966198e6717e59aed6a0a962cad9b11059d6d672c4adafd76286bb9499a9e92709) (br 149 (k 7 13 0x26f472ed5b29e58d479fca4629aa55d214e53714e35cfe524de7b1113794a8e9e9298c89bca53d88c348caf2b4a429c93f2c4cd88c55351528ac7451d338ca3a8a8a3c65355893a09d59b14629aa66ccc629965898e66c562327) (br 151 (k 7 13 0x354b531d26222c52d4c7b18b731d065191947509a1a6c1224e95258d6d8a5b888b156a4f5aab32128e91949515426b6bf266a3aaa4ce7256a3a50d474f4cd41d3c45537334d58c95258826f396296266a648a99b718885f922a750e1323) (br 153 (k 6 13 0x13b51c5ec51d623ad766ead890b1ebd6255935529a794f4de7f231669c858b2caf2ccbf939234f8bf2c4d52cca75dc445055948531589194e6e64e622b3c54446471d) (br 155 (k 7 15 0x1294ec5758a3156216358d768e4e42bbab5ed16de9a74790a7e4fe532315358c73629634e49cd4d4b948348a68cca49caaab1cf420c952fef75b91c4456c6aaed2929b278c8cd31431576b1aaa6a99b2388c3433ad9ab72394aa29889085ea3d3f1f456b1563238c82658b232c4cd88c5491a2b1d) (br 157 (k 5 10 0x9498a9eacca3a12cb484659665397694ab64e4bb14f4784c8d1d24256e4f15) (k 8 19 0x22284a3a56ca432e2284d4c19b35526358fec1c65214750994d0c4652144652b10a6a6329a1aec1968921331162a5a1a97470c1cfec6c2a924c54f526e25d85f996932525e97683a38b19265f96e4e4b1a449d59b14314bf48ad42c6a92dd8acd2c4bb88a4a51cbb0b3629966a99b118682cccb2fe52bd17b472c4cd84d6c2c6133d16225251d62a6c6466c46b715161535459fa829c8d52c6b60c5274b5b8d3cbb2635b4e65232c199aa5889a6696b4f9e85fa86628b1225974728e9fa9ca2947589ab5b2ec2fcb332e4ea7ade18a588d6cb2ccb8d3d439fca63227aa715b32d8a5154e94c645058a94a7a6a99b118685e963632873927c9493250952286cab7ae64a6865f962bb17e478bf20453d6341a725d97ebd53817c435eafca758d1c56c9f5399658b3612354bb275118e832e8e9fc6458a7a66c462b23))))))))
(br 132
(br 93
(br 131
(br 95 (k 8 14 0x1c48d0e250a6a48e2294ae4428ca5a8e24e8fa44559469429913523572488832cd234ca944d5114a572a90853fa464fa864989f04698cfe4991f41a1446a64715cac427d72539661fc46a44715288d4e8868fa969fc22cfe909c5622d25cd0cb6a3532d521a1f4b1a471b4a50dcf90d286549f46aa349da4637c68a19067f1cc3fca49ac36f62345094e7fb489ea55715757b2445cab7432bb512493514b432a4b6c9) (br 79 (k 6 15 0xf613a8c3310c930b9498e65f0e64994c6b0b98d843bd9dc39926519f450d2324c5f14d728928691926a129cb3) (br 143 (k 8 20 0x14c9d896399fc3f8ec3d85284f3b3344b1ccfe471431cd2334cfe5f15248962b713254922871525b84b17d4f22da621c7f1ed4661a9c28ca53559250d62770ee4389334cbe539f454888b556228d926693b48c919fd4e8311a888ab5e93a529522f4ab5899a48d436357b6aa248693a274a348cc32365b932d350d7a13abd445522f56250c5f15639a1a7f6691b43592a128650d479fad6bd947a594316ea1d2e4650d4752e36d71521f9a64fc370d348ce6bbb3e9d99c8e0e25491a872788d8dd1713f9d8e6833f8bda36cf8e69d9fc3fa1cbe19c5f2e2559c461a468d13ba1a467f14255b4cee1a651c355d11aa94854eb92764ecd729d522a64621cd723477a186750da6b3) (br 63 (k 8 16 0xa8973bd973a5b065457b2dec73b56cb1ace4d4d3adc8c8d92369d1c52e8eb1ae65cd154b54b58e76252a3d8d4ba193b52d4328450a52b98dd7c22a96ced8334d1727723bd8b9b0691ced478da8650c8db16e38e643dfd3ba5efc546e6c3b0622a96a0ca3b1a8e91a87af22e25292a2b7352d8310651d8e76ad84ef0e69d6e479f0b925a88ddc20ca11bd8c94926d721e86485435052d446968b894d0eb62835b52d4358cb1a524b21c7391dbc2528aceee6a5ab635c456e73b15157dcb6ae76399af1b4188735d26b184b6b6d71425c9278b58e873f) (k 8 16 0x8330c2cd0e6b8cea918659cd4338d62cd0e35ca12cd2f43186b1a96a1adcad850d8cb9a1a765155ba594bbd92958d4b4955b48f0e5b49da36add4451ee64991b61967352dcad9425cd0e7e13f5c94343146a1c6d23d79232973b0b9c6d5ba8ada4a54756e6a5bcff3e252a19a75b48d1bc78599425cd0c4d54e59c8d5b22e526865b54324636adcfede2dc9fa8e30d459d9aab1a9630c6b8da9c50ae6be4f1639da9618594d8d8752e865347d3363630d8358c284b994a424a53188d0e7e4fd632c6afced5b52cd348f3e51d3f46d5b48f1e56d4b34d23bf83dadc8716a974fc48a420f8e6a2956a10ca1d8e6be9566aa242790eb929e9e5f)))))
(br 141
(br 113 (k 6 18 0x1752a5f90a4694e911e49958531484a12a24687a47c9a0e28d0f71a50d2547d3a24e5d276bab92942e49946afa98aba4eaa45f94227ca35cac41c485468851687ace88dbe892d34baaea1ac9) (br 107 (k 7 17 0x24411237a345d2fe9a948914860ab51aa9d2424f48d4356a4ea643ea9a486224ca843491a4c88d5749d6aaa4244ab254a3224fa8693a0e2929fc9f97c6f12e9fdbc98a2a559471f2fd6ab112e484999f8ce17b3ec79432787fb78de29c8957a3e8a88310d234556e1127f63c2f13c6f2871f2bcf6bd2de50e7e8f8a1a325bcfd6f45c6f2631f908a12c56f47d6a5251547d46cd) (br 95 (k 7 16 0x1ec3ea1a8511a4ea1a9927a908fa4ea1aa107b29d2a468ce53487528469fd454cc914c89167d3342b24a1aba9e84c9f48da2a66638712656a4eaa421b1548ca5428934cac44f50a5a94d12b3d5a4b3a4a1529aa8471485119e8a726a350d3d93a21a50a427b13a99528269628d2755d43646b902556248d34fa2c6bab68a1a3e63aa35d5b4ba2953148c4c9351a48d3147e1a1224ca953ad5) (br 161 (k 7 17 0x10e2f85f5ccfc17291dfcfe27c5d4712730c5f9f9bc9f92b6f252a3d7c5dd73175255b471a6a7a669063e85b93f4d192869aa2e4d5435325497c7d20cf63b83290b3d9a6b9529332d458af4cd2e286aba9095d436d219a5f1ae7eb944c7c5fcc317e7ea393fb7abe17730cbf3f30a5aa945aa263ea1) (k 8 22 0x4ad3428e5d4aad42e9c4d52766ac34cd09334d334a9f46690d6aa24296e6c9ad23da7eb90d38f93f4cc518b728d42b8d9c51e3e4b93e57e8cafe5c5aa3e619477f1d82fa7e57d4c4fd6f2bea7bb6cd9360c630deddb4cc328c7b15351d4b66c61a7767267878f95eb7e8c3f8de3473b2bea63187f5158651dfca6096b3876319fc6f25c4b8bd3fa42c3346a358f1612e6308c5348ca9a46af0b999aa75f2aa91cfca314d4466616a5c9fda62247b51c7ee6a722a3d93f5bcc6218af918af5bda6254a705f2952a295727318c9ea725dc7367e8e93b4c509218885cc65519dcce3e6b0b93f8de356de34d2310d3e414bd274a5354cd2c45e94a5899aa10d5448be52ae63e771464e94a54852b55626499a1ec529863d946bd2c4cd508aea0a9ed34bbad6b994661b273f27e939ec51a957217a5ca24a51ec66c554e83)))))
(br 139
(k 8 17 0x1ec89123295728323e950b99f88753d3b8facc4fe52a2956d70778f95e15e51c8c549324e95621546890e6518fe579edae0d71f5c96714ca19436bcfc0b937cfd2751a434f16b48d439f8b6b7a66908a942cce3bc7ca0a6290abd66434a1ac639a66a50834cacca1b2699c8c4a96621b65185294c9ed7e4cc8311a54972449eca78fe5ee3e56e7ea317ea7a7656e7ebd923b7dfd4ed50f6428c7448b34c92931c9d5093f2868329ca1b0699afc50e3e53c8c53cde57a3e9aa7a47c9946acd720a359851ace3e5387b5fae5522cc97588b91ccc76484ee344edf44d51b6d1747d23ea1aa35d6a91f50c6ab5d9b11)
(br 133 (k 8 15 0xa1294508e2c92d432a2ab10e65c8b9276fe1cc4699ab9274f635cbf3391f2fc9d2e6d624a6b9cc9e95296ca49d13acd24ab9b08b14a4cd23e92ae69a292b94968699059ad4e64a4ae35d4329c576693a6388933f3f2e614acd731112750cfe6390e5c96b50d4f4189d3b89126291abcb110e4ca949d5f8254934494319d274ba46b127444a46a96b8b98a6c59067b12269841cfca77f5385eac53144488a62490531ee3ea7a86938dcb3a4e9fa9f3359b542f6a5a869190652a54538f820d492e69eb39bc20d492e69e4f12792906465724ac7c64a7d66129465250d52325c9f4f0b31ee9e6f1fc62e7e2cc53a5c7d4ea303d8ee51b5428ea6a1b1c9d4a857285062bc992245795ca92c4cd1524a95e3db549d455ae0fe518be4494a254a548b54572754eb7) (br 145 (k 8 18 0x5c93a94dfce326a9891f4c4cf250e333e4c4a545494e34c9ec2d572a29c627e69dc5a16047b28aa14c64b430bf1dca747c3e2ccd72fce649ca917e599352469e93d6c98962908b3cfd1c3dc7c90921c289a17bf91f30a26d85812c521d39a71dd1f35c5620c6b0af265cd5b1a6469531f2b6a9a668fa7ed733898a42b320c9fb5d5b185bd922a2c7d4728258a8a988b99093686d50d5548f6a7a7e1ecd738c6769e4e29da616abdae4d50b9a693a66ca493adf5b13ae3a1c443552550d665385994e6bca488cce7e26a94a877317192a22a1d3c9e4fcada2a9fa9cfe12d2f5aa5caa4504b14c5ab1917735ef635c8330e7f438f88c91ab34fa8c19b0d0bea7b549d8f9475dd671431ae533f1bc94d3c4aabc2767ea5c7d156b90d1aa5aaa428ee641a4499538994344e92539af4a517aa92c542284a7495c6b7) (br 153 (k 7 13 0x16f129ad946d71466bd3c35f7b275614a52153d6f59d0c4a6b652525a1ad6bf14657b8c90a8aa09314fe0aa18a0a7ed5a6951284b96a448531c6cecd792941536722cd6953531454a9aa4a8cfd8529a5598e4e9726a99a64a5459c862249425593114e5c71f) (br 157 (k 8 14 0x38cbf8565c8ce2ccc3b59c619d872a72734c1f5a65fe4d6b92c7c4492e71a621c4a12f693c853192d0c21b434fd66718a72e4e307d93c9449d935ed72509270dc4f64d8707d6671d0e3ea313f2b6b35f95b106294a29514cb59ac5e927a697ca99073f4c41f9412c53151b1aa288d34cb92a642b32fa5982ed38be15854acc2b51a9ca192159afe3ed50639567f5e8894fd15274a529c912a411a9544952d51122254e8ab34465aab1041af59129d2544a621cc832d54a29d5258a863eb7) (br 143 (br 113 (k 5 8 0x25561284a19433928d25132518278f73d49d4188ae4888afc9d7721d46c9) (br 161 (k 7 14 0x17b57451c346aa8a94a1b4d1736910d94aeeb5abeac929a6e9c54972c9af65fb1c6a9295b8b918e2ff4ec7ca4f62dca213cd531c911726a93a2fd8e7b88cfc94a1a6a93a54962355252c4995e99a2b7113543344b82ae661a8d7216ebd5089d355ae8904164e54ca5469288d4a454a762235ca36354524a5c953216aacc2cd465096e494a8b54b7a3a0aa5) (k 8 16 0x14b69c94e4c2e696a3a5325172aeb0a9099356e7f1103fb4eb648566d518788aee92986059ca67288a4b4b31f4611a59d2cadaef3f46726a334629da661adc699116194628c53b4daa1a6a71ccd730d6f8b0acc45295054759b16272b0a2292e4d7f1114972650746a32ee92a9ebfb4eb77b2fe35d7733925354c73d9294174e24b7b4fd4628d975ed7f34c17c956b94eb70b394a0a9ee9c4a74e69d6fb304fd6e7324dae9298747a5dcc6a9415194b49e2252d27928c35bdac284995e94a5899a19a5f948254832e4a79f97c515218c952469a6b305367f9f31d7ba0a8e28cb769e4e31d8d94aea8910d4a94e598aba3a95aa2da5edad5134d9321450adc2e4a1214a3939a7055345b9a659ca64a2dca0c9c4acc44a94e50962505728912b151519fa4e69ace2353))) (k 8 16 0x10d31c294a95b96292a234f1bc0a13faf54f5b96288dbd3f3248893d20b299f947a7adeb90eaa794250e4a2b6b91cd298880b68286e88d4547b4d0d5b28694c85aa6bd7f222a0a7a2e53125e534f111ad9051d525a1a7d46b30492ac9da1850a64a9214cd9ca4a334ab1ce2250d4b13f48686a5ca450d223fd6daa4fc2f0ff5f53d46d71662d75b498a1172639564ec4451d1156f5250505446a2d528f25a18a0d0ca9324a18b3adb56c6bf05f254a15b946928a35c89fa8d92e3)))))))))
(br 90
(br 107
(br 83 (k 6 10 0x3dc441531b42ca6919668510b8d93357d0b3f916cb27e0f95e3f9338fa465448faa636a314631a3623ea30a35ce7e4fa531b91a16b7) (br 88 (k 8 19 0xb7445439187383a2e5bd158d9fc11b5b9fce74b05b9327f3184eadcb6246b1adce7271333323691a5e8594393b2c4c91b47d2f41d6ec302fa3e85a36b72651123699a164341ce624f234cd112da7c65a2a27e3644a0eab0cb448cb275273fa6c8d95617d1522622224cd2fd3246d150c625652535298ac8c10e4644a2b0b5babc4687330d238386b1cc712acc328532242359871b2050d2ad0a9707d14c6532c770fe9b8a9112ac710ae46e66ad9349f8fecb4492746d2e252af9328b9fcadcbc9f839150e2ada263ea3) (br 78 (k 7 17 0x3f88aca4e2810689c50292df468d6432e72a492a344e292d9410d94a2e559c4cb49502211a22d1650cb5267289245023900aadc2de5307112cbca9444a90225228add426897461839a4e27a16715256e12f271fcb742d969290b246b7aca646590b4ca0e1232649a4aa24a15baf44ca3493a168ba3f05) (k 8 18 0x2863198654ce73f06d9fa62285433da8ca5a722dc8b2f94b3da0e98c6ca19111ed47271295167f2328639a3733192948d23c8e28690258c5356c65c8d334897303b5ce37631475b4cda3150cb3f8ca1ac534cd4348e362867f2365b9976717aa6a5b8545e524c47f4cd5b0af32e53232cea649d335bc91c6c91ab7532cc72444b71524f92f1b12e8db2c8616e659cc4c995450cb988f627e2a9192f1b268b715f1b32caf0b1469395649e1a12ab721cab28e3619a37b2c8d8811452a3359626a645ea0a19681144a14c9244fd072fab6246aab02814154120ebd4f597391964c8a34d07da695b9ec444ca0a2643da6afa869c65229a8893238ca66604d2ae9a9ec4488a345baf62a2924aadccb15e8fc6e1689))))
(br 100
(br 113 (k 3 3 0x226cb236a3) (br 83 (k 7 12 0x13348d1f24d1315f545138d8a95465223e89c6c66994e25cc44244812348769a7e4b8f70723648d0b25e3f95f1b988368863dc6d4f23717239664a51734d231a71b868b934d1b15f9d9724dedc2a51b43b1634eee4ddfe3ea3054a16814b8a926d163f92f29a5ed457b57d0b8da1acb) (k 8 17 0xb332c09797acc9b12f1112ecb9384bb2e2e8d94612ad327c9b25e0f2909344cb388892acc9526d3251a3627a968fa930fd970b0850359ed2a5cc6c4da64136671ec9969a7f0728d271f1968d8429469512b0720e63a6c92a2283acc4db2d27151863e98e6889f9393357286a4e63c7c8ba4c1f622aba730b4d91f46cd6264a3344b911f45d46978a7673b83297263c2c639264f8ee518fa444a5264a34d9a31fa187d26c5190e435364fc7c518ee6992943537158390723698a1a35c54b3aa292c2d967f1138d89f839464a50728c1fd1f51c35454d8338de86a2c435267f10d93a6c52a8d96b1)))
(br 79
(k 8 19 0x44d2546e1658926a1254a723e2f88da7e51ac60e2c429ab70716283c4e2a4d858a721fe3eb726c8da7f071ecd626d1b8596621693c451b41ca34988891b072cd3a4cc42a0e99ac64e6269190b49c6d4ed1066a6d073f90728d264a53a53ae4e3246499c621b1348d432750b1aca70509cc6b5b93245b8c938d845c6c739983996652a744ca4a88ac48d8e69393afc3b823a1b1356d2a3ea865091f4d8bf9571110a899571b1028dadd4e26ca749b4c26d138883fa84e326d6ec7)
(br 72
(br 163
(k 7 14 0x2bc9738c2554242d7e44c509dc9517a82a6d1225452afd3a226bf18d6234d4e46c3994ebf71adc3495629d4a469c469a3671a14a68d240a524a43f5f97250d132cd7a4a4bd69c1c1944997c1744c715f8af719665c9a699)
(br 177 (k 7 20 0x4c50d23663831a7f2744cb32fc9b41ca934d2620f0d1f49d3f865966839078daf45121434c45054499121b312248d932bd25c65b1d6213b1b25cd353ca424c9d48d960fe38b2cd33b89d5f96653ccc44e368384993a44a7f275b5512a5964c56e152cb136992dd072cd7a1a48120e5baf5a31509724d9632c992dc6f4d83f926cb2dd7e2dccb46d4f0b13b55e3699a7e2dc1b4ecab264b92164ee3) (br 184 (k 7 14 0x41c96a62264b14bd1146efa132889629db28952c483a36895ea0b2922232e46166bfb2d112de4e2fc972ac939525bc8d5324ca78d88dd4c932ce0f1512aad8e2538a7224b3255a64449927572534811a529415a22dd1b20e955e84d962b763c7c24d7e538bf29d6e0e249afcb334cb94c965534a197ebd53d962fa8d11a4cd36230b08d2a53249d6e6383ec6d96e3) (br 191 (k 7 14 0xfa4d9a253c551f42c41e5232d4341e8288a74890652bd7e3b936448cb538cb63a3eb129a8fb8c86966ad91b0cb6395e8dc4d232ce2a2dc8b13a9b344b92ce3e28650a3e59a76162168f8f683a36bd083ca57b6d11b4157a68a7494c35124354e32dc739) (br 198 (k 6 12 0x86df565234a515b98942b09a34d149a691f4693b1138c4c93a82a52b6985524d1a691f2270b15c32e52892ca24f29b6b2ac4a75055ea5a71a1b39) (br 205 (k 6 10 0x1a34d25a86a9a26cb92ccd34ca0f29149a693b1129ae313342cbd2669a2f49994a0a32dc65362339) (br 212 (k 6 12 0xe313a27562529c6cb0b938d0d4b49d659a6990e33eada4ea1b1b25269c1c524a9a691a4ec4447d7a4b4812f50da089d435610a74ea1a8135693aa6bd9491b828cb718268baa4d362339) (br 219 (k 6 11 0x14e71adc5f93659a64262bf57e5252a9a71b2c94a8269c1c4e8a94569b11185234a93469a164d14e8a6ca48a88b414165a226b7264cb5e883ca541869c739) (k 8 16 0x226a494eb71c485086c6d7e5993699252589322294a1629d5b6ca4a45ba669a71b2ca0a5269c1c3e97d469494ec44688469443962499a6865a0499535895e96d4b48124ea9af48f94f0da08409a29d4354d2a693af6522dd1b82899214cb71854d3623390b12959642d6e8389d2354d889c611542d7a4094acb2528aadc2f65307444e39c92c534e35b90a10d8dafc9b2cd3249c7f57c71cfd9634e0e5f54d8899d5b45b9965e9334d132274b94091f5ea1b4121aa683da249d5eca505196e344673d31c62c4a55954d38d9622a4ea5a71a1acb34d3253491adab4a62a6ca4e38d929344d38388134c391448d4849d8890d2f454d7b652648d33a46a941c8a25ea524cd3496ada22a9a86d0505196e344673c5)))))))))
(br 156 (br 83 (k 0 0 0x0) (br 37 (k 6 13 0x12346c8628cb71ec5e19caea3897358b9051a04b2893fca42469d659673302ca94bd23511448b32fd0244cb354c5425d962fd6e8d8b353d461677f2fc5f966a933c2c20942e3) (br 30 (k 7 19 0x50972448e31b2743f8ba4b9268a8e24ec1c2863e4d97e2fe164eadc26ca95e94a4354d2f50594a2acb17a8885282289112390a4496889d5945d2f5614a50550531044b22085994531444d23890732cb32fd022757213659c7c4d9670b13659a4d526719654942e3) (br 23 (k 7 16 0x8124aa119a22a7a5eb444d91a2cca344871268ae35c7c38902688ae35c5430cb95191526cd12e5965b8b92fd329d1328d9965189a2b88116f6f46cc744c2c142bf34d328393134481658cb51a4c40942e319aaa9669ea9a8697a26c4d95663ae4bf2cc571ae3e9988fa269b2fccb2cc57196689ae2a32c1765288b44b9264b74e8b92cc4ca4a9b0a59fb2d2608e498d63bb2cb7a8ab32fe162fdc667) (br 16 (k 8 18 0x10d1075096665902689642865250d139e863a6cb328c5999d124344d8ce4c946bd1744a2dcb328d3f17f1b31c8626cbf2cc722cca32e4a92649a29481146bd444af1f17b8faa7331963457e59c54598ee31d1b2c89b2e42defe5f88ecb3f8a9344bf2ccb92685292e592bc2c658e24da2220f655645e85a288bb29445a22fc892cd323450d5c8b728d429d0a14c85d4091a17c5cc1c31e3e899dc83a6cb314acb33a4c2cd0298942e3) (br 9 (k 7 17 0x234265364b94f47cd70b09b344fe59c544c9468388526463a8531345360bd409a2a6a83294cd0b1346d6596689097104d165972468af5196e22cbf224b92cd329d20e26250afcd34c933275074550b65946932624094251b8c2f53665966224b92fcb315c559ae3e998bf224359a289a6ccb2ce2a2269b08ecb2cc6b47cbf858cb20e1748d88b44b917e44966994e90720e9b2cccb4992728dc667) (k 8 19 0xb9284d12044daf48d1366592e17e992dd1b32cd70b09897a3ca6cd13fc5447d425191583863a16a14c41134536132bd214a31348d2ad660972cca32ad02a08a2a6ca533454a097a689346d65a24136bd30cb95180fcfe85a044114ad12e5964a44126c82a856e10b4cd0228b2cbf2e4828af5f972714ca7421a20a65051a47922682988bf30cd32e4b323489408a3275424a4a568a4ca0a6232c5d4b50244d42e30995f88fafd52264d14d8a35c9962ccd1196a9858c746ca6a1a5eca5331728d98f1f0a51dd9659c2d1231ccb2e2ac85d94828e348b4f45d23622d111ab90814450d5f912598815ea653a44c6b0998f9dc5c8d6449870713298a4a839a29b2cc4cd152f8decb4984eafcc732dc667))))))) (k 7 15 0x1432fcb344c69a271f216449627184da865997f31484b138d3223e5fa64e238c40a42993dc9447cd62f8953b863c7e8623e8928661ac49d4d9274fc571ac9fa750b5f9c6b71265e555435534862647e8647d721fcc32748b1cca19ac7b5f9c71b113459266195630e365992e0bc4f0fc499fda707))))))
(br 102
(br 113
(k 0 0 0x0)
(br 100
(br 83 (k 8 17 0xaf2f4b112f444da2f8f65a5854d52e24b4728d335852991851a529c9b45f8f9234bca38b96348c975bd4b1fc51952d383a3c57895518ba49491cbca325e51c5d1f1a7074795c51a0e2e8cf89a6d17c7b41d1e65332c28fa9aaba223231af0b44d072669f9471f5483f95e711945d1d4839f562d51235791747e7e83846c8c50c1da61b4651c4752c546b925e89a3e9c95f5b53534e0f0d2a25893d11525d1e3d9ab5118d38dc5114c4da222989b4921529aca469cf454af71542c1b51e888ba3d86e5c9ab51616ae17a4a9ac530afb393e97e8c578976bdcd1347e664bd7745d3f2bc5465ecfabe0ee7e1ed5f6741c2c62a83c7d471b) (k 8 16 0x44d1e6b936a92bc44cf6b91726b891952939fd362a58e081126a922d273fa6c54b1cea4cd27172becfd3121a69c1c930d5466183692aa323cc75ec7c266464b90a2ae994da262266b46d424441947b31d5724d36d546d5226d4f47c7751818f5b3da6d4f47d131464fc8d7212e9923ea35ec2c4091a4a84ca6d0744c8f35d524f84d8fea96189944d5f150814351b4b83fa8d524291a4993e578fa41d0d23ea35089722f151466193f0747825cfe1fd13abb543fa3ca187f4bc1c206524551f868976aa8d3617c5111f5191a4793e8dc1d72b1))
(br 107
(br 91 (k 7 14 0x50e526aa1a891631b274a72371508d145198dcbc3fa369394608d44a8e96a1a2b1f2362bd1b28c51a7e7f9493a539614a5254650d8a84688d51cfe3f23252a5a86919464845b28e37070bfa9f23938aba972350d5e55e370b) (br 94 (k 7 16 0x4e9622750d1fd4e4da64858a1a9691a168da6697588b12a49d2555e48c3fa648915e3fac54e55b5442c7d5490e42c994d88b1fd4e5589b1ccab58b2ca5a2a2a72f53e66246a729a98a46b1275158d88cccd2350e2e8f2522767e45a968d9965584b9973f46d628ac1c5594f1f) (br 101 (k 6 12 0xa704f9272742d073f8b648c8f999333989f2ac852747319e3622e8dc544f84faa48157521329068913f3fc1d46b1) (k 8 21 0x25291a361027146c95226164ea64d11324691206324c6d0d1aa5b1cc81344358e6999dd2e1fd06454892661ad338da5d1e355114fd3323d2f45d1f4991f42c41c6d112643fa370723d3e12e44b549923c4f9024bc1d36b10fe4793a23d070714b91e4193f1b58a8448d3a49a2a08394a1a9712594c8d1545c60cae1124bdcd4399c6c86a2a4955794a370707144a0f1f58a8c2368910d4626a8c91b1b42d2e42cfe4449a9334550d8cc8c12b3354d2346a331b246999270b57a9c0893fa6c9f20ca76a9324789f0fea5a4297838479aa5b19c4c8b626666978d89782bcfe664793e8fc6c23e668fb54444ca96ca54626422c935388d1cc9d24d2ad524623499206368f57aa44ba2a4e810d46478a31522a5f24e688d628d1e4d94e97047d2d5751c1d62ab))))
(br 79
(br 131 (k 5 11 0x6594a2a92a46a7a868fa8c3fa86368b1518b12754e2c6a19fd733f0ce90aae369471b) (k 8 22 0x13f34d3627ea325c8718e9b85d0c532165f10b1cc8b4d98e6b2176753c7716f21829b1c6d19e7eab85ca246d21d464ba9e4fca32e646cb23c9fa9c4b94669cec42d96ad96353d39a18cb34d1f3316e588b1112b99988b08c7316c534cc26eaf7b1ab6f5786aa255b454976390b29cab69c4c6394655894962a32225b8da4a50b91c4d7228da2215422247d06b4ce463b8be8a8c73548144ac49507b17c6d2386d16d2319cd642cb286ae4b793a0ef29274fe9e94f85a2ab722aab658d52dc454ab3f92663916cb07f58d0d37270ee27657ebc93a8e5f1de8650d154784c5970b455ab1976f1dd4723efe1725bb2cafb385896f675fcd35382dd4e58d351589c6cbda429fa365193f1cd1b4cc44a369f91ea3267235c9560896aaa525254a31125191eb92aca16388da253148d1523663a665118e8dd1d631f))
(br 156
(br 51 (k 6 11 0x264712f4852349d1e428a8238a245b9565797ad12528a898af49728cbfaa616cb1234fd4d41e524a5262250748c4998e51cfc5193283c363eb9) (br 44 (k 6 13 0x5e95e54a85051122f4c32ad4248d075c8c331c44a8e7e86c7cada368fa7e2855547d33918a15552d83a74639125e9a218ebd5087b1434da9e8f9973f48c6b2757228689a6c6b53d5f0b17a889a315) (br 37 (k 6 11 0x1b49fa4e7f0b74b9a693d5c5b956a331c42d3641a3e444715384e9514694441584712057214471205121539119555235a275) (br 30 (k 6 9 0x14e499b45b942938a1699fc9494e85a2b572528fa2ac708eb3a628f94e48c6d41d721c4814c51229a9aa34654a42e6529ad55a275) (br 23 (k 6 12 0x3fa6c9312e85a268d9a6a71268ab2c35adcc32ac4993a8ab1c2ac38abd325e93a23e9b1948954888a64bd274a953841ca3512048f91e82c45722a47923446d55a275) (k 8 15 0x144bd1aa828e288a6422532810a1c2d3608e9b89a0e1c4998f9124447153aa485a7a99a3e27e83a9a51a890541d0210794aba85a7a8f91f9141622b91529a97a6e4f255d3323c7f468549732915242d348daab449385b1cc9749cda24ccb2dcc31565bc9c97142d33f85ba5cd349eae0bd5460e91a9ca1a9f0b47d150feb72ad462372947d1563a0c29ccb2dcb69392e6991f28527142d33f85ba5cd349eae2f4cb2e489274ab5191f4558e1c5110a232a2238906262889fd4f4bd96a92228290a4e91e5ea0428882389028909f9454d41ea2415074090588ae454a6a5e9b93c91b23d1a173291295490b4d236aad13a84c38902205325551f224a75489ea168fa8711584815c91f4348f26aa6a342a6529ad55a21265b986939fc3faaed327a88a4e970db1b14e85a3e8a96e55a8c94a3e8ab1d0621))))))
(br 163
(br 51 (k 7 14 0x46c68c4c899a29f9ac7729a91a7eb9057c4d0b21663dbd5f4fd6e6aa6c2c4b989a368f14d5dd234562685dcc534d5938b769a36494d546c939f8b12e58f1f097a6d0b44d1f4c89b2ac44cd34dabcb947dab5b27e559a61a69b2c51b2757226c992a58707) (br 44 (k 5 14 0x2a4af44ca417a91a62d361cc74fd273f9131f4cc8d9070b18e5595f15) (br 37 (k 6 13 0x8520e8da3e9f8beb705cc1e7e8fb547b0b63992e3fa3cc7085a6d1347c8f1a6a72e4896a94355d2f49c8ac4d6e4cd1347d438d89fa36b10a769a7e47ae60e75) (br 30 (k 7 12 0x50c91a3e47d1548e368f4944a936539152e29aa0a711a2a8a3f4d584eab7102468923a929a69259a88d925755896f145434b4ba29639a369fac458cd4e2112753dc1c48c83588b72bc41926b1538a7102b124d72d5) (br 23 (k 6 11 0x14eb71ed5709b5bd0c48e5e8fa3c42d1f4d94ed51729fa3e44d3f5fd4f1b1a6ab91f8da7f070a724d1547d0b6984ba86bfa3d2f47e369f8b734d1b9398e83) (k 8 16 0x1fd2342d2f14e49a2a5ed878fa16d30b729cc325e0e9185ba0e7f8fcfc53d1f26d6f2705f5fd3f83a868fc6c4c515479aa3db1c89a3e173132869fa6d1f29d6e2472f47d1e26c8326489a46b12248f1129fae41349b91a268fa9daa15f255195569abbc4d1f12347abe8fd0e361cc25d6255987572e43f87f8f92d8ab4c4594e4b9873f12a47d571b839d485a5e4551f42da62b70748d1f9f8a7ade4e41d1f50e361ed8e1564793124d3561174a6a6a829c4479ec2256e8511397a8699026a9e4685a4e8fb548fa26a1c6ca59722f71f698a730c979fa37073a84c47a0e2632f42d1f41cb7226bfa4283a3f1b5388f27e8dc1da22269db547b2648fa7e91adc4b9a70730d362dc29c9369a3c7317c5b9fc3fcfc46e7ad58d5b4a5d2731d0621))))))
(br 184
(k 8 15 0x9fabea792f4fd4383a2691a372929289a828891341e5eb7a7f1529e898975bd1ba1c2c9aa8256d312aeba96f53e87231aa98c5d1b11350d6261a3669c1e5227ea6a8296d5c2e5293566a36a6268da48d9977b226c78591356c46e7698a530713f58a821d532cb8ad545b95257a4a2e46897257d56164a53f2253a5562a592decb9294feb64ed4124698a26ada0f29aa894a3689a0d262469fca53a44c5b89fac54165d562a1465bd5468abe1667)
(br 51 (k 7 13 0x18f6f56c44d12839fc6fcfe4fcc7b790744d23adac44feb6b7c549fa4c89c2c2c4a32acaf6a96e1469f92eb12ae0e50d0747da222aa91274fd214d94647926b113ab713aab65858cf4a6a46adca49fa46baad6b09aa8dc7d7355) (br 44 (k 6 12 0x891465bc7f5b9730b14655c542e652998d541c9d2263e1c5312048934454902468d64c93ab9284af85a2b55) (br 170 (br 37 (k 7 12 0xb793a46899fc3fc1c5f23c8998e8da4e85d7c83cfc8da86a6a0f1f0a744e366259646d5b44d1f6a8b154521a18b923505b084db0a18a92b12e561a68cb26636a431b6888fa7e46d1e46d9668ac4812260e75) (br 30 (k 6 14 0x20daab123c8d2dc20d1b237072dd622c51a4ea9c3aa5290853a2c8f24d622c53acb0cb23d6246a044e94e2534d3aa2450ca747d6e4d60e0eab1414811629d65b444fd6e659236aae4a1) (br 23 (k 6 13 0x12342d468fa7e93a36b123e89a4e69a36b9236c32268db1cab1565b8b72ac4cabc891465796e8dac54e102a9264638653f91eb16593f46d615357246d07584add35a275) (br 16 (k 7 14 0x46936b1144711a42754e3eaa4810b12dcaf53a24388d2449028f09b2148923d6240ac298b2c5595e215615ba0ed1119918a23554d56d19448f6b914d4c493c8c2dd4669c1c91a631b9491346e7a29a91ae449a9e3e252cb29ad18a89b25c8da9c8f8be3fade1683) (k 8 21 0xa69326a96e1469fc1cb711657c6d4d53ac458a0447daa2ae0e0c4af1aa3f91ab1538a73eaa45494657845ac4a953451a1ac32bd4e8902fa9d6246469449028f0511a5153888b23d624289fac56123d3a408a9448814cb2c4cd1f46646415359f8cbad8b1a6ae40fe4bc9d1748d968f91e47e364d60ed12820a18de47a9eb12dd46b7a2669c1c53d47231965bc9d1b948a1a9f274fd1327f1b9e94d5649da63295062a32d4346c3fade163545654e989aa5ca0a94c6d4d2369fa47078fa0c3888b25c8d26d6214e71105322dc994095b14f191a51210753ac4892051e11647ac4812240d46529cfeb7a9ea9659234fd4d2a31956cab5c83fb2d1b26b07688a347d3f49d1b14e4dadc1fc8f58b2c939a68dae446636c3236c72ad0613))))) (k 7 13 0x29e9fe0d6f25225b3b83a26919fc12eb193a0e91d6c1470744d1b48c8f94a7493a369310753cd32b72f9492989a36a70c7899299d84592ecb13aa32de4e8dcf4526768da7eada4693a2715262adae6538cba7a26508abcfca346e870b)))))))))))
(br 105
(br 94 (k 8 16 0xb9294ab0ab234a35c88d1e5329893141c479167b264a3509a3391aa26cb74ecc3a584ca6cc33089e48d313997b46e73472ba9c9322451e0f73913d4663b240ff074ed2f44c83c6d27a38baadc7b23cd5266c66f491e3441ef6c69fd5731e721315bd351b41cd523619c75246ba19c91a5a4e35553470ab4a50d46cd548867236912494d4c55b63ce63e575272a4bab1a24953291d5399ea244ca3f33047a6cb3a38a3b44a93a8a93467220e810a348d36579fd93150ea448478be578feb735626b3ab61069cadca38f8999473911e6720c91325670b) (br 106 (k 8 17 0x81294734e4992153655ae4c72dc4d90e4791f23d4614651d2b1f23d6e5350d139126f651c7d6613f1f1529b63a2444ccc2a26da6afaae931969314681b63f4d17d6946c8fafe2a68e47e7264c8c42a9451c833263e4a61b075c8429129ca45563251357864ccd075443255242c7c4b8ef4723e47c7aaea5a86ce42a4a38fa0c9f5992f48d1b06e52cfe4e55553edf1f098ced530a548d2e3e83d444f886a457254ca56ea70839124cae4a327ca58f92f53a668d82963eb993907558b923d5e63a4c244a928c972956e226a75794d11f3d8919194b2d5c98e0eb4720c29cc64c92d3aa52c929ab6a5aaece5670b) (br 100 (k 8 18 0x29452a6c832545286631906214610f50d4d8854e52d19d46b90a547a2250b1c9f095599a25298e26d2d235525788f28c8326caf41cff1511e42a368388f4cd1b41d521dd460912687a2553d86c1c8d0953f8f2429464ca82a54cd7257a4c9793d2e525898a92de9122c619fd258f92f23497c8e7244c7d888dd8d60d697295158996751d9f4bd29d186bcb93dc5afe2a4b9b9a3c1067f479724888aa3d531f8d823d526d5a55711b36a5c8fa52911fc2457261924548fe5308d5c9760e4b45d1b4408ea9e9f43686d5ca942e4da549368d152954c9291664bcdb1f0feada3ea5a470722a21a629192e83c6c54a5546a725a468af25247acc4797294a9e4a47d46226989b53d1668d0e67d88a370b) (br 92 (k 8 17 0x1d4990ea6d2aa9ccf43ac34b8a1a95282a6a5282932468b2488339fc59244d62248da96aa2043fa948d9c889132535053fd1c25aa541cfe830a1a6ac2535298d8a6d0d3d88d54949322262252ce4eb1f28eaaa728fccc4e49121b7151c9583a3614b59e9a4a6d2ad848d2e0f4729a535474694152ce4a6ad252d563e99a4c5365e9095394a762de969d48d2de96926850ea428e279236af2a48392e8e47c4d54a91c6ca3446aa0ba9ea5a869d42a49b3aa343f8c2aba663ca967220f2d1743a902889b494c344c893429528d48a9c5291146ca6a3e46d052651b3914d9c8db7124b2d3a913b182a52d3aadc1d73649a5b2516e4b46e8e2cc9cc7d0614e3f912b728d1146d230b) (k 7 19 0x529429292a59d34a6d644a94659c15110484eaa1449464aca5330958f90623d2959a270b08f41cb352a231520e8894610286906a527c952de20b2996a456ea72528a91b85847add4ea90aaa7233c7c4b522a70eb155baac85a2a44566af24c53436a7b2920f3523446ce56323683d54ea33894a2b0744d06c3)))))
(br 99
(br 106 (k 8 17 0x24e8e0e747418894f9931f10b4be864c63e8f0a94499242d4b1319224ca312264ac651d0e169da5e42e2e2d289296260894c448d34da0e87a4c49396aa4b7089aa47d3f8d620c9144af420ca32dcf63e9129d0a94fa94c98fa6c4e9262863ac9d6297a2e898589294fa7327ad89127c4ece6662a4b116e5192e529525ea440fe9b1365f23d525b93a52ce616cb0a52552694849a949b254bd858a54e8be97a86a5b3109d4f92249a9562bf) (br 100 (k 7 15 0x2631f454455623691549c4c22a5492e8f1ad2a23d722e50624cb15fa2614a8f2e5c71b15d4e45f9365e8c31525ce31e51e2ac94284b99e8e325d1a2e8b9369151b444c8358a5d2a0daa927caf3dc444551e4448fc2d364196223e37c9dc6a3) (br 88 (k 6 12 0x868cb1cd2a892349d38c4949d1e53e2aea0a3e8ea5097488ea41a4ab1822d122fa7e5362a45712248ba9165946bd) (k 8 17 0x4548d97e42d97610cb3f91b47d0b44dd48da160feb723ca38fd3448aa6a1a1644d435b952519294f49f91f0b232a0c559632c8f2757e1138fa164eadca350ce49c93a9e893a268cb2d1b28e162750763089a3e7f2249d42c27543254791f44c50e3e8da268593aa1106955bd1c4957a4690b17d5749d888c35bc7c44a8c47cf647d6e51a0c4ee3e8ba674f2fc4461694a66cb9f8bd04f92a6d30c3a9224a93e895b861a251e46d333d9471f08d11e65946939d4da1846b3d88d1d5130b07124461285113aa0a1ed1a93a68415369d24c8905f9492549e169da6697a2ecbad941484a3ccc6189f226619fc9d5b91e4e49f51c7c4e85141451d04812853ea387118481284eb0b5292d4d5294953b4cccb28c5494a46c6ca3c9dc6b9))))
(br 81
(br 87 (k 7 17 0xa1b170b0915e8859ed922f4c9224b145485cfe4697a2e45ee62aa64a2b234bd3fb3a6c9f08d6492a5e8b92728baf53a1d62a44acc2cc85a369198485a5e2b11a5e888a349936c559248d5b53c6493a509a25ec2e722168db2436b5522a708da9c936481f5a315225622c5aa5bb5ce3) (br 94 (k 7 17 0x3fa0c1437f9ca6c8f0a69067f49d194d91f1f454989422528ba2b0748d0b46d1f41a9c408988691aa32136c2810d236a3c1d036a049a468aa290812a8d26553899208a7308a88c22a90ea742d4228445672813ab249111ea18e64d922b1) (k 8 18 0xb72cc6bb0c23d2685966454651cc9120438a3e9eaba53c6cea2cc974a88f528539662c2489345994a8a399d4a2a54a5968931c4991025092685a1448841ce4a126502751263aa94da13fcf8cf1f48d0b1cc456624ba3ca9a0415cafa0f7522d4e534994ac6d1a46dc6c92221086a3888d35d0a5281f44d32956430fa9ea24972953e214a514b2d08f8d9c68d64ac44fa728caaa295925b82c6532349c5391e59c2c2cc7b2959258c7cb796aba11f538ea49a16c92ac53a16b714d85956cb36847d1b48d4e3a9262cc8f85b24ab0a7255278fadd1ad513318729205052965a9e853a6685b42c4b5511075aaa5a3906546512450d58fa5a9ea1694a04a5369c6b9)))
(br 78
(k 8 17 0x65a3e4792a53adc41d965292eb112e99acc5f986598ea2723cb2eca32c852ce52116831166727c7588852a147b23cb346847c6cc4c1c4193ecb1064fc456208f4b88f1560e106711854ab112e93acdaad11363d91e5b99651c288f246b5daa35c4799c594c8c891a82d444da044796ea19caf4e32225b99671865cfc85c8d0738e3651c46cfea2aaf39a58cb4451b38e4e17a82b2ce344666b91ae488489ae91b548f44442d334a51727daa27e2247acda208fa389b2528bc8d156b8d74453ed1588d75b911618b717e4492a4d8d559ab6670a38f2d16a91e5496e7517e4796691093c2cb156d2945456d36539325b90e46266660ec9539846a6566d75e9c63221e8f2aac44b11325baf42649191afce327d72af)
(br 75
(br 84 (k 8 14 0x94b0caf23cb31961f532498cb1f50726652264671c47d2350208153d5d452ce6ba8689cce360c29ea9c44d2353a3453a231503ec447153a16952951e46d2771b241d4454491ab725a5291a2348307f46b24a54788f5b932b11964d91e0ca3eb2c8f2de1610255b2c85a3cb744844e3641a3c47c1c48d0b6bb2d4e1ae18506a74c86b90648a3c53a6562bd047af420c8923d7acb2bc1a92a47adcb385846d33a6afaae9954e65a10d2346b24968dacb10b6b91e41af54e46d3349d0b57493cb48d499332dd4532a5ba4f2d57441883538c293af562d5) (k 7 22 0x13288a9c6b21453af543099445931305e98c33049511318f68d64c4c9153a3c8917a9b25453a844354e5e92aa504916c912951e4286b9228f29c9b5eac4124614bc916491217a634bc8d4c88d8890a50acc11e38ac5ae2c458922c94d891886c95392632566d512644ce223cb3a18d52ce4e226b129d36d102671b48d1347a22ada34a1264a54654e23da2345665eb0c26ca144a1623c9f589866aadce3))
(br 72
(br 87 (k 8 16 0x14e3f88ba9c3e94f2926247c5446c2d3215d85a6686c92c423cb98588aa3cb197af4d10998c6a724d4322b136489997ea1a268f58886a4c8929d135c88a92a8f2fd13172995ec6c5fa26999722e6362e48f28689a6c4ab5c91a6689afc46d7e6b9365ca4e16294952462f94aa8b2489a4652b4491a7eb953826d7e4b50d5c89b35d135ec8c3e91e5392b3129562d50b6a270b266a706db6ca515648c945489235622355d1b5731104354c8b043a1a6d1385847a2652b556223647c4cb18aadce3) (k 8 18 0x2e4c92c46496e409724d14e8a9628d10b5356e3d9364c88d6a90b41d1565af4329f4e31965f962688b91b48d6a8bf5eccc5990e4f85b936bd444d5448c98a8cb264d52dd623443387acb499c62c45c934535398fa168a996338f64c9aabd1aa8d1f4e33fc9c23499649622c48d6a87b2dccb264d55ea2c2547529d925c8a72acb72c4d50ea539c6b94685f9c6589728d1e830d34b1ce88d254d52c6daae8c92fcb713948d4e449264f95665b5471ae4539728d22a499c65fdb4da234a694e718ea4687b38efac93e88fadc5ba92d74cc2356f151730b1d4b110b8c919be992cb25223264a3c7d8a89958afd7b1b))
(br 69
(k 8 17 0x44c7d68ac4c30895393658af424d7e2c47f508751fd1e25f1311991a2e858c689a3d110614690294962d55392317d1529c919fd36c90bf1fc93649aa592168a91522666226a649b5c5b9aa6ba7ce30479563d9ea5a112b72fcfa4688f5f485294659332d14e3f91e978e31d47f49d96429f48d97e399027190a4ca359251cab23c8327c38ca53e8859691ac92656211e65a0c4b1d48a96e83996d714e65b24658f65b8829927f1e4651ae894788f50ce4588ca64a657a28eb12273342c32d625b9355d14e448a799a5220d62bd14e29d6e41a35aaa9)
(br 87
(br 113 (k 0 0 0x0) (br 100 (k 8 18 0xa694b332d298a2254c814c6672745c89c6c27eb4a7a94b0d7354d33b395318d73bf9ae11f511527b17d6925ea3aaeb7acc8c91aa5898d546ca5953338b8a9236a2c649b12597ccd2991a9c24f263a94210298a34ad9ae98cb436aa246db55d6a9332da3eabad5a185c4d1284439184692446a9c375994b5716691a63330ff279295d1b41ad89574db6d13398cf48d88891b5e370b22e1c5414c53244d279284caa2a71ac852669197e8f3445454e68c4c5393ed78d88da36231513344c91cbd1e08d5fc957f2e4479424fb5c52a9d138d8478fa4090a4fc8c4991e3ecc44794ea56a93f11b2345622b1) (br 79 (k 5 10 0x81294952156e5c93659b44236d72e49b58966d5) (br 107 (k 7 14 0x49a544aa2ab72cca907922453aa51e22e8da9c4650540a62a0c2d3212a4ca86219530b4556ebd03ea921da3ca71129528636928855b55d4f62221444a556e48d274949189944a2b1b5eac44a90a2cd521c4612cc754c83089b549a2bd5384a53246afd261525390a4c9361a8872324c2049323cbe2f52d28cc562d5) (k 8 14 0x48d270935c91a58b549914e89c6c89adcc3085a2693c94a19158997f1b68833a868987d50c678d9528f5e8bd46d131d5320956897b1353c2f6269b5b9132275b2cc932264bd1346d4e2f666948b9499234fd62756a8588ced52cea7a3d4329ea1ccc162756acbd2708f1ee862f4d53ac6cb72586a8bd689135b97e8dc2d2914a236675ea245ec54b3470ce2bb11534a14d43a8ca26a6a96aa4a56888f13668a2ab705985912990a2a75e85987f16d1e0ea47d5c931fd454d97e2fccf0b1265e93329172409a24ca9dab39)))))
(br 141
(br 63 (k 8 15 0x2fc2356ed723ca727c932ac82b2c528e646b0c5291a17c7b12a46c54a541e7a47ce323c9327c71a9c4662a539c63eb2e9a55ca75347d516bac90671d51a2359219c6593e64a279f3eac44a94aae875204a541e7a29cbf2952341ce346ae423282adc53926c92c69abeaba2dca724cab3251ad505454e8f29ab732cd50e652a64a1418a121ccb3a847a8699d44814c45f956a19c87d29cc32fc53a3c3ea6487285ae132a732d92bd) (br 51 (k 6 16 0x4688d428f68ad356d4f4bd06571423a6a2a3dadaae88aac48924cb99e8fa5e96c48c6f2ac9f13f33588c227cb744a1671d5c58a16499c7450d5588ea499c7210cb21c8f27d12499c66d) (br 39 (k 6 15 0x12671ccc44d5c719266d1c7210649325ba34d52e4bd1f54e8588f2649f295622c47d2f51211eb92c4c9499c65b) (br 33 (k 6 12 0x42ce324c49d148597e71963571565fccc71c84648589965596ed52969a29c64ac4b99e8c32c453b24e3468fa2fd7a5b) (br 21 (k 5 10 0x659566196e3a93eb110e618c64550789a9c4fa4c6493ee3) (br 15 (k 6 14 0x499c66d55c44d4338c38cda9fd1438eaa82d5e9a38f3abe85c9b545ae8c92c4b95167a1926ba9cab30cb7354b938d1a2c57a5b13e589ae6a97b21) (k 8 18 0x38c7d2f43a93e499c721216499c66d1628594e499c651cb13169198665a877b24ce39f8d747d2338ca199671cfe66354bd2c49338e4235483a3ea29339fd34469626adb45c9aa648b9469b432d927d0de47af73e14e65d4cc350d2324c5f9865590e3a913539273338c61a869192659d7d1d53b999c7b117ba6b3ab6893234e3368fa5ee7c35d4e8f8a527d62499c721b78135855f46a92b5164a8e1bcea2468f6b93ea713e892464488f5293eb113d6ba870b38eae13e37ac48938c939396c23c9a38d1a5e8a724ce33685ec54a55dd2338e6648ce39082ba664fac45fb0aa742ce3ab90b24ce3db8abd356d2ae6d2f73e0b649a3d1f2fc9f38c2ee91ac46bb0aa72da1671d5c55e9a71afa4697b9f29a46afa5dd312e67a5e9c7331aa5e9c721b791f2c49338e4e13)))))))
(br 147 (k 7 15 0x23e9991ad532cbd0ce4863eb705b8de4d90e4f9b4e627eae99c2c5e993150cb649565e85b2f5aa2f44a3564227e66b10b3339935444726c9f1cd336497219d969338c5f8b9659ae2ad6226242a8f292059235c6bac264a72cb5e9321926d5f55d17d2de3f2d234bd6a9c67f) (k 8 19 0xa9a87294451513b4189f2dc5b1cc5e9a28894ea64998630d05a1c7c39aa649a872f13955dae5f85e962b70bdb0962d54463e50e528ac8c1cc81889aa5c8d55e8a75b87d658b95fc2c42972338c919e5e3d9322f4b96ac5ce3043accab27cea30cb94994d2f56271a4218658973112642c54e3992655b5439a4697a26cb3f85f8ea5593eb11568942c9338c8ba1671d5c2e6226aa5e44d967f0985593eb124ce30d59ca8e718cb648cb6b93e7f158bf30cb91ec3fb2cbd26444d4e55966d51b87b32cb12e4bd264539664697ad52186ba5e91a2ecb1625cc4464962990da2e4b39691a5eb549e28e6197e5593eb12250b24ce31aea1996899c67f2d88f24d0b27ecb2fc8ac4d1f38c6593e719fccf33))))))))))))))
(br 105
(br 138
(br 104
(br 79 (k 6 11 0xaf32444adc9ca8c56cb391a66958b34ae4e2649b23c9d2ac73257278fc44274a55996e5a99325106b393b28d1e0dc4b4ed4e2ce62ca51d899312ee93c463f1b) (br 142 (k 6 11 0x47c26f398fa1693a8c8f8b5324bd388b33d91e58d0b51c1ca39399b899a3e5689c6c4e4a90f56a64c445aa529c952b7) (br 100 (k 7 16 0x28d1141caf37137a6931369941670748d270f69a16a4ad34ba44efa2d4959697b2925254d3783a044b8a95396a518a74dd135797b1b098a531b3697b4517a83a370d07f16d33524a8a0ea09b483a154a4c9362554659836a94810da2e94a59a14995797a098a0e73595262b9b46110e57a9d528f) (k 8 19 0xa94a43fa3f0753494c94b729294c6c266524b50da08b88ec250b5a09457a88854d494369aa50a5a699b7159481133292b69b93626e3ebd19b113384e9642d467a089db8af54d13744d33290a92669aa0a9413555195323c9125a93b1117819e82b8af54d295111e89699b41535291465baf51125ce49cac22a4ab1555f4654c95286adcb3948184a9a6ce5514854a14d22672909443d5f4479e42ce0e5ba363ed557a153552bc9d336227504967f5356e0e9b8258bf5397a765dcbd17b378d92f4de4e25e9bce54789a0c9c906a28cd2a4ab18653b144eacc336d23fa42b71364ead6220754c92a629b4b50f45a9757d17d4c96a5bb342891e499529d4365241ca94bd390864d9339c969a8d354a12a5aadcbe8f29923ca6944909f57b2b))))
(br 100 (br 136 (k 7 13 0x11249ad49f1d4af2a441d375151b2b98ead05f23e91a5683b0c9b5690b26d5e54a3c5a91d4f5451b5335488f56b144a4e2628ea46912574ba46c654c8ca9074be5257569071bc54e54c28a2ae974c547a9c1968a5151e5357d2b652b3) (br 152 (k 7 12 0x9d89b30d5b26e63cee5f1f4ad0b1668fa5697ce44bc5cd8b9da5297d9d4e30cc7495064bd1d958538be478a719c9f31c8f5698b3b8fc6c3889497c6f14f2f47d6a19a548b68f5fc6f47ed22d4bd2ecfe4a56346c47c2d4707) (br 160 (k 7 16 0x57c8fa6693dbca74b486a4c23d454dcc79d8aecec99ada6628b855652d29e26435375164693cbc49e5f75053cbe2651a176b0679b8bb84494ea39d91f0d4dd4515a5ab1c998fa162b467215594b49989ce447936225458994e59c9425f292a685c3497cdd6a4353f4a53754d0b519294ded307) (k 8 21 0x6d13941f2a94ad4316725ee336b0d65ea929c96d94b3a4a4b247a3f251134ac71b894551d6b5955f54d0b236b5abe48ea646e8e5e58785dc44ad0b48ee391476720e24ec553351248d0b4772339ac82f6e2b6d945ea7685a471b8c91328c5390689c6e522ab5d644af91a5e861932ad2bca9314b329cb52f48db8861dc6cb39474b8a335922693ca65e4fd5551c5196a3fd24518fe3356b3983a048d94e929074bd1b496524969215ab529e72146368feb4a3c5497a8ca931b1cc2cd6a45a4a61ca456b1cc22b4c52ccb52524a546a71088d86192c65490bd2a58e3fce46228ca92bc9ca92b55742b48923495518fe4a56aa2a9c8fa1693a2d02272c3ad45a98f6b22c569365391e8fc94e351)))) (k 8 19 0xc52637930c98ccc388c2988a727d024cad4bd08f2657a4a51d23a5dc1d8b2112d574ad485322b50d94a829c8a2a6529a68c51fc892ec491766d2665358a4d8811c5213a976a95e897a728da5215a7127341a6a644ca42751323caf59b1917629a49102c2df441a2c0cc8b4fd9d8a3a85d93ea71129b18699ad25a85230d3323ab52889d4f47d4cb15522744cc9928aaaa91072cd020b5655365208d2fb16a78d98e2bc9b4cad55a14e4191e4db4a2a6fa56a825aa64228da5693131552510beb14af4c9464795a5918a26459569842ad4e549064795a6916a2747323d3271106478b55689f2b47536820d3aad23c9b549e42d57d505324191e4da059b11)))
(br 144
(br 131 (br 143 (k 8 17 0x1512e6bbd1cb4ab2aaa8f3f141488bd9597625ebfabf2b555392ed47398964457f60d5f564aac14bfb069cd0457d8329ddb5c953474d89294e25d1d5928e326b96ce57410b595c445094ebbc592f57d594e5412ee9f4b18ba5a7e52d3f48947bf82e536bbd1cce09e3f8ce9fd1d0613c674fd4baa87308f3f86f2a4ce9b2837730e575327e9294b9685ab16733164b30e8e29d2530c61d7cc5dcd3f54e6a28aa8d7d4754e531b09909b94a22a0ce45770e8da7ea5cacbb0962d536a79868dd1d722cc959764d702b9446db43) (br 93 (k 6 10 0x6725c1aaa92650e17cd54b96f3f0389124ca1c972de7e4f26ea0897a1a4650cb92fd3c31543435722dcbba6542265255067e7f) (k 8 16 0x186d12a4549564c99ad51525991eb92d4a29562a4992accd08f54a5ab92d54e23cab29d122e53f3fcf42cd725a8b59ed442d4c33567a9309ca3b3f57c475639f95f0612ecfd3d5f2572f4fe8e2d4d513ad11ab113594113ab54fcfe334a90a95b99ad511e3556686acab92d54e2a4a30869d672398a723d5229ccab92acd5132518ceb549ca49784eae49ba9e46f57294984a6be9faffbf25ebfeacfe26535664259226a933655392f5551d2be97ca72e23a82b446a932a12ba61a9eb9c68911229fca44fe527527e4fe531dc189ca3a95ae51329c4c8494e51d17c75335725654365bc8a1a271d15397a26a1d8c978de9f91e6acac54d56a24ac4b19c9494a5eacaa989633a4739152949731d9e91329c55926b91364ac91afa3cb193661cbc67c914792f4f4fe8ec5))) (br 130 (k 7 12 0xa793ec7a7f435fc9b0713464a6aa8e5bcac4f8b93456e14e99aa4912e5316a85b49b59d0d2b4ccb4d2c4e8fabe99b3f888b4ae4d192c7c949334a6565a68e4cd515282fcae7e18b3f2954e3445d98b4ec5fb4ae44ceee7b13b17cc3538d641cfe3f1b) (k 8 20 0x141167290892ce522954e272a52ce3eb726a11a9ed1d7d5c4bd17f9ccd46294f1d5297f4bc6cc29414d6d3250996295e5b9725393a54847d4ea928566d52522bd7f9c8fe479aa2dd4e4dcd562c8c8fa662a58a5a8d118aa718353932689864968617caaa6d5962e96506a71f4cc52c6f538a72f906564b9d563f2b4bc4ae3e94c9e7e23ca749d134b8505694f53fa9977a192529d3f5a69699c7c57afe50d274ce3f135993760cb344ccfa6e93a7f2927f3d4ce47110bfc6d8b191112228dd9448d7245942d56291b54d23504d54467a224b34ad2f1aa93a9f239485ea3c5a97aa32dcd5062a26225ea83692826a8b52f4d1684b997a963f0d)))
(br 153
(br 130 (k 7 13 0x2728da448523617b1b11b49ea2d58c8b346672272a1c6662a915247d4e4785347d27553692268d976b1d44b7abe93ce58a23c4ba62a76689d4e44b8da3db3459ad5331101451259ce52246d819490b47e822728923eb325659ac73f88ae45251f8d91d9285cabb2b256b551622d1) (br 137 (k 8 15 0x2cca8923354946a859ab52546ea240ac32916194a645995b2ccb994a844d52f9cd04528d55998646d2e4d422d1e40932971aab32954e8f894a3ecd1222833542ce4b54f525449253557785b246a992324d5ad8c956f0a56eee0dec547d0b1fc5a99289a68619565a9aa892f856d8aa69925aa7c4eabcf627cababd2715293abb5f2f6aeacf1f11d538912a58a4ecbd662ac7f29cc32be97b145398a44a3663b252f1119a12d5994ab93548db354e14aade3c6f1fc50a236f53c356b652cbd8a51d3753ca7dde17192524e92912e7b8d8c923a7b14c669744f9865792e5599c4b99a718882ce7295993110cd42ac3294b532d1) (br 136 (k 8 18 0x11e43ac767166a6a62bbace0fc5317cb39fcac4e51d98a9a146a79fcdc2db4daf95f4ba625a47b13d53a9331b39bb15f545196ec9eecd4e46572a4cae7e27ec7ddc95e7c2fa3ee65254d4c43252b4754f3f9b8a49728f18677a1c6d2f1764e93e2a6afad89cd6e5eaf89f1bc2ceaeaf958a4ade779bc9c64b6e4f9834a672b1832453ce6ce9f94c19d1d479ae6e4dd2fcb9373b852597ab8a3c793e2665ea7ad82755e4fb3f6749d3f1332f65d4559c8c34f7356d53a6b0633ec38fe3397c5d9723d8a74ac4994ebb1769f2fc6c534752fd0ca3bb82ee3647a865373e5f119835df662635f2369b9734d2584fa25312cc7b18356ebb431664eaa6a39386696a54d343b91e4ad4e5da65871f) (k 7 13 0x17758c4a48ea53395344ec951e14d46344479aeaf4f0a6a4a8f55e9f7313e272aa93e872e6af478be2bd4f17c5c9928f3594d46cef372beb7b3ebba3235525272a6a4aa313a9ca9a92a3c68d5e9e3572e28f25b3acc4a5194c67227f29465316a8b9324d15364b2b))))
(br 150
(br 140 (k 5 11 0x2b646ea2c5272a3a9a13237916d525689ce6d68d88db14c9aea4b0b0da5c9230d) (br 100 (k 8 17 0x14e8f17c9ecbc539fcbb2564dc1cc5f9fca5238392b22d296ac2c5d88f17c9babe172526e95c9c17c8f9ca4a13661a3c345619c848b14a7d453da0ae426c5d94ec353eb6bd97b91a1729122c6af6d583c7c6a85c95a5f54468a86bda9285ca46293794a1c4aea34d83c74a4a62b385f2bd4e4ba4642c5f18a21d4ecf91e7f1bc94a631f83c6d3b129838933148d56a3614e4596a68a830b2eca0c7c53ae2a09166896b2948840ca494d25416689127a5da5650d2f8fa1741344da4f462a7b0b98c3468a8246cada892f4ee7a3a89f2d4ad2e448e0e97a36a714f65579539d65224f4134447a36a71ac758f93711e3ac94d541e1713) (br 92 (k 8 19 0x4cca42d60e898da4a61aa4b0d6b4940da41a9c24c679c95ab520e91a7ec353e525294f6a889ca50b8e861a9e1aca6b22d4cda4a048f9354153d11dbca9f2983894c1e921866396a3f9032926a94c7e2615a612a56b496176108e9aa579454e5a91d415024c8d89854b2268ea0a86d3c8dad4c291342cda999486ade56b2d40c69a9920e868995aca6e24151b20f290a794c4c4cad70bb084cad65ac2c4156ab090da7ca692912960b3a7ca53d89a564a63e9388ec1c83ca6364d45aca61a2d5295ae1692d4413b0744e3e204a52d4cd275b585a8e41c993558a23e92a4e89a16a54d51d3554da891f4350542c4999c85a7ea684e9848583ab493a16bb20a44e1642d0786ce450e0e93a1689a771d51e534123e12b4749149c7c9d23ea7839354a61a14e59ca60a3349f92659c1c9ca8c1eca53f8d6b723f1b49616d1) (k 8 20 0x5194f5e63e53e470720f1b0af2cd4e61849d4948aa34f123796296b1308f2cc8b314812d6f30b14752529918fe4992b24695c1d2585850522aa94f30e7295c1e3e0ab4de7234952a488142c5d94c1e3a48c2f8de3f97730ede4a4c38fc1e360a994ac29b9563f99a57987394ad1b129628fe53a17072172523e85ade261295b9465795259c2c28d254ac9b5a986931865491b94932a711d4ae0ec58295926a316833916a6293b2986b44a898a18a991a48129abea948dc7541858c582a1b31))))
(br 156
(br 141 (br 104 (k 6 10 0x51587291871f51c50d478fddc4a6d283a6f1324698956a692b5cd139498a24e669874d14f3f4c63f1114b2f444d349da5ea5287078fa7b0d2ee93a8ea589395f719b82fdde0f0b) (k 8 20 0x12b4150723f132ce8589fa8f1f4aeee9d9078993f59d2b2323f946a2ad3772bd3b0c94654a4ba0f13bc806a1b8d2a486d149d26283b3451eee25f4759d2b89a7787d8897a569bc4c9ba1c95abf4641d1f6ccaf4ed370ff13caa9c5ca2682a2211d86a0ab94c447e1683b248fa271153d742be165da7a97a8e2bd0d59d3b5395195851ede97a9e276b17685ad620b3d4a50b05f9fa771f44d07539bc1fd69514c728c628f4491425520a6110552a7e5454583a469d5c882a6288da54531ca3549054363223e851e444c4d192d251c1d0d64841d3a54ae5314657a2634528d9ac32268590742d0d10744ec3055ca622632b2fe35a6e30d3f5cc7c21cbea688744a464a55ea729b138882fc7d0b41d1322652a0e51a9d92b510742d135c9074fea20fe5aa8b0744d4298a3325)) (k 8 19 0x2b659a56a1943c1a5ec52a663de462a6f6f26e45d44123add95555b6869bca49fade2af835ad53a7957244b5bf8abd4cd531d459585f27c2f89e4fa0d2b15e6b9bc2c949299f9259ab36c98b2aaab8a6aa2abb5b4de2231d459595d506871f23e246a0acc3d9a2529671f85c7468891dbcaf4bd1f8889eda55b35eb7c8d352d652504c992c4c44c995754153d8aa8a8e8fa4b194ec5ca628c8224c526eb66551d508509724d9469a24443a8567114c4a52625995a66a7651b256a16b1f23e89936c94651642d1f5148fa16a694a9892e49a8c1ae162246b8fadda30d1661466f2d489a65255ca6256d135bd514a6223163305))
(br 159 (br 141 (k 8 15 0x1a24c94e256d16059aa28c3c7d4320d5329048aaa62a9c6b4748350da35128aa8c643156f0cd546573d27a335815a55195887b9ca54e4a55141861aba68a0e8619aa2cf5519b93715a619a26396e3f9374f97c6198a8319a28ab4e1c64b4579574be6a5751c4961124bc586d17c8961a9e3f111770d161c9643e2c25298e2ca514c96cf8bf1f5385f21c2d54e398f63f98e5bc7cd62a75d29d0613166a8aa70c953ad55d106d19bc2c10e29d9250ad499169416a2b09024c992c3b0cb094264de45a99aa2c96522aa64cd4a3993294748fc9492d25a20475490b5a90b66b24b0a4a4cb466307) (k 7 16 0x474d126686b0ca44184cae4d55985a9a343145adaa2b32b72b1a2a0aa33762892aba82b1f7f1a37717f4d96e59d2c2e4d55a4c7a596f831328e8bcad4a9576e2d991dc1d6c929a25c6f2a0d4c63cae3e16a68a6c5f2cc19b5b54cb95a9a31f4de53110c5a19aa928c547d2988c649483466e831ac14cd641cacad972a488ed7b16bfa56b3889ab0b)) (br 162 (k 7 15 0x15b345875058a9b83795f5b59aa217662d34adb06afaccaeab74b283532ba62a82a9a4b318fa531123e282b95d93b0526a4a4d14650d2831162a7a22268a763f13125649132baa0c7c5ad3e57a3ea0cde225351194c2c2a261c7caf63e320a7346f292c4e523456b5762229d434ad8f4bd774b8aead7110a74963e3254b5ad9f4966f0b9892f919354152552454e3e34456c96bf294c60f1b) (br 165 (k 8 23 0x16b2956a92979aac916e97b449589bda4aea569bd6c5a9a2286a0ad6ba54cc74a53754d342eebb310c598b363e578346b729129ada4e5f1105769a92a8298c7caf8883a98b1f688a19ab1f2bd4f94c1456c5aacc5f8f95e166d54945fa791f2be6f0b1928f8bcc7d290c5c7caf55d5f9592b94a4e9a8b9a18c33456b9bd345363e7b14d8f94f935dc9715d8fa7b3148e224f5515244451329828478ef3733e93c7e1618aa3a3ed12165da7a8fcc60f1b) (br 168 (k 8 17 0x129464c94bc2ee2282a164ed044bcb7899294da3e8b10544d495352f4de22a08a0a6f114bd721671144d9298ad4292b51729d88a628cc944ea4a9790d29a35a4b0b5bb449aa4a25c7b2dca6c35254744953d8fc1451d5f8f8a3d366f0b062cad553266a8ea4aa4a869bc1da21a2cad34971555b51d6893547d8fcac1c57d4983ad32508ec1da261a4b0542e521933711f1fc6f2d5256491d68c1d0d98894c4d0d414c34963229ab529ac313d49e9b6b57447d6755d2f61af2b5aba7b25e231b) (br 102 (k 7 14 0x430bc934f8b544cb937c4486a332f2228ca0a1aa97a24c589ca426b2989a3295d1c4ae2282aec4d65262a1a92cf432525446264c6570b22264a32949194495d1468ca0b531ab2b98c7c1a3295c5614644f53746571368f711223052530ba689ea869b9538fabb1126f0b9884bd4e62aaa5dcf52951d0b50e46186929a2c78c38f8be5bd4347cdf2908f2de6f94a7a5dd260f1b) (k 8 19 0x4448c8d14c60a4a61622c4eb448fa175d8886496e62972a7222c3344284c394a625ae224ca4e4c5a26d09994a22852229d08fc2d138c9a29e9199891f2ed0b88d7482a22bcad64f5a24c511aee94233872e54e44586b586d1f5a2446bb9911f42d3d8890b988a730d6d18a7d2f63229c8fabe5797ac394e0442e5298a324a622446bb758daa44c55a9796e494b7858a1ca60a4352b8989f4bca4a6eb4ca4ada8695a4c9d256bb2269bc2c53525a1aa695a62a0c7c8fa53a505f2bca9a271f9b90b2ed29a48afa1a5f8d11f495299b9294c525a1a5ea0e06224c41125d93b434c63e85c46ba226858326de5d9fc5f2871f83a472911f83a1b3108f98b374f47ba691f152a798a471126288d7636b5)))))))))))
(br 102
(br 113
(k 0 0 0x0)
(br 138
(br 100
(br 86 (k 7 13 0xae5ac6c8131c6193243449538971e481589269b089dc636a6a52a892f9893744d1fa08b131e232718e31e7e2fabe21a63947394451b5784da04c74fc2ca88e231c8f88899a2e754b66222e758586391f1142cc21c48fc45314a48f11e4953aa49298e28c8f31c71a8871a0a621477129b49184714356319) (k 8 15 0x11341c83a7c31ce226e899cc54a050d4c87f83a6c2b71749d0b28a23a1a7f10d3fc1c30cea58c7d36a30a341c6b5a97a24a8fa8d0758976771463da0e6392a4c93e2655261976831464f828a1ab511797a724363ea3147074da2425c83a468f916a331cbd226af27ca94da3c4c51f8d8ca46c8dd557924a8586f2be373127ea8a5a2a258ced118dc7c8da730d5188fc6d291370d8390722298c6d0d3d898931185118d924388c2d0a8248c353217b25e36278b1998711b48321d46194bd4595ea9107588af5466288a348fa0e7f14d28d25bb9623791b8fc651ea72361068d912b129c48d291cc9788a7247c9f8daa44696d46d394494eaf518b52f4f645c465625e8a58dea754c6d1e236b54960ed7))
(br 104
(br 136 (k 7 17 0x11b49caf09b91a1693a0e46d0b41d062c4b72bceb630751f481274cabead21e96b71292d285492b4d5e5214c53d1a6fa289322bc972a69bc9ed252531494f24a53746c3d27d6b2b11f4c48f5498a40885a3f694ca825ace425d1b23d0728d6213e4591ea95b8a96290248d3328d6a146b72bd2ad7) (br 94 (k 6 13 0x41ca3132519969b2268dd4429e368f93f46ca72be4689946b708da6e95d8d5344d231d56e4bd2b4fd962451f51c9c51a6628ca79f89eaf8be44c9929d1b28d5f0b) (br 88 (br 160 (k 5 11 0x44d3723ca732d4d28ca3ae3254bc85a4a9793793a268324a5256ed7) (br 166 (k 7 14 0x8916d44e64610faa915275264629073c87a35c9f5a8328eaa927e49aa99557e5b49032aa6aa2a56abeb320ce8dd557d2d4923ce2491e049b93732ca341d2594da431581328c23e9323adc4918c58a27d25a9994d84448891d5521d4a94b65351) (k 8 21 0x151514b50d8925994c461546eab4881b687d206c25d4555064fe952d4ca4a5d0cb23d515b6c25858d4c9d413289ab98158531544b51e65e929512de0f65096a650746cd4a3683acb7594a4bad1524ce8407ac6dd4490493296ab4d8499496539516a0a34cc92a8d55911066ba0e92da4b52e899b2d2f1af1b23d0711b41eaa4fa64ea44c3c96b2f13ecb494a596f07b2e249891b14697a364fe0e5d25e8da2627c5f65d844fe0e4ae37752aa4fa5a9994df4ba8514ca4a169beacb7513a28a5a99496520751a881275651d49292ca428a65b92524ce2599b08b496b952ab651d69216a71496a371))) (br 166 (k 6 17 0x5ba0e55596a907d35c8f5ba442aeaa288f296967314439861698a1a8a7368fb55049b49457d0fa2c92a2ecb652b892db085595e3898a3ed54629e45b8d65398b2da48b7314c32be8299) (k 8 17 0x48d847d2249ca0525ca87d25525107254a35aa048a24481314892bc9d2eca42490292848a04bb8904ad8441ec281065548fa4492a2bd03751144098a4495e4e976537d05a80b4ca5aa82408fb615d4d292e565210b5b4c5b09614085b29bedc423d5e5aa0e5bd945848b0ced88fa915b8b7092654e5525849d224b0a72a96195e7514665a0e928b6b2b3951e5a4b74a1b45b8a76295e5daa81751253adc5ba5e53b14c32724794eafa085b98a57883149741746b29d6e6298623ca757d0712246b730caf16e293a83bd552d19741be8b7314af16916afb2d05a054ce48afb412d2a0939ca946e225eb0a7283d541aca75b95e61d06ca99)))))
(br 88 (br 136 (k 7 14 0x2bd271cd2324c4fa0e4790724649a7d9611ec2a42915389b45cea56d0741d8c4ba0e49c974d9064791b4c527658972bd4f2b10b398a651a4628c97abe8f99851cced6252a9247494854e11eaf49c539231b086a38b8ab4dd295a52192949a0b5c11e590a479b48792674a274790eb2218a8240ab44195abb) (br 144 (k 6 12 0x44ca735d2b49c564e2c4cbd6114e97a3e9924e8ba3ea3266519415ad3393a562d5274cd6189a2ecb23e9594189a2f25125a9a2e8988b9cc45d4e964a4c35197707) (br 140 (k 6 10 0x1645195b2f1496150da098653adc99933939279f98ecb33e4b8a331d865c4915148f9aea3b58af6e53f5ad3713238aa4bd99c6ca8ad231c621ae65c6d1328327a4971c297b25) (k 8 15 0x2f4b4aa4568ad9796aa3a162ecad8ba6645e4b5917a868bd2a585436cb890995a616ac95997a76619752b569564996862e92dc48384ce65b917a55abeb3a1b895665e5ae768591b99df4b08ba2a69a0a4cb225321465dc1ccac6d236190719f8d95ea714e4cad70e4fc35cadad95595cbd4d27e95977072aa98a571b8b827d3f54b2c54a3c2a52765a8d2f2b481998b516ab4dc44daf64b292d692a6695883d95258bab2a9a8e46caf20e8d9464c996b5107c3b2ac319627ec549e364ae0f1707f49d9635d2b31637332a22d5515bc9653490bdc4ab2b4a9244d27205491174b5615969222b324fd615e91786b2c4ce2693cbc85a272524a45d5f49d13a4d365341)))) (br 140 (k 6 10 0x6914e61dc55917a3aaf261d3461a665eca4908ce5d9222ac8f4368216165a3e95a631bac9334fc89a572f0a74892b98c6d259488f08fb5a4a7114ebfa443995647d069a99) (br 136 (br 84 (k 7 12 0x7f25caf23e5392632c9b29c40b5c7dcaad45591e4c93a628fa5389328c4b946a75adac27c752b5969c8cb958ab32ca316ab4ab5ae8f92b47d1f330931973348e5629c75b18c52bdae1444cad44e9e55b172568fa723155ac3) (k 8 19 0x1410c52dc75a492a4929a988eaa48bb29164579632bd562432b15e9f12abb2453915e5591e4eda51a2bcab13e5d882164af3089d48a377229cc50d43aa2e412ec91d2826caf23cb222b0a4a8a726c8b49e428dbe899906ab4dc659cc9d4e44595e3993b6906d2551a2eb2ba5288579569f19c912b4bb4e6821569127c952ecad5aa645689d2b58a2b4d647a3e2c86197662a345d98ba512146df4ad09db4b4a515046292a56ad53269047d24a4d04d22b57d2c9419c8af116b193657aac2ed6ad2afa538a31b11a28a748f4c9c42556a5d95a26ca711446936a096a3115616892478e26d11e3a95a954c9e45a96e09b569867923e9cd04628e24aad53281)) (k 7 13 0x155144b50b72645213957eab59288a75aaf41048929d7a8d18630ea2584ad989229085691e558a25aa4427cad3c8a25acc42896b214c8b508a4ac99be8ea911222c9444122f511065391f213488323c8bb5c8ba6d0229c4494eb51e57b29))))))
(br 141
(br 131
(br 100 (k 6 10 0x518cf1f4f50b142bb27a5d8d78590b35e3f310c345c5c49531a9c479a96335e16142a896a4ba9cb154ca4588912d49ea7ea35397749) (br 104 (k 7 15 0x50e7f292746b13a5706b47aff970a918cb794a9c54c6bd5d4357d3f94dbc44d7f4dca74fa7e2528fb7b14588d5a5d570dc6714e4faf9211b49152c95b7afe16eb12748d314a74f9539fd1c3158310d562d89f255164796e538c629d464ad86a1c7c2e5572c4b54f9965391f27d470b) (k 8 17 0x3152298942a8a9c8f912518c253ad48fb0c47c5c4498a4d4c59489d1d51f23e41a564893ea720ac55491f1d45193ea718aa14cc84546b25486935ca1a6461aa492d668e2ee2e27d4791890add0b31447aa462d6344d16cf9632b546a8a9c116c5226da899965094eb50a35166a5b8a762952c311f1726a5bc965216f27e6a29d255b89f23ca754ca6920c5948a785a6b7926a2d6176b252a8a17250d79f8de47c5e62b10c550e8e91a2e9a90528450a9c50a42b5177174965248d350bb5396a92ca6c22571f48c92d1d1718a1479f53a2e92ca6b245cb524b29a88a196b29a4891a2651a9c6f57450a5b25176659565191253ad672b9)))
(br 137
(k 7 14 0x13b4724c4fdbc82a235f15f5be22344939ec9725e8ca26529e848a8b190a1c696a48ce4d12329a96f292526895f4de23334f54e2ad452a319252a4a335f232289136f4bd8a34539554898f84196f2934511464928918ca25634d)
(br 130
(k 7 15 0x26685c6499c44d1155526666190b2ab339b8834a453d1c556325498b339596524a83a191914290aa240d64a914eb90b95d8a7bfa571118692ca4d1232929325c8994964268a263e083a3c65292a28fa531118ad16bcfc27292c2c50922bb2c2c52c31f0c7515423c8e244923518c844ae3516894330e1eaae55a7e9b996a4a873323254d44244b95d8bcab28c9b6566bc7e234d)
(br 134
(k 6 14 0xacc453932450e8e85c65211624ca42315274d67a54d272976f45d5f2be162922d512b1272d1466a3310a199311525219e8516b319284b9594bd354c93468e4c51929cb9a86af85c8d1f)
(br 139
(k 6 17 0x15ecf92b314b12eca732d675253726eb3d46be25edf4d15749d43949433166650e7b3114ecfafeb7c8c628a36b8bb2c6862869bab53d35d973f15f286af98a5232e7f0b)
(br 136
(br 145 (k 6 11 0x5d8d79ea6227cafa1a6e65ad427d624f54e5bd8a35d3985b445894e5db0c35e165dd744fd2f538b3aae85abc8cb66bdcfd2f6b89f5bd2f4fd9733) (br 152 (k 7 14 0x32522308f2509622fa9128cb2d5d32293754e56a3151961de41eccb5a946aba8ad11ae2e73754cd785a56256b3d35654d63e4d67b6b196a19ae13eb78a37f644a296a51a9c958a2958f9359ea935d15f65d734ad4e256a7da957d191942d2aa1895d7c6bcfd9650d5955d4d9b85beca94a9b432de9fb169333) (br 75 (k 6 10 0xaf5bd27143b194357a4f5f322b9afeb39961964accc6b2edae14641b5cc353cfc4fd8a538d75da178513d6591e4fd676b94e1973350d278c8afaaec7a7f334f65777) (br 61 (k 5 8 0xaf23c4ce569b93342e875f0af35d778f18631caf2dc8395899cdd2b5384caec6b29daf3f) (br 78 (k 0 0 0x0) (br 54 (br 187 (k 6 11 0x54493518cf1f27abb1970b31453845a9e3e5b5514f4b8cdd4335d764dd674f543858912a4b962951316334d) (k 8 18 0x5bca9c7ca1ac75f2bc4ad3554d678f91e5793747caf49d6350ebe2a45cd5d8f95eafa6ebbc797c4cd4354d194de3e2969bc7f1e50d374f8a767d2758ebe4309f484b90e64f96e499ae3e30d062ec4b106a311f51e2cc32bd4e232a8a9cc56b8c529d973f2be93a3eb3a969e9339ba32a19b328c9bccc62d0e7fcb2dab98c59b91f2bd6f55e7aa1a325b53d465439485db5cc32bc9b919bfb23b3233a92339f2529ea6aaee2c95c9e7fbd2a29ea6aae89b9969327ab6a869b9aebb23eab996b3abe8ca6ea7075cca3230b169baf1738f99695865cfe864fd0b32ca724f1faf96b5e5338ce8420d8b5cd7f5b63e4fdae658bf95e6bcfccb5b6861aec5c7caf2bb3f49d2f95e4ca893f256afa7e6ac7d4e29b2b545194dc51532489926ac7d763225a9534d2e519628b99a33750e1785)) (k 6 11 0x1430e64cc4f5d98e6196f1f1161cd3e57b5c4f51950d2685a66cb13e30c9f4390619caf49cac31933459335785324ccba9986a7)))))))
(k 7 12 0x9192662d5f14d463173f316b1a7ecea71314f8be28ebe9fa0c2c75d494d14195f4312721d3e2faee27c5fa692e27c97af868a67314e4b92672914f199fb2c4dd279889492f5749d5e464bb4c577c792755c8b2aeaf5defe535311124ba7eded72326884c94f19345299f84cc64d14f5294951229c5a9c453b5441adcc728e631f)))))))
(br 144
(br 131 (k 8 16 0x48c2f8fe91d1c47a9f3d0a6b9947a9a9ca98c653c7c3452524a71a9a56b194927e862b851d625e96e1cd9653d4c4f96e53a0c6330d6345cfc12d94acab5d3d4745e2653d835bd47919475fc9f95963306a4d0e7e5bd8351ca397aa74f4a3c8d43a5a5c52d4348d621069ccf54e29e4793e45cff234fc0bede45d0d3fd0e5254d4b8fa8c2fa3e218a651851d328bae458b5ca1a189eaa28fc454718729958b1a5a5cd3ca7a7e46bb) (br 137 (k 7 14 0xa90b1c491a4cb2c9393257d0c5b91a55d334ca83394942a4b529e2231e4a5b894a67110c55598e6196a53b2cc18b1a3add25b487f5bca751c5b99688ca488996c725b33c9888a72c529d4728333c2a5ca794eb7a8e14720efe4b96e7f16222d8acc93a9f1974f9389f4ad3951ca193a9ea728929d5f23) (k 8 20 0x949966ada52f4c424e5d98ab1163654f4b95856e2c4b9658a1ac4a76a98950d273165f232a235e66948a9adea2a86c52ed299f83e9529911687152755c44dc9fd3d2b52d39526cabe94f50d39526da2c74fa2ca44a571a7a869c9776f163a7a965ed439fcf49b8b9d8cbba7cce47110505726294ebb129a9a66d74e52b26aa2a4a5188a631f0bb0cb589ab27a3a3f1914348dae53d43b18d748d762ed2f17088996c50cb35d129fca53393898a7ea1b1533958c2c44d52c25b850aee865f1325cc949fa4a894c63f05)))
(br 153 (k 8 16 0xbf5f63caf5be6232d2e535439fc2d2f48d1f12e15a92a5d9225cd58c9a313062a6e1fc63d34f69892f2b2c63fa56588974eb2c4cabe5bd45b4a5225e9a25ca32ec7922caf98b5e22146a197528e624ec463e24b2b32d1f12e57663118c95f5bd2f35e2e0ef2b53ca7a6ecb097ab996d7858ab16c8b2bc495196393e1529f3f95e890ad264d544d6c1ac5f5788b659ec3d8ab3b8be464d165a5e2629f114dd1945e4727) (br 156 (br 147 (k 8 22 0x2e44deb6b7ac62635ba9a8691b1462a74a09164ed444de9ea1ca45fc91b5cb90ec5c91c532bab59a25f1ac7720c6497325ad8b9504aaa62d1495960bb31ccb9fabf532bcb59969313665a8c68a62aec8e6e2ec932bc98906a32a6d732e9e26299494d195c2c5b98e0670ad7b4da5663e4d26106894c53b51a871f05c535b4a24aaad29aa5c508b2aaa6b4d16b239486b25c3255e4993e6392ea114148d7264d56161414b8f691c44515375b93a5095255b443f98eb96294d8fc4c28ac5544a1c7e2292c6442c9d314bb4c91932d16654c92f56a5a4a1465510b728e529ab4512284bb544c9143290939498ad14652e0a12b616c93552f18b1198c344ca7e2d6aea9e92d6d4d4fd729885aaf245a82a7adec518a9d18b5129e9fca6225754f5452551e3305) (k 7 19 0x14b2ec48c714c52b41d3720ca735d922d52b48ca75057224683ca54d505352352b68c2c4c61668c9441e7e41d465d98f1f14750d3764a3e3260e988c725264a6b075cc3491a9a1a329505353252e63c4c20f0d4952b44d7298c143553585a2719)) (br 159 (k 8 19 0x10747d4322ef25356a2e3792d72a2056368a830b12b50617315252509358d4b94a92a0a47172569b93145daa45d96a1c645054f94a63050b98f83a97c95ac624d5ba1aa631f06bc8b2d0d53b7a46506a2c515b4ad066baecad8b16595b54d43bc979689695469e50f0f2909331495aecda1935318d432564f9166ba4c3190649a8295aecbf1f88943494172b1a898a54d5b4ae3e53e53118c86296291aa264c44315238893ad7286589ae51a46cb8ba7a16b48d413466ea78c92ed7f8fc4431d3788cac98a566fd2b5ad7f53ec64c53753ea691b2c95a2e26e2294a9e65b561727) (br 147 (br 136 (k 8 19 0x2c72b50c8313250b5c63ad212eb7d251913254aca68cc5412a8adaf2b49ed3125d2f12f6f33898a6aa2aff5b2b78d60d791fd2f0db6f45b145254162868b155d506469d045a5d8a2b4b926291b14beb114f5b6869baa64dd6954eea29e68d6e8ac68ad67c65a86a5a5cc3a6a8ba9e7ba69654d4a19a28be34a7a2f45117ada6f759886bade65c5c6b907873445793ab1d3e47290959af9f1acad5769a24d5329aa0d8ca39893555d45504a34b8d10cba7a9b310cb35e9f4550646a5c2c2e69a22c5cd358a4e92b20cd75d94545cb553652588d70d64d9971750426cd758a1664c9454992b5226a79ae65a2d2f511766b99250d41ae94f9a8b931e5616b64cb7a9b0651e65759893b1f) (k 8 21 0x536aace92a2c55162af24bc995e5422b7434bf0e5c8b15a94d25d69a0851e9a91adc91b2da32916250c94979aa2b56292b2444b32a8a9e9186ba6e95d3cb55ad5d9897202b17d6e6595557d2d4c65f2912f94a6ac5545a225e6aca4bb64c34536526892986a631f099a392ea0a4611747868226274f292b8a8a58aa34194929123589964c94f94a8313629768fc6486850d2658aae2b65e6ac4c48e26cb35e524acd79e8659af294e82ae26ad4acd732d8a5dc5c146a116ec52631f283298c89891254add2532c65ca5a218a8fc6432cd550513295cc14b4a4a3c854ad2d54c979262a8d34a7a2ecb1976129ed52865229b29a094d32cd55c8b1a828925296c8d310932d66236a46a7b2ca32632568895a3ea7a2f3115398c95930b)) (k 8 20 0x2ed514ad2520f1727a63c4c2d68650cc732cd554e269da6e25e5e44cb982832eaf5b8b917a6a3e2c4c944d1f45d0b918912c48112c58cf4489025557135d4d22eb4a9b6358a8c2c6b151a2c5c5615c85f2b4b958aee0f29226b4a9a25f2312f131ed0b6489494e65c2d3b4ad2f47d1753513415734120e41d2545d0544d2e10bb1a97072167b2469e92682a2e9751895c4d0557b4491aae928a331e3e47d0b8b8cc922991e549216aba86c986a0a52d572bda3310bb85a2622f0b0c963c4d2e14328d5e5d98f0b47e6319)))))))))
(br 99
(br 138
(br 113 (k 6 11 0x13b44d334bca6a5f2749416e54ab522102ad2a477a8ac22a57f1b152cb24a889258da66978ad46d258988dc7d0d93b2488a662b4b78985aa0551446362b48314abb938e22d552c5) (br 100 (k 8 14 0xb19795285252a09029b12b5a85a94c938f9864185d23562548b530caf4dc4447d272bd0b4da8c1c56228d223695228c46abcbd2a5368f089c6e6623e2ea0857a265494b1b4c5419c8bd25481504b1155319289b2a622bf133496260e293952810a9b8d2430d259cd442a98654cc428e4a8b92799c44ea23f191068ba67271272363e7742c85a3c61cac23f2530c6d2d49296a71a890249e831344830d2a4fa2c4793e6125ca30aa46924a0abac292a40a1562ad) (k 8 15 0x2d475131999865aaf432d5292893ccd8730d25949174cc2b52b99ca58a2dc22f2948a56cb5aac46594610d42a9a2aca58a2dc4c522cb5ad045a9873916e1134cd2241a5697a2e4fb2d6211358a56b0a5e8bb2d3912989a5e8fadd8b21097a725daf66628f4d32d2f1bc112ada388b9794665952bd11332d55a68659474d5e8bdc4d2797d0415a95952bd8d94651e5e5dccd622a58692c645b89b1c47713a89254bf29ac54c51f5a8b511b3318c8328d5a24c43a4f330936589f2357e24d36b5548bf224cb11a56b156311)))
(br 144 (k 8 16 0x1694c46a9631b2e46aad31f29e658c52ed299591b489258f826f1b32e6662a948d91e5196f1f5cc1465c5c5a91a54962224c53068da66ab95157e568bcf49d47444a3a519f88e893936b920ccb4e89d5493d2a58a6acfcf620c8f26c4eb2d2f1108d495728c956509524f47d23525445624448d2c56a46c8b0a1629622718a5e8a96a89f2fd964318a8f92250963af11e489aa35563a10b76292250a3e2573b1d51758e4d4a2a488a4ab10a962899a573b45c7558a94be444b12d42c4a96aa365ba946282a5aa5bb154a5fbb8a90b746c855a94aa11574451b62ac4bd4bc4c5b976223334954130d721f4c354865a4b1311b11588cb27692c4d6ae3) (br 150 (k 6 10 0x46c44c8f4b865ad662b123686c643da7e52a4a8ba32535194a636b9236494a323e4bc6e1625d0b89b245aa3e2e5258ca3a12240ad60ae3) (br 153 (k 8 18 0x21e6ea3aaeb3a3d3f17357b66b1afcb190ecb1379892e9f9314ac7732c8f126bf19265a3a95cff8e1965ad7c95cfeee16a9bd7d2fb192b2fd5e61c44af9314457e9b99695c5c888a9284b12ae97ca4c9448b12fa32bb858573392c5195292f1306d4fc978885fcfe3294c145493aa2846d149d23288986a95c913465924156ae325264a4a0c95de2695996891433169a7b22665a5c959526597f31888297515d69a4ea63118f85ed6a6498b4d25e3a4bd292d298c46321125292f138b865a4b192631114ab9828b795f132fca332d2b858ad17311465c727) (br 156 (k 7 15 0x89a168b23aa6d046296385a528fa26b514f57516a0b548ea0a2870d5051142d13378af27489ab4cb2956a44d3f4164ab9111629aa5ca3e92c648fa26a7a82928ad5ab248990b47d1d415135aaa4a096a92b8c18b6b88913649c623e54a266597f111134dc9388a84a689354d059f94ab9324489925093b898a182b8d6a16a54c7c5751c7f24c47a7420c7788a0abb38d8642d1910b4fd730538e4b1b) (br 159 (k 7 16 0x1292e4c905aafe8665b0650ccba99471b029a1d772bccb24c6354d6a2fccb8b88b1fc5895a4ea0d8617c972825462e4e9521224fa4d6a50d530e6b5bcadec52a2286399275154d6f5fa56bb1695e49b98c731833d8c643a4d6a26f5328d1692c7c4dea6c1946b1c2c16b4352d63a7af22caa6d0d4b58e2f2993c44316228c91b464a55cc142856a628628f3452a632e3) (br 162 (k 7 13 0x5048598a5ac44c910b8895f51d3b4ae3226d922237f57d2f8da5c88a8242e337705c98b115048dc6431622a9222c9a69ec415258ca535b08db14d58891b2d592444972d56245cb553cc3415533124a496365aa1a82a5e2d52549e26e3) (k 8 17 0xe32264a5118b8fa718e332489a0a719625eb0d178daa42c68992f0b2ea4ea871f888b12a498aeb119488fc44ad6484eadd13495c6222891527b52465a5c4463e899695692ec929432d625092e5499286cc492a0a86a62e311f4bd3d8897213d88c7d92a390d415254c5c75d8d885ca42b652ae89d8f96385c44c904895b1f2fccb889722d311416521871164c6c2d31b47e1ae3a5ad4828e3619112f42ed5788a247b25c85a26c95dca54c4e35a8bb38c4dd2f88a52b522294c5d220c38896369614b9294e34e931504a7a36196c524d2989a0b192d258a9b1122289b24889138ba9eadae4e316205591b695691f5da244a69a7b25258a5e22988a692f1146cad6484756e56c352f71ad4a096216a3d98b692c4b98894a2d5c69d10b197138b847d6144d37a692f11475053253d4c56a71aa64f51))))))))
(br 138
(br 90
(br 113
(k 7 19 0x11d49c32e365b9460af56b12b08ba1a44fc7d0b1b4e52f08d8db2c32cbb44adca215b1b4bc14512b732c622dccb1847920d44898c52de462ec79938c264d048d89487f1b4ecb72657e46d2561846952a364a042b51a9da522a5329c893a3e89a64fe2f2a49441b2656e11a4356e54c6d134cd962b5392dc5996e995d9929125e16ebb9294644d9721)
(br 104
(br 81 (k 7 14 0x1411123fd35292f5110a724cde0e2539664ecfc9e24d27978950b2659dc9b29cfe578a95e53349e3f1d11b42c9b49cde4fc9eaf89b978474c50d32c951dca70ae39a6cfe544a949c9b8f89b2cd5ec903f26e9f93c86a371f136af4484f47caf5390747d4524f0d276a687b2065288a2f1b3f858d452726d3ad709342c532547783a3e24a1f90e7f2549d6b9669f) (br 91 (k 6 9 0x1fd074ad0b25255a6e9592b57caf8d98c33a5a2449f4592f27e364b84da246b4e55f2311f48e7e27d2b48e4e4ad1f8d86b57d4c4e5292f49797f1d8d862a1a8fd1c9f4ae4e2449f4e55f13) (k 8 20 0x51569585214e4a6ca43495131517093a894b5858a85ca5024a49735c632bd920b54a17f0b5e858ac34d2044995ec909f2fe2653a4a95ca50b1b0d727cc9ab8c927e36978af15f288c68bc6d61515290635863a81274f642c4b93f57a4f231926bccd532cc7e474d73249209f24e370b2378957caf49ca635c4e9270b13e5390e4993ac526c4ec9cba1f46d4749d166578c64b8fe4d9527b338289f42365792ac91e69a5d1b48123640cf4a2a3640d750b1112f4fcbf548c60bd2c4c924ea2b6c6cfe1fd362a64bac659a473f0ff6f23b2f14a489268eafe4e1fcbf1bc2fd265294f1b85b2c49839dcd6332ca724cb39f864cec42d1f4f93b19ea645996475567321665d8c29d8a8595293252a8952474c94e58b138d87f162a9314932beb7a5f132cd2f07)))
(br 100 (br 134 (k 6 9 0x4d98b414c42ed4685a273927246a4ea6ab4499862628d23e37a6d0b519770707f42d2e51a4ecb2e2588a4b6271264ad988b12bf31ac8c542e731b) (br 141 (k 8 14 0x5eca51f24aa997927a810e2a92b294e1451af6724a8aa9ae6f1398e8b45ea7a592beb2a52a9d2e93512a25e489afa16047aa8d6a7146d732e924b65371042cd2a9a560e41d8a9b85354c21caf56a4d0703b3fa5e57a8d4e30ca36b894a16939fc5f12954ea285a4f3f0e262a4f2f6593b65cc549e3f311965198911a714966294ac48f95a216892b44bd2e4fb15ae14d2354c932be85a8c15ea285abead5390b315272f69397c9f90b546de939fc94cbd9711) (k 8 17 0x29298a725d13d88a626d2566b885cfd2f45d96899252a711be88bb2cd744ede1259f9fe0e730a347e725453150453d4ca0df64a83a041bd464589e2f8a319d3349e3e9795142d27579761865dc44a3495070decb4bc44536af398a322c4f14699a4f1f17d2f2bcbb0612c5366b98a4bd967316865c9ca713ea32ec938e6af1d89fa168b14e858e658a8d272ec92254a918a93d044fd572bd2758e23714e42f95f494c4ca0a35398b3928257cbd0740cdc9c8a88e293a54b6a4e62d2488aa2a91274aa923d12788a826da689524ecb10259976a341d7a26f2f1465dc1c89aaa9bce65a0bbd8c1c839474d4e63a13d2522c5f4bcaf15e93a0445a4e519255b29))) (br 88 (br 136 (k 7 17 0x2642deca2e85f9775f14554b32c2a424aca4abbe9f413e4899471184c3548ab18b32ae92a123491e55d2e87b4d089be861916a9a68895f54d1e83a4c8bb3d0a9a68d78b9564c8ab488ab254bf5da346592a9d) (k 8 18 0x28c99169164a911a96a1a4945f121768d2f5324bd5351ec292dc42f5524c8bd6757db4abb651965b8cb4cac25f55d2f64b591ae959765842c2c8aa4fb4d5b4b1b3257c342c90286a7489a1b2dca8cb35c65cacbb8b88da26b72369916e3892a4d94e95cbca986bc6e76979539f89330d7707c38a3a7e6ba56cb264a34be6659c2fd2abb27c51b5d3192ca4435325eab2b2945928bf4c4893152b1ae4b8935d9870728c4f88da0f876b92d629762ed86b729a99a2e4ce8eaa9ae95b2ca696e3eb1a4ec96534912d4fd498390b65a5e9292349d135845dc1c53a8cd6a1a96a0ea69aecb107489af2f2fad6a9b2594d046b97e53a264fc99a7f4735d2b5ad96196d72452b9784892e6b9465dd2d2b44e0e47c9f2ec99b5e4b21)) (br 136 (k 8 19 0x439571d5348d1145d12a599312cd2f6596e235ae095851158a690ab568e2194ab659e44754da4a43392fa22845a6ca41ae15cab5d93e7d576fa166bb35d49168da18a5d92a49aac6d8e824452b0a9238829368368a5495845b4d1ae36cf4428da55c74a218aa9a3e536c2a2a3a5104766f6113429428fa3c8c22d31a6b45a15e9ab2ca55a0c51b69a5694428c75651c81c45b98a658e24da69457d0d228a513683b3d29b1d2285397f1b1964a966499ccab46aa4234b706353aa57e4a45f51d3e86a4288a168da56aa58a3142f9fd86810ad2366e29a4d2b4619768d8d84d329560aead2ee52314c34089d4745693a8e9444548a244689d9c89d5693e2e290a34293396a4bb3d10e9d4ac4ea444eb0a54822c5a2e97c9140ab58a25435ab44e94656c1c3993ab313abf5d8ad4e422d5b7b2ed861568d27445ab59699) (k 7 20 0x8d1f53d15644a72539764caf45b92f4fe6e55c749684c4e230a427d1946d0852486230a063a47521d68204e2206c2429f52d136fa2feca2c228d5a2b50a2b46d5f52da8a05314845a08940a4230c75651c8428e251a044d1b48a32a5b9972d32a22d02ad08518aad1852740c74a2a6840ab46d4c5214c8262732052245afc7d35c9b0e254507a69074da24a72ed7b29))))))
(k 8 21 0x4acbf35e36a6a0f292929ca521f53d27a515044d2349127aa0b3a506fa9d4c83e91a4ea65120a44ea3a5154c445bc6449e228d8c35bb8c435224de62a0a3e0a9d9d4e2649bccd5d45d7e95a3f3138c0d66520cc51cd3291544419124a9c638a163607f47d4e71c6d4620c46a2e1da9c57afc5395e5195cb31172bd7e599cc53b8c5269a1eb1abeca62230c989314c9799c9871b22ea094e61ca428cfe4fa3f0d83896a7a9519426a6418a22a88e28d2944a96671a164ac90911b6220546f47511265195494171ab445d4130e0e51966b10b741e62b8aa24888da52ad2dca3094cc4918da65258c907496422b48f8fea346521588539471b4945498a59c1d92bd))
(br 113
(k 7 12 0x90a64a4d748f8fea4b0d3316d31642288a326542488a953492a346194e92cb63257d2788ae48cac429e5a30ca788a1ac90bf224ada48bf47d2a25b1f2f94e0a75b95246dc4448d247d2254d4429ea24c9844c973610c52a5729294f2117253a860ab5)
(br 136
(br 92 (k 8 18 0x15d24f39244a90afc7d39a8942b505ad0d734cc735f8d64189c96a909745aab45acf46194f1d2f91729ca354cc3218a91e53907b2f849e863597ca15fa5653ad49d28cfca1a568b8bf05f5a9871f29c2f8a64194f2b9fe4c5fa861335fd0d7f1073729c418c553cae7f8515f50e3e254752647929ca94f95e0b5264c32fc7c531868ba0cb9a56a79fddc8b8ee45d730de2fcdd0645caf4fc3598b374354e0ea8730c9e95a5f1ac8333ec5a4e61d34419eccfb66c5987932a66187f27cbe3b8a6ccc5aa674335907778f9b4a8861c7d274de720d71f50d6f4dca75a83d85f959231f22e8323e95a9e7e8917eb994e4ce6f23) (br 100 (k 6 12 0x17fa185f4a98a9ba0c549224f819c3b434beb52a4914a98b1f2725a899946a9244b59b8519243b3563ea714e264a74ccf64e64628a4c8e2912a662bf) (k 8 17 0x525391e529093cfd6f6b93e1ee3e5fa644fe421c45f5a8b50d64c9cc539263f95d22c50525aeb54c91f2452a53a242651f6292a5fa749aa1a30d3345e8a4351d27a869b6424893a35cbf0da868e37f0d23c9324f4691e4992fa463692e950c542ed699a2f370fe48d6e4fa9d6aa11166b906538511ed868b8c329ca60f6c345cce30c8b0a4391f4694282f8f655a427d1456d4f49d4c87d2461b51d2891a4cb5c519231448d248aea711d1f4f64f91a4cafd6aa90274db3f2fd1f549124c92229c0871db5ca72fcfd5f13b1f1334392615cf6bf5aab44fe560fe4bcfdae2463e5fac45488baa4e23c93750e4629d2e27b4557454ce6624749f8a747d53515749d08faa49d4354e45ce5124c49722562d5)))
(br 130 (k 7 14 0x41c29cfe5bad441d7a528852657ea927e4c8494e49954b14d518a10a4ead5454cc9928d4251d0b4cd2243442caca707f2a50ac29464ca944d4c5c6885b68be8ecfca5a4a9aad69f8a7a38c55b6cb0790885a669120f21a4ae4419335f8895c85cc855116a918384ae1d215e5334948e93ab95092f290915e95a548a9b4a9a485aa28486c857319) (br 134 (k 7 11 0x11d30cb52f4a99462947f618a54756a14aa13543169a914c91d56450eb29935642b9246b105fad5215945acf5633123e5a49728b4d4c6d623e58a66f2564a3ae4b1ae91f2f4af61c64524a313253ce522273074dd4329c8cd1d3d2731f96862c1ca747d6ac9) (br 139 (k 7 11 0x29d3f2fc6b97eb128657ade9f912b917ec910625e862a45aa5a508d790ac44752d94ae4254c529d525a85c98a94d7e5ac93f94b2875f16250d7264cfc9e2a4ad35494a425aac450e52b925a54b257f07) (br 140 (k 6 12 0x2e4a896227c7348d234529ab8a6a5e9aa64ce4b58992946d324b12f6ba1ae8314d4e518d799aa4295726a962648c99892f2d) (br 131 (k 8 16 0x514fa36a5ab697d1b67a4ca3ab5152948a92ad4759429ca134ca56a4a5332107f2470e28e94c7e42bd252d5028b3d4b49d94a542a52a7d07d0b55194a4a8925291a8649afc3e93aa15a8b52a57a29292aca50a46b5354bf90ac45496ac5899566864745aca6c2495290eec30d252ad4995085c65299489625652529661a4b1d1873512d34986afae64e4b592ca6a21865916aae98743a491f27e4a63ec328e94a6426652b50a3c7e6b2590ae49692d4c986948c34a6a29292d4dc42e529512b511514aa2448ae4a75a92d186a905f34b0e50d7253ad692314a1146a71335d23e51b0c42c942a58a53ad672c9) (k 7 14 0x1792f4a1a3e6b9325ead5330a9988bf5a97ab117a2d562a14e40d24694ab55ac4f652994957e5382d69b294fca58fa6e29d37a4ae41fd374fc9f2bd4ea186aa4a2e8ce389d55f4a498a5296a64855f841ddcbf17ca9c9e3ec9))))))))))))))),
(br 111
(br 148
(br 86 (k 8 17 0x49962a52242d66eb0a6abcb3cad962448cb67c94a296a9aa573117e5e8bf42a4a2dcd32fd2e29c7513e935288927493598cb17ad9988b19933750d4f51c65c3c96cbd9f0d24a4b6a6a0c8c6352f4aeca24e75bac845f892e1d0f4b8a7936cf56c4392f3fb393133cb2a5b3f59d2f5385f96b3d4353193c2c4987324db221a8528a596349d9bc53cd596242cb5894561d6658cb32c59e1465493b8710a9ad6c2249d42946ab648c92c4cf2cda621f656154526a324a1aea1ea2c9455a8b314357a28467ced6b07161ad8cb9889bd4cb1506464c5234f60e2957527aa5cd46497ac48cfb2a836314a3ae549ba4697e2c9acc61a4f50d90c0c5a5073a8aaca90a41cb35a89baf2cf225072cd751570aa28af54c6496b5d2a2a2c1cb39285fad6631d) (br 134 (k 7 14 0x594af4465687afcb333c2ac9fa3a1ecb17e579665b9a6910ab27d96578a129d6e43d9e9d10a5793ad915b40d4e699566596615683a5ea72deb32fe5648865d4d2f24b41a3849a847528c9d32cd987af4226ca9292f5285391247942a55783a94a92a6aa71414e94e85b2d7a4d5252957ec9) (br 146 (k 7 14 0x95cfd9725cb727f6751ca3cbc3e94e14ec9559a63259e324a95f89f4aca95987d588c933d6a4fc8308964a56a3d7495d157b070a917e69af4c94499f21d2612e98afc9f294836c8bf478bf34cb12d4974c4b74d8b1d1d4b4cd9667c3c29295a9ebe4bace978a497aa2cae0f0b0a9428b35e8a72bcbf2f5922fcb333d6b1d) (br 152 (k 6 12 0x1032dd274450b2225a96e69a7c5890b2c5355e9b24d545659364cc9334d7f0f20e5bcac294b55153587a47470bd26cbf5ab0b1d) (k 8 21 0xa72cd415e92264994550bf6493a29d7a644c9c2a1413ecb26e1e819074ae4285a942957a5aa9217a36a6aa52748510a59d273a2154921ea4b22b55149a2ca42aeaa2d0442da65ead4b290abac24ca12259204408b2855d5650b1caaca4d17e6d2f49d4d4274bd84a6a6517ab50bd21489294d987a0649e1688d270a21f351655e9d49aaca852129196285a9487a22b508925d4d87a062a4bd2d61688d26f2a12ca1959d5285293b49214b510a5a93484af265509c42959221e488eabf196b117e95accb509f558da40952c92dd427d2926c84bd26168196642e46888b71d5475d6136d05f96e65c254948c5f9970b40d4a4ad1134d4740d6a364bf2ba5a9b2c92074717e5bcacfa0a1aea8e95992a5275133d)))))
(br 88
(br 85 (k 6 12 0x49c93a563649733d3392a5f0f15a48a4f231224fc846893e8792309091a5b352555a4fa1f0310a2a5315a492ce509a38d12b6ca224491e539426a212a8912aa94e6671d) (br 78 (k 6 12 0x34cbd32c9b2c2bea6e264aa4296a1e4292643eaa465c24ead10ea109a65aa549c9b284a561b29c92b315861ea12441a489a46d92659e2656e68996ad) (br 71 (k 8 22 0x43c1a27fa8aca9eb0667a1757057abe5c4f6af873068591c2fcbd27ccf9292ab6ab70719e972465a5098ea1e95d1c346724893e28f252161642caf95a5a3352d4ae1e8195719e9729d87898ad494855363b610cf8390bab90b4b893a392351d3b4ad0740d0f28f1db0e9c20f352566251eaa44d0b51d0748d2b476c3992ae2390b56ccf838cf4ba8e23a85a1e6599f2514268a5a8521687a5657a5aa5b0e2c8390f41d2eab91d40d0f4ae8e24a9ac4d0f4c52b4755110b2d2bec37d23a2b6d14f4c3ab6aac2aca2850a284ad52884c8d0f4752b4adbc919354c53f4ad2183a5a36498b34bd898d187a3b37) (br 155 (k 8 18 0x55ef7234ed354fd2b49c98a5a4bd239c935bf92361ec71320e569229ca572124683a5e96a430315192a6aa6a8e4ad315067627ca31467397c3c2567251d12b49531d12bb1a429f9a64f4d94ce26486061464dd8cd34b61e4e5692a63a11256938b1ab4912677f25e91ce626132ad245394ae42819331969f26c9da4cb7878790f2892cb692a63a1f2569389791a9aa3a764ec96cbe26819414952d4ee1e4e5692a63a2d27e9592390891267554e563899234b521818892549ab44cb8784ace4895a4a98e8ec90a464e56307356a6355898b7224d132c9b878d14f50748d2181a3a49) (k 7 19 0x2b4915551d5fc26c8948cb324caf3bafe2d31d43d7e5456524d6f4f53342c2e256879dd7f1384d996599dcbf1b88e21f25584d1227312268492290cf52f5721681a1eababe2c68eab5552449f43cef77056b3c8b2f4d32fc9f87abe42d3333eaf6723a87a4695d1c98a169fa1e27e56908bf334cf40e4707)))))
(br 133
(br 90 (k 5 11 0x9f33caf25c6792e5787f3453673049324795dd4b6892a508c9539369d) (br 95 (k 7 16 0x4aaa4a72f4c92956d584529933d14b310754f5526c9921d54b2512264a1e2a4bd3aa845394a56d239c86159682364a998ab44ac913254229c972457a2c648d1d2b3254a24e91a44a53252b57959224c925aa72624bc4c64b2c4c8ca9556c3425522578fe25f7725ca712e3f9274724295c1e1a4347f25cad2bea65721e21c4b26e8e53d0f3b89b8391343d2e8f) (br 94 (k 8 17 0x113509525295a9713c245423d9525f15a77286a78e649a4e8315a8713a509528f1078692a21a7512a9d5095a68a8c509465292e56b4c4bd3fbbaae938a2a1a47b64918ce9fa4ec92a55aaf151928eaaa90a5282bd5233a5a49e9c499478b099927254c4ca569421f06592a62a8942568b44b95e3b11256942490c64194657a2864a56a11c4ad22495478954e89306724cf379043a0c9344da4a2a8288a42c92c283d261aa7) (k 8 19 0xa714f2509d53a0ea13443b8de4fd3eab9074fd3624d4e4e444d3f4b90a419467315248a04b085a2190a9d1074c5b2349930d6593f69893c1d3148da227ca720e4fd4f43d2e2754ecb67939505311364990e6788365946731314990a50996545316cc344d99e8166ab424e4e33877ab91e2253f2b4a52754e4d90d2744ccee1ec5f53a4e330ee9392e1dd494e837d5c9786825d5e86432ee9f85f9394ea3133939cd9655d872544719c8749da26986956d251254451dd3a5626ca724f165c52b0f925168931d8cb26ca7248ad32ca72bd14abdbcabd4cab8ce3b92e979cc1a4993655a95849a9ca126d930d668bb8d3c382d90e430ec3334c4bceebf9ceaead0e669a2439916952aed125e54d2e077abccc5f5fd974fce623a6c4e864c346669a9d9eaf))))
(br 108
(br 95 (k 7 16 0x12548c91a1e95c1c89c14c92f49b444b32bc5c59911a3d9667391a5649612939234b60a4c6234519225f3187a464cd2d4960a4c622ab1414e5314d56f89a22958a0c960e8f10f4ba664ad66988b7a56a7a4f4524ea7cb52f25b334c4328ad284c94ae8a4acf6463250fa6812f25568b1e25774bd4f23a3887932a3aaa9521491a6259a5ead167659a92b24655b26230d) (br 94 (k 6 13 0x918c9848e289c95110515937791a5e9ac3441a573124e41d1195a2695046aa7234bc5125f312628986853c8e068990f49d234360ead222839234450625f0db890d41d334465625f0d4890d41d5ab3) (br 100 (k 7 11 0x12526ca699e224a191c342947592c144491e65c4487a222948992850997232246d86aac4d9064794e44d0343d075088294a47cf5253eaa433d5b4be4a4493723e26918a0c960e44e0616191d15254d61aad) (k 8 16 0xd6ad91c350944443511958ea29c8f1472b88a24769194d2b2a5f0d0ab28e464be1b030ab26cce23cab0f41d5acd0752453989891a543e9533188a1292841a749529c6727e1a13a33952b3c4d5a14fa9c8d0d8382946f24e6e47903134ac2064682a4f07256b8aaa3ac24a9b12228a1244f6b28ad2465f0d1531166acc4e49f4e89f4a93348d1148848e1a449429d2448d14295559392445092246aad9a4e49127c5091248a1287aad4a27c445224faad4e1d48324493a1e88aad5226f2549d3b09ecd53b9b887144a14ec4d23091c94ca988e64ea1e93c1c2ae4687c0c59a4e98843ddd532c2a8a5a8d91c355a27c92c24ad1234dd275693e48d22a6c342766266c455ecb))))
(br 103
(br 146 (k 7 14 0x44aa50d2bc9b0fe57952b32dc578ab23d52a8a545991d57b342cccb2bd1224ccb112afbc8af334d225c71204cd20a40a8aaf9c8909d46d2147d1055852f43ecac6a048f54ab426d5e26c7d23c59548226a2bc89ad46c2a0a428513649a7633b349ba4686a3aaf2a55a102af28aa953b24548812ac559a49b956c92a55a1a5492a52a23b372ad4eb5) (br 145 (k 7 14 0x23a9eaa67d14a64a248f15657966950af64a8e5b9670d1529ea1a1570d22592cb05f3255655d3757842a54a95b8952a44692eab2756a11c7761c6741cb759b445796e2d29aa64a9325392285916a437136120a6f214d24150d41cabd4cae4b464c0c42c1d1315e42c351a15186a43574fc8190a96d1c57997371670744e824dcabdbd4f41ca7d44b08b242a5b478e8a70a757a5b0d26f1d44e5ead) (br 142 (k 8 15 0x169626c2c8b0a586f22c9390a3cd53a09d1c49335b2aa361648b0a74baa833713a96a3d5213723ec2a0aa47124459aaab40cf6161427505b0de5695452f4855a891375493a29d925bd51274b54ad24275122c9059c93754d6f65d8d2677951c4912aab23d5215695224ad66895152ad5acc45e5a122454d954715e968ec499b849abcb9a622aacc3c992b519254ab53a2924ead4c92b42566eaf3993b16698cbc226ab3325f4313ba3a8707266bc8ad234a9b285544cdd56324ad2cd1ed1) (k 8 19 0x5648d294ad15a3456e26e2fced6a2acc91565ba76ad1929b97c3d09415070e241aaa87aee2d4a94f53e22495344b31a2669934543459a1f37978d1214b54365b1104f5533b4e499545592c3355055aa48a92ccb768a1a09eb25395694a5a9665396e9d166732236f272a6a5a326233715a34d9288c36664d45addd972dc99b2ebcadf372829ac3e622cd532a64b9cc4b61e64a73371595693e599930d97c4c294c94493725ea791f0326e9aa83130d39bc1d5a30f7f1253913e4c9365995e732ac8f688ad21456d54568ad64cbd4d4461b21))))
(br 83
(br 158 (k 7 17 0x112aca72ad284458a54e8869128b2755ac9023cfb3709b994fb6f1d54524683a74ad64aa4089566469994649c350542592af14254acc4ead4b72822c69cc4d034466e44488a3c88ae265b090355911a28aacbd2b51d2150465c8d1186b3413aa1335665690d2756e6489d5ab4c88883912ad2124595e56b242bd3397a8291a961a1fd56bf) (br 168 (k 6 13 0x4456122289a755f59d2f23b4520a91a23371124ca930d262a08b4d556126b315263a97a5a262a6a471d95a122c6ab20e8f20f454de4a2eeb1c8e1b47) (br 173 (k 6 9 0x16186b2486a45390892661a81a26ad2fc9ba62a084b6ef0591a5e25aad61561868226c69dc8e06504a296540957254dc566470d4d60f47) (br 178 (k 5 8 0x9ba1b254ac5251292c752710315a8ea5cb3bb9214ad119fa9b33) (br 183 (k 6 10 0x4ac2f53a9bc4d2115a98c742aeaf17d6391c3498898a5b7782844ab5315263a2c72383a568484b4be25ac7234ae1b47) (br 188 (k 6 14 0x4fc95a550326eb0aac8ea229d51448cce48d4d4c57e49c34514ab83a66515334de3a9792f84a5612b8ea0684af4ad2dcb515ac92eec5ac6bf91909939414bd0318f5e94165a07234ae1b47) (k 8 16 0x5248162c8f5150d26e4de8e222accdc9bd1ec2495312491d4bc9f4084ba0f47868bd32cd33251e7511d4968a4451d2c7239b963559234be1a262a4ad31d25691c1c8ec0c55c244cd635eb1ea4a070da39472a42926940e6737069ade670d082af88599aac95a3f5623b372ad0d1498e91d526065161286d1f424c5252236125f0d2ac8ea06849634cca324d0386d1f2e890ad435965a96e224a56497a112a4a12bd2a4ad2dcb511252b24d3a390d5850923a88ccca39524ccc72e9d125be925479114748ed1ec24c44ae822fd2b9793f4786e3421aa525eee284aba4f0da68b0cdd279192b424247618ea1296d5549095a25399194a83945848894e5074249a424eac6c9492c9cbb8d248d374cd2b4b6829ac368f83)))))))
(br 153 (br 68 (k 6 10 0x89a630d43d474949ba8e93a26a2c1464a1f110b35e95a26ca32b59a549931d11d43cad659a65b91d2457a10e3ba849b294bd2b5929d) (br 63 (k 5 14 0x15686d5d2751c4b9665295624a92349325496e919491a4a965923295929d) (br 58 (k 6 10 0x47492a3b4522287a8e8ecdc4fa3a81222a3a630d10d9aaaa98a3a222cb2dcbd548b5294b734e724c87b054b2d5f23295929d) (k 8 19 0x16656cdc92d1488c34ab09f474a52ceeea68ad326b644d119fd9455ea6a39114768a4154743d119b9565253186d44aa9929ccf486a261a339284492b46915e34d244faa596247395256a5b8a52cc24542b72b499698a1254692a57a2849b2b53f14723295929d11d9ba7e1deae2cd3f3391d43a8e2be4e16ad1284ad2a4b715a54b2c34952bd27e568ad4347d28646c94e93443c9fa48d21224fde4f2544af34e7217ea56489532ca1197491a45a9a65bce450850c8d5ac94e95c8ea1e17cbf55a4e55d47b78ad4e50f505474766e4768a264c9868d1254a926cad0923cad459a1a5295ad32dca48d254af43694a3e93656b253a610ab4352e5051d9ba8e4c64e1e427d5256b2cd32dc508d254af4688fa5093656a7e91b253a6b)))) (k 6 12 0x994450944c91a0696a1a8493188a26cb13988a4e91ad42bd0d919234162289b24b725e96a5681a0a83a1ad3))))))))
(br 132
(br 134
(br 105 (k 7 12 0x14e4b93e4a51f2f24e47c94c11272cca56091ebf0a6ccd3d544cd5889ea94cd53adc53cbf938b19593554682978a7224855cc9340cbd948a1cac959932f6cc1c41cbd24a9394893998c125f076cc3c5f91ea78b314abf838a15b89f2dd82cf) (br 108 (k 8 19 0xfe254913255ecb29a4bc94c11236491224ac957afe3a91e4b96f52e572f12559912254c13248d57a7d4f12f57d474724e4595e4b8a3b033352c9709f2c4af1552ac2c9c4a9b45891a329f4850a1cbd3e55b15824783047d93d1c8f0973153e852f64a3249f65afca6ab63145097a64d355b928974ed5b12a4ed35321334a52f559865fa5c1ed2b4d658b12ac9f2bc97a52bf12acb17ec560c3c478fa4298225f0f65a4a2bc8f2cd9acf27a19e833249f92a1e8c9575454543e56a789f24ab7a06c94ac61c3e5e21f2f4aea64951919287cbe9a55c92cbd1950d3d4ad03a38afced515354753d430a754d86609625ea9a9ea864865f0325e45deca1dbc50ec6182952f4753159250eab271625f97b0f948975bc97c0c9da8697c9e4707) (br 102 (k 8 18 0x4ad515542072f57d4f62d1caaa573328e8ea56b119692a863252b978295232cd6e4cd3251cbc1672f5b88b48e876f57e8ea72bea7a1c3fa9e51cb74f48ecce5e9723c47adeafa5e0fea7c75354be7a4f6a24d453d353067b1d4bc4b946496af474ad6216f3f94b97a9f1d2469dd8d2b62c1c48e662c8ce9ea562573d9792530592af16e609074d852983970ce7f24cbbd1c92e0c60de45b98265dbd0720e870cb4bd6d8a2828eb2c2dc42b152e308ea3f9125895f2f2b72599c3c1dcaf4d94e4cd0315e9b29cb35b91e1933358caf16f0f92858c752b2ae399165b95e4ba6c7d1478791681a0c8923d822569da6ca118b032ce0ecf) (br 87 (k 8 15 0x6096e92a6b3309d9994eadabb2304f5a264a74b10c994962a5659295b92314b29608ada9aafa6b3392c9c4a582a1d3c6494a96a5632cd72f4c99985ecceb608f5e9965fc74206a599b24d74ad4e474a51ae3aa3a17ed712f024f9a22fd4b334ad620bd2dcf2508954ec7492b5c4e982c91672b94cbc2fd2d19696a766614733498a1162a52f44a9969d24e530f1352948597899b06cb24e1ea78a1295035ba4a60844b051acf) (br 96 (br 103 (k 6 11 0x20c6bc8d3b0d7474c99787f25e9e0ceab96f6fa3ccc5bc972156241d9319697558975b8fa12e44936ab5bcb14e89b1068c8935f936972828552c3c20e9f4758a4784eaddaf03) (k 8 15 0x43c51b5c2964ea5a1ebf146b31274ad2a5e92f1af272dd3a52cf46ba1e9309ea4a51ac4bd6b96687d6c2747d254892de1e12a9727ccb2dca313eb290faaa8a9d0a35896e7f13a896b84950a3b996952957e1370f12a42a8abaac292b5d273328632c9b2acb332893a4c5997ecb1625bc0d2a13ebf26cb71969d42844c3d272cc12f795848924c9bb2a4ad72dd7a19625ec30f49cb72fd4b292ce27a9693a8e0ee49aac9b14a9f2c43194a94a8d2e146a9c3cc2a864292649d964a6069f8388ca831d4ac4192e2dd1c60d0651a265852599c3d075b88ea8f3352c489294f9498ea572724f0712689c3d7e10faba5e92a5ca7a1e2365ea3103589269b21e9d28228e5e9f266879334fafca589d9690a81addaec5)) (k 6 15 0x91ae214ec52f468c8ca55368e64cbd5f23c9f53c4e8fe4996228f2f1fc5f4c99494a9f0feb762894a7aa3cbc8f53c1c0b183a969f53d8a9994e27d6ed7))))))
(br 148
(br 98 (k 8 17 0x12712750e0e9f09da869f839af5f1ae5153d83cfc83cbc4bdae8784f51d4d672b0b3d235b81c5a25552a90c7440d0f20775b693b3511f12b47819395867e30d395864f3d838349436527cc327e4fccf44d3b4be06a5cf42467b450d72fd399f939978adcfe1f2d888ace65c128f3521e0712c50a6db29428fdb49fa973d2b71d92ad5412d2a0a422430750eaaae841282a1a270a2835d2d6c21549d5d43d144bcad54127e93c848892b852e6a39b495aaaa0d767a0825b46db0e14208d72dec35d087aaa71105ae5bc865a254b29977928232a268a5b53d2aa9507b5d92b044fc7340d278f8c147d275f82167e5e94a60c9496a4ecb19735878a325c4f9479e9930318264c9c28f039ed550f12e398bd87c960ed9) (br 94 (k 8 16 0x165534b529428d6a659826cb220a353926b5114a5b08825e434ad591323413252a12e549a70728d112dcb21530723ccb30465a2295328a92565bad4274b18396ea350888d15211825794f6912b3295f7d6444ad0451552a144cf420d0f6c9a629c932c56a64895cbd4716ad71a71f27f070af34cb5499a9589b30f3285aa2d0f25c87b64c121e5ba8cfa16ed325c95a1e5babc5796ec1448cb41c8f2dca316ed350c942260e6596e4e9462dd5ed1) (br 142 (k 7 17 0x1c4658fa83994891a253d1415f3d5368aa104ece2d48fa41b22b6c1da214568c1eaa19ed15b8a75a49e94f0720e712f695a8d4221e69c1ccc90254ade4a4952160ad4c28369424087d54c95555aa141a6b124ca7839465b90b24d822a4a32d4c9352554e255512c128483b453a95) (k 8 14 0x1b34d5b44453ab6a9ad129ab6a84a6a7e5360e88cf4ac9622e8a11c6ba574da25caf304d928e7a12e87c1cc10a39e96ea123e296814d67a7110235c6bd2cda307261465b9b45d4bd356a2a46499638b04a30c14b8b7304a34f6962dca354ad4fa2847d1c46d0af508f264aab4d0e2508a1304fa2a4a11527d1b2498d925c933ea7d7e5399961535083679a6a129c9a93533902bfa6ad50a1b47d4f4c9a964b893182d90d7d48b34d1b258994ab368c15371a09339902bf324c11538d3e860cfd6334e7ab54ac94608d743c4e4679fa5e6bc4467962b7688d729cb6add3d27287c45432d))))
(br 162
(br 98 (k 8 17 0x1cc999074b92d87a944b52eb32dc2ab113065a2ea7a8e835f2641edf3f095608f64ca5ca3a7297a3f3320e6792e4cc3ce620e67a5c8fa8f3320e4c9830f2dc761a29a9cc39c746d1a33d23492b5182ae859b067e304cb2de1e215252dc468e6c14b95c2dd9e59a0e43d82306ae214c19faba21ec14baac43c978396e52441585324fd332aea3c3d072425265eaea0e4aa5c3bb5c4badd829d10f4e8b74fd0f35c976086b90f3f1bc9f57d2f12f0f39a8c4748d4f49d2ae0e41d1f4c86792e9d5b8b729d3f13ad751c0c458e681890a569d25665838732ad7ed9) (br 130 (k 6 10 0x13332d113042fd8251cfc2849da693d2d4c929ad12862247555254a51429d2a596255755356113fa69971960c7c67a16d7) (br 142 (k 7 16 0x11223c852dd5e2dd822bcc169c7c8795e5fa3f0b12e56e668192f57946a70b5cf5420ff1f20e9329d2a6899e558754f467a7b07214cab51825e8c19e850eab911825ea9a895e49cd252a1558890a4aaa4c92d4ca13408765abc9a41914750cb548da5e9943516e2cccf56d5f3d28c9ead433cb528cc647ad74950857c442be5e10eaf27e3e87b2d0720eb528da29d) (k 8 18 0x344445422751f68cb44f4973640c69f94a819e82d134d996a9ab52354252ca92d6cba7e839833d25e25d4b2a65aa51b217e6ca65075a9749eafa91db44f54a6d0c34d214578cf1fd828d328a3cf4519b34d2351247ca73649e8d9a689329cab46ad52b2528e6bac62166bb04b728d0795a428c8d74ec2fe1e578b5285af0b0d0a25b55447517f0b51e1e64c7c23d522fd2e57946a719225f474ae0e57a3ed992a8223e754f4d924aa11b3193465a3666abd))))
(br 85
(br 169
(k 8 14 0x2675716a4fc972be4a4791927eabb148318a8923d8241596cf12e226a1a7b2f57e0633d5eb703fc74914ad6ea38b729ede33eae51e7e23a959235721c8ea56b757c7c5e896ccc9712e33d168512362a7b112dd6a2f50557b5c18a53c9466c85192831f9f890d95475351f4f4574818e923a3992cd2a4c181c1c9694a9286793ad725483a5a5bb456a24cb111d92942cf6689ac1c83b3483a2c39a2649a5c24e0e9d6285a97a62c948f445b215751e5a555215ae3ac518aa697a8923d830f)
(br 183 (k 8 15 0x2551934428471668cd4a895c2aea51d3b52cf4254b33459ab52835512e9392758d5520d9a9da8ea0a064e54760860a22bf25db2c51a28c8a13447d5290aaa8d15a9434bc66a1f1132d0312f48d1151cc2e699132d6db2b049793ea194e65a22d962cb44bb0e539ae12a4ead4c55b8cf1b497224af2a50a2d4731475399f032a454a8e9743e0e2bd1e15b9391f41c9f8189358e1e99b15831d23e32d112d54e1a2609971f314a75b822727629278cb04a92bd7e1135fb068e17e57b048f25ca74467e16f3344d2b51d3f679af05) (br 190 (k 8 17 0x9e9a2cd5545e8da334a93e8a1224d14e8ca4fcd466a1466abaaa9474e6ca96a469a91aa515b595474f582615493453d6692323f116c947aeaaa21e67a8258b34d99ab14839ae5b9466093d51d235548396e88cd58a23f1141cb768ad45090226ad12853a368fa1129d1f4ca4291a21e8f94e679352156ecd0e25993ac16289cae243e9241d114e66ac512b839465bb456b1d1822dc9fa8ecf47cd7b292735ccb306ee32d392768fc453e14f2735d1f8ec1458a3e539b21925ba9c60acc58b5d6a29cb18e89fa14992dd1f41d0f49c87b0460a5c9fa4660a8cbd21e4b93ed9628d92d47d182c58290f47d595354715fd16fdad4152366c91e2462a354b25) (br 204 (k 7 12 0xbf1830f35c66d6c4fe4a8ea0acf19a41d0f304cd62889cfd0f6794f4719643e4a21f254b65e88b642be7e9392d81a1f1f05399f6519a5a97ad9224bba768897ac59289d47c5eb64a1881d95339da8291a3ec5968b533432ca368a742156a4cd1f6091f2d48fa159ac58e8d927ecf0c19fa4e81c7e0b61) (br 211 (k 8 18 0x83e0c58d1c5f95f5b16a529fc8917e93024d7e4b96ec19392751ac69fa1e14a4bc3d9a81b145de7eaba1e95b3c81a9c938bd5f94787b64475234152d81a7e93a1f1f2264cd135cd3b92abaaa8a70c59c9ae87cbe5a49497a1eb1aaacda688fa573d55519266b1a1f25a38669b2469132524ac529abd8889fa6657c952d9193d2f428ccb68b0aaa90a50a74890b7668428fd4725d6a5754964d574ad82c529e3a4fc16e4cb157e57c9c2ce7e93a071f35e0b61) (br 218 (k 8 14 0xa741cd720e5b8b524dae970a96b8fe4793e5b9b2a311f53d3bb9b46c194691abc15e2baee9329f2618a6ca8ddb6ac8bc18d9918b789c9c5f9465b9ae67d8c538b5679074fd8a6c88ea73574fe3f03135898a3cd541b191d49535544509534751c3c364ca29d7a2ca22b34fa33ca7544893651a464d1aa8d9464bd225554b50a32d07264c12f4854e8d92744296ea720e4c982b30e24eb5c6cc6466a0e5196ed15a866cf55511a97a472552895b3ca736493a071f828cd1f4451b4bd16a60c74669826cd748ea7e4eaba68d5493a7e51c146b93348f26958adb44bd88cb58b61) (br 225 (k 8 14 0x7f23c9f116a741cd71668996e6ba46971ae4793e5b9b2a32468fabc24ca7c9a3ea3b06365479187389c9c6b99f63073446c6c9897c96262a2c518a4ed1d470f107aba2693a464f51f9fa77032caaa9a2295955d5115567a5a92b4458a284d923f1921e8fa4635d0f9790388b165a18b652f4c7a3455caf67a0e8fcecbbc8c548a73159241a1e6ba572f11162a7e4a4f4bd1968390a9d27aa893ab50852859a4ac855256a2249d5258557582c58e86c916bf2bcb735c95a8ecf24e81c7e0b61) (br 176 (k 8 18 0x284d154448c88a1f5b6cc95ab29789fdc6225ed9497c7d8a33c5bb15a247e332d11f3352d52b2abaa22aa8d73456a51d412071162cf4669896297a4685aa9c8f25caf2dccf19f0747e76a686923493d968e1b377626464cd2718a8394e93b2483266ab90689c3c49ca75a952d74ae5e29c97a22c54fc949e8a75e89329d515a8b8a92cb41d85214b54e85250a50b345cef695ae2a4ad4a4b0aaeb058b1d14e12760a225bb14a75f95e4ad9e15f3f27e95c9d038f8cf2bdaf05) (k 7 14 0x7f23c9f116a741cd713f48e0e5b9ae970b56b91e4f96e6ca8c47ee6d1b0651a46af049e4d8344e7aa38930935f96ec118351d6ecd6292b4f5472d54e29db28fc9cbf93f5393e2a57e13eb56b99f6314e2329ec1cb7628a6a7b2f4651348d3f679b2141aba9f1d4163f03116305251cd11b1b2625e9ccd497a3ea3c962615dc18fe25d894955dadaa2c518a4493ab1d1d470f)))))))))
(br 78
(br 176 (k 8 17 0x5551d4b4b52945e9520654bd5e67a1ecb21f1141ca31068390f41c8351ad63a2568ea9a9eaaaaf41d9ad115e4455259a0e5e83896e51c7447d3d5ba232d5a86798668ad4a92f4548715acf4d9574ea0cfc2c74c299b2d42a841525ea163a4767a4f4c1216aa2f4b752a24446922297a68888ad436b04bd21ed99692d5c4d16685ae832716e87cb6ba346aa5ac32d825a9145a99ad12f63ac527a1f55daa88fabcb32dca3445421235199660b5d112dccf18288c7d8b05) (br 183 (k 8 15 0xa1254d117a4451f2bc9c90664b352a51d3b3a92f5070b3d16e688faa528268a17552d48fa5633d0747e229da8ea0b145795242867ad4851f4890d74a912a1d5442a72c55b85ab3cc555457a671f152aac3e2225c5aaaa6898b2743c5e96e5aa83032aaa983817b3d6b8d743d0b47e929512a4d1c4b30c2d04635552a42a24a4a064b9211156a59b15831d06cb2d434e48513667a4e8f9ae59b04506924bd491b4e253996b72e25ec458a5254221f1168cb432cc12dd474fc9ea16d74a8fa23e67b2d115086badd3950ccb265116291f4fd4735e9305) (br 197 (k 7 14 0xc15351141c60a2283a3a4f57a8915e475962dd46888b583adaa1082a3b57a488ed26724e6e288a0e20e9cb349cad482c44d99a89ece51141cda5eb148891d445234851f5360ed112d8fa8e6ba5e4bd2d42d1348d2eb184f59f2f1558ea4291c1c9ea5b1f35e064bd1141d1f9f91f4b4bd4155e5256d34488cd55d2735518a68cb61f53) (br 204 (k 7 15 0x23ea3c75335553541482a6a5e9538ea2496883a22b520e1a67288ab6cd3666ab8aba222b5304da5e8b53645ad6aaac74a19966ca232d416a6c510728d115a99a20eb5364cd6288fd260aa114d5557d4450720eb528e3a5297a20eb5628972bd9ad1) (br 211 (k 8 15 0x3054d44466c1c35e0a9a9118e97a8911f5356e5359647e224760e2f4b5b6a844e4c123abfb2c8fa1f11a4883a22b521ecd3666a615714e55d1115a9b3353697ac511f57a1e9c9466b91f5360ed123a2967a8285a99a82cf4fa4745a9933d4152a088906cb66cf52d2f45ba22b54154212b4acf52d05e96a9ad34b76267a88a86da10f4ce3a5aa0a9516b50d9a82a26aa50d2f4448ec1ca49479eaaaae8b38e8d782b04838a187b3483b658a21f1123a5eb2c9ac1da353) (br 218 (k 8 16 0xc141d4d444524d78293d5ea3a891356463a428cb2dd914460a5e8b7445071b4bd5a8b591d9ece49ed3485c291dbc8b5b6a844156b47511a48a553c93a7e87b34d99a8da5eb1418acf23a66a1f1f888cf47c47d5e4bb34bd6591d4852b4fd3583b444445aa0a95a484452b3dc890519a4acf4e247505448952a4888836590acd2f496ad488c159121e8fa7ac490b855091d414c1bc8c4932888e33d0b7a6b128890aa1b693f4cc5aa0a9523a82a26aa4bd434e5112f49c9831d10f66cd50562832d118eabca521e83b34c523a96ad5a353) (br 169 (k 8 18 0xb52950526a52a0a891053351d615126520a449c42d5858e9119a8cd1925ac767a82a541658ea54759ea6a9697a525115a9118291162485c8885ce48523a96a573dc2a849e94a5a9111574aac699cf4898e8d782de49a8c16256a4d48ea5689a233d4a8cb62485445436d26621f1d21ecd4152a304a1b350544d54979395ba86889110e2996253907190a731d8389743d0735d5d2dcb316a59c74679af056088f99e60c753912d2b20c16c975b9430f66897a570725d0f6cb145797a5290f41d9a628a6c1d6ad1) (k 8 14 0x6091f88c74a54b4a4a6acd22305256878cb49cd7829118e93d5ea2457a9a47c9c9359ec74bd335961ae5eadd4647c2d5794d59f3f889355948ead4bd8388fc74bd2d6daa10a332c96aaa8eb057f23a8fdac8fa1f11a4a0e1071c67243d134fd2d88ad483a9e9f86f4764e418b72961ecd3666a30482a7b3923f1141cda5eb14314284712056a54b3c5e99b1f888cf47c4bb34bd65862ce4a94ac67a7f355360ed1))))))))
(br 71
(br 183 (k 7 12 0x28e4ac65613444859a1928cb34ea242754688fb352a17b2f47d2b4854b3d247550bdb28e2465493e91a6890a10f47e3268b354aaacb447d4f2dcd7579a65493d53c932aec396e5390383c7c1a7075392747166cf43d9b1d0a732c7730457ade3ea393f679af05) (br 190 (k 6 16 0xcf2c4a72bcb72fd1f9da4647d4748d0b5ec94918a72c4d95ecb49ea8e6999e6ca5b35474589b24fcd340e3e32d115791f5b889464a1678d987b34152c12cd9e5395e5b9112de3e6b99b05) (br 197 (k 7 16 0x11f594a523e5395e5ba0e87a5e918af2dcd743d7b251a62c4a73657b2d0d934d7a96cd45ea6a9521e699471d0bd30c9528495b64b18396e206a72dcaf8f8a92c4b729c69acca16792d2c4d987b34304cb344a129cb36795e5b8af5f9af05) (br 204 (k 7 17 0x3347555485a3e6c829d9241a731f11f2de8e8924d0f0a18395e87b6434d6650b3d9b2519a589b33520e6b8bd17aaba7287c94d18f8cd1f4d15899e496171d1b28f96219a87c7cb18ea169504592e69c959e588399466099a8792f57c95b23346d1f66a51e5a24a9aa5a87b657a19f2585a944fd9e2bd8734c549833f40e3e28daf05) (br 130 (k 5 10 0x16661c9481b2cc127c0974da9582cf27a53adc8fafc0c9abc2d3f57946d7) (br 102 (k 8 16 0xc351d5b544b1364699471ce7e81c7c58844a32d359982cf20633da64badc29e7a6cab614f25464496aebbc75554ae3e5babc8f926ad8a1255b30f2ca3a91d9eaa225f25445b20a553b4c53cfd038f857c891d493abaee1fd4f1f3655e47d6e29cb7304494a51d489465a6b32859e224753661f61206589b23252f4fcb13660e29d6e54c5b85f2954e49b4d3f23b038f8b7304b1089465a6b32859e47c24d1f56ea6d987ed4589b20b330d4e96b4c53cfd038f847539554a73fc7c47e3a8924cb12aad957881c7d6e304b12cca16791f3661fa7) (k 7 15 0x5346c94ea5112589145523229d1f9e9d4851a64bd796c864cbe7a8fa9a5754d22753a391f43cbf33e162bca391885a5cd934caf28d0f5e8bd25c2cd4a53b4c8fa1e52abca346c949e8da3ea9a51cd33657a96cd4649821b3255ea6a9512f2065bc7d4f43d5e21f25549a62a4af14f1f42ec31d)))))))
(br 64
(br 183
(k 7 12 0x1b32f1635ac445b8a7232b32226ca84d15acb44f54d3255557a0e5b883a859ecd03f9665fad4952f63e47d120798396eb55391f2fcc185c7432ca78fa8e6b84494e6b99eb719e6bc44528fa66b2c47ccf35ccb8cb06c305)
(br 190 (k 7 17 0xb7216c1112bf4841f54742c8d17e50b645094e6b9d64a68ad48586ba3e9dc94d151d0b5acf4365473450b5a86ca168fd842d6c3715b46cd6436cf64a10b5a90b25b2aba29485a6a5abd0af2a4d9508c938a32688d328cd930553528fa2fcd72a67d19e6baa6a12a651b456b05059c7c50a9d0b5a91a44c745a9964f51d41512224d933d07508b725d0724da2cd) (br 197 (k 7 16 0x30497a169e94ba691ab50d947d0f42e4aae8d7a6af42a4a12cd9e5bb34344b787cb485c7432d9e305af050b360a22689255253924b4d234142cf47ca735e4a68cf56a23268c150a14e8f9a2b596853ad63a183050af41c7f599465496e5a89b1fd83255290b2245a86f5195e44a9c5395e5fb657a2249343c65c7d0715e3e95250966cf2dd9b61) (br 204 (k 8 16 0x14d1f48d15eaa96e3a9b24982726c912a6abe4a68d861615e5b967252859ecd0fa1c8cf668d69c483284609467d6758d3348d6c8eab511f2dcbf17ec91d56320d0f0af53b5e4abd16e5f91f51d1142c1f59e599867513251b656a32c4b99e6ca84d16697b2d28e5b860cfd9e3352d8f9ae1831f51cd7a9c14518abd95694b48c8e23e9a3612caa99ac4d18459a467529c66952898f8d1155539264a9a2b54166655d4f47d0f586171d) (br 211 (k 8 16 0x344608a5a733d10aa5d348d4b56b25312d2b0abcae2b6a922dcaf9e90bae86bc969a96af43a8af6c92643ccb859252dcb3224a167b341425a9527f8f8c25e91f448b553c74438eeaba8e538c1678af6bc144b94e6c89b1fcbf6088fcbcb28a76cd348d0cf47cc3365425fcb4d112f4464a68cf56a27a85cfd472dc1cd5e429a681c7c32e3e5bc9cd7828851422fd4eb58e8a512e5a9b257c952d0a32bd4e44c757a1964d9a29e8ea43d124990f1d5b2af41cb70af2dcd92ce4a448a950b3d9b61) (br 218 (k 8 15 0x22268ad44ee7a1c4594685195ea742c64b651f5ec955507529d1f4f4d95acb416e60c7c4f702cbaaa3ca9d6b1d0e2418752d4fa658651d5121126cabd0733c6cad413551579866c99285508af25cb768b34574bd1e4095653d92925284d166a9493a7a53a8e444cb25a9eb063e29c895b860cfd47678cf42daf05068cb56a20eb5468b532cd11346142aaa694a94e442d352d2345ba3e87af64a1268fa0e5b982b58e85ac752a43c609971f41cb715259942cf668cd20e85a3e87c954a21d5751ca7182cf19660b5e0b53) (br 225 (k 8 19 0x978339747d324832cca7a685d535474ee7a1f4714685195ea715ed917f0b47d7b255545951f4f4d95acb442868c7cb2aa250a7aa75ac74538b72fc42d365fb064a143254b57aa508921e8e992a126cd157a0e15283a84b36796ecd065983276ca16182bfa38cb1965fb063e14f1f5b860cfd47678cf42daf050d71f453d348d0c350966689b32d12f47caf92cf56a2bc87a3e5bc954d4b57a2dcd924d0b24a5991241cb350b3d9a47c5556aa723e65c2c21cb724e3e2be16cd8e8888cd2a59660c7d47182a3b5e0b53) (br 169 (k 7 16 0x97a5687abcb3364858971fd364ab049fa26528fa284651f4c135cda35ca71af4b2169a468679866ca84a73465ab52168884b95ea742cd9928d942eba15e609b325a6a5abd068966b58f9120a13caaab55394f51d1f304cb85c74474c9ab8eeaf90ebb96e87a0e2bdb2498af858af264a92dc7d2cc8920e59a859ecd2aebbabe4f8ee43a8e5384d912c1678cb305af05) (k 8 16 0x2bcd329ca32dcc10a32cd8268a347d0a1060b664a7d24b51a6891c94499b2365434d368929f4d91651a688679395094e4ad395f8cf6bc94d19e87d20c6c8ea7129cb2a669e9b2a11b28fc6467a3ed1968509a31f1a66b992a78ead453a4648c32d5e838feb328ca92dcb516abf0fa4d97ec19291f112b716ecf82a9429cd93456a58d4a14657a9d0b17e57b64578e71f92828d4eb514ea88ea858e91d96af4196891124ba6c21c371dcfe4490f6ca845191249b455e3660e2bc5799254a0ea12cd9e224cb3456ecd)))))))))
(k 8 15 0x4f92ed914a8e90a828f64c897a5c4ba6c9f2958a2247d234c5599a265b3c57a162652f25e9ea3ac142d115a8cf82897a644f67e97c444d916659264fb04bd62b5c609961971d18297cad5e0d10ce3fb166619da6a5d9c8724a40e5f474fc7c9684db34d96289b33c971dc7d20c89254bd35cc59290b47cd9316230f1b28f99e19eb59a8b124ccf8e89f2cd1d135b69551e63a4fe7ab53658a27e879b29715259b3d9b07))))))))
(br 129
(br 130
(br 143 (br 101 (k 7 16 0x96abc64a929d26e90b042ad3e64a8e67b642746da28f2b4a5a2b4af668a733cb96c89f23caf60d84a989d3668a479274b453b34c1366c39311d579826c8595c549346c38913a4dd826c92714ecd19ed9306c37f06d2bd9a609b2274c13669b7512729d2d54a421fd214e890a9d172bd9a2bcc323d826cdac54956438a93654e22c7948456a4266a756f57) (k 8 17 0x2759aa7067a754ed323c90a5a5aa7c2754eb692a9b91eaf16a335492d5214e854ad255ab499a8847d149d1524ea42b96988cada68d1457aac5147926555bca929d2aaa3cde9a28ab7a74aba3c4eae72623cab4dd550c3335214e8b969d5f1219a9d2d49ab4c3f99eafbf834d3a66ab4832d54716b1d13a579a74dba8b7a74a3aacb9b58ad3452d1868e8894655acd13a55ad49babec2b70b0a4e9ba7d5a3b92a4dc9547a2e13e4795f612ad9e2256e585534dc5baad171564eb3d8a5c85cabcb0a3c952dcc5b58b918a5cadeaec1)) (br 107 (k 7 14 0x2264a8ca2dd43390c4d4582a2a25494ecf4399721135866e93a7c4dd274fd3c4dcfc6f60827e1aa34b88ea269f57d3f1967f1bd3a16e8127ea793f3713e3fa7428e9f56d82b95ab145c89d1cc975696e22286cb4b49175acc51d55ca8a2f211725a96f23608b7d0ca7a6a8cdad6359c2dcc18bd2d5357d2323291cfd5ecf) (br 103 (k 8 18 0x9eacaa8a269752c4d52da1ddc9ea1a88a336708899697bb9114e4cb43911b3cccb3c8c0cdb496b1352d45988c68865cac242c4e729a88e972b7d0ca4ce666266c14f5353661a0d934e26a7ce54b51465cce3229286d0e5a53647472ee99a1a889454d6464e5334f4b1aa723a3d5c96a46bb896b171312e3d8fe419164b14eaf4e961344e62ae9d1cede193114e4538ad3251d4e56750d23579b2cb13a40ade8a4e4cb584d9083255135694a5bb051e24331222a3cb5234d456a32a79b3395cc5c4e8a156a7a668cd5453389a9a9c91153456ce632172ad5353951e5a0cd56993114d52d173398ba4645d23246a4ce50a2e51e2b46b11945d23569c48923c56a54abae5833f) (k 7 13 0x4fce49f93ead31e4393ecb032e4e60a7c7f23d5f9e856ade6093e3fa766628c9d4dca6a727f041b064e5aa7c91a2626f4d32d3993d7c1325cab36f93abf5713e9babf4762adc5c9a249c282cb939a73d4e8ad2d4cb2e53916b3d5389acce9e9fabc658b51396199660a767a4fc7f2943fadca79023293a3fa5d8a09b9733f9c91e65a9db317))))
(br 134
(br 87 (k 8 15 0x14a4ab04a349a5b3348c9d0c9889826594d2fe3aca56e58a873709d29d3d5693323ab1658b16082c582c7ca57131ea2d357756448a42a2cee872719a5155d4b5494e921244585415252191a7491b352d99982475620a7a6b43214c4538ff6913b2d11252b06532f2522422c583290b16093a5bcce9a26b4b4dd3365860a5b292c65f0f12e43a9a6084853a4699a60c74235964a9723354ead0ee669829094ec90a14ba7e5e4447b6b94d32c32ecabc92d99cbe1ecf) (br 108 (k 8 20 0xc92453a3c9a72f25e7f15a9f0ad51e5e3f9212b72955c5895a41c8d4b09b49d3b568655d4953159230d2952e8f2f18a5c9fd4e14e649823c9625caaa56c9d311639ba7a98aa6314c95567655687292768ca631113b33ec7d8e5298a96a2d1c358fe2748b53a8f2f4f8aa8bdb1abb292531925297c851e4dd31464649865eca52343c1c2b561304b1d365291929444648eb5d172a3d15219785cc4521ab94712ead2869e27613f63a1ca5194bd2148e0ecf29a49eae13f2733e0e2b4c51552155a5098b4d28e99a4e9bb2c262ad6099664986508952b4855c97a62c1e5248455e62a6a922e6b295186558fe679544a99483959575574dd3b6d662908a15a4c9a49d45699a6197a5cd545e89723d5b651215252ec59784b99ecb55c24f474cf36accbe6b0f) (br 105 (k 6 12 0xb15fc2529eadd3eaf9832753c5889ba3c7f94c1c15acd4b54e4e853c85693052d94cbc13f2715b5b90e4fcdd3b16e3f93f2f94c3c568ad2e4948be89a7aa7979294d439cbd4f8385095ab724e1ecf) (br 102 (k 8 18 0x1552de60a87275b9bc2b51d13a60d567a292c525ab124e49cad26cc39188b276622b45f0fd4aa7a38baa5b691494864f23306672f11d57c91a632f0c597a54d15b84654eabc8c8ecc596889fc8753c246a7304b197a3c4c965565112de8f67c7f5fc56aaa52e8e90cbd4e2af47605210eb51588b79bd2f2c67f53d8b070c141d8a2dccb506b69990f0f0b18e92f305078792613a42aac7b21c465064aa268f24d5a23cad21c9350820d6e44e8e5899256cbc9aa3290a46979579dc1d4ecf) (br 96 (br 103 (k 8 16 0x2ee37a74569725b9f48d132448b75c8a08f729064506268916447ae55a2b51a8511a275565b8972044ba748d23c85569948c8b26483b8ad4f52f2f55d0748d965b94755cad47856a326741cb75c891a8f4d41c19e47576ba9497a46274ad12e8321e90a0eab31a55a2c4ed13879aeb73283ca5abeca569252b49a45929f492e6da2433b2c288ccd23cc92344507c18f624288a7ab0ced4351d494cd2f48eaec515713f2f53e6624cb73693b465574c44baaf2f29a8ccce1e95) (k 8 17 0x4a88520c89254b94e94a0f69b20c7d254c5ab4891ad2f2909756aae5ca4c4d94a4a996b104f8f32946521a69294b6c24ed338e8a9a5c96d1e5e4beaec5056a746f27e52042a7e52ad2e526254cb5892f09a12214da4654665252a7d8b070cb5845692a5cc1c979484b61e58ca489978959ea3c584cb4455799823c9f4ea544792a4f994a6a0ea59493309f4a8cb294489727ca8a66852521c9124ca5423d0fa6a0eaba95624dc4ee9a4eec288a0e9f1274dd465297c6593a4dd3e6f24e9ba6696a3b0f62b5c252d74e94310f4da752a2750a2147d13e1953627d2a9d998d72654a13b295c8264de27a46d720d1d51c10aa3ca51d93a224a5479ba0e9f2429493b4ce3a96c3c4a6de9e89f43d1d999494b68f2f62847a94850de4f9ae951236ba3a4dd074753e29b294752d8792d97b1562b7)) (k 8 19 0x285192a8f227d16c525ea718a53a7a10f5b9ae22d3ec515a5597a9318a3e97a569163a90ab111ea7a8a444f4c583a6e48dae252b8a8288a627924461de8c54f52929d11c38bfaab0713e5eadc6c5334f8cb47b5c49e0e6593b5b69a4d4954ce630fa8894a4e97c1c94a5e8926ea0a6a998f688d6c47a5f2326b3118aa5cc89ec1cd71119498b99253871272660e91a6351c696555483d458518aaad6d232970209b9bc8583ad66590797ca571293614c5111123d8a1ca53d535474d60e98907225315363a35cb791a2351ba89ba4697a9288b146bccd3da2a7423a91b1423e6ea1ca60e27d33979554744658a9f5b8ad15b574dd4f252a5c1d116b883a5ec526e97a772987c84554ad9791e4fa9e6b92f4c61f2d))))))
(br 142
(br 98
(br 102 (k 6 9 0x1823ca328395aab0814d9624a94622ca32555633cc148c32a24794eadc8ca92908794651f49c8cc1d565253aa7) (br 96 (k 8 15 0x96894ce54d0a76187a8697d1c489478fc9c5a4b5466524649a466ab0713651aa290aba1d45b4a8a31d8459069f083c9a229b4092f13c5f47c9516c9f5c88b13c4589e8928d56252a4d551123e5b4b4aaa5aab252a4ad53ab713b52d3387a8eab887a66ab2769e1564ec3d4f939474ce5e157a3ab699c3c99a8f2f5ba2e9716220e734f89f2b8955b83888218ac329524894e897a86838f69f2dd722428881b6d28e4f272a4a7b5755b3c678894f92a1d85bd3e87ad49b13eb7408cf3984f8de87ca41cce4894e8a317cb5143a3a0e93a7d72d7) (k 8 15 0x52569027cf64bc9d57252678f24ec7c8c92f0f5bd3467a2e4b5175ba47390ad93894973170eb4767a9f4319e525392d329274b99e56f2f1694b497979ae25c5f87c440bf991c4952e42e4fa49da4a1ef51628729204ab2e46b9e4948e6559570e2525c8e6cf27ec628b29445212523c9a339324b94ec1caba8e8b8949727b13a8928e3fc1e5e14255a261e2af071ed230b94a60f0f1555ad734f6b84bd3a4896e8913a5597251d274bd4394c1d3e4bc838f697a749185aa872f83a32b95384b65e3172d5461e2d53e2d4e7290952dcf25aaad2ea3)))
(br 102
(k 8 15 0x22e8f21c93a628babc839825b95e13a47adc659821b65eaf44857b2d071564eadcff1f23e9309b83a2e579352149d5bac432cc193a3e9785bc79449529d2c56f3315e8fa8e99883aa5174bd4914597d1c97a633327a98a2eaf15a4283ca256e29b495853183c7d3a25e99a74325494ec7cafa98af276225868f90f0720e98c5c8396e57a2e5f22e7b479272330725f3155a9c4a8e25590a255192ac6747919888a91ccd4b22b0a622a6f22c92d5163244a3cbc92a0eaa725513548952c2932bd929d095648922ca32ab568ad23d42cf)
(br 94
(k 8 16 0xa921e478ca4288525582534c143c5ccbd5e1474ee0e8f26260a9b0f16f51d6e51d2f2f2bd3a23cd749c971474ee0e4b9ae60c3ca69ae87abd27290c197893adc97a4eaf35d3a0c157c9d5751d0f49ccc0f24e8ce894c4c15b945838c16996a2d4cb438b72b4c15784593a48c1cb530460abd271f1521a30f4b84ab04b56b95eb125a2430748d31102329bd5220ea947847902a94b847a8d3a48d5b4c42b68b078f8b72144aa7b2f5a8ad25298a7b2f35d1715a5ac7d5ea7)
(br 90
(br 88 (k 6 15 0x33cc334468a74248f24f4a3a42a4c1c33eea90d0c3e84a4e87624a8696d353994adc85079688fa948e66194ea30af6893642aac4f4e23e9191652ac1) (br 103 (k 8 17 0x1cc550873da9c50ce2cb892c08a6aaa7c275a24a94eab14e4aa4212eb79552d34c932bce612e554b4d32bc6995e930ec839ce52585794c458521093b0cd62624da33923eb0897294e88727c8d254af117a1aae83a4d721f48d19294a75634b556ad14e559426b92aa4aaa20f290e65c9577335d5a850e64295a254a706164ab53a0852b65e83a9c83a7c935c8c6a6a71215571112aa48a935c41ab4a728e839791c521978a38ce9a6515a41d2f0f74d328b6522532d12ad32bc7615e429164b92a539ae83a3f292b8308914855a5394329292569245692b390faaa92a794e845a0c8525c952743bab556b70ab1929d243295692a275476345f20e3da7caf2ad72c1) (k 7 16 0x13e3e92a4195661adc5793e4e5ae27c976096e43cb74bd1725c1f6768ba869793f0725e8bcc45cb06522dc5196ead92e9898329a3815ac32acd183a1c7f20e9f20e619395e55a4dadcc18f96151422f6569672baa8a909a329524a4982491a67a9d23e28d3d34c9f8392745d1f5792e93047d5a6ba5e7b48c5f25e8fc1d11649235b9111278f92797c1da6a7)))
(br 74
(br 78 (br 96 (k 6 15 0x1554f652a4a72548545542a69ae4122aed553d94a925255216cd35ca7229152b6a72a48a9aa9723d15538a929c949555725106f19ccf2dc8f548cf4cd737d0d35ce444cd3e8f99ec9) (k 8 17 0x7f5d4a71ee0e369121bd4bad8ad98ca45396f334f44c652448f25ca22af20e2e56e2635132457ae55ad31295068a998b7345075ac16d0f4ceaa41d43a08a764d443268b29133aa993310aa9a3454cd7d19ec9a8a5381569072ae83d04839920b699d557d3255b512a241e5221ba82deaf4141c67a46838b9286db5124667d250a4f53153c67c1d0f88aa4988c3289722e6520c8d24c5072dc522bc5bd1461df4ab1a66920f2919e98a4683ae5421420aaa4b92da5c8f565e68ab2e44a60e91df4a6abcd332847861d157d31a269495bb69a2a10d2b2cc491a6265dc8b93c8cf35ca728cd364832c8f579a659d5b83946d4b44c295b534a6e1652c5db6833919e53962535399482e60ea6a73290ad5c95e53b3cb16985bccc5260e44a9a98ca5475d)) (k 6 11 0xdad325c6796244a44a312f11e4516e57d8c873259e2e52944864d148f53aa44f95e2c51e409635cb04ab))
(br 70 (k 7 17 0x428a9464ca4784f91ea92bc5791e42b057255b3c23d524595e2a5712058248c7c3291e55847c8b27cea428caa92bd72a70b90cf45155521d582892c46b9a22da20a0e4d86d2a6c2a48c1c2aaab94f4a1344ea242cb41d11328c4a72358eaa4aaa152899e8af5c9a2cb1525854934d730727b1128e8a614652a4c90a983a2260ae50a9d) (br 66 (br 86 (k 8 18 0x34caf2ac69994c90b90a794abd9ea6a4610650aa4c9448c3489621965395ecf22457c8d4d4e92e2e637b3d4d25da63254654447f0aaba6618aba40a74614592a682cca9aaeaa2892c4274b1289939521e99aaf6560d8467837b3e523a8b9484312a53a41d4e13aa96663e5884e5574859e9d0a3a3a765355383a2e97a872914d9493b1f17290ac70a1d4b12744ee174a14e51ca451a74b10cf29c9d54b3232529aedd72a2b689ccc4ec7cb19a84a5824bcb490a3ec9b2db421caf25c43112751ac83a4c65a5ea68f64b95e5b9a65ca9e5243c5cb5cb728e879729329e6623c47972a90b932ca754a749125c4e8e65cabc549925cb4d9e0552bd8664aa49116154902192a9206a22a6ea9d4b483a9ad31522c902c18fd5494a3e5396319) (k 7 16 0x2aa90a82a93044492947c54a8b475760e1f489194a78ca29b4caf48441da75d6785b20d82b908954b9a064de6c2e0a229ca5b356a4cac896114721ec3b0aa52d2535d23f35c293548d4d33c97b69022a27d5b49c95385252a8d1692a1)) (br 62 (k 7 13 0x3d8864b85ca3d9e1d46d154a144aa4910ad1d555195723c8ad6489aab4509d465715b125f2d0f264a5a15b2d3a86d4c4cb6103a8ab5167a7b1154a745496e1729d3a84cd729d9aa8c2a59e5b89d6b8b919e288818cab4eac1) (br 58 (k 7 14 0xaf22c9728c5796e60c7b9494230cd32e48153883ae52613e44ae4a128a499959ea92c22c97233d334a4b196859206324a51f1064b91ecfaab045b847ce4b92632965a220de4bab425d5aa726c831ae4b5114e5494f59665196d11968895a1fc655ba85524445697268963071b4971423b906538b929c654f51e3895acf698509723cb0cb70dacb5181c65a44c8354ab44b55b395243591e41ae5829d) (br 50 (k 8 18 0xa933d2122c9105152944cf64891ea967a5c40916389074892ea72c448d7256833c97b0a52b5b2d234bc94d368a5352f9093525d234c6722e4d72ac9b15ac35b8cb3451e2632f4f62226694ab44bd5b6562412ea10f631b459652494a8eb95b91e22c6d33c344f653a5c9323c8356d14344ad679612b543ad8ad91a632d26691a62a792187a0e5167b110b14a53d838d14ba4698897b2ce5529d08f1859e33d22589112529ec848392eb2ce4569925c9a3454e8cf2c4912745ca7a4da6268c844a53d4ed14dad3) (br 54 (k 7 15 0x2448b25cd328c2e44dbc91fc28b932454b3d33b0865b2294a84839ea742e59e49956588b9324712242249748ec2ad15b910b944471bc8459c9342b59e1a9125ce1467a668f8e219ebea47392721a9732d50db53115154cf53a2dac2ae4894f44b350a0a25699ea324a56914464a2232d5ad14668a55) (k 8 20 0x2243059e499128f153448e273182ab0a90a4d22a6f230669324a947e524881fe52a9d2d7747d12252ad4c43120549388af2a4ad445a29d047902af489a62445cc1c971865ca2447972cf24d522dd6144479504ae88354a922a539186a394761c28d330c35d6e61aa67aa130aaab24bc8cb2dcc344a5222592306a71286a30d39324a3b08a91a52919641a84519eab461992142488c2af2a59641b44678a3448b791a0eb94ed1494956968e2372bbc845c55a68a23514b53a1615259296a7a9d2a68a2e4f3650ab488b95483499e2e8f3610f23555434a234915b314f467a6291a9e33c824d8a32a5855b60e23e99db6ea888455687f1e46b0a93919e83a4698ab4c234ae4b0945a19334f54654521549312433dba93d88a249e9c53a146795d5111a4556c2c2aea894f4711282ea222a2a94451264a929ca74ab514ab35))))))))))))
(br 136 (br 102 (k 7 15 0x1072dccf1994c89d24c9ab3c5ba6f3354a3241c47956cf6cab42760e25ead67a0c189485694668acf4cc83b655d56a9b7f18a2b47f45db24f4b08b26c95634ab59e2629ea3290c1d3741d8c4e88cab59e232b7629b30f1b22bcab0ab56943455359ec9) (br 98 (k 8 21 0x27cb7969b417a53cfe8a908aa4584fca47321eb92ae5a850ce2aa7e96887b0c9f4be5225c29e5f291692f4fc764bc9f41ce6910da2e9334688b5694b4fd8d1179f96e45a6d619e84de5299d344a5392ae7e1cd292ad16ad4f66a04b94e4d8fc2715d779f836cfc7b26e974f93f8ba9ed74bc53a9e24e2e97b3c97a6eb712f4b99f0f96ad4266add1523a4a52909459c93925345aa945a68ad20c9f9e887ca5891a4992e65a25f07136b70f6a751a7420ad2ac93215739264b253c9b5cb3a26559c8a3227c97adc56c5c55a52cf0dec6b5e7a45c97adcd708a3ab3c9796e4f99e6bcf6aa35cb743e9ac12462b52e29c83304bd2d4ad9e92f12256992a714e7f13d94a5e8ca7c4de529da4690d360e25e1ed9) (k 8 19 0x1454849f1612ad5aae8b9254ad4ed942869f83a6e3b95e2be2e4b96e3f864cfc9f2bcb7539176b96567ca4585494659e6bccc90cf425ead2e59e2e61ed91825a93f8ba7a2dc54ae432e52489455547540972af3044fd134be523444a473adab68a5585973269cfd4f4bd175cad44e4832e55a508972bda285678a29379094699aa491094ae5ae9784a4819f9ecb74bd9eb509fa5ead67a6650a32855382d55a5ca9d1a2e45ca5e6648130461b28d254ab5894e44dd2faa923b694225e67ab5a32917250ac3511524c94f4dc99a29396a469624995acf433cb753d375692234469304992e5352d61f334ecb4549864d48b8c354e6b29498a9987294b53a4fc2dea661cd52f1ae97ccd4e1526092661a5f29090d5457a5f454d55220d6aa70a148906b89529d9e90715aa721e53cd5b2bd))) (br 148 (k 8 15 0x5367e24ca74c6ba24d8545e8b0728e83d0c0c94e9166994e67c1d43568a1c1d732111749d1f56ce42c582aea6a4d5b21465acf4b71b34d32e8a2ab0750d4d1374785ab5cb7af9274dd5e8fcf64297af48fac6879375265ea6955524d14be862b4cb50c5355ad317a67b045ea86a518644d6e518b1608cfa1ad6332d10a36aea3c94d968a6ab443e9ab728a56a7b075a93916e2de6b4d20e9ca9a712c66b963276733d0f2854b52f0b24b459389224b50264ab4a6a0e97a86a4893a6e9f43e6a43e5a57cafce67aa3908a715b190ea49cad8ca7cb1a433d242a1a7251cd5b215acb2eb432c655563b0947a1cb467a3e31656a772f58cd750e5b21093b16aca272d8cd3582c5) (br 150 (k 7 16 0x11754d4109ba2ec529d5125d23296a7aeecf2a6a5ae6a7cceaa267552b36d4dee233e1f2f2aa68a62ac955b490f506934d26a9b8cf3153397d0c56e9a47cc59c93fa186785196f0f29cb153c8fad96fa3d346ba8e14e9f2be4f432b6a3ce67647cb115e66b2c65dd45cce62f19) (br 152 (k 7 13 0x54d4522e9dc852f143a29565c8a3d0db265857c7d3d3642b54d8fab650c996ca7ab590cd42b54553497a0e60b250f45e3e11e43c1d1743db216aad09d5695647cd44bd5b4567a6629e5799f23287174ee7a41d4d5044d53b83a2e87a3c1363e99a7a6c962ab20e8b9ce32cd) (br 154 (k 8 17 0x155192249526cea4aa9646c9c467e4452a0f79064a75452ad9e275454dcab8f89d2ae66b51b258af450d691b52f48d5a4ca0e14e57c7d333657ab90c92a4591c4b98f89d336667d23e999b233d3366a244e96e172bca753213aa6a64595695124cb69fca717239a6f5b4cd4629d0f21e5aa7db2132ac9b3555a4b566b140d956a76fa23f79366a69bcf4699b228f4d36433e0e519cc569365eaac33d235693233c56c7e0eb95a86d2b4ab13f584ab1e60e73156a30b5ae97ab922e51b658a32c41e7e87ac76119f450a751cb7a6a862eb53314cf4f4b183aac3160e6595c839cd9b19) (k 8 14 0xb547d550ea52a8a890c14491f56aa48bb64558d9be91fa992332e8b194bc2451727249ab2a1a2eb514e9fa6693a3e4fb668a5547535d394ed1712e83ab2a993d4e6465951f9785cc5c839969cc8ca8cbd4647d0714e9da7db345276a9a3e2775b53d4347e8a97d3642c51b2b48d95a6aa19e8fa67550cfa4e1512324679075363eada2887c7d3368887cbc53cecaa95ab1a1e67d158a5045b95e87a2ecb27667c1d4319e8f8cf43ca36ca66ab574a6a0e731178fa3e3254c83a874524e9b907554a2d5d438b9639d856b36b194daac1e47214be7acd)))))))))
(br 108
(br 130
(br 147 (br 131 (k 8 16 0xae31a86a72cc275512773f539bc5f1dc5c9971f10d538a75cb4c2ccde27457204b953840a9cb99f8b92fa8c730b95999657c8716f959924890eb320c9ea76cdc8d4e7f2f62eeb31ad0b50ec62750d13a86ae44887d85acccb518afe0d3b58d43172ad996a31597b60d6350c3e5ed4324c59996a32792b42d8358c9350cc7a16314b9c1926a32d89d11ab951462942539730d3f88696a52b14a08f6b9284e69f060cdc735149d9c86f17cce14ec3294a934cc12cd22418c530cc11cd4518a4aa750d4fa5c6289f5a90a464a1a28ca2844aace1a284a727d72bf) (k 8 14 0x14e4f97ec525425caf2fd5614e4399c972be6e33485868cd434f61074d43573251663d9331ecce43519494b0a6b390b9a089d3da7c4eb255ea38339fcaf47c3f95ec90fe9f538a1992af8b867152753249f1f43a93e3392e855fb2c9f8de494fe1725094b3917250cac529964e89d1d542c92455e24492996a1a9e2e4dc732ad2e2e4c930ccb4fa8c2cd336297223269d36fe658ab2e52d9282561aa287739a7ca2ad419d3eb913e19c9f2451a3f89f264932247f62aad7e518b54b851acccb2fcb98b82466e86a540e69f468ba32ae4969d45c92ab52955ec1)) (br 153 (k 6 10 0x25c5cb04bbaaecb0b9928af25d833f10d172c123291a26a0b2d9f472866590a32ce7372ae4f4b93245cadf2b8889f1cd9627cc992c7ca3) (k 8 18 0x12f0ba5a7d55a08b92cca727c86a16d395a47074ecab93e27c971cd6b54e966795f37125578b94652569c7c629253150b64c5c23c8d33462a7433632465239eac250d142bd3a182af48ca746ae62e33e8e1a65cc5d7e13a478a1a289d5c88f29edea317d535722e4c18ca4a29e574b242888958bac2aaa7a4f63292b4e0e08f53eaf071174ae9f4b296a727ccf0c12e70a9191167abe6f3919a53511494629b4a991f5ca6e7d2753e1831926f2531592216b95156f4de56274b913d42d174aec29092542d11486a62357d535724ec1c908a78bcdc9289d5cabcab042c653548525a98c52353db08ca2bd562228d5f54d5cafc4958246622cf9ccfc28d8a86a4a479426593951d4e958b94f50d284915785ac44a132c4dd47495729ea1ac167892cfcaf0992ae7ec55f92532e3f2d)))
(br 134
(br 135
(br 154 (k 7 17 0x65ca9a27471532c652bcab298a3251d3397913536c2abab433d4725b3397a64a48c5a8ab21b5a50ad2e4c550d469a25cbd3366212ead15a5ca14cd67c9424e955f91e578be4cc56922932647b5352f25ec51569f2844fafcc32bd2e25c9d12e4f95ead336622e4ad64c3992b8117e57a5d9ecb) (br 139 (k 5 8 0x16131430e8e95a6ea5c944eee6c189741986cb29261a969b9a72f) (br 157 (k 7 16 0x25585554c50a8cb5494dd27bbaae4869a2fcaf51d3755d9e25662cb24e255755569a21555ab94755d27b08a9aacbf2e4b5a7d8ac1155254c539b6ed38c689aa661857b4cc352d5356e6e16598ab6aac4d53ab8d393cbcbaa323063f99faf10d475d52a28f652a9754650a2c4a12b4ca17e5697b651923517e4519e5f954949974a4a51953493a3285c28bf2f4a3aaeadaa9614658b07) (k 8 15 0x31493a6ecb26ec294967a63251555266e18b8125d5da9949a7a564dd5f53d2b496630715b2e623c9fb5ab6d3a48b7aeeb48bf67ab7498984b93f6f10d971fd861870755c83ab737a98b78d3306ca92ab7499887f56d575dcaf30d53a5849d32658a5a4f7160d24606cf5399cbc2eaaa962ad23d2a2b50a6293749cc525d8249d334dcc56584ba6f3352e4a61d772caadabc5f93e5beeead95ed349c95a96b7b0cbb89f2bc9793cccb7ab699d4e5f4d18930e9a5acad2b75d52caea3e4a30cb117c58cc4cf6585ee94a98bf61dbc4e95b5d8389b27d8b52c9689d30e964c6de66dcc39b1661d4cb49654948f98ab625c9b2ad9f1333e3062693cce5f47))))
(br 153 (k 8 17 0x929bc4a55a075b7a6b6165856a4d3b92a86af0ce3159f569a632c5ea44539451d6de5346d306862349d33b2467d454eeaa1ba52ad57cbc50d5e2fa1c978cb17a912aaa184dd565e1bab55e970970d34a91a56c9d5e9f0bfada5cd0d2d97d3c5165e4fd1c94a47371133434d60935ab93b4d54d55d962ab3b29aa4cd64aa18972346297b710ab4ed2a11ac1265223a97b5513265982c91554a492c9d3b5dd1333ab65e122bf93e6495b2fa7891a32a4b2f772531353c658a1d445528763568ab27c9325d8327a3afc4a489a5c5b34d5a5dd5732582242486aa554d33193b53d5589a520c6bba5cb32aca7bfab43b92e53a7c0f289ddcee2bc67ab846abcd353b265e1dc5b95829a9ea2c44c149488a57572534315acb9b89f5756f06513d575694253956286ad2649f588ad27d82971328b12e45b368ecf) (br 144 (k 8 16 0x1655bca6e5d5b153ab9dcaaa4a56a9c94a5e494c12e4cb12f24eaaad4a55e42d0f270991550dd2997ab55e41a5c57a7d4f26291a52ad92393cdc15a4fa5e966994318256cbc5693ecb0ad2f6169dc964e48c958b3b2cbeae2af2fa7afc27e6e918bf18b290dea78e63f97f2313f2f9384bd5b2720c9f4b91625d4f4ac8b2fc7f29e4b97f232570bab8971fd7754c8b24e98a870b1464b84dab49f45cbe964ad3712e3f94eadcbcaa8ad9799295c2c5eca5a707125555111d66e85a5e11b370a2996224caaacd2227549491a872f5789d0ca6d15a4b9d497a9a8598283a35a6cf) (br 147 (br 131 (k 7 13 0xa795a57d4faaa57454dca5a6ea7a8b315243a97a2b5554a9435250a4f55150d8b29262a2a562b5852fec52cac9556534d1612b4109254649a94b153ec7851a9c5f0b328d4e7faf8971cc932cc1bd5fb19667f5fcec29d0b14eada16d3a8c7327a98a8a4bdbcde554c93f8c3a78b198291182ad3257f230796acd33049d4889d34d2332ca32cc60afd5a264ad2843fb561bc7f4e9a6a7648b350c7b29d3f2f) (br 95 (k 7 12 0x2624b65e4b95e1e5434b51346a649da4664857a9ca8a569a2e52d2be5e25a69a5caf54457aa34d12f4b95f3192ab43290a5689f5ca269285c9fca6a4b0b24d2a2ac594ac39a7cad62b04304974a891982ad328988d295494da0934ba46ad3a8972447312e60a54fa10b27cce2d8e6ad428a1b0485d34858c5d7d7f5bd57d594d42cc9c9ac72314e3dcc51acb) (k 8 18 0x13a15aa34ee4a6f048f0ea3244853395a32491146ad1bd3a96cbcd3059b2458986916593b4be4a7f1322748d255969281ed3a50b2cd32341e46d1ed9659a6459b04bd4889aa8d252cca128a285311b53acb6492530656555312aa46cecaa8ca3a92b2324aa6cd4254468cf5919692d86ab2f12b2956abc254598dacb247431932557a1c0f2969a69109296d459693a69ab65e3f82c92a8c922cb494c126a304cd2cc21d0c931255eb4eaaad579069719632cc14ed434bd29568da3a85ccbd4330cc92643db2d3a32d1a166a1926cb494ad34d4e9f2be9794332d250a1c4c3718d2956cbd2e3f90e305633252b2b55f17))) (k 7 15 0x14e3f9731132c17a66c952eb7a3ca3d3c226ad4ba9669cbc11e94ab52b888ad658ad92830ccb2e5233ad5432ca74b8da919828d24659b3429675aae342cd23306aa305252e4a747a52ad97abc46a7c69ac695856d5c5691ad352c6997ac3aaea5d549f9792fa3afc0e6498dc635548f5690624aad32ca12fcea2aa94ab52b27d5e45812e7d1ed5b2f4945997e5c903111255697e5cb0460a35a6cf)))))
(br 136
(br 102 (k 8 17 0x9ece5315152548423d5a92cb44655e5a96628a908592465a650ca265454d65a9d2ac8f1cc4bd2e5b0ab23e7e670ca1c4954e93739abd5acf13f5388ca8a9ace55e272af4aca799c7c8c94525f372755a9593d2748114b9e98a98cdc98a3262d15359c84f66e6453da293abcab4c5496431727aa2a4a6289d54c2d67a62a633757498a33459cc1c2c25aadb2d5689ba62ad9a8569524cabc812ac8f9285690647aae324c51913330e6ea9c952a464ad6584093a55a5d8b0f) (br 98 (k 8 15 0x10714e9acbd1712583aceaba9e9b9398ba5c4fa6f6309f1fd0a27d4db7a962524e956ad27d2e14e55a26ada6f3d26a9bd36733f12e515711511d66e94973211732583a8c45891274ad4e52e27e9743894a5c25d6f29c9f4ad394095694cfd175fcb4514ab07721ce69f8f8bfa736755e5e17d4e2b5394ba6e51ccc5856a5c89ba52b1ad4b92ad21a6ada3066d4855a5e93f0911cd5726d5a53d565ea5c4ba1c4a52e60afe5a26e6d2245597a972fe6b0f) (br 94 (k 8 15 0x5544ba9b6d25e8fa6e8397d23e83d5591568bfcd9064dcab64ac695c942b4a722c978395e2b4c95fa2f3d09ed5d7e438ee23ec95c5634aca35392e325710af64cf49197a6f3307b2ccd325d5a48a5623c770af5155a92a5ca72465e1c4b99b866d2fa2a4aad2452b8bcb42b5192fcb9156aa5a894abc9b90294a0e4389347d1e9b27e25d5b4bd074fd59a9afc2a57e1cc3d2a55eb913fa9aae4a45c9715166499cfd315c92e9bddc47d33a68da4ce7e4bd4c5f972c34be6b0f) (br 146 (br 74 (k 6 12 0x11f55d37325634ac4dcab54e9aae821b2b4b09f9ba5e536678115f5d17264aab5156c3cae8b1c3e9a24d63152ae913a8ccd5a9ecfc1951956992b1d14a3) (k 8 18 0x3252d132409c494a8abf29c0e69f26cda96952b916352d07304659829728e6e58cd322ca35c9562966792f354bca5a5e8bcc415d6d27ec649aa669cde1e2aa22a246532244a668a43c55a1e970b92c7374ee434b242649215c8caa95767e2acb92ff2f13fb3aa6c3aee21d730f08736912909533721e64c7e6623c8720c8794b9ba5e8b9b4a2a1e2a4739b8cf47956991c65aad0711365a369314dc41d72694608da64db66f2126e85aa28fd14a5952aecfc9da8a514b99792f9b9455767e4fe1f2d054cfc6344d724b97f58e8a4be524866f33569d4b19469599229cb94de429689730494aa6bf07b4f926b98789fa3e87d4d331a699a1e27ce651ae490aa2a5a7e9988bedd4b96cdc1958387ca55a7d1373e8ca5c94e2ac67a0e5fa5c7328c4ad7e9ba5e8fccc69855b3c979a89fa6b2132887c1c3d5a85)) (br 150 (br 78 (k 6 15 0x10f15222820aba48b3cd32e66a5aa8aad21e53820ab59f550ae921576aaad6795512eb587e443a8b9306ca43ccf2e66aa2db49ba2e45e8a0c4451b56b310b088298b3d17568e33d) (k 8 20 0x1c4288ea3695229c5a2e98251ae4659a69b91e5c89123c49a2626493244976989157a673710e47cfc5591e57a674f678cf53853b4d874cd4b2b69488b24cc15c91e55cfcad8b92ae5f574ac39b3d4f5f8bf20ccb30425ccf304ea1d4991c6caa6d549b91455097b08972648625d36b526e5ca32b6cd61e1d4710743d1b4cf21c151969b9825c8e22512e3526445154b1aca97899cd8b94c6e34508b28c994bc2ea5ad447a525cb0a8ccd62ead0cb304cf2e4ea2e47232cbf4c93f1830f4dca70b93ab3c94e554daa83aca537228bf2a82b52b27d6f52d7294cfc33d5b2f4dc56a571726227d730f5a9f429c9f30572182b923cab172ad8b9919832f53d3717e6987b5c9825ac5c2d4cb3d92e60c3d5a8d)) (k 6 11 0x11f4bc9525e8fc653d13756867ab4c34aa3226e9f2bd72157a6ae57f0f1534a459ab6a6ae6aac2a2e8cce456aba11f44efa2e73aad5754daab0a2fe7b21))))))
(br 146
(br 140 (br 147 (k 6 10 0x60a0eb5214a528e97af49f92d9da9aa08ad43e5e15aa7a3a66b912e5fa1e57a5eab27e2fcaf5fd3f9dabea395ba69615554757e8345) (br 135 (k 8 22 0xcb41cc12bb4d4b46053f1829752cca2669c9975a0e86522b062e4624bcab45e4212e5791252edd83ae852abc4e67e8b25d4d9aab4589829689741c60a3c9aae441ebaa5ca55a751921368b30497569f46087d5c869e0c9f92ea6cd45597e659732156a148b883a2eb915e4ba3ca593f56d0760ebb292ad5a5769a3ea542fc7d9f96da694a2fd4d2ad2e5344f942cf2ac55a5d5a4b54d6095d2b5535955553549186c5aef2f83ad428e85a3d365793f41cd2a9689907c0ca48115a4d95f7d5f88b11e972bcbf5593f56ca525ea5c1caf5caf432d07408bd2b4cb305139489727cc132d565cb145690a26ccb478a9cfd2b4cc4799f474bd56cd) (k 7 14 0x9fc1c1a69fb36bfa77455693f64c5c2cb6da9cbcab0a3ab55d3353d9f866ced0b48e0e2d4c527a69d1442d5a36ae62f39058ec2a2d2ca334e2e9f89fd554797cb464cab569964292e25c5fd5aa1d1ccd1eca3b2d9e2f467ca4ab2e49dd4c2e5775693e64abe5f33))) (br 85 (k 5 11 0xbf4cc9723ecf0ce5f92f2727e56cb1cfd2b2fb27a087324e6e19fa92fd2ba9a9a97c3ca3) (br 155 (k 7 14 0x58c9fb06d330c34d5a5e99a62d04294cfd4a56add4c33da661cbc19e9fab6adb1b362bcd36496334cc387856d951f9c8aeabf3966e7b171a6678e4982a2aa234eb634edaad4f44b94e9eab6bd3168255d3fa984bb4e5f07) (k 8 20 0x10f2bd0b44c23e5342c6956d5725d8787a5e25662d052f83a26734ec369462e89b2bca728c9f20c51a1c60a2c8388667aa44d93e6d183a0a6a3aaaa89568ad28c83a7c5a8ad8ba26a73e867ab4c32c456a6c458ba3fa9ca34290f2b49695acf24e56a5a9f29d4a5050b08b5496241d36bf15aaaa56a711756abd7a22ea762ae460a5ecc883528b1ab49f43d2b96aaa2b50a3c856c1c62cc383aaf2f4d53b09787c2c87c4ea60ae43b0e3b92f0f29c56cb9a0a5f0744d175e90766a3c4ad275698a25641de51f5e8ad4ac9f47e5e9e89cd7c2b49f326963baaf2f15e41da71f1395792e9593e2b4bd5fc9e169d847ebeae95f2f33fb1b362ae5d5ed3b47cc5bfab427a56a3c81539965f98ac911f5699a9ece62f45))))
(br 148 (k 7 17 0x2fca2ab4c10d4ab47183a272108ccf64ea584f60e8bc867e13f83a273d9ca6687b1425d4987a3e9ba265392f58e2e574bd51425e1e488c54fa8e5295a5eb0456a8e67d0c3a8973e9225297a2fd5d2f55b2f0a7978bd5755a8f15e8ba8c5384fd5345cb204e655acb8ccb44b63214756a4261c3e9aa18b6ad4cb19687d567213d90c5d4735) (br 150 (k 8 16 0x11f55c5148f5693ea49732f2aa98937659375265e2aaa4a62974dd830f19655d37a1c4c262cb4f55a2b71ab193743d4997c5c879170eaaf43d9a53d3f47d272da899471351329d1e45ca75ca4e22c8f55cbc29d1e14b355c957390ab97a8e93d0d5a0fa8151493a2eb920c4f9064b956b326c27e1e515132ad7e8bb1445d7257a948f0aaa3cabaeab48ba1ebd6090f45c4868a2bd7255ab487a2e45d4ec56583b94e93abc2067297c5d4719) (br 152 (k 6 12 0x8bc853310f23cab2d69a9b8594cb4bd5b170cb0ba28a6ab4a310f4869a8f27e99d4d6113949e2ea3aa685a9aa0d1632cd19621f2f0ad8ba27432269922ea332e4335) (br 154 (k 7 15 0x334c92d55b6d26e5f972c50cb49d855469a29ead315539ca5f0f4f422ead4de862ab7d314b954e731327243c87c7d3f52d450a751d175c917a295643d1f45d9a62ce4cdada8991e43c97559215ca2f2f19e97a8e2e62f435690f45c12f4baacaf87a2ecd2e59645d4719) (k 8 18 0x2b4c508f5265f0718b0b11f2b64e8799e579464851e28295c3d6328d4b39c6533067c2d5a286ad8b89588fa6e93ab52ba092ba9a9a13a9f4ad3f49e5e25e5fab52b91c1c296939949d56993176291f046a9aa727d96838735690760c9c8385395ecb50ca341e4ecd8ca67450bca94a6e04acd560e53d072fe2e52d3349c93d3445d2790ab6326a4629c48398a41eab45524b18a733caf28d5614f2f51d4147891c5ccf08fa5c1d27a2c659b3915e5198245d47a284dd8b0733415a6497f2783c8d3b44c2f4c5c69075d4c150c83b8c5e420ab2065ea2c6666193171454de2ec554d4d1272bcc128d564091fa291e52d85514c58bc66733d)))))))))
(br 135
(br 134
(br 102 (k 8 15 0x52a3c8528cd12b4494a54db0452b2c6093b0725a60adc0f2cb28f2f2f3254b8a324c5192689d1d8220d7344ca312f4ca329752844adca12ac54d135bb045ba4aa53f81dc891fc8360a8c97a3acb0c12249751aa652626b7ad9194860e4950743b14af1822b64a528835cc6344cad5b8b74388995a99294975587358cd357856932c1274a52bd262b42155aab24caf4a852af25895ec10af64a324cab4a0a5b2515eb725e9dc1c968c141ec6b9a2649d1d3634c448d2a49924ca8f2541d42cf16e4b95e5684e8ae97184752247f136b11364a942568975596ecf25aaf978c51494e926972bd9633cc54d51d4c64b33) (br 105 (k 7 12 0x3050709d838a6a756e292b727caf978589268513e6149d82294c15364256c7f5a4c124e5a34b5192ca45685d4bd7241d2f09e42add3a2fcb7293259684be6e8393aad2de4212a9294a6117e2749f1dd3644d5a8560b3c5753aa288549d8213a60ade27add27978c14b64b33) (br 96 (br 103 (br 75 (k 6 13 0x9b35d630b4adf476594997b02b9a764a65b1319633aae3da4c2af47b1a264998c606c29292f58525b89714952f4df7f33) (k 8 17 0xa397ba9ac689d0489994a497294cb4505724ca3499aca2e579526a28c892a9aa59489f2c458a5457ab4a4a948d4285bccc3715e431fc5b03829ae333266d1b064690d6318c33a2e830b64dc4c33811474ad3329b06b18c626c5b898ac4a98a5ed3327690a5a92a2e97a668b17e55916431725b96caf16e4595fb7428f416c43a98c60be854ec9b4995b51e261564fa0d13b193c21529a9ae6b193b45d2689897b5c97d9cb79988344eb616f3344d631592960c92ccd5b26649abc7a58c9344c9f932264988599ac624cb726c8610a9332c9ba7cb72d88510a832666324d1613e5fd8d535cc1c8c6b8a9b3344c322142318d1315895314499364f86324c9d2c49f45a147a13e831364fa4c4fc4c9f6f)) (br 98 (k 8 14 0x930774289393aac4d926a52b44992d4bc9dd2cb5dbe8e32d2f9b853214ee2c651a8f610a39dd34c1ad71d4952f93a7c49893a4d63252a34fc1c568b12648d519272152652c93215362b57ed70c1a0c92a524b6b6a3b271324aa6ccd0a25aa3a8d3344e4e5cd4721696b7242cc91322651926659e6f24bd1db48772148ba4e92a4c49c4d1251d5b0a48994a9922689a4896a4c6328cb1ae6a9e2e324b57525f712934d4966632c8cb4a934b451b6628f26b9aa689e2e5297) (k 8 16 0x1494b444932a492a5054992d45190af42a4a4ecaf4a857b5d7a32c9f14a610ca4f13e5bc9c20c8f224954f8865ba146b93e568b7843a3b2cd726e263189b32d86974e84292e9d3584ba74a53f885494a5254bf1062147f16caf61a265187c4d95a5e90a326adcb52141d4a5d55141d2a5d55192e2c969b5622142fc97428db4d08549e9a95121a692ea505e8e4531b50a2c48549d2a52c1c29aad2750b610796970298aa32549ca436a9ab0a4a4954d14d7a0e5711b4b88da52e64baa4b8d54492cb56217538a14c91473094742a4e4bd346049794c952654427d2d3292a3d16e4fa9a29a144f98494b222b49bb0af244932256e2a6a5d3b33))) (k 7 10 0x1969d48490aa661cbd2d49429546a9986b112594a4c2dccb4e95b5a5751965e962974c525969273325a4ca4a5b92f29a56cec92d4ce64954db185b996a8a4a672522ba9d16e5e92cb666484792752d26526cf))))
(br 142
(br 102
(k 8 19 0x56d1f15a689474b440b045591250a747962824d562ac7351b16b61532d1e4c11392259697a76662c6968f260d153754c5698aaaa76169725a0ce898f95b4e49d4647925a14a721ca8228cd23ca32c10f24e89d32902892b68fadf0762860d1d5b4cd1f27562b70c91372e448f268aaa9887522469a6639d144ba96518e6999a73754c68aaa9d8589b95240ab456a2499a54ab12a9d498a1345621968913a9b956a4cc44d99655b063eaf0ab1452d6729a8b22759244d536156841d52adaaa9208764ab4a923483928ab516320e64eab512304888ab989692aeaa2ae32ad4a82dd0699cdc731135ba7444e72a4a32ab24d8a26e4c5352a53a55ab455c450750b3c284ad4952e839122b58241c608753692544a0f7b20f534d63e8f)
(br 98 (k 8 16 0x2a24ece4494a3a4924568a15b9472925acc917192222dca38cddc0ee5fc950a0c6899a3394a519569294dc45a264baac89a756ecf1465f04dadf5324cc328f0e5758d4449a9a3394853a52cb69225f4949518651ae6a22fc7d0fa530cc4315a9328d1649d374849da22c3b1c1c29a916669215590a82b6ac234da489ce44d8eeb0a9f4909f24ca325c92e2c53a485a8e4534a889a7c8b292b89358d3344cb716e3fa6c24c834b96e1062d0753eb517e3b8de4d9061a53ead408810824849538ac3292241a56a51d242086938929b0a93394e8a3a6e4ce4e9f13e4dac7071364eadcd70b727c7ea3a8d720c9dc49ca93574b97e930a64992f532de41d8c25d16b1b2713112468fea388d1e47d4b89751d6ea34cd56c1) (br 90 (br 103 (k 8 14 0x12a4f926b9127371729d172ab1723893a5599c2a4655157e2fd2a0bf2a65232c95422ac6512a49afd72850871fd2a469225894225439ae4a120d3e03b3ca52b9285262765ca3e42d4c9355c1c4a4652724ba754241d194a897a73294dc4baada20ca24ca57eb7107465725fb0454a42584752a23aa8b350c23a994e64e4a99b89f226932a2b0a32395e4615c9192a2b1de464a336525c5caa2255585552657ae54b1cc970d1b0a3e9ace53a34c244a1d691fcc9a254a5a9099652ad) (k 8 16 0x9f21cbf25c8896e444b79892e60a745355a536725b92e2dcad9894915a3ea844daf60e254b92f5822b46715e9ba4a8b9eca325d3113650916284ad26d0e3b8fe1ed7e4bc1c41d723b97e2551741c772fd21568fa4bb0527291a62e5929b817c1d313057e0ce45c1d0e1ec64a6ec14c487578aba4e7b2dd310e6419a70714d1c572c13f849c1cc13a84f9eca6ab57715b3113f0715ab73053b1f1ae30c935f93e24abf35d0a1a23eca47327468aad4647c1a8da4ba62a6ca468942490faaa92a9d5b929464952fd82b113792aae2e5555c4794652152539a69394dd2d4ce22535462bcbfbb8c35dca32b52e0b956ce456c949cb1aa4a5aaec46621e498a4a9cca46452156d153711749d195797e6bae46ba75830b)) (br 105 (k 8 16 0x8fa92b9584d11a2b0ab45b8a9232b0d155a6513a858fe0e654ab4aa16e479a283a74cb5505cab59e2a55d48663350cf54963250b934468963071b53a2f8b712641ab4bf6789f28c8f2c4cf11e9d609d41529d41cc13a8ad41d21328cf4ce6a929f4838a24191e4d8b920c9b6788f608772c4bf2dcaeb0a36d342bd3a489061d4774d97e51d3e49b3c4e99e58c1c2baae33a4e838de3b99e5fa2ec156a14285263aa0e194b96796215eb92625899ea13453a8d0c12a5263a85baa4c124465679620b92b5315b93e7b29a6d098ab67297b3c47d1e378ee3f90e2b555679630716e4fb053a9512530652172509a2988db293053a2dcc2494c1153072fcb71863e24254c1c948da9d4ccc13a925306164950730562bd) (br 94 (k 7 14 0x1210d14c666a88a94c63f1155ca32dcb12b656cb1466672f25285aa2c09514a51f23e85d368a58c94558af25c42a929889b32e4a4aa2498984659d65230c49d2699986af2dc7532e3e11e4592ead28c4a55a4dabe1612b31494a94644792e57b4a36ca4492ad6207aa089744a9264a553ac1) (br 74 (k 7 16 0x272cf2249724411657a1444985272db3915e97948e0b6a8b882ceb0aaaca68a1066149c855c8bda2e6b8ce57a4cb147902c11533986766e6622497618ad498d48e298ca5490ce3f8a2984852dae456a24c960a742766242c93a5299a7582a311e4284391a7319e4494c67a4cc356898a2226d075069205264a83492b4b4cc70a526ca2dc8f20c970f7bd6c54112799aa949a2a7582a9) (br 96 (k 8 23 0x5148526c152a4a43552ab45105073a9555d422e152142ae43e8106a9486aa83ae4eb3104999f616a4b9948b4afa1a68296d84816a521644b94e912588752526497230b2258941449393ae15194c432a14d86728ca63c10c45966498c86ea139c2a4254cb48964454b3ac88548b32d64581c2a4246a15694c519b284e9128108514e532110a96a3e275290ed9e10b6199aa444952359023aa3e2a66644c634cd9e45aa814d9994b0229b29506421888f548b355464aa33d294cc5a539b38469d73242d1fc2d848bc668a4e4b94a44488f2e4b3992528c9b44e57247aa4498ea44a043a99e588c64aad) (k 8 15 0x1454d4619260ea73126b91266567aa4535554c61621c8960c9367c84678ca9aa44448c3569116895516e56a22a963575127212d298ce4ca47ccf56c67b22c2ae46792f55129ad8cb67b4467d24446aaa49568a344c31b45b98649a5c55479998e649b3cea126cf47caacce6a9d1966192e67897e1465448e2aa83796e892a4cf5c82fcb9a6a4b292742769b1f1d50b1224eaa29a95290955466d28912126b0224d2594896aa5213289124cde2665350b3c194cf49a5d5a850cf47caacccc365a225182a521554e65cb3c1d52154a255a8d))))))))
(br 136
(br 98 (k 8 14 0x173616154925c4ba729d099a88e29cab4c693a5853720d5b4518d232ada2d5499961655635dea290929324b927e48c6561a2d344a4c9484abd169a1448d5246d5152bbe86d4d464c855b250c29c93f464692e539368a20e6992dc4ca14614e59e2a248d855524b191358ca649bce52f2d17db6ad2c896d5f529a48adab632252415a49916442a72b91739128b1996897a328d2b442a732daa85aca56946429eb2e167294ad2c8a332d5269a1024aa42a4a1446ada56d2c94a5e4ac12b62aca6af29ace56924b49157194b8ada664ea5ca6a4ac126b075b84bab4b5106b725eab24d9ecd) (br 102 (k 7 13 0x21c50a5c5688c9b461cc4c147883a3cb73f8933ac7c3d96e5145bcb5352b656cbd2e6085596f073063e9d09f9d6c21d6a6d093a2755358519a684b90e9bcc426c7557d844bacf19a28659849792c2c594b5534b089920e63451573556898ab5353ea921364b92641cdd45928ab8c898b0b4552455c64a2c952a13a4b926ad2d4a2935214712553aaf2ad42cf) (br 94 (k 7 14 0x4dc24e325097268ca42d4eb33544ac952989a26117298a74559723daa630652674652b669a62609d6162a25a98254a4e3e2b4ab25c94a168faa48fc844cd0b4d996c144c944b912978a9e0d3306bcfc7b274a925d072d6a6930b545d26274a944b0e5224285274b513a61aa63f35) (br 146 (k 8 18 0x232612160cf42d1f644eb8d185292268aa90d3284c954d445790a458cf5492e51857d152b85c849892e21469aa49767cb442c974ccab24d1f12e55b3f0623cb9188699064bb3c969d4cac117e4b95115a419ae50aa345040ab5326495250cdcab29658ea254457c18ad1b54dbc8a8a5f3f99ae59e1424c46d1f4c949d74285274d0ca9a8c0aa735498eaad948a4d154b56d5715d4b68b2f4ad5315a4d94337129a6a5ab985852d0b4dd343e952bf284264e648696549852a5354859e3a93185ab63eb50972855a152c14c49717e5cad61642cfe448195262647344ab63e8d2a225244d1551608bf304c928aceafabac7ca8aeaaec2c2e6ba4fd8b2c6c095b2912ececdea2ba8a6ca551a2b3d6a95) (k 8 17 0x98d345c94256a62368fa68eba4baca932ba4c6969c92e4e63e9d09d2b6c22e5552763ea4d44a6ccc69aa299abe13b1f25733bb855ab450a729d576ca4ce5ecf12e609295a8418e2ad252b942955286a25353125cc2a4298a32c115b2e6324dcb9989a2b58581cd5d4e55e6d244970cb3d922439025caa4244cac1097d8577ad96135d313466e4a4c1264aad4572b50993057250830aba9cad4a925c65abcc1569d4127372acb919cb75a9827d09a41849ad5722d4832e542172b516aa968a159e1824d16a689842d6167515aaa943511fd1a4d4cf26ab2d84b4a6b6d0b1abc8332d9ea6a7f5525ca2cc44c55a509a24e572b50a92053156b053b2d)))))
(br 146 (br 144 (k 8 15 0x2caad60c932c689aa6a6a5ec125e09356a5b37b2b4c54e5e0ae55ab55d2fe6ab516320c9354c57aae49de5839b9024bd56a2b342d456abc54b4c89678b95ed446189bacb416094d518b98b9372e66a2ac81132bca73375159ac513fc593fbe91e9baa62d55254da654d9a54cc30892c53756b04a28ad26e6ea9b4c4fcb130d5e60af42dccf9b956a2996cd3168230cc134ccd2a666ab335a6c7c6055556a5a5298a2bd7a304970c156aa42b55e4ba8c57af45697e5eb4c2f55d3aaf2a8ad42249b5792e65b346094666b168a15e4b99ead32cd7464c51a66515e4f9aeb9c58a3304bd34cb51a65194a6096ab9be8a325ca9162bd34d1e19b4d33cc128a9cd2ca4a96a0c7ea70b) (k 8 17 0xad51d33a2a1494962214fa2bd291dc85224b13069356a9ac115385a6645c93234c1679a72d01269b32d823aa14a310ad39483a912c134e16226ba5890b2c65abd1352acb945d45678af16ea1149a297921f0289a4e524e430af23ad14a4a9b290ea94ae6160732847944cabaeca562b5039ab4994ad9e9f8be839174bd412ad29608ab2538366494872c15052e20f9960d2b305465eb145599e26aab5158a54d459984b98b4533e16cd)) (br 148 (k 7 13 0x5344991fa6ac2ad0938385f5518fc1d7216f1f5569b210adae6aaab65ea685899e4b9465356aad0b55899eb70b914d4da4927214da4095ac132e332d069c860e5b99612e931852f2d48cb04b7232cb96af433d61568975ba7259456c7d194ee0e085408da97cb44e95a4be5b210cb8c8974865b4d60815a93c7e430728cb7584aece66ac5) (br 150 (k 8 16 0xa9a925cb3d1f2923c972c511f42d9acb18a85aa6a0856b3cc59d94142db764c85a5eeac12aa42e62a4d343358a56cada92d36794585cbc4c61699962272af6792e519224858229b2f28ab730454e7235e5f0b24d3347cb15a83059e49a668f962b54686096b6542d4719649ccd1f16ab15292f51458aac4bedea9a3e8f6694d2172f5e9352b689ab448cbcb7117b0a565352ba290b45d2f5c956c1182a313555a5e1329739b358b19) (k 8 18 0x139325554c68aad225492aa98c7c106ada29970b344858b732d0727650b3d474cd171394b90e67c2e8a29a50b3cb14bd5629a308ea4496253487aac7d1f1912f2dd071f55d5359e09383a62ad2dc7d17942a734d8f96233d330cb8fa3d9a29a6696b1f4cd7a156ad27483912cd32c2d69a2a6559725893ab58396d555193467265856d3456c1ca2ce4d132d9b1f16a5359f5190cd42b69a83a2e41d4d9789daa68bde5492e5556346d11a36db446aaaad1734d2c2bea0e127adae7214fd2b24f1f51d0ba6c658241cb695aa6b04608b3aa6c1a694dbe95b32d5aaec66722935328297aac4cb724bd07bc8c19ca93450b7524c132c7341e8a304a3a669721c2869acf41d5d4bd5719668ad2c68fa66cd2f2b4a722de3e2742e7398f9928cd15372e5795a8b55194da8c866ac5)))))))
(br 105
(br 144
(br 148 (k 7 12 0x5350744456d5456cf42b60eb92c6648872bcb72fc713467abd088db53d22f555696acd93eb1cb497a0e17f074bcb73057a9e93749d4d4bc2fccf49c1d5b1d15d9ba4e8389ba4e83ab4ca15b2f445073a9072dcbf17e2c49b83aca755e8ad28cb73054d41d4b0d) (br 134 (k 7 16 0x5b98292a76a1a3b334f492a92ab9830b14f2973117b414ae16a1829592bcad2a0a935f1fcbf53e7b071119ea6737056a756e4d8ce3f8b14b93e5f977534b32954e24a66a9e3354e4b899ab64eaf14ebf14988c1e172f058ab65bcee4a60a868e8cd888148873b5ec56abd114b4aaccd8d27657a237942c56a335b9785697e9714344d5a59b3461a78a19dc3999b1124e0ecf) (br 155 (k 7 17 0x13f2b88f359274989f2bd4f3d0226225ec1cb33467b5b139b2a922a32596a7a1555453d56cb5491c4890a592f6512e9f2772f56c94133252722bcf55a38a92cd888136ad9299b1124d49839434e626058da4c9aa9114e6f2ad5249c9933d15ab98eb3c92a720adaa55aa5aaa64c949d4e49cb362245d7a9692d89c7c27a4497292b3d1f88a8333) (br 162 (k 8 16 0x53c5d1954d3b47468a4a9a925276820a75697b254d539336229694b17abf29cbdadca5e0d3b8b856a926884eab57307304aac4464972b6ab34d8292729cb714eaac1d398cc7c5f8ee4191e5391a5e99a23f5b08ba4d5e4b93e47c948314a4b91ea73229d5685faf49d334a4c151241d394963214ead2944391e5fa9257c14bd22f2d2ab1d5cc2c9ea9a3691a668991a4a956449592cce449e847b029daa64aac9254d5337904d82a6a92a5b31568b509ec7e0e92ab6320b75363e57a9288c145698daaa572d0a5574eb254748e93b515c89329654c7caf5251110b596628ca92cd4f53505d1dd5a52c9512cf) (br 92 (k 8 15 0x24d1f17e47c93459465791744d07544beaa70b4cd5215f41195193688f60ab493a0e5390e99849ab59e2bca709356b3d339aad423cb78f93a85962bd0af8b96e2954e54d8baa88b96e53ab453ad4b223f1733856b3cb74193f45ec653e572d1a2a48fa3286556b0a49eaa09356b3d339a883b3d335a97b1d12d8ba9e45d539fab608f29d270749cbf33c92abd2d858b766c5f91e735fcaf20eab96e88aa467ad447b049d14d839825ba232b09dbeaa75510745e9693b263e29cb723e5f96e2faafd3c9d4f4fe6705) (k 8 19 0x4ad3b2ae2629ea6a95c1d7e3b8fe5793f1f23eabcbc4c9925296a27c8316e7d9888f9f5360a32dd4f0526d351373d2f5121134c6fa5acd44194f054752d20f911129ca63851538296a8ede48e8a9cd59a96db43ab0a325539a9538e8c95e553475395aa5b3d22247d53ab8a65182d63e67a9c9783e2d5a4bd2741da29d0fa4d838af30556898936a4c153d0d4a52f512444b710b2beae5396e88c7c4ad3f17ea4a7f1f82a225ea7b0725a88cbca7a5f1da9a0442cbd8395e5b9052f52d8f84fe1653c1c83a1696a7e9db3c888ad9292b10653ab54d4f4bd4942f66a85ded4b838ee182c94ad71ab9114656f1f23e5e8a5c7e0ea8a228ecbea68f))))))
(br 147 (br 130 (k 7 12 0x96add3f21c9f2bc5f93e16e83a744ea5b0d9ea9c3061a4e53ba293944d3b3314e2e5614357e4f9253b94d4e5259684a973394955e2bc9715ea7abc2c579725f89d5388c9a34d113611d4224a9569664aa7496ae56e0b94495749afcb093a9f6084fe8a4e8a95ca9c39972bf83a4b1f) (k 8 14 0x5c4bf29c9756ce45f92ec110e25cb12f96e2e4ad2f4de5bc9729efe28a5cc2cb1293295f9292fcb5a96a797853ae35b4ad4b53ca5ade3f0727297aeea18b760c5c4ea8a2b2a6a3b3d4cc5397e96ca686275454b4276528ea1466a5a3352d5690aa727cbf978b34c54d29aa1a5e8eccc9685e942a4a253b3d2a2294b356e5b295b85cc2c9ad44cd2169aa5e9d2c44bd3a5eca60e2b45994abf1269f1625f8d65cadd830d22ea4857c2d332dca75c8e6589079b866a5a839824f9455fc2c85a5aa71833386c944949d9830d9984b61aa71ce7a2bcbf3050725a86a9e5229d078f84a5830d49453a3ecd448568e72d19a99c35392e56319)) (br 156 (k 7 16 0x2d67a9d0bf97c2c4896a4e9429ea62cf13a2ea24946ad524ea12224946ad0a356ae5494288bb3d1f51e6a183612e549226b5cc4d15ac744dd5a85a9268a62262cf88b34a50c1244a35695314eb95a88f66c652522ea7a8e5b91329d5b4c5474f54928f2567c148fa5e5749b9837126eaba5ea2abb1154c2e55a8897f0b8e8b9173119a889c7652929452953d494cd8c91944d254460b33) (br 159 (k 7 18 0x4a4a694645cbbd1e5e4a68608f67a9c5cccd3d172aaa622b67b374a429d5aaacbc9b9229ea53172342d2c48a754ab4a14a429d3156ae59e4f5298ba76232d1115fa3e8baf426a2b53d4c5194ae5acf88815a95cb51967c46162b4c9466264652d8f9198bb3433e224a44459eb999a6e4f511223335fa3e47e268bc945382e623334ac263335caa639c951967a164b496a9c92d1e3e445258bc1507) (br 150 (br 143 (k 6 14 0x27552a597a66adc8516698ab48ba9298b054d1830b2aa33cc1214a3a94bd3365e29c53dbca52f4cd2cf4ba6c645349d13ab9173615b898ac2b9535830507f4797325) (br 155 (k 7 19 0x133266949260b4d95334a74e15294cf4aa5c6b2ad1222a56a4293a95a84b1aaa94aa22b53ab90b2dc59956b0b312625cc742a6c258c554cab29ea62cd67c442b4b52568eb362260857dc65f0b216296acaa29e99acf1865ea5f2988c5c4cd9e4ad636697b25172ac84eadd1733ccd306aa2dd1748853adccf4f88898292b3ec6566570d) (k 8 18 0x2b52b33460c7495c144a5192e6870d21b5717268a7a171b0d6c4ecf456d544e966b92c29eb359e2b749564274b367ae53d86857d5c9727c57a9c53afe162ca9adc5552e4ac9730d8982b59e9715aa704e98242acf558695589ade52514b954d552b30d92866b3c67a5d7718d6793eb704296a668e45acf6aaa714e5be6cb28b95890d0b7539ea17718c8b0a74d116e53ae4166b967c45494642dccf5697a2dcd15253a53ca63b2f02b4b53359f2f8c9051cd2f5164a85d1c1731d679629e93d8682c75764d6b42d72cf2ae58a52bf2dd824a4b914f94a325c94baa9230d10b2ab3d86aa37112967c765e20aa3962a8ae433d31acaa2a4c364a13b55d4b56b362e45ca750daaac64f656cf296b1ca62317))) (k 8 16 0x2de3a94d0cbb90e44d6f4d23b5718215ab4d1486dfc9f32622446164364a1930d948814a464a530d252abd445b93e4b98222c9755d9e21acf2cd4f118e8cd306332f2ba49545336324960a85d1c9a8b5305512e54513a5ccd4bd16e2754ecd888444cea728a5151d40972b7304306a64445bb057357829114164a223452e52f8cc7c4750b4a4c155d258691d4a6261454ae3a23a851d545868cd92b3e221458e97b1119b255063f37))))))
(br 144
(br 90
(k 8 17 0x4b48f86524a26906ada28568fb255351d4b46b5cc2c2e617291535a5134955a40a6e55a5225b1f19d294dd171fc93a7d075c8bf3ea4c3e95a5ca3e47d3e5ba7409932c95295fa324191d1ae9bccc32a32af5c84dd1945d2648abc9cab294a329756b3c9282ca4ad73e8ab8c9295fac44e4b2a489d4c89f13ab708318d02328e64ea5297a590745d371164e936d72965887e889364b52542a5e7e4fd2f35d1f2dc652ac9d2e52916e8fcde66222d713b172dd46164b123a8510b4a57e9321682a0e5bc7e4ec512685a3e3b90659936688616289f8629959e97a5c569a2af18aa39b84b91683966cf47cb712f3320e569325bc9ca32bd5615b1f3150708ba5e9712642abd5a4196683b3ce619e5bab47d097244ad2656e83b1502cd)
(br 87
(br 102 (k 8 17 0x13247cbc47adcc120a23cab8c9174cd1142da24f64b390655391e2dd3647d274dda24353723919289114689b1dc8f55cac5352f4490b6892f86c7453a3229e1a45c4e8caa74491e23e86a3ca344566c913728a4466a9d8ba1a5b8a99673750c5966ea1b1b3f545231661cec6a1a47174745466e9ea4ab7a8b114641d94e0dc9988a4a50e5f0d678b6ab6415234766e4de22cf2a73f21b271555952d4961b2f24f199992529c9b8e26596ea6a22133bfaab3792c142eea0a4f06b9987174663e5950512f6449a45d1f49e4a6586553d14a2ab6bf88fa759638dbc4957f32ca7978d193c348fd4e16ad) (k 8 18 0x1271724689691ab93ab3d512da8ca4b0b11aa6a5b1f01c4cb2e64e8d85a7a2359e58a530d24e9f89ec750d9483aa6e938ef0513792c5d194f48ccb63e127bca32b95b4cb127a2aa7254f45497235cb48ba8a93c752925293c3616464226fa11a32ae44d1c4973aaa3054f43993f9998349c945cc75290a1d4525aaa530d67ab41965faa70b928bf2b61a1d60aa510d9492f0eb572cd3f2531749e164952d2ce3e21a92b5d62bd))
(br 102
(br 103 (k 7 16 0x24b372af2f28639926a98399267720c891068fab8851dd3645c931275753839c5d0b53c4450520d4348e6e85a2f57b189b91c7755c8926eaba6c89a9c86aa72f99a5c4966e4393d5e54949444a144ed5a8c912690ca4494e934bcfc62a5e126ad3167e672ae9791e9f96621cb32de667f14e21464a9e969f8a7998ab4fd334358a8b) (br 91 (k 7 12 0x4348f27456d5f4bd17ab9170bf37a594910b652b697cec8696c33b2e4e22e97a0e991064350a3ba26a2c52962dea2a5ca38b862d2ca319e6e2765e9bc86a8a7f2926597b4f93cf4416de50e1a08956a3b0d15a9cc665e2234f57e6f3311322e4e16d534de671f) (k 8 18 0xfe97a7456a5eab28613b3319d0b97c349fcdcad8a79e8ee3f89fa5e9728c7f4e8a712e3ba747fbe81fd4e9d438e6139599324eb150214b4ba469fab6c51553267f3d9bc5cb7856a7415b3f4b9164ed46a79ea3c658ad4964e998ab22641a3d171f24e97a7e13a6f4bc5f25f0d519170cb6294e58a1655d27c79bc56d1162dfc5f1112158a588852f481276173f0a756d514458a436172f4b86597aa4c9cada1653d5cee15652b150b2c44e9274fd56a73f8cb1fc1fd3f658b63b89988b14518fea714f49d7f378be17a88d15539f8ff0b438772148d0a74fc8b5e9353ba233d478b354c8b16661c9e3f07)))
(br 81 (k 7 17 0x2f5292c49309b379298b9294357f2f862cdc812ad2942e7e2251e970893152eabcbcab849562949370747a5e771fc65a925ea2f2727e4fd963bae63152988a929f4cc8695a515128282bcdc4c9122647b24cf30d21a83a2329106b962858b2c7718a5888649a665b20ac94eb5c1dd07083a592e9cc458a09d2acee96a22c58284e936775297ab7) (br 147 (k 7 19 0x3269f49ac6618975997252cb165d945c96665e7465e3c65d5c52d2411249ab4b125ea5868b1928529629712e39a7d8a21a5cb14a582b5c315294bc5c4a50b5161a42cb192886ac54a57d3b1970b82850d274955ca2a1a94cec4ed3e5895a8562afc5255722f3b62a0a1dd3a2e4d2b71251fe168c9332cc5c46d14d8b5169a9f829254160e4156f1f04dcde2fa5e92a7e976b89d2c596559664962e8f96ebd) (br 153 (k 7 18 0xb7869726f57c3f21a88b3c8697252afc32d2e25d6eab84bc35ae172b714ad73fd3cb885fab49f3242b52e659364f8e6d72de1a2db0d316aa085ab864d5e923267665c369a2749b2dd7a1630d2a65e98b1942e4a10a62c363b2f17e5bcbbaaebf4a52e465256bcfc55c7b0aeabafe9b09262aa23aa4a971254b96d9e35cb30f6734f8ce112cf27d6f370828ef535bc7f44eae5ba6f1f) (br 159 (k 7 15 0x25cc6a748fa936d252645558894b2c5968fcf4a2d344f8c56b92922e4ea6f635c55527cb6aaaa4a628cb3cd74bcb42caa8a5d9e9ea3e1569ba5d8b2512e26e95d959e4e47352ccfad8c5a88854b55785849c1d178fc146baf49e888b5c6755d1f27b0745d8a35d3a33d5120e8b9871f42e0a7f) (br 63 (k 5 10 0x1528318c5fa4c1af0d416ae55cbf85a2683882d149d4a62e434a54965e97) (br 177 (k 6 10 0x1492f60f0b1494d96e5fc5d3b10535d0d9ba165f98b5c62e314b142e0e4dcb745d7f1399ba4685a2ecf2feae97) (br 75 (k 8 23 0x316b6c192645e7a48d536795385e9433eb653d2f85a7b5d18a82a4b390d72c66eab97e53d7f8395b4dc8f2fe2e065a934fc1ab7174349f5fcbf4ecd7948c54a65e2732f55d0745e164dd434a426d4fa198c931cd5367d2c67a0e5f98333d0b2d8bf33ce626e83d6c9360c97c2ca9b3e97b70bf4985fb16b63592f45d136790725e83d5d1762d7d54e16294bd2b50d94e7c42d132fcb7ab90d4a51919e919665fc2e5e217575fd2f4a60e27a85d15298be4c9b9375b97e8590542e0e2fe2e33d0b978bf27a8f22282a468bb3d2f19e83a2e97c2eaf8719e6ba5e4be16315194962e60d0b838c55958324c5fcf435e468bb3c97a0e8bc2eaf7b11942ccf978cf9b8c52c53d838cb2cda35ccc38b85ba2e9797ec509d8b8d74797f3d18a568448b2ad35e1a829238bb3c44dae97a0e8bc2eaf6f) (k 6 13 0x18a3159649b5d1f0a52c506287174bc6741cc639905a98a549b3c2c55a24aad26c9962afc20d4383a7650d5319e5e54e3e9f286b9aa6b7)))))))))))
(br 153 (k 8 18 0x11d2bc4644eabd5a4351346522a39614663b2f4fc286228c82ad4e268b8cfe6f1112f549332542c26e975493313435195690d4deaa435254668e42d0d4647f9581cd5aa94663acf2331f062c35452ad161470d147054e823a5599256a2e1a22e332f13a6f5390d12b86a3a9d12b4761ab11564e88eb2cb78763ecbd2586a9cfe14e7f53d0e32d575253b16c2b61a82a74b10fe1170d5149d5465ea74b9054663e32cc109ad54a55694268c1525093b0a8698a930d14324e1a55c655f27) (br 147 (br 140 (k 7 13 0x524ab14e1223f96aa2a9c932bd573d14e57ac432d434bc97add5747186458b357834986b7c192622caf55c7ca494f9688ea9219c8b4b54f2f57d4f9e95e49860cf4af588cb50c22d2d97abea745e8f0d) (br 130 (k 7 18 0x21a7f4fc0a2ce54d55e6ead22425c6556b2c65a850d0939ba1b253455e13a32a1aa2abc7f4fd4e55d8f0becb83c2c4dd969d8b78ca869fc4e8be86d7c4ecfd4e8b8c30becb0feafceca7cb56ec524a2b465a9a928b6b328f1330c8b5b8c1aac8b30e0e2cc56a4a539a2932ad5f1f) (k 8 18 0x3455e8fce458491cdd4557a3ecb304524a4cbcb163d4f9e84eda29ece58a63c6f17c7f29e162dcab22cc38fc1c4e94e57a5e2932f4e4c1b78c542d031711d62a1650ccb1624be164758b074b88e9fc266bf3d10b3f95f18cbec7adf072b4b0a76b4acab39695667a9aa3a2b54796851cf507a490732cad98cbc9d896ab33d2acb13165f4353899524569129eab651861d1c8328e61a451d4ad073f8a32f8de51ea2a729223a5711535276a2b1079266f2476d22b52baca92c55b897ac2a8983550b353a949334495ac43265f0b57c34408af41e6e558214c3192959575f3f8dea725cafadca3a172f13185abe1b25))) (k 8 17 0x15711daba9c5f09d29d0b56c7322cdf4b2729294e7f0912b6969ca3b2f13a4466f3f26e86a1c51d4e499194950d58a3c4943aa329ccbe162b23f962abcbd4958d2b2564e65f1149442e5f199eabc8b84e9114665ec558c435638b93ab14b8812332f5188ba4aab8be2b66fa5a5ec515786a26b129e6e2c55eb72168b89cc451d4644be1a91a164962e26e8bd8cad4e62226eaaab4c55263b574b8122ad4e52f1149451d2f1922e7e09a4351d9b9054650d92ab42b4e6299dc5aa4649a9c8e8a691a844150d5b44d4951956acd5ecf098c5c60c155e23d452ae32929194967f1f))))))))))
  ⟩

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2_R1.H3 := by
  intro c hsym hp1 hp2 h110 h127 hr hb hF
  have hs : Sym 110 238 c := by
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
    refine use ([(109,true),(128,false),(110,false),(127,false)] ++ [(118,false),(116,false),(117,false),(115,true)]) hs closedAll.1 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [hp1, hp2, h110, h127]
    · exact hFq q hq
  ·
    refine use ([(109,true),(128,false),(110,false),(127,false)] ++ [(118,false),(116,false),(117,false),(115,false),(114,false),(113,false),(141,false),(112,true)]) hs closedAll.2 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [hp1, hp2, h110, h127]
    · exact hFq q hq

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2_R1.H3 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3.result
