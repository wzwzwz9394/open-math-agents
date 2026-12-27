import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1
import Mathlib

/- Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H4.R1.H3.R1.H1.R1.H1` (p = 102).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1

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
    (hs : Sym 103 238 c)
    (hcl : ClosedState 103 238 (R, B)) (hR : maskOf true F = R) (hB : maskOf false F = B)
    (hr : ∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true)
    (hb : ∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false)
    (hF : ∀ q ∈ F, c q.1 = q.2) : False := by
  have hn : ¬ Goal 103 238 c := by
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
private theorem closedRoot : ClosedState 103 238 (0x40000000000000000000000000, 0x8080004000000000000000000000000000) :=
(br 113
(k 0 0 0x0)
(br 118
(br 106
(br 109 (k 3 4 0x36c64df2766592323) (br 116 (k 7 16 0x54845a2f4b31c97599364f8c761a8e0b69da96419367f2969d90d831375b51d5e14238a631d48d7f2d1179694a5c987330af28696618ee2fcb526a54934c0a63b505997fb550b0238a62a88d45798e5a9226596c54d9) (br 108 (k 6 12 0x97883a9a765b9bebf17e31e526f85f966a18ec8c2a325599525898e12254c956e166a12263a6fb245bad4e7) (k 8 17 0x1194a40f6cdb07474d632948a2a6d4b8b828e7b4bd924196f1945d299d83da76c9304a94a6472d162df1664c9722aa639232339e522149e899a84854b662b327a4b662af26291b1c4fd64e76487b10e91acc276c92c4f637b1c5c899ceca710a9b6495eb70b1599165ba7e326fc6c2d572588af49d1b2668daccdf6492f13b99a7e57cb52713f1b1338ba46df23657ade32266ab9232d1665bc6d27949cf1313f49cdf50a7a10723475272852a92850a4b271423eabd3f4ccdf64850ca449d3d94cb51537d821272bd932d4a51537e621c5510df4193337d234f92748e3aa124e63a242a4e29882a5579dab6739995e898a14c64e26cbf6fb2632c3031a7f315865a8ea4e8a92d4a692729ce15e9f2368a8f64cd2748d1b1fd3e52c9f54d2310733a3a8493c74266a14c53e3aa3ab98c85449f8cc6c27e331539d62cb))))
(br 111
(k 8 23 0x4a569b0a928ba266b8d754c849bcc428d264d860d3ecf9aebd23596578936196605ecae2a30ccb2cc4a2969f2452b3290abaa84d794827d4791a56a19b98f192a689a644c64624c9b30d3d44d6a469214dd415084f8c649b2c9b28cb30912256a4692f610b2155211148d8a90b7d22a5aa564dcdc59b1e32b12ca8f9228e93e11950a3450ac450819d174a8ca8ac8d3328e329f659360af5262e9722b1913ea12d5660b7598a151c6451c8cbf89ae44a51e5f98e8e82aea71de768b9ae4f98649cd727cc33d906959168f0c3a4d15538997211e409724bc4cd74db245991a5c8b950ab220d1d4aca15f92528592d91864dc9eca65e16290cdc814a62e485614753d17a5397e619633156e5689b4c266978ba824aca4cdd614a63269b6ce9)
(br 116
(br 104 (k 0 0 0x0) (br 108 (k 5 10 0xa5264bd27ccb26c5995251976a1234b716e23c5546e42b5) (br 112 (k 7 16 0x2cd3a47aee5194f23d3f3ba4e6196f2d13a55d4ba9c5c287174ec85375153314f49b5621849a5ede10e4997a50a5eb655c8749d5945d3528a99c9455e829ac8450539ada6299c755e12699abc77518a518298cb5211429893262c75771b) (br 105 (k 7 15 0x12751d3b4ac294a93042da66bb09f4e4a32d6928f93a5625d578e8bc94aa6abca98b91739d4c8aa4247a764852d4ad5747667610c13149da94a92d64e97a562849513d51d7ea5314a92d62e242a52a454a5e3b370abcc55e4556a5d8854ed831b) (br 145 (k 3 4 0x12f2d12ea3a9f3f) (br 90 (k 6 10 0x9796d15410b745e5a8f11796cd4b911ea095e5cc9c44aee57a4e8ac6c22889324bb2ce824f941479412ed4b39a3721) (k 8 17 0xaf55c2bcbb2f51b92c9d2109522c9b1dd2726317579175989b2bc8b5b89b22c7b26493256459264a936b712a3da7c4da8c2453e5e91e09d60acabd4daec498815e86b2aebbc6c8b4491b4a5795272e2047f0b63f8d625a248bb08b74dacd2e08b26d6e144815ea5c52d3b5bcfc4bc9b4ba9f1b49c4f932bb30cde136972ae3f92eaf2ecc33c84babc4f926b32dd0645c9712a9924eabab69f92e4caeca90ca8d93a51b04abaf424c9b4ba9e27cce8bacc94aa6bb9299391ec350cb461ade55c514b623d162354120d363dc855e1363d91eaf304bd284b9242a5acd2e61c25d364a967575dcb711e5b8ee4bc85765149a93aa2c84a2aa7259f89b11253536af05b2464a9a93a90a52a1304bd2e423d5ec39384feae93abc9fa8496af425d2757b04b9121ab91ebb92f2a64691e894bace36c9)))))))
(br 108
(k 8 19 0x2bea5ac4d109f65946b3093b2c8da428523d3e23d2623e764552546d3b24e6e68aec0c729d7645cbd3b21c2b9024493a9f23ad14c88a8be44a4c9f345464955511290a7c94c7427d2b8aa3ab93456e0b98aa7c27e5e8722a90a4a4e932b716ed165afc4f851d368e9228728c5ca7d6246ca332c23aaaaee93c6d4e0f6a75192a65a0d8e5fc31cf61ed431b53450a3aa693ea3a8c488874dd4731d4a4fb2d2f5988ea564fc9453a4e4fa8c51821cdd274fb2d7f231463890a28c992bf1b4dd765f88748d961314ad1d44c556e11f2f32cb726e5516f1b90ad45d8c72a431d12a7097a1c9f5997a4dc9f588b32c58e85166bb152429625d9667b9289d92791a5ea72a4b113b27d734bcf6bb09d93e919eefe495551c4c2b38d8bf2cc1ecbf17cb39289bcc6427d0a6acd3f26f31929c42751b4de42486628ea256ec9384e7)
(br 114
(k 7 17 0x11950c988da2452e4c94260b2c65c6d230b92c4c15da86285665f8972fc51e32990b92cc9321d478ca2ea117ec1659292fe4661c544a44f96652afcc3091a25665db2582262c92a7194ee371324a4e8ab93aa3a5699adc5b9872f4963289a6e5ac8f25cc10fa24d3320c9b8c92a62adc8ba8abb8db8425a57c553f2963291896b2d19509c2d102665e49c6596d7)
(br 105
(br 141
(br 115 (k 5 10 0x60997552d45a9833915e4a9361326d4cc975494e27a9ca6aa760853cc56ac916abb) (br 109 (k 5 8 0x8f1ec5355e58a2442962509128cacc5054b4a8b3aa98b311296290ac1) (br 139 (k 7 16 0x266ab96a51a846094e598994a9133d2424854a59929485392ed82c508d2d656b8976a6a726494d2ccc9aa9554acc94ef4a4ad4f0bba7a7a95d57365c4bb325390e24396664d572255d4d196abd570e4e54f5342850ea696664d56fa4ee6f31) (br 157 (k 6 12 0x2d5331ec9892e9316660a62438c64ccf60b5479b4851ec9749b2455cb5aadc45a93153667390671dd373d8974996a1de66bb0a152a7a6293d315671d) (br 151 (k 6 10 0x16729d2711f5186729d275aa673912e338b53054e9b8b58c75b0ce4ba4c49a9d0f2b13d3e853cc52a4c6c22c4b32f51f8c93550b2453a4299aec5ce9e9ba7b1d) (k 8 21 0x26f06cd8cb49a847d224a6a533113294a3ac5039936a71dd5715e97af864a5cbbbb91f55c8faae7716aabc9c99aae39a5c4c8eaa74f88f17c53a7c578e65ee9e671574fb1f270d8a931471272a5a7a8929b191389f55c8f92eabafe5dddc47d3ec7aaf271995719c98aae60c9c7f531152954e2f8ce265333b92e47c7d2ab2912e93af49930ab689a398b23292a3e8c128eaa62d7d3e4b2ae63d770ee4ba4eaba7c3f13e4ba9dac535354c54244875265294758a314539964fad495a3b572af7b119abacf33a995c536aeb394e29c53b3f8729f6715f5715798a3327a995724ea7d4ed66304f9f454a544fa24aba669ac66a66f2eeb3a4e476ae7b133484b5508fa4a85aa8495aa8a132caf6294e87))))))
(br 81 (k 7 17 0x6bcbca39ae35e5e73d0cdb0e7979b733087a39b66bcac618f62253e739af13112549426d9ae1af310b535cc1c28fa306dab0a7a89132aaa5495a3a41a846ba3ee736d035314754d123e8714a9ce6ba3a5891d509b61d4d7186439cec136ca1479944e5124ca6a608d730662aa8ca10e46b0469264a9628871864385e10cad8d55497c7483509ce45d334adb729) (br 101 (k 8 18 0x5bc90aecbd2c45095323d4a24ea15a85ad4e662d50217e52cad3935d12256409dcd758a4c9398c5a9631f23e589af5f1bc9b9214a64e99a1c1fd57a994d1026d4e449d5e4e0a5d352993d4d8335e6614da9a4e8f2aab1cdd1d4a4d71ae94e0c49cd7a9a57778fa7c25d214748735d274084c64f5325c8735d1e1b4a5224bf1429704bb18574da9e9f1154f6563a93e2c63a9ca1c2c63aa5a727b9b92b0a148481b0c75394f53135e532f16b4e54d4c6664cd1db492b474da1dcb119caf0ea875aa421d52f4752b5d5434e4924c55148495a84c1272abdbce61f4651ae89112952a6a12a64492a6ba63a715398943991124a939989af8b0d7449437d03ad4eaa959aec4afe2d6ea4ccb59caaf6f409312253d2ae99b152194c5c4856a60976e7) (br 96 (k 8 14 0x2aaa1224978cea1aae6dc7d2b45451d3b898874ee4e8f96b50c5b739b609b3153e739b71f4ac27c8950aaa629cf27a9a3c30ce736e3e95826d3e739b71f1b690cac73c544548550a7a449cf1347d845285e962654d47544897a2f533e9ce811394bc9c9ec5f8fe2e455334ad27438655b4854d4abd548ba4e8fb143148b52e3f314f4b591e894f893a56a14f447a258623e2da7cbb73cdc2c2a5455351529ad55429e82aaa11deae9692b8fa7c4e485979ecaaa63174ec50a1d8a555b729) (k 8 19 0x4f55539c4498a409cf375841137b2d5578ba3e730a727d123d92e8f4a431a8e73883379ae4f92e52952538d75d98a1429e91221d2b6135c214b550ada2fd129e8fb7d39d0213e33aec508fa5d93e4b8b54493159d7e295316295c45cae3d93e3b1426292a98a425892454d6d508fa4a91598a7a81242e79b9154c48935c5291298b153d39e5213b2f63244a5662a84e735c0b4658c98aaf9ae73d445353b8cabe739af31286c391d4e52babaee232bd5368e224226764c96c52a2b2b22cbb5389b16c7b4387b4b9ae73d8447d2b45542738e7464d79895723a4baaf3b2c713152649772b35ce7b0e6439d4251cc55ee624e48fa2a95a26a135c2948550a82909af1923eb2a77311128ecf4c539ec37d14d5098a988a6449ce5ad5b2ed51a98bb476762947d4549795cdc8a90a529419ea626b98a73ca51f2f)))))
(br 109
(br 141 (br 140 (k 7 12 0xa0a44a11e4d1302a7a762bd3b9e94d96a545096268896d3d1f5652a2a8eb751525c9a25dd8527668cfd231474d4a8518f65ba546a48d3f14696d34ca12e58dec7b1c4cb28d332ad542bc9f2ccb132ef62474f5194f4dd3b565299994d909a325162284892a4d19093748cb3999462f52d25a2891a50a1522a5) (k 8 17 0x832de5da636310c2f51e2198b3324c4fd12b3166578652252e173773b94533a8fa8c711128f252855385296644a9c77c386510a52a245c91277ab8873564691e3c97242aec4790ab1a86af2ce6ea134498a9a609a23049591e97345522dd31304d15c8a7b054d9489c95297344f24c54d3044baa4d11e460a9b294181952b9898259ae42ab4fa69672929a9598259aa5432d04867a448876f1bc5e95e44a629dccca7346722f52d29caf4c53b9492d14ebd2bd521a2af3c97227a3594e68ce47913357a76a91394dd1799922b94694f29c92b0aba90a52a24304cab92a54323)) (k 7 15 0x50c6091f2f25ec1a2e59926972c212ecb274a14a5379f929a584e6cac2a34a157c8c2de3e919a2d724a6b92f9bc6454a9232d2f8e94527f1d949c24a51d918a99284fea6a5a525ccbd2525f3711ee18c94b4fcaf247312ae97c74e18f9ae23363384d768cb4b0a7297a6e929258c93128665c74b0a7f2948d2526ea489db159548e5321054d4d292e65e959c292c64d1969af33))
(br 112
(br 104 (k 3 6 0x5094a90b2d2f13aa3) (br 141 (br 145 (k 6 11 0x12d2f49730460d0eb1899306ce339193164e2738f9ba2eaf17a57a8c4ca422c63a585319c8af4e632cb) (br 139 (k 6 11 0x64a572527a95cb51d0cb2ce4abc92b515b4a116e5a9663c850a65762f5924b657310b38ea56c525a92925516623158339) (k 8 17 0x16d92d041964b51584c5243311532d24a98a5a95c644e52b8c9459888fd064b6b3129cadabc864977414e64a98a5b6503db26ee635632de33cad39a0d6458834b24b115932a63414e64a6293914d92d06335f27a9c8b12634110695dde326294d1773192a5b350ada24994e4b36293d4aa4a26457b2539988b2aae65cc4c52cebf1d27e18a4ad5d5e19d66658cb2bcb34b8ee1764c4c1152b364a569cc9459ab652aae9996a24c9555ccb2ce9b191572f36532d2d4e662ad9671d5b825ca5305364798a3588ea5cc11828f96d062323e93a9b5dadc4756eb332cc612564a5a9ca568eadc5baccf7530b5286321312d6331f9cafe96a3a9594627e60a63396584d9671917b310a58ca62a2a3aa1315772f))) (k 8 16 0x4bcc32ed532dc9d13b21242b7abea3ccc495869797f27145988af4f5125098a5b8348f24caed2b08faca4457cde4a147570999296e65aeefe28f25314abd2569ba8a5d557f4765e2eccb1491a5762ed928ed14a1a5f3712a9d909251375164a62b044ea8a96cc56948e7248c44a8c571768f1769d93c5c126cb264aa94752a6a0eb574293251a9a55499c7547978659ca765a16e9722cbb2bca322e5da8e5b9476f2ae51a9a9cdf44ecb748edf21478b18bb30d3acb1394ea8d254be4f19)))
(br 107 (k 8 20 0x12b1464bca5c8d968996f191120a525d973b12631caca313765c8d13091cdc9d65a2689146918cc9c13a63b2d1328d258cab2991236592344ca2cbe62aca824d4bd246cb2dc8994995cc489a87418aae49385cc55965ba4b2912f4a5964acb38c85ca52a314b5cb2e4629a95947194a4b9058972cb8c9372393ce49394628d2745d423d8e62c4b739c39d62bb09321e5e4f9cea195ab616a5793e4bd624c9cecba18cb26e2ee5e8fa0d4313218c8324d96a19d847a6e891947d2924496a57849d8ea5946b12bd97191329bb149128628e5ea19184be328bb2c6594248c8d672127695a4622a8bb2c51adc91ce49da47295ccb42ce2690b2492a2a5ba42d1) (br 89 (k 0 0 0x0) (br 104 (br 144 (k 7 12 0x177b7a5a15e894e4a9beafc4b57d5fd2c54a844ca665793359d972311f65a4a45539bec645d8b72bc98aaebb8c8a1a32a0aeccb50a471b2568e9762d246a5a990675295ecb0ce5da3aa35f93150d2b918bb4e52514a92a3632c7) (br 141 (k 7 13 0x2d92263a4c6398c0deae489cc63a6e26eb78aa7f3318d5b93e538b72f546146b729d37578a32dc674dd968309f28cb99893128d965293960933305761773f10a9acc4a58ca344658e4dd7728cc757c8c419462672d5049290a4c93f195d9575dd3745d96a122a9289913f791e662ac89fa629ad545e9e48d11f5192263cb672e7) (br 153 (k 7 16 0x26eb732c6596e60a4a286af28cc12dccb2f6722ee8232cb749632bf26ea09378ca0ca098f232d28ca844c672a0b9c73a4649561988a19823ca9b3139d7213731e4aa6cc6b254cb92a559a09154c6332d) (br 156 (k 7 14 0xb715e519825b8bb2bca36584fa8caf5e8af5cccb21d8ebf09d8c93f9ba0c63a3b232623d90a9295331d374c8a72a4b9131205465bb0ccb0f6bb07f5da7e51b051a18654972c732e461833f2ec28f635da7f6912453a2e27d1d5c8b932902a30a1cc55958d329d90e474bb49b1d7e14e43a8e9d10e812b28ecdd072d08b91857996518cb532753731e2ae7) (k 8 16 0x17e53986466a273a744caa28113e8e9ceb91193f841b2cb7b4869464b9518739429f13a40a6e834765aaf0a3c954325e3fb0e5b86e51d34f62f89b93aa123579504b960937226284af32ec649afc50d045ca6f198aaec32e6257a3a7392f24abfaea4c498d8e8697a328d159338b25d851d0e3abf39e5ac72aa8a82ed5996d4c9d2a719196619273750941469cf5726a9ba469891358cbccc45fae44dcc792a3f5996863a447573896a6f254be334b15552d415fa6e32cc7919574be3273831d5765a5f192d25c88ede569a1cc65b3f))))) (k 7 14 0x2bcbd2a210b29ada431b2372f2fcc108cc6d3690adca58af93a329987b226366092390a8c2a52199946c305349f5dc6c29b1b4ad215b97e236b76592b29a9cc6d76998c8949199cc6d334ac5ba931330d215492f11430e5e89a664cd13a395553647192045ba63490b78cd0499a564be4689c856208f2fe7290c8d2b44d1b1465f9214e94158b2c90a369ca9aa0aed8315))))))))))))
(br 117
(br 103
(br 116 (k 7 14 0x2fc61982a517a5d9725192b53c5dc7d23a198c92883224b9a1abe28ca59a9c49ab6e63a7eaf91eada6ea78a127e56919fc16ece3784763e959deae2fca32ed0e4b957a7a6c53ca7a3b3347a8ea197e16c7724d36b7) (br 115 (k 6 13 0x49c8105caf2b4d46569aa329092b8b943466464acd793c4493aa69a9ae24e99284a8ad4d78883ac445d2055954d3b2f53535e5739) (br 107 (k 6 13 0x1254e5532b6b29269695b24ee6a9c9c93a4b371364f885a98c64b53555d474dec6162854446951c6c56eae28e5a88973a3cac4faca5cc8cdb24ad9) (br 109 (k 3 7 0x48cd95ba4a9ca9cb9) (br 112 (k 6 13 0x11d1765597e5898a20d4f570bb5bd0ca10c3a3a2f1125a90b12474832ec88a7659bc883a4c94958a18ec6cd9) (br 98 (k 5 9 0xc147c8fa6e2c47a4dc962cce48daae60cac958b3250a3b042254b2541a5723) (br 95 (k 8 17 0x5252d4e4a7c6d434fd7f13f1f36450cd9bb8a34f9872b2ec54622928a74952b1399998692d0e4e49e364955f6c9114e4c122260946a74963e236b79bc7499afe9ba566cd4c5ae22a19434acc199aa66193f238722f66193e30e57114fc95ccc4768695ac71f31895c45334dcfe4748dccd375bd1c2dc3fa7e4dcae2226e3f411254dc13a83baa4a30d3323872474ff119384a96a52a8b1156632474d95bcec2669f28cc3939438f8b9466564ad3f5d8a09865b21c4d9c9b250495a369ba4a134754aa6453a6ea0a4ac12362164e3063e893663b35) (k 8 15 0x2dc5bd65232825bd949c8a08f6932573327d3227d2b50c752dd1b919b33516eb11278da46a19235baf426e3e6c94f0d258945a0c7ca79513066651521a1c9c8fa9f179c83669e63c9d8fa731918d271fc3a8aa9292a9b4f84dd3c4fa8258c7c25d3717365760e293c7c5ba7a2dcd93ba9e8e20c6336451ee6af933364714649bcd95f20f7ed69ec5a90a4ab5a929a4929776b4d99a8d98c8fe495369f0c19aa4a5ad0445e6a5d4a742ac65711))))))))
(br 107
(k 8 20 0x27d492d4ad224b312559913133254fadca78c727d5aab39c2658e59a42aaa9ea19aa58656b692131d133552b2869a9367da48c713e598b35bc4d433543f9415b6c2a4a872b5692b44c95acc4d47f95a7d7227c4fd45ceb11254ac5bcc4d516e52a56739aa770fe5ba6aaf8df478b846aa289ac4ab3558e2c513354bf59aec9092b3549ba263f9f535a486aa84659293f4ad35988d54d52b73ca449ca54bd3739d314ad239088b2dc5b9dc2a6770f2ad26e4a89aac89a56b1236e78b84be26b1226ad4c4898eeab63b1492a222e4266c23b93615c9b2651d5fc956e1723ec953e0b53893a3294b256488bae56273b642144d5b9822a34f1729caa2648d36126e4a3e8b927c5192e559668d065524894288f9686f2cceeb78d84b50aae8eeb730626db)
(br 106
(br 108 (k 6 12 0x889254862eb726c9f186aca9aa392716f299d8a6ae3198bacc45d66a124a9e8b794929a384f96f3d4652588b2ce13a4e7) (br 93 (k 8 16 0x2dc3ea26b188631a7c13f6b2955661935484bd5ba9a23e9f2f68e1346913e3f9dcbd2671f8b846a552546622a716e4f91718244add4e9b11347c3cc458e2651990889986318c24acb4771452c6331147e2ead14e5a8ad4cd252d4445193e9199296a9f9d84b8ab1f17a539fc2d5254866a88a7e8e12a4b90e7f0bc44d4b4cf0609b2d446d69da3ca592f1f23e4b098a3256a4a2292a978f8fe6326252c5b25e4a0f258c46329f8bacc50e6a4cd3e266424857a4ce2ee713e5e84da653330e4289966e9) (br 88 (k 7 15 0x65a7c9b13eab23cc70fe1c8d2a724e4d98e1369f45d6602c932a8ca53e419fc4fc5d4ea107d4f93213e6f1f48b45d664d8b731d175391750a249784f52db1c448990622e889f54e2cd128522e88a7697a84a4a2297a429ab2d3e484eb192328fa564b62e45d45535474f64252497a5690cf499adeada3e9ec64c92432d88ab4e126a2f54ea196ee7) (br 83 (k 8 20 0x12ab731cc32669f2aa4fa0d514ac2349b5dc465426093f31d136b11955542284ca4ad64af96a61982a518335046d0a6f1dd12b74f89a94390adcb531cc3488910b594a46cfd3531e32c341a57291355989aa7c75244ad55c7c23f254c692b489e8a147e4a8d050aa29f598a14c525559fc59a425eade53470911a52a254e228661ca451cfea1d2527509494a64a568b8a7cad4d633112565eb84386924b5124c82dd12608aa3e9369ad249aa8e5ecc4a4a23252844b53f4fc652b948949124ca7c754acada883490a9aa2531284445454d53f192b666266ab58c559194d48d4fa56b38fc5c6089f5b95ae7) (k 8 22 0x4ece139d2f1927f1198ba9a45cbd286769aa5e4d52f659c273ccc2555a59895accc99a9c227cad2862e73e0c9097a2331159a2f792569aa2e59dbc6596639d3e45d5a64d948b9ce70942385862f5975b0ad8ba5645d3520d2b59d44e909f2dd1759942569c2739d3470c74497a5a85ba546907d4fc64a109faa69da2693a7d55c18509969f44e66b789f49c9b15c2f3389f4fe564184ba35432de8e890ab92e938ce4da253e279ac50832ca1214de30a7c83449fd662d49b284a527cc31669d749cf291494a44b94a4ab24ad8b825c878bb24833f8c1254384bd439fe8e1351fe2ec920cde09b8ba8e6f1f42f52a5ad334ee4a419fd3e12a41a4a9f4e860d6d4d529346b9a7699c5cbd3facce938475559ce4441fd929589655acce1638b331c998792848959a7d971f)))))
(br 115
(br 104 (k 5 10 0xff395fa8ca714671236a1a144e6525ea64273353a94d4b5325eb04c7) (br 139 (k 6 14 0x1328c9472f305254848fa5223e664d44fae4b54a45253526c7f4fac42baa4cce323f9364c95126d62ad53850956934a423d7244d2b47d5ab163858ab4a761828d333bc7c3f8ee4fa9c95a6d7711) (k 8 18 0x12929c95282a691a648fa9ea668f8b713e5f9565356f494ae524a51f92b1c28f6150d624cc53d6e5f94f3994c848f93a538f64c96e95943908a79c982bd18b08f19ca34f90245c7d2f9a9330994fb4640972a1ac52913638a6a3b89b4d516a7151afaae17ca79fa9e8f85f26ccb4f89f47ceebb30e561629ad3d5f16ebda6b4750d3f2869accd2f14f94a722c53999c9c5894e61cac5c9024a97f1f26691aee421565c9271f1274ad1f5689593e8f2b5425cac4a793e50a3ebb63c4494a5a9085397eada3ea1987352268fa872116a26d35539872b88a771b1294cd8e918a726ccb1515c5294967ea691f4ce72a2a929f09b5d94e274755153ea4a5447d3e9792b4acd44ad62949764ce3ec788a4319)))
(br 109 (k 7 14 0x5455f2b443a6d1923ad11a23663a4755a8d92992a9ca68898da5a5e8a7a9e525ca7614157d4fb2a92852f53b08f42ab6466c8588b14753156c4c5ea4a6ca825895a9b97adc2c51d4a5424da4a47d254848fa829b07529cc94dc748ec655a226ad4a56ec7) (br 112 (k 7 15 0x4acab8893548632919b31f4dc5697a12658a9ead5982c58251acd4e236c52f4b12cc4fceeaf97aa76183b98653aec24ab353a5f1f479b3170c59783163258a3a889772f90a8e9b9354ed19445665bd5f2b44be5a2b52f9289158cad8cb1496a3a8cac43b8ad24d124793653aee2e2ed7ab708f4bd564851f44d8a5e91f53976bf) (br 104 (k 8 17 0x2649eba4b90e94aab65ca264daacb3060d6d1d254b98fa7a1836721e3249e264dc8fa263a9b32f0939729ba8d134c4fe3ace493a8e9bc6d7a28c97c658626f2948450c74ada6e9ec7dd2bf23e44cb35594a44d1f7497661c5c214a16094646d7e18251c7d76464ab89aa66731f0c18fa8f432331b2367b11d23a933a81fe331f52ab55622ec128cad46c9cc65432fd86a7042a9d5aa1a5e5981d63a5291f55531465350fd33391336164c57471555358fa7b5726a0618ea7a8ca431f56d0c4b5354ccbc569ed56c7) (br 108 (k 7 15 0x1254c566e905fe4b174dc92aaab98988cc453765859a27176282759919d8758e6ea3c85112e64495aa6892a429acdd673bc5dd2b717745d2732dd264c7c32d138897a8e82e56e5ec4d4d24aa395ac58ba3ea70892864a98a32092cbd5f8ec7d925e849d6f1313e5c96a5689aa44b561c6622bf) (br 116 (k 7 15 0x50c3257e47ccd76c74ad2717a0871dd364baecab2748d12e7f49d3f1f0aac86524a54763844a7298d45379f93e2ee5e4864e2cd2f2acad252b72958a2f4c12acbb8fc4d1b05993695c953a8f8972e64d91ec792d49549a7adc4faac44a565096a55b1c8ec7c5595a129969a4afa4d6e52b162717) (br 101 (k 8 18 0x2c42ec5aac5674a56e4652d4cd2929e9f132321631363a6a90cbc638ea5a933255295ba5a4ce33272fc31cbf9e8b15caf4c312a5aa6aa789ad1d3b93a5e5f9872b0b72ed7e91891aed8e23ab731ca38132a4de68e9f61a9e4f2502828b4febaa4b1cb328321a28aa3aa3a5a84f93237ae5199a89aa7d235389da5f49292948e2125293a96a25ea1924794acf44a9414cc991bc972fe8ab91299e89925c6f2fd733527b1d5ea4b1f) (k 8 17 0x275432cca71496155da28ea45cc70a32653e5398f1f4f66ab104662eb1598928e3172c48b96252accbd5d81ac754f6a28fa4ea197ab908526572b16384bc92a757227c9d2cd37334a45148528b474f572b12ed6e13eb30b15cb1d4231c93a3e28f458baca52acc8b9454f51f5caf492a324cc2cd678b92753e4aa2d1d729eadd4e29c3c8ca2651763956b12ec2dc794643ca3285232a558acc8ba4a9e9174f56663a3e4eb255b130ad5989fa7d3514a9aacd2f618b39e899a8e93a5297adc4aa865094abd13e1439faf56ea7899762e497a824fcf5451359ec745d87f598bd27ab29fd1d2ed56476760feab2ec6f978318b92acd49b4fb263ebf)))))))))))
(br 116
(br 115
(br 105 (k 4 8 0x23d3746d211aabb4546ab3cd1) (br 106 (k 4 8 0x4852944d2347c22e42bb224cf) (br 104 (k 5 9 0xb72d4a127ca30893056e8116f2927428e62bba7e609131b) (br 103 (k 6 13 0x2db412276156529624511335f13240d0c3268335544408af61af237881b5aba1fd3247d3745c84648e2a7aa315) (br 137 (k 7 12 0x5451b135ad89ad352393ca49aa4660902a093225d494d52394cb411e4fade4657c8426e4e55ade61a371f142b0aa2b895195a929092954d493325d186949d69a24329b2855a8e61c85320b7448d63ab1d9315) (br 94 (k 0 0 0x0) (br 139 (k 7 13 0x2feb69fa46c54a491a744fd694e92691c8494a6727292928c746d579e9499391f9f895d252147e6649cc54f66226250a64690a188a06b217e95996c529290d44ad9fca4a5e9fa6d279496f5f41ae56ad9965fb1c88d4c62a4e50aa329a682be568f1dd5b26cbf47d9315) (k 8 18 0xa7d4465a629192e5794733275291964f936bb2562e49d4c48b5dc7c8face9999695b0a26e94a3e5fa66bb4ac99ac693a8a3da767e91c842767e2865617f3349c93a673f26665a4e91c8449ea72b0ad15ab72a4c59599632d7e32c8326698cae4ec78892756c5f9963faa25ba4ec709f53caf4fd6e2bc9f62971526a32b2aa5f9869997b5453395c865249c99aa6a2cad3f04498a8d174691d6564aee6b3ab64cd2f6597ec70b7314a15465729a68b716f2954caf04cd274794249abe56b3ab65fb1d931512b2fd279492b6485fa6e95890aecbf8f8994ecfc5da5c4cc9930d8a27cc75dcc4548af30e5630d8f1548e231b))))))))
(br 103
(br 105 (k 6 13 0x142b4cbc4bd024bcb7d0b22b8aa23acd422d4f52d945f9572de9e5e53d1d66f1d12b4b66a0859ba06aab28d28ed04569125295257b54e5) (br 114 (k 5 9 0x2226aa82a1286969533725252a3a95a6e8d9aabf0bf2ce862cd6ec9) (br 141 (k 8 16 0x26d2b25f135644a89a95a2735265112224ce6a0e22fd44852a35549495099309124bf4244c8960a7a9caa3351354957a1c902a9a0a840fcc150aea3ca5a0ee35a24b9132ad1028f0654957a9a92a144bd88902a154855525214a550d44296a24bd7c2954244db45471a9f8de63aae3ca8b3538cdc59a9e51c974dc8c9b8e62c98251c61a5cab85c19e8e3b16651a47372432512eb954823e3b1acb34ad534728e97a3ea7ae62a52596abf872394711f27d2b2da1c974dafc9195e1eebe22d2eab95753cae24d0e165a29b1ac91396a7341145a0aa76b28e95ccca0c966ac9) (br 138 (k 7 12 0x11f4cc1149f528a53484fa94ea40c8c53d2f91cd49794366d254cc1a5425bd3d8951e472914f30d0220450d519aa853229f332872f44e532d05dc7c40ae260d3d1629290e245ba4729182b4cd44d97e95dc6660e2579437113b99c85324a4af96f7116ea1ad32192b24d5) (br 153 (k 7 15 0x1375b44d97695afc57d5751d365bb25233546aabe5b683770b750e6e9197e97c741fd925f8a3afe473b17617ba3aae9fa6d452fe8630e9b30f7b09b64e6d5f48d432f69dafe9e16e63d3eb615764d4d2f0bf61a5eab96f350add15956070ed3945bbaaf418f8a0cfcaf97f4f95929545432a66e2fdab2d) (br 156 (k 6 11 0x324bf17ec3494508a1544759aab247d2f948754d5922573522695e54408a250a568223f41544c992cb4d5) (br 159 (k 8 14 0x4456b51c89cdca0a5651e5ebf2be4b97e4ac56d5fa0ced135b89bc38c63fa86b5b24a2ac62db654a54727751a0c8c2dd35a0a4a565295742763e2762695d045f50294e04beaca4ca532112530e2691c44a0a6a94b052e44d372534311192a6cb291294cd488a6a4aaa54256d371258fabe958abd6c7797a269b25e94d0c9e84cd95754a9652a911504693aaaa4464ab72d647cb34bd13a0a2335649254bd1f4dc9bcad7f2d) (k 8 16 0x51d3750cb723ea3a76a18fe919492665f7b3548e92f48d37b696f2128e9b8fe4bd1347d379091f44d674dcbf061a4b2d8fa464ca5d466ad8c2a65e95a9e132949aa7f1aa94cd4a95094f4de2244d6328eafc8c3f8e254cbcd590b1c9582653597a568f9356acb54223f354948fc8592af03797f4f576c217f4f575828894f50d3b47e826a8d5276b6d7579506435704ad37969aac72835711f96aec3565aaf50896c7d554ad23242b1aaf374b91f4acd51aabb5fd4427aada57372b230e6a2153288cb52e2cb4f5ac4a8fe5bd058129ea0b0451e9e9da6f114946147f4ae8292c8592256a312f47d3796aed7f45))))))))
(br 105
(k 7 19 0x1274793670a4c7f14ac52ec3f92b499769f22a62aa45da8e9ec8490a6a2549f5d844cad352e4e18a832d3e2f8eea7cdda2b7090c6d4f048eae88cd51d4b53d575499bb15154f84b66ec5485522225363b3746da2bf1964da5e4f80c140afe66b95f44ddbc16b155793e5fc6d37499154dcfe22b1b4dd12474a526e9f13e54afd8a4ac32e6ebf68c5c579c215e4089b09e9518e5b211dc8b545155db54e5)
(br 114
(br 104 (k 0 0 0x0) (br 106 (k 4 7 0x4d4bd2bcbb1565d993152fd33) (br 138 (k 8 20 0xaf26c9f1294998692acca90b3ab922234b72cd8e2c2a890298a4b2b24b1b4bc9ac4e5a25e9126b3120511b483fc4d2f45c9bafaac618c355a4a8305ba364f9565696691166584b769968b33f8da97222548cb26c4458e4fabca92b48ea2292aecb39694aa125a40ab2529435515e5596e29e47acca525c9d18eaf18ebb2acb74585793a8b2acb73088f2e4bb2acb74c91b44d1f618c31de2ec91968d84aefe5f15e88a3e26d6c639c4aab2cb98b911235293e93150d292231b4ec40a371f6192946e4abf2568f863c44a4a229dca64a31d32252bf58cab17ec749e2f23) (br 137 (k 6 15 0x98abca92cc4451d969452447f2ecf60fec322d6652982ab0ab2a4af2b4bb2ce5a970892ce5aa1554559353163a9c89fc465a988972ae533712561d8eb5895c9567231865593f23d66c9) (br 136 (k 8 19 0x196bd27cb32ecad13f25c935da964f9525295a5796663a84526822cc7b57ca795b355b54b514afccd512e62ce9f254a66e53cadcde368baac2ba8ea8aafcc430e636953d2514598d0666a48a59d8a0cc4972cca58d83fad248a2e61a5ca58f8a94a4ad2829f2ec4f8961fcad619ec4fb16a795a6197c234712a49f61acc971512da8d1e586a59bafca1a668ba3627e7b25c4fd8692ace6e2ce9e1d48118e59a369ba349b95f4fd3746ca259aac9798cb447ca52ad37479065089ba2e61a94975f8c322d1b59b2426cada288bc7ede94a865149bccd6b28a94a6f2545d7e13f45ce64dafd5626d3724abf5d898a4ab9a2ebf50d8e4fc5dc535f936c2c94ad08f17ccaaf93656a2d6723) (k 7 11 0x534a8ab2bd4d42fd8f411325ea6b1b09acc55124a5c93b415f8bfa599217292afcc747e4696ca454c8da53415f446ebf73153afa6b695f8bf2834f4952b559251419ed6d4f1565fcae964a52b53ca998e8dcc65b1d))))))
(br 108
(k 8 17 0x4c51165c8c989662cd319086d32c51295215a824a7f4ad4a88a62ab4fda2129b7a7f414cd2527e53196afa7f2b17c92b0e378a645ace4737454494a55596a0be52aac3694ab594a2a13ebb898c96829996a46add1591c7c9ea9e156b7a18b332c2cd56b7a082756662952ab2c658d3154cd155ade6e27a90cdd1a2acb3508b32dd1f91c5c11b4fa8299cdd27419664dc88da4a7a5656c8c4be52504c388acd155591b48c994a48d45542c71215aa9691a2ad5)
(br 104
(k 6 13 0x1431747c8f894adcb35ac9ce123eb78a54d4752749ad85534a67e1c33f62d5345d2999976bf1669b84ee6260ab69f93f5c4b54d6233711d5e943175fa5e93a3f1b)
(br 106
(k 8 17 0x8fcb44ec9d2ee6e649499182ccbf44891545773515f17031b1d774996812a919acb5815c531a2830cbf48b0250cb67f2925b3314399abe4faa29493324f29639295987f1864ccb44ca6661b244cc7d4bc8c4d89b42893ab4b9348695ead4246811b49f4c89f5aa66bf1163f88baf93127ea24eaad761332d5772d0b52ae5ac38fc84509868f85f97661a665a87f57b1d172765095e5dacd922d49727c0fe89b1d42ab0b53f92e55abc5aaec2d5335088b9fcb32ed5ebfa58b0a56810a14c5619faa440b5a94aa24c5531717e44c3b14c711dc8323c45a8e8b96ab32fcfe31d6352d3349cd65dd242d5665f9124cd171665fa276a0e8285027f29e93a935156961b697735969c315)
(br 112
(k 7 13 0x2ecc524a9698a1124795b215dc7d1149c4851d55e3e51a96628186972963f2131622a3a4eb70934aca94451d8f92f11b40a5e8ec857662afc65942485825295a44490a956d578a549d6e1254b51d8d93aaf49c494812b71d8dafd8a4fc44d4c9d4de3f17)
(br 138
(br 137 (k 8 18 0xa118b4b9497356d6d4ae6ab531e5b830cb59aa869da568da249d5789aecd43b7a9ec929f2325a9184ea35234b41a676a495e91a5ab725aa5a47436492d51d234c856ad4b2d3c5e54fb0cb4a7c8e6a53d238ecfcaba92528af2de6a142af2429aade5229361644c1544244712858e8d94f5a503352d2a88b299135578b0d255154d8f299692131e96acc932ec9d2ae579264c65ac7292aba5ab764863dad8735acd8f74f91c9c9494a2057d1612c293d3cada9f5163cd4b0cfe5a16a5dacc24aa79c6a2a1a4e9a9354fe5ac7649353249ad3c4b5932591cbc4ca7e23665c9d8716a55ade6a1255bc853f648a913f5bcd6471f) (br 143 (k 6 11 0x99a9e92aa49f45c11e8b5f46d5b97e1175f6c6cc93a9fadd2ac909993f28e9e56aa56e25d7616a99cfd7e2acbf32e2e32e5723) (br 147 (k 8 17 0x25698a865b1615de56a188d9732b32c32d86cdd3d2515a95d0d6b4b25a6f25a6588d92596ad58f7324aa193e57824ccb5ab1cb330cb716a9fc953196a0c92a865785996e6195f2b27f2527e57d0e5a972a66184993a61cac9faa64ed0e5aa10c72ce56a7827c994fd8e5796f2b4c4a9d3e5b5f0ad2e65624b8954d6631e864d9865d8959367f274bb57831256b5336a59874f5bb24a1859d0d8e9994b62ccb2dcc7197438b82375ac711a64add9b4769f23) (br 139 (br 152 (k 5 9 0x55d3f4cc30d564b9532b73f53ecab6999197859ecb451d4f96da446aa661a5ac9) (br 177 (k 4 5 0x5257359c5792d61d3c3256743) (br 182 (k 6 14 0x2ce65ab6a7a4a56e66a1d2ca1e440bf90ad73da5a3694df492da432d1b196c79e94ba1a67231365f92959b2453d5b62e96b785af02c4e1463e64cb9ea6b2d) (k 8 19 0x17e5b93ea9ad2afa6ca5a5aaf1663b936658af46d7e2956e65d6f2bfbf46d3e4ad434b569d696955cc724696adead286afdcd4746eca27b2d50d5fa9d3cb98af558af5f824b4f9498eb7d2d2d3fb0ca189fc8d334b71246ccba36b7e6c96ad3ada78a79365f9fd87b31435e57317f252a29aa7e5964a9ed3e964ac4fe4b4f4d53d9696527aa1a374f91ea4c2ae6b39352dea5986a9a372ba79599e8acaa74b61c659376f4fe4b9f143526caaf93d495694b71216a5fa369f25bad292afa8765a78cb2d49692e5f9fd8664e5492a924f65a91abe18f4b5ecbf55c18ec3a5adeaf46d53a7e2ca1abeacad231d1b4cd3f15b40b0b3d9693d30d9381064a3e9ea18a527c2be96c9af69fd3d7e5cd694b54f6585fb158777)))) (k 8 17 0x494fe61851cb55f99a36a9186b305f95661cad35968bfb992b4f696af8b52fcc917e55b15512d692d7c0cba7aacc930e5b339f8a495725265872d692cfd574cc2cf0e998ab08f2cee656d454315ac99fd3e462fc9ab24a7c8d2d8db1c2652530d525986f24a2d52595cfc3796a57d239fccd1b176c363a5c6296aaf95b5f865dbc7f2eca792ebf91863d2d238da7c52d525992b132bf32569061cacfe286c4aa5356067f2d156c517e4a91e59a4d8e324934b4bb8dabc96992afa462a6afaa5239984ed7d95b249704967f2ba5afaab5a4a7a7a9aa862d4c318699a9e2772265a4b3f95cb4928478be59d1e9e99c8d8eb7)))))
(br 139 (br 136 (k 8 17 0x13118e9fc94ada62cad748134298d9449475a5adeabc84a527ab18cb56c4a96b372632b96a6b332629b84dafc5d565469369d9ea6b1b49c4d4a598f37165b6cf65a9fa669394f52d354b63729123565414c57e48d4b505561b5775a94b26254d0563544b59a8639965991eab0c728d6628a62b71663da6217d409533155abc988b7ad8b723cc72ad665b091408b25499432cbe3d854b1ca3599bc44d2b23d8e65c8c184990749126d2a9a952b52b627eadcf5372c85b4ccc2c6caf4087b2cd529aafe5a5352525698cb496c8e4ec52669f89acdec71f) (k 8 14 0x25caf13f2e53790b268e83251d9fd4cb9bd921abadc9f8fe9baaec30659674f4bd539684dadcab2bec615e65a24ad11a5b8bdd3d379acb58e0b753ef6a8adb2d0b9a9f7b96c76ae53c49a7c971219a8c6af1665595ebd9867f123cfb1ea7adca8a4a9d50e9623f354745badaa894f9acb67329153adaf2b7846aba54cc6ca1572cd1a51abcc794a46245815056a18ea9ade8d2664ac51413252352c64942526ea68591546aa5a8c162cb4a698231cb7918a14856a64cd6522d64b27)) (br 136 (br 143 (k 7 15 0x7f2ec9d51455893976b5284da495455b5274ba634113fa08c92953193ccc55a6212b4bab698add935f0cb4eec23b95a4fd45077b9c953d90cdc23cb99392e32c2e52e3c8ee9eaee6e27e4b9279baec93509569f2665d85dd053b9fafc9ba7a52a624b9564dca92f53d2944da5d7e17e52b15862fcb53253d57c6d23) (br 147 (k 7 16 0x204478ee4ed44568a099291cfd8f57d4fa88c92a256a5cb3bc891c4ccbb7b1c4792e32c8f63a7c2cd92af098b1e56a189ba96c748e9e4d94612e52ad4a128b2365986243372469ad3d4326d76274cb284bb57ccc24d4f9a96e5356aae8a7aec9d57592a285aa67214fe4627ea9cdd439692d57ca494aa2129598da4cb1c1b4511ed8e619669f13e36add6a31ca4a7d2d4748ed9e46c5) (k 8 20 0x1435fd76c3a833f0a7ca4a7cf49ea8f259fcb42d4996298690829e98966d3d958eb0965b796ec556c62d1d219fa532b0a0a4b2317cb362a8f131524ba5662a525d931197614f55f0c52ecbf9f8b1cfe6b430952be7e9298a49cac31657570bf16ec54a4bb0cb629467e91d3d8e4fe433313a2d4ad4756b2429fa8f135d8c74d44fc9963cad8a14f9892eaf95f3167e54b1c2754f4f67e49af45baa262cacb689fcf52b9285dd94a58ec86661535e95295926474a54fe4333256c52eca2c8d7f3713d4b4c359a462eca091a5aa6a9e91da593d91b14a0992af976af9f898b1c2a4814f67e4c4a59a8c359a561164c94f99cfd7727aa2a7f2326b3163b1454adaa8a8a9e92b2558a9d1356393e0814767e4c66a52966bf62aee6f1b))) (br 143 (k 8 15 0x136908bd4a42a72db5a8a4b4b5bdab721ab8ab24a5a88964a477b01fe82bd909935b4ee7eb72425049d0974de3a92cb67ecb26a16f255e8972ac94855d3fa991e9796a6e0c1a2a9a9ad04c30814bc95921dcad23d56b790aec2d67e516ae1212f6fab5927571565353558c4eaf33f908b2a9b3f29b6392860c8652b796854c9aa3b635baaf2daf84fd5b4ecab5b93a49425e829b30d772164abc28a2ee4ab730d9214592d04b95a85db1665cd66e3265a534608bb32e6f3594c9c5d9569b890aec90a6b2d57a531b) (k 8 18 0x5053b4d52d16f52432525536a2a189295a999acfe42a78b78eb1c4951d9fc6c48cc19a8449355469ac796a73292bc18f259682354d50d532258f2d94cbca694aaaaba2bb739a8a6c84224ad53ccb5269ac70b56594253d6fa4cd44d4c7648498fea5d356aaf94857967294e8b72ed7718291cd55d524b095ab9aa653e9a102b0aa2a0d351252d4950646c79684855ec94b64b2716a52c2659749d359fade3fc858e9ba5e061c859327578a8d155550c59cd4bb992a0a47274dd2f9489aa4ec74dd2f25f298dd1c9b85063a98aa294b1d3796848e3b3f5b94d4a4306532d0b79ac8e4ec5)))))))))))))
(br 115
(br 105
(br 114 (k 0 0 0x0) (br 103 (k 6 13 0x4dc2f4c99cc7c32652b597a3256ba09279a84d47627a044e503290ad2e47627b24bd0f65598e5f1309b18d5b2337cd5) (k 8 20 0x11a9ea4c27cad4c8ea4c51aa7224d535c97a4629d1f2ee824684fa9cbb5a5238891137c2252b6913ea39766fc8e5229c22d323b972bb6a9af2113156ccb8da7653d5b12665c6e666ba6e978814862614298a4329919134bcfe6a8a1444cb495390c14c5925795a10e46a3c6f2bd523ba426b89e9aec14f9bf1b111284d754a4245a632f11a2852194c8cd5538305aa50a4e8da5455a7d773514791a5e93a266b9aa37e42136309062aef74727c45936c90d53fce4bd9929c9acd71125c9d426d929c93f6718251e626a8ea4f9af218f85ac6c4dc8c46cab35d825bc7cd55d8612049b23e2f9064793946ca34d997538aaf42ac47cfe4494f7f1068994f714f8a74dc53a8453cc51f9c88344c4fc7c20e229aa9e8e47ccbaa91b305aed1)))
(br 104
(br 114 (k 5 8 0x57a4c9f045c455e8da6c53a864ad36b716ec725240a36639726094ecb) (br 138 (k 8 16 0x92ce4691e43c8cb449b92052b1437165589506728daf42de6240a364e84f8c4d86c6a3b0539262b3c9428d561fd3a39b2e829926e4996e3aa8e329568d8c4ae737194aba08991e6c2a898f4d2c6aaa561ad2ba692312b57a7e63ade7253489a6eaace5464e52b296b79293317a44a8c49a472731d96544ad997554e5258dca444ca720d2b5449b495315b9314fc730ff33112c765865ca63613244b2d2544c44a0d46b11579c854e6eaba9f39b8ac64e4228ebb90bacc54db4dc68e2725c55fa3cc5414970a3145f28ebf2f2cbbd8a9a477f0b598a9e91ce56351e7e53d332d34758ece58c53997331964ecfca6a632731e5711) (br 141 (k 8 16 0x1129f91f60cd4b8a8e60c945489f20c79589021224cd71aad353222446aa66a5ecc498898a7d3f48d624c8814d499aaa8f592660cb93abf3147c754fe9a263716557a4951f4ce6b39286b6a4ab8961aa8288db311ec93c8c4ca9b3fc685f53f3d5454b13d8ba4e8f955b3907312aa4c543b38cebdaa641d34beae33fba89f14e7b1445f20ca1a7b2307b48eaa8fd365a4f55f2873f27f1f9cca43047b48c51aae639425adc45756a63dfd3e0a92e4ab47d1ac89426d14ea328632e62c74cc4f98a53ad67247c9ba3e5a98eabcf535a3c4444a52d7) (br 153 (k 5 9 0x15712b98b2ca30a353d9657a243f88b5f95e51b044e5972309fcad4748d96564a0a658292cb4d7) (br 156 (k 7 18 0x1234fc453148fcd428e9a8d1462a87b16e57a25234093f28d2365ca42567f9f959535295193744ca74ac9f57a6457996638499333f256a7aba23e6b57547a6c4525368137134fd1f94ade9b972b749446a8c51a4a42b1c358facb4483187e35906498a64f9fc41916b755caf1025ea8cbcb2d824f45fa8489b1462cdd552aacb918ab32d2b15695a6432ea6ba9759b98f1110251b12a68ca55af66327) (k 8 17 0x812ad29494d7262993044dc65aaab195e9f2451298943494f609fabac7415353560a8c146b114744e1682a694353652534a3585434954120662c7137a6902a094d9a94117240cd58224547256a3b04a147e4a6b8d736a4632d692d263d841d69ac4aca9a9aea9264a30a6a64bd558ca6b8a322502c12d3259895148c9aa466bd5c48d31aa8a8aeb315eec68bd365218f2b2d2bad1cb4a0ca30b9a0a6ea39b45593a9b9465cb052388c9c9aa864d58292927a3a2251ceaaa9af4b12b4d622aa953a8a7a4dc51b1e6248d115365232d355355750ca6840dc686b1ca65b3f))))))
(br 137
(br 114
(k 7 18 0xa2ad3355349913211755a72a92449930c549234d3d83e879538a14c9358ba4aab1224a932cb30d824951b47d274e52e1369945d2518254b0e4667c44b912e2874d4caee40a466788baf244d3448a5c40c552354856a5d694552333d6225d691b5235cca430d820972a5575b05d55996c148cc38892325d15224a946892b049d25d234c9714d5235e91548e531908f1ed4e5f98e678bf61916c9)
(br 144
(br 106 (k 5 8 0x9b2e56253abc24ab1a3c6c29e37291434ad5733) (br 103 (k 5 8 0xb78ab4ac9b9398e51c444c97a0de5ac9cc78897339) (br 138 (k 7 11 0x14b132ab98292a734709965ac22c64a2a67365196608cb3057b2304fac5962f582464a1306c37d08131d62558b152d825084fac44fa659627c63a974792899c64c531e73411321976109d58d965d1969928eae5089998ecb28c48eda5498aa3a867329) (br 145 (k 6 13 0x30d6f51cbf97eb7a7a3168f4b0b12562c93ec530d4788a8624cc35b982af28e4e67a2de5215e935f8bd1328bb14a096a8bca44fa733d65c9c17288ca56f113654e89cca5262454e20c9127d62a3) (br 96 (k 8 15 0x2551713a8b8c555a2c4e94ea8a7aa312a9cb0c26661d567214d729685cb153347e82c4a0417240cce6a53df429d512066a4d58b710a9285266183aaa4b75397729e7a4e63e2a47d2051729254a2ccb62c44b494214593a969eb151f2c6aa96351d554f66f33a093dc489d29d11be89ea22c5b8a644d5715596e22ca927d4e28e45c9ca346c9aa8295ccc5a53e95cf596b1196559425051715665d1d4e14e4a913779e9474ac9f0fe998894fa56cb58a3ebd) (k 8 17 0x14326427c714ad6246932cb15250932a0ce48ba824cc9446cb95b9424d88326cbfb1d4624d4e18f4f1fd9f57c8dc7d86126b92a4b1145562dc94acaa91d4548ae45a65412845bac525095db5655755227d423153231c9f19d2311b48b9252991d4b14945493248c4446d25446be2aca3bf8ccafe4ac6d274ce3e55d33a7ddf7a0998da4a5baacc31623f94ea31969ca4a4a4c788da75e1435c94e990e2949331b2aaa0a3339117589332518711099624aaa6b3994a828c9255897d4a62369d088da4a5baac3f94e8fa66a328e5bd9f47e72c3222928ce2ad1655d8b2853a47d55cc94747ec696da7269710a92a724ca82264628b2409325cc445b8a792a22b14b85ccd499444da444f785))))))
(br 138 (k 8 20 0x2774d0992b522baaa22656259ec251da12b561a6ca5393042396222c9b2c51e2cb2414fb8aa271244b0961b8889489032954851c654251492ca494d444a59692d254158939273495c43ea724893e1d8a2d8d058226c2936f2528fa92a92fd46a715e53a2592bd0aba4eb1af5254b6e2c8848aa454a8652c0893ac692a5b711025e953295894d19692ca6d2152b15f4bd0bd588ad5355329a88a6d1d3b1251dc812f5625355329a48a154491c667214245a9c9512529d692d55e9b11e9f2969389b57adc9995ec364849e9a64c6497a773960cac2b45aa6661aa652a0892987712a4bd18a56ca42b55531653492e24097a5569341588b717a97d04b523e47d2f2fe827505ba4f414cceaa30a230a8226d42c31712054656ac4948c63a91b4bd462556e9364b1ccf) (br 141 (br 106 (k 3 6 0x24a998c250ca4c1) (br 96 (k 7 13 0x58a971114e5fb2427d4e589862a55d4cc7d30e2217b54c7c5493ac3ccc4b53ec59c83aa9cc92a489274b115622d334f962c58ccd426735538a3a3e4ecd6220c24493b3526632951339a9324cc990fa4caacb7116a732cc3888a74cd116493d4ce732b09aa7b395393a58851a9c53ac632bd) (br 166 (k 7 14 0x2c44ae665a99292863de4b54945166a6396b335092b31ca92f563295c494d846192b2c64a2c35f55d2f99d4451c64592a8cccc59a863a66a8a444d52bbca66a194ce4516569aa92285615465228a30d1c5ed45624aca931d8b190629636b28ebecccc39a935aeaa60db354a95f129afb1e2d4c322d8a6d9585797e932c58e4cd5d0af53cac54b14f711) (k 8 14 0x9aca457e6b330ee4593ea70919ab149a9335d2528c98d5ce2264cac4a54ebd0b932462a67394666a6395f9589ace54728e9998b1913e4a98e5e8b1a495f4be57291355492a5fd5f27e5711ad93531d2b0958d6c529d5661d6f269725627ca132d2e0de5f93e4ac8b2f52f5b53853cd4c78f81ec8f54ca4ad98f1122222e5319629b41735b889322a49d314998c8ada9d1f5e8446675b47d93851199aaba958b8c649aa7b474e430cb54cd8e4ce6a57cafb0d2f958b74cd7b29ad8b8ce4a94670a89)))) (br 153 (k 7 18 0x11fb4aacaf20c55886a314fb4b2c2ac990a12449936a4e228fa522bca3589934d095aac8331ca34bd6c2acc70c5276228cb2d2e5f1114a51955865cd4b1c5d2b49820d56519735b4e9ec409626394626b294951965a248881ec9155a9b39504c9192959a8af5e9113262e0c52c55649a7c9753d5f126af95b049592f13760c5c95d05920c1b08c9a1864b065f358c8a6d2465c5ca19973594cb4d5) (br 156 (k 6 12 0x2528fa973527b2b1862d5255ca3226a8947d3d64b1ccf1112e445b0440aa499628316b665cd65208b25d41495573526a88b1e3e12b4c8de2ad6a5cc45352f44c96a95936c967c9cd5) (k 8 18 0x4d53d33cb79aa32d2f3562e45d5e55d6129b17a588ba8d4ba9853ec665a974d50cd59a8162c3a1d6ca1996b0da455d634d6399f2918e6788ba9a91ac53518f2914b5358f1f33d93411174d68252d8a8fb040c98ba76be982b1a8851997174d48b986c71ee5319044d1d178ca5a9a8536a319a09432862222e22e8eb7b2d829185253751d515065653d419a856aacbf06b4f95a95b2e2e0978b96ab92a56963c452d0c72a5624c947514c788a8319629354b4a4b24c59e97953c58912bd14944ab64bae2c70a6ab55e26d7e558abab855946971ec3255e51c8e2228c7b2fcab64e5e15f498af7f246b4dc4a6ad35565c5c1ed4f8894d48d6e65ac3359483c9725498f11324bd26b298f8515351445aca5420554fd1d2b4cc4425717264b588ae488cbc4db259f27)))))))
(br 101
(br 106
(k 6 10 0x1238bca6363f93199ac48b94e2c9ae559231533335d6207f5894e6baa5332116e5594e32962409526bc442557688912b9)
(br 107 (k 4 5 0x2ed294443051b5eac48d97717) (br 111 (k 6 14 0x4cca3a6694c8c13f91a6695986a913eb96289f5384fc8d63110525595550290aa4ad5058a4497212b94c8d412d32144563171291e55958a3248d1315) (br 114 (k 7 14 0x2053194aa45598a46d695b95a266a1d34a1a6636cfc9746d32156994093308d2ae664ccfe23523311890de66313333f9227b25d52264bb2b499aa51b50d831108925e52b9143a094354d3194a6a53d2f95898ccc4c666a926ea1b0450d8298d4c2b4a930d824bc6e231911948aa29c8e298a825058249ca93048bc6e2315) (br 139 (k 8 17 0x544c512727175b895aa892b9886f09fa49529318b9391a6289f4ad525ec8d632917b31652a8d044eb122653e929255dc8456493af66231682c113a25d312d6362d58a5385cb15432c49494e1225f982932c56f29eff1b4f8931271b126918b58db14a723691ac55a48c27eb6638bf94aa3432fa25d6a4c9235c96260c6d762ed5b2b697a6260c6e5649c4dd2328d3e56c6c91aec18ab3af291b89774b09797a9e4f98e5d88f93cae2a046258e6bb13a5dc9d150b931e362e51e153bbb3f1b33f274fcae6648d1b50d25091963293153da18932c46b8d94e9f4cc99a868d92e9189f2553225c7b505235c96260aee4311) (br 141 (k 8 17 0x292a931cbd024d61bc93f4ae67292f5529154471054a5663de462ccd2594cc431e324a52f95aa24fc94dfd6f26692a7e92233334952f98ac45e8bd6244fd7a95d66329885494da4a571958b041953dae94e2354799828f3f488a756ad441b0c51c3798739a4ccc9993a51d635d0a3c3853963875aa66aed4d5216a99304a4abab116a99972a913a58a0499e3c2d5177f09e95133549735f1728f093538870dc974fe669f958c6946a2a9c57cab60a9a9fccc62962c39a8978bca679f4ad4326cc39f97c24646511766d25e13a53b0e7e972fac19086118a499523cad46f04b21e666293a810deb922ab12664cd624ed7436a2a4ba2d8f11) (br 140 (k 7 15 0x50c496873f1379999fa8a8f2b31c5ba4ab5a8e24263d0529999254ce5613abd2b44acb0d6589099a78c2539877104326cb15c57a13eb126e42a4d053a94d549393999897c792a4cd3e2aa9cdc58909119cbd27d63415664295a3c2c642368b154b164715) (br 138 (k 8 14 0x88aec586520991c56145c84a958982292a5aa52b88db44f98222d62369334fc9754b1430e524cd4b889570b1982a9316665dcdd3d90e244ad494ce8e152a48b1514ab4cd1c5957162563231632f908a4a5e92c8682a6848d3ba4af22c298d2666a931cb0a5f3f0a9d3d335e6c2ceb1297c8652246999334fc849bcacc708f959e4919232b52b5a856ac7494852b99aa451d3154d3f5493e638a4a42a8b153195ac6222fb211331153490d042ad492e9492ae8e524a991af58327) (k 7 15 0x19ca318aa1aec5b54f9490f332565db0a9e8a7cf6873f08f5492a4f946458a92e58e3044fd32308fa9f266309325aaa4126a95a99c3291e8b1512d53f54972c76289922d230a36092e91ccd3a14591a974f26a90ccca7a66a998e2736590ad6521825cc852b0862c8f29a98250d7294a7c3598aa187598b1d7627f434ad330792653e4592b51d52c11295492990c8d6327)))))))))
(br 97
(br 103 (k 5 10 0x46451c84e54e4df246729bf11063d0ca32ed534ad2390a2ea1) (br 111 (k 6 10 0x95ac51f12b4fd3ba6ab294862cac952a52191c64918255525b96b1f152c59588aa472b58c4422228646b12a491c665648c6d4555b17) (br 114 (k 7 11 0x99324c12d697a3e2a56b5f8ad1329b152bfa191f1ac8fab44c9529b08b1ec9b54afe4711063c7d2f152bf88c6c50d1b0f638ccc3d9368d89b9192e99324c188c64609371bc9b2fd1f8d862cdd1f2fe4715) (br 138 (br 141 (k 7 17 0x94a8e88cfc989764daf4192888f65f4dc5c17b1c54862c467e5e81acc62f3714e29cc718e2f9784a9dd2f29c9e25288a84889427d4c5550a9508faaaa628ccbc2326797e7cbe17f1e0c71794f2f1114bd4223a623e97efe0ad19e52a92f4b72645694ec92c4c1af8ad284b1314a7578c930464a3260d551f2b1499489cb14a788875649494449d316a64462e2a4a15eafc888b1638c14e57a46547446571f) (k 8 14 0x27654a728ca22c7272bd0bb88a829dc8463953156c788888b1e7228aa998f4b58e5f2b22260a32aa9422b58a8f85a952b10c52851f54c445496ec12226d0c54592e57a042a4a194a3295958a13144aa3c9f91e97a6c54a9c5492f62a334f22250afe42142909471924ab12a429d1f23e32c15ec8c09997cad23949513168298a425ecc52ec8f95e2648f4b97663cac54a5664977338892357d512520c797a6e232b9291f4ad5f5458317)) (k 8 17 0xbba7f2b2ecc112952e8e2d73726f675254329e724f54727e47b3eb6a9f299597723183171925d8c2499024e98213197cdd4314eaf18a4eafca3a722d4a3d1899a74a7314a2b7cfcbda3e518973055157539b7b1335548c524c9d2557b13a62d5c62ad44e94ec1106569369795e4794ec92c44e98258a042c4c51b6ae8fa662c56aa9958c118a53962ad25658964588af9599c5454e45962c92ee2e29c284c5959359c94f3f26e2bcf6bb2569bac65dac49c94e5dacf2314ec19088f0a6a6255c7d4237aec9fa744bac58f1b)))))
(br 93
(br 106 (k 6 10 0x8b8eec91238bca4cf111a1a526b8b12e4cf918a8b042351f4aae4992c4d799c8424b214d9ae484bf35d8223ea19829f28646a3e955c88ba44494cc54652989b5931b) (br 107 (k 5 10 0x27f1b49c29e3f2b237171829c96e2c4264a749632485459cb055b8daf4cf) (br 103 (k 5 10 0x39458ab5231314a64e90a72a308ba6c4f916bf14750e62a8a6b2b939279c9cb11) (br 136 (br 114 (k 5 8 0x47c9b2fc50c7b39a4b371329d4a417f5d5ae8a8b937ab98f1b) (br 145 (k 6 12 0x2851f3151b29e4a46ba1c9c5ee7e287178d8b918a9d93a7c49e6ea789b93e9b49d4f50827d1b4ca525ca2f3717e538c14f9734f6293929f2951e872128e9484e92aa147c5098236b162b2b) (br 141 (k 8 15 0x39946a72873311f999369b95b5385a99f62c19a1e66bf35e999228ac7caba2a369729b11f2fce63188f98c7399a9e7e9f266488998e649afca1266a9a92a726d3e8b0a717250ad453a4442aee9acccbe4cc934589e18a2e4c14accc398932ad16911151b4974aad63e265634cca713736937999268b5785f4dc8fa542996ab93149996a5c9dc51d5f4fd1f31862a14632dd353988fd4d632d486a706d2873f454e61da6d3f2b14b26651a4e57afeb62c651d6d3654450db53526c49b166e27c9b0f64a982bfa182d4913b94e4da7e5717132488a2ad4a12f845a6491289170b98f8ee9f4b85c9333f3d826542c52dd832123e9b87e4f97e2fc5fd0c9318d6a3792b27cb1b1698a7e8ac7c43afe660f6bf4ae2ec7) (k 8 14 0x5967e1625c9329728e66368c5645411732b2dd831f092ae5828f8974c58e0b95f5535fa3e9bb06421ecc18b89f1223da5490a2e12aab3153f7d26c1429f2555625662274af5309f9299947d21286299369f4c89f5a84f9dc9b8bae48fabea793e144bebb8f6324b1989439fb1c5098a316b62b5575ae673795c9c90828e6ebf8b89f274c713e4cc73358734cd4e27d371795862c5d214fc5acb75593a2d4ad19cb763cae3f15)))) (k 8 17 0xad30498c6c236bd5195a14e4e8a720d378d91b4e666939398faf429d7b4909cc8c93508bd47d2298cace54c8929ca5704fce646729cc9897e489194a542285364c52993aa31b27645c9f8da4648c9f9ca8c8f89b20d1f8d91f91848c8d1f539cab7648519195ec8c51d599da57252de42465312552112b4145c1cd3e49e2ec93949991f41a362851f91899d1d2345e564ed3326ea3aa31b3944653a9ba372345d4ebd609314851727ce5136a313e8fa4272adcc109b47e2e47d8e72ab56315)))))
(br 145 (k 8 18 0x139464950c92c54e5faa494c5c486d6192af8baba3156d4654e5bc44e507d5397e64a62d50b154899afd3d26cb129e2e1829d272a72c45fa9f3390a3e22264afd1f15511c8fa4aa6a796a53cb5a9f3f5396ea901cd923a962a712250afe3227294a9d522a4c15b93f93af420c91538aaa9d6e25e88d05335f92f4469f2104fc4521b68624752b54f1123688ca52154888afd4f93c5e2a4fd53233214d44797f176f9434c43268727454a193f2102857e5896ac927cad93c44df679aaa3) (br 81 (k 8 17 0x1314fc7b56cbf25c4fc3acf5522624bb24ad8ba42a70b75f92e59d7756d311524aa5d4f2904e67e56aa6b1aa48b4854e2a49f485831f0a754a426395a4f982b10a1465829d0b3a6eaf8c9265292776b0fb954ce7ea72ac09b9fb248d2654e4fe665aafd522b2a6a4b190a15454ec914e47a3e9da6e99a4b3126e5fd242fe67295e92f4449bccd25638ad31c2a2bd2549b25eafab6a95ed9215b5ed9288aa4c1488b156a9c1d457a4e93649822b622bf1524daa2326226085faa49b54663378bc5427f214463e53a528bb5cd5) (br 153 (k 8 23 0x971fcc78ac44a49473051f9598e2fd470971ac8310a58a9d3e4c45c8d653a5cadb678721d9f8f88b25c8747820d8a498be8b2555f2b010f5b1cd635391f4595e9f2a58229d2e13e549ec952be9b350af50afb212721ed5e1ec97b196ac788c6c50c7b0afa4ab655c779bb1422caf6d53725d8a8f11f4592e63ab495182b988898c46332709bab6a1d8c93877254b92f91b22c9753b1e3f92762c8727d1e2e48f57a3f2b88c5c0735390647a5e366c11ed7f118db9458a2a53b7c37d1f95a6288b54d7) (br 73 (k 8 17 0x4b4d733c2bc8f305318ac5c22b171722e56aa923e950be3f95e8b889ae1171135d9f2716ec723267b94244c73948f906534be3951e579b40a242c7c4f2bc9595a2e54d6c549cac114e57a5cbcaba8b8ce14e99244a1394da2645aa2f2929ce53d8af10c5bad853a7ca917e539629ec5ce531e629b8885b97e53a7c5797f17132588e2264712d95ea9394479423896e8c8fa3264ac70a154a4a4a848c44a93062e639caab8ac6cdf) (br 69 (k 8 19 0x23e444bd5362a6f99f27394d50994d95d2bca7132aea6e22729ae6a9bf1b0c1ab68fc464e8b9be679ae2564d95290a9cb50a76092e832565e9071512b88c5cd7354df8dd8c5ccc18c625ea747c8355c444dc5ce535cd537e362624ae9a23f2b8aa2f1b35cdf354cfb19cc31453e225ea9b1545e4e53888c9e3e6b9be7299e6a8a3b24a3a62b1162ab5345389b92ca490855ab773466d62fd32314b15a8a7276ba51d5bc3c4453936ad8735fc5ce535c26d6298982d537e37532a618e2254e2e6a9ae729be23ca9c7c29cc71b11b88a4317394df354cf35d56262535564ad494fe2b1b45ce535cd533ce74b1ae6a9ca17e31ce58fa6f1535cd537e373b) (br 141 (k 8 20 0x2bb4d1cb313044d91e2acaf13ea79597a72c54445363b91e14eab959cb1735cd50c731454a9e6215ea7368af60892aac55a9c5e8ce630a9bcad69291e5f94eaf31e2a2bcab04ae229b5798f5b2224a51110d36a714ebf8b86319caf6a8af13dae72d4c0da9925c62aac4e9cb171452ad8ab588836aadae6ad0c2a54e1323896e5fdcd439f89f4fd2e13e54a9cb1988a760859d4eb99639bd24264c15596e2dcab53a4b2b14e5f96f3f8a8122c92c5114c90aa74dc53aacbf50e2e2dcbf17e97aad457282c4b932536a71829d225aa4fcd5305ae7311e5f9110c988a6d4e6b9aa15c1674fc4536a751c8f2fce51172b915ad8972bd4e7298cd513ad7b182d435c5e22c5396867b0971337927ce52ad4e136a7b584d97f29928ab5745152127ce54da9e222249d2adaa6ba0cdf) (k 6 18 0x63c552d464cf35c928505153f98e830dc630a9906998a94d250feb5889ae4d4d767c9c67a7a18f112a456cc4c11ce2a96c5c8a96253b7c909bed522e8c99ee5)))))))))))))
(br 114
(br 109
(br 112 (k 6 11 0x2ccaf2ad1f2f504b7495451455dcaf5994e4092313647acd6e5353b56a4b1f12f314c32de8a4292f5aedf17) (br 107 (k 4 8 0x11910a2cd971f33cc114f27e868c99f1b48cd5) (br 140 (k 8 19 0x44982aaa2b2f2b29293d1836d53c690b3608d248972495435916655972495437197af4285595c49b2e57b2312e5091a236b2a7a8a5162e28465cf4a94554552d048d8c79ca3e2a2a5a7ea0cdd7731d6192846d824bd769e2368fa874fbe863a4aa1ba8a9ac33331d41496da2ba4fccc37153b19fd6d5492218a8b9968d2b43d95a25cd24fd1f4dc60dcd1b46a8411eb32ae668d92e30d419ba468a46c59a96a192e9faa68dd154f96c44656d2a0ab2266bd98f63ae888c94a5baafa4bd1f48d1b57533aa89198f1b9e95d27e8dc97029683ab04a52833fa7888da4a0cfe8b29) (br 145 (k 7 14 0xad17b255042a5335689d5ccab31d2926661cdd362ac949869b26661ab5671118a30d5d5056f23e8623d2f59c6c5bcab31cb950d36b3c5c5fd6f8bcac928b95b5954a682bb8bd2957d5054225644d4c4e91e33df5374685b97283286771f0a192972d5) (k 8 16 0x4e52b1c47b21463aa6a2c44a297a63c949896652c6c8db3c29cb397a7616ea5dcc4796ea58e7631314a683338b92f4ae2a27ca093ec525e47a5659adca98d99e52d3f4ec25ca5a0ace59c6c99ac653c5d1533ebe4bd334a450666b1c5ccfaa9aaab1458d854c464a9593b8a9aa6783c95226d3ba2acb114ac62a871b222629365894acf355423051523c2368a9a4594e6229db14d513988a2a959aa9b2a55633d1f94cdc454a527cb9a9e9bcbe369593b92a3e679332cc1ecb35095646d372b49b4baa414255ccd3b4ded2790a7c6ccf287373cde5398891b4eccf47e532d)))))
(br 112
(br 140 (br 95 (k 7 14 0x50d6122e8fac2c14943435791a3a55e8e55e2e55d6e2dd5a182754f67217b2345cb792ac28f28a598bd4b56e5688524caf60aac4d6a62d74154d6e25d354c58618341a3945122a2d253313661ac7570a138a4a42af6471b) (k 8 17 0x2aec150c48eae2668b255849d46c25e919bc8d24d1e23d32a131497ab4499174be3e96849a86bea3c47d843d94a4ba74af9779aad6a3a471b4d84b98291c6c1fd0a8f92e9d62adcd110e1268f2756ea708f5094e123ab8fe4889b99a14934b4bd5baac378c543926558ad1369d2ac5593ac55b9a2af044a369ca4c46c951e56a5e3187d08ed853aa98d25868a4d6362728f14b1b1fc7c4a9564e51b49491328913e8710b655d2465272954e95a9323a52cb41d4a72acfa52af223e979c53abd5b9a2b31322b4fe48895314af304ad23e73a28a58b38fac293adc5795a42ce52f2653a12a992ccc12b55615b2f1bd4f0979aa5f1f8d9a2c3)) (k 8 17 0x10e4c8a15f98a6097a569594e4995794e2b58656d315bd145d9422c4ad2dc952aca12ecde55d9f514589524d92a56add1e525314e4aba8a5367a4e58ac6d045b95a349529cc5c4e4a9a0987355f8af95751587415363f1b182979125098a92855b149ca628bab648d31559824cd52bf0499567b5fa9e9792e4391eb308f1bcbf9284d98d26d7e932152a5252d62adc2253623d665098a314a1a2aee371d029d7e61a245fa54c5608ab26262b0c5095662aee3615659dbc4ed7f610bb55b0c61939a39771b92c4c568a129cf62863a49556152348f3255bb54d1))
(br 104
(k 8 19 0x253114fb0c1acb34fc952b1254f98e46d1332d299694a95a3412931e86959672591adc5b89125485182429d4579155cc3aacd9696ade52182634a44d4754b65263ade2224660a0c732eca72751b31c1ccb946d06b72bc419bd320e61fd3a63a3638acd231524d9768db0410a2bd5d1132d2d9492f53e3663add1a44435a642dd135991360a344294e609295b56e57842c44ad4a4b744d66834f8cb3048badc4bccb949439ba361cc5746d6e830471646b196b7419bd4b1905396649b1e4a95a849ba8658a56d7)
(br 107
(k 7 15 0x4c4d519e458e623258a6b2f4e4c133d264dcac6ad0c679292e5563d916399062776320d3627cd554e871b17213e55c6d4e46cfa67acc56850e832f15350a8e93a5644a4e3228481232a588849911b4c644bc938c912c14c8b35c85391b378a12b5694ca23192e5566ab2c15a5c9aabb2565c9aaab4ca6323)
(br 106
(k 7 19 0x2fc6904e93693a857e795596254850ceca5849d5150d2e92284d252cf2ab2a689a67370f289cb455aa5962ac27492cdd56bf2de46679771116e4953391a5eb9055c457e4457667b042ad4e9784c5768da26a72663a12abb48c5fa8622c9)
(br 103 (k 8 19 0x11317689a373788a6260aac266a7a4b3720c4b626ab24cbb88899c44a98b982a12535508361a561432753661c4637192528ea4a0a94dc44939531d8d89b2951713788a851d224b293652a3aa92229da3a8bb26264451d4a46322519232c95d986bf1434ac99cdcbf1565fa6ec1466364441bc9988a633745c1695592e994e4a988cb62612d4ca8298aac88aa4bf13244a3b1961b14236a1a572f162b76485f87d1ec8f55ccc2b69bac27b26c719990a52a8424e660f7330ea1caf2ada2d2a5094ac90a99993328525969064cc8b64ac41ec9b46ca5509656359258d0cbb152b4a5a5899292c4c548e241b0e221134ad7e55aa444666958b15bb2652b3) (br 100 (k 8 17 0x12347461a5625655c651560a37172464c45d1c5865d92345cb3508c76053112a9bd151d0c7ae945a0a3a0e43e88a7522d2927e6199acc99d0c1856696a6b1b11d1f50a46d6e4a4852748dadd2a38b0ca298e2828bd14c7476462daee33110ab84fd5d571748c4c62e538a1559671d5f83d95729475862fc94956c38a8c313abf45c8f0bb2ac8bcc5615fa544c4639c4c15fa9c2acbb30cf6608e248c9f15694b0d66126bf2ed1e135291d49d4752a0e2bf53c6423c4286f2a51eab2624b9ec25cab2752647a2c99916b35f9175da862228418e9327cab4cd7e61cc4988ab30e22a38bf18626c466b19454449429a8bf54c76364cc4c48d178c88ec6e26b9) (br 136 (br 88 (k 5 11 0x4de76a1a46c331ca116609b2666e968af91b1462ab5865dc4c09b6198ec52b646509771f) (br 94 (k 8 14 0x592844a47b1e49d8c8e2c312d1229487d54aac264792a65a2a543a08b39ba864a25f2524f414dc71a4892a6e97a2ea18f8970729493a911223a9523cb049f85723d2e9905524492a3a6da883d9e4592cc974ea842ac9748952125476f2c69b4bc9e49d509345084d0e4da09a1c93aa19f8de468a1599c431a4d12e25c720e4b35104d924193d9664ba75421d4998ff3f304975499632cb059a6e91d26261e43d92e8a83dc4d6691a8569564812a529928b344c5f25d1b0b7a2c8ca91443e8391352927522590fa79089a369196eb34e89d5447552861a2ea548c7b549c42ad2346c9a128725984ba4c9f2acb3bc88f4ea8632bf) (br 97 (br 95 (k 8 16 0x2a4b49659731047d22a92894aad152c514a4752d4a9292551a3e8a54a517151274cb5598a11b5b9448d94d149498b2d47523190ab45e320a29dcdcab12a8d548a9464851f454a324aa36532512224579628370ae55a6e7f1252d2528b917a292a22ead9698a918c84a4ab5985698b19288f6195194ba464a691253488d2ca2e8c9190c634ade2e91952a74528c54951928a77372328bc6d527102dc7b9489b1922f1f49666274652acfe0e256c4c28a2e94c7c135568b859a93454952d94c6522790328e331548a928696af3139285864aa962848a5c54c8d152963e81) (k 8 20 0x94c64464fe5395e7b04b94463549c4152468faab4a632c109986f4bcafa5aae4a8f889982ab1c66226ea1c9682133259689d1c44d252319567f46c26aa212a29d2746acca54c6528b84acc4b355ccc11aab15643975664a83f89e978deab1cc953d94a4b87b294972688745ce209e3f8612765e8faccca91039135794a5225289ba952a1567f1ac9346b0406b55a8641964f6528bcaad824b883234ab4aa6632cb01a4fe9155828a2ea4a44244a28baa49fa644892d3f9024bd32ab65ab491889c8d322652e44c89a5d1548d561063da464ba1c696544692f7145c2ac26d567f3d8ad2ae4616c7f2452e998c82751b2890e4cc644d91919c9526d964549f48d3253caf27e26ab2328987b1c440a369948a5d52c5)) (k 8 17 0x8d8529571b2a57f1915b2ac9b99894cce8624b33938a0a46362ac5946d820ab998d31908f53c69a2a5b1b1238ccc47162acc2868ec8e32bb13525d1d1824a4a98dafd669d848afca99188cc8d771f26611abf48a829682db8b35a864752d988832ac8f5988d0288f2828ecc4b3d2846a3b312cca7330831bcab999fca0a4e50e4a8b84688ab31b47b56c62a533112d5b4c25153594aa21c53aa518a7518a989466653ca9b0b454d636918c92d4cd4311a41883528ab1e4da50d1b4bc653225c54c54a515345d412668ac2859d16fa516ea4cd4bb6aba8e9332451d54c663ecb)))) (k 8 20 0x44c0a28cac150e4b414b62e53c307179347ca592e55cac476977356c4bd1f50657531894bd39508a138922c8945a08a9aad4560ccc639724ed0cc29539fabe29d5627e52a842d8e35123aa9956c18bc4d158c91744d374b42442a512c18ba2b1994b2c8d88ea37135c9150ab02f16c9d9c8a51ec9d38a4aa124aa98ba2b1965865a669192589a371722e8dc6652bf0af156b90c126e56305254b57e5395a62c64bb2331f2529292d9889113998ccc998de558ab5295350c934ba6455a864ba62b98cb2e2eb72c44942624baac24a4b2965c651b2b62e62851e6f1d4d51b09ba5a8cc759659ca52312394ab62607925cab6585592f1d4d52950cc589a2b192b5234c811b25466528ea6e55c8c89a8212e1c51a32957198bb2d8218256a531324a8fc5d62c3)))))))))
(br 111
(br 112
(br 104 (k 5 10 0x579365fd4ca390eb0a4e15a9549aca1ed6a3f962ab) (br 103 (k 6 13 0x2aaaf36c26d4a5b8fa40889a6d5248d1247b24929a69aa6698a8e978934be2628234a4cab919b2ad3541b275aa844936af24cd9569b6b3) (k 8 19 0x2a4c95ea6a90c751316e91a5e126a1126952a649cc62226b25098cd4bd52526952b63a24da648d2f262a4c7424d2a24e631134cc26a91d44cd3354d61025fadc909bc870d2468ad8ea4cd53a898c8d2f13116f49598a4acca932d7a1665eadc87b38b795c74d3246d544c7c2cd452a67a23cab4a92f5de624c5355242c3235353195a6b47157338e9235bd1f2469796f374ce266991d51d236aa9c27697a6ab32a66e244ad24d1e1cc8f2b63a559a66aac4a9a5e083558b19baa7311535696658cf6466a953898951f4c988b649d8a72ce5e53c6d12e25d5b375342be6eb350c4aaeaa1cc4569375994e55cbc54a8a64cce3a5353f4c4b31d44770ad2a54a6d14a5959b25e5313264a2c4b71945999258996732668ea22812676126e98a3e2644da6db)))
(br 104
(br 109 (k 0 0 0x0) (br 85 (k 8 17 0x14152c91873564b9b3a9cd336416a9ac9d15474d9a08b54d64669b2c246792e57a2bca14ca224563a6cafc88a8e4c4af2f49aafcd9aa911204d913254a726ccfcb6da49dd6c0f3754d6f22c6d2549b331a0939445410b19c8d22c5325cdb5351355c9526cc744beaa9a9b3319193169cac2656d9188ad054b14f2398d0ca095f51e46698af4ec9a88b3aac4508bf57a76990b53a85a9a9a71198cf41ac8329cbf0a72fd2b57e72349526c9a6a10b14f672a8d0e462f5410a153ac4d9988bd282b18ac9424e9934e62d717a2a651a866ccfd852736956cae93653cc69617a8e9b57e0ea9e8b55893f58d5910e6a58e573905facb1234ad229d72554aa9d5335127a98b0a1d51d29d6b1136646256a9c8d3169869cc5af1f) (k 7 16 0x2048f936b534cbf0a9cac6594e592b54b508a326d6a69ac4588a707744d1f33896932dd6a19d2b2b42cad5425fb1c889b2469962c4a7235a647cd94457e5aae44191f4457e50a642e4934194e44c9b31d6a0d665b1cb5246732e56269a7cd70a3509a66b8a322c9f2d4659b32352cd32fc5a9424fb5ea632d4329cd90a34292a555694c922bf0952457e6cd2c791b28d34d72bd)))
(br 108
(k 8 22 0x2844a45054f91a2f1964a3a8888cb251d6188ea53195e88c95b1d4466216f1930d119584657b1d45c47e4644a2ac99291722eb730e26bf051af63a155515258eaf446885155564f89f2cd2aba823d5646a1563118c8b145cbf28626b90bf28481295862fc9927ca588b1409fa38ce43c8c46559a3ae289a4b1747586cb040b2c852949523aad5591a286358faad649174c52546542db041936b98c88cca51d2e64664859a851d2e49b5f9b6d50b8c65555c95a559b664b3c14b26e6e3988d316531913f56c7b48c956e24a8aa52b8a22c552462a528aa268fa848952852994712257ad7)
(br 106
(k 7 16 0x1194fca44de526491d90cac26aa7225721564ae62b9166a11425aa9d62648b12cd3d4cd29908b312753967218c99f232328ba668ac4c5b5554c5624c63e1473256253912b99499ed330c58a762acd35992950b6cd7)
(br 137
(br 107 (k 4 9 0x9345c7d2dcc5324d346431d9315) (br 109 (k 8 17 0xa52a4a4a724495222f874fd62b31623a94aad29a97a82af87523e76a733c5169a4ce2e47a76a988d2c459c44a2d342a2a5234b1a6cbca0a4258a22a6a633b9b8888a22cc938ba7737afa849e8755398a26341282b15099f5529a8ea22174a09a475234b14566e4451db09411422bf3f2a34d5a66e9cc445f5415352e41c768a22e65a3ab14458f190a9328974451e1d4634458e67825e768b9ac90a2aa2a668ca6e8e93ba0a2e8f1f4cf568c733c478fa67ab53626e3f2673b144a2c5d1922f212cb1150b24d3) (k 8 19 0xc52fcb918a2e5631934c2fe3e4dc732654e132a75c8b54648b09722ce699514c7204918511a632b96285a541628b328d729726e9d85cc5c994f862ce64657c2d2653b45c8babf4b48e56a109e8fab327ca1429962a8ea1d4851b4a92858b190a96290263ad45cb4d6311131918a12e62245e42699191168c91ab934c27e2ea12228eb2d62126a09965ac7488c7d4e2e5352dca29733b4bc2ce3288919589731799891ae62abd121508c74763228a8cccd1f8884c48f91a83110992a6462a56b2146422f2388847c44992c6334562824d428f5f9a6c3024e9645937172dcc318f2f48d111d63e18e95987238a92312349936c7539150c753c8d1f1219193e97a324dac458a668fc4448936464914ac44a6d6299c5c58a3e5eb4d72c90b58897209b4f682ad09ba08f72f445925053569856b2646cf)))
(br 145 (k 8 18 0x44529959259b911599a6b10c915b29499a6bf111588bd31d9228a5eac62e1631145d6669864916325172dd111cd567f1325b843c4556a722431d9288a4cb3019516a9324fe49b0c61b4d7f1f16a5c85aac4b92a298b1cb4ad72b8ca726984892a50c656d4c4b923b2b54c988b2509722d52b8cac6229a92b16b190a2a22a0d1d5b12258a73332ab1f4a6322c529456562e494c664abd8b8b12fc2aca94a563194544a5194ed632b02bc648f498a94d4fe15c872231758c7d86cb2328f9666989721c952044ad5d94aa6a92228c962b317e2c56395895c7e2215a48925549664fca4948ea658c9a717485862cd17494c35bb14444c934e3ecf) (br 139 (br 109 (br 105 (k 3 4 0x2cd29314cf) (br 100 (k 6 9 0x9724ccf13b568a4ab68667a3c295421ac9731d1247cac2c52e52851d6d432949724a3290a5298e895099e9b) (k 8 17 0x9309d936b11d5114a70e9c96eb313f0b337abf639489bbe98ebb899d6d2ba2911081526825893f5265288d8e6e15195d15730a4d044f408a23494a58cde76252638b14466f632fb6d5169626e5172eb9a7b4152eaaa130e39a725b8494a55793958cdd4265a341f435d059632d1e32d364a93f196959363fa954227688d04a5cad85040a5341a4942ad4f456df41529cdbd99a0afb7312b2deccdcc50ab53da0da566678cb2e639ac6b34aebe284656153daa8999268f26c9fa7652a8461cf294911548cf5ba7250ace6eab18a2b4a9254c5349293a8c58888f2b4735152932cc7588911e51121423c712167eb12223e952b3254ad55895314889a442a2262a76a2ac5420a9514854966e2c4a94788528556b308f1968a4e46955b2d1b19))) (k 7 18 0x88ac4215551552558acc4693e58a24d3232444a959a4a4448ca4a934558647da6bf12b5894a47c50c574ae5232c658669b140a15a6db3749d41314b534e56314b58c95523a514b534c8fd0d62126b128d43a38a194747ad88ea4cb1998a8d16531914756d629d997614bf8fa2b2522269a5299a3e8acac2c4d38c9d57a24a94ac52b444948ea13349ca55222329589571961b2c18aa165b5ccf)) (k 7 18 0x12b25658c441571195afcd3314444d349849c468e444d3528a12e51934c4ac918ca92329724a92b194952e458c662269a6a46652bd55b2c2c6324658a16319094cae32c5888629261572b32c6b24e97115faaa315a6c317e69b2469b3c23255a8596d7))))))))
(br 112
(br 103
(br 108
(k 6 10 0x4d52114e599b6484db56cbc10f474a952242691664790e7b4bd5a25e6dab445aa4b330d4f11135a3a464388f087649ed6648d2f25e9544d5b1b12f4ac8f2a5665895ad5)
(br 105
(k 6 13 0x12d9b9374d6575726e9ac6c8ea6725095a9575496769a95e1379aa4a58ab5421629eab65a4750b2f354db)
(br 144 (br 151 (k 8 18 0xa9a4661966af1933f0971dc4ecdd364797e59aed1b17657a369f91b1fcaf2ecb15990661d944b646a1eacaa94a2b4c94ae7e59cb75da37a10af2ee86318b75992d62e466196932488accc3b2e5c45b0ecbaee30d23b396e2b47f9f91d4b8b3445768de3411755296de1774dd376f55cb35da378327657a225a45155519a98af2ed0661955c1de450d2330d572cd5e474c98d8ad324b355e7e232ad5dd6cc092d595255555a46491a22bf2cd7617753e93652db252dac0d5592595114ee3b33) (k 8 18 0x50c14ac94b4af88ccd63091dbd3330252c455e3fcdcaa8a4c46669723aa497e29622bb5ac58e8264aa688b0e5da6725192a4824ef254993652152d5268250c64cdd87acaa6325412ca6494588a93378e96d167379191161c1dcb35799215f414465737afc6c47666a1a56b5ab291a822cd3325e761332ed1bc1d0460cb1a0dc48d91d99ac7652cd6b28692a375f5655314f608bba18b38dc8c64a565d8c92ed3d4acacad29b216ca8ec44a0a5a6484f59d1d4bcee6f57236b5a5aab814aa4a8ab32b0d0e549d6052a62549b2ad292923a2b24b2986bb88aa62fea4b1a5259295c6c568ceb5976a499325a08abc9492ab4abdac754ac64c46773f)) (br 153 (k 8 14 0x4fd52c4a6b115c55322292c8c9fced41256a195a9286988d1c4d4812dc874197e5994149511214c1a384ca6ca12cd7610289164992d24da8ea0aa51956cbc2b4bb4ad472ced24ad4754cdc5da5625cc3d6d7f44e3aafaa655e462fcb315289ab42bd6ec91931d978adc64a919b4c54fabaeebb125bb94fabb252b9f91928a8ca6aa8c44bc94164b12d0d952d2a25498264d268e475411118e97789054e0545a0a8e88de44f54588a82c928f499b9ab1b) (br 141 (br 162 (k 7 14 0xa4a6ec913764dc4abaed632c31d4ac56589bf941193314a9996e589565319bada5b693652d6b1aaeaf898d966f8323a2e2b197664d049bd6561526cb7926e9a92526e92d646926579568891e5768ed443255acba7a58d1d4f52da794fababe4766e2a6bb3267f5b0b33b95362526265795650a25ec95651988895a82c322244567a358d53b284caeb594665b47) (br 171 (br 36 (k 6 11 0x5693625cda3b9029312e1586e278ce6315a5f8ad4d9ccad8e656e46474774989b2b4c640aec2a63a649ec4796e9595a294a1648ad5d9aab3) (k 8 19 0x5996e671425f9668caec164d5ac8d28cab4a1a332b09b9e5415f6f2504a1a4c74445661cd5a2b4d25095ec9192928ca628c9464c12a54a1934318c649ccadacc498c78328ea8d4c8e993231b88cacd8358d4348caf1a459a8746505254bd3726e64c8ede2a495c644a9425fb24a2194448c6a11450a6a9b42cd498ea56464b35d919568ad2ec69284af64891a8664a6f6f0978895e50e8c9292a512b285354da010d1d04a11e5193243a25f7756ca7c8d37b7873288a11450a6a8670795057dbc94223e931d1672b1828c96ebb2b234a32ad12a92a6ec91b84c356b247692474754acd22b4d58c8af524a49833d51d9252492aa4d5161465499eab65655b356cb812cb991123563264e345c6b2a4d44da2517e599aa24cce2c8b72a48f284bf1aab38e8891a492a6e6aaa4994655a232b324e5656c52a6b49495925b)) (k 8 22 0x2fcb33545b98a5f99c4798a59c74adb229ba266aab45068e8bb243556649a6f2b0ace04c9a0ac288a328ea924fe6a6a985214c54d4d5de9414f53558519524d5d295bcc89aaa5795654747549356a215f8323b9923a655b6ea4ac2dd5e42aca88a932f13d4952b326ee23cbf2b52f3f2f259581aca222ee9264c5c264c1546922645142949544795092f30d1d88d1cd5c6965354b195a8e9ab8118a9a9abbd2928ee959927a8edd450511aca928caf29e860d248526aa4a858f44479a39ab8dea864d0d3d44491a574f1139ecbc22519c699295cfc64cdc3271a47561575515651988d1cd5e188ba7b2b48d25222a8cd450a232f31a54623472a337357624fd1d1493271b172a2a7a1c91a4a9aabe97adcacaa227e60e3551a494945d4224a97e3497dd6cb473573e6d))) (k 7 14 0x51ca1ae6aa9dca936c6055526f7f29cabc955a5550645d372ce566dabc959066d83ad5c8336d2e8b26e419b61b69daa69acdd17579251fd176309758c9292e5a6de9e9249ba4a7f5689921511304ad29325a39111fd37496573f17e50858ab4bf448f230c888fe16e5e61a64794084096c409fcb20b61ba6ca12b4c610e3710e7f2fd16495111e566bb))))))
(br 106
(k 5 13 0xa4a5615661d252b8f9631d06196f1f9aa3a5fc6c8dcfc8dccd110ee42a225892b99a3ed3186d9)
(br 95
(br 105 (k 3 4 0xbb3445da3d1b) (br 144 (br 104 (k 3 4 0x177675dd27) (br 83 (k 6 11 0x48e2f3d3151f2665da8a9e8c588a3e8ea2602b608f6475962f5473d58c2254a3499245aee2e730e60c52b6228ccfd271831f458c94757aab) (br 93 (k 8 17 0x236874457712f1f10e8c88725e372f1679eade46e662631b4665f2349c2b566294b514aaf28c51acce609339ab49945949265391a4c925e32a24a58929973d47eae32cadb687d32cad48d4c5b553adaf24e52d12dabd4e7a24c6f8fe9c516a232753ad9454c5394bd2d4d63f9925e9ca22659454b63e4e511222b344e7b8b15a448fb7d408af126c110d2325c48c43a29b424d8297a2219249d4e4ab322d1e1f56d4d4b1aa3252b4a4a4aadb1462aba8ea6b7924a5669e49541a4a636524a6351da4932494b59c9933d8dc5ca9a4646d19978ae4650e55d6b4bc88a1e3ebba4eab) (k 8 14 0x4651147488d4c4d541a996791c6c4f535a6935aba72979393252b5e549193258895389849ab55758cb1ce49f95ec98b9391179cd152f2a6a2c44ea16ec94e52b446362ae9796f535149296e55d9697c5c55ea71323264953b1a563252b97c6d131f15a9ca8a224994ac919459796ea0ce5638d834b5b596374928b855563a15a33a56ab5153d8c8ab46e262571144c4be722d52f4b54195ac71b8f88caad1d9388909fa7a4949c8b265222655a2b4998ea72810892655a183492663a9cc6e2ec5)))) (br 136 (k 7 13 0x4e519514ab62823d0e37a8b2f5dacca914ebd10eb3a8ed1051a9747a2aa22cc439328f22c98a4a815d82ed32c48d29ca058b17192afa46a3a562728c94547692b328e9aa8abf95b3f27f2b0a4adb3d4d52d9c95a95c5d8a16e60accad4ac244c92b5669597a938f8498304a2c4a4e7e919191347d314512b65e37acc4c93d5095a51d5b4f58a1973d9893d272c54c65a4fd319ac5d771b) (k 8 16 0x23eb34d499af444cc128c4bc898fa7a89a3cab598295965ba253d5e8ab11eb315695156bd93c6423e97a2547a495a16b5798840d25414e58a292a0a7224b14a715a8f9394756ca3a7b450bb96a3e3317232d102fa26c5096ab50e4d526bb0c1a48e31f5982cd8622d6e49849a73353aa5f1f0a6d1e6abfac64d656c54a84d5123aa7a96a5f1f5e8449666095a28cb598c5d2b2b60b52ee932f598b3958a4b04a0e14624b330692bca835b8bb15338ec6c51d5b5d8bb8cac2898b34d4bd056acc6491256b05318ba4655852579506b71762c763646e665389e98b1796a3f25))))
(br 91
(br 105 (k 6 15 0x15a0894aaaa92d4d7d598adb084aa4a3b912b32b66e225258dc7c5e95abb05195c4959916b11214d4485829512a44acc4496aa947a9cdb) (br 109 (k 5 10 0xaf12e52a46578a95154999cbd2515b4de5e99ac713464145168c89b30d5f1f) (br 93 (k 8 20 0x1538fa8f1948ca98d3114bc1a4194ab4e58a4799656d063615634c6d0215699a3753506322b525888a2b1579525250ada5759265395e49696aa0d258a47941658591a4894e57956a631b23699adf199788ea5e91a571b12d6289ea72a556a4b119b93728b194764f21196629822247d29cad11252a46c515a9ea6a590cb4093a6315a629b432e8a1bd3a47953a1a5e8b909311f48eab45aa3ac58d8a293a2b51f5715a62c6d2f1dc5698a60c765a46c98902224971454db051e204659ba3721929313152515a27234a04772758a92a632d888692744bcaf4ecb432e8b27286918ee93a3c939b633171258e91b25b1f25f3345e32282918c9555255062e8ea5e891124923e998ae97c6642295114748d8af1912e40a44219068f24c1c632475129d6582668fd0491c764e4b447c9e5f1913a47a4f174454ebd) (k 8 16 0x18a9ca625795a3164f1723e26cc50c54b9468f95e64a742cd2e57a3e2f21162a38b325f214b58a2829796c978f8c52831f92c6c57a36a38c54847f97862c6e3e53c448f91b04bcd52b8dc7c7f5994523f2b938318971fcaf9a8ee9dc7d2f90823d672d13b278bc64998a791e8fa5d3390a5e9395f54d234bc57a4e97c763615a974c447ab653d2f23d1f4bc8447cb190abc12e9d4091e2bc8f25e3b270b18e98aa3c6c90c962e29655cbd330934ccc32ce6a2c699cd6a611f4cd67355265f1b26a978a9a92b1c7e36bd0632f497a768b8fc844cc5bd6125d3a55a36a2a66b3a489ea75252aca0d16432712d4b91e5796f24ca72c5470b14592e8f93c5e324cc6713390cbc9cad222e671f45c8ba3eaf05256690b14932929bd1d398f84ab151f978c54c4938bc6e22cb))))
(br 87
(br 108 (k 0 0 0x0) (br 105 (k 5 9 0x1bd3310e5e986bb2c49325e39aa6d12565e9663793768c7cdb) (br 109 (k 5 10 0x54a3268b2d3949429c770ae97479a247c85554a54e969524d1a29572f11f3465f37) (br 97 (k 8 14 0x68856a9292c7cbb0b2c534643110cb4be4225e88c7d7a68c64a4a629c98a688c588a4a4f4bd346323253723c889929d27292a2232539979971f2c4bb0cb254892b5024eb14d190c5c4758a589925d91d272958794e63ac523ab115a25d1d4b5255097abb8b9414f535039982ad4998a5dc452d1921354bd1262acd0e3b92e5ec65258fc6cb79312ee8a62a5a928a32c4a4b14bb8da3e1671d689211dd2b45cbd2c4bb2425ec7e3327) (br 93 (k 8 21 0x4da2498ab444a72c590a565e92d09d21d8a5a55b214acbd8882649d2f6a72123c0a2c4a1d335992d9097b1b8ccbc48e372710e4652e9191993a3a9ba229325e9c8ad27b313162258c996264a13ab317aadade8fd4c938c8ad4448f08f4dca8cbd114e49eaa2add5c326a6d9cfd662a7574e6c6570892b42b4ca64acd0eb19ccaba7288c8c2b4e621d0c27aa8dacabd6d3713d54696abab7832d69ca236359939446464dca71cc53a193a6f1664ca222cc8b5691150c8b62a4e4212f4e5315993991927454b423ab350e8b2512324d43a2c644097a9d938648c936d5c490b3a4a829cd141828914b2559837a25364e55a2cd2321c934e58b2102b92634a352d1458a2655a48c52acd43118dc5c1664293a325091e5eaac2ae4299a4ed1) (k 7 14 0x315338ecbd2711f90a5a10f2f1bd2346d664ecab93c6449642539214763f1101264234b15195691b15790a4e8da32c58e82cca348cae35adec55467248454e4262946ad4748c95a8ec9d4e475620de9cc85238fc5c90a3a99a4ed1))))))
(br 104 (k 0 0 0x0) (br 139 (br 109 (k 3 3 0x26e30e8ad9) (br 101 (k 8 18 0x2431f4bca588cd5d6f4949c8a556c863e97a5c4e91915b211ed2f3f14ea304f2f53a40a7e09e1fa5cae31aec3152e5da7e51a7212f2124236aed1d9b8c52ed026f1762ed2e27258977210bb3993b199f9dc2ed2e4867e9c8a317a4aa5d3a23b454089089239cfc8fa965da5ea62969709790cfe6e8713a11290a723712d7623aa3a5d3f1219ea8ea3226bb8e643916bb53a3c2fa5e4752f5384be7aa747a6296a4a13f53d1547057e8ac7a5f3d53a3e3209e9d2044f4bb2c6328f28b2d0a74790325b7c9c53c4b21cc5c8576a3850d53a7a5ebb8ea4a25f214d52d4951d62c6c568bb8ca6a27642d9) (br 89 (k 7 18 0x12124226b214764a23e62c851d978c518b2d88a5c015a5cca891f44993a9ba5e53b16422751329e323152d8884851960a5d37928975195a2b50e484574444864a88af4378fc2d8de4457a4b12f90a3211337c864a88a721bd92a72229c83e8724d1ebb23a5688eb048ea3cad5d8bb97824d8256aec47cbe320bd4b4b59629721c935da3c8192c9c2226f182888fc9bc75250ee88a3d771b232d9) (k 8 19 0x1114750232962c509b09cc858a8eb049940860b14994e862b04ca136812649d3e842a6c9944844a32c31bd1e11e4ec451d5089d4dc4ca3d5abb18a04ccf5431109e9aa5a97b14ad15a47a5f1d11e9fc95771b1255d98a316324a84eaee4223d1b56c9c1f5192249691b4e5138ea4a4964e8ca84ad5d830ca55dc6d8aa311e2f4aaac69c95a64c867e12e952f6961cc8f275461cc9d0a521ce69b8ad28d3a7723c4be328e9255fd6b50c61cbca344642bd5d88f08ca3abd47aec304a31dc6322d769d9384897656c451950db2a7)))) (k 8 17 0x1190cb8c982b34aca94944ccad2f55697856c44b344d772108caf53f4952e54888a5d1390976c31375bd865d865cf4c52ed5b9183f89633aac9d2929cd1451d1f33af4919562f48b21c599168f266ab97aec568ab5db324bd3aa2c852b1669097a9691f4f5474c523a29473151f4aec2c38c8a2d24a2afac31455bcab5eaed2b8ec9c2b59623e47e4661b2d438ca22d92666cb6c2cc8b4784a917214acb38f9b6d3))))))))
(k 0 0 0x0)))))))))

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1.H1 := by
  intro c p hlo hhi hp1 hp2 hsym h110 h127 hr hb
  have hpeq : p = 102 := by omega
  subst hpeq
  have hs : Sym 103 238 c := by
    refine ⟨rfl, ?_⟩
    intro x hx hy
    by_cases h : x ≤ 118
    · exact (hsym x (by omega) h).symm
    · have h' := hsym (237 - x) (by omega) (by omega)
      rwa [show 237 - (237 - x) = x by omega] at h'
  refine use [(102,true),(135,false),(110,false),(127,false)] hs closedRoot (by decide) (by decide) hr hb ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro q (rfl | rfl | rfl | rfl)
  exacts [hp1, hp2, h110, h127]

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1.H1 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1.result
