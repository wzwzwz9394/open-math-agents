import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1
import Mathlib

/- Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H4.R1.H3.R1.H1.R1.H3` (p = 104).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3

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
    (hs : Sym 105 238 c)
    (hcl : ClosedState 105 238 (R, B)) (hR : maskOf true F = R) (hB : maskOf false F = B)
    (hr : ∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true)
    (hb : ∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false)
    (hF : ∀ q ∈ F, c q.1 = q.2) : False := by
  have hn : ¬ Goal 105 238 c := by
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
private theorem closedRoot : ClosedState 105 238 (0x100000000000000000000000000, 0x2080004000000000000000000000000000) :=
(br 116
(br 113
(k 5 15 0x96a3a62c5cbb02de3291a456a56a3a88a2e4d50d2264f95a86a629147636619c2c7354d7)
(br 108
(br 115 (k 0 0 0x0) (br 118 (k 4 7 0xa116f0f0b16394e5ec8c5296248a9e63976ab) (br 114 (k 5 8 0x2dc8da572753c4653f5bcc53b22250a4a4c91998b2c4a632c3) (k 8 16 0xb726e97ced272ecc33ac122b349ceb878c38fa2e69937252a9cc52714b4528a9130d6e34d8ec50315564b942c32d4eb16a699d72753850b0ceb8f8a52f5272eceb87845e3250a468795669a941a54a751450cd4a939a6b50989a5651154abd5b98f2526288a425063e294895a8f214ab5485274188faad11468a2a4f3757d171664da573f47e4614a3a90288a825eaccbb27e2929fd4d3148d414a64a50d372ce2249642b71255b9d65da1e1e2224ca52ab2468d1329091aa112992c3d8ecd11a4fc9748d6211aa31b48525c4b8ca94b0d4a294b153923246a7638a308d8da52a560891a52479a68d5b8a557430d4b3d5356648c9714e4da5247adc26c7d236364488d47a956a465234944591995a973724e9fd4c8ca3c16d2320d364dd4e2649b59c6d7ad7))))
(br 114
(br 117 (k 0 0 0x0) (br 106 (k 3 5 0x11321cbb49d0d) (br 134 (k 8 15 0x95a1e9ba42cb23693534a6c7c9ba67114bc659764ad1b43d9e3d91216ab72eeb620582a6846ebea5a6e54afc9b94264b3c87a96b752854a94b731d233b0cfac8cb44458a5248cb51a26e9fa2ecb4451f048df565ac91b2d4b88ca945291246a5c9f28c3fa6651aa494a457e27665d7c5897659d0c59c644b966b764b0c5b5512a4b52866e11a5488db68cbafc445496b592872996959295298792d5351725296a9687d0c46d7d93130b4aaaa55f888a52979683490311264a5508992cca54a61ecd) (br 136 (br 97 (k 7 15 0x811cc9bc6d2926ac712740a5239a2e8d935235275b4a99b854cb6aa4dd45a59792a4b159682970b2ab662679660fb3746d524c85693653946548f7312cca54685ba7c5f1bca52cc7b33d062a4a52352f1914e5189f2cc7b25d9a214973354a5883d9969dcdc4498a58c6d52bf1460ca8d5f9765b88d539662cd322366d2148d4b91b528fac9) (k 8 18 0x4a51b21e9692e13abf2ecb38d88d94cc42c52e2fd76ae8b52ed5d9dd145985dacc839ba768f9412748d658b54b459c64a1c8d361762da7641cdd1f32ca296a48d2d948cf8da6cd22ece626ccb2ee4fb3cfb270c92856209b5953a54ca94dd29468faa6cc453663590a798a6eb6d3c4e89daea9b455f846a7447ad49896aa96584668a732628f092815b81366256cdd2914f4de62a3a6b1b14b49d3a3695b4559a9413b234d9426299212f1b4a49d20494902238ee8718a43a52409a4509cc4b52e5aa329b5d94e2d4a96589d2528726d664dd23315190cf568c55894e7363c4c48d063f89d2856654976658969429f274a95f8b312e0ea8525c9d59842acd8a3f98e9f196a94689b1234b6528d31450cb3525064bab4a95b8b732ca112ebb2a53209db4afc91adcb32528d2854acd)) (k 8 22 0x31cc35f4a089599692afcad66885324a0b2d8693a5b29058b1d4591863d365a524cb0ad26d9e36912669626594e33c611fd6633cb34bcb453e962c65ab50de67b2426cbb4f85a9769f6389aa9aa2d25654ed2d67c8e53131639483257665ca6271f13526e6230d239382953559846ab4b3639772314aa12d430c972ecb59485dca5332d0c629cc34694d93b26272125a12594afd9a938a7cb58625292cb494b253789c6c5954aaca5aa0a526393629ecb5ed4b1952931d8632d2d30e4e12e5089794a6475252812ba96a4a8d2ae50996b685a8de4ba7473b2a942358e9495b31c549425db3cb39694b4e5454b597350b3a78de25ab3274c52959ec989c6494929494469629b988599963059f29166c9059d44a731e52b1899454f53746513060c642ceba56d44b794cc41cc8fb2a532152859932568832cccb5bca59b0f)))))
(br 117
(br 105 (k 1 1 0xc5) (br 106 (k 7 16 0x122a7cb4b51925284fa4d6612d37ab29a926c718eab2d54e13ea761ca40aab3326529d03fafea7b1cbd5388f4fd2f61ccc4788b43c8f2a55622ca9244515382a245abb2d55d1a49a9cab2b4a963986c52869a9524d632485499492d898bd87aec4b5355d8ab294ad6496a5e8bb4b83e93abb2f5274f84baecb54d54f1f) (br 137 (k 7 17 0x5452e43aec559465d8892be3f952bb32d3f1f3149498a21495514b5314a549529252a0a62968a59cc763e2829cc35314a452c968e435294752d9ba9d4d21f270a98f862acd254351d5391f4fc5c2d576648a1a4ecd4b51d9492d51cb78a997a4d8ac7) (br 139 (k 5 11 0x474c52f421f6515b2d55c31cfeb7ace47ccd4e4cc8723d3a4f89ca5aa723c9f4963f0d) (br 135 (k 8 14 0x2ac755948d1562757e67b25552951902fe5e4fd9c97cfc5b6caaaa8b219eaf409f4e976bd2367a9498acd19e3a846b15024c94914ec525291c7c5fb3d4a47cb5524cb64c945597a2ec8f0ad5da9c28aa727d7acb077a1936ca9468cafe3e2ca206ea7517b454967a14a9b1563054b1949e521364caeca329caa932a28974dd273789651646bd05dac97a3eafc8fa6e47c9b5f8775484ed0d375ea959f1d196ab88e8a727e46bd9e8514a55393ebd304b54949ba4abf045a9cbf27d7a4cb2e3e3048123460952aca941c686475234d91b3f890a3b6546af59e2464f9564653240a747d2b425e86b6aa2bd2d5770d) (k 8 17 0x2153b52ccc1a51d26e7f2754a5587f5e842a8abd2a5352d5971f11f4c96abb07f2a66628a52a6abd26a23682b517a5a94abf11d4d57a4391a4cb2c4d57a5696abb8fa9c16a7105f4bd6d2529c5eb2ca524abf8fa7c1dc8326d4a5095723f4725d434dc4dd2e4f9dc9ba869fa0c4ba6d7a182544e24746946852a3a9ac7d36bd5384ba6a4d93ebd09ac7c9a91b375ea9d96234a554899a56508b2cde3ea50a327e6a28cfe4daf57e10a9da56a509795af51b618992044daf576cf08d2d54e9f97667a56c7))))))
(br 105
(br 93 (k 5 9 0x6695a27c7b8e9630f3849723a9a9c293adc708b127d353856a27d8abf) (br 98 (k 7 14 0x7bada6291860a469f29d1a10e931a5115293d4952d575715883dd6cc148d338ecdc2ca9f2a4b12246d2cf2388854c454a14ea548e3b0f08f46d4f27052a9d2b558ca4763622258a3b1b5fc5c56d234c571589651573546829cbf4f53e55b05238e895c8ca3acb314f622c7) (br 88 (k 7 13 0x1c2551948507b48e8e9ead4a6b2aadaca950c7ada9a19695cde4610f9b9cc9ed1493c6d4a234a54ac9443d7d91aa68b9234ed25a69454e4975366625ea5b28c295d516caa522e97d367a59456b1eb70d15a4a98528a86a373d2ef932674d2a5655297b918bfadc748d8bf52e469391b49ea2d7) (k 8 18 0xc74d51ab54b49aa22e72b4d714ab8ab28ea2223511474ae4d4a50a752c7511268a55c5594751114a8ea224d3591731d0f39c43e1a7398e4db2842c34cd39cc21cf4d17e9390d2b54e73a96a229c5bcdcc718f2f25f1739d0f3a8a72de53c5d2f31d0f39cfe23495334e719a73d95715648114ea524a96ada73c4512709af330a58ba5e5a95656a4e49d6e639ce6b8c11350d01257e5a9572f8692f9292f2ad0d61a94496b29aa9ae72b44d54d529ce96a0439d4a23cc7b2a34929ce9695b1111b4bd0f49c5091b4919645ab68d9353b24d115295b1d35d4f3d))))
(br 102
(br 112
(k 6 11 0x2368fa4297a3a46c7f47d218bafd27242a3a2293a2eb71315d8bb4e98a12e98aed330974c57699a74c58e825c894c65a8daec222975da76430f23a87a4214b0f44d6e45d7e65986ed)
(br 134
(k 8 16 0xa139c2fd7a73cb4739365b8b739c81174992765b2912f45ce74d496982b74e49b94a4c25ce761a465f8b709aa5c91ad56f2d196bfab85b97f41274e7055cd4ae4d6ea4d53239c61bd952a193b2d9fc7c9695113597a3e9ba232d5f82b6a8c4d332d63813e61a5e3f2d48c96ad56ebb16a9685594a9d13796aec935f92925abb9782dd87a0cb63e4a51d1519aa5224d2388cb58e1264edb62f3311e7391da18bd3894a0a14bb2cbf294e74d84f8971b4c13fb2c4fc9f4b98252adce709b5b9ce898f84b932609522f48f52a7459499296da54afc44adcc7998a09365ba64a09d42869b4b8e225d1e25d233056ebd0974dc872fcc7a1855cfc793056f1d5d8b713b52c9b5ba245f93e608c15baec9d94c3c126bf30e662fe3e4d45fd45771b)
(br 135
(br 118 (k 7 13 0x9b26446a8c918f64da7c8ea429493aa513616d4b26d2e0e73b26d4ab714a5baa452b14214a14ee52968a352d374ec9b5bb049293b45d235faf49fa4e1d52e0f24ead297097244799693a50a42c14f8c12649525a2da5d6e4fcc1226a0a5c9fa8f255eaec2372d4ec4d5489d4ed7625d6ec7) (br 98 (br 115 (k 2 2 0x182ab) (br 136 (k 7 16 0x13f0d74f50d1f08bcde6224ab4971a2cc57e4fd535d93753c6b2fd8e5108d23a10a46d6d294f6629f131cc802c09254b6d2995f88b90ebf47e462d51e27f372636753c8f48d8e5f13a3483f8ea2ea14ad2049d4f83fa3a92a7c55e056946851a34675bacc4a95aa29b494a3a4744190f6527cb75d4ca9e88de051a4dcab2cc4fd16d2a5) (k 8 15 0x1dd3b13e8547c5f9495b86550502205565f49150533454e4235655067b5d1659ed54236524c899428ab1434a682bb8fc9494813ec148cb35b8c155ca51a4c846933292289f0b642a3444a66fa0c15ba460aa894cca6cb2d145a4a7617f458f8b4c7e4aa517e5b8d64dd76122b313e5bb045195659a949ec8c4f4fe2b976bca5277a48751145112a4f8b322702810c14fd6e5fa34992944c94a4d1129f941a293252b7accaba699d8ada044c4136b6c14cd02ab48c511665fa341035b595291a5825052904d26eb68159912b71339896e44a4699968102c12256e9b28c5953152a463056eab0b71fd3651cec4388f55932938c15baee3f1d))) (br 93 (k 8 15 0x28ebd47d3d04ed157aaa9d42dcb55eb0aaee244d92d3056f6505582a5bd0469ca88a504ba506e2b284b8ee9b1c537167270f27f13691a7c968f2b75ec940fe23a7e860ae9726443a7d36262c3aeb454944bcb56e5152d93c442f44b9fe86388a9a8a47a369727c872653628232cfcab09ba19e42044d4b87944cb440956c15b892cf43ca5a60c7e4f1d10e1dc874f92e12e9fa472d1364ab056e10243cb4c12cd234c49d2664f29) (br 143 (k 7 15 0x13a4faf4a52a4b511a4c93b32c9fcde8626c3fc952dbdafca313e13e973fa8e9b8ae47852a47435ed7eab28a9087916344d965186921d1335cfc634b84f67e31b2cda27e339ac5b1299faad4a2ad824748ecdd6154d292a77b27a92c85121cd2111e25c6d658c64754539a427f3aadc4c556e7) (k 8 18 0xa2a6ebd294a90a950e4a22ebd969438eafca322e9b93707752a46bf9290eab07b549464751153c7123b3750d56c714349c65a6d7a4c90e1668d137599fd27166a54f94623aa521ca34b58256888a8a0f2cb9294a9ba5c875588d445394c52d14a4cc851d133b38ee43911ab9114962f435f84455659a347149d8f3d156509466395260b9c283215e95217a4ca83255554517b2d4857e518a55042957f114848755921444bf2956611a54aad21638ab284a9304c773d1c27cab2953aaeaaa0c248b2d654464a0ce8da5abf304b308d5f84b8aecb444a1558de3b90e5696647a75362ac4cb2cfe13e4392eb331c9993890a8a9fcec9b139246e2246c69093d515259fb2c8989fb2d279bcb56f29)))))
(br 170 (k 0 0 0x0) (br 115 (k 6 12 0x15b24f4d14f5bc8c9395661a371f2748db144ea4631c5a98655b145592e9d8d822d26b7284a331ca94ccc52764f11) (br 139 (k 7 16 0x1354744b9865b85aa252363cb49d27e27eab26d4661c7c2cd46166ab6396ac514b2973594c9c26e5a3a94a26f2d25a52a766613a5acf5358da4e26e9ecb652246a096b3d055966a35b96a618bdcfcb516d575f8bf2d48d639318dcb44dd2b96ccc91c9d8a8fc44ed) (br 136 (k 8 17 0x9eb1d3162cad2318691852a629198ec52ee6f1b13d30cbb9b9314dd2396ccc2569bcb666971432f666a3a361fc9b5da5208326e36bf2b4bb2349588d2ce2648d7e2fe3647aac8db0ca562cfc9993363a525d92917e4daee7f21026aafd6e6ec54a6364b862c6c974a52612f1b18d76113b2b152324cbb4a51b63a429f26627e9b97d2b11a5facc226c79fc8d8a2272d1478991eab13748e5b335dadc31cb35aa46508b557545097284b35dcb5239493a48cc34a58a2be4793a974c4a548e672727ec393a1499fade6e252b72845dad64e4dc5a94327af8ab998bb8d85153b9ba7b1b5fa471f) (k 7 17 0x47431e435146c2ec4d69ac796ca494cbc26ea5d35774c45dc8c24e5a5a8b53f8de4b46f5d8b5c7a9eb79493a92c9c63a7eafa4e8dd1c253374be5a0b746ca494ad64ec51452767ec3860aaca1aba6e2eccb1569f976b71962ac6f5d8bb22c632ae20577531777b2ba92cfd6e979682ee9796ca5252842de52b593a371f14b26d2e45a5209a90a4a81e3fa7d6511d2e5bcb57661a46ed))))))))
(br 99
(br 112 (k 0 0 0x0) (br 135 (br 115 (k 5 8 0x4e959969525aac447ccc8e91a58a22c508d49cc559982cf) (br 137 (k 7 13 0xa9d64c94848c8a74696f2912fa08b196a522c446ca50a4a6eaa2c340695b9235891abcca65a13e5393a58cb68ab53022465a658e64b4a132c915ac941215159f651827529cb156854b3d3a24b1994c742333b94a820b7a98b3aea4729968609532d25a7324459529968c2609a63a4b4914764ac525a4a63ad5) (k 8 18 0xc5354c92222cc4de524ca4494a22c5968912d64a1525894687769aa65c9c768ed9d83bcdc8f2fc48d2aa298aed968955089d659aa1dac51da9e9dc2665b6525b491aaa132d2209748dda6acb43b65b6518b490ee6a96c6a96ea132d1125876a433b17e76cb4a1354cb11a354eea48d550996912a84b51a9d1f48caaa3aab49519f27354968b688b140eeab132bb3565a88bb4be1e4314f28c9da6a84fa4e67b148d354ed96996911846ac8486b04d21da568db2d284cb095314d5968cf2548d354ee316925099691398418be51cec7b1acb324254aecb112260846523456355d348ab28d2719e4fa4455304a996a22c50916297635a9e47a5431a4e20e86b38a1cb4a1ada9e3592747854a32bb2ad7e9d19e589764ec349d923b785590c6bc1a6616e51cb469adbb50f1d))) (br 141 (k 7 19 0x33d3d059977aba9f292c4cf56e5a08d20cab94cb58a928cf51e1a8ec4c234b15651932446a6a8c9933b26aac976589932d86b0c589693062699b9c4b58673c5c4b5212a55a4aa3a4f5292fd1373c44215664b896cf49ed4582216b6234aba388c95693ad491a4f2d58b5ced) (k 8 18 0x42c35454d525254ed13a30dda2da5bd9456987555161b1d09f97f3333e22e746473c5d31192a8935a38b52746096691a6b3747486a8b479484a66ea094552cbb4ac4d5432693b3f96ab4a290a4e9870d4954767859982cf73c4c6789ab3d29899298e95198a66d5056ca65a67a669284ead48d629333163a2a4b17692d484ed61891ca416e6b16c8b2c4bb091a696691982b51425aa76522d45aa8a4e99729a8cb48ca9211a4cd445a94b46ca65a2d66a23622c52a2a389fac53532439d1c96dbc915a9872589859b3c9d28eb14a4276666299e94c452125299c5d1d4f5ce12351652914c42ed232d3b51925276c7422c64aee53136a851b04d50c14b67aa8a8ea71295449dd4d2b9692b20d6ab13b5af27))))
(br 96
(br 135 (br 118 (k 4 8 0x3151f5ba431313e90c9ca514abf) (br 115 (k 5 7 0x14546cb2a832123e2ad8a679394853a8dc745f559408d32d) (br 134 (k 7 15 0x4b45116e8a429425aaf48d4a43f96e275554f54b215810ca4bed207f1450b898cd16cabe94b16f3994a9ea514a9109b5e88d2f56a09ba0af68a19e65ca54b1317ac08692dc4daf68a12e90a3e9ca52a727290a749cb3d4b1d) (k 8 18 0x29490cc5271274e652695195f4511d68ab2945aa8a2a3f2952b140cf1bcfa19e9dc64a1439d4814e81d50e40a76aa1229d4f91a13acf32c8d4a96e2ec8932ccf0a09568a1769d46d2a9b5e850a9d1b14b25d4eab2329394255b2c1199ea4e6b56ca765a763228c94ecb9997a8fa74053554648d4ea36cf528a0a8b3d27a46d5358545ada534928a4ed942ecb7295562fd61155022968b1f0812968a1e93b3b1299da9226d2328c55adcbb33e3f3962c74234938ab89b1410646c9d135958a69948951a48d06f20d3e5f91a09a3e97e41a04ab13340a6e94a4e8d5b99ec58e82de5265c9d6a48413a8da6d2a34c757b2d)))) (k 8 17 0x47c32c51afcb56554a61cec2336552986a0d142dc91b3d4a13352afcbb97a8b1d1352ad4f5291f45d8611a8bb0e8228a9aa7abf45e3b1b28a30e372d176a384769737434bb6788ea5acf9f84de6abd03e927415ea53452d54d13f5156ba089faf4ad9aa532d8f91f27496ca51d8b92d28b4148dda4b4bb08ecdd2e8c88ecd542cf097234c596956ed2ce364d4ed16a7693b2193c4c47cc59aa3a19f355051d90b9c0ea59a7cad2044b66ebd294e751c5690252ca54e2346d081295165192e73a9c619ce368ae7f8f83d154854b445942539465717e25536539b429d16285574b9478b4759ed7))
(br 107 (k 0 0 0x0) (br 135 (br 93 (br 112 (k 6 11 0x12f90a22bd13e9d252c2a9290a2221c6925cb12f49f9fad444a32c505dcca974e89d9895a62c7494a422146517aa4d15655552eed) (br 137 (k 8 16 0x6f679625596e4bca52119248d3f5b93e48d3f58ad494992c50add4cbe95326d6e2dd929189da0c865abd1929484eac48d93ac95a81d4b14b94e9d2042ad6e4f99e7303aa5d271dca74e93e3997c54d6f39a3640956695ec945389b2f4ad2d686c485d5929b27290af5292d6da12ebd4a4b1a88bd244b53f832d924f962b528a3aa4a5a936bd5b8b154c341223ccb45bc84a9568810fa7114ea926d3a1e436c8429d369d5e855a9cb762c7494a3ad514ebbace3e896a8a7d2452e16e4bcb51b16f212eeb396e4bc967eed) (br 142 (k 8 21 0xed314314ed9b96f3b11e8f8d66597e7696f4f24727354293215d4ea538659027529d3a4844ed157a929da0f29d2a52a62a6c18c6f1147b17481264ab29d3a18465c454ea6d7a48cb36287d769aa4b03a9025f8972fd6276a6d3a3145ea54ed26cf22b4c53b5526a9543e8c53b65a6a87725d27354c51428cbb44b52e538f25f9da67a6d3a26d27136ed356425f0753e8a75692a26c9d2a58a769aa730613e98a7687d194953b6426a9a49095233c92ada5398c3aaa52726d3a2329d8692a1132d2a42e9329d6285d564816aa1c464559c49b4e8464d240d14955687512d4c64699112b7628ab1ec49e6e9ea4a977692d4ec771e5aa91) (k 7 12 0x94a4a96b14d509d90a324a5394658a18b29287214653f968cb246a78685152d88b144eca52125a4f96e36c9490896962974e8b646c4950244a745564af6629b3b416b294458a2d459abac52f45a98b499691111654d4596a4225ccf2cd314eaf4598e6b5928264c5949932d495224b5aa2c494a45db27)))) (k 8 17 0x3554ea549c91047a4ea752cf49b1114ed0d4a54a489aa9d19288b141ccc62790d4e6469f81a4bd47d3f9dc348fa1a5ec954a12d5152594a244b450a5b2986a322852d92ac4a73162644c1953792a52a548e4eb714e5b9aa1ab2d2f44fd125398ab789aac4844b9525bc944bd4e11aa79d8de5b92f0d528529229bc94b348d2d9389d1667f2c491a5a59a9e26cb04f27ca391a7e5992116299a3ebea530d1296589d5ea228fc94d552afc294b165a26478cb9989ca963e4f94615647a2447a1ab15b9254ed2144492a768fa72998c92365a88d6cb696e54c8d4e294a75998ae725a6a93ae1)) (k 7 13 0x11f4745e98a12f1f4fe4a8ec4c485195e93a9e8c91ce4a44e3acf1426293613550b3d314fcc914eab04c926912ac8e4d92d465414fa5e26ed2fc4da329d89b99239c4d1d30d9e25d4e5fc349093a9696a629115dd3f0baa1455195355152f5b163317692d4757ee1)))))))))))
(br 118
(br 114
(br 108 (k 3 4 0x2fd3751d23) (br 112 (k 6 12 0x9d4a52d2532f16e948b997c645b93e979871f43d4d172569328cc4c8cac2d713e143bb854a0ca3a79372d25a9892e9312699ac71f25a9aa62a1a8aa15ba471b) (br 101 (k 7 12 0x267294845c8b99d8b999cb44ba4a50d2c4895e90b2497aa625ea9cdd4230e5a187375f8a530e871114a5199225c451a5726095a4b53788c6c63a3649d4b12998cce2f190a196a6e24c7b21c95a3e54e36b751ccf8c8931ed4733cb75f85c96e51afd871515a2fcc957972d5) (br 97 (k 8 18 0x2a50e3049b274a52a6761b65229645ab4c127c9b29443ac4a941c8c28c8127488982121a188cc556a0cb991c4c5754624f3b2aea2a5ab4c4d2313b5493689a467b12926e46a38896ebf12712d94aa71388c641164da0e460add0c9b89a8d7e5bc5426729485829189dc852da1929504a0a53239285163ea7ada9ba42968a2d26473b12db88a5305239dd0e230f3245d86794b435689127e4631c731950a214732ed46d7) (k 8 13 0x2e42bca588a333128a4bd8e67972d702856f1948e6231d0f5c850515968834cca32e61e4c4b98cadd3622a88cc48c9234dc8d6098e9b67c6cd51114ac9db557e09d88a9a92afd1b4d83557e9313b4990e8b5384687b4ad261ec8b4fafcd551828e22929aabf2b491a96c13259f132528aa4249cb94dcc98d85b93e8bb35272e4af8c88bcc49bcec4996eaf8892519f1111a9da2ec1172515298889f28acf8da4b2d11111ac15fd2c9295333e37192765cb262622b2f33d534edaebb)))))
(br 108
(br 115
(k 0 0 0x0)
(br 135 (k 6 11 0x4449b294305724749b63aac4da4a55a1c3049955a2aa9afc29642999435551f4f5258e91d295155c88a91f50e4aab1211c6ae92ca494ae62624a9b2ed9ab70a54d8c1494735f916475272fd5723) (br 95 (k 8 15 0x24610a22b0662a2c449894325091cad399d9772115695a5f151564450e4856391c9c8aa4e4ae4a9088d5db342769ecad150af31889452551594937939114e44ae232f0ea8ab04a391ae41f4a14c54b958cf2ad77131253c945469454554210e5b956cb2a2cca2b652228aa62acd3eaa28a92b3caad6c3e9626694315c8925454518ce4c9964396e5599f55c395b1d467d1525286a7ab7150b7454e25187d21c9b4c9314562292d56fa0de2cb3d5b45432cbb4ad9e5594953e7eada2b55b99312649fa76a2a7a98c44a28ea8aa7b392223994666c96462eb43175394945b8bb1119e55a8e831d) (br 145 (k 7 17 0x2968a939951b2744d946274652050e3bac45294693b0412a8b438a54bae4182cb4ed0e3051b4ecf63b8e62e4a32c52e10c8d498ad0c146a1c5b2a49924d3611ab92c4f210e4bac4a33043eab506c70a3468cd1cc9141a9c444f660849cc44747d4624e361ac5751d1f11d52a4e5c94424662939723bdbd96ab2f45e848a4ac12acbd9891b9d9114bd212464e2ac97b1e3a11d4bb2c932ad72cf) (br 155 (k 6 12 0x12241a764992947d72b72ec98972a9a4ecb1675653d4868253d27c49254ed27486ca456a658aac5597690a5e99a5694a4e24eab8fa368d049b3527245765592124a8da43314ed6ea1) (br 85 (br 170 (k 5 8 0x43d9c21d4dc1aeaa323b5923b3d0915dc8d98a9e51d72494a9c46774b) (br 175 (k 5 9 0x54c5165288a34b127628e95adcbb899115c892b3d3f23ea4c5446f32a58ea9b41) (k 8 19 0xa6a76a99e44e65288a342257b2356e65962a116e1965bcad7151c468829e9464aab428d6e65c754a9c858e268fc9539163928ba9cc742b62651a3b154889fcad310a352a8b1d2731528ad2a73295c88f9eca327ec194344539a396f9dadc49d82a896e3cb2d0e2b42b48d3c90eb728ecb4dd049d911456264557247c9299688a94494ad4754a4e5225cb3c8da728f8a590b0489a8a8ec542b54b4da0e4454cb12366233e26a794928e8726ca3891679625dc4c94ae4609965dc9c21e4a2953f33c47ba9218ac7683871294455a5c8b99c922a391324289a3e88a52ad5c498d1c496268aaed392e49f9754954a446628ac76837d0a5a2a9e899651776b27e8ad1cc794abcd4cbc8b6b1b3d4da0dcc4e64a15a58d0529899311295bc4e2a24f635fd7126293d1d3988889c95154457769))) (k 6 12 0x51a765691e93129494879892521d214a62627f254c63a1cd4ab710ea99214756ecb0948ae9121c8f2956e549136088da448f5d902cf)))))))
(br 102
(br 113
(k 0 0 0x0)
(br 107 (k 6 12 0x45d0f24e95cbca322e87a2ab7097cb53f51a4a28cbb4a56e1729494b2f27c519760be52b78aa1f1312149d2d314b915e5cd0d46929372322e87b6ce7) (br 115 (k 7 15 0x6089f245472316f2b08351899a0d4b5884ba4f234f8a4ac6565bb2c4ca5e619262c69f20d4699855d6f29908c193c4c534cb2aa92d4e7298849546b731caa95ec885253942bd03ed557acb94937918456537158c94cad2189ab31b05ea45969589f4ae271711e284a929290a7481609155b890a4a9cc8d5b519234ed360bda0ab690a8c9b8992345d3b44e370f) (br 112 (k 7 17 0x97cb498a473928b27095cb5395b92d45d5e2649ccb5771b236a3c4c0cb2d4d56e25d3f9c92d2ee370f14923739ad93946c8632d1b21f392f8bca42cca65494e46a584a91e7422894559465254da2a4792670a4bccb17d1e52d5b99611e9728ccba0c6d124b5559891b91c742f4bb2fca3b796e978af535392dd0fa982969a9aadc2956e51996631bc5b9ec2dd763da572f48e37191394fe1edb) (br 135 (br 109 (k 7 14 0x11748c44a7e28d394cd2e25d4ab713d9da8e9492951485315659c929c492145d29bf9294ad17baad630d6325c6328eaec12564fe8e20c6f94a2e4a647252828b81c4854bced17bb95327d296093b9f8af27e471b) (br 97 (k 8 17 0xbf8ad25354752125689564a926e18cabca48735af64a4871d9235dca5c54b648d334d93f4d523456565d9233884da5667252a71428731c4a5422ca86853d87b2ec9b4ac4ad0e5ea532347c942152d91a7e8a8bd234919bd47392764d93950e7e2bcf652521474a1a67254670a4ed4b1b52544eee4ad3b2bc9fd0d4a4e51f10689976af8aadc89a6e9e88f4de821532591a76524b093aaca6f259a895a47259c827537a1a4b496645c475a48b36128295de4a0aa4a08bda2adb398a8692148a91a9a90a528874de4aaba8435aaa5091e5264a9ca0ca59399d9be521429cca40d6871f47b50a7450a3c50d399da9653d43919bc4293a94a3642c1) (br 93 (k 7 15 0x28c8312d94c4c608c14794692aae89a8625c4eb06360c63a97b412f22da6f294756f530949368eade66a5a862aeb78ddac29d822f913102a34b88da664a6269713394b04a18f3155b860a7f1b37d7c5ba7e494b789d1c4a6262a73f0b7418c6974ce72a19214e4aaa6689cfe36287392ae8da9e9cca49ca8689c85833b11b4ed334a5216097756c26d471b4ed334b9494e5834cd434862b17) (k 8 16 0x265293043d9368317751e4a23672a193950e2e2f53ebf136958f637a86c72462c52e5182352e3d94a7322e6094b3327e2f2aa98b2d0e611936b1c7cbd4b88547d1aa35b8c2a7e5e936b74ed23418bba4641cb51f4ed8f1b1464b84a63e4a50a5ea5c328e68d094c7d2e2c85ca371f1acde3c825e528cc6c733ea6c8daeea9936835b8948c65e87d4da86b73d85c9254dade8e09b3156f57495435f8c116e5394b1b9d85fc945fd0e4713)))) (k 7 15 0x2c649854860deca39ca5e5b1b47d17058d7a9d95e4fded9f24453a2ea323637230b997a3e2e4af32c5897257976659b452a4432d2e46a3ea38dc648ca468b83164696c6c616371945d2f330a2a3b2910649a673729a9bd2d2e11aa1a956510a46b1646295374963321))))))
(br 99
(br 112
(k 0 0 0x0)
(br 107 (k 6 13 0x2b6a59ed312958656d2f52d76157112972f91c8455a5691a444ee4e8fa4697cb491891cb5212ed2b88c3c9197655949165292e62315) (br 113 (k 4 6 0x48d394b4296a211f2519f1b96c6491a3315) (br 106 (k 6 12 0x25460afcb10931265b9ac955792252c6c529232b0a54e9234cd2249d2f96a2acb10a43d529fa6649d674c65a5455d4fcc15152b4cc35ac6ada6299cb6b297a2ac3) (br 135 (br 93 (k 5 8 0x20ca9a66a1c74489727b45446e3a88aac888ab1d55f22296c568699896a4242a8b112de76c3) (br 141 (k 7 11 0x7959d3d1539da3a5298c5326653a0caaacea592a92c8ce723a4892d5293b2d91d296221065b8c66b48c91d6d5e50e3e50c8373aac2bcb94756e4746348cf6246b9474de32ec1a3eaf2231d558632adcea3) (br 97 (k 8 17 0x1234cce725627b294b49ec848f9d9214b515919392732139d15b5b0490a2a47c919833b0c19d96c91a2aaf9cab496a2a909ce28e8fade60cec8acce72b7052ced8291a9213b51d0aa2b0457d1a55a94a3c8e429ca7e14b60a7e91c85499a8c128ca54fdce27247cfcad23e47c8e3a2bd494b46f0af5195aab8ad0c9f91f2955f456828e8ab4568e59d3d9185156b50e3f23a5891ad6a5abd4947d2d14b57a5a8fd7d299989aa52859596f51d334552b73c942ac4e2af5e2d96b60e966bd1660cab36890a5b693d860aad4bc997b5c4abc294b1ece7182ab52855e0ca79f9831572152e2a3051539c9f9ce1ac575beee5ace78aa1c8a89be0d6353e7eab2b3299582cb5647a3e87059c9b4eb59470bca7a194627b4558e3eab29ea2ca6462469fd157513d51582918cb5506b4185e9194347d12952429e9624a8ca55a967711) (k 7 19 0xb5ab6bbc9ce71824c946b594e2da96ad851982ab3249596b50d2528cad55916a514a91a2911b18912b447caf9c8af47c3b95e9eade8fce4ad55857b168fa9f43b5a8c21ca32b4991ccaf55c442be72a8c963a29488ac57206f66d1743286578a1a8e5aab52d6b0a38ae53d0c732bd571193c8c17ea5ce4c111d52a4e57c46473b1ce4188f28ab1c7c4963aa7a4eab91888c8e769b1299ca4b33)))) (k 6 12 0xa5c9c0a560c85572b090a9658aae5651c5533098ca51d51a969796208324ec69395eab095498c641a6ca388c6c8fa5622a9ccad1f88b0d3b))))))
(br 96
(br 135
(br 113
(k 0 0 0x0)
(br 109 (k 6 11 0x13354c949534b5295ad5735676a51469dabc19535294d551ac699a46b922258d2b0cebb90f4b48cde0a339445253c8b923c9d469aac3) (br 97 (br 106 (k 4 7 0x13396a6a92a535925a9592d94a7713) (br 115 (k 6 12 0xb0d0d334acb9286b1916a5a6695cd495d4ca1a67472728f95395c4495b2a28ee25ec8c2ad454f6433b) (br 136 (k 7 12 0x51493a43592ce9ba725663e5be4f6b26f472b2b3a7b5324e45525296ea49e962ad2990a7a0b94397a94ddeb32b24e5dca1c9d47a58a595f7169cbd4a4ab51a7a14aab4a643231434dd6d4f68a252ba90247a170a3269f9554b4f6aa0a7aaadb4b21585328b6a7abaa8a91c854b3b) (k 8 15 0x13d5654927689d5d752f25c8a5a096744e934312b49e6a91a76ac90a9ece44deb2566922269fa6749a39476f53f5dd2b9c8a490a8f2859d5553f156a9a6f430a92ed275590313a097729749156a94e6472502ac8f4de8343bcac21f4a54dc9d28d5223eabd05724ac285532dec292aaea38b9a0c4ca0d2e92141a2d2e731516949d3d9d96128f434b496cd56328f4b28ab2a6a52ced2b25b235595f51c44a733b4ac9cc8d1e2469da6aa113b54912854ec84a5ada2ef55ac94690a7a25a8fc4c2434989db444d5348e5b4f1394f66a52aab3bb093348c852bd3d0a719cb750c4c6b226acd24234ab89a731f9294553c5b84f124652754255c4c9e94f89ceeaf29)))) (br 93 (k 7 12 0x2dd211364fa669d957270ab41aa625b3d52c22d5641afd3517f292864cc86764f4bf99abca1943959434b5454d5299d89fb989f5193b99ae429e3654eae2e546a191548457c94629423eca55650c90a5357a39294949f252aba4b473d95351d29122ab1298d9f494a6d6e4d54351494a8ab72824693aa2c849a98aa2aae7713) (br 85 (k 8 19 0x9da948fae527286a9b9ca18b24a5351475350925c0a5a356764949aa4b47336a7ca422d6349c97a0e0c93a7a9a95794e24455354a4ea5ea7c4f94161d0e2b9574b897dfb36c4d7c49c97a59464d52db195761cb7532a73b25ad55786294b26e8b2916194a7e8fa57154d4a9ac32d2429da5aa9d0c3725ea2497454a9a08f646aa69aa53253556e4ed41282baa3f2d054c8676a0d8535454a4c94d573c4c29f5325b4348435a0c8b9aaa35794a0a33555f295c92914ba0ad6a9a775759cd518aa99aa9a9419294b25e52b78989764d8127aa2a4b4b2a451ce51173c6c5c90e5293649d132789293d2bddd1325cbba6b2729e4e6eeb19779d917c3ace93a275b22292a724ee87472eeb39434468e4ba4f8314789a7a9ca962bace4baeeb1a771f3555f23) (k 7 16 0x27cb91423eafc516ae8aa4a5cadc4397a27c4c91e5c9e4a128ab091e5cb9d5e0f646c8c1ed4a89a7d7e0cab0a4b2926a73ae56e172b748d27959aaa3146175211114a4c29ca8d5e13529546b75c81e50699ade7604b90650ca5352b972b7121153295ba8c28e5245b067b1295bd4c4856f3b898af739ab1b))))))
(k 8 18 0x27c9151c8c9c952a4a63334ac91a6657946c311fa5946ab1324f81e622ab2469623eab9ea5e1325593f11245471b0794be362454717292444752452b8dc4c9a892c5e5a9ba4624e21d6749e4648d2e2af2747d574b17493986790aba6727a5dd42a6ab4b48745e4ea34bc4894aa28fa53d5691c4e2ae325a958a3a57134dd864b88a9ce7938c4a52b559cf138db544ec6520cab96a6e9193b52cab12f235792d48cd55cb6c4454a22d332bd86519568f8ab28e3628248a7628b27a391b95aacc3898ab20d231ed3b46ccb4ce2e2ee97aca2acbfa2a9427d569197eaf11a94b0db721))
(br 135
(br 113
(k 0 0 0x0)
(br 93
(br 138 (k 7 15 0x2ae53a8d435148ba6b272dcd71834b69ea2abe9a94729cb74dd6d51527a1896c45436b9432dd75286b1a992735ca7a4f43a5b0c2bc5eb0d1d9ca4a6bccc55b066babe5e90a4f93212ed7ca52b48494de4a135ca9a8b435b97d5854528b4104f956a92fd42b396f2992c4ce1) (br 75 (k 8 22 0xb746d4b385734ec8b9af33236a9c4c2ae8dced45246a6b992d496669394628d7254c834cdc26b8a31ecad2dcd72366bcee27691ae56ca344d6e384a344d564cd134f9273855b28d338bebc465212a689d6e366b92d28c8388a4ba12b68da56709362dd259989dabc9b31ae616eaf385065193b496266be4c44c2de26998a9adc81418a61a762e77133d91f698d889c6d4646c9d56a4a6b8a338623851726b8a38d8d746d565b93952cbf35e76708b73853bb9862ca45053596a3a4ea422f5560fa4dadc5b93a5c91e771b1226bc96264453911b579224d9c2958909c31b89adc237135b9c2570f670c5d077722699913558de122834ad3328c53d458dc4d6f3f1aedb) (br 54 (k 7 13 0x8dc7424239ade8688cecdb07388a86999468dae4243435b9328dc4c6db5c8891e44caeb3a8e9b94e6b88eaaa8cc6d1135e7607357c6d2b2a699ceca2925a9ac2a1a3713276d75b870c44a34dc94adcd7619b73f) (k 8 22 0x113222c3146774dc4735cdb15355986a39799d9b6254899234522685ad93f6b89d090ced3f53e86999b6af16ea393fa1a4b1314550e222ac7525552b90aea3a6e4a56ec310ad71a8b9890ced3fa1a666dabc4e8a354ae49d96ea3c4ca1a6e23d6ec335ca22562ba6e6bb0c6badc4756e6bdac9ca2244eae6bcecdb13336d5e36d755c85b9333b899116bd6f7a46d2b36c99cecb5a7699c748dc4c899579da8e6dcfcd7d79132e53716e2bb0cd71af6b236889af3b36c1ae969333b4ce868894f2e5138dd6f422666dabc8e9b6911b651a66a1a36b944cd71435ad86899a755e76a39b6485af3fc99134cd37266c323699dad472ae88cecdb35c44d2da1946999178d9b62e6226bd6f0a35cb94ed5344c899729dc6cdb2768e9ae518d746e275bbb95b2664ceb73b36c9fa8ea1a4b1314ea3a6e5bb0ca1ae490b5ed27b))))
(br 106 (k 6 11 0x129b5ccc99a2c3c8912a479ac92d24e9d5fcec5fc8c2a676218bf2c54b918feab39c9192a58c6c45af62bb299d9154b44892a3eae4c925aa3a8a9aca5564b496ca6b2266459274a557154b63313) (br 112 (k 6 12 0x11fa9b06908a5a6f8365c7f419464b496cfd871116755ea69babe28d6e8ba7f1b11b485274b6b64b54a9fa67432764b93b36e7f39) (br 109 (k 5 10 0x4ec3dd6d3f48c4452546ec646d2599a469724651aacd7222bf) (br 97 (k 8 16 0x4851552c8b1ceab0e78a93a9495639a4e39c454a5898e791dac91a66a18974b2529ba4e73a2d0b2516b5ee4a5591550e975704e3db2615673a8e7e24e73a8cab91873a8d1599ce44fd1548e4a495391ee668f4ec919239caae1213da9645c8e86117434e48fa72aba874b8a94aad13f476866047352e4a4ed339caee1cc83194e7529374a55344ca2a6e949cf4b8aadc55a8e7388ccfe7628a39e7f4364ed64ecab17ec627f3ba98e74ee964fc854b4a917c4fe767b25b53c28a2cfeee0f73b22c6513b90a5aa12ace7528872f4bf10e47946ab52e2a49c23d2728d5651676a5d1c2f4aba3efce710ea5a525ea76a72ce55c7e4711) (br 85 (k 8 19 0x51d675151749cd70eeb390e8ba3e6b8a7d1cb95b4571625cc5c9759c5f8aeb392f1d4ecd73dc4459cd7087834f51f88a3c2e6229911747c9751e8a9da4e12f1d49d3210f1d50d1f69c8ed1d6745cadc9d473925a5194728e8ba8c8fa2a3a6bc94519ce16e3d92a731325bd0c8b8775b9cea320d121077715c41add674de7e1ac9528d4a2654b2544c91e6306b5b8f64a9cd2e53d2529eb1a77170bc5769c47a5d672cf8391c6c43a4e739ae4b490a5a35d52491438aa7e5d316475538f9ae2421aa9490c553fa1d856e39cd723a73add3224e739aea31ec52862a9f694ba7e54ce74a62ab79289769c2bb2e3d91f52b269f95f54eb6b759ca339e3713) (k 8 20 0x833d93320d6e4f9cf690b1318f64f9cf5b1ce53a672322a908e7a184f9cf5b47cb627ce73585ed15292e51d39cd73d8b923d2939d164d8e7486fe60d5b5544e98352cd7a2a434347ed64552123c9d39c992e4c52fec25683393ea1a2f4549cbf39e721ec23c9d2f4c5a29e44ca84bf39d1d35e4a1174a56e409328923f3f27ca522e53c8c2253f4756e91a849191252b9e3617e73ce48b9cf1b35e66a324673929494b95b8cb8975ad53adadc9f39e3639c8a9ce6ba424b4e7486b618c7b35a9645d0cad0b7358bf2dce735cf6459372513f2956eb394e73c6d4713))))))))
(k 8 18 0x25b195ac7b4bd3b2624b63a9389528ce65cc5c50e5225e8298a3288a9a464a996841a66a9a5c4e91a56b3d3f26294a5a8527a5695494a728ea5a98ac265a2844642b98f212f1135d14ea1b48d2f4ad07922e47a8cb14b92d4a51167a7e850ada2954bb92167a7e75ba91754c96a3a94ddc90a9697a7a89b3c9792f67d3494cfc1335732e42a2cc66a4b5394845b95a4c90a124992ad464b52f2351d3ca5d3f62b84969c638c9d9c7192ad5e2ad72db122a28c39692744d17559254bd2730e324a416f37516928ca521e4915ccac28d864ad9ea3a5f2745c5c9292e65693a2f4b1472b6869790a4a56f136b95270c54bf)))))))
(br 117
(br 115
(br 106 (k 5 8 0x2f487b144998a8facc5995264a7c4d5825e95962a9c485314b58a53abc4cd7acb) (br 109 (k 6 9 0x11f48c5f88d50ca94c8bf4f50b2f34c908b93263e69a464cc94b7a725393e2cca72acb91a6bd14b398f8625515e8bd40c7e5ea3) (br 105 (k 5 9 0x1378da9e65c54b3246a71126094f130b364a5212f4ec9f519fcc15ea1b1f) (br 134 (k 7 12 0xcf05ac9d0f45d9e4994e2ccbf33c910a524e3aaca822266b398fa2aa31695e93548c5f99a42933475394d4d53d23d5b2158a14e5fcd45fcee3e2f4818ac6c5d5728e9522a53526b3d59487d6c5a93a54d454e475352864da6b230975e93a5c96b271725acad9e1475e52393936bd5062acb) (br 138 (k 8 16 0x7f0bf64b1491a6d2713aa91922f4c930c924bc8fa6ac223d6d2fd27192c52acc32e8bf2acc3338bd474c938c6c5485496a61b2481296368509f5ed7e61844c635797e559875f192a91215f99f2797a644dd274f63aa983fafcc39da46948879fc6317e5455e5a93a44a6ca7a27272a65e46d2744c9f24ccf29e9aa314e13a59af4c713ab516a64afe4e1363fb26da25444ad49da88619d49f1315f96629cb33792691a649e86d3fa3ac954b2c948a6b25494a6a2277120a51e69a94a6eda27b4153459b264f25) (br 139 (k 4 7 0x256cf23e539823066662a4313) (br 137 (k 8 18 0x4748d2f459d2b8ea42928548facb2acb349ccc4e885ad92532e8e998a919659a74865e4548af5ed4954d3b4313ab32689d1f59d2ccae15e893084eaccbd1364eabcc7358ab17a9d3a8a332d25224fe1f45798e6b28492acd27292a22e51a474af89cab31da8d1ece546f24d952234a9508cb1529928cc159a9c51a8a9ea721531d60a369288ea4f3948d47273292152f1454b686a892d93c94929931b0a98ea4a93b06e20acc752d60a375157ca9b391b496431f0205bf4297aaf2fd492ae5290982c5) (k 8 16 0x236bd097ae4a32acb34699d3057a40cd446c942a6b244af31d055c6d255866a2a55f4d63aa09351c47f236a9a3ab654d4151ea2a7146156c1264a30bd0ed464c94a5c9569b1de86135485464eaf426546c30954d93eb9071519224e8ee3d8714bad59632c99304173679aa6250c955b5385396acb1439aa7292b057956c9995b3c51966919352a4b348d820ee67a8cadace8616660c74c951d3548e4a4d547326371f2568d93529582c5))))))))
(br 113
(br 111 (k 7 15 0x92c7425e9167aca9a89321c5e98f2f12e4c9464d9834ed5e63b3c93aae3b1f19e558ea5d91d93c64a399e51e3e99c349f17658531495378e8998f85e92655932871e61a8a892a6f1d4665e18e9f51d399ec8c19d4729d3e43852d2fa3c7437aa70d48d7b2b) (br 103 (k 7 17 0xa6a4ac12bc8e93595a3eb512595b142d59619692c7d462bccb324ab31cbd2d4c50ce238c5438819bcae5e4952f93c553922a08ea2d2b9b8ce3ba4f1597ab31b51c6091b535392a293cbe3a18297af65a25693cbe2a13a9690a8fa8c6b24e96cbe4b17060a34c52a24ad8a4da331712e5655f25e56305068ea73270e265a4b1f5192519692c7d330bd51ab3274391f32e7b0d) (br 99 (k 6 13 0x1252ccc124a899134d65ea511d4cc5432d2548d3e4c9869392f21c9927c97a872349e2a4744de2a93cbd258b89b14a8ad452789ab44665e89ad44355ac5) (k 8 20 0x6490a47ce4c326419d1f51a27251463c9664c9871b27626acb86a4a32d158d8cb4551b496268c8b50a3274fe46936ad4542be9d9fc8d5192a4d9a71b4962e0a55e9269d85ad463e96c5d2508755d17a8937151971922a52cd65e9f2464f58610d43b051b4948ca4a950989bd7a4991ea324b138b895365134f69e24a8d0a32553d36513378c3a7c9cd3a38aba4e65c4d672553d4d4d39f82f62e91a6b5944d3d30e6ea71368c8992f49ca1ebe558cb4951546d199d8314cb438cf154948cc8c5053b52d358ac7c545358f93595a331d2331b18a27b5131519438ee466af13978979971526b574349729e9ea387744d574354729e7e14a18f48ea24d98b2f5ec55199b9a66c986af))))
(br 109
(br 111 (k 5 9 0xc94353515e96c754112f5793e5492f5d94e5f96713) (br 103 (k 7 15 0x18264a354d2bd2d0c4a331f1a5594a49ba4b2b60a362bd471d08fa953247d1e2bcbb5184c8f6af2ecfa25a3eadaa542c54d9176529235358228c13351227124ae72c19aa3b0d21ea6a1a6c895294539369ba3e6cd0d4626c41936a39782366b1f4351d608a72347f2fe36bd) (br 95 (k 6 13 0x97d5d734ec3c99a5e96c7c8fa9a929b28dc74152994d53a9e9418da3a44e9a23f2f2564b1504ec7d3914ac19aa3b0d34c5453526e5e54636699b2bd) (br 135 (k 6 15 0x15126eaeb9a3e6ca748d182919364948f90a9d8fe57ae5594e66b0d2544ad2f92ab494a32cd25e668c15ad2f9aaf42ae9d4f4ad5953b2f65f15) (br 151 (k 7 16 0x9328cab44c4da6a7713654d5d4711550d192a447898c3a266750c54a6acdd1cd625a92c7c595554911d4563e4554589d0d190a38fcd4ee1471f56c26a92a3b1f91d5c5e93a50d5b374dabc22695d9c89956cda9747579fc33923118933b9462948ea744d952ad57a3c5e93619a868992661a5cd9) (k 8 22 0xc127cab28c27c8d34d3655c7b46c46eae9f34cd6b395c9a9528d97c94a823063a2be69d5d3946d3e23a0fa6eee55d255051d46ece6722624d665dd5f4dcdc236bd2755e6f03193a44a8ca0a3aad24694a66864a6722b4aa608a3494c11ac559a86f66c4eab28ea83774da3269869c9469d5d394f8d34a636770d344e8e0573b936a31ec99306869c9298d892cd541476ce7f23a9d9329aa52928ad9c8a3176630c651cd5190de494a61ecc6499ad132cd5e8721a6693526ca934e4a569299ca3614b1d43492a369d2b2a09192a63aad34d5e8f3642f4cd24a322cc9aae4cd9285ecd5299c9592e4cd2f53956a36a7))))))
(br 106
(br 139
(k 8 19 0x58d768354c5593e6f95e266bb2a24ce6aaf9bf151251c495578be47afeaf9bec51574ad3b59ac66f97399c7d0f671763d91e4f9be638a712d4672a871044b5354650e5d1e566654e6454bb418969be9ab25612a2628f2a29bf792d652a6b1930859ac65eaed1f166c546947166b9ac715b4a665047f27d5f4fd3b4dd33464dfa9d2c192b9a36b354cfe14d988aa52a74a2ab48d549696a4a94a5553266a1bc5dca42455e42a3ec929a56aa58a0de9ab14bb8c8bb6fc846297622aaf224a8a329aaed06558ada92bfaeca8a32ab9988727cab4cea626a35d6d3b4acadacac51529ac548accd2961cbc3e8bb29c48913656282f9432d49452977459495f5b4c52db2915262c968e177192a6664cdbf13)
(br 148 (br 137 (k 6 10 0x1528ca4e87a7c4f9925da1eab1761929f55d7ca6a5a32ec557ebb2f08d55d731fd49b68a2a347f216be2158a55e8747) (br 151 (k 7 13 0x5552b25715125554c3a8255b471fa893b5951f62abf5d13b47d1992a346093e255563147f20d1950d5e6591f5dcb432cbb4388318c9331c9f30eafb0ccb2ecd650c9f4d0fe126af2ac972858a25cc32ee8630ccb43e4ebd) (br 144 (k 7 15 0xc71fcaf4fc32c93578935d8931266951567470a159829545a3a7e9320cb34cd539a95231e4e9f13362af653d5b4ce6a938a4d1e863249318cb350ebe17ab9acb555e4a698f49a9aacaaacaae95d9a91a14750a4469564a517e9a17e5a5352d1a4a1e749ad14ab4389a90f9d5544d26ec51288d27e7749c87a1c664cc96a934749d0f358b2a5aa720d4932c9ec3) (k 8 17 0xbb5555327c32d924fc9d4728aaaa5b1f0a9a766aaea8b0f15e318de4cd3e17a3ea7c5798e8faac6617aab27ca717a96aca4fabccb4394715f3b28649aaf764d5472e631ac6a1d7c316b353d68bb2bcc708f2bc879a98eab27d772e6b1a875f51f3e12e8da4a8d2b248a4a9d2b2b6a8abd28f2dc885d99657b9ad6a74c6b5abd1759aaa36d26b652ab5d2bea3cb525c1a54618bb294939d91f5368e18e5d95f3b15f474a93c2f66ab2aba2ee5a2f493a8eb1a668dd555d28e5dcb6b25d24e87a8e8f89318e27d7657ced5315e5dd1d2a6b)))) (br 157 (k 7 13 0x11f18e6595e6f93e2a6b5aba6fc549f9bf330df8aa5b472628c9bf1f43d9c62846ccd5b43d76465278fd645a62aa8a665a52537d2da3d2c31632988c5928a9aba95a4c53197630976290f8ca4ec31674c6328321eb1a57438a896a2b19233275466654541465314963f2f) (br 160 (k 7 15 0x1674ad25a393eaf986496a622a8faad713070647eea8725a929be791bf591691f71abe854ea46fd66aa51d7d92c844566a1635797a96c568650e4e26aaec552da89495752d50d51a3927546662274f59489214bca4aaccb4bd6293350e3f2f) (br 163 (k 7 14 0xa98aa5687a3f510af4995699a2643d2561b148aa924565a98d0c469be25aa69dc4b7528d22a46d4cdf648439bf6729a6f9154c9532124a90d2f1207d5365e4eaeaa5aa31537c73d3fc0a632146ed22669692a8da3f674be9335) (k 8 16 0x149598c649c7d1516643e860c29391b6723e8d93393ad35952c6496949eab2143ed6ab1929590f4862a2ad8b5310e496668a89fa86bb18a64977334550f90b0c9aac6193512b73592a8652c594d632233512f4cb87a262f4a12d493a869aa64891e454d4332cfe938e296b241c6a2a1de44e9214955aa693596c642e95a4997d5349d65aa62a1964391e6389755a4c5e9967f24e891422d90e4b9565e8bd65a7496996a497abb998ad2a41ae261f52d0d6873190f25d3756d86175654b526af04bb0d1324d5e96aec48a5656976c711311a2aab099c845944d31acad234af58a11a3ba4c9f08d4b526c7126cb0614d55e65e8cab14949e0c558932ad8e65ccc5c55637d0e3f2f))))))
(br 100
(br 105 (k 7 14 0x16f60d4724c56a5a3e97b1f0919e94aa6a5a8a8a9cbd7b290bd8fc741971d8f83ba8e94c7d269f096b165e9aa3a49889b1444d8b1f5551d5689753d374c62a43a9a47d134f9155351d1669f8dc5c8aa7a1178a9d55ac7) (br 111 (k 8 16 0xb5a86999731f065dc49f535535067a26ab8c7c8323e4fcae5e90c8c9785466b5926e92cbca8d2cbf2b25fcfc9da5e49557678f8a32fd2f4844bea2bcc553310e91a5f1f95c74499563072f565213024769652ee655887b392d4ba8c25cab52d4652d9bb1ae65311abb8ae495598e98c5d91d5fcb923d5635ccd238f88aa8f3b4b4b3a969089b97c7e6e17a2be2a2734154d8a8fa8c99e4462dd45da3e62d2c62a3ea9cbe57170a1aec5c6f2a1c5421d3757976c515e63892a4c9d31515b8c7e46455334f849abd1f2a695aecc727c2ec9d49493a8a668fc765e2aea4a5aadd9d8b5e4a89364b95357b14a28c55de5a909258ec7c5492e4293a3a96a62cce2f13) (br 139 (k 6 9 0x15b154d656475539b9872f23b1b10a2af2b4dd3a8e88aabc851674756859d3a94a3aaf33ee65f5471534bd3695a769325) (br 142 (k 7 16 0x269323fa55354f414644b2d9eb508d26d616245d6593d47a364ca748dca45d41aa659627ca92ad2a30e5e32d2f5e9895ac5432e2aad2525d99e3482a52712e8db3a7ecf07b67a7a9d4a4ad65c9491a6a5153f4d445b0a9fa948f2d6721fc48cab51a74952345d99eb523e4a08b26caf6798c5317a4ea8c51a7cb30975a95e5ec8d962767f4fd5b1f2524fe3e196979369d8a8bf2bc37b2d7713) (k 8 18 0x4d8caa35ea8a28d8b3112b4dd464cc548ad4c4295ea48b514d972511f11e65aec2a59695b3c2751e4b99e468e28d8c342b146298667ada46a944bcab30d8aad92856cf57a28d2b47cbb12550e3e9d29492a36c50cb6798a8f9328daf66a19e5d98b3590943056e24992eccba1c4d3d4ac95a7b2f0a5654b94eadac684bd5e559867514a55986c5568bdadb719ec962b2324e9ca5e8d88f96698aeabd0b38f95330e571b322b6ce66a23f354be8a52889a6e515519ca8d351134c67aa3c6d8a11f52a744bd968d1233d25e51a3e468988aa9d2350ac592893a8e61cc5132272f2625988562c962b29)))))
(br 103
(br 108 (k 6 12 0x5657e3a956232cb2fa49a47251a445952a35a865946b546c7428c855a972a512b4be3abd0cb14365ad45ace5258e97b0d) (br 111 (k 8 19 0xa327cbb2b2a1a1c3aa2a5d98b21282968a92e66b3d869378e93b514991469bc7633231195c5350549d5392f4694d4bca6a3aaa2994a8952e92350d4735d645655e539525598e7914e65951ae8b52acbd9fd2c15e4fbd8c645a8c52cc639a67678ec7c8aa32a78b90d24d56717f2231f464e5679ba4b1d23b198fa4f2f26e04e57a57a0cbb23d47371ae1a2144bd76495499caaaa3cd424d471aca3b1ae6a5a671d126578be51af63f17) (br 134 (br 139 (k 7 15 0x469724ad7b1b0d1a0e564da3e2d4c553a6e47527514992ea60aa48faeb6992852d444d14a895e452b16722fea753d3723c9b8d83395e96c951b24a9ca0c419769b083b3a9ea713653c7f3e194a52d4c5494bc98b3946f2226ca72d24c9532511e4d94eb1af2a3a3f391371bc18a74dc8f26c6294a4cce6b2a3) (br 142 (k 8 16 0x4cd1d5911965a36650992251b1e4a3c48cb46eb24ce3335132265462c953251394f4a95666a14e9ecd465a37591e5212a861a8ca72a52146cc7328bb29ca316469146a91473992a340a92654d5f94d43a75969c8a921c894e64a7527a228aa328ea17e3c946994e9f427492aa4a35f8a35798e146a6c64692a451ce45494d8ca72bf60a9446449144891a582658cb14765ce4c19e843b2eb20be592a48911a4f5528c8c2449a441a95460de4f90ea9464890a92849d6591e75146a55fad43c811275321e4999c93913a998d9594d4519615f9429c9643e942491a42766aa284d2ec9d2a92322a65965444d275394f582bd) (k 8 19 0x56467099878cea72dabf9c4a091ab2a4e8319141a3e2654f472ed370534c8d20bba2af45957257953350972649b5e9425c95e54a14b2a6a3cae28ca76b25a887a5a8517b351595ed1515152b5519414d4b1ae293a8f4d14d2a6868cdfc4f9776b0d254d867a2154545446d044da4ea1a2abd90b2c28e9a409322d48d13a992a4b94666a0d254972252642a547ada08995e57a2f4f25048ccd4bd9eb0465a9e9b93e565214f57f5ce1f1b1410a551cd51228ca51d5525c84ea8d32264a94d72325))) (br 142 (k 8 18 0x1196593560a365d0c1548a131260a6acb8c8f275131658ee57a645f8b3a7e94d1c112bf264a3c4a333548d96465292655e4a51950c942fd9660c7c8f8ac8722291b19225296088fd65792a6c2236721a450a8e4a2fe5e50d2328c1a51a9a95331263371529ba724ea5325143ac9439aae651c659614698b2cbf4de36b50658e29554a5247c9acdd324d65e4bd295ac544392a4ed7e9c89b9784a582a11c4af92a365184ca53254e4b51169fa4622d46c18fa944e52f50e8e46c964e4991fcde2726f4d8999184aa64799a82d53529547392864ca529ca46cb3063ebd) (k 8 20 0x46c8d1711f46a332911a2366210a8d978af8ca2e122a2c7c7d4c45663e8d948495196598242cbd173acd410a2148e57a868fa748f9428d26a8da535d92a942364a9ea4248d2f9a84e8ba46c95394be5252830d4794a473d5755511a8fcd4a58d850a768fa7a8d27ab69753515e8fa9546c50b2a4f2351d414eca1a36524a4a7465b2e95a6f5160c50d37acad2a4d95474f65f350b1b2d2b4de6b5523697c5e6257d272aa32d1b98a7a4c66f359482e66b3127b29a2846e6aa30cb9a9358dd8c9ec8d438f89ea6ea2ca52f2528da733162af4958294995ea469acac5ca57432ba95cdd3d137948af9aa7b1997850f3aaea7a5acd42eaf44de6b2b46495c8ca5a6eb5a5e8cca59645cae97ec6afa42ada65ca5414f64b15)))))
(br 139 (br 94 (k 8 20 0x9ccad1b4de52a3cd49795ac54749bc548faa25d9416251f1258a134bb4cc0d4659a94b514c9154cca8aec51d51ac892c52f23aa4e556a22ab51515761fd452aca0c7cbaa62528935162a6739568a709b3354e991355d9e44cd4e8f9773943c534fe2aa6a4d91326d76af6083893715097acb1533266cd8dc3447d2b5450d4d58aa393594a2a1ac7749886a5f1f4b51d4555a21b1f51c9321a8eab6aea68a3b1493438b34dd4d4750d8d9824548fa4d3ed3034972ab1dc4ba8c49a46bb242a58bb46a3ab38f90652cbb16751976475671f9b834a929c8a6bb1471f25caf22a99a7c51a665f18aa593eb3ace562bc2c8d2a4932adaec9d13a4f8554b49d5dccc3c8bb249392c8d2c589b7cd9) (k 7 16 0x8dd25572859b2954428e5251d652853b66a74bb0a94294257946979298db144952ba0ab2ad092a9e8e94c742b64b152e69d8bb283153164a4ce7214f674385da2a62c9456d84c14e5464e6b231453ce59a25aa7276cd8dc3421e6e97b4c43c8725e4a8ea5ed9)) (br 97 (k 8 18 0x1828da7d4719a9084fa7ecba38bd9ec744f63a96cd429d2530646c72bc49d196591e9fa360cba39472753851a74bd9eafc293414d43159b2992a2a4957386829cbb5ecf49ed4486d1d152829ac968617ac50cd92ca5159585ecf49ac948924b2945596555352728d8a94e5970d4dc274a5578bf28d972513a568ad19a56a5f194e48965a760ad8ca4a9d2247d578795ecf4276322764a32d374ed1a5297b290bd538a79b8af47aec908bd9a95256c563b0f065c3e3a9789928c92c3d394bc7d2f57ed9035a67239797ed3) (k 8 19 0x2b45dce426d763fa649d2bb2907f0e33529d462cd3b48d8256855a9e8607f2754659a7d2365c7c265299daa697cdc2db434dd1b32e8ead9399e8794e84ca7655ce454672ad15a4b8669469f4c89aa7d3b9ca1ecb05ad444d4f672c18f8cb0cb4fa46a72ac658ea4ec3e4e15651a9c0fe99658f2519569d5fc34132cb305398f83faf6afc7c29eb291cf429d5a609967504c6a2b6d1e73891977928e91a6455ca52f15691936af9962f24cc8caba197797aec2c9823c9329d87c4c4c49893aaacbd3294c5450c9c947ac8d2ab0951e4a3aca972309759f22da93959e6f2f2733b8f8aeace28b7115f3f91c7d33099bcb5234b13158992f25e514b591de46995b7c9797ed92520be55d969f8f97ed3)))))))))
(br 115
(br 114
(br 112
(k 6 12 0x9792ea32644991645d293d9635cc41d4d432629307b5fa5f235b891a2e94afd2f5193a12e852dcbf12eb92744caa437a5ea361c6c2cd462fd472663713)
(br 137
(br 96 (k 4 9 0x5267a3e99b3556481264a18cd9aa4e5498b11) (br 101 (k 7 22 0x99444514d4de1fda59f63d7f57c4b9fd0f2fc4b94e5f97c6d21e5f9ec368fec789e3d935446be2fa9e2d4a71b57f4d25a9a927566225a43d255279094f2fe72a52522a5276494b1515d21539245155184450232a5c9d2948714abf28d6a22aa361b3c92aa69ca4ea6a22274a59a90d54b3e44535bf94f63c9eb7894a8e8d16a429224e98c5567a1eb3) (br 141 (k 6 16 0x26a1fd7b55d3343d524553a5884cc454a5cb0c152c32c4b52f8fe37a1e9b27c2531f1bd0f61915295625c96aa30519374d3d8a34e52152a2abf22a45546c7) (k 8 17 0x4a46193e67cec4b5179da9212f35908c9b4ab79537b6ad8b1223d92eab9533b94886b254d19252cd44b50d9dca672a30b0ce5499aa9a2cc9b27645a8e52485394a5353885996b29585453d84d91b595345f46523686afca5274cc9429cb61d83694b5719c990e4a74d8c329cb53589960ca7398af33c2749925d5e5f94e52b0cf619e7b10a338f656eae6394e9b41894a1aa9294298ce4ca6d1624e4d9522a5336b099a59374319c649864694a5396a549ed262bca926c8b09ead863d2d5b22cca53a157f287570d645a6a628fc4297454836dc55b4299c469321329d22cb5a2ac227652869ed6614d5754525ef6549ec4e93940a1b5b12ea296d9c94eaba6c54a2d4711))))
(br 89 (k 8 15 0x4bd96a5937435cd6356d5325a8fa6292ccc928cf9acac9a982287415b4b723535928c190a632324a98ab6a98258a2a74c74a58743978a1d152954e4e8f95d2a51f28698a3e2353549e4a53d2c93a6292ace8fa2c92dacaf897d2d3949d1a27552cb12733d5f4ed6e661f462952264a3a2a74a28be41a3c47cbe41ab7530a5a349d5369241a4b2991c4416e54d349d948a4ada54a4eadd4c9d24a93ca6462752961836c9cc74ad0f65c544a55193827a7e67c9e868785498aa1cbc536821a4a714e5229b4f97adc5490f4bd6e93b2e5615b32e8654cbd3947d870d) (br 101 (br 138 (k 6 13 0x87aa4b749c949933b13a63d6c548fe5ba2e93d4c29511549294bd314455b127675bada274a593c6c648144c954932b794936538b75298e6093b2b) (k 8 17 0x12909fa5b4354d3b4c4cf94cbc49ac6bda8667d770a73fd8c87bf8a54794321e5e67cac9caa24c4cf94c9c5365aa0a6a29425b5157d4b5920454a4ec9505359889330c5fa8a6396a5cd0ca1d4ca199eb3a633325e67cae53170a8a4f43a09434d52b94a63251294d686b5aa664d279993f504cf4c4a586c849da9a4bd4d98a4223c5f57d2f2fc516bea1a4e5566b314862ea4c6c2bb314b52124299ac89b29cb72e4539825ba647512b9095196a62a5a0860a9446aa2a931c54ade6a2a48d161a8a92a0cb5352630d64c3c4bd264bd862ba9ca8ccd2fd2714ac1117b494687aa490a1e97a6e5064eb52de862972f48498a430f29727b1887a5e93d0eb64dc93a6ea0d0ea63055d29ca52d5271295371629b294dc9d1c93156d3729aa6661525196a9714e890a928cb5c19355389f31155236da2dd272794ea516a52b063711)) (br 97 (k 8 14 0x13b26cada969dc9492a6451cbc53b048fa6e2bd8a4a5521ad370f64e94a67afc294b73d8d6830bf8b8c70e5418fa6e860c5359163dafc62c7c28caf3d917370a99b8874e87b55e529b91c444c52153ade15251cc5215f8bf5fe869794329d3718a1f66aa1c7ca19bd8f14e4863f6f0c51469a8b93194afc9bcbe231b25e9296e6084dd6c3ea63372231f8d862a4abf18b3747e4715051cdd1f97853c7d6e252a345c41cbcadad611b1f4dc4420e5eb7a185bd0e9627697a9b3917e98a5f11486370d23646e3e4da9e13a5894a549729b2be8613635860cd44cc463665cb911e76a7d0ca722d070f) (k 8 19 0x98a528564d6f304972a433c87294b12d53638ada469524a4735bc44478ee8fc3c5bc545b8b729cc613f0f4548bafe4616a4897260a9c1bd3653adc86a22bf518bf1af5fa8c23e8a94e634dadce62fcb718c5b9cc4450d45c6b5f89b12c7353a8c51888a2ea35fc8cf631cad89da43174450d4dafc8f32e2391e07b8ba6d7e63d0c63947374184ca0c0eb111b57e4ca1f2309126d4e6397ea345c6c2fc2531143493a97175f9324556e4d51753a6e36931118d91b64e2f334ad51))))))
(br 112
(k 0 0 0x0)
(br 105
(br 109
(k 5 11 0x57a194f23454287354a489ce64696a428a8bd8fadca3a9e32451af5298f91f50e6725)
(br 138
(k 8 17 0x10d4e44f5398f8b8c6d539ba4a9993920e5e4e49f91892b364f111712cd4abda921fca724d232ce9ec453e044926675a8ca96942a5176724bc86c4cb349c9ec45064f4cd28e4f94232afa9c887aaa94eb4d1111d59a254babe889d9e9a96a1b290894f8b54cc759c88326cb33043aa4aa49334a9068fa3841a274723f392b85b4cc6d28cc24e4bead2b89d4833581e68e51a5f372369796e27cf651c4ccb07519e8e26d334fc7cfebd10e44d1f46d2a236b54094223ccb5288f2dd11102429523c9474bd714a52a516971b12a1b4bd6dcaf4ce5f2327b271675ec5da697a9e8cb86c4cea444554daa792f8fa4e0da951e47b4d5f44bcdb6d12f2a34d8da4f3d4b42949cad65e94c352651d1120c2853635d6c5bab651a9c5b9469c8b398663d7c51edda1104574ce5e46d394bd53a3a231f10acb21cfec9)
(br 83 (k 8 18 0x12212ea5a22b799657acd924fca459e724f8cb64ccc9796f47046cd4a5aa9924d5592ac9cd3454d7f27d92aacec64cbe7a4d52f6b8a111e60e2d5529ab69822bd7712f4625d935df165dcd64dd9c60dfc1d4c9b38ee4fc4c60d6c6092ed7a386492367226ad9ae890d7b38ee971924193f3194c6cadad298a8e999312633d1024694a59a5e9ccce6a4d5476495b32d6315733889af0f3069d937a68468964fd344d93e25a1f1116e53d3747b268e4e4246ce9ba3c5f23651abc65d3c99a7e532313d635825555f0a93aabb4714a3aa673927e9a14a40a7eb22361fd6f4725e51d8d554e49f948304715591a6696e599d4335823891e5996e9f8882d8d69c8a525e3688a3c59911574da4b92aa30b7abe1b8ff4d3690f91966b7648ab56c4bc6daf1f) (br 73 (k 7 14 0x46c15e7b4c6369b2628f2be93b2c65916ada974f2b68dcbca6cdc48622a384fb2e6a59c64cdccb8d91b97cccd73061929ca3c9f26eaf19657d3e522429bab6a7ca68f23054d21a3a34ce2dcc14f890947294884a52fa6a464badcc13a9394bd1b408a688e4dd1d23528a9ae21726b26cea258b3472babaa67392b64da7e221725096a5b9ac8f06d4a97c4a8ae9b649af1f) (br 164 (k 0 0 0x0) (br 143 (br 58 (k 6 12 0xbd254a12dc9f16e4fa5c1926d215112ea4225e8f1c4852792aa5222a6911b4aaa50b04d717a57e9a429825353d889ae2dc549ecc13342a2450f35f42534853045bc44d7c59113048536a6689) (br 53 (k 6 12 0x105339c99d551534daee6193129497c588299b24911930f35c535292f4ceaa8bd295222e31148e1e255ae89) (br 48 (k 5 10 0xeeb72e4518ce238ee2f96ebd222c135c9988d2f533338cd304bd2cd334f8bd4461e489ae89) (k 8 20 0x1391cccd35c8898246d25306d213e9cabf6719d53a689557521989af3d14b8da869c88d266c99794d5a531a39af510c92449f35d2e1b553a69536157198ca423481294bd554ce2accd2ccc12f53e5657d59511878bd295226ba4617a9f43c5ea44d7d089f57c305477158cb8ac65943c9135f1626c60a230f35c913692f4454d484d799a24234f6988648ce48a3cb728d4a444d76088d204afa9460af45ac444453e878a548e844fa1e48e2c4461e489b45ea22a6cccd7448e44fa52489ae4a4c935c8243cc935cda484d7998a33046d35d334490c388971b4ee238be294a3146bd1b5366b88d2045ac44a52f4304c74f9228788e4de2cd74cc6d44934ad98252a6291a6623cb333844975211047928d2213ca348c9e99b111565b94a4d946bd87879648b32adae57)))) (k 6 12 0xa1a729dadc5bb2d1105e23ace2f8ee479966bc6c98a7aa6a1a90a372f0972051b4f92210a88d6c9ba5b4d11a5eace722151124a8890b352d3714868f1314fa3ac6488af9c93f23)))))))
(br 109
(k 0 0 0x0)
(br 102
(br 107
(k 5 10 0x12729a50e7e27ec556ca73d92e25d571b24c539514a562a3)
(br 137
(br 135 (k 7 17 0x89112112b74b57b49d33154cc4ce86939369d23ea713255982c522a5398a6903ea662a1f543909d48fa66265398a91548e42a4af490a346294917a50a9d3d3145e9871f608c132c3da36d247e47350b952646494cbb48a32aeb625a92a932321b5b32c4957263da51232ca4c952f8a8971969dc5465c8e42b1) (br 138 (k 8 16 0x16928491cb54958423697a4d6e61a4a2452b27d9627d464e4a332d2513e0aab73156d9ccb5a525b7d24ea14c82ae4e6456954b2c1f50d5a5523587d4aadc993aca427d4d5b9969286096e62a4499a0c93a669f14b2bd6e62ce5322449d16e4d855add5e998578046b47e4e993ad04314499c8d23c925a484896a4aadc4f922a394894a929cadeca18b392857d0c1ab94797a4a2c63badcc54ce73414ca0491abe32cc128ea228e4e24e3e97f412d4224b59c8d24c9456ebd24e58d4b2ae9b2aec323f255b9514ae5e0c55bca45bd263624f6f4bd4f21a9f2a2a4cad9621a8fa7d46b1) (br 144 (k 8 17 0x19651d5c659464cd0c3a91a9ace52511f53d6e4f8936391f57c63abe8db3f2b619564e5462dca3c4448b2c51d3388cad2516eb5a8e9da829a9114d55f39b489f244b297a9da6aa0ce494a772bde8a330c4953512cb7559865199769d7855d6e9932d1b16946e8e4a53d95c4525d0963237472feb7a3eb4ce4bfa9f2bc9a5c5a5399a93224b474e6822af6988911369113de1409362a8f115797e2be862bd4355c45c9d6e61858c9d962244fa4ca72c547232669e82d1145d888b49443d194c33a92b2dd47546fa0a2d2afaa0986759a8a747d7ac1) (br 141 (k 8 20 0x2de9f47c88a575f1392d55e278de51e3e28d3e2ff291bcbf57cafa5a9ccbc94d1c4e652a3dc497a8f352f4f647c9f17e7b218baa5b290f6b8a6a5ece4a22dc3e8f24da1488a64a3ae24cc919a9ecbf5b272a48afd6e22be932b897b8507557eb61463dd6e524c95bb897a6d2b65e9514d448cb6524d6921751d652b8d6c992f672272b6a93355c70a8915e4f92b2449f15e4ad1ebe9793944599255358f85b95e5fca4508d6a70754f6529ca5a4693216e9f2bcbf88b14f64a456e53470afcae5296cbc63652c8a7ac089996d8c50d2a97d24a5a6e96ce5714491f15f2becea4a5651d3350ca495ad52536d348f93a6283287abe893a4cf265c457158447cc53cd44cab72a6ae21e8cb393a8654b57d5c502445254c97ac1) (k 8 15 0x111304a32ac252cb4ba4660a7c4a5354951148d3f8d2828889aa8b11545416289f56c32d3f2394dc426ccb4b886adc9926a92b2d1213a5fc44a2ca4cb91888b153d494cb60d1c24c3a97a51a249d94845adcc162a44868c588cac1964c93b26ccb5ba7e522eb293054da492755c5465363a089f31458e82a891b3d09932d755853f29b8865a5ea6897b191329252a0c7d222dccb3153d95cb426a8932d239483d8b74b99691ca54d468578b74b96747e47295353205b94689ad95665a9a32d3591ca4c10a0adcaf2a4ea13625d16b7949326089930556c521a9ac7e4f390cb4b9120cb5366b3949582445355268e958cb132c14ae5b33)))))
(br 135
(br 101 (k 8 19 0xc358d3b56d1b48c11ab9254491e57a8884fc45322aca3408a94d5112343d27d4e30846ae4a7359112f5352464b93f39a9cea2ac8f136b989b4448156d2e609359fa74fe091ab29cd0c8f5e93240a75133d09ea5cc148ca78897a26a9da093548e722acb949ca74d4bd92a5a1359ca74994b54144a633326a4d5472b68d97c2a5272fcce620b74ca924313a5c944938bf2d26a93ccd479191b4b53528e998a9639024d4a94ce3731123a3acb2144ac49d93ba4a6225e98aa56d267272dd234ae222dd234cc99c9e8249c9fadd7b15) (k 8 17 0x15b088963234c6ce1ad0d4c6b6a717a889629d132c52631f31c4d55f2345326e36629731ae662a49aa22a72228db1498a7e91ac492ccc8897b159589cced334ae9e48d3f26c6b0d6929314968eb11493593b46e8ec50c14fd3a3596333a18306ff4349460a631b13253c463ec3053a2b6756d1f9188fb0e8629cb3a768fa86c3998b14d55f50c5badaafa875b2231f8da8cb393611f2551e4ea5c7b3068626a99b049726ca9a66a72871f193293312fab6da55b25e225dd319ab14b1029f16bc98b494c53d4e4c75f6229d97b1595853b049997b5b47d31262609319ab14988a3adac636ab))
(br 136
(br 97 (k 6 10 0x22b2318a8a8f31b11f2de2a9188f26ccb29e372b22a9c95b22a25d6262d1c62ce6368b99c27e43c852e57a661524d66ea11e436a342666f91252a68a7b8c8c31da348656b8df63683) (br 81 (k 6 9 0x47d1532c7f22a3f96499a722c4a753539918b18da0c58e468ba3e2c6369f097305154f9159c89d4e64f71) (br 101 (k 7 15 0x48553334fc6085f96a8d13aa94d66625c9996b234c6522667527d4e4cd3f28f235882c8b12651e3ea62a92d45a932b78ac6c3a93e609161fc959529748d3a246656642dcb991db6520419e5414caac9d31cc1132b7262a92d62a4cc4ae62c5c544a54da3c8d63270b64b98e4548accd279589f49ee317) (br 145 (k 5 8 0x57a6f4750c4ece48aa7c5aafca3a72be8f25a93ea7) (br 153 (k 6 13 0x11f4dd5b11e53cac8350c73b18754ad470e69f26aa3a5637cf82facea3cac8f4dc41afabf57c6c8aa626088f579724b98e22b4956d395054d9bc9c22a939724fa3ca747e5717) (k 8 18 0xaf5ecc747c25cc151d8a0c73586e4fd2547494adcc62a12a5cd4d638fc9c47e4eabce44564f21272b888faae562b68fcac4ac775589b579cc26d214f8eaa70ab8fab60e69f5394ec612b39a8f63c188aa6c49d56538a75798e454c1399172b13b7119795a3f6315b3058a4ea528a929576bf3951ea619c8a98236c9cc71cc628d64e962af0a117e8d6293a5894e9b418511e48d14e47cac1ae3e9b8ee4799c3a8cf4718e8318e0f26d4683daa6670b928a528baa69f5a94214315d289bc553f2be3c91a41e0d53c889f22ac713e73b981c8f254a7efa9b49c6c4346749aa623f1512131ec6306a631c2a58ab5485271b0264b98f8fe4553147aad264551f31c9e560c5276c653aa647cb6a6b2b0f21e8ca469d5271b9cd2c47e4e262a6ca462d6d471569d2c460c7e3743))))))
(br 139 (k 7 14 0xcb094b2e4f2330ca898b1b0994c4bd0995f946478a353ca63626424d6b2c64e2c521b6952a8d545899c91ad6534c126552a89369f6585ec6c4a63699293253052312e93a6691b2e5649495a6c94962a93158715) (br 141 (k 8 16 0x6d4b68e51e42a8a629da475926244931545628faf44ba724e4a3449399fa46256b1316633505a9433916b493129287157d534ed7549692b09615252598ac44b6929ca66e22e2b70a3aa8f3496255f49caaa8e50a5a554a3cb692991273155f30b329dac451d624ca5b61272bcd469a5e567314316b665acf2d2d44d9526294716e91a8f5329371ad85fdef16136a895262afee6146a2a65615e451e465bd257b267536589923c53afca316e518a4bdada68d6e5aaa299b2ecf55171adae64794e1d6ce16e49a67552d5973116f2515258d5311e57a7ec35b93216f535596d544b765cae5315) (k 7 15 0x25e8625d3a58b2c4a5412c526b5833a4d53a38b751e76264b11d49f0bf4bf16a7d1d6b998cb2f52518b32e8f4d95c542869acfd964a5461a32c2932c597293164e15e4badc5bb149fa6c29e72488832449f5b92f938b154a8c5192e2c458a1a9f25c27d62a304ca7546bf304b59392909f93a7e99946b15489119c86c9d3f06b94a1a479125ea5d6ecb8ac8c8a91595a471f)))))))
(br 99
(br 135
(br 101 (k 7 13 0x11b35a8eb7ddc5263aa0d6caca836914335ab6a3cfc13d52e5ca0a5e88e0c4ed94d6505775a4894c492a62bbcf6de146c2a2451116a52b93b25b175945bd06b656d3f4ec98a23835068eb10ac903514e66a2054996854ce63a57d172ae2225a71a085493e45a9455acc14aaeaa62293a8331588712263c9468d2a44296ab144ccc13aa91c49b5293e4756e26cb7a09492dc86961b8aa5624ce2315) (br 141 (k 6 13 0x51c4c8f26c89936a8cac8ed6c4e490a736964cc14fd319a93b4c59213561dfcb91d6231f14741a2644d4655ac430444c77609371d235565291f88962c5) (br 137 (k 7 15 0x256b320c8b19e44a5648a3e8aa6c438a555a4a2932d515250912acc34694a5050b3923a92c859e47440acc2ac4733ce24da941bd6655a353a5456113739495272a62a08596a425293b414552558a8c9aa3a928a0a3b39585258a89cc7455cd52f6293b146a4cbd2558adc3167a4e851b3d1513ec52929ca75024d4b7ac854a75150c6cf149a18509d67254b163a22a5b98a54aac8b08e67a8d4ac1) (k 8 16 0x23e67ce52f27e14a9b14a6b30492acd3f242758f826d3a5290b1102ba74a129536a30ab41b059e16e51ced4b2ad63431828888d479060a9889ec8f22ca5ce52f56d3b15243b05662d69d33d1f2cc61a3f4b56e8650ccf023b3d153d93a588d645a76b35185f09d60962b355ccc3588d25eb147d154786b5b85ca931111e33c94c108a9ad1f4badd662cc8a98b1126725398b347d1533cf649461c44444a945586c12dd0623eb71825bacd1656d1523e629394559e38c448f98a8f2dd36454cf23e67a2a7111f9aab22a62252b048aadd572b))))
(br 138 (br 137 (k 8 18 0x2bc8364a529b1fd270d6a59064b9162562b10d5b52c8b5788b1acfe8f9272bcbda2c93cad9f0d6579163fe1c494fe27a9e1ac4709d5f4b4993b5346f0de9da572f22ca5a7645a4f1f5992723a2850d2d592af23a64c7c584a55045ab25392a3931798749d5f2f4d84999d2d1548b12594a9a52a3aaf272a694b8f1fcc991693cbc9ca3b1f55adc2d34716f395869a535472ce5f65e968c7514ed922a5395863a2a293a4c5792d978af49adc2dd266709bb398a7124e97aacc3948afa4c6c2dca94f8b8971bea6f2f59cb393693896a14935bd04a68ba36ca50d5259221a4da94448fa52adca99c93946c2252a52adca98ea8c979490eb398e94912d52ce69a14ab749e8212a692745596e5995275949492932b21a9f58b2ca08b716f4d1d6724e51248462a421d4a55bce44f46133d8b498e896c7552c1) (k 8 16 0x11f24a60c9c2dd56445822de3a0f6275671108f49d672516652b062e3055b2dc4e4beb38fcac2dc95b05664dcec3264e9ca8c444c12a65627e60aa2b718764cbd3949490a7288a7f2b8f854c7e66c30a51a54d2c529445523192b4d8b328c56d66a39294889151ee656cb151d2c51e97531295368ec6a3b332768ba9a2c52188a3b2b93b2c27a856491e55962137112fc5fa52814743a97e4ab24b14181f706b14451d16e20d274ed6252d4d96162558b9ac51d4453ecb47c9b318952c4939ac772fd1f5dc9497311c8f0e32f47cd6474c99e83d91c4f8ee6b14a7d1931f4a827623394a51d14a5092ac95fa6c62c9654d73938952fd36cb49895abd3b32e664dd3347ccb24e319525ba4c939369d1068f992b151851adc2c4a364d44a91928892a4bc8f51a6c479295d54b4f53f4bd6e2c552255372b15164a7288c7d871b)) (br 136 (br 141 (k 8 19 0x13e57ddd3f1125292e988b5bcac41d68e15f472fe9a53531048535b4abc9f4be263b94d2265f52c779b94d1ed7e20e57470a5d1c678997f79558b50933da625291ebf1ad134db1432c8b3a82a6d260abcbf4bd3155a2ea68a332ebe51d2b325622bd2f0af2fd2f8992eab62ccc254712e526a18c6294b926e2616e958cf691523cd35312269b93e95b0458cbe4d9ed562e49f325464ac54b25871f2ea5aa8ace969be84eda47bb68ba2d2a2db4da5fe7a2d36d6745d5f70a635355f49ca969acf67e5d4c51b4c9943a5a4eb516a8516b9917f8d18a4296b395169a13665ad66329) (k 8 17 0x1822e4b7315672b28c95a6ac305baacc112b62a3b83a390e5a49711d62b04b315fa715f83998438c6c1dde7a13eab69c8760e3e2869aafa25685b693b696148f97e57ace5218a388fe4deda305694a5394766a51aac8ea8f4b26d2b67c4cb1aab1711651e965584cc608e2cf4a45b41937635c45191f4a516dd92947d3623ec128d5605f47d825baaca35ec9bcdce4b49695af36c596b6ae834716a54b2464d2e264e48309d41b051f2dc5b962b30b7315569b19e33d825bc4e5658c8b14355966bb937afa2e9d13a5aac4276da5aca59727)) (br 139 (k 6 8 0x13158a52cb1739aa3a15665d456214a8ea6d8b1b0a0d0d255192b4cd965352d60860c74cb4944dd8e4313) (br 141 (k 8 16 0x9fc753b4d42aea217f513267697a8e90ac430cb1a38c39a84994661d34619d4afa7661946c91465fcd6724fe431f16e2dd1a234b78e94a234a52dd56c50c94f8b128cc957a3e1868912752e5293122c52c4629624a44ae526d2525149a14cb23e58a8e9a63d7f1b6ee06b449563bad4912a44d93e5f12662830e52750c394a7a99b24b144a14226524d5298f93a58a8eb629a9dccc90ac432922c1a431f3154a062add73ad93d4345898b2d5ce9b2f27c4d9624596e27cb151c7d2e25e5fa9b351028ea745254d085210e4ea1d4a2349395650225e5faad4ac50752466a40ab21233590c7d8313) (k 8 17 0x4e44ba8625d3152d272916652a6290a52b165c9c2a2c11832532e6a978ae9932f32c95a8ea499325a09358685a952b74bc4fb2e5216f4f59e94c74b1a3a113292c51dab94a55d66b71475866aa0852d3ba19599ab3d6b10659a7ac58e88eb16aec114a59982cb26aaca8295c964211f4694aa31292534151c9d2f3142bd5b2ae522cca54f51f2be42b7095a835d5b54d9a87533d1d5049ac7d3d90b0494b2e722d64e4c952d462cd973527264cbc978ab65d052924e5488eac3355055760852aac8e91daca8e282beaae6ac12148ed2e864a4932c56f1fc52afd964d5474ae4b21998c918a28d9e8f9973512b5898a494c1678c94e63f410c94d49b52ea2458b317944a8a62a6c6b2ad4b5b997291292de3a959964758292c865b13))))))
(br 96
(br 138
(br 84 (k 7 12 0x1869d11b3a93a5c439292991a65a14855a36752547d3c8aad25392887550c743e8ea295552852d9c92d554a18eac2296a34d12a3cafa0f275214a59e85599675314a58e86528479224c53e8a54f459afc619448725459a853b11) (br 98 (k 7 12 0x4e561544a4a72486571d0995fa3e242994e54995850afb2b99c454111215733e3aaba485c5571d9c889524d2282a4a72ab4bd1b4c941528a529299a6c4c89a662754597a9226549b0a724e5995f42648791d863a1395591ea2a669a29b535f54516abecae22b3) (br 147 (k 8 16 0x196bd485312bab693b1131217e4aa6f2318945c4c8991391d2d3b18989a76ab0b7cf5134df1223b552cc7251cfecba0a628d941286229907d2762232d7a17154e269d86b5cc971fd9643d5555d052b4c51b0ba555414e8fb114c8bfa5b41534a68fa87c44f3791319ba7699ab652e9e5d53d4848e8eaa097a52d2c5e834a3c9952d85964ac88a4b4b2631b21ea5a37615594b1bc2764699d856605a87af34129b4716152e82a6ace2749) (k 8 14 0x9caf228d26a49871b43c45d1f55afa9ba372b09327d475e6824494ba4c4c5a97a44c4a96b1d5c4fe2c31d9c8cbb2939a689cc4ccba08beaf54dbc868db90b54b8d92d4e6c31d596920e2b0c75652564b4655554138ce54b512468da9a8891346d7a15743e2643c8e8fb8991d04a085a8e97b21445325344f54d4b4bda0a62994451bbc88f2cc28d7f1b4ad0f05a50696bc857c754727ece2f54559c4e9244d2b30c7524c1f42d1351ba68a16967a968a14b63a5ea644acc33f9262926eb7a3651a2672b7))))
(br 135
(br 98 (k 7 15 0x51c97a864fcd49790f1135426aab2067a968b34e9114ed41cc9114d49d4b6faa29ab2b13223e2214e41a3d7d8e899174814e9ab232868fa22107438e9ab1b13955a8a236c4a72812966a266421719ca42a4b32a0aaca4a837d2faa4c6e3a6ac4cd7) (br 103 (k 8 17 0x26b13409ad1f29c53a4e9d35c091409329d1a5465a84e9c54a0aab08be52a753e1023e8d2889324ea8c9f2d68a2754e0ff270fe2aa5d72cb07f49d968b35452d39a192f474d513a32a5a1d63a3e94a6acd41f66a6a98c9ca964b9aa7f899431aa7f9d818d2ea4c4e664d4711fc31a5e5617c2fc4d1f93aac2f51d9c85d476b2b497228c44a9ca119653a744e8da3eaacc64842053a228ba1954a3ecd44e8c24d5459ca42bd1394e9731d38823a0c2fc4c5197225d56cb3f9aec3) (br 143 (k 7 17 0x2a6a1952ab1394ec4e561a8b0b1d23a29aa74307f4b91d5a6733512da0a6b2723a448a6a955c4c4d5414b51d89add2b48cd7132528ea59d3f8e91d2643d96828c95478be7f5e87b46c4aa3c214fe6b4e91d17a3a9c4a9a575f0ea7f2a4b7539aec316e2dd4e939524d4d52a53ab3) (br 153 (k 7 17 0x1272a66a2a6cf130d689cacd51563f916238fa2647f358ba4ab2c9c88bb2d139391e309aaa30c21e90a4d48f4b8973893d25c853f91354b0c4d672db89ace72626b39b78c24292e4751193952b310a4752d356a21455e8b94ea5a6aa5c9694b356a23d1666aa226107928429274895ea22528ba8e9ab3913a96a166a4449f2229928cd554a9cd7) (k 8 19 0x152b7a729da9635d0c35cac4d5393a9322e9021729c9c490aa54a5a8975eb2c2a4bd2858713172529529f09965a8c2869726b274e4a98986b61852d0c7d2a59632c939ad5b95aac2aa72618bd939699a91126552b327a4289d2731d4b4d52925cad28ea433d9a8519569ca973d5b8262c32ccb98e9d465c4459a64d528cd7548851aaa935c8897a6a956519aeb7c188525a6a8812167b3514b4e67ab71aa6baa6f20d58da768ea5a5a67b351324f90e6b9aaa92dede25655adc8e9aea9b2851adccb2a6b60549d4952167a228a5ab33d4e4ba1d45d34a5b350c351e3628e54e86271d1354ba969c913a3af44ed2b2dd868991665a94d7356a2a7)))))
(br 106 (k 5 9 0x15333267131214c58a484bf99a3e526271b48c5396e62a3eb3) (br 107 (k 3 4 0xa711f8db0cb3) (br 139 (k 5 8 0x286abd8c1529d9994e133a5a7b436798b1d13e13a53cf4c58da4f11) (br 141 (br 98 (k 8 16 0x11d27c27d4e95a3e7314e958dc8312c4f6424854597d8c4797eaf23e97c9c475569583b2455e0755797e932994e4f84fa56932d8a74b83faac5b2dc40abcc60eaaf27c5793e5b0b22bd2f3a92b8e93eab3588e94488a3a7518c990892644e2229ace49e17cc6267672fe3a15e6b29e564faace62228e94427a564f876752643aa564f8bf4445fa5f3d8eaacf62dc2490242abc27311c6a3a13c7f9aaeeab418751123e8d20f2893a902444691d63a1063aabd2f47d4aab08355a651713) (k 8 13 0x2fa40943352651d2f42be1fca9b795e97d9e8e0899ad1ef22dc559fca950a9c509555f4a154a6a27c51adc2ea9b3529642d7d4f112fa2e5398e9325e895abf35534a8a9a9cc7454a652613e2f95e5fa5f3526b5f2be712a54e10a95abc9d30c274b2429fc428bf30c954e912a9256275564f69b351522ad4d9aa9e233313d275399aa5a4c9352657a4d53951eb209d3a9229ccd4bd2664226aa189d2fd522fe4eab09f89adc55a9ca316e9ab0e231f)) (k 8 19 0x14b27447666b7a8ecb26ab2a96a32a6b3256c509f95f3d28cc1932b6ccd5251cb39396e62c8cc5947beade566c2445479b82cd3e2ac9f20c9330cfe4ed7f3326a8b1333f8e22f66aa312b4e67b272662d3339a933a1a4f4714a3a97b514e8a309d2e6673516751e6a712a4b714a5ea3b511673d538752f44b95e2f5466319619629d9c6595659d37a5d0ca19996352d46579fc11d99b1ab94f54a348ea5e8d6710a14ea7a1ad399a97b276788892752e862af1d27aa5c448894e96cd6de5d51d50732ab29651d1d99a86ab93593cdc57a4f535144cd3288a3ab362c4c959466182de829a8a2d05355864f390cf9aabe5eab2a9a976313d2f55659916a5d1e271f)))))))
(br 135 (br 84 (k 7 14 0x2acb30a5888d28ec54c908f0f6a32dd176493e438b32151a4ac9b32d1b88a9c58496c8d152231b08b2fd14546b30d65a26222cb4d8cb28d1155ac4c52722663613289ac4d52e4b7559111ec8da9d1311153a64b76184cd3a3254e9913a62c44d559abcd7) (br 81 (k 8 19 0x49d5b04f6832514a64cb52167852d04bd09b49d4b4359ec98a82165ecf224a558864cb53953925998cf4cd158e8a1b3d334f66b131326497a939334f66a56c4f56b4d97fad9671ae96cfa196f2306b22e2653b0cd71362f513539ae58c6c49e22274cfa194b4fca7112b12a2bb82b94e8d57c7f9da4ecf14a93936b6c5433cbd11ea75b51a33c97a221d8eeab27f3b3f93b2acadc5e4f3327e444319669fe2c8ea2297d8c59a2f274ed9e33c4b5568958d0d961129ca925cd04c924b6527a96a664f64b5928656e4a49d3d9cd4c58945274ab54d9e9ea72869398acbc1669d999678f90d2ad9e2ac9b2762b1d8993948467c9c2f53a539629b47c5891252d3b24e9db2d9e33e3f4314e5eade466b89fd44b735c2f68625ca535ea2b11234fe7a9d2a2af8afa9c77ada26a19af33262cba86889af1f8dad4d5) (br 90 (k 8 19 0x11154c7350c2b69723e42cc4c64fce61569d29cf71b0e6a988daa72b4ec7355a2c1ed4323e2223e366bccc444b75398b2315956cc98f89cc354546cbd14e62aad6e3250b1324658c8b48e7e2244f2364c5a19e9cd131372353808955c7511144e25e91a971fc8f22c25d1a3fa9e6626c9d2953f14321ccc234a252855cc51250e7e7315198a866344c4ed6ea1a672358927277634ac4357a589928ec4c9390d5bc8d338a8a1a54a522438a448e9227f1174ece61ea728d49c528de9199240a222546b44cfe226919ac928e29546a4e972a23fa4e8b21a9991aa767b2c5393347d1529cc5479ae514b909f4e98a53a3ca19367b888550814e91e6329c4e8de479564494e4ba3596b3) (k 8 19 0x33c9eb2423b394bd9e44a2a58a648694562962b715b88a729591e23c4be46928f688b3c9d4d84dc96a29a833e4a88cf55156c67ab63dd1c8fa188f6289d223352869791f27314d7998a50a1a5ecf2253699316265454729cc56aacc2148f6293a275631b08ea5f132731135cd5678d5628d55891145d138a88aa731144c17335315254c51195b54d799921274918daaca29922668a864c54714d65f2b2cd4f48c58a6662a734347863214629319aa5f2b31695a667b25e831239e98a51d2358d0d138d84e9624a98c31a146794e711064794e7f08590b15158889ccad1b44c2672b214633589d4c51e59d0d3209942ac495c556ec3)))) (br 101 (k 8 18 0x11e2fa5e5fc6d4b4ad131130be47e252626294b25112454e0fb1b44c96cacc943562a92262c513549fc44962236a6a3d3615644962a949652476c2908a932464c75299c8ff6d17ea78bd3252e1acb3435461523f8aec929a94a3a5d25e8ea526923a948ba932ac64a56b117a168bf9d95654a96361927306d64a3a958ce9325cb30ae8e91b4eeaaa38bd44476969f96f4bcbf17e97b0693049dbd5b4bd3f648ce95d4c9fc8e3646e26b70948d23c91254e2c99d5531316d0c3562888cf528b35e83491233c932251eaa967495e4591263faa452d334996f298e94b5954d24311476564a45905d8e89a869a45fa5e8996627646b596ebd2924496e54a952246d5b4953113136882446922ce3a99d2c52c5d4788e59e44555318da6ea2cf447ada96a629e93d1eac5134359327) (br 89 (k 5 8 0x49c4d88954a8c54a561532349e922a6662a49f53c444e92628e4e49c7b44ea325) (br 85 (k 7 13 0x1254cd392daa4a4a4a8a5538934ce6e2a5398fc6c19c49a4e8f95833c6e7214f1b47c718e89ec6c8f4f91747c27d1e3baa49bc9e671123688853c44e62a6667b06b256369dadc47a3ea323a5ea522444094a672369795e8fc756e0fe5b9531d27d4713) (k 8 19 0x739392f4b8735795f102c3abc3269a92c9d26b718a54894b24526531d5b894adc63338c90da3eca50a0793992e324bd579ec44d925394a850398c72b11286b25625ea3c1f5622e8d62c42ea3a5896c430ba5899d2614e8f9ac64ac4e629d2f2c4954de4612f5f1bcaf4bd1f89adc3d8e28896e2a54a1ecb75e88f2dd62bf4dc6c4dd1f8e865435414765e9285397e9b92989adca50f2bd094a5f5157c98a1aa953897a9d6e45d1d4466e24ca74792f436268fb263614a5e93a9b23c3f926bf192a70a54d8bd5b9531347e720b749cd7131dc5b952bf23d3e3249f23e5f8b72268f92598a52c94e54f1b9d8bf44c5faa5279991f1bcaf2fc2bd0d47d924dd1b8e93eb7086b254e5faa44da2664c9e46a3))))))))))))
(br 114
(br 112
(br 111 (k 5 13 0x7b598b34992e518b95fc8c9f162649733b24695a3e41b54d72dd2f) (br 107 (k 5 10 0x13b0b956c8c56cac4dcc32e6472f49c97c656106f2fe463d8b94f8ad292852478155d871b236d5) (br 106 (k 0 0 0x0) (br 148 (k 7 13 0x4bd430955fcb98f90a322bfa834f2d7454f55996897ab22dcbbb1d353d48d45a4c6c30c9f56949a185fd4ca7ab2af94da4b0e371316e5797e9fc3ca2a7a26731296caa493f9689ea6b1f1453890b2d175c2a47498d84b51f52adc4bda5314fcb32629faee5f19) (br 140 (k 8 17 0x2648d9724ea8c3da46ad0da91a8a48d46ab86d25d5a23ca310a8fa5ab997847c8e36bb15a978ad15b4528d86af0ad4990e28d3e21e5e2652f2b586b3272b9b4e56d6b50eb245d3548ca9d0c50d232ccc23a8af54e7b2f15351d41b2af2c68eb991532ce5e91a738b27a9cdf51e19aaec8d3951c9cc5d41624a0dd49cdac2956b568da96a042a6af5248f918ad194cd8bd0e8a18a26cb4a4a3f3d29255d5f47eb6264ad285664b54a98cd4598da52d1c4b89347c99314a15994a98d04af91e3153d97c8e360a32ce5ea0d95a163572b7139a29722aea1a3caea5ab95b82cd319ab0d5f2b6c2a6242a725a5319ad4d4705d4d5392169257545abc8e36bf) (k 7 15 0x9d2e586a195ea3146a19872f14351497cb51e14a97cb572b72fc25c9d5893e56856a5c378a6ada2e97a3c9f5d9234bc97d257322d575192f12ec35989aa4cb4b524c6b25ccb4a7abe91a5f492823e95a9ea6b1f5b851966c312e42a72b70b1a68fb5f2ae55e5aa2a7b2345d355fc6c5c9764dc732e5468d96646d7f13236568975a5312956e12eb7578b746d7f0f))))))
(br 106
(k 8 18 0x92852d2c8b8884b6baa5c45159dafca717eaf0bf8892b90c8c4ee5a91b1c91a76df0e6958869bf3b26292a42ac89d2c9be4952d37d5264c8c485119190d48592971254ee4648d8f88a8e3dafd5e8d8cf53547054cb52588a2a6fcec25b433891a5488d909be92c8e26324a1a4e6f95292c8d721434356250c8b25c995789799f43a898c8d37daebb21ea6a8220c934ad3392933968bf13ac943d4112699a27254b66a19f1356cb74cd2f9085b952afcc5274861a22cbb2b4a9ad53313a448b564952a50a4992b72a50649ca9a9852add272a666af19226f3557ca99d8ad5756d2a68e67c4e22cb)
(br 107
(br 111 (k 0 0 0x0) (br 97 (k 8 19 0x4c4468e24dd3426e6e8f93f4dd315163293c446395b9b9732f0b9a68f64c94d51ad61833743d3dab84da53374351f26ea4aae98cd4b5c9e2223e86a352797cec49c98c8e5e21a5cced834b23228c79304ad15b49565191769908b88aa2a0932aca3265232a48b42bab28ca923b14a6095a4c911a4a32499b85d8711fccaad13b56a5e5193288a352d4f6524dc5ae6e5dd458fa1e7b146bb2d287d2c8b39845a325da8ca6b04388fead5cd0ca4ab2a09412f2d0b07492249918f594d84895a4cd266a5244d6de3fa1f3b4b686099bcab3119389da529bc45b3276bbaa77d1124ca825352da494994cd488a53278f93b0ada4cd52d49c93a931f9e846933492ee8aa46456928527a56afb1f14a5255a4cc46322b24491147d329b49c88c661b1b11f8da3249d6d46622d9) (k 8 18 0x12f50c9330425e93ac55aa1a226088545497222a195b9885cd0e56b12646b5191952d064c446a332b52d26264b10f6575814dd292b56243932a330537231318897ba1cec49d5a234a4cd5279793726d3549d1f4344de468fd0e22bb2225997258a86d905dca5519171f11f4dc34bb26a8c9772f364f614659c64d92c6471b11960a5ea1842cac40a6e9488d47aec88a526b146730a35da0c1cc8f4a5769318312e6e464791d68a30529468a358a6e464ac95d0d115989b22ca1a529aa8ca4acc5891aa08a2d0d352869ad052fa4941accdc5b537508e22b69215aa32ce231922296c363649c8d96719435116cb3c4d6b6359439d93b33c6b56ce246a3221456a1ab108cc8d4a9b23286982569624351951b3e36459262b49913694c44c14bc50d35a38995264697a32868a58fc6d669f)))
(br 103
(br 136
(br 137
(br 61 (k 8 20 0x314a99da72a1c35454a437e76adc6c5147759c4f27e7632cbb198eb370b4cfd434e61a8da8a097579622ca6ca930454acccb2ee6ea11be2728d9532d50d2cd91b2364fa364714d4c52a4dfa58949539b594b19b84ed2d373650eb518a5a89b9689524c3ca6c4a96b2d2e8a931421542b4a5a9b8692959459d1422539a2db50d21b371022ecb4fa314b12cc96aa54b61afc28ccb318e25352d4ccb324cb528d52264a928a8d93aa36289d6fb242d66a92852cc39aa8e9f861d2c9b1ccd999a7292a7432cc92ecc34edb4a1a7e6ca669c89d5094b51cbe92ab43992e5da7e9c9b52d37e8a4d52d28b391426497f33be8a2a669ca965b68f652d6c194ba1ab2a3eb4a2a729fa96a3e6cb5a8ec39b8b3a4a98d2ca5d244ea4abe9b23268a5165b434dca2d1e5215a609f439acc4faeca313e9b17e4bb0cd937e3719) (br 50 (k 6 11 0x8d87d21e52639a43e966358b6578973982d8d66fa8d062bd269f13e3586b16d3b418de2043faa4955f8629533b4bb0c438976185f3983147f518c3a1ced06a5a362fcc921ca1599b2b1) (br 182 (k 8 18 0x30d6527c2cd96519762ed620fa9b2ed3ea10cb9da66a193b57d439bac232c923989f14aa18d98e18769a2cb431c9d50d2cb48de28a5a3c858da57d1e53a508bb5aca14ee6e142968b63ca6cc563c8cd90791bc9712e4fa768a2ee9db794227cc39b9771424ba7c25efad4b0cd98d8ad304952649d2958f1909f8d8e627cc326c8ca94b14e879a69372c51b96854a72a10ea589e49bdf5691972d86afc31e76359372750d31d764dd66434c71a5260a94ea1b651a596c9) (br 193 (k 7 16 0x4346492e5a97e8cddc2b523174bf1c5366cac46f8974dc43926331a5961becb20cb658ed6add945f93746cc78cb0c3261a6f88325cb521a4eafd19bb8389334314cdf0dfa2abaaca9a8b9331ce869f8d2cb1368c9526faec86d6cd9b284192f192fd864f) (br 39 (k 8 17 0xbfa84bf32496a726f9b2264dfa285f284d95286fc084d9769d37c5d9b2811930d31f5e17ecb56c831bebb05665a6cd92b8df097258c649b2c6cd6c658a64c9be9be28b31ccd924cbb12e9b37c421764d9be9d1770d1ccc7196419764d95c676508c9f6ba48d5a928bf869be52cd956c4b84c8ac49508a69b2ec948e69ba1acb37c5d95f3251965ab7c5b28bf715233243f936548b59398a6fd975a575251930d37c25ca14d8e66c94b499761f8ce52cc9465966fd97362d4974351b31c63f14dfbb9a416d1b37d663994b4ed061c4c12a53537d7621aa116cbf1e44dd42214715fc6cdf4da7c5491b31c9720e323264192f19a5890a8a63a0c9791852a747d5348532d7ec3) (k 6 10 0x46456a4a98a1a6f925434dfbb9a43990e4188d90d6131d462b4a1264df598bf4da7c56a365d871264a12fd36599b2b125a4b6465f8c12b5254b632c3))))))
(br 146 (k 8 16 0xa2a750d4a537a19274dec6af14314d63658e6499374b465afd373b2768795ea312765a1c2d55eb312d464a2c3d3724d5e5197e4c5270f6cb4dccc59a6e09d5893ea0a6e624382852d2fd62276824fa6c879dc8c4bb6418f434d98a48c2b34ba1a6a9b93665a0e1e2522ea5a628c55153a838c93b2ec3147f4d66e54a327752c8c953230da94a1a4ea6c51b2d2e6c89d1595842d1b3314ea6e5d26ea2cb49ba4e999966cc357ec3) (br 134 (k 8 14 0x26e5fa6caf26294a762bca55053b9ba5e2cf432869b9a4a1cbd6593b2c93acc1174349ca99b936658a298e838c8a2cdc5166f3b49d7ec3272272cb1375f8bf65a6e6216c8b28acb26d5e26e9e2a4bf26e76197192fd372329b9394f0f69d996bf61ccc32d375084fb1f3732d7e4b85aaccbf24cbba8297b2c5f92e9b26ebfadb4f528a19964b8e22849f9ba6e7624d832ee4fa6cb59397d0a99bceccb28eaaa9ea1afe65afd866fc6cd9) (br 155 (k 8 22 0x4b42ed7d2968a2969c9774556a6a50e5a59d79b6b0c297459994591abc8dd3c32eca4f965b68cb30d5a96c9cdf11b4eccb9a949a292331555b2848eca4f92358a6c99a465dabc2cc6520e1e91b0c94a32a556935246cca934524765123b293e97a4e4658652ab4fa15ea0a4e4dd0ca2997334ec51a772324f1b0b14d93b48d5ebb13ab294a1c8d258b0c27535295865d9464bd6530d9660834b2a829da662ee468d93548d1961874594692c536247654bcb152869294b1618b44bd416588ab0ccb9d8c38d9459194b998f43054a14a34c3d23465864d123b2a5e43d1961899a6cc35891952ab6da196af196a512eaaa6c27691d55415f92ec3a6826d5b32d4b51d4d61976afd0c50d86152c365cecad8c359e9665ccc6854d4ccc55653b61c6e5a26dbf31) (br 152 (k 8 18 0x5eecea7abca517ea4a6c4bd1749d3a4792fa2a5249d5d37c93a726fd148cac287e2c278f72999b2c21ecb9990f32d554dd8c37e8a479272c2a08f73365adf5b065a94c70f642996af1969b99a7e1293da82cb8784eada56a9494abe5f4b06fd053a978c994cec11e9bad97e26caf37cc74a5672314150e4e8b828d3a47a5263a6caf918c79daec5f9352aea0d6c50db56609eb6a2b774bd416583ab46a143d4909d2b52d5095d16e1f5b10fada32141aea8b0fa492b4314950d3c878fe51a9e97149a19bc4a962c4a5a3e93abf09d5352da0b12cb4d9bf1b09752a465fb644d9666288b0beb398e45a0e3228a830af41b2c41a3665ace1e26d4f1dccb4b8952045188ca82cb529623148356d492550a9d1b23ca8232d342153a256363ea9a5d15b53d4332e36a2cb57ec3) (k 8 19 0x3640571a49f5054ab316652a8cdf998aea7252cce869f9334b4df8b82cd5f5b5fc59d0cbf9189d27d418d9766cd1432eb2b692d12f4f8d93315a555474e94b5994841ab34313a52acc6f63859c6d3f09ca768696c5c1069d295664d9969c97f331665fc8cd9a2b0c6193330d962ee861875b2fd4337e466c8a093e9b364c337e36555494bcdf11b366ee60d4348cbb366ca2ed3f45c591b366de32e5fa86b393c619965327))))))
(br 151
(k 8 20 0x1252631515e52e2e4554b93c6450e623e890cc54b0f094abe6293c3413a94a6a40b2d4f24d5e12e43cc487ad6b321e8b22e935290d45e8b2b0af95812f1543d973152a8aa30c92d5554b53721c90c9e1a505554b54b8b894c35212461f3b09cced4353d2786886c9e333321e93a2b230102a51f59650a92a354c5348c9304297e1aa7886b262ab337e620b786a6ecb9d91537d0d93c6c05090e4593249adca986a4e90b24df45d1948d5ebb36448e324b9372328da5e1a8b8a4a5b434ee1e0a94a61a4ce4b0f4b44ce52a9a6e8d9434ce1b196591b046d0d9649529a5a370f48c91c544563279599b2c3)
(br 139
(br 108 (k 4 6 0x11e4e94355e5292a8319) (br 137 (k 7 14 0xcb13b28e722b68660c8c989972d09ace54d54529919615f9612c65b2509d28eca0c9a297d54652a9d0d9632d8253c147652bccb9ad149ab1d53326724d4a8ca64b1912918eb4ce52596c3496a965aa4690a32df) (br 97 (k 7 11 0x4950d46420e4a8a829506931763da4aaf8c93b87d0c24caf8cd3c4690f86825e87295149cc34a1d6d532b293955a2aa74b8cb2c65a2a94854ac3352c4ab997299291b02489d295146952952cb8681748d43686a5b2d3949632bf) (k 8 17 0x17f50d5b0bf50e629122a92cac284971430f2672d9892d938a0a1f4353e769b21a92a42286a9b1641276834cc304a9a0a6a50d33948ea9b98886a529b3e9be2871937ca09329ac945f9298ca5a9b1f64e4e51937c4653a46489a2cd4274a35a9194ba5a87ca450a644b52949d33868a9d0d338c851c351595b255e2a52d5e4c9152969933128260ce52926257d644c9929cd15270a350d33a293350d399889ed0d755053993c6425b1b98a57152ca8cc854acb04dc953950d2b989254c6765789d98b1ceb7258dc8c4b51932656918ee297531928ca964bd0d9624d4356d6346c9da4e98cac2c67693afc92a526fd2c21b3b4ad4649cb4286adacf259da529095b59d434a52b98a4f23262518af2652791c6536bb))))
(br 154 (k 8 16 0x4cc5fc8d2b0c79caa25f55fa492326259cb34c59657c3e53131434e561675794f415a4cced2da196d5e4a39c93b60c8e2692c842864a9693d10f89c952b94c6c133acb2d674dd8632caf989655245095ea4a7f3928cc14941974b5152da1846986a9b2c93153a1af32d8d8cb5264b2989c64294812c54b14a58afc65c3c4eb2626237138c865c64c9988a4a52908c716d7f484a34fe72a6983131434e4c189ced2746e471526edf) (br 157 (k 7 17 0x9bd0ca2a87393044e6b2a6a632527256a923258e18290c4e6ea089bd054992c551b2370f126df3649696a5f99260a7226d3162c65937274acc3065d452149c98aee86296af37286ae97e64a5ab09829cc4e1a4f539918a1c4e4a50d25165294b195969144652a6272326eabcb46596e9ca4a58afcc98a85fa424865a64c4e361372a361136b5dd61a544c98ab2c28cc365a47572dd1b879b329) (br 160 (k 5 9 0x9d98a8b2513d92a432924698c5491b64df061cc6668794d95a9f0d) (br 148 (br 108 (k 4 9 0xb38998650d1b9891b93c650d22652ad523) (br 134 (k 6 12 0x4c42bcb548597270cb5ecaf26cc32166213c652bc9b30e4e55e9f332ca11acb5957e5a8cb28d925653d4dd53878a8d0d6124f3996c4c1971943e62326272b) (k 8 17 0x59d47a495fb9c8c4c6926588d534cba1afc595492caa4c8c2b52e9c9972d2fcc98985f993139595d2b4c998c5416b2ee5b4326e50d5396b2ca49969bb053989c84324ad98a4a91a5a2872d324295924bc545fc96271b14348d1b938659672b30d4346e6216a5f92459d4414534d255a3b852ab55e2bd329e8ad96877544b30b3bbded5365d0cc11154f59630d4354e9228cc72a42a5924ba64ad96c6c28c995994bb3a860914ad1ab3658b527cc32655e31e4ed9ee72589c645f8aca36cb2fe4a9b8cb28c52d5f65a571b4cc658a8abecb6194b2be468dc943259715988658b38dc64166c36595f2515e92aa32ba2851e2a8cb2c5253d54e32a2ae642a5b1b0b29894712b51d1acb48d6630cb157c96270f))) (k 7 14 0x13129a2b299639024e850eb2a6d145da56c758c4c0994d98a18b2b51ce4a6a5b43306272146c9294a4e4a3b293964c644e4968f24097f4d0c59ca8692ac49cb2626524c14651b93c54d90a1966bb1ad4b2c62692a62df))))))))
(br 100
(br 136
(br 137
(br 111 (k 5 8 0x5153339a6e4ecec5793e4188925d3f51977171453994d4ea6f23) (br 99 (k 6 13 0x8d08d6267645a365daf6a306946a145190a552460b4411546924659abca5a19c49b89952d7d4dd1a2953a6d56d96cd49193f2ce9648cb35da3719) (br 101 (k 6 10 0xaf17e2fea6348a52ccb51dcfa15d0e930f61dcfa25cd218ca96255e43cec466a654f125b4a71951a434d3170ca4e49722f4ba18652349d9a8af4dd734b64e14d3328d524fe32c3) (k 8 16 0x4651b2347b14a8f95e3e9c412362a52235124e94f3b398469cc9dad99929c3d93aa58d90d2755e45a8c10f372b9311054518a42a4e549f53a18a3895293a1e1a1329f8d8d224c6f21c28e469f13c91e645085b28d7e439ec4fa9ce609d6292d8c94d4b5527b0b1368fa62952449c436a428557aec25d3e1ec7318a93a32468a1a3a7d764a45dcde46b30ca18a54a327b174a321428d9d9add53a0c5464f65189928f3a9db289d4644e9af214fb3513a94d96fa28a7111c988d2a92344cd1b98898cdcd24c68ac52d29bcd45da9691c9e9a1f46d29a3ea8a651334850a14a35a14bb518af3da76da5acbb03929f0ab095246a6a93965516332918354d294ed7e55d3e53c6e5a1328d0972ec8ba19c41c52e5793e4493a4cb1496c9c99aa4235764b92d54a8e1ac3))))
(br 97 (br 134 (k 8 15 0x9d235692dca9193b1894a9b3129b459b8bb14ecb2de4e112992c529978bb29e57a3f4b2fc94b2e2f430b7a5aba6bd4b196bf27d3f9895b252c1a6f4ba7939576c61534b4de4f3317b49c46952b732e9a23246a4e9d224b7b88cb8b889315331b054975aaa9d2e5059653d434197e2a5274a4a2d07362daa0a9489534939068ba835b4c70ebe91fb98bf32d431977b1965fc9e5a32ca753d1fa58a928a93d6c93d34a5cc66f3b) (br 140 (k 6 11 0x25b4513abe9274c65a516bb4312d236629f9455989d22e4cdb54b3321e6341748d4d66252a76e25dc5490a52acd319483ea5cb3295331b2ba293296368a4dcbf4eadb23) (br 155 (k 7 13 0x5344693aa6d14a914556d2145677352862366b631335169a3e93b271296069a8a8bdd358a3e91a5353951515a18aba2aa5ceccb18f9dae31b10a7d1758da96a2d366a32d239384598d4d21cbb177232ae8aa1f3b0eea3276a5a662a4922bb2eda0c6a3aa6a6a77432868db145c686a5aa69d98f6d49e5b31) (k 8 22 0x8d1f43e8a952a743e94a9aca42cd6e9ab1c8aa9a1f4a54e89d328a4d0d356394394cec4ea52b9a9690a67270c74688dae9691fc8d315274e8a0a479fa688d5358911aa6b12c5c2d146381fd2fd6962b68f2835243fd6c951ae863b82fada94a92336157e56c956163e17e53a3f8516756d4e59a3e4d3d82154a5496653c6c17c668f92a268f69d2e8a6acd4f0a231a52bf21ea7338b12528daa49547c4a51a96afca75b894a3462a869d4b56d2544a67645d45ad95d5352d8da66a71dca6aba9ac7d4604d19d3b5307f49d354e9136121eb795c33b0b450b73192d9d92d8b889a6c6c2a4fa4491aa6ca59731)))) (k 8 17 0x5056a22666cb37c86a3e6fa6ebb23e6fa6f3b26e6f96f2316e54e5e8b90f22a44c5c7b12721cbe8625c8953465cc421b571cc6d0f634a8297b2e633713a13a6fd4c3310d96274cba190d2ecc745c7e7616f31226664986f51852d965da1c9327d664c44c576639bf371455da6e98c7caea9a2ea5a93ace46af12621d1753d3b49c9788ad0e2e99a7693aa449a9c4648d28c97499332b8de3dafd961528c9ec872628fa331757854cc51991846c9398a4f2327c2350e3188b2a526cb5991946c4990e91acd8ea5)))
(br 145 (k 7 17 0x50d3930c17f1b23e632111f5ca6e11fa1ae57623eb92ed295ba3616e27ab9275399dc7d864be4f150a326515a1a5e8d9868fc3c598da2be426385ed4759ea29fd352d2749dcf5352da528aa5cce467495a193b2918a9a8bf2bcb3276c70d25caee87215188d28a5c53ad69659ece5578cc4c49e324663e10e4f91f5dd473928a5ccb4a8a6e9ecd451d645ca8b1926e5cc86260b1a2aa71347d26df) (br 151 (k 8 19 0x659769d14628e5a18ba5b0c5648ba1ddc6c54153687310b5a5c9d9657d2724f4313f4553165dcd4f2ea4c98f372ee7649c619464796f4f4ee670d26232c59adc98a9e9dd0e1b2b08d276b749e1b2112ba7a771f12d8a90d21a5d51a96aba5ab2e9632d7653c86cc65653d3f99c6498a571b19646e322768db2e629b9454ee570f0b94c52715e948a9236625ca4f0d16e46a4f2113393a9e26b4398c659663850d961990649abc38a428cae57615b49d96a9a66a18cb2ee530d4845294b4bc64484359263bb5651d0d968fcc443529485971b61c5cdf) (br 139 (br 111 (k 5 11 0x28aa58872be2693b2c89cec4b93944cac2962dafc9f2a4b189a7657a4cada7a86a5644e9abb) (br 141 (k 6 13 0x5bb2c5f94e65b0cbb2e41965d987895c5359e9753129ada5735571a5065b154a4529314e53b2e5276597625a49a9c96afc5fade4c61ecb61c3449d964c62a5da532b) (k 8 18 0x232b9256af12b57adc98a560b919add5f1c4266af1994aa915f27869414a4938b5282915bc348a2e52728a38a4f0d4ccae2e5274c498a4f0d4d4d224f434e4145a1a669395eee51527a090d34a9452e1429686a0a673f26628294aeb3d514bac36869ccc63254d195064249c8928a1747186a42a546b2c4ed6e65aae9cac64e53b2dc9db2d339085da2a42d0d4d4e48ab2d339885ba3f2196a5250c5ba873b11f9d976a326696ab293854d8575235395366294b2e1a08693acb28a87d2cbb4b829d3a268ba46a1acb07119caf658eea352d0c32d4ba196e9ccce32c30bb9daa29485dad7694854b9c9398c9194294349c46a4e96cc450d2d49d31b88a72914546a4eb9a5b21143bb9439f8aba733d5b48d4b53598c659713))) (k 8 17 0x2dd3b0a34eb1a36cc4a6aea28d1b32cb3234ced35451455a65a55a19452874da889e94d9d5166a938a1ae6afa4e632a4af9434e51b57ca9c2a932d634c2a429adf413f4349d72529794ad362b1323695845afcaf2ccc72ec5257e5d92d525865268f1b8986b0af61a8f432cc2ea7b3122614a5ca149951d3a2ec55965bc644ed2761a565993b49d76af88f9154c6769997695967435191e276535c4959fc27299b0d5923f3b4c6e230c61cc53b3fd0c456e24cca650cfe30e8e4fe7727171938fe872626c59d5d5594c587196584696a52ccb25b152ee87274ec6594653d2d59ccc2bca32ee629dcad6f0d04553fb5ac69da66436c2c321a98a2a59a5699add964d4b74ac0fab361859b0d6e98c66370f)))))
(br 97
(br 145
(br 140 (k 8 18 0x2bd3f5b42ca46ab6523a93260d0c57d7f2bcbf5ce529ac953925e8f8b6d4c99a4ec6adb37524a1a3ebc91f63afa8dd7498a4f5526f25b88875b462c9497dc84399ac75151bca8a295e8fa74cad9492b15324fcbba631f0a92cebabe87128d3a66afca1a6e214b71ed7e9fa0c23f45cc8f651a5e53110639729b4f9575ce7e28688a0d5e1363dc444da8c88add7e2fca0ce4bf972ada6b43169a2c44adddc9ccc63f1717e8988d97f6344e6a9384dd735997f63a0860a4a4bc4cbf49e53151254457eafa3ed9) (br 144 (k 6 10 0x2869f2bc8d9469aafc9ac3c2fc9c92e8d5192726cc561c8d43d5a0f4511e48d6082969aa2a744b97e46a4f2931e2313) (br 138 (k 6 13 0x59afc525412a572a998f1f29a8fd0c4c94a9acf450cbf316762233b2fe3e20f0337222a8db420c972fc794d85fca49d2e55262c4d27) (br 146 (br 108 (k 4 7 0x14d4f49d0a912254ade525349d58a22bf) (br 135 (k 7 14 0x9731c9498eaf1494b4af44662446b2a28b935d0c58a52b5dcc4452da1a6ca4a5a57a229a84c5598d972a2d25732bcea525675cc5ba8b112be52bf048b338b4db564a541a5911b5c7c524a8c7caf949492be6b13) (k 8 17 0x18f51564af15eb118e4bcd49da921224baa57d5788528cdf291574ed499493a63a7e8d1294d54662966bf046ca6fe44d379f8c52a71e1369fb79431374faa4b732899aa4b757862a8b37978c54a4a912927f4d4ed074326c20d52949369fcdcde44cb34dcf228745252b326c5649ba2cdc4d9669ba526d136a34b87128d3329b452b24da773704a8d28d274cd5496f295fc44588c74694dbe89b2a455ebea19528d94a6a3c8b15f84f8de6397f4305dca4b146adc46b1433343625413168a51a5e231f0974fa7e2e73f57e862ce2fa0c77578912a2a0a7345176c596f55d6732763a5ca43d8be89b1cb92969d9763b8d66512e5068a63972798f851a725bd14b90cd4e536a5ca57f1732eada871b))) (k 8 16 0x872b626efe57a5e4ee1f4308dd5c8d9024ea92a336545a6856d43a6c6c9d5162e46e7611b4d5e47d275b594afca693a2fd4da998e4383dafc5bc3caf94acc6e569a6aca2874d26d5dbe8bf15432a5b2726c3797e9fa368a49c4baa44fa7e8d09d45a2e3dafea65144b97e4eb14abb5e8d1572668a9b28b274089f25c9b136bf17e8d13150d49ab946a917f279489f4fcaf26d8f130c52ce9a2ed439c97b9fa4e4e569565492933ba296f17d7f066afc975498a27da74bd1a510b7d363663d2fad8fc5498a939368734ab4aab291b2b1cee633702ed3b3daaf2919452cbb56c87530a4a6cb346b1c9498fa55b94d14d45ccd2dd1a5257f455dd0f2ba87a9b3ba194d4ed170bba2a6e215024c53a8d155b494926489a29469743d8b1f)))))
(br 136
(br 135
(br 146 (k 7 13 0x539124eca4992cf172529aa5e14eb6da599252a93051a13ab34c53f304b62cc4a4d628b2d3726ab6d9d3147cca13a44dc487264f24dd45262b5ca57f332dea28c1ad6a3a74c5b888925d932ccc1454ace0d474c84da2ac751e2f43) (br 140 (k 7 14 0x5ed474e95a66ca5370bf59c59982a3d3ca3a9f634c6522cca747d8e5966e4a58318c8745c43ad6a3d768b3329645d4cb59166593714ac754ee229ea2a74c54c8c7515538bd0c8f99625eaaa6a9d5e58db898a19653b0aa51eca499653acc9ab04a7a5f319485153a62acca5305331b) (k 8 17 0x9d5145496e9aca4a298e5754594ccc4cd96b397b624c5a7c6c5ed894d69e2bb292524ee2d4f65cec2de96b5aa699915131ae860ad349a2a2ab79d8a7aaaa28ad5f4cd456933b1499dd4c5497f339a8516924acec4cc6d8b1f145c1ad6b189aa8ba322a60d24cb9d997152ac857b2c5329c4ea8abf2ccc78351cb1aaecba9eb7ac263b0a2c76f584c7b6a828a97931ca996cec2db619aacaa2c5e634314311a4e95a66982529498acd676a28a1a5a6358c25a63c1c6cacacaa2ccc5ed71b48ca982b8da4a4ee66aa0969524a4ae36d566aa2d2a95b579314b0a8f435665b3b054cd497dee76870b4ab48d3367699ca66337)))
(br 95
(br 140 (k 7 18 0x5553a6cd756d5f45557d366bac6a0450d554e89a6cc6d374945298b0d153262cfa9e92cdd0d516668f9375164e49d9654c9acdd458991f2a6a2c4f4e17c976c98ca2a379507d23471549024fd314a851cc4972cd3a44ccb23689a8a7b0b5cfe663fa8a4f266a2a9c4e9b52559b5752ca450d3628b436588fb2ea6ad84eb26ada94974fe9627529899b317) (br 160 (k 6 17 0x14517929cec14d274cda555e369d899aa69a46db3312626cd549d9b34f131a684ea4f1f9dd2414e76a7aae49d3398d0c4cd4d9891547e773705355e76a19b32513b298a94e74b0d) (br 150 (k 7 16 0x205275bd13053ccb54ef693d3465a26a7cee631b515291392a49dc6c448cd529672989d0c6294349d7b63e62a387d2cc89a9665cc4c62da62a87319d8b394cdc18d1744ad228d699ca524dcb354c3462ada316b229699cdd1754c94d9) (br 170 (k 7 14 0x28d69516771f1459dc5c9da4ea294d2a7292daa6c5c2754d54ece8fa9f3b98c6c8d9969da4e5748da2d0ca284a6ae8acec9dc6e63371872367f515a55c54a63521515621fca354c3428b174a536459454a50d9d91565ad6516b621a5b55d45a5c949da529fa4e4c52949e6e2764ad9) (br 180 (k 7 14 0x2363d87e55d71248a646cba46d29339971328662a8a45e9e9dc7c468f65bcc43d96f0d364364a6ab97d3350d4d6e22d71b4d5254549aaa71fa685f626988e3434d6521351793f1f4953119a38b14d95ec98a4292db67737) (br 185 (k 6 14 0x98afa4c6522e28532e1b3322e5347145d254a6268fd5cc8afb4526689a2e25b64ab96d3350db895b32c7e5c72a18355d16ad93665cc4ac9b3254551fa6898a2b4349e525f67737) (br 190 (k 6 10 0x2ae99a8a65c4d1f434d928a3147e2343f0d93e3148faa4a223f4d2cd1531aa6948a5aaea29b34d4567737) (k 8 16 0x13347cd929ab6a6b3726f251b22f78f2874727ca21ed5b46d6b1f85f22d253195749d21514d99d8d94ee5214a8519cb712553e52a9a1b335145bb66968d2c28d9453651baf1b25b4cd1f5159ba3e4de4a21aa9ccd45364a68510b6d6365796e46fc1a8e28d21365459d957318d95c55794cdd1b9b26289933514d928a4c5b93652747e9a55d21365459d88b3193b94cdd1b871529c9b24552524ab2d653913147d273169a8ad24d92886cb2c8b0d9a6a2a9ac6d6b1f886a2cd926ccb08ba696692dacc626293d0d6b54c4599b133665247c4da37131526693a63ca6d4c94aa77745c6e5dd4d45cf3333029c8f22896c2de62a6b6697a522e9494592a3e29b33514d98688d1954712753e9a53525ac94d45672535155147da49b25105b22ca332ca29ed53a694aada2a3f16692a3e3e8a58698c89ab2a7ca66f91))))))))
(br 140
(br 75 (k 7 14 0x93a75374a45767e9692d5a5635753fbdd0c44e7e93e34bfad63d857a3e4fa652913717a189921c53555974507b21eb650d964d9fc96a26a32d2c69292649fa284c97cb73f89f4bd471b28654d3789a364dd1bc691722e9babc9f47e8b4b13a868ae4358ad9) (br 60 (k 7 17 0x7b304b30b682ea76bac2aaa96b1a5198892a767e10a469266585a9d2b4a959dc4b28a931e5444c5e6628f9355a468575485f2aa8f9ed3a871354b5651c83588e8f9ec8f93eb34ea6466d7352e7e31d439894531d8317166d9) (br 55 (k 5 10 0x5242b4b732e623d94a4bd2746d1312fa1cfe528314a60d2f17d06609b2631b287) (br 50 (k 7 13 0x5391b8f8a74fca389cc44e8cd274a99498a4dd4b16f063190e2a532b304971f379f9379787d4c63e7b1293589a16f2921cc26cb040a28b90ead2bca72de623145b8ae4f8d3290cb4e93e6325e4fa648759835a345d265820fc5f31c498d240abcf683) (br 45 (k 7 17 0x610640f66198b0a9f98213c66977571eca70cca48f88131c9d9787e3fe0c898a3336664e98b1718c99a2644cf660a1c4e93f29652628bb3190e590be598632af29529a43d885599829914e3b96e3fb6426d4a1fc5f16e8b93aa50fe9bace9e14a599ff1e45d3710263c4ccb4ce7e2dcc145c5f22e4ea94b363d3e5dd1757865a3729286aba6765127a1a668da765e83) (k 8 16 0x9b22d5b2eccb44cd909d54e6613b1f27e8a16f3114f4bd1f99913bab16a51ecc1136b3639b34b17614465acc7b13aa54fee213b3344d0e1ecb33053229f3344e526ccdc8fa5e8b8abca4996092f3d8a747c5ba8e5f0fd2f1fdb918d1752863cbc7f5991c31f7118cb8a1c57b1fa714e3dca432c9ba789bb2e7f830afad9971710d274c75994f2f998599834f27caf2b665cfc5e582528f71729e9fa8aa9c9c26cfe5793f37094a830d204c5276669b8fe2ccc163cbe8627e57cc4c109f2be52a52cc9f9ee262fe5993294a7c4e98a94cbc4a6b22ad3e3683))))))
(br 150 (br 108 (k 0 0 0x0) (br 65 (k 7 15 0x29f1b2f73b4cc2cc6d224ca1d98e408f614c90a14671ed2f13277552524855b9d89f4fcaf89d0c1fd2e4f94f9d9a763c6f21c9f25d2f4ee1b370d24487f549692a47f5152f310b1264c5236d231533ac88d1255325) (k 8 17 0x434c71cd2913531cfeb7a7e1ccc74f90d97cdc31cfe495372fade2cd379791cada621ccc74f90d31e5e9fd2c1fd1b0952128cacd143d967292b86d27c7f28d020573fded6913244a5321132b49134513665a823d94ea3869694e4a99884cda489a1a89297592a64a9717b49e1a1971b4ec86a364f87640c4d2eaa899124894e5292b73b27e27d3f4bc4e864fc9dc348d4be6e23489332b49a4499888ada4490a74ba2a99a25599296c59a669d99628d7361d4b11c146996288b9aa4e1fcb354a5e26aa92932c4f93b22d2e2bd3fa5c4e864cd3b32ca7ade4f86d5155e9fc4e6e2a4349124cd528d988892d2b14564a6526e4da36658c515e54b4262a5e2644c9bcec9fd0cb7a9f1b49e622a64a6f1315558e408e615c811cd2e28b330da97266861f4b32344696fb6a8693cc66e0c72051b6913358d664a79))) (k 8 15 0x22cbb69c8f976458634d9bc9f0bb4c68a60d2990cbc4dd1c2764a2875b305298695519b3114da1a6b1f8a88fda5595268a286b5c7d0d264c193cec8f8dea3a5e262770ec8b9db2c9fa3e47d0d49e7753276a1a8a4ee9a9399a25ea3a654d4ee1a23ea7ced2f98c6c628b5d0ca94d6d224f43bd82db6921e5e93a770d24f1f4c68b4b23eacad647c4ed6b51dbca6a8b4f8da525b6725ed45a597b27d451fd53938572764260d4b9fc4c97a7ed9)))))
(br 135 (k 6 10 0xbf32d2916246d2d4be82a8a530d0a198ea7cee6ab2c84263654d4afa18accbca2a6b43145a1ccd9696c642fd5e4354159c9ad0d7365a5a2525f96ecb4b63725) (br 140 (k 8 18 0x2fc6093f5ed063d8c13c97e4ba6c55c7b9494ab293f4bcb9496b25166b4b03b87f3f27eae5793f8faecaa93f3597286a3e2be928bfab959a5aa293ca455e52486b22b4cd9ad144ea4256ae425d474eb4b0da1894d5c5f67e4349757d0ee6cb21a21acb24f6555d1f50452ccda298f35a1d6caca4ea2a3e9c89484bafcaf42a825f6ee8fb2cb2a828fd6cbba1d4c4fcafa1a3e2bd1f6594324e66b2d1f9794152d359c87b3051f4c4ca4fd3128b353c866a3ecb56d4b1591554a3dd0c64ca9a1a8c52ce57f332629f91a3c8af26abe8ba668ca3c91acb1654f4cb52ab68614a468f3574d5822862cb053f4d64a14b659cc4cd9) (k 8 16 0x11b5351b212b62a52923596a79614cd370d2ca90a8294cf429eb112f4d263418d91ba599725272908992c64b131251e4c54d62699c7cd913b5b93565840d04b14d5299884db03434e51f0aadb4b9a6a873b4b4272ce89d451a54a4e51a4ce52cb2869c9964c52d9da8c536aaa594fa09625065b1b8693b4e498a6a94b2c528ea0cc9b275629ac6e4225a90b2d3952e265443c93aaca7228c7132d72634c51e5392a51a6cd042de965653151596899154c6366cca455d3b8dac247e533509d2e50d4a4d942939584b9435292a4d95bac64abf)))))
(br 91
(br 145
(k 8 15 0x2bd1f35926b92b695cc48f8b992a62909bf3b2525144bc7d5e2429b9d847e8a63a532515f1966a4ebb0948a1a1c955b455365dc6cd900ec2998a3d495f57657d0f8d9b217f56e629b145ad8a2d6efe9488fb3a32cd13e97a3287942a55985191b4a5364a8fa6fcc5492373b0a0d34a2a52b398b357e15d4dc9caf0b3a2b349687349c2698e94a6d6613e47a6d762fd2951841acc31cbfb692aa35294d28d5f31a182349b66858b368abe98eb3094b3686bb3645fcecad9b29da1c949466cabe4a1ccc54a4c729a516b6a52bcdf28213647945a0a34974559a4a48ab1c5f9d9be454a157aec6380b234b157b4695b4531d29668a152ace3f11)
(br 136 (br 108 (k 5 8 0x4357ea5a8223cbf506629b15f51537190ad5b632a5) (br 141 (k 8 17 0x4a539265612724cc34d08cb94c6443d2e5a98e5391943ca12b6bf31d66459154a4b15184091552a6a4b50db8b06a698c36a1a1ef1e2ff06a69d45dd1a369192d55aa6ca4bc93396a9a536b294a73174dcc447d962d4a7c3d2d0b14a475468fabf0a78794228d7f1f4d8162bf4b67234931536b24ca6e1b3b16a5491922ca918d662632d2fd1f147a2c6449ad537272f29c98a548752644793e97a0c17ebe8fa8e9791c27d668f9965108d2b5664d96c1264fa34ad2a566651bcc6af24c9e6320bba2c652e2348ca3e869335668eb3266a2b2d7e5252946453ebe94acc59a86cb1671f87b34df) (br 93 (k 4 5 0x9b232af0998cb344ba6247d0d5096b3b) (br 81 (k 2 2 0x262a5) (br 157 (k 5 8 0x549d5794544a5365794ab519a2854abf1792a52986a4b2d2664a6630f) (br 77 (k 7 15 0x131535215e5294562e43d614a50d49e8e22a4bc9eef43117a19278324e87dcc51d7787a4f63143a28ae15d1e86d6c96a821398b90e94cc4234ad66cfc4365243a97121068797ecd21f4722caf1ba4247c8c87c46abe472523196d0f11a5894abf2856733) (k 8 17 0x8f4a54531c8b2328782fe3f5323d0dad91943cbf13696cd033d2d5b8ca8250c9c282b518e9624c8797ea6ccc8c95ab30ad598da4ba6292a1b730b3a2ade86d6c8ca82a5d8d9a2cc98a4eb38b5a28a12d58eb086248dc194f3112e9f3325e938c75854f99d8cb7d6c999671f0a9335279996630733b9850cceb70d52893a3f6311f528a124eb598a9b33578a125c5295eb5052cc52799afd5b5554f5245fc7c5799a52e8e4cd2796c66a60948eaa58ca1a92d145f95e8b8af879292ce5f312328f94b4554157c9c93a62869f45e6322a57e2a5194951f87b3686cb))))))) (k 8 22 0x17e87cec932855b29b2b172ac94aa6cc5354e460d0649a672d049b357e4b96b2914296c542c53598c8428a93b0b658c8b95148127ec4ac30da094146672086d968697c6486b12b0aeb419887320c98d051a2724ce32a59689fc644b90653a94296570f14a4b9272d4c8a92d499a68af4c66a4c496c9c55e8a9f93fa7a4e55d4398c6652097d65392e66253a9452a6b19265299084c682979315351a94dcc4ca6a5369625e3695a4c948b5a6a434392886a5aa112952afc52a6a94c3e2acb0bf43c9690a8aa7294cc53643cbf5c85050f86a433b4b52b52a8cdf049abccd4849b4bb26518c14c41be81a09414c962af508cd49d311292655e66a4f2b8c846e629da6c7b5aaec5a8a2a94b949e32d9)))
(k 8 18 0xaf25a316465ac4c47d3131646498a543a26b308fa6ea125d9a9384fcdc4294239906af21c4ba6c50c7e7624e4693628b2da5a5c968f6a1898af11e23ca34852e1bcaf41a6c9d9432ce268f9c41064dd0d5b4dd1f66a760f66f89a3426d3a9694646aa4a2a27279189da269b49d6abb11b4cd1e24d0d47cf623e1cc5aa5c7f3da6c0e64ed145f1a4e29307b4d99c3fa465da16262269f49c93598852842a4f63391e9b09347e464facd4a07b4d9164289b1c527134cc5d93b2357afc09898b6923559a2cb49d2fd378985dc4ca31465d91e879189b59b7cd9))))))))
(br 113
(br 111
(br 108 (k 4 10 0x2de3aa2a7688d2d151259891b37284d7) (br 106 (k 4 7 0x11f4a90eaf246b91763cc9cd7) (br 147 (k 7 15 0x276a3c75112841274d5a5654f5599d91d1d59e5968f190244a636aacb78e95a1571d9ccdc5b9265591967cb417a4c95e55a1d764f5225944bd5e6396f470832ad0e5c95ebb8ca7204cd1485439624aa9e5ca62bb4e62212aa5945596b3435854f4de3a4653d4762b23) (br 149 (k 7 15 0x5b92d52ea62d68e52d1597c7459c878e8b3b071d96aaec392f60e97632974f28f3b0a3aca9a96b514fd458e93988a62444a8a729acc4454a7579734528a9fa3e88c765e14525d0ea396f1da590d9ec8caba6e57cb729f5751e96d3) (br 151 (k 7 17 0xb755d3b0b3b46a3d5525524b98ead286ad42ba9ca971d23a4dcc488ced562bb1d46cdc2934b575338e97759d3731cbb9da63190ab4d457ad63a2931da7cb4a10af5e8475596ed728e8ca3e2ac22d565384aa4a53a34835d96e63a1c2dd375ea3e918e88b16d5b1068faec21e3aab5789bc451f2631945427d0e4891d57976ab2d57323) (br 145 (k 8 19 0x7b13cbd8fabe2569e4e66e92c751926e92b4caa976a28b1255729885a8f257aa2bd4b498a8665aa296d7d4f4fc5e956594f3378e8b889113d562ac92a34b55ec763e47d4f28a9dcdd312e6224c53f5161a16255967431624acdd0d69d642acb55892a50d3b12d588f241d3d1947d0e44488ac55e08d3c92b1d4ed2223ab113b8ca1d354b51f445155c95511c592cc5ec9f589765c96743147475395892b37435a7831565b9312625bd3c4b98e5bc7d4743853d0e2d4792cd2ea396f1d435224b53b4c4a3aae9fc642563a5ac7c96c45721765cd7cb755d4769d2c32ca120cab2631947ca2c3420c932de9e4dcb7a2c555e554a8a8abbada9da6319455733d) (k 8 15 0x5b90f1d4c53b55d0d04add4b7d9c4dac5591224d9734b8ea1ab55a4a10b552d6b51d3b2dca58af5187549495368912bd3b29aae3a0a355c745aae53d8acdc28e5ba45725d89ba8e5dced5e18f4b276b5a8e5596f3f12b372ee2ded69dcce3a4de63190bd25c8717a26d0ea3adc58d33658972d696cf0ae4b90e5b99eab8ea1b2d09da4caf5e976438912929292abb1224b8979dacd56166378ee4de976b51d6ed7)))))))
(br 108
(k 7 17 0x137454c5474315564f542a6aaaa0893a265698aab928899b7255a82731f4fe82948db97c4e2a2275f5ac8a98a5688e9c9972f4fc26c7d97a264be8e6d8495363ecbd1336e7eb545d278eadc4556ed31134fc9ca871720d3725e4a8aa3a476aa69a9c25d259b8a58aa3a69b1c4fd1f4dcd31a68fa6f575baa68ba762564ae3ab734e9a24c4fd7a5898a52adc3167f1734e4ad7)
(br 105
(k 8 17 0x59d15296534a6cd5255aa3a4688ea54a352c6c6041f52acb524a58ac4c9296a315252dd151e4b59b84dd254b56752a1a8723a9aa4a4698a86ac6463145ad1e26c738416a9ac352545431a952960d475ba7622b434c460c364604f5b95e62d7d4748e2621ab74edc32729e378fe6393e609275182c56eb53044fb2c4fa8c5199660e0c8d95f5ce877514627d3965cf63a06942b2aa2add1b14655b0427c9694289ce56ea185b96263d7c9f658659068744ca360a36a50b72156235a266598227d46b586865a864f93d8896e870cb9e9ac4fa8c25ca128d6e17ca35583528d672854e16e7d4fa54659828d9470d0b7296ce4f98eb58a83b9269f18f1b0da1bcbeaaa9f9e98e13f3d31e2b1114ac162c5c2bd6e4ad3106d5b98a4b48d42c94abd0e468b9c2d7)
(br 138
(br 112
(k 0 0 0x0)
(br 99
(br 107 (k 3 4 0x9156cbc8f) (br 90 (k 7 13 0x6796f1f0cb8fc75454cc5ba7649a6a52c9c8ea4e50d0d4de2e2e52753d1d8d89dae51d8f8529926789ba7c6d1f48c9ba3f1d49cbb2f272649761934bd459f95f4d4a4cf5b89ba3b2f2762d67f61e96cf48c2b74ba689b9ba46b73255a4752326e91a3ab72b58229a94adc7524d9713) (br 100 (k 7 15 0x438d68f11b48e5e23f119e9ec49d175c90e4d94e49c499671b45d1352a8cb7067a4b132228710ea35c8b946d136182753f9da2e45e3691ae57749c59d14c32371352a1446d274748fae65e0558e91d605869dc7c4365e4ec8b8fc9d174393b4741fd2f5c8d252b02618694be3b1f23b1b3585cc5d1f4754614d47e5f355b48fd4491c9c408a142ade26ad) (br 65 (k 6 11 0x13d5090e97c5c978a3274978da4f3712f4d52756849c42add42ad9bc4c475274bc852e8b7898991369d43c8cb89771904dd6e6793e49a86268b93d52c8ecbd1313e4644cbb49e32c5) (k 8 17 0x4ecc315a9ac4d451135697653c9ca4a26c5226ad94e49a745449d9db024bc9d13b3b16ea3605426184bab452a6c3053f56a3b3554450a749ca5e5bb16262b4508cb1d4f456aaf13938a10a159cc35696e6293b2dd4b1316e2dca3afa6b2f8d89da8456942a34be2e13b2f02155ab72754262c4d27276314a3509731737cdc2dd462dd3549e5e1511be7693cf52f8b8a49464ec742763a9730c46ee2bfa3a5dc9e3f2d24e4f94f49ece47e9647d6f1bc92d3d274fe2653d272724feda56ca7a1a6a93cf4938cb4ee3f4b28a50d352de3a93cbc4e66abd96e93c4c2be5e15ac12bd0e24e26c52269d50c8c50832c9950a96e262b1a14b3baa97719)))))
(br 96
(br 139 (k 6 13 0x30d451276796e24e86d9c7928d3d4bcb419e33c87c1c7456ae53b51899c754f4ee7a97cdc4ccbb49d0e2ee5e25ccf5188713ca34be6eab0cf2dc9b294b9518913c89b314b749e5eb524e49e7b23) (br 103 (k 8 14 0x296a3245338ea7693cdc2556f2d0a35693aab07d4d63a9396e48972b524f190cabe8a2cd4b719395c9d426d89d36d560ab5bcdc62dcca5ae692a5f2716393a4a97d7cdb5a83e926338ea495236326e284b556dfc49d265bdc49fa6739a094d495274bcdb8cc4c4ae5e8984ad355ac9d5711d5aade962dcb515e4756aa2a76a31352dd495098a4aef3132ae2dd6a328f32f9b8ab8ee5bd2c9ba3f2f9685bad4c52222895a5b9023aa54790959f63a48a8c49d264096e126ada0c4d2e0b5d362694a5f2b8c9b71b) (br 143 (k 7 14 0x5297aab14118948af48ea9556b75544d4c5558509225292b1d5bcdc186ab579728e89b956b793cb42669a93662aad5f230bb939729dc6497a461dc6b2449b5594a1571d4aca52456eb50a51f4c5559425a85596b1d30c55c9d6e8f0ab1bc8744d4a4c9864a96a0a11e92a5296b1d27a5195643932912ed6e97) (k 8 16 0x29452c9d2b4648126414ab520d5e50a4c7b30cdb0935598626ab8976ab1392ed371771955cbc55b0cdb57c4c97a7a899192d44d8f249a32bd2649baac2ad220bb48a0ca12aeae9996b2736d5f2315ea58bb36e3218a8c89136e4eaf91a1c3149b474db466462e25dc8d1d4ae4e8f0c3abafe44543919468d9b69729e0b5a2cdc5acad19979b61452ed114b55f2f36e462d6af8912d65f3736c8d9b64ccb597c8e3a48d72618910a29234b28e9a88cacbb4752f23abf9434650d19485315772336e4e4dc918ab52c9b46e6e6dabc2bcdb3166e5f14bb1919959762a29eaaea497b2b4766e6dd7c5da46958bd2565ede4c59bd3c9aa8291855cfa49a0c9119e6e6dcfcb1a725d8b52aca155e32464dbaf91b9b8bb91cbe26b7))))
(br 87
(br 90 (br 109 (k 0 0 0x0) (br 137 (k 7 17 0x25e91a7c8da5ecf24a2a6c1abf274fc408ab4ba373748c8dcbe5626cab056434762992655cad2225ea9cdd4b48e7215f2f636a5937374fd230d64dcbd3e4bc97d7d238eadc4e5564da362dc629433726c2ad3e95c665e4e4b719ca7678b74e51d8f92b93a8c1171f9b92e25d3729d9e49d574fca5c7d2f136616373748d6ead056943375ba76534ab8f8ea505196794acb) (k 8 18 0x9cd354b17158d399baaa14d1d66f8f55cbd6755595cbc17ab74d4c557e6ea4c7497a3b3f19b52cc557c2f56e65cdd0d97a7f4f08553d0d2b53e52cec3f98a65a324bcaaa5f1d5b93b4770607d4fcdca75145b94f1d51b3c5b94b4dcb997a724d59614d6c63692a3a569973725e76282b73153516ec1d7d4ba7c7c4895a2c62974d57e568e8f2c18a6cad1d51adca5095a338f68535a5b3e360a0b3da1a5abe9dc6e4a11e9153cad4765f270cb2b4a7adcc52e43b94e9bc75199792f4764f23))) (k 7 13 0x1194ed2f27a53cb91424c9568cc9c95a5b1d97c8cdb2368ca462af239784a9225eadd566dc4c48f62969b73f0955b93e48828a5c67919272f65a0914aa1ab72648eb149d559278cc7c337135ba769188f559b6d7))
(br 90 (br 109 (k 0 0 0x0) (br 139 (k 6 11 0x1771d49cb916e294b78ea76628a5938a51bc7b2dc8f29d3623a939fca726d72a30a34d9227915550d1f4b448cde3a28d4a27ccf5c92d33d4150e4f2f) (br 103 (k 7 15 0x1374bc2f99631a4f1f12f8d96e324b71e52f93ace9104890a5bd2e4e32d467313749eda10ac927d39a28b78e9374bd4157c46c799ba82b718c56a3e428ce5bb1497c9d193e8a3214ad2dc671dca749cbe31527505192a23cac6338ea4193e8e9ccd213f4b91f8dadc8dd451923692a5f2748c4c4be3626e7f89a32237134be4eb9) (k 8 17 0x51cdc3154656c4d4f13751c741bd2f55e4e4bc52c431fe6e51a5f1d8d828d273ec763e47d2748ce624f2f47d1b13725f2747e36952374548847e4ea3528a6a5e27c9c33c6c8fa8c2ae7e5195732e368fa4e27893a5ea0a334d4a4ab339f44a49499e365da4453e3651a4693855e3727af95f9f83fcdd4b57d238f9cc46cfaa589adc14b274751f093c6cad51522955ba3c2acc54654630e47e3657e7f1323e8d93f89a5457d3f89a8d455b823ca1488fa952944f2a292b0e5356148d5f9fa3713236a393a5c8e897c8e4e518295429fa4e86ade26a7)))) (k 8 18 0x5e90a8c94265c4c97a765c986232afa7eb72865ca332f16e4b4b997cf6462ad190a14356ec948c91a5e266dc9c9f0f25087326c91898968f2871dca125e3a44c8f618b3d4c95604732457719250895558e648c4c6052a56b0c5eafa55abe918cb9692d568aab252362c756e274755cc7c49cc32e4659428fa92afc741254d2375f29e3abd1d44f97a854344d8c64b93e9d24e2763a61b159227b411465bc74c32e5560a14356e5e92f55c9c4be3f1d2e45691f2b56ec39689da7ea7cf52712ab991c5c8f891cfc7f16e8e9731fa188fadd132acdba691e23eb744cad36d4627ea5a46b711323d1291aae5ed7))))))
(br 107 (k 0 0 0x0) (br 99 (br 112 (k 0 0 0x0) (br 150 (k 7 13 0x4295b2f3045d9934328a2b54b11474274b192aca428fa305394454d27b6516261993255684be7a8ccec9285babd6d4a8e84d8d69d9772f14ab15ac5c50ccf86c7c8b850abc38b0c912623e9628d0a348a7227c914b8a364a961a2755114a67ac44c54608d98a9562979399ba4b17042a95624ec455a555855d54f5146093aa54c5178e84fa5e678cf24f2f8c9ad171762ee2e7911d5291957ac56b1b) (br 141 (k 8 18 0x1e42eac42e4ca538655056e659831316a4ee32106b733c9f4d85b8b74193f1348c15742d14b52853f19578752349d52b1413e5b99eb589a46ad10664819652936b55bd2c5b94a67c64c9358c92e8266764ee969b19327132af3c84894b193254616e8caaab52ab231922353aa55888ca4638aa29d4e5864ec4e8cf2ed6b411225ab26270d14b2c56a51e46162b5316322c4a38b9472dc5cb3cc918b1989c942971360922246ba2b525296721825bd2ccb45d3728e5754b4e66f135a8afa969d24449ad5926055932d2f1623cc46471d) (k 7 13 0x2a2baa9491b1491ad5450c9388b694eadd0c2b4c9c0ae64d545ab9772f91c352523250a8246582506722b4c516da2ad260c36471113a4d64654d2322d4b9ba322dc97983355a867ad462c664a2dc5ab24324bb9794588c8e1b1309ccf646314c129632515924356a32460c664a16a60c663b17)))) (br 90 (k 8 22 0x1134b48e97a96b8407f23d4658a5f314d865a76a4d5495cb63a5c92d475c31710d25e8ea1a9144c4892e47b856e12a51adcbd44cb953c9c98a2644d7270c7c89972d517a51a462bd3597a3e2e53b18b276784ae5a92c9d6e28cbca5e51add1f0b7a5a5ca733e1a28e24c7f93851e7e9589c3918c6924e9ba32932052e49c975194ecf2944895b1f0971fca329d9e7b135496564de72489378eade2624e51adcb92948e972cf146978b8b733d136ab04db) (k 8 17 0x38461892af4952b448ce142b156e6dc9c91a4a13a56963319690d48e4e2449d4b63a325232c5865c87517b45315c31725a70c7c1069536d869897289b5425aa55186d98689c34a112352c749510d4954a8ea26bd097a0c3d1654a27337899238eb156e14a9aa1a89a8486c64975384daaec515a8ba1a6dcb42b4c58ea6a30d1796a1aa121b196785da547944cdb6ab048c90d464a2ac495919234b51997a3e30cb70369e68a96c644aa0d136a9b625f0d494d513733e4a9aa1a629aa354bd288914acb649535434d537c64db1aa49cd55295a4a8c54950d899b69721a2dd232523aa76a5628756aa858213f2f2c53f47dc2af))))))))
(br 96
(k 0 0 0x0)
(br 111
(br 112
(br 109
(k 7 14 0x13a9984c912b733cbf2bc4cccfa2a6ab397c44889669fcac20e5e9a92d99a570f13a40a1a524a9275754d65a4d4954dc8199c4cd313a47b12bc8b72fe92699374d52d4bd13679492a4d3599655169b1d)
(br 103
(br 106 (k 3 5 0x58c750f48d0d) (br 134 (k 6 11 0x13d4ccac89eccd732ce232f25e65c3c176854d65e9ec8c5053d565535352fb28b32dcb9126ad9a8bb2e4b742c4c0afb2ab52f48d113a8bb1d49f2b50b21) (br 137 (k 8 16 0xbb1ecb3095988a9164993255a4b994329499a96a491353bace4b85a9fc58a566e73262a4a5a9caca25a9cd447522438d95339b911b7ac2810a6ad92a978a0cc4ad0e2819b92f43c9fcdf2ec385356d2f0fe97cdc2e238b32b8b3338b320cbb26c4091c40cdece1524cab5312050e2d52e9d065d9c734f9373d9062748d2d56621536214889964aa7c4aa6d0e19439103352721be3a54e1e7b2148326d2e2cd6eb9) (k 8 15 0x4f44f54599a6f312ba2c8a5d2455d6d3d99ae6515672f1435544e69eaaa6295998aaa8b3350e961969d23cab12ab9589392ce9aa969528e9aac66e4cd35272c951c99c465f1d059979352d488cbe3b230979b9725592a12ab2a6a5456ab9097ab9495baac9da3c5788d4ed653ca5b378ec844be72a38b224d236492f5d9394cc4dd3b54d33b3a545c64659aa69ba932f2a6999674b2722552d5cac63b1f296ac832ece952774b2c63a26a9ba776364d832b29aa773305ca54872c66a5654999a8a9dd4e3e0ad2a4b5b3a1c9a90a5aac65a0ab10e9333149a99566320c4e6a75b13ba9aef374c49dd0e5f0f))))
(br 93 (k 8 16 0x102a399430962854f4d727a47e8e888a29a6652169a6ba246b843a6e5b9572f24289d0489b5d135b29e9b9ae474d7a393724e87d1cd7bb8baa7a6bd1ed637abe0af371ae814356e13a5ea8335514652d4d75595328c8ed0c45aa71397851ab258a5f475453d4fcc45165e4ad465fa424bd6f4dd534ad6d9ea664bcbe97a42d5490a5e650af2765eb89d5a52b79527a49d7e51a5f45266a8cd61a4f52b8f82d572b6a6f2f12ba3a8c5aafca8a6f218e95147cafa6e9ea3f351065bad6272323e21b3749d450815150d3b8ce93cbcde47437c46d6af91120ea623a589dc5a95c6749d26699374bc7749d3eb3) (br 107 (k 0 0 0x0) (br 143 (k 8 18 0x4fd4b16e32cb323444af4b5274a9aa9d4919262cce458c93ad94754e9a9fa46c9085255123a93b2b29258d332e75324cb1a68584ca4ad34a6d2585448b9524cb26acd52d754be6216ecd2ac4e9565b865515123acbc2a8eab1093a4afd663225c912bf03ad84b551d375892a95a23833342c572c8a6f2f91c7454d264d5539793591896d4c752244b5264bd664dcdcb95b84de6b234ed96474b95fc4c116b732c2c6eeab4b8b72acb9d1e6251eb70f0b19d8dea3a5e2ab37514955bb4c515495653155966d5) (br 88 (k 6 13 0xb1a733756d3313e56a744fae43aa6a255354c8a8a55122d53561672548955caca224992e539614aa96b235368f1d12d4e51d4b94798931999414c6b70f24e5463ad525a95a5e8ea8ed3) (br 105 (k 0 0 0x0) (br 153 (br 68 (k 5 8 0x48c64c44a292b1d44c4768a26d2a42aaa91a74d5) (k 8 21 0x13f4b4a9a2686d44d525e2cd4d8ea6251e569394b28d2f868bba5d318784a9ecb312e4d9672f24c4f92e23aaf3b89a466aa746489d89a5693a4690a1b3d1318ea5a91a4e9095689a1a4bd394c4c916698c752b49d2329691a7a97c349da5f1343d3a6a8e44f622595518ea266a859a631d4ad2748c97c350f44cd54e90c1ed239a935229352a90a4a9114ad274768a2cd314ad2748d215aa1e6a934bcaeaa2aca9e8994e4c98ea1a899aa21ea321a93a3a87cbc9ccf5133553a5725a4b63a89a1a6a91d4c52d2232b48d2727697c4c54aa298c34ada630f3553a6123a91a4e90885868b74ee2653497a273f4c49727eb3ced272629fd1d234e9aa6b19a275755953588a5e95a4e505354ee422a5398e8b713a5bced2f89a1e6a9d44e89da4d664dd472752ead9472744ed4d3b989aa7f)) (k 4 7 0x25e96c4488cac968b588c8d271924a96b13)))))))))
(br 106
(k 8 19 0x51517505274c498864ac64996ab12554b8e89996ab12556352e2f3b126b196ad72768ca42324318f68bafc5449d1e4b11aeb22a7313251d5fb062c4bb33c20d9f1d90aad5e2ed1d9385fc7527434accc467862abd515dc8522484bf23a64a1eb129c45d7e5892d2be42bb0631dd175da0c4aa9643d624494e15e42afcb15da2d732328e49c2f4afa38bd58aa68a8bad0d8352d538fc75562a6ab11da8a938359e761771d524b915155acea4cee2e2ed695042c6a39115147e3b8352c2e562b2ab62bd6556d7662c86472b04b8bd55ac5215c88b0bf9199ebb4ad3b579aeb30c99aa3a6b93b33c4e95b64c5d1948d0f22e878ea9da468d22e8aa3abf35d760813262e49931919aebb41848d766bd6d154589a8758ea1e43ecacf19e49c5452d2b8b9269dcccd759c4c589668c8b32fca7898bf13aab43922db)
(br 108
(k 8 16 0x495134ac5664a89a574b4e454cb9a5cc492a27411155c8b3456dea9c3c495562ce8a2cd3149573191194552524b595e887a8ebd6691950d379d8bf50cb732c8c9971f8e87b2325faf4b189c5c9c8b3b9a9e514b95c579464a2ce63e2e4c59888cb349d2e2bcae5414c6561318fafea617acd4ee2f230851f44da357221c4690ecd548a329d8a232b9232cd4745c99b2b23b13588b14985fb351d44d320ea86a64a92348a826b34873a93a4aac55651cbaa2b2b1670f2b65fa9e9ba1a4e656b923286a562630f4352b669cc5ca9e2e4c595c7453a1a8726f135ec442b487232a2aa687af44652343a348c9f63a1970f2cc831068d222494b18ec644aa22ab5c9415c4a593a6397265c75110cb8ec3e26cf14143d192b626668b718abf24b198eb6c26f3b47d4e136a593b52c8d8ba3f3727e39a6f254756ed7)
(br 139
(br 109
(br 105 (k 3 5 0x95a04652ad0d) (br 102 (k 6 10 0x9daca3ccdc292979bc749bc444ed628e8811fd1128a8aac5574109316c3cb2c6955a349b9375891a2c48da2857a5ca1cfc92acd57190ee428d2659372ad624dcab516230f) (k 8 16 0x1499babec912f64d549b92b4112f1913aab099a5cb3ada564aafc479370fa34d84f212eb32dea29f8599630f2829f9466295244b244499664a353a1fc65a75562cc9326e4dd624dd334acada0a5ec928b191366593aab5789b43cec3ca7e2a93a464bf57a4450596578cb2beaa12e931dd3b0cf4babe6e1967d1ccaf08a2aa2a62a6c26d5f374ad9229657a6737267672929d95f434ac56b2e32156a2a329bccc3bd2d7f1d15e5d90d486d226c5795a629625b8736ac935994599a5e6e4cc2b59d26d794368a4fe6a62b26825144eacd373142bd66b4c357e0912b68a4292a731a32168a652ca2ecad2bcb1a2891cc89fcdd2b4bd39c5afa18b37b7a063313)))
(br 107
(k 6 11 0xc51378fa7ab727c2be3ebd17ab30b34566e535691467b286b4c55568ca4a26a49d4440d6e262c74d56c52e6eadc4c51ad3155baec50e3e8998ad3)
(br 103
(br 137 (br 90 (k 8 19 0x832ecad0834cd49ada322d0ea26eb0a1a7b4be221ed1a649627d1373993a20d8f1d276a587d2b57625519658d641232ad8fe0fe450cc828e84fc44c913a65c74fa4b13e569463591f2f566659542d896318e6358f64196e638ad475666597c2868fb2c831ace632e1a0fa5da4c5f639a4418ee5992e28c9f1dcb356d1d3d8b31de76434d62544e92a9aab51d65abc20c7b27264b2cbb408673993b1ec8315abb32d3a9111a3d888a54912a49d27d762351120566b9) (br 100 (k 8 15 0xaf244a92d97c770e6515028698e6b52c358a61ad3e5b926bb10d275375785ca649315e488fa40a7576830734e8ad0724eae491085a9a828eabca94b8532bc3d2440cc6bb0a6aa58a958d1448a15254f8911ac6f1cd7609d39ab4bb2a526cb0ca4e90228a639ac92a7743434e60e6869ad374eccb57a8c9298a2349d11a5691d4ecd44e91a550c7b99062da969ba15253149e59d431ac99a7b0d13ac5a08428ea5b98a811cca92e5229b) (k 8 17 0x91ad9726b09d489734b1269695e56565244695ea22bb054a44ad5196e4f9064984c9263b9075119c489029d5d98b6584aa24ad264790ad205255d996b90ad4c899475123c9962a2bb32d215c9545f172499a45696e2eef2868c74349da08f69b08a2a89b32d2a2ec612a4f6329f65a8d05ca74c7a58551d4959ba465bc9f18a4acdc4d8ae39d14b9126c74193916e91c9463a54751725d96652cbb5ea0c8e2e4c751420eb36f5ad6959d4952ca2d6ca211b45494c531cb6235412f51116f1d3285726e63d047b0c7546971d07d244e623b45328b1408cb2cd7224d8e24d3a8d3783f204ad0c52555a316725663b3718a4ab1c32ae4f31912d4654b434c7358ee23a9f27248a3aaf2a41d66a4b63aad0791cd5a474d24893abd658af4193b1ac4720ccb1f440a454611d368f69eae27523a5ca0c2c682ad2453697))) (br 145 (k 7 13 0x23ea34f48f8ab28cbe9b8ee4bac447d112c4af48556a58419564797c58a42af6599f2bd76b915659852d562594b5dc7d729ba1b630cb8f8ee598a5b2c55c7c7323ebb2cc90cdd721968f966af92cec0b15ca1acb2be3327) (k 8 15 0xab4dcaf1ac9ba963173750e3287a6c09346a6cb98c95eb31928ca6e5c953287194d95f1f04e91155a6caf49c5aae54559945a194b2aca5ace3e2e452e325da8290c766e86ccc0de9b92e55ced36286359673b5155e26e87d0d535c9415463a28e90c9d512a31d13a96aa2b9a582ae862ad1e579673b13d2c545a1ae451d5bc5b4ea2c9c4dd462e5631d1722e48f244592bcb39d89ba8cb18e98b5164f33172a284dd66b99d945316b99388f5e5434dd2e321ec998e6a98c659ae432572911194de76af13354cb35c8a9a66c925d5f450b1163334e6324e5499ba5a325674de76a985cced8b26e971d8f8a2ae61acb)))
(br 100
(br 105 (k 5 10 0x25c4b94daac7d472ecc5023572558eab18f97662a8f23) (br 137 (br 93 (k 7 13 0x2b2a4c958948432aaf1f2833d16e5884e9368728cb7258a0a06a613a408c5969be7649d6ca8a3e1d46d40881147122968911d5f06f11d2d4486d31e973b0ccd69ad3435b122c657e24810754953b439454356e6b2feb633ae0a6aa128a328ea9ade49296b433144d542a198a1909c5791262a6a35a888724e3f23) (k 8 14 0xc547d3318a1dc5197d2699cec99a3e47c9ea3e3ba4d339d98c0be4fa4d028698e5b0a32e5622bc91162a38f88924d774fc5baea3a9b6661124f8fa43a748115f0d629ac59d6225d8a99cac06b50a86b12b82d4d63bac4bf498970d69da6e5fa4e667315b62862d2c5b4989399a0c62a3e589574f4ba98aa29334d1065f8b71bee6a5d6c8f96369448a5a6e895a444d352b288b14cc86b1452eaf1f4ba6c2f8b54489aa4a5aa32a2a767a4345e8655aa24a9aee8ea74abac63e09d9a96aa289d3aa5d1f0ad2a4b52fd264fa3f3f2c45aa2666cb)) (br 145 (k 8 18 0x11ecfa3e5f9032b5ad3713a2fe2a10aa322a8727d62cb1cc832b69ba4c5057e54d115884524e7abb16220c41d645893f3d4e97aab256235778f93d4462a15e5188d4393ecb4ad6239846a75062c5155588ca748fd452d2227324a9eab2af5dae42ee3e2ee569b88f9ac5663eadaed374ac83162ab5cd8c8c919a1a6e2bc49ac48766c9a8d2c1ddc912363e28ccb2ac2bea2a0cf6573b05d9625ab2c5d962bf3163327) (k 8 17 0x45444a8e99a3e4b8a4d162aaf22a58ae45262b271494de2b1d13b2e52e514da1558e90a5c92f194ae6628a42a669d44831a3444a67772a73b27f1d1d452d4d8ea4e3e24d5347d3d11d49d6a42a2447c939fa9a4ed2721c93428ea6d588a0a72a49733b15ea49539dcac52657272a29bc74b4a6e489534cd728ec7ca0a4f0d8ab2c2432547e762ad729389d2eb79214578d2489d49db145053944656a4a869ea6e86a269a089a2abd6d58c44cec914772611f4668b334ed1dc293b25b1f436ee2242a6a1abd132b09d4b4af44a4b3b15b95a4b27b489ba932b2bf33445411969b8a32c44dcbe562ac90cdc918fcec2c851ced3311288cad25428992752132949484da4956ab914995a1b2726e9ca42a0c762abb))))
(br 91 (br 105 (k 5 9 0x4aa243ad35114748f92bb7aa616d2b9ba7a2fe8eb114d48cbf1ac958fa4c89a561ae46bb) (br 93 (k 7 14 0x13b47c1ad065aabea594b57d371032d2b69ea6f19a6c4c57d4b89a4e2bd1315e812323f15f8951e9a5048995f4d64ca32b15e4ae4e25a8957d4b4dc3485a3ead51989da41228154d0d4dc738984095e438e713b49ec93a3a2ae3f150a115b50d953d18f792a21dd3757c343da6ec547c4343f4191c3e95e157adabf453994b869ae262be7626b5b4f64f23) (k 8 13 0x1331152f51f95b35592571d23e8aae43151547e573b04ba1e46accbf24d9a10f27d665fac51520d7293c8c408e64e61a52e6e142b326c63a4cbf28ac5a6e5cccc2e55331e575b58939139a297224e6e63ac67a21a4094b56d8e6b18e56ea69bcec63a472b15b409ec9b98e8690d48acc60c9356d8e2066e86a6d8a4ec9b146b52c68eafc2cc9b8e95b2d0f63595a51c8e3f131721365f20d1f435264481225995b1f2fd9a93a4e460b991c7d258a91d4ed231239d949a2a4e8ec5656ab))) (br 85 (k 8 16 0x17f232ccbb22a5aa6a27b5b2ecabd1e772b13e959665da2b2734c6685164699abc8ab34ea9589e9d5a62e4d35dc7c4754b4659a9da4e33489869155c8b10ea48a3c832fd2108d54e3e2723ac7d628ab3423ead27d0f58a2ab9232a1a2b279190d4cd192329288958a2b1d07519d154752619c9f23b1f0ea8ea1e4fc6562cd23e28d6286ae5960aeafaeb5114647a865fabd2747425d2366922579129da3b1f11d2cd63330752c59a544af58549a2a4e8ec542874549d5e8ea76562b69ba43232eab3a5f2b20d1d22a91c9d7611232cea2252b1f0958fa4d472eda6bd) (br 94 (br 105 (k 5 10 0x8cd153754c5195a958cb1ed624ad131f11d8fa4c47cf62891227d66bb17e41d1c26f0d91966c5) (br 93 (k 7 14 0x894552308740919232871695b0ef2310c8710e83a286f21c8217d56632b321c11cde12a36a0cad2d50e4fc8caa2253748cd3130b543a328aa1f1d2320895a942da9029d246369562648d0d4664e9103bc4c9548646af) (k 8 15 0xbf24cb14ec43d62b9162cd49c27cad48c56d6d622668e9ed4b142a1ced2356d260f24b90ea312eaf2fd8a16a96a3a56a8c49ab68eafe3e21a9b8874e8aec51fc5793e9341c4c17e9d17ec52471f06f1ec56d6d628f9ce260a5c653b99a3e8aa56918e93b13948e56ada76c5099afd8a89276932b69da571f17ea0a47155793b119a8ac435a571f1395e5494465691c559a48c234b13d84e2592d464af3325a24646274b18cc7c87c5572b312e508284a38fb352713e56c4d261198fa1c52cbf8ca1a10e51afe3eb92332711f2e63a3a9221e4914fa57134e85693f1310e449671d1464dd19475264fb344697eb95888fa5686b35272565aa1ea0c762acb))) (k 7 13 0xa5a66adb2c4daecb30a3578bb2fd7266c7c8c91f9d9195791f66cf49da66918a2a764fb2cbb5792366cdc599968c8cb26c5c95ebb2ce7648cbbb18b34564f2b1633aa8e5c97695b4c6288fb2cc72ccd33393347c57a7e40a6c3ca7eb334cea4cd2bb1859a669aa3f3b1d4428aa4aa6aa113a96afc44a46b534d761369cb1a959a73d2ec4b89b5accd3f13))))))))
(br 143
(br 107
(k 7 14 0x49a0449cdc17caf1bd53318872bd2617c4f21d4645686ab0ab51adc66d8b4fd5b52c408cb3b4993b5dd764384c51549977372065e2bb7b4fc44932b4a044fe6e6516b2ee6e7313f9d8e7455b8544caacad6a48894098e9326e63a232f2dd931325e262bb2bccd2cd566496ed3)
(br 136
(br 103 (k 7 15 0x9328c25cab43d4628e9626d26cb196b3137bd90f52ece1595363a98ad7379f94b43c9b2bd6643cab5dccc4aafe65a6e22c2ad2aad9777b1dcb34dd5e4744aab29ed153b9f8cb4389796219d0f4aaaccb2ae8aaed721474553e1b2314623abfa6ccb28e6e2e4599d467246bb5a94b26eaf1767d2e49ba9653a6d9313) (br 100 (k 8 13 0x4bca34f5214cc9dab74b16956ea60a95a93aab51a672b10ea59474dd4ba984eadec2a1d464ec8799899a3a8723a9b49b2c56cbb2accba28a75fd3710ecb1a63a2bb1d1a54b4f67628acb24d1d4ec194b58ea76ab3e85521487454b52de4390a4ed6a5e97ea329658a6e5192ecb16a5eaad732309d4dcb931e764ed0e31ca2cdd4b5b8a2aaf699789b99745584a294565cfd4b4ec2cb459faf2b0c742eccb4ee8aa5cf4514c72e6e33991c4c3291e535235c956d3) (br 91 (k 7 15 0x10f23ac1cdd3926f634fc8797e1124594e9fd2caab32bf4ed192770f55cac2ca1e2fc4de3a989725fa1e8908b66972a75581cc874ee7e33aac55abd2626ecd11258ae5672326648c8b8e88a9546722d36254ab57aec4758b22d4b4ee6e52d715f88e8f246ac68b0b58ea8e4612357a84b55dc4c2a97a668bb428a2cdca744cead3) (br 85 (k 8 15 0x718c8f31d26695a462d5458cb344dc9bc747b54e46af13748e2a4a887d554525512b934c499465991d28ca9966a39474b166bf28e9794659c650f9589592e632329b9cd7328c932ce764748c91a51ae4af5d85dcdd7327f1952d3b4be661974755cbb4dcbfa6e58eae254cb29d0e16a8ca559132d3757c74b1a6e4388725d3757cec57cc42733d1f5692a7453a90f4ed1d5aa2acd0fa66aca1f62a125154aae6464f555515a6b1) (k 8 16 0x162cb4acbb25d1334c899a68d31c899a634ccd44cbb5ecbc699974729a899a65c8d337898b2cb32ecd312ea3aae69cad855ed53318a344cb32ec6f34d3f4ae7614689976af34c2c546898a325d9669ae45895e53a26519a6cd5ec8c162a3cad4ead9722465cad411e9558a4e5ca34bf5d8bf4d94b4cd532fc4e63a5c92b16b1d334b958c8d961462f4c52bc515dc8e268713b8e90eaa9533393ba38875d9a617643c4c598bf89976af1234663aa38cecd15ed35ea4c2c63a878b11787a11ab12bcbf28576499362e4932bc9b598a123aa58ce3aa5c5eafe2699)))))
(br 103 (br 145 (k 8 18 0xc92ad61a2c545ea6aa5c3ca5a7a2c53d8acec5d9532eccb4fd9215ed3cd53f9c8b7196a7176c72b6a599697b88cb1acb91cca32cd0f2ec53a2b39b48c943cbb26ab2ce6c31315d5c68a4de86a39715e69a31d3744eca4dd47978cbaba962ac5daa6cdaf6c5cbccb1969dc4d4ba894b13b32cb3c1a26a5ce6c31d166659256158d3145d9975d5ec65cd4c2cfcb984699296d14b5bcd463aa79359d8c8a6e92aa2ab32cb32ed5e30e9bced4b1ac1ad1a5aacc9b98ebb2a6cb899132be1b590b35657261caf4fd0da2a760cb4cd87aee0caed6455b172f52cc18b8b2eb2a5cfe3b19092ae51358b12494c555462ee2beaf74b1772f137aec4e3a29e9dc766a14697aacbb32d4b44ea731) (k 8 17 0x1773b2e53104ba6ca32ec9ccdd733369ca6f49648b91762da77375a856d0d64ac69ca6c54e6eb9aee5b130a38793b5a92f2c55628cb31929693b879569bccc9b99296d8c9da9298d4ca996649d3799d2ca9a93435d93759c43d194deb2a892d439354fd515889f92ecfabb19586eb432cc87a6e96d8ca3a4e9b896d14ab4dd26274ab518c3a4f8fa19674b13f2ce329ba1e46706a5a761730f52f1f3329652d2d9894b50d3ba8d4d96274a5a86bbb0661d779d93ba9c3c9daa64fd5954553a5ae6c93069794552caccfd6327697d769226ccb2969dad50f98cdcc7aea4c5764dd4554d962a353a5cb6271d)) (br 142 (br 91 (k 7 14 0x3589da4d163dc4d331729b4ac9b98e8aaec1f6462e4a752515958da56aacd308b5398a11253decbf2973f11253a2d5355844b1264a32a4aae5617e97aac7b22d532c693d2d3b25a5fcad6654c91a9696d1445a969dcdc8aae491a968797e96ace261234568a48ea655a1c912bd762eda6bd) (br 88 (k 7 15 0x5447915192a8a2ab518a951235134aae4599769925a2e5133c86457946c8cb552d2da8d6448d565fa96878669565cc8cbf4dd0f468ab24cc52cd3b44cf2334af5a8c596ce4559762acbb32c3da9a36d1497439375159a5cc64204ab2e4a9cde462e566a6b4c1978326a3e972ab1961f4b955d442e6ba32335a8a573b91891a27514ee7ea69232473f2464bad4c58c9a6614c55954d13baad462ac9) (br 85 (k 8 16 0x2a28cc8c449273f1123fd34a4c5449d964bd4e5f95e4da743c8e24089d17d223495e2457248ec252d2ba489d8c994464caaa95e8a9b4a6a7e43d3b1722fd9751466467d051b2e7e21c7d11943a76468aab4d30e6449724554d4fd3b59c25d46a1d2cb3a7f332cd536594b564cd13f22d0e4bca35799b3925e9b97e4388b3354eb90f244a725ccc4335712e54e2bd3b199194b50d15296a9c8d7664531246aade58925aa5b24a5d24c597248e8b19958932eda6bd) (br 76 (k 6 10 0x314468f2a71ae46a34ac2243ca9e4697926b309146aec525519da2a60ca9cbd4b2a35927e62c66461513154723959364ed2f2a6acc8e26c9) (k 8 18 0xb38f254d3fa595352d375844561f5189cec59e762a68795d1c545134ce9a95a2b2f0d251a5e2ee2644cbf4994554d961454e8fa5a98b51a697b5ad4b32f06296a3544bb44e7644d4b14da5a764d54d89d46c20cb9ae0d3f5454dac853a1cc532a9baec21caf51a4c5dcec5768a5aa6ecb8cc8caca5ea6b4c28e4604edee46a33d9872a7470a391c4e9660ccd13187a6e57c4e7629c9dabc9d05c97e4692666a9c771928c8de46a1e46a345864a32a7958a18b59da1c4de769325a9ba77532560874eafcad10ea3a2a26a9a6e349196684b88744d1a21cd6388f69d5cc8d960df2f0ee3394e4dd2e0794e94633ae42246b4652e51b34df2316a5fa468c85a9dd2719c972fc5748897334be4ed5e93598585535a8891a5494651a870552cc935a91a910da3d9232d46d489128ab24af5d851973235349dacda6bd))))) (k 8 18 0x51aa6bf4bd834f50d146589659ec64576b24296a9a8cbb1a1a4d46469a4c9565e95a9ed462a2744ed64b12ac2372ad3a9aacaee32b91325e8ada8cb98a84c89d22a8b5453f5196eb98c9262e45cc650f65d3c5c92215e62ac6a2173713072b8c9354561f3b2e22b771c2b222d6a5d4d3f9e8b897a49b568b56d4b4fe4a31cb996849a649babe6a22cc754c5b926af315761532750e9babdbf0fd772e2a995d961975baaea1b362de969dd14a2dbcc7162b90b94c95f350c74c8b75798abb08755d16dbaee9ab1ecb137498af65cfe7313146a5a5e11ab92ad620ae36a34af538af5d90d23d8ad3)))))
(br 145
(br 137
(br 103 (br 101 (k 7 17 0x1dd5365d7f4fc11ab9274814367e23b3fdb95f52ca35fea64757f15d3e312b2cfd5327ede3133f5051d16f5fcb651d4f4e970b9359513e91d57e8659d3d0f165408872caaf4e89f43e1aa723a12eaf275634f87d43424f565189f439f83b92e4993fab2a2a32ec4ad8ea62351959cdc6fcea43752c9a1e43e2b27) (k 8 15 0x14f49c51a5c97a1ea707d96926c71dc518e614643a7d0f8689327d0625e935bd451deb65c9aca287d638a317ca74e89d48891514d65cd2c5156fc39726389d10caf28e6e4dcb92d8c7242a2abb37399452e4d73b10f9398e245874bd3956ca297287c9c469dc86972b7358b916e91a590f12c1ce1ea7b1cb74de76b32869d94354ebe54e5e43553a78a9cb53b12d44493418934ed1a5ad3c96a969d88ed45194469f6f25a889672f6382a34f4bd8ea99f46b25f31153a7a5f0d5b96337e87a745bcb64e1315cd0d5ea775110ca292a8ca766e20c6b10649cdd27106b716e939bd5ebb)) (br 136 (k 7 17 0x4ac579425aaec5150ac693fbba96c92ccd316669ac4959a621ca72bcd35d84ed3a54b125195e5fa1c9714562a9c9334d92514616a6a29575dd274be1abb10d5da8a59a9cb95b855d5fa2b0a5aaed635b14e4994f57d375d85aa6e90aed8d0b99fce45a92a62cad620bb2c4fa756148521a3e972b51459b93a86b15933d) (br 100 (br 105 (k 4 5 0x4dd635129c284ad86a6ec5) (br 101 (k 6 14 0x9f24cb91025ca1d770ae579273703e8d653515194e86b5ca1b3d29c545213e979484d650a8686aec10e9d2f4a162d431a491a28a1a76a62be6e50c21d4d2f6a3795c89ad061b15) (br 93 (k 7 17 0x1429ba1a7711c6715e3b972a72569a8a095429a98a8a728ca84912327d40945206c2314454ab799b87d63a1ab710d31515ab8ce17eaf1de6e2e54e2847729c7d244215424c92262abd6e5714e4b18a274c7314fa8685451d959439ad14bca876118b6f17b4ae830d3586b1f4a2aa6c522b0d4090dc4a1c5e9432850d3b88ad5c86ddcb735a7c50e8ab0a428698e314a150d0d142869dd0293) (k 8 14 0x2d4852242b4af1ad3a930a7a18b9274d610e3485b5150840d0c7d1024e9aca149ac45193b52c9dcfca5cae8a5155b4094b4aea627b41868af24ca72f5574ed2b9b87b56d2b21b4b41810cb12152739d14a9a049d1214ed2737242adc3516c51352e5212830d56cd6315430a3a29726b9d818d4e9b98f6f144bf95850a4c6b2e50d3d87b1ac63cad063150d144ad93e35d0cbf21a545394668a25919484828e8be27f45475534355e232c51d4d25dc752753548a4d1715)))) (k 5 10 0x8c89345274b928a24ea69bb140ee2396f51a9951a2ac29baeca096a348f24c8994097315))))
(k 7 11 0x1978b50c8a97665cac53a8e62b4d0d505270bfaac43aecd35e8bd658b951e631d0ab32d72438b32ecab058ae5675b17248a6a9eb2e622e54186b3cad956ae8a721d9ebd9159589cb34514b55ccc67b11))
(br 137
(br 107
(k 6 9 0x4993b2d6931509339902c534c498439275125f5b5d89f584738aaf4314b5b36326f69dc548aa7a98aee6e169525128c993154f68ab7)
(br 109
(br 105 (k 2 2 0x5150d) (br 134 (k 6 14 0x5152d11564b129ccd44d53943e5f5907d64a6a11a64cbe6f4d21e9697e6491a1a589564c99ad0405bcb5593e91a5396699274c54b89d5f84eabcbb3159311) (br 78 (k 7 14 0x4d53d26b154ad2f0f23288a94d933708acbd9232623690e64d4a2c744dcbd93410870fa20a3a62d355b3d84298a5494ec910a62a64539925792a81136b14bcb44d90e8d2441cd2e8a8af2456662afc2da43cec91a0ab265865ace6b0f) (k 8 20 0x25d9e5469a3aa767d0ea2151a9129a46a7687b346688d1d4cd2c8834650f324d6264a9324264896492e96abc64ab4fa11c8aa6a7dd791d4458a4dcb4a6ec9a18c91d4990cd25485a2c4732504c90b31d444a08bf88a3b45c58cd0de2ca6b45be862a5c2be3a4ca231915e5390ec943cbfb7859192879ac64a5a879f58b50ec225d0f324bfa999496acea7aae9c95f3250f55e764b44e65b3b45521a98a2b25198e85921e6b07764a1e7d21e9f97eb310fb38b259df66a54ca9c44af9925fcd51db78c943cbfb08af20c8b2ecb71159da229a92a7d19a590bf2ee229db148ea229aace6e730b12655918a4e65b11474a28c52ce6f414b88553497d051515b1d6493f57c64896cee9a4ee82316224ee3b378c939564c90b39dd061e81))))
(br 136
(br 103 (k 8 14 0x2e53d4fa3a951d4514c72e672c6afe52e3a5da0c4f4438fa939c94b56c6bb18931673b8e9414bc6903a9f4eca593b1d518b91731d658c712a4fae41f6929d2830d5dad4266bd658e64192d52d370f653a96a0a5a9b32c9da8e7212d53d96419469f52ee20e663a4c6388751b073b0b93d94ea5a5aa0a6c9ba8ab2b2e3a970f6cfa763584293abb98e9bcece62745931c3dc3497438398c24ba24992a43a8b262a744e972548d662a144b93a2de1a7d4d90d1f44861a639ad26172589527d0554e9942e4a92c4fa32cd44653a4496275172b5172bd6581d59f4e96b0d10d2a9f4639ad76c9) (br 94 (k 6 12 0x1534ed2f2bc6695e2e4cd659464997626a9d2e5459d89da4c49a76a32ed6e56cb32ee5f3334c2be1a2673b4be8a3254117f27a9a6e4bd5bb789724cbb439a6c5) (k 8 14 0x4bcd3126c513926f2b97cf45dccc55d762ee669ecec54e5aa2a1aa592d52d0d5aa322f6a5ce45ac74a9cac5aa32bb0bba98b586d6d8a698ada96a9ce44fd464d8b9539a72b2329b9a6bb9e8a29729bc749ba97390c65f9665898b2b28a86a6e95aee66b70b52858a698a125cb534d622633d2cd7625cd32eede25ea12d4a2a1a5c95f9b976b799a7c52d2bafad6a993f979a61a47d2e4a332c97aa73f34cb8d367a31429cb14d9732f04cc347d5158a5c8b958adc9fa8a9daa64e94e58a4cd3ad853aae1ed0d49d539787b15d6e49d6c9d8d74d5d93f1434d1772ee1a2ee8a5cadc56d3f32ebf8f17695e0d6b27e9a85bcfd4da287d2ed733b21a9f8ca5c949a2cbe66c9)))
(br 105 (k 0 0 0x0) (br 100 (br 142 (k 8 17 0x13f13b4867e97ccc4ee7e2773f588b1c98a9cfd8b512ec5da8a515376292f99d341de7641965545965d93615357d3750d335dd9c2eecec1a66a8cec276ce2752e438b3d151999b2c5c98e287454bd3a4d6f22ea6c8e4ec5b1ec5967225ea2cb20c545392d5352aaec2468a4e98e9b3e8a34d4a0c94b21945712e4895e16a9f2657641936b914649b1cd617759cb79dd4d370a73996c6b20d4b0a64ea6e9b62b3c59ebeb68a298aa7acf3b5cd3f4ae920cfa2d0cc59b8bd32c2bd8aa1cde724dcc56764231c6cd879ba8a6393b7918e4ed268315) (k 7 17 0x5f21a5b25a10a3a93a47b3853d2e7712c534dc93a184f244fa10e8125c934dd8a5052d5949ba4e1a9b18e292c715e4890ab9435366b15e4889d2e4579270d4d9ec102af27cad2dcc72e457a5ab2c353635a0c1ad0226e6e26d3a13a2650a9b24d8e28257a6e1aa3137a0a322bc96a6a81232553e8650eeb913e51906c73583b90e33906810fc6ba18af2f61abb)) (br 103 (br 154 (k 7 15 0x4dc17b7b3dc3c13b498793958d715465a9b17a50539968b94e56abb1af5ce5a4babf5b276a58b98deafa6e5b9968d2934b4ec9d9e483969414ed4b1533731c6590659ae56a26cbb2eaa8cec9d9375daf4a1a772d28a9bb2e1f1d) (k 8 15 0x639731918b2d12d4dcdca0a72235498c8ca504bd2c56abb14d46abe5e9622f4b126d2e51519a0dc414141abebb5ad5b9692d12c9b9bd8c25e8aba8ea1e52a16ebb1023a92e4690d5ba6c91a08bb2e4b313a9b5883d96eb32ed7b0f13bb7945a8aca276932dd592725ccb4cb12d3796e9b1265ba66a8d2c4566f414b8578e6599965d8a94b6773752c4a8fe97a749687da5966c712d5da6e59ae56a1964da74732e5452964d89cc715e96b16a58c74de7665974be94ba298e4ee6e6f12e574a59973f9b897a294b4ed795958e932a24dd3f5e58e5cade3232d4b18f3b0cea8951276761753b969977d17a2d565968a2ccd4b4dd97592765265a5eade1f1d)) (k 7 12 0x2cc5990353515612e43094621f3b4bc81b78a8cb54b5050fa98a4d353f9bb1454d61516a2bb296959965db1e49a6a0f6a2a4cc51ad2b2ed6e5ad35585452e676464b95165f3313b3230f3c93b2dd0fa097e13a9528287e756b15)))))))
(k 8 18 0xab50d374c53b08798966bb26259a2acb34c16f315d956335372ed7a25eb5cc42dd3659cec2ce77273342c57245533938b11633366aac167155c8b16698a5daf656232b117a9f09f5ea7a9bccc9dcac8a9724e829e62a3ccd3d4dd3b4d49dcad62ab65855d6c58ab6a3cc5a7111272e6568e9a6c912759859af63a4dcb34d459cce7602c662b94dc9b99ace22058ccd7293cc4558b320d723ed2c9da964ccb94eca3d2e622969dcc66e50d350b94de874726e4dd9426d2ab8a6b3392c7596cf16e558ab18c65ccca34b96354d3328ca92acbe314da4487332cab678b72ee5baaebf9dc67cdd665244ba2b1151c9789baaeb3226c6c38b1235112aced9a4eda6db1565b9a6d7))))))))
(br 112
(br 105
(k 8 18 0x24cb121cbb15ac3127224974991d54d1b23a86ca56217a86a9a88a3a66a5d76b7162474cd2d5774728e4e44bc752b23694a1ab7588bd2b427abd2530d4752e2169a26690a5d9ab716ead91a9f2ccb55dcbc94a5e3f9625dafc4beea5296a4a8c3169464b55bcbca6cecbf2a6a6d959aaa8bba282dcad2d5764a6732f51e5a066adc9fa987ba4d345699a9717e6696e58ace3b1f06590a58a53353350d4490d10d46e52a3ac51f52c3c12b4295f1b58b5cdb)
(br 102
(br 109
(k 7 13 0x21a526668c90d2951957cbd474fc99a969fc7c2be728ca924bd415298a22e4de5e972948922246a82a9a5f3fa289c917add14c5152a528a9ccfeda4e425c7b9c9522829dce54b2db2862cb6ba4e51904ea8cc34ce5e2669fcbea6a3cb6aa4cd2b4b61b0f)
(br 95
(k 8 18 0x46d11555214ad2709693287891d144cc452d4d51d8d95c8da4e812270d8b89b05f2b91e9923a2662281379531dc96aa24b53d4463686c5c536229aa8296a3a86d1c8ba3290a1b27498990e711434cb4389fa46451555519556bb13913297aed2b43e365590f398599574b56e55833b0e4b9ecb797c6c2922ec7b4cc6c8da0553adaef1743e3a2ed2b47497ce49192b9fc6c8ec8456cbb4ae3690c5c2652e2894b0f8892f43cadb0ca38ee93a4c7b0fa5292a295325b91d4acf6ab21e48c9cafe95a8f2f43e36570a3a39ce32214af46d572dd112d28da6690897a651b2de1f6d24288c4e1ac512f8da764ee1e4e62e32c3f956b74bc51d2b4997697c6e3245d1949d0f8e85dc6d1d156619768ec3e231f)
(br 101 (k 8 16 0x2651e1f89e3790ebb1d41bd76930bb8ea24274892ee425163a88c7c23f1d1323dab4834e886a229d3a84752146e5e9fa75371d5279991d1d4835888fc7533448992c41670d5064e8ba1c918992c51f8da426f5dabc93a5a8d8be2731b22c8ca227f8f9174481ad2e43906990834ca2c48c8641a3c9303e9d52e9111f8d8ca4084652e91cbc7f86ab44c91eaf12f8da5a1964257a257624f1723b1b2428dc6455535918a2368f65994b0d58adc4751e45c7f2bc6314f20e8631ae689add7615e5495a971fd371274dc88a328ea5d3aab224bb2de661214451d55a5c9dabc31ade3f0f) (br 91 (br 93 (br 68 (k 7 10 0x9b95b8ba5f1b29298c3c2654da4cb4a2a6a1258a22f454dc912c4ca2146547c8444e5e8e8af8790f99897a8643a6f692ae9bd665a5050f0af1dcbd4b6b699cbe42313372b271484992b698de5a344e370d) (br 145 (k 6 14 0x99c351d52513464b3b6ea9a931b11b4c53545ace96a42bd8af2f52d86a27272268da4f3724249e1a8cc5d1f) (br 166 (k 5 9 0x25e9ac6d272371d0a3c6cab54e5e9e95b1c5498fc642935330d378da5b11) (k 8 22 0x1394851917a8ca225bc6b8e8999089916457926ad1f46b0bc531868f1a89ea6b5950521125391a4569625ec64a21f48f20c88cdc97a1f135266245d2f0ad1f476178d6478d4868bd8c9479608fd2539adc744f65b1115719093d6d511e6b245e330dde93d4bd2713988cb5190f28cc3424caf62aea5aa8a2d46b1d0ea485194296aa2cc75e5249a9178c89695f2f868b0d24ad4663a2647988d6f4221b5b088cb6b69cc5d13139adcdd1f22e8fc6d332f6d1853a9a2f0fc993d5445a8531a55a3e8d650cc34786322d075bc290f46424d3224a330d25b11b4913236aea7a3153d96c442f65e88c344dc8344d32a4c76ee97169978c54f6228ea3289a6218c3b2bd534dca8a6f318d92d19d3d4cd1346d514c64244488c6e3e9397ca2aba9793943c794c56988a324bc8dc5d118694515465594b52ca90cc63a6d)))) (k 6 11 0x2be3686a32c54e457a7a146c51d636435132f23686a332711b5466e47a2e97c84111428d3474b8f698c3c87a4e25f1b23e4243c4b9671b48e3243e231f)) (br 135 (k 7 13 0x4351d11951d2d8d95a8e84ea5d1d88c7c25b114750d51c8ec7d2e36912c50da2f8a344c998994188151a1c41d4c1f53289911568bd44546ab098a7f1117b0d4768e4451d8fb0c4c53fa3ab7174b8a4cfc9fd6c519064dd0d47586970992861a8e9b44451d618c355c7d1e21d2123c47a8c61c6d12bb) (k 8 15 0x8981e53b2d8891e265191a52f56a8647672bb162445354b4a2b1aabc351d23b492429ca6a96a1a8e9c5771b0c39791d8dc9c0de8f2052723a4f6231b0898da4f0d44d7646d0d62a8c23cad0c596c443887e319271b5dacc4e5118d9399088dc650d93aca22f1d436a20a362d6c90a247f5465e46d0d465622571b45c90c451d8f89c8c32ce5f2149c4caa236a660998ba7a8fd149ca5b35316431b24e8d956a98ab979394be2f190226b6999424da641572146eb68f9781e50a4cc6e2e2655b0d1453153d9684e68a42a6aa4af2b798b178d8ab9986f57cab4bd218fc4576af))))))
(br 93
(br 141 (br 107 (k 7 14 0xa152491a8ec0a22a0891d5db128eb22b485d4885a497222e67a5eb7a8e853154db4cb44891718cc32dd2f33c4de224de5b47428b956d1423c8d2c59e23d5633e2e33cb399e47a2f235bad4ad8a24b9722de9fb0d172dd0a2dd6a2dc99444af6299f21) (br 134 (k 8 16 0x10f4e9235d2d6a9ab2a3d4497a23211422bccb264a34e911274aa43caf2fcda484bf32832d3a38e744d2844853b113a96e1732f27b2128d5a1129119664a32879469d25f215ed149089d96a8e22f7754d4753523a892143c87d1ca3b3c518cf54d0f53643510b797acf33172bfa28adcbc97ccd4754496a62a8c5eea8516233d232cca3548b348899abca8a5aa2b3c5a4b9a8af299c3d3a2332d4cd3d2b3515ecd44fa224e89f4be5a146978784fa14ad5787f12f42d14b48f236a3291cb4979414761f215b8b49336d44d7ec5) (br 142 (k 8 17 0x5baa463d5eab8ee5089365a229d13a6452b4dd491d65e25e67a767a22f5b4a4bca961266594aa2ad4f488a82569d6422652d444713c946242358f2cf49c67c3d1a5fd1433c512cd52488a2a42cf25f57145ada7b370aba5aafd6d2f90922a29471749ca8a630f4ecd490a624e8f24bd27089ad9671743e8a223499aaf42928897b3197a8e2732f4b8a9cbe4624ca11ac9722c9b94249a3c4ad1f112269b972ad1574ae22716792393827d4647a5cb7172a48e2cf8b92d2f5494e4b91135b93e94a673133e1e13e88926389728f13e49a46a35fad44b497a9b212d44b4b597c8c12e794896b275b92f2ad7e0f24c8994488628d6c5695eb38b82245ab0a975b1114b8ee5f90c511326197e1ec5) (br 136 (k 7 12 0x51d1459cd460e5226b1a4e98d276ae54c9f9a9394b6564ae7ab51454eaba2dd175a94512eb532294adb219a8a3a7b1711298c3e5abd09e2429aa5a978b92b2472f45d1f5b89d2dd212146b1755e2425aa5c892432d878932ad7ec5) (k 8 15 0x69235a5564a92e424d232de524c972acd145b97249932519622e49967a9a59a47350b39aa8b1919e5989d8c9574b448872abc7c2b63f199a9355168e4b64619d6c4ada8cb5495162e25e878b333e332d24295c7c17e67c665b4d05197f2196d165225a8cdb491243574ae7ab516aa294d4c4b39684c50b756c4ad252b4b025a4ad98933b6a333526a87d742cd594655a465599ad149791f9aa7f4d1418f8b58bcf642bd25e43cbf4bd3d909212fe462f464a733d8b91f43c5ba2e8797f219a8994bd595a4b325f4d14d4490f4cadaaccd48bc8c5654d97967199690f47caf2fc5fa1e25d2f43d235b8bd2b45696f2d4f5358bc8652c5))))) (br 134 (k 7 13 0x2b74328ec320c6293a274ee25d4223d31092975e889cbcbfaba8c14723c4d4ecb65e30d5e5089716c892858a9909bcbcb99895e4bc85152a12bd574859e18d6b54c89a42cf45c3baad2ead242678af1d485252914b844aa28528aa8a45212434312f44d0a90cc57a25e89cb48ea532112eb0aaebba444a6426d62adc4c4974f89087725c7389a748d6794328e2e12e48ab56ecb) (br 142 (k 8 22 0x4b51126465a745b93a88996bd16a28a9cd452116a90cb465a747915a5eae699abc6a2e699a272f444cbbb88f16aad28ccb288912f51227251a22c511e65a74ad222b5de83cb14ad2225691e65a746295a9111796aeea893ab5d788b2bd2d14656a44629e456a74cbd08cb10e25a2657d6f262425cab4792f4569969dc2a5c16a97518ba4788f9c8444af4e922974c9965f2ea888651d53a48451d14755689cadca32b5115a9b42ba9d484ea2b4ca9a896942a3444ad252b75a9112b57b310b68f887486222c52144d960cb899434389ccd45d97a229d0ca4453a30c844bd0ea928a9aa455a2b51a0ba7747ca113a56c4443add6acf) (k 8 12 0x19e9d16e4da1456e5e9f996a1c84a2ab2be8ba516326d4c44bd574ad0a51a429ac449792f90867c666a27f1933d39586524c53f4ac4ad3e8b94f55c9b19994973774b8b727d75274bf9899f2d88ad48f865d46425053556531224b48854d53344c45499692f0b29f9131112188cd6524a5b112ead4c51125248663358caf41455bcbd3f50e5a2aea3a6f2d16a21d3a97039124594b9b446897a425fda65a898892d4e4b515344d1fb4969a8a8b21223292233f9a84cca3ad90628cbe9fa269716e569469f9b49fcd632c5))))
(br 90 (k 8 18 0x8d91e4dadd778e9aab111b458e651a7e36b142ba9cab44e52f50d5b212166a94890cd6362b43e8579ecab4e84b9ecb72ad5a2748a2429d4ad5d2149ca42ad4f89d2b65f35888ad2dc5b8b756c842e68616f5b2e537998e621d2f485064855711968af4d4c90b392e9b9ee662bc8b2185f22cbf3187b3587b398751ec2bcf69f4192f485571127696a3e8895e278ee8b83b4591b44cd62732941848c8499cbd1355adc419112227b4b92946d6e21c951ad5e20ce625f3b4451f55ab63a4c4a94a420e96b7b03196ab3cdb) (k 8 17 0x2b42b962bd12d2245f5467e2228ee0d2ec51392dcad62a5a8ec7c2de424e95a16919d2a2ea429d88921444106871ad598894330e42ad968a94e51b0c397a4213e3b9ed0f11152358ada525d908888f6970aca91cc88b0d0ead0465294e92283252c356a542456e56b163a2942a4d62b74390ab454cc390a5e99c6c3ca422b552b786b3c5891162a3a86afc252cf90a3299a3e5184ba4f2f4ec9792f90b3c4eca4989294854ab186894a668f895444c967855902954852e9d06b4bc30d524e9229567a6651a3ead8eb2c0a599946ad30e5a22ecb4be1adb)))))
(k 0 0 0x0))))))))))

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1.H3 := by
  intro c p hlo hhi hp1 hp2 hsym h110 h127 hr hb
  have hpeq : p = 104 := by omega
  subst hpeq
  have hs : Sym 105 238 c := by
    refine ⟨rfl, ?_⟩
    intro x hx hy
    by_cases h : x ≤ 118
    · exact (hsym x (by omega) h).symm
    · have h' := hsym (237 - x) (by omega) (by omega)
      rwa [show 237 - (237 - x) = x by omega] at h'
  refine use [(104,true),(133,false),(110,false),(127,false)] hs closedRoot (by decide) (by decide) hr hb ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro q (rfl | rfl | rfl | rfl)
  exacts [hp1, hp2, h110, h127]

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1.H3 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3.result
