import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1
import Mathlib

/- Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H4.R1.H3.R1.H1.R1.H2` (p = 103).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2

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
    (hs : Sym 104 238 c)
    (hcl : ClosedState 104 238 (R, B)) (hR : maskOf true F = R) (hB : maskOf false F = B)
    (hr : ∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true)
    (hb : ∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false)
    (hF : ∀ q ∈ F, c q.1 = q.2) : False := by
  have hn : ¬ Goal 104 238 c := by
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
private theorem closedRoot : ClosedState 104 238 (0x80000000000000000000000000, 0x4080004000000000000000000000000000) :=
(br 115
(br 112
(k 7 18 0x5acf49d1b4772ec9527a9f2aaa5ac62e4955789eabd064f8cb2e5771722271c7c22c9ba7e2271c744b49daaa5647e725dc6497a569bb5c475595053b99aa71323a94a4a9184fa22b9296422d5218f95aa9962554b12449f6ab7ca1324d1)
(br 113
(br 107 (k 0 0 0x0) (br 105 (k 5 12 0x127455215090a5594ec12bc4852d60ad4929274ce22b9089a84b52aca74dd8264966ed) (br 99 (k 8 19 0x2751947d1144c51ce98ca7a8ea6a8fa2289b044ee5e89ad48989f51ce947474c4ced9d9633a516314ed4dc848ca22979d276911465473a64f4514124d433b64e748b524a74c8626223273a4ed4be8b4b1825195a74cfc90874e2c7b5ed5b8c92752e224ed2f56e27330e949e273915b5ed3b9395b324ed2e6329ca972d1255ea32628c5465825a8ad47456ccd3b9392525e519933b5ac9b8989b0b32d65e60a4b3b4ce2e136ad30cb3136bd2d5da304c527c61ab5d315) (k 8 17 0x3144ad39496dabe939aec9c53946ed05ab14ed4b9373f9d25193951c9ccace993c4c958c528e2674c752d4fc3a52b99a7e22d3b4ace993c644ba5a9f92750ec6aa8559974344d3b8ec5c2b5258f897546262b4cb76864c9476a272f938e91da7491f3a52f4b4648f9d28bcfc50956748b0a4a979d27f1cebe2ae322844b986ad76ccc2c74b27a9092688cad3b508abcac4ab256a1db4b4ad3b226975696325c4bab489cad1d559d327609273b440a347d11747ce9a894b1ac8b23aab4ece9938e98c88fa5b552b53976b05464dc5431642495134ad1915695c564e296b59566294b2ad2b93c556a2b65a256b5c551356dd298936af))))
(br 117
(br 104 (k 5 11 0x2e4af0a727e3ea7898a5a91a3e8798d6754e86a3262a1a722943cd648914a9ace63a50e1ec1) (br 105 (k 3 5 0x1735d5ec7ca7) (br 111 (k 6 10 0x18a99c8553524c723e9196b110b190a92638914a58b190a749d7a6591e4dc74589724189bae2aaa42836291e2c4a53151d4d93f17) (br 107 (k 4 6 0x589172b4849f0f2449795265e49d2b88a4b17) (br 138 (k 7 13 0x8b45c93af4c92d45a89bb152726e2e4a8c363846ac51d90a3c49e2e5faa690a8c4d93a5392a1364b94ec50c395d44b0947a9a57275e8b129c93a46bd4f84ea549f0474c64ebd31642cb15e9397e26d5f49c9ec84c75896b1108d5aa4ea498e90a3325) (br 139 (k 6 12 0xa315760ab6a711950535495824ccac1ad2a52d2750861cd51907fa8a6a93a532b478a2c641bd7251cd63e4fc589475b48c20d725d99a58a472b4d9291c4555825349f255625cc649b53c4537) (br 140 (k 6 12 0x4ad2114a5443eac52a23e5897f3f4f8a1cae9209b589764acad9a494991329f5c895a548fa1e51a7e6a11d4aa52669732b26c999731f63c44c5) (k 8 21 0x286136a0a8cc1266ce53a3e9faf45393e609332b27a9ca8695a4e8f858972cb9787d20d1f254a727d47350a7172cb22e6a293355055156e57250a330e8695a5e29c29d7ac32ecb9162c565a4b2114e4a4b98f90f93927064c948b4cc993fa4e2bce29524a4c94e45a6c5784cae4cd4a9645095e2c5362ec8f32c9b324aea66b12e4af28693ad52a630b93244da94a72d52a6d13252982539161764391f435a9dc2748558860a549d26d5e5094a6199a50d275aa065625691a3e9b2467f266919472728a107519586769e7e0e31f9992b28e1e2c4b93364f354f84f935459864ca74a1a6b3d13350d7e5d986cd2944c94e14a22c94994aae642142cd5b4951427f57c5ccd42e4e29ac7c66a9b2726d8f1115e5f84952a6594e4fcad1f60a4e17657b25399a98e159a19329527d2731d6a908b50cb256babd17b354861f1d))))))))
(br 105
(br 114 (k 0 0 0x0) (br 118 (k 7 13 0xcd1ac874794ec1266a31294d53351ab4648cd4d927ad8539825aa4ec94e48fa9ea4a3293ab67630c56ac69c9673b22c8ca7b6b24ea9a535b999451cd534a537a5cbca2a522ac9ea4296d858258c731369dd1464a8f2997c4c49d298995b11) (br 99 (k 8 20 0x90a7b3725e55d3cc592fbd956083304bb2f1e44e5255e848b248129582a3183219dc7c47e5e4d4932a71f09b59d538faf54647d835b12f44455d4d218fccc51a3e999670f09f41896399660ad25992832cd4628c4e5712cca8ab56f97a1e939159b859d215096a8f14264a5caf2b4b3121479665799c7da39aed6051ced825a992ad0b54790e5995eb92d821d424b8b319c93dad5a6b16c304d62d91264966a3ad8509d49f244368febda6a489025551f5cab51107d56a1e9c922a30184972465ea32ba2228d3b9a91ec94d88a942c126d5713127484691dd82e9) (br 94 (k 8 19 0x15944d3d2b693a1f5312298a9b4926ead89154d218f94b4ec9b56e4e51cb5ab69dd75358983ea448fa26c91d4920c713298909731f49c31c4cba44e1f2f25e91894cbeb687856d164bcbe3e671165a96621e8155d4d21ec9485327b2ae97b02b8a6248a92909232cc50a43132a6566431f47864c4d1f43ca613793a268f132b9336ac97687c85352e92356c47972b893390c7d0f338b93246f47c9943cf72500ed35ad891a4acc8fa0c2cc4f41c4d022431320e529b815a4489ac6a1478508fa41897391d49a88f44f0ac943c4091e3ea4536a32961ac7b5bd2923c9b9781ad36a7a6e3ba0449e6e8f2e6462e44d977538f89b47cb9878479235d2e448ca451539aeac2810c24e5034989ab41ac5b1ed1e23d020af370c6a9852cec7648d163da3d42c1090d3d1f5988397a1edf166244bb4d8af23c9b2ed5ad5) (k 8 17 0x6729622b937c2267520d0f539be66b04e9041ae48d3a4914d94a53982d5122b504899a41a1ea7609764d88f29d6a749aa8b0e95c9165d9826a96a772225294629d826f9d2226ad2acbb11e0f68f284a789b0444d5a479372743ce99aa7c4e532468f6429354a64a31a755353d2162243dbe25e992734928c489432544492a23215a881103495684a55a9297288c4c5148f5bc9b89ab6a5cbc5cc8d0f13d4c65eb5aae1b531a6846a6b2f26a874f64a4a442a72815191e2048f56d4c4bd935fd755854d5ad3955c8f102a315740ab6a75d648b92348343d552ec438bb1e46d574df908bb37e92992b5aab3)))))
(br 111
(k 8 19 0x10f3949d947332ac7299a51c8c5e936bb21e729232aa5dc5d1f396426a82ee9e9bc8d2f09f6598699c5ce547cd5948cb26cb331c23d0f61927658bb9981476148a8e56a05374a44851745a3c2ce7e9d91af4cd8cac48c890b2d4b30cbb1962c56630e425dc664626691c663e27b4354d4b2ab332669695ebb1438ea3e5db0c2768696ab620586a985dd0d3799ca49e99a4de43231216584b205862ed1d998b11e52133647198b8b32f4c719699c661e2ed0f4ed1d48daab91614a443d6a579763689f8f31f53c814293ab9095b0a94b1162c516a52962e5598b1ae4b129651a424ce2eb518a4ce2e9ac3c52b959647cb3a3f0f20ce523c2671751e1e72b2d866688bae4b11628b93ec53349bc84e591c44e9)
(br 114
(br 104 (k 6 13 0x12d524c4ca44594658446a7a4eca566638992848b2cd5e5ac94598b36498e47a4a62ce426d3aa688b579922c58e6296a2746d534c74a5671111514a4c91a9d0d28f4a5664db2c45546c1) (br 136 (br 145 (k 6 11 0xb1224914d8b64596f224995da742eca32fd364789b315195984d9674358d391372751e27450c34d9431cd275d8c32d627370cd4da4e3263329) (br 93 (k 4 6 0x264c10a53993a60b2ca1) (br 137 (k 8 15 0x49cc3314b32662fe6a59abe93945586d69b937518c1619ec388c6938c5598c161d2c4e9395184e6323198a9d59d6c9c91727cb3938ad94c7d30cb5318509f46099a4a94cc32c29cb46998c87b23cbf3f87d2d442a6456ac44ca858aab081488a693244c9d515a8ab6294a31aa5b469aaacbf12e9ca8c315569bab4a5608972fca329592cb0991d5423298a52912264ad1323928d620c5484b1a1ab6a5c5d229b) (k 8 18 0x1325aaad6b1ed5b0913d95656d9252c64266922f906274abadb14adae6630631c49b498e618a4493327598ab122ad28c93abab50e2a517e52b248ba8a52d279bb06662cd3726c55a6e9ca9733adb2c9390ab68c5a58c5b584e9eeb6028a0526912245725c49886388c64bad4a32fc5188f18d6ab31029b9124da94264b522566c516a6297ec914a56b05974321e8b93618acb20c8ca52b326e8612e9b588c519618a9cc65295988318a94ace8699998832accb52d82c3)))) (k 8 17 0x4dab4ab5048f26447a8d2f4548bc8490a72a12c22a262d649ada48998a4a4c8bd908c58ab0451a5e12e4c529519331708d8ba959659b24156b798f1760a5245d931d2521665dc94c94bcc1919866582f4ad314c1a1992cb045c9d5d32597330cb316864d97ec311e60a57238bc6452ab292a468e8a2cd51d6091d23a5e9465697e2ad8ac19c85ed1cc548c5e9513163ac190899c954333652119224b35e9328ec9419aad28e6aa9a468e89949643390f6498a555b05422acc326ca32768ba6b2114b94d0cc15889993225291544a3599394dd4a2c3295ab2c8ca7265b059313089ab427545a1aa695a26998ca624bd315889098b134ac18cc546556a2b2d8216a6297a3996652b2d930f)))
(br 135
(br 99
(br 116 (k 5 7 0x7b4ec628a62c49d2e64a45acc96a76bda96b595b52e4b13) (br 96 (k 7 17 0x14c8319d2f2f66b2874b16c25d8a528ce4f8c53ba3e224912f9253587d419251f51750aac7b22c569064a8ab298fa99a8c445069085097a58a0c5f38ace484147399aa42989c63e284ad2e407244973359ca86909c62647d1d44c8f9733923f15106978c897142bdc4cc6c30d6d1) (k 8 16 0x29648566ad97695a66b9334b111d24e265057699b25310872c56621c954db44121a1b0d5b4d88caf62659852c8b4ee66b326c2bca54d9124a925598a62ccde99c4d92334832cd622924b5152764ab3286439354755e9b68a8c25689b34b316689b15625a88314c41b0c4e5869b08fc94c34dc4d72282851e47d115a0a4a8b96ab34cc4d9ec26cc25aca61ad3b3787b99a8d92ad04f686b94191f3b828495224e220c6b5cd0c2f6831ac7ba196a6304192a3dd0d9b1952d86b394b1926330d193156627290ae53650c8324c49a6c6495a58a322b536274b12b58ab316aab09b4d5195089b2cc4ea869aa3339485725ab0e5628c42946b7ce4b5455a311)))
(br 102
(k 8 18 0x28cc12b4d513e5e888a429b518bd8f94e6ac8c0a641cd4a9af576539aa8b9af3304295a60a557211f60ae53e6b97a1ae5cb04ca6acac2d411f5ca65491f525a18c6494af1fd069f0c5d0e2228677609722e526a9a3317091356225ca32959584e68220c7729e226acac31f4395c5cd799aac27c892c66a5192b648c123499324a3356721ecab26ca34ae3214ec132b254d5652c4d5908484b957ac64ea6cd55ec4c26542589126298246535224274a340932c14a921444da4acc129e2e2c44e9028f94ec15eb0ca084ea6c4ec4d1f4c57a6a92559c4da274147d6515f1135642e9)
(br 96
(br 106 (k 4 10 0x1123c9325c9165ea426baed13) (br 92 (k 7 15 0x1114d441a46899966d18b2d12b9aa3a494991859614f354855614c61265769f0cb9ea9632e5e48cc39094f1703fa32c34cc8ccad5b418419fd27918ee485350814466a26642959fc206224c95519658c348e3e4753530c5546626953a42559653a3ed1) (br 85 (k 7 15 0xa74089741163110ad5362658a3a08189ccca32994f352260d61c47720c994b4b298a059652c2a94b2b139a0a6a8ec4d8a475432108314c5f28656619270fa96a5c5f1469f11999a8677658cb30d4f1708314c62a9c52a2298a865661a2c9eace51a96d1) (br 78 (k 8 20 0x9f2545892a09549912b518a8b29e422df635dc45c9c4594f8b12a90a6b458884a9849718a319268b29e324844158672cb045ce24492ab52648b286afa6b6712a9c8fe7d6594253a3e2f55327c4c95353c8626a312e3d9260d54e4191220c8c8fea323ea72857a0c68cb2ca129e2e142bd45cda0b220c474545f1ecfe38d2451a3e890cb4b947194a82ca32cb1967d2851f45b0c484a3059318722aa3244a5506568610c6b3a2c991f596254892b63ebb2429fba427693a8c9529d9674b4465a72ad976a9a56d7) (br 169 (k 5 11 0xbb20d1330ca7314d73a4d10a752c6b16d864591320ca7519d247ce9689ae81) (k 8 23 0xa734490a2e2953568cb49a9626497432e2e748a322da27d0c39a9438b9d2ad35c484bd4d5196584bb2e868f9ae22c9735e5647c7720c7d284d75d89728c838991952469265861434ed198b949445414e5199aa7e2f53d4b642cb47cd72c6bba4e9d9af2b26a9097a4192127d47130b165a3e41919539194e55ac3409d212730d3bcb8a3178beb3b2c619d2a724295c7c5e9353a4bd4f8c395c4cd70f811c2f93a761b882258fa29c932fb2d1f1968f906569424654ec308caa29527e6a24e564d47120cc52864313196418fa50aece935c5a1439d93b5dc9611c2f938932fb2c4d5464d5271317a9092a45b0c418fa50aece9186d71d83e9465e9ae3156a588d756b2c4659641a56484bda1a3e6bb0ca4a4232d7b131426baece924818d023b917354fc50d968988329d865d9d3210a32b5962f8ee32cc3539af172b9a345))))))
(br 90 (br 104 (k 6 11 0x113114544562292845ce69da4ecb51a72ab052a22ab2cd966bdbc4456665ae459d4347d46559af53) (k 8 16 0x29d7a8e9aea30fe62a64226953153213a8b29c2748914e468ce93a544a9dcd790a2eab6581c4651f48965a051f29cd704ca62cb388faa9942bd27d46b10d7a198a5248b9384896343909274e4993148959862932cb47c62acd8613d2c58acb27cd729252539284893198ab3998b30b32c69290c9e462642acb1a48d72c512ac9272ccc54cdf657110c55996d47d431c55107f3147165a72928711fd4b41093acc93a559632e5e53c76425686d0ee53c5c11d2b2567f658ee8fa549f1969093d4749d62ace22b924a988b332e222641634598a5a9cb2c539174e52d65a8c9698a8aa565ec4d021665dd2449d965997717b788b97acb2ecae17acb0bd65d0d3b28a35a8c446869daeca2c8ca744ce6102b31cc8b116a30e6bba98b32b48b85523566cb0b34c95a65c4d72c9)) (br 81 (k 6 15 0x9d30c465314dac41cd62196b14eaeca117a588b35dba451533598e648d4e14ba9a6a39acc9f899d2166359d24a9424da3f4515d76c932e23afe56d665fc2311c23acd3a4e55353b44ab35cd5) (br 78 (k 7 13 0x995992ab92c4bd35426d4b356a64f84c94ebd294d59084cacc839fba4889664cb44232cb225329c8f65091730c852329088ec853930b2c4645523566995c888a5539568a9a3abd4fc5ec85d26b9aabb) (k 8 19 0xbb31459ba4d13545c9624c4995d9d2324b9444c33a4bd172bb2ae72689aa791115c98a6a851536a594ebd254a1294d5748474969b596888f274ae45894274af44ca4ad55dc843a5613995612b599265db252109364ab4b144452c7b2ed6690ba4d1584ab57c542629ca047310232d4d665d89ca4288accab1252c52132c4dc456622265c852abb5c8ad62921445aa176b3354469ab21749392e51168a1424a998f688b24c5598991ed11689d228ac922abd5d9566aa2c2329094a485195ca6426573112b411b452e5325298a655985cacd21749aa6b956688194e9648ae50d14ad090962991eccb444e9598e94f865914ad184e94aae4bd2acd71d2d55da444fdd2619ae12296a429c9d24fae4d75d8bb559a297)))))))
(br 138
(br 99 (k 8 16 0x4651731499895498c92432746458b15660aba4f1764acd372b11792a56569331fc9b88aec58a3288982c3055ac4712f5618c94617b192d64a9c92590927276bda66a5a4ea324ca695120d2d2bd2b5264a9b6491918c8ca4c46676a5a8cab49c40962c560c4c2ad828cbb4478d64d956445669c9468991360b44b5a7697849533418a62d862a2cd6b1095285511334a91b195899ac31275098aaf062a0d4999986ad95862caece2934f11662cad2f1112764f2530d6624eb59f4545625799b2530e26e9) (br 102 (k 7 18 0x47d392b48891f6095a22292a429b1928b962bd27c1365f9cc53a748f5ea43192428bc9c60a32ed51c8c939daa58bf45ced2b577331429093a60a72888994d95b2b0ce3d946928c55462224a5195b238c91f45c47c44a32b5622571960853b05dac318625cbb4cc2bcbb4ce2298983171696657d88a628cc9e56ab272978a7285826192795862a3260ce4a0c964276c4c2bcc195a42e9) (br 93 (k 7 15 0xcb4ae4ea8c442571193a648893251895c9c7765ac43e8ee4aa3448e32253274648cc8d9632c91a6a724a55a24f294e49d50af4282acaa28cb2c59a8cca196a7c9d374cd233992349c091b6a34bd91c96524651f9c8730db2988b244ec5595b2b19650a7c4ea768fa56bd9388ca7d2b13a3faf6464ac95c9e2ec1182998c195bb42532759a42e9) (br 87 (k 5 9 0x24662accc319258c4cab0b329d3751a22d103daf6264dd13688c33a4d1958c344cd155b049b) (br 81 (k 7 14 0xcb4ed3793a3e91a26c9284b1129445924f8c99294f4dd139cb44ed09da668eaf49f938cb2332126e8f88f6588ca433732e4ebd9188c92193af493a7e2611153d3193b2cc38b9172732313965cccc32ad1376989444b188f1ad318e8994c53f49157446c64fde42866e89ce5a274b049b) (k 8 18 0x12222d2959cac12276d2e4e0c53b696918b92799b2c7698a314ed59c8cc308b59a845ea2e49e568f85ec9cc5918cb8992544586b113754e4e12ec5123459264bc9e2e5e899a469ea57270cb4458aa8a4e8b59a26c92669388f29cbf2ce229c9560b139ccc5fc9d96d112e9997354c2f49f4dd1d90a2f3324225d7b4b9389cccd537688f20c4864e76d4c4664f371199392e1032746666ab9592726645d2b2b49f2ae4ecb4982c88e9d09d458fe4fb149093e5ec9ced24e76d4c7695c505212ab1727e4e4cd274ae3276a3c4fd8a769212f4ed93cde462f45ea572727c4866693aaced20c4a93e9389832d7a4aa5c899fc8ca2c6345c2b2a12ad16ed61852a232706b478995f9494e54e4dd7d95a2c1ce661fe4ecb688a2aa72b485d2c1))))))
(br 102
(br 107 (k 2 3 0xc12c52d) (br 106 (k 5 10 0x9f3a5372189abcab1233a642bb05c91b212b57691a262a321749db33) (br 137 (br 147 (k 8 17 0x31d4b3b42985a8ac5b31c7f479db2b1212fc4e8fabd27c5c8c23eb1d1e2e4bf42840b1c3fa7c95569da484952f4ed4ca6c3b532568ad478b1444851023a962ad04fc85174ad93579da994d9826b13523d3e9589491e9f8b8da4a9da2549f3b4bd2fc5eabd367b0fe4d92e26e424f89b2c58e7697a830ad254d616c8b98ead1ae962f44fc85173d88ba6b294e5191b5114849511764a32888fac74d9daa30fa16288c9412f114a4a34faa6991115c962b59083391f11305190992d6229cc865631a42937112236b12d351713172b8891149642445754be52818b9111332146450a8c5ca5d2a0a69296b1146462ac58eab09bbdb16486d6a58a88f2969ad7b6391124a5ed4656e9) (k 7 16 0x4d9d3213b48ba5676a5274851d0c3bc45474952b3a6434b12b4f84fa8e95a97114944da9695ba642af1922c6325c9d2252a49731113ea3a9695c9457ba642c70b93a58e09b4faf674a565eabca1a6a6295f4b0af58cb55097274b1e43392c2a49da948c1aa9929593909951cb12f4ed60d0c29cb52649151d5631e72bda9618ec595c442caaba3a5676c94264c19c8eaaaa56c322292a72a5a7676a8e4333)) (k 7 15 0xbb13e4a84aa0c934586b27c9b5d85592a49a644fad5722ec8b2d58e2e76558d5b9bc9c4993a64cc6ad2a8d0d56adc5c8fa56242c722e90afd3726b1f05d49d63a6ebb18a8b41862a2c9525d1f2b93ccc5fa8c50c9b29ebb8b89b50ca1aecc590a572313341a8e31e565d932608b125543132c591a2ec30af30e569189f314c728c8b2ecaf93845cac5d95e5fc8666e9))))
(br 99 (br 104 (k 4 7 0x9b44c712ac47d372ae72a316b11146c1) (br 137 (k 8 16 0x141a2ca464cbc51a5f1914b2ad6ba2a83110c92b4bd48c9451a235d122e9095937112b5725897a74a74464d65ae560538bc455674b046496694895c452955ad424f2b5c97a27a1bc9b30d3a8eae4b118a938e2b58885ad2d1723a95b0c7320c61a4a62aad8224aa112529986c15185ec942bd7ac3305d32117a889193158214b5ea84b3518c14add20c1465115196674af66b12674cac4ae8292a6c6096aab93ce4499465998a28c9393847c9c27292a3e4e33a4cc39588bc84451f4b528c8ca5e14c14e23352954210aac94a5d4749d12b8eb164256b05569dccc2ad82519d2256c931456ae435a5655b0495ba64f2d) (k 7 17 0xa1ac5210544f64991e2264a50992b531539484b193acc6085dae63e5aa5e8e94b2d4c1959dac30574955d966b94d4c13163e8e85692a83095535228e992296319ed7262962314b156acca30b92b5061927b28cad59aee4f3313750e8a4ea42e9))) (k 8 18 0xcb2ed4709245b149b89bccd436584dd16cb2ee462d48b26ecb2ee572725661c7c91a86559868fa565dbb417a7112e5ea4b351d22652e7fa5857d478894792a727f272a594b2ae3a27e2232caba388e956aad2cc7430a627d4e6191d58d2a5ecd6662966b3a47b4ac10b3350aad5e11fc58cbb7a6f332bd8a13250e7a4ea4a5b673410ab516babe89f2553b1124a4ecd427d4148d9641a6abd3a64e282b592e9ac9d61296a34ccc376c4ca58cb2ee4620d1f32d2361865a3ebb99855997272c2a1ccc768bdaad2d7f0af4b4ed5594618b5d49ef62aceda5d8c9a8a5ccd3d0f64faad3ba199662c76271714151d2b26b39998bd3a64f190a1a6b33266b94ad7689b548b8a1c9d96959aad7)))))))))))
(br 118
(br 114
(br 108 (k 5 10 0x9192f2520d114cc92c9cb2982468d55f90e5a993132942cca55096a2cd2b356465f9931d) (br 100 (k 5 11 0x4e4287314ed1d48b2d232eccd12d4a6622acb52ee42296afcd63260c4d41) (br 96 (k 7 18 0x50ccd30d2313e4ed2f65a86519761299dab5254c44c67755505232d587111429195a50c1125196a29d8d2350ebec5cc4c58899b1b4cc36922a289dca515484a1157115f8ab156c354e465ac4c14a9899b2944d115f9429091b276ab20ca39196b1712791a2aa9893c453d454b5898a0c953d2d636d5) (k 8 17 0xcd474b344c296ab2b4bd2d626226ab2d49d8e936528ad28c9b16e973544484ee6e89a46c3187895955a6aaac2b5123c932b5262919294b53189a371935d231111b494ad89a469ba2a32d2f48dae14365a365dc9c918a39698a5a9ab1318b1d0895a499b0847da46aa2b59166aaa535e22276a1a463ca931135cd54ce8210a38a94c5494449ae1e5592254aa49aa62c4662295231664994691c4495c548da4699c9d1d13a2f4a52d51e55aa62973554d3353e371329688a46d72265da66479326b97ecd8ca8446d9a61a7650d1b4b4509335ea5a8dc64b5899aa23a52c8d4b50d3b3542ad1b3f96d519225a9ab13091a267f55ca35f9555251348ca35596ac3889aea9))))
(br 108
(br 105
(k 6 10 0x1212fc2fd5a449436112790a529da2b4d12b47d79568c728aada48ad1f67a52e632f113568adaa8bd304bb2b4899e9a162d2198c6c1f67ab08adaa87d1c66311)
(br 112
(k 7 14 0x12f46d2315a608a2b0aad4f56188a3e91a37291234ae224ad3d8fa36b0a93392462ae571048326623314d45151b1292c935d49452d4a5c8db4d485d1853dc8e144e9569ede55a44847c6ccb3048998a9321)
(br 100
(k 8 16 0x25f1b98a442f64a93c7c116aa46e8a4a82ee3655d04959772f07d12c5517c872389121cba57d2f39ca64a0954890f259a8c8d5535514256d22cc73a5aab2598c4c284a72a4b348d1f928652145997615ca58ac413d9332524b318d846d1f5397f255bb34544895064a272a0a24949c47d9885149da48da549f442932cd0b7274ca8da1d4225e92a36a1a1c229527d50420d3a8d956a156c7446cafa77251a4a4d062644d232851b4c63a1665a8f698c6d231429904e98f4b44a8254add9b21)
(br 145
(k 7 15 0x2ac9532cb32f4a4a426aa23270d55f94e549662cd8e1965aa756f46cc743855b1cb348c74a39aa49511486764954948515b192548515a7971245692b52554549285218e91193911494a332cc198a9494a3a27d1d14c4bacea3a4ecb19e2224ecb9c85ac451519e5e8d91b127254774b93ecb47c732368faad5a15663c45156091d6aae48a8b32fca192a4e234b549cc78d929475aacd)
(br 95
(br 165
(k 5 10 0xb7494d51552b64a888a7a1a566ac4d3909f8895a559579589f2b6526aa26b9)
(br 175 (k 7 13 0x16e51aac25d7631e389662bca47313f65a569d9169d3563a7d276b18659269d916cca756f08eccca4d58ea1c4ae4a5196e455aacd0ab2de2a1772f27689a9f2b888a0942b74bc6712655ab63a475354cd2b4a59632daab9) (br 180 (k 5 8 0x55ac61f4b95dc4c6a972495393568298c74355728ea27150bb89a3b11) (br 185 (k 6 12 0x830a150596458a1444509ab413ec7456a5ea088e9772f4a52b49e2253d431ccab22d2b8a9aab91aacd2565d95713) (br 190 (k 6 14 0x1113541aa55d45295686a956ad88a4a3548750a624a545354aba0c742dd564ecbb3e86acecb343c4c2d4652549ca524115d758892f4cd29444b78a82dc55ab67eacd558d8e9aab922a909aacd) (br 195 (k 5 12 0x1559493a6a9571d25ea4a6a9892f2b5418ea5293975889aab91aa90b342e576b595713) (br 200 (k 5 10 0x2ad5a5da57130fb1d22a98a528eae4cd25e88a5293a4a668b7899aa24b454a5532acd52e63b55) (br 205 (k 6 11 0x94aa66a9f48ea26872825b9aacd22a6a91549d113551dc686a9652945746262a1b33114a495c543995713356ee454d5446c2b9) (k 8 19 0xe643c4c94a8a559aa5a8d52ad4298c742ecad2dd398aa5693a22665318e9aab911d92a5e5c96ecd14554d29354731dca2a53a34d4ab8e87321e2628cb73559a25650c9343cbc95a63114a5274d45596f1325e5693f88876aca6b1d5cd54898ab8e9154757266898cbc98c45294d527494cd129bba4f1335415a92d156f4a6ee2ad292c8de664596aa6b1daaf34257114a5275c99a9aa4a1577749e266a86f68cab4d63bc312b2ee262ae3a33298c752923b155c99a2526a9571d0e643c4c6ab344bc9f156575d6229a92f4c5334a62a2233f5663ab9aaee4514d521e3a475155c8d5898b7668a2aa6949aa399571d1aacd23ab916e6ac4eabaf1318ea264752945513355724bcb92dd9a2a6949aa55c7443c4c9296e6ab3450e2293a268eae6aba5)))))))))
(br 90 (k 7 13 0x272a48c12b6826aae42e4b7a0b34a0a945c8a12653dac8ad2e4cb66557356829cc74a0838cbd1b505398ead33123a98a4e086b0e1c49a5cb0b1aab0b3bb8869eac3731553565eb0a7b5f5c86591e6aae54b11293211424a8cb355725685093ea53364225698ae45ca96234b) (br 160 (k 8 21 0x1aa7d2e4cd023c95554c636a9891336c2586524088aa6a98d858553d1d5c9ab8710e908b3304bb8988d91b50e3a948ae479ab13488a4ada6166495528d54a535475722e59b5f24e5c99a2ecd589a6a44ccd8a88744c5cb363b730d58999a5c8b332d5b4b12753d454742156e6091f131aca3166479969552893862a116e93ab4c11ac56a8c898a198a552215a5b98313196955caac359464a8892a4958985d9662dc933e9ab132266aa8c9515aa39228e9aa8714952a3a89c842eca72a6364894647b35426f044ab54a8e92216c455c8cd14daaadb294d5312ea42946569ab1d485427911e6a9026682dccb1fd12569464aa9459a45568305c94a66cbd4225421e2666a86529ea729a850c54859897532d574e63a05956a9495284cd23b3d90a34928a544c9121e52b0aa62951e4097224456a624aa9489ae55697) (k 5 7 0x9915a5092a51d671309dddcae456a646a949a9454ed1394a6215a7b27e22b9))))))))
(br 105
(br 116
(k 7 12 0x4651d4848f514c7242a9a8a478ad63cac90a3218660916c795cec56d3590a32152bf33488b14c115261982c795cdcb3aae25d57476a6a2a6e2b58f3314a50952668a15d98a294a72a4ad152bb478a93144992ead10a96a76c124299aee6e1f48930cc12569dab4a7639b727047aa49f28c4c52688a94444db4c4e29a90ea76288526e6da853b6089dcdc9b25c67123275d83eaa4c12b58f1b)
(br 136
(br 113 (k 5 8 0x11328549146559666089ba7b415f5555484fafd1d2ad42c5) (br 98 (k 8 14 0x52451c7c2aa7b8baaf3749c9ba9298a532f27a90892474c39792fab93730c8749d6f4789149c3070228d2e871a58e5f5752849cd565228d1d0c1519f4c355cac18693cdd6f186ab4a6575b24e4f5552e847cad27439291cd455fcec4eefe1524ccf63a52c9ea968762ca5c9e564f4bd504b55e67228ca5abf2b45c51e16aa52d3998c6c96a7627698d553d4b6520e74b4bd3ba28992a47317ca530d562b4a749ca0a629ecacbdd563713) (k 8 15 0x2ed36519564f54e5fb04791465e9669110aa4a6227c6513f4509f42cc57a1223ccf53152a2425cbb0ea528ca61246c2bcada988592f42fc5dae8b236d5428d564ad3b9ba8b4960a84454a5a48a13eaaa23d1f59d552ce7aa91c448937514a2a3659edf3d1068da56485236125641923314489da2e8f8631265647d841962647d1447a573723a4dd3baaa631b50ad41bb3dd2e6e28a5acf54952e5e5256d9391d64d3d5552712fa2956488ab51a425ad2c5592f9dd8e3e52cbf28d3d4beb627a8ea949ca7a51a961557f552aa9ead45fa5f15959454556128d2b2b2a5d545a94aa2aaa29532165212663b3d8d89125297921b0a929ed1428499b09229ea9451ad23f9a748941a2d54aa8c39ead626ad)))
(br 141
(br 109 (k 5 8 0x9327c60a8c51af44baac5e95266aec43acc23c9962956a7) (br 140 (k 8 18 0x1134ec16ac92ee5e284752d4cd9aa642a4895a97a285925dd3497a9666ce42d5924d6565da721d5123505aafe5dcbd3b4c855cacbb1a89f2ee9a336723f0592256a5294e2ed4214129656a14e4a72ecb3668ab2d4a7285924923e9aa763e8ee5994e268ca4494c4d4a94557a5398e55848a84a75a9745297612250a3c7721d6a638b531d1231d660e6b55399c03f8f8ee50a3d6a594b5649c4599426383ea84b35d9562f5522ed9a7b16a5e94248a8c52a6a4bca12ecbd3c9154d5552e87913e961767a2d5359093b89946ad) (br 98 (k 8 18 0x16a9f132a70e6ab2b44f67264a3a4ad1d326ae27b1d325373352b596e685294244c9328ee449511e559174bca8d21336ae718711e4894845190e3ca44e3ce92b4df1e505695553138f02112569934138c3b912719326494443a46e6931815ce5e93a6655a827195f45ca0a6aa9a8b771292ace3a5a834f14b516ee53a1ca0c9e564ad274a54b51535aa8bba4f2b2b4c91c6b2d56261572b27cc92ae66a431d5566e296abcad5524291324e398a84326ba4863a282b4c744890e4996642b267a9caaa2b466a7b1d5566e9895589cec3c946899134c6fe51416d375690b41584a0cf531958a0d3d3744c48cf53164864d853d4c672bd1770aebb92c7367d2724f13a08554cda0c9ea62727317d9f44e5e2aaad244c94e6771f) (br 152 (k 7 15 0x27ca32aca529c6694ab338c16acd44d21c6889a42c12cc42ad74e282a5cacc95e85e982559232b51a8428ca71762ca4251a85824c9566396651455a15924ec7729c90a856a719c42d4ab31cbd958bd29cab10aa2a2ec14fa7289) (k 8 18 0x59535a0cf459a3eab8599f51f9e90421539489325499aa098227b9d62cb356e44489822f53b55d8b2cc52a2b1f569644863e24481605210ae9a95a36b067b791598f96619a60a14acc7c933e9c41763ec591e598b5296423054647cbd2ce27611418f8ee4986923f3d52c93c4ca327a51d5c9356d544696a47c8524c3caf6da17aad33abca3f2b2ca8fce67a8938c429224ada96368a8a937485139a96a4a53322f2b29aa2a2b372ee53a57131774dd5a959931fb0890cad3717360521e0d3ca2a66506564ae3e4766f61c28a7a9aa2a269b94595a53614d6f221cad1e44d5294ed1fbb935c3a4f130752b4916096aa316a599925db36aaa1)))))
(br 96
(br 109 (k 4 6 0x252a9a569dc7c5587b4ae5317) (br 98 (k 8 22 0x2424a5531cd3738d9a0af291cd3738d7e2a7274853735d5c4cc71c5cb1c7eaea304deaf29486568fa2fbb2668b9c61c6cd1f49195ec4243579595671aa7a72ae1c69dd5e4e908e34de2e4cd3b8fe74ab8669465fa7b5793a428ba3f9315738d372ae2e908cd8fe248f9c68bdfcab8bf214a193a4228ccd4853b8fa2f752ae8ba422864f6b1734ee5252d6354d3350466cee3e4dce32ae2f6144c4ad4b2a539a2afa39917a991f9b9212ae9da3f2b4e65247d8f2f) (br 80 (k 8 19 0x44d2747e5295aa69b9c655e9c7199a3592743a42276ddc4ca3caec20b589a4361ce8b5515353352121f4e8f15a4a4ab38cb5b0a8c4dce3a49294ed3747eaa4b5495153b4dce31c69bcad17b0e4c2a4e3aa88f28e624a5334dd2b45ce3b0e2447a6a9da66b7a568baa645d564adc77f12128d56a9a8a28c9da428f45ec223cae22b615565223e6e0ea9390a87245c7751554c652909314a67659d1738e669b890d1c974dd17959374ee4f6b2aa192aaa52cd28cbf38e4e1c72b9089bd2d7358d5b4ad338f871a8c71afccd8bd5c89a56a4a620bb56d3b5e62690d852b2771f4c51e51531524ae0c34ee3e93a3ea652d534ad1545c2ee76a5992579b852d84652c3155148acc6532f) (k 8 18 0xc744c95a268f1958b2266b2267d0cb1f12d2f4851dd1e3589b9c64e64f673e945535392caa2a66a6a72898fcf44d6ae9c8654d4b55ad4d44e741f65e9c844a731f9ee444bd3e23e9f4ac959925da9a7d9ee148ba265397e7192d235692d512224e32c88516a46a24e37923e1d4b5214691dc5aaf5136d282b48aa468bd5a921b2a8a59c8999a4dc7c5a90a8fa4d848fa5a9cd5417515484bf44cb2174bf28d27455133e89589daced38be9ca6c979793c52a52558cab496aa30c92d49a949741cec2559459492997c4e3e23e9792720c4c55a8d1e2af1f0d3d863ea4c4c4f8b6bf055d85395363ea3aaab42ac8b8f99a9d96a1bcab428ee2949f2d4a34189791ea555c4889b47a8cab3e8a5334855bd17146aba724d65e7d5389dd85374a57e2ca5e994a29545f94e55a15352d51331))))
(br 151 (br 81 (k 7 12 0x28499a96b51429c922bd2aeb394ead19a4193626d665395f56d4c5083aa856a20d391d57a488b556df42b51d5092252cbd14ead40d14a985b958762d4d64d916a2a3c47d4b4ad795699a4ad1d4e48f629419e8bd98ca44ad5362848af55ac7) (br 86 (k 8 14 0x993086242d74bd2a4c90f294a265f8224b58f8b24f22a5d2fec2811522cc9940885389571267164d4494a6e2342da252b6391e13cbf1e5021048f98a4f18a7964d042cd794667662967315334993b52d338fc845a90a2ec97214a9106b51764b9523b057528fa619266e5053b2322ed4ca9df48faaea8921a4d142ed155a95242d8502314c310a9b2951e3031523f4510aa531652a111f2849bac62daf4f247d19586262d45ecd4ba91) (br 66 (k 6 10 0x22450ca45da526518a449cc5f96a64a041c461245123348132662116448d6b52eca93254222d8a8f) (br 61 (k 5 10 0x2f4bb28e23d768e9865f966a128a3aaa45097654b245494217a992a5666197ec5) (br 56 (k 6 10 0x52952811d4731424c9528a9768f1194791254c32a622a5534de328f508d2b528a47c695ab24594d2499422a4414f4652251ec5) (br 51 (k 6 10 0x2ec508fa4497e3994e81116c7147475394ad8a8aca44ecb6127add4cd60b1d859a2eced16153191f57655d632a719506568f) (k 8 21 0x19a5499235a8489314599126294729c9700e870a72d967534785a9525b1525ab247329cb316a50a7a44d85022ed5b1924863b3b25ab1d2c17b1955c97509123ea7a62cae6e2d445b14896382f52290a6250b151594a641525aa3cc9508a13e9134d0cd8c9459ea624d5453e8914c54162ce411cb559542448b52a4b32fc8926290b14989f41b4b52b8b511d1e94902a14c8d44c94a66992548cd3e93761d4711ca749c5dd342d6a6328b547a52995089d91695a658a3f1124dd531952916a489768f508fa2442451e892fc9588f1f57648a857a1f5312859213b2b8e73717b2931c359168f629245a94a9b952638b52a5123e9295f4c75158a5312208f5a8eaa2d854214e5fad48d2f421c7950b34ca3e9120bba9d9535514c92d6622d67a54cc711635a3d8a5d))))))) (k 8 16 0x132bd4c4c92d41c655a8d415a9225497a890e332662a088728d22c536c16532718db2456a1c6c52247d36d521cce3668c5649c42ccab28cdb629928f9ec2ac81519b68524e1c48166ab2314a91c6b551d332f5464ee3e6da3caa8e21231747e96544919e8a914b54a04aaa6a42a45464a4735f8514ab8fd2c1e6329097f3b2965fcdc9e9468a97e90a53330abd2f12b1aee26ea2dde764f6a717133b092149d1f5591f4f5559493ba2c4e9aad))))))
(br 99 (k 6 12 0x12239a625ea5cb930d1916a2448324a5bb251d8c85ccdd1988b8cab1155595a8ca6246d8218695c9cb3888cd5151574b54e1) (br 102 (k 8 20 0x11b92c9d210a0949265463f92254c9d2a4c1b4a84835164e28450936bb2a423d463f927a2af52e25d292ed6f2d0a5a5cb75d8a592ebb9085dc84b39f84daecbd2e64e2e4672ce36c91214ba8e26d4b93c8c5da429984ba424ca75251765ba3e3250c1cc93aba5c9287d96a3250aee2e1326093a5296a7123eb34b45993a5295260a244c9926093a5492559912989f48f8b51dd1f294b3988a52a64a951923ca5a4c9665296a54a8425c955b8f66094252966c525a5a942529572dd3959977198db8427f2f50ca38e9c260a4a918a33854b8f8498c15ca721832911ea94b8973ccb4498655191224e6e59a844b943230a5488b3bd84a9665da8547198d89315294cb4549769b966a110a50929628a159c8d1990b6c14254acc8b232c33a6662329892960b0ce99389194a54a84b346636d52426496e2ecb75c9176db5ce3) (br 96 (k 8 17 0x50cfcbb2ae55d3ba1a4650cbb89b841969fd8d8348d574b9165a5771113b446268bb8c4aec6a19d251a464dd2d2fd239891f438e923f4b28d36db1723153524a90942c92d6261e52f48c2267ab09732d29697cc4a5a7b2914348d33569434cd2362a632111750d3390c944bb0e5bc4dc209723e5aa52629daa6519c6a10b745d3752aac98c8c284e39689f54d5645e46b96d84da5ca1176c936dd20f2ab2829dc4c95ca4e36ac6c969429091b4b537718c546d2d8892938daa6dc9c2b49ba4897a7ea7d55492acb52fe26285862747d14e559d44b17e96a82670d62090e89a445fab57244c99a26c32271b6aa46514b92851f0a9525424194f2d749c315) (k 8 15 0x137226399532d464a2a42c94e4166a11f49bae53d4c44f9794b297194f4f21965c98c7327b433583a91132c822e85d92ab4714c5199092f0ad3b88e2bddc888c3d95115cebe9689ba7ade26e1026e912954255c751956823a2e54a84ab465725eb6c50a5a4b9725f94925689c6465ae44ad7265c44bd6b92711b5ccc44654548850aa2a0922cb2265fab5722b52761b8d11091d255925689a471924711508568e2559972b13165d2d2344d72d75a9c315)))))))
(br 117
(br 107
(br 113
(k 4 6 0x125314a74ac3162e9eac4b9)
(br 109
(k 6 11 0xeeb716e14f4323c7f24639ade36b9236c92469495126cb711d91d0d374d64a4dd3f45b04e91726489ac95830f)
(br 108
(k 6 11 0xaba4ecb5353917236a9a9ec44529469a93529cc92e4e23f8b530e6497f3f93aa20e240a74c911722d3ab92d4a323aa12956f25)
(br 139
(br 155 (k 8 17 0x5cd6516f492c6a9c84b9cd4545356096e4b54964d5397864a8c738d8b91a4c992a542dc854aa92909369a89c4a8a354c8348d8a256a2292959a8c44a925a9a463b16e4d47f234b75190639aa646c8eb05394952a4516b00c3312c7b2e7b3193a3518e64bd25216a69193c28546398b749aa624c32962a11a4854a9648e8a3c99061f4a3a7f2d2a2b6d941f52d8d96f49b18c55b551a9a46631652b2bccb58ab68b72a29aada95a4aaa929b48d9399893554692b6a4a81) (k 7 15 0x2e52332427f0a4aa6a40b04b194791aa653d4739163b295ea4aa72f272918e6a98a9c9d35544c510639a46a9d3c1a56a608a9c9d355c993852096328d1b54c64a052329847a5e41d8d1b52c7327ea388f1ecb18d6b7a5a4cb2c8d533b848d6e4fa4e9aae4c9328c91a5390d2b4983654dc94535394bd1143d26cd9114e6e6237275b6a6304b52c44bd394a93f4b095b993e4713549d2a40a2b0f51a472b))
(br 144 (k 6 11 0x12b1438da4e11e65b143157ecd2a649ae6568b0a5629724b5392c52a315024fa9c5c98a4093f4124e9194f3118a2ca723489f13ab6a5a956488b1cd6554d0f4bca1adb2b15350d3a66c9c93a7d7325) (br 79 (k 6 12 0x32eb639aa659d3d2e6461368f215355fd1b9fa5f251359292548d1b9ec9ce91369388d1fd275c8936499a5cc972fd161d31da083a6965fa733526c3a5725fc9e4a15ea348c8d49d6a19a46a4d4f2b) (br 149 (br 64 (k 6 15 0x1424892e4d9926697e6094a6314e6094c49c8d5a94a66982a324ce90f64d9762349b2ee460ba1691ab51bc489927d3189e93a9391ab5284a532546499d295) (br 59 (k 6 10 0x2e4a5324e930462984bbade879bc3d9374f08f54c973d8d65d91ab512e8790f1bcbf14e86284a5499d28b) (br 54 (k 6 11 0x3597623546b518258926a70b524d422857e529764893960c94e924a53892b054a525116699229292b2c8514aa1143318e293c456a28c2e8dea15f9d28b) (br 49 (k 7 17 0x234284715797e5d94a519d2629927d172749932508f2bca33ea4e50c4298257cd5279ea3a46ad447a7e45462c3d3fbbabe4465e222969926295e971bc9ec3c50936bfa1897d0f261425293711524af1424db2f0623697a14c12becba9822aaf6288d49d6a28583370cc609930f2fd4628ccb499d28b) (k 8 19 0x5094a46a8c933a44bd0fa1887b1546498a3294cd3f93674d249795329864abd2d214cb51925499d335062ad4a5458b15395e162a72bd964d97610c3326cbb9185d1a48d29446ad4c95186115e8b13d4758234a4aa74992574a5410c33919762d4c951861304c929d26748509c4c525ab983e19959324a5a994c3f98a46a8c5c9465094a669925792f4558a933a51631087d4ca643ca9cdcbf518538f26096a64a8c5198288c8d2a22dd23b0f65d8430ccbb9188d11ab5325462e4c1324a7499d20cd38d0d2715e54ca6c51fc3066a8d07f314f63a90e46a8c5c8c957a4c5c982e945914538a1304a7224b53254610fa994c49d6354e6e8787b1d57ea3459d24f17626e46304c9518bb29d267487b1d4870a1a994c669925057e5a91aa31424e94660992933a51659))))) (k 6 17 0x25a8aa5293a2c192a8ab2cb4a67a44a922697e4f50ab529d4f19657a7e54e1e2e51b9ba5e4a64693a232513d91a2a4f4a787cc4e9))))))))
(br 111
(k 8 19 0x11f4a494947272bd0d2cda969099726e5ec914691ca451936b18f9654a4c489b5899d12eb2324831dc9b94c7e6f174c4a6a2e45d621455563f1731e2226f1748d2962c640b99aa425ec445ec763e11d9faa462c8632cb2722552f28c818f9278a82aeaab1c7d4727d7254855a556d584892e5271558f93f1902ac97aaa563e97c756217238c7d494c57ae32829a8aaa72a75ea3a52c21e9655a8c7330e55a9743272a1a977314e29d0ea594697c8e3e172a48a364c7e7a27263c7d2d29d2771b4491a6a909314863ae136ce9)
(br 98
(br 112 (k 7 15 0x10a90c94bba6e07b4bcb19aa152a96c6c97a4653d2f1414bd8332cc6a19270f90adc14f21659215550f5bc64c12368f98214ec1486332b090a164a9792d22c6693ac994d730913da829328258c8d6e16297cb44699a97c9583170b730636e3) (br 113 (k 7 15 0x12f2b2cb379ca8cb73045744b90b8347d464ed2b49d5747e5e47e4325146658a31462ac944997a8badc8fb2ca4af292c6d9246c1e592a3256cb2c92f46d1712ecd97ea5cacce32d2f23ca3494a6a4ac9aa88f25692a8c8fa6697b2d071522ea6a3622e5157d92a34bc8cb61a2f4d0af92a7657191158da2ed31828da2ad1) (br 104 (k 6 12 0x96a8c64a6e11e9dc565e96a9a9ccc4968a728c9fd5d278f93d9ba2b1b10f4e547192628c9312951987b0446869325465e93a52952a6a32e9) (br 116 (k 4 7 0x494b12f51546529152d3) (br 105 (k 6 17 0xa4af65e4b6520c963d375ed14631b555455578b952a32925fa5eb098e3b9529eb051b1291932f95a924a53d63c942c52d958ee63a2f19) (br 143 (k 6 9 0x12b51c6c58eba486d6a0b2c2d66a95b045faba518c7d8d4719b6b6249ea366b251154a5969c98210b6526aa0aa64b23) (k 8 19 0x13109b92e955a93745a8263d4e26e53a4c45df587290bd2c4c997c546193d52cb129c9db0e52a0cd49492f2c6a7cb8ee456ce16329abc8c28d9217330d0a51afca74dc97946cb9494a2a6c78935ccc328d5363d532929497946c9197419593d2fca4cbc5f828b2c9d3247128ca53065ea99a8a9ca4752940a952d9660947772ef9b4bc42d4e532b10a9589ea35965f8cb14ab92a4c92574997cd52a2bd49594468a364b2e4227b431464b92953aa4b2a5e18735505295483baae53aa67ecb0c34bf2e4389fb2ece26a97a56af2b9186320c50a8cc1129296b6a71535cc50a8d364189320cef3725e4a99a254c9284a9518c1a8c7733636254cd60cae2f2512a4a4b12954660a7615e6593a28ccb94a566a09330d2f28e5258b2cc1548cb30e425cd8354c516523a94a58a6aa31466713653ade2f19)))))))
(br 102
(br 113 (k 0 0 0x0) (br 116 (k 6 10 0x4dd3c831374313e639425194a26aa52f5872b17226d3e508a1518b928d925289f5dc7c47d7a26e362f6564fafc2fcbb2549f9087d26288a657b0f) (br 109 (k 6 10 0xa68fb23504a0c9446c61a7aba3e86cc752992a840e323464938d9195184752142a5a2e4a55ec8cd95b891a6e5eade52a7) (k 8 16 0x26a399631725e4e445e6a96a4b2b45895a0c58a7a2d93b3334aa693a9324a9ea3e95c8d3e0bb92a5a32a8a3cd44b14f58e1d53d24a9d4ac444da4e4d4bd49e3a2f5211435057a9093f3d19213638a56922544ca5ebd27d733512b4d67b1d064a3b3328c3263a959a89f22c9b4cd4390c96224742663a50ca387a36116831166323b3307146c9d4aa8c5aa6ac3958991648d8bbc953547d6795a4f3328d3f1148632bf02666b258e8ab90f3550e5e12b1126a44a525aadc2ef35545454f62246962b98cb646097e51d4e13652afc445334f5515b94a13652956318e7110c244a157e2d54f354a8294b59a94295409252251916e8f8b72957e9529e422dc3baecb11765a962a11235ba3e50a541ed865a96e39891b04b54a8b744516a78b9b2e1))))
(br 94
(br 116 (k 7 17 0x21499a4661d155515da88b59769fa431f46c53c9d2ba08a0c7d2723e9dd3d2b4f53e49d873513599a3650d514d65693cb499a569e92b4fe3e93c7414e8d1fd2b2fca98d83ba8e9ba422954f358fa3adb0bf26d3232c9b4594ea094198846d763e4441fd555964288d05312aaa2d767b0f192408a32ed219aa9a2ec9927290a963ad1) (br 113 (k 7 13 0x1274dd2f28e571522a96c8417249d2b1128ca193654b2e2a96c7c9392788a7b1d13723e9bd249ba5eb913795d862a8ec6d3105b95337aa896cdd724de928fa62048add6d5091b3747c9ca5f318ec5c60a2a9e992d1) (br 101 (k 8 15 0x4ac95c55210aba371f4c498b0d419eca498a4227a2ca635d5ae53350d5c5521b3aee48cc3aba6f2f1359ec7448ab2a2a3a0fa4ca7294d7451ac696d3e565753f0916c55daa8b54cd892a63b2b2b29ccb54212f95a422652713f255332b3263b5553451eaa8acb6f225690a8355147aacb423b2baad0d4516335b68b1254751513f8e24d95293c540f258b0da349d4f506aaa1cd493a56071458fa6715215872b688e4da5d279a935a2c7d7237acaa8ab6cd4b6abaaaa8ab913ea128e93b52ca895ac972554b99acae9213e28586a0a5ca0a8677142a72865a88dddd0e3b94f3f2ce25d1661a832f152b691ba1a6b470a71f5520a290a5ca74d8c99a85323b4510e2bcbce20c7434d49b4a84da5ca18dea0d1d731f2de7b11) (k 8 17 0x11d11d3ca8a9aa729499228d320a3a193a7114e9b193350e253946a99e9ad5d452cd56d5555d2bb4514699cf6922731d23aa31468e98c26e7b3350829e6b7318c1ed2f9a92a52d0c4e66b3315345083458de53a671502aa0e6aa2a664da6573112528eb4c8eb644a63e8da7a698d346d2f2de3a4acd92429ece494a5a152accde3b1b23a45454a628b06ea3919b2b75390f2571534c8aa1e6994e6cadc8fa562654f1b5c8d934d1521e69adc22c6f399a6b1c6d7edb0bf50ca74e422e951945f29e5a9a853ce63b1f5182c34352c9acbd4d4e662a39b8a31b31d3889ea5e90a631b4dd4d2624de3697cb48b90e5389f8dc550a47ca755d1b53c55e5a98d0c97aae9ca37371299aa734d0a54d4d99ca9a8dc7432535978a78dc55321494a66b315345da632d2729a94a94c75824bc4da3ec146d3d475b6d1))))
(br 90
(br 109 (k 0 0 0x0) (br 104 (k 6 10 0x2fe36979833125e5794660c6460b8c284692bd824dca73063e8dc748c9466088c91294b054d1833946e3b3d26226f3138e3715) (br 113 (k 6 11 0x26a9bc654549c8cc7c565354bc5354297a772713750d8265a5f1f386331d0c116e9bcbe329882752b7524e8fcbe4b170c69a8a1254b95484aae51a4bc4cc7d278c91d5b9c315) (br 112 (k 7 18 0xa693b2f10a4ca548ca3e53622bf222a709588a368b829cb95492a4fa6b110bb1946c97c5eba4bc872fcda4a53b48d1f46d17b691a2fd4b4be9b250a92549f888a98f854c466a4d49d539358c9b33d1354a94e29d3e4451b5491b4dd4209d50a54b14be2f1d) (br 101 (br 108 (k 6 10 0x11f4a5110892867a4ae631d22210e5094e58cfc9cc7c54c9e3b1908711e7731ada22ca325ca754897c752343c592856e32ea4cfd4f8ca4f25) (br 138 (k 6 12 0x1439785ca346391cac5552a9e9724f66a4ae4e9296f1112795a6292a33490a128f3d2e65647d27536921928b92825f97445554a5172b1169e8db4987aa553) (k 8 19 0x27b1f12b3127aabcbc46a4e11a95a46324995265f354ac940f6b94e88796f25ae844a522a897325731f9e93d12b491774bd2ab92928121e2550f31aa32509592b1a40a9b2795c4494895534234b14aca66a2bb35635455362216246a6f0f48e7b1909fb249950464d244aa962c6649f531244b91553f97a37359284f67e4f6929ac96524fd2b48e3e14ea3cf54911eb912b87965504c39fa9e9d89fa576316e5e2fd4b4f6663254d12b2b9194d93c949282452e53cd67b1f88894cd53b26a4d67b118caa4928548c917499192a993c966a9e84a696978c909b9d48d44ac2d4992a94e66b2528492ab2192b39299fc95533d26a9c852d2f9faa64b3187850d3727531555874eeca8f93f54c3d2748e32324995757912aa124e9ac942564e97c64a3af2accf44aa6a8c9dc5093f4bd479e9612848992a32a995aa71d))) (k 8 16 0x2765f115649505d888d246cf5151358f8596870f13d273335c9464ce32224b92652a5742450e51cf5531f0998fa4e4cca349d194f850e3f5d23f3d535532504fc95552544be6b5d8c951a6838ae4a94a67b2b8884cca34ac644952b2723293a7c1194955b29e873f8fa4e8daa424aa966453cf4990994ac65398fcd427e4293251c7d1b5493ea9c3e3a08eaa45ca92b49333588c7e2abf04d63b2528d2f1354762223a88a2d6e51c657ed9))))))
(br 138 (br 112 (k 0 0 0x0) (br 104 (k 5 12 0x23d9d4b9b90e53a9e4f6362755d4f65f311c64d54d38d468dc64979469ba1ea5) (k 8 21 0x12b4a64acb132928a94cc9927cbb2dc2c89d54a923ac95971104ca744a9527d888792541f4994a9521162a47f3eaf29393229f776252751e6695958991bd2b5353d9089d12a2789597cac49d435b4bf2653a36c864b1165ae49ac6426c8da2eb727ca924abf4a8ab2c8e24694f5947327c95a66b3aae3ba6e97a36cb08a852dc9909f2dd2a9d5cb8c2e59254a6a8e94edb020d2a97caca90994ec86222925c9322e4a110e2748711e8e53a4e49e669595c4449d2a24f118f90b2127a069889f49929d2a42a7c25622a96591a17f2f8c92f6dac4d305dae8fa96a3a1732b29eb125645b253a47d2f6d88e972204952fd93212c61e69ba42751d889a68c847a364c89b2fd6eb92c45ca9db62e461a3aa92549f186b2a3a64cd461a3b211065f94f0f34c53b6dd2a5))) (br 142 (k 8 17 0x4953d12b5fc6447e33352324aaa70f22243c9f0cb88a563211699cad42b11334a8286bf8fcd4a9176579532b928cb09ab2d5392a544c5964aa7d2187b25170608fa75255358c82c4ab8f94e61c467a47d1b45e4a98992e30a930662b0a7a8c94e2c5214659645d4271b840b247adc7d08e478fabf174a128e4a0a15f94697c9662135929254f6864965ebf2c63e18659c8f928a33eafc58a84a78cb644d49560a9a4de36d115548408d929336556e7f0f46d5354a568c98247c992fcc168ba4d30899a9621832529d3e9594213e87b0632698509b32529db60c78f97e47cd943e87394dc8f89ac7e862bd1f28cc39bb04db46da21252dd5b9fa4ea91252dd5b4dd2154c3cc114e3b95255ca749d86d10b792982db34dd2a5) (k 7 17 0x12d9792b11047a74bb2a51f2552d88a3646582bf34c4849588a36c9364b88624a91f4851b5348fcd436aea9a977415c89b548c14b57e47d2146d4e2fd926cb6c23d3e5490e12e548ba46ae4a79086d1727d2352a27c952ba88aa4d35fb8447d529489513a4f986a988a328d9922347d535b627da6e9)))))))))
(br 116
(br 114
(br 104
(k 4 7 0x1934130c89c650f534d5)
(br 106 (k 5 11 0xbf2ec1363eaf4a5abca52c5428797f1d0835795a589768797f15) (br 137 (br 97 (k 6 18 0x46cc724258ca49c97d18e8d195bf64c7559d5118e33c38c7b9abe4a4c737c644f8f61ed1a37d2c166bd444cb8ccdc3043dabcc78ca6e832a69489b1de36a58cb28e6e97) (br 146 (k 6 11 0x948c74a6468d040c8d626695e830a4ac49328cbd2a6469709d31e468da842358e25d0fa2a372d08d25d7a1f54254a5319) (br 167 (k 7 13 0x2a2409622a4b10de308fb111631550cb4af91d54e6e0faa1238a2595531429cc74b647553298c24757732981545292651a595294745e99657d4c9aa3a94a34df1909db297357d374a6a6468bb2f4c5378a611a6297a99309113e962c9) (br 174 (k 7 13 0x137509072d0c14c51a4448123532a88c727499508a52ccc511d57942c1115071923298a530f2d251a8a87a5c51e32b492dafa6eaa9298794c2229aab450b04c58caaa4666e0b77b2530f969849395349d478c92db492daf8c74b696aa862c75299b91d4653115a66ca61e6f) (k 8 17 0x8343ca1246a3a34c914251d1a5c545648dc5793a5194a13cc75d98a475526f17a6498e5d98a5496253047a8497b28af28cb3a989719479284d225d3e2da2a8d248c85155c5354a51a285636b21e475114a4facdb0a5b6861a51d4995257e5a4b5192fac2aeb29153a1c548caa7351533c92e64d16d7bf12e50a6e48529879116492d47632285535dc96a32328f2509a49f24294a3488ac6d7b112e50a4625ca18c92d44529648b14a61e4d48ccb45e99252c844faef114a488ac6d7a325a58a22294b1949535163a909354b45994a38ca4bbc445e94b21142b1b5e54508ae32ea6bb894c3ca125cd24b5154a51a28c9b589294448cc752118e59cb6f387))))) (br 135 (k 8 13 0x32ca9494a2a3694a6cae8aeaa7194dd294f6664a51b4dc7d1bc8892665cce62a528259a52638c094a62982cb26cb3a2abc5ac8357541a1898b2ee6ad8914cd7e9bcec495454f63699a769f8a493a9ea652509bada9657d0566515296588d315199b85493a5097a609f49129462982928a99994d7f1d13388a4a283311372524a4cc76b61f56b2368ea533328a8da53255f8a93166e4dd2d4a44da3694c9566cd) (k 8 17 0x8f13195b1d2914f9589493aaf49eba4ad3249ca5abf4f61e5ec92fc3364a93c8c4c52152429d158b4a57e508c925c2fc8325e4a4d65a94b34a519652d454fc54947254cc4ed6d9acb52915b215fb0e6e5842b52f371432d0a565a92a1a6e4dd064dc9959b264e26466936a2d05331274dcc7a0cc42cc832fc696259b2591c444ae5aafa5e9193726f230c5a76c50a561a4aa0cd55f9b9374c53391afc2973557e6e4dd2393a5e231d26292a561f4a4b0d255f92e132b32fd925ce462cc98931adaaa506e6bf17e969934f152938bf629412fc5fb0e6a90cde231b19652e561f43ecae628d91b6185994a57b2430597294864e919592748f1932910e648bfa5d14c715fb9b2eb39454a686284c9a7c9c55e3aa8a4a30c4bc75319a84fb0d27b3cdc5957727d4a2fc976193793c6c52e3a98c8e2319)))))
(br 105
(br 109 (k 3 4 0x4ad5711d4969f1b) (br 99 (k 7 15 0x1371ad2d59d5b20c2b71daaa7aa29794cd3d2ab2d9acac4d6768da9c5495a091959263daa4af2b4ee2f8b12b4b91334f64ea3a5f2b0939bd6d06184914441352d24d3288aa4a3132b947841ced730ed9b1ac9bc6d7b15d9db36bdd9c35d6d4ec512b568ad46847ab4be08f2be9ead3b816e4ebda8ead4197322c6b46d4f1515a5796253916d5) (br 144 (k 7 14 0x4f9255f89ecd5419ba56cd4b4399376692b49d37548ee23c9b29d171d03bcdc9b4c66a505359689ba935b4f63aad0bb499796355e1d52b2a65a13254cb49e2b698a6f2d4cc752c92d2e4a714eaf09196a921cde58d1d4c636aa21737963475544eeb2916d5) (br 149 (k 8 15 0x3598a4d91166ae42e59a62cdc628cd5ba3cd50972fcca15b374bd452b8489ad722985714ab94d9154752d2e4b714a51b34ad1468d478af6aaa4478bf6698a26475568936a888ae4cd0cd5ba3cc5355166d2a23166e444b12368e8a937569aa7712f54a7a2a4852362a969454555a6aa04a2a36294c32b51e1c49115256a3c83051d262a38a064e12ebf2a4c12c430c2b41ab41865721d068d88ec51dc17e5b51491b7a3e6e9f) (k 8 18 0xa7515534ec19b3b22cbb91cdc076adb1525146cd9bc6c2de53aae51ab460cf66e4da9f2728e4b893aeea396e8fa794f3591b3b84b96ebbab6afccd5712553e8f1b18b0f13f2f5f91b53ca7a36ad23a92d6c8d53888cd52d26a3ba671d235250779ab345fa9452a9a66a4b719b8af4b42c6468aa4f496a8bf4dc9b2b44d51556b14525255cac29bb34a4b56ce17751d57a78d65f94f2f28e3bace53c3d2728ea2aa29acdcd5ae94725c2ed6b93a374f11ba7a1e6b1dd3705d2bcb162a2a46a9ca4b56a6a9)))))
(br 102
(br 113
(k 0 0 0x0)
(br 106
(k 7 16 0x24f214a53313590a5231caf09a2f92a8b18e994cd4245529484ca2b452e92b304d9fc532555b50cd4bd484de5242673550a8f29149508be95c54f211a4db0c994cd072d176938fa1065dc8666a7c8cbf0bb31cbd2a532999670f)
(br 135 (br 89 (k 8 17 0x5bd6529262a6f2930a5fa53454f4136b749e265fa7aa1cb49fcc496937a2c449ba92655a5614c0d5545ada7a94c748ea8e9ea7298a52446ca4752d42893c4d37a28814458a1b252a1a729ba8a44cbf5854396a628887f30aaad6d454a63a29262948a1996ca2272d5551d429132fd37a2911628dc2756e91a7a4fd375253d8884da55653154594914948aab0ab2a5b5b62e929e863a7b1d27b21a18b1cecbb46e6e530ee2fc236daaf98b9328c638f76315e8996c2e50e16d6e9bad93d26c43c5862d45a19dc8731d371fc54cee63d7c4d9129ec9d761dd3749d3d0a4bf292a98c25f8dc49e7ab99453b8c7449be962fca928e9b28f5f252a0b163725) (br 99 (k 7 13 0x15e569ec9d8a68d8b63d97609d4b44b4c8de3ecec7b418bf3724a495061f525ad9ac49cc5516529895b4a65a30a56ac35b8e92d16e5498b1d4553211a62ca4fa45435a365da2435907731062da365d9de4b13) (br 144 (k 8 13 0x44d29a6d5565106b3ab6aaa6e2dd555fd140e695216ca476aa5288325c5496ea1afe8a28a3ade49f2cb419e9114a49da3ea1dae2a990ad4a9524088ea9b854f4a1a6e9ed549bd948face626b6aaa6f45a0869234b2aaa26d85a2d06d644dbd29b8719cb2b0aaacb451eb689a6f1bae9bc898a1acf6d17769d8751f531323f27a9947454a3d6c649071f0892559252a238515252d6ea1afcb8cf68a27a4ed04992829eaf4c93037123e5fc45720f6a5976bf65d3d49e6e2944de836d18f4fe8ea9d7e3725) (k 8 16 0x102c5564a1c441dd36136836291a9909bb155f889314de534111a3f8519ac836293725111b589ba373f929112b68d888c6e6f3f9988ea4a3b9254b51d8fa269bcfe8227f2522a7d17f33c28a0a671d456f61498d97e9bc949bad692c4489c56e22ca4fa824ce3a528bf4ca6c4daf67b52ece1715849d4ca8299c7446eca4ec46ba283254e4a0a3b2d24b15a9aa44de66308baa8b5926ea2add23a0982324516445fa6f6956549093a753f19ea626d729ba36a117244e369be048da6e27e8dc7d3da993d46d65a4d064a15da2b16b2a6e8da9325988c15248da8b4127e286adb0a50d7e9ed0591a9c965a2e44da747728a4953abf09ba29771f27a3ba3f1b4de22bd)))) (br 138 (k 8 16 0x9746d1f152b4ccc8f8b2cfd1f9292b31cbfa7a662fd33c494f8ec8c2e43da2e561694aa43659a8830d2938f6c4a3d8e2ca8b4952724e8d8f78959b2412b6f29e93d851b95850a4664cacb32574f63840a372b9acb431c46e4e63cd51d4a58625327b5830f615466a94c9c292b0cd4a4ca4948d31d50932c0aa2c72de9e9289aa5e28532276359368d474df4f496462e248d4d3f4d463a6a95077908bb28cb72bd8e2e2a8d3da91224ae145ba4f2b59c941cca32bcbb2b58e90a659313) (br 141 (k 8 16 0xc3aee97a5d4f0812452f46a6ac72532704ae8e4ba8ca4a7e9aa4ec79289aca65a18dafaa34709b555a9a395a63cd52d9094a8ea8425e6a969353163b3726a12d93acc5164e9aaf4a7a4ec79286f2644daa2309334731d3790b2422cc39a91f23c506e6a91c68a9e8a4a564855d4acd54f1519acdd3d509472569aa4e62cdd4f96a460979aaf4b327cb6a6226ea78759894b655449da28a7943656849d8ea5aa9135408e63e90a2f8c3a390e2e52e9b039cdc32d2547a2a7a96851d052d4ce6a95966c55f859a5a9b149a2c9d3d0b3545794f495a093f4dd1fb2cd59311) (br 136 (k 8 15 0xc71ec5ad7b2ed8ea10c3264bb63a8a18697326deadcfc2de7e18b3f52ec22a4c553d8e56d4fabcac63d1c4b99230e7e29f5f54535316573714144c63a8b254f5299faf6a3c8c9fa6e28261cde3a1872d51ca389b92932b5b244ad86b5a8264cde2627a41cdcb2957a08d2c9176bf8f89ba7b4151e47211455ea6a638a7b1c284bfa7d865618b2b9b94351d2b32a8e94a9ea4a496c73726f1f90ccc3293549492ccd51959335697926a92984a7d449d0532b52b1754f9a91f1753353c9d8e82ecac6564495a7d4f92cdd424fca8cad6d4953150ca895b370723094f5ed3a26f254d6a2a394394a865a242a4d041f5064ca52a7a7ca14b49fa9ea4c7646485255752d29ebd945497367b089b1c8b2cf224b535516f62929a8fd912cd43a7a4741145c8945bd89b2b4b316634c94a52eddd9327) (k 8 15 0xc72654260d3c5092ebbabe8fd04142b0a833563b0c505795452f63a8a326df2505551a6296c649acbb6396e0b65da76c79ba5e8fca428aa9d056f2caa0c94c3968a993725a389d13551176b789b0ce96d067e6f27e26d764ad41639845316e469369914b929336b649474a56b91820cb649a56c758ca32ec52d2e5db0c52d8695cfd419b8a2d052d5745ec4ba6abb968bb64cfd3713225b2564a6f638fc8428aa8d24af639664d54d574c39089928461a7c2d8d64d4c95db1ca0986b39695331c27298d55795057ab9a9231cb3a88bd8fb24b9b1ea4d2ca6a5ea0cb64b27)))))))
(br 99
(br 106 (k 7 11 0xa0c85231232a5431d243191218cd153309aa86522848d90a332d14e13b29464a94b42d8f645c855e4b51d489193ec3ca8a6230d494ac6914e5695291508aecec53c9d1d14b2bd4f1311a7d1433387853e7644e96af27645a42c32ee3315) (br 98 (k 8 16 0x1354b6371312d25b114f6328e92550d2b25e96a7f138a9c66da0c2528caf6958818dcb45794f4be76133294d51d4fd2f96c5416d2b8ac8e268d0b92c516498445724889f57a2d4b1ac52d3f8e90e5ccdd065156b2d73716ece304912e4afad91d08b46c8d4c8c2912bc50d1b22d5e5cd04a5ab68dc956649d1d1f4b92869bab635a0c48e3a8c9e45988cd6d73258d66f23a45a3753282b28b9244af2347945ab7675382dc752d05b418a67d12c46682c59ac8ea834b056d76536b23a96a2a25a6447519358a6a70a596c6b8cc948ea4b1b899c70f) (br 94 (k 8 20 0x49535484a912b909521432796a32c31194ad871b236af13728e9bcd6322bcb94fe4a5963a324a0986348b7cd5435caa33716f618c39fcb5252bc61a4a91d1e420b95493a485928cadf2512fa88af88a332d93c4c5153d4664a8e88b52c27aaf1cd8b58ef6a5c7451d5f3b2ee8629c52d6b4ee86af939251119e93d92d0d72495432e6e624a1ed238e854992af2591d8da9cb9ad893906932dc568b749e7ab99b9212ba4668253c742e4b624e3617d772589c3c24ac32be3289b8c57a42db) (br 86 (k 8 21 0xaac848cd156546ca1a6299927958c39fa432d4f42dc738e9722ba9992746437a34f71d16d0615d3ec74d609535a369112d214f68dabc46ae54e49c4c90f1d245670f26e91899504a787a9e8d82051a64d3d370852365da5545526532728253ade2dd5d94a330f1325388cb0e6e9fc865b1338cdb0c388a462bad4a8a9fc4e4244e3a13756d2f96a8f138d91353d1d8c9c66dcd441a465392e29c53ae59229c48962609034f4fd2f14f29d2f9d92f9692741c641a5665d8a961a4e97869204b18c8c3298c21bd731778720c96a9f4b3e8a5d3ed62ec834ca8449d2f9694e970b31ccbba794f23021d66399bc53a794ec98982eebb13176b311a44cd611ab92bcf6a714e9d977338794917ca720c9714ec971923325b715) (k 8 21 0x16615959926af21d5229d82234b75cc3c4b97221c972e5531138c3269a8c8579761e6d84ba4426626c93044caa65a12389a849736c53a270f8e8498fe579064794ec925c28c8f24c832ccaf2a4b99293253c4c2a54e2a566264a789c3c44d928cb8d3a061a0d2ab1186489c6a111329e1e6d9c6b924e879c66d848a9c9d2662657b24da2c4910e34ea26c912aa91cc3253a8e942274e387ae43fb0cea0974a848d42879328ca55525c8832ec9558c4cdb38cfa12a919525c98271a844e97271a5c3b91332a7a71c3c899722bc7f4eb250a12aa712ab31462e506309325386f1847d46460d3cc31825c9932b25a4996260972649ac5897264c6d2b1315e5cb8d1b15)))))
(br 96
(k 8 17 0x26b2d4a42a49f8cb14a794ea0a531d0a1548a98ca462532d6182852b3527d4f1515ea093e4658629d414fe5a4e94a30e2a4dd238ec84234b129c162c5454a5a4c745263aa6a8b311498ecb5195482bd339691b8ed4d495e8b7aca94c7494a3b151298a9135edac5ea2b7909ea763a4f51d5ed06430f11d8c8939869525c8312a8d23a9d25e9993a4698b1924e5395a89b24bf8ab8c5f82b8a14ea371d2f4e387b441171d2fd8a48e2a90b6c619294b43d45855d2e5194f93848ae5b5a5ad68b252c39592b15d30d4f95a2e7e6d8a126ca70971dd863794e4093745cd49aa54db895578a5abc975ea3b5323a4dd3d4593561cfc5754f4dcb94585cabd1da094549c9b465872b27a8f9359bb4445b6e36d7)
(br 107
(k 0 0 0x0)
(br 113 (k 0 0 0x0) (br 135 (br 84 (k 8 19 0x1218e88894290c74ea409624c9669d0fa1363ec75533788acfe66475322228c9f4995fad60ef5322248c745a51155519438ee4fd219bafe4aa51335763a3e8ba408269bcbf4c85fa662aad1965295a49c471dd474d88da6f2550af4d523a88962469724754111d99a8232d320ba4696250a825ba231d92cfc445412663b214e84c9029b44c909115263a4b91aa72cc9990246932898992055325c8d53967155688932cb3242a4aa62353a409671552813ab0c75532e90254d4a6f628972dc234852951247d72629dc2051b4487b12d3a3192646cb92051608b928941de4a354b89322d1aa7022d4d65928aa1158a514b946e3a1025c8fa274894bcb13282b254742e64ab28d4554ba6d7a1475e5413d97645c84bd6aabc2763ad1) (br 104 (k 3 5 0x9cc74444bd2563b25) (br 94 (br 81 (k 5 9 0x10a2553a9b2cc428a710a9b39858a732d4f50229c20d4e5ba6d3a2cc9b47d138dabcd5) (br 78 (k 8 18 0x8e94237ad69e86949c4165454e275912e3789793d15314764a46d5399a6c444814d8e20ee6f1e512494991e566a535446ca19df4644f1e445664f8ac8cea0903254f48ccb4b1476a608d5064a712052d4c51d2c70a446f622693c95312a68dad6c7d1446ce2a09631d446e22a29cabb254f531444a9c76ce444a89662de8633a5b252b6b3a8733166999f852d1f4468633c941672526576aecb49ec7642485aaaf) (k 8 14 0x14a37c951d10a499932d06f89a621169b93a3a4956b52c848da6e90a841f626529e4d523a193254f4831e46490646ce42bb25a2a7b311412c68a8dc750a236a9d7541119899515e5194f68a0c29b4f5728dc945ca371d9092522721474888b1a9a924f51990d14abaeea3c6e5a1768ca4f2124293cb5aaaf07d89996081458ab4546d361363191b2547450d368c9319e91b8ec8446d4e41a267915ba2879399138dcb55e97))) (k 8 15 0x116a52743163ead897659678984ca82ad4dabc24eb94e9251bc994754a5055a14ea0925504938ea22c5284a508dc954129d8ac92364093aa0ab55e455aab3125528ad2955e13d4b6528ea2246d3d92a82c529429b254754abb11b20576a0ab567491324597e494af28cb352892933155052a968992ec4a91d265769d4944464aa55c8a2abc5dc4d31143a08b31dd771d4f4599764e92f1528c9493a8d8952151540a9d5a5948ea2c4596ca59ec4ad6c0e2b34c95a5c97e45aedab21)))) (k 7 14 0x4d427c9d5fc7490cb44be324645e966c9928a351521968a125d5a25e3b1313a569524ba4215a9293aa91329f2cd7e2b5359684aa4f2153c2994ab36489d12f9aa431924b2325cc989c54324bf8ab6cd117ed5)))))))))
(br 114
(br 109
(k 8 21 0x95a87450932de56ab48c59541518a3b5921a19bf3715b290d94865a8b94d2353da08445234d66e63a8a94c9446d052b53c4a646a0c5d366f89b9226fc454118329364fa29ea0a529b37d0f311824dd1b9d8991f48b3048da42146ab285438bced9646d174669e21e45a5acb98822529878d98ca471716e8c8e24da655a6f8df59a9415d2e4688ca574314d2328d4225c9ba3287a2e9190263956a14d850a8ca5a7695d8c50d0d964c529599b2af047aad024da226093e1bd175895222e8f26e4652d4dd234789b429373dc4491a6e95c6c52b054214f4d854c966f1153426e4a8bac4a556854a222994258d04559432559b348d91e6592a5192352982d7)
(br 107
(k 8 22 0x12b292b55040935e85b4bd372956657a2ca19bc2ce56a1ad5962d55a518cb2ac659455dd0c1c95a6594ab3116a38da47193542d48b659662b576918cba0cc413743465866a9374c5235089ca85350575d46d48c648ca6b4926ea4d0e37112a6399266a90628629caca31aa51c6e829194b46c28d972b48cd55a9112236d137a19379186595c7710637190cb24e333d254888ae398cb3161b04504d58d9065d9462ad6a354ab9196634660a5e51cc4516924d51198d0d4b46d86b109ba7b435355a142c5b02a7d245a94a50c663626c8530d8248d434bcb322e562edaad11494f636918c15fc88db48327247d244f58549d435a8a559986cb8c9a2d9)
(br 104
(br 97 (k 7 16 0x99c96b33714389ca52758c166a4d65132360b3ac902aaa87519bcb64a8d364888c7234ee3584ea647525a38a35664dd9611ab31accb28846acccbbb852eb33711ac7b68a7a6c6b32cb604c8ba774b47146acc6b13546b2cca32cde444889829cb1c8d4a62632c658bb304cbaca27372968a97689ca50719092b2c65dcc63a36b0d0ca1cf46586595e88ace4b37aca770f) (k 8 19 0x18e8da854b12550cdd0f37c9ca52908834ccb5929152d428d022e8ea6493215a9ca22b35cd339b8814bd11324b59488aad343575334e6a71937c4e8ea9b850511409629d5094b37d6b25a79236aabc4ac9d4dc4eace325a881509219d9aaa536412290a666ca84b5929be6ac9c29622928a5acca36392132ea644492a229fb1d5324228cb3d0e52252a4d0cc14e6a683919111629c84e55a40ae72d5253588a866e4945699692cb44093aa152d374680e6af51cd44093acb3044e88163ce4122a14b4af63c942848d5994660996a513fb78a5cb5359b8b328c651bd8f1124a60a224b51b298c84b4fa4dcc759c44445672513a9bb2cc1152a35a89e91a968ca40a6e4ea5227642a312da195e3eaed6109d1f55e5a9764dd66cb13b1164864a975348cb5275be0839196abb31dab13))
(br 106
(k 7 14 0x1a48516a0d33192b0515095286469ac841fc9f1ed4252d2d9989f9296a12295292bca84a0cc52544d562c5771124a48cbb4be425485a927898915baac4cc7d55a6cbb88ab48a9515bd1550831916a12b6b224d6316b134ce920c645a84953c8ab26c3f91631a851226735267119091d4bd3226689a84792ac48ad552cb2229194a20c22d42bf8eb64df)
(br 101
(br 137
(br 136
(br 97 (k 8 18 0x14a95315311dd3f09d46d37c9afa6f9514bc641226faa4a54b9b32d03fa44a35698a4cc249234b13a8ec652d549254c4ad13156a3b196089d4746d6caac4b9665194a409262b5855e5254c4c526a559529b92f690d2a498b554b42b59d92892a8a5a52a3a5ec64df488bd2946925ca94494910ec515a2cd3a5ea3b1918a9394b2d23262cdd324d5271567f4dc8ec64df609556cad49392e5244dd299d8be92cc451e2c4ea6e969f499d0d52555b2bf) (br 142 (k 7 16 0x33b7b63cb359cb55e4990595dd533357455a964fd7e324bb52d352a56a4e6bb4906f28497a789ca96ab998a95e56ac517b68c59a653f3669e4b6ba584a3abeab28f3799945585375ac64b0a36296decdcbdd851b4e4d9998d9bc91b586bb3113b9b8e64ea8a64b7ca38c526efab0a8a5f86cdf54728f455863325) (br 178 (k 8 17 0x9898aa4d156f4a459cdcab1524c519516929c8f246537348df648694c9b3832326284f09e6fc6579314d3990a3998f229a3ea5b33549b23662e2848f232694c9bf6d0fea284d1746d142ad8c9b215a628da6f45c5693ab5264d26f8969bd170812ad5a4ea5ab51f4df10a44549b21f47323c873644613a55a845a92ea9324d937c9e13a55ab4568925593aa10e6c51f4df488cc5f931649b22cc6345cd91185fa84c52a4c9364df2795c3b9666c8c523296a848cb2464afcd9998c5366f20e26290255ab4770bcc9d334ea5a6cc64bf5a8ad3145593aa909d8ca64d98b94959d794c4d9ae9be7b) (k 8 18 0x684c5a2a4a3ea376d28ace919be855a4583aa852aaedaad30660eaa8cadb5d37c5f9926c96136502284a92cc9b4783f936ad304a12a4c936556304b52a454d74bd2faaec652d366520c52a4d9a5aac989e496a848b899558de26c7392c64568a9378fabf3242f4a1afa5a4c98a314fa1fcc54652757ad425cb08ded8b0e911a47d5acdc64b7f362de8f22e9fa76ab2aa55a322a65a6cca44fd3b5589b4e87f466c24c496d0d3924b3b948a6ad4df9be6f7e1b296aaca14dc50a4b1937c5091937c891dd223e9b2b516a6fb242bafc4d97e2fcc93668a036b6a3c81b0856d2cbf4652d325562d4bd4652d94e275a7b2325a9b245c26cbf9f8c68b9ec3dd851e37cc925c488faa10fab52fd3a14a5e9b2bf3245f4978c82055a44a447d5a97b18d7e649ee5225cdf8d8509555bd6a64a74649bf1b24aaa95d8cca4d377))))
(br 139 (k 8 19 0x3152d161535933125b293646bd354a5854692b4ceee26591604a2d46ca4a6a64d4750c998aaabcd4454f16366f2aadf44ca3a488ab5299757a86c24cd4b2cabb98b5e63a61d87265bd8b08d32582c0d1495d4d2918250953649b361c492d2a32b4cd5328e5569ea99319fa666cd86fe53d354c53f54c99a5653e6b6bba8392f4b0dad3f155314a15ed4c9aacb2b1555455652d77b0ccc60857937a130542b0a63451559aa3a60da4b6b063d986d99c8ad26aacd157d2b298d4cbc9b329131a98bd94e9425d32509b29d13a5ea6a9eb268719030e8a4ed657128b1d16f27697358c854ad49aa86bf122d0ac260a8aa8c6652989595c65a4d51d4a5b3250a52f542554c5648286caa52c2a9961b2af44694f4ceca61cd49ab0446aa6b0b263211d54ec2a13254d4965b2111964a42df) (br 154 (k 7 16 0x234469224e95abf2d446e244692e2349d5a97ec329660af46096a99364528c094aa9324d940959294c9366c215a96a64b52742b56b6513a6cb0c8d4885e95a6cb0c8d6085fa9a63191822655d304c38ca631548428515b098a152b530e6216ac953cc3a4933515538c9b226661c652d9c862d4755ac31946d31236d9929bf1d) (br 157 (k 6 10 0x51c53662629bec954437d9296ce4a69929c9bf212622f6b0cc5398e82d5524dd2c0fe4fc7a56bf50e4a909554c59329) (br 142 (k 8 15 0xafa85513068a306fa0d77962c5aacc5e96a4c8ab52a8450b16c1b08a1314b494a51a66a9306726fc642b2aeaa6c25a9be23733156c32d52537d83310c19e95f5ed519895f1478792e4c56a5faa64a545710992d49d5484ca454a5ed84c18cca45ecc59ba1e969bf21122464549935de33615346294e9e314b0c64c24e4fa0dba96a998a4252e336146ca8ce6664842634b25cbb8c919295536146d6a465bec9232afa4ad9) (k 8 16 0x609f4c3244994c4c912d51533afa8ea4af66a551a99b2352bea449eafac16042ccd956945555332d57ac6949aea5b512ab0fb589932461a669117a64e0531186c10c9d4d4cd98d827a6463d4927af51530aa4af66ccb498d75a115d4c9926ca74a8d4ec31915a5e895c648cb126190f464bf46a4487dc42d7136110f59d442891a4b96a5fcc5525543e86a98aab5f2fc2452b46ad453cd647c6543608b52fd8930c996cc944f59321))))))
(br 149
(k 8 15 0xaf1829d993290fa11719326533149c5753164864cc65290c7415f3164a9609d4f49564d8464b154d11b54e822ad1b96cc63a2631d948a1d05299284e45091625d16ee50d5325b31a7a94a09925e89ca0c6324d4b2728aa598354e9e348962859d5e53167cbe11e62d864f1d2864e9294d541988b5ccca2d0e4e60cb0cce3a9b0195065f53c53a986f2524ea0c43a18832b45f998832ad46af8cc5c141bb95e4dc6521989214a5179dc3c0faa6d0492ca4a58ea32d9)
(br 140
(br 142
(k 8 19 0x5ccc397a8f615145ce9e61b0e92cdca2a6e047284b759aad4508b37528a3a5e7763cb0a8a0d8f68b156b328f37478a7a8eafaacc5e9c8f515379fccc9489fb0c52acf1651498aff294fe6628e9fcce6e58537514186b33053194a8a60e6f4bb9c3c4794226caf62c7309b1cd1f29b989b1cd4531706314c1618ab0ab98942a51cc49d77626c2399368f1471cd8926d1f7d4fd452f298ca4a2a529faafa3061d7593ab8e6978a53168f516737f99c5c4cd5212257ccd92df25e4bd47b0a8a2d4c3495879b857acd935ce1e62d4530e2e166ab5f5452faa2cfcb0a8a55a3c63e233799d6c244c3c5b46ad8b092250e2c2fa4e62d4539a3cc5a5d4c5088f14f99a4e3998632e2ca1558a52868a55ea630ca549652d9)
(br 151 (k 8 19 0x2cc4b51594d0d5b54d330bd53e96274c24b8ad234456b2c2a5abbaccc51774fd3a94a6f432975b29f532baa7a733318a8aa1f1b4c94b56d5346d330ab1e50f445669bd65522b4bd5751b4cd436082ad1b8894b8aacca9d56dac317bb09555765261892a748f5bca7acaaaca6865cda330e362d652a748f2bb292ad259985955db08aaa7a9194d0d5309623d6d4f5233305f53e8699abc2bd21a1a66c38b97330c4853a94d0c574c3a1d4c4fd22504c3bdd2e2b2714a29e8b489115a94f57d864d5152b49b9875d4f6862871145eb645ea630caec3ca0abab6c4461ab69731) (br 139 (br 108 (k 5 9 0x4f423553c59a3cfaeea7a9492a7a5dda352c9c98af2c3) (br 165 (k 7 13 0x18b50d5314337e522867b15d41b0943a296129499aaca1b1f4539aa727252b08a0a968b4f14247a66a193a554d7aee9f9bf4368d5b53cb09bf7393a6c1afa2d0d535ccbe09d3268ab0d0d73cb838993433b894ac256ad743a7abc265412744cb16a7a0489b097909935d3c9e9bf43554aac9e523156150412262aaa9dc59bf11a2aa649c4e9bea7a4f2954d525156154c5915994a8a6fd0d82c3) (k 8 17 0x129554506c2576522caa544673311292836130ee65fb0ed1961bbc9c37e8ebbd149ca8a6fdfc9484cd35486b248a7499aa26fca5861225293394d554f2e6bb89d324df94d65515742aa6494a9d2f55d37d87bdd864e63461a8264d742dd52609929aaa329989354a4b2ab29aa537915e5092748a74acc84bbb1248b24dfa2d0c33f8966c5fddd85a19275dc5e49d49eca3491b4352887a9e93d0d5f6b12537e8ab08c92644b986655864e5153d989274c426250a74c9939bf4599d6ca193950c7398945a78a2abb43938585063792f435795b10653d2e5fd0d8753))) (br 154 (k 6 12 0x52d335148da6f310adb2a8218b33177a194b25d2260d158629f3343d5e53ca5a9f9d6356d5755b2da56c6e631129f15186d9) (br 160 (k 6 12 0x364314d9b28d9526da50d0f4fd39aaa4a9d2866cdf4a19b23654393a735d1434ce4e21c5361af4326669bb7c54d6b50e4e9b95d989b2879bf29) (br 163 (k 7 15 0xa1a97274fd374c4a2a369b9574de630f37caeb64b998627e6fd1529166bf98a98b0cb0d9461a4e7b999452bd318782736552cdf98a9ea2ccd9b9bab6346b0a532730d3143d37a185b64f652aa2cc59315162f943879bec38d9b311) (k 8 17 0x2d627eccaf76ba1c9cc7c6c9ba8a30d339893130e370f26264a6edf1775996b5dee631f4556d862cb715266e045b0b6b4955e61d15310c3c28b2a4b71614c39877bbbc9e8630ca1aba6f85dd9b5ad0cf6252a2d0d6b63d86adc9e7e4c49ba5298a5ac387893dad8314a9897b4e55d4fda337e8a2db45574df5f529c49a45b491988ae95aa526c5253a569be919396b57d942d74537d5e4c536083bbacc5fa2d3757d8f939ec2ccc5bbb1e6082f9167926293aacbf1b8558ca41acc6fb14bbb1f31304a2296939be91c4b0e664c41bd4b529a54f13150d334e4d37721c4ccdf98a6c4cd4f5295c459be122b6d94a5a7377599655dd26a1c9cb893949d3352d43bb943525394cd5b4df06c38dc44928a65a94aa7986287655b4ad1332d54a489872998b648d94352e4e50db353)))))))
(br 108 (k 6 10 0x5f9425a87d132a1a0c74870ab1bd52afa6a4b894aa55f4d57ec305fa9b114756b46d43a0c9c30e2355) (br 111 (k 0 0 0x0) (br 136 (k 8 20 0x43c49d45a58aba097e96a5e5161e4d52751d6717db3a7f4b9b82d62ea2d2d3726a4dc3f16c322ec5a6ea316a54942516ce87a6eb314bc593511d9ad2e6e62e2e30d3787e0c8e95d4fe5e9b93751547939278b8c52dc4e98fa289d55c9c43cbd29129b3cde7773135618b54dd4593897dcd8328caf16749c8b9ba829696a5fb0e776b14193894d9e6e4fc9f9475dcaf47545b3ae70f4ec51d7db38c366e7f370acd857d5aa6f27a5d8c8b9639395f2a53549e6e2a5414b4bf284564994e91e55ade13ac38ba6eb515d4fe5e8bda48ba6f45083b1ae659c3e975b0892656a5fa1e22f4b0c161c3d2d186bfa2935302b5d9c50acc93cfe6e4dcbf26d1e4dcbf94d0c4a4a1dac8f20c47a8461afe96253315149fc761e5165a0af28aa54b9b821c9b2fd1eb5d2c2d4832fd86afcde4f33) (k 7 17 0xa2a3699c7449c2a64f3b50e822fe73170a8b0c5bc7545a5ad6a194b2ce3196763089526a2d894bb0ae2a09831d514c59662a55f99a6e12227aa44898227936abd2cb757ee73115f65e3aa29871b87a7729282a4a6246d3b3129da3660a873194c5449cc3a0a5a87a2b21)))))))
(br 98
(br 137 (br 136 (br 97 (k 7 11 0x28cdf2c44ba644ec912c57e41939464892a4994bcdc4887b27699a97439ba040b7192d5064d97e26eb548c5aa5d3254a744f8a626ca327cb15f92f1b06b26c51a428520c7f4c8a32b43f92e99448ad13642a65023222c95e7b21496a8d52ab) (br 89 (k 6 15 0x26e6e3293a8d952588549471b64ccc10e58a44c999a0c99992ab0898da8a214c72a55618e55a46ad41a648c9565fc944c95e4dd4531d1b48977938ab54ad4df) (br 85 (k 8 19 0xa9af9128ca5a530c78d8a647a6c5090258952cd0ce518f631ccd0e73323269298cd238d647856d644298e3f91f2d2a5369919a19c7b0f6a323e6611f334d9bc26c531bcf62725351abc668630ed6731e662255f870fe27d350f7652c71d999f425a5323d3e2785323ece638b118cc7378668852a47f1ed3647a7cb28ae0ba56a6d3e4f31d3209b23d3e993edaca4912549323e89b3344f9f736334a9c484f5b54b26cbcc64bf8e8b3ada90cb4bf58c941bd2531d62b28c1b1e3a19426d6239b383391f839fd3cb693364ca319c548ce51a3d3e26ccd588a913eca4b55528b4b3dc5c32481304fab5) (k 7 14 0x277370d6ad9cc9d8f69d23cc716a63c6c9b829b1d4546c429465ce66a7cdd4237c31e4a309458b932a18c8a298e4ec5c7d18e4ec9646285230a348d429d07b50c9950cdcde4fc270bdd7d4f8da6ea28a337ccc29982919f4489469094d4868a4ec94a2c5d7e9b091b1e763d9432647b28d370a651b1c9d37d3683)))) (k 8 15 0x142bd4e5312725ac8458b04c937c8ca426482ec857d1329996ac98d9236082ad4257983192c5319289b6fc7437d3914992a426fc8d622d51d37cab649314848560d340c35ec64b15353192a86192a598339099156a12bc55b063258a632524260c6e3b470b590a4a8e9be54939484df2471d6091d37d933b13930642a4992988c18c919929394c519272c10bd8c9592a4b12fe63258ecd48e8a298eb12a53547662272a1c8cc14b6424d573594265431d04ea84a94d92261af4af0c74d98657d0c8eb06326f855a8d9317)) (br 149 (k 5 8 0x24693c651b474146af55848ca3a0a32ab92a3717) (br 97 (k 8 18 0x2871745426d171695fa1e4e96a9134828ab337274aa8bd9696ab144891a480e269204355f96a4bcdc2fc9b99937918ce51aac038da66e4dafa3d1457e26d564ba755227f3727ea1b02b31569b266a1a1e4d8dd33114e4df08952499889be87a2e99a37210a90ca3993aa2d0d1b8884e93620caf2cc9b1373348d1b48c445f8f2bd2355a137475795faa5466f91108b13ab543e226facc889be9b03b9373fa1a466fa0d3319) (k 8 17 0x274889bf3723c4463abf15e56cdf8ec6426c2854b273234db062e2629b87a42066d054f4cc994dc452f8c9bf1b0c6998e690888cc54518226e231d2233791a4e136444e623a56c44a193c8e322229b8a95fc8c88a6aa984c97e54c44a191c659a464b74dd5eab0a295e66c451b456469ca421525a9564c9920955264e9126c48b36371143e3212d2a4b15f956264a92ad6b1146d3900b67b47a7e45a0c652d45aaa49395ec913f8ea6623194866622254c65beb3))))
(br 151
(k 0 0 0x0)
(br 86
(br 95 (br 146 (k 6 14 0xa18ab2874b9991b54b0c4ccd92ee23270e22a92b2ed3b177112f5529c8b350c8f2225ea5aa98ca42252a6ced4928a5593f116082a4f6bb93f11234bd508b32ec3f8e24693ac3588bd2c5b313) (k 8 20 0x2758659976b13043e9025088b96a7b5dc2aea3652c4c3364fe1ec489434b1664fc6cd916abba18a12ca589867f0ac619824f962393666a11b3fa44a1304d99383e96a61a245a66a38a86939e493aa35914298ce4d92a87b276ada36a352cd90b530cf6b32ed5311054ca5871522e1262a9574b1cc97023518774d48d59aa412240d95895dc9f889119a91a91a8488b0626222549f4912d42ae233348d17234bd9393345c89b0491a668ba854a09f55a366243d92650ddc9f599771106927e2291a2ea56691710f5469652d0f46c73c087120c7f14a35cd4999072d66840d0d1b4ce4e1a47f28c9527c4fa668127553116188baa713234bd4d5b3191231a4bd142a549ccd8ca432b)) (k 8 16 0x524bd2925e8792d496a0e862f6372914348d22b0a4a9ca43350b5a8749157614cc2151a55c96524ce626fac4294bd8ca4a5aa42a11254b424e36a6a7243e4a8d1e65250aa417b258c96a58b64938d2558f25a87b2acb5308ab1dc93669255dd8927c16ad43298e452f54215e5aab2c321c7d2a293a444898f7727d326c81a51b618fa52aac3e9e45ea4aa1122b5246b1364fe19a790f2893641ec614953a9ba84419432306927d3a26491364ca63ad4e20993d91e910bb4c9e44cac40c33353cd25e9622acc792932a14d88d91eb52855311))
(br 137 (br 80 (k 8 19 0x1394c52d324c1023546388f71924d7a58c943253323d176096a4cc7d2d636091479571946d312c64b1d0bd304b192c8c1254cd1e48cfc4093c9f28717214c14d82998247a6cc645c7d24413c7f9994592a2e9b3d83db343d9626f0a599d751d4949d10a3d93e7d0fa4ec5d565a54f4951711e3dd15212d5762f4c110a2f49d9fa2e7d24547110fad91325196a464933664a2ac4da364dc54c6cab03f1f66e9d26e8d93a453dccc9999c224529f49b1154999a14a307d389474f03da3a51c64b14ea5a2a4b15598f250439227b8d88c9123b9ec465433da3693a44af4e834c6c9d294ce2a4bd2ed4663ad4328578d89b6395699888bfa869928c88ad431e2258a7298c9646b3) (br 89 (br 111 (k 4 8 0x4e91e4c8915ec44a523246aa4b1) (br 136 (k 8 18 0x6cb0cc92d430d7e55992325320bd44a3a912a56a53c7f0755faa49926c64932893ed248e9461274898e51b249d2f43e93547483388f2cd13655a36a90fad99983287b55aa6ba4b49511d46ce247a4e911e44ea3a8957434a5a8eaa45ea3ad95a95d1649b1924196b771a41443753e8e2a4bdae8d71d1461e4832d6b36509146cbb28d336493a419565a9369f4c8a90e29d0911fcf62ea54b5294892365aaf45f956d911d4b56a2d5522d57a9961c64364b120c58aac96a3ac9998278caa912d93b0254b0e913656a1ac9b46c2559a7b214892c4d961cc48c94b4b48cac294aa458b34d9559194d4639c418f192bf6153e9693a4455b641f652a95a83889abd0cab48e296ac42457a4ea243dad41ecb19493a55aa455b657f25) (k 7 21 0x2f6331d0164a52d46548a64714c63290a3a47496c6547549626cc6c253394c96aa30714c45aa8cd98ca429cd0c90a729e91b98d34474b523652a695e16b19091468a2bd4e53206130c4b5fa1f2958a5a908bf554b5465b32504b4bd36637199486cc6e62a6a72464cd2f5312525ea72b14848cb664b35057a73194c96a16794a725ea5ab117a54c664b23))) (br 136 (k 8 15 0x45cd9286af9b33b16ba916b930fe4ddf42465ab6abb5114b4de661c447555865a8a92f4cd2eec1324fb490c34f88f5594628cab23d4a5a8479333da6cab2ec11a8d520e24eaa5022a4b52f5122acbb28cbbc5d9246cab6c87d0fa4ac5ccd2d57727c3e96b1d60c6463d77366664b62e4ccd95e4b530ca1c5f7e5b57b57d350fc5194c67186999b31b22f439d8b54648bd345553a8ce34549926ccb499a6a61c77521573345c42b0d9b310a35e9291ec8f5a8cd1f51d60896a3a4e865269a4712862ea3a5ea245597729588bb2d4a3062662a1ccd365197729274ab25aaaa93615494b2adb325) (k 7 13 0x17a96c6448b24d908f2633b0fb498ea2a476326cb0498a864ae763b91e0fa9b30d7a4c5432ec8f5884a56151986bd1dd2d8ca422aaafca43ea8698a433b2529a8ea589318ed2582187294d4b1475b3250ee4997a958bd4ad626c8c9304d98c854a325e9632530e2a524c14f4c99092553d332d45ab1624b5f43cbd4b5532948498a4a47ac4c93663b1b)))) (k 8 19 0x24a51c5d1503e92a38b34a52d455a8450a246689193a3a52b241f4f64daa62295a2ab30458d64dd144fca4459373724e4d91d6092726d6eab888a526c4dc75468ac8c247574745b2854960917518a549c9bc7460b3622bb24e17b275b6469aa62504b52825aa954f2b6a7b0649a87272ba2cc284a93da6e6626d3750d27a0a9ecd88826e66a0b3529266a1cc61f1b08eaa4bd12acd054a766639a462872355e8a13aa92f6361a4a52f6520a95e8d2911751d44927409c62211d88aa546c314346d3a46a7a2564b53ca5a569497c92a2e9c9ce3a2568da464e08b52d3a1c52740a5255c4488a8abea5255c94a7c6d86d9))))))))))
(br 113
(br 107
(k 0 0 0x0)
(br 111
(k 7 15 0x186794a9553a8ca41865b2a2b192329292a2553149465618475133b20d5eb527697a6e1624aa5f371562ad3558a632d2a23094b4b6e2b0a6297ad63a2ae222d45de77555fcaa92a5ad1c266972352ab29475ac744b1552d696b5a0e32b90a396ac313eaf20d454c4b98c9199494f90a4e69b542b4d5938912bd4155a9e45448c9cd512a8aae56ad1)
(br 105
(k 8 19 0xb927a2733d1732b608b9ab9451373d88b1492a92509125c9252da988932bd3b929f492a625165664aaab6a349c8afafb475a55532539928aaa7325a4a635d0c14864aa48509464c90a9f183473252b9b93993cd58a0e28ba4e49eb61825f8d25aa84509555897e59c44aacec51abe6ec51219b96ab91171624997eaca97376297349014f22d8ac46108549d6381146c162c963a0bba76b5aab4b4e52b9bb14c92e5258ac6c1f46755ba3947a292bafa9e93c6c9cb044dd9da289ba56909b52745eda28e7d45eab11629492bc959214ce6e4dd7761ebe5f4b926e2f119e93b524af13d5f54b5ce8ec391163b145798e88c9e4a49464a7292b15278ac4c2fc594864ae1166448e23e8839892152c11b794c642a58fa830b2988fa911494468eb1c4d723c8b69d58ad5)
(br 99
(br 112 (k 0 0 0x0) (br 104 (k 6 11 0x1271925a85a9922d6733716b3193cb53d12d469135aa332524e8cb144dd49568ad9389d2e59249d2f3262662a320a7569825bc4d6b15) (br 141 (br 98 (k 7 11 0x8ea1d1315a9b2224fae44ea6626cc12153247442a7c6745890963378ba8447536a091d899e42648b509371a45f1f62e8d15e5c93b47c468c1204894993eaf0938e8d62652e4fae626242b949e2eb516a54a269d95e25d3f19) (k 8 15 0x8b9b72d1e492a226da26c92853509d9ba4a6d913226a136d7244d1a17256cdd315d5554949994e92c4cb0a6229c9b56c44db64c7412530e96ba94697cb4db5689c9378e92f44d5ac150a3211da4a26a12a4a749447d194950e89ae4899b699a4a8b94e4dab5931522a30e2644ca75791345cfa92a324745b8f6890ad1b533476267d6483249f13e57ab47b8a9ad172332110a4c95a554c98a9358ec4d726dad42e62a45d1304d9538949e272512f44d72244b992c55923c93757d5552c5c9494e5278bcb5130c3a494e9ba5e26f7b49e262dc995c91349ec3155092530c2dd2729e4a50c4c3ea5f155a9452d45a93e64a6e3264f2506716c6f2d6e2aa89b29cb964c5632bd)) (br 137 (k 8 17 0xbd232c516a9bc7452e9ab717a5054b56ca0ced6a15ebd2749d97ac545e3325056a3ac52f66e475931136c11fa6cfd4fa59555051f53e7614e6e17b37464c947d464dc9bad4c929b4fb58a692d4947d4f5ac8c9929b5b8a9acaa0828eaab8c6676649373f53e4a61c506e62d70eb7cec4670eb7e2c6496ab7dae5e6dc5418b1536e6e5057a52d5b4ec47d2fb59352a5414be771536d6a2a53516a92c5593392d61fa5e51986242a0a3f4b4dca8b251925ab60c58acdc8ab248aa23194dccc16c471468325e82494c58c93d4d5159b86295a325474d1823f891304af326332518b11a5812d6b4b0c99298b19ad9b727) (k 8 16 0x3251919250a5a8c8a6cb537496622672d23250af57261892ae56a277370c92d57ab2d552d8e8aaa62a1282b546416b2f4e66f1d62c5c0a764ab496af4c54d897ab26b2669dc8572284b561835ad45053f2bcc550a326496b3b15a6482367687486aa32519c58871ad21c084f1ac87b692d2d443b269eb917a8c96ac3276524b9968bd2e4ad6492f5ac763f150c59b97a2f5924b4b527a5aa5b1d27a929725696ac98a864a3ab515d2d63ac5193158c82f64aa2a3a2e62ac9282b524a9e8ce96a59c96772d0c9929258e8c92dd6a2e58b198bc9cdb)))))
(br 138
(br 112
(k 0 0 0x0)
(br 87
(br 104 (k 5 9 0x56cdd2d214c5464ab25e6582de97374ae9e9393729d275193729c97c9e26b5) (k 8 17 0x15fbbaaf4b28ca5cbc60cb48e8a495a62b045aae4bda58a118a5e9729dad65f3714f4dca35ac946093e5549f9d8c561a6ea2c64db0cb28d162b51d3c90246d2532c99315195c861cdca79868ecb4ab14f469025b54b4b54157d51ac89749a6a4756eb52761f5864ad8b196088cad57b1f0b0a8c48a3ab72437555d8225b632b53b92a2206098a5cd2ca59e4a35acac15995ac74b28d6b252c7410972e28ea6a9dad6973703cad49928e56baa5f198d9b72708d4ca4a658234ba5b90249cdc3f87d4951a1ad1b1f5255b92b93ad4ab1065348d08d5aa54cb95c6582465526d80fa9746a6e53a4e4dcfe5bad418d6aa136d5a4e9372851925ec78c12056e11ac1284814b8508f54163e6e46c8dcae4eb56292b1372352a9296e20e4e53ad57b13))
(br 84
(k 7 14 0xfa952e493a8a9da2e4ee2625cab61cac89a4e61a2e670c55f9569b8ab619373917224e262e41f4a72d997135f82fe267d26d1750986ad1174d96d8f823942a717a6189b24db12a25d3749d8a11ac98c8fab097a5092d23493af4ad4889f142ad2f58612a2550b1b14e4b926ad0ea488c5a4d5acb5c9b6b5)
(br 81 (k 8 19 0x9bc7c9ba7aa4a4aa198b17344539a25b83a922aea649fd0456a9c5ba329fcccd19b94129cd15d5335ad39b385692a68a849baf6be4ed1b0773397892ab450a54bd24a4f8fc4c32c9326e97af6265062e459a34510e22c7d494d14648d14295489633a9134953329c4dc5cd15689fc945692a99a4b1f45c92c4d9217b2545cd126668a4b1395c9cdb15a9697a2f52725f1b9989d2f4bf25532575165389d8e64d96f373252d8b9b71d05562ec56095a2f5420b23689e4fb15250fead0bd649064fc64d10592f5825090249da27d1a21f52f5b94e338d115a7d9392c6095a628a1304813e9a26924e3396e49c9e4f893b04fa5f899b6b5) (br 90 (br 109 (k 0 0 0x0) (br 104 (k 3 3 0x13e4be4f13) (br 137 (k 8 15 0x27ccb4ec0ec6b2accb9f865a733f4be6e4fd2f338bd314735b9fc09cddca13bcfcb727f373fd2c5ba9e5852547e964e561536ceb194bb78b7496be4e4cb2d6658735bd2e6e69c8cdfcbea6464a3cbec94b71195f4c94d4b7a692154712314b7bfb2c5b8409cc7d62a6b39232a08cb4e5199a96eafd867e970ce2851e6193eafa3e0c54670ed399d26b734ed65bbcfccbb0f5f0c94698ac3c7d2e1227f17c9fb1e731dc9a9928c98a970ee4bb0c3fa3262afc1ba324b8fe9f9b8958ce4893e648569bc642fc675c97a8d538932f4c52b4670c148a5c318ee5e9cd6f1b2c2c6963929638d862973495948daf65604ba59ccb91231b64a5f27) (br 141 (k 8 16 0x9ca842dc8daab04ad3145052a3e9429289517f2546582b189556a5e28425692c10c64aab63a149105794652a97c9d9291039324814b863234659fc48a2cb3378aba4e9fa5cb3af893a6f3f0ad2652e339972b2ae8f9dc6089360c6365a2c9f26eb3a58932cc569169f9794e077a18736851d46a4c81286a8d649ba568fcd48ea57274657eb911d2b58a4657a45c8ba6e7f4d452e56b1a3a56c9c56656aa93f192568eb152a12a7f0671dccb264feb94d519077408ad50b157ec3) (k 7 15 0x1439f9434acc662ae4286aa628cb4bd215ca77330734b94fa585651a972b34bb1897d8e6652c5c8e6bfa7253e9697122508635ccce3a26618a9aa32976595a92a8697ae44952f50d72919dc7c32d252b58a24a6595ac59f8c557e669aa324fc90a6ec54ce2ec3090ae4c508e62a32c1172abd845663a959591cd5a64d0e3e2fd2114bb1ae264c7e4a23e12b1f6497a915b892ac3414b65f27))))) (br 104 (k 3 4 0xab1432746d19) (k 8 19 0x1335692b244ad5c855a5b338e84ec64ab61a5c95855cce3a61a2c3b84da449d25a8c97e46cacc507d29d7ead36d721925fd3ca7296c1cdc62a572f4ccdb8e84aa840f35995c65871b0950c6a630e5652d9358d7b9f82dd574ba547623a5ca548d3148a25b2b2b44a95ac9408c3279191f57a0fa6193662a84b92ad16464e629645986538fa5ca4a1fd432d50492c644a94e56a4ac927e2e4c529d16a2a76bf4be366dc9c648b72acbf1b71927e9bd2cfe2826492b326326dcfc4ecb79fd7ca483f6aee665a726d8c32de973724248c7c64a822dd5f9ba33334b89acdcb729c62899cdd5a972345696e53afc4be571924a56b24db8d96326ead25e8db248c91957e923397b2b36e4f1317b999554dcab16f2d097568aaa6f438d96ebf5c85fc6c9eccc9eb252d8e8a12ad86585254f4c924a2af2b9ecb64f17)))))))
(br 147 (k 7 15 0x314bda0c9462c64888c95ec4d1f2333d08fafb3989cd51d10aa18bccacc95aa2e688bf16a64c4c45a7e2bda595993193464a465173442d4c98ca2e68c957a257192e4d10915c4c95aa9e9c9a325a282b34995ad5113466a2569cc4cd126f2546545628ad2e4c545e3b1b13d90b54db) (br 150 (k 7 13 0x125618ad5cc5c5693a8cb851d444509635c963618a5a5eafa2b54db1c263d2b293174948eb6cd11a2c312e45e4ae1568b928e95b0d3b3245c95ae145cd136d6a186a28c3959931945cd15e945495192335929e9dd2dab1b) (br 141 (k 8 21 0x8fa8eb192f95a7223e9751ca756993133440fe319f6264858670972369a26d8d136cbf09745e425f962e13255a44c58a42e1344db3250a2e4d122e68ab4c936d1a485393246d2345a89370a2e68ab4db4a847e268b9a2b54ec944ac8ca8725384ea9c91945ce148992689b74512564a6e2846312a56a3497a6e7f2dd6a1938b4dcd7a853a142a496a56cdc2e495606864d96f554962e2e45fab62208fa4ac2b51f52515ead709b71d095a5cb7899a24ee3224258ab5c221d7e26e26f7b15f3faaac65b93fa3a725652f95c4c56a6c8991ab68eab99a93313f4ad2e5b83d63e6eb52fc4d97f1717f112ca97a9257b863a3845a89721e265c9c27522270c74d1a2b1456a9245d421f56a2328b9a2b50eab2b264abd1558c9c238522d5) (k 7 15 0x5fb14c32f51928e26b4726b3b4dc2e5339ac7d6a26a4fe8a5cad443afc65c6537628c926662a73374fe3a464af233254757b13226619434664a097575063aa66b96289fcdcb2d563b171254f62e8eb840919ba8246abd42559138cb54db)))))))))
(br 111
(br 112
(br 104 (k 6 12 0x2869fae561575532a68136c22d3a4087350c634797223cae22cce55ddc47d2f55856ae48143888a74813bd9c90a7a979b610353247610b525502b936d0e54d6124697a74813bd5cd5) (br 109 (k 7 21 0x2aec5a929d92658f06a9a5b3752c9b9974f2774717b4b56352e6f43286539672f25a398ca4b51d4792d4c5031328697aeaa2ca4ab929979632be6f250ad334a95b92f4a4a92ad9226d135892a44d970f0b34a93232d9311364d3) (br 108 (k 6 11 0x2c459cbc65962648b12b56620d395cc8c988ad2e63f2925e9da822b6530f1539aa8297c4c43d3927d7264c44d5) (br 144 (k 7 16 0xb94b457eee5393da796eb39725b583245653266f3b5345caa696c8c9bd044ed1e2b66e558ab23d1225a65aa22b6cb55614abaca65de57255d2d29f5163465de4d4a9f33988af4b551594b5a496d2d489526531d27627f35a9a9b1f11d5552a13e9ca54a51794a69eb55ca7b1126e4791640a52d3) (br 159 (k 7 15 0x2cd3d27a66ccc5253d326225853d9aa8227311133bbced4198c4c4f66626a59ae55389cbc5c92f5044cec2adcd453a6eb389cb459ca45c97161d672e6764eea697a832515259a232309512aadd4e6aa68931ce462e5534dd235985caa49cacab388c7cd3) (br 154 (br 74 (k 6 13 0x14928ebca5e9ba671d1729bc9523155526a63d962545395263b1f0a4d455ba9856afb1f4eccb5c8a8a931f9bc4cc29795449da4a624beab114f4d5) (k 8 22 0x2c47921e874bd494c53d4a52515a9284e8fe3cb2d731304be266510e5294c9b5cc44d33543c99a4f5374c55d2b6264f4cd889a66aacc9ba5ea4a62948b992a7a32c9b2ecb98989b889a644cb919b1134d666a93c97a6694a7a2e4a74dc8f4f6262e53d1d4a72bc85889a64dcb94452934d666a96496a52928ad26e1e1373e94ab9889a66a8792ba56c4d1134cd55998c89a222e5666a8aca7c853569269a7a14a655064a6d1a623a6aacccb98896a528e9a69f569374a64a7719a3c9134bd494c44395f254a479173114f9aa69a04879a66a8d3355668b0b98ea5ea4a629490f928b98fa469e84cd1f56ca74e91f614c5494f49ea9298cdc2d90a65ae5258984ea52b9889aaa9)) (k 8 17 0x33487143a39932f1126692a6592f52d730f23a49a671f23e9b89599927110ce2e4954e94196c4cd514b9b9635b8a5a26b7abe97adc5b8ef5716e49a47378e9a627daa0bb88cbd414b42ee22a9a771f4a52519a9ba2697866aa355494b598ae71d34cd5a48498ce5bc7497a664763ea0a5289d24d3246d5bd9334b49eac31f4945bc4cd307716d6e48eae69d4cd5b88a0c4c5bc7497a52255374be3a53c9d898894b529495024cd2db99a749356ce12fa4c75254a52322711292d3356bab3)))))))
(br 104
(br 109 (k 2 2 0x2bd0f) (br 106 (k 4 5 0x8d2d42be4617641ae65aab) (br 137 (k 8 15 0x2b49f244a716e4094e63b242389f28d9211aaf9dc6f91aec4f96e2e49d31cee2dca751ad439a465a9ac648bb5a87721d4b325727b1922bc5ba2e328aea3a9ade28651b242448e2c90e8d48ca74e88d444c948d728309d2e447d2745d764f94e8d96853a04b90a7c38662bca7b9a759229e46cb2a64e88101f16c831ed154295a48ae453a759229c29c4fc392529d6db9a2ac96384eb243254eb6b1e9618abca87530d6bca3459cc564a629d054d9d4364b1e829b) (br 152 (k 7 13 0x1274bca72dc1377d1453a2d8ca50ccb378cbb78a750cbb47cd913e5d8decb5c91f56d7348d433646f63c3c26acb47e4e1371f20d6e2229b6389d244b953aac5390647a8657893a3cab29d962ce63a4e8f0a71f17293b2d7649d46b5) (k 8 19 0xb92b65c9569b2bc5593328d4f3b47499a46579732829aa6690d9d8b9392113a57d052d9db2c32d4948ec2a5a7ea9b1654d2f52c879cc9aaa69fa9697c8cd95c94b13f54d4b8ec8c9cc3d0e43cc92b32352d3f4bd2211d9693564a1e631564d539879cca34d8b524251b2428cb155a5f23578a4cb4a4a730f52c55672a5dcc4755987a9690d4e4e1872ad4b6496a54e1ea311d2e739879ce771f17249d1d2a635abc1ccd6b9649538f8a99b32549e474f2962c445956659b3595c8879b31d438a745c2d63a8762c4b1577710f48b32c5d8e3e21f1d47d6923eb7d2cab5052d4d91d1931f2ad414b497a3f2357851a5ec915eb52829ccb4aac7cc3c3cd99d8b9abea0a972523f23a7d0ca589ca93594d5722ad4b21e64a42a585a992aad4d4348eb2b98f89dc7d5e56ccb0c762d4639ae71f93848d929aa3ea5ae69f3d)))))
(br 106
(k 7 18 0x8b95319484b1232d3246d921e4d4a92f51723a59c851991827a5d9189f2121cb15d891a5aa8a32489e53121cada3291c85862468ec8549466264d51748cab2ed6356c55d2c8bc4da64a51d48db2b90bd8c912103172f48ec842f6468ca1e20c57aae6b315c846572ab589236ca5411d599e4838c82153e8eacd5645d132cda69b0b924ca912155ac6464d88326e2669a9c2cc89c5da6c5)
(br 109
(br 108 (k 5 8 0x50c648c96396e40a9c334a553aac8f19298a1e4c556cb) (br 135 (k 7 18 0x830ad44506cd049946b992f3b0853cb344eec6b9cc58a69a6c1e473515364194a2824eec6a5ac2a9956949e410337b1a52552a69d99c515299daa6339578712688957756691769acc465315994d2c49baa74162a6b132764a66289b2c6287d5e44de76c54d9a64bd3b62d6726ec58993b44d96c9) (k 8 17 0x97136ab28a948792528ea4c5b44556b30b12de6e4798e2c458c655a4188f469671334c4987d12657d0d364ec9b4dd1e41857a5a888cb371528f2044fe6a88b1c968a7a3d3750e4209f1c94e27cb5219a9354dd19a088f1ccc754ca193b3e91f37047cb53bb3a874f8e96750c8f8bab440840a2f4326e8ba3d5a9b8983ecec50e8a94abc5591ea5a531d1532c4e629c7925d1e2832d40c4d96c9136359062b519234a190650d5e4b98e4dca4a5a88b1c81538c7204ad4db26260b649aac8359cbc26e769493b8e8cb4b90653cad26c2d8e6c9cb41d481505524c8cb4f95a5b82dcfd2d5891d0a949a5b3731cf3191118c8a54765a8389851cec9da944084da5d174851e9b84ba3d2f4dcf225ead2c4e621c9b2649726e9f2c50b13649a6c5)))
(br 98
(br 137 (br 105 (k 4 6 0x17b2f27d231664f8bd328bd325731726f21) (br 100 (k 8 22 0x475595354113f3b4bc12ecb52d3e32d4b8eab25169a516822e5872de7632d7b4ec7391a5f3f04fc467e97dc45e84fcfe236717a32c7391a5f5327e1969d8e73f91a04479024e865cfe6eb3aa6a91199b8815caa614ca98ec844f85f1bc8f4989f24d5b29865a3c9727caf11f452d81c4a92153e408de4989f57b2cc61944996eada048f13e4bae4d7170d63da424fa0c1cd7a2f4ad4e93b48d1e2473f9b91d4bea6195530315e912328f22b49752a3c9d13e4eabe2e13e8f17a8ccde4224c7926e9121d52a314e5790a45c2462ea2a228f27a97cdc88a75522a69baa42444f19541b8c5d029b) (br 135 (k 4 6 0x51432e3ab90bd47692aec645ca8aa9a8323) (k 8 15 0x31c8115f370554ea26e3a4fcdcc75484dcfd512bd231112d8888ec85174d986b112d8894a4b63a474914d91d27d86b90974c854a44af5e9721727931d622764db1cbd15eb330ccb13731e6248a4e3a2728ecfc4dad66309d4d9465ed9c5ca8a9bace9f172a2a6f1731e222e4c709b9ccde5f190cb4ee6e4e8c35c98e8e8589528f27ea71175e8fa399ac35a4cc311113eb99fa422a4b98baa6cb4bc8c9b98e31ccb8e91d274c78c827cb34883499b3f4b553371668bdf44fa7416366a4d52c78892f13e27d6614e8ba42b348c44598d31d11128a7234902cb5c8a911f1728cc331d62b511d254c74991d5ea5a9793f9189bacc204898ca5a91af44089b4e91f1731e2248c9b98f1154e4207b8893e1bd87194dc2324a94e7b27c4fb0e22b50c3a58c335c8c2cd6a91a332f11948d671d063c451d8ca6d7283)))) (br 143 (k 8 15 0x11d4bc8ea5eb523a88a0d0f14b2c61ea98912322baa4b92c63a4a8b159a4225258ae4a51734b0b16496b3b1524a9631d8b8519633314658af4254a35aa1eb316b172672188b2c588834ce2245ca5c752f2522c55b5de2e2a4b18eb2c4e6228ea5f331299f96a599452e4b58bcec5cc863250c8ecce5a525674a4b354e1ec30976591d2c52f5e83ba7ebd618619065acfd662c422c6f2cc9758ae4cd2525c8754b96a4a51941b0e2e4651725cb520c93638cb19731326a72325e918914c4b128e97a465de77535e897af511a485c8ee58d674b0b35cac69b07726cb39b8598da9b5cced238b8a3ca52f25f5b25297d4e42d3) (k 8 15 0x4eccd516921728ea6e7923ab520e2f191498c851b24b14a521035a8d933b0a35496226c793245aac64e244952c63a23a951e53d484999663cac5722cd4549d1d16651ced5f198bb2c2bc20d458cacc2c5729d8b1163270954f8c91bd62b98cb2e2f230cb5e89dc6566a98b94844c91e9492251d234a56217a914757226c3aa3acb4b8cb59cb3878b14749d2228eae48eca56a28abd24711474516962c9369941c662ec302bcdcb948e2ed325297a4669a76a498f31)))
(br 101 (br 108 (k 6 13 0x246ab13191a5d55058ae54f4c4c3476464d6ab1f0aaae6b28f929446628ec3c92858c755ac928a445295c8b92b52998856972872c63b1923a45d1164a1f13) (br 100 (br 137 (k 8 16 0xa0a32bd27a8caa48caa656973212a228a5a94aad14a5aae67229691152b12935192925525519e84f9629eae45c971556a21289a9e962ad0d247b0e89908a9c954926f3da08af28a5cd545e96a2d4974ea3ca5971a8a7b431625497b798cc5c504bca7a8fa4693a66538b921d98b927452e2f6f5f6e21ea8b3506d8cb0a28a8fc5d41a481ea8a9f9a8891c4ad097308e248ae4b2c657a2e439ab6422b51954c7413d3ed14650cb492953e172514974ea7e6a90848c64514912252e52ae57a23c9d4655311) (k 7 14 0x8ea47252f45c8d628c471646b484aa15ea328b3d484ca0ba9b2bcea2e56a094a32b12a721a1ae450e428a95b9ec9c94aa71d1625e921a991556d3da192626ca5474af51cec11655ae4a32f858ae4a357939506772392c5c1624eaee4dae4bb172af0b15ca0448d7754d722e5033b4762e1298ba227d475192b552222a5087308e256a3288c749112e90a3256ae57b1f)) (k 8 15 0x98ad49bc7c89c5d2343caea7e918c38bb065549d516271911922d1e408ad232889949d6192552aa413b47643374a62e9391f4dd2191a224b66216637a3e5492e194f34b09d8ba4e91a54871278bc8632454ad2424855a48a3a9883ca5a9f474918895523b3913f114c64645d11476329723a26e8ba4f399189f22ead476328d8991f12b192471387ae412245a87175ca3e2466ea0a5251c5c89d89c8d29246b2a2a949e44891d23cad5c92a1d4f3174863244c8d253191729385f618f31787811e408f63fa7632928ee4ab0c22e8f8c8fe22e8f44a4444a4a949232751d4a5218ca1d6ab1))) (br 92 (br 143 (k 7 14 0x9b34c9192e8791769af4bb1392a2b0a3ac722e9ac453645d234082c53641c5e423d97a14b1769b24d90b345e46a4a422ed21649864752f4a44895a87ced1523a888b345677330d69fa2e4757145d67235e94569858c75b319) (k 8 19 0x52d071753c879334ecad837a6ead9ec4b99c5d7ab30838baecd3121618bd5997669c8c272b588a3a589234691d444b18ca1e4442de3a88c6442c3d3645da64bd23444112469ac534f91f172041ad114f9321ac8147b1c9695e4094b210851546b23d2211c5910a469ac38a428899488a9d156388d334a54453e4b5394644890a5d91f1740a6c222c74d8d64093e830ddcbd2126d3e7b0775de2e97b4d926189f22297a3a8ac648ca342333f57d1716e9645d27359179dc8c2dca7358b64548ba4697a0d1d23a651be322734b56d3b524a5a768b93e8ec648c8b27b46acc2995a4ec9193b48d133159a330f3244870e8796e9b95b4ec5bace5e88852ce4c92b62ed35ec4c2349729e83222ab538b12ad66167294768624b1d11d5992e41c3e26d9)) (k 7 15 0xaf30c915ec6417a63a2a3aaca969e632908ad494cd0792757ab2a5b1946ac41451d632bd275225295258c445145851f56a628ccdc8f5e8bd58b4c21a3a8c88131e2212257cdc9b8892551948c45255ead431c838e89daceb1a3ea1b1d2f20c815861ed9))))))))
(br 112
(br 108
(k 8 16 0x4ac44556269e93e97838a743b46e42ad12f56a3625e49a2e9d13e97ab622b911756a7a5d5214f623292845c95d6354d4f62254c9327d651434b94ea38ec4fa7f1756c64d336c5354f5451f45c29d565dcbd5a4bd660bb8bab54d15a95cf5498d89e9f45992b2d67a9510f45cf6c489dbb93d349454f65ead888a0947a9cd5450ab5148fba94721c4929e7e255554d53b4d16a528ab30d2a479454d55b1126a8f93547eee16335444afa9aa2ab68f1b8c8254a521556a2ab5b6cd13a4f9925c89d284b927d8627c952e4a53251611ea1295762e53d4651322e9ca9f1b14f231728cc85962724aa7b2b2365cc8cb6aab21608b988b5c2573d515664f491d555a5c89eccd4d46c2ccc12d6aa56c8e322b4b92aa58a7b19949a6d5)
(br 105
(br 109 (k 0 0 0x0) (br 106 (k 5 9 0x93539325891e4dc943b95a4ae3e88acc449664bd5aa9) (br 102 (k 7 15 0x4948928426f2546d1e51d5a0f254a3c8746d6e49622b39534dc92c6ebab30929431b54a9e136a94652f53d134ed1e2b75715a50ad50f15a4487b50ace6f3511b568892b51e29d6e1944bcbf9294a5aa3d532b14946d661533d888889529dcf555958a4c6d539aa0446e5ea79521133d25e9ac95555266e2b54955503211474851f26a2d55290cbc18d4f9591d325536f47911485028b) (k 8 15 0xa08bf1629f17e97a36a992caca2a32446aa27aadcdd5716f2f1374f93d645452255247c451b92c849690e3c82c8595988f46d532595895cbd11a493d0b32c48f9ba5e1673788c947146642b52a64f93759a5e2365ba9e97cf44fa434d27b1911e5b9f44bd52599474854f4dd2f2bd3ead5a8a293994929c2ab4a2c65499688d9f52d554899625552b96902ad42cd48c84de6a9f5087d11e94a855223c50c4566908b127a63d419592b9797ea9222a6a5e4dc88db55554c845b9355897e4be42b356c743e966388b3508478bf4fcac4fc842dd0e2532f14747a7c8d5f962b304b9957e25d36a9928b14851317e4dd2947ca146d62b32055aa5))))
(br 135
(br 109
(k 6 13 0x1514e458d2f4ed3756cb4282b9d15755453910e9bcb49156a4c98a329687314c671c4ab4de4a8b856d4d139783992640ab4af45cf612e49ab4c52bcab888409564da0c6344d6ecd)
(br 142
(br 104 (k 4 7 0x223551d48d15a88932953142e4ab4de22b5) (br 144 (k 8 18 0x54af28930a65d2412b3160a6c651827109526d82b912a94aa2b285c95694a4cb4c46aa24cb2b26622a75509ac0a8a0a99bde4995a4b9516aa556a75b145aad452957ab426d724a46a5694a6aa556f25553598aa46d56aec116b7445124f8a8d0d533b9434449f4d95a093449365fa54a494352eaa8b0b926c8549a7d82c516d315312ca62aaabca53c12264a6aa62955a75692911b49a6a888eda71557eb5292628990c689cc549099a1a9a97983554a895369651822b4c15bd2da1d544ad2552cd) (br 139 (k 8 14 0x254b1253394b45b9e42452a978ba96ab44a84992b1b15c97ae58ac111b4bccb2dd2a588953693e50d1b5d52f2c5829d01ae96ad578f22de5e5897ea911b3295a8c8ad1dc94c652a26e94a56ce52d673c9512dcc9978b75886310a569ccc324d7eb516e2c4794e8b12fd5abb065498a6399432369315a5a95e7330d2a1ccc32c89ca5e9d1cc9c8a12ee931b31895284ad464da16555662a4a746515a4c9cd52cd) (k 8 19 0x44543b19113caeaab5143ccdca1a72979420f3193154988a7456a6299c6cd51263992e53986264ee54531568a8ae57e54c4ed14b98cad4a284d554791d84d1e555a9943614eeaf24ac0b2eaa8f2a5a5e5891121cb726489a8aa5a5e5fab57605fd85798992a4e64a98c6d37514a88c23a9762b526b92ad6a09db0ab55549456a3692a2492956a1668cd6a860a52952ec555824cc4c31ab72f2c4265113052a44942cd0ce8d91b2ee2246cbb2ad6e4cad692a90b946d315a93a6a88d9511d6225b932b5355528b16a65858a7448d54792ce97a965f90a25ec944d392e5555689cc4c794c8bf1e6366aad42e449ab4995a93a6aaa66a2a458b2c5490ab55d9829f))))
(br 144
(br 102 (br 84 (k 6 10 0x735fa5492a3e889329b1256096e890a096b7928288e4531a2aaa44cd4aab1f4c66a226a9d958d2264aad) (k 8 21 0x25a26ecb5360d6350c2af424e95a989855a58a28aa4b2a9d0b2c5b69194c72e214932bd6dc6919c191b5052fbc94d5ac62856e0c46636a6d4cc33168b414463e27264911a4d141cd32c28b2c54c6ca29b876f56346d11ae92f2de97d3517aa96518abcade13264c6d6f4decb4111262acb4d4bca2993119288da4b531193163692a734115a4ca22c308dacf972fd324dd452b31b449316493b659aa5413475388b2262227255544ac6af2268933aa648521ca52f2910ea428d264a755a0ce4ea6469418ad44897ab54d47d1129298cec6189932489b2cd52a20d1311ac89c4652ca95159b2d54aaa5b49064cd511b2c945b95e891129da222266b790c39aa2246c7d36265392caadb06a1cbc9307320d134d95c5688325c9d26cab4c912c32358a81)) (br 98 (k 8 15 0x853f4944ed359691a9905fcd50a7129aaea5a49adc96c44889924991121502368ee30e2ead3441dc8196a9a9a89b2252b929832b74330d19658894ace224a6d4b62226b5358c41d354324c49a872d5b89721c4ee3294a0424d031710e77569a2af15a5ba22969a230c65d747312a224493253e40a1495876228da32d3f4b287394b4d157a74b6a5e88911a695a214a590a9cd349717420d024a517498de52a3450f0a8ca56a59539c90a9d09f4b90a9cab68a54c14d4dd1577a9a765c6c6a1dbd1312689edc8b8932151340e4c24cab4453e1e50224da545a5e5ac1) (br 146 (k 8 17 0x2c6868fb2cd7a5a438a99cc6515147cc2b935e2ec6c544ba554a87346cee07b3990649985021dd2d4295122522ad0854b49a3a9621a4892e48895754e2e97dbc53a6e8b93e89d2c4aa5c8bce55ac10ca5c86d1049357d13568a9b4665b061ec9ba194147d6554d35445264d4815151b61ab55ea9113264832dcca3891224d13658892c51f5c89b2e4ba1cc932a634b1265aca61857d4d4330e5e54e9a8f96547e6a30e2281282a887a9698230d358d89344cca5faa55a32cb922445c931752f54a9a30cb2c5d4d40ab51abb15a5fb2e4b7061595697eced5d2d526a216ead464bfb296212d5697f5350c569565cb0e5e54e9a1794c99254ab495af2b92fe225359d575110a9987791d55aa8a9a58c7c46cab193534655a5fd966ab5) (k 8 17 0x129aab0689825385a6965a91c63e4e555bcaa2a1ab447d5550d5abf0a6d64c92a55a5fcc44a4499531f568ad1b57eb90934ecaf5694e17f1b2de3f19060a22bf4ad195c9a20c14f95562552409644a4b2248d2b4953a90c14093e54a24d49139d09496469225024f93525355549892a56a225839113e08329408922c9124a5696a4a2d55538516a6094a2bcb530502304b527cda286af54ae42be761655daba812a6a1abe6a5be2f1927e9da9b3116a52b455b2d))))
(br 146 (k 8 21 0x9692f95b0420582aeab4d52521832995ad42bc6d5349ccacd560846ebaa2a9a9ccad6a95056afcb16097615a713256b170ab95728517569175bd744c96555ca156a2f755a977350a12bcd59a96f8bb34464bf20c4d08194952b7a85452aca88ea5490a2eae6ba10f5d36895a1cbf96895d2cbf13f35a689797eb525cc112943a5e1834b2b72f9f97ea916a548a9244b525f5d57a5a6097f170a597e20b229f5a9764bcbf17e97d75533556826e64a533514b5ccad17568face895a6a8b92b45cd32915994c64c95bc9596fa884a54652b9ae855992369735dbaad45456aa4d142bb295456aa91511732b45d5ac14a8b53045faa4955288ba9a56ad54517f2d17e4aa928bb058a305aa5bcd5514648a3e34c5a2c5c508ab4deca6aaa59b11) (br 106 (k 4 5 0xa9334c1296444772859b19) (br 102 (k 8 14 0x11b4dc4e4c95263630d77be8794e86495b31315499bcd432662c2a7262a93451491e6369ba8e2b465254a12caa3a6cbf614c51a53257f49a2c5c4e9568da22b7aba99973132c32365bd4c97aa625c5fade373323e9da2246d3254d2f5bd1e6a13a39a2261a87458bc6456942629458ccb40f661a5f3f6157157662644591696a6ca8fcc66a516c228aaea569227eb3a2e9a8727b508b09614e8b55752b98ab44ea865aa9) (k 8 17 0x5754d5b89cc7c26d955a2b54d4ca542bc41a849cc7d5a272ad5349d4ca7c5b973172ba2baa8ddc4ab0c50d944a9e6ce4c4a297319a583a8c327ea2b95151b5957e514a8ab45dec28da62a2d765f110ad2cb5d8d9814e54523225519aaa629ba934b644a5dd46192699afe232912b556b29797e2fcb9989314acbb16a54afc5dcd5172c29a97356e2f2f5684fad5a217268ad54a345311173465ead4e8c11328894e3029ccd55a608b14ee56b51822a6619629d5ac5c5ab46332d0952b45694d2652ab59a89d01c4fa1e8da9f4bcad5a89522d3b3588897adcad16a4ec46564bcad2d42d4d62d52a5fc462e688b532d170852bd0e35a2e5fc4458cacd19692b4bc88cb42c56396c5d82c5)))))))
(br 104
(k 0 0 0x0)
(br 102
(br 141
(br 140 (k 8 14 0x30cb72a661d1c7527e8f9873916e5ab2488a3e49ab4af35429ea3d1525a08b72ee5898747162a3987579aa5f2b13d536aea48a9987454f499aa658987358f8c55169e23eabcd52d97a4721222af84acf65e8f857a552525a92dc456d2556a22bb0e22f8671cd2aada4ac94aeae494ad25eabade8f99c88aa7b72239b25e9ab248f92ab7a4b2bbb8c34bc9ca3e9689347d2d4446e55d2547cabd2553c4ade8f1428992a4be228fa5aada38774b51127a9aa231f07744ccf2f0873390c4593c2c4ad9a9755143bb69474d6b62952d4d545a4a4a5b5b9491d5aab3) (br 136 (br 98 (k 5 9 0x1174b5211434923a45d424d54d4756a2d65b3922e4e566490b3a4a7e8b9a48b8a5458b52852a99) (br 86 (k 7 12 0x28aa9142a6a5b3925aaed6490a2e595452d4a14b6724d55d4852b45c9fa2e4dd5751d1739a55920b2b30f62bd86a9accf44c8d29c93764b224d54db6de44b5458ba7e9acc44ad9225a1d732648d7354ad5361) (br 80 (k 7 10 0x4bd770bf4592e57ada98a54a893abc8691ec9312a9ab0d239ea5b1713a1ed5d4ad359e959b68c9566c22ec618dd1d0d23da3bbd192a8a7a8ee2692b316a11d44e7ab527b350ce95272a2a3a64d944aa74f6a9) (k 8 19 0x23d4a4993ab322e17e752d42fe7a47cd5522d4a92743aa9a5aa6b49599f4baaa222ec951c91c4951576b29c89125e8eee490a573928e8ba438925759389895448225632a3b7d27e3194a4dd173985f9cc9e545655ccbf33b249594d5fad69223a2af3f45eeb3d1759edf49ed9464a42a8932a4cd54d27a908a4b266ba513d59ad7521925ad255d2932b45f3a15726e7b9e97e4db244855d9ea6b2b2931dc8865324796444112f475515959349122b513d5959295a3a0b33d185223a886298871449e2ae5a9273d4ac651179eaa27b3395e24259105495bacf0a0b1d5cb5485332bd66484b525d335fcf4a4c7495a929ad36f26255912bbece432d26da3244e566b54cc64d166295)))) (br 146 (k 7 16 0x27f775bd5f55c5dadc61ac6a198a2bd67372e20ee9b2cd76194b52b3651532d56949506722bd931723f4d141b881255b41c68ad5e4a915e54d06c65d9179c91f2bd93352ca4acb32a4b5a49390c549942a495eb50b55099fa4a45458b9352cd2b292cca8abaabab285b9934161ef25bd65b893d4d4549934166ea223cbb6b66317ab8a92cca1aae99caebe45d2b9b850d25312d5ab1d) (br 150 (k 6 8 0x52459cd52b0b3a4a72b0a628b1379aa9e95a62a4aa42969214b4959a7a1671d4ad8a4c5132a42ca63594f55b21) (k 8 15 0xc9099bcab264ab4c54e447d529c93962d044c965388a55698a5953932464d25578bcf43254154e7b5d0c556d39a4b0227f499ec8c3252a52512568ad62cbc5aa92177a546992314c94f4ab98b49a089fa7b4991d342cb79564a2ab854ab56a47caf6489c96a2a68263722adb68a915ea6b267a2d4353872dd418fa2f3962cd42a52624e6214733a4c0ceb3499a52a2550a254b357898c5c6aaa55d4d498a6f2b509512f22bd93214e444d524c89564a7331568b54d4d5065a290a9a9aa890d55592e549365a94d355662cd5e95095594b58ba6a44d664e552605aaa1a4864a7224caf16aa154cd42dd674914954caca4a569aa7a98a2ec22a29c98118e931711753d47a4a6f2b1399a9795265690a540b689d256e4e51356acd8b1d)))))
(br 106 (k 0 0 0x0) (br 153 (k 7 15 0x4bd5aa91452cb312d52556a8e275379584dd52acab52b574b75982a55b61514c59ac448f83da5eab88a3a27ea4c451dbe864b4a324b32a56a5954a265795664aa493d6293d3165a4b63b119baa721097a2692ab4b7598ab125a98ae3296e8b24a96dbd7d2cc9aa764319) (br 144 (br 137 (k 6 9 0x92925a9c5c88cdc27317a9911b793954e6e45c6359d43a7856ce4c150ca9adf25273119fa5c9284ca72ad22502204da22f532ad7e44566bb) (br 140 (k 7 14 0x4ea5caf0934b51f5696dbd97ebb3076f041aecb73b8b61955e54e3e0a1dbe5e49a3f4b4fcaf53873274ab1ed2f494b7628ab5fa2c2aea6a6b3d1a67e4e52f8f8774b88fade20cce38932730694bd4d2253556a74ab57a548f9768b88f2ae5e1173f2ecaf9296eb3) (br 142 (k 6 11 0x18a9718a10a92af2eca4a7a62b222fa49a6a26c935bd5c5698b394bd2e15b433052f4e55e272ad2cd7717) (k 8 17 0x2ae96a444a99c49ab4495822b5354ece4a1839d157dab9876328a9eaa6514d0ad7534dca4b264a30c56accc9979494f6865251f26f254d6733f27e52e4a5565e49545316724f49fadf256492f18b394ba2c1cc81608a2c956b4dcb72742d56661cbc55e8a9baa7435693d15a62d149ecdc51535555415693246a767222420526ad126b364abc389322da9ba4b3956437a655a16e34a05122b51e1532d6724cab4892c838c94b72242bab4c62241964aad36897a2439a87254582053652933252b57e136349272506992ab456ce566bb09d9e8834b841cf55e16aa7ce4c906b64d167e2ac9d5169a9a92b09eb233fa2a6e57b264a186b1cf57948c92a5a5ac372967a1c68a1c5794eabc5aad2aca4a4c88f2754554a5d5a0b54b5024a916994e58a1322ca4a59ab57711)))) (k 7 13 0x315554c4a12b5394bc549172a55d27252cae7a45d2b9884c934a727a988b3372cc4ba3a4dca75143994f3557aa55a26f17272b362c441314c942a92ce7e4f5312cd1d5dc4c26f174c8992bd532527ec1a3e2747344cc3052ab32f2dd25d29552953b530b7494c3a4a6b458b8b751447c9511111479134d55b3f11356a8a92a22bb14556abd6719044d529ca32ad2dd2e459111522a68a9ca32ad2dd5edb)))))
(br 109
(k 0 0 0x0)
(br 96 (br 144 (br 107 (k 7 16 0x12d2aa8ca249f92e39a6e8db14aba5a9d2c4319065f4c915aaea5b59a992b4dd2661d944be86619555b6c691e84a9986495118ba8630e5e2326350cc38da47971314965a8891757d4f46d2fb2e344bd964dd4fab94d88849abcbb25d1bb2e0c2bc97102bb569191b6ba24c49d953b791234b9574585cdb4c54963622d775b13f2eeb26491d4b662aa8795558a325791a64b51) (br 142 (k 7 14 0x14397a46b1a5caa9563cabcbb4cc459524faa6978c9a66a9d3eeeaf845b6ebda5c775dc64cbca9ab825477a7b1498ad4a95bc6c3a93e3b8aaa547957a660ea5be5c7923c9f8d97613a5cab45157256c6d5337137998952d4c58d977130934e8891c44bae4b54f6962e4b58d95e2aa6f24d31324253659e9731b568af4bc2bd73572a6a1ac71b62898ab57717) (br 146 (k 8 19 0x2b22bd332ec975c9922bcbb25cbf4cd52ad0a9224c94cd5a9525a9ea949e95ac514a9e8a52e489968772452d286a990649a5c398ae4aa6e32812204650b8c9128666bd724b482af568af22c972fc57a7a9fcdc96ae58a194b9172bf2c42866f24d112fd521d4bf40ab57717097155a9986af2df3f02fc9b454b5652c55abb8ba562feb2b174b5253f27e4bced7956c32e965de0d4330e5e15a4a9025ccbe671914154e2e25a65c5c2b67e9eced114babe8f8ad47d4d445764fe67131779fabe4feae55d652caac94b6d6753d3166e5b92d2e458d515bd3dab9961deca5665aad2d49c8ad26ec6c58ba9b1b) (k 8 19 0x11b13ea74ac27e9e27d7e4ee3295ae4224bb4cc4a55e99aa457a669f2b2b2cfe224467a98a3e0af2ed3f88afebaa5eabd54516af318b9594a4892e41731757a9a99cc6361032f1024fa5f178cab411b17c688da7f8d48d2b8ca2246c834444a55350d138babe91a233927288dc488cae7a139295119ea7c8ca72b290a815693d48d574bd1144eda55d4b58c9baae97c6d3322e95a5f1944eba157ae93f4e95a50d579ec5c4e5a9515299ec45134ceaa16eaba471b28b1113b4b96f134be9a12f4fa5c4fabd3312f9bc6d1f26e8fa7e8dc4c5fd459da571909eaab3f88a5eab8aba0c9348d6357a371727ec9963ab8b92ab29888a7cbd454ed2b8c88ba7d2b8da2e5ac5)))) (k 7 17 0x9ec5d2b1175698b2d28a6a97e18a4a8ee1bd1d2f55c4a9533725e54adcd5958ad314d504bab4b72bd2a5a9aa62cf47933ec5a9eb18935a98a6aafc629aa378bf5bac52f8bc7450d5e89986888ad1c4952e491b145a92296997258b9aa2bc4d97663222579774330e56d724a28f254f9ae969ab19)) (br 107 (k 5 9 0x2949d142329125b55a2d5795264a5cc5c4bea65b9538b8539086613650a14cb318e68b) (br 142 (k 8 14 0x545391172a59659a25311c41e47d3a890953652c3351c4ca4bc795d521a29210af438cea945d0ab916242a5e2c5164d52f4cc7944d5259a843ea4a1379aa7c1dd8649c5c5b91ea950897cac53d2e4fc853745c69c65495734294288aa572142991263ba3d66b50adb0a92d1e269eaae5f953978abacb3d2fc5ba6ab14be2e27a5fa5ea9959291652b6b2af335b69655149bcd67a1127521535989315aaa6422724e92d59489909d40a26d2447f485524ca73350e29ba26b512b4867b4528a9c9735ac9566ad) (k 8 16 0x4bc5fc5cb317e5c9872b0ea52a8a4d57526a52da599152e08595475214d6489ca436ab2b4a66da2a2a95c8546b24c93a549731753663210ad2fcb98b897a26a14f4bf2e454966ad9a88faae88931164992624cd652996af24d67aad5242ca94db5631959722e4fafcad4ad3196ae642b524295a221424ba7d2110eabace6a5b8b356c642d5664fa5a2dd370939b859aa757234bf54ab42a55b3f196389325b9515bd3d1525ca7b2d12eaf15ecb25b6556c5d4d09966539beb220bf4e5665b57d2fc8954956ad4f6828c9933523e2b4b92fe2ea6ad64325))))))))))
(k 0 0 0x0)))))))))

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1.H2 := by
  intro c p hlo hhi hp1 hp2 hsym h110 h127 hr hb
  have hpeq : p = 103 := by omega
  subst hpeq
  have hs : Sym 104 238 c := by
    refine ⟨rfl, ?_⟩
    intro x hx hy
    by_cases h : x ≤ 118
    · exact (hsym x (by omega) h).symm
    · have h' := hsym (237 - x) (by omega) (by omega)
      rwa [show 237 - (237 - x) = x by omega] at h'
  refine use [(103,true),(134,false),(110,false),(127,false)] hs closedRoot (by decide) (by decide) hr hb ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro q (rfl | rfl | rfl | rfl)
  exacts [hp1, hp2, h110, h127]

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1.H2 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2.result
