import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2_R1
import Mathlib

/- Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H4.R1.H3.R1.H4.R1.H2.R1.H2` (p = 109).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2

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
    ClosedState 110 238 (0x403000000000000000000000000000, 0x18000c200000000000000000000000000) ∧
    ClosedState 110 238 (0x202000000000000000000000000000, 0x180504000000000000000000000000000) ∧
    ClosedState 110 238 (0x42000000000000000000000000000, 0x180784000000000000000000000000000) :=
  ⟨
(br 115
(k 0 0 0x0)
(br 112
(br 135 (k 7 13 0x2a2969569f95f250a54fe4b5713655c44949560ce56d353f929254c9259ca22bf2d44d95e5f9254a5394855a4b4e22fe9224a9b524fa495114495344c92cce1ac1112ab94a6087388ae42bcb12164acd) (k 8 19 0x45d0bb1afe89ab4912ae88a324accd90a8cb1a8629d462531945d2e20cb350d631fca326e53a7d2b90d2c5ca3e8c93e509220a546a828cab4569d4b52fccd90abc8c8a130522a3a5621689a32ad90cfc14b328a296c5d3f92a52494715253145e4203dacd318ba46af4fe3e104aade45928a2ccf46a55aaa994519c429c874deaaceadab922e9bcc62222eaf1025c9562e6ce4953ba3cfc2b572a9d2e33390c0a05454de4a3054d1674dd5a4fa8ea4a632528eb4cbc4bace9b93ba3ca61a9094712ea3b2d390bd40a53258ca3e22cab9224a49197a5e273324a948ad094ab4ab2bd2e36a62cb08956af456ae49297e5ca9298a52c1868a1a5f0d4e52d918568ea4f9125397f0d2d4cd90a820b556d346597a5aa8d2f1733917f25336328f92f4962727))
(br 116
(br 135 (k 8 22 0x57cec9eaaa57c9d134e44ec243acb493c5459846cfaa12a4691cc4b8fe4fa94af23cb38e91b4fc94a4a9fd1e26294af1be7625d0784894adea1252b7ab53793aec8a976b525255a6e44caf4ed09479154a53760adc12e929124fd4a83c742dd3d6e2de769398244c914ed275db445992e4fa4e2cd5ed51569d94a2832d466261832d46e1254c975bc932ee4e9baf4c2aaa4feb20cabe94b5d5551d9495da695514b5d5d455a4855b546523440a56829e91d236725a8a0a529524eb58882c69283c9d138a8aa92a52c9d1b47612b9) (k 8 20 0x17a9b99e659765c91a2e56b2747c57c840bd4bcfc8b2bc2bc774b87355aee5a1826aa7e5dcb56a3546090646cb496a42b59385ed6359d364bc9e47130bb3455646859ae4af5a894a5aa10a7a0aac96ad6271b14d4c5374a64e8d92d13b52a62bb99e3b90f1b28eb7a526ac9e271924e9092789c5c5aa461825acb44ba4f2389a33154e45d8c12f49baecb93545e8a8b54bb8ca929ea5ab593a961772d2d68a1ab1d49e7e26cb52e6722d5198ac1d3323646cb9a592746d065149d4b91b2e49dcd9454872246cb92369ad570e46cb9556fa15e5cd2ee6284b1446d246ebe2568d96665a542ee3625572b520c8d25e8222f4b26290a3a95d0556254bd5f427a97a9dbc7920c50a3c3a97a2a92a9d15e8d0bd4e976b516b450bb89a56ab9691b23c6f25cb12ac4aaca52a6abd17ab52dc4cd1e55b2c5eb3e3309))
(br 135
(br 147
(br 131 (k 7 14 0x84a267f15b6ad6f1fe4641a26872962e4a61fc6648c863183fb2f7b52c5890d060fe8310c63b1941898e69b13a8696a5c85c93689e9c23a27770b621a26875fa4c52942569522f5625a99a2b69348d135fa5c29797122a5d6e46c1ac62fc5b4189190e94ae4d1123218d6cbafce614ab5a56b92fc5fad72949a7c9da56a5a26bb) (br 106 (k 7 12 0x998a691a7c99a26870792869a296523f95e930a689a46ab22a25d155788accc934383f9ed15225724562691afc5c8975691250ad4868b2388fa49490c3542448b5294a12fcab5cb0422691a855e5a9124cd1348d72cd) (k 8 17 0x13b4ac60e6e8fa57530af2ac57957630febba3929a0c4c43962504b15c88aa7a8cd04712c57a2bd762249d2945f95e2850d4b9773358c27666632a619ec68304dab49d2a95e449423e9415c94b236083ec3489284ad4cd3429a44ab6a65a50622497536669184ce6a429335a8c70d20d2d48d2160ce45e8bd53440a64ad17e5d9cea62fc25d368e94a57d4d8b55963525531823068f132a2a9a8e8eccd39868a9a9654ec699dac536a6a5d5e6f2509713e5f9767b23f571155c96a5f87b5557653109246d64b8f633a0ea61374e6d6abd4c92aab2b0b99ce4d3b4985793a55af4b5106c1182b9b1a4711)))
(br 132
(br 136 (k 5 9 0x17e855542d57ab697e955842d57a5fa2447d2b52d3f3a8ca1c4c15a83d91e732ed2ab9) (br 131 (k 6 12 0xfeb360c932824796ebb05d9725f9c45f9245d216771d0bd4a8a55c8c12e5424ee1b2905993aa0d84b94a6765858b5bec627b612e5415bd2989cb4508c29ea925c962a98a12e6824fe532b) (k 8 18 0x17e4ea255528459ad244a6a52ae4b4c344793a5b6524b56d5ca7a4f5654489dc8442ca61a13b5cd5342d2eb791fa5acc631219da52a0c4c4364296a5689b0363ab8b2d8529554b913b94c3535b5b042e6d6ab850aac9d2430d166b94a56e1845db04a6183352d5652e8b9172c13382c56e4f0e46099b57388aa9d45c93a86a533559441982a53d92a21b214cc6099b1f15386a7b29464954283a94ab92f4bb0892850aaa8ea52b0495478a11f4714f48fa24954cd342853d2555e589175996e2ccaf2ac4fcb39a8ea52add721565bc6448a2455a54b911f4ccb7599130d5e84795ea7a66b359d3f2dd764f450d545a8a12cc899a9554d4b59ea430d2965dae5831b)))
(br 137
(br 131 (k 8 19 0x1365f9764391b5ed044e9ab232a223d251771b35682a4941356472d2769ea4a9696fa486acec9de0c6aa368718e82acc74599265d88718c5c9ab3b8e94151e4a1ab3b96c642f68296a3a95c54c8850aaabf23cb30b638966adaec9ba3aaebd94791a36544aaaaf41a7a56968cde54772e4aad4caba9f1d25b41a48aea5abaaab41282692eaaac745fb56762ea96a3660acca9aafaf12a6b12e4d8de8f5567b29) (br 141 (k 7 13 0x23c60abc6f11d58c47c849d528710e31d4849d9f8bb214b9608abc7c1b6ac2f4cc4359adc59906458fe4991e5799c2ecab2bd8263d332754a7706a9223dacd3f5c97a5bc856095e27e60ccc9fe0d1f5ba1c43aaf67) (br 106 (k 8 21 0x2849fa2a91ae450972b53049f88ae9d934956ba39475aeee22eaebf1425c9828f17e9308f5fd6b28e77253575c9625ad575f96aab11e20c8f0de2657f5719a6096b67338a3e9d671ec8f29e9faeeb3dfd2543acc486ba429418a99a25b1928e56c5460a2b294850db09151828aca45095319487b2142a09cc8a982af27e99a2f9e1828aca458c6450a1b21e288f1f4b3089b0a7b1f2ba5495ea122b0ddd95d454cd2329eab28aa4294a1b61d8860e04a933425361a3c574e2b48aa3ab916652c64ae952a122b0dce91951d154351d26a9ea9e4eca450a1b21c990d14329465210639a92d466822bc8b94d87125650d45519484a091594d86fe183294ac9ecb5154849dc36ae242a54d48930495a6715b58a127e3495e52aa5153364ab7) (k 8 18 0x5049dc751f4ac96a3aa3a5715484c9aaa8aca50d0a0a1d7759c973d897455812ed6e11b0d2251e4550d4a6ae4553d4352155d292c72622a9aae4d12853d4848a951b792e9ecb44a4d2b6c3486a5a2954f94a5757c489ed84aaa82a9aaf29122abc345ca1b15bf9152a6a0ca452c84285228aaaa5a91b0d25a8aa1a9594194d5eea584b0ca42a729b0c3450a1b21b5b0447aaa1ed7d4555554d4194a7a908469a4918691547490cecaaa2b294aeae4aab49303071629733414d523474b15584e956b291230cfd3d15735564af90e55d0466c8ec211e558e652aec599124b7425652d5458291ad3a50528d2acaf55fa0c542c57a28932cda992b0c1c2a4751167a7a7b6955cc4cccb4c76522a2b4cd4626528ecce1b25))))
(br 102
(br 131 (k 7 14 0x23ce6b92c41ac7d39886318731f443b18a3d557923d0644972b70b92a481294a12d4e6555671f4a1418c69b23a9493b2528ea767314ee631aec51d4fba93a53d479f91923a50cb67623b3bb18bb8da96b323a4ee5323) (k 8 15 0x23ea6999664e9332cc655c847a5319224a0962b9a68d1242892a6b929e9de0c8e93790d8c63172b3abadc2f6a62f4b14c8d15b8acd4cb6ccd1d478d12844c96f614e8599a2b71415e90e8ba3c90a666e27d535052b1334f2dc50d651d94c944a96a4c8b92d53e5796e132af132bb08368a9ab75294d4849327d1d448af2de7e0bb37cdd172dc4dc878ca14379445b94d9ba2e5b0a55b895274de6510e9ba84b559a471b040a5423c5f46c7b3991947c7731a46a1578771c47d20d621cd3323c9348d7212a8709523d0e8b9bc4e944a3a2e5b12a5894a579941fd125293eb5057a5a7b2cf1b43aae8ba6ea126e8b93d226ae224a153efe47a5d6614a3e91f1913b2508f27cc2288e248a244f962488ca46ae56ed5))
(br 142
(br 93 (k 6 11 0x915697339117598b952c6c6897259c444b9663994b2516629f3b498429225c94b3bb98b9906218a6529733b276c598ed64a49da529318eb707) (br 104 (k 6 16 0x25220f5bb1a168db26198862994742d154183c9cc6725ea699adc54d6346c634cd6e91abc45622b5a728dac62960e91a66b911588a72928b12e60ebf) (k 8 18 0x1264bacc9f28446d428aabc44a942a68fab5254347d39886319534188aab525b190d998a0a2ead448a0a6a730e6432c64198c529129fab73350825c611cd2d46d0ea112ea92c49d13aa559adc59845195152d672464a8d7456eea59dbca94544f9565ace449a676b48daa1563296ab31ec54a733f0f66a8ef2326eb6c56222465ade459af247cf491a5a99a7b670e62b55719d535527e9ccdd0d8d92921c464e6b1a6d231aa3293f5aa2a5291eb308659ade0eb9166a98a0a4258ab50d9c867172589ec39a7234972b710e258aa8a8e64555e5c89d9cdfc2be325caaa86dac86973576a9514fcb113f949575326ea9c2c55c8e4a465554f43da2ab948d2588858952435373b2763ae0c355425a95371137291294367691a1c5ab0a329aa8aae60ebf)))
(br 157
(br 82 (k 7 15 0x60a85851f460b0ab90fb3d23683b44b0a7b411761a25c966b717c8f1fc6721e3646d2d838872bcab25c50882288d2a0962228da54adc59956b96ac6447d6e58d236096a5d96623e598fa56a7ab7305ab210b35b856972b7305ab29) (br 92 (k 7 15 0x23e8ba3658a474d16e5651a2c359545556aaa72d23e9192b96d046a9663296a48eaa8fcf48ba8e83a3f392733552462d129f88f46cb7598b3285c162e0f1916e245125698246c69234b1614b53560e526470d0d58385591ed52dc695998299a465553348e8329) (k 8 17 0x88d4d6550460b5420e570cea6a096245d472dd6d57860b54b1ca904a09aa1aa58a82af2097c49a66598b33054d41d364dd4745d072fd645696e11b0d2b582688c59671711c671ab474dcb7579543191251e6691847a5c7f5992612a8ca1abf12341e1a94a2244a5ac1102d14d9a45ba22283115e9a22246a96e478bd34a5c6a91eb328f23579cc444ca234ea4a8972dc50b05aa604a912d60932889945b8d24c9268511a75255367d0614f511348af2b93741e824ccaf3451a194a12fcb71b4c1505aa8712e44a46839115952d609a218d232cc93579aa91)))
(br 92 (br 177 (k 5 11 0x5345056e60cb53515396a5691c44a4c343554d46cc141e5a9e9154f66a45d2b88a1b59) (br 182 (k 6 13 0x5363ea4d85073044fb0659a66584c1a9ca54122a4dd3db99154993d59c450d11b9492951d4d99a56a48aaca52ba09294cd799e8b359d334a6729a91746d073061a4f51754d294ae234f) (br 187 (k 7 16 0x9ca7e9686683a375311b4b6a71143496a6ea4a7a9ca6a86a2a236bd5c6a651d534450dc9d64a9854e5a734f5414d4a9c550dace0c96a369592d5c4bd2aeb24325a95a2e9aa2a868a541e9e9315356c9bc2e5a8b95b54cb78f8b741e324650745d3747e22b306a96b119ea7eb4ac2a3a56a0a929aa1b23) (br 192 (k 6 11 0x293354e52b41c9ea66a4ca4556568fc444f5078dc3421aa0a7ad5294508f256cd6529589ab54ad46d078c9172ba9fc8d294ae234f) (br 197 (k 5 13 0x56d15295072b6859760b7a7b551b4351941d4241d6a55acc8a90b599072cea7731828da0f23) (k 8 20 0x99966c2adc671dd874dd172970710b56d6671d1b4e529998ab49a1c8891130507a986741d664988ab0460cb6669b1128a93723653a99159991549966af14d45d53ac8c2b554d29aabd9c6aa3656a46a698355346525d4b5a486a9825b9772d5554ba0955574839372d9e9552ab299c92d4e496adcad9a8aaace45d3759b5424566b70faad167078c9231f491d54838868da16a5a72a9d9c145aa328c15aace224a53552d3345d1b48e1b4f26e26e839ccada5653b99154b50b56d664dd67a991f525414d53929295c56661671761d3721a224a5398a1436662ac5b59adc59a4707a7e7c858b0d3569454a541cad9425aacc8da5653b993d4d4b3c192b49860a0e9b18259abd9fa991f5253d998aaa9b294f5391669198335139a8942609a32d25a4f53f91a5711123b896260c369f95)))))) (k 7 15 0x12f7f217571276b1425996a68c6c2fcb12cc9d2f4d192aae2cc8d9c9532ce228d9ec5084091a4c962499ec1fdfd6b55d7ed514b4e4bb59ac64b87b5fd2d46e661ed7f46d4b25e46c10971b47b2243db441dd7a9b3988958c86ccc864cca6b7))))))))
(br 132
(br 140
(k 8 16 0x42d3f4ed1f0bd16a5897a8151829d46bb33cbf869334fc2e8e2255425aa8d720e64f91a50aec8b25c5d93e8ea8f3314a9acfd1f2f142b89029092124fb13889ea1b892e8ab4373a26b0d4289692ebb96f0b45ec223e8bccd4b58eea2a71d27d2b97854d072727d0b4bd17a6b2c99a6a19d679da4e10eb30ab43a4ecb0a55391e65942b724ebd4188a99e5d1c4850e35548893961aaae34d24e7516641a1c498de41b2c5991a5ab3cab4f84550a518f6a714f9761c770b5215422151eb72829dc9d762cb415d55545498a82aacd6571b0388f6b92e6af9068f2770d2b78752d6f5d90d23d6f4baa617245d715553d86d2d5351898d851d54c5d9228eae67e29b3b0b16599a5ed4c9d93b54e9ab9939551552ee9b314fca091aa9cf42dcbd41927488a0a9b7352d5f5dcee3707)
(br 150
(br 92 (k 8 18 0x28cbb28240a5225f3311ebb16eaf46d7c9a897a0e60a225d95f5f46944a1a5e8396e504814a54220e97a228d28d2c6096e83847946bb47542470ea9a92a102954d5425b038982bb4aec2aaa6214e4dc1d2f4451a6524e999764d495509bc1c5074bcbaa82a2c451a791614454697838aed574fc37a972723a4aa8e0e22a93a7d2b6092b47596b52aea684f64e8fa56c1a191e13e9ec9d2b45d4613f274ec93a7f2b45d965baac11a49aec9f19e0e13cf62ed1d51e5e2ec9f6088ac749f659334fd6ebf) (k 8 17 0x6597e50d4d60aac4c8aa328ea3492266a742ed1a55a3c514b5b0a5258cb54d45d8d51dda8b2d8483aec9151d1d329a5654b0b2ab54d73a47459491b09959dc88506c2a1a0f2b27c9124e83aed1dc28b55f4a5514b193b95ab361bc8a691f44d3b4ce53612c3b109994ab391aa8b0a9ba11c4c10ea5296a9916b4198a846c481aa88391a8f274a6a2345989f423c655546097b454a4bf3ecf45d97e65a5641c83dc49109f5a8995dc46aa09d88d56f2555631535a97a2cc4591504919e84e97f111175591ecb1664ec1e6295))
(br 95
(k 8 18 0x16395a5c9f0738993e95ccc2e5454a60e28582234b588aecaf15765899b2d4d27aacd0e4e49d5789a1651493ca493aaea3a3b0d839572af2b4752925298c9e224cd3f5bd54a39062ad765785664ec124f112dc93c1d0baae44a39069f894c1d115d95e29a5651d4a6872726b1324f112dc93a7f0742eab8720e58d335d93e419271773324e94a231342eab7d13f4ba66555764463a41dcc8aa0e94907305115d8c142d0718288a16bbaa899d550b4f90b45d2741a3b690938ce45aae9fc1ccb13ec12dd722f4c12dc85948b3d84b355497a5694a9a88cc68a304cb2dd574112741d113992e59825cfa42b0449e8659c448ba4f075d8a1a23270a6c364e8bc1d0b41897d8c4320d43176a1cce574b)
(br 90 (br 160 (k 6 10 0x58498cac4c46b50e573d15698d1d1d29a609334bd2b44ec25b53598a92a11532ad7628d2f6692b2ad9695262474ab5345594abb27d4628e2212740892469429f2772b60996b9) (br 175 (k 6 9 0x1334f5354bc45d069ed8c3989f51a7e9992f2b12a5caec83d1c4d8a2c6d1f50a7a20ecd32d2a256c132d7241e1b55) (br 180 (k 5 10 0x42d5945c4aaecb95c547172aca7c4d49f2ed429884bb2ccd4a849d829f2eccb5cd551d) (br 185 (k 6 12 0x1174bd335c51f20f4712fa1a3f2b1964d8b0cad1f189564b1674e2bac75429e8cb28cc15c89aa66cb2e4bb1652b55) (br 190 (k 6 10 0xa726caab2c45d474193e5d9334ed1daac3451e62a2a924c545aa93b8ea8451a225d99623a85b2cc1aaae449d0b5651751d0689) (br 195 (k 6 9 0xa35c92a9f5c444572bb1428fcac9596e97d1ca2ac2475078691d9e8cb4a852a8c95b2c4f9424d90e46b057355) (k 8 20 0x86c54999cd27222bb13a46c81585452754232a7a49d1b2ee1a4fca32ed2a83102a2a7a183274cd134561a4aa5c32ca726e1a13e95b048fa8ccb5c92aab11a85a22155b7876aca871b27707127a9c7d0b45d06222b92850d24e85a0c594befe10b50e624a88d86a0ee215695434a12e57641d0b24e90a3e99a6a97a174323e99dbd594f9614bd07a389aa8e97cc497a2ea1286aca2e50a54888a145d8265ae6574b20e27aa7c6d1150d3f22a9fa230742d174bec626d07bf907a38a1434b95d95311198a8d332c34395865966539433110255d253d2662ee6b0d11b41d9a65a5428c672562219d2b6090b4ad96b9aae6c50a2ab69724a92186915515119895328f3b4467a2e53d515311825ba0f4742c869731d0b94ac46ab91))))))) (k 8 16 0x55d5f27aa4c9d3f0518da869fcc49ac545dc851115393a869fca453edeac89160eae4f5595264f3b51c554a755ea6589275c53ea3c7c98aaea19318895394a8f2b1354853bb194347e56a3c5ca497a45535294651742ec9f4ad828896e8d2f57228c8532d2a09ac286a124350fa36b054daa8bb5c9851774d988c1235c1a4a9439955295762c8c2b04a323c5d48a3a650a1cc58524f5552582c4aea66cd4559465395e588915982494ea323c5d5d841a8ccb0d59a951565954525785b0a15420c1536aaa492956513b0a852f41)))))
(br 131
(br 141
(br 90 (k 7 16 0x1414ec454f2b59154fe7226e6722ea35d915505195688bcb656b9059ae4a14c6821e6462e46596aab1d0285065dced3727685cb632465619ea8a163199c8bd5b53d2c4254bdb88a24ccb66213f31204b1585178a8b8cc5398eb34a095a95a2aa9a3b130a1988caaaa7a2763a90e5ea0cbb27e322e4898a8a14c63aa5) (br 80 (k 8 16 0x49c5b8d55c965544d59d86aae4cd8b8b985cb52328aa1a9e9da26939a233c89a4ec4a948792d049186a94ac144d27334a713eb92de51adc4ee9623d06afaee5b310aadc46d2a5253466e0bb296762a59e43c943294a92b4458d5682495554b6a230ad598c7421ca59297257e62b0a462c341aa8aca776196ca44de3a23b235cc342cccb4196e5c9310f6a52e4cd435765950d16e5dd55224c47f49d3e44d5b19) (k 8 20 0x26294a953b49c4a54e4e5254a5664f962cd1314e5965399b1d1318eac29c84c9aa4e94b31304cb12b474bb27e829c85293e6d6644fa737198ae49da468e8c152975a2b445d9969596a353f27654ca3a5a4648e6e17635662a521c518cb28c8f4588f28ce65d8b14fb345e977270a721cb39daa6216531341841b353b17727107132e46627cad2442dcbb4c54a32e4e1ccbb6693b54d2989a0c7a27cad0815299a89a0c8e226ad2444c54a9390e22c58a8cbb2459a2ed2989a0ca22f466acc41cecad49c6699f1322a6aae4b64ed375a5294b531131528a52c49566a4e1773b506268332845b351349c5693e79379271834181badec64992d556273b0b79dd4c58c8c66c2d1b19)))
(br 147
(br 93 (k 7 13 0x679bd6cbf25c835ac5ccad4b145a5a56a3050a96b94a65a2866e0ad49a6ea5946b92956a4b4608a129c7f18c93968469ec7fa5a6eb95fd0c61e5a5097e8ca96284bf19c9727e6e2329186d8c222cf1d5724bd4163e5313) (br 81 (k 6 11 0x111475411722e6222e6622934550d3d16b514c61a304b9286532328a276de9484f8eab55ccb4398b52857216a3caf4cf868b948e5319) (br 57 (k 7 13 0x4d942c109b5a9524a95ad5344218fe5358348d294f99eb921c9b93e6899e93182448c124d5a5492a68a5c4491a504715689d4b48550849ad43aa846086b33a7d364ac672b4534860d99e949269f5c8ad8f7232b63f8d6d1d8c93438c1142ad20d2b89afc285a743852d5a5a95d2f276874b843afc5f8869764d26cb) (br 75 (k 7 22 0xd3e5cae4f886cdcdd6f06ad8c21d366897f7b16cd6665ab52c5b0d89b32cae1ec5bb78915389b15c7f29c8617e539ac7b16c265285721c9f4191d4e49f19c8c4d92941e0c6694a8e84d9965727d062f4c12fc87532c6adadec19aa4199a294912b54e21c835f98c64cb56597a2c6875fa4c5a94e21d7f13) (br 45 (k 5 9 0x6753ae45aaf4ad049ad48d2857256a7c19d4b4392b2b62614e4f99d72bf17ecb) (br 39 (k 6 8 0x13748c6594e17255d367f5f90c5aa3233ccb9189b44cb95fe4c19d0648d369b99626cad2e57f7b1364397e3aa574b) (br 33 (k 6 11 0x4f94e438ca5ec8c4d8b94999632cdc6f20c4192360d2b58c6320d134d8d5c8d0ebf09f5c97a6099e1825ec8c834d9961bc832f5262a491a6d130d58ea72b921d7e7f) (k 8 20 0x41c645ca1abf14e6593f2317e958d543676a989b19a86898c397e9312c632389b1fccb1366391896a744d90e48c350615b37a6cbf27e6e26c91354378c691ae44fcdc27632264196f91867274bf13a09a1a834dc238d641c4c418466797e65c8ec7ab01b5bc574d94e5f8661fcf60987f33c263535bd3b91a5aa721ccb27cbf4188c88ca6d7f534dd5b4b44ea5a60c8ca648d2d4dcbfa189b2b4832fe277b0914ad432984dc350631d2cb79634df56ad93e679962772324633507635383fa6d7e2fc63a587c95a960a69b1eccb18e46286918971d44d2b5f8b5126a18c737011a825ead5634d99667c8c0ce46b18c689afcce2b05318c331bc83c987f06b33a26870fecb1368306731906a7b192b1965fa0e9637))))))))
(br 138 (k 7 14 0x24d72609973f0a527d7247aec9528c6aa5212fa5aae5dcc4cd9b85dcde3a54d2f52e8289a5c518bb28d3f5c827d7331438b95554a11331254b9669374b5558e8bb89ad411a8744e7e073a2a53135da961525895a44c7b539634f926bb1164989344d773f5c859d2d36bf2961476321d8b9f976c0aee1ab3f4dc58e8eafa5ea0d2c58c7f9fd4e620d598a4a96cfe2719) (br 159 (k 7 14 0x19a8e90e8f4dcb91194ad1d5c99ab517354d435cafc4c4d18e89d356262a4a316a46aed395c9254a54a44ca94e4cd0a54e9316e68a9ba52970a53368a9ba525caecb1a1629906b9a8625d6f334bb89a2cb20a189a329123292a52cd11324d2e5a90651a7a46a942fcb55da569c946b9b0854a56b91f4914e4cd16689a5c4189789a2c85a56a3378d54c54f4dc5cc452b496972d) (br 165 (k 7 15 0x1513066248d1651a6c98a5691a32b914591a32cd27253a824893e4e4c3a7c53a46464ed594c49133506334b9b9a8615598ab2a2ae248a7295a6c5b966cd24a8ba56318bd91a952e3448d2d4a1046a9662246832359a9d14566a045a942b9518cd1428c94e4aa9466a0488a1658d3b8cae5772d) (br 93 (k 8 20 0x1190b59ba828cae426e8325e329117250e62a7957898654dc8f4a422659ab8feb9c69131135f93b9bd5c4a71a9ba5c860fe97ced5b50d3753c52946973369b88bc4ca54b97f57b085ca8a5ab362e5615fd5d37bb822757b988ba27575fae48f2f6a7ab6bba56a1cdcbab0a52ca79e19c9d8e67f2be3c96a44d1d5fa6f57e1973252832fd372266725c9ba2623aa0aef135f92f57db8b328d73073a7c4d5b1135cd2ecdabe2e57e9bd5f5603cc6ac37320d5f2fc57e264197e3999c85ab6a7a5cafb3623d2e2e57f57c992b56d4317c286b9acb8d97ab6506af132c2a2a6f772aeb9a6eadd6428aaaca55789a6ea1d3c1cda321937bbc770e0a3508ae5f8a140d148ea3c8e94b370a72951a26e6728d6a23a8ce1c8ceed423057eb9b18bf1652d572528a14f4bfbb8b450d4f5c94a4a62666d844468a50e62a792989966df2d) (k 7 10 0x66a2f1913a40a3b23504b90a191a162d4a54e91e8e83cad44aa85732d0b52365aa089b33447656355414767685895923615f52989cb52f5703ba8531494d196892942304a96897258c2d584b91729bb7cb54745)))))))
(br 136
(br 134 (k 8 20 0x52d634651d14628d728e9232f1199dc5c57a6e9da3a8cc7c60a9a678c11ec97262add3caaafeb1e5e962ec6099ea6d557e58d4b18244d4d4320c989128d2a6bf0ce24d96979b853a7c2969ba7771a2acaaeb36bf965a6a52ad18da29434ed45a8a9b5526256aaaa8a6e97d8ca2aa6a7ace54555a1a5e9bc7646139555722b4b12d5964c57a5dd8d872969da6eaf12333e76a7a9aa5aca9bd46332724eb79662e6725d8b917257ad4989e48318298a36965a459d5451072ab97ab515665122939bc49a86b99e48318298a366e30452d7257aac8e972b524e8ea0e460f246ae49129a4499f271765c923318cc6c2fc9bac69dc8d5e2c6a1cdcbf15d56d65b8afeb1c8e4e49d1b19e5fc8e3a2b51d2ee2721) (k 8 14 0x4852527252d2e5b8ce2dec64f8bf5d88d46523310a5cb49f4aca5a6f392728ad8e62aba6cb6a6227331585122be4b452be3190eb19313068a4552d58c8ad14b3cc56a53d634c56727298cde461e4bb52d514fc5dcb56d16f638c88b26e3b95aaf2ed7eb924696a32b58b92256d4c4d126f19b885f9728d63c6f1ec9ba4696a428d9d43fc193755c973194f2464665a48e733f286a7d8d211315aa5b1b43c7412f3f11dc396eababc5caee5b13))
(br 137
(k 7 13 0x91d1c972dd4f45c305024651e5c92da2aec51d172dcbb25ec7211aa969762ee876f03b5bd555f96150d252932f9684be8ea4a9ed549632a0ccc48e5a2bcb76a95f2652d9797759cb7a1cfc4ad7357c6f24a4aa5e5a4b5215ad5c2aea9c55455788b1cc5908d284e6b70fa9ea52a8ab66641897ab2a8a526ac9c5f92550ea2b08c1456533346eaa16390af6d515a6aa5f27496470d)
(br 134 (br 147 (br 145 (k 7 14 0x285212c5295545c96a4299e5fd0c991532c55a28d154f90694858d26aa1129ea7cbf20cad19ca3a1b0433d5a2d67a52d7e162a9e9c20ecaa9954a3a6b2c3c91a2bd6a5f98213f63172a8a6294d1d55a6b5416347a4a6258e428e9232f2aaa684395e8eaaca7a32a120cb5a8853a4435702d6a7e631b) (k 8 18 0x9b60963395c456937492768ea8f5109f5fd96b5a36254895194d4a6861dc892b49ba98b92254f14e9f2b4bb5a83f97a9b2d4bb418a9a8697cc5594851a2d52e29aabad69b53cad224609965c976b550d2ca49029caa21aaa350ca397656d4c56976b516a5da0caca34970ad53d825d9722ed6aa1a5da44cd3d26b496096253542bcae294ab250ea22c7472869994e4bab49f14357aec43a8683a59712c6b5a8694b0551151568af5d9074bb4afc4764a1835714daa55cbb5569a55d5b58e7211d99aa6bf25cbbb58adcec49539534e641d4c93272b1a3b33658834ed4d47636176aad349117729476873715158c9daa74d658b52e428e8eaad35aa15e56ad4852c6a895ed5556720ad5ca3a48d8c99977a5e1e5e142caa623e983439074d4ee3719)) (br 142 (k 6 11 0x5a9aa92ce545484b4a629cc6c6aa5e678b94be6632cb98dc8c91afca8a52a4d544b91f48d316a9372671747e7214258cce5f19) (k 8 14 0x4bc58e5f33267232725f94b4ce329b8a327e5e24a4bcce46354aba729713745e3694aac1c63697a73190bd8dc8d233126eaaa4a9485693e48c8e6648d37909238d860942ad27cbb16aaa8ad4957f393025da375126e50d4d46e4721a2890913372feb21aaa6c64a5a4aa6a333714d9ba33171634e66e536325ac6c1e529b7a961ed3e48a3723988339974721c9729b1747d5723256aaa465771b12360ca755d5a3a977211555a95616f194b97f399dabc91a9e466c6988a6c6456919489773b2e2c694bb196a5dcc4a596a46943598d9514c498c6e8a2c531131306daab94eb511ba5a6e98a32948a38faac2ee2e94afe720755fce44e582b55a42249b5a97e4e51b8ccc4a597f5948e2ab9))) (br 142 (k 8 16 0x92a372325aa4d542e4d59ca4b19236272acc6e6eb389ba85152d6ae355395d5574b84b9433726ebf17298cb49b92f231379cc64ea25c4baaf771968de3c6aa36572ae8d9bc8d9468d0a19b97e969398c91b50e46750d88aa436b1314b97f3926e91d0c5092f571431b1689fa37371dc5fadc9bd5c7f7128e4e52eab823ccb57937370df57272aba5ee26312546e6ebb8d54951b0fceeab96b55d254b857cdc7726f571aa5d97e13b4e9731e0ca8a4226333486d62bc7f25aa0a8d6314733a185fabc48e7ea325c91d8ca1a9f339c89b97f3392898a733750498a4b234b63687068d5d394c51b9696a5f9394ce3317) (br 92 (k 8 20 0x1554c498a7e2b55e3f976bf4ac98a822bcbb5f99b3712b5268b231424395e235364e73e2872a2eca3c589151cbb4ad39bb99ab1850d858526cd14ae623452b0ee95a84b629268d64959768da7331263453289b2ec4fa565da84de52559504aca828d335313c88715d671de464c5394ac9f2ed6a2bc9f4acbb5fcb448a5628d3e5d8b71aa554b74de3697a9a9c9d49c8f2912663fa7f2b2ee624bc4396e9bc6c59ce69f19) (br 102 (k 7 10 0xb3236bd1236892a44a34494ca4947d4d99625725485124b5154aa5ca0a561464caeca9136b39692b48c92d0642a104ccc4814aa42b69124b56d50ad49ca4a65857ddc670a32350f6708d6891259ade3646ccb5dc9c977319b83caaa750b7b1a8e8309b2ccb24492b394adab19) (k 8 16 0x12e5ba6f254d55750c5f8b6b5633391259cc6c8ca46a0c844dcbf5a55f48e92aa8fa292bf2954148ca1a925fd864227250cdc8da732326633976bf928972fc958ee11abb24b4727d5e51c834393648a842ecbf92aaa489f65b450b74dc9719eaa28c8ba39339593e132a12cd7625cb711990a5a4de2aa5d1ca78c13557e8c91a5ace44dc8f5092e8c97ebb27d5e1965a9675551d2b27c50966bb125a39192d4d19c93e2cd76af398a1454972351922a52c59a39192fd764fabcfa20ca5a7f4727c8a92d4553f52e8e4644ca54593467232cb53453eaf43832cd550d424bcb417636978bd32cd12367238c652217a65a5d4721cb71479197e4b96e9babc25d7f1bd6e24b230ccbfa396b535254e66e49492ac697b3ccc4e460a72a3a288355539245aa4e4832453a06641966b714d2f9bd2d3731))))))))))))),
(br 115
(br 111
(k 6 12 0xb123a91a1a8884f8ff2b4dd622ccb14de2ebb16647b0cbf20c5262a94942454b193a429191549e1a284b14a45895f378baf45d97a93a4247a46256bb24e321dc834dca131c8f26e2ed5)
(br 88
(br 151 (k 7 14 0x5c555545330bf3251e2fccd4c89b6a9475bca496a573d2a295c648d8b1a2661c5c44d6331e2e5ad7c6b96aaba88bf47cd7326662ae7a28a50b353d94c44639465a96e6197a44d1f49d7e4a448906992b48bb24b52dc47afd362fcb52ddaf15096c7d221728f46cd528d92355514d4b7a3851b24bf2ddaf09) (br 136 (k 8 19 0xcd31cb318663a0c23c8326d9a6396627f1f46d2719b23bf92349f1a9f1524a8755351b4d52319b2929f17478aea7a9b2cdaa47cb351b244f936235464cd5b4a53d19d5123e8da8c8f6684194ecd2527d4f5aa5996a47c8f5f89929c8ac8d275bb5c25435aba998f859c7e2e9192327d1f5196ebb252908a5cf55b4a5358f94d9f9414fd358591f515414fe2e4a5215062617e519f4d52764f552864fd435049945e4e8d89f96f4fe2e8fc642fe26a1a9f0b2a2a6a35279984fc2c99c7d1591ab423527aba3647e86334b32e4c732ac34781fd9aa730cb311f454f22a6a28d95e8f29895134810c926e2e308de3e9868f2d4ba1ae61a3cce4cd5d5044e98e66c5ca76a86193e53d449f93f3347d1556827f852a69aaea42a0ccc8cc7d29455332b) (k 8 17 0x5ca1a9aa331f4dc4d9725991f0b49c85a3e8b84dd047d30c45e4ea1a829da5691d361a12385d36321928f27c93afe2aad0d72ee2a4a49b9771945523858b348d43485194564e25b4d129a6b34ad23290dad6150c84916c789adc1327f18cad2de8e2fd7f9e9474d63e17e61dc4c90d79da6693d9499a7a95d644de8f4d54d2323295ca62a35d0d8b8489924fafc214994657e51a0ca716e64b5c2fca32f67624e8f1f849674dc9750cc92dcbd0b527e66b1a8650d7358d06bf85894afcb92f4c919cb723cad89c6ca3a468b899d0d1b9488dca51f4ce5a4a6325556316683324bb24e4c9169994f2d4f447d664793653cd45dc66169d92d2269da36b713347dae4488c9531f45d66bb31c26d225daf612d5)))
(br 93
(br 91 (k 5 11 0x14ea6c9b06b9ac61ad734de46a750d5b21a8ca2ad7) (br 106 (k 7 15 0x14e2a5671f29eaf89d8fd0ca1a3f3f13e9f89d4fd952ae3f332532326653848cf6329225ea5454a32b324699a9e3f091ae4cd4e47d3f2bd6647d334ac51b5c46ace23174dc2b5174dd4f1bd062b4ee29e5320d7362c235e4471467d59c51a7e91c7d4e4fd472124ca674323e57a677322e948bf4f0be8ba3f6759c2c5493f57caf8b8fe45e1705) (k 8 22 0x7f35caea3a8c95d84ae66bc7ca0a8e94a6a8ea320a75ea9a9e99b294dd05435354c52d4751985a6626485a6aa7464d791a573927e9da662bd4f4fe56918a2a330b416722feae0b586c7d1d46505a1ab48aa6a8c864a7694aa31f4d6132506d27686ab94330c7717c8329cbf3d8992489d1f90b1ecba256a1a650b2989f2bcbf11a993393d1329d1b4358ee61a34e213a4ac7d2342d464ad1f07b2aca31c63e91d0c4c93e8f89f4febe99a2e91a3421c9d27d7e599330b5a8b51065f9ec5aa8c995495142c8d25691aa42f87720c5f0f6c729c998f95e2671f5fae55a27e3f93f514a53d2964995a21d5f4a68651c7c9f8fe1ed3e50e3f332568fc5ca1c8c418ee53c2d9a0955a93e549471f0ee419332b15285946b31323aafd9311)))
(br 138
(br 140 (k 0 0 0x0) (br 104 (k 6 13 0xbf1263f8c63251f54a166991e07f6494f4d4a50b1b1872ae9abcac296a6244e5217b7f1a7531dd2797966990fe5788942c935356a53848a371f29d7a61966a32da28ea223eb32acc3698bf2d64f25) (br 94 (k 6 11 0x2fc93a46b717e41a2695a3e47d1d20c8fcacb72654e2fd1f56c6c226419fc954c96e07164aaa1c4ea9b2748fa0c3acdd4622e61aa4c94cd5b2f) (k 8 22 0x29c8d8994e95253afc930ad4497e49b1cc308b08f45b1c972fd5a61861ab53d2355223e17ab4c35195b51d5e15ebdaca5a93ead0af2d55a9925ea323e95a7aa4c4423caf594b527d5a9e86329b1746c9441c6d2644c9f15247c9f49a6c569dc56a0cd70a931d5a439225293657afcb32184cab4bf17ec311eaf0b5568b54c91f518b52be4a31cc32cca31ccb5889138da4c9a11c59ad473088a668bc7c2f13c5f23d5a34d5e619d4bf2b89b23c9325c2389347abc9f0af3aa8c56a945192e9992657b5cc32d4bf2ccc213ead31cc32d4b308b57d174cc99569865f94a753585463eb52bc226ad6989928ca54da4f2f13693d5c50549699492a8c638893d951aa8b3ab6afa4da7a4f6bb250d35695e61c6d1217f1b8584fb5c9b1254dabcc31324da229295ebf3fb2521))))
(br 133
(br 91 (k 7 12 0x24489a6e752b429a26bf31c5f895424ea4e9432cf133f89d28cad53af423d1659829a4659cfc8f53c47ab54e2269151d392cc6784b545394358d135f91263ad40d6d30ccaa95a5328d4ea18a72544fab57f1fe260e73f27d36cd) (br 136 (k 7 13 0xd653afc8fab6899662b49d27d7e47d8eb905a9a8b32bc891fc9331856c7c5c95f3548d274ccea4e5274cd1baf9455d49cdb55d554aed05321524496b3d1746d5b652c90a32b4af64889cccaf4251f63b544fa6624e91a6c93569924b9a65198e136b89ad6a2449f266ad2d54ecd) (br 106 (k 7 17 0x2251d274a713a20c9f8be8b1067f2754e10953c7d6f57c4f53d466992e146a75789d59af42754e53d46599522cd5ed11364788924d6626cb354845a6649cb5394755ac908b94f1f56992cd1175792e5291254850d1e9fccd5ac7) (br 141 (k 6 10 0x2ce568ad6697aa720c324d19ba3c9aa526496a5e8b5cdd5f51c7c51d0c4582a4ff432196768d7334635ae7530a5284fe54d0ca62a42e51f9fa4f8326f7358d06bf) (k 8 18 0xaf8fe9b09d5e96a5cc7c5ca0cb30cd2d47e2d4af106b325e864dc7517aa7ab82271282ae45ea9cb52bcb3518b524ca734c2c96a50acc378fea3299571fc949849322475044e25055c95e5a966a32e8b528c5a90663b34ce184894a4754645ca8ce234cbd2bc579165aafca74644d94e41a8cf62bc2bf262f942418ea44ae4b525a46b245c92e4fb34625055c95e59a8d0b390b9172999ca3c5aa6612f7109d452e653464f615b4596a53c7f2627d46324a74784ba64b54cc7d224999d49da189d0c23a94e8cce6fe1f52d274a7a82465324987b25ca323d4f39ba89d07529c97ad91db8a8a8cce6d61333d95d4ccce47866a647d4cd51a19ac93276c224ea7a6739ab91726498a3abd13246ad4930934c8ba3ab369aad)))))
(br 143 (br 134 (k 6 11 0x5055905ad04bd475359ca8c506728e97aad0a75e868ad6b92fe6b1b14e34ca728c5693aab669ae6397e59849b1ca735cbf2756b11) (k 8 23 0x1932f48ca7ace272badc5455455da3a5e91c94479ab1d12d6aa4b2914394a4b211323a93a3c8b2638fe4fd3951447b26518f6a714f6b0594cd054f1394cccc699324511a669bd2513abf31d721425494eb30c2c76a8569366ba4c5cb1c9f15aa309144acca92fc12ab88da46a6572549fd9226c5093655916c735c4d95263a4c9d29d6b1124a57e5296a5e13f53932b92d451b24bf88c6c668a8b35726397f191aa5694f9285698e4ce56cd2cc59b54569665a9129f8a34ccfec988c5c444bf07f88b1c52d05726b8b32e5a234cc76a8b327a5191a45aa44f91a26d525298e2a57e7f1723e91a599845c96a599ac245365187d5498e2a54a75648a9252d331cab1728da7241a8cd528e9ea744e49d519aa7529d7b09)) (br 148 (k 8 23 0x6aa4a44d3c4ed0c5f94f1b4bc930552a3895cc9d0beb66349093a1c97e85424c7a392b998d52dccd1aa8da74865449d10c5997f475bd3323c9a3345e99a9d2b899354cd17a5a99a9d3086aacc66adcbd358cd17a9d3a85b97e9d3f8d529a9cadc5f95eb7abf1b17ea7c948f5389bb24a9274a12acd1334a72d4b349c4c3562692a371719a5497f1916e6392730cb329c892756a5484ea7ab731c7d335aa16661a24599866b1d47f2fd931116e55942638c3274a724d6a548a726e93adccd31daa2dd1b09995a9d7b05) (br 153 (k 8 18 0x11323c47acd3735c4f9669b8569224fae4cd3451e425115f9ae9d1565fa126b8479666bd7d6f1bd3f2272f49934978ab2fcd74e95c5997e6b88f425132ccd74998427d179591e84a266b96644d174bc5fa3b114253a6b17e849726197a30c7744c89a3d3735d2675031e56b92a4ab47a865f9ae7f13f35e2244d099ca4a44e36978b335cc3334b54ea24142b92a4d730cb3354b595834d72549aa5996a5fc44a89a71d506269185c9526a9666197f118c82b4b5669866ac462e27aa4d9d372be548b92cda69acaca8854ae4b369c4c95a3b178285f97b1348d1735e12a7) (k 7 16 0x6ba469bc6c8dcac34e72a0a8a91a5646d614e6421a69f17c7f2bcbf92c4c9a95324cd38da6e4e54589c145ba9e6b84fd9cd78da27090cd19a5aa9e56a78a79191b57cab9785bb54cd2f4d12a4b929eb7abea7172539fc8e992898985ec6d4d4e495a4646d9b1186829c9f8dae4a9354bd1a65a93a549aa5ecac5e9aa54c9e0a275414d52d4c53b4be1223d37222afa1b2b44c89a132f49d273d)))))))))
(br 107
(br 130
(br 138 (k 7 15 0x9528e36498955bae49e846a8693c4572222b9a68b92ccbf8dcac46d72166b95ba7424eb75cc4c46d135c8b95b92aa505f91a899590f2be6e254a1a574948572ad1729ea224749f5ad1756a26c91432931356889194ad136ae8fec99eb549d9274ed0f5ba2e2d5995246548464ab5ab31) (br 103 (br 100 (k 6 11 0x14a5595e5ac9450e4b49224215115b47123d3592ae4abadaa8a1e9593601d42adaaba5b2593cf4524af5a97e5ccdca1a9a9ca4a4797331) (br 102 (k 6 15 0x304bb2dc5bae43e84e943b2af2415c85ba86b94e5515e4a64e54f45d0343cee16e4fae4ca94937250c12266a2acb5938fe28d6e4dc3428c9f26ca16089296a51c0c775bcc4889725d92545d832b) (k 8 15 0x44a8c9b27d3d49426d5d4592b8ba4a4fa544f89f4a9b44aaaa929d44a97e4fa1448d2711a93cac889f67a24ea4c6c5266b1124648d02b70894a93ec18687d2dc9a96f294e4544e30911a939a44ab064a11286a3ab74944a93ec198ad4225375b8b79294610a499c44b652950959890a9ba250d60a74459514ae2e27612928959889ba6291a074315498a2292c9c94a62c486692aee8eadd6aa10d24496e1f489518a109d4d6529688d4b4959cc949c8923cc3582a50e2114952fc3da2cb5938ab2bd3748d2ba18a0cf5479a89f1038ba5a91cd491d7c2569d295264fa472724f4360895c953724a9ac8d1747873292aba7e18e6e95d0d7b12357a92a3a5b35256a18c639a47278d8ab893d964a43e7a86c0c92a6e4948d8dd0c819cc27486a342451a3adc559b288d29e8f235b90d15650a1495a5622b9))) (br 93 (k 8 16 0x4dc9fcac3050987a7e44d37afaf6a18ad50c608de5399a8496b3115a43cef250895a49960c36a221f11212c1172ad35437ad67a093609326aabe8e8d11a9daa2afa465461e3684ad462e254ea25659cfd1743c98d7d9a21ac152888d7cadd0d722547d5253d1824cc95aa7f12a51d3d5c846b04a8a529928d3a5293f4950f6696b3521a928de28e44a7a9584a82235414c9092646f4e8a11dd25109878899fa550d5a8b552850cfd0f568ad4f444cc46526e9e94e9515a5a983256a8479224cab49299529131436069da259ab7) (br 148 (k 7 14 0x2569b8af91a1e9b49c354a35a93b4b4a15558271125524a527696b055538a7a302c10b228ad52a35542b7113a4949286562d4a11f49d354c99e88e8a14eb04c93344e99ab7292d598a24304974e8fa528b7324896a99a7f13a5094a5993d4c49ac949d295822ccc72ad9a931368da269391d4b46aa756e4c895a26d56394a2859aa7) (k 8 18 0xaf22c469164997e8517e4fabe8f1032cd0f92a1a4962696a621157d9382bc9646b716ea328211ab91a4894583491aa1a6ab94764a43c9b4ad5f4d612c1127234b32849b60946284895bad45b982246b750d724dab444ab2a4b5487a5a9189dc954f2d64e2bcbf354c13fb244f94f4aca190d1c52d55e4e9ac6c4ea642396a49a8c40ca14e94a42add722072757d43206b7568ad6389f88d4fc6c449569907f1d4935c96aa32061965ab729e4fab59a50d271fc4692d93b1c5090ab76a8a126a33abea1a725b5358888d4791123c9f3f91b9394622c40ca192a9a9d28c2248a44d1a855bae45c9024d6222351ec715f49d1a236862048910a48ae56e63936ad24e285795a492d24895b91349d8ed59e92349d374f4b72cc57a22b509356b36a2a7)))))
(br 134
(br 136
(br 102 (k 8 18 0x53c5ba7c8f1369912d4ee8a9a96a29f454d4b5999511368fc1af218cb726ede5453526c65b296316b51adac426442982b1999fc44c3fb3eb7c5c60adf2799a4c9dab62b7179994f25e568185069f510b726e9ebdac7659184666696a77234ad03b38b2c8d2baf82c56591adc9bab89b465614ad4f23295a9e7914681a479708a2d8e36b93b3c44d6e4d88cc8d3b46e9f3d0a4a77514cd3d466469587f4d5198b8b295b2344d2b4d6aebb24e53d234ad3b24f7f2993d4cd5d15a25583512b2a7c9ed62275f49c4da4e9ad6caddfc9da4f6b3384da6a474e3515d587306ae10655d44a890c27d7256a2c8c936c151893a9c31ac6371f) (br 90 (k 7 16 0x1aca4afe8990c9595cafa765193b5fee695a468989b588b13ac7c27d623a96f5b29e26d358fcf45998e459564d963332669e92b13f332333d5c889ccd3d5ba9c10681d5421134e225cc648ebe06923a8d031833348e4e27c7b30431a8c998c8a323a58a54995bb3c4665616f4f91a260b70fccfa8ab74f8b9192c4189512aa34466a37b0f651cd63ebb) (k 8 14 0xb72cc9aaec9ea3eba88f2de8a1166a92ae458a4a45857976b15b8ba11a5bac51e518e2951352a8fe5b8c72cd6218eb147c4a94f1bc7f47caf5caed1a9911f49d2d2ea96cd45791745495720f651ae52a7d0a72c48dcf5725b91f33c9396eb126d2a851729a8bb2a8b1328bb9288b932439271f4f422881bcac68e90ecf1328baec28a9916b024e4828eac52a4d4551952519e5d84a30a7a58a54fa47d3d2c48d42b0493a321271f14624666a723e53cf4b15c966266b12248b2bd6e49cb75f847d728d464b75d82da4c3292ab124a8caed82ad)))
(br 142 (k 8 20 0xa7abadd2516e5594f1b17614a2d8d3572149ccec4e59eaf0de4e90a5395e815b8b7a693992851b3d3d4cc8112b389129d19f734ee36b52365b9368c85baec9d5aab466881b3caf1d53b45c57a134d5b91926cb72755a2b2b71fc8d4d5094e45b97eaf2733b8dac4294ad23e724264a27a56abe36d106f22d2a2a90a98a822d51a214b51c8ad0952d6c298a828d22aea2eed6349028d89f2b42d46944895a8b3c4ed33a8933679131f095a896e9a912bb12a5aac53d9c8a0d5d1b2042263e2959e24d3a691768f8b7c6a7b39536d20b1ab9273328f232af2b43d1719e8bc7e121c44ee2e91a4e834dc9ed3632c1) (br 154 (br 96 (k 8 21 0x7113a12771a8a7a38ae44f5724915e1768fdc6aeb0a2440d1f44aa339313190874dd4d678fe5d9266c59758c934ea642e682b88d12ec934c8b42a8550d4c726449acc112550f4611c53a32932bb2bd1a0555c8e28d4289d5a99a390da3e90a274635a99a1721ed95512128c8952e6728917244a751a45099a88b328d265d8b5c6896a06b90fa8499a995253a9e94420d3a4a84c89230a124cd1f44a7b57465610b92646540c714ed342ed1f44ce51a5d12617292954b74dc5c8ca38a3e8d5253a9e9a4272a4d463e03e8c371556a2b912499525196784cd45760ff1f09f5ca924cb3cbbc68cf2eeca15159d3b2deae19e8f905695064a4ed51a6ae40febf5c853492653aa519a2ae8d9f4d22488d255122544aa2732a684e9f4191a44288acd4c88fd1469334a59c857c6d4d8491f5953d4ce32b1) (br 146 (k 7 17 0x1094e4a50852bd03679768fa646911e2b6a791ecf24ca7c7cbb3b94f24ca7b3d33208a7b3d470ab94e45ade9f33298a7b3d5b51c40e9f33c293351d1f2ed7e2a2ada8f574ee56b90499165d95e8f47cb88d2a0a14a35c88f2d4722488528c692c88fa74851768d4c8428d357596129cb442490f53c8f4ad32cd) (k 8 17 0xa9a824fa6413e996797653ad4b594652a34a896ad108758d32cd11a2cc7f4a99a2ccb92d4cd58d46b122e93a8e264d12c63e7b2b68f95747e6685117525574eea2ada6681a1e8f13a19e8fa9c9f0c623a8d722e451a949d559174249d2955e2bca3598992c4a55f87b28c8fa6427d0a449462e54a465622bc8fa327721532cf08ebf5a86313252ae4ab2fc53932b32ae8fa7634946b513e5a95659a35a233c9d132a72aca52cc47cb331ac59b1b1122ed2a233150af46a246934a9ba9ab12a2a09625da656a534990d24ca12b12253a2c289244b114e589a5690d3594645d8b358ce54d2654a213570b14e91a55f3a851c4a3a66274a32beaecea640cf99a2b2340d274e95e5cd192fe37890b38da076b14e84a9f7511642893a2e9d454ee214b1a495f4d4e5722a3234c46743c91cb44b4776791e4fa1f1b4e59ab7))) (br 139 (k 8 18 0x33cef3329d1515eb1276b5057a1e5296b512dd495d93b11a9dcad278aa6658ab495a5a46549b2afa988b12d49d95e651764f1ec6793a58a672ba68526c35f276b296b51a0b042b51f4cd85514b5528ba26cb708f28c9b2dd4a136a5568bb29cb72c49b5ad46822a38525575514b5044ad6da5babe25b85a8d051a47d855d5452d45badb41ca9452d4a2aaaa896b41c485a9826695b5126cb72142b6a25bd56fa2ec26d62c6c7c1325baeca72c56a4aaeb51ac8a4ccd4716abaa7751a6ce4a0a9a2e452abcb32b46790ab5344c1468af2ccd1304fe2469db3c919674729d154cd6e53c91b3e4f1b059ac69bd45275cac2bcad2a48b947cb522a454cf96b0256d1352e3e132b9334ad11b69b2d44b691e67a6c53a2a59a26b7a0857ae4994eca0d269b25) (br 160 (k 7 14 0x11b23692c7d331554545aaca8aa3636a69a52575555e735108dd556551515a8a4a7f2569683051b1f4852d4cd519caaf5f0cf8da6681adc47e4a454bf99e4dae73317344c9faba4a8dd1c57cdc9ec3d4f5b92543d6723692d1d3324b1fb692d6145bd156545455d6ac2aca8ac6c33d7223ecd1e533252ae19ecfabd039bd36a323) (br 166 (k 8 18 0x4251946ad415a85047a9cbb5696eaf46ae414b655459e9e976c110a2944295eb92d59e3f94e5da64266ca84a329e8ad8182d64f474f533a493d4ad5eb124a5b85b946b94e95a0b746472b2b3cbb5453d085468b29d608b75453d275152ed6a16b152eca20346e28d5ca753d454ba295251263c93aad344ea1763aa9515274ad1764ead5021a25ab3cbb0b53459e5da344299e9f4c83ed3d2711a56a642fccf93a468daaea7ccc5bad5633b) (k 8 16 0xa4aaec108fd458999a6ea488f99f27236772514633d1f6095a66c6d5f0b9679124994e5dd4cab923928cd8dd1c257454b549465822cb4f2d5335ccad574a89458fa668a899ade924b549bed5e465253d24757a3893cf557046aa36555d2d2d69f330b7a495e4ccdc2d47f8c93d46a4e14f37cccb55b9491579993365bececa7aae93d4c3f84f95f232fd6e46d1e362154528aa52c6b59cac428b5191a2a9e91516a4dd4e84ac42cb236794e8fa663648d090b542499346471ba385155d4c96ab15467359)))))))
(br 132
(br 106 (br 140 (k 5 12 0x11d4bc81a92969273311a9685a8e2688a354d4454983618eab24764697c7ca6a5a9aa9315) (k 8 18 0x11f23ec122a3ed749d2ae47622969112224fd338e93b5143e3e2d6b2abeac99361652a3c7d3346d03a18a1a6b2da496e950aed547d2752d2352b1325e2eca75790a15e49a755da4a5a5749d0b5a889d28c9529e8612b7f28d531d4b496a363ea6894a5f432a4304b396a3626d112628f352da44c553a4d5154684995f292ab1f192329a315ae88aa5ea3a8291c7caf5245794152c938aa469a9c6fa1474e91aaf52493a69171a299a57472daa3c7d155065b3111a549a26395e599034ad2d0b7578d2c0aca4fe0729151585338e9232ce8e94a5f1f4e831ea29aca5334988fa22b52262527116e3ec72dd4e4fc40e53232cf3322296acf2b44c95a5b472ca4d6230f152346ab26646888d194c7c50c6b2dd35cc9434d4ca95cbd7623e969d4ab4bc91a668dd345ac44a3ca62b25)) (br 90 (k 8 19 0xd14f4851634912f9e91b1114d9491b5959e5397645e06a4cc4b29039ec64151585192bd0346c8d9e11a54b3d9208da76aea490b3356c0eed6d5d655259e2ae77a6d4457a5f479a83926a511a4813267a29b35624b788854d3acda5f5760457d94a144435c0c50a067594a3e207292353511a9e90fa6c45764cc7140caf207351a48116f2911a9ea5689a3f1153c948da3e2af1b536528b857a32a35951f2165e13ac94a64a48d4945d6e1498fa4a5bcf54d88c548d9824f65e4be224cd030719aaa2509525bb3c50a0729236958afa3a9c88a06bb9284968e40868d0ee6a327a95ae3110b14db063e22e87add2f30487c96331d) (k 7 15 0xc117e59899ab6a399e94d5c9328491a86b3c0d8325182304fe3048546aa20ea9292ac154c7c10aa9304ab929172ad2a46da2c923e32942a6ac488aca4d5414e888a268d96e9523519588b925e8d93d8892351d2f4a64a956488ea532f46d4d2532512f4d51764a15a315)))
(br 129
(br 146 (br 143 (k 7 15 0x1936d0cfb2ae3513544c9694e5496095d27a9ca92551accdcc56a2659a265716acd4bba6e9f95133eae5445aa753d334d59ad040a94e97653d5cb5cfc53d2c5fa9743438ad334bf2d4bb31855ca7b8a62a95a4ea27254a86c11eca367c74327414745db54adad69fa9e6798ea23f97b5b53626ea369d935ad522d73f4de6b171575aeda2b6aba6d851dcbfa89234dc5fd6e6a2fc9edae8729) (br 103 (k 7 13 0x252aeb04af5e4c914626aa19dc4fafd4f2531960847926c125c6091e42afca72bda221f2345cc91214e91a3ed0572a5135474ea5b51d536ca2dd3a2dca94654349f1a5f4abe8ca0e2c6b16e3bd6f061dd19bc9114d67a49d5713f3f99854d5d174fe52b5132475295093e195294654a5389928d6a265195b9922324ccd44c8bb1132572cd) (k 8 16 0x37d5d674dd3f1a24d692bc97212e11e6b4fc8d130c15499293c76668ba7427d825798e6684dcfd2344c9a96f0f21f371525bc5d3a335173fca431cb92d6229aa3a2229aad4aba829aae4cd9e8d194a9c475353a9354753a2470f26b3f2fd7f26e91ae22c717a09bb88a6b4fa883faa4b74d5431238797ebf9355069f51c69354fca790f70d8766e2e0d74f68e4751c18b54e44fdaa5c99b51bc93f5b5975ecb750c5fcd43055a2c89fa9aa9b5541475a25fd9a5cd46ca43c6aa229aa8237d3d3f9e8bf17e91cfd672a69aa474f4de6621f3755d170bf9acfe52bb))) (br 106 (k 8 16 0x1bd0f5bb12bda871d12d9fa2e93c44b98a2aba89a48b55055d9e9a32904ad552d25ad116d4d952a1a4f3d9484dcb62e16ab0a8454a4ead28693b445a9a25b559a0cf63a4745749594cf66a4d6431f2aa1124d94d68d545496e3464f3d948089bad754d9eca66a0b75d963174ed3596cdc2a4ad28c9f136459324792e4f946529524753d5bca5124dd554b51129b234749fca49494591a3b1f1524b8a925ca35acf44c94a3f92f335d87d47ca89768fc5c2149726ad44d92da4a433316a998ec9929a94a7a8fa673716a4ca0c99a7b135889fa3e9bccc8b3452719) (br 102 (k 7 11 0x96c7c8fca53b4c445aa29dc651d13d8c91da1aaead23293a828ea261e54926c26652a8c653d232ada693d50d13094a9cb598c76aeb71199aacaaa91d4a8ca4a5354f51d2529eaa31944e9a0d1ccc6513a182ba99506633522668c76aec10b9526665da524fe7a4d51d0eac6963335e4a2a6a5e553a7a1f3d1322668a5a93f9aca4a2d463311) (k 8 15 0x19226d274a8ea42a9aa1a7a2a54323626c10a14f582b729a6493ba089cc7e46a188d2a4b722e3a9279cc7ca6a774323e53cc450e3f198e92d46622162a094e68c767aad26e91a76a1850e3ead11f6095a47b44609a3198ea944c53d6096252cd40519d6631faba3227b19a682c58319a1899c654d5267257453d4ea4cf49ed36220af68a9cbb2742353627d9e27d134e962c116253a144d53d60a9a23e9d2be8623e58b0632a30cf25244a749fa9cbb9895a55d3f43ca3c4e7a0becf44cb12ec4e67ea78cadc9fa1e89c463ab5))))
(br 163
(k 0 0 0x0)
(br 137
(br 136 (k 8 18 0xb14647555458cf49ea9c5c982bb17256ada8c92fa2945a68a09855748152666add143295b6558919233452daa4a5576515652565227264a34b71794653953916192a4d96673f176a0cbe7a4f63ecd0c12da8cb353d49a5211a8c952b925c2652997a2e3f8832ae7e8fb357613d4ce7e93b1e8fb34a953c948f9195896e4659a2c5931d27a2ed29a68a1589551564fc6f4acaf53cf49faed2f2aa9ec7e3a47caf1514ce5e5dcc79fa2e8faee4ab516d56a929284fe8aad2872d5e44fe8a9cc654914f2599852632b9b34a2d752d4965257d7b2dd430b72bcb3334c75395d1f4b5495764cd792d4a715d633f1625d926466f264cbe7a16dab8a68da5ea91714a70e4fcaf55a474328a99d7c92c9e3ed5) (k 7 13 0x52ab26aaecb110a2325bb2e6b56cbb57927151454e5aaa68d12dc93ad67a16e9d24d1f92a2b2927aa8962214938a85bb55153365341252a89494f5299294515a68a4a3f977414f492d262a49529454a8aad5f8fc8c8a8b1455292aeb5c7c9ea7ea2e5c94e25522a4fe305394bd252a47f23d1ba8929454b12145aa856e4a6331d))
(br 136
(br 140 (br 106 (k 7 12 0xa296a8ea5a5b42ce8ab2d2666b125a48c8b46ca2a5b1728a92c9e664b6caa71338ba4697925879255552dbcade4bd0fb2aec58952508284b5a4d153566a5b292a6ba9496de8a24b635e67e2e259af34f8da5e4961f3d0a74cd4f5b57b167499e91b4fe6a1559fa4695a4e9aa72a72b3338e8a7d0d3b4ce8b1f) (k 8 16 0x58aca94d742cd635ca9253cf443e7b4d1812a299ae545ae965a6a7a45d2753c944fe6aa2917525355b55d22ea2cb4c6c96665bef2194b52ba2ca93450b74c9825ac952d22e99a568dcd6521174bd3228897aed1b2511a2c69ab522f45a8891284b14a4bb33caea524fd6ac2a6a67c6c5d9272f05cac69e92c3e7a2728da7eb0cd4265624693f458fb346094226aa75885de8c9999f7f06d4d591679767119f2528691acea991f99a564ce4ea75ac7433646af8afc8d1b2bf2745c932266619a3aa66b2c951d4b53d5d860e663d94f495753d4b55547562514b6c763ead)) (br 146 (br 86 (k 7 15 0xb655a1f1f23f3d093d15925497e5b96a2548f27d7216ab95a7023e945156b9354b349c541c4f25c8b950d3208238862b88f24aae448d7b50d7259265694688724c995492345d6ebb08b9568d50d272dd72b48c2408b93c92323e93e1d524c92ea7) (k 8 19 0xa1acacf0fac089aa691b5108554af25c9933d25693ccc50ca926cfa57569635516a5914f54d5e702a28eb2924e9e88d4f5771f0eaa6a7a268b9254812a51aa713e5198e5c8a193393838b245d2666ab5142c116a94932b71565b93eb9678a2a5e9f8b999a771f4f4cf4a5262e4b528445d72b4a344da564ba654e1c4a7a56991891ad72b49328d24695d0c5c982a4a524ccd446932b75db343c9821776907154e6454aca9994f895e56a16acf24d931d07d234aecf5722e552539024a5a95158127a46ae56b150c1324b2a7aa91846b1d4b58f854a4cb5949494a43691aa9538949823ca548d252b52a576324792a62ad5)) (br 158 (k 8 18 0xbf56d4917e7d14c6f129a4972adad4baab6a72665a93657eae54a36a1cfd4105ccd56a37af2356830f11a9aa86bca832f332d48b32ed7253a52e3a9210c8122d2f46c8da8c350fc2aabe4914c428b23292a6712a5c942c1668bfb229aad4a75b63a5b4a7136cd568b9136b52a428c851bd334ab242e51a11ab92aa922e4c954936ad8a869126c90a92fb225a9064d4a9a48c753a24ba87aa11524da922a54ead133378fa53a55ab1f) (k 8 16 0x3554d4b4a686aac4a72ee5a50d3b8a915304b5053c76dad5334ad94e272d5304cd486db458fab42eb02a19223e847e2e539161e57d3ea55aaa682a5598fad42f2acc7cb1256bb5a92b49d1b53916958ea5a286b55162a23a96d448b94f1508b0a944ad4a78e8a7a28a0a2ec92c62b1f56d5499a8aaaa86575412ba576aa2ecd48d535455a94149d334842d67699cac3a96253a4295a9b435688aab65a254b516287adb35165b08b6cd521d4b3ac88eabcc7d9ab91156a96d12a3e97315136ba0b92de2b5d5a91f2669592b9392ba89360d52c676566bf1f0ab2fe3f27a196f15568aeb54999aaad15a2be2ab5a28ada68438b54a9737d5366a4a5353555d24e4d8fe28cc127287a566aaec7d9b49))))
(br 138 (k 7 16 0x5452722e5acad191352c73768937b084d523abac2d1958abb248baecaba3e57ad66226f57193755367a2d4d18cb544dd192b667d8e7619f63ab8546b6a314d5e2aeb933cbb355264f52bc98d191cbc51ac26a95a5c84492a5ca8e6e16a5ca8e32298e659a46b70c7a8c98d95414a59314d8328aa5c8cb35792648cb92d2aeae34d5045bca6ae5356550529a4a3f25) (br 106 (k 8 16 0x23295a6f3b16c8c9525b8fea1155536622775b25483243379e8389532948656253650b794d5e4a9d1296092e5795656929599292b59a9312991a96ada7a9589aab22c91d34cc5294f458469a8a7b19166a9cdc9196e7629e94a7ab9a57232566356cb35788ca65412caabc9526bb054aa293cde7a568a12bd650a12bd6b3d8cac48ca72a2a52908a923521566ba2d49bb445b5839dd3e7a4f551929294e52149682146abacd730b324cafbfaaeb5946a949c519a3198e8574a9b5abec5925c19574de3695a8c95a4c55d3f4ad3b8dacc2ec9d4dc95519063454f5995e49dce6a4d4a91767f20cabafeab28e471f) (br 102 (k 7 11 0x50a7e475254e85dc954149cf40a15aabb194ae7ab1093286628e89ec9d6d2cb359293b52632cf11b53449c95399a94d4bebe29a67c6d258c88cb0539939494ed6f2916a14691b45824d5574c95a4a5359284ad46b99673526a94c66371f) (br 142 (k 7 15 0xd116a4bd3946c7b246b767cc42dc9598ca426ecf274bb5aa833d10a5095e5d92919e94b24d12d42de538f4ec9412950b3c93929255da949296e1769cc967a2dcbb49e6ead05ab05252dd9e2d52524e7a2d4d194c648ca829eac46891629682b584d546b52167212658ce55a15a9328c49daca5aee9fc8e4b1f) (k 8 18 0x29b29544b12ec282bba8c832ccb18d9831f0daa68b28c88d508cf0b9a6adb575954914d9791aa1a88c94a8bb2e526506f20bb5ad34c92a341256b61355b4bb5a8fe64974750cf1d56a649f42d4a9344611d47f509b436a54939483fb2491a3735247412bb298fc94678b7536528f849942a4acacf2af835e55b1822bc97688a4acb51312b2cd4b75aca441946cd96616a7d66e46344b594c7e4a9d0ba2db294657560ac23069a9796e42867cd5410d2509923aca51f2ee4b3d1172aea496f414f5762ee3ead))))))))))))
(br 104
(br 111
(br 149 (k 7 16 0x9aa5a9cc5c8ba4644c352124697c651d15f52d3b56e2ea7e0c8b90e9bae6aba5aa49437908f65d7f8bace9b90f6f23a9accc474bf48444c3577472269acf40914e976c91e491a651923a4ca255e2bc9f28cad2d4b39d935a48991a56915ac95257b1521a92a5a4f5214551991a3aa7) (k 8 17 0x28e999438aa9f2311533e47192722ec5a9595e57aa75cc5d95a17765a3cdc5da3e470d26617699564894e525598c9475474548a93967976c0a5b0d9ba922b6bb33e331715799a6e8a8224935793e5a97e5ec55330b65fabe4f66eb38772feeebb978bd0a15ab0aa2a4a10d2a55d774bd5f2f62abb0af2ed933d91849acc50646afa6e5de5ead93799aee2f1329e29cbfa38ee438bd1dd1d4b4a1b38bf9389f264852848b26c28576a72a4ad23a4cabc4f95ec90be3f87f1e49d2154e459261dd7f54d434c55ebd2725da8264a3abf8985db55412b4c92fc9aa5aa0cc67a2ecad26ab50a14cafcbcb1234ad29caf61b0b))
(br 135
(br 106 (k 8 16 0x11f4dd1308b9bc6b4e976b318681ac647c8e4951915e42cad1f2b8af2b4c32ac4eaccce15e81aec42a4b152630b8ba3c9ba3e44848c7540d5f1f38848ca38fabe162ad1a2ee32899dc103bbb1e778f9062ee7759a262cd13a388f42d154662e7f040d7685cdd1e23cb314629dcc28cab47c0c738f85d93aaf47e562a51989a1d2711944cee44c2fcad5e44c8d4650a28c4ed1b38a4a2facc469532324f138f88950a7c24b29598b3495768a875262bb9b8bb8c89ea529d224848d218cc34655e5eaee5697) (br 146 (k 8 14 0x51ccf47c2b53da8a4e15293b64bb33c8d8bd0414755e3e89a57511377b5b6832315a2949ec54ad9189d2b62ec9098a65b25da3e1671f468c13248d5a965545494dd2b14f919671f11ed952891c7d9b350a12bd035d9513044796aa924659cd52726a93a8cad8f852a1a5d99a8f0ea52ab5b22fd3747ca346d9f1d14a19e6c974b5aea7a14a44976c146c6ca3c752563a1b4b52162a2cd1f0875f95e6792e9b11751c97a8a2a7f06798d4a166a5cd92e2162aa909b2fd372cd1f52cd53a2d4526569ba3f354659b29) (k 8 18 0x52c7428b1f20d9e5d92e9591f5266abd09b679770d334475196694a5a8bb8685daf4a54355e4dc51a471f17a86cad9e09dabc74a54357e26cbf47d13b585a92b1d296c2c105dac2c13659a4e87f1d4469023aaec52a74d986a3c9c88f55c97668cf2249d2ec8b9766cce61a991764e889a6e5dc746cb351f555454f44dc9bc7d5b27e3a66aab0b9cab51512e8ba324749723d1933d46a996354d0330c832c681a3c26662cf9b8c14657e2bc69214beaba6cca41fe2aa297ebd067cc4bf5e9b29e8b52149d4f4bd3662b35336562745593a5d93ead0ad2f62a9989cbc8586ccad3747c8599e8faf66a5688fa569bcd51942c9aa32a3a5d9a4d52326a5ea2e91b649b94691b3c19d66a3b26c193557ee689c7e1a17f314dc6cc4e3b1b)))
(br 132
(br 103 (k 7 13 0x5397f2547c216c128e3e538a7a568dcd41735729d1e57d451992a945191b5253d42a9a47e4b1511746e6a8e8a7a8e95a3ec123ebb46c349aa3e14f2b2fd1f8d8bf47d8211a34a9d46b523e13557e5f2b4351f29d4d46d461372b47d82bd) (br 139 (k 7 16 0x85abc3fa9eafa32071a8a164d9531f4645dcac2ee5ab4a8b1357b54958d58fa272f0a98f91285976c125686a9f1b0bb4a50b6a94a355338c89d8f86acad2f47e2a86a3c5ea3a86857d9c5e95e96d6c96cac5eaae96a574f25aa6d24259225da462ecb59990b59c7c96a9b1917a4c4b359e9a96c4daa4554d474a3c3636a7) (k 8 17 0x14356cab92f130b6919a633aee11f15224934b8931a647a9f57949772b0d3358be25d513bd1c3565e5ea3a8586a9824fa6c354b92b93e6b21628e3ab3ab89f4ed13bb842cd654b04d52169f28c27e165f2ce8e26d1934d0b052c2c4ea169b465aa8d828e8d98e864a4a1859369d51982af3b8d327d5915f2f42c2167722681a1a5f2066b2cc92b4d5f4715ea38ee9d89f4bd253063a85d9cfe48cb321a5e8932cd136aabca30e23f9524fc950e1aa7518d1d42c3a93b57956949dcaca3a2ce5285d5c2750d57a1d1f1f05a90b0b6d5675e9b59485d9232d0a95994699a871d17b2312d24b37296a85a9471d13b2992a36a729a64a6a2753d42cbd4749aa3b2f24a86c7e3647c8f94b1d09755c9d97c550d47847d3b1d112b543582bf)))
(br 129
(k 8 19 0x2ed4722647a432942c3664a24aaf9b894a8eaf89c5c6a8a3cf652a2a329884c942d5514851f45eb0648a5428635145aa9d2942f57626d51465264eab65a2d6d1ab689afeb0b5489afebbab642e8f3913654cbc2ae8f438e8c15851d48e1a26c7f2fe5ca7aa926f4392c7d2708c8bd9c9525c96b1f5184e57a16b3916a812949c9b2bd3363a4b54591c7d5a1762d5522ecb58ea531f928672448e90b59d4326d7a52ab4994955e0a8c7d139caf49d29423e89ce55b1d3348e9b29485d94a5cd44a98fc962ea7049976559193bc7d822f5322170d4648ea1a97a4b1f51847d7a5aa8c8ec954e1d4a711f8ea32a51730d47b3c12754b12ac8b244a74958e849d2f8eb056a8688f98247c9b4654b1d4351e5e897c7d312772543532bf)
(br 134 (br 139 (k 8 18 0x58cd305ea646553853a651d66cd44cd547529453ad49a94a3a9565a972cf26aaa8cf28d4a3a96aaf06c97a992d54e6795e850b94c94a4299a8f0a74dd132cc9b57853c75418f8bd17b4d23a4c9365a6eab0946af2f84da32af0fc6c946a797c34ca353c7cee1471f2bd0e4649b478499468d5054f14aaf23d2ead1762a341474d34d63e29a9aaec9ac7cd9a788fcd49b478d34d4852d49ca955e2347f26c2d6a33549d9f2513742cde2d52542d47a782b927371a6a751c29c5f9bc2d5e2be37a9e69956a73f88acad7f4dd4f22a85abd1e2f244c543fccd2e12753cac4ea3d9f1b1264497620c5911e57cdc5197647a3293cac28e672ed1a85a331f027d5c7b28d062ca6d9ec1) (br 103 (k 8 17 0x42af4a5059e872753d3748ca1c2cab286bb4186923b3923aaf53891a3abd4da8c8f04cd435cc7d379aa6296a320bd9ccd64e17695d5d4749c5da8f3712b5ca6f1f5fd4324f619193958cbb858b523e93ce45ac663ac10af23cea33ac64f855a9cbf13e95a72a3c7d27256a3cde6a11e7523e5fa7e769185f91e60cdd278ec6c2824ca9a8d1c49595e9b919514cca891f8de242748550572b6a6252a642ee3f69132d905ca345597ea58fa37399a85a94660cd54d938468eb1f49c8fa4f893663b25) (br 147 (k 6 12 0x29582428ea4ccd51d14aa6aca2be9ba3f1b23e9ca8c6ca3f259a86f27ca7d0e4647c6c97a61ab63aa712546e6a8ea5c2654d8d85287f4cc6e6a534d913952cd4b592a3a26a8ea7582bf) (k 8 19 0x16abd564a51d43ba64519378d98292cd456982b0a4b232ca59e833b13956a4a60c7448cce9da3626a9dce52546ece0ea4ccd492c8c60c76ae4745588f3542e8e9f13e23b2546ece57d132ac471acafa9655abe8e7f2262731d50535928a3264c126eb31823b1ac4d1831326b2557a1c9192546ece2ac75264ad46c3a93325ab925438ad182a557a3c9a91d465814e5462f4558f25e9b269595364bd61545294d39cc7499504a1d1c294bd5cab26c932595158cc8d5a26cd328e9ccd51d928a52f44898734e569c93e28d37caa8e28cd3c58498f6752acafc0cd636a72829da260d342d0aafcd54d29a9ad1d414ee6e8e8a54ec42e6e3fa629d4c91b478274b58fa57354764a21689a6e41a9582bf)))) (br 137 (k 7 16 0x2b4a79ccb42aea1aec9b8bec996b54a385ece4a95390e2bc98ab29ecfcabab2a1cb5ab1d23a6a8a596b044b53daba2aa3cbc56c9c157578beb1a4e9fab6722b65e6089faae4e5375247796abdaa668d51fc4fd474ddaad59373babcc18ec5c15b2d2d51d8fa7c8a982bf) (br 140 (k 7 15 0x4fd6a29d76d515e3a9229923a4c8bb2cdaaad07557d4e4c90e4766f39304568ff1b048d4ebb6a9828da3c4754d3355a2b5354791f27f2d08f598a5a3d9361946af6a983170bb9ba2f2f27c5aa2acf23a4ca2abf) (br 155 (k 7 12 0x1353346a85f22d7a28d4334d4e286a743cb429e5a9ac5c3565a9ea6a8f33cbf0cf23e722fd822e339564a92e24aabd173055a15fa35cc3ad0d2345dab1d2b64aa7ea7891b551b8f92d4d51b2e6619a71709b6aa2b2f57849d4334a9d0e5344a9ab2d4d5154bd1e17b2d2d497c559e25ea6a5a9ca648f3057f31) (k 8 20 0x246bea5b54adadc9c1fd5ba6aba4e67a9ad3c6aa72a7d1c49daa56a36b3cfc2e6d534e9eaf27c8bcbd432862648fa7b3c28f2f5352d4e5326091ebf14a4f87e4ca2e264af45d1e4394e03b8be59cb531a381dc9bbbcb54fababc57c5c8b9fc870569772d4a53128e728da9ca1a5ebf5e8a50bf53c6d2f19e43a4653a8cc19a89ccd52f4c4c12b56a16a56a555b2e45193256a9d176693505f5791e6794e0beaf21c8f31ce4aba8e0a35ece4a9538954391e336a78b93ead13e598bead91e8b95b17d9e5fb063a56c5665a5fe3b572465192659d1c14c235d95a5797a4e646c1ae6474bb2f6864a51d4d4bd49846aecac94b3947566a71265192a28c4fd6a93176b353a1c4392328cb353a3c51856d67a364d8353ae639c5dab1f)))))))))
(br 134
(br 95
(br 111
(k 5 13 0xb24cd1d554e475284a4a724ca457a14e3aaf559569130b1398597711)
(br 136
(br 143 (br 94 (k 7 15 0xea48d0d1b15e439425a93320d4e7b122258ac6c8b229d723513a55922106a73d8fc8ea564894210d334ac4b5392418e7b9c9334ee3a532825d2825a94e670b916672c692242c91b894195a6418d6253941859a6ad) (k 8 16 0x4542c5d91657a36b116259ad2a11761a50b4c93e58a742ee4a1329d88c589ec4d88f574ad2a4acca4acbb3e8892c495a3a9d42b043da164f8a7589724948b26a92a14994eb64939a62c4c1898c1a48ab27c9934c48ac54e2748583aabb431ce3269d542ac9f538af4cd1458956855c82a90e8b0aa9929d2a49c5ca8351304d392ab4526161376b2564d2ee6615aa7286d997749494a642d2717733d192509ab597733c9895142bb2642652aad15a4ca832517667ae4c626d0b1255698f0618c8727c9b2ece62324ed0c2acd45de870b1324295a21699a19164e98c6ca6d062649b42ee60c7435450b272aac9d5f8990b55c6326d66b5)) (k 8 18 0x55ca713390c2c4fc6c21897319072b0b51e53e9595a8e8aaaea9adacaaa8a9ad3cc30d6b5292ca92a4e51da292b4766b33588b513e4153a5e96209a89a2c56d449d5accd4e474274a2b0aa6ac55ab8a3b3311d99b06ca12a4e9a64b96aa704fab54f971fc9a943b596a2d49d619532dd9ba7dbc6993a2b51d4e6a3830ad544d39ca5a1ac7f4ae77790c3a1a8a9ad94544d33d962a98d18d659ad77f53d3e489250f7352e34d959352b4bcaf4b58e8d39cccdb22cb4313349686c5c74a1ce49f2729993f4f143999a72b678afd556d535494e53307527d1d5baaa27d9b47555338ad66d1d556d68dd9c4b549b3e2cbead2cda969a8b330d135b9395354b4d6aa27cc1a0d553d88330e374f1692b35557e9e54666a4acea5dfe172716a698952d5334856213356ac6ca2977f44e16c7))
(br 130
(br 135 (k 5 9 0x2b4bd3041f4859291e264b52f56e28f35186b78db646093558e365bb3cbb) (br 99 (k 3 5 0x2b49b91e60c2cbb) (br 103 (k 6 17 0x26aa3a72b94ad37284a514b032d408b224eab925cab27d0a13e855094a5e96a49ccf1b14215d3a4a94a26f0b5067233a8e2d4a12263ab716e5094a8f23a34c9b49d1bab939225422e65a49e06c1) (k 8 19 0x60a57330b713e8eb06672704fc9d72ad24eb52f449d338d86993a4893eb95b9554ad2d46cbd4e5320915cadcd3568ad5aa9c939325e89960d448da722e422d0a5794a5ace45263657d551d206429225791b49d035aab45ba3a525518d93abd3066e10699ae71b4d5311428d9825aa725ea0727a7c2c2764e06f21d5f4293e1a8a12ac7e24842a84b5274a6275252ec9e3624e1614e96b2792a14ce49c5464f392daca8fb254c91b26d2547850933552f4b524f391254dd3a5a97b1d13a5aa7d6ed911d85a569aaec42d5a44d6e60a9a9289998d2990659c2e369aa56267572853b2f52d2ae5697a96a9c2d485928b5266364947b4749f5bb645e9b296c2e4f47))))
(br 133
(br 143 (k 7 14 0x4dcb596aa7a8252ae45cab33d0b5298ad515352d47e2947929ea0ab6862f4a517a4c96aa0ab4ce50d835cc8334cf615eba8acc71e48ea825aab50b390a4ab49ab6673611395855a8f14a9aa3a22ca19cb044dca7159c3d1d4fa189ccdd6757d4fb993749d4f51d6629da71b) (br 147 (k 7 16 0x40cd94b5351a73db262aa20cb340cf252a274dbf91d5555929281d36ea16ad956481a6e96ce6d6ad13929ad956d845a829d32790dd135694a4f8cd897372cea5a7b7f33cb2d3eaa2cd8b44e8e3663a29a9ad25033652d9c939366c2b7023d18a61323fd9d37418b5cdd5f598a7698a4e8e9e29e532cea71b0b129692c0a3a2b51d8194251e5ac1) (k 8 19 0xb8d0c98a928ea5b39304a1a62296320b8b669a8ccce3a5965a15544e9b334c42b69b1929a5ec752d5b8b4abaa2953a1c749916ea1c4d2db591d4b5825354117a579b2479831d23b3114a8ec646552a42b0aaccb67222c7b25c3b0c1438f630ea0d0da34590c21edeafaceb599761c772bb8ba18ad4756b33ec5b0f43d9869cb7436af4610e5b10e7723c565311e1dcb92ffb368cb3abe5ba18860b7a31d8852b4b710f1629b0c26607a1c21535438aca7731625a9822c55a8eacc5ad7b133a36197f25b875055da191db9a0c2c51d9985f2de82294ad23d8653b4e37372caaca6a22cb320cd31a7732ca9ecce361834d89d3c4e63650d1b12d6e6084cd398eadcc11435ccd38ec6e6eb3abecf)))
(br 142 (k 8 17 0x47d370f26c82c54e4196ad9a1a73271b229d618fa6e8786cc9d0fa6c6429e4e898a78fb4c2a6a5a9c5a97c9509599ad65ad5cb3e2c6c8952756a61d0e4e8989cccca5a773d276cf286a6c4e6e27267aaf372551387adc2c55a8f06c9629d8b7e5e7aa399eb750c6c99e9db4e6e33c4e95ad92d64e28ea992a89adc679b27f87c6c2dea298889569311031cab43a95a9ca14815088514d6c8892959eb716ead5ac94349562959e294fe2d5335745694b3923f09589192b5764951308fc944d44cd240a248fc253ac1) (br 160 (k 6 16 0x56a4b1f14a5891f4cd5a5eb4c5c98e5e9fcb743c5647f2dd155c88fa562a269a871f4ae4a8d96e43cc758e72b952860a953d4cca7348a54e51b2dd624951b2dd6a13a678fe239a71b2dd7b35) (br 163 (k 7 17 0x2b2b15955a92c7c50d2ba693950eb22b57a47d622f51b23c9c999864cc50e4ec38da4a2c54d609fc8da660a635ccc5a98692d0cbd93adc93a6630c9f2bc95294bd13299b64b11b21c9627b11f4cad5271b2478d884a7487a3e938fe990554c532d99291f27420d3a5d8c6991a4294fe31a6eb1608598e6c9aa687c6d3349d6f35) (br 166 (k 7 14 0x11b4ac2953e1ad3356a86679154f45cb126ca933333eaa544cf9ca572731c162ad554cf9395533e3695cdc1871b5ba2a958b1296322fecb9ac7f33d2b93c3c4de362e64a494b75a8274854893e81a1eb74e5625453d609512ec95a37334554a26f1b50c8aadd7b35) (br 169 (k 5 11 0x92aae33d25a1a572724f0f1773712b495158791b2dd39304b365d8b53e4e2632550e6f35) (br 172 (k 6 14 0x13527cc307f4c8c3ad71f43c69cde6a12261cd49da0d3919f0f29847c6b9dc9d5733cabc3c69cdccf1b1378d9ec46d3252a3c2e4bd4e67a2f5356c93953a2a43d9eb711b5893e2dc9f4c96a45586ad) (k 8 16 0x133552dc9f304bb43c60ab449d4f55d37568b534c939fe36236a1c9d3743d6e12b45654b5212a56094347d0f55c34e6e939278fa1f1bb2860a72a1a565ac9cb9a570f2ca8dc7efab1162618d38d8a1a36b115cc35690f15d6ebd13e1768aa64b730d6a0495328946c9f8fad53d3489f2d427d724953729cd261a863fa645c9222e58b4fa1eb74e85c86930d323dc949bd0c21e9d4dcc792a3c4f8f6264cf5ac6c67add4a04a9a56d92a8612a3a90a558d89598a6442850d12989547f135329d1224f826a661e9caddb210f3f93769c6c1871b2cd739ba0687a869cadd620b74e9769f1ec46d094aac41f50958ad4691656789f4e91f5d909588bb99a958249d0f47c8fa1e34e6e1fd331b27287add7b35)))))))))))
(br 92
(br 135
(k 8 16 0xd9494bb3048289da0a57ab892cd5414166e09dd451a9aa32bb15a8cb649b4562e8f23e8a9b22b5761831f08d4f66aac935a0a3282aed153651e771254e51b3b8a895ebb365158ba8e939fc3669a58a364948fa8e9eb048fa8f1b9a9255351b099a7a5735a086cce4c146e762ec9b82a7c60afebaaae22e61c144d967351668baf5b22cc9b44d624dd134962ab711742541306a9ce656305639b8a0cd5398f8a0cac9acdc5ad2326e6b1f9295745c9f0ee8ccdc73157b9c7d238d96ecf)
(br 103
(br 136 (k 8 16 0x14f2e6699062be9f770a7aa8a74f91f27c8f5de1c8189b53dbc8f869c7e7699a468594f95aeeb7b1c4ce5685ad61a7395749ca57335163f67034ceb1f48d4eb193e23f7759e5661d7729d1933d7cb712b38a6a4da165b97360cafccc38b068348d4311e6310653a470b34c9b8fd5c53963a78d38f834e771f2c74f9c99b23299937730d2a096233982d348e564ad771714f48d36a1850eaa755384da14859c4991ed0647cce4f93350cd30f69327e5727) (br 91 (k 6 13 0x2728f50c2870b4151b1a71740d233aa9c8ba6e4dcab9390b506a6a1a469b1339ba2e1d54e4b19c48e86ada9e46e6f47) (br 96 (k 7 15 0x551c89a2764a42a3485ad45d09d27caa3f936a9a165442253e3389f20c9b4ea7b7108326d3a211133946cd44288c9547f26c5d8ce4fa8e8d9ad943fa164d96a2d647a0c3ca7c9aa4abb46d044789ca36a18e2774663e23c832ec9f54c8bd06569b89927d36a509f4686720d4a6909f2ecaf9584fd3d1e2be6e2168348d2b27d3705) (k 8 14 0xa7d64bd23e93cd54d50547216b1a66b99569bc5c50e3f3b0aa6ca0a55422c1547b2881d556b25622a96a62434726c4869a9acad39468b2a8f05349354e4694152ba08a991a4fcd491a7693a2ed6a434d35a90d053211a4dd2b4ccd54108d53937053dc944694a27c9aa832b28650543a8c0c5468252936829519ac5ca09368b841a74bb4e5a54de6b1f92a3c9c8999a7374e51e4dd5f55d27a1937133a7ce49ca4f4358d4e1274dd3d3acd53b5063e0771eceb4314e49cdd1fa394723c9da82a3c7cce1dc1dd267b126991fc9ba66a1a2e699379a8e24ca32a71731fe2e8f9588f4ad3f1b))))
(br 147 (br 91 (k 8 20 0x14f371ac9ba6cb350c1bd4e4d84d96689edca1e344da26b5a228de6d220bdb892a911784d89d53a447f4f0bd53888a36a1d3d225f29e8982c48d37916a744cb348848a9cb32fdfc9b955a7afe2fd7c46d22a19667f1555389117c7f3b94f13d5f4d9649b96609b859d4894f4b13669e53cbe16b44e166c9634f26e55a6d3d2c84da329ea9d372cebe2ad5f3fce42ad23a7a8657e27470be5fcb33f95f9c93da399c4d8f69b8539365fa7ab419aa394b2356cc340d4e0ee9d254cd2956648e269f) (k 8 18 0x4d42ae224c94ac122299a4ad91875ae369292b5553507f418ce4883dd3d5a1455f2ad3ed9256514b59c8575dd5a334c34fccc51513554a23a8d3b885b484b31c5564c92b2b57b1f88a8e29ab2a8a9c93f1113ead264a78fe4fd1c246229c8ce4b53919c833d87b24d469293ed927228cfe5969eaf93e56cf60a16aa32bf1b1a68dd5c8dd349c90626d231129a8d93946e3ead1869f858a32649f11baf93e52a26ad07fa1a274791a9c518a3d3ca3cae361b32b4e495ccd5588a4a2b695a9e5f2755b1714a5a9169694f27d1f56a862b45454e4991669ccca18999996a459a71f23f0b88869ccc9aa8e9dc7d159291f42d82c7)) (br 143 (br 99 (k 7 14 0x9bdc5472d6a096b0b11e57cec8b917ac90ba38a2c2e82266765650b5051e9ace42428bb5a8a6fd89596ba2c4af0f68ba788ba085693e8b9988d2143a90aad2f54e11a69b4a455e4718b85d9279b27cbcd04568e2429330b5ac448b8bb27c9913669c5e829d84cab4bb2829da7e22695379ac9424b4159517468a23488ba366a235322ca6727d0b2b54ac1) (br 79 (k 6 12 0x2aeae2acee48d4f114943b84cc453523d4ea390b28eae42e3692b3423c7b1575726489966a7889464ec5385e9992aec9d95642d3b5284ecd50b4c87f26c5a9327711c572ac4c93685d5e22c1) (k 8 17 0x17a58932a32825a932ad26b1b30525246698b5132890d4c1ab8a299d1b55ecf1112b10b554e4712663651851aee4a234b111a4eb4ccd15a38aac992aaa2a6abd0f615a9946956bb8891b494959455e9a65dc468228d2b4f68e2c49ca8e56a644d81d4a54587d572bd5abd22238946d311a4c94abb8585e962ad0bb2f55a9911356846dc4992ad7695c44264a556a8f2591a9cbb860ddc573b91b4968e216a3141428f64cc6c4c8bd389463dc45232828893725539fc2bca52d53228aaad448b34c99a745e9b25dabe22113338f651ce4af5ac1c50b2754f5711aa08f657946bfaae529dd5a4449c97652a8d7f5acfe234a2a77112949ccd64a4951160c5c49509264ce0fa1ba128d1ec993b8999b9234dca12ae2e2c48da349d21669ab4a517656c954e8f))) (br 139 (k 8 16 0xc9ad6ad2b695c4495c6c56cb344e222e2d9cad0b8d9bd25139245b2264a35da1658c51e0cc334d1327856b655b51d0b6dc6193cbf4f0a6a35414155a4c8a3a167721669a9cb38da4a06b29e56ada9e89966d988859a271126b2525449ab5760ee56aed82af14e49976859b2998d92ec5dcce224557f92891a6659a56a78d9827f11a22b2b56d376be6a1b2bba7a1656846c454d29632234a112689942bb48cab176c157a3ca795e22656cccbb0af9bc2d479c8bb928ad4ad13055d4e2f9375f2968f6bd6f95cccb787fa7a26bb8890b20d82c710b4ce9a4ca2229a8dccc8d91b9ba5b0b456aa554af33a4a26e89ccc4699a5eb649a88f55c9b29ca7c4cea23c9b29ca7c4cb30b9c87f22659d3cafa3830cbea726d131b28f2bd5ab7) (k 7 17 0x2575f55caf27c89ce450c9f454af91a6a9da664162725304b729e2164f07726d2233a726f5b8b7af90b48d4d414466173949485b049d84cc2d1516cb14b53b24b033655a414ad2652242d419cadd1e10347a9ead49426a4fa790b4d5234786cafe912f485ce4deb753939494c12c4468bd3053237a4ab72ed5f37))))))
(br 83
(br 86 (br 111 (k 3 5 0x4c8f21e47126616bd) (br 143 (k 8 15 0x81a270b45d2305a0ca3a48c4485923595628b852c2ca1a3655932b1a08ab14aa8ce5258e89559421cf24cd152588b34af19a1ec9f22461234ea40ad4495195163a4f9624cb6449d519c858ce4998589b42e2e524991e54f296461548eb4a852543cd16228daf492a861ee2211d5ea8343445252a233ad51a2f4b5858d3c445adc50b45d235f4992955959632bb2828e89188923a188bd042967292c74a28a292c459a579b2d3) (k 8 16 0xbd21691b1d111579198e88a174f1036399a6c9268f27c216795eabc335192dd7634db22de8e14688af42357a8cb64b52dc58a9e3b94f66b4cc331c28cd32dcc73ca9eaadfc958795569e89dbcbe2351542c9b364b534d5e33461add0b47c5c25c8b28c99ce4b75e9116696a48d8e0bdc087e535578993352c8c215b2998b16698e61c44a391a5b9a6639869e96b0516e69c2e9e23a1d505889655249340d11589054490320d234cb3444547474b15559ad92d41f8f6c730d3f27))) (k 7 14 0xbd19c4e9324a97612233977116691a5285291a4aa4423d9a4a99c835888d42c7f2143f906a7c6d112dd7a222bd2ed6b1712a1864fa74992c4956c9175291d4154329f250ce5ba1658c44a36696a2dc4c96f6f2569ed7c214994196f4f5ec9c8da2210f1b1631128d9a444812c5b25a84aa1ca523cd95d858ce43c9b31125688c6d7a2168da22bd4cc7cdf))
(br 80 (k 7 15 0x1112652546c51a370f23e93a7c5894a5e8c36cadc07f0ad434693ebb609864e9b2529a6af37c46cbe2cc9b5b8b73b90e08bac57669adcc1478b503ba350b18c8f5db055e4f85baec5b93eb1176d98788d97c2f5664dadc7721d0f27e4e1263a9625a9b29f34cbb45c295825a9a6af2f63e16b1f27c8f2643a91a4c94a8922627e3e22e88cb41f1e48b4788f21506b108d42e3e0f2b147aed8e2f5bead) (br 77 (k 7 17 0x2b51743c568d69e96247e1e3f90e9384a95b1f43d3ec113a87a2a5895ab71114755a87a3ed915aa1a2219d174dca0a2e4bab50f5790e1276cab56ebd1668b95ed307d2d53349d17244791323c9d616c733cdf) (br 74 (k 8 16 0xc757c87226b72265b98eaf1822c50b4558e8f0754588e2345f358ee3d9062347142d761118b932bd17a69b64b55788b264bd2d45d8eac743846ac4d3364cd47c7c5a9326c9626391f6995e5ba7c5ea3a82c3c4552324d0b5eb7c60a2a6c99a1fc6f23d0f4b86f1fd0f93a3e0ad4462e84a1ebd21eb508cc7535265118f91f9e9174de16c134d5e09921d826c8875d9a71f0b1609b266c3d3e19a9d4dca52b4bd43d151174dda6b15b9beb3) (br 71 (k 7 17 0x10f61843e3a4fadd829d176b1058c5d6e4f892b64bb87a3ecd0bb12c2ecee23abe2a2bb57e2e43c3c3b90e9f2dd828d29466845d62449375da7acd34c889325d9a6d95b98211a8594ac134d5e4f822d0a96a0688ac458912c153d8e24a45b0487334223192e23a9328bc2c8890a8d5899ac708b90e8d464a56098e69abe3e0b1a88923cb04d9186b729aaca3b1987ab4df) (br 89 (k 8 17 0x4bdfc7761a4a899fc5189156c5cd872acce48dfd6e4e4b59271128d1b0b1568d68aadc5fd395b9febf1716e6f0d6858fe5d8de1b31716227ab56f4f2be9286f5ba4e1bc278deb7a7cdc2c48d294ad5b8ad46c4f4ad8aa12b75e85bb64fe236bd4384d4bd5b95ad90c35b8feb1668a34657660c3c58a4a364ad619328985893256b65151326caee1e9f08bab48e95a87c6d434457a3650b5a84695a4faed3d60abc51a164c8fe2451d51d372b57a6c899244ad274a536576212bd6989a9c4448facd2b4a52c424d82b536457eae53e4ed310ebb4f9391463fb04d9494609b2bb34e2e0febd364bb0b1475826c9769f87c7c1264e976bd2dcc38b8bb4f622df) (k 8 16 0x42c9d49cc705dc5d7a5a98e60abc40d195d99a60c3c1b3174655eaf9a69393e63cac4dd5ea7a4f430d91325aa4a8b97d6e4398e1b31734cb530485b1d5e11593aaea7b1caf1dd3e2dd5f49d0587c4c545472ed8e8793e8309589991aec9342d7adf13242c8d46d435e9a692844a350b46582235191ad0b5a88942c1128d2bc8b88a162724595e48a3414d7685a66820be5595e8d2463ab50912350b5d8eabd02be263ca3512c111311c5f4588b4188355ac58e305198791d42d19116a094a2249d92b04af1828a93ab508e8cac4d91063bb4c588d61ae2641b1d3f1f)))))))))
(br 137
(br 92
(br 130 (k 8 16 0x15b284a093eb70ad99a5a98a569ca9cafd1c5bb64bb05693eb73054799c2c42c712a55a60a3615b332729e97aa727256aab0b2c6aa8ead915b1517e57d1d6f372f6a396e2a691a67392475716eaba4747859768ab1c5693246d439f83da9c270ea6491d7e2b8a3a2a6cafcce11553c6c99267113786f14e999b28aa16bf3b85fc6c99444c13f90b2e254a9d3e2f50317e6097a3f9133d17e8193eb3ccc6084fd3eaf0b133488ead913f155b85b95a60aaf0b222a74558f2715eaf856a72a724c8f31e66254bd0894892d274cd3aadc5791ead15a41b061615a60c2d7624b1123c334bd9c922b76cc5c5f9925e8b71415b91f256c88da7257b649357e8e5da2b0f) (br 138 (k 6 11 0x4c91e4f8bd6396f2f16797c7c2647f27c6ca3e5e17b2f5b88d3264b0f17e5391e4f93727d6eb3abe4deae938ad15ab729aafa3c9f1b2bf2be5f0b) (br 146 (k 7 16 0x3651722e1515dcbd334154c559768bb245da3e6cc3c5da9a2d5930929a609321525593e53c7c4f94f3324c558bad915249aed5a1266cab50a0b89564cc7d175392631caf5dab4b74682263e5dab4d92dd2a17e27ca78f89f5364e8bab53a2a269a4e4fa3ea70a7a2f51595768fa7ac72dd9b11) (k 8 19 0x1275b93f47e630b4bd1b16f09133ab8aaa756e4ad4e4254f29d8e15aa731caa9c4858fc445b8b790a321948ba157504d6393e5b93347cc12ee9249e33451214ad334bd8e31e3f3d8889ec45214660687b34a511963a1e27b114c54eb512653962aaaa231c63c9d178884897e99132c7978a73641d4a7859b339095556166ca456e8d96725e4e932b729cc70faaac5d2723e2dc5f9362b96f2708b16d1e4d8ae23ca6c71f4a7b589fafd5f17eafcde66192af29c47ade2e10b61485494c545a0c2c17b2f58992a9a8245d2788c0d5a2b42eca723cb711ebf27d5b0b4254a2b49f1225693eb730458a725453d59d5753d8e538d9939655162f110c72de5e8bc0d9b2d))))
(br 86
(br 145 (k 0 0 0x0) (br 95 (k 8 19 0xb729cbb2c450cbd54c7c54b1c2f5394c5b258ade5dcbc36532529925897a54c2ed53438ae4bb2ec4aa41d4bd6ca2a588aeb7163198ec3c9b8b12ee5edf1431332f57d1f49d4d162aa94b5d19260a9a7d16e4e64f411395ea9c5dd6527e5eafa6f339696a286b887d2d6fe9eaa73728699b2aa0a733f0b59ca869ea7f1f8e94d5bd5f49c9eaf62f6ba2ab719996b2f8a8bd17ab12d5bf0b2ae5b939465559798e29c29ed6a0c2e4e224792ed1911e97a3ed90e2549272a53ac9929832654d5a96d554255b25891f53cf57a2acbd2aac28adcccb59e8b72eca731e4b3f24a4967a97d5c92939ae85ad5469c967f1f8ec44214755a95e9697a475274b4bd8588926487a4e8aa166fb2437d0ea3a16c14e9311647d08b25d529c932bd538a937d7705) (k 6 12 0x10509747ade42d05a788f9fc5c23d5785a224e9b2af27c5b93f271a64f8871329f889118bc7c544a92de8247cbb9288d464a95aa0b0f0b15e96a9e96edf)))
(br 83 (k 8 15 0x216339233f23d5f0afa7ed5338d5ab91e2845159a6996b198889f91f392451d5b8b52565dc164b170a9295a62859a5a97a33555256d52f6222dd11356172722e23a5db54b5334bd8885dab64dd5fa1b26b5b5424daa671a65ea148f266171f0a15eb7c245115051d6f8292a949e0a8cc6d0b0928678ca9b3f8ec442860a8a93f51e3ab70ea5894adf5a8aa9d5474ad1d0755ba366fcc45ba233d12b8896e4c9bea111d8890a4c9f57a0a18d8bd9ca6e285322856f0525a8ea4a93a33116cafd23) (br 80 (k 7 14 0x4dd2713e4ba0b0f45c26e92c750f27daa6089d4750f5eadc5893e5b9aadf045a4a5bc753a5290b47c2dd1185c744150b5b9829d2ed6a2d42156aa29d50b2552d07b8d91e275252d56f05265b20b746d6a52c756211d85c44b12744ccb54250f4e90b4b46f3aadc995e8959762ee16b12a42449d3aa5658af5bebf) (br 77 (k 7 17 0x1b25892245d258eadcaf27c9b90b4fa2e43c7c9297a60892b34bd5bc3cdf0878ce4bc95114dcb70b792b04b124aa58e9111322dc996c93b255a8b74962a15725d272648f6c9272d53b251276ca53111315a94ab72224e8fe85b060a0e35725cc749d492644eadc275153656e3ecc57a0af5ac2ca54547f1128cac5bebf) (br 74 (k 8 19 0x224b18badc33aae47abc9f09f2456f2726e4f91e474894962f1f12e4a51e214bd2c5155b8b7a39192de3b0f0b15d8b14557adf020d2b3267a274e2a4a4ea28f7111114ea1e3aa8ab72657a112c1324bd294446165e93a5dad63a324d30b7948a2438bb8e932b511d60912a59289ecbc97a8eb0a4b0f4742653d2de5f0b8a85491e9d454bb42c27d1d54d3a5da16c113a8aa165dad488af421f254e50a4793255d2788b660a474990aa9d49988a161d63ab12948a93958932a4af5bebf) (br 71 (k 6 12 0x2dcaf27c52a2a66c7c66a2a57cb782860aa5512dd198ec3cdf1b2859822254920b2511d5b93e4caa485b253a8a9621929d4548942d192c54a2c5bebf) (k 8 18 0x47c6aa868d982af25c8a9b2b737c5a887956b75e9924554d4c8b72a4c9828b52ed82274a92edbebf08d9833d8fa1e8b9be1624e84892ebd2750588cf4c119258932df2957e7d21e93a2e29f174556e6f8bb1114ec744c4b34ec141c4b749c939f53a1c438a6576b51762a55149d3ac90b32ac711312ce3ab74e8714ca2a25caf0e29d2656ad937d7f2516e5793e2de1e2ecb1454b76f8364bb8e8d992ad4df5fc6442e3e938215115253a4f91a20a94a130f44552d5264b129282b0437b356e43c46add2e3055e27ad52dcb16f92944421582648c72dc972bc912756b1d11d5ac543e93a2dd315a93240c85444af1d4b560993050b5929325ba3258a945a94a5493d58b7d7e89))))))))
(br 95 (br 143 (br 138 (k 7 14 0xc951c69cbc2872f6496b25474649524f5625c8b93e93d584a78e89f2ac991d44f89527d32b92042668693952c90b3939a6b15689f0a92b52799ae621c574ad2f47686c92cc5c93256a4eb14e91b15a5d92f95a3b431cc54abe4da6a496877315a9593e8e977332cd6a49d2f12a53cf458a834912a4c94ead09929eaa648a726656b95ec4424b7327693ace230f) (br 150 (k 7 18 0x53a5e143206d6b2ab28e90e8b5042bca531d9258ab2a096197a869927243a9e16ad17294897ae6163e9429888ea82b2899504a79c90397c2d5abd4942f5a6b5937b98bd505662f6871b11d5652f56c648e97b09) (br 146 (k 8 16 0xabaee93c75471278ee0c8e9663f937730a5365065a8c73510a4fa5e2756db29354792f6082e6fa38a748f5b4c1a08c19489d254810891c4a14a53a4ab048f14142b663a50c8b4bcaf09d224af254a59aa4e4db04a192f4ea656a0c929cd993875204c9549712ae871d2865492750ca98ed055b032e656c6c4d5123e9024d4a9204e2479925098206343863506ae6394f430a292ad90eac94398e53aa4a0a3a3d8e64f89f99967270d949cf6d35688ec9c9dcd456d3b9a93622d52bddcc4eaba1ed414bd5a4bd7627eb8b32a0aa2a95e63b430a8cd493de59936445aa63a4f8a950d773313a5088749d524d93e4cacd6b1113e51d436086793ac9529721114f63a4cd0d515b56b09) (br 142 (k 8 18 0x4ac0c8597763c52d3f5b5593267b0b4dd5b4323c13f33504b560d5c2b72750c5f6baa08755ac2d5a47ce485a6e2d4a54cd822d653a6640d6aad2967247c644a9424656a52c2449d6aa08b5505092cd830f16a2754e388c129c50d595e4aaaead4b9b24217734d56a60885ad50264cf52a14eb53054214e424c94acf438a857a2d4a089a5a92a34d4f55286859a60e34342dc734d4f3d12aaa93329ecb6d5687d29c20c63c18e61629529d5b9988727d66b58cc44999a6848d38c8ad81a6f2f) (k 7 15 0x14e1ed0b3252a554c91927d3887d22cc729d7250c4453853d554528623214c4648854e58d3262309166aba730f40c25499a9e2298a1e81ab41f44eae58d574949b21ec9f5ca933d16daaa8a2456d9e90b1ec7d26499a9d72bd888aaac3114f6424bc8f3066228659c453d5b63228f1b5855723c0835cc456a4f53129dcc4c97a47accae97b393061e4e5193048f8194b35))))) (k 8 18 0x212c129a8ea5e87a5253c94978b1364b99a84ca0688934679766c97325a69354ed03424da135a6c4485305453e899424b29624ccd6da44484a06608aacfd1b4bd0f88cd67a3645b94e63c44c10d933cb1136a75b8b760c0c2aab7bf8b79f8b79dacf0f1832b04cd524ab3c54ae2d98898259e1f2721e95a132f186598d93061693a57378ead450c31d6c52cdc4dd169998653c742e9426c8d99bad44a8ea40a9a529332f53e16476562c4d92d64e5354f445270d92d54e0974343861a66b1304d99398f1d8186ca7a85a2c2a5116c976b530e1e2e4bb4ed374bc0a7272554f5752b4be22d925e4dc95c452f6cc3e4aad29ab89762bcb1186999732d3665e4bd8e678ae9b261cbc9dab525878b12d61315061ca65658a228e95adf)) (k 8 16 0x12f26b0326b0f0b727d6227d4a4bd27888d918ebb9294d9e89ec46063653d87ab41f45d23622365654269a33c67974d943c136228d9824450fc292a92a347d1825190b4cdb4ad8c26cd366a19e9b94e63cd67ab5162a288d9831f2dc45d632d16e4fb666a4b48bb669a256a719ca1a5685b1cb718e5bcbca793631e5659c5c96a4a99c9c4a84f97659a735d52495a29394ae6b1f88858d6d3d2369ca231f42c9ba3ecf2625991eb78794325a9aa87112224cc9606cd28641857ab66e26f2f42d352dd2587a3e31ca72de1315))))))),
(br 112
(br 111
(k 5 10 0x89246a12924496642d42224715b63abd2dd312549b)
(br 130
(k 8 17 0xd730c25499215926b8476c24da8c52a157339053952a3649ae59a3ccd1375792e539561944493254a729d13244a7273619ae224994e5665a88929572ad095a6ada47d2748d3a484fa24e9f9329191eab2944c91e1fc8f5189d28d3eb917254956a7126509b28facd92568b523291a8c93a7650a7dae15a1ecad50accab166c966c1c56a922ae3227491966b961942b713d14d41d3d8f95e6cacd122db452ac44ad638ab69cace32515372bd39232d924c398ca50e6e9b4a8892c2a2c65ae1799885591f796a67a90ab28911f6927a1c6d26924e8ba43392b6418e24ac649caa55a5040cb414c63e9093191d356d04f5b53e5489ccc5194a8952e90a1d56b1d051a04952248557906558894f9a947ab572c1)
(br 140
(br 146 (k 8 17 0x1334b53925f3f1b2cea5a2bd3f91a8e2bd0f858658e8d9a0891ab5072dca31d8cd4e49ca049212eada0f0f4fcaf450c52926ca7ec1146bda29cc1364994653a97455e923578ad265455996e224614f59a8f0d22bd1a27b7d6646cd8682364af5254127e6a2bd0f8e9274ccb32929fae7212be5eab1498eada368fa4857a2bcbd44872524af2871a524c22841cd46bd62a5a305072bad6b432f0da60c5c57c8cb6a8a2157b416cae423a9ed2d5d4cc4bd1582296a3b052b4bc5ec3f0a918306ba9aa829e986d91828527b4927ac48d729d8697963a0af4aed167f29) (br 131 (k 7 16 0xb73142e95abd35cc108fa5ea70e29b5e93e14ebd59891c7c8540c5694ebd2856e29eb1aee1bacc5f10b268be42d2338a6d822f4ad6b8488fe51acca164a3c2dca7a986097b2342e8a2631d5f50bb0a04609421dca1365662cd92629cc5e9926b8d72cc3ba485ea8549ad9034189b2dcad2d4c54a94eab17a56a8e858bda293f50d6549d2f4e4bd2b54718b23ae92f51462aca47b5b3923f315063ab9) (br 151 (k 8 18 0x27ca508b2555e418ce4f9aead2143c94a992b64194e186b7324c1266a62b4a715e9928f4e307324b51d4f71650c5bd4ede810752dc3aaf4cd2733d0ead919a611fc66a2566508af539ae0a33a8fe6c912b32b457a9c5eb5ec28f26617a4491e50d6d496ec8329c8a29cc1648c523cd729e421cd66ab1394ceca5955a2e847a24c5167655b57a214a3304adae8c128e3a16eb31b2a596ae417229cb7a5a6693a3eb3c994b4b527c288eabb4b43d33b488ed2d1f9892d5d460cf67f29) (k 8 15 0x133297311b21c9666b8bdb2af262d04989338ed1c93a7f1715d526669fc2c4d95a28ea0c75552b53f2835d5c9414190349c9fd748ed96932915a186a318aad15a649822b4794c9944915a5b94657a292351c53c2d1d54c8ed85022ccad334b747866d05234755657413d4160916429471d4b4ad5cce4569825b8af1bd3f91a6a2b491906a4ab64a95ac133491982b73251e4f5214cd2d1424297ab99b32351caa95f23d7f53d3fa2c5d022b4bd28291d752d5c851582bd17a61adc5bc97b4a629fa46ad1a323cd760cf45bcb65343))))
(br 144
(k 8 21 0xb2a876d534711f49bd554918aa1a4e9bcf44fd27bea8a55e6f2515a26ec5325312e5256c8b92dcc1a48aaa6fa964471224b9173494957b2f064b157a5ca622e6922e4b36ca7b230972b53d4957a192bd49931abcd4304c3a68c10ca5ad349c8bd2143f1acc3a6db5454b572bc896ae44292ea34e507aa852d54b6972c32525caf45ca8ac12aab2de55a1cd274e67a182b954c304ea45d158a4bd3350d3962ca192e95a7293d1450d395ca3e4b0b0e62e53d496829ac7c608c9292b910b6d11264cf53117ac583c74272ada293a18251d158a23b39262449832514661cbca2d0d724f653171862dd074bc49c94c209da6a5ab91866096e2e6ae83d55790b741d2d5c9374916e60a0ec517d5ca6f254295b4c45ca6230d5a1b58b2f3022e7272541ce616e83b148f26cad4c49bc952f0f)
(br 148 (k 7 21 0x27a4dcb4afaa096ab92cca0913494f6c2c1172609ae59cbc535733905eeb34b575394cd8b58c97d158212a56b04f6305124b8c0d2d394cd45598c329a26c8f28d7a515552d55ac1159a6a8a6d29aae97a56a242f4ad5358297146b986b92ebdb1a8b3f292ae8fa56cc61e17b5f59c8f91a7659c5c97a6bc3d3b8e9315153f8f8c147cd924656af456a465e912b929ca8b1aaea7ab1a8b3f4c62f25) (br 150 (k 6 13 0x85ce54d21e8bcbc25d3f97a8e9889cab2a6cdc8f29a87d1459ae6169d9455f48f91a3e18b3f4c421c7191a6285ae44fd0e85d162f25) (br 152 (k 7 13 0xa14ed4135cb74d4cd2ae6ca9297a6b0f2766cc8c83c7c6099a2b573171725084f96e57ae4ab6093370c4bd7255eb54635d1e26ec5ac255972c117250ade1e08f5ca8ca72cc24aa4b526e2c28f2ad375992a256ab9e43d504b55cb043b94e2df1f598b31c542cd2c2a98b0b4e53d0fb7a8c9f5c96ad78385cb0cc90b55cb062f1d) (br 154 (k 6 12 0x20e59b256920e51d25795b451cf441cb3b0a82bc823e792260f61b4a92c517a6697962adc8396e19d8a8bce441e6e5353f146599270748d1d55a2f25) (br 146 (br 139 (k 6 12 0x565414e431582ada4618a56d6c5696a62cfcc1b09614fe726551d516a2810bd30e8a509cc5689b366c25094e5b99a8f0fa3687d2b6461955548d514485ac747d12661ab582b9) (k 8 19 0x326b9949b1d7c9baaf8f2c2a2cfc364c55b462573b0d34bd5c956cc88d2f68a2e4c12f66f410d95244b2f5665854152d45b9b272f28a5ca6e17a8fc7afe97c8c32aaa3c94210a5095e6d1f4ad15ebd6d572266abd8549d392b4bc9cae71618c2e8fa5e93927d5ab9be8ad29a56ae4d716da0aa2bd47855ca32d6b25cb16af08fab8c1315465ae04669ae5a972a12faa09515069a4e7161d54db6b64a8abe97ae2a0af46c97a57a67279b85c97a6ca932f28699a6e5245caab596c54397abc5ccd9ac95dc49729ca935fa2c2c2e6fe578af9ba8a26ea2af51e12b4dd1f8f2469393e2fa6e5edfc93aa32f83c74598e64fd2f47a465cd23a2c7cacaa2a4a5699857b0d339b85a942b914641a3d452ac61cde5e26e97a676128e8fd263a20e609639f97d4776ab918a6194b2a57361157b194661cdcb1d16830f)) (br 131 (k 8 18 0xb12eaa6b13793045193e2159260ce42850a2e96a16ac11928553539b6d445e9ae215922d4850a33c8da4090abd12f5193ed70ea5a90ac15c85c993852829cb136d2c8852dc4296eb9328268bd304b5326da32ae4e25451f4ad274dc4ed04fa2f43257d9da4e9bae513610a72449f28cb314741648a15b440ca1aea9a28cc1a2d85722af41bc9612c379624491a489b8897a829ba76249924ed1361b4897a4ea2a76b4913615e6a223e3b19caba3f6f13e8f8ceb7e0672c5156a9a8a2f4d71945d3046b98a60a24a3b26c2304c532682324b735cc1316733d16a53992324c14a9ae166bd0935997ac90c94792ac135d12214712c238af4b32c4b52dcd70e242b35424bd1f51c2894264a3c40e76a2a822ce5e9bdad7349) (k 7 13 0x3151712a539722bcab2f4b9478b918c830891ee929baa2a3879398bcbc4be464b949a687b87a2e59adc17264d46da9c9124e4535393c9855b47d316d20f451be96aa0ae6c223c1cd23535274498a23d730b17247aae97c3e92324951f4c540c4dc5e7ac1)))))))))))
(br 113
(br 140
(br 150 (k 6 12 0x24531484a29ae93927a890290a625d1078e8c3939c48da4e619ae4bcc941e3a85127649871116b25) (br 142 (k 7 12 0x1274acc31518fccca5a8e4ce3e52d459b88f29e7e27b1f4feeacb1564fd96b7266b88b4d7533558b594cbc5b5824592249d4e3049793eab4156b0714940ccb2bd822056a3045120572b88c15c4e3250c3608c129d42266872ad9311) (br 158 (k 6 11 0x14265a7e4c60691a4e8fd0c5b55958dae53a8a938a75066307266306b29394198cbc56527514ab4a582b8a4325) (br 54 (k 5 10 0x4c449a0657a4a889211934545525939256b979446636d0c1315259395e5c8b9315af7d) (br 70 (k 6 13 0x22a21d8a6497727026abac12264a5d93388a4eaf025cbb31d7c999d492a1c996094a132c12eca7638ab62b5c18a649435dbab12888e2294a92d6db31) (br 182 (k 5 11 0x23e95a8247e3640d1fb5b0457a06b5adc49e3e81c1c9395e8fcbc81c9449d826199311) (k 8 17 0xd70af5aa672706aaaa94448ca38a233128298a234524a57d3f2bd1f619074452522a92a0b596b9112bc88dbd03a292127e57d15154964e49488a3ec325e83a4a88b5cbd929998a1625255ac9cb0a234511f2bca1b0a2331ae90750d11222b0d142a250ad57baea4244561a2a2b270e2b2a2331e68a12be9fa3ec32bc60a5e83a4a88b5c81ac288d145aa422be8a92a2b274c77a5748195e88d14c30eaafb2b590af446bac2a422bd61a2a4b27129b0a2331d69f45ca4e52a8a2d6621866497cb920ca72432513181aca49d438f8c11d5652e542578811c59192a235d3e93129545121605516b8871d505ac92593a8a989f47b9d172a2a62448e2282a3aa2d7564b7a074524b27125445ae2d64e4a4c5a2ab2446635d3ee34528af2e4b598a8a286c128a989af0724e61c6c50a3f2f49464c44fa4d)))))))
(br 130 (k 8 15 0x4851b474468909ae7d23543550d54a93a8e8915056a1c4cb4759223eaf46c6496a9cc74d750d24242cb31e3e9b84555e52b2cc72ee764845b9531f618c3234b32edaead2469f88acee3e2dab1b5c4890b3b53cae89d4b62a819fca0942909546aa0e6598e862771f41d2319651c753632d4323a91c1c257815bd5d20d4ba7c7d6e2831f48d552472945552b9171504569773b2bca6a76c317256b5e3e9593b94a8a30d394ce462dd6d5463b3d1399ba8e9fa769996d13352d964cdab57266a7a834d14b659aa5bd84a5a77078f89ac7e5616aad948d51730716f432aea1a72c327333918a8a9acb29f074e63b31) (br 129 (k 7 15 0x11b0e293cc5394453d1254cc8b8ea22949114a6828aaaaab088aae62a2892a9e8d89b9395e972ad8258897137272ad8a5ccdc16254942d7474a52bd7623692cc545475962ecd52ad732d24e2e49b96a6a9493112d274fe53ae64a5789ab2cc52ec57a6f2715e5dd3e3e4d4b74b63ab5093cc5554893149d4a20e6ac9d7249e3e099aa4b198a46228a8c54c63ac9) (br 138 (k 7 15 0x12715ad5474a5132a0ab6aaa929e93b92a560a992a82d7295274751a2dcbb26492a34de5046ba77253cc8ca4a561b53f928911bc9f4fcaf15ebfa7e8eb2e6e0af9dcdeaa5ed692469618b37a08d552448ab65a9713b21d724d95eb1862c94af2ccb96ba3a4964ea4826d8b3b475279b9255ad2d29e56ab18649e7a12aacb0eaa1fc9d9c46ac9d7230d8ac9) (br 149 (k 0 0 0x0) (br 148 (k 0 0 0x0) (br 131 (br 85 (k 7 12 0xa796a45d2ca74b44dcdc989394ee82459324ed6b230fe4f83e8dac52cd7226e625b46548ca78e8b926cb310ac56bc9460ca72463a4d9af11282b5a6e91c844b94e4dd974fcd6892e6e9e9fd2cafced233789d9dca71ae6f9794156c4596aa0a5f234b4ff27) (k 8 15 0x1825494a58a6ca727cb33544fd368e94acb24297a228e94f4fcb329e4e3648d1b5211765ca749394a5cae37d2773da0a844ed5a9293b1727d2734114a1f64e32cb343a9c1f90e8b5092526ca510ebb32d2f2d1826297227ad724527294b94c85cd75162e4ba9829cdc493e0c5ca8a994ee8212d5151ad71523f93e639773b474b911e9792c8c0fe3b8ceb325c8f27cc75ac9897293d04fa28cb13792710f1d24e8ea9493a3a90ae54ec9142315279db2a28c279fd2713ea95c8a91822a4612853e589273b14b98a42589427524e90952994d854cc51f48d274752114f989d499488a113a96a3ab9224752654ab5)) (k 8 19 0xc51ab31524bed0c2c4a730cde5ad1b32e9e132c33553e5ac54b2d5e1f426ab51d15b55508cb196a13c8974186f53c9f2bcd532c8eaaaa146cdc56a6257d37928abc948b24a9935a47cccaed051a18a63b5d27474c332937494af2824ca768d37856b04c72ecc33c9314dc9ba76abc95064cc43a7741265432309d9ae939873756845a4699986ad0d55b95a6b962639665da84619667d988589528d24e91a5e4b2d262979ae8ea7625e9d86f0fd2f2be972518a5dd7d2d93925918ab94f2555541a481bd5a9b2a51d0852646725ca928dae438a92149f4da4ec52bcd51324d95245946b12cc57b066eab06798a3e0e2328fa44cc555489494c4918e87f5452347c4ed245995258b14063389227d1949d315525d96658cc586c9))))))))
(br 107
(br 136
(br 80
(br 146
(k 8 18 0x16d4745698a31521b0cdc85a672d2ce568baac59954579c2c8ca8c3c1c87d15663a6c85aa3072b6465a8c7585458795d2f6ab4904984ad5bc8638fc8e8da6311ebd2ad6214342dab790c65597a2f712b117a22d24c250c9b136dad65493a9e45050f0fa49a1e969cc56abb591431f6465ad24ae924aea0693ab265a29414085dc8d3f3058e48cb355849c4b851672d50c7d15ab0d6420eb2b6de66e9913615e5696266c8cab2b30f4b5aa5a493a6ca896290d65799b9a455a6e20e56b556115ab0cdea20fa6a9d46aa6e4dc684dac256cdd8aa90bd56941107918bd99d15a7399a15e4ca18d5da4eae8f3454095153d4319aae97657d151e5b441ed6bba8345cc9371247314556a3d8928a8157716565410bb49d8b45be90b27e59ccec22ba5dc8caeb05076384c91e518db232d6cf266b341d5719)
(br 131 (k 7 16 0x206cb2c28c91eaaa0c95524166872ad3b33e3a3148dbe8d5ae8b118a615e9614c65b4114f32d125495a356922ae327d18e4e50f464bc8e5a1224615e98a518c55488f5d95328d5b2548355a2c558e24790617a56b1d5325e9aa428f2ae922c6c226b795851962a648c87d474ad2f5022469b1529727daa2ed8eb5) (br 140 (br 83 (k 5 9 0x2f4b510216c8347933639573f1028d92fbba7e9711d6283da34516696b3112f27e3633556b3) (br 155 (k 7 13 0x4d423d8259a6267a7f4f0714cdac2f648a3582306fa628c5669353157a48d538ed04544c566a72938891d4c5272a29847d8e88d4747db28b319acf96ccc4cc8328d9e2eccf4ba628b081266ca82a6a1944946c9931e5a283454b5355e8975be3ab5) (k 8 16 0x11b6095a429f467a2c5148a43a16990c14f98e57ccc4cad419aae87b8e986823e9163152d4c96a2648eaba42d04b5daa0c17b1b23cc7bf9c485ad6316a6b0828a6a82932ad5745da3438af4cd8d89922c5797b334785ac8c4cb053f638cf2cd5749139a78cf99a8220ac133ca9a36bd2ecab31c9a4c8af97b4122c6391e99655872a7792366391f332f8bd33c918de571948f31ce2304cf182c72ccab2a5076d1052ad1a3298a8e91b131a7cbd0f47cde0bd49ab296a878911e9a944204f3a32a6978dc4091e4519e44a626f9986d112bd17a34b14ab2b46092e55b353246c30b1d6a16c47a5c82cc44091e5195257b3d16cb))) (br 143 (k 7 12 0x1495a4a924e5ccb5266f24ef0e49d1d4eed64fd4547667372e619aaaa3ac56095346cf646d665749dc766341182ad9499f8f64cc45d6d1b9891b59c3c22ca726b794c5124fd31a4933051494c4c5998bda08a92ed6a3153323) (br 161 (k 7 14 0xcf6555f4ec46d74a0aa69dabf2d4144b56b23262bca0aaa9412d4c2dad3312d9996b314d832a829caca54e15554c77616aa0cc482d26e626d1b2aa82a5ab4969deb3c548aedea36b3132bcab254d6d3f25b31b082b9026a9f41ecb326d6a53ad699af48d448c70d2449524cb0eb524f6b0cfb2abe9fad696ccd5b37) (br 164 (k 7 16 0x5e4ad28253db4a096b5d24682b3487a471d161614d5634266cbbd56891d959a4e5bd5e89fc9d5930e99ad745be965ba9331619997653af233e9f652676bb68b999f0b5acb328c93cecaba7290a4f5348e3a828b5d3c67967619a8469377d2f56d1855aab6ab37) (k 8 18 0x2a2a2a5b3322cb5936093390ca990a78ea5aa9c2933264b5448b5a5a9fcccb5569391a4995d56d26cad22535bcb145156d1f4b34c912225522a485a4f5bac83c91e99224af98a85d649daa2a9679212db2d1531db48afd65514d54165563207279fd8454d452a69fa8b2d16d9cab6a9a8a9faf6afcdc9ba8b0f49e66153735756122505539355149991b54cb4628f254a6b1d24e9ad756a0ee4d9a419a51ac4b54da4e7911d08a4dcb58ab291aa9a0cc424ea2a247917b592b2a95a88914cb34fc9fd854e5868240d2d5754198d542c6b6d0ad224e67a64b36a48916644aa4afa175923b694fec211e5da5c41ad6cf1325db049ccfd8a2cc5eb04cf4feaa56489342aeaaa44acaa925a26f1d5d5554b4ad54a7244b1496abb272ab5f2babccd6634f)))))))
(br 88
(br 135 (k 7 13 0x322a91a4448d24cda444de66ec512a56d5494a362a4b1dbd15335599bd2423c8926ef625a4dad6be08f32936a926689628ad29ea4cee6b312824c96b07146598a6a7f5f544a931646498a0a8b234bd3753d35b1ad650456cbc4b9674f14f59cde1629fa356cb326e6725) (br 145 (k 7 13 0x1868916a61af22d4c34d912c5283552b45592d4756a1124dad6ba4eccf2ac54c9b54b168261cc4226929898a568ad3c9313156b1f1494b5311565ab16830728a63a6e1365eb552931ce2524a94a52a26e69264a928aa1ca4b3d6454f34ca1c494952952f6c7a529f997521c494904530f2155321c53154a5265c28a892ad55f58b18a4aa9345838a32ac4ca355b25) (br 90 (k 7 17 0x1a52917a46834932719689f25c9926c8d9bc944de4a2905d1b4bd234e3551313897a8e8d44c904389345351d236634911a1fcca304c30d44126536264e253c3419e7b1c469a495d4b6524b50d4c9529514934816a1b2d4c848937372ad0720552c505e91a8ecde926292f155a699eadcde1a8394d514a6d555d9888d2f463d2fb783a9da4337b9949315074c6d223481c355d2f6be89) (k 8 20 0x56a1a792765ece492a1a992a430d4648a42136a7c954943453ab461a24f21e89f5145bc893b2151a19f0d2549c952c5187434c5071374eeb2a1b1254c965a2f69099f635255ed454843e2b4c5369766acdd07be80f9673347236b144caba61c344c986539ab49187431873141ee60c54ca4a314d52cccd5381bcc69fb154961cdc9b9873141ed226f250a94a64a615742a58a5ea9c2b5291b66e8392d8697699afa5c3c9524955d13f9bb0c9497a62a9d2f5505b4869e1325eefc90ac3a5354ca28d3611aaccc52511b4bc365b411364684492e994cca76284bcdc4db3cb38689929d33a486f574a7989334ec59a672d92a0e494a7aa9312cd070a325d3141d8a599370d2c659c9682ab))))
(br 96
(br 130 (k 6 10 0x2549bab4bd25226d5a24ead2f29cd3662234bd0be65ab6324e5694a51986b0c1bd2b411298689dc354d98844cc49ac655a4352ab50753296d1270d4492a99) (br 135 (k 7 13 0x2d55b55051dbd153366e4dcfa15cc723d5b4915a25d6ac515b070b32da9a91aad618971856a2a4b599cc42ce9e97929356461473748c54b56b6252a9214b599c942ce6eb1abe9784c97b374a52fa98a9cd44b99b458d8cd28ca0ada468caa92d66719) (br 140 (k 8 23 0x1d4992341e5323ea4b5f13e47b7ad7a7e9885e95e7d2b4c5b489fc388d2f475264f230c9915a8d0f95f0fcbd4a4cf4c4522645ea3466264751323a97a8d1ecdc61a82504c326861c766e07746d14c74a64b231321035f15abd4691c308613e882268ea6283eca4753c944235464891e3f9265e9765993e5796c57c4716cbe08f7357c5b658a0a9e61d15359b94531d299299427c8d5693210f331fd522a4995d899579bc4387f1f69e1f682244a31fd322647f3089f6189fa9e93a874515b2992a5c4f8874b84daf46d234c52b50d475960fb5d2b4c74750da49032b50d28abd4766e15a814a4c792ad4235321024c8fa469135d43467c756a1f44ca2459599761947f28d5283) (k 8 18 0x6f1aa7d1844db0c9291299081a0f5e5673640cb64a52e31493a169a98a8909f93ade27d3f8192e9b253bb18e31e9a5ea3b4f1273c912ad9b91f1124a55a31e9f37c388689e4a52e13e62a6d3593955c08ad81cdd07be89740c474c24ba0737b9844a524ca5c869359bc0d5db489fa5d6f2c699c9d0324e81d56beb5061329360fa329a439095bcb1ab29e4995ad045aa6e2d45e533448b54dcde924dd8a4cd5d26eb525d5a252c35e456d746296b3350662292b52929983846929354a9dd8b23552965cfa62a6c4696aad1595268a63c1e4b23))))
(br 84
(br 140 (k 8 20 0x5a9064b9f4914c51d1221b8de41ad23c92f879469988931462d55654088d2d49221cbd2b875684c532d4c879315951d4e5036f12287879236660eab51bc8d33cbd2b899db4b516a4f2f4a708841a444697ab543c3e11b332d45a4c5232cccf25c7620cb52349250539342c6cb467cd525328ad234bd2471d40cdc132976299e6591a11b51314895e95e5da3c9a935d0aaa48ccf2eeca2b4bd5b5a144843a46972d58b1b2ba5f5554fc9fd74bd4b6b21e483669554d44d5745d3352dca8ae8ba5ea5ab517a7920f16575654b535c08568fa2e99ab3224cf2a73fa7891a5c5ead47f4ce4e13faea6aaaab4cd98ca41133346d239b851c8c894c6c625c89438cb2d4991f48921566ab) (br 143 (k 6 15 0x30cbd11b988be8aa0e6f13b54d3332cad12b5d476621f4bd4751283966b50fa8e99a8310f456364090f6aa821665aab4895ce6e8d08d2d66e60cbd6aa5323) (br 131 (k 5 6 0x54d230892b5aab5146a98894969a54d2343966ab) (br 146 (k 6 11 0xab0d52f4ea309311c5618aa526502d4fe57c8c8628d2e11eab679669b1339ba1e25cb3a889762a534f246679664b86919434a04d55a8732048f5f51aad) (k 8 19 0x5991653946970faacad428d2f6d0fa4681c56b232355a16aad44d546789923cad28d2e5564616a26cad4ba2a9fd842926b912aa9aac2a795a71266418de5a92a89b488e93faca2b61704291c591e48972c2148e369224addc8b093656a5c5f28256c5523cc8ab25e72c50c6a6aad26e4de76b9a674d133bda6b1d57d5d5a8b55755628c328ad8d8ad6aad48f2342d49b4aaae5a15953677952775d4fc628cb4de774f2ba9fa9aa7d8c2269eb6929a695d9fccc5aa66aed6e1e535335744f8de87a5ec39189b14cc6994558c329a66a04ab1a4ca2aca64db1683311298795d252c39194f26e824c53f29e235865388d2acd55aa668910630d2e2cd6a9b08eaf45d235122d4fa530792361e28d2e09e4895c98a6ad55aab66f490459873726e6ad047f4b8568bd53535a492d6294d4b663375a8b561d412ba61cc64743)))))
(br 68 (k 7 15 0x2ac87a0a4b8b355ab420ad531e1a31cab568ada6ad440d6a4b9265789b5587156af4c50954685dcdd19868438ee57916b52347325c4f91aab0e28119e8f568b6a9a22d5b372d50f41c56c642acad2ec8f9babf0d628c2d15070d47d04be1465a28fb195b44b8ca5ad844bab456b157a99) (br 64 (k 7 16 0x4da0e46ab456cc46a98666c342b49f34b140e44d17ca72355a29cad628cb4dd055ec641c61a1c63236805a39a294ec090d488fb1924687c2c55a6c71568ab2b59a24a30994710ca7d20aad5e88ca5c9b27cad246ab1566197b0f0aa22c915686386ad58a99) (br 60 (k 7 15 0xe24a91ea727cc707294a2a268c35399ead186d506aca4250e26a92b651364e3a8cf1d606b50cf569265596abd21a928c24a891388328bb638e4a48e2b0a3e868b34dc7129e325b58111e63ef585bc89b20f0b28a968aa34c6742611866388c8fc695d94e4650d26d9f29568ea0616391e1cab463892bb2ac756681c632a4ca494c94329857a99) (br 56 (k 7 12 0x2d4d5254cd2f42556a24ccf135155698a669a4968bd8292e419644345d1f52d5a86790eb525d5a5eca4468fa6399e12e2c9745a92e6920a8d568ad6691e18eb55ec645d84b9767331c4fcc2949955a29c4bab52343d8a23647a35051957a18475246194aa34922c70d248ca51b4356a99) (br 52 (k 6 11 0x434650cf998c733d6a23586ad16ad515acd15a4a93e51b1432846984658be4aa3e92a1b295688d2b56d2332d0ad5591f2511e318f70d62891a0eab2bc4bab59a99) (br 76 (k 8 15 0x9743420e8531c8b25d3e22c6646aacbb08f11e319952e55a9c678c72ee0a29cc722caf2ed1a196734fc9fa3686b141dd8a8f11ebb4b862a4f2f2349f55ab42468392ec532d5625cab5d867c650d2555e0e647a5d0525e9187d1dc8b4faad5acd02d05b2596a9a1e8da5ad8d1d463123298693f2ec4b8c65dc34319763d534288ee8d092d14c7a685a2a9758a1226287b244c26509f2bcc25db1cab56830c34c5332b4aa2b2a53450c5638cb814aad42b4652926108b5691953b151a15b0318c7d15a731949f91e53976c50c54a51f2541d2e544614a4972527d0c2658296abd) (k 7 17 0x4aad4cd314bd046a86cb4d5272cc4351ac333c46a1b0b11a555699a30d075e84bab4bd29d8a5919a0bd2ad373726e2c9555a1365aab6622b4cd1fd0b86ca45047d1ed66638970ae4daac61c14599868d568ab1346589a9998645ab57a12ead27c25d1aa720d8a31c651f50d0458e4ba2ad1a14ab483af56b19)))))))))))
(br 140
(br 92
(br 130 (k 8 17 0x7d4f48e99a16685cf57d33686c12ac18298a466f09f389e445ad686ad29681a4e2d656859695dd3145686d388acdc8ac9d0bce863d2d1540d2742f2650d1540d2742f125a531456fe24ea2c74cd2b543ba895a4ec1294b3456d6cb05b1247f10aa348512268a1305319eaca4c62b3913dbb96124521b48b52b4a323e3fa7ca1608bbc7c5f1fc9f5988f1fcc327d1f8a89f23e471b0fa127a9a9685a874f459394fd9f2c35d4c94752d0b50d53a086397651c7ccb2856a49c9fc7ed707) (br 142 (k 7 13 0x1032ac529125994b53d775ad0b40ec29cb2c23d538794695a472f16691c943e8bd45b0e5ce8210ea527cab28d6a9285596753b599527ea5a4f7160cbd818a2d0455ad5259194b4b52385c1c4995e5493e16b83528a52890f1bcb5409254cc81a1692a0f834acea27cb528413ca22d472409d72a09e1ca83614952f4ae52c1) (k 8 17 0x5b44f1570d454a78a7cf52d508ad3c96b0b09f8e495a94812a61e296a1a652583a2a304a120cb50b5435663353d608832b54a83a66175914a83a2a22cc32d457ca5508a29592232ae29985d1c285735960e818992d4c35c54b231233eb1a858ab9ea1a27b07107419425ac2d770ba86acd3f0ab3e8ba66c8d32545154f48689a8a8babe8b552e7b0b0fa8a92f2aeda5c52f2ae7b2352d04294b3296a991e55a4659c1c5052124557159792f5bc7f53c97d7c47d2d3748c5091c44a82be944539425b2bd0f1126585af4989825793228ccb122ad22a91966529c459c94528eac13c89928c8fa06c1186cb20665c950620685a0499099a092253cf4496075d4b451a62569830d5a8cb494a093197aa70f29621c355729)))
(br 96
(br 146 (k 7 14 0x13d859075ed642935985a2b4727ab697b2f08d98f6d5151a5156146d4940d9a29262a36fa9e9375f56146d455e8a8af4afcf5034114933c9932d032f6362648532caf10b30e064295e1b596751415667a3aaf66e2bd492f58f350eaa0847c2d0fa28bd408cb214812bcbd9b857af58f1d0b56748e95b0332d0215256a5cb55e8419f53329) (br 76 (k 8 16 0x59cd462d043796b290fa868ca9f9054498a678639ec671428f28d2f13f82d0c3360b390bcdc5756d5146d3353d1423ca94bd8584f542868ca3e98b0ba089ba849708547e370f41c50e6ebbc0e6a18ea11ac8923c478d644a7f3720e8ddb60a2068f8ee5e996525f25ea5a4631d0a244cd294ee2a5262da3b98a8d11e39b347d508a3246068313d85839a84c5b2a1a27aa14344899459a084bb349e85ab691b668f466dd4328b3412966a6143518f6d4f481434890ea658285d2942d2f4cd43652cb) (br 90 (k 7 16 0x81a836150d2f091294875ea3a40d434bcfa26ca325d1232d5b2916b0e4ea5160a236b221e8d286821f53d528ad9481f542975e8ad10e94af45a15a9f14f81a8c931b20e46e0a52d7ac7252ac894a82972bc9b5e994475291f5032bd4a4151b0d146618a327e061c4833b897a86714dd5e23a97234ad244a56588921c8d294cb1c57a81) (br 97 (k 6 11 0x26c408a927ce6176bd32a1a97052af451948bd408ea40d394be3a7909b5e8532ecc64e50e2f51d3aa34a186525c5697a8926efe47d039b91bb68a329597050cb24d4a4d93e43c7f5497683) (br 153 (k 6 11 0xbd32caf15e5b11b030794bd4a33e3a94c3494a926591a8da5e2dc3c50559468ea5ea52651362355e4f9bc2c6a2d04758590f8e84d91f0b5e824c9b32cc30b529534de06a1) (br 62 (k 8 22 0x323354745e94b59106814a48da5eaf8774388d935c9684a1cf463c55515e8ba94a3a2349720c57dfd025450f234a114241a523752d0414a83ac91d40a5226ecf21d5f17426b92d09439ea2aa8af441a6e8147493a8b29a0efcac9599aa3a4de524bd5f21c9eb428aaa2bd1752927a94a94b0c7683b123a5b452a0eb220d1d40a5221c9794acf20446c9ae4b428aaa2bd28b2947683a3135aca3a20d1d40a520a98aaa2bd1445d22ac698b3510d8a89ab2aa2a50a991a052947683950a3316824d44099e5ed05298d941ba8afd0529a1847e474142d1d83e1c57e822e91a5e857a3e8d174bd9a91b94de44768294826d06da4a4afa5341a49154350f9bdac25f89206ca2f6b220f0ba086531d379a9354f5274ad374be3a524834de534f) (k 8 20 0x8f194810ba4094a7f0ca490a10a457994c5468ba4085952d144094b0f1054f54257a52c717a15c9b2be0a13657c161623c9cb2ecb41e3a979379484991aaf097e35ad5b51abe8a28ea7a5453d5ea8482a529f21ea9a084697b352046392e4d95f0525f1d4a457976628bd5095341ca82bd96b6a6f0520b0b11e83c7529030a344d1451d3153d2a2bd508a15797643d5341c384993657c142daa12bca946a1a9ed045d28281196b6a6e2c2b6a84af2a68291af529bc8a9a06cb26acd952acdb494d24a9cdc2344d1457d4f51d2f5425d9534127ed6414814a43fa8a63d06ba6f)))))))
(br 84 (k 8 17 0x5de86a5a3f1b14b374c42d4a74ccc3659464c63692ca450e524d6369cd1c92a734108f33e364cca350673232c228e7292c74508cb46c712ee8eb3c8ec8c91aee8eacca59984b8de41b2c990a55ea3cfe0a5a7899ac91f69142cf1325e94b7725f23488bd1665299ecb2b56b0b102568e210646956cb23cad48830c7d576828d294814a5460839aa471b205293fc54988948e64091eb7b2ce2518cb28cb3428628fa328e240a832f4c854d375ea6a94a632f568528a58e902cb11d65a148f28c24c8794a6aadb08992044f59626aa68fa943894a67af45e94b0b0bdb496667a6329132b0d0459a163620c9328cc364d85161a5a573f146cf23694acd1592c3c474389075340892af4bb3151e2a70f49ca9b1f2f48d560bd5256d4c6a68facea3a87351425ec8e3707) (br 72 (k 7 13 0xad11b99a825396aa51d46591eb091b23d511d4e256af431e3620cb583947050c32acb531ccd314bd8d94619a96ac32946d4127e5286594a830324ec2c3420cad52873598b323c7367c2d9619eb4d952d4f41cccdb491b23d6f31eee17ca7c993791c2d270712b54a336d22d5670d978c71947d18e5aa0aad33438af49aa825e93e51b160e99) (br 68 (k 8 17 0x294cd20abea46b8a5e436525ed4423c659aaa294a1a829c4529455e8b52ec9f82a042f4cb47e6a30ca52d60a4d67a86c845e8bd8382b91ea511469204752345556d5e8ea46dc6160a75eae30bbe857eb2266e30ba38a540d072f64606f65a9377273a106f2d596a4da49cc8c17a66a63616595a15a3ed74b55e56b8da7303266b5ac24ce5f0f16a14a55a648b2d596a4907079a88f214116bd67a6259956cb41c2f9962647246ab4a32362b502b582824ec2ba9891a90a9cb2d2f1f4458fa5ac1e3aa1) (br 64 (k 7 15 0x1c43e8ca388de3caf44f50d418e2b521691923c09363e8e22ad4aad17ac5085a8f3d1f4ad5290b4692541c9ba4a18d5315a65ccd035299e4954383981b8c2d7a41c5159e2d60f0ba093740d071c4831711c57aa0c964624ac2926cb4e52f17a389764194a5ac1ca38e8990c765a0ebd0da8ea7ab51325aab60aa1) (br 60 (k 7 16 0xad104c5035628cb4118a5297a309445a830b1d4a669c4294b51c92d3098a3ac84594c55e9653142644b8e6ca5158a26afabd8589295b0b264d249481af6461a192af4ea09a62af68221610b0b63a8291a0e55d9431cbd85a8255de4755284cb34b519638a8691a0ebd2b44e4715e8da56d949c90a569345aaba3e98475828750e2bd2963aa1) (br 56 (k 7 14 0xbb252ad039468ca94af49491e63a9434a5263ad44c8a55c499308a5da89ac6847a94b5b28ea1219aaf24d07365247511d57a132cd2d4b2af2a9a6e92925a8af6822ccad0e645af463ad4758285e8c257a3e3aa1) (br 80 (k 8 19 0x5ad6117a4596a31e672f0cf4fe6b2515d5ad3397d4c23d9931d3797ac292d0442aa651a4b1d0a4a87352f8a98e6b0cd4c72ad6346d962d506928a9a8735a08735248317aa0a6b259185e9665ad4d238ec1c839395e8b78d2a991a4393e8f0cf27eeea38a3b7a3f1b15e73123cd93ea9cde6a2d682494738ec0c568b319a3eeb48d06148490cf47a605c16c75245cd43998e47e546391f8935246916c7dc4569065a94f654c84c996cd2d68229cb53a8b329c53a3663a6440c734ba468f11f07047a647529d2e5a98ecb132298fa9998e45ab57a10a4cc6c83996c717a4295a57a3d4a0a2d1b12cb21465c1e3b0b14a5999e988a50fe4facc5195acf48e361948f19e486ee91c6e862ee98a474531d2128e722d45f20c8d95a599565ab2e0f05) (k 7 15 0x2b52321b292950520a2498e37af4c515a2b65286a0a28aadb08ad66865aacb552831d0fa8b7aad294b5c08b520945104ca62984234b5316a2208cb7117a5296a668bd334b53150da88bd2d46524a7221a1ab1462a1acd2d46221ac5334a530d0432d564193d20a5dc356a0d2168aa52985514f55a194b55e935505232f58b21))))))))))
(br 144
(br 80 (k 8 15 0x9aa7b41286565559aa572d149a0a571d292aa838973795253d4c8fa49d9328c4493252a5cbb5ac8c6a9434ecde5256d4b46d2b5324ed3720e9ba651604fa1a6b6f2c256a62b6c9c6a87640a5cbb5a89ccdd1f4ad4e5241aa9d595515e8fb555b683051414b66aa1a465253917a631547f2aaa0cd60b1b18a9a93b54cc54753546e9e14683aa68dd3d1626b0720e8fd5d1b4be8226c4d98432902a493a6aa5d6a92c3d3329e99a86609aa53d695552d29d33b09239c94f9795f2932d0993069262aab412925698aaaad45260a97a834f8391d5045a916aa98149e82a7c1e7a524b916d8d98ea2d04598bd35541a1a672d16649ac6c9c3e4b0b) (br 96 (k 7 18 0x11d46c328791073e88aaad3c62d046f30d254b89b31425d1b92c2f2625c6f26aa9a16c3b78c34d52b42d258ac3c6293261c8d33137569722b485a370d6196d474bda0844c34bd4cc14aa89b87a6e4150b41ec626c9f158811943b21a92ced6521aaf2f46ad252e2535547486c150b2925cc1e4eb5) (k 8 20 0x2d51d24aa4d044b97626d279baaa2932f4a65a25ac549d570d2832305396a929869720e5a2d4c5a08ad20e470b18691c5443532434c55a83c9464cb16822249b2b586236a7a8b0b4d64b0f093d060e8a9869893f58d3b48c1c5864c937a0a9e4e4bb2d8a75049cd3cca2750620c5b1bc7241c535771f5fc98abd3f53c8e21461455392a91548d2b4c5393fd0c294992bd966a8c353d5a53e0f2708328693d054f838a753e570b82891c1d2522ab7d444cb14a0915264b392c2e1e24b0b50cc523a83895a0f05a188953cad46d2b50d078598b6f0e262a16bb0d582a1683c9d6a41c48e0e8ab1556b9)))
(br 148
(br 84 (k 7 14 0x2d44195f234b45a49ea3699d04b598a16a8856995174ab34d241852e679664f4ad4758252d3398b2c67a462f982598932cd234babc58cba55af454696b5a471f92c3c24698ad446d6a3fa5e4a96c0c9da3a93841c8d372ad3b928974b68618692a830f24aab988879569ba772529e5715) (br 92 (k 7 14 0x1232ccc185a3a296536ba1e8c1294c25d92d3fd445da0696c2c2cd22c194e96c9e1ab52469c89dc7d23455374c68628253a36b51aa8de3448daa4c95a8da4545938a52cd2345491cdc53d82529670d85c1460a4a8a89148c8f264b11fc830feb5a88919664196b254f48acae170f0cb86a3a8aa36ab) (k 8 17 0x4ac25e4648e168fa3623c57a5c8321651936798784bb54a727c1c6168fa6c81a8c955a8ad23d3546d57251252252b85a4f1d0b54d8fe858d593c344754613699c35252deaaafa43525a0d442be4a529124955a9ec2c3349720e4b358791b1363895a5153e4ac2c5894a6046acc4418faa5a88fe2674b0fa52d564e53d2785c3422495a5ad2a092b4f44fc96164354140e4f1d5a85656267aa28f8fe16a7d2c4ad47e6a8da868a9032bcbd15f4585c9646137568ad9e8ad476621fd0b49e1ac3097254ad9e8e22873d4766249d0b86ad416b0b5461b4182b044c5829589398e85b54a32b425d3340c99a97275a89b87b061a17ac35048695a5ead60a91071254c12b56a1f495334a2a9eacac61e55a3e17a65c2d432ae361823895ab581897b0acf534654912956a2a29b87b061a21a8914a86a560a99)))
(br 96 (br 156 (k 7 13 0x85c9503454a312e1452e6b254c960e0ad2c5074acc546907258585ec94975062b2305ecce6ea085e9ab0b15a95c8c8e97a81d064a0bdaca832583a62a124e236afc368249d31435863353d2e50d57d514d45ca7b2748d3305) (br 164 (k 7 18 0x18a8d3544d6f426962bd534cd1865ca4a16d4952b85a84952e45cc3d03308955898b1d13b33d4d8e830a8497214b51278d98f255e9ab3d05aaf4cf9e8e25889ec6cc7354712c64a4758b3516a2a31d92a822365c98e9bc761e4953781cc44766e091255625e4c51a51a4c88d3e9aab5a092f2daa998b1d5461f0d0869730fa0aba929734f64715) (br 168 (k 7 15 0xaccf52b31442d239b9aa21699a28cd5ca3a8f945838a12e607251525cc544ed322d4834dd0b5cc342661aaac144d61e3556f4954f24aa7a670f8ea064753786887a362a0d2c35645a6da8eab39524eacd3e0b31) (br 172 (k 7 12 0xc54f4bd2da8ea7a4752381862a860e2da616d44d2bf3d2c61f2527a62ada605034f5792c4c592cd443d252e4c58e840e4687c960f3124693a9e83a3a46d0b4d49ec9c9ec7493cc68305141988faaea4a91a5715) (br 176 (k 7 15 0x16914aa12d53587a071d4351514f65712b4af22e6e24091d5ac144353145505bc893a16b4cf58d5b55d334c698b1d49482c557218aa143cb518a4da170d4d42d33d6356d575725e9426691b86c15321311e4978e8af47e4b0f2855341) (k 8 14 0x454a1d3c08150cf2b524ea1b0e0a8ade53349450d9553e0a62a3ab904aa34a18e92583a2aa90cd1f4bd92a62206b543e1a4c4591945d334bd25698c34a18290f23a354a392ad43563a52a845149123ab593893cf4ae974cda1937435434ae17055c92f07da298e8dc2d032e42d4976292f469362d6170d19abccd449d8557447e7a3d3357242d1b86c15320b98792e2f5433d15759d5b5b61e81cc487a061425ea3f0f48e362c70f9b8d528573250d527651a6a85cde1e91c5553410a12e67a58846d5785a0e42c9b23d5f87cf44699a388bd2c92ab121e85b164a4f4236a15e67a5898b259a9413544cd6553d5b8796b1d0d55aa9e8791d4d54192c1e6213d3156b4143e1a2beb54d54330c988b99ed060b69)))))) (br 84 (k 7 12 0x474bd50c1c354bd50cb451aac28d57151516a8b6d046596651ad45acb4248fe518bb5ac8c268f22251e2d47952a7f0f8e85864a49c1c83883c8e5a8fc6d6225a91c7430d3391a6e5aac60624aab14e61ac62b31) (k 8 17 0x4f411e9ea5656c8e17251412f64649d2318b4b8e8a117b2596c1d1543495a6e919374b51548c53a9f2b25b0d8594143712af94593c144952f4351562aac8fa2a92a4623a31a1ab52aea21966aa7283c15239381ab4130e2a5aa46a7c1525a18878b583a071d4558a23696ac72508d25c67cb53b47c6992c8c4969244ad43551b91a6a237254ccb530e3b0f0b946e469a88d973238e88da8a9bc956b0324a95a1e8d8b5839aa18b0f4de3a3149b57cd5a08c549e5f0d087c1ca33568226f3b43e4a4b50f2b5871558849e5e8aac53548c8a8b553e8641cad93c15220a0d160e49d438dac4519aa277255060e9c90f18c4e52583b15731d1624e4b98ec0c39a7291a4ea1c154331)))))))
(br 131
(br 92
(br 140
(br 130 (k 8 15 0x2872726c2cd638da3ea196f90965475539388eebc37e0c6c932bd1432cea68ea9e721975358d43988b4adab0a629ed4cadaa7715667f4f153a2a3a217811e4c194ea54fe9e4772ab5038a2c6129cb5b8983664bd29cb510b815084fa649ea3ab56098d456c35d0a5cf5458ea4250e4e14e90a7e47acca5d8c9f91f5350e6f6b17a435394c6ca1f51d1cb4247545594c22729ba4f1d6356d2c2c4a72bd6c85ec9d318a898d2d15574a1c9e7b41) (br 142 (br 94 (k 6 11 0x6c4e2929e4ab08928d6538993612ca58539628ea92a7a102a727a8b1f5955ac9e8eb25d0a844e58a9e8794e5b341071458fa3668291) (br 85 (k 6 10 0x39dcc4793e87acc64a4c545655092665a935316741843518cba9d6c26d1e3f93e16b3fa589f29d9293c0c9296a81acb23) (br 184 (k 7 13 0x1e4655ac91284288ba52a1e3c851174a74114a244814dc83438834dca2144a52d8c5328c5214a51d542a7196a4c944fd06498a71445d14e75a994b4fe161b263d0525919bc10f4b42d2681a5a5495356d23494ce1424faeccb389032ed46b5) (k 8 20 0xb5cc8b5b68cb5d07dae9bc9126ea7332b68ca53c941a491508bb41871584c15a89fad6b511e832e9314b53948d92182988e4b694e98e84539068116a32942693a811e4f29cea48a849f91e5d8a73aa0cc92888b29c5d1d46f324c7950a11bd6b3e860a7c775a9379294e1e4c95ac6290f30d04284c1598b649936519371fd965dad44dd0b48d4628d966f0933894642a9cacb12284cb31502349512ec950e27d6b14687d0491a6e87ad4519966f102a70bb2513f49d375ab0eb5879a79379294e750d8831965da045a9a44de4a538c15a9d45a98ac91681d54e8310d0348c7324c5a8b621469509265294b1fd92b316abb126cb31c7e0bb38982c39f56b21e418df411463aa9c32c8f28d42418f325288c554448d66639467d18e51a466f2b685a4e4c4d99ba9c378ea49c94c783)))) (k 8 14 0xea3196d29d32b89574f4c453892a0c53ea6adaaca587f28d4e32a85335912753893d74cd4c866a64b1a9ed632d315a8b89d4538fa5117650c93b8a669e53d531475b55b244e54ba794318cb3b199a2ce4ebd2da196b231ca32d5922857a2f64b230bd324b5aea4a143acd8c55d3d6b494b597d1c5e973595494c57153d2729ebda194f58d43ad8559327d1b26299331133451b5251336d4f462a7a269b2bd91d04a784b453cf543594c96a2429ba729e96ab6a6486a7a81a096b50486a7b4f6493d6558d5f56d594c95e8539235913986afb411659ca96bda292d2f57d3259b0b)))
(br 144 (br 145 (k 6 14 0x1430615fede9c9774549cb695b3278f6dcc9dfc9f27ab6dbd392ee3a545375b68aa194393d04988c78e8b32ae4e27d76b5) (k 8 19 0x28241ac6b5d6d5326f43073b9b6e57f26bd906b1aa65baa22ee874f18a5ba86a9d15312832709ba734f5debebd937b6ae64fcb7a734fa194f51d392826a9764fd0c0c2b7d069ea3a869cade3650e563269ca869bd3ea657d7b0bca1a9cd0537af936bda874f2d6c626d6f4e4bba29450711fd4e6587f5593f5309fa9ac75b13ea09418fd0e4e176b52874f98c14a892f49d0629cb5518879425ab14a0a6f2721eb7a990f3256b20a6f2d464a9ec62ad374b4c916e93c14b59594f4ad39192878abb696ac565d7b8dc745297157d621f4a558d3d515274c9255e853d3c5bd39a7d054555ca0d0c50d49a0d1ca2a83272df2b29ea0cfe0a5054f474bb283275a91d49c5eabeb9a0b4f21abeada9e97a8ea4f4120a8ead59225f7368d8330ea32cc9fa0cc917721d765cce62d565b7d149fc765b0b)) (br 108 (br 130 (k 8 18 0x10d10b9112d53a9f710d56267a4369b8114d2154eca93d4752da7a44c1142304ca4b4fa28cb358d432871b4dd539e91d24e95a1e5a63e8ecf46ab8ad8cb76a4b571e092d3054d24e8ecf7229f91b42cc4a171d0c12f6f3272f32dc284f9365492ad50c248a143ca3a289234d23ac1b6d0453a9e166b1a86a9c9d3724f2d07f93caca1a56a99273fc6c93a6e95c2c5b9370fa0d8446d5d5150d43e769fa6e53d459693b51656145d090aa114e5adc4599875c55b1ff124dada4de17418ea474905b9831d4b527a784527d0d4ad2d4754e2f4aed868339) (k 8 18 0x9ea1616aba2565ad525a7513ab12e2525795a525c1a7298a76062a049329531c198c95e54428fa195aa52a1c938a54f6a262cee82263835c53b1629e94a4c6e247d3d53e7741a59391c4d596c743ca921066f1fc9fa086ac7d5f27c8e91d4b56227daaa192c8c2f646a7860cea439cc4da4c5049a52c8cb318a63966510c55096cbdada62994137414967e478a926d4a8316d0056e2df12216f63f8e2629e63b0f1416a862a1741bea9a3a8b698b4b4b52324e628d5b6d044ed4da0c944ed955c54da0de492a7ab696b4fea36929a9d86adb4a55489fa1d8aa8cc4275713554d21e9b9d67e26eb340ed626cf3498ead49da5e42d273153b8e87d2632516e62cbe1e4ec8351d0b968d53048ed45312a34d2056b0d)) (br 156 (k 8 18 0x9dac44ee5a95a3e97d0496a364ed8aa197953e1693b244fa9e97aac51458549af9fc4fadc29cbda7959a0c2ca0aa63698885dbd434fe5626531919432cd2329ea0d164f0527e2c30b21b51ab8a1204c94158e49e8a27685a37411934b1433711ba7cb4a0ade93a5e96a6ea5a36ab24f0548cde18562ac2b6a4ea8d06ba087144a5b8b4e9d89e3290b49d7aa108f62957a88c63f96e93aaca0aba93c15163155142d2752c85a4f3709d2058a85a4ec910a5daac52d3f859365ba4f0553c744154e2a298962a764846ebe9fa5e8fced6326e8fc7561416831512b8595262a4ea897d284bfd6499504bd9185ec8ebe42d23a58266165ea8e17a93c2e8229ebf93f0b49e3aa19b8acac541162bd2825ec8c31e95a82a1aca4e5ec2e5a2f42f6774129e4fa7e49e6e91c755725) (br 152 (br 130 (k 7 12 0xab47d0d49d1d0933087a278cb548fe1fd3fa19534ad6348d4393ad4599265b4b757e7657ee62dd5fb1853adc7f2ecc49aab6aa6564750da994b58d53938c14ad27a1d0452d6e47d3b4dd5221b4bafa4eb19274351da9a874f) (k 8 16 0xb53245a9925f1926f066e259d3565a7f0c15096a315929f126b19470f4ac2de1ea7a4f2f13b10d4b676aba0887d06ba18b3b0d59d98a93d05931517196a8ea6a1e4ee822d52f6ac9436aae16cb34be9e16d57ae855a9c8b13b52d0355d3e5a315511822eccb5493f2956340cb34d98b4b5a89dadc4fc9f1ff12ab4b49b1962c54296b144da776d27a4e98ab5a0854ca332d42c50a365cb3628c6ab13b55db49da6e6e23e65acd830796cdc32953f51851996a9317073b16e5aa9e53cb59ddcc4954f2d5677b05b98b412d6776318a53cfe4ed6f1b8794b53cb50b10c5512e86a2d49218c8738b62a6b15931d0c1326da326a21e4de3429e93aa91aa60adc9d9825594264b1682294bb5a84ecb52858a6698e20cab4dd1b5dc7434976b116e4d93e5a976d592a4f23)) (k 8 18 0x50cb7316373b0b59da1f1f2772b42c9e87d1b4d52954210a5b93662a3c4fd662d9fc9f26e93a7e4fade6f55887292ab18b3b8787f27b2727b0b146c55ac74b698a54469869479e93d4350216b7346d4715642a063b2509dc7c6c55d5ac9e7a2af3b58d454dca2cae1a4f485684b527a869863b0513b55a3a93a0b1515f8da969792f5764e2368f90358ca797757a191f4ad2d62cec6ad66824b52f58ccd49d2b858a12c421d3b2f4e25846a1a4ba4b69a2ccbb28d0a1667f11f59cc51f8c58d90291274bb29a5995662ad64f4117b0b8e93b42c10ac59da3a14e37a6e97a3f3ba1a1631b494f64f4105268662ced1d49e835d062cec57d3747d2f9dd0c97d8d0b49e82998a85396aa7c2d438294129e5a94e206abe0cab4ecb6d34a6e453da0c745b45a957498ecb6a2c9))))))
(br 102
(br 100 (k 8 14 0xa4a85554c43eab685c442ee4e85c349aa228da17191318a9314e50542e1a24ea12f25be9f3127258c362253d278cd0c86a32276632ecbc90c46e768ca0d27a1e4c88a3246caaa84651f48910f1941dcc42d1521b11293194188c97b1d53493c453b31d8c4dc7b29863a4e532d95620a86a32a1142a486286a32c3a9f1129e5b41d4c88a1a8cc0c4d55d43e32869194362226f11435059890b15711436f212b1943486963a4c46d60a52c4e2438f70d0b64c519436225ea3c85c6c47aad4eb3) (br 140 (k 8 23 0x16662d3c59a0655aa215b6bc698abca9c31cbb11e458faab15a31c732ac59a884526886d471a29d25629462206523cab928fa45c44d22acb313e4388f55a9e3a2ecad2ce0a2b44761a5591e63a9d4a047d0c5354d03269039ea9cb35ea84468659945731c8f5e863a9d4a892366395658d035d93520888b1d05388c8a455141413f63a8a48a0d0f1e4c225c4a5587311569124a84fa16ad4d85de860dd06b1b1cab039c18f6ad509115e882dcc3994f41d4c5397b6340d965cd8f4dc914b450e5aa2a4b1151c88c2d2323e81937a1a473562a649294e4c87d196678ea62a64a748935294bd166a9c761e23c59aacfea916e568889428d2b488974752f4fa26ea2c44469571d16688af64a1571147c9532d32c1) (br 136 (k 8 18 0x549ccb326abca3a2cb4f988a94d4ac953032ce4aa1162609225492a4d8a929d42658a759a0c3153150a342a48d9ba4e9d87f2a4a8a964192a19491508c5569cc6357ee62d248cfc4ecbc4d869264a9629962352f53cdc4bd4f9bd7e0610e93a9d6b5754fa982c4a955d4592abb4b142a759aac4a91e4685117c97508a12a5964c448ab6b9a1654ab45095a54b2ca5e4d0628a3f8b155a64692a4509527915a65a0c62a36062725495abca62a117925d329c952c509962a3686122a2d2c86d0d672d13260952264c147e1a4dd3947d422b2a1b0a922d2a4a72549834f98c14b1ae61c4a956c98a6e9da5f63153735689dd8d8a316a612f5666eb0a8b2554d5d59c3c4c952356929889b2dd0b2a46092f4ed374c952c59294928a9bc956723) (k 6 16 0x8ea6b252641f69e1573508d62a04d59289aa5ea4a76b1a3e2ae0628503918a15251f8786aa9b2396c9497c349da07151592a5399ba3a87a5a86d3d6331))))
(br 142
(br 98
(br 77 (k 7 17 0x2826330a850f17b1953c5093b878bd8c9bc7d29cdf2d4479426f96a2d49764e5a306bdac73751cdf47e3268d3b2776387a8c5149d31eb64a8be56c5f478de2845f4ee6e11167d664a494fa2a4b12dd1623ec1366ba28d6b2310da092aa790f9b9112f51f3664a2ac955a9beb30458ca4696956a693b03) (br 62 (k 8 16 0x5a94f192244b890a147f24681a755616d215d97a16681b2c671c56a40ca8acd4e6fb24388ba42844b0b4f1923292e55adb4129ca0c94b5888438d27117589153a094e9296b11989be282a796a53c449baff9d1564914129e228f97485494df8caa48ca065051943d465d96e2ad66232ab5a92216a89464794b92a0a519102971e5526fb040cab332cb729ca32744eee491a4b954384091e97234b53a8a2c4485494c19d8a32a57ad9) (br 57 (k 6 15 0x21c2748d286221a8e2378cb4dcc11c4951bd0e1bcab22837a1ca7411b2254df5d1228b0a1446b233911305526cc94df) (br 52 (k 6 12 0x13e6f22238a2c1693ab537c609528c9b22cc3664a2f92b233088d8ca55acd6348ca35a854a8c4315723378d9459be87) (br 47 (k 7 17 0xcb439bf4b43c8594e459be1535396a45cdc9d9bd0f25d9337d0ea319645a1e22c29d2547a1cdf1250d21a24ced1b51dcc53865379226fd8c12e91538a643e4a459be63222909b2649be184b537d2323119539169196b03) (br 42 (k 6 13 0x28e6e4a9966f1426c93b545928ca9c8b24659ad4df156878cb494b522c47a9d46b1855a8d63218929e44fe5cbb23e4648c97318d9324bd599be87) (k 8 18 0x29aa72d4df1465994d5396a459bf4f16637e4681c9c22f0a969526fcec64a322d56f19c8ba586722d561c61e6f9190e265a4a6f176b51528b11937a6ea737d4609a2d9966f2d4a737ec643c2bb2655a8d6337c862ec29a8c1fd19b1a9c54a2cdf31937254559bcb68e29b92a5da2c889b3252d4df9183899647d2ab51526cc9464956a759a1c458b35396a6f89296a4594e6fa8c4314c2d546559766fc8c2ad4e92acd0e371465b8b328c53a0828d923c8c946ceca12dc3c9d54e2851640cb348d6a465216f8471bcab0e30f37c9296a4594e6fa8c194de539bf6303b1dca751ac66f90c92864a3363539166f98c255370ec71a0919444d99296a6fc8c1c4cb2556a324ab53acd0e411512548537d923885a9bec9464f218d02448971bcb537d822c46f22c64a9c448f2b537d224b)))))))
(br 101
(br 111 (k 2 2 0x32525) (br 82 (k 6 12 0x38c649ea850d254585192a4c744919224b250a1ab508fcf454cc5929086acc5b2869f450a3290a2c648be97a3e909b2a7) (br 77 (k 6 14 0xab2549d2a49fad49d9aa4e9b25496a0be67d2f0636487d2ed63052195a16930de878b52dca941837adca929cc639d8c1bc7d6094e5496aa316a5e9828c97f55a5b03) (br 72 (k 7 13 0x5496e55cfc55dac8c82f46d37a867a988614aa1b4114b37855b248d2f59e8fa7e164d9224955b53d262b6a7b3fa784b98e5ba856d2553d436d67d1515996e638c955a9c4657a8b27a5095231e3260a4228527305031566aaa464982508938c9125488702324892a4a121b1116681c6493c86d622495182a14f454d0356d56a2a6e63c667eb5) (br 57 (k 5 10 0xb32dc599352343f8dea155813ac9445567f33d522ac85234a1355215b9f48b) (br 52 (k 7 16 0x1565b9bc355126088ca4cd550ad49ba326cc948b1375e50d5a95613d63515a4d04a0d6582409124455226aa8b04b7354a998a0a28511908ab274a925435692bca84559522ad1b59cc50d64844ad48b2349d28cb72a5b27d) (br 47 (k 5 9 0x116519aaa1093b567eb531c25d425e94663b045e96a4badca9) (k 8 17 0xa942cb71826c92ab69219ea4a03ed648427b24c603d8f2de7f4f055b26a254d6325ca728d52444a9b266a1528314d535bcec52592449115490533db260a43271215e96a2cd510feab11ab56482ad42bd8c8d53885e8c6c94089d28c64ad51225aa120c8f849d2d1f9f893b5ad450992b36c83f8de8fdac55cfc5998d82872422ca629c8ab12a8591a38ad4284955597a8528d924dd0d2ae3212650a0651ad4c70d55091a4593ab76c8a32cc324faab31d8216eab2755237152649821d50533ec616e54b64c13267619eb354d039389d9bcc763cb70c9304d95092a9ea4b6ba78bd2d439225194e45ab2428d6a59b6455b050e4107d5a8ab29ca32cd922acb36092c5b889146d95a859926b528c8553919928b52dc954582c95296c445a96e5994654982d917b211aa35662b690b86b24fa55))))))))
(br 80 (br 83 (k 8 20 0x18c792ec59a9418c718ca169a96e5491bcf8a9c5aee2317a54a42428ab2c54a6c9926ac9c324fb3b1aa639b2648b441ae6a9a064996613c63cfc1fc7c97a7e2f1fcfa370d5b1ae6a9a06598a3214d53e9045b8ca639566a90a324d5529545e9b26498e6a92640d5324d4a5f10620d7358c935aa425594b2ad374b455c65215e83d91e6c946a92747f2ccab64a1c0ca4ab548f649565990a54d635b88528d8e91) (k 8 19 0x429827d0fe51a1ca50fa429465b976730e29ba6c0ca7d9394a15c652aca34387d2dcbb399234dd37a307d5850d9385d9f4e61f53f439374de542ad0e2ece6529361b07d3990d9394a4d8a40fb630ff771cc9b21e922dd2a2dc772ed0610a51b3c3f43c779b8dc9383eb049a1487d46c65389064509bc9cfa1c4954390b52d374d94c9b90619252a327d2ed0a5b9463889b29de458c9b21e922f6fe4aa6f6b09d3e85edad3f2ee92c88c128e6e10e429465b99e5d9f5062ed2a1567d0fa691cca526c360fac12dc5217a5b99f5346c6e304a32dc8310d3ea36329c48a2ec55a6e4a9f4a74f0876ca22256ab1cc9b6096246c9d5e977250cf4c5219ba368693a6c94628d764fd2f27d0d46d82b5)) (br 77 (k 6 9 0x21d05162931dcb723235a3e58af4c70b56c9622f50524a95aac5e9567d14b4ae1a55ad5824948d679beb3) (br 83 (k 7 15 0x126b527a515378ca4abd31c4492a469194f5312486627b272629ecd4df9d86ad253118f191c49ea0495236a21463f9be872fb248c85453b416627d0fa4a9273d0812550e828cb196496e224889f57a255aaa92c41124aa7a869bf3b1aa408df55d45925989358c8528d156396e9109acc50d18f1964895589bea5) (k 8 22 0xa5244bd067a3f3d544478f29f8e34f6493a10ac9529416c96e2a4a5274895d8874dc731d4a7aadb969d820e29bb24d9222b0a24a08e3195e9f44aa1a222a93649d2249509560922449526c9415ec64449b24ec34fb9504dc71a7b24b72ecd910e3a956c127438af4fa530a58ca1a5e82448da0b24d92949d2dcbb2f4fb790ab2cea8a82c92ecb703758c87a48e29baf4fb6b04655242b24215929ba243a90d464834dd56c1088b2552d927444af4fa0fb19434893654b5d0f2148722c89ea6e7d1c4d2435372ad51648ab1f51225c9f275b2548b3aa2c92f427b04a9488d952ad423620d1e2252b55a1a872322d07d3a8ab5e88c9ba332717a371568692c3aa3e551414c4fa38a1a69608c133c9d3985ab049d2a449a364eaf5b258c94df))))))
(br 82
(br 157 (k 6 15 0x4ca4e9aa72c12a414f4bd2b47e862347fafa7293b261aa72b45b94ed913245843495506629cb254e56c54df) (br 152 (k 6 15 0x566328ad745963290d3c22cb5161176bab695aa78c858a9e2b355344356a50cc957d4b4aef34719227ab6983358ca9a86a5b4128254827596b529d922d54f2b5830528256c8cdf) (br 167 (k 6 14 0x12f515395354723341053a8561504918c98258a4f35119584b15466a6ca4e64a72a0cb48f9665752d2354242d435167a2428c9f6aa31cc9538993055b0512f5350b93c34df) (k 8 18 0x2d4a720a91a6a2b4b35e94e24682a64a748c64574bd24633412328694eaea833912a569232b632d91325a8fa56b04b137c2aa59b24ad4153748e42486824853d4e489254ad12b2d6c865d4ca1cbc9ea5ebed042f567238cc9c2b642505392552d2b5b250d2f48e320919aa824d616919831912b82a5e91a5a56b64b115a31cd52ed4f2137e8b770a2b2e32388a2c65122329cb2cb13261a1b2991f48b4a9be1398693a6ab24b13654e242a8d14d92c4c137d5b6d11949e8222a82b2d32464659930d5a86ca655a48493c6515539bf6309149e3254982649b22b4d9b5945366ba574a92c539365160ad9aa4f194e4c92c4d95391925a90a850da09bf59))))
(br 147
(br 72
(br 111 (k 3 6 0x324992a4b14c519) (br 83 (k 7 18 0x1192256b11284a9166549564444912186ab2a8a7a8cdac4c50b869128cde48cd04ce0ca4ec454121b3b42d052e855c3532434e2c916656962d916a55adc8c8991d53ba1943c1ac609788a9a85c353746c9d59864aab113644cc6606c50935595a588ab5b90d4856ad5) (k 8 18 0x16a4ca7c4fa2c8713697136cf0d9b685a97eb61d8e24aadc6090a5b8853b99e464648ba4697a829f4315314d521416da96a9a292322467f1dcfa3713d8ca0a45a09412dcc12982a8652e91a434e2c92a4a1142bd1528cb1486b056a17b190e25bc345466ec54cacc4456a4592a3258a27488af5422c25a916a19aa7a14d5a916a7c4662315312ce5a18a9922e2a2226aa9a85a5eb522e1a097c352d2f56aa7c448897a8b17a8da7b418cb2c96a428286f54d2f8c9194144d4fcc244488a4682c64d94c88cb2d1612a868cf2ccf2629124c95311414a493321055b2cb7314cf88a4697c656aad)))
(br 62
(k 8 17 0x36455b042ae0637cb741926a719e9097a6094ea11269524a53906918569525706564a7c2ecaecf9b9058d8bb4450b86956b316e5599e05645a369752c832ad2615a9752c5ba0ec622cb72aca6318cf4fd1f2ac359567f59864a82969569bc46066fb2c4452d484df918dfb18a927ccf46c652ad66c51965999e5e888a16a097ab528523415b23647f4c8d92d55212f3713b2f66e869aab52ad1f33c7f19f23608235831126e55a46bd505058c9be9b)
(br 57 (k 6 12 0x1454844192a5098a25cc1658fe9914296a3255c946f14254a2cdf0852a47f4c85592f1142d3592842ec691b14de459be9b) (br 52 (k 7 14 0x5f1fcdf5a9569318c2ae230324a304a91aad91965dc656a1774b56a4cc44bd1533581a466fab49285727e6e455258d8c94961a55acc37e46b18a926566c5049a06d55a9be0ab8897a9ac0d2337d8a296b1a569ac945ead49959860952559be93222a0c0d969b) (br 47 (k 6 12 0x246b5176991bc8b37c49a06a713222cdf569065b94e298c644606cb2426f8a6c517a5b86a9829ac0cdf568d55145057788c0d9609788a6b0362a469b) (br 42 (k 7 15 0xbb264bd354126b52a5925696e40d7a2a576a70559bf5368cd542d261be83b18b520cb72aca631867c4606cb08d956b52660a2a52185a46b315d37e46b1966c51164f99e3788d1bccf27c4ee8691a074537cca0de67cdede20691b14cb4082ba8229b14659fc9f33cdf55862c453b535058685a962ad2f4cb305aa9b) (br 37 (k 6 13 0x5696a62c445e98a9190d59b6459996569bec12069198a15d0d2ad66c914320c8ca830312eb348c82d6491d146acc5b21663fa5c832acb548d622ad0d514d5609be9b) (br 32 (k 7 12 0x48cdf1114d606a7156418c604f9f8fe67c4606cb0df91ac6c505eb6479224c9284a95a91b4dcab5385b99482c3532b306594e83b198a298c5a185ead455a64df5989fa9e4f8ff11504a0cd606232c52ce469b) (br 152 (k 6 11 0x125484df30660cb3a594bb18afaab4f5048ba98cfa1c445496350cbb8c912256b5504df6094f1bd93051351bc9b5aa826fc8d2f) (k 8 16 0x26cc927288a9aa0a6a85a4622d37211426496c828dea0a4ad937c4948b6787e0fe7e37a5e6f8dc365215092559a1a484d95696348d8a6f862966589827f6345998a65c8491a0ad937d364650d2546c99254a9c6c9bead246c51b29096a6f8b12a4df55a1a4e9aa9bb6871254ad31455a1a4e9aa9b21a22c6f1b2a75092337d8a37d5b59d48a4a4292a84269bf1919258c34919bec52b44ca32415b231592548df2a4b1365376dca89515686acc609bead314465b25aa426fa6c6093613292afa86a85112c4c9908c52d93748cc9415b26fd67022d2be9b8cf47e96415358da562ab0552c62d046798aac8a72cd7aa0c64dfa9862ad55d22d4137e460ad509b3112230d0d988c660604edad712cd7788ab2a6a774307f5aa83231119ba729aa46a0a5a86a330337d3745))))))))))
(br 152 (br 67 (k 7 14 0x484a5a2ab1a07114ec53496889a6de62286a42828a58c2819523726a8293479d1ad448d035aa2c8fa1e5dd5340e22a386aaa68fc46762cc6122ca782d3c152c5286225b53d8ca1a82d04df0b52dcab48596629662833758446aac88a3d0d2045ac14df60911305aa304d5548b2c454748d410c1418c149b55b29b) (br 62 (k 6 12 0x33d192cc256ab33e6a9d93b2ae22409aac12226090282aa4889aad91126495225b11435214169e3548ca4282d3d4e21b1151d3b1aab51569da9ef2145b6a5b1145450d928cc3505a09be91) (br 57 (k 6 11 0x16316e6c923629674118262891a6ac5818a358d0365967252468b11962828682bcb2c9d25e9aa324695262ab4de31454942cb45a44df) (br 52 (k 7 13 0x182ad314b316e4792e54a062cc8f298c52cccb18c8f30d3c67a762accf4ed6b7918a8b21a2a58a2a497185674137c5b9aa638b4b04d5364a95a9be52cc9a966fa4ca358c82a2a6ca426fcad036583796a55c445a95691ac488a2a9293b3537d8a0c12766b252d5669b) (br 47 (k 7 16 0x31ca795ab521a44521a7946cb1968b1268189da6f114d52f46d1f2a697c65214169ea716a18d4d22b3b53de4628c53061a23632289195085a9459667a0b4137c5690f4dcc737d4629d264dd4737c539bf3bb1a562568a9bf3b24e8656547535413053b81847b14c7356469b) (br 42 (k 7 17 0x21b3b1520f30d41676b526a8c86115b035a9164b58c6b4b2cb48d2a6a2d3622444d5535474be1a4d51b908a782d3c4558e2c58a59d04df11fc18e29b966a1a9aa3a82534cfb1875222ab53547506069586294e65cdc6ca2ac713e3fa568aa3ed5089889b30d9d95d0d59296aad24a5aa42b3918b3829be9b) (k 8 18 0x25a9ba568da3e57e1b3b19254af21e4448f254c45059dad45a95282982324c186a3232d2a4790d4650550911435196296741030b2c30ace8222a8cd054f6315a96903145d6ab487d3481a772d88a3629ac1d0c62ced2f868cf324c12ce0a25c6146e434f37c4dcb5c18b5598b533e8624343a6a8e19eb32228cd0e8229c7560d4d33ec61d4b159462d64ab5354750455a8ea0b06069581fd436a98eb52829ba06ab26e639ab2d2c70f4ac6ac7c32cde3f93e67a1f0d163159d86296e6c9456098e6ac94b55049296ab3465219194312e44952b522c8c953412cca7829be9b079224df629aa2b4b3206cb37d8206388a8e91a35412c4d56c8492dd510c9164898acec4b84fa58c22b606b522c29d1b4b96318cc52ce9652cb35a8a645844c44d9308cb81d3c38862b261a4353d8ca0b4137d224b))))))) (k 7 15 0x21a9ba2a92d0492a6a86b14ad0639aaad2aa86b2c4dd4681b165a2969ba845489f53e9628e6eb50de278fea7a5c4f99e29d26ab92983306b516aa318f0f50e3e15325152b526447e4a4ca82c591c443165a87a6e918970d5658a293b11534995698ab528258a864a2c5372ee3f93eb29aa5899f2d4ad1f43e1a47d374e432e1a87cb52382b64df)))))))
(br 134
(br 92
(br 138
(k 8 21 0x4b495ca549305314853713d6296e45d374123e598c30779db0a9ed048fc5c6acbc4f6771b0c33f99c57a56cb25e8f06d14c55a0a66864853145eda03ba7b414e549a1cec15eafabb17a1cc459662a4db4e2282a4a4229e3665cec58e831722ea0cc58a0a74adaa65932a0d64cd8593747ccb2252b46c9993b2423f3b56682a4a625062e2569b2dd5f948a4b14d564c3c506861832932494a429915faca63419794356d4728264d65773356d1e61719)
(br 96
(br 130 (k 8 18 0x51444d349091d4854d2db9357c95e2490d5d36237374852b8585326d3d15d6e2573b5dc95d8d4f6d4614f687410bc8e48ecf68369186a296ad91272de9a29681a6cb7ab927486873106ad7d0b2dd27b58a5a434f334a5a07314ed27a1885d3d1d4ec53e86af96f31abca43f9694f529644b2cc52126341a18186829eabb4f286b4d152733637192ae2525090b8ed5cab2a694cae6632d4317385cae2e225294f4ab28532618b7465432aac2a168eca68339) (br 140 (k 6 10 0x28a5aa6453d332f2731711b4e61627b4f4c52797a94a18831e5334be9e66891295a160e4e32d652945ad0d7598ca4204a527b179798366447ea3415b6731d) (br 135 (k 6 11 0x16ba58c2428a0942853fd44ab94a4ca2e2a3575b63aba88129499a68a0a57294749992a6c2ccc34289b15e962cd9ab7146509126690a1e4ba2889b40885a6932c5) (k 8 16 0x93ca54948449d2b475174d84db656e25e4fc758a13685927a188913522aba572904f9324f2455794d248eae2a692f529ab315ad2c4ee5665abe598b35b8ad967334ad034d93b5246d2147913f1d628a53554515f21b562575130ac631642a2a376f09a3c92a2967b5d0d510e994d89138a1662d2ca1a17035ad043546747536978512658a32b2953493a5e85b5449e5290a6485a4e268c2a514a62a1693c756b3708508f2ee2e49d944f6ca7d276a7df59516e265368b94f85a944d8391853262914be88aca8772573d529444ee7a15445628ab27cb726c26cc31742d4a69a09370a1cf5651848fa7281a669baae90d467741043ac67f18682989b31742daa19a1158a6ad0421661a0a945453d316829894a90ad485a4e62cde3aa1))))
(br 89
(k 8 16 0xab484a14e416a99908e298a72a5534559214e53341099508c53652726556b115e535412ac7d478bb1ccaf11e39a4e914c946c912f27d415589b284a39b898942a8c947d30d414861e5a9922e25094b4e66255cbe331d16ea8936264a332c659e6321256cadccb265560a3a7996aca6266d0c2454147ca39799698c6465c9d92565270ee438fe93a3ecb4949b28d6b2914a94a3a13e9928ccb3348e8fad95091b039cbc4348a64a332d922bccb28d6b0b079284ab5b921505312634d65821523192e2c0d2442932a4a84429772150636146a75049930e7305)
(br 152
(br 68 (k 5 10 0xc92ad0f1196396287a5ea311e8cc6c8796b250c92d6863f90593936d520a8790536632ad) (br 82 (k 6 12 0x286a8b1c9b0fe8c936a321e31e5e4649b4790ecb14255adc459365ba72938c23990f3f9465db5482956ad) (br 54 (k 6 12 0x53c8d99717192b2a2ea9a8ed553487a2eb131224a9a928d25889b6ad04284c9318b1324f22b5773b1966a8ab43d6ea89924e6331d26e958d528d6aa0a1e64a3329) (br 33 (k 6 12 0x1374ac8326ca312b6ace4a094687c949da3b1b18e57946cb25282a3258ab4b70531dd4e41a56354834e4a70ac8c93ebb519195688c942a75b8772acb71fd9651) (br 26 (k 6 11 0x32505a7a3d3716ea716ecb0c9415969d91d2d5b296cac4156e2aab44f95b1913632cd54e60a9694141632136d55a88f32d2b465925f) (br 19 (k 6 14 0x49c4666e4e4bb9587f53a8cad14eb70c7af8c72de5e2de1ecb041993435fdaa21ed5a68d59c86acdca74ae5e4b50f929198d8b1568438de63a84af2b49b6592d4656e5f) (k 8 17 0x28cb7464ad0adb192f20a9695b43283192dc94d469e8f06ca068362e9e54527ad8b712fd7abea323d5b2998d52ca8a4e2c56f4f058c30fea33b9052c55a4b632a7119978a39ca4e8d9055b95a2dc7149dab2b08f2b68623d8a938ad46e333706f5fcfe4398e3155150d279597f59c37a968f9e8ab3b89ca06a32dcab8c92f3555acb2528b94351a9a162a39c847a84b59291923e3668d772c47f54496a6e95c9c41537505424196a9b43daa18e47a8449ebe47a1e9b08f64abd960c32ee8665a730513641a1ed52c55a19681c152d0e243a43195b97c95a6e4644f25a6c9bc9f538c52b4ee2acb731c8765887a5ab731543464c94788796b1d53453503410b596a1ed509b6a99632e9a134bb1e6730509550ac48c996938476ab24be19)))))))
(br 82 (k 8 14 0x4752f9b85bb1e0a5da84ab05da0ca1829275a66e558cb28d6a87c8450e76a6a3a4de7351105196a12ad0a42c9b398a113685ad6de5d8544c226962a12ae734123e5183fd04b1a1882a7743474e2354b132c97a3665d0616177431aa65c2e424bd1b1c4cb93b2487853a570542d5114653c7426d0672594c91930b50444c16861934f1972709950a43590e250c744cecb41979593430551cb2d04a0c2cb8a0b698dc642d4ab43daa5696e659212c52b16e85a3341978c99c8979575195a5b9ab4f25e9cc74a1a5e9c9aa4e64359b48b5176ab28693b269b29) (k 8 17 0xc9354325059c9b24763253d492d50f46505354cd474e3712364a51d525aa56a4494afa82ada15a932beb28ec848ea1e8cd4440a4250d216489da3ac99c89cb251d8c8ad244d56860b5b27290a1e2d2acdc4912c5216491d2b51b8c8d582ddc2765ad44b10cb55ca539a583167294aae823149b122a0ad66e544b14a549504314b7c989b32edec0c861e50c479961dc5b44b14225aa97a3641997271274752944a725164949485410519b4cb6288bb552f46ccb93b24629370f2f9214e60b4d))))))
(br 101
(br 100
(br 142 (k 7 14 0x9d2cc651dc90ab32b23e4cc94b1ab2d2d49516c222e55d2d339792f88832984a31353d366731915e8f8cf47e32276af4be969bc9c5994e2c2abcad5b4dd5e23d17bf8a32ccaf67c2c5a8975394259956c5) (br 97 (k 8 19 0xc10fe9503a4bc5f1fcee25eb5934824be3287a5c608c194a2a0fa7b4552243916468468be4d5547d4babc3f95e2552e9d075204378c657a44ee232970fe774a8972446d11a48cc4e2a30be3d824563a58b26ccbc4892a6f28c4551a4cabc7f2623dd84ee12a628e2971ed151294893b319e9391ec4a523153281dab69712b3145632a711a1cd2e25d4e0d23aa447b1cc3a8f6a725c872355e2448d11a49122469d4fe2648d42cbe2229ea53278f9294161eb321615f0b9e90f0e259abe3233848c654e40c184754b8fa519224591aaf0fc2fa764f2aacba168c8e22aa9646cbceea514a3d92edf) (br 147 (k 8 19 0x59943595148ba53311174b8772848b25d5e20cab3fa3e6fa446f8dc8f9be45845a2e636048b9672937d5e411be2347f25d5e8f92c4b9265995614e3bcbd1f37c99a8e4ca0a94a2e6fabe3222eaf37e565506314d5340d5e132915997c5593357a2e459be690df5798a599cc2627f47cdf1564babec24a5214c67a959f46a8b2a5a3e3548fa96a9c647788859a3953356529da2e872629ca424a539484df20885d854b37cee1df2e48482cc65623e7b1a4bcd4c5aa672f2672945e32a5) (k 7 13 0x2730b234286171937c57cfe264cf1d5171853bc451a286a0a671751c22ea1bbc16322baa0a668ba844470a446d3a9859beaf27260915195891dc9ccad7b2951a0de455739b92e19946af12e2be2a91a198b3b1172d52e8aa060eaa11b4c11224bad49d117c0917d691e8d5784693aaf2acb3314e629681d0c3b94b95a34fa1fc8f11a8cabd0e4550325e9ca0a8bc648ca354b31))))
(br 108 (br 97 (k 7 14 0x99adeaf18259c7c356c2236e72f14588ab2a69aa46d544c652469aaa6aab5f27a538975793657d2f2bca73791a41a3f3704d5552e9496698cb42669a0ee4da7ab527555265294b8992556621583050995b8b74b846a5d8225c8d5787f59c3c41498ca51d5a98b19) (k 8 17 0x575815556a5592f1119e4c9665dd82b4c142660b4d15e948aa92eaf21e9a22ea18feaf1f487609292354d4459e305233b0b38f859215376786099e6314c4cd4c94ccc4cacd5e2b75f5bccf47c4c92eaf2f8ad4dd054f52b464d22bc57a652545ce61114a50eb326ecf304fa4b50520aa5a6e55d3450d5e3390e8f8fec125c9993292b3d362f28bcb53722f1948c9c8b84d95e60c65374b457ad6221224a98d8123daa16a879568cabc6aa6c9194cc4bf8b32ae6e42cc549d1f15f4b23e3fa6d6a284b33544dad457a2ec182849a669b16b512cc41966b73161e4c4b3272b5a8450a2ec12d68b95e97ad6331d)) (br 96 (br 111 (k 0 0 0x0) (br 148 (k 7 14 0x9b1fd0b4649bc14a5c3c99b1295aa214a4dad461c16863f95322f4321e45175055d52f44633312863fa1643d1941662cd04999f4115c99d948fb0d3630d534cd41a88b5a1cecb0a5614a829a4492d5364cd754bcb58c917466171d07f2be3247d371664c8ca48d2d6a2c2b58296152d5727) (br 140 (k 7 13 0xaf88d145b4912be665a9861e5332725e0c6478f25f64ca188cc4a0a722e8a12bd32cd2666696a6193149e5e4c4cd287278bafaa526e29452a855130e8a4cd412d4a530e622aca52bc1ed6da8a7ab514a9945cc3938ad144a8a84a518d50a659b0526e8fa1e2ac4694a228ab49a866633d0f2acaf4bcde6186799c935a94b5053149c9ea4f6b297394be2f1d) (k 8 15 0x594a0cf4b2c74516835123a66b14a898b114845596a16a56ced0b5a5274688bde54a26266a1693de60a283799089399b79889e424e0a20acd45c0b2691f4914d979668631ac7f5794b3b24230e2e12a9b42d51498fb45a08390a14d8ee32984c55a62299062cec9da628d42e8216a3368261544c58888d27a698ed24909462a3414748eb153d5086694b414dca0a6f1d49d5623b0b0cf2be6690c9db524e4d50c8e9328893313e4f512628ea4eae9864ccf60b39)))) (br 80 (k 8 14 0x56539528a567cec82a6f27272a4c756937c45d395288baa2a5a084f551bba94b31675b82847caf26d6a167514f54b05090d953d52cbe4e29d413071722c186c2ba8e2b53163a25d05475691514f55e5595aa514a82acd9a6fc6428697a73172668bc745156d5957599c148dac3418ca4a6fcc45b95a37cad3555e488ad66a3a49d1d334af37d2e12e55b351d37ed20de9b6b48c9368f09d5a9567937cad988b524456abd314743492e5790e55b34df598b52aa31abc4ca6d1d3159f11) (k 8 14 0x25cb50cf949294850516a712554b2714b5922e94a0a5289ecbd294164ead14a5a90b48965a8a4282a834515997a2e93b142b6e28baa21c4c5a0a0a4552794b34978fe479be2d51923ead16a2d6322d8deaf3d8464794a56a6fcc4be464da1be94ad4cd25e57ab41fc9a479bec54b89720cab0ab4de4ea592e6fad49d08d8c8d2c5186ad59894ad4c5a68ad25c8f25e6789733d6a4a55f2724e67a6c67cec1ed6ab5a522d5664bb0c25d862ae4e3191ec51294bb353311)))))
(br 98
(br 102 (k 7 12 0x1364f9664ed49559494e52e2644c945434105592e79565624b672448a4a7244ac543311311256099e98a866e156691823da66820ab2b542cf4c4b3968591223fa652f1109723ea128a8bb04609564b99e991a44c8d25d888a11a4850cf88a66b23a81a543113063b19) (br 97 (k 8 17 0x149ac8d28fcbd17027e6e5d9be9926d2e1666925c37d664ba656a12f27d223f9be37d6ab310e8b9bf311be4ca5e3212f191a44b9be9940c4412e3fad5194ca250f1664c888ab299133375aabe263112cc971676b9689690e31a2f118ca1ed91114c52d1352e29b3747c9b906c0913315aa1eb111f2c44b8caa72cca68c6439ee2229d1f0dc8314e630be8cc75126d6318e64bacc8faed3206558cbd4f22a6f27c1fc87274b1246623d83b4f5194b9038aa9c448f64e62b1f519bec9) (br 77 (k 7 17 0x284894e5192ae9ca966f93937e664ce8660cab536064b5394ce2f11222a6a9e67a3e4faca0995096a4b902c12c45a92f114c68247e962c5114e48aa64d996957534d987ced0b06fad49788abe11133cdd4755a2e166a1a73113665a14f45f0229ed66fc45478cc9c60860a84b329c60946b59b9560a19ca92c114321272a4ab311a08a4b0492b65218788b9025ab049123ea795667c46331d) (k 8 20 0x17f5993354e6e4ccb352e3f1151c96c2d1708c90664acc8925cc137e22445213269aa3888c64a7cb65e8b808f649458ca5b4f5391612f598c79515a5bd3d6a2cc6323e671151c3035f2668753623410a188b7c3268699847a5d4717988304a13c911a49126c8a364cc6769114e8b88d204b7534b78a3951d58345e9e9d91932537938509833708988a42b518288d046ca8290c3c20d376093749c9bc2d3388c642848b88b250e2446c9227b16a27e325593387b044899258acccf1b843a068f146a991f371831f0619996ab32089bb6511182b0c64c91928796a5b8b78c9829125844a1c48a046ca1e8c9d45d0a747e22c92a9371398c9b31f262a6a9cb32228db24889462ce364656e2d51760a44be0a3b7a2ec136450c64c9182913490f2ac55922611bc8b494e71d))))
(br 83 (k 8 18 0x15e49d6517414a7a4f2905596b2923c799894d4c8914b89144c444b8c755ac457936639622456ed937c4c89ba5d628c94a244970915794a46e3a8f04691311578ce3c9ec93a2a3894a4a447cbc93c455e6c92923ca12ad2e244a53ca644e55e8a92e48a8d921f51d11d889eca35a8b15b820aa5326331b041526438ea91388f60e4494293a24c9b9ec85508c94a4a12ad63114941e5298290655962b7669be3348891e51b2449d5e52a6576b3) (br 80 (k 8 21 0x364106cd2bc919b91e19e3911a61275363363f1109ca2ecd2bd9e2d48cb34bb98a420f3330e36b0838c8f29cc5cb560c142d5393352eb4912606624c4c790b5443d9e2229b1c50b66ac445a66266459330545c41cbc63d963258899a62612336560a94df0af889464c8af1448d2655a23244a3488cc48c9572705a1ecfa368894686d236e21f9571d0d28c911938872451a512329cc14438fa9795e9960882a4a4cb056e529622365b8fb05264b16c8939555792f1115f2ac873ea8221cc2c115e48a8c0e2635794a996482650560a4a4155aaf132a55d8588c2184f71127285061648c91a6225960ac107988aca5894aad07b348c11ed92445313260a7d18325669beb3) (br 77 (k 8 19 0x13294a3a11b1d8783489a44a34792660a1f52e49c4969e4fc75566fb046092205f608e31118343348aba86c11ed1a11d46b064a3a8c32bd32519beb5274558a64c986b12946c962cf1224ea0a3a9125289701db05113caad62cd0b325d9a63986129084795556a879a487956815341e6228d232a501c9dc852bc938cad224cb52c96b2489ece4d2111bca32613c84c44fc9d0b53e666196b3794c15826f84999f4337c5999f114c830a2e45a5c4799eab43d624a56b5dd895c57d0c12de22a1d94c75646095e5ba34b12649898ed521f4d24f471376096e67a9a949624c8976acec8cc2db2ad) (br 89 (br 111 (k 3 5 0x123115ab0ca5) (br 100 (k 8 17 0x50d3747c4f9624688d225261fd0b2252a12c691f45a92753cfa234b16197c48924579d44b9651d52a58b34e207b5aabb275151d3344fb0ccf11186938fa1f55e12a4f91ac349c126b553e4e46a1c46abc5aa44be2547d24e87122af249334dc255863e90f270923b90f4f0ca46912af2324692b1dbe88d13397a3719878619345d1948fa54858e2b11e44750e82a240e4999c541488f24512e4392a559f46166b048ca164695e0c6948ea44abc8729444b34c21fc712948d23a52c2cfa8f25e8f93e4dcdfa1f4556494a6f27224879c55e2bd0e222634bc9b8e24adac3e87148b1650ec6acca58624f2f4e54a991222bd6b2ec975a932a3) (k 8 18 0x8d2dc4b53713e3faae66a0897618ab1c4c2cd15646a743892eb5232879569998624e8ead4ab43c4856b0b348ab466ca1e4ab16a559a682a683c8c31f5071909398c4fc2c7f34a32b526e938baab8881e4895aa3255c45472330b1194e586a294b45663412ca43d192ad131d4692708546abc568514a895225262251a2bd2ec31294763e4c6225854d57ad60ac12945786743caf06322622122acc465290ad49d6194a5b8af2959e24c7d093578fb270ca912d6246523e9291f51249b0d829904c8a2a425f9bb0cbb25acd4b83f91a4b51f5bb0ccf16ecd878cd2349955ac4265254753143899488b55945d2651d43d194155e12a3a8951c532b54b4a591f82a6e96a0c4caaa0ca44d0c92a528ec2d279ba0a0c69996a5d0f0952d583196184a4994752e2760a2665a8cb0d6e09bc44a3534994156a87abd1d2c59ed9))) (k 7 20 0x31ccd1052358666cdc465866a99b1f23c5291782a4a20ac35a9270b530e22a3a5f1942d4d13b3ba34122c327c8d3bc14a59b885a33055348ca172995929253051453360abbad6b294a3362e9792794c650f8f882a3491294cd42d1ec137c4dc8345eb230d2737e5256e0a33c6692261a0c6196e6399b1f19a8f88a64334914b8b787956b11192dd27488639dc6096e63a5a87c7c60a3d5ed9))))))))
(br 101
(br 140
(br 111
(k 5 9 0x26e8bad4bd06917e4e4ae3a25d5e4cd86a913f33e3a3995e61b2488a2e50662a1)
(br 142
(br 146
(k 7 19 0x15e8f12ab31462d53666b142f4b72151e4095663a6e1bc7f10a8f33d0e0ab43b048129cb32d4aa10e8f204c72f88123d7d2acd24fd372acc10c2378b74791687398aca2e2cd57454dd6131d9a234751a4812d55ea11022bd5615e67c3c99c2e6e2ce52a9152205374a56a215824dcaf1529b50b645c46d5085ba8a82628c55848f448559068f314b50daa160847c3d66b9)
(br 136 (k 8 17 0x25d310739fa9693a9e5cd4b49c50d3f3a49f164cd275990b4ccae56d4b8f84395ea162c5e9ad1f40d14a58af97a3e29f3342d0f47e8ac5a3c29ccd2bd1e2b86096a50a1c752f45096acf1b859946a70cda5b0c8b5050b2e2c2a7f332897358c9fccccf35cdc61aba5ab32b694e3646299a51b88549b266dc4b52665aee4ea29cb51825a8dc2cca7439445996a7568f062048f2447330cbcb357b5326e4bc4dcfd6b23ca9a9e93a5e379985167e47d3caf131a792e5799ea0cdcc5c3d2f15369d4562e7f0337895166653156a2442cd314892ecd26d4eab126297374bea64bd0fb18c14c53f99a16c7) (br 151 (k 6 11 0x5758728c932d462e6262a6e5cb0c9eae6586b7330399424198b4bb998618ea1674c547e671729e9acad53) (br 156 (k 7 14 0x15e6791ed1a4e52eb6a7cccb0b32bea8b1f14e4d98630f165ccfc9b8de6195315337a7aee19f3753e661926130e8f0b1452ef7f6edaf68d5b28b4f998cfafe37e153129f5b266cf9b8af33e4f0529eb4b06b0b16a2ad693a3e2ae7e514c7a594531d3f85857afa67dcda347e6717) (br 186 (k 7 17 0x2d45a94a950254c3a11172692ab8d9551528528cba1634a22d4eaa116a3a87517582890ab6096a32a04ad8c18ba169116d61465254e0a959d50985bcb16599372834b98b2452e2e85a6ea928a52d735dd4f56e1e49e0685ae430563a2a6e29f7d4dc9bca75e53d374af3a45d2743f162a6a8cfd6926aa8d6ef24dc8f29ebbc2d66415294dd0f45e3f6b) (br 191 (k 7 14 0x68cb910f20699c5e7e2e6ee2ad53ada148fa6a29572d188bcfd7742e74c5a82be94b504916068a94e24284c547c3091666a7881a3d0f47e2e2856a61b04538a8a8b335053749d3550867ccd2b4dd27629332074b54d378f8ac9535b0af4a952a5312cf14369bc927c593358ca5a670f2a30528ea7c5e6361) (br 196 (k 7 14 0x49d4743d578b12d5762e82df4a594f4fd0f608ba24ec1d89222f505a0b034529e95b1659af28fca42d52a2698a2f43051e305564287275508a12d4e212a62b050219b69604612143796a1755e66986c1448b53145292a3aa852220693a6685d3c98966af25296c3c52d2b56d064c4df1f5c8bcd7498e352d60487d159361) (br 201 (k 7 12 0x912e4812b6c5b4ecc90542ea6294895c8979496685099a82ab43efac591f42ea63168f2cd1f94b0447cb35e652c58a5c7d4fa99c420e3e296af67c81a974f29e30e971f0e6578d6cf8b88bd2d63545278294785941283332836328f5b42e1f61) (k 8 16 0x47c82cdda31226cca4b918b52da74acbca3f2914f81d4d372e67e316ab25d534deb647ca7aad9962cb9bb966852668b93751553509171dc7f43c8fc588f1fd0f628af4fc8f5992962d534de3ec12e6a7a4e56cc1253318f94149d6b51d732e693cac49eb6c288f3159eb4d2c67b3e8fcce2e2ba4de8a98aa2a11425a9c481092a888560a24a5aa2a2b2451582b494a5994b98ae60a1171bd42bc966af26681d3c99b3e1653d4151d375cca0a6f4b29ea0ab7634d4a58a166aba8fccca394fae99ac0c2e1f612a6948f64492e599a32e70abb8999865394f47da762e2f3f2cd774282a7514b50b3f5dc5ca6e94da4922e4b8a44811123d94a4b967512e9032568fccc8f9664bb0c40ad4a2b1695a3f176088ba4ecba6eaf18a4a6d2bb91798d3c4c60682c7c8ba662ad29d18d6cf14f45e9652ccd99c3ec39d)))))))))
(br 147
(br 139 (k 7 15 0x4c49929461af5054955d4b44bb0ea58e1a5c9fd7e0650d064994361a674515ebf8419529b67a5e57145ad857d1716c9926a5a66959cc81dbc25cb532456a0e8630a9fd0e9699ca4a7a5e9f96e57ae4998af4ce06ab) (br 151 (k 5 10 0x1292ac4c55556ada5e94f96a44a9a3694b0c92b342f4af5c86191653a834362e528d95715) (br 136 (k 8 17 0x91365332bc47d4f619262bea62be0657e6647ccf0dd3f282a9a8755106cd9aca1dbcca54d3352d431d82d933af906a59949221d052f4cf2bd14ac922576622ea96a44c32bea623e57d4ede14ba9a0699a1cb7ab38fa2a04182214c463578b7a1c6729e3e07f2d5167e4cd9f371364c499b3d3f5689127ec35e8a99873f33e5a3049966ca41fd1f1ce6214f1f1fd4f598b5608c16694f6194f4dd4367c6c1a4572798d5849b3f95e5059eab) (k 8 15 0x60c7c7f4fca1a7a66cc4cf2a6a199e578832acff15316d1ab613c90b262f8eec10be3b8fd5b27b31a789766c5b26681aacada0c20d82d7ab698d3c99a8e15641b0531a7e3c306fe98ab75f3f8cd2b456d656f2aac296652d33c998bbba2b6b26690a8b39252bbaa6a29729bd0d5e52d7756d2b262a7a835312b56d72a9a524555b9bdacbb8fe3394e5bd0c294cdc293dbba2a60c6e3e236b51848b0ab29916af1cc4f56a998a12a516a5143999169b67c1525))))
(br 102
(br 80 (k 8 15 0x569ccc708ab94cc2c63a626288f5c4c72e4ab4cc5c224974c9a447a3663956224c5468972ccd33510350e2e0af25ce663a651729e1629c4d08b5794e59a266aa52c292a6e55a362672f51e1e4f52fa0aa218e99114a78587b25cc10e49ee84a2ab35118e898baf427e4b982bd1a49a21d7157cab45c368f6991a451308a2a6e73166ab31c4ba3ea22623d9828d1823d92e991a58b111829888bb05312946911b99931a28fe638e6f25e4532642231d454c4368ca349344a25ca530531da91b31f4218f3347cc2cdd31a88a2b0460943a2ab7332667b4dca1aa3313084c68ab09cc98cdc1bca74694a34a3c59c6d1305) (k 8 18 0x2ac38acc7b4c42b6a2988b3654692b58a25c8b4c6534523e94aee98e341568d174bda2e143158d4a68b7d14e55dd44c57996db45698a3aa5335156a1a3e454a54a45151594a6a9118b3594ea1945112c8914448222b410f7114a825d6e5295e8f4dca7c6c8a94ac73888f25cad2ac42eb218f592b4ab9ac54539ed8a99083308e252a2488842208e206f45ce62cd1e97194ab2352220cb31ec6189337a2e4ca5c39906499668f11a55abe1e0971bce75312a3d912599515062a98ca459aacfe11e3f9e4416626f1128d166ab2365591b9894d3d99aa42353d4cd1e43d2e11f4c66e47a34975797a24c1cc7f15d2e549264ab0c5ec94468ba3aa52615985492f05568c3184995284d9846f4951725ea9964a08a988b14ad55b0420c97aad3234841956994c68228285b0531454b3828ab2cd7ab9))
(br 152
(br 150 (k 6 14 0x9cb0c8d0c7468f6a988f234c7514ab4dd3653d5d45ce611aa98f691439174cd5e46d0f45d87112caaca9547) (k 8 17 0x13925d035becb1725e4bd1b43d81b2aeb2925246d151511a2071729cc352cd4b08af584a550912619394ad155c952294a12e6870535a103692d3ad4e581b2a0a12243d3c48a9d3345caf30e8a2069160cb529cc345eab11252b89556044cd0fb4ca6ca446b246aea44488c5c8d51e8a8a95522aaace57550e0bbd14b56d45585595948bd54518892f445655d545408c328461d0d11829052828ba671130c8b9872f46d1b8d22e99a5e8da72306225c91b45d050af26e8299a2e61c445c62e88ce51a2cb174d48bc4488c155b6d0a1c5e8214b4154d2f22b1b94a6a26e2245c8b9872f25f391425555e61c451a205590a9366229b13729252c318244942a5252b956d7451c63a83174bd33a195353c4be1f2923ea1987358d917416733d))
(br 97
(br 162 (k 7 14 0x4144ba069caf4329736d2b52d22e3aa0a446ba26ada948af1bcb74fd5a4d54b45d294465a1bc7f08960aa262a4248a5d7b8b22292889314912e57a244b9b689a272c15692147c60ce52523f1b468b325e5a8715b448be2b6915988b9cc6152d396095340e7e53192ac8912bac1948a8b060b3d) (br 172 (k 6 15 0x4941dc5f21ca7414af2d5322bd5220535414a5608b721d72ad2aabc98a59cb425c9b28ca52b58225cb5195322044912287a5c7f548791bd0f5caf41d65e9990f9b93745d022cd43316368d) (br 182 (k 5 13 0xbc89eabd5f53d3f43d673747c570574b5668fd84aa89bacd791651fa7c6c56a5ab9) (k 8 18 0x29f372051b4a44455a2d49743d7a46d1a4450345c9bcfc5957d4f52d25e536956e9e912bec7a5e9f91b4de1e0adb49829fca5531671b4de9e11b54e9f432cd1fd993750c8125b2921e8fc6f522f48d2b52dcfa9429517415299e9152695a1e46f5ea5ab914a5c94320ab33155a5e4c52691b4dc6f2d50543d7a2871b54c81469371828297252ab44d2365ca6ebd26e8d2232da7e544fe6e40aa69489fcdd2946cd254d4742d112fa5eca52225c7727a4695aaf528bd415724a4b49379fab669129b49379fab6912528da6e57a7e5b9431652ea527e6094ab9a7e2c5852997aa642e8e54cb95fe7e5851b54f2e42ee64fd0f9bab62e53746e860a2499528ba86c12a64b6222b65282da494aa61bd0f9b9733f25e8fa5a8bd6e9f8113350c29616a0a2282a074f8d882d3ea61fc8fc15172dd7377))))
(br 92
(br 162 (k 5 10 0x5dc5856b4854352d94ac9923257b0b2bb4110b9f96648982a0ca45054a598ad60ad305) (br 177 (k 5 10 0xb4ab69fcf44d5656d0c928532454debd17ab69b494943829252d6aaad) (br 182 (k 6 16 0x10ab7c2d4b45532ae90b9e89a56d644ccb553e16c92f4554bd4f6174112fac94147d552c256aab595295944c5c56a7b05) (k 8 20 0x17f1fd3f1434967a4a57a9695a9b4bc828c94151fadb26264b525a9ed6d4a2f46d5752d5984155ba0b3248cf44d1b48f94aad609414b67f4f27ab4ab6ac89a8a8da0ae43a52b353e5a56abc828a1674a7ab74347c9ea878552882ab33d1b4ad608a7c2d05598c550e2bb315a439364b4ad578b321682da46d25e36abac14fe9fa90ab4fc4ca94b3253155e8da14a5ea9eb34565a50d0547d5b9f25e4fc82932a52cd155e965454da27e85d0d595693f4565b9525e87a064b4ad2d54f494bd8590b5952f8b8609674f82e2c4544d4965a50517585255e95a4bc56e82cccf4ada7e4d27e52966bd27ead4b69f8122aa782b53359324bd8589fb245651e338b563a94c18b9174555da093d504c12cc9ed660b77))))
(br 87 (br 138 (k 0 0 0x0) (br 172 (k 6 15 0x50cb9a06b4aa663adeb09535557926db4a8df4a19675d09b3d0a92b91a268cb2d266a9946a1852cdd2959ab4908992b5055094e2b5755854a48a2224a95a346d4f4916088d4b56164a8345) (br 177 (k 5 9 0x16f2a45d2b53d20a94da481e4c97a16b7d6c4453740d5bb79774a55ba1b0b45) (br 182 (k 6 12 0x584b9d4c2de96e7579d091e5e6b6b4cdc81a66a99054bc9aaea5a9eaac60b1cb491154edec28c9267114965a4cc64c0e2f45) (k 8 16 0xc9a52b32a694b3d691354a7324b65653a82a51355692f9ea5a9113541529568a1aea7a969652d6b2aa71112d3295a26cd6b6a096f207174f4949932dd094754c85abaa9c45292bb41c2d14b786926a912955a4a539415754d73a236fa42c32b5e959a460a36ba2355396888ab57d1354a57d56da5a1614a18ba56d7442e2292cb68b950ca2426513cd222f99529354f57d2352d4892d4951711751e1634aa6651ec8bb0a91a2e2c8796933d5bae882a371a2695b5a67a20b692079356d5a54d2f9695340c56a7a96943692caa3aa657622a0d6d85a2e04b095f5cea645d4743d534cd2f5588963933266a9a8e88a6b7d4941665bcad1f4ce0a284d9244c19aab42ccd9889119a835555932d2de8bb175d2a6a3a1e82cf4aed068b77))))) (k 7 15 0xc92866491b170952b4c74c8cf5a94e4cd03216af99eadd0e2f65256a1a7e9ea5a909895d51b586175934663d4c595594c96a4cd83325615662f4722e2e97aaed049fb42c892d574adb09814e5a190a8221e46db4352b5833511e8f8a1a3c8bd3d1fad96622cb56794f67c23e56a1dbcb797c9ad7c5a916cf47eee546d305181615224b6a260a8329)))))))))
(br 146
(br 111 (k 2 3 0x8ea16a9) (br 135 (br 92 (k 6 13 0x10b187171871d21654aa29f8c2a09415990b5454b26c57aa5828aca4608c12ce822ccc1949aad923a09d56adc2cc93949549b316963551dad8474c32df072999cc4264bd85a5e8a9ab21) (k 8 16 0x14d51d414a57356d330a6ab673b18c1999464a56612954983632cca34ce62af11157a5260d1426d52349022a42f56dc4a6d1226659aa4b5578b18b599966af31433efa9b98e9b6c951131204fa57aa65225ca91ac37214d18a14286e9b05098ec64b96651abd831d1370d55152e5bd2d338884a52e9faa5022971146e824a425caf94d2c56c6e6229a4da5c892cc1a49554a6a599362a55e13a549f4b326c993156f4b4cd1b6ca4225f29094aa5352352f4b4cc0af4b4b883b1a67375144b9265996a1fd4656c6d82c311b51561a09412053110b4095a4ab041a5828914154a66520ab28a548d1065592e9905923549505526909b194ad549e4d187b54a043d95a578934b966a128a94b0622cd)) (br 138 (k 5 9 0xc12a4578cd2bd2760912335272bd524a5314849ba523ab0572ab26e63956548c23c9732d) (br 133 (k 7 12 0x1394a457a3a93b64475b2a917a475b25c9278891d26f27182cd0cd655325e902b9a09412e4cdaaa8415e4dd054944542aaa428d222a89724765253c81abc9b30c9ba37272a459ae68226c57929535864db64a92e6aab50c723d323c8c36c9529c8c3909732d) (br 139 (k 8 17 0x24e98ab260c45214a4a92e42bc9b304b981a4e5488ddcd4347d5f2068da8640d379b51c57e068da76a18bd2b508b92a52726cc3418c12a51a4a4992a48e95e66a852f4128a6c8c1354bd5ca221414ea366aac2d92a4a09aab92c263d448e97254ca416f2f17d4d4fd1f61a4e40cc357c456b4b08726c7324ca3151a7b2e2e531b9a3703a08c7364889726cc0c8ea8a304895ca4e8364c9f91e9799e93a5aac31d3230cf2548a2a36c36c8af4c4c33651b9094d4c5732d) (k 8 19 0x12d26e4de3e11a559aa4dad49da87414b43549e67a3f379396340d330d55348d5aa6e5368296a6e620b328d336c84e9a48950932b508d4d4a9979ab3711a3048d1f56a1529d54543411522adb32d57859cbd893544fd312cd426096154d0455a5c5a4d23c932949524bcdc4c8f254cb59a2973b4a54d13a9494fa2a6494b046aaa44b94e3654d37863234a95789729c8d9fa3f3716a548be932b55b54d6c93760d04629524dd332d61c4431cacb04a92b247d534188a521331cd278199e9795eab6c860a4f415c8316d230aa2b0a92ac89d204ab355b311055c0db3414c455ac263b04a92e5295a8b6a6b692975914699aa42a56a4bb666f1d0b58ea531b))))))
(br 152 (br 149 (k 7 16 0x4cd291732ad726ccb499a6b411720feb95496ea1a6a47e4e49d35286549ab1764a522a66a899d5e52a9234b78ec14b3aae96a5ea7c6c53552166b95b866b04c95066b0f29ebc9272da5cad4a74ccc124ec982a3721087ae4c1177234835ceae979aa8da52c925282d0e2e11b4a4e22c92a62b252153c54df) (k 8 19 0x17264d84a8d345ba9757127a5a76b494b4eebe999bb53d8515f535526cd86822bf3350493adea5a7699952b59b9775bd5f2daafd2c499677b276a6abf33136599465791f5b8784395e44a742a6c2d523c2bd3a8e91f4f61593111414cd4f4888953cad2d58666c6c2cef6a896e5754d2770f4dc4e95fa6b2623294b444506999559da53172da2e529648c95368296c0c35676a6ab68baa72125a355172e48bcf5931508f2be81aa729284ddaa64ce7a40d33a7ae52127ac9ab844952c11175695f4cd534ee9e9eae4a7a7a5cb269a4a493ab45aa244ed034d96e53e4eb91732113d14a9b5ca84939272e6069da96c9b092929699aa466a84b6b262305)) (br 149 (br 111 (k 3 7 0x11749cc55252947521) (k 8 19 0x504b95cd691729ea4ec928b2d13d08d5098aa0a6e7628a5aa9f0b4ecd54bd722dca7a828525d5f0f47d1b15527290abd49509394a5494a887a530b2de7a15f21265494a4a9569495052928b213e851543214a4c943949183394a5214d83061f41525393252947ca4c86761065ac2d1b45c2f0fc52d3ba797c286165b9530f47ca0a529ca42b1921a2acc28b0b909528910b26952484ba56b057226cb914e8ba6739052aba4eaaa3e936a16ca7a305734102b4bd4c96a53d843e94f555083ba94c15cc864e585550c12cd73395252966c144a4b0d05925056a29b4119ed94a66e4fccf968c90c16c9922dd2790a52b9282b099294cf4b0a82948b990d260a182a919eb749e361844d27464a3e34cf4c511b60ae4a098ad91929eca62f1d14eae9822769929d17948c14eccd29e722e4c94dd2729e4315)) (br 138 (k 6 8 0x1aa608c788cec60a7a5cc745c93b49e222e45ccee43054b44aaaa6291d187515c9212433d93844a7b1d2bf0ac9) (br 136 (k 8 14 0x16a66acc26e1ec12964761e8918247457c9d12c90f659a8a66c146093fa788e99ab34fec249c912bca4c744d4494f584aeac327474cdc89272bc91182cd4770a49d5d3353b476f22d647a3ac11ecb3112668cd59d86daa11aa608912a56a878912a5920a961ada4de4e8926e9221c56d1260966af26d43552662cc892a431eda54b060a16ec32ab451af1ec91438ce4fd6e53c9d6a166af31e1ead0da3d9122969d8de3fb0ca90d24493254c9d1d5a899a6ccd30e1e147452c31d4ec6191b53c9d92c5) (k 8 16 0x143412345c98ac94b49e8c34d97a4cd3b54592505794f5496c9512dd3d94c3c272b94f561324c1a091a5aa5a94c5c14a3eb667a4486cd04294c16ccf5422853d5a45167a4ed4550b66c230c9e946a51bc4ed33515374da8654a4ec15c89b9ab3d5559223a66972b35a444d354123a7ba495a2e2a8a83691ecc0a3a2c2a1ae682a8acc474895167a668a950d4549c4cb3454c75722d4c756b065305282a28c92d686b5a669d94d0b75c8b95b587931736f277810b330542a68c15cc9c28727ada9b458285bae5458d92914d42b0260cb7b7ced4556e1f21)))))))
(br 140
(br 89
(br 92 (k 8 15 0x1312825e9865053366a632f25325252a0b044a7265b9464789fe4c559068f1425eadca3928c32d49eccc5ea4a5ad6e5f1d27a15ec5cf4d93697dbb94528a489e4a130d7a96850986bd326da2e294cf4494b54c94b6d15e6d14e8d9464796e92cb6b266847c942f672b71425ab063b0b1925052517b21306b2324c16684ca372f494c1938c9336da98c541b2b74c4fa142b72667a5e99a30c5ac74a0a7b43335821b25d8a15067a7d0b55d63449d459e8a0b433d585213e9743eace6194e2ac8f2456e4c94650af4cd8d93d28250af51d3367305) (k 8 19 0x1bf1150415a91889128d27ac9055a1d0a5a8445614e50e8325cab548f244853c4412e5da3c7b889f59223c889cc88aad82364c14d84de829994e5ac44c1489bf1d08d8cf17e6ead89f53cee4dd654763e870e650e6e2b52d2f6369112e55a6e226fc9c5ba7e3c825cb54cc44246226cadd252b488c3e8a4452f22297dac88a2b431ed252b4579b85153264a5a6cc2d1511a56a5b111b2bd8d9bec300a51a1c92b414cc11a61256831d08b2507b4690647a44698885592f1147d52cd))
(br 86
(k 8 16 0x13753d36a1a3e538a748c454717a55c5d2f0f691a2a449114d4bd54b0c14e48d94c3186a7d5461cd4246ca244a146cb6226fcc4859830e47b4ad4246d614bd7148aa23054f4c4538a13484ba44a74c9822ed144c8d2549832513756ca74c8992287b3484c9421087234d166b2d88b3429f1b50e62454e20ab4995e8fa06c125f3f20687cc52324f154084be7f2923f230abcac548a8da55d953222b2921c4e52f23ecb17176991658bdc55925f0f182ab5282950228927389227910228922ab5e8c32fb172ceb50c2455234890256d23296e224caf34a9bc7d0360915909652bc8b8d30398d0c61adc40caf2f51226893dc5313067ab2a2b390b526ec360a2a91c6e0ab9)
(br 83
(k 8 18 0x444b74952f37c50b34c349c11e9ba1e3a4d8814dd1b618a9669ec639be26ccd31d1b3d89c40a6e6389b21ccd3d9be43161147454dd1b61922669112227b4963a510a9284918e99a6fda413242a0586444999389928d224d99a8d9563351e6fa5c48a829792e12ea11e59a6d1434e62e16e6391e9126cc30874798e55c7423d42cd88911285bf312369b99a98a4f15216a0a2a8291f23b39082d76868923a6d1059ccc5155183c8de2f542ad97c6d082ce5b261a949ca17155b94330d0b4ac20d1ea522e558c6518ab4ca245bcc42cb434aeb22dd9a98a4f159790b4bc8293753e1697a948293785a52a0c55318d894c745051d30eb6a1c5c4fe528ea2449e8294c564ab9)
(br 92 (br 77 (k 8 16 0x295151346d14abd4b418a14ed621d37339465d15637906812963ab686150252c74da2659a414858e290cf48294a4d1b44cb3686c10af284a58eaba66850906284df3d1b4cd4b4bda1adc858d918b5d336820cacca2b3d3360a0cd49e4631c935296ea12ad7a47c3c942418dea309e31682b6b063b390b9c5e3a40d43948994a442d4261af51d9183894640c74bd485125b5278a8bea533d08acd12a62c758325) (br 143 (k 7 13 0x129505234548b92940c99a8b178e8a5a4ea2c760a21ea0a0b1db691d669054a4cda1b048ea668b89fd3c82c9e861ad43b5adc8ba4e5e917595921829f99b17a094b08b30d4660c0e3a8ace487a4e43ccd9893d5a527334a7a8ab699ac14560b1b1213254a30eee6689ec74994a5413352160a62283312f62b2f) (br 149 (k 8 18 0x11b30450d82af19c8724cbb31c48c6f4c9525290e4aadc14699a4643c5c92c55562ae1e11243a4d2325a5e98e42a8cb7182a93c923415310979d63a66932c1132a55085d95691cbd430dea346d928f07348d1e55855a852d5d847b055e22a6354d235b8609bc45518bc31d828d8735b87d4cc878a39796ea1a471711d55943251424997619cbb559bd1e3b15e6397631d6e4fccd4753125f230e6579b48eb04aca63154794c5798e43976498294bd48e2e82a851543c97a36c91425d946794797c5a55b4c5234565e48d2f5067248d159287d4bd6d1b4cd20a97a931d60915416367724a524a1366ba50505c6925b68a1364da2a4a1669252972f8ea5a83) (br 155 (k 8 17 0x30d4346d2f13ea31bc6731c850a3506364c982182cd51527a1915628a5509394bd1b989dc608ceb5a5e284bd92a36315322f18e2866f13951a86af4bc57c3cee470fa22a609f4ee3053f4bd4249e86305394bd1b9894c1bd461426ca7c6f608ce619766390a304a2a4f4318252a8460b1497a37313b97c14a993ba5e8d89f30d1d4bd0f13e619766390a83609ac2a36d515254b53dac90ec595e4963a2be9e19b3950d1b828519829fa832518298cbd1b87894d84496b2b1a9e8552e0624b634c62a8f) (k 8 15 0x4cd21182a08a385a8eadaa681a673916d8e932a0a5242d2944845d038ea164f5049960c9448a8260a631b2e6a5a172f17a282829233d3352d2169194abd50851976578afcec5c576b298c5592414752052d2f4f229515414c91593262e8a87d82d748a992aea0b8d16536503a08ca40d228acf4819b26d20654942cd4b506414791bc98c8c194cd4b5155b92624cd91752d6197663a0cd6454c710a5198e5d0b46d3352d046258c7a788ab24c157a3cef43))))) (br 97 (k 6 10 0x6fc6d5313f4513e28d4f1bc2d5469f2f4bb3bcdc4c873518de2653e5b89f264ef1f05ac45b24c97a6f89937cbd40939265252066e9b) (br 102 (k 7 13 0x2a48f88f4c88f47d529f13211e41a64a950a6cc713220d4254911284a922a9947840d8241a723ca3475265364d52d47656ab25611e8d5093e3a8d23c91208381cdc23cc750d0d2b47d32bb14346d22a8a822649b47e22287110ab8889a9b40d2b47d82b7) (k 8 20 0x2aa26cadd0c99a9f37969bf1116a4da7aaecd49e946c925e5b899c456b4953916f0b45d0e2dca948881a6691c4488ad648db2b729e45d4254c944451a3995640b05360f6d38ce26d462b6b3cfd632feb1acf455868218ca9a8d7fa78679564daa4772ff4b99c44a9a6626d476b28aa0ab250552505b25e9111830f50c9453d338893360a4b390b548a472f9b8505525e97626cbb28d6a28e9f1122e655712f622b726e4d96f6b2668ba073926f2f8f91752433e8a29e67a84d98bc952f9589baa44fb25bf1d0a2a9e8181a662dca92f547504e655a4621c88a6c88ad66fa674154cbfb4e33ad66fc766e222a0a36b72a47728a9ba6e861beb7ac69995717456562fa8e97b114563f27)))))))
(br 149 (k 5 10 0x192919831543d2111a9da92878b946d159c850a5a91c5d1b43db290c94df) (br 146 (br 92 (k 7 12 0x504d922f3126e9fa5e918d91628328d238ba3a2f51d81aac45c6d9ca36908b1476626089ece48eb052185a843e90a50a3e4c90213d26e3b412f5b25882e8d24bd71b4b4a46d61a091750c74cda5a8bac66245e430f087cc50b2ed0313eaea4e85a0640b063a90932b5) (br 102 (k 7 16 0x48e1e8ba174129211755a468792e7958a724490343d4254cc45098243c8d18ea111e9714223453a7f32ab15623d2e50d844bd6b23cbb9b94e8fee491957a914d23515558c115acf5092e4dcbb2b647590add666ea1de53214256c8d0f5069247cb327456af22b6b25669f37348a113659aac2853656cdd5311) (br 97 (k 6 12 0x815f51b263374e4448d2a48972d44b94e9d124734cc441669bc3c97069205591266eb588a72a9088a2eaea068ea748fa6e8146d6a2f4a726c53a04571cc88c750345d2e58498a5f3746e1ed9) (k 8 18 0x1150d21a58230485448b51624695aab20532275531114588d25390979ba2b2104faac9788b64df1b2296692da4ea9a896049726e4793a55aa4d988a4211297574a94e62e4dcb54b423e6f2347d1781a2a6fcc42ad66b1a664dd2d2d49d08199c532de228aa2eab4d89bac699a066fa2a9b1114bd1b55acd1f39854983114c52108146d6ad93ec9c565494d90f2d5232ac284bd205362d513371549b91e5f09b9b9a55211254c451b1670b45c45d4f534b311556b0888d65399b98e2a5029b6093b26cb55049748c53d56445419b98f0f46c59a9f0b40d176c898a73372068baad62284d91374bd5626e471146c549630f40ce66f8ab0f5412d45251f2161e8ba768186916489565370ea40852a988b048793746d6ad937cfb1d)))) (br 138 (k 6 12 0x282c11868ec449d8c35063a18e4093341609729093b30d5d98c3d2d05191242a749ec6c81223316185354642a728dced7214e27587118ea4ec9) (k 8 19 0xa6a73413240df411f4b0aa3332d4a7d5d6b608c16c9930f149a0b2a998a5a725dd15864ed4d28b4145d339889b194ad669972ecc8a62a4d0595113874ce3a24f33264a719a176cd47582368f623a4eaa66341117989172ed9a4e4892a5491525da2e3b23509610b72ce3b4f1b39514591966a7a6d87149a590a4749b2cd5333133a4a8254b3466a644d99b6b15746c87418833f8995b85896e8317cdec3878a6a6b3b0c2a5a925dd1426db22ccc1349122ed3254c9c939763669a448bbb494d2047d54cc45d89b53e92b08bb177494488154899cddb31d5a927146c323a26b1d61a769388ea8e8a6507b538ee9d14d5de4e9d828d8648d36631b13a21c4597c6914e5d97a7d8ea3d93110c14e64664c0c8196187cb44ed3164a5a2832724eb532464b0e228d89aa8ab9ad62db4d4fe76c32e4adcc61f21)))))))))))
  ⟩

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  rcases hFmem with rfl | rfl | rfl
  ·
    refine use ([(109,true),(128,false),(110,false),(127,false)] ++ [(118,true),(111,false),(105,false),(108,true)]) hs closedAll.1 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [hp1, hp2, h110, h127]
    · exact hFq q hq
  ·
    refine use ([(109,true),(128,false),(110,false),(127,false)] ++ [(118,false),(116,false),(117,true)]) hs closedAll.2.1 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [hp1, hp2, h110, h127]
    · exact hFq q hq
  ·
    refine use ([(109,true),(128,false),(110,false),(127,false)] ++ [(118,false),(116,false),(117,false),(115,false),(114,true)]) hs closedAll.2.2 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [hp1, hp2, h110, h127]
    · exact hFq q hq

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2_R1.H2 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2.result
