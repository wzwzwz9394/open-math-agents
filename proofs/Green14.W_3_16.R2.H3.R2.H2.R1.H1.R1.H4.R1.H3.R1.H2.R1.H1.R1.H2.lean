import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1
import Mathlib

/- Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H4.R1.H3.R1.H2.R1.H1.R1.H2` (p = 105).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2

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
    (hs : Sym 106 238 c)
    (hcl : ClosedState 106 238 (R, B)) (hR : maskOf true F = R) (hB : maskOf false F = B)
    (hr : ∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true)
    (hb : ∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false)
    (hF : ∀ q ∈ F, c q.1 = q.2) : False := by
  have hn : ¬ Goal 106 238 c := by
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
    ClosedState 106 238 (0x40200000000000000000000000000, 0x1080004000000000000000000000000000) ∧
    ClosedState 106 238 (0x200200000000000000000000000000, 0x1080044000000000000000000000000000) ∧
    ClosedState 106 238 (0x100200000000000000000000000000, 0x1080644000000000000000000000000000) ∧
    ClosedState 106 238 (0x80200000000000000000000000000, 0x1080744000000000000000000000000000) :=
  ⟨
(k 0 0 0x0),
(br 118
(k 0 0 0x0)
(br 115
(br 107
(k 4 10 0x4968ea795a5e93b04af2b48d982c5)
(br 109
(k 7 15 0x485515e94254956649415cc7c4e91a44d314ed1d48d6147d0b6491547d7a48d4551d1d42eaead03aa65355c9865098e56d1f1fc8fa8d7a0758fa5691af51930d5b39129475665595e4a8b328cc36491d568a0c7d195c9423251923e57ae4a191c9485a4259a2612a94943132cd7ab7)
(br 106 (k 6 9 0x31495a542263e4e98a20d4eb329e44d4e44d3145932a91062c8ce2a58a6599a5bc84283296294122c994ea16bd) (br 133 (k 8 18 0x2f4b9334334de23d32458a92cccd53adc872263249aa271d479354651d519135b92d58d1947513d38ad3251dce91f23d3744ca7c992d47519c492344caea7f1d466fe4b49fc7519ba89ba3ca72cc8cc4ed644c9b96689c7519abb0453d2327e86c7e962cca71a23894e5c8bd86a6b1f4dd462f5292de7a13256c7ca7668a343859af4334a3b890a60b448e96e96a4f0d52627392b631e3e266c789891a9ca931d33265722cd136488fa4693c353566c4428e9ca3a56cfd5f2bc285825ba7d4e28c4fd4e518a757cdd0657c68ad65393299cdd1e314479464fb445c9bc314ab9a94a94a9c5ea663f1b) (br 134 (k 6 11 0x13a4ad1a9cae4cd1965baf45699a09f689fd7a0a353ae4b331e2226a54ae47d344bd8dc7c3c9418999a574a7658ad48e36c50ad6297a5b996a0c542e5278898acf) (br 136 (k 7 15 0x11f44d2959a24a924c7f32ccf09d9598e54891a2647a3ea910ebaa7a8993a9f5384fa9ca365895a3ea759b048f9261aca35392f24ca344d92ad1466184db3ccb44d1f6389d29d66b91864995a4d99653a422bab8a9d5332d4914e8fab535324a32ad212dd3ecd) (br 159 (k 0 0 0x0) (br 154 (k 0 0 0x0) (br 140 (k 4 7 0x25691b14994a52115a8da5315) (k 8 19 0xbd4cd2512ba0a472d092cacad99a431d0955998e5596e50952668ba932bd3353a2f4ff290ab27d826699215a4cd74754a57a5489493ad159823e3a92d758e0632ae4ac72a4b32f6ce4e5475851b496431f0d14ae82a6a4a5055948e424acab47d212bcad2de3a156d12a652a708d639a295a4646e5217acb90b140754ee5ea6a2c8127d5a57826e5e2e3254a92f89ad64bd131c549a6ab4af2dd8e196a6cacc7549134ad1f598324a997ab56b0de4fb2c50adc999871b0c91674ad36a9a6471978f62a72f51898a76994ccc38d96e055625335d50533659fc6596e37a36619329d1464db3d7a31cab30c648eabd2524b53d1d49564c9430e5f610c9284b392d34528a31ec755e91d54956538a361c6c0d69d5e98e2756653b2da2153224c72a65eb0ab45992924d5253b2c95aa63e9865392968c6d8b15))))))))))
(br 106
(br 116 (k 7 15 0x8f2bc2062e54a9c2054e528a757896a9d3525aaf2952a1175391e56cb493459179f91554a56c52c445d5e559625292ac9186cd25254d358ca56135539932925aab95a5495ec52c62e302a1256af26b2d26b6515a50d262a15b154b52929e42c7) (br 112 (k 5 8 0x26b254453d4cc9eac695ab297ca447c7c9ea9a50a32b1) (br 101 (k 7 13 0x4ccde3fa7f2923e3f89494e599fc2ce52539bc40abd0f4727e648a72d6aed7c7b63d3f2bd1fa3cd54f28ec7ade1feee57abe24a50a6291326521135511d31325199aadc568a9638fe26c8b0c962a2aaf2f42655eb1378c72f458a445497aad3256e12ab109120d2b1f4995ea84b72bd0f2f) (br 86 (k 8 18 0x11516eb147c46556a724cc305d2c49526d8e4788f498931168f31d862745497b152c56f2f25a95a8288864cb531057a95454c63244d958a4dd414b52b1499ba8298c8498cbc4ae92b6a5eb18a91552cb1a38c717a88a932f12f639064dcfca7998398c64aa5c18d2e831ec9b2ac4d92e7f1dca5a5e4a8f695abc5598aa78fc5c49d33a49524c853efe3b89aa9cfd2714f33aaaba23e63d5662292aaa8f31a295315230d3364c867a132c75244c91293a2c2c912649329513257acc62a625e4c548531649312bd32164b132489a4c5c4caf65a1665b92e47a843f94e4796c479dc6392a59abc9ec7c938c9171f49925ca718e53d7d4f26289ab28da429ea5aaf18e8bcbc5985d63ac68f8a85ad1653986c72a499acc99af6230b) (br 89 (k 8 15 0x2229e92d2f69e52d0b8f9bc4c916572ac559fc37abc6291222294a84a52545d12a893f89ec795e870fa4cad621c62abe8e524afa987d2c6223352544d1512ab131499a971f11362a528fabe2e1178fa5c4a9fc4b9dc0eaa28f2bc99858972a495152b15bb244a4b10fe7e5785397a3b95e6f09c3f15e4b12e274c95798c57a1e2e4c4952853d14a2b91e4c90e124cd2648b37d54c985a0c29d11578bd12a378b13354e63c7caf8b8448cc8718ebe2bd5fa991f2b) (br 98 (k 8 19 0x4a53515f47e531722427aa0aa4536b27990a5a8c8bd4b54d654d0d746917b47948a9224a3ca494cb5192062e751161d4631ec874a90b1632f6392f30d0b6457b53d7a153aaca62e093aaa7a98a6a17af55230d1722e3d931859874fcd897a6ab489aa3e85af53d1cd532145d2dc683cc85314954145efe12a54a2eaf15e771ec7f22c26e92abc8e9325ca712d8ba166194e45d3c73a39170c726c8b23cc397a174fb186d4f47d275129115ea998614f1f0b194af2af8b8c7af4732251f97cac90848abe960854baac9323c43a74b14a8c8a62af11357c5c9540892b1a1743daeada45e9a9eabc8515e9329e92a668bc7d52c9) (k 7 15 0x1138bb05212bcc30669dc6d8b8cd1822856f174a9021bd4f47cb12bcc35482261661a2e88cb57d4f54d1f58e7503bc5c8b91295204a95b95e61855c4cb11569563a4445d86579624599a5ac4b30c9363a0c1bcb144caf3362e31ebea992931d2626aa948517335872b)))))))
(br 107
(br 113 (k 6 13 0x48d17226b728ca531cb316516b9faae294b32ae9633a164aa19462ce318ef234bc92a27175bae424caf5b9434cac414b259191689946c5) (k 8 18 0x113334ad09560a944996eb9172ab09d14e26aa0c9c9559ae4932b56e24b354ad933d0956489da4697a372544d492254a2259b29097cad4a23697a631744d931518256849a8cc14a9293689311f494590222e86898499e48956e1a21aa312386a3c3b926ad5588dc943794a5795b2b11b92c84a3a2a8dc5d92c508aae4c52b58e5994929249d1da3ab4b93162e0539329f24c8dc5d5a2374929256d5c56cbd2a6291728cb35cd1c4be2e45ca71be9e446bb15292a098b2995859cae864447b056a7d2395a9d6b12f95d054f9e91b1492e67f232af2b09f4fd87a8c9c9ea729a9515965aada425464e95d3c4fe3695d04538dec50891a429d13528fa66a3b391465696e88d26a25cc5e1ab111522e5653a6a132b14a52515a60a9d8e48ca7494934ae1ae9))
(br 109
(br 103 (k 6 11 0xc91d2b15ac46d0b3a51f468a32dce9588494b75c9d34d4754253535475830d0691763a3e96248d0b09f42c6c6723a85add4e6491b47d0b2c4c95cb348d8995b88b5093623a8dadd7ebd) (k 8 22 0x116c14944cd525894ee94ec74344b160d1c42e5aa39d2a08b13a63a92ab492c541a261933378d89bc2d154755abd125418f64d9394951615b3922b1b23656a8a8aa64a3c94e9578b322c3e95a2f4ad9c89c9849d2b545455324363611d56b264a74abc93334ee2bc28d1b3057b5719ccd3788d9d25fa749ca3660af50d24a60d9ccd3f84cae43a62a8eb24bf3351e2b50d25266894acc832fe8e4ed35b3c94495479da531b21b393a53e10a4993b292b49923a9499b2521a92a2b1b3a54f1f23a60a36476267493b11b4b61a2cd7a4fd9b0b25a4cd2d8699a22ca723caf8e8bd2c4a73365313092986af13cc13b8b94791350858a1442d5c772854f2315ae99badc8f8b13254125a578c9aba6e8fc74594af8eba48f9d31503ab263e8ca3b255688fab51d8693523e4e4b1918a98eab48fa1a91a169ab048589950add7ac7))
(br 112
(k 8 18 0x1c495966a12429f96651c96c7d458bab42b62e95a4271a544acd44dd4e9784b94f1722f474be3f2523e22ea724c25e2e9da5f1f09f4862e27e328db3c8db8e4a1b4599c67d5366aa5097adcbf17e53a3a88b3d1f908a795849511112b7678fe9f8b74a95a2942c90a9aabe93adca32b516a709322c955395a64c7cb18b8b71631747cbf599c6cd0509729d4456e8b97e13a9f2bcbf8f8852b51f45caf589c6bd060a36cf9f96e23b3d23acf16f339b92b15f2fe7b1d2bf3309f1be665897f3b38e4e16e9514e50b34306a2b12448d98292b8e2f0d)
(br 113
(br 98 (k 6 17 0xa39065f90b1b0435378ba833925e93a0c4e51b4362f2b51d256788aa172f578bd2957ea3095c351b4650b6797ec10cf9ca56339568f32c46e2a272cf4951546c878b996c9) (k 8 19 0x18e5bb043a906b904fcbc9528cc18bb2421495595358ca7a44d1192a6244d4344431cbf60a23194954a648c72bda31d256296aa12b274dd2f27c4ac5cc718ea56492f49cc768c542dcb98ba3668a4e9089097f1b32e6295a8688889d14a556c6396e132a126f3318f1718e579f627554448ba2299cad432aa3887d2650b3122e93b463a4a5314cd2d49d2b48c65a87211a31d050b1ccf45a8299c467a0c95bcdc2dc41cdd42a18af9592b5c8cb28cb79ecbd2718e2e6571722e9ba8665a4ed18aaf46596e2fc8badccb4a8b74e89890e12ab3a7c4ad3ea32c4878d89b28a9f8898e2cd6f1719e5b97f2722e9397e5796f4f5e853c9d2511b44d112dd7a63a4b17528c733d27548495174a94b39053a562e8994b5518e5f9254cd5d67852ac5138bc744954153d9e8b97f2b6085e95660c5cc72bda30d))
(br 116
(br 133 (k 7 18 0x1de7e67cdc3466ebf0c18bc7c90a3aa784fd6f1d0a5a7e9ca853b8eafc539271b9b94f29cd15063e1495392eb7a7f3714e9fd3d1f8bc3447d4f23ea7a561b4511f53c5bcdc5ba361b3d26e8f82fd72a5172953045fb461b3502b4be9f8f84ca429a94a9f418a7a3f0d3444392e5ba7d7ecd0aea054d9a94a588af1199aa9d2a2fda227f1f21d373362ec505264f4f2bd4e4194f67a5ead92f51d7f15) (br 134 (k 8 17 0x52666a5065aaf1d24aa2d34a550666b711a4ab1ca684fa9cc79195b50e768da56246aca9aa12ca93257732568dcec8da43494b66e4ed2b2673729ea8a2a90c8ece16e8f50c46cafa7a9c9bafc9baf937053538d6a1937234aeaecf26ead98e14aa08a52057eb717e4a916b12ac95a46c79989b59d5b53c2552543aae63cacaba9296a6b3710e9bc6c2dd374acc74794f4dc8d9f3f1454d682998cb2fda227c7f23cb3962bf2bcce095285725493ecf2bcbf3b93310aa2a6b41246cbc94d14b892a66a528292b3e6e13727d4ab128a92a7a9cc74999331c68a90a4a9ec4442a8a92d045292a9bcd54f1f25657c774fd2b59e6614eb9162c13344758258a7caf8f92b47e2b17) (k 6 12 0x14f1f51d170cf549924fc9454d5295a2e4f927165326431f45e2a9d4f52d0b79fa4ea9a6a9098f1d22e2fc4fc7c27e568fc5e2a4567a47e3aad16e5f927092c7d1b5fa4ecf4fa2ecd)))
(br 136
(br 101 (k 8 15 0x8a98ead1668cb3449cc79994f0d1474f52b1236394e59a571f56a6a26653c9c8d09f56b1c27c9356a464ec7e1a49c2cc4ca7cbf5694f1f8a9194ad354bc14ea3d1486d95354fc7d9ab125ea0a66938a3a4e7b26654a72ae9421524cc555a9f8f88fae447d275ad435550d491433d145247158fab58e172c749c9ea3a91c7c9d899274f4c71334fa4e14c6163a471f8696ebd04955a8aa7ca28aa9aa2a4eaf63e2f56ec9) (br 134 (br 139 (k 7 14 0x2dc971129f56ac41fd3f5682c53ec7abe9fab4c3998999fc9fbfa9c14aaaab4af5897b2b09717f99a7d62539339584fac57ab304f9fd5a20c51a7cc117f1fcbe27d065653989ab56202d064a29049129562ad26d8e2c55e2ac19b069192655ab54e08a3a849ab54e57ac42c52e53a94ab5cc7c9599acf) (br 143 (k 7 14 0x15aa72842955ac10ad53ae42ac9749d66419365086b14c8315aa12cd8e5792727d0b5f8569467509c9135f569829f24d2315f2155a286ad91aad4eb109f18d4a54a4a17e75174b1294a09632b4e5724752527295ae59acf15e2ac4191654a7c9e8c229abd5a2e53609fa2ab5420294f2832e50a51b3d0b5f90b2ad66bd) (k 8 19 0x2c56649ccc30d721564fab56259a9c0be334c34f91ead2cd4f0b13b9383069da6a92aa69d99c9d1b5b82a73393ac57a0b1998d644c9d2b61843819aa72746e66b730d4e23b3f0a514e56ac4c1334bd9fadf7f14599ad6a9dcc23eaa5fc5edc55593d9c29e4f5f8582e4c12c4bdbfc2c4cd6e4f97b134ae7a05354d1b5ba7733162a74f4bdabafc2ccbf588b153861cae7a27eb929cb322693afe1617eb11275fa8261c2d7ac710655cc749e5655c334bd62cb3ce51d50d2b9989fb5a4b2724f1b23a59e4f0b5f84f8eec1204a9182a52c49c8ee2c5212fd4a4eae54ecf))) (k 8 14 0x95a3a4f902cd272548cf22a7b2830b5c9335091527d5abd15aa290a998a52b47b8a84cd7ab9294899a8ad4fd3d4d63ab11722e61699a522e4a0a42aec2ca70b12e62e97ccd5a172bd9e845d6285a3e96ab447d4eb94f59a4a445cab5993a94b264a47e3a334b94bc27e939f43aa2c9927a66986164eaf497842cf57a4e94a256ad8eac57f132d685852b3c9a96e4294252ac4574b35252b58986ad49429d3d42c2cb3d3e49d6e59b357e2566798e8bc95352cc8fa5659b357319)))
(br 133 (br 134 (br 141 (k 8 14 0x4391ea7155b386095ab1186a513fb5b1e529554766abd1869d97ab79b85bcde9ebf09f619352951d2ae968ce5195ab12b6a7966ab5385f8b1a7a9cadb0d6f2718a578ee4396e19a98a734f162a6a6aa7d9d4e1629f2dcaf0b1ac99acfd3c142b12f53f7f4dd671713912d735fd7e4e527b88a755d1733a3a4f84e471234eaa723d72cf2829a93e5789bd047d1355c50a5195aa75885c9d453b146727d9e13d9baaf413457b1f) (br 96 (k 7 13 0x29acf30cbd0952fd624694a2948da68d14b4bf44e825ece42fd415897a5908d284bd47d662c54d5fa7c24ea72fc52a471f11942d348f8fe93589860d6c75eab45b9625e91749cc723ca72a55a2851f5f9a31d) (br 91 (k 8 14 0x9bcb53b037916851349fa832d15a8e93ea159849ab54e28496a77395fac44e4a98984895a4fc5d27275662cd424fd670919ca2d415faf44ed4a9a97a14e8d17aa52c55a17aadb89352c485234ad488bf29cc72cd4d25b414d4a51168b966bd9cae4226a7ce64e4e67e22cb35e85996339284a78bd846789f23c4391f3f33d4e2e4af27c9f9134f99ea7050ac48929c772f53eb38b89f474a914e8992259ae4df57) (k 8 18 0x2f4b18fabc61cdc8749c24eb15992a9f16640986a70b5c9d375e94a4fafc2fca762b3c9b94e938bd5fa3e5254f4644a8af6294a44d4f49efa49937acce4ce27cc7141ac94abf18eab3d937186af29c8fafd462cca6a5aa74dc8b8a553c7c2725d558f64f9865e8c327c7b52b1c4094a4f9869fafc8fabefe474a68ba91926b110249a46bdba89f13e59b1ca725a4cd415e854cb39cacb27a7a7e49ca75293ebf24e4f98ec3b59134fd6756ca753c5998e53c9c58a3a49d7abf1264754aacc7ec211358956b3a9e5663e9f0bd8f93ec727ea78818f93e52a9c9cabeaead0c76199e8f)))) (br 137 (k 8 19 0x23e6396f2113e63857ae4a15b841194834f65e6085565f1f1dc14cfe3bb1c1ae5eb70995ba3caf48415f175253f23e724669a60acd5a5382654d6396690ac49792f49d6e265419caf4c15f84bd5e5faf4c968cb41dd318ba3290a3e22d4e1195b8c956983172432716e9704fcb56e60a9c53c7d661319ca5290af57e22e9e982bd68b342bd2321d7a12e3dafca717e5798e48e5aabaf42bca79ca355a2b54a11f6394ead558bf31ca52ae5e4782bd215692dabc5c8f6491f4bca721c8f152bf29582c527e2b4a7296c7a7eb73062e578c16388ba7ead4c46391e53b053d8f89caf53f3049fadd215f856b1ca33049c9825faf4c968c742dd67939a249cab2dc8f6384c8b294af4c504bab4c923cc56393f6718e5fb465f15) (br 143 (k 8 17 0x97a3626a9bcbcc146d3f66afc60a5e51829d4a2149531d932d56b44a5a424de7aaba6a077179783fa364c95a770feb34f868a8297cb44c54997cd53d25b610995065aad242949394a66a5065b1b5faf4506426898e20cb30834b8bd25d671712d4f5923d97a499dc8f11722d06106ddc5e72ab91ecf1395e94abf29d4614eb10c729d628d2944e4bf96952bd12f8bb244e57aac993314643365b575688c9f54f19e52a9c5397ed126aa094e2fda32d8d8b324c4656298a52a714ea52fc8f1398b98e54b3d82c517a23e7e2b4a514e5993560b34a3135519326087f1d57ebd325a31d) (k 7 13 0x12f2cc8f31c8d982476725798ea727a6698a4789f8da3a2f51d9c982bf096cbd372849694a50c84b35f8bf6884bd8e9bafccd2ccd15685295658cbc67a6f1b0b19cb0418ebf2cd6255ab58a15a4f9072f2cd378a8609355b98667afe3b19)))) (k 8 16 0x133505375f9a257a745f95eb10d19c89365a4660c7c5fa566385fc9d2b9b8c731423d5a8e93f2791b0ca79829293e2842554a0fb3322cbac118249d6eb116ebd8eb3c14ead4ad8a46d374962a46e662de344a557b14931660a49762c7c9f12b4dcb38a92b62a660c54bc7d3311faca6640ac45ad629323e58a7c8f926af9cab412b2cd5ec5162ada88a78df2b15ead8aa6622a99acd3f1b13e5993a58b057a1622c55b130b3a273356a9c4f95a0be4fac54b0ee568d63fa7313237379983fac46f4493753d4eb314e5993f155b841cac9b29d1f0a728c95418ce33656c10a35299b250a32c4cd306571b03da6ca719d2b8d90660ae453add9f17))))))))))),
(br 108
(br 115 (k 0 0 0x0) (br 107 (k 8 14 0x264619965a9825ca942528db0ccb3054a14a58db56a2956e6d23e4464a8c92746515ae9254655dd69124942054a4ba2b5dce93f49527b69f46097223cb952861972a52e8ca11ea5368b9172a53e84cc6d4523d292e56b3d14523d6a1866596a8f52d3493a9a49d239e92ba792948cb6c6e925454945468a9f3d5054d8f95323e8aa7b29a1a3492a824c858c95415b94e16ea7608c1264712c4955a98e295729d) (br 106 (k 5 9 0xb530cb91295c9194ad2921d871507721d776197227ab92d64f2131cdb) (br 98 (k 7 13 0x9b1f48ab0c5f498da64aa51968d8de47a9e6d94d18291ca49aa472536c61a2a9ac663e47d254651136e6ea70a78f8a2c7e529a8a6a9e2b2f0a75291f5c986156a70ab46d4e5ab0cff1715d45d155366292931495222969e13f291318893325939730f09936d4e6095a5c956c7) (br 138 (k 7 15 0x1031f02dc8f4467a95a94b5ac85295a46a6aa731e9eb91115691f43c53a3f1752cc48798f3b05396e47c3c29e9f1752a1c1768da9cb78f98e1571f8b91f1ad6ac313514a5ad654d5392e478a791f3b14e56ae61e9b) (k 8 25 0x11145c93a8a61adc13e7916499224d15284891220c69154a110689a6a949a16e878d616e8f464a146c891a4822dcb12e50646cb9af861b44a94ca94ba24e9fa7a8ba942e9730f328589372730cb915d30ce62489daa6b732cb5479212c5728d85ccde224c53b9496d4c54f2c529c685bebb592bb29be95953c9aa5f274ee7a32c9b21e4ed315ba3d29a6a94da08f2ad4ab745d0f22e26ea546e4ea79374ad3f9d9726d3a89895d5b622be9174bd0fb2a9aa53e826294a9d4b1f1565aa4e5c92f1743d0a14e4793e8789a2ac8fa68b13ea952a2e42fa8ca3ca75b8d15a911545215c962a54ec94ad36cc7))))))
(br 135
(br 134
(br 115 (k 7 13 0x28a90c8d4d35464866a72c92956a2d53f5cc7ca0a744669a6aa83510a1648eaa6a828e9aabb097a4656d5e5ca0466b26822ecc9294b98f9aa0d6adae4af3554e45b3c294a9a68b52a6b23a9026688ca5f712859315) (br 142 (k 8 15 0xb714a5cb2c9b052b05618baf22dc8d295a2a0cf44299657923139344bb52b067aa71453067ab1272668a72dc56a4cb1c08a2a7266b2f3a196a721cc72df1e19a183a148ae36928a66d86ca4fd5e27f5b5fcbfafd4f9dccc1ec6d4e84e8f3396054a4fe422953f6693753ccb2fca760ca43397e27cbf2eeaf3b94d4fca530465a76bf9b89ca944e9692ed3952b042ed57a29532353892aa4cd1224e95266a94494d166c8c2a4b93352a1acbf29cd152b056f1f27615a9ea329dd6d4e08e3baae8715ea1a9cabddd36b99414cc9291635906b761ca0d5c4d8d6ada76a78f9392a5412ba8b4ccb9c948ca9e6e4cd41136a74957ecf2428f99ad5) (br 102 (k 8 17 0x43952aaa6f334f52149492d64d122a99c5c48cc11dd264ea2a27d126792545c8ba54d15289f1b4d12a667a94bb2924234491486521a2c092329456b2679d416f3317e9b9971713e5b94ad1948fa811129f982679232253f3a867e545d09b2b72a16a544519e24ccbaa9d45752667a1433c9342e1448e3e24e661146f67d150341276519560a39dadcaf8f8b3a1cb71127727e52cdd1e1256791e7725536c92663e96ad5) (br 162 (k 8 13 0xab94eb115a269415c54d4e515145625aae432d5756d4e4791528258a74b55cb2427a58b2572910b729c8aa9a9f96eb5588b1485391cc53a046d454c70cb8a8e663ad4ad64abc8d9c55aea6978a75dcb755e4647d19495372ee9fc8c3467a8acbeb234499a9e68995b9182549e491a5e9bda49993ba9c66ca1391ccd249a9ccf21caf6484195ea721cb725f5713f61e3ea7a5f771775b8cb53ccc4eccb5ad0692a5e99cde9aa5) (br 157 (k 8 17 0x29d4d14e8d2a44993eb516a998b52354eb1053ccb46a9cad8a96ac91213a8cf324812c4a78a14859258a362a19e58d050a1dcad5053311e9bd3d2a31c9522cc95aae45485d24cb7588679628d5c965a08ea454651d541408b52bd927d03ec54852d4955ca1c3d912648952d572911928aa462fcbdaa64f9164295e65a9c4faa69f95c6717b53ccb50d4e77c394f27d7b286a7a2f2e13f5b2825899245ae61929505cfa6899677bb94f33d430ad4f9935baba6c47c22d625d93acb53c5c93e65afc8f5b85aa9e999a2bf10a49a6c5b9268f438d38565d9965976e5b89b2eea64f15d2059663096afb6e57dbf33cb78f85326e9e2352f65a2c23eba4095a9f2ff1b53854d745a9a2a794f8ca3751252b297654c866ea5) (k 8 19 0x17e53ac431cbf498de8d2045d962b724a368b12362a5696ac917e5b91e53a945d94ed5196ab9aa355575250e55ca7102bf23d3612ab12b529324b53555e0db291518a97658d248aabcd55043b97e59dbf237a7538cbded7556d6e6ac7c57b0aba9ab57a784a62a48ac48acbcd55046a8b73563f4f4873e13a52ce4b5354a9322bead25ac5458ae260a834fca84555b5bc7caf3557355c8fa52455696262e91a826ad67164bd1f4a44ac944aa826ace4912a452ad424e5254e668f9aa14ebe8ea205928d23e60d4cd58a8a5355764cd514a48535539245634fc09412d45fa6f1711e5b8935f95e46ee6ab8bf2f6adade3e6ad3eee644b54a481295710a952d454135416b29c0922b89822ef29a891f52682455ab4fb6852ad5692a497a4a9ea526a9256858358aa3152524e96229cbf8a9aace9295795bb9aae8fd3ec6b9))))))
(br 104
(br 115 (k 6 10 0xb5304549922956a60a9c2954ea0d4429ece41ab6474c9a7a8733156a091a4fd232256e609931f16e6699256d774fd6a60c2c156cd88a723063a156812648d96992c5) (br 142 (k 8 18 0x2c49b16e63a4463b044466e92a3e10e9f19688a5248b1cf62c4da1635d12a4c8ca92aeca912a92ce5219895b0ee53c7d7b4b52191843a7d829d07749d764e91a29e65aed1728cad1ec132955d8ca5195256cc423e7720cea216811bc8d4ab05234f8284995d9234ea7d7e42cbb30460c8d6ecd19a28cbf2b44091a9d1e447d025194e912f9622e291144a9335399186690e4d88118cd23349b8f8ba18e469f60b148f89f6590e46c815f91e19b1f4e521304fe24f2117f3924ec15391147c7317c7b1fca9a3c8b17e8745d2729cab4e9270bf2ae6e9394f1f182690cd9b90e9393a53c458a27c871251b22e43a74a758a94e1) (br 146 (k 7 12 0xcb2452107a850b19e98ab69b49d13a369222a5454846d19688a3e9d52cc42958a5a843a657611e8d93a94a644cc444fa228d1128598a4ea957e29432e5289252529130b222bb5bb342c48594e4e963593254a5053731e6327) (k 8 19 0x3054e47a6c939829fad413f3f2dd6a44b84649454c65214ec92652214f1f1a54a15a3e96a4e8da9389d1b4b11a54b4588888a529b25288c9e5ac513da08b72cf5b32c27cb72b5765298abe96b49051bea83312b68ba6e6590619d1e3f8aca7cee439412d4a123e5a942a523446942a0a657e514b55bcf49fa823da622d5419ed74246cb16f5b2b7379ed56527081275dd2444996ada4693c7d374f9232253213e893056f293865a1364193747b150b26eaba4ebb1451ed3e7707b4fa2e7f176a19c28728a54a464c50b2f8f628545529c2bf21627d315dadc5289d2ee8b5d17698a469492362cb622cd))))
(br 139
(br 112 (k 3 4 0x4a452c94cd19b1d) (br 102 (k 7 14 0xab42cb70eea78464986e1567722a44aa543398779384eb14a12dca929f372ad3e27ca511118c8127cf627cbe52a744f53394a255ecb29e2b932649261969350d3e2ac9f3f90e9b0894c8ea3d90e2651a5b9292748915e4db14a7a6290c2c85c5502204a52dcb229292ca4a4d4cc64a5252171d4ccc5454da315521968da4cc19269d314a9c545092665c2d3ebf) (br 142 (k 8 15 0x2752d13ac1242b927e2c255a52cb2e427d96c1a78c12e66e30454a957f0b2fe5952d32e6e4e4c1606873313a595550cb40a958209ca053153a146d2757290cf4539065f9362fd274867a2fcb729d2726caf99a86ad27e3c8b2cc53aa6840a4440a754a289652e533295524cd3710ba4d3ccb31c5293654afd8214f32d3794a66c12fa99cc65ac516b2924995f434f57b129a4a4e9eb3ab2c2c53e929eb0296aad4e25a58926a1a9ca1abc57942b94d82bd7263d0ca1e2c42e62aea874f252b0973736584e529575755969eb1a7e99c2c9fa1699b2d7f15) (k 8 15 0x12954427465b054d48e53272e46395d94cc511032cbf98c2d5264972262b7d44a90c998a8339629514e44e972a593829d72a52253f48ca6c9d6b25156a88539974951d3994897a163587755a9c4bd4e9b2fc5796ecb0a9d253994981526474f2860a7a4a7e5fca52350e9f635c8b2ae657a9c28697ebc5f5393e9b0a757b3ab295da4d3c27d362e616bf2b28884eabd9212aaf948b13158e2bc2bd3ac9398fa2dc8b27d291cc5794e4da7aab5294f13a4a952af31c2a53abf5cb2e620b9a4c2d6b2bc444afb58f743046aa74933b115cc93538934393e9b2162bc9f4dad6a1d3c528ee1de525b87727c954a55e50ce6274952a4a794ab75c8932dcaf63b2e4f1511132492a2265a6d8a8a822a9351d3646d4f4f0b5d1ca7a7b2d5e5acaf14e4f8a71af369b22a91b2e4f2d))))
(br 99
(br 112 (k 0 0 0x0) (br 115 (k 4 6 0x13b08b62a2acb32432e2a6293a8f) (br 106 (k 4 7 0x8a92254a5b1d19e2fc8f3dad625956af) (br 142 (k 8 16 0x26629d0d3156d4f23ca712aada9e1f4916597e2869bcec1b531aea2a9ea42d5b2c6591e5397e9bc45724c4a797f3f48c3d90e5cc54cf5494f2fca732d2160a745953ba797e9e877194ada52b7a2b4f1828acf427d4ea08a692932bfa48b097e9ea4b49c794114e2051b4c69e4a53da0d270a196a1d26f628a67aa49d292c14e42fe9315b885fc544f956c133ea625ab2aa5334a45597c32e86a797f1533ebac52765789f2bc4ca9e8627cafa785b9f47329cb99b8a727cb74789927d7ead) (k 8 18 0xaf49c47893ca49ec452214f2914f1157b1496844cb53f57ad4a79969ba22b928aa6a7e4fd116299e3157222523ac8a6a5e91ac5414a511264b99884f53365d347b2a33133e4f2507bad899ac4a6aa4c56597e53892d342fccba4ca4252cb5cd114e89d4a9234bd5b595c858b2c3ad242c54d4a521444c56594eafa284867acb27b7315d9ed6c4a523a4d3d192924bd73431626793e5f19648d2da1a32692866597e739d93b5dcacd3c2e5324a91a9489520cbf29d624a5116295a64abcac9928897c659a45c9925698a739898b2bc7b2524f5625ba929085bccd7351ca75798b39b2c5ae873b93856897b2c772fca757ac48d0bf29d625691b6514e255722c34f468cb4ee4f4d3e87b1ac35a4e8f16a62afd0f15)))))
(br 144
(br 79 (k 7 17 0x29d6aa52bcb599647c5dd0ccb88a53274c42fa9923f41a28ca5052a4fd235a93d23d4aaa8a2aaa9ea8741216b5a69294c456ad62acd15e2654123eb566a632d14a294cf26caf56826d2a56a9d95505821964aa2a31a659b1d054a953788932a08ab46c4de22a6d159a0b5a2c45375064e2949998c9447ca732e22a0a3ae7182549768e94a2950b2564ae1) (br 64 (k 7 22 0x8ac44a54b4e7474c9354456ba73a5a42e3a28b2d475159499223b5b1acbb6aa642de2a7391d354e71aa73c548ea2b2942d336b11f8aa5a739aa8b216bca523031d050d0cbf8ec8d634a5474bc54e872714554e86adced1914b312a71f8a91d2967a4765a34ebb22daa73a9ca29550950da998faab45668669d4955163a475aa50d1f32cd573d04858a9d163e8ea5ae1) (br 84 (k 7 16 0xb516ab2915ae8a5334b54fe3eaaa6f11236b6aa62a685d14a9b26b4a6e67c9e232514ee74b4558a24b525468cd3a95d28aa9c945fa76b524acd52d3442d9a334b54ee5b410a533c67a9eb6738a1a9d3139e2a2fe171d0a7505765c99a5ab549290b66a3ae1) (br 59 (k 6 14 0xb9324ad3852d494d539c50d1f8aa5a47d1d555434dc8fa168aa647d668cd929ce51d1f6a92570a54bf) (br 54 (k 6 16 0x969ce6aa64969ce6aa9c8ea5a8c9aa73d048aa5a73ad5253848583489a50926a726c8f172cb14ec39371f8a9c2222b9505313864a968c1475ce39daa8b) (k 8 21 0xa72871d384e73544a62a456627088f21ce1669416a9cf6711f50e2a92a5a8e9c2739ab5312550d6e9b90e739416a9c33f09b2344794eb90a75ca3e6591e5596ea528665a3ebcb062a7085396f15568a71fc872dce15a853a6e558ab5d8fe6796ea521c9b14e5b99eb94c4e192a5a2e4bb4b5aa1114ee3ea0ad51d355ce8b16e23ec9535298a9c232d65504e1928cb3863a4765a738a76a824d3ab91f48d09b8a9829ea948fb248a96ead14e3f90e5bad4e1127529364f5275ca6270c952d354659aae74597e4f24a969ce39e82948a78e82bcab6687a9929daa70824cb9445293862a96a3a91a9c6f1fc60a1cb71725b98296a3acf354e7459645aa6247ccb8aa5a8e9c223ca7234c1739aa253154b42de3ecd19632a6f1d384e715ed54a97e63))))))
(br 84
(br 140
(k 0 0 0x0)
(br 169
(k 7 14 0x1394bc3ba2a96aaea3c7d5523ec3d3c33e3aa2ac617f4526d4fc3a8f250bf1ccad58d4f8e94f92a5b37384e73545464a14a67c758a5696a4959a19e70c765a14b4d56499544b10a55669ebcad71d8a892c54cd889cf49)
(br 174
(k 7 16 0x162a8a94b50a58e8dac53342c5618e9c345504294cd284e18ece42b6b299f1d1b58a2e55a3153366a8b3123b2d16a5699b1111d5c91d559112b56547531a291d4b6c31514ae709da297912a3d89b67a74cd176678b721d114e962a58e86f0bacf2958a5a9115865a2dcb95156751ce146c5ad4f8e9c337928b759d4721c9b29450d4f43b4e1dece5ba8f45136ab11ab921697a8f613862a274c5739ab3f)
(br 179 (k 6 16 0x65a3e9bd05339f9c28d96a93d15550a53868abea369b88d3354da4c942bc92b34b93b9314954f675734381d4bf314cf6695ab6c4433d9a42d5b5924f4d2c69270c54d513350d3147e229c9aae7) (br 184 (k 7 16 0x6099e529c31d28aa8c94b519ecd116b09562d6a7c756da2c54538bb29e9ea1b9ca29c2aa89ba8f4553cb5334e1928cf2c442e8a4a8f62dc875289b67982596729d17356d0e33ceecbaee33e6ec50c16293767a16cd8e892ac2a2adca7ae6ada1d473862a6a8992d54f355cf3f) (br 189 (k 6 14 0x33448d3b4bed2c692f9c9c233d9b1d0cf8ecb49296aa8c444757227d564b539b0c5442e3a8aa22e729eb5a4a70867c752538572738b92fa7721d562eea7c552d55ce7386c229f1d444e78d9ab3f) (br 194 (k 7 15 0x2ca304b2c8ccf6294f52c74e1534b53346299e70cb42c5515354a66c948eb9c5699a46956928a75e498d3e3ab291dac9631519ab2aaa96858972a2d3c8fa63414cd1b8e8a7a66a2c7499c44b551e2a5151b51e4a53c9b2d5ce709ab3f) (br 199 (k 6 15 0x2d4c55f56d23e91d955513799ad65ac6092aa7a4c7499ce4a4cb414f452e4aba493329e3f15137a2acab189bda4b946d4566579605398e8b749d732e51b2ae932514ea1a3ee7384d5) (br 204 (k 7 13 0x28b154bce723a2890260532ac925234cd39e224747d23562709dc738e7a7af24752d4548d39d4e5aa4a70a7c8aa5a1f43d4b58a5a8c1569ce8b29a4c56251d4a22a8fd3d79263338e89950cadcdca2a7698a5a8ecccb5889115951d929c2455aa172cb47c9b355cf3f) (br 209 (k 7 18 0x66d155509199f6962aaab295b33c6da2a72668b2d3d4a979c31d0bb984a362a3e3699f2d14a67c945864650ed6a3961476ca25b61a6c548e97da6a22a1b9c314b123f412876b2d4e1a28a39c34528f1b2ca70a9ea6cde4a22337968a2adcbba1d572b685ad737133a7b2ebbaaf1b8e888a8ab0adc8fd1ce18a9aa355cf3f) (k 8 18 0x62acb1d4b5252c255c54e711e2362a9688f6296a569ce8b1814e4c1294e18e8faa691a2bd5a5a8cf668adadeb5af2c533e5a46cab9290b738ac9628ed1496a73612ae2a9f1314ed2321662ccc8b2c265ab63366f41a296a70aaa4cd434dce19695547c1ecb7304cfb293322d4f528a5aacdc3b936ab14aaaae499af2a791fa0d1456d0eb98875169ebb94153d339bc6e3a17ea79374546ce123670d1ca39dd970cf47d47a29565cadc5963a56d63b5a9e53e82a69c3379294f5f4a7ad692a8a5597242d11b0adc50d4fc3ac2d394fbba1c92ad699d1ce18a915385aa5151b355cf3f)))))))))))
(k 8 20 0xc58fa645699a889f5730f6bf3065db2c91a7657a62308da1971d4e98226caf5684cc7cbf32c4cdcd4317eb995c7d6689ed6c7718b1f50e225ad5c66a624a466c549899b253bd9ca52768595a928cd47ae6ad906a185b1070b5f89d24494a2a92b34a565adcb5931515119296aab977c18992d53d2825a850a22bf92e1eb62528aa4a4552550662bfb390b2b685afc771255dab69ba787b26c8355e86871414f54d4b496a9aa0ca45bc959a24a519565bb34a10be67b14c12b63a17e45a87251f4b552cdc18a60a047346e3e23e52a051b4d89d20596e724ae1)))))))
(br 144
(br 109
(k 6 12 0x9a8535724ec7d3f9d864c7e8b151339f99e2b62e8ac752504ed5757b25298fc345251f989424fe3ad5)
(br 112
(k 7 12 0x24e932eca723e8da6e9fa222051b27f298b8a74451a16b174bd3b2d27e5388da7c85aa54a4cd2b2502555f1b8f91f2ee5e9ba4e186972956e8b84ae8a9fa5e8babc8bd4c25f4540afe16cd0af3064e5f9298ba5f1d)
(br 106
(br 115 (k 5 8 0x14eb913a50a665294ecf22c5ad334a8ee54916bb) (br 142 (k 7 13 0x1151d4cd554526164e94e67a5257e2a456e67719e17f3d4eae62fe1617f734f452d262a94a845d99e5f8a745495274ab2a58e930bcdee5e30e7e1857927616679175050d31e7a5ce2a2aa95434c724d4194abc9fb8254b56504c76789fdaccf24e532d) (br 147 (k 7 15 0x23e57ab45da3e7d23ecd1322ed2947d156188b31d4ea0e44176a5a9d3330d415790b14f154a6e633d7f57eae254818f861a82af47f4e5d0a730d41579295069242c6f5feae8f9cc548d25090e5798eb527aa4aaf23) (br 152 (k 7 14 0xa730c55ae45699a5c8a3aa69fc7c935262a47d2d48e7a2ecad6441845f57976a74dd3a8119a5c8b9132bb24ea28a93aa9292969268b08faec26b3d9a15ebb23e53a16c32668fa16cd0cab4ae4c22eccd3253a952669e8ab57986c7) (br 102 (k 8 18 0x1871f5246195267abd550952a5872d2d433c9d508c32a4bb3b90b18699aeccf5784a9163baed3d117290ee45b3e5a2668bcb55f8fd8c33c9d455735094b5cd5e2550d2d48b1dc9bb3d3d4a65a8fef450a3e57891a057e30c8b45cee9b857dad871f426d9e3ba7ac32d68bb325a55c459865aa2f2d47ec7a915552d735155e55d735094533e5a5ce3f9f0d645a9610286abc775d8af2fca52a53a8aa3e8592d2d68b95266a597f56e5a9ba465552d2d68b8b039b2291a646130c7d40a2e265173b82665aaaaec9d33d2a13aa14b477458cf47d0b5492d2d68b812faaaa5a5a85da3c4d9765c91699b3c1cd02bf23e859335d89b52d9eaf48ec777) (k 8 19 0xcf2fc274a52454e4ca820da94a652a29d521f4a76396aaf1765aa2a2ed153e854a7b4717463b2481489172548b2a54a17635a6e539dc132951c481245761b6ba545528ab3c6794f5316b3da292d5253714a5497b26d6b539474a4cf47d0b457224cd1747e929bd8f2a47d0b11f5da164da9c96a839123e63d6d3712a47d3d555435392dada6f45c588f28f8f2caada6f2f57c4df1ad38aacf19e9ec7c294912a5764da9c9ec2ca4ab645c544192a2a54e4b53f4f6b64a6929bd17020a95d936a72668fa169523f490c6b398f5b4dc57cee2a63e29d5f45bbb0c12254b3ca750aae8f8618ea498fa791534111657ad68ab9))))))
(br 115 (k 7 14 0x619a25aca49fa469799e33d1f40d04949531d28e1fcbb29c53976a51ec5aa26ee12f1f29c8f95f33b487f51c4eccc6196e5cc7c5c91f46d3665aee7e2ec6894f294ce460cd4093a63ae4a567c45191524a93e868b5294a92248315295a4e91a6c4fb2ca78896129e3a13f5aa66cb29e5315) (br 134 (br 143 (k 8 15 0xa54a42ed0b53b25112d4454b5496a6978b1d4d0bb29855b4a1a929fb03252d622294d12d6522cab993695193252d682cd0bb578bb5057e67892d05294445ca4a4955ec93b929444ae5355b4fcb3decb2b0a6557b3056a2f73f92d045ed9252a22c9d7d195b84f62a9cb24a94445ee4a5696a6084deed2b41286a8a9aa0c654e324538fe4797e5ba944f96f5b17261b3e6f3b0f28c8497135318753ace5bae69bcec54c9130cb94b54e57cbd92408c30b9ddd57ae986928cfc3b2461a0537b89732dd3f2bb572be64e1cb1b0eabc6481a683a93ab70b7669655c8ad29d8608a92a74ad594b557b268212e5bc953d0a9578bf5c986274974959a5756b4112e5bdcc4b99e5ceb69fcde2345) (k 8 19 0x2ed0b13b99899a750b68a4aa513b2768894b6785b0c252a51d481504c96689b32c19d3f1fd4a49afd8727c5717f579d8b2a94c9a28bf30c5faaf338ecbc57852abe768e915a2a9c9da3aa2adc5153a4748eca65e2e497b0d298ab1c504a0a4b3b24696d16562c6a2d9c6165d2530c92cad7e4cd4548e86052d9e768ea8aa715b9da8b7f23a96a8a9dd0c94a3aa1afc31e768ecae5e23ab1a7733504ad97e95cbeaecf23a948812951d999865551d0b995a2c5b495668955c94b334948ea7696a22c36788db3d5b544bb4a533538c3ddcb2a8264a52cf978cf4a4a299e61cac5f89fe7db38e97225888c76ee61ccd6e0a72a4b92b4ea2e6aa4a4652b52b1d51467b0d8f37)) (br 138 (k 8 18 0x7721c5385ca9493204994d5295fcbc5165f472dca489f6596e23aaf3265727064cae4e4cd6b9f97ecf131495494a57e52464cc49fc75971708ea8abf9f851ccf5ccad3330d1d63857d1e2fa7e5793e584b96789d63cacb39b3675870fb4532e92a7252aaa46b996b584b0d2d235ce8a29c9f4fccfc3d0e4e0b993a9ca2afc5c55b336a65cac22e64e2cab5a2d7c9da8ba524ea2a4a5aae79b1735c8b2d74c3a2ac3912c2558bf27ee78716a649724695e6199b7d127b0aa633557698f8a715362e3e5f89d65b346598f5fd3fa1c9e2f11) (br 140 (k 2 3 0x1452b531) (br 139 (k 6 11 0x13f5de3e4953acd49c326625aa7a9395a4c454e9a5ca4a2e66a4bd53506531f0899aaaa54e4a294994d662cb66852e7ab1abf732be9f8d1304a54d67acb296bfa7e65d263b0b) (br 133 (k 8 17 0x18657972a0973a2c7c5a4b98f997275549f8de4f55e9894567857cae5e1119ea633f4bd7e5a42fda34d12b41112b5252a9a365597215db0a0468aacb9b491b49e833508362c572bcab32586459325a8679824516e679725f9d4b6ae6c2a54b5a09412d6bf458fb34344b927d4e23c93a7a3bc7ca7578a72faa0c7d6e294d15f88d93d52c7d9e47d2b29cbfa38cd2ac64d165e47caf0a2c7cb95295ea728ab714e6892b471123dc9d6b2525252454cad7e61d9627f2b5cc24e56af08e4fb3c529974929e4f1d) (k 8 16 0x51e771f31d370b29cd5d8f98e9bd1427caf8faab270c9cab0a4dc8f9764eb44c30679d63e5457619f1f4ed068a47caf2fc8fa8e94d156a06796b41a2c7c9193a67cdd2bb284a63ea1d16ba16aa2cdcaf15f4dd4aa6a7f1f28acf9e867a773714a2ec751fd2e2954da29639f85ba953f9d8a2b0d4167c7c5053b8fa8f3313f8f99f279ab3431e4e5797230f274dcab2e54a2e4b56184eaba9e83ce44b53253752c7e8a141a2b165cc7c514bf9fcdd2b49c9ba8acf66c944ad2567899a56cd9bcb42fc2957ebb29c29d4b339b937274a5095b0d419ba66a922d9e2669d29c9ba56cf63a4f1d))))))))))
(br 138
(br 112
(k 0 0 0x0)
(br 109
(k 7 14 0x9b3144965691b3c4ad3f46d5e98b1cb4a6628d8d5a5335c8791629a98b9115ec92e662df4578e688da68a324ad14eb92bea9a5b3398947046ae499a8e9acc4f2a74dc7c9991615f3361c8b09d5c93657a9e3f1d05fc449347d635c89515b3158d5e47e3b1723ad5)
(br 107
(k 8 15 0xc14c46096a16a3fac4a53e8afc7c851a58623aaf8a32d57265b04711295269e61a8b311965cc45160fa308e298a54da16ea49965c95a55a2cb10b14a9f44a972c33b87d2925ca2d032b145608fa6596256d6a458a7ad48b9f8c15c5864ad11204a524c294b72556ab1ae82de7eb5294930a55aac6925382e8eac32fcc118244a948895646d2960ad66a9f0815c53593a7e46caf4b53b979674fe4613a57ae456cb9a7ab4b1162569f427d6255ad458a22c3958b12d47d2b6321726495a939634f30ca7988b2d1c24c61ac69f2b18645cfc17eb1162b52e4c9a796b9fc8e92c7)
(br 115
(k 8 20 0xa74793ecb14f4f13e9d8972dcbb26c17d6a92a7e3ea79973f05ad4d29514adb8956514abae8aba49310c92966251184a12368e93ac14a860ad4ad2ac60a54b2236ad2849d3144aad4c12bcc64a5450ad296623094295368cf2dccb324c5304ee514ab2663f8c9a2a55021b5691fd453043f98a478beb54f8264c3b4a675311d99c6c5a4c12ddf44cad54554cac0a736916b52554212bacdc5495449f38aca5485852f5a8c2549434d46871284cd3a90230cb0942b59484aad56b53c2b495188aa24a723ca0461146b48fea164c34a5aa69dad60b5648a98ea52950cf3b8fa628af27cc52d4a947d24648ef25958256be4769e53caf33e9292caf1611d4a8e292cac9597efe15a5092e60952c322c5698a5495f33495060d72b0a9618fa92a0ee60be88b8ebfa4b2bb38c34cd2529e97a7e6bad888ad4a930596c7)
(br 106
(k 8 16 0x2859e58d25654b4b51724ad33578b52bd4213253d14b5465338f8536c2c8aa335968a2af65096b7357c98cb67e30ecf53c4c98653b1a6d0c31bc8b646d2bd96c4d6d23cd14b4a5b3316266ad692a91fc5794e07f5794296da4968bf29e3f7b4cd022d26d16c2ad0b52d5e4b8fa8e99a7f3b8a725d17172d21fd692cf332d45a4b199ae69e205715449993d4b54fb496aa12f61432f4ad2db4d6586545292fe5cd3d6d1875966c345ad3f4ac3b56c5aa2e5b2967b1423baad5e4b441a85492bccf0da5490a55a9d86c7)
(br 134
(br 139 (k 8 18 0x1929b14958a4abf12d59636a1a164da9c2dc18f594a53ac920429cda5aa66a5234be94a46acbb15085aa87222b2a54d48da897332d1f1924a95aa7b1d8d28d335898229e9795ea7055d3d4f1f0da51a5c498ee58afec6b929e566ca29d5e257591f65a236539374f50e925663e4ac9b5fca750d1f0c6d6a522a4c15296b4fca85797f2b26d5329d4347cb4af6292b1584fe5a98f4f307162d34d5f4a4b25654a42c54a25481185922c4a53256b59c0864da57b2d4c70a726e9eb9a8617ea12bd2d95a3f59bb94329d2d1535ed4ea19374f29e99c7eda16552593a795ebfa9c594af62d73858f6bd936bf09f29c7f5589bc59171fb1b0c1fc6b22542389822e260cd502544ea1023aafd2b32e522bcc0b231f5c4c12dd92cd) (br 143 (k 8 18 0xaca469dd44ac94e5b825572668ff591c52ea12a2a4b042b36729e76c796e514acced8717e4bdcd4a14a972dd8691851a66a15c85cdeca32d6fab10a2a9cb725d4a5145bad4ad578b12d4c161dc42d55e2dd865c9891549d95f48e8ab733e99ad2a71872dd67a2a5d4a187a2a94b90a72dd62c33ad3450a46bea3212e6194ea5ac84ee66b39695392ea52769a8114d2bc57adc5c9dcc3a795f545655f5392a34d5ce768d08f5299a13ab9234ad334ee514cd4b9192ec5893d4658250a945096230982c315a50b2258ae54e08d2b50250962a728a971814e95a4689d2b6e2589dd5e2b2c3187454ed23162b93356ec919a205192b573a796a294b914aaf30c6091460b243254a3e97257e9d4e514aca8a64b0c61a9d2e186a6d8461972c15445ca856f35) (br 151 (k 8 18 0xb3a5657a6c5788b136afb3a0c050ae4bb3395b4f2becead8ae8f16250b2c578ce479969f0af4d8d647892d64932be5665a5c5096750d459da5a204b158587176517466598dcb04dd3d6361ccb99943b496aa2d4ca79969d8b1a2d9d5ea71259d860a94b15c99a578548a52a70eb1304a129e61a049f6dc2c4813698657e9d0e494cb2ca4ce766699657d9f2e2d54f29b3330eee2e4cd2b8bdaee2bece3b25a499966311a60962a927d4e0af52b0c92b35454bafc29d4f5891a9a99227e64ac535a288d11ac914f29eb29cac4c15c8a2dfdaf53c5095e0ee76a1a9c324a750a3d86c7) (k 7 15 0x15924699ddc3bd9c97172a298666adc4b53b51656b3ae648e864cc8da469b50c8f2bc23c7799a568dddc99a46a1a566709540a92b9945334ee26a959dd5e4acaf5757333d9c06328d5f0b232afa5b3b22e66a1959276c98da46a71235a572a299a57ade9ecf2363245a4a723d35a7b3d7219eb9ac93f4d68a1ac8f0c94d676a2cfebe13b4a67f2b23ca746d86c7))))
(br 136 (br 99 (k 7 13 0xd2b513ecb50ca4a3646d7e65a86605590695aa4b4733d319585aa668323c5256a62b2c98a4a65a9ca2d0e4e2632b256a1a62cb29cbf8babc8d84968f3b14d599582b7669dcad9e524cb49465d0c34cae4e15b3125653c9e2eb92ba8d9239985ca672b29d439382a5275ccacbf29ebf1d056cae7e46867cacee33d1e8d841a24cf2148d1dc8f938838b94ec3) (br 139 (k 8 16 0x21e665ae1cab09f2fd361469d24c7f578bf47d2bd98cb17f2547d2bcf845d947b2369fca865abc998fe5aaff16325694b496d67025cd6750c3fcad1fbbb3413f2b5cd4329d1facb0c9686d27d1fbd9612872946cfe29d1f5185eea62e6c28dd7d8799899abecfaf632cad29d5657c9fc3d4c51d3a56d857d46ed33115f5fc9f29e865bca999a98e6c5395f8b16e5cdee3f632be658772925cccca32d42629db4a665ab2d5e5bccb4f8af21d3f27d3613f4932c9994d25538b496aaf63d7f4fe8727) (k 8 20 0x2168f4fc2e4cd3b8c34b8b95b85d93b3c5c95f5f4b930d235bc7c8da56a2899a4b2b26691a864ce5692afe7e286a68cda4cccb513546c7750cabd1916c315a5a93b5d49429cb5b4a4aaed4c59e665a986c3cad7d4fc4968e4b94f7316e92ace5ab0e53a57238f853972b9c7c323692d63eb9d253f14ecb23e9faa74313a5c8c30a7335785d67cae4ea916a92a4607726d5f2b09d4a55ecb0cb9aa9e4e08346c8dd252593cacbf29d9e4eda34c52548c51aba46d6a25cb761cac538cd5a4ad5a8b5646ba6188f514ab46f0e2d6fa2a68329aa725d67b9cd4bfa4a4bab691cfe3e9f))) (br 139 (k 8 14 0x594b4d24938a99dcc097cbf578bfa5f315dd5f476ca2b36f27d7f2fd5fa4cac4f95e236a999b691877b2367f2d57f732e6b2a93672f60ff732da5ca4a54abd652969fd257e126bf35d3c1465aabd6524e1ac3f94e9749a785292b6909319e9f7b0afa79fc2be9eb5b989715f4ce932729251a66b2cc6cea71734f97e05b548b88a65b3b92a9d14a8eaac9792ab9b49690b15797e4bae44f5315c4c9476d29d368acada3e99a5ca556a4fd2b5249fcf498e1e66cb) (k 8 15 0x11e4bcad3f17c2e49d17c8f2d65620d53272562663ecacb54d64e9fb2c30cb517c94b2e4e4ba7c0ee2f91ec0abc2e57fb4cee569a84ad3527d2a5ada567a4949a584acad3f4d49f65adc474cb292a7a7b3593a9c4ee4e548a94f89dc9e6a4ad279792b27d5f5f54b9f8b9acb2b2a4d615e5dd9757e7f2b5cd673b828a51cec56d24afc888e23d3f2712eb3cbd0609fa7cd52f53b3c9a89f9585a8b2cc54954d555f9fa8e4f44790e1b8ae4b89730d3f2b4fe5ebf)))))))))
(br 141
(br 109
(k 6 11 0x23e5f92eaf0cf25d5e8bc35250a747d175cb14a793e2e3233057e26f2d34abdd145154e5fa57573050d678c713a8f20caf24a37afe7e4fc5fb062f1d)
(br 112
(k 4 7 0x11149454abc66a3a5a95a4fafc4e96317)
(br 107
(k 8 16 0xa548d6a9d3048914a88a46b118223eaaa7a73abaa0b0447cfe53ad53e3b853b049540cd4449629ea929292939c4492e529831f4acac5296791a22ab94130d3f53ca79fc899e9ce22257861a15114fcf49539d4e2c49d25ac92e42c49d9f912b51929ab045e49d428c64092a4ba94e78f85aad29cb0aa52ae8fd6ca8a7297276ab9414d63ec11dce785c342fc52ad4c10bf306b6234e24aa263e24452a46b52b4428d28f9025282149752cf54773b04c95383f9ce16a56a9d0aa516a8908513e61c7d4e47d7e1133d73b061614ab6cfcb6d6d2308549d4a216db69033d455b51c36a1abf2b6919f50b450c9446b651d113252e4a54791cb562d127e27eaba4eb1c1858cfcc135864a2240a46b153cfe25f2d52469ad941204c11391467e2aca39192e60ac68e13b3f304a78ff2356e5253c34b0511222972bd4ec7)
(br 133 (br 139 (k 7 15 0x3353149457b17730bf92a1b67053ce45f69250b063a5a99a3053f1de1a2d2a51dc6299b3192d3c2fcb9142b2b2a4ab063a14ea5255865696a3053f62812ac1b4a7f1d5b66a4fd77669655266214fb9cc64b37) (br 104 (k 6 14 0x263371dd8755c5a4989825a8c3b4a7c61d9d3f9b84d663375a4eea3afc0b54e6771f529829791f4d52f98a3aa7058992a54c4cd92a3b27192295114fd295a98222294ad4c1538669925f62eb6e7) (k 8 14 0xa285fcdd3d66c442fe6e4baae9395f1d39c304b56bd3e978b5505694652509f53a4ae78f84fa629299b1f39d2fad85aa324ba4b1f4bca89828ca4acf2ba92b9e6e125669825acdc2d5871f4bd7f3524a26ecd2d4628ea2fd4b259a8ae8af56b14b58c827c775fa933726a4ea9f572bd5349e3a56d1f73847e8ab4b155d0bf9bb3412f315f828586d9b3ea7afe6e93c74e79faa430e6e08f25d7227d9a61cdcee28ccd19d570cd4ee6e3b8b553eae9f17261aee978f89f276a4d3d5b55ca9a92af95f61a9e2be9ba94cf9d8a9ab4775cc7c47e8a9d9732f538abc7c2963e3b92ea70d198c4f076af946abd4d4eb988fe2d734fceecf578a7276a98c1b392f1f1936789f187671ded3372ce5a53f2f087b3a3e106d1b0ca2a1cb5a674f9b8c32bd2f3f5f8a72229fad5cf0d))) (br 115 (k 6 10 0x11f5489f9bcfc4cd5d54cd42249d54cac31489575528115d5a5455a88fad59a618aead592d116ac70518fec32e44e54ab58f89ea944d53d4be3e3ba5d23539674fc6b5cc774dc9ac7d770d) (br 134 (br 139 (k 5 8 0x4fcc148c304b15c9866689d2c5393363b3d17e579415fca74de3b33) (br 143 (k 8 14 0x15713925ebeabb0e4ce32a733e2d6223466b370973e8de99a4a152ad1dd3d5387326d7eb912f57d674fc7724a9714a6496b770b1326825295f59eba5ad5e8aaf2d2a88a59c977969352c453c44c9192444c13251953a968a5ab0c5f89fd0533678a09a299d5d2e55ceecb860d7ece186c5a7cbf9b85159f1129457b26ee137a0a04a514b11b6b345453957d4e9b89aa6ea0a9c571dcbf6097b266a2ae77765ca34dd9e9fcec2fd4a5949d2ce5f6a6b2b25594ec6197260d054e564c90c6b393ea7ab941564ef4f) (k 8 13 0x53d2b135b3afe4b8b3aae4bac45a8875293ebb9f93b27f5753d979eafc2d54aad92e26b675949f5fa9c444b55954a47523305621629aa951d48d6953923222a0a3b694fc54d957627f1d334c353e67370c32e5824cc8730d2e14f99a77379191d30cafad8c34d6a217261a3b8356c8ea9e9d987339fb1c0f6b92ecc3438c930d8e32f3f55c1dc508ef8743877abd3d36505595143ba668e98f4f55ca79872f959332663f8da4fdbc4fcbc9591d50467a7a5f572e661b1695a5d7e4742b63a102a92b51a234ad5889b305924e49d2154b4f09d2969ebf538c956488aba5a45d4d5829cc7429d724a91d9990e92d1431d733b17e47a4a9989f53a945694a2853b4455129552526724d65a1dca54ad82c325651a8a99aae278431767e3596555d333bb366ecf))) (k 8 19 0x18f4549ca896a1f4ad09ab0ca59b98d4a64e9f5ec93d9c8f97ea3d4c0b638a7e3e9b8ad244b55fcfc9996a9d0a71b49d2963e2757ed117ec7a285aa3e2fca52d5a263d167ac52caa893eb3a6aa3898a66b3afd3551eb60974fcd49ab1e4e93f3f8f8504c35ad3f3f1537159c4ba7e282c52ee625043bb0d9f359b89baee98cfe7a4d65627698cdd4715f2f8da52c7c975b55d05dcde629f92f3549da24ad378bb348b99e24f3133e56186cf25cb54accd45d319b8959a298cdeb72d0a2b167e9589f94ec568937999571a253aa7459e898d6d3d1532b0c3548a0d166a5169295a5b37678bccdd3d63a4f1d)))))))
(br 147
(br 109 (k 0 0 0x0) (br 106 (k 6 12 0xcaa832b1610c2a19a8af9fa930b13f85e0c504e195a7e9ac7d3d27a70b1c448912865a2e7914b68a708e163ca519) (br 112 (k 4 6 0x274b94a62f1d22e9596a52a4b19) (br 107 (k 7 20 0x9d2263eaaced4b16a16a32e5b1f4c55548d254acd40b54aa74cb2e63e47d12cbb422e71a0cb8fb1b452e56225ca5306f225c4a9965cb053fb78b1409354c52d4968e32c3a96ab912a2f9392d57292c2d161968b4967b2b23e23e7323c8153847e52c1325260b0d5c6d2456f40a52c12d61610285a14b558b44b7b06358b12bc95498c148d31538989829192eb124c91a9e8e4c652c7) (br 115 (k 7 19 0xb9959455455d3466e65cd468b2453c8f32e6b4126aa2cf44ae6b392564f9a3251a3292624fb2ebf8be9f8549a30b2ed294cccf9b93631cd1a189b93a5cc2d472be3795f3333e571126a13635e2da2959451829f2a4b50a95b98a5a982d113abf9732b85c7d2313f27335344609732b85a5b1d4bd19) (br 136 (k 8 15 0x16d2b57108d325694890b51063cdd495569a47d559f8a5b4ad43463ea48a50c35063e47ccb2d55f3f14d8f996a48a733e6f35119a693a56b1c4f98ed162d149faab5d08f31e9a468a923447972a52156da8aba29aaecfcc73468a15db993627e568b9a2a54e863a2e6893e1b4bf4d1ec4f8d153a2e57a945d861a7caf8fcfd6b25117345354fca3cad376284dd8b2b575356789fcdccb45e522ed471ed294fd235acb499a3ece863b149db8a320c79290acaaaa9dae89d576ea47cad0bb2e73b32e3e85cfc62b1aa4cd4d131e8a4ae5b1d05d67826d06516da65c7c4ec942b4bb67856cd63ea9cdc67d0c9ba52a2aba8ea4a47c9b32e6b490a511e4eab4af26d9e54c9d8fcad3e4ac4fc2caf2741412d52536a7c8f2963ec511ea18a4c7d354d89b5c656cf5484c95aa1aec98a4b0b14a28b3113aa54f92f1f68a2ecd) (k 8 19 0x314cd135488e2c08cd508a74dc9d6884ed753d58959be992a51ec3254a970589a2a9529494d48d065add1729d2f529123d95f695a868c7ea22e59aa2d340bf3b2be56a4b3c5c847a44712c5524f453ac58212e5499e52852aa57260caca7257174e8c16888fa7c47c9d4fa945295e7b0a565a7f1729c43a2ec12726094f194531ad529f86b95b3d8a5146792ea913e53b055a27e1469f68c7c8f9accb1dc8727e9727eaf0b995a7b172569f93e54b3d9b1d0a4972a554a72a299a4e89d2dccd688b93362f3117313ec14e4b59a8ae9356196aa0c7d4f32d9a4dccb8e8c547413e3bcdd7332e3ecd6882d53f9ea62cb16a53d3e2f29)))))))
(br 156
(k 8 23 0x47531465254ad490afd94afb2caf8e8c594a571724a8ea92cf4bc8c9194093b2bd86a48a7b3cc727668eae63a92bf32c9d8b6d565367978545862d32f30cb7a2a9f352c457e9e57e8b4d2b630e6b3b07154b5fbb8b7d3b2eab8d0a6b6955f0f1d052ddd835c63a476766494550d4f55cb59ac64649863268a2559a46866d14ea3370a4296a5151d9ad063e14b1d2e54f3348ed5c5f91d63b2d4918b2accb56e3a64a831f9b96926e30e3f6353452a6a12ac2d35418f94157e8647e6f1d8bc344752b4a5a254b9ce136cd712b4d646125a79cecf4f4669864f4bf4a69e33dce2c5af2f0e797cdc4d45bad586182c2a4a5ad045aca461aaf356685aca55f4d54173c7e1a4d63223e53b0c608c194aa29eb362e8e9c26dcb4d5)
(br 159
(br 150 (k 8 21 0x1615bd9f2b0b2a8b414459e53d2b28288a6abf99c348692b50c56c44b561b1c6197e63a2329063afccb56d2b88c9419f2966a9ea28cd30d0d33cc788833cc561c465737143bbaae63cbc33c67add474bd9a63c8cada86a7a6e95b9c9a9454d52916e57b259a0ab57a56b7a78a2ab219aec8b4ad7725d37619594d4649865d96b4173c7c67ab69b863b3d852c5553165691c749b9962fd3d52c32e3ecd0a7ca696c386a3b170c38b85d8ada52bb47edac3868619630dac886aec9d66a8a73a6231cbb152bfa2f1f4a63ad504ed1e4647511948adc34770b7ad95b44b4426d57ada7c8b21a4f9a2ab24a9a90d2ac8968dec2d4d1c8b8eda947ada932b8fb5c8fb8433e564d8959bd7e11d48a624eadd474de3e708e188a464753348d1f62a4adb) (br 107 (k 0 0 0x0) (br 109 (k 4 9 0x53d7b48d5247e8a26d1f4ed831d314e1) (br 112 (k 2 3 0x5fc44d5) (br 106 (k 3 7 0x14f5652b5151f4c4e7) (br 133 (k 7 17 0x57d1465886a82cb1a3654ed7e21abf4b95e4dc8f11f4f276bf67c753526e95cc42d2a2cdd3d8e91d4c6565785763a98cad9f110bf2d4c529f0d14f86b3e6f29256e74bc5261a98931434b75266e0875f96f376595f17) (k 8 19 0xa0d155f44431cbb4f68a18aa94f52b66cc5354bca7a8a9d94da4850cd159d47a2a62bf27698b1ca2a633788c942fd2b19aa7cde1a62a4aa2a6b2913d14553ca7cdd4a5bc357e9789da8b0d03be6eae5bd3d376798f230cf54a5628b4d167a2c4466c8e1a514552152b12369d6719a2a55e61ade8a594bf28a4aade770da09692771105c986b7a2ab3419aa7a12386935a0adcaf5a98a32cc356e6e4f66209db49115156986adc98a8a9761cb19873792c7c5f8b72953a2dcbf5d89aaa4d0b12c12ae516789d99691ad74513695246abd5535a08cd5065209bbfc7d794c53d17f5b50c5fcac2ed5b17cc35fa5737169286a986ade50e8a9bb3c9ba564ad434dd9e8b152529626293aaeb4450e8a50ccf506bac788c7432d526892b59d3732d8ee726a98865b3447d414e96294c761b17)))))))
(br 162
(br 153
(br 107 (k 0 0 0x0) (br 109 (k 3 7 0x224c186c7cc531d47) (br 106 (k 2 3 0x9a9c319) (br 112 (k 3 5 0x9bc450b51d2f) (br 133 (k 5 11 0x15ea39cf2b4d40a91dd7ea6c44cb1255ad5f59d1988b3d499bc352f) (br 115 (k 3 4 0x13ad14d4c7) (br 134 (k 8 27 0xaf5252d05297b22d4148e76d9972a7986a7b786e2dd410a922d4ec14b523cf842976a530c45add2b3f8ae176a52dc7f3385b952a51ed2319d1e29d9e176a533ca7578cf1ec3399ec148cee33caf282969532338f9d852dbc7f458bb2a6a2a715e5a8bb5299c294c32bd5254d1d505234b57648c91e348966adc30d6e458c33a9234b488d04c92971a3351297bb8c948c30d9e4ad5e9731ed1af6548c35dadea7c3919595712be67c442c35f64622b8ddcad8af2e44bddefe306c341153334c3889539a8bfb2511a0da6cf1f31c45a56b39115371eafa9e18c5dd6357d4a5c9765b9968b1dd678f84654f458f78b2cf6b29eb3d6d2b6784748730c5bb5a9665e3c65a5b2b59d7e28256a231d16ac363cdc14a91b0f1f538a74ed9e5f88f97ea9e1d434b91f504bf334634ec2471f5390e8bbb94f638a093519341b4c7ecf2f) (k 5 10 0x971dc61a9c59d3d6696ab7689679ac7c5b9675f8cd2d53da4cdc98a6ec7))))))))
(k 7 24 0x4f4a7ca53551c42aa61a2949cea6dbe6b1f0bdb124be4d575be3f2b0b54899e0c35ba469ac7d3b4ad2f4dce70c35dd578f9ce9bd6c2af418f99f594f502060b356e2455e73c7c73cf42bc6d39d02b08a260b3d9225e9bb0c4a96aaf588c08c6689cf1f2c2a0ac4ac95791a77516bc343463e63c749b9629dc64e10cf1ecc14c4c58fa6e92a76869c2db4444d63a94a326391d2d656d5))
(br 165
(k 8 20 0x36c17ecd6895253a926385b85f30d7f1d86a9e31ebf59d53526166d9c33714f29ea6ceccd868bf386172f032c8986a862fe6e85db59a6d82f9414f6ee61b05692d2cd14d5a4c35f9973736c5fc2e3b17095a933788b3c57d6f33caf88b9c8c9ce95a2ed535c2666199b2b4d66e9da4612e66d652358e2e22e41a56c15655b065ca5338bb353b12eaf869ce3353139c95a2f1d6a86096a66c5dc24344f52927b49a7a5e9aa8f234752b6b867c74af3850d51db72d)
(br 168
(k 8 18 0x66c5d194ac4d63e8ba5616e4b9ab1f1ab372f66ac5d2b618ada4667ca45d96a54b559a9dc34234d586a3264a4ae713795a2f1114f57e929a848cb7589830d21a94956d18f8c74d68ea1a7647d234d65ed71694c4cd4962ee1222db098c94e74bd1968897c95414655215f33dcf2b27735276c78884a622cd4c62e2d296c7cbf33cc757d375acb1abe186bf2dcaf57e2e678b6c4488e248bcd5418fb342c6461729699a61b3cc794891a5acf31e6b4f0619525dabaa7232a0ade3eab98f3b8682cb2324e1b631232a61b4f31d594c486c64e76a9c2434e16d9af33)
(br 150
(br 109 (k 5 16 0xb2932912bc14e0cf4aa6a912756ead304aba6653b163e63853a3e5fcce6f1d444e114f67a6f0d) (br 112 (k 4 6 0x12b23a9ea4a2d6531726f11) (br 107 (k 7 15 0xa7ca5535a5415252547535156948c116ea9d053d8689753531a4860c34ab4a66b1f23e88d1c8f92968d0c2ae44ca54186a4b3b053e52bcab74929f3d4ee1a51d8e9ac8c246b1a38b7aac26ab61352a73a749ec363f2b) (br 136 (k 6 9 0x26261b1cd1334868c518b1d1574cd1d67b36573748c26694a5d23669371a2429192ad52c5494a9a6ecd98ac717) (k 8 18 0x56e925066a95b3cb12b6bb45c9aa568bc7c4de3a30c8b0bf2c6d71d3362e335592866b2923a152af30d1d8b93563c641ecc7ada5626c54962a767a2e26d5b2acbb6a85f98f2f0c133d4e5bac71f4ac94a5e4a4cf9acdc29d2b6092f17081c0881b68d20a12259237ca53548b545696a19e22d772f6a88925ccf3563e47e568bd658626697a2e9535abe86091281ca95b48eca3042d596aa5a9552e92356ceb2911facaae97a6e4a62e45d294dcd33506789560ade3e2de4653e569ba5e5792b26caf8bb245591212381584b55d8ad2859ed5668c719eab8a732ccf3058f2f4ac26eae5b98f230cd97cde770d097d6d7753d37009ec9b4d051291851d052f1f11b3d19248a769baecd5028d57a0ab456a56af409434ad1f9a9aa468ad2bcbb648a094e812353a4bc9d356c2cf86a3a8ca4ae7)))))
(br 107 (k 0 0 0x0) (br 102 (k 8 19 0x11f2a623b2b4966ea923f3512b2ecc35f8c34ec55a6ea9976b78fa8ed1075204c9b4abe9191d4ecb4c44c94941575356d43b4cd5872caa7d24495354756e4bc8c4a96a9a9358e8852d677418f82832b4f59f1d58caba934f18b6ad5b67c7c94a8288a46bf9b88fa86658635fa5c4d906a1929475535f95e8797c344c682535319b8bf91953b4aba9a82fd55506c64e9136917e5bc8cc12929eddc65a6e8fabeaeaa6615695de8294c761b170a6982b496798afda24b92a53d525dd4f8685f94157d971d4d5311555fca44a65686abe2e223372a4bf4d59e45e5f0b2566885bd565094661b44af33e2254a3e91b9c88a4ae12929a9231435594a62739c2d5) (br 96 (k 7 16 0x538de658a94ed7ea799f1d2d4556529a867c7c8fd3d86294cb47c4bd17428bf29ccf49917658a74d63e5f12a42ad69a8d21b4d152a848f8a548d356798e8b13745d1f4a94a9aade3a5542d6831f3035f2bf5d55cc70a78f96718d535f98f2f9dc3495a32e723e62b6ce1) (br 90 (k 6 11 0x495354dc6195e9dc344d98aacc5c2fe5e8bc2ce129e9aa3270b54294c968a9231ca988a5e91a3e94b9cdb) (br 84 (br 186 (k 6 9 0x4dd47354e139c8b95a6d9c26a91d444d586f24384a58e98a739aa4451d86e9492a6a88a2e4454d869b6709ab5d) (br 192 (k 6 14 0x4744ae3aa3abb1145c48e3adb3841864894b6924b1f2d32f29a52c5e3a5ca76039a690369524b14669f0d23a8ca92e7232aca62709ced5) (k 8 19 0x11d434e1354db11145cdb3863a26f1136e4a444a0c754f869aa47cd573edc22edb8e911928b0a22a0c761a6a8d5739c36f22e6d9c25555a9a859542554a55ba4b1d30b771558ea836d4ec6894aa4a32536c34f8698a445ce6ad742963a929ce6a836c74952448ea957723aa0db4b935440ac268d3e1a494e7354a79ab0d428ad23288965a0c34c539cd5aef2436ce142c6d45ca58e8db929ce6a935445412cabcc74d553e1a222529c25dc7452b144963b0d354e74e897a2e67c74a51198ea22556830d4d4c539cd5aeec46793b504506d252c761a23aa0a770d8ca622bb1d889c26d88ec34e136e6a928db45d8a47511738e7385aba512b4d52f45ce136e3a444db929ce6a9354451d8685ba771d49458a330d444db384e7356bb990b4c452f45e3a8c8b4a8f114664a6d95a2d252c754f869c247d1d48d19739ab8d))) (k 6 15 0x22e889726898e6da5f1d4f44a59ea694a2044aaaa33d0ab149436d119294136d2ab911924562a53463a9dc346db14e139cd5)))))))))))))))))),
(br 111
(k 8 23 0x16f292944de529ec8c5e85ecae471512a6284cd2390ace97af5422655a23e9966c649593e59840a4447d22b327d6a2ccb527d324ad352470d27d9b11059c7d2f9fa6a9592a24647ee248d352dd5f3347921d674f6564b65f292735905eb34a394d461a245552671d0bb9494b1f909594bcac99a97af56723a2a29cc7ca797ace66cac5e9030d097c7d7b218ca922a690c7d3524619d21615672b1225da729188fe6c8fa6eaf99d8595c3622b917a9599a86a3a4ad0d29aa4a3a9aa5686ce5724ac8b3149f3353588c3c2cc958a726c7123577215c9022e4694a52244850a528ec85324a692a0a62d5176ad912db)
(br 106
(br 141 (k 7 14 0x133496b2a48a147532475534d45794f4727e57a1ea9a8f511bd1f246539968fccd532114e998812a4bda3a4629c6f8eae44d52d98843a6662cc55229d1f86b240a16690e89913c391fd1b2aa75497a4fc57c847f5bcbd99a4b29) (br 135 (k 7 17 0x5dcd53f25a9e97a92cac18a7923e69ae88fd052529d7214eb94889eae5322e499d28a72e4c54f51fc099a48d76286bb6088b29cbb5451f54c844ae5a8ea6a86b2414148d7666cad8248d5223ea8cad9299895a1cc4176c11825da7566284c12e642668873347930655ccd5311) (br 150 (k 8 15 0x11353d514cc9ea522accb99a3e4989593c9126641122876284cc8d3327e8b5dc844cd5229cb39aa1a252af2cca517695ccc94a3e99a9e6f0bb549660ec9b40a9c48ca5309024899a1b4a54aa652590ae432d4fa3a8699a47310b92652aa4a7e47d3321d6614eb1a9e91a874728ec512acf27e9799f33286a794f33e46af925a0cf456696a7ac6a1a6697a6b1f90885a828ea4662cac43a4ab352429c954f4c5a3a3b2198b0450531129368ab495991311e8fa565614e49977494c5524a5312529ed061ac9) (br 144 (br 109 (k 5 10 0xa75ad2553c5a4d2a48f25cc749fa9f531733548c4f54f29) (br 84 (k 6 15 0x12951d1f06c3b5ed23959366588748d76a718a51d235d87559ccd949298fa64a3a5210e4f4bc5f23d4e17d2629e4f17d768b089d553d3a9964192232ec6246af4fd1f5d8cb47e5733) (k 8 17 0x2747f679565b9a433d665788b629e453a67293344ac67d1c67cf52924c30c7c4994abba099a25ccd20c4b99a94cac55a3e59aee6633c932ee4a28495a3a4da04cd53ae43c84999e29d04bb4cd2510d26c8d40a9d72910da0a97a1491a4899a2f48d1f4cd50a6433d1662a52508f244d2929d664091f141234da66a9d33495731123a8f8ab4ad1f13a2c98a254b33ca925c8f44e96e5994e1e516558aeba544c517b1fd288f8a767cac6794e8b278992e4438e689caca3a3f7f5c433d3f95d8d5517233e56b8ac6aa9645c9565e9666712a5ea44aca829eaa31da584ca46a750d3324cc547d2e284b929d9a1fc50d31a48f25393295314b91328facc59af576c1))) (k 6 10 0x2a542b08aaaa6a24acb364ca4c124664a534118257a468fa4a94cc425f29227832ac2be5664a1d52408a91529d10e55b056711)))))
(br 141
(br 113
(br 90 (k 7 15 0x2a24098250d2c408c9608aca532b50a548e8ce205924fa8c18f1daa8ce64853e7caf95cbc205923393e4ad42b095128f3b2a32b18e95cbcceaaa62cde3aa293b535474dca6abd270c695cbe7223a9cd8454a8499d46520fa9ca446394e518fec19288e89ba3dfc8ea538f2be43134c4269965089d45462cc59120491285513c9515c4c929a42a44812852a2beabcec50cbd274ae261431d19cc927d470d) (k 8 20 0x2a41e48710e7d254519d552255115da9c25f4d5f52d54977332c298c949fa5e2f91e11ca123c2744ea944d2de268ca7e8a9f6ba20459d47b792daf8be4ae5e4867ea7bc84ad6728d1ea7b584acfa2391ea73788f276478de97a7f5d27689daca2a2a90de53208f89d7caf97c6f13bb38df6f0c72f4fe66564a345457ca3d651ebfade3fc4e4ac10898c8c18aa622ab39484b2912274894cc646094315546ba25f3931f214a4265525dc6423cbb50961388a34bc8f2ed83159988a9f460a2a90a3d434c64a86af4a2a529089d2f6325362229ac12751d4a44dd5e97a7f214c92128ca69431313b192ce3f95551cc9979219f91d4e2bc60a431392ae459d3716788d7d9f64575438478f6a11c511544c189a4223ccb9787b19ccb3046e2ec972e4a9222af22843a263ca42a929498af4c13e84dc4d4b4852f4fcbb27d32c5))
(br 107
(k 8 15 0x2f52b20492a3e1459caed0b47d7a14e9f9a853a7cc54e656c14349519a30cb523e9692aa718629c994a8eebb08ea054e3b9765ab1583214a415b53b04305216294eb55753e3161b110c52255909b25a2d4d58b49a3949b789a902ac982c5a88a7265499e83c8729e8b3593142f8e29093d484daba98a8924a99099538e3118f92116e4c8c3518bf3f0cd44499448bf5b19a7b17a979489ea24691e42be5a3c96b494a616d1)
(br 133
(br 101 (br 102 (k 6 13 0x304575272d53388a9a94846a9d339aaa45ca52950de278beaf93e87b44689311f53e87af43454e5a97b0d) (k 8 19 0x2e4c92644ccc5292728698a98a520b59fa6b3123cd112e47b1c2fa7cc51928c97268c36b22fecbae69bcec87a7e9d8d1bf97c869a25e9cf0631d0d13ad118a98a533dba83792e479cc5f223772fe2e4d1acced29b39e49e856e7f3d68a4e8697a6b13b47961344992a4b9096c16cc86e7c4b98273a48a52b464a9ab52f454d9291264498c25d912a90bb9d8a52f53d258c92ed1d4f4e6c1989312a4374ed151cc53a5e52324b92f632345314a64e9517a6389998b91d9cbda66ab91c152c924e7e87a9d53133b394ea9e8d9727eababf7f0d12f4fe4fcddb325b3e14f3f55d5f1156896a53b0f7f17f9f95f22b7facebd971316497268a53671a2aea4a8ccde7623e4ea311d27e63a4a9f2549ca32bd609722f53287)) (br 143 (k 7 15 0x176c90cd9d8be39aa69f088a533f6692a4ed46d1aa6a930e4459a62d3b64c349c89a98f316497a1065392c5f17a738c90d31e2244453b2495304df5d0a75492a3593b6397a444a52f4c986ad4276a72b5524a8c9465295ea6416ac92f54d988ac99a412b2573166a8694d277714d6722733d52ca30dacd888b8a44b8a7cc927e9ace652d10c95e98e051d9d3db8ab264d45a2346525c4adcd67325) (br 173 (k 7 13 0xb79e84fded3f55c916692a51b44bb90e3fa652516aaea4a9389ebb8fe2f9dc9f866a7b714753e0c73f55c7f2aefe8789f89fcfaa4549473513160a545c99a5a9470d4389f1fc2d4ab4faae8704fa1e7f7f1a30f51f664d49ab04b94a71610aabde55d29666946d1093569024690e4c90aa92555e2aeaf57eeea7) (br 185 (k 6 11 0x24a68a669f1fc5355952d673c9314652a31d0e8f14b59c95335a220ed692a665f2ce9a98e869ac4d53e57abe4d4d1266c5aaf0f57ecea7) (br 155 (k 8 14 0x1764f1fc9f27a518e64388728c23b58af59e668f18b9993b4cd1e3b16e5d93e3f8a34f54b0f20ead14aabc9ca1d1e27c7f09557a3c77a30ad324b528cc71fd1e23d565d94c0768f14da214ed69988f9297c31d0d4d51e6b17767e7e4795e3479f12c3b92647ddd3b2bd5f1d8631dc6690e9f10e34533cf8c12b4bbbbcfca4a1a9daef5f29866b450d1a298a23352624d4d188ddc27c732bd354362227caf245a285c581936b5767e2e4fe4795ecfc34d6a71779f95e4f83ccf4c11a571276a31494d5594794298a549f93e57b35a227c39a4e9db44bd525322f4d1264a690e4ca77592628cdd49ccf6ba1731d5548caf42f95ed127aacd266627298b45194d64a83) (k 8 18 0x12a73e986f3f51dab27e1bd2d6b4cc21a9552ccde989494b3fc1cec2e4c1548b99a92a86a1d77027cad8894b31454c94a67e27e6a4d5294a829a7c8f67c9dd7d0f688689933f4ed5f86e2c0de2faa67e47abe21d774ecafe2e1a32547245a20c954e2cd18788c4cc87cf8a6a62948aac452943cfd47c5854a1a68cfc8fbbe8c6084f23d0f15a87b35521334a716336773f54cc594a9dcd53e2b4b723d5f868ec3249143da22aa43cfe1a6b))))))
(br 134
(br 138 (k 6 14 0x2f4a705c54e9dce50229e921379da9e6230c6113b61ce542aea9a2e25e95a29d5d4de77312e3495356a2937130ca191b249caaa988d2bead2a68a6a762d6e2cace56964a46d1) (br 143 (k 8 19 0x1394f5a28cd64c91395456aae986938558ea93abf3954d2b24f4b1a3374f51212128ebf3954c90cad4b4dd3d5294b2bf5150d4549d3d4b8aa95aaca73839fc446896abd0c99c8bcad5454e4c93444e56a649a279186a32daafa86a2aba93c4c5e4c5a8a873d88a334d27290a5a2226497b39466b61925ece69b2f0c3142b8922b918666c470eca848b2551444b9bc889a7a66d45592b69fa9a4bccdaf8899ec8f4bccd62ce5a335) (br 93 (k 6 10 0x3db24ad0852b572232be97250c459a0952444f54b2cb764a9c2ea424a95a6697a4447b26d92c3043cfc6327a46aa49f8897a10e4ab2c672dc7b649112f642b5) (br 98 (k 8 19 0x10e898f2a9464cd48488a628c8a964a42c31524e92266a439513f13d134beb613f4be2256d6d4e90dad5d272448ada049f64888d6cadd351d5494d4f54219311272a15ca42b506dcd666d6d363366e898cd47939334ba4bd1323cce3890a2b689ad456d8329e26a93362290b442a4b94851153a263d9194451d2b44757f1dda25a9eeb616a30922c9484246b7112e597791524893aba8c366a5aae8b9445395a9114c48568dbc888a94795a445194c52161888a9ca948531466f2ae84fed64e53dbc96b3599b114ed214c56a22647c74a6cd49aa15a35111143d1d54919509114658630d72079a2aa592326bb65) (k 7 14 0x4ec5e85292e9fb463aa9ce4b8d243463ab2aa69dc84234a510e31b0d725ac449084ea423cae468a949f88890ae5424853511a51b4552484a51464fc456a14d88ac22a662aead5595a49dd145a93e54ce497a772d6484fc445f5714d6629dab2585114fe929cb259aa7)))))
(br 136
(br 104
(br 148 (k 7 15 0x1b14cc468bab6a5e28cc75167a25d694fd234e94d2484ba7e91a749fcf4aa30ce44acc91749f28e9a5d545be89f32a89ce5459e93ab50c52749ea262651aa45793e0db8d5b57db48b6a370a4e67e91c844e946b69554c65f1514e6352148d15a389f0b54ce621b5339f92e931d454b149d16b15486561429711e899ed2345672cd) (br 138 (k 7 16 0x2665ace4991425396ac90524bf5f958ee4191e4fd6f2575f5395b29d758f99627a75164a6afab796f9eb26ce6b2d22acc95aa8a5f4a19e8cbc18c3326ea2d4c9b39e46492b4dd5e258c75ecb5514794d91f4dd8693cbc23c9b20cb75266e538c929c9f8f996136c927cabb3a8cb893195a8e644a2a8672645a50f6924ac9f29d6acd) (br 98 (k 7 13 0x93ce4c114d29c999e93a5a93d60ad25d2b6305459ea5e6b0b4aa49d9c93923e4fda582224c15a94d4d549a2c4c264559328dc68b0d1c5ade63ab683aa1f83264ab9e93d8fc84124c19cab22c94934895a1e511a48f548512a532cd) (br 143 (k 7 13 0x304ae8a344e9abe9343066e4fd4d5ca262e5a344cd73d1394f56a61982909526115b44d82304a55c9925b9527510a2ac992e4a5908a330cb75493d2644fd358218d0f2ad6a8914d234b73a8a96494d2353ea70ce4f89f5383cb4a0a87a32b04eacd0c7af8c643d5b559320a14991e53b04cd2acc73a8c14f96a9d) (k 8 18 0x284b51722a54a28582750c1152a5234eb831829198c52982992ac44d553a8536ce752686b554a12ad3a6754d4486b3351328c5147fb89d4658ea4193e6484fc8eda99262ab5367a5fd2f515234e53724698956a6cf72e11e50a627909950a62cd13d3a90664ae6659aca32bf13c69371dd5317726cea4f5936744f0627e14bafcfd2fa3cac66dfd73292b090f27cc99eab367614afa5eacc4ef20c927ece4fefeb98c19bcf44fc4edea70d6aa82d4a3711d44d996a4aac65a64264ab3254d50883564d620d0fcb8a162eda9aa9e7b5b1825dd8b30d1326857a26992ad4d9e857a275f22666d34c20965595ecd4852f13f133a88f17c7732c42a9cfe4f52128d2f11a47a62a7448754750f256a1a275f18657a6489896b498657aad3b33)))))
(br 99
(k 8 14 0x31e8fc4d214f95644ccb43b14c908762992b927a2431349e3e15f3347d261b54948443aa58a2e460913392942b67ebb94b4b5a4608ac97c9d3a1ac9b1825d4bd1f32e2ab5142242a15a95a10ec55484b27cad0cb438871e4be47e27336088924c8f92733648c52748aa4c27eb3b04c92b66ea4ccc4be6713b59152849b2b4c9ae9844acaf32d139995a2d51332e528a9bc30452982b98f91f8a93f2943188f43956c12d53a21c7726d26c3)
(br 79 (br 90 (k 6 13 0x2b64d8e2a721c29cad23cf218560a9ca10ab5393a8f26d0e1924c9b45d97c6297653c559b2b0a7274a595c4ca30bb17cad274a73c91f26cbb15aa7668649824ea9ca126d0e51cfc53a465298321) (br 98 (k 8 18 0x1532ad3f62d23b3a1d592b6bab352105487264a9c1b0a50e27aa9a43772b6b3a429be7cbe4d57d17c2fafb6729c53d25218982ae6a95a43135784bb049d224913246e21ca714a4395e539941f19a3b10e29e268f22ccc4fd216092219a89a429122652a42c153993790818990644d1e10aa493d9ab0466a26914843048f2750e8999aa93254f6b29a2a4595e519668368b2449038566443aa553526b226a871d4cd9e93559ca713559e66a952626164a9226426108cccd524f5927d14e5097660859204a95259a2a54926e7a334594f4ba085609132b899751c64299) (k 7 15 0x142485324d8f665aeca909953adcaf13a499769a866d348323c4b2ac8744c99508de1428cb354944d2104e97cab66a7ac58cd4c4a1438a147e275b0f28ca954ec102bd3260a74a1119286669309bada9d9a3062644caf1f546ad1293c8a72ed9a4394689889a6aa724d1e0a92deea3894aa744ce6c9))) (br 84 (br 90 (k 7 16 0xcb2de99b0e4f5132915a51a5e90a264dcb966c7c8fa5e0f2939f9461429b1dc8943c543c8cd39847b2491c5aee2593643c9107d1b47364a3a879227119248a3d0e08f64a1e44a1c9b51a2690a9c9791f43c89958cda9843d3653a1e7e4fd692264289b141ecde3b94e0be8786d4747d388ce4ca6c31a569ba9d0e1328790843a6c66bb) (br 97 (k 7 14 0x3ea9c9327489294ad23e146ad5387921c8d2953a1e43321d76b90439f4ad53976c90ee2b53a4d84d90e2991a47d325b946c9266aba42831464eab499a3e95c3d4ecd0998db3f27f5359d354acaf43d0e12d231446729499908511a4ad1ec8ca659a4ad2147e26c5) (br 153 (k 7 13 0x4fd0f47d290a732c671dc9e3792b87ddc3c89c8de932ad9a5f11e0ee21cad4e13a47a9c97629564acab6685091ea71bd72314b95d843e623e942a73148f64a1c4ad8a5d8c54bd925c9672b73f2b78b4d52127e90cdc8ca7244cad4eaf089c78eebd8912b4c9b3aba51d1d90853a3c6f2be5713) (k 8 21 0x8f3044da26c5274bb16e5c8ad99695e7c4b09691e2d776692b47c4b59e5e3c9464fd3548cc5b3f67252ada2b2b43a2612b65d8362adea8a2a874f44d68a95947aba1ecd28ab4a1e7913d4391e4693321192bb93656972a32569e8ef13b58b390ead9154f51917737b5cfd2127a90a261b531225153896be19152b8b4daeb72bdf8b3cd5212ee5190eadcfcba8aecdab72b13f4ad823351356827479476bd885dd4db348d8b5dc4b28c9497648eb68744c3ab063048523d3d2ed0e23cad28d1a408c52ed336bd18bfcfd5b33e8ad9d130972b0669450e3147d3a8c5409324fd3544c9ecad936bcaa9c51557484a35395a14643a9d152ed9227a8c91e50a62a892b4863ea76697521d735d)))) (k 6 9 0xa513a3e93230922c513791a7eb511f9f8ea4ea46cd1722ba4ec7c4ea3b5121f3d4cd4e1947d145332d58ac1)))))
(br 138
(br 104 (br 148 (k 7 13 0x12f254cd28c64a3a4fa9c771928ee2c835cc8f2de147674fa4e59d5b165794c67e97b2c4bcc225ebba8f5b59d6dca92fa988f32c996686b2853123c98d4d2a4c5472ce4e97aafd2ed32b0bed1d2d4e456d2fa6afa5eb26ce19367bd8af4bcb4d7e563169313) (k 8 17 0x18151527a6893d355d3a91f4dd139d830a4f4d5f52da3b245492b554634ed1364c744bd92be947a6b324dd559da3abd1465a92b2d55528433a64aab22752469da8abda692f14a89aee5ad344d4eca396a4ec67a69749db2a91945a6af44c9522a8ba5a98b2d648c532d3744e3b390c92f6e22ceb6d34bda38b8aa7479c97191da425ea9a468edc6736128eb3aa6aa847ace629691952d4c8c52d52d52aab47a695b26ebd9184f52b475748989544d3f9dd344a98b2d0d64aa97236489daa2adcf495a6f4b44d79226c55563b492761719dcf57d0c59daf52d6489ba8c9b91f4b29d2f25ecb29697cac9fcf63b31)) (br 96 (k 7 13 0x23d4b4aaf32b11e32d13b3aaa4955abd28aa5aa489b1ca28b5334a311f32d46a99f93f5e889ced49534c94758e2f4a931ca7a98bd95ce451efaa98bd31d1f0bd8f996adcfc4cd7a55caeb22553bb28a28ff4731e9a196b3a7ebd4ac61b1e5e4fcbd91c64638c35e85daf4a931c4fd7a5498ecb4dca79d93729cb5aee5aebe99cae3b31) (k 8 15 0x264a531c1078140871b0a6209997a475d227330f325226c327542bd098a7d494c8ea2857acd08718699c4ca35e9312f59a13eaf84f9766707e56b502dcbeb551c6f2be56c316a11a4cad656262b565cfcc72261e487539864cb1432e6661af652a92524a5424751f4bd2d98844e52a1545390cb9da3b314f89f27731a489b1315251d4a52b2b4087547c8f84a51ea747d6a71146948a351632408538ea62ab5894e69238d444ad9a5d98a4fccb4ae3a1973f316762d453a8cc597cc461aa6ae88f11f51cfd4ea1548bb0a398ae22554230d74544c28f94298c944753798ccc4488947889989024a8cb5dad57a4e5494a5514c428c7f5692a2a51d4a51924d4298b0c47986989bc569294654298ccc4a8894d89b2566249ad58ec9)))
(br 137 (br 148 (k 8 14 0x1864c96a4749f68a74a4a6ac524a4e547689712a35551e924b58f24f3951e6a2db514e6562e2bdb449ccd4a8a732b2732118a5aaa6d21a299cb56d5f45b52d5eda29aa569095369c286894e9f57c6897a90c7d6fbba2457ef6abace346924f9495e8b8aaaa2d7d479a98e57e56484bd3452b1864c97a51da31f1a28fa7cbd93f6fbb8d113d275a2908c563c7c9f1a24aaf64fabc2b7675eda24fdbed2971254493927c97a72c96889cb458a18ad12bf334966a26661aa424450ce6ce3baf68eb449f538d11224e4a968a245aa727f2be57ab29792ea7958d10c968cb4a933581586934d) (br 143 (k 7 15 0xc118e1863ea4ac7164549dc53ae2810a199a4a9f07d30d424eaf5833527213f712fab4d1d0f0bd61e6687ad22158b390c55a49f9c8ce87d666ad11a21025ecd4d14494ec90c327ca79a864a73352734d68cb45c887985a3a94a3b0577acafab89895f5593057a17252ddc54a722a5b91e4b9665393a8c3408d12557ac11395c98a5753960da66b21) (k 8 16 0xd151539494609955c9a290abf350b952ad2add949aaca4d4a52f4c78c9a290cec5298268cbc2858268a5625d814e6431d0a392a4fab652b04b99a8a3aa42955b9aa7d9251c4be8f19958b7aee0f68ec156c09f9accd8217246cd512a94ae725452d23a14a28cd68e51e726b14a4c9928ea85a2172a5147afa1ec1147afa5e42a71529589aa3d3e285795a492a5aa750ca6d25a229d5d4ae722ee4bc753526b6990cf42f4c329e6a958b56388ed24408fa61cd49a932bd64863c74296664f94f351339acac996082bd2f9c939608ba338c92355942cd4536922bf59525824cc75a229b2b14e09f29583954ee6661cd4c0942a8af42ae6a9da9a5eb1e3204cd748d4f68ea52f44c947acda42654a2a4c7b4c744e54a4e6d265cd429cea4387d2d5024cd475293251c99acb0642c5))) (br 143 (k 7 18 0x4964359464496429ca32bd2728cb242b3394f42c343546beb9acea3c86d2147556d3213372646427d4b21bb854976a1c84c90c72f5873917b196085c64264a329c9d463096399864daf67e545595553d5bd3f98cd49a85ecd6324fc586d29fcd454b0643530cd9a8c7187358ca634d0c1344c798a8a19268cd57533672324bd5c4c719b358c85754b5904094aa7608a9b0d72629a2aecd4688b9aeaf6433b) (k 8 20 0x1392a54926a8ec8417ac9254b92a5214c95abb1a24ca4256b14629764e5333145495151e42bba1a0cb4ab2a88cd2a3216293551e668f09aa3ad12a49cb049ac85194e8c94d49ac64b92a46096a92c857617a90a6466cccb562b2c6493368a4209f4ca7e8c9520a54cd1e43592a668b2490a321524f52a5293ec1214a34392552531af951b89573515267d3f4db3868d9d21cb9213449faae9d8a9cd521b3cf4918eea9a76bbbf897a773d242c513f5ee7649cccafb4e9993d4ce5e30569a9a9b67b98a4a6253632a9136c595ed1ada9c324af97a35aa2a4b048caa2953454d9985decf33b28a4b059a1a3335458a4c67a4fd4d3045e9a35b0c124e624ecf65f2b)))))))))
(br 135
(br 113
(k 0 0 0x0)
(br 136
(br 107
(k 4 5 0x18ad12ccad9769e91f2b)
(br 144 (k 7 12 0xbb0a7c59826295f5c5365a57f559771f0ac9538b66e3f6717661952ae8b8abe9b2ec599825caae3e19b1f6786299acf30467d8553a38659773f2725db3e7b4309b6797653a3e304a9334d1be89ca5f1527a4da9c6096e2b956bb2baa0a871fa989347c8fb049eb14cf639434fcbba7f3d27acf27f515ccac5ad4e51d3d6589ed4e5617665cf4a3b3e8723) (br 102 (k 7 16 0x23e8154c7314e9d136478a691e98a7ebd899b3ccc53d750b6593f13b33a194d30d338faa460942648c11ed31548cf40cd4a491e5395e989520cf305569924465324a91cc8f15281be89f13354c555b08f194ab4fb052318281a99732b1254e5354bd234c54e4795b4fc9fa630b48d338f84eccd3129c2ae630b6588aaac8f9498a8b7276b65c5a791d4c60a46b99596964d3f48cc547e86d1) (br 81 (k 7 12 0x47acc9f31c15a49d148f2ad5232d8e26b2712c42d024798e8759b04538c35490b47d8eb928627443a9ccf598b92a67e4fad41968fc9cc326d32197272bcc331885952a723cb343893a16b197258eb71f558872acadc7e86d1) (br 151 (k 7 16 0x1d4b9326b655a9d3316e8323ca98b954e66558b922b612acd995e4d93aac9154ce4f53adacc4cda2cb1724d9564ea8a6098aa996f4ccc1315a3432873509ead95ba98cb56e663168626c8f2cc4da9d0ea90b316c3159e9b2ae864cd1565b1c5b565575595443467aab8a99e6649310a9cb3cc55c89313a628ad5a9828ab3d8e4e55d5455b0a953ab69cc56a72b) (br 158 (br 53 (k 6 12 0xb713265865ad442a75395c98a2934516a9cae5925dd82b34d46c461aeade2af02608c15bcaca67539c93147cc5a28adadccb8ab4407e3a90f2b28e9b4796e26ca9cacaba1996c7) (br 67 (k 6 12 0xb3ada7e5391f235cc2cebbc2c5b2ad1e33ab73313a5d8fe2ac935cc85d4ca74cd1e152b931ca65f485d4cce2b2549a2b95f553abcac95a6a2ad8e28a60aed66275a343) (k 8 16 0x1535998e959b49598e5096a5ca0431d92274c75cd7460865a64c98a9539cb4460abb350bb29d5232ca1475324d465cacc72cd8223ca4d14c76489d305390753794e61aa44e87e67b1d721153a9568f123bf94c0b99c47a4641ab64d9ec98a2aa3a4695b2d5750da27910236863b2463ae6ba4553968a6a2a47d224a728453996b7a8a63966c118ec92725498eb915b32c3995e7518d3e2bcc14c98655b44f2250b9368b94088918eb9ae864c54a9ce5a29a88925663b245294e61b042056663ae4264c9514b5aeb029ca2ad13c8cc28a60b24892e4da408b9326ba2a6b7ce4b932460a64ab68a6a18ec928436b0429d66b90b5304c9236be3053255b44f241246ad9062c72b2729ad4d3348d1e3173356c9fc8c63cad962ac7331ea3d8c5f1a2c3a196e4f))) (k 7 13 0x2462f99e1ae175722a9b12385982b30b92ba54b1e569194c5451595a3cae8a642cab2a6aeaa32b4790b5ecab59ccc919367b16d4ad8a4e8b367d0c54d6660843982b3a482b4996090f5318256df6562923690ec163844ad56d1127d47453a34ad275522249d23a9fa728fb1d4908d2b49da898254c899ccac2cea244a04539121c93aa95c84e9135f30c5393aab2641ac832ce164cd5b53a1da359)))))))
(br 104
(br 161 (k 8 17 0x57647411235f535a0da53f56539282476724d6d29fccc8eaa6a0a66aca935b141576b69fad247667512d2aca722cd6999d1c214d760ab69f8144cda0cb5352829ac855135d1243486a8b3935d6127a6bd45212687726cc2a468f35cae1133917b2135cc23053f0ab9a992919394853289359391fc95335510c19a932a0c84d73a82acbd3b88e59b0426e4a8f09f2048d9d8494cd7a56c7755a8c8ea5a90a653b1f0e23352135d3242852d0490c753535d82c5) (br 101 (k 8 17 0x1694e48ea73774fc4c676b4921475733263691252ad313a3a7ea713a47a8a29c4754e30d846b1d5254e67a44c8c4e54553cac435452aca0a3a9d9ed6c4851d5a62625f3b2ef139ed444ec75266c2a28cd558bd0c1295564bd395e9514e6773516f336829acb51d4eccc3996e5589ccec9ccbd234342ad12a489d4ca73415283fa5eab1cd450a29d4357a24699d857d272c78e945435931513b53ca7aae9ddc53f0969dd649fe0d675183fa3ca789639a4e6b175a4a567d15663cc52a4745065a9aa3a8ad844552d59e92ac915a8c94b098f399e9412f44e52b55cc59b0b) (br 151 (k 7 14 0x2b713149ad82bc9b53d6e46b99495cd319d89aa9e5633a86d6c9ca932389cf45aece47539ad84b6cec124a9ca3b5b89ccc18f41585514c45fd9729d464ca6eb64e49cac290d4d33b3863d057b13959563516830d5742f6b3a668254a3b61145b8acf51898a8a72d58b7436b6bd152c995c5429d028e94a033acca7b0aa681274898fe53aad32429670a953aa28acad1ec518ad7) (br 146 (k 8 14 0x11348c91a3c476b6b4a7e958959133919ac0d06473d060a753f9aa468ea633329e9ca8e4d6a62a69b5ee828e83362741476b64c55399981514cd56c99ce53191c7c9689914a34a3a4ca1eb22631f56c8329d2b4a84ed3d6724e25c7ca751893ab242b055d4e42ad5da7a4e2dd5795acf5b273239e8a0a3e994d4bd4c59b0b13a13b494e455ad6ada168987f33a646927ac29d68228f534cd2b2932342d7a282bea3c65216c7515931523ed7) (br 156 (k 8 20 0x123294242b326e4664ab29926a8e8b95297a2aca0ab3452e5325312d2a49d8a8a29fa62529121456293b1322b4f42c5ecad82454c542c9b1fdac56e8ea8a7a85d5c8ea46a3a7a999238f96154cc78599c8a8a29f94a449592f45cc75827101c973134e85ca763e27cfe4485989f8fa747f2253221cc7336167b102528cba7553455314ca144d4ea9ea3a21d215290b47d7a505154c4acc8490c75328f22691a3a22699d04bd325232469fa671d8a8fe23b155397760d5f1354e9125c94f3b13f226772311349eb6c1a769aaae3e2475b54cab9e84e89ad3cd6b31fca9a9ea71729a94f1f85a8c8988999b3b1599d99b5b48d2b8f89da571fa891d9e9415ad6551c89a4266cec47c8d534ae2a54ca333616b7) (k 7 17 0x89a7ea9cf49699a8e9af0b12b35e7a243414d51d35d8a4d541474d785866a7abea925f45d22a62a965b415444fe8331066d065b59484b88b940872484a22e8d247d1352cd4a4a26c1ab290c74d7b08cd1ae850a4cb531a0ab290a3a6bd86ea5844d65a6693a8ea9c42d57a7a3d2b35ed6c1))))))
(br 100
(br 152 (k 7 17 0x18abd14eb3216a1cd44e5579e99ab3afaa6a829789e99f2f18a97d050b95895cbd3351d0b9f92fa488fcad4342e6b4515d4e5594f52f334a9408ae50d25398c15a5515166b61196a6a720a99eacacb2b58a0791767a29b3d4aacacb5d8b5286a3679592b623cb795cbc4e49cd255d9db2d418ac3428cc1679258a92b23c9b4988fc95394ae16c7) (br 140 (k 7 14 0x14e9f98e86cecc30936392d454598fb0b4a896a554d35a3a86dd46088592a8624b0b51d9c969821499dd362a22a9554d6429c8f60a724d6ce29d468705ca6b334354e95859a565ed4ca0c3459b1e2a10a2855b53584b94358a2452b454c167cbc47a8a5c9456299e8a915958cf63c4c3992b2f4958d64dc7d154797225ecf4561acd) (br 156 (k 8 16 0x9d98132d2599a8685d2453aa24ee3e62a17350b323e462de5656d3b9795b32a59a9f49124579694f50e6a42d27928336e23fa64b74bce753066dc45ba84c195a92a0865ccd5f217490cb99abea4e34a4d94c59a85edc5475654192d142271da4867c4d594bccd9a8a0ab2814d5259fd8446a82204315265a8ea6a28c913357ab9276267674ed3f25f534ac6b8a826e26ad4bc9dad6a3142c16788f26d264f4a385b1c97a9a29d4f50a822b6a1d055f4ac566bf3b4763e113a0942b0ab4cb6297613649d05612846688b5aa2aa316a66a2a7b6792b44d5b4767b0d) (br 168 (k 6 9 0x2b4bd31cac9439589342d8f2d4fc53626aea7e47ea715474aba4b352ba4be5a5752da3a764f52f4966a4bc6798b138ea2b49) (br 172 (k 6 11 0xcf42d3d4548aa4b710a742d1547a8a2a58ec121a4371ab292d9ed8432ca3a7b2f4965ab29434b52f4959a5848ea5ac760a8a226adcbd534962b41) (br 176 (k 6 14 0x62cb53f31c44d2f3165aaea7a5959b3547427b5d5156a489764bd9b0d02bacb9198b436b6a9a773d25a92ccd4e15ab533491264c1678b730576594609533d5d61626b2f4f58b49) (k 8 18 0x4353d4d51d4ae5e658c54351da19955350d4753548e04266a742d154793d49515a28cf42cb363b04a490b9a8314bb59a6b43535254545722a5b9cea64d51525725a284888744d2f4f4c559cb51d4d4bd5c860b3c92c7cada76b5a6689a5f1542d8e0cd2d4c556d0d4506696aad1c59e62cbc9eb2ca29769ed34a695b59e5f1586d049ea8ac68bd66aba2a6811245723c52566aedbc598b3488b3408e2b928285b1e5a28ac14949699a60a4b419a94128a31e832532d2f8a88a9c42de5ea19964555da6d061b71125b895315c2544159a6ab924a9eb1c65c345e91e4f82b59e5dd0e1acd26a335712f64b451256399686c5682152a751d1f42c2b59e49a16c74758369)))))))
(br 92
(br 144 (k 7 12 0x4ec9b2ac539666589daa653acd32bb0b5658b5608bd4cb1430481a1a4a2a47f24cbb29e3a4966a264a32dd394957b3d11359d2b29d8205ed1d334328f134ad359289929e5ea8b3c50d6e4ecab51941295824e66a0c12dd8653cd6c20bba192735265591365597741136a3c4e4b1f) (br 140 (k 7 18 0x29c1458248942176c133742b88515c55259a1a3057129a8698aaea854a34cd436982548a9434b34e9135921a21a9d2ba6d2544e95a4ab054b410c547d0b33e6a51539306828119e574bb4e497aa67e42e9219f1319f2f9aa1b1d19e4be6633e4a61af48f8a29b45d474a0a3a9d5997a99) (k 8 18 0x50d4d1266190e678b69b52d52cd4958b751e924aa6a18b2d26b3d40acc56836cad3f274cd4c94b252a2baa7f1d0c349ca89866a23e67a964a8eb1ca9aba9f8a5116825269a33cc522651a7b490b9acf333f8e84d9965994e2cc4ca323a9691231d3a5691b5918653cbccd9a844d2f4f58ea526a8d26656146ac99b3529aa4a642b67e9ac74ee31c4b49a4695a66cd442e929aa7f1d408a509d998c22048d5388728d873526a183999fc755251d4142c54666a0942928b730987350912a73233edf1d5e8ad97b4112750e275116e2ad463c99b1f314bb1438ecf61b39)))
(br 96 (br 144 (k 7 14 0x17d3e99b152eccf47cbb915205574e6a63356d4b68a22a5de8d77be93d4b58f4127a29d3ac68cb29efa14e9d1b6b296a9429c53c7d5247ccf938ab5d91f5b6724e4ba2ed51348bb49d3952cd42a715a38ea2b8fe50ca2ce63e13a9ad0d6b4ad2354c572ad7620d6747d1367af44ed73b0961505665862633d51a191350cae276cb53d1350d1e50d5644c9d9271533d8f1d23e2eea2d7) (br 152 (k 6 12 0x474a5514204a535d1e23cca29556a2cd447af4a1a5e4bcbd205414d68a6bb172b0d72b259a829a9af61408af3f28636a5a9e8cf8e8a2a066aa685590e93314cf528cf1464aa4b1f23ccb42d7ac7) (br 140 (k 8 15 0x14d47454cfa438ada08eaa6a3ab313a55a8a2cd43a9a3e4bd1347ecebd1022f6b22cea7ccd3b50d0e47ccf287332a5395193333e5e2acbd1745717a8f668bd13a5593b32cab4094aa7224185699994ac5156cf89cd44bd325e8618debd264a54e94d4d4ca4549ca5f534093526aa0ecc5497a8fdfcacaea97d955620732283252eb43c589dd6541204ac99a89cd68b2b23e50d1f17a9adf53a2a4b3276ac903355054db09592753515c81a2cfc9ca5e618cb18648ab56da092f23c4ec4d1f32d4a44d2f25f3f5263a14265a751f42c8fb3d7ac7) (br 164 (k 7 13 0xa2e356d4b6265b52d9799b3526456af42cd325297a4d53d2f58f4d22644d6162a8697c74ba99a2f57721735b7892cd515a988a9768eacca50cd3a8859d65a52cd6c22b89599b2d664a9e051d167154089a9329f4544e976bd24e8aacd5624e92a3b815d52d0c5898a52f4891a59659c558f41) (br 168 (k 7 13 0xd71155e915409ae8911d639ae4d585428ab5f5455dade8ad644aa4eb7869224ab15d776925aa697a8e899a3ea3c4d674be6a25b354776a4953535ea60a75accf30d25899ae85cd553b7889a5a97cd45de271d35ec339) (br 172 (k 7 13 0x3ca4a449328e9ae51f268526a496a76f17a6bb3496aea55a8a2baec2f6a647e7f1514aa69455bd535e953336822a4995c65a31e4a13ac6912b299e85a042cd2f32d3a5d9455bd9ebd9a8c75bcbb33d0b635654fe3a2f5af39) (k 8 19 0xbb18ea9a8b35454d70cd44e6a9ea5a8e9af6915a8aad2c485eb3a6d4f48525eabe255310a5ea3c55e7a4a94689da4693352d9a9271859933575455026ba24929ae11f2535e564a97a274d754c579fa644097a2df6d14e62a8e4ea8ab5d3d6955626516ce5565e6b9652f53535ea6504bd294d71ae8126a4c94a30d892cccb5e9ae9d1134be6a5297aab958a9d054d2a695a4a65af45551f5154d14d99b14cf51e264ae5f354758e35c85a86a9b1e7f390474d2529af3523ac74fc95b4847956b34c8c7063cb682812cca904cd474e94e2059ead5b52d89a5e2059b352645054733e271d35e7361))))))) (k 8 17 0x2945bc748aac29ea3a992629789d256bb5b897c54cf13b9cc7d462048f4caf42dd7644a3e26d4e28e97c54751964daed1f5eaa408933d7a40956b0a66729a9414d64a4ad43978a747cbd4d552cd0bd5051d4c8528ab44d331d116ae932bd4d596c535c9594e15ac727e265490a4aca4a7e95cbd324ad3f2263caa59622699438a0b1a96a66422172522a48a163f96b565434ea8c899155192536922ad2dc13b45a729ab2e4243a5e518bb314fa28c874be6661aa485895a4aa6c5539244a9a98398cacf42c4d92abb226c5a282ed224551f90acc97a42cb4ea657a0ba2ac8f4acac33e824aa3f2108f27532bd1d50d0da3d93a5eaa490a6250cd59b19)))))))
(br 147
(br 109
(k 0 0 0x0)
(br 107
(k 6 16 0x47c65a3ec513a479534fca293a92afb2b4c92b4fcf244834da489a889aa570b4767247cc58c91f14a5ab1642c14a42d4991b5216299a2ed831121a446524a5263049949529859113058ad1)
(br 113
(k 8 15 0x2644792660c8490adc2dec626d9224b5b50533a3cbc0eb635e9824b4bd64a8c4d52160aae5152128ec129450656b5256b928ac99283bd6cab4ae72116ab97c4c60899d6cab4ee5ea8a5b1d23a5d8c72d45d95264850cacc92ed6ab7a68b532546133ad91e9da96c90b33155b2ae9f1d9793b2ec5dad42cd82a0b264b1511559976256458f64ad1d4e55651a3c6791ea125eb36092f22caf2655225e678df33242a2c9460a42a2a657219e31e2697a43332faa6d058b110a32dd9229aa1a55131928eac72f25f392264aa3aa35a84bd135aade9f0d)
(br 134
(br 104 (k 7 12 0x14f50c8592926a44a53394e94349a2a4549397a8c5aa729099a28d133363e28c8f2b655a97294e82f892458ea669c48fa158a4dd132bb4b3361711156258d64985f1dc8f272a6a6a88a263e44d4b106a333466a3a6b19a7511166946938592f8aadc152abcd51da8a7248c4ba46939489f93e2ad1f3d3351385a2acb) (k 8 17 0x4bc6494254a32cd4842424495311466d62273908742d8a49a3e94976a94b5156486599262a168f99f114d529668bb33d15465215ea2c4a552252a95ea425354315b39272a1a8d2f6488c992ad2158b4f0568aa989024497a32d8a5dca55219679524a8ca44e98b1321c8fc8450d1394cbccd0c5274d2274f24dd12227522249d2ef1256c9caaaa6cdd1320652a11264fa168f91d5349895b9532a81629215daa6224e4a692f9cdc5692e25c5915a55a196819ca9b292522b59e629776108f65a3e8596e91136535262b58a679768aa173110e5190b33e2633e5e66c4592b512954c89cd5214767252d2b5ad5348e86a6a5e247290cb94a04a50714e50248b24a8a3a1ae9a5e692524f2a2a2624c9d51a5e5f59a274bb22666b3ed633c9d19abbaec448899651c856ab9))
(br 133
(br 136 (k 8 16 0x8fb445c81e689063e953832eb5b0672a6b6b311e4fb2c9ca8e10ac6aac6096a45cdcb9958b95255219ecdd24816645f66692dbc60e14a963949496e231cb3324a28cf609925cccc5693b414966a274c12d5a231d7d18ea4dbc4cc9d63a934515295ad463ac2d1aec4c298d61494d566cfb98af99eb3ad9534fcd12baa98f935152c75c55d346274b0a1b4a729499232e7e2749cb14cb9597232d1347d524e45ccac5a9471f2471332da2cd) (br 148 (k 6 11 0x2d459b453554c4fd9a34535899494feeacb0cb9fa9253e6a5551d68d3464a4647c5a9a35b2cccb0a3c1d3c65cf67e336a629f13064aeea332cd189cce6b39) (br 152 (k 7 13 0x32d61494224b51a57a4ad4ac10cd65a4b69060d36eaa5d2460a7a52ce49fa562ad2b11e55a245595e93315a299089164995a53517a9a9a4a56094b3364a2464094b8329b3d9ca844c8d26298252a6a5eaa4479662929ad2ca4dd4cd928934f4cd9c84fe8b3d28d96c9) (br 156 (k 7 10 0xa344ccd1726899b4d227410b751d8251d7228c7925713335924f5135292b54e832526ec8893689379fa920b3b0a6f4926f3f9ec743163e659335a4a0a5ac71163e97b452c263a8a62b24a7a6664aa433cab2f666a08bd92ae448c67304cbb78af4cd49b0b462735) (k 8 16 0x4b4c515d96a6b571354accb4789532cfa52c56a5a67c4d3d28d672526a8a91d1618faf3354b6d225b61664584cb9eaea57ccf89e2c9ade4a5b16922af35205123352d474a599a2dcad2ce564b515a48cd9ac949b96696a27573144d6269eb2d924541666598ac1b09569bd248a99aa5a5b534fc92a7a8ecad322564f52555e6a297693263a44e2ac150849582ab997354fc27a66b064aa6cac4965a44d3d495350ed6f60accbd5cd0452e6a1ae7a9692b8e9154b68244d3d0ae99a9b3547596192a099aa5cd49ea971dab9534ac95ae4a8c742f5737122a991418ab244d6e2a993d44ccd95992aeda64a50458d719aa5a8eb055713d44e6a8aa3acb2e2aec96c214f9ea6e95a9689b05750b7899469e93d6352d5763a9ad349689ae2d799ea26cb053f173d47857c83c5cf656a5a26193134f54b59c9692d1)))))
(br 137
(br 103 (k 7 12 0x2b7193054b05e99213b115cd6c88a4b4b5993f49232888c10d74b26caba4b1c18eb92ae722e4c788933948358a155b1da325455a7d833533651850d7b474d64a2cc6331c9f5b44eb14cd8886b18eab52d83210c18c92516357ea32da08bd909419a93753d5118ea2cd67213eab13ea8cdcb90a20cd1e1db1c3eacc2bab9599354f99e232b) (br 98 (k 8 16 0x111264c1adb16a5acc52d1ea7a5e8b16a4454d3374799a9ea0a7c9488b8898f53d2fa0b1c8aa82bd09d2d4cd26622979114292d60b4451463922b4a8ac12e67251c6b156dbb461568f47d3e5997252d8f3388822d9733949494bd39284b92f4c9a08558ab4fb05a3350bd5052f31e3231d820b5b1c372456951583399a89ccd49968d74cd86d2649d1f4999a38d3362219f99a7d4f47d7157c599164453e6394b4748c9ccd58222aa38869f65c844652165935608c14f6ae266adcd67214d1bf1eaf95f3315c5598f4756e232b) (k 8 15 0x4e4cb4bd110d15a9523459a56ea288d249ca232115a5b9a265a23350895257a6894948525a09922d2a2c64d129341a692191a5217b19264a92d4d197c544443053368a8229ab6b06220d14ceb6c75bd2926e733518b5f6229cd74a39365b6225c5479299b9cc85131f12d4d68248d3590a72177c795eb7abf112f413f3960a92306225c9a3350c13466a8c95b88cbc909a23e89ca6b85478de57abe1a3855265e4be874199828da3112f4c5936a5d04889a22ae73358f8bd1a290a4a96d0456c8c132bd8c95b2f8a8b92d511196979462d2a2dc622d12229c96e27d97211a288cd6529d)))
(br 140 (k 7 11 0x63d35256497aa311f26c4c952cb5c57a4a67e534c995b345e899304cd5064a246a9d9571b0c841975351953998c94ed8e9f8ab4ec9b5fccb90cbc8fa52678aeacd3f31e5e9585f556a9a6e5ccacaeaa59b11) (br 136 (br 151 (k 7 12 0x34452d1ed7956c720ca39154c525a5a6651d334a68617dbb6bd9755accd5adea395394ac6999294ce862aa99c5543cbb2c5554965a877f13330539267530b93253967a8ea9d7566314cf4a67e9a85f5fda35b) (br 102 (k 7 12 0xab4dd531398f90647a564d99628495a3e9bae49b32d032113a9191f2ec9b15660b2e4232d373266a09b67976ab1229d2d231672a4cdcc995a7c98a8613ecb1569b9732b0cb95a3f5318291a2b2123f359988f32c9faa7434852b2569fc7d6a1731faeaa44f8cb4dc9bcac959966b8a89ca4e522729593e938f850b04af23eb94e8a5a3c4fa73372731f2a69bcad8ad1) (br 144 (k 7 12 0x92932b30814ea3a26539aea84cb19e474bb4fa862747d8f8a9a8b1f2ed66454bb65b044c95f99a3e4756aa90a65a851c8f67d0c5759e33e3a675986796a949b48d4750254ae45595e49abe2669fcacaacde2a4ad43a38b32755d8f84e8db8d26f6d94b44358cb1f59b132a9129aab1a99d0d3a13b332925ca734113a4fb44991a28db68a8a674317263cac67a8299cde3ac5) (k 8 16 0x62d5b31cb350d3333c4a537ad9a2638c958ea655a671f1564ce6ea98b95152926aadafe65a3e156b99588f2bcb9a8ea66712247d82629927d19348d5dc7982bf8b9585299f8ab5de5743599375fc55a6f2b32d1f0c1679e44da5665a4c23cb755e56bf99651e6c5a531aea56bf8cf47d299fd0d8e24d5b15f334a4304ea57d8f4fd1f2e656524b98e9ac8fa8a4e8af2d51d3262a79192a3689514552957caf1563da3c32d262b5124fcaf5d93a7908924c9d3c93c23d2644a8d534b1661768ead4b9325523258e275a21273f13f95ab75f2bccf438d88fab3192c7344822566719ec919f1d27895d753f192c70f24ea3a64b44ba33c4ff62314fab31228eb1c2bcce4ea3ad1359290b34fa3a64c5447a4ca9a971f33d4775)))) (k 8 16 0x34497d753f20682892856129632cb32677552ea647d37ae8cd5d52f52cb59fa6451d25a0da4a998a63a669b91d315a24ccc70b79e8c166946d1a68d192d248e94d47692a919651a4a9793f54d5d2969eb2ca9a972518ea7cbe824ed4111eaaa7a6698b4da4b249594160ea6266b4d06c253c64d6e5f3114954e6e8f84fd1d3b0c53055227d3f4cc748eb44a7a7f416594728ec1344a3dc4a9a9668a8f419292523a54d3e5f210bb5a9a23c94b177214c8d119acb52d3fa6854d96b6d555b15ba9a961674b90d3e5f29)))))))))
(br 133
(br 138
(br 136 (k 8 17 0xc12dd5251a9cc9152ad152c51ac2a66e8323c28d52cb18b14e5b94c3b17c7720e6e21c83bf883b98a71ac83ad89fcf4a365b442a67a518a965b1c21c4a6628ed6c63a477f9fae62679f1299faa699e2c87b393d52cafa3acc1f4a66591e1395a96e52932d1272a12a49baa6be98ec127214c6723ccb4395323cd6c53267a284c131ca92b49fa8ec5accac15b9fa9d521a3375cd062a49f6585495a6899659196431024edde56cd) (br 100 (k 7 12 0x1a2a8a8275282bd137398ae47a648694f28a63d6c63a6668cde964cd375150d31e7a2bc2150625caf47d3c4a67ebfa9ccb14b2169e57cdd4643454692869a33729250a1b6f51e2614e50c353f0c1bb9432b66ce43051e508c1a2a52254b3304a19593d195374a5a24f494e8ca7ab689a6f4b5e8609429528c51a969ecdd5b12b2b09fb3c4d8f25) (br 140 (k 6 13 0x12b2a50d1135694631ca39291364672668a344d9632d52bd196c52c22a4b328e9acab12b292b28ca924a99b1d4a31cb3a08264cd95a8a51d34a92cd413a9414e50232cb3167670c7a6a83133357ac1) (k 8 18 0x91a769bb12999412d4b39caf4a6851d35610d2c1496924ac95a4b495e9474cd2d0a4af68f25a09232dca32e6a394dc4a82a59cb4444ad24e4c1b2ae2ac9252d2acd8683310b79c85069ab08b298d24a4ce5822929fa56c13cc748d0a52f5461235ea3b495644fe3aa0ce5828119628f412ed4d4749fce566197412d45acc57a9585994e5b956cb141a6891a6741195a54b6c2c1133a3a572529ea3aa695a7e5566f391964767292cc5a2992b24fd2b9c831d3f8ea6695ce49ca9b2524a40a3b516884cab28ea72c149662a12c22f52b4fcc79c828d35391d45869a8ea629968aa45551d6898a12b35ae6d1a68cd5444999644d6e91b4672344b72b5422bf2b4e64b29))))
(br 156
(br 150 (k 8 20 0x9d95eb35199a9ecfd775bc66a7b570b357b2e21efe3bb66b1aeeb7977abd2ca599b2351c56ebe6683a90d555199daeea31accd4f67e91a8ecb062b455d8ea4a94868b252986cdc4c952609574fca6cdd9a304cd2b337c893f29aa0b36ea1a2a8a6260d65719ecac669479e8b52b69aa8d3dbb886b3429f46ad906a3b1c7c436ae56cc148d2b18337c792b4dc566af0d4d6fe23eee3449bd250d4d6de678b1a05371a2a0c3486a6f5d0c1a09a2aeaeeb1adf358fc4c94a6a47d13a095a62b6cd7) (k 8 16 0xb7d5d5f26a6d89ad654b334db94a628ca3b4f06dca5314651da7a9c4d54d47529a7b2c9ea9653d5d6886b2335d32d8e535316d91953e9337165505698ca4a8884fa8ebc9671153d25a489bd75a2525b62d2a69b659996b5dbcb7e3c14aa32e7a732eee5bd452e58211e51a7cb92cd9e5569a6dd3e6b13113ab859d5caba3d8f4c55e13d36eaeafbb95510e8f10e66d5d9e0cb55d379eddc4f6aeb5abd63196b5b34dbaf94d26ea9d6575334dba7cacd7))
(br 159 (k 8 16 0x137159aea82aad5c4dd41abc753d27aa7cd5314a412baca3aa0d5e3268a7a98a537536c564cd59d378c9b658e53612529ea6a6dd34258be439b6b1a8e47466d8c4b17c876584fab4bb31cd105f60ad31d36e6e564438ac6b2bb3d26e5ca52cd36c5ae6e63a526d8fc5499a0d6a72ee6e1ad8e949b65319a6de9c9e8972ed5d4399acb95c44464db2cc6697c835fd374ac2deb92a5b65699a5ad356e14ead89559ccd95967191372ce336134495d04a0c7d31608b8a6f2926719504345374ce52aea829893357633610acac666cad0da084a947496491d9895928ccd8cdac4ca82948b98cd35972d) (br 162 (k 7 13 0x36d4d2d64c89964a625ab04b7abecb0c9ab899a6a526dd045e59295a3298891a56c9a49b7252be574acd26c2196a3a9e91d866a6da522572936e4a4c52936e9a19ec2a62bb863c4d77648c7b19b76729a4cabf47192a4976a39b737889af33) (br 165 (k 6 9 0xdb92a236711e5bd5e67cdc888afa8f11bba9b131494d4d14764a6dd3cd70d75652911d35da25cd356e31c6bb4535524346269ea6e6bd5d82137649aed111f4dd92c736e4b2d) (br 150 (br 146 (k 6 12 0x12b1923255f95d045255d6491ac714163ae4a389ea7747529320cd4ca7d2b51e825749ed045994b5164b445057151da2648c9a488fb258f311592cd826692b6489122489b258f1928264b6c525a2d7) (br 101 (k 7 13 0x2928cd5c4ed2a3f99a6bd1c98ad7371414c95298a528c90d4a592265492a53132519bf864d75335ae6e35e8e9f29a2828cced3348eae4a66ea39af6f23a4c8c74ad0da08b0d2592436624cd37536535f) (k 8 21 0x131504db35c28c6b3351335d29689721aea4b455d2266bd043466e6bca6ae8c84caead1274ad6d98f06dcae8e41ab648e26cfabd7f5bcd7b586babad12a4ad3346ba6f57b0adc8990e9e889a9a53d9d1f4dd4628cf66b91f5dd4763d371af6f5b941464a0dbd33dd8b09ae8f266d28c747d2e66a8cb7d888c99298cdd6f2f71f35f4e23ea3d04c926e95cc4aea6719ce89da26b34d48ea8ed123f2b35f262276747d374acd7c48a0d6d4954d3b57d3711d98a32a09374ed468999b4d35efe23f414749895fa0a328ed34d7ba95f5bc8c9a298cdcd751ed659ca32c3130cd9596689a8e27d6f33e6660ccfb5af31926a22662d263a4cb4431e274135eaec1))) (k 8 17 0xdb0a7a46b7a9ad19aa922d2a948cb5246cd13566aa34d94899335615ac94a56c9988a95449ab3632cb1466d91359cdb629922ea549772b59c5d4cbb79774936d6a196a929cb32bc59e26539966dad4c9ae8429525dabaa4ad4db27a6db26a219e989972b246d166c44c0aba428ce498d119eb92b53a34468cac94a62a4e04a4aa76f11d51e22989935d2ecdb5a8c9445313459b250852a62659d372f8a6aad61119496ce91d4c55aa78f33f8731c899952ad1154f3f4711d23a87cf94d4f51d89cdd3e2e7572c643d9c4451eb5aae51ecf1322737b7830266cacbe25898aeee3cad0e4aec7110cd2e656aeadf1326264a772526e638a8a7b115053195c76be11f2b18d2f488d8d2bb3abf1306692b570dc9795a9d9e2b23366a4d63a5a4cdc4864cad53ba91d4d466af64b19344aeaa6a4a573112b476634da7b04d7)))))))
(br 137
(br 138
(br 109 (k 4 8 0x4dd335844cd148e98ac72ac5ea8268ce4b7) (br 113 (k 8 15 0x92996791394fa568e96e41a6425e832548f5196e204cb12cb75591d10a7520d4ec11321464b19e97975236089d916b58eac12058e2649f29d6e57a84509392aa3c9431d20d2b60a941f49e2f91e4e852ccc8b2657aa931240a1a30523525294ed3932cc7cbe3a4e450cdcce24a979ac9ca06564953eb514e5a9414dd965196e1431d505234de721415ea8ca0a949b2a44dad4c6a5637936a72de5e1828f5e54192b2452a4613655a568f97a9a2d44ca6671505216592f20c8ece42ed3582c5) (br 100 (k 8 14 0x5352f28c998c22ba2c2991e4a96c94a5e4b08b3aa6ca0ab2a6a8e97947b59ac16e76a5936cf0968da5ed9e521b51d32925398b74086d4e4bd3168a1352d1b5672529ca8d8ed1092d1467b1d338cad2515634ceb214e6798f2f48c63cde720a15451e5c66f3929e4f95eafaeab72a25096e68c945a94e564a94689667ac72f32e532b0c134541182a09a2c74a69a4dca3a3ac751672504d1276a08c12de8ec75164b49061ab653e762534f47eb3716054d344053accec62d6d4b8f94b4ee529bd06722969bca53b2834d5b853ce429eaaa8d452d6728113961ad653a84d115b63af6a68670ed595ee8a5655f96ac74197941345970d) (br 104 (k 8 14 0x51e72b089992abf655f490c8c0a39cdc57abecbc2d67218aa943455a1b3952ac251d2d48e9251549585334d13e5a68e9c85e93766a9a86ce49cd1c2dd0d9c9969f3e9254bc515616694531f5a28d715ea1b39c289f18e4cce65b4103aaa52d4bd254e4812f56e152752f5962dc5be72774bd320834096e91ce44ea7d4729133484a931662d258218b37057a75465b85bcdcfe28d8f7128e62a6f499c863ce5294ae5e2664e94f4f5fc7f2bb2f4dd971d) (k 8 15 0xa52d4b326ebd28e66c940fabd17acd9ca8c274b59cadca49511e4a15e840942a75a84b5a58a1123aaf4b5196c590aa44c9415752b26f2115a5b93a4bcb7496ba9c897a728f26e992de564e642a11324e55a5ba044ca257a2dccb2428927450a42c5548bd28541132929532166c6491a564ae9a28f594ed4d2058e0c6ada96d9eb2a3a9ac79c94d4e6922ce3a10252ab49f11296b1675097af4b38c89f4cab35d0b32ba96d9ec24cd23a6a4b49a089f2828ea8e2e31d48d555066e5668b39189284a952459ce63a29e9cc7523516b36104fa72bdac939a0c9642c1)))))
(br 144
(br 109 (k 3 4 0x2cc2cd722cd7ab7) (br 113 (k 7 13 0x8ece44ca72cb15da3a72a7c944896e5191d2459651d415646b33aa5d3e4abd07b2ad6e51a22a109f245965a93251a7257a22a90af33e2265a4ab915227c5496b39658b92a622c528e5852527a8fa7b3e13c7e27ab4d3d372f89c92e54a3efe1254bdfcfe28e992d4a74959ec1) (br 103 (k 8 14 0xb52ccbd27a3353d4097ab919b191431457a28e9cae44caf6b227ab9132bd33682272acae49f3366b250da8e98e868a72653a30ca7184912658a2e4912654a089a399d1d27c4fa6450d3a8ea456a1425a86f2d57248a050d66c44272a15a93e8c94a48850d068e922aca85255ea8c2ad424794e2d44c9224391e9c92e66ae428ab296a9d022749125c2ea3a4ea84c563925564a5264a5c752b4a851112a8d643d896638d6a5d0d7ac1) (br 98 (k 8 14 0x14727d2e59a472915d5b53d4754a91cdc91d14538c70b586ada4ca26d22448921aa9186b92654a27c8f0fc491744799c9ea65660ea8f122af0fe53a7e47111724c84cd3d5f27d662a44fa66d212948a3c9f172a3d3e46cb15750e3a9aa2229c88a469da829acdca7b1caf93f8b5167a26f7f11e9bd7c9bb3eaba7cc753c9aa224cd168e23a9aa8ebb88ecdcbe3fe3d5f19950e3aa3a6b4f9994151c752942e6733513355af6a5c463ec1) (br 143 (k 7 16 0x2cca52b25e8972ce5214b399aa8c51966c2ad361139bd833a24971fcf6cfac6359165584cce6965dc94da4b329ec2b713e29d662758e6189f5a97b62d4b2ad7266c44b8a8e272d13370b25193a3b424a8bdac858da26194e99aac8b4ec9d9177f28f2518e5e93bb0a8b399a9475549d93355a9739a08c5ae6b1aceafa6ecfa66ab1737b2beb4d2e22c1) (k 8 16 0x12ac12d4b92a425582305236696a9f2aa508fa1534b334954793f5f2c2a2d3c91abc29e224467214e8f224a4a72539fc9c8bf7f27d4f608c729f775994729d35182549731db496952d9f58c57b3f3753e473d272b4a462a432e8ed1152acae4cd53d94c2952aca9e578a1ddd699ed442e6bea782bc9f4eb44a12a4af94eb92f54a53cc72bcb92d4bd59939446ee2744ea9666ac252f329bd7cafe7c4b92b5e547a599a9b8fc9aa76a397a256a3aba9dacd3c6688f5494e9f6082c35f66b0422292a7561afa5caf3f84faad3718257e829d9399a89f2be229d44ccc446bea7844512d116ea116e2357544512a913229f3944ae49c93288ad6d211265d0c4bce511222a92d70a32cb92d46d538a713e28d5e53e3c2bc9f889979f15558eaea1d3e4653c196a72769ed127c53abc53ad457af56729))))))
(br 156
(br 150 (k 8 20 0x29a1fd699a89968dbc2ff5b2d4b960a3268b1d0d4dc2ac1838f545592de3a64a46a0dc54d6884def6d1ae8b098eb7acea1ac771534306de5caae6a192a595668d061b1f0b54948ea6ac132519638c74de5631cb913319598c986b3c6480b43d17512852a491902cd2d47f1664b99632e469d315a22dd5908d4896a62b245a961bcb2aa91925b996d10b564b3e1a53cc52e45cb0cdba9e8f98a65b466b290d143467b265e5c561246d194cf429eb9948a7ae6829a9414d5a2db) (br 113 (k 6 13 0x4c93aab2ce6789ea3ccfa7853a2caed9e5ec1182cb1954ed4a4fb1c17d82a92bc4e8a53eb1a51e3aa6ad45ed676255dac94f2594f3786112d3d28d4a33e8ebd2aa6289f28d7a3163a4be7ac9) (br 109 (k 4 5 0x972ccb4966b915e2cd414cb444793abd) (br 149 (k 6 10 0x4a413a8f1fe2294cdc5ad8ea2a525654d4a66e33b3caf1374a71f570bba3ccb9a8aaca537aca9b4f) (br 164 (k 6 13 0xc19baeeb799e614cf56e5f112f45bed6cdac3474ed2513b2f44f98ecf298b92a468972d6a747d2f50e634bdd2cd44de234d) (k 8 15 0x4dd7254c74595414e94767c6433c4099ec9948a0ced47326322accb52e22182b0a8232ccf9b9531d0cfa0a8f1917267a3f11aeb1c5d71a60eda1ed9a2da66aeb6925f5b5de524a54792937314b7a8aa6c4525aeb44a394315b94a8b67c795bc3999bb98f1475b29a59996b5a8747b78b913a5398a2e4d158597772945ca33a105ca8cad4e94e62d6c68d369e18a88d6c62acca76854d978c758423d42b90a751b4455a9b118f810b2544566b927663b24cd1929f15a51af59e274b7d9c47b56a29726fc872853b4f09d5169e5f32a5597aa6cbcb3a5e7f13a5ca24b596fb3a9e5365ea729a2f451a5e61f56a134fdb143cb1125394d56169a1a5eab1ef3611e3d946a16fca294e764ec3daf6f71f13a5bd56a294e2ad8e284c75eb3d8335))))))
(br 162 (k 8 19 0x9aa1a959a2435718fd040c767b265e9ad24648c92d291dc5a225ed153e923466b292531914da7a825bb6c8891aa697a9486956f88ab29496153d6b8ccd432cc19ab44274cf88a335d2cea7d26c609f9ac45194a549cd92f276a6a533529ad111129ecb4be6aa4b141667b52d3b9a97a63b3d924645ae224469a5854d65a5f35182a6af460ad2a6b4488a335da3949576aa24b4d5f53d2f59b15f53d9697d1c5aa7c314c98898297d8d557194d0e3a3acf25958ae8a98facc88adeaed349729a9ad0db733) (br 165 (k 7 14 0x11f524345353263a95d04a694d574639a33759c47d1f1e344a9586be19b35526de8f9494ad9f110a3d352519b5732e56688889a2cd29aa3d466a2af7756d9b4ad55a4ca45363a94aae47454b1547326225764ae32c24f50d47cc5648c94ad354357252532548a099292c7d494f4c5688b731c504b5192c3a1952baac30d4d429d6eb1a3ad1143bba46cb1529a862b251d68d36532d) (br 168 (k 8 15 0x4ad3518e31692c92a429b1d14d44b263e152a52058ad114fa4986a08b7584cb86a6a2dd6116f4d23aa6cbccb68ca44ee5633e92526531929a5996edb1826496d88b4a5494d4944eb4a3255266c4428ec13365e88d066a25f354949aa4b47475a24d4af9971d51c9ad04b2ab28ea831918f11ae9574dcadabca3a6e9db3c2a4cd64afa5af36aa96ba3cbc94aca9aa76a3ac74fa488f2bec3ab69bc44336bf4d054967114b529496bea7d5c59d5e5359e5f525afdac1a2ab24bb35aebea7b2e560c6b3cbd5753419eba4b952c11825348d54abb117191150db733) (br 150 (k 8 17 0x4ccc758452469b0b3d3d47c434c74ae7a19e5bc34c7ad897a83494acc74de6625f0d8f8ad5058ac92c24ad929918e9593d24acf21b1f31592b918aa91714acc9a08afa57413251d9989f4cd1d3263e18ea4b058ad116e2d491648c099ec95c58e5243169244a445398f612937154864d054f30c2b592326b6282c967cbcaa88964adc64b2cc0865a9ec2a986832587431934d9a92f197631978d08929d6e9f16e0cbc9a14736956f2651262b2462c75a3292566384f967354acb7b1d9e3255d2571d0cf97a86b0cd53b9993330cc729b3594c6423c3b15d614dc8131d921534d48d722e499274a92b56edb) (br 109 (k 1 1 0x15d) (br 102 (k 7 14 0x32464b044448f2058223d929f0b9205923048f204a13262294e344d65260a7a3151f29c60d9e2218335324898caa4a6867c666b5d13525ecf8ca4a33d5b948c1ba8a0c66babd1675f5372a4b98894d9aa4a32e532b14756d49536229e91151e82928a6e365212f114952995b44e3) (k 8 17 0x38d1f12b29b4938e224ace350b14b929228e6a9eb44284ad4e9c638d8aa4865c66826889d12b2453ab92b6235d252a092934511a48d19592513d206226891132d29a0cad0a4ad4929a68a9d3d47552495c61a233e571114788c94e3aead44d430a6b1124b675842ae6a5e94155657192eab68bd3266a9ea4b4913a65a9e4754d2f4c2e3c095f47ca399e15abea7a3f81b48c0a5f350b99ac4426e5c98f8188cac88b4429f2bc0c6453702e3040c4519959a271dd50a0adc46d24aac2accd49aaccbd344a3992aa9354f525c0d245ea9a51c9753c7fb4b8c245c668acf75b785cad2accd4bd4ad3d282678ab33e6a958cf5ec64d112fa0a76a6a7b4913a5cb16b788f27d2f63855a5ec7679638fc448e8b0cd462c76aa33e8ee3ae857d2fa395f95c44c918b1d2eaaaa768ea6acf935a79112fa5f1926a8c92b2fb8d52c1))))))))))
(br 149
(br 143 (k 8 17 0x5dcb1b16bb9868f1635dd7266a974314e14e5baccc75c9522676d2ab8d4f58a253775a5a22525cb3d9a152ccae4c9a675313a9eb1d8321063adc5350e433f05cd0d4bcc856573999093d5b49fb3653390a95ea3a0bda298f3164ab213260d64ac952689824caf6420c353d7b533259931e3218a689937d03fa9c715b6962feb6d2ef25472699d4cb6906c7888a2adc85304608992ad9abaa5f192c655a5f5915663c469a4454d2433b2ca4bcbdb8971918d1a6ab3459cc54a685bb24a99caa2688cf454346fe34686978a52cd8533d1e1c4cf1115f4ee72bfb124a6ea454c36165e334c388ade4219a9ece55348d7596c3499a7ebf8c72ae2a4a67250d6e4ce22db0c144642d7) (k 8 16 0x165316a99534dd3f9e95719a5dcdd9e5fd431a2504d1bdcdc5e6e353a38c32a450e7ab5186cd27ed194853ae4a9305c711196889895d4a1a7f1132e524fccb9e89ec45794a54367c34db1c64fe42688a130494b44dba6854d8d51632c126ee34a44a5926096aa116794b44db9293d595555655353529171c38cb2de534738c5259a9097f33ef629395b19b73726e2dccb949b73f888c128a3054a1d57a8ec84bdb24d127a2b292d2d3da9a6f1127e928bda2a7ae397c5433d7119eb5ae33d9baf2d3aa626f8f4fccf948cb5ad2518158f1e67ca4538fec6996ad8c95ad592f68b2f0ce678fe57b86dbb565aec7372533f8a892c54bd7185ea9a64a8b158c9b73915338e2a90a8a50cad4561b2d))
(br 151
(br 107 (k 3 4 0x14560a6321) (br 134 (k 7 16 0x2e4a9922a5b2494d842f74badd64d114b649a3410a0b3cd164c8ce32f69d83155fb7b0ebd971536baa5862abb3b556b6c9a08c9688a594b2f56e65b2453cb732d9319192e3052e9a5e99f4164ac254ab647150e38acfc324a9adb0a18a2be53d0441dc4d131676b18af98ab1ceeb6c92a4334c564953198ace4474cb62a2a314b52225baaa9c906b32965baa668c549ca86aaaa688b3e3f21) (k 8 17 0x4843249b9d815b63ea59226ec9aa8c998ceeba4c69628f415853929e9d956cdd445aa6ea2ac29cd8c0679c992a35fee35b272adac77b1929cd9d336885eaf69994763c64bda6651662639521524dcc5515eb242775164b46a62b25657aa0a673905eab3639d8994da0c53ef6cd89cab2671d696a0d1e42324b0a6e3993b1909c952b0af6608cb99af6322f5392a593531973f1456494b5ed3f54c8ead5332a7459cb4453cea04da85afbdcdcce332bcad74f4de3b210bd29e39b063a258c1338aaa72c12bcea21d712d44daf592e391c5454da226cc3638ab0d1b1decc32f75328e305234b908236da66c867208bb6b465c96d29cb955ab76330e6659d5b4cc325465a937a295b47e66d12cea1cfcadd2499b8c65845a6ca71228eb3d4732e6e4ddc6a1c864711)))
(br 153
(br 107 (k 0 0 0x0) (br 109 (k 7 12 0xb7a3d3f9b9ac2e4c99b94c53e8cd1e5c88a5a9caaeb30af55d6f59d6d4f2ee494f64c93b30c13a42ace7661c951e23c532ccbd0bd3267661c95462f459a4735534bb8bd51d067218a5c8f6dd97c4b14647b0e224fd3548447aeeb4a42c353e871f) (k 8 20 0x29b410cba0a8e64a9a92b4413ed13259692ca459da2a3a9339161658b332e732108b2ee6e358b58d7374789f51ca3c84d15bc9bcfd964fd895b48f139c3b3a60d9d97598a993f6733ccb5bd37adc4433ccb90aae4dd6f5e9119f966ada9e9ac74346823467254d6190867b76cdab68b50cbb0c72cd461469096641decf6359671accdad976a58dc458d6cda965d956d38ab52e862eeee4b08b33d210fccd242ab56c53b197633aee484cdd38ab56d4ba197c2a69cacf4b2ad8e4d51d325a220e425db0e231f0c119690d04cd4a44788f4a596bd32490ce525919371963594f3f1536756cb318b2e55b2ad4666c7e231911d3251965aae92a7221c992e4c132622e3)))
(br 138
(br 145 (br 113 (k 5 14 0x16153d671fd768e8a94f992326eacb196b72aaa0a6f390a0b24bba7a6f2526f11) (br 101 (k 7 13 0x75326ce8f09091f614a6ceada7c2a4c94652147921345194953a15268d854d94d3c19d9f4f88fc786727d9fa78cfc84c93fcdc304a9a9a2227694b25392534f27da36f06b5766e8c919948b0a96c15b5394a52116ad12a42cd325ea5254c653b3f0a6a53674fd75649a30d) (br 167 (k 6 10 0x10a8fb2494b4427f615168213fb0a6ea2d25a22b69da8e3290b044fd5d5259250519609494a4c951da325) (k 8 18 0x27d8f33c5d9b667a773719e15b3f1fca336cbb9b73753e2c3d9b659d4fa313b94a1a6d8a74ec7b36e6e53076569b613b1d9b6b7538db2997c2f67e67a1a6d90d36c869b6b7539ac68d8b458b6359b6039aee61b450db786b3390d3fa2c63c8730c6bbdad6579ecb1b6c10e9addcee6e8f25286946192bd2a45e95321344bb36c5499a4a9b6ad1522de8f17caf68856dad3e5d9b7110bd575928898b689b7259ba6c1773f63c9f33ca399e8fb0892b44dbb786da3cb7a8cb7a99254e51128e7b2de52b30b7acc9b4e8a32dca794a1a18a4d9b65ea1a53a7caf9b85794f7fa3d6c0e661a6559535823464a24ad14fd0d20592535630b55167a5199ad12fe53a4a9bcfe220995ec94ad24a32902c93145495a4dd3f64c45b6056a8e82c936cc53345eb063228d932dc314adc75a28cd848f27f3717a68a6edb516731f)))) (br 157 (k 7 13 0x15db7a7e5be1ac917a54932629536093f434f266c64474c95b8c9a8b441925ea3cab56b6c0c930d8f3f1930d1124e94ed15181875f20d4151c34c7ac82859268c359a5b45eab2b6d150d909b7391474e57a147596682f642284b54cd654d2b34118f39608a551d39688d1282c74f4cd195594e59216e51932bd2b45eb25b725) (k 8 20 0x61c88a72a6a6c9296e5f30c2f55932419d46ba98a0ada6e1ab3d7cc56493218f4f30d825fe426dd06722fac918e4e5a24fd926dd044e6426dd664a13f435925da8b415653927e9ca82dba69415c5695656136c9b863946d1b8ce63a2724e63a51592d127eb315d204c1344d651b1c30e722a4b35dc844dd92475a2db88d2c4e4a6d9da24de7e26f11564bd90a1b632aa27e96b2519192d1554dba68acb04d113d52d8e26cc353d1ec90995e95a64b6e4a2f268883aea4b3d0b331cd192d145baf6c1ae251a9b3f1a231cd192cdc4f97631d92aad0423d9262b6e225754153c6894a5699a1b68f2dd4f649214c4c936eb3250672dc8f4cae255c468f53)))
(br 107 (k 5 9 0x56489264a9a7f314a415db0cecb0d2ca1d4d822a6c1928cd3062321) (br 136 (k 8 17 0x5fd5362cbf861a64712dd29a9aed7328ea985a98a66da58b614cf4d8d154eeed9dec34525bde7c5b94634525a1cfcbb98787147bd986cd8b94dd7f5595d30d7628f793455da9d8c6896a628c3282a3a72b52daa0b1494b36d22ed9f24b6912c9ed8c5c563c9e2cc3608b55f55d3349b98e59da59e1d4489b4a1982c50bbd9a869962ca3c967f4b28e948a36796159c9fca44d97747a1825d2c9b27d6b5389b13dbde0c2bd37471a261ca44fb3ca71ac33ef68b6ac6193653aec679769edae6e27ca1cfc9faec4fa7f474a5962a4b9305c723) (k 8 19 0x17a5cb2c47b0428cb34fc4a546af91b435ca3268851ce54a4f456a7e9c91f4b648344cda0abf435b851ca6b2324a934551466a69a89dd0ca5286b71395865252d2d5309d95668a8c6898b4b9cd0642a6819e62b24bba09524a49d315a2a4a634338d2114194a625c957688a9718b93452990b2c193415845065349a19964895298ab54d91c34a196e344ab31c36952c32cc4fc2a4853a91a4cd357252d432b65ca86612142cd536164ab40ea46ae69a4c93a5495ab715a62a52a6923314d19ace63e504c99284c987432dd398c87f4e54f09fd0d471f27223ca72ce46b713f4c57a9ac9642db))))))))))))))
  ⟩

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro c hsym hp1 hp2 h110 h127 hr hb hF
  have hs : Sym 106 238 c := by
    refine ⟨rfl, ?_⟩
    intro x hx hy
    by_cases h : x ≤ 118
    · exact (hsym x (by omega) h).symm
    · have h' := hsym (237 - x) (by omega) (by omega)
      rwa [show 237 - (237 - x) = x by omega] at h'
  obtain ⟨F, hFmem, hFq⟩ := hF
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFmem
  rcases hFmem with rfl | rfl | rfl | rfl
  ·
    refine use ([(105,true),(132,false),(110,false),(127,false)] ++ [(114,true)]) hs closedAll.1 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [hp1, hp2, h110, h127]
    · exact hFq q hq
  ·
    refine use ([(105,true),(132,false),(110,false),(127,false)] ++ [(114,false),(117,true)]) hs closedAll.2.1 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [hp1, hp2, h110, h127]
    · exact hFq q hq
  ·
    refine use ([(105,true),(132,false),(110,false),(127,false)] ++ [(114,false),(117,false),(118,false),(116,true)]) hs closedAll.2.2.1 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [hp1, hp2, h110, h127]
    · exact hFq q hq
  ·
    refine use ([(105,true),(132,false),(110,false),(127,false)] ++ [(114,false),(117,false),(118,false),(116,false),(115,true)]) hs closedAll.2.2.2 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [hp1, hp2, h110, h127]
    · exact hFq q hq

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1.H2 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2.result
