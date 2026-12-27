import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2_R1
import Mathlib

/- Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H4.R1.H3.R1.H4.R1.H2.R1.H4` (p = 109).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4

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
    ClosedState 110 238 (0x402000000000000000000000000000, 0x18000d200000000000000000000000000) ∧
    ClosedState 110 238 (0x102000000000000000000000000000, 0x180404000000000000000000000000000) :=
  ⟨
(br 102
(br 113
(k 0 0 0x0)
(br 112
(k 7 13 0x85d149d23aa5a5c4e91e47505a2a8c8eabc89a3e92a3282a42a391995cfc8ba4645e4a5149d4de428f92d8e87155451a42c58288f8cce44de428fa3a89a33332428c93a3151d255199c847949a2a9452cdc40a42a2a6f4d08f2555e51cfe4a23d3727265152409467d08f1948192a24c560c3c87a0a5392f3053a32d1d9ba3327)
(br 115
(br 132 (k 7 16 0x139504b52752123eba84a9a953cc6364c4bd9491e4e8a732cbb2d6429911b2748f5b94e5a8a75d9c4576363291e94a82a89e45a93e4791b579868116130847adcc33890290aa42bca72a4bd0735196abb20c9f8d92945d1327e0e51cc397a84479218d85192f1b2a68f275aea391b2049d2653e1068ac6d075dac41473f2254d41d419ca8e4e465d6d074f828e4e8b9ed1b41d76b9) (k 8 19 0x44d0b5053915f31123546168ba524a4bb4fe0e89ae45ca27190af31672b8af2b08c5acaa213eb7274a3284a73160e4a55210748e5b394a5722f2ac98157533312e56248c5dcfd3727f338ca2e172a6ca51989c6c9282e68258b552546e272713620d4646d3f26c97252a35b8266369f8fe51af54e2369928cb7578a3618c30c368922408a23cca5521c49115e5da66320b7aaace6bd24aca92b093331102acd04479338dc65631524625e4cac5192a62a1474325d614e52532e0b21))
(br 132
(br 140
(br 141 (k 8 16 0x4c4a726295262399ae7d23d2129a9ea2a9a8a0ad48d2093343ca2132b529642892c22ea720fb21255326911a5794a5d98429c8f8f90a4989928ca524d9643cd759976711314a8c238841144611c51279099adc38932b54863e29cb59d95e5eaa46b99627735295122d45a29445215214d4bd4793555482224d714a8f26846c54854d4fa10a839965667ab52bb55454cab109fbda66584b11961e43cbb47caf24d1a1c56ab905d26412abd5b53265d356a043854290f52afa536ea214a55d6ba19f415345dceeaa18da6ab2a0a43732ea4c90b814ee6aa1) (k 8 19 0x26258ce4a132d0713327cbb979962c6724fd0f8393941c2665ea6a0f31184a92fb5150497a0ea13994d0e72f21e93c1c98a8258ce45a1c461545412a487a665197a3eac497a8477530e2a0a421354c527a9c1d4d0bd39a632f5092444a0e509392672f32d1e570614484aa64bb388a52bcbd14a8947843b2c4796b07509070e2909428f5488f41ccb11e65a84af61050cbd39a995545562052a851547cbccb11f07b0994508579628d2853212a8ea84bd4e5462d2879e487a352f5b84f9e4415ae8e93ea110e4cad59643c8d2d49893e4a8ca5aa860eb9))
(br 130 (k 8 18 0x275465b88f11d4a46b04659f44e9666512e8781cc8f65a9aa1a7331a98995e4c114b855f4651f53a2dccb13f95a764fe3e89cc485a7687ce6c258652892625848bcc54113123e95d0529584cb4314158686b55186bc7d174ac8aa6327658af8df311293cd056121e57a356e4b4cb13387c7c2055d8fa763b9966789f5d89f59844d3e8157475578814d8454e9945855e1965a8f9551956d3ba3582b905ba2448582a51f51e3c85294e8f4c860986a32dc1a582a51f479242999495228d3913e59b2c5491ac15cb148ba5645d76418b9077bb9134bace48531a3d8443a4e8bd0c5c8b923d3e2c8c387d5d82266219269728d2715e95a4e8ba16d724e85a564ba7c4a64e85a0d96a1) (br 90 (br 92 (k 7 14 0x10b2349f08940a82988e22252b4fd0b47c85a575323e9fd8686a31619ca929aa62a89429da5a27e832f1262063e52e625084ee96afcc4a143d3238c6c23b61135319691d27d4287c1c205462256612a45a051d5792b5093610ea33a8af1bc9b42d2f4c893a56671d526cb) (k 8 16 0x98a82890e2a0a54a919683a844bc85082cb155616c30750850d556d2ca7a19761535391c49941d0f4490720e97a164fa64a0a1e894a847ea6cb21507b7a04292a31c441d2f388baa1215022052123a11d8fd85214b5aea13159614242a0539b7962652c214654b5d2b4768213254c85394d5512c45496341628a0cf52a2c24299633edb410d727cbb2a6834d4d51d508a12252b2dc32dae95a7232d3227289408c55885d93f4d4d5434b9888aa6a32e833113fa0ab2a8a629cafabaa6a24b16be028cc4712052a217315458a9913141ca962ac4ab92b49d4d4c5352bd5747d464ad964ad32a1aa854a82952cc1dd2ec296683b14476c2aa93283a861f1b)) (br 135 (k 8 18 0x584950f32927459a7e3cae4065b0d94754d512584a5555354a542253616288d4b585285355c9612c32920462a6a50ae6ea16550a52aad84b0b14b9b5b044ea52aa92a5c92926a8910a52ac294a84aaa6a50ae5834d065b2a6a08dc0b62c8ac258a8355114654d4795c9415843cae44915c651464c9cc60ca58a112815052b3912928294d5490c4d2b4d542449294cd39142b9926ab94a9fcac9493f95d5494c4c3053f2cd3ba0a4294c7d8a4d4506aa4ab0abad3c3b9131f4ad72614c15f42a8c13a92e4ad5444982254c54bd0444aaa6294a4a9726517a1125da5c9329676264a96b91e4ed8a103414aa0c4988721566529619f88160a367b1b182549624d5125552a1c4c12c58a5952d4a42566aa6a5a94d549d93b94a968da564b63b6150895a5a8ea8561a488d302c8a8465142c516150a557307) (br 80 (br 165 (k 5 9 0xb954d2918a35eae90c6c9a8f4949576092b58d962c2bc9379b58d4797a0f2d) (br 170 (k 6 9 0x4f9064da56cb18a164ca52b045da4e51a530725624e6d4cc4fd5c5d90633d8a9aa8e365254f27c8326d2b659971b4368c5492a493cd58341) (k 8 18 0x25f4f23b6141d2b08ec6d2f67a520a3b290ad72ed75a6d0483a3646dae2c897d3d1b5848d9dd764f9bc4acfe5d94693836a431b4a48123e8283081b093aa9a5225eb0cad1309a92aa34cd578d8a54091e94cc549a0a5c23b6529575b0ade9488f60d174a58a292c54d4955c84ad13b29834aa52ba8cb52d853519ec2b14a6a5f49a0e1c486c233ccb21c6baf53ba08cf4ed2912997a0f2d62b2aba84770b61655755e56d3150a4ad472ed1d2a694cb48352df435d2b165a1aa71db0b0a4769227694b1447d2b51ecabad8549a0dcc4d4a53151da48d720f1db094798894cbc6b93e8eb2cb1976c1a0da495a6a2ae95d85299790a4a5464ad9658c61d463b99e5393f2b12e53a42bb8d883aec51976a1a0f2b25e98996d751e5b5f))) (k 6 14 0x4a44c838a5c5b47897408de32cc43b94a3e90a23d3294b1447a5462aa41825b5d8b7999278f85daaecfa4e5b1245dccc620ea9ab04b757926b909727532a0a52408b741d72790979898a4a95283))))))
(br 131
(br 135 (k 8 15 0x1453fa8e5dc953d3144ee5a8a93b8eae492a768eac496a3a9d891a8f2d4e49aa8f152771d28b25a492d49d2547451e5a8ece6b2d1146339661bc792858a5b97a1aa7d17a9da92890a5a2aea42a6a27cd5929355c49baa9492a6c2a112d215992853ec56083065a488b63b97a9d9bc4d9e42285d30499829754d6c223daa6292d6050519460d1692a15c82853ec11829daa4a9af43e8b247ae496a76b707f23d424ed2e298c646d274ad4641aec27cbd2ed0621c9f5086b37b0da32905b96a61aa49b2cce244856ec32d1dd3b2f5722e499152691dcbd215222649f524a3294a930c52af45191eb9689392365caf47717a68a145cd256207f21d664792e5d95b51cfc5c94a5496a5e98623cb95d9e46aa7e938accdd292e4d59d94628c632f6b72d26e9dc6d4319) (br 138 (k 7 17 0x32e62b92a4a491223d1b16e5e9773768844da32d94868cb4bd549629702d281969965eae52998aa20795c9345ce7413196a057265912654a672aa85dcc5614a692172bd4b4cb0a72657252d24a499696ca452d45a254c146194a30d525a4bb4c9132cca35c8b4adca32c4b32e5961465da3c9ac6d292e57a2e55111e9bb44b1a4c64256623b931a487134996354b9524bd8c849e5b192f55246562b5) (br 141 (k 8 14 0x4b8991e6625489d93e5da57315ccb44dcd15cc742c532549732323a146c50a346aa24bb44a92e65b390dda732d5c952b526a5da4a9f9314dd3d4e49ca4a9ea7e9ae058f5e93529f3f26b39b993f29e9ba7b2327293a7f535649c93f4d10ebbae6accd5962b34b0992e56a58c9f57d4f51d34a5cd65a284d12c449eeea9962912aa589ab8d5fc368a75a97748b076314ea899ec6ce45aa7258aee77191423e98a475a29e9720fa62b04d113ea12e6462a7553549f1424fa5a9daee3329) (br 156 (k 7 16 0xc560848af53b5cc14b546455493a52c521691a6f256081bd61a5c8d2945d275e54911749d762ef029fad439a467909dc75175da7e48e4e8d5c82ed272d8fe2dd0a659468d14691a5da218659cdc98ae6332d) (k 8 17 0x4d49d2e5492922a4baa4b49a2923478975266e48d27545724aca92e491d26c249cb925e93a4b49accb41757596a471d20a6a8d12cc4e91e9b9aa5aa6448d83491279b93a79969492268a09f1eca151c8d1755d1317a65923535599694b95c9c2175f4dd4b2b32796aec5dc757258cc44ba0a1525cc8c41a84b6af298c1420d164bcdc6898214251b066a4dd54828aab457a5ce34524bd91a777f12f1d9385098a47497a3a31a769723a8368a0b2d0b0a76a11e65ab908325e4f375dca40a14896a4ccdc2aaaddee269dca49aae57622cbb1325497b2916a82ae4918c689986d593937354cda8e2d6c6598a32d5355c9ab2da5c649da928ea322a7194165247485ab29da8e3463b312de2ed474757216a61a84b9265aa58e6f1923aa1ca65b3f)))))
(br 130
(br 96 (br 144 (k 7 15 0x619472b53d432571f42c134652748dac943c4a2450eda30eb29dca42351e94a644c84b8de91a3cc28cabea7447a7f372aeb2971bc9028fd15133113a2c8a32dd124ee72549c42c359264a995a628f887e24b0a87592a68a25757585439b9432b28fa776194b442dca1265392a51e29489264a94e66e27d2d6254194b1495a7685a3e2845296495a1e894fc9399e9faa4b1a8699a6465ce66f25) (k 8 17 0x1610a14c9373c961624285474d55d73310b9586268fd048fca4274b94dc4ed46622a4b95bd37a0868a9f4355e53272a294868ae56998847e969bd5c68976aaa574306598ad2acaa34d93d144953196ab294aa33f22e94a46585379292593ce42e55955d4398a4aa0a522d2a8cc535227414a495a9f394964f3313762ada55eaa315559494d556d24dd69152b4b02a7ca64a24a892e44b66a2e48931502b8ca6c216992ca5552e54dac8aaca44ed6d94d84b096194d649aa8b6b11e9b95944d4f94c95a25852b13aa7a4f25554c59cc3c9c8f24d45792b5856b50d02188b2cca6b312a44b557409529ace49a953295c81376a8f8810773b311942f53598e142be636d448505724c9525052d556f357312d4a8343534226aea6953710b998d840cb2744d2bab8aaabe8637906b986f5ea5a4ad972908f4ca5254d45a315)) (k 8 18 0x49539554c51491121cd64692a52914a5996a57b2c2bd2b2d596992b2176814ca9254c9642a12eaa690f47ad65366e4dc45a3ec24ed2b4cd139488fa2e91a3d3715e225415255925b295199457a068612e479494c4922b8cb530b2d26a70f17651ad2314bb87a05372b32925687a533313f4c66f211534cc9e4a28c41af499916b709f554ca485424c8eaaf65b448b91748e6247e82949312448d13191a2e9994987a4e4c4815aa8e7228d1e2bc95a2ea313e48a83334a5392529ca9b0f5b94b147572c66ba2aaf5052915f3922aa0a529cccc8aa564551748e6294a732765ae42e4d116a4c93748d7294c9d969f9374ad3149e724e66692892a73375864319))
(br 135
(br 140
(br 106 (k 8 19 0x8f0b3498b3479c425a6f308e29506925c7f535464994a4f839a94971ec43095528f73354d1328d5e54843a6f3f2958626f2d1ac9310e4992ea9c6c2bd1b25a43555294386f35c7f3da8d66a10164a93dabc9327c43294972d5427913b498c08a238cfc7946e3e236b3294592a479146c350a2447e7eb1a5a9d95e29a94c7d3ba0857d04a32880873f1fd4d51a1c8f2349327c27ea6a8c734391a5125a21cd78d830a528751acd422a4a138ae4519264f83d872a1485155789fa6aa11c572992363c863265262847d24c8f2e55e4cc4ba3650acc47adcaf9d93f2952145450ace3eb1) (k 8 14 0x23d3715e5aae45ea9a54cb3534e6b08ca28290d3496ac76f5851e4ccb3113a09634d5cadc1668a96a57ae67247a8d290ce969410d66bb44a129ab9a5a8f11ea695c5091258996a61a2299324cd1e5bdcc6896e4ce3c68ac29088f50cb66e11e2bd46a11429915e33a7e8ab4653250aad05539d8af24ca327c2f68258a764f839ced732f50b5b95e97bb8714854112e5191f47ac427caf3b8d7a992d51a845096ab9a6890abc4a6ba1c48742f029caf4b6962cda26a7abea9a53730af43a6e5656e17258a8caf6bc7c1ac4347c734cc635b933579265dcee7e1ad0b2251f24caf0c2389225aae48f97ab108543894a1cbb2c5462e66e4ba85671b))
(br 144 (br 104 (k 7 12 0x12d234b1a2651a5cac850d5c659487d47ca14e9234ad1f47a6ec108fa8c5344c50b0c8360dac419869195f3926a45e8a9b91f2510622ea314695d8c7344eee2764cddd4a2dc9f2ef262949ba9e8fd64a9c2857977139fa471b) (k 8 16 0x9757adcb1534c4a722d5531b264b28ea9aa8a065b0d947545545a48af21536c128a4ca9a28a9ba52c146c993544cd34a99e9f411a59aca92282b19c937182b323695a3d124c92d26f41137a0ad27d2248d54c945e636a6a4a47d3b215824fd41282c19c88f4ded228aa0b0537a48bca934194847ac53246c99146c125a49a5c51ad552c5021cca42a75374a453eda9bb0b35b09295169a23d294dd8a5256915e4ea8c30d3ac126495a2e8f4de4a12d4a532acd3c439ae3bc7d2b4dc6290a5ae744c95294e444aeee9f967792b254e145993745f122cd711654dac9374fd324ad53258d81de9e89a579d0824d0d294994ac93254a572511d5973a1049a92de4476b256579929615cd2b54e15aaa1)) (br 148 (br 92 (k 7 13 0x5ec0d845d26647d47392729916f4d23ea4953aba76c129a60a469fc6c504898f8d23b926d513e4d89b488c24092313648c4cc50877960827c9ba6b0692790baa69558d827d46771a58212a61244c16a8c1315493c99421c8ab0aaa3298a4c8a34ad3f3052326eb36a8d744c60cad5745c609de36a1) (br 104 (k 7 16 0x2f4dc149615d65a4dc8fa747a25c8e25ca2c109760a465b09ba5d82650c189a6651dac54c9f30eaaa09234ee5a1149d1e899a4697238992889748d152d8bd2bcb732ce435d7a44eae8f860a5eaa12e672a68225ca21824ea7e9732c949d93b9ca4a832b254a5ac684fb0ca344eae226ac9528bb04a548d3f92a8428d2e3790644f5e275792de7e4ee471b) (k 8 17 0x12d03cc7caf2f64aaaa9228d1b3e98b4118a8112a3e98a912924197b48c1e64a9b3e9492742a67a7d599412824716c3d5f4408da5e99483283490c327d1e79448a32cc4188396a7c4f94a6510a27cee971e58ac10953151e46d2d518972cc894adaa53557505712a4d54d42a68a51e2668459e0557a7c94b8ab25a6aa24abd2a69abaa5b9d17accae26aea45155992de4aa9259a8795e93522895c94d554db49aaaabaad630d53a2889cd4a992d2417485245559aae2369815352d555536104320d3e51b1582a1))) (br 104 (k 8 14 0x1025cb04851739d5d45c94a91c6ca991ea2a6e0c64397a6766c514481eaaa3caf4872c35fac847a6e8754c9454d33b48c1bb9334b8af47e469f84b9cc6327e8312e93a8cc324f2396ce4438b99d8af4b51f45d3b9cc7447d554dc8fab9465a4a99288fd156d4767315117ab8a9947506b689d5e5a51457db52d4ee7245d3b8e92d4e44aee2caa1d5f26457d1f91ad6aca3b451599a891a8e13247995e947264a9b88bbafd4e4b49) (k 8 18 0x246912937115985a4640a7761504ac981586db1514f3a90e8ba764ee3e9ea931d2c29e8c513f79087c2a9a47caf28732b886228b695ea245e969af9a45794247caf2869ab888da1ebe314a25eaa45157a46d63afd664a355723551b5652d9a879194c52e232aea6297b3d13a3b89d389060d22c995660f28f2cd124b58b259c8b94d5392be536a69c93aa2c9692195410cab32823b8352757a2c29bd069289152a4aaa7d29a2936d4ac91aa67923f599cae62ac1)))))
(br 144 (k 7 11 0x589a2cb2bc304a35a51246cd54c952a111b509224c8b4932a14f4d223462a855211a8ec6da32d12550a4627ea125d3d48d398dd0446d429e9521329ccc5aab513258d7f162bb528428e251a84a905a48a656a32d2d4fd1f9aa4a2d44bac4a914d44dae95a85ab19) (br 138 (k 7 15 0xa8b02a0ad4224951f4e624a6e6a89f946cb4b4af2f57213659972166ee2ddae89cb4bd2bd521aa5c8e24cdccb8a9a4cb2cbd58c644b6be9ba82a58f25e873124d52e47917a89172918c8bd0d58cb2d8158cc438a823e9125c92591b0416e53ace6bc6c32e366f2db372e632d1) (br 150 (k 8 17 0x9a95291204b51aa518cb28d254bd422866e58e3646d2214aa6c6c4feb337355324fd4d2d427c912eeb28ea26b35cc65411aa5b95f47d7b4dd338da723c9221c45d8c418a5585204194958d9326a996958d54da84c297b191e450d1b614a226d66b55ca4b312c2aca7a5c96956450b0ab9989254c4b9a886292598a3462a5e72c11468d84ea64b90d68f90a46d4b98ab69fa47392e2af90f414688da648d93a98d64a915341509754bd2529b1b2e632d1) (k 8 18 0x89265232a53912363542d1162549725089727c672dd3725ed709f245425c9a39d16e53d2f6ba6e9cf544b8ce4396e4c6724fafeb192f6bf1c28d624c9725a93750851a852fb965891224a925cb32e45d93e48a8459972cb2f699946afc08ace54caad4d516a99e157517a57cf499c971e16dc2acd6353c5e9965793d5069f232aa5456a53cda32b4fc6d342856a67d2377b984393fbb95f554e49ba96a9b5e3f190b9989a31d)))))))))))
(br 132
(br 96
(br 130
(br 116 (k 6 13 0x4c4429972b09b3165a9d8bb9aa571312d98af2b3aaa1cd7995a86a78892853ab7865d2d3b1bd732704da04a92b65daac9d9685098b2d556270f) (br 98 (k 8 14 0xbb93c45471429dd5caba8e2b92e3b8cb55ede55d114e7322df2b104891df168f2ae4f53147df428cbb27f214ed1712195c3c87c7d1f6111fa1a7244e2255d1147ccb19688aae69cd92b14659a26a1a669fd691323e89a7c210cc2cd2254914572ae69c48b325c36a42a12e290a94a9a084ba44a12ecb32a49906d2a4e2a5a9ca44b47747d1a5293d5552950539aeb0a55d3924ecb9a9292535d4e49dcd48a2d49aac288a5aa1294b254ae45489f4491e4c83b9fd1a14241d045096a9f0ee8d4383b94265c9cabc7d133995747c3f32d4aab) (br 92 (br 78 (k 6 12 0x1714e43b9433155445272b4b02b0b22ceaf35d13b252a132eaabca5b352629ab5ab0850d86ba1d0a16e66294a9a197559aae24a6bb850a1aab0aa9) (k 8 20 0xce9f21c8f2cc8924499112a908f22b324c5559a8b254a8449cbba1c7725b474f844c9ea6ab135aa89a98ada9e9131151558eae2450f2ed99ce91f4b431102ae934a1c993d4d571664a9c491f4ed9758ca1bf955ba8914acbb43ed64ad274b422cc622554aa89b2b4c53d9c81286a8123e9ca575d26245b0a344c825455454b66ab88914d4a1228990472cd1f0e8e29f1141c53e5723e65c2d02264a12c8cbac7711039922a2f927b1d7449eba450afaba733546994b6895cf4355b75aea8a11d44ad399e8cbb6a0440a2a31cc8351356db8888a5a9f08a50cad0f13f71c2848e1493a5687db4579973d4e66ab505f9343f0c65a9d8cbdc5ad8f89f659424cc8b43cbb2c9274fcbb0caa3ae952a5)) (br 158 (k 6 12 0x1391562a94a3a9222cafa94eb4be92294e153508f1ac9fa973150e5625689d155399a6a09f95761a5a8b474acabac30f8fa4e4fd3b49d2b2c30f4e65289) (br 68 (k 6 11 0x95a864cc854d227412564fa2687ca465a764445edc5222aea5a5caba868ba8d33143559655f5354ec9e5627f6f23f1549c26d2b33d2e8e23f2944c8f4f8b7267171970b49e7331) (k 8 18 0x1d4a51065da1ea112911a5d8ba5ac843acc97a0745591e9493a07491529c6620694e922528b550cc4b39d0b34084126d1e9486d68b614a59d161209368f509342945d2d4752ca9d958a54f9220eaab3129d4a4157214c54195a524ae2e4ae3e52d4d5051f87d8542027ceb6126d428f4a48126e145c52196a762ce3e5357d59494a3e176a32cd43908191885da87212287333cb23692d4a50f264310e6591b78244d31cc896a52bb5ed84a692945c95c7c4e8db0fb0e15426525687ab2a694550e4251d1343e52515a52d6636d0b38f86d266a56590f445174cd2706d2758dc2ab6189852febacc87554ca4a0d34cc88a12993a2e6d6370b3129aa1aa694cd54355))))))
(br 135
(br 113
(k 0 0 0x0)
(br 116
(k 6 13 0x5dd1ca2d0446a82ada7b3b4fc409535594f5553b2d4e441c9b284c596c4c4ea725ca1b171398693a5ca5b332429dc6c2bd724853b27)
(br 134
(br 156 (k 5 11 0x12946d1f1418fa536f23e94a4e51276aaab662a0e9ea5228e3e672369da9abbc5c99a4ebf) (br 141 (k 6 14 0x1652c45e696a6aaaaba7735155595619dd14585559dd04ab87d45d6f614a5224b5314b99dcf4a6aa6b3a2e54e6a4eeaa5344fe4c8baee8a61e833310e998b79dc7c8f94d9e85bacc21d676355e7721) (br 131 (k 4 5 0xa330cadcec30e76adcf493a7729) (br 176 (k 6 10 0x14d4ed41282a98b751e762dd6799c7ca6a8aa4c5c2a73bc2aaeca93b62969316ea1b6ab2928e8f977594c39d8c54ee5321) (k 8 17 0x13551494a3e47e428f2269aa2ea9a5252e3eb70a193a5290a3ea32528ba6a8f92949e26b9929a992725d7354d4622727b1d5c9d9275ed5358c595425accc93aaebca433ba6e9c5070adab2a506ca28d6a2866a4a53549d835ed732533b58c93c4eaf9d07d20c8928cb92864e4ce3e595778b93b516422a735556525c56557d451919ea9e93ced5345d1f4d529abe4c52981674a34855e4cd5345d21b992933b275eaca5163e2a7274d6af8924e4a676b19295bd2789aa647d351655dcc35097f2745c54d41c2b2a54e6aaaca414b41c2b2a5a93bb2a8b21a6dfc9aa52252224292660a966d25dcb130ca2850bf26c5f21cc3429535dcfab297aa12669dd155513b2f557939338fa2e90ad69b7526a93a7628ca99424b9569b0b750b0c44ca3509f447d36832825a87d50a2455e528fa428f16a52ae49d94150afe9b6b)))))
(br 98 (k 8 19 0x1134cc47a768ba5a14a975bca952eae4ad1f9ca0f452262de54a975741d39a2e2c95a268ba7299a4f7d1425894a4f9765bcbb47a0e4913ea08d268cb34cd6351d414ed1e58d414ec7625a9ec2d474ec2ed1e6924d844ad1e9ca6a89a662de3e93d4c89aa657096a8cb344d334f9132b899a7ca52dc57a0822a7ca52dea72914246966b19062ba260b151906a9967111463a8a3b58772170b573e8419dca152aac94a4e2dca516a9f0b622d4c5ba2f0b51ae645ec647d354a5175991f2866613e5996f5789ae4a29554a56d4f732228aad04b559494aaaa29b70a45d0725c4fa8552504a0a52b0cac58f0a5acf5139092b1655ce5689a85574ee6b1b) (br 92 (k 8 19 0x15511a448c2368faa91642ea05490774e89945d1a235565f954aa93952cbb49d1a164454e8aae64da6525a27cc3aa844aa454d54451b51a234ca44d8310d6328cb3558a91b542750ee8893a11a50aa446dc4813a859074813283e8eaa922e942367a5c549328a49968a25a655b46a11b1f444ab952569986d328a2a84774b53a1dc54a0ea4a84ab3ae145da724688d35a6d2a89913e2888a2baaca6a52a1111a48da8d3add44cd41a488d30e7641d395e65a1755746ca4c1d42176a5d348d46d3957cd4469335f8c350a948b91f4d52d45c9e47d1746d331e917266af134779c88faaa96d4cbfa2f6f62e4eb5) (br 158 (k 8 16 0x19189946ab54c40accb2883d4c8e8f153bcca46451f1b11b0ee559a82cd568f428ea156b32fd6a8911e0f48d448ce4d96a4110a4d8474797e235414496a4d11e5588f4d97e205690f48f4496452e8aaa953aba522ad534a69a49d29839852063610f1f236a990a55b8ad28abc2a524a51fa2a6ab30da5e86745d0a3aa8a46e6a8f166b3afd1265156948aac7c85a6935294858d8588d294a1575283351d48d2d51271) (br 170 (k 7 13 0x14d49cab89f2563d8d91e948abe45c14e90755e5a20f1b5acd494a565352b99b02b7a3e4a5075369693894e352d322b1b629d2d66b852568ba3e44535a58a38bfa593f2652c7ac089d939b4535574453a55a8b491564f9073a91ea9) (k 8 20 0xa09568da529aa842947536a54a42a6c6d295093447e8aa692d596425149d634bd2437d50475214b5534a28bb352ca5aa5a29a9d2ae6a585074468aa1a4994cc9522944d5429d2cabadf451942aba4e7428423d132ee8a227352d71a52b2abeaca96994caafaba907b29c692071a4a83654d51bcee44a0a668ba369491f58e4254945624a959559505214a6564b52983896a3f452aea6cd4a90ab2754271a4e14a2aea96a9a9482149d2af0aa1164509c496aea47afb9d1425a936937925690a52285352ca3ab2ac2a6a9d26a88d14284974d95eab20493a42a28ba595352d54550996936d2da41ecaba8ea9a907a284b6a6ccb16a2aacb2a9a88a75427d))))))))
(br 150
(br 116 (k 6 12 0x17ab5595152147d176939478b0423eb72ac90b7d0c55bd4793a2b532c23b8fa659065fa042ee2651a429589722d6352ca38baad45) (br 98 (k 8 19 0x49c89a7f574bc93ce44ba66519762268fd5d3341d2f3992b51d55089712935551d2b0f8959769720c52afc4f946b51688ba0e97a5c4bb4a54a8d332ec760731851a5ab4aa309faba5e88a5c93450afc2d2f4ed1715f85a5e8b9268b6114b51ca3cfcbba295c2ed465b8bb4f94a1fc8b28c8baed4228c672ec8b378a32eca1418658fb2b16651a44832ed394ba3c4c9714e52e1613d93ea9d554750ca4445763b90e4f96e5994a2dca3922a30a5c2aed4228d6ab90a310f271643d9581ce56c18771ccb9aba343324ea9a8e573a8a349d060e72752c8992f574f84fe1483ac29c8cd76ab) (br 92 (k 8 20 0xa938c71abda56547706a524e3aa8fb1515e3bd14ceaab351764fa94176772268babcea38c719f43b95e8d8a8cb52aac4ac9e86a3eaaa9aa34ea4ace30faaaa362a5b1229a8555154f9c6813a89f4c887264fa528a5554aab5252b82ceac2814f4a0d2452d74a2a7a1d0a5ae9b44db8c57cd51a650409c6549345b1dd1a6f12b51c36952a49c755145bc9c64ca52c0a93353a9452aae361565282e0aab353288b1c6bb52a841641d1b4817054938d85103450e3aacd4ca0fe24a668d1767d8a87f11a4c93e4eaed4abf11a719274ed434cd2f41d0b45d15a3896204b222b3f4cc71a2aaf1c72748913163a993a8fc9c9ac553e13e43957274cc71a8e56555c1164caafaa6d24b2dc4a4aa6aacd672b5) (br 158 (k 6 11 0xa9b2aa5615551d4b50719d4a5aa94541cab38e56a388f2ad7641d434bd0623c81595552a4a52429b38d1a257452152938d7e7d) (br 62 (k 6 13 0xeaab15755a14a51949aa7483a5f452ca23556446a6222a95268a41d11949c75528e4ac9752cbb17a90d95a51225de14ca51553aa94d41c95d5d4a2cd0713aa12a6ab234ea282ab275535f62b31) (k 8 18 0x972ac0fd3aa99569b061ad53a45d56cb0754694a419568f04f9dc5b26c694e956bf176958a52d52b5149a29b891652d71311352baa23690958f67554a6a38e9b59524535435d6dea99c78128bb1aa8a4a94852d45aa74e35f529ce8979959d1565268aa99c755c88bb27c4d6aebaa0f2b2225591f4cea6a29c641d1194d570a157da8d5452c6c6e144d29aaba221451155a8a7191155e5355bc88be15a913453e2e283455d4b589d8ca296ab291754d3b5070a23d531949a2d73b2b0691462e2874b54d3b4ce52368622caba54d56c206d485224f94126576a3994524cb552aa50cd2889327528a25c8347956096822ad32a50655ea92908e21a5114ead662a1))))))
(br 95
(br 175 (k 6 13 0x9f26626650a7529959134f963435064ad17749c6971339c9334f9c642ce34ec85cfd068b0b1cbd394d5294ee8a4a50b44517b491790a6674aec09b33d1e268ba724cd3f4edd2af) (br 170 (k 7 15 0x13f134a5152764f977330a1ccc99cd5295d96341c5c38eae9f9174a49f999131cce3277454cd772b0974fa729597625713c99573981a61a3898b434189f28469b189d99657ae56f13e5dc352999c9c13a5cc5d4756531516669fa829aa0e9da56e9) (br 180 (k 6 13 0x52c41d66b999ba1a8eb8927b19c625c9da62b2d14409625596d11a0aec49d3b32ec65da0c50d41938cb94a0e859575162688a7c8ba0ee9) (br 185 (k 6 10 0x8bccd2f445414fc0e69750d33a5cac22d4ba392f1ed2eb39295ee0ebb13da58976292f8690d41d768320e8ba56e9) (br 190 (k 6 10 0x24e99cac4ae6693a7c8325ea6a0e88aecaf4e4e928e2ed3951d2b998a3cbd0b41d6632d3bb190b718974ecbb2bdd34b) (k 8 19 0x749c6771d33b1d2852bc5c9c71110d4f531b18e26297227b174467249d114f8b7959d271ad4399c6598bbb190da393350cb34f9d2a115e3b9064cc97253274f97759d0b29b2741c93c45764fd472ed274ce564367274d0438ce99f8e9bdac6578b567d219389cac6a3a56749fc8ba5295d149590d4ace393a22b51c721a5e9488a4228f0d38d6a1d28538caf1c711469331c6bb27ce9508939969f15e998b6bb20d3944499cace9a0e6c5ed763a52b9995e13e5dae4e39393920c93cace92deb0a1b811d24fe5c8ba2228f0d93dac4ace94ba4e57a941ccb92ace93f92b2d90b90aec85b8e979117657897d244fb2d112bcbe2ed6351d2b3a54242d2744529b3874ccd3f5b9c64fc9c93f331c694c9cb2a7a1fd33a4a22bb272af3a68387))))))
(br 90
(br 170
(k 8 17 0x47c24476128ce15cb18bb2c4e9569b071d9c775dca6d5c33b36a1d1e3e4f52b8893b4d52b4ce264e44fa1c4759d578d94f276c5aa68da874b226a1ac651aac1f89a3b9be4e0af650ce8d8bae422f996148bd241d6368bcd4e610f1b22caf1e91f44d174d52b27828ab220f355353bcc8accd5455054dc2c6c9aa92a2c5c8da93114b89d122b928228d139ac6e4e4ad1f71a849c8a1a734b55ca38f9534ed1799a0e25e2604d599c65c94150a44659c650a3e8327e3632d3951d1741c9cc6e2a51c9f11765a0c27f2ec2a7aa7ae4a193c3427299d4ce6b088399628541b9aae9dcd428c9927e6b851426d8d893a269f2cca35c8289cc875593947d1371b1449d429d9276595ee9)
(br 175
(k 7 13 0x46d3f067566c64ce564f9d2970e98d84296b9ac6e5688a3f6f23eb8a8e959d3811074be1a74ce486a925593959d72419c715197a292f65e1a315978d8a35c9c6272a3c7d2b447025c4e329e619c73920e8d9c7632de559c747b5871ce56323671cad473184fc34e3256a1256b9529634ad479f85c97d7758d4f4ecaf46dd34b)
(br 180
(k 7 13 0x21ab93144b88393b02a1ab21c72742d111273194b1b45cb9a594b4f50d314b933d8c5bd5945d07a5b0e0f956172839c662d2d873388bd2d27296a341d1c50972236b919ea1314a5a5a7cb7b029392f4fd2746e96e9)
(br 185 (k 6 13 0x11520f6f605472dec0cac62a1b39236e911786a7e5c9214ed1545d0720f2f4fec646d2f1618bab36b6053f9c88698b1f4850745d6f5668e0e655b1451ae6561724b53d3b2bdd34b) (br 190 (k 7 13 0x266b78a24852738cb933ab36319e55ae29f25f4718a509c6b0972ba89db167aa2cad3923693ba44f52110bc2adf312168b99c9ea9e839d6c642d334bd634f93d38d07a391518b1b38e7215671b14b922290a8aa128f3195873294af2e5d34b) (br 195 (k 7 14 0x1662ad8a868b916aca5797ce917a4393e67a9a74a84b8a7274d9c55a36b718ae325650cb347c4923e2ce4c9cac76738d7211bc9c7d432c7672de7a272a397ca49245ca36559d455adc8dd9ce36288da7c90a8a8ba6b2b51d424d49aa5e9f1c7631c6584e3b58c6c0ce49e9c7478687353d272bdd34b) (br 200 (k 7 14 0x284a31714ad393a636314e9a28e9869c6970af49d229593e74aac748e9c096749cab319bc454b7a2b9744c638d8e393a0c5c9c6869d2084b6aea9aa2aa4dc49da0e97a2e93d8d392deb0a0e71d1c57972e9b5917454b3a2e97a4f631c73951c5097271cac86972e93190d38ca29c686a843ba7650996b93a54b4b) (br 205 (k 8 20 0xb931413986888b64355649d3f5652f50d0633d8c61a2b7f19e55a7d4724e8da7f2b21b391728d9562da56e9262aca6ad8a2a1426288571434e31964357a889c6912dec1ab667a16718f483a2e93b569792c65b1eb290ba49648ba5e6711b38d0675b196b604a5223634f9150a1b58cf2694a9f38efe236a9cf54f41ce39c90d4c41455e459868ba1693cf4e341e8e2e4c9b14b72365caea9aa84e39591b2576f60d5b13a7f17262ccdd34b) (br 210 (k 7 13 0x46d3f23693a0c9fade579393a63693ab29713d5ca6262a1a74aac9daca4353193a2a88a2e445634f88fc3490a3ec522eb92229fb8838d5945e3f614bd07a39214c53d142b9242c538e5638d2b2168fd0c5127b17566722f4cb2bd3b49dd34b) (br 215 (k 7 14 0x27d393a47493e9ca5c9ecad1130c9fa262236f455394b96c409c68690749ce98da0c4ace993a2a9c8e3c08e94ae7e6f27a869c63a5631d2a4ac73d27a9b22e74ac6a3d8507272e3b58b5a2eacd1ce94af2e4ad153a4a69795d67acb963c2c348fa2e939d295ae4b8a72959d24af2f1b172e3268a4a168fe148dacf6124f3d236a3c1d2b38e7e434e928eb1a569d99674ae4a138d4b4b) (k 8 23 0x12746c8698ab18629c76f9593e9c9d251481434e33392b3a53928ab29710d48a8e2e6569c88b4f9d2ab12f49c3994b1b1e8a138d0d31442584839c697e1412e459c79759cb78da0f6f20e5bd0d5945d2220f6f50d5945cb245d2738cb933859a24c529e838caa138cb93a89b58c4c8b967a9a4d19e558a1a688454e4e88e04509064da953e38cc530a83ac27197262b5a9f87152a444dac283b86c094a9fb885853647d3b4cd275c98a671315353f8fa4f3d38d075bc9ea0e86c5d59a3827cabc9ae49b09a9fb142c31b90a6251d17a2aea9aa8446ce64e9564dadce39592b46c38e3e97a0e88a566710b45a7e51a36250e38fa568d8ec83a9e95a1a9e944bbad685d0c9ea1a62961c093d10961b5c5d599c88d2c4b72ac9f2449399650abca52e5d34b)))))))))))
(br 160 (br 75 (k 7 13 0x2aa5d93f3d0329f5222c8e25d93f310a338e564f976c517683a724fc342ce36e926299a2290a4e46d134a5354cd27aa93538c6526698a9290a9446d2938d0e3994ac52165610d5568aba9f48d9c694a1aa520e8510d4a54a2e8de3db157607685ab2a51945d2153e215d2a1) (br 70 (k 7 14 0x1464595f5f0e3519224da1d3b33c8d94683071add0722c909dcaf18ebe2970759d279d8911a4a52159ebb20e4799e9f3a48da4e2dce323d460e71b2bc8b28d3e4ad0d9c8af226518e642a84e32cc9b4891b1fc8b0c550a8d062dd13257972378751c216368aa230724251c9d764add2ab) (br 65 (k 6 12 0x136599c6439f44da2493a8e3b96643b1451a8e5dac70d3a4aaa925e89f0a35ba4e3b9a45f16e678ae3ba4439a1d8a1213989f1b1fc3baed27528a49d30728e749dc8926d0aa1) (k 8 16 0x99adcc326d2711ea311e43a964d9fc629074291ebb15e1cebe2250b566969f10a38a4285886a95351f4518e6c518a85a5a4421d0aaaba449cbd0fb15154852952207f8396f1b0fe90c9c21c8f50a225e922a39584591e42a84e32e4c55d83b962508e6c5155152153e4ad2174aac1f489434e9a284a1aa6a8a89f3a47d2c4bb629353a57a4ecb722d0a0fe1cd3e28c7348976c51767d2f43f9d23520e3a4ee85912855096c23d463f88f49c855d92921d5933d3e0b34f98643d2c2150e5b4888dcd565555d244d1f14b4f848a8e56899d271a1c899d24ac9f3a4e343e5c572c64f8ee9c9d3572725d9d295d1c1cc8b28d229594b4f88f5d9d271c1c3995e4f9c6214489c6a367d21958914e6232755994958cb2f4854893e5d9d2091518fe99a4f2b153551645baec2165255a7c42ba5426f)))) (k 8 19 0x26ab0d5462aec284b79aa8f2b4e4aba769fa8e455474ad11838454acbb51e4e51e3f532eea3a0e8f9395de86243275dcb751d17b18b2a722dc6cbba5d6620eabc6d154a54729283c9d1fa995c28546a98a139955b181dce6a10f6569c87f33c971dc55294af5d8a31cd220cf95a0ea110e77215064ad3920d122ec959769ad0ca196f6354d720fe5b8b71b12242a5d664da3424f3553547aa92b4d72e146a9a872746d07b58a1aa72725d1b12f2b948a15da7c28c8b1dcfa578af4d98a5dac490a629fa5683ba455c9795a7e9d95793a0ee3)))))))
(br 90
(br 116
(k 7 17 0x2848d93a48acc8da1a5592ea714e49942a51cc12653a24951e4a9a091b275421cc9b8889b2bd62bd2e4872b62c4a14452e9f8a1445665ca4244d2b5bb5c55d5f5053f4b8b954e6625c7f978974ce2e28258ccd434fd3b5785252e57d4cb993b2c8a962889114853a4d52f14d99a1f21163158690f5cafca28b35c92d4ad562aa89accabcfe36c5)
(br 131
(br 115 (k 4 6 0x4b53b45d130a75da724fc6c51a8f2f) (br 135 (k 7 16 0x8ea8a4ae364ea8428d430d13e519324bacc4f96e5992b4d5134b68a2b8abcd5414ee3649e1a1e4992c556c526c24d6b44d3e559662cc8e93ea326576b9142448a1a29324e8935c96349e1abf04296f1d2ed351732d15586972a9c9e768985ca1c7595b0c4b5664a942237351432786af4e3) (br 165 (k 8 21 0x2ad1b4342043bb089db7a8a2eccb868bd32e3627c50a1abf314cf0fe97ab64ecae67b2ce6434b94fc86b1667c9d1b098cb33c4d97e0d976679cc4619e7313e33ae49b199451129d2e50d1971b21d8c4a91b275428689733d0e0d22e96e3a932a121abf2e4978aecb33c86a8ec53988697e831185d96f6599e7321aa517665ae467731322ad965b99e0ae5bb2ccf51ce6314b933c87532369390d14f1bb98c532cb726ea653043b14bd18a5e99e5619e679c94713a869a52f234ea29419cfe8bb2ccf4188d8be86a84b12e4a55d89520d3ea314655862c45492844f8a73390c4aa0d76224a15e85349d7f4325e8a833d1c6797a8327d461bc46c5d2f27d2e0a524503615bd454344ec7333ae5765546597b39196abcc458d71489069c8975dcee36b30bb33ccb9d8bb2464e96a8ee3) (br 140 (k 7 13 0xcb2e4bf0bf9d8c31cea6c5ade30ccb2fd722f5572721a55a2c4c8ab2a655c9d965b97e9712233932ad8b30ee712655b5cade173b18c393cee1a55aec54e7e8b953938a3c34b954ec6a3272b3a7eaf98f5cd65a989fb2cb933cbb17641abe670ecaa97267977851765eaa6764ec4fd4e6b1b) (br 150 (k 7 16 0x2fcab2f4cb085275429e89d4a98aa295627caf97e6713e995caec20cc34567e2ad45a18a2d549f8984c996b927545b185dd0d1544d4745ede8b0954093a55a5c9db06afa8e2f4c54bd5c30e569fae65daf6256b927545b185dae49d2ad45a1a8c5953113bbc94d506638b5bd7218a5ed0d134ed7d55c9c4aa62e3) (k 8 18 0x2573f28a24d72bb2568e915474e39f85f8e251ae5452ad0d38d761572b4e50d4551d4d70e4750d456de4ed394d6ae13e5dcc51d17a4c5972b13f19c9709d4557d7654cec62a1b398d96d1577d5bca48b6d8d2b98d4c4ed8a508bb4ae631b38e4f411965d98640962538cb4d97e226bb28c88a92a3a82a9a8b2b45c5d9455bd539f9c71d4d44c46796e4cced766dd1764ca0a576f65c6cbe94632ccfa98bb8dc9d424ed119e91b274ab38c910872ad224c96271b2c274ab38d76b71c6c313a93afd2a4fc67a772710e1c53948932589531b15345162ab23ae36293b0bb5893b508cb2eca155d232745d1509cced5745527658a15dc6e1b55))))))
(br 101
(br 142
(k 7 18 0x5dd5b4fd151062a7279f99e59b02718d692a9a8caa4a1ab0936a138d2e2e54938cb18ad540e34bc6d0b45d81456ab7321a8aac21c697604baa2327456ab690b949d0d2c6aa71afc3036150961a498a2231549d395c9c72d0b5c9d2b45d5625f332bd638689cccec319)
(br 149 (k 8 18 0x55a1ce335c55e6252a2a9f8cf35cfe71ccc5bd6365d831fc5742c97a173f273333989994a9d2ac8628477224c5498509329d54d0671a5c4b9171d483509322be97a5c671dd331af57a9889194952853a1149fd04b15588910aa5a868a297310cf3f2946bc557271a8c9892a448a0d8cb128d435585728c51d04c35c89db0e5b5594d60a8ce9c9ca87bf03c53c9998a2b8f0fec3a965ad2f772aecfa9c9c14355b28ae45d62b88c54f6b2a9951455712c455eab319aa5e7189ca6aa996271d56be30ab0aaa9e972cf172a50b7d570699a4f3f12ea594b93cc4e3a0852ddd314fc98cd449cbe331b) (br 107 (k 8 17 0x30d4150ca1966af2a62c55350696a32a688cfc9c9559889ee5c489425892e9cd566a54d1f162a9cfd4f8c85ce7f4b1425792a2bd576f2de9713f98a6b1527ea9ce68229f31484a9a731f50d735a62254d2173c6c506960f8de2c541b5b4e506beac85b95f4b28d5fa9a364666b330b326e668d8ac97c999dd464b8bd23ea7d2d5f39ca22e65aa1cbc22b55504e78d931454b35788c9cf1b20d2f4bc2c4d8739633310ccf155a5d6d4351839c9e33ccca350d160b144a2a59d2d5e0e64d9ce43ccc632cc830e799a2ede2874b4bce78dc5c0a62f8ee3fd2c5b21aa1a363fa0d4613a48a04c32651652c752655e52d360ae2f8ee4d90651d4d6350d5633d8f4bca34cd2e28d434cdcf27) (br 156 (k 7 14 0x43a749b2ac1d4a2a08ca88a4c33a5439ee239ca25c47539ce22e45139e824154139e22891464a88ba228fa4f6b24e6324f3f39d128109b3890b40897a165112a3f9c485a04e72c9551027525a221a45bc2d06991538da66979868f96123f0da08b322f3125f158c92725e5a434cccc515aa943434b373a444d9862549b274ce2331522522b113139e3696a3ee3) (br 170 (br 65 (k 6 13 0x86a829ea6233a5c2652f6f2de339cd152a6baa22a19864c8a55891926d43270cf938a3439c61c71b5bc7c4b6969da8693c5c8da2b0b) (br 51 (k 5 12 0x38c9710b39e36a188c9cf1b5ad43c48a533eea2e5752e88f89f3b45ec2204e7889c691) (br 44 (k 5 11 0x1c4810e2a123e3491585a64e309aa5c73dbd4b8da2a9690b39e2e8f8e730e4e91) (k 8 21 0x459c43c892c4cc5612051107f388ba888974da841c5110c4d2456169938c739625794b26649aa6a09ce71a5d158d871a5e1645e3e9391f216619c438dfc8596271a6493e248ddd54312e18ae240c47a62832750d2d24ea1cd51f45c4bc2ce3cd9412dcb138ce745432a324d96273987271cf0bb1a44388889954f6649b5b54242d327182f9cc4f1fcaf15e5299f2725d221310288839a047f24c9b5090b4c9c64cd2d49d1f5c5ad6645992f354348138d222108b38aa2b0a2245d274454254d0b30d021a44b96f0b4c9c62ae5b9cea5a2b1b086ccd2ea5a2b1747c4bc9d222f0e21a51150885986a140818a226912f0b4c9c65d56154c93d0493c44e7163716b59943481143388a5a4f1b274abc4cd4e3488f48c93350ca38b80d691398462194697695158d8998a661a464e4b)))) (k 8 21 0xb757d4f59c39a2a8714f31519a99568da1a4c87f58c9c46e4e33f0eb396f2f1199fa868dc2c4ba4e464c55892761a16718a1c6d414b52742dce59d5753c8cc9d2d39d1138c93d0c32e97b78ce5baceab9ce39e4f3b4fc93a5b3314b4b52e7396f2f11b2e63273c2ec638d0b12fa5a4f632168bac297c64a1b9f6e22b1b49d1f45d5f1c6a1a1ae714f8da3e93aea8bc675239ce3282aca231f2870b45c24f1b4855ba0a9696a22739c6a1a7e39cb79789785d8f362631549c9898a974355f0e24cb12baac297c64a8a8ae7c68c530cb138d0b23685a4f6312f5f23685a4e97c651725e93b9efe91))))))
(br 91
(br 113 (k 4 9 0xa10e64bb14af15ec3142a4aecbf4b4e7) (br 85 (k 6 14 0xa733c538428ee8b13ca1a3689abc8fa368ba8c9cade8bc3ce76b91b13c42a8c976784f0ee7343c972158a8908917c976292a4d9ce9908524431444bd448e27392aa9) (br 134 (k 7 15 0x13921c6ba5e41a734d39c8ca8273cc55110f21f1f2bd1273c849c90a1cf314c9474750f1ae87a6642691368a92a113a6a62d733c1cb0ce7449c44e94d21c4cd2f6b98a7109e29d0a57c8457cc512790a530ce75da3a5348da3a8fa66a587a842bc5189e7395e891cf155dd316b92e43ce75f98a39cd75dac42ece79893344caf2f4c32ece78aa1e4b873aecbd2654a91) (br 78 (k 6 12 0x6792e36a84b1264143492473a1c4a12470a142b8d8421264914e6da6156d2fcc28b248c166289038d849b1446f8a8974489758942951394492ee7) (br 162 (k 6 11 0x98a96a157d0f5553d0a69348fa938508925ec36d50aaa35cbf9e897222894e450a229ca46627319e3692e3c8a325d1225d62c5162e7) (k 8 19 0x549228929a4fdaeaa883618a55da84e71126792ec510f449325354273844d35316ba6c25c4b932bb215429e94e739122ec44a5d8a1423b8a291454a539ca711939d129fa72989762251939e2ad7089509cebd14d4d53147542cf083489ae25eaa87b149229d19284e7232509ced72f4cf21ec51ce448d74186612ea139c89518bb454e7898ec222324fe563ba84a539ca713d465554c4bb454e724b5c4492a73af425d4253b3c4292e44a1ec50f85d99e5ea84890d7989128c97a952aa87b144497ae7168224a55e83aa24a117dae83314cf112224d7314a133ec652ce7a198d332b89aa0d2b43ce70898c8da8aaaa20c6f5554b98848a267a73b5c17c5ea954273a2abb33c43d32489315093e4bb14e71b))))))
(br 81
(br 141 (k 7 17 0x17352c5b21c7527c990758faad0f0991d4b15097328526262b9166a1889cebb05050b4755242a7293a1ca79f87313342d4242926875a52e6653552ca5a4e5dd066214f1155d1f50566505c6c511d296824449347d8a38c93988a0d845f2968747d3150a1a52c9f454bbb48a1af81171124d5271b150d0871a52ea5840b5c75475525d9c6a1aa91f23e938ea5da8632cf039aec4b1d48ccad0f21d424a9cebd) (br 136 (k 7 13 0x54c8aa7f2b4bd171572724e8ec3c508ab2f8958a9175992e73aec4bd2743d7223f4d416a64be8a19d3a73b0c3496222444d4ce649c4acc46d07f9fa628910e4a912b35c8871772710f1f12f0f45d56c505da4e6b90ea14f489408e64e88955b3c2ed0f50956bd) (br 151 (k 7 16 0x735d91f6b97a52986810b14866693ac70d2e4a68c65159e8b8c32ecc51766317662a64cf177171085da8e95a857a30ccf63c5164293a2e4fa57492564fa8f572564fafe33d5919ca9a3c7c50af4ea2144096298c7cbd9cd2c475429e972a293a19e5c986a14091d464c590cb40a5408e6b1b3d4d2f6c22861a1af4d5cd04e7) (br 166 (k 6 12 0xa190f4127c39ce314a8ad0e4e9f92799a1687aec6ba9673a8e35ce79c93e11286a7b4352e4e85857a261ec30a99caf471a2ecf) (k 8 23 0x49c85d4d0d21a71a1445d766b97a9918539c9d93a5685a1a71e745c9523692e4499e3150d39d15b890d17667a04e720844a04a22550d39f4239f221c4e7a8859ae555464e74368254cab435452168bae662718c52ece32bcbd58ce42950d38e4e998e385a2e0935c9ce8150473aa4e30e2b19ce2473a1aa2aa67183b98d5538d3f18a3f134869c685282988b1629316199e71c7c619c658abcbd39e737f0b92f4ab529c6434e719e81545412c4e39cdd493a7e73a3e85a1a1cf274fd0ba992ba29c6314e706750d178f9314995e73ae439ce2289029928a40aa44dac4e39cdaca1a569f9174754154ce3998739c74b266989315de2e8e9ce71ce4af14b504e75654338e733f8f8b325d3f38e1f6113299a4e878b938c719a4989cd8a7392722a98ce4e76197a1c59f57)))))
(br 76
(br 141 (k 8 21 0x67a7a55d1162a1a971667199e45871b14cf1e53e12abd4457657d2c6baae214af4451a4d53e58aac41966a1a3e9eb2e959c63148fa22cf2eeabaf09788a96297655096538f1e57832aec834e6765ee9427cb338d8a2a671d559e22b1138ca124d76434a15ee6c599765e8da434aab14bd4b91152d9e449c7910b338d8a14271d559e2858f38d765ee1c389065554233d121669caa50d4c58a71df42cd9e559726b95e5e8975ddcc445762a6a1e6dc56b93b446c6b8871b1450b3d1514288aeeab69155679265595e14262a5c952e5175d97b5f1421ae59a96a14ed9e0a985b56c7b5c931ae50922b32bd7a49c50a5c508b32847f33d7ad75dc6425d175d889254a14357a44cb322490ada9acfd8a71c3c284b95d8bb2457ae7) (br 151 (k 6 10 0xb9435330735c93a4551f8692b47ea74b1429e98a1ae9cd846ba72b0d25724ecb412ed72557635cb36797e2ed4b2da48a2b3349c6bd4d7235cb933cbf86c645f972e7) (k 8 23 0xc533c73a744f97e879ceb921f0d38c27ce7868e724d7242d154aea671867922b6c9d2b4551f2a70b24ee32984fa16499ceb91cf0d2ace30b8b91275321e9399e5324ee315898a7e679c72743d1f45c7e2ec4f86d2cd1a859ceb927473aae239324e2e49d434ce719cf890812e448902cf339c62ae23750eea39ce2355327ce713e73c44ce1cf111f9c7612c6434b999aa647d17598ab419c643d274aca61ceb92ac8fa57538890f45d2b22e73ce4e3b0dfc2f6a649ce75c8e74e8a59cf3125d150d2859ce932162bd0fa9ae621b31454cf9994c5891a8598c33a0cb338e736b0b18ba4e2ce1e8fa16719ce1565cb14e7274bf162bd33e23571725c6a65c53e739c61c7274cd3b42d17988e3a896243c5e9775342cb139e234d10d45e629fa2a599c61663693e859ceb954c5d95eab2762343)))
(br 136 (br 51 (k 6 14 0x1ce4a8f2489cc878b1629cf1b2042c273a24b140867a7cb339c7910e3aa248d24489aa63f9665da9c73a6d72224912e49539d3a314bb0b6b957c67d2d0f39e3671) (br 46 (k 5 10 0x11b081b0aa62ec9f1b4cf8da848d95633d02a919e61a449890f3699eb912a7398a85) (br 41 (k 5 11 0x12f46ccf30c58b142267a9539c4c4a76293e3150f5993613b0f6186b97cb35d85f2cd7e2259e71) (br 36 (k 6 12 0x46d7a5fa928912a268caa4a848d956c539c8797649d0f25ed6186a9c9d3f2cd0f25eae2e5539794b1cebb17727a182049f509ce5caecc2b14a0b3e3671) (k 8 15 0xa139c812ac5f99e619c40ca4aa84e740822d72a993a55cfd270be59aece343102738c317693ae4e71ce9d54ce32f13e55955b9a1e45439e2a4c53d39d2e599c5760e258952972245497244acd694c58a214449cc4490ab32624c6aaaf90b1324d9e224655ec6c3285d99f1b2ac811967a1969221f1b1ccab629ce46d0f1565393e27d66c522659aec4f966bf1563991b4bd0589966cf21e5d966c3388ac2acc5448f25492a4088ea05512a439b15427390f1ae8e8c387d5c9fa4e2cd774323a619ae2a49b5c93aa99cf2f0972cd764c4b34758a44cb32ed5f52d9f1b388d43288d956899ea9246cab629ce4bd0b12f39c9c39d0255a2c5c8e64e9ce55aec2ef0e35d9161d7d2c556418cf2eee6afa9673c6c4496630cbb9fc3ce23f))))) (k 7 11 0xa1254e34f50d39c13e914b9120cab4a4455d0489599c6c523245c7550a1a7388962b5c2c33d2c5122c4b332889464811e4b14a820a24792048aac61abd23e6158a4d4b0a86da4ae9612ba0a24712a4819ea1acf))))))))
(br 87
(br 116 (k 6 11 0x5595253aecb30c3c9d338295687ae4999272961e295358c9314d51912e5cc9d3343e0a4b53555af496a422c4bd22ab99990d23ac5a62b122a9aae62ebf1629fa76529054b5199392ecb) (br 94 (k 7 14 0x11144a6a32ae495434a50bb35e362449526685c5673191315b94988a728c84cce487c44cb05232868b3224950b3478874287324d333dc663626d6e4b53152622970914a86b90f4143d1e23e2221e8911e5caa4915b946ab047b5c50dae99132912ed138d96e51b9c24e8ba64859ca1ebf) (k 8 21 0x466363e8994aa865ba222ddce71aec8c9cec313944ce34c8f6bf0a5c9d3b47d17465567197ecb091234ab39d32479c625a71a350f2ac3d9c659b9e22444224ea3292a56d1a59c3c46c6424f4345d0f519294e48d5b92724eafa2f431671388c1422a36c9d4b4fe868ba1e50d5343d135b8b9a8689c7c6b2ee3621e8ba36a38891b47858d3532ab6b8489d4aa995152543f8e38f84d93e3f92251d4d43939438baac1e4ea6b8b34cd0b4f9154ed1755c159643d1326c4cd0b5cd0f24e729932d7eb913310d1350d1138d76618d727ce36597e1ed0b38c93a7c8ba4e914748292a2cc879ee9e46c5d444990f6cb3286d21e7b3b885b2c55c6e32d739c738e788932479c6bb21ebf5ca84284e35d9466597ea50e75d887c6c8f38c225155bb5d7217239a1e599c7115f986a9)))
(br 81
(br 84 (k 8 18 0x8f26c505494b50fa2a3282a8450b9c408f64993e284fa39cab4a94a43d0511eab14da2aca82a84e75e852c143aa0a4aa84e76188892a3a86249aad190da8c966a16bae52114f9f91267a0e7189f286a394393aae9c86bb3c49a963683d049ca3683a2f5f20e529c755558732250723ce317a49aad2e23d454a44752b83ae427e0eab968792ac47a5c8910eb30a1224ab9f8ab4a48f4b9671113343aae3393d4b91f1a4bd529671b11195a4e969734ae525cd638e879284ab23eb65da8f0738e1e245412525c8cf27d57111574382b14738bd30e324089f92e83b14e72ed5671ac4314bb23ea6a28b094a58af4b32ecd74088b94ac52c4bd2ed568d8ab41572e9) (br 98 (k 7 16 0x734a48f05ec6cb70918d91f114b9175994a25e0e2452d524f30f252478f30512e4693e52aac4b6621950d125053d95b51d4b2525ed04a2a532d2ae0e2363291e86a452ea103ccb50f5083f93f072955624ca10f659c460ab93a4e3) (k 8 18 0x41c5f50aac5090786c3c41a922368559861a147950c6459b9ce30ea878498ee7513193a2f1182883a4c3f44417cfa7738d560f2409144c9c6488f27541542142911241dc4f1fc6f175264f9224c9f4ca2332d25aab14d96c1455d9427d5671c449590720445d05249ece33b8651cc63184752648138cfe2051ea14a929444e309f839c70f1113da2a59c153a21a3a9ec650d43d90c284f69fa54e32cdceb9049aac8da5a83b9d72a510f2ad055ca5ae905ba560a55a1e1f632464ab869ce39d6604aaec65055e4e71054b662a49ce5d0d473dd425465a08ea2465a12632829cf6109296aea9a90f4b68a3a986738e730cc24ed3496a62a4a8a82c4542434e71ce9520a73a9c32a5a829ce30a8532464972aca0a32a139d6243d3349dd2bd)))
(br 78
(k 7 14 0x1455354288a921f4c32461b0f132bf20ee721e738e75150f8891e12a38a844793f0f2fce7838a1132bf978e32653b444e78dae45ba945092e8295696ba416e88cb50f4154243c732aca5748839d252c3e1a264b773af4508997382f61e8297e7391f110bd5f91a509cf07111284bd8791673adc73c6d724454f27c95588bb1772d12e5dafc8386a529665f97b0f26695c15d2a9)
(br 75
(k 8 18 0x273191d47d4351e2447d4353273acc7908f43441a667d489ceb71cea723244555237194a97e12a38c6d2f445ae222950b74a933192ac4c9266548899a54d72cdceb10d208a859cf1b5348ca5b2f10f8da1a73add1120a9912241a3d7a71a8421a73c6d2f41c86a65425390a2852f2dcbf38d62a50a1236a29a57a2f4ab52922e90fa2a8c2528b723c3291f2d4152214a914b4ab2fce2244f241c3ba0e868ca47a448db5d4271b14244a0a0a8c9f41cd1e8903ad868a8ca0aa1266e75e9c62a63dca43da6545222e30ba5eaac8f0bf2ce52a287107321ce2931265d2f556479c70713247cbc8391e2648f879c6132932f5571b62826e0a52af45eb3cb32fdd2a9)
(br 72 (k 8 19 0x738fb110fc4c9cf4346d2f232878f273c1c738de3c93e7b25455a3c2548f39d56414e759af422e719cf110e388d0cf69789539c739c45d8387330d1e19e59c6d2f0e72495633cbb072c298a1e8ca6a3aa0a8f262a2a0b115e90aa121ee90925993242a95210caaa9325ba724a89538e225c82cc8f4191a8524c265063caf63238d5638cb32e5ce74ac42657220e478f671444852222154b83cb54274824d424fc1c8393274a94b3878889eca52dce982b14829562690f414ab3e9ce584e750843c8b38d6e2cd1eab10f5b893444f62ea345ba0e555bd464e33891e23d2aa10b723e2238a324455546673050955d8ce5b91ee75c82ad114a9cebb1cebd30d6220e5994abb33dd2444e90e241d3e5dc3c87a0c88a36478478e7073888f42a858aa9) (br 69 (k 7 18 0x264851330710c415427b29455b8c8694239d0d2ad2a1f4ab479c6284e352ac4e90bf52c1d61e71838ce2851e156932853212abf2850511f451e50f8890f2add2b90a183843d1d19c932ed2a3e8ea7b88820d055123687c456e478753887188f215574120c295572d112529c70f145839564c9c6bf22305629ce2fcb714ac530d622e4b733c9b35dd2a9) (br 66 (k 8 18 0x4c846ecb194a8f2469ce20f0d39d115f8839f4d755ac48138c3da1a5990d83986739c60e2899870738d8aa13a4cf10d39d425268a4090d5f9d271a945394a55883264951e43eaace958af4464ab254e339d766197e33c504872cd078d8871f4fe5dabeab0bb55cb42ce228d8ab1e461a860e71c3c0fb073988755932bf628ab10414505448833d544b1584c511b106824cec23e963192057a2ecb135cb333c2cd5641b1455afdd2a9) (br 84 (br 116 (k 5 11 0x5eaac2dc9326d4b2fce73317e5b972509192957b0f17e25b07559335c94abb173272331b) (k 8 19 0x41482a2561036a6620c558559505a08fa40c645868a8ca0aa124e5d942e711a509ce2344a8e2a12ace78d88926ce724e30c9f2cce387a3649ca75d9ce7b11a1fcbd5f9ce4794c49c5fd355b3d8da4499e71974469c64bd0f5f9ce671ce369c6222ace323c932cd1b0a53f8e73386e2e8933891e4b4bf2ace723e8abb23250888cb5193a94a8ac9c3d8b31568a12a59aed1e3888f52c3e0e234a1073558ce8cc6ce711e4a8954488d1548923c95415668394b0f5bae45e912454a58c846a22bb30cbf2ace34a8b723dceb117e559627185f9ec414bf9f8f647a2445e1e5dacc2ae4ecf38e220fe7197711a1823c73599866f0498b70f0febb3890f27cbb47aac5da961729338c9530c7321ce22e87347a8443cbb2665293956bf8388f2fe5e016e1e8735d171fcbb478bd83a964caac1c4e341e8241ce387a8636c5)) (br 94 (k 7 11 0x679e439ce71b18487c44444f23085b41adc0ba793498646d3139a3c2dce6479021fd331244a94aa18c9074461e18a30ce51182899cc4a173a641e4958c95673ac41cca55088f585458292d4c51b29556e9) (br 98 (k 7 13 0x47aac8d4145597e444bf1a4c216f052fcab24a6497a361a5327911e05f30cc56e46cf65283885e30c3d4583838c1c83a367b20e8f3f898c4439a26a190f1ed262f84934987072d83dc6c388ba4cc1cf2a11565fb8c5597ee9) (k 8 20 0x41d111074fa344153e8f141104714691b3e88d1f4718890247a9c3e91a26aa1a2b0720e8ac447547aac838f644424e3688c3c558fb194793eb10b183887ae622156b1478e223c71444c21ce9f3ca54b720e5b91ee30fa888d2739c64bc45d7e82a4c8788d83a5f2d07f82b1a968956348d5f90787c44888e2e717e3a8752c5ce615ca64184739fd2a3e8f220a73a644f9ae3ba544c8e74687a268ca3e9fc7112a22a0a8f10539d3243d2d4151e23c6b1cc5d1dd2a06583a4c953e98423ca6a560e11741ce727cf62f90787a562220a7b248ca2e8fa389e572a10ee7390d38c057308fe932048d3890f3c8a6249ceb916345838464715cc1e5e1cf073392f39d3238d6ea5156266954141be4e99a370f21eab2fd72e9)))))))))))))
(br 135
(br 113
(k 0 0 0x0)
(br 96
(br 112
(k 8 17 0x30cac8f24ca529ca6c999dc9ca52710812ad36832a69ba527d28a948fabf222a6a82948ab2044292e54a3cbf928bac96c2892c2565290c465929259c929496224a4a91572590ab444c835ad3e4ba529b921495295b96323f13558ab51b1449ca95d561968c51872d9c8c35cd6345c8ba8e22b91499493b908a2d2529928a0c85174ec9dc9d37ab93b4cec30d23e9d84292e54a6c833165a4b6722972923eab4de42e9)
(br 137
(br 116
(k 7 14 0x5052707954c51a294faaa9aa394531555a0a772928aa6a769f8a2c9d3b58529a0c148fa36506530d28ea48a4d154793a4291a3e485239fc54349222a62d185552bc7b4d88aa6cfa4188d0fe9b2bc91599056898b2d)
(br 144
(k 8 15 0x2825091bb489ed1491c4a245b91234ca4abab6a3a641dd3d234f628f6911294cf45a4a6ff9313b527323d949c38ce5dd6b57d592ff3bab9351ee8f6f13b2b857c794160d3eaf88e4a523c392b4f5414ed23bb85064aa6abc5051ab4a7a7ba38892bca15baa4cab1e46afe48ceeb983b90d46d1d23579474fca29aaa6d05358fc54bba764ec3e95f4d4d5293b93b2bc276ae2851e47a390d0a49dd2ba88a9cfa84d13156ebb2769193bd38bbaf93e5242a6373bbb9732bc57e0c2f10c5095ebb56d6e0f64dddc9f2c4315625a4a9bbcec9d8fec1976add04b5a76a0ca6ae970a6d1d694ad3d56529156b8a9a94a7b41ab94756e3e56d6328eaca5694a82a2d5ca2c969327)
(br 148
(br 75 (k 7 12 0x9b59d2716e5ad5746d0d23c813496b56d2748d572be245e8432ed5b4cebe41f7e1c4b35356e29eadc1d5f59d0e93d0493a0e20ec1d3cb7daf4e15707df8bb56ebe6ac572ed5b5bd4c5995a18b4d10a712754a2376749d0e224b3315229f) (br 147 (k 6 12 0x509334da6a8f9ec508a114d3e6190655e4cc0a3ec7dfc9ea1a17b8930d41a38ab26f1e5ecbba9d5c5ea3ea9941abdac5092d5f91f55b542b4a13153d428a14d8bd5256b54e6b07) (br 93 (k 6 10 0x2fc4764c2393e8f03fd4d47a886640d5ca691e10285ab9dcbd83bae4852453e61c1c23a1a4f93a6898a27542b7) (br 138 (k 6 12 0x18f5fd6757d5b28eadacf2316f5320a5fdcc3470d2a4d15c553a3a57572a2abb4255d7b56d234ce8226eab4910655af4aba472d) (br 84 (k 6 10 0xad2e54d5245b93e5589f618ad345494f55e52a142e5125698a2dd062dd9f5094755c459aab755c7c22d0ec3aae19c8b83a6c5b53d6a9335a5410664aaa94b61) (br 183 (k 7 15 0xbf21c3b9ecabdfc27cb310e3f96656b0cb659e668d88655c871dd07458bf21a7920cce611424d9665f861558ac1868eb383ba2eae838c32189f338f441aa611f4765c5091f0719d571fd8621c6755d6651dbf5f9564f) (br 201 (k 6 13 0xcd9aaa16e486943054b421c5110e652acb35785698a7920cce2acb685096a14f2288b6558643c8b62bc7f24542558ac558a14b4ab41443a155e25a429e45116c83338f455d86598855b9564f) (k 8 17 0x1ac438f66193e7f2bc6716e83945c6b0e8daaebd8916a6ea891aa4fa6469132968a120499084da2a832a84fa292b6a4aa11c47d3a97a0fa34c95351494fa9e44d1482dd4555684f95f1b16f3310c2dc993c97e4199c5997e154915596c1ec82a29123e93234a2d0a244af08f30aae5b10e3ba8e2bc2f2cd6f331565b95f1b03843549569724c98a79136bf1168daac321327916ca38ee8396ea114256afc53d0d309072dea6ab15e042d8ce3498d4493228eb3ccd575ed1b0fa6a8ea1f46942a2c5b843a8450afd5e4890c6197e5590a5b09b264f2288b65f90667c084f97e2449f6196e2fcb721e048fa6a21d0aafdb8f4508ca5f9561f5124c8d2186a1142b72fcb32445fab49909b30aaf024f))))))))
(k 8 18 0x5153548c9ac951514f27d570518d629422571b5d5a21765aae6c29e8d15867e585794f4b5ac8d15e8d1664204593450a939765e9e4116ab3564e30a2cae2ab2f50a4ba24af857c6cd543850abc9b08528512a7b327d29556284515994494aab46d7aa923626c5492e8953d563198528ea925cbbaf91b24f455ed664a2d2aca366ae04bd236b0cb66a2949115244aac44a3cabad683b16b909a3295aa6adaaad145dd860a3523234560469bc9852a52d2f6b325554356f22ad52d1055d854d8f9075365a4b527abae62a55cd292558d57c0aa2495238ade4bb1425e45ba84491a702ab9574b977692ae8a976b986d0455d072669392daba0eb5c54564698a97761a0a769e8b0cb5415366a275594d45acb76a55944a465294d57cab0b4af955a91a559a98abbe8a5566c3415164a5a4bb4cd61046c558192d5e1b49))))
(br 147
(br 116 (k 6 12 0x9ea9f4527a83a768f942b9275371512a745a494baba3e9d8449e4a125d5f2909d47d365d95f2d26f2105a91ab9a4a0f15) (br 153 (k 7 15 0x4dc5ca8a9bc54d514f0a9db61a296bac36b662e045b542a0aa6adab2284c56c541baa2b49a6ca46a886aaabd4ee536b3449d98a51c8ba8eb6d24adcec9da7b1f13638912bd86886e053b31653390bd51e728f9813457d56545a4a9b25) (br 145 (k 7 14 0x27aada9e53d8f4f5552a6bd4b6522b6b6c34adaa729a4aa252555a0d344b4add243fab661af53b9493b2932d4d6830728294a96ad955a295b9d9293149dac7ab14b949564ee8a28d73972aa1478b2d3553168a9dd6e93112a6b392d56d6751d354869259e7b39) (br 97 (k 8 18 0xc997621e0f7706720f276f26f5708629e7b5d93e518ce28c2d479c98f6ab88651a6c833f86b1fd5f5326e83aae1acaf1ec7f20ea783272bf88760cbb83aae3f95e1fd0d1064dcdd4f0d6b7c1ea77b23e5e9422855e47d074dc9b99c9babe776b12d4ee82292aacee2290d8c2c8ca388a35097228c7f2e4a61f50d06f2d4a12be5d470573faa6459471f4d8671935fd367f27c8741d2c8fb2e28d1f438c621cf64d9063593e08726cfa435546b3387b28c9f5d8810fa8fae4ff2b) (br 169 (k 8 17 0x1bc6b06f1e5367f1dc7b2fc15cf25f8d615a9615d36af13c16bbd9ac275786eab15e27c7f1beae5550d4947d13ebf3daec444a15c8a1579362965326e8e0b13b95e1bad8a6a6a6aa5a92d041bcaf1de9a0767babca494a925eaf22be9a4ec445295e171725791e3e244a55da8c26c8d5789e1bd7751c579371f5188c4d95e5f956a58bf4acd13157628e5d9293452b8fae468abc3b8964ba6d46331054f84fa35762bc9b1fd7e3c89f3786f41d562041d4f255a249d284838a1316229ca1a9111a55abc5ca945091a4ba6d46431428684ec94d1434a13f89bc45418fa8e20f414342869b2952838a8e8fa6e9b3492d4a4d113a9bc44fa25b394452283) (k 8 14 0x1214a5114ec9117e1bc7f1fad615886a6cce26e0e21a7f21cbf27cb7a1b0721a6741d8ccb956c5a8e3178f51d17d18447471731655d1d77ad868e2e8faef5bd99255645caa315434a6c84a7ca51104a68b574f6424a69a8388fd150788d6f060ecab3469c962869295663ec19294e68f5bb598b21b8351d5bb1888dbc90e5d5b47c9c94d88a4252e83a312da0a422e52d53623831aa6297241c9fb7b2e2e4fe44437ddd17add8e56a3))))))
(br 97
(br 177
(k 7 13 0x96a4a44de5611156a9024eaa44b54b43515a0ae452d936064a86a5b6925a9aa965064a8ad6496a7a4554b5366a275459292586d2459e9627b6f2a58152e569d8a4cad415154b8a96f15e6e4953d2e65a2df675dc3585e21adf0791c4435537549492243d564a6ac2a9b79374362a51cb709bb5cde9721)
(br 157
(k 8 20 0x1212576b05d7f23c22c8622cd60bc8323c3f10e3e13a8722cb62848f57a665dadc2e5554352b5bedc95aaaa4a7a86ad6568dc2faa4d85399491f2ee225250d4f642968aac45394149ec853548d2dbb95c86a6a9985b2bd1194a57971729aa6696a566710d524a6cf6425a443543615d4794e65296d1c2234b2a4bb0923197658d854d5b89496e8b256672ec90a52afb5845dbcbb47cdc4a66e3443796b3d908b78fe9b2be9e95d5c2172e1ad3754a72c181e4c29cca68e60d554f4b951d6596a5623d7707)
(br 172
(k 8 18 0x26ca7ae6b709c475dc6721c29b8f2bd576ce3e21ade5dcdc94a729bd1c2538b92ada5c929b0aaab7a9e485579be0c92a939313f52e529e8a5aab295253d9ba829c85bca66a4de0a4de2251d3f08f2e57737968a0c953541e2a22b4752c94add378fd4ca0a929c892dc49fe0ca2d3463889375ed5f4fd47968d55154923e428a93dc9c2c42d46a58d15d8ce2ef8310db32ee8fd2d0e13ebb8385b8be4793ebb9bcaca4a0a24ab0a924af02a11423cabcbd1a32d94a8217b254ad1547e7333)
(br 182 (k 7 14 0x95e9c48657772679726691e1c99d9c9aa16a9a5295a673725757247471ab28c6f91976b5c1cb5ace4aeee19eae4cd6e4ce6e839295050d253114846897286ce5222d6435dca92569fe9d672a695d5ca5a673741c5227a86c84ba535414150db09514d5152a6abad699ca68f45) (br 187 (k 6 11 0x1254dc9bc2d3554c51e0f232a72d16f4e5463fa965daae9bcac90a72c9b064e49cd1d07a9921b59414e492c55374d69610b53d6f52e229ca1c23edecba8f07918892e5494e65745) (br 192 (k 6 11 0x4ad0b2525ca1ab765c5730685ad76724b4755cd594637aa65dc1c5c91254925b4ac2a48a3b2b252ae96d253d9488faab15435292a4d59c892a534b48e2345) (br 197 (k 6 11 0x60d5f0bb9bd4d6b42d2b146a5c8c91ad65dc1caf90eb3a6e4e529a38b71418fd5caba734741ea6b58b95253f4dd4f85883a8d4b2ec7f958b0a734765c9cc1e4745) (br 202 (k 6 10 0x2434f272a4a429aa5255d394dd3532eabc869f4b14f94ac29caa353121a39538394710e26d4637c1e9f2325333) (br 207 (k 6 13 0x5ac47f4ea323c8fa7e85b4e2d690a17a7a790bc3adc8593f47d0bd395c6765c85a4633d9c49535a5a66958b769e9f3729e9fa6f07) (br 212 (k 6 13 0x4dd335ad2142c2ed6eaba6f2b10e23c8c919770724a9694159d478f9154b5255452952666b5a42222a4dcd6b4ce16143795551f9589c939a3a1c5719d972de9cc1e4745) (k 8 18 0x21ab759d4715f372228741c578fea525a91a562aae4928a5c7d3345454ad32513348ec23e9a292cb682a4895d5d1f24a83891c954d8fa7aabd1c9e84f48e3e914b65254d25123294b52388949252a4a6f4b26ea4a236b23eaba6f2b48e4247d672cd5528eb0aa45cb5672224b94e551524a4c861b4510d5ba0e445724dd0752f1c509668692954c5dcdcd5434fa2af2d4457215ea143567528518df232ee0e4a49294990a0a94a5b79137526f28f2a645a9631f4b42d2b54d6ec39294e68e438a3d2d339bc7c9995e486eaa0b1eb325285a6a82a5b672730da2ef42cc5d4b486a444d906a52e56eb3886a4488ae50e2165b4ce6e838b7ce4c2a1b212aac2c44b5aceab94b4cd6e5ad334ae6e8390ca4a22909744ad33548c25250a5dcb68bb3)))))))))))
(br 92
(br 157
(k 6 15 0x26f2d43483a6f2920f1b22e969765f67254d35436a2a4a82142d594acc5b8ce8391f435354a567832726aa9294aa77358c88a72445396a9114e51a2969cc1e83231535ba2f33252e9)
(br 167
(k 8 19 0x5dcacadcb459d4d28549c087b28c9128eb3d065a88a364de5753094a844dc44af256a9cb457a370d51e8c29657a22a9ca52d42c88cad47832228d8ada97292a72d46d477307b27d4194a168d95b9692d5251755e5629aa0cb51146d2ba98a9ca5374aca9cb7064311196a7ea5a7a82a1a9ad8c54d639682ee2257ce50d8d8829575b05b5bd2ca0c6e52b30a2d35612c26aa3648cb65212da6ca69252673333028296196961a49a227eb38aecba2e83c4696284af22e2ba0f1141553230af2865299a2e91a0ae9)
(br 177
(k 4 8 0x5be5a8aa4686d0495a6e91c44e9)
(br 182 (k 6 13 0x29b39544e912b1675348ce98f95ea494950ca447e82a8a928aa730d074c7cafa0c148fa6e8aa52a9a4711272a491f526524a5418289ca8c8aace2359) (br 187 (k 6 12 0x4ac95a36136772dd0751d4c8d91147d4793096a2aa3a091f4de23832568d90523ea2c4547731075253996a3e8ba6a47e0a86acc88a824d5059ca1b232468ba2ae9) (br 192 (k 7 14 0x24696a0e95d056152448d91a4ac2aa9335cd6b52d1754d1b86a0b3912bbca7aa4ca454d239eb0a83c442a63e57a92e9029d5d8759d4741ea6155c59154395ea3c1852d474395e4da8ee65853d41d4959929999d359) (br 197 (k 6 11 0x11147d554348da16b3256859679311f5550d4ad4783236b5a5685dcc9692b41d475328e83c8c86a2ae9) (br 202 (k 6 13 0x19c4d6968da16a31664314653217234cce91428f9a22cd23889d39f25a8f942689d248e229b0b3516524de2a829238890574a1aaf) (br 207 (k 6 11 0x47c42e3fa31414565a8fccc88e0c9496741d1766d47731399bd4c869425063ea490788acc8ba1a83c8ce9) (br 87 (k 7 15 0xbcaa7154b529444e9252969d34922296a5274cf50d4dc4b496cce6e9ea3e4cc86505295994674d648a952749114e69252ca99e8b34ce6e86ef43a6723a5523a62a1d31521b3924674aa68a45d77b30a49d286c568a434c24552d414e95485910cb33a577a9) (k 8 16 0x37656656d1ae6a320eb322e83c8c8f8eeb9942e91534ad0b51966445079192d999d264cb34cce9e8896a1695a8d73216b32733320f233a78e4b454e3e50a1aa368d73252b322e83c8c4163e50a5b333a77a9b13346d2b42d46598438f652a8c432228694cb34d9d25f09cccd0b46d4642d6645646749115d4b5435054b4599d24f0f4869848fa2296c5496a0a2ae2250aa537a91175186741d1759a46999d22b6d1936a314d7311f4dd3f41e9685a36b348c8f8ee50ba50e48d733a4b326674a6c6e45d2b48d333a40fca116d46218a69996674a1c9610752d1b61d0e8ba8c8fcccb9936b33a4bfb3)))))))))))
(br 87
(br 157
(k 6 16 0x1214b4525113489ca3e96a228f46d1a9486721e821f4a16aacc46a826a94c96a523396614e6e4b6af5332ea3a2f33193445393071bbb939a3c8c4e4a990a0aa9a6696850a72969dc878da52e9)
(br 172
(k 6 13 0x11f5e55556d494f494ccd6322a4a6666312150539224ca27e521128d25d1e6aacc9a94930a722b62aa323694ba446cd55991b318b0a9b294e51b999533551b2ad39519d34f)
(br 177 (k 6 10 0x514a2a0a96a2a54d048aa1b4929e8ba7e9ea364f65a9bc442dca348e96524a9a2c848aa2e8da42e9) (br 182 (k 7 12 0x25ca0c6d2951d5b2375316146d3994929a8acaa4cccb38ab1df0ea3c8c2cd0d309aac9a72a30a55553994ba4ada964e4a94a63624b3954492ca549999254fcd1167294d5494cea664d152a539306ada5c19d392a50f872829cd1e46252a498486c54919ab395192947d2146dd345) (br 187 (k 7 19 0x273a75fc85a969cc6c8d91b9194b0bd57d05a0a9288a72a6d4e8a4e511c98a0a2291d1521c1921b994c2da9a46e463329e1ed4964c894e646430878d897bfaae45d4723686aaa873d89c95244a349747acc524c21eb269c925555498aa8c8da9ee9) (br 192 (k 7 17 0x2462b67268c95614d5054b492c44a0a23512a33d0d592a3eadca49aa5a94d2457d5746d535cd5b9cac2a4aa291c345265296a36e91125095abc8abca61aaa848e6a52a84b5aaebf26c8949486a6a54ab6c2091a84adb0ca6a254d2d506924951b45d2d9c9254e50568889494d188852ca51746dd34f) (br 197 (k 6 12 0x21d373daae436364dc895244bc950da2acc86a46332ae339a725d7f53e46430f633ae68591e2b50d8d8bfd3e466321a525298a92335672a7a8c8faaaa492d4150d4e51746e9ee9) (br 202 (k 6 13 0xa8a5b2924651c845f8bd55c412455b3917f91946d1236e9292919464f48f966a6d4c9f3565290847aaa8fab67252d3946d2354da24e61a2429b252ad12e8dacdd345) (br 207 (k 6 11 0x13328ce916699946749f4b9aca88a5a74a44a0aea2a65a82a1a909d2a536e74b2e16f152a5a52ef0e2833354d1b28ce947ece48e2e4ce6f45) (k 8 16 0x59a6691d2d9325cbb2a4e912328f4a4a511a5868cb575c997645cd54b6724a5d29114b2a6469994674a942ed93adae62d84b90e3b07d375fe96435418d8c2aaa86c552522e85a4b494b52954666141b38ee5ba8f8f12d339514e68e55cee16d6e535350b0ce55d2eb3a993922a9ca96c9d1c86a9eadc5c9791929445490779759d170d1bca9294c5494ac282a22a0a2a8698491a2e6ace54613ea0ca4a4c849cc7c59cb51b74d142cd2328ce9d29293a72612eb34cce95d8b34cce95492543533344e99c88daa4612ed154e54d1932eeb6b98b6a99538dacca9ad68590c8d98c8aa4aa4a5aa8a533313ea0a164e593a3a2e4bc8c5250d8a93930942a32728da4286a2a455398fba68ba9))))))))))
(br 82 (k 8 21 0x525293a4a495227e5274a6ca6a164b242a4a521ddd287141968f24c8a990a1a246a0c869254d4118d3348e5216e5dc85054a5d33b2422a5214a494ced0619886264c6a4921c98bbb992342cbb4eea65252951905455d38b2769e8a9cee52a49524c9494eda22add381121b4a8a29683c8c90cee922a549a0aa6485495182ee428fa373b4151574ddc495052a68290a922669f2932394828a051b2d49d2add211aa0a4674c8490a0e74a364cc346aa6674aa7299ddb448d6554d212433ba48f210ad13153b485524c84396f3b415374cd1b45d1574d8c2c725a0a0a9ea2aa4925524a347e4227cd59489eaab2d5249ba3ea4ac7214a67674d642472143692495494f555316524f4d1554c5548c5c85054352954d339d92945dd34f) (k 7 14 0x11f5a5514cd230b128b775be468b95754657111a299ce53506b2848fb1840b2f3d27a8f2b4a15981f51f7745d4791c8429b495e5579091f4cd539cc3468aaa9ecb486a728fa66968a990ba43a6ae9b8adc1d3755ce94cea729))))))))
(br 90
(br 116 (k 7 15 0x9fc4c52ced27090a952d2cc975088d2448b1e55aaf08726e999378ca0aa59d896a66abcec96d155e70afc1a5334452d9d9c2b72728a9234dd7e70ae49516e4fc972cd5e275379392d4650d898a1529c2bd15a5997e5292746cbf5caec445395c8c09232d899c2c5) (br 112 (k 5 11 0x255192224ba6a8ca434d2b44bce48893256cfc4fe22ad92e2ac975197ca5) (br 136 (br 92 (k 8 15 0x152469165093a2cd3e2cd764d9235f88923eb32fe6b8cf2317707619c424f1f27d0e23a0e338439d4772848b2544760e932d69fa258a41d3f454b35d87f45cbb2568da468f9234ae828ea1c4f51f4750e751152252343b0c8e90ea9aadaea3102b096147d37ce8a95c579268ca53d375170a2a32d5d5858c82a58526acd230dc59a3e2adaf3f41e7a1aeb3a6e5f1425593e46926b313e45a4f23aab541ce3e28dae4ac6bc7e2a14657b5c256a32bdae61c7d12146d70cf1f91a0ead24e9d88d42c9f5d9232cc919665d9a48d42dae48d7e99) (k 8 19 0x1494848925ac691246cd58c97557692aad644b521348f395079aa912629515055d8ca931d1992f69252555acd145e9aa22aad2325692a2d0bb569424a96e629a42dcd3950d240957810bb2dd5a5098b4512a8c912556b8ad2848927eb5aaac52dd1526ebf2329e98a455765bb5e3a5651d1072cd1534ab28ecdc4766f610b3569423151224d148e88916a7628489a68aa1c4d25ea0450a32d5618c32ad36a90ab2bd492f4a127ea6c64956b97e4d8632f4accdd452758628cb730d8ab105593a71105790e5159c891b5cb35685141cf22b5521ae8fab579b08d51865e9362e661a42b1a573f1ab2356daf3d2cc6b4495503e45a36a92ab791aa891e54215d44af4599ae93aec83902c38c8568e29ba3640aa5995e48d9029eaab3962a44159246a67312e3691259a9a91c6cab122caa05ae2f55e204ab2764e99)) (br 92 (k 8 15 0x2c260561baa2a4b6a23272d388b350b544ed1fa5b2654a5aae9771b26a9ea4e544912db81535352cca8b029a932a19d84c946a1176b396c1c5789f455328d8932a4896aa0e5689323b3b20e8d9ab2d2bc499199d9559695e41a891f22aaf2ae8d92730d4683cb4afa2e2b676829a502186269ae8fab4af26491912d54893b0811dd468d8691de0f2d1871f38ce42cca18389f933615c491a2b5124e53d2713546712c2a8ab486967079cd245d5156a850b55462a4bb146c7d76364ee0e4ed574b457d4d2ae3e49a0aaba5aa323e969c49fa471b27e8aa46ad24696c1e7341) (br 156 (k 6 14 0x27ead132c52771b05eacd3f535156b85995ad52fcbd4555e41e4e455862da2aaa469449418e89948c648d8bf30e1a48c9330d8a224bf17a5fa6cc324483c7632b1) (br 88 (k 6 15 0x1492830d4dc9d21b191764758a28c9f922bb254bd8cc6c86b0a5faf29e95224c4ed0644942518895b956d749d1d44c44ca350a2a5fabe32d518626d4a48a2b07) (k 8 21 0x89986a121a4294aa494543471ac856d14ab54d345850da6952a314a2b5769ea1a146a962c6c1468dacc9da168ea9452966595e4389e6b22853d54b544845a508aa2b48932651acc0816b95eb35fc972254d518a522457a8ed6a16a86baac44b5420c895289b921115aa86a969a26caf44d2e36a856e4dd73574934552d2f41ab3b8ea8e9f8a54766e9aaba3556f4de5a5ea845d5428aa260e0b727d42a50a152aec216768fa5a5e95a0d25291651b54bd2dd423c852a84bd408b74858d5d512d714b64daaaf8d8a510c59a7ebb14259af49d8ea439565ec1d231910d3486943486a36a514686d65796aa162c2578af167b0c4d2735cce09e95ada67ba85f9566ba948925d15bf95148515b5895a66d749d46d52ec912f4b70655b5aa959225353f5d90b2457b1b0d52367693c1e322cc9b2fc8fab4953155241e9299)))))))
(br 84
(br 93 (br 116 (k 5 11 0x5ba6e938fa5cd342e68e1ee6e5bcfc5ca4f1512d89a6e9ca4e48973072cca5) (br 131 (k 6 12 0xa3aef130b33d946b92941f4ab235725898a24cc350a7c2b4952c450b46265189ba8a3588d214e64eced136194ab707328cb35c8b92c6268f07d284c52b4b1466265287b2b572bf) (br 82 (k 4 7 0x132832c495314b90bd419464592ab7) (k 8 20 0x11328c4dea62bd2651c4457ce45096230d13628715c893ab4b14845f942af088a7290a74732055a5792a3f962c314545e2251a36b93d8c5514b90ad2547f6195e28d1b5c9eca214f9b946b95153b07b9b946c344c5ca2651c9c5eb5cbf4d11d51447ae53330cb9925a998689d5d672b88ec94a34e68e0f6af44c5893a56b0c8987b618d56e017bba3c3c906469fc4291e5757c20da258addae23a58aee9cabed711e5751c2bd1368962b722247a362bd6e2e48e7b288bf126af30c4791146d6510655ce6ee1f993266a35aebed711d30e4a9c93251d1cbf3f0aaa8329a69219291d5167224ec32fcaf23cd7476222da3eab34d4e63235ca2b0c51c9c88c751368861a26d12fd1958888ab5195e8af0de931261ed871128d731508d28437579222388bc448f28d7289837946ad2e5aeb3)))) (br 116 (k 5 10 0x9ca247d26cad09ba2947a994f4e8a555afcb32e44badcd5) (k 8 21 0x3ca3723384ab44c2d83d8574cd2e2d9cd050759fad2ada8421c3f35846ab15b508f20fa6b22c871cd57130e64785ecd62d8e7535594da2589c2b724c4aa2a4556e14c8b24ce156825622794141cd135baada2b907947889888fa224991221cc8f48e2297569114d88f224935c8b98283ea6c91a268f11eb7559c2bd2cc0e61da245f11f4e9ec9f173238468b2055a4a821d27444f629a889ed3fb58b3abab44fda2b750840ab51a70b0c5155594a2a8294590852e5290ab4e1344b19281848194972909c2ad9c8812ad321ccc30f6298cf2313a85ace22bf099a267b25d5a3592a508a7c8d150ada09028891f52e327909348e228aa328d0f691a85721e49522a918f6b925ca16883c956d1254935891909388a2a8ca356622c951ac17c6b3d96691a844455a2dd424aa3586d5)))
(br 81
(br 93 (k 8 14 0x455073a4284839f5a227493ab5d2142972cd8a1d28c9f5631d091456222b6b98a155d3f8da572128a92a2b11588478fe2c47b2fcfc414abbbabec7a5c92a23156891116ed12654d62b5c2f8fe5ba8e49cb78a8a12069a27e0ec31622b4952cdd2a50e90ee34a82689d357272839d3491156b91e74c4468a9e838869acb4f212649e2221a7f151846d23aa9a372d13e49a455624c49a5b270f68a8be77378915141dd23110ee479ae9d3a542b9) (k 7 15 0x2849d3844653f5092ad53a447cb1445193c91f10c93559427084e4da9185f3da8a792442063249e1b15122a16aae4b30914e5121129fa84f68a8ab529c2274515274762a9f8f6449e48a93aab385622931524496a224e62a2dc4ec46921233f4563279414e15cb44195194950d1f4e922a52a5474ab42f8da8f3c8453a4b1559c2bd02548f8a8be3d84d91b44f2345194491a2dd6221d572dd27509c2c3))
(br 78
(br 93 (k 8 19 0x162c315a50a44991051b5154c83c95f15434bf4155a30cb38391541c4dd4546d1d39a9e41e77730f68aa7f5322a93a0e4fb0c9ba9e83ace22b929424a8f6195ebd1224c8a6a2a9f96711093524afa6a22ad46c3bc1cb8994bf16683a36a15c94a5eca41e4f65987d1a4af30d6240a224890d4c94b2111b495119f895c449944d258a848c4cb930e0e4cc831073ec4c46e2699b5d2ed1276938972cd5e11e3dabc91588389e49d9bcbf2a2b4a85721454863a939f4916897a2f54ae9) (k 7 16 0x1e48d2fc2cd425f9625b9724957a284b14e5ab1116e2fd72444c35e94a285ab29048d42ad619664c97e528348b292a84992c5ab211328d90b88956565492651b4e491c45621b4890ad3548f1b62a3da46449e5862840eea525d23456523ca72d5113110a689a657e222795cb44112ad4e5865c9a225b115eb84444b15e966569c25c96e53daae9))
(br 75 (k 8 20 0x121509c2ad1c2a52c458ba4499114c9627092d215d2bd0918896270b5c4457a74942b314274b54748484e6a9a66a12c5aab71252271b38666ad8470a10ec8fad915359cc24a6bb185f8310d532529286b0be371311b4965a48a2a9c915aaccce15b8919c3154848dc4d62155529424ab5499247115fb44509228a80a55b9331318c932cd42284633cc8443636939078ca4515569279c8499064789159ab4a18890745410ad72bc86a96362bca59296f210d749e3257ce423dae9395f11588b312288a858a1ec75204b135d272525589925a90da5454fe3692855a455d514a2c560f1318c4fe3692a27336885696252c745997aaf2a64b67f130af11a2635c9dd2bb) (br 72 (k 8 17 0x1e4ab68972589c21133318cc39cadc5c9396897aad127455722b48d2858630dc21e53d2ad7b110b324d725b8ab2cd7b1b12150a220472311a5594d1324d7214a28a2291a848d61962d522ae9115689624148d0af5ca324cc546ba8e9b932344b13156f3f2ce72242bbb5d37162b725262a1a8c962a51ae8bace362b5154e49d942478a13bae45ca4e16c715e5671acc5286262847b22c8f44c9f61b442147724cbd45632b1838a125253d72a2a3a29dcc63143532f4b11556b861b5e568c8a9986d72bd839b8579ecb13156e35cbf3f050dcd8323d729388f27d8707119214ad509061fc8323e2e83acc42d532cd5a83a564c87d255625ec56222ac4fd338aab495264b32843c956a53142ae0e368f6d12c5d2bb) (br 69 (k 8 16 0x484899e4ab38468891b54995096b1ec85589c2242a13855a88afcd707916c4caada2708e1589aab73a4368e13da469393348c939c9d2282acaa2868ab8c91ad52663d91e91933392c6b7127113a4e18aae42b4f25f9125294d46490a3d110a51ed2390b552d50962c31a2748b92c48320ec34cce99c94a27292a3644cc383b44e90c3838c3889134cd32b92965a35c2c8f2589ec5890a991b40f2775696e4ca9450b1444ce60a1b9b5caf44cc39fb44e9908ad2ac9f22661ac4a526424d5a838c388ae458ba62abb) (br 66 (k 8 17 0x1ec41a94b39091b8cab42372134915434f246d154763211e4ab5e72b101f642d75898a52a6483a4a8d883a849517c8f1fc9f618c3938569333f455aed1077898a1938ab2854ae90491e64211ec32cd1246c2ee8b1194a320bf2de42a2a85116a9115e8929ab1911d8cce4a11429ea734508d354ab8997e49a4661c856249423d114e5453562a4e4d546e463d89f255127929430d1226549495054654a2db2144519ada464850544519ae9135155b48ea24fca548e5aa12528c9325892d48d424a885c8cc388a722859d92afda228abf2c4a2b5452966bd7482f68b114b4991492968aa8a43252dd393a5c2af) (br 60 (k 8 19 0xc33a42f4e1264e6318d5384992f52699986749ec2f69a30ce99f9b45696274a24a4a4b232a2ab9599c9395b93949447b55a22f491926b935622444b7126d5588d144532749c315058ce5722f4d52b6222c69ba3c1851e872728926da2529d2709434516e2228ca548727c9317281495aa4688f24d7a344d54c8445aa689ec6d509114e525708b77494b2d0d5345392b4e1444e95f913384e95b8d524ca5234b138587211425595e27f1149461c1d1b689d26283d8e3114fc8298a4a957075c94a20e1c46191ead88ae4bd16e4751e4fb4468a2252a64e98a827e2ad1173293a68a07b2053330d0747ab4b720c8d24c23c935caac1ec715c95e46a7c20d1e559264fac41ec6d6ba4e993a67221a3da3cbf132ad0419ed5b56a842855a4ca94e90b12648d9fa2ad11424cb1642bb) (br 138 (k 7 16 0x58a4b11294b71515ca22ad2f44fb445264eb992634a2652a64e92226897a6d16e52893444a520c8d5697a689d24314a4455a5e9a2749333f036c4572265a274cb4688990b2a4686a53134c926d512643932ad5f8bd2e49922223c876896252b544cadd56264a535488ae51a2fcb72edd22f4a5264d52c46a94a8d4142648d24daa92afc5fa0ae936abce1) (k 8 15 0x2843549950a7288962709d2bf35c23d576a8d55ba225890270b0c2c4c348d394793e4d85b97ea544b442cc2bd4259a3d5a4690208d1a55ead4c86b91a57ab49f2dc812654a7498a2349f68aec6891e4c94a629d22322ce0ea08999c9732ccc388ae488af44788f50932d13a65a0ab30ae481504235272ed73110bb5597ed116e1ec9968a841ce4a93b844a942e908926527689d26a9625dc845c9a2749c290ce55e6d08d2fd726197a529a2509c274888a0eb9294c50ded13a5761aa9c9c2889d2bf2ccc311158932529a274aee427f)))))))))))))
(br 138
(br 112
(k 0 0 0x0)
(br 96
(br 137 (k 8 15 0x13111b5c8ab972bb1731b558ab90aab16abd839c62f617410bb86a4e283295f486dcd0b428a095a5da4f0d38d5e38d3141eaabf0bb5c90b6889fa6692a870b54e62aaa5221d0724e9b74cb458652584b0cb5295cada5856d449354b5332f22f52da1ca5a215ad15b555a88a2d1d3349d810b95e481c28b2b89a35711238af4accb4abc7e624fd294ad355cc8527e98a4f1f4b5d30520a7190538e7e4352f3a54138e4f23) (br 147 (k 8 21 0x12f2d14655537a992955686ab14354eaea2afc24541449634ad72aa95ab517daca52a197e286a6a7e9bd552d2ab4519688aca59502516f2188b2cca6b312f2c293598d64aa95252af25ad04bf9852fc9baaa8e52ca572186578bce6d85265994a494d65174d883cd5725fcc512485355455930aaca6ab9287290bcb32812a4315cab2a886f26e5355568ad2f490a143a97a890d29911f39956a90a9d5547a1a6e136a598ca4a0922948cb2bd1f444ea5052952ae5a3051495e6469b86aaacaaafc5569a6ac8e522d4bf4de630d296b1b0ebea565250d5a9112bd7e286ad2452b9b8bb156d15252596a46e30cb214af47e0a96a46e9) (br 97 (k 7 11 0x1f4b985cc5111375c9372cd5a4c5634be1a889c621a44a8e0eb51294451f5c89597361a284de42ad54529b691faa91f4ad0726ab9988a2d05615b5215452914b3168c14869c61c6af58d3f28eee2de71abd0d58d339b83aa347920e8f23) (br 152 (k 8 16 0x54c439414dd965e936ab0a34d94a32d72b50b98da8628cb358c5dd0e8e8bcb465afc9c93e5d87d099a6c5b244e23e9728d9689b224cb09fa495e65a56b95a89f2fe26c9733976af1724b95ecb5fc2c5f8b95a85d946b912e51a6e0f110a516479ac86597a9b9ca522f48897a9b03ace4918593e27d338fabd12444af42d1f272e4a53c1117888a34ce3e65e6442cea42d2b2292d444ca27d2b5a93b8515e8fcd5722445790e4b9227523e652f24b4cb2fd7294a95a3051299990659aa62d6a1ccd1b55c85a5f4b5a8cb2f581596fa292b5af8a48cf5cad4bba091b45d562bd7f0d12d99a6a8fa0ee9) (br 87 (k 6 19 0xe342ce912e9b891d2537292b95aa821a95ce72b52ac9cafd235855122e9aaa74924721869a294925888aab0f2342d392edc6554445392e53f9bc8d332b2b08ad5c54790c7c90adb0b8293346dd345) (k 8 19 0x9bac254c1d494a4a097ea4c343eb8cd11a294c1482a0ee91333a5968fa221d307ac90d4df2a21a749c73311f82a8296a462056aa324674c6c55a0abbcf91b20a918e33a6b273c08d9a46749c68b24647ce982a8c748e9869c73321a74c6c434e938e6651a37a920e4ce0a869c674e54999054b471aace948d463a6379f10d3a4e39991648cab51a3781438a1a46749c68b0e33a5175710b82aaa4be969690755a46a31118297ea4a5a2faec5aa4674c6f1612f4b696919c674aae8b1d282a82968e938d56918e99fa8c5aa46559d31b0bf415373ba2296aeeee2ac71ad4bf17eaa96b592524dd2388c16da2b27196667ad485a0a689c674b2c71c452db1ae483a1a749c648ce30e9869c73323e5aa5a91a8d729b))))))
(br 87 (k 8 17 0x356173144c8c9122eed7565272733186a26b104893f0d1aa5958c8435d59466a226522a089cd44912734186826c8d35c9185b5485a656198a26b91722e52126692132b998c44222d7282cb5cc14e729a2e5964c840ab4912e5196a844d5ad532d7ee322e93a368997244daa5fba44fd378c889a6490ab5115f8b14b83c92ed12e52946454ce454adca588552d3193c460a4645bc84ad4a455ae61a15aa94845b97eb1738ad2e5c64152d4649894a54a3296c4d1b1198292e96c9dd2bb) (br 84 (k 7 15 0x5c91a2e45cc4e17192265c9265890a5eaac2e4a583a4a227072950abf1275f956489866bc44245554664eac8568d63e94ec3a2855b45198994a3452d25696907122ad28e4f115c97b052325fba4e313a245691e6528c9c65897ae712d83a3e25a5eb5d5944c4b64f0747e324e60a644712e48e859ae60f49414a2d86224656190893c7c854b5c6186554b35fc44e32f5ce355052dcbb2fdd2b5) (br 81 (k 8 17 0x1dc9fa4d7252c1ce938c838b9859d271c6424eb9265564b93a7194a5e91a74cb446493b0cd76894a12a56c44444653c95ad1272294ad3c8ea810ee96a4448a75720752a93ab92f4a54c9d3050b3589c64c97ae704ad4acb8c92a35536738959aecb081516624ad2347e93111172cec288af20eb2b98ce4a6c654114e4fa6a1dd17378c3af911a5a470b24e29c7f24e62b396623b312cd961059ca233161c1c56545a089b604cb24d1998c35721196b94a449870d1ae4fb9d6224eb926d454752139dc62229690ad7355d2b5) (br 78 (k 7 16 0x113839c67494aab083cc5332451138d724b94a5e9d32d083a4ad1484ad899c67489338c7728b113a5723a4e352afc09183cc4ad15daba8a48c4572409d25297b051115894a5eb9c4d9ae197312661a4a9ce0e244ac2bc95a73a4499888bb46c9941d05584288e24150b43596435054ccc498ace598ad828bb256168dc457232d1f4b51174873ab51b122b7355c6b5) (br 75 (k 7 15 0x20e73ac47396e589024cc44e320a5fa5ae9226738e758a5288af40b749c9f476c649ae69126246cfb1383a22719aed10cb2b5221954a898988ca4c912568bb73a46222628cb54b726507444e75885b9aa912648171886a4e8da5696a22d744dd2b5) (br 93 (br 115 (k 4 8 0x4cc445b8ab46cb388a3290ac4e3) (k 8 21 0x17eb5294ad49c5ea0e5a97e55ac452e0e5f8278d2234912d4ab45d32b0c1e5a41c5454d51d3583cb63213738926b56749951483c669229c9527c9126248a644fd02288e241d5a4cad498c641cd263bafca1926ab9cae4126ab2fd725eca52126289a0e1332d24c9392691122bd5585c92707214734957ed11328b883ab56115a29c952b60eb9264b15a945474504ad1cd7327558499575147f24ca1ad47383ae57f111174ad8556ac29884fa54ab28a93a26ad1563c96e8ca45a25a94a345392d4ad48527295114c848cc4a6a62b0a72249314656a48931344912d46924d322ac9147c1c13e7d2548d4c91ea29220f647a7cab3c8b32656b111113c89ca4c45c4522ad5cc14055d950a3c8c35ea93192d4bf589312fd294656515a3d91e4cd25730d0bf569a2e312744d6a2b456c9d33294b582a329697ee9)) (k 8 24 0x85a2283ae491a0f19484e711f989ce990a59898673ac4e33a44c8b95151383a0a739c67484e5aa47d5a65ae519484992c4e71cee33a51638c993a45c932589c6739ae74a2c3e2e4b1264e339ce91324446947ccb5c96233dc674a2c6e2c52146432e0e82ae4e33a4861aa6588b30ccb2ce0e56a0ab9264b139ce33a49e0e748c446a95a4c986658cb30cb383a0ab92c4619ce5bb8c5cba4b62c5214649920eb938ce933848c4483a16b938ce939cfc504516730d2173115b055ca427388b1fce7718994fc3892a8b39d621730d74ccc4ae0e979aa0cb839aab92b4a0d25558885cc45054c88925562173078ca4252ca6a0e97c6448d2f58c861a444bd738a1ab4d5718d574c9c282cb47d574c44b4cb98a330744c65c2d72738bd13e3fb5ce723b39588b930b3109965b9e22126539aa4cae4a539c52972a0a8acb719d31b)))))))))
(br 141
(br 90 (k 8 18 0x14a4cc34b99ae14296b5c9185c6435e1a4892ab123aa91328695ab9243170b34c4976ba3a2b298a649389998a461a4c53f2626791952d32274993394656c3573110b988a431306d25d3d4c96214e6d548a99c83594e4bc451790846cfca55cb9c4ed0b24d4a376b09371c4d24ecb50d16633947192b57226a9dc65327384c53d96a328694b9d9ceb99c93b42d3939d1d549630709129542264ad1de76428b99693973b8c52ba49894a4e4b927241cec5ca952707922579196b948a724fcc42449f2b55e52c861a96891284ad3145693eb3aaeb91725acaf1e53e5e569aa845d22b949e722d29c912af2e55a41c352b8889715aa0d56261224fcc42666244ed24ad732d1729fce60e21aaf49d132b4c52e5c624f2d2770d45dd2c1) (br 96 (br 137 (k 7 16 0xab8ad27c83c0aba5d8d3695e44f95a5d96eb924aaaaba27d27aba765e892aaaaea84bd4193b2f5574b91a9ea629ac1c5d95e67b8c9094293ba42e2cd92ebb2bb6320c16ac6914ae8263555948afd066226aa12ccc574a232d) (br 85 (k 7 12 0x127282b92944e529488a9265295285068651aeca0a2f2b4e5732d0a9265314a54a9cc945e451a294f5c85dac656ae6764483294a6aa446aa7ca0aee622bd3126569226421aab94c5279cc344e64e2ed393555e1f59559517354c55cc44e9) (k 8 18 0x98b0699abca2a630d4ece341c5a5314cc9986a1671a9471c9ce928aaa8a5928912ec1225dcc54528a98a96d29d841e8a47aed73414861a24f692646aae6220c535662a2da4994452548428b6956682a5222b9858909731141d2743486ab285a6ea5719d2a11274eca5949720fb6927caf2e4225792e52250caf3553f312762b55f218694d1224fcc4af2e6220cbb193e9ccc4a79399babcb985850a8aaf2e527719d3230b1ae36114cd14f53948c9ca7a979884f573315068a314354c51e49918a6ad6662263591e6824c67294a444683ede5551022cb14f24c95294a9427ec6a19669c8a1cad4f256b88622ccc5295088d4e646b983850ae6221a3072bc52c950b0a928eaa68a46b9719d32d))) (br 115 (k 6 14 0x464b14c4284a929cad9f828cf73f5c96229ab93692e98c4498a430d15a4ec46ce5724c8b92b5425e96298c1c98a1a96a32e3) (k 8 17 0x68a6288a1a9138ce90b0c4d1d2e52583a22749c6a921a949d271c841624cc8539869525c9a220c5cd14a94e521888a8a8b314e60e445d337131262af4744c4a148c1da220f3134483d04b095f29651abf3183898c1e82a15ca4211d27d23074b8488e646b453113150ae62628497888a52a5c625dd32d262b48b2cc53f85a228983ca16b12e60e749c614ad72e45cc1d13444e33a55229a9d91ab2a6ab929429ab9ac8910de3cae4d198c2d13444e33a65a2c43c8de9aae4a6a7e5ca630b41ce99c82be9a98ac46ba630b3a51338e431904ca3257c84bd5096233ca55c8b11633112d4a539689631d28a5088f5188f4992d3bae48ca960e09996a3ad12e4a0a3b2955454a5b1943626534b94c4cf88857a5ca52265cc35d2ab))))
(br 113
(k 4 10 0x9b9395f254f4c328457c2cc516a50a4713)
(br 116 (k 4 7 0x12916aa29454a6822cd27919c31327657a270d) (br 112 (k 7 15 0x28d272c6a5a4ec68975dc89c9efe9f26e948994a61a53c7726c651f6da9ea4451541416f24f525d48a0de732157256758523d6dac90d4f4924f6d24953d5a4d2125594dc8f2755263652ad0cf8ba3e24aa4a6262d149d858c518b3d526233918a88a172b) (br 133 (k 7 15 0x28e5f95a9c9770d35431525ac8ad48d2ba4952116ad284a5a7ea1afc9297f41139b0a1b0527b2d272a3c8d5e4e559488b1a8f4b28ca90e652c7323d6651a46af4dd142be5f92eaf82996a4a3e5251fa58acad36150d4d96832edebdb2699a97475de473121a1424355b4b5a8a4d64a920c790f331514b5969452750d8290d262a7d1c23d0f7791b0cc7a222aebb2be88a9b2b9684b9770da08af25e4713) (br 137 (k 5 8 0x2ae9dcccaf13e48ac64b95725d47999494a57741143b7b0e4baf6287494464f23) (br 136 (k 7 17 0x9b8253715fd5ab1d0d4f1ae4e8f8c395db449c7ac691f68e14a0ab294b1a253272bcc368de44de4e5792b23d1f61c949b92294b1427d5e619462866a522a2dc4a1b06516e2ad16b9ba876326e4895aa298a8297ebb17f3993a5e15f3b26e9cc9e3f0d) (br 139 (k 5 10 0x4cd434e52243cc49c9224b891509a22d29cd855a4c64aaf1632b4bbbbb36a52fab7a8b27) (br 130 (k 8 16 0x51b44ad14529499a6eae26d79b2a7265cc4529373b1763fa66a2a529b9312b53ac3091224c18d1246867726cc3ab92524451937274ab43529488994a54a4dc9d4a58757508a330c5961a94ccc51da292a1a52d5a19d7f435796327d472c72b1475b2bcb1ad69ca56a3ccc518a320d0e57d0c5b5254355a41a7295b0d9624a6898a86d8c4a537a0aef434cc9badea1a8a94a1a9cb0e77272669daee0af246862bed72724f5b4cd314eefe32e5b55abca1a50e4b2721b450aba4b3799cc6e25853f2bca5cc4c9c9d3b24f43a39314ec50d564ec9d3395c7c51d3157a969f8af52d3f5a49927e9dca6c24c56951c9894a992a69a277313167323) (k 7 15 0xbb58d4a4896a58e6f3b1465dcc4c30a2d1cad27d6315a735dd3725d5e61c9da8b474bd7750e962634761d3799c8c65aca97a764952fbca929489f132832b5292934318ad52ca4c99f2f9193b524a3ccc8350c28667a392f50ccb4f92f2bd5b235f96330d4950c619aa9cca5239bc9c52696a189bd2d339d8ab4de4f1f)))))))))))))),
(br 117
(br 94
(br 143 (k 8 16 0x9b1dc2ee7a2ed1d9aa9c4d95116a4aa344ea4252a6ca8a7aa3a6f3553838a422ee663e962a73fc3411a3fa6aa786c6d3104eae65d9deaea389bc355d1363893a35545a0cb4a0a6ea29531d53c4c4355d4c458a832d25a54c8c9bcd54f032da526bea89392729ba66a786aba6a93f8e868a6ea79a952484d581a231727a6aa3b0f13a9b96a54a0687afc5051d9a84aa347114e9b23a9bcd61a26a5fc36369889b514a949d3d87a5ecf) (k 8 17 0x4dade1e9793346d034dd0f27a90cbd475fa2e4bd5e9d056c3531ad9131138b8ee7f246898d657cab48e2f4f29623abcb7a397e12340d1b99d3c6f20641afe6e51e4e4dd214751b2bf27425119ea9c84a8a81a7a5f93d87a2226cc753caf2fd3743e1a43d138eac42cc9b5ba5e4c54d474d58784dc3d4311d89a432f578b7c4d1b4d5314851d4450325aa6a3a88c5d472bc81cdd4ed914f468d2999278e8545214ce4696cdc99a6f2b0b191a729ba765fa574f8682a5359ba9286a9d2b2fe369790d48d1b2368ea9e1248d1b23691d3c53a932788937152bf87b3c87a5e2dcaf2b4d18995f29eafcdcaf53966bb))
(br 90
(br 134 (k 6 12 0x14f57c5f53ccc9d26b1515e5fd1ca796e2dd7f370af5893a37a668ac5c5da2b0f14126d1913f355f85393a8793e8d295a22c50f27d7613e8d295194d5831f) (k 8 19 0xa1a2650e23514a42ecc956d240dab492b114a5415f53a16f292646b98e2a57311326ba4a5410fac9b68c94443463f4146c9422b292c4c9506ba22264c953a56d544ccd952a822e5814245188992468a1c449314eaf3662a9cd348a909b688cca4a532515ae8a73644455295abab8c569a4454d3255b4511994a36a09922dc9729d1f31cd788a121765f98e5ba1f118acf44a62644e3e8da2e2bd138c92747e2a15e81b5cc722b172ee1212759a5caf87b5449c6ba4f258f85d9931f49e2223f034be328d89329cd94462e2ca4fa771f2dcc745d278a94753d174bc934fcbb84cd4368bf5f4fa2dd0f4dd2717f474ea662368993ad749d0f8a8afb5cb729eafb1c63a7caf2fd4e43d2613d0f4fc9f2bd2b2ddb224a8aafcb343d7705))
(br 134 (br 104 (k 5 12 0x67a3e8ba1ea52844293a9ea7cab04eb3ca724b1f52afcad14753acc50d3a3fa6abb) (br 96 (k 6 12 0x2dd0f0af2fd432de8ea8ac42c5ae8b98e49ccc4e8bf27d624cd178ea822348b8d6a59ac7c57487a2d094cd1a588fa195054e9354752a1264dccc8fa6e87a2d0952b3c5295abb) (k 8 15 0xcf2368f96e8b8d3828b74ca748f96e47c9ea9dae63887c944ce4a90d9426d43b296592d049595791a1f051166395f356793b15e8fa76a8cd5651a4998aa342651167a3e8a93a5da545d96e6255122f753a8b944e2a19e599767f0ca44adc8fa2e63c649b23ed34a89d12ad34650a24450a5a8fa228189a7523288a5a2ce82475194b6ca852542332db2a7aa6c551ab108b424a767841936cf45da629d095f9665d89d0c64d853a35432dc9b4eb3c4d93a87a14bf08dd3d1f5396e8bb4ca32ed72a508b2bd6e5984dd2e57c6426f3343d3a4b94eb75f8bf2c49727caf2dd176985452d58cdd1751d156389731c5798f1943c9ba1e57add76ad))) (br 130 (k 8 18 0x8723ab751d2915abb2269597e9fb1c2b4a53657660854a6a96a268ea9d2926aafa4d8e2ed1d4a52b46d7f3703fadca754cc792a529592b4c52d3061213a52afc8f18f2b9f9154ae8e2a493294c93645fa7b1d4b5294ae6e2ae6389eae54e2356f4f0853651a34a3b3710695d1e461524f92e6497252afc8f0a94d5725fa9e36cf23614ac1356524988da26b935529538609932346d9e29c5cc248b8ab5c2228ea46bb25ccf4555251c5fa268725cfe46894cfd231b34f4d8cf2ec40d3ac12e467a54a52b56e46ebf0f19e9ba261b34f4fd0f27ca7a62a1a6e95b3c8ab5d720faa72dd52569aa254a92dcd52b58e2e5662cd9222c9331ccf4cd8327) (br 106 (k 7 12 0xb12ac4995a58abc4651758b1c26e8f63a868faecd112963966688a1a8a58abcd18f9b231d195dc4c49d8e59977150b12a48f255332268ba9d8e5994329cb35dc243f91a93854abe3fa3c54a7c975d90607f4792ebb325a30f) (br 86 (k 6 12 0xb1504c923e5d9b3131b25dc448fa268b8bb2dcbf87c7488a3b3d0c934cbb8f91f5f96e63a4e8b89922d17878639929929e2715) (k 8 17 0xb70ea40af612ea9236da5ba4f0f45c3467a9590f92c2499a7a8fa1e938cf6cc4464859ac5293253518f58cb3589b264976ba2126799288ac4d99690947d0f4c5138e884c4447d116163a811d49910689ac48b91758893a2f1159513348a1c4532b913d8fa4e87a26c94e8589769d08bc453a2869d4ca6ab9364fa34c59a269d1629aae44eb24d9428c734cb32e4cf172879a688a74b111757966c93651b1540c93a462dc41936cf3644d96f29879474a527253038fa3643e328b8d1176c989867cfc5f9565d95f2f43e122fd1f17664c4d3325e5ba2f098a86cd34c91924956b87a6684c568a3645d94f094651b45d159a8c13448f9b23e9824585f952cf364b368c3d174553314397a2e87c263aa5)))))))
(br 112
(k 8 18 0x8fa6689af471a2699c745796e688ad038a9b2958afc5893ad15a8b15e84b95e439a29d0a290ac13453a5e8c154c7cb109696e4ba75825f9a3298e89b9723f992b51628e8fe5ac7c29abf5a947299291124cbf13f3f08594a7293a6e97a330712956c9d8ee49e3eb71fe3a16f1da6855c757e2cf458c85267230a4eb74648cafe5ac1629c70f4d44e94e939279ea6a43cb74fd2792857a9eab90e5396e5fa4f338e9452dc2dcb59994eab49c21e93b056e53a74a362c2493a6697aa68494e2d4b72528ba6e8491ab129c6092e8894e9d969372e53f29c2c61e8ba12a59284e8fe53d144cd3b551623053a7523e7d4d43053a3fa148d4944e8fe2a56253a6684a563ad3)
(br 113
(k 8 21 0x57c7c9749c135899f4912e56a173054c51a92892c153a5698a15f472272f86a3a4d53d2b51d9385696a97abd1d23a8da6aa2a3248caf46d6a92c9e5ac718a8ea264652d4744bcafd3d4557a268ec3636c156c9b05bd474fd8e8fc4d2741d2d5a82ab3f49e26c747c9b92829d234cd5a5fb1cc18e9ab21082a5aaf2fcb78f94e14e92afd1f9792e2dd4b4b5194bd3f47caf9388d8c989cfc2b65a2b5928c98b2f0a756a664cd25649524f4a94965a62a33276391911d46a325f95664d744bd1f91a3231cbb6495733608670a557976a725cb7125979255c8c948caea4b3f89b1c9692d5392d4fd2e4b56e525254645b9aa3065692cb55f2716e93c7d6b15)
(br 134
(br 105
(br 132 (k 8 14 0x29d2b23cbb55c971624cd2e53d7f14aa696b3d538a725d7629c978aafc2fcaf25c52d4aa692ea79e8a725cb7286cbafc21d7eb3adf7f1632b9985896a292932bd4a5cafcbfa9e2b1712b0a635ab6a191f2f53e663067a1812565eb12e4c14d497b562ac7256294c12829aad67a4a89721c8f50d3d5457659497c0d494b42ed5360cd62b0713d48d7e83ab62febf56c8f9987756cb741d770f1265b95e26d622e5422a27128521204508b629c9742ac4af5289a94b4f43c5894b070a52c6e62a8de44a1582cf) (br 142 (k 8 14 0xfb41345175d4428b75d92f3326ea7ac29da822aa82d0561446665951f4ed835d1335c94a5056b45d2f19e4b8c25da3f3360da460d2c88858a9c53e1cb72b7378f96516f1fa7969978b9504295811250a48a32b1344b59a2998ad2fcd15db061f451572bd3b949374ee3e3467a678abcdd4353ca1abc4dd4a6095d67c7c5fa3f3b99ce491933608c148d6226ea548d4e29d7628288ae4a55144eac42c69e87a6f390de95b059f1b222578d1504a7948bf2dd0743e7a67848d7e67cde6721) (br 92 (br 167 (k 7 14 0x5a93a0f69360ca51f182bb2c45296a252a4a6a85184bb6086ac8c67ca535a8ccc304b1546674552c6aa3e5d9629ba4a8b8a510acf30535416673914e4391e54453a6e638c23cce59e2d6465050560c6c2ecb191a3692891a9d5743c77304bf2be3f03) (br 157 (k 6 15 0x19f675cd4356d2b22a60b1c46ece5785697e9ec5490b3d5b5050548d4e4cd6f1f55c5da96242cf305238d97756e07371332dcb58f8a2a42cf2d4c15366e26eb70f) (k 8 16 0x274b552c45e1f392471b0a22bd7d5556240c5497a1e819071de3e958679634122d250835fad4e614d455218fa0ea723d3627a67cdd0f43890b3d1557d149192545d23879238d90f2aab12062a183154845053940e3ea5a575746c90cdc91c3e8b8b21ea590f9c92324636554b55462a4949b91583a1e5f4bca09169296a731075391e9b0a59ba1e8719ea6a2aafa2e0450543a891b9ca96819518a882ad67d04b46cfb41282b598599a2c22a90ab4772fd3d8f8a6ab4a54f66e83a9c889072fe3e57ad68b7708399f0f9ca968d939545358a85aa0abf12a776142948f8fa1e9b0814d6825aad282c1e8b6d2a2a596a9c887ac5518a899cdd0f2428ac1e8b63))) (br 87 (k 7 20 0x96a435b50c5555f2d62b6724252a7216a58a9d672dd7d5ce2a59d155cc778dc7c53a5647b1c539154863ecf2575723e5fc3c14cbb23c9321cb745d4a4e47b40eb60c227ade5dccd0310599a0739a689b163396781a48d5396264b3e5b4f08aa9a9aa0a889224292a528a55a962a715a4292a589dd572de3e638a51929296b215048117e4a94e4dac65e16256afc649dc9b23e1f45) (k 8 23 0x1334ad3914e33cbc2155d45539538ee29e431f2af0f26e67a1e1215ba0e9ba720f2a741c8f27c7c8526e87a5e83c0d492f83ed745fad4d1494e62cec3aae67a9c5ac1c974d9051ed0324d0e0afe9d915f50548c46e1e3ea733c99a72b755c8723681cdcab8b53466f0f9d85c6d28cd958954c67b248fa0f0522a4dd5181aaf4d0355a4cfa6a4c10a9197682c7d4e6796eab90e8788caa30f52c6791f1b40e6f3bbb8a333d535548fa1ec91258faae346074d4d505162689936508da431f5399e5baae439039b88f936b522d333461f3bb693733d0f2caa6a0b07b18aec3d4b0b58fa4a97a0e4bd258799f4524a9dce49ba1e5dd3b8f99f1b2762d5b765d875dcb78fa1e83c56b2042977454e63e9b99ea727a8fc0d0f17e4794e67a1c9dadd07a7a9517)))))
(br 129
(br 132 (k 7 17 0x26609ba1ccccb4baceaf099afccb4bad49f15ea72460b95fd7d238ab1cbb2824565b3d14d638c71ad4ead90629e57b1e864dd1cb724690a862c4ab14f4d54e43ad4b72e4d530448e9e97aee8e2ca2beb559682accb5354bc5da8f219e9234f535486a2182a8cd52d13596a972f8ac1c4d55353666465414b54b14f96a8323a393351d15515354f539486ae2474753e360fe60a9e47d1e0ed7) (br 107 (k 8 17 0x13a27592b12dcb914e44962ada2aa38ea53cbf0ea1e6fa92b4acb9171f27d361413fc7c3fd1c5053b3322451daaa699246c541fcbf27e5a27d3a46ac6be25b1f0e2a0a748fa9c94c5441d3796ac56e0fe8da5b1f23e2f8de53d1f3f93e4ba9cb0a4315094c1c9796a36b18c8baa371f4cd3d4a458ee2b0c566ab522a27496a4ab111b15af8244b92254e4e9628aa3425d628294e4f9aa7fa89334a42c51e5ccff470d1a9e46a6d3c9ec1e324a5159ab1c6054f29ebba4e3e47d63948938a88fa2a8d23ea797e9b16a5fa0ab74e85b936bf2825aa9f1f16a9f58b0499a7a969519294b57d4553c26d5bafa973ba3a3656c498fe448c10f8b54650519d7c56c952e4662248f7329a2527b226b68a9826f24a5cafe3eaf) (k 8 15 0x4556b0751cb7182479a26497ea7c3c5b94ea312f569925888fa2c64a0a58a751b5a8c95190f4bc8393a45a36b51335f96e4fb04a39d8a2c1d0f306c651412268a759958d1ba2ad483a8eb251483a3eb5176a8a74a33069ea5063d0d6726d3d51d3597ab651e9e32cbf25b4f8788f11c8713aa492a929dc379765297ea715a5896a5396e29d9609b44d1cb7294a75e8a721d675fd144b64aa087729e9f598f896a96afcbd5b13652afe5fc3e76af1514e9518a9155a860b5eadcdd0f247072872f9d9152d43066e9792f83cef02266c72bcc1286bbbb891454b525eada1e9b92f83ceeda11a4dafcacc1caf2daaf96246c3ec641c1369da8ad32320a9a976c1a7888cd45a95e9b2de8ab9)))
(br 132
(br 93 (k 8 15 0x2df1323c6a93abf25a5b91e166bd8c92e4649d5fb3c2ca5097b358c85f92ec9ac6a5d1e5a12d8caa2a1d1e428e9454b54351ccf26aa4d464624696a84b5232bf9dc1c5054e4f98e579491aa689832d14f8395f4b0a72bcb35e96a6aa7b411a2399a92314abf2d4c626b2d48ca12d4e22cd6729c4f8a5296a197d2e8aa7b0714e48b1ccf14a53afe332f2429ea722f64692a660a123eb6bfada4ed2b0710e3b84aabc874ba0eb32fe3212b0724692a7296c4d6f0f) (br 99 (k 8 17 0x1195ea5c912549d284b52e53957450e469ca569291b44d0f256899ae5fb054d15fc99132e6df23a394309791a7292d46b6b116a1d5452a28caf5624ed0f4852b22f43544b74ecf49192343ca0a1e8ce04c259d5b0d34332c4bd4e588dc1ba4459d4e58a564b28e58a1e5f17e97a3264e8ed721d2e25cc12a28c96eb10bf4acb758a24e64ac8eb0487d6d4d9cccc8c97e155bfa7ab4d65951625bdf4755a8bf4652d22e97c8d1a48c55562bf4669a5466a545611845fa44a18e29694741e32b16a8bf4d4b55c8aaa334d29b7d5c4694d583150975ea5a8784ba72bd508a16097248d2d43d3acf) (br 96 (k 8 14 0x25741204bd5351d50cb746c4aefea499615e8da1f5f2fe4ac6497a2691a0f6d15eb750e8e2bd0f41c9f35eb6b11962d450a5cb12249d5f90e26cbf32d5e5b85f9368c96eb116d32e325fa4dae53c872dcbf232cb87ccc5084bd054d11a3894365328b13e8972fcb92844b9f66a25e8a2ca9aa3a5e9628d428812c4284d75e9635f1c44750a8d2dd3a46c8dc8c41ccb44ebe5bc3c9da7232e6657a371952b3c4eeaa4be4650d3b133c4b032d5855d5248cd16ca35d4b143a5cbc9dc8d19a683fafcb710a49a26d741c8995c611ac96a32cf2249694a919a66b15) (br 81 (k 5 9 0x53c968bed727c6a8a55eabc1625cb5d5eb707f53e8e9ea2b0715e49a670f1428794acf) (k 8 20 0xa6c544d8fe8aa7413a975347f0fe8ca2666095469368ca5c895891926a8b90abf53af4b32dc4b87d29d622f45ed6cb387a32cf32c6790a5b9964aa844bd1943d7e5b99e29ccf5ea94254712de1e8a9155f956b90bf538b98a83fa324dafc4baad6287b54295965ca9a25d0f2bd1b58858a5c9f35c35e7aafad86b96e4beae232bf2ac91ade1e56d5e35d0f48e36b1a382fcd755e8e45cd74be7a9728ea1aa29da26af14955e8e9ea771b5381c54d2fac64da36a71bc53a567f21c26daa5ca5665abc25c7332e2e4d6ce2829aa5c9aa94a4d368695afcb72fea1a574753c344bd29ab14b846ac64625c6d4e8538be4aaf4af44b5cbfacead89365c3e6613695a2659996af27cb92e28c93623455d7b58d333194b2f58b02b0858c6ea2bf2dc65949465516a8af22d1bac899a26afa6951685719ab5c5252d4bc1e2ab5)))))
(br 135
(br 93 (k 7 14 0x2fcb34944b91f1309f3b8ae43abc354a52d57247cb3578bd29626710b32fcad57a8a6302aa2aad1126792ebd304952d626132ad344b12d5222b4c12d50e1426b1421fd7b1324a999dd4a2b4c108ea257a569627712e8f57adc5b8ee16b3b8389bced7e5985b92e8f1dcb32fd5e14b391a29117a52b063b19) (br 99 (k 6 10 0xb133ca3c556f1316a1429d454b15bae55f0cb33c67a2ab99d84959f5151d6d25f1589a34274cf2c56f1d19e4549333d5f19) (br 90 (k 8 13 0x5455f23e5e996b7464325361829b1772354a3fb2cbd5b843c648d10eb70be1cd8b5cd06234472dd5765a6d7e2fc609a29b4fcec4ee8e47c3068e5bced360bea29376d525255f81cca522d633b147306765b9fd960879dc552959845c8560a6ca89365b632bf252b3a7abc8f95394aa25455fa3860d4464c54b3a8ea8ca52e9b8af4388d3553e246b147d152c2b9936cb344bd5bc4c4983991a21a4d7e4549b4f860a4c59a2a8d578e2b9) (br 81 (k 6 11 0xb7454999a2a7a2ea50cf4ceda294b18cc74b9047a38ae2762bd1cb745d4f4d82f4a53f93a44c7cee0c28b916c92f51e33d66af) (br 78 (k 7 14 0xd10b797e5bd0533345373b53c1f682a79a31314a2de0ab909ea83694846797e4bce5454d93925d6f1d1662ccce8b92e28b414848a8fec92845f91a38ae4a5b694f44cb32e490a96bd13909e8ecb1154dd9d57147898e29745ebe33c9ca964baf44551ab92b6a20c71332c52a964baf56eaf) (k 8 21 0xb123e94912679633914544d9e33d672d11222d2567a53211922be5bced13516ba354de1dcb721d162a25bc4d4592858cee668bc5467a3e58822d9e5fa6c870954fc4c4ec9f4aa2eaf2e4c219e32a0a612c47a464415651f4bda08de459a31f4cc5f9ac348fa5ea2457972136d11f6268eb3cb14288521d050aa9515e82882962af4a90f4509521632236db1d11668c4c68a2ea509b4a94a46aa2b99c8a52e69651443a8eb396e5cccd178ab045f88b344b14f8895b8c9355170b9469365bac45fa264d966932255e910b122c67b46268b8932dc1bc995759e589271357822c4dccd9ec1232932c63a97))))))
(br 138 (br 93 (k 5 10 0x92a92bf29cb70b52fcc99dc1c5f96a55992b4c7c8f99eaf16a2d4e29aae496860cd59313) (br 99 (k 7 14 0x13516f97aaea595b99a373b12f9da375933d171aa3544b94e5a93e41dab5f3f8911395a5926adb5812733b20e8b9aaa6d451a192b09836d12f5a95a64d65459a899ac5354a4c116ac928e99b54ad276aec1e32d714d4d51a2424ca356a1628d1c53548592b91434d65e2a3552865bc8e8f13) (k 8 19 0x28c2dd4745c8f9165ba2ec19989f0c98fad5178d9074b9332d51751a945296e8bd648383c9fc57cbf3fd8d2d0a4afc9532c52a6cb53f84a9fc9b5bb042be6b574ad5a9568b0c94a56a9d99827cbfab92d4949ad5e5eb514a5889acb5495accd2b16a45c1d2e2c447ea28cae258b5447ee258b2458a322966a64b049d8d93322d1725a5bd079d87e4289db02b992baba924cd171f9a45b216be55c854f91b8fad546d715628c5f9831b5aae4324cf8dc4c4d54d4692a1194690a56b5c5292b45298a2c64ab52d2d3e92932545378cb47d13458c98b959605451aa2de9a94a6aa2ccc51e673b44c3268eaca6b1b0d744d1a4b55f4cd364ed2d52d33a1971584c19a8a719653b5e332f15f50d3564a364ee662b4a2c6d5d61d338c9354ce5b1f07f2356d2669b2e63f94eaccd4b76bc5d6aaf))) (br 99 (k 7 13 0x16eb916f1d08f2be8e3259f130a73fa52b6a32d714e1aea74752e29d1d919822be35d5544d45a8b0451dae8ec8d62545195d9514d4a8a6a8299313256b9a26af4759f1b19e515729d864b0523465356ba3a0feb6a6e97a32d716e6bc7643330539fd190a8b0455c97a8a8f235884bad3514ec6dae33d5f2d) (k 8 15 0x3fa0a4e66acf29c4f9375299f1f0a52bd1d9aafca28a717d698f99f192262dd4635c6f1a237a8d9e8f92f1ae5b8c9ab96f215131f33d5ea58bd2b4652325ba95764dc47656474b95fa26cf15e2bc911fe8a23535515722bccf89c7c8f88297acf20a9b94a5ec7c2fd6a3eac6a22f44f9fc5eb3cb18c8a09a2cf9ab5c2c6a29aa3b178d92f23b3745c4de8a5ca771f0bfa885f4de329ab5c35d7e4b9ac2de3eaba8e12e5aa95291368cb25ae4de3b21998d75145d99f1323e8b97e9d96659505162aaa8a82d45194d5ae47ccf89c6e5ac1)))))))
(br 137
(br 99
(br 138
(br 90 (k 8 15 0x242a4d45432a4958de12b24e9a9acb5494fafe1fc9329d5f2718f93afe4a437cd54d54edf0713b24e324a6aa9184a97cd761d7329d5f4712629d5e4959656cad5367612c8d49d852a3350af53b5f53968b1544912b44895f2db48bcc65694959261d25576aa32d2d91cbc58a9a4ec21a8ecb2145ce1c58c964649592ae883a568d2c3272c3532b65a4e551584af2c295c260b3f08d2c69256d472ecb721e76314ad968b92352751d264bd3f51cb725cab2e5962249d24d5f0f) (br 146 (k 6 15 0x1194acfa5593a4bac44bd3529364b913ac91234b57d535624e9721729d64a342a4b18c99296a46d511a96a562c632c5) (br 132 (k 6 13 0x18ad553460cd46a93a3551a328d537c8c659b25353596aac589524ea5caca9b5515d4b496d350749d6212ea3d35829a9322a4b149daa2ad8b1909dc65315456d4d68e51e4e15293995614ae7f05) (k 8 18 0x64a0a9d2352d26aab9478291693845c1d27969214a55349d2d06b6fc935be76a9a2e1e51cab29290a8a9daceada4ea3c3cfb6b162458a93069f9328d1961e2b4954b92f35d0f55929476aa1dc998292750c56a66322344caad5513305133192290508b41c3c5693a45aaca623591414972ac4cc64c215e4cc3c972ac96a3b551726a95305464de52531545654d4968c5354ca3551b0f15a4ea5c2b65ab9aac5b527c0ae2b0aa30515a58982499b226b2d3658a82c64fb5d13e366a69d8cf1fc9f5ae4e49c9fab864a36cfa3919244972ac6955431551bcb46cac8c4688d4eb265e23cbccbdae414c95c897a8f731bd5ea7))))
(br 144 (k 7 14 0x177435b423ca92ac9d112af29cb96c82a66a87a4ab917c5c9cc53abd9e26a4664a8e9f4509cd76bd0732bd9e5d9414d49ba0e9fa8253b3d292ee5a56d6f33ca72ed298eab42473f4dd274b5474957648c88aa72d94ad49195e21f3148d076c9264e97621e91c9e52d5) (br 132 (k 8 17 0x4c44bd9f230bb364cf546c741058e82ab5e92346abaaa89d9965ecd632282bd2c61ec52334d057a5457a9db226aacd6c176aed3d192f88d5a51183d958a26aa114e5b952c567cb496ab29aa222a2adcbc9fa35652b65d98a6cacb0f162508d94095e6bc6428531adacb2d5ec94468ab444629af2d5ea9a2f64a9d0448cb0f5a51948d625da222358a17abb11146adac59a87d29c2ed814e4a9b2b165ab515e8d8b714f466a24892788c8ca8ab66d2568ccc4a3996c162891d1d5d49c4d6baa8a4f3f14e976c89193f272c33f5d81ad423ba34831723a8fa4b93e8f29c49531a888329e4e23c8d5ba7424d524f96e53b159f0513a3e94e448a95e9260faad93a43d04274995e94e54cc454a444b47d55ac41f56248de448b02555636f62887cc53f21e8911f23a389197a44aac9d262af2c5b2d5) (br 135 (k 8 17 0xb295d9d996a4ca58b452526ace46a95ebd1aa8ccc4508552dd5a2b52a389271835333d8a48daa53d8519e6ca524c58b5d1072b57662ad6329fcb4112a949db25d8a915e4a972d927414d5e3b9725096e4192ecf11e2faed7a948cb17caf172bb4a56a1127d046d6d6944a7e91d3c51e9e5f464a7a3244a1ca7ae58b2524e5b93f48d312464fe5a4997b073058a3042f60e9f9832d4a51b48c4bc95b22e4ad0b58395ac5282198ae439224fadc91a0ea95d94520e41d613e95b54cdf412365d8ca3bc959f0515298a4a0fa92aa51912d52493a09415c4c1a7a4ac5ad8adb15622b39723262aec9307d595528ce0c5f55346682b5a4a54e9f5b2bb6f6c9190a92dcc5466b74123325678ad29e44a4ac529ea09aa92c66531d) (br 141 (k 7 15 0x49c4ecde0acf28262a233f30456467c465a9893f33e6a53cc124e4fe6ecf27e9782895cfc5cd2da09574f92d4419325475059f9574be625153b276a2dcc2824f94e5ddde0a4d63b370a8c9539828ae9764fc166e64cfd2f6784fcfaa990e97b3d2f6526a26e4b94ecf2bc4b99f3f16ac1829aa11295cfd1912ecf92d1c97a8e24e8ca8f054d525474c567a6329) (br 150 (k 8 20 0x53d1126457a9c31545a6a2e33d23888bb82a4b512c28390641e6e4b93760a4654d2f27d4129c752c45baed5a48c9741c33d232a96ead4e9375055382891ad4a9c14836293748dab290cf25531539323562e2ed1612abd19ea791e9fc143aab446b14fa19e98a9c9945c4fe0a5688d629f44631517264505518298a7d169632ec8b17a5698a7d1b8c518a7d20895354c54142dcbb828955e875568c1629f4962ed3133d3f27f270bda896288dbcaa3549541456906c509e5da4e4b9f4be4149712e46a0a7d3485698a2ee0b07304974c48ea4a82b3ce62c256cfc4f0be8c9fc369834f23c568fa3a91a4aa0a92b3d0e13a6aa34a1183052ad5ed9) (k 7 15 0x3548c8d5a0a471d4a41bca3aaeaf4fe824fcaf4588b275512bd4f0528ea79239fc94465475a8b54c66e29c7d2fe9f95a4e5314fd8a2f4af67d44a28af25cc14fe82d919e9b92e50582282cf9ca8a91a63290cf4fd2e2da47478285e98a67c445460ad94c46c9974716a5698b299a844a6e91a632951daa16a64a32829194152f510cf4bd1e4b27)))))))
(br 108
(br 87 (br 135 (k 7 13 0xbd24eb513194a32d506f13fa9add2709b1dcb3a9956975e859d4d1b4a4b95a91949dab25097969414b64a9c861569a99ab41544a3aa3394b64e26cb714acf306530506a9f46fae895234ad35532bc8ab354b95a8d54b64b1508725d5225d364a492a2a52d4d6e356331d) (br 130 (k 8 16 0x29d6351d1b16ea393659cfc2d37960d51a0a6a5a4b54568a9f85e96b5315ca10b55ed048d1668ab54235728d9aa8aa53af2a294a7e8ae6c8e2e4a119e52a2acb16a4cacc5f22a7718f4fece17afe1fd662f8efc30f6338ef5f2d85e976b3129a08d7afab4d4e72a2b3ca98beafaa24dcfd153786796660ad28aa7f5313a3e96aaaa5228d05892a64ea352f2718211b5868294a8ea1b3ca53064e24ecfa2a7e13b272ec47cfc5ab065a26a48d85713062b1f) (k 7 14 0x5c9aa5ea8a92a2b272dc9091b2e4ab92942569855a55b4a509235312adaa8ed046a98246d114751527484a5e93a2ad54684ecfc8bacc8db05155a8bd32cbb4fcb724eafade9fb3c5a96e60a53174b8972dc4b9831755cb42725aa5ca7b7939505514b6c68d8d5166529ab254564e24b27a79255450946c8a91592c9e8e5b94520493ca492c6d9e3551d544a7cb50949e2f19))) (br 141 (k 6 10 0x1bc4f1fd4f25a50cbc988b98ac7c17aa9274a529e0a4dc8729d1a26b1d2ecad50b3c5da3a96884c15254759f0f) (br 135 (k 8 15 0x14724c6b1fc294ad3c952354b94556abb1665a9729b05b6297a3f85995a7915a3b8ae9b9bca15d91a4dd5f1fd5611ab92acad0de3faccb12f53651d3765a3c1368cca56a425374657a4dd3948d290febb8289b32ca3a469faac5e96a599775317729928b332cc12ed198e8c18aa5c16365328ea2c56a4693a4257a6282cda25ed949d1314a702276722cd1fae976c55545da3eada9e4a53768a963a13a5a94a8e9637d27e599275296a4e98b5314a62ae42ed4a6296b299284e95c5953a5ed044e97a52c744e6c25c8c19ba360a0bb528c25698b5d1bc62a6579156b54962ab72824aaaa3a85864e9ca6e96a534124694b4493c260a294854142a6b72a5199ba524eb4482aab418e8bd47459c145b8b132cb32defa9d0ca3b8734dae48cca64a265794962acf) (br 93 (k 7 13 0x50a0457354b920a4dd4e9184b4d5a7a7e875a9421022b9fc3fca53711c8f1c52f0729e9f82d65a9caa33f27f579b850a4b4f57d3f1029793adc2956a508a521c91558b528496aad4e47c7c4555a5b94a2960a16e478eead2952e2b542cf) (k 8 20 0x37915afc1d174bc21c2745e92a8a95a8f09b5e91e5a2ff452764613ab73060a2666e9712e6767896aaaa0a5e5e2ae3e5842d4ad96a3a92a5e2e1225e8b54da5c5aa0aa3a2a234a12d4feb78384e5158f9814e66eb712e5b91e3fadf0745cfc2ccd148cfe2d8e62f4d14b86094b05464a12b456952588b14548e9717258b2c468f2378a5284a92b48aac4cb4b837a4673278bd3fa6c2960a8c86f20d29274fe50acd9e4163e16a9bc7ccf082a0d9e20d7f378a2cde3e7328e4f0d59ae7ea38455376720c6b4dd9e971054953a13a62d04b1a2a527f5ba2e1aa5c86f4ec1491a6e379128d046ae49dbd8b9c985f4dec6b509d67a0c11c4b56b234146f285aaa2a522d437c14a148d3a419fc26ebd2cccb408cb2b8a54ea5d4f27)))))
(br 96
(br 138 (k 7 13 0x2f6abcb487a32578a9c3d635b92e2630f939ae49e0e27e9495f93a0f052ac83c66ba8b25e10a65b5e4e5b89f2dd5f325878f8c916e8fe1c5460aaad767e13a55a5c34a0a5891a52a7c34adcb98788912e730fe49912ab11ab95784bc9c4b5194f95ed713e6bc7e36b50ab2d4a5a689d4652d2acb5ac92d9a896b5cb733e0b09) (k 8 21 0xc51575dd0e9b8ee55d4710eb55784fc7dae24c872ecaf25d9f051a294c7425cb54d8fe5b89f1fd4d2dccf6288fa52585394dd1b4c5a35ed674a4c34123e5b844c7d4724d3957d3c9697662a52d116e949392dd8ab58285acb5678c9290b762962678b396f534dd615163e464c594d04628524c341addad6f15b628c5948b78fb4427cb78f9625d88f976b76283da7c97b7a2e3b0f2321535a8af33e3643d8a8bca65a5ea6a2a4bd5ec9497662adea8a2c94ade62aa2a3d3c9697ad113a5cad427e3e2ec975789767c6e0b2705056e579172be3e67af66a9494a23f355a856ca63b2104d545b7b3e0a28a4eb3e5a5896a33cb76285b91b54d415dd9f052c4b53168f09))
(br 132 (k 8 18 0x43d2729d7a6aa5ab1096a82972850549cb914f1b107a2a365cc3d7a1665bc145ea4f2d4e90552b3c4f90f83a4e43d2746d9e8b94ec511a558b782a324ba37152361ae9727ccb29cb721f5b3552d5885be5a87c1d2745cb729d1b628585aa62972a72dc9746e2ab51aa08cd1c7749e1ebd32ca53552d58893a7ecb09d4fe0ab92dc659732f8a826e0a4ba5a87af42057a8da34912645bd512568daa60a43d0592a744ea845ed275be0a87ae496ac482a948ca5b1567abc4b9424556f17aa495f479396e4b4bd08727daa3993a5cad48aa5c5e92d4bd8a2232d4d448e22c5b793fa3aa28aaaca183854a4e5bacaadaf493a745bad45a9525ba4eadc1420e92a3d7ac515228ebd8c89f62a4ed52323160e4b96e3ba4f2d87823e0a4b87d46d3550af45b8e29d20aa54559ebb) (br 139 (k 0 0 0x0) (br 135 (br 90 (k 8 18 0x5da2a4ecb42a577490a95d8fe62a14a10fe5498a931159690a49aac9b24a8291b275663e9074152546d4220aa2a33411454d4a43e9c482a3294a4492ac58a2a492b15720fe58ca5211d48d29448d1f62c1446a4f2568893c7cb1465150ff296aa7c568489624d6285891b2d688ad25246962c502c65b071b4899491a52a4ad134846952732ac399a48a9129128a55a52a3a6c4595682a95964dc9d25a4eaed055092541429aed7ab7126495765e82de525e9564eaec8d9685090ad12ecbd5883293a5591acb2dc5593abb8aa5c46a0a2752725d36569662c433a4e4ba744baac47e4ebfca5962750532d721665ca4c9d142b16a8b749c6aa5ab12cd7aaf) (br 84 (k 7 15 0x414a51314e521475125693693af48e96e52ac4262cb294b18fb54b908b26525659731514546e0a8ea3220a8ea2a8d94c93a8eb0a6cfa14251d3659d4d8b5151b92932cf0b9a0a62489a223b412e487294529f4478fa4a98a5697a9923b4f11e3f8ae4f90e2546b5bc94d13c9271accf19f3721cb31aabd90523b4e9b8ae8f17ab7378b710a6b1128f558449a30513a3aa54ad2f542bb) (br 78 (k 7 14 0x1472dd2725c55ac57b254a433d7a529930516682a42ad0b39391ad50aea4acf2f53925d6f1d1aa6485c8534d8c693b24d592c5414f5790e4f9dd0712eb31ae4e4547526505252919134f08f39af4b12956e16e1b9bc8712524cbd368328f2cd8abb) (k 8 20 0xd54651d1772534416e5464ead2f59e58823d5ebd324b10872556e34632ad24ed520e264955b93ec55dcb4515763a8b78e91a528bd14abb9288ca4ebb6ac840deb2a9aad4748d414a5679626a8d564af20b93c89927d562b4df5d5d82e55ed53164b15156528c5414a54f9190c23ea2a92b14509fd1e4b47f1c59e0932ecb149d7a4ac94ad4151d2af2d15a92c555e850bd3f8bd4983163e316a241d2394cb493a3262a1492a3a6ac84254ad2c6ba64a4b155da2c254b12959e829922c5aa0b3629425694a6a962355054cd741dd6e938b7828b73258a6ab441bc993258a529ab4f5da442b59e499665896e136cf5e9961a25bc1449d5e1f56ebd11d225418c96ead2957697)))) (k 8 18 0x4b6beaf21c9f15e4fa5ea262a53274dc4dd4a49d379fa62968ab4c4c94b55f1f14a2432d5149756868d147f2460a8eb3c6796e23ebca0f052ac83b24975385c58aa8c1496c66ba2de4a5fc17c7f5392d4f9972725d1b51d3f1629f849a9c9732e4f2f12e4b44594ecb9392d2c5618db5c629725da463551b242bb5391b6bc7c4fcd796a762ecd749e3e24e96aa73f2ac6f15693c7d96b75a8a7494ab0bb4f8bb21cb946d4e1ccb92ad1b6b92e5bad55215a589ab192ac49d4725d4f0525a4eb245893a6594e8d89d29cc392e53b2e4e325059f855c1426d3a8d956c98f89d2ac4e94ec96b896992910c25113a7112735e32b1233216a89d4155524d7235d1f5bad55f15)))))))
(br 132
(br 82
(br 139 (k 8 15 0x11b1b2b92968c88ccbe6a228b0a36acb646ca3735274d2bd2c42fcd3466ca23d625e8468d297aac5fc6cb99ab144871ab8afa2a2b127e93a62d94ce9aae8d94ccc59ab549397247a3234e664e89eb4c9d5385fb04d36288395ed32debe9ab1929f0f6cc74196b72bca72d45aa5e96234a90bea8abc79172b523b911738727a83a637d2ce4c6a224dcc5ada4a6a3b555f8a725cb712e95cbc49afc46cd55f96e4aabda611b4929a4ed0e4715) (br 131 (k 8 16 0x9396e50c3c5d94260c64bf0a95c9462f28ccbd2b49d3b1a695d959e2fd55464d39e8b923c5cc8c939a70f2a6a2c65b31d11e5c85cb3d3d8e94f350bd91a568c895a4e934ecbd14e5cb663a2771d2f5279a85ea6a95d6c7129cb99eb14559825085ca4ebb9a962b51214ad19a293aae9311b281c642cdb29fc8527a684c4fa2eababb3166a2ec5c98ad98eb5412e5b9726c982b533e96292bb25c9325e98c0d555f92b52d5950d394f45f54b95a731d534a1a63350c14c5b2c0b1e8183712ee72f25f27699314d41774d6ca7b2f4eca6ab26ac9e3315) (br 135 (k 7 13 0x6bc772dc57a3c2a59e5791f671198e9ab970af3ba8eaba4e5be2c2ed0e5ba4f7f1054d8ceab93e27d0e5788734caf478d92a4c133cb14bd6c16a51a6d6e3b95e34c57a1c579524eadc4c5b2519dd1f4f27a8c8d325c9d2bc2ed5ea9928b95a8cf2ee0a33d7a1a72523499c65aa3049d292bb2a4bd62afca295e2a45cc9e3a5a8b55e860b3c93b660a365aa3058acb) (br 147 (k 7 17 0x11d2f4bb29eafa7f531825494269ae45aa745897a5c95f8d88d25d336a93a526de354b52e5232765e0509e4856996a5dae48116a5db549da796612f6996ab9274d5a18d565a9c2d45ab554e162d520a9d6584eaf4b532cd5599a6af098aaed35c93a1a6b92754e418a1465661a650ae54b466560a7b053a4091d5cc14a146596cf) (br 151 (k 8 13 0x32cc12ac8d28465ad46a90247b4c9ea929984dccc4faeece4851b15b5fe4a95d2c579265097b1948e8e2366aac43988d6aa36931698aa8e99a7a9d23a3ea7a2c9028d93abb4b89d2e4bb40c428856a90248636d31154651d6aa7aa2a364eabd4e23315232b12f42d35151d196a8912758a4d572bb14348d198a88362b04eebf17e4192e2fc9593649a5d526c8bf5d9425789753c5c91ea711ea2c9495c543394ec56988f46e32cf) (k 8 14 0xa9a8b252a6b794eb0c64b38ee53c8c2fd4f99d1c69976998b7c8e9f3b16eb395e3b85c902d352d33a3cac4384b17c872be565994e2cd771559e97a15e8d54e0b471a64e95ea7a7c6c91a3653966b9ab64ac5994f1ba7d5c2be5653c5ccae468d84fd9ccf2cf7707f2be562bc92e7e364ae4747082ccd3a5899e5d8cf2ed3391923819738da5c90ad28d9435a5519591b818bb9198a871421fc9748cbd54a065aadd7f3f))))))
(br 78
(br 146
(br 135 (k 7 14 0x13f5348948c7b0b397d58d33cb99e97ada6c4d9ac1ed1e7720c2a4bb314b7448bd1a47724ca15cd2d368bea347f26cc7266a92dcbb4b82f6fa5ca36a967afc4d98a3b899aa52e2caa7a7b7d5158b5b97d3564e49caf63b2c4d8ee2fc77a389b2a52e9396eb3) (br 147 (k 6 10 0x13d222909a24ad5426d4fa89434aca9d3ccf9997754e8e1a4c0a05519ec1426da93452b50d4fa38b58a831c695e9b2a12b2b13467b2d) (k 8 16 0x12d454999776712343ddc8e923474bb6aafa8da5c829332ee468d9055c844afccb57b1c82a465f4b95f966b718ecca8aa5a465f8366faa298f239f92320cbf9d85ccfc9f8eec795859d3d2b25cbf8db3c91aa628b4d5955f56553475312bea9a3a979984154d81cfd3346e7a4ad1b2bd05678bea366aa5ab12054d8ab5c546565d8d5516662bc9721d2b8d9051b250a1c5aa0ab92cea18892d50595a36af638b145458a2ac9a0ac727e518b14558f230d3e065aaaa9631e468accc52ea2286aa82c6dae4ad230bd54afcc54159f470b9514a697a629aa5453da2d7d7e45425d47514b95f9af4b5a85a976bf364958ee67a9e5cb1c63b5e4606bdf4c7c0858d955915e61c88d750e4268af458c54207022c742c88b3909a2d53165b2f)))
(br 131 (k 8 14 0xb1163410b3a0a65110b5538b52692aa284b99e51a0c5044231a8aa725536106958b55149a93cf4cf6b972bd0cc9a24a9532d8895d1c459444a94cab24c5112e4d15e89117268af498c468ac51521e4ab0b24a9a45c9a2bd1828d62962554c55146397765678c70e25c9d4652aa855142e61ec56c84da4e5bc3d45314bf17e63ab653d54aa98b419ec7440e8e50d272a57618eab1665590e792fc8d628972f4b32c458ad5b2d50b13045992a53aac7920e5a2ec96b052e25aaab1c40952bb23a2c6b2c15f98516551622a6a556b15) (br 149 (k 8 16 0x28e439fd1b2a2a1abe972bea198ac10c555c65d7d43bb88f28c41996479473f9d84b4cb9fb143167f435450e4cd432c4d9545474e69ec729e6593da8abea187732d4f26650aa5435458eaf1965c8439726b1dccb63adc658b917acb5b9364b4b751eae17315af9232fd8a4f6a2296afc15235152d2fe9ecf0cf8e91d8a8cb4cc5cabca35b88aadf4a2b65c9ab15486be455474f686456a2d716e3a90a62888962bf162b548e2a314aea63156a8419975f314b7968b7314a0d0e3b1705f55e60b3b4b296b548e2a9ea3b2f1552563a364d518e679156bae463dfc66c97639ae950af4b8b63c93350b2c8aa8e59d9e838282bd3f659733d554d5155889626aa0a9ec556a364d118a8aa545bdb25898aa5a2a1de7acb22e3ba0e5b27) (br 152 (k 7 12 0x87cb435d0626972650a1a0ccb29c53e165a7524e9525a152aecb53215251a6c5f8ca96ae2692e57a1a2bd4468ac50d946927a08d745d27aa965ae921a29471b299c5d3b1af2317f0f49e5ad51961770f33d4f40cd79194d51d5129e65a87339393f133549770f49e230509dab65cd7d4b297115f8b4a8e99a2e46afdaa13f6ac5d534ed0349d11968a1c9d3b0b956e7e6bc0e0b15) (br 167 (k 6 12 0x4cd3b20a37a972748c3653393c451728288896a1e8da22b525e99a365ba87655157a4458a15ead936478a165c3cbf2ab418e8c5adebec9d112831d14e5cc6e0b3d) (br 170 (k 7 13 0x43d6e50445444d162c746294e6bc6c17262982cb828a89a2cb3161e5a9af2748456e232d1215c55f565059f8bf26cd791a7681a8e14e639156bdbc5c9516ba7c6b9773f20a589aa8aa5a5aabe4e354a0c762f43) (br 173 (k 7 15 0x18aafc3d034540b5968ea9b2da3aa357a42aa28a9414b58b17057a1e9b2357a2d6a262a2b2f1655161ea0a0a2f4d162c745b55f5aaa242b0aa29458ec849f9150eab3c765ea3a76818bb919414851d48e2f43) (br 176 (k 7 14 0x20c1f47321c9b41915314cf53972bf0b52fd722694124f0553d9c2d5455ea3a62a2a3325eabb274ed5340e0acb14b4b57a2d48f57481a0a8a8ea2a06e9fc9d1b82b5c8ba5e939215fae68e89550915446d22231547646476822669191d264d58a9b29ecbc304c52d499444d52be2a9ec9c355964aadb3f9684f8b96bd4b57a7f272a29f9aea3c8cbf4760b43) (k 8 17 0x51c9729d172dc8a915475050e6c5388c74195f544b75c91733d4e454a157c5c94e9b2da53b14b7d78b9abf4728e8da6717d191506d62a0a712068d98e8329c6096eb9cb8a3abe5caff1718a8aa3b2fc5afc14e5fad4c72e57a5163a62a2a2fe53a07278288bcfd534ed0317a8ea2a62cbee6cb010c851b24253cb56a2d453a432d3a90aa2a2a8e862ed6b1a069fc9c2e64f1b82b5c20a5cadc8ea855148d7e4cdae9da0618f23a394525b1518e5fc7523978c2c54d52ecc5345474f447539448af1fcee4da7b0505470ac8abb6f82a3a968b547425edf053167b4116a6aa5b4b15151d15448c73b93668c8e4e52c8ed05238bd0c8a9235063a2de4fa7f2735d4782a8a18a3161f2f0af43d4b5a98b274451b14587a831d454664bd31ca0a9a9ddbcc0df64e49d0f8ea2235e36a3c167b67)))))))))
(br 106
(br 153 (k 8 17 0x8da474f29e68d7e29d9c92a2a90d0c8acac2d596136a1a065aac48925a8eaecc55fcfc5a94e59cceab8b54ba065d825d7ea3d0d5b59d612861c521ad997192374953d5e2322bd7f5b5844b4af8cb2c2be3265d9d4f524539961b95ea7d0d8f2f1518c855a2aa79888ea5a91c6457cc5962c4c52a34915e69cc57e465554551d4c6ce11597abe43a9caf1a64555e9b16d47752b3aa2bfa188f2fcaf95c5c2bd2f2f51d16157a5f4353891a62a72be9e25c97a9ea72bd9695c9c659465c95e32ca32be322c28ca5ca4a4b2321d6a31d5625ca68fa48ad4479364887d2456abf588bd21503448ab22498c649888d4b91248972bf498b1232bf25638962b52c258ae5318ab5c49523d1ab625c5ea5b25173315f8d617f3153c4b9b25a95ea7c65970f) (br 108 (k 8 20 0x7b2253125cb332c4bd0ca7adea1e0c98a8665c545999611b19539362a319506ce176a72ccce3b8a1a9ca1a325aacccb93aaea78a755c59c9e7649e568dabc296abd6d4353cb3166a5c9c93cad3b46d5f4712b32e4e8dcfc658cb2cd5e2ac974791932d5b53d3150c4c69a8ea33812b665a866329657a628f53c5c06f2f53d3b46c6992ea1c9ca7c5ca792c58912552361a696934638b97c911a637a0aaf53844a9f2f45d3f47848aac8f27cb12bd21958ab2bcb165b1c2c4b30a74d8fabd4b84daf4b34197217923d2d5ea9cb946824c9962a9c234935390e4aae4b109153b1da62aa96d045397321151a6ada8aa5a7114eb15ac1c2c64a46596162cb3b9063148e90e57c65662c4bd2d4c52cc58ae60f0f) (br 138 (k 8 15 0x1519aa5b1718f3f2468ea6a2c65ad730b272d29692d47496ac7224b50225ab1c09055355da8d0c32e468e92d2a34993a062055197d849fa2e5465f5b0b16393e2c4b32e5052d5ae22ed35f9511a65a86997d3b96ac55f2b048d1ba3b5c4b6ba54cbd27588bf2e48d2a50235d3f1695465e93b4ee325097a46a72468f4accb6392d5348d162b53157e29a3ea5a46b1cb32fc58ad5ae32d2d93c642354d5a93f4ed1d4ac9da56c75f84d5615a95262a44612045d95262ac45ae065a4ed0316d58ac32d4d6325154d4654947426d62b0cb53549da7072968ca0a69863afc8325cd32966515e93c65053e8b9166a94685dafc1a4af97a2e93b4eba5249fa4e95d1d65415534ee5b31) (br 98 (k 7 15 0x1234ad1d2e4b149c4c54f1743c488852454ebf17e93a7c5989697aab2cc9f83891264b35f869c1d4e93aec27e0e93a2f031661568f1bd511fe0e9393e53aa432d2b2caadc1d56234b123c912657e116ab24c8f2657a2a3075d84683e30afcbb2ad3e20ccb41c9121d52030a34abb1af2389a446a0a9153b1c1a7172cd4e4fa4e1668f20e1ea3) (br 93 (br 168 (k 5 11 0x43d1b49d314656d4152520b5d12749a0657d3429e4e25ea763857ace1ebd) (k 8 20 0xa983a863b96653a4e2657f2d17ea1a7e93a36af40cbd17d5b4bd1f5554749897590a3ba1838829a6a7938a3a9c8f639d415e972ac9927c915f92a5c8bf25ca94796693ac41f45d4767681883a1e939f4735ea245ed9f58e5ea9a9e2f646819039f8bd2be1e12183a8692cb54920f0317eaf16a3a9236d0a92465a57a063d174a495e819f55d14e57a1e83af68f8d14f2434783a7e5793f81a361672d2f4af2fe1e93e0c4ed4e1732f5fa068d95e9f9234b45ec845e9731d838bf1528c9a7074961f792ce4bd2d286a5c860e5792f54d8e2f64681a76a7a7e4b4bd4ee1e59d4f15e6397f4311948d2196a065ea9307a3dbc08997a76a7639660faae8ba2465b2f5fa068da7e2fc1dc878cace1e2aa98cd4d32869ac8d0f0b1968fa5fc77655695ec660f65)) (br 163 (k 8 20 0xb52a5070552157a389725a95268a0e48de4244a963841b1cd38b85f2ce5e9d8918da0f65125918bdb48bd988a9598a92469a83d4411eaab1c852bc389323ead63240caf2468628d3653c6394655a3d0f2bd5229c4da5659a5d0f9394d48c4d9ed0717e9769ac46395e5f8bf698af2fc8f3454e6125e8d853cbd4f93a1e81853afd0f23da623c93a768da9d8e6b09b5a8d7548ce83a1e3b9a66391e14b4ba366998f2f57c639465f23d4e7502faa3354b53915e69cc62e92841b1d4b28cd391a768d8a7a86b52bcc718e9793a0e29c93a6c5a98e68d0c26c91a9c7d5a90346d06d71364892e2456a69afc4fd0f5a9a7072cd627f10a14eb52a57a81a2493a362325aafe1e59a0e17eaf34c47b1ca1a97274ed1b41d4e93) (k 6 13 0x134b7a06c69f459646a0a336d057cbd0f4ee320bd40d2f1943cd393893c0c938386ba0f1949d5345da598d3425e87a4eb55e8fac68d749d3f5a69b255744eebb55)))))))
(br 130
(br 107 (k 6 11 0x16a63aa3271671b18f230af63a8a8d90a24e5792a53b1c9ea568cc6cab5a8b528681a4ca75cc54234854fd72a2a362368d489422e5235145097e4b97b1b1d48560946cf) (br 135 (k 7 11 0x475392cf234b5272365c9572519f3130eb3aae48e8e26cbb4b8b34798f5b054b1cab628a918ac1678a913254b1492ad576bf0b53058a495b23156167b2ca2ade8d8bf32cb70875496e8f13e559526585f47b1d8a4f52d4453346d2349c63aa68dc95b34f) (br 147 (k 7 14 0x2e5531234ed8e31ea60a69da073d5c93d53e36a713e2e6de67a0c2bd4f8d94fa9841cf572b32a66983e96b155c91b20d612e260ae59e33c6c99e5e92a62ae56e57cd325c2e62aa38b92f5b267a0c549423995e4716a5319e5f0a1afa9e579dd8f2b029efe7f53c9f2bd8e2f48540862a7ccf2bd72cb1968a9762a45dabd7214fc3ae281ae54e364bb5445ca9ea743) (k 8 15 0x11aa9264b52e446d524ed035ab14b3aeea392e40d8abb0ab27d8a27cab204a9284b95d92616b155e4afb144795ed917e609721473b05bd28e2730d288a1d8a2bcb7315b33f9585c8874ed8aafcfd7909f62afc93366ae16fb3ab63d96fbbc8c9da9b332471b5393348c999b32b08f2fd8a9e9b2152b7c8d1b53d1e9e65b1c55cb76994634d5f638a717a3ba56c714e63dbc29cbf5ed16662f4bf24a96d3c3163292cae8e30f4f454bf11a428afaf98b2b9f8a28735bd2b1dd8f4f0c72e45cd951a34d1e464aca72ee4acbf1dcafa38c52f54e1dca763d3c23c772fca7a7d7c53d5c9594725cbb5f88759cfe36cf))))
(br 98
(br 94 (k 7 14 0x246d911e5c9570749c6ca0e93adc5996e83c3ccf0a311aa7918a888d98c8cf20412c65a8da092b20c99131b1af2a72c6320c28d2547d22473558b116255b2c589570787b1c44926559720e68f1f48920c7f879368399e53aa423cab6396e4c4d1111bc88a254b6ab1960e48d3122455c1c992a4b72ce1e39aec4991e4c8995e48324d4e20e7d1b48920ca7264399569b5489b4450abf) (br 142 (k 8 16 0x15b4cd526c9770f13d83aae6c94e63aac26d524898ebf14343e0e93b4c938a326cb320e1e1530f32883c3e5a3063210754d84d1305a60878398e5bb04d118f115586ca4581344f275176519b2364610e9822fcd319459c652214e4da44f22aca3364c13e85d98eab4648317663afd122aca7043c1d5687966bb0f68ab4d2a6910a0e292a257627d725b8bb4a90f50c9da2b071124452542afccb548792a4852554e196a92148b2e65cb05365d1124195248946608a923691112c75f89520e5fd8c13e952a6ca8aa7a2f1c45b69ac4428f221e99aacb946d8220e41aad1b45869ae434d3e5894f1b4891b5185f9625c94e3c9226b11943eca24eb62fe2b5d2571b6385c91eb728c87aac48a8288a9db28d) (br 136 (k 8 15 0x34d0f1314ed1bbe97d49e4a15691df62a34c28afe6a329454956a17e5acd6827d20e4c6fac689fa0eb534cbf9a92792a3452cbf34e2e4c45ccae0e678399a2a59773118f2587cf45f91a6985a9a70733d0fa2aa614e8d0d2b50933691a4aac4d92644197ea90da5492a551965f9074f469a9d4320cbf3497c6592a46969564e2c7895bcac69112595a865f8b565a1d8e45cbf43c5b66a689522ca7d16c7326c874a89b21d4e1c487ada7b072cd572d) (br 154 (k 8 19 0x2eca9becc49121c5f9c43e9221f6633d14121c712ad193ed74b31724d10e5991749e822ace32d083ac69924c9f2fc83a8c4b5413885ebcaaaa7638ca16d6320e871cc9b2fd5616e4994e51b1cd9478264b52892260b4c938e3412acb9a626cc8d7213e55afd2b8d9668d0e65c931144fa3889f438b90b755a36c122c559728dad4388c260a82c71235c8e6d9469749e89a0ca791c4fa2cc93aa74196847a7e4fa5e5faac958ee1c496de60e4797e2627124693d8d4ec724f5325659c6d1a69156345a68c93218e47a372310391aad4b122208c2609a2d34651a2d519264ba4c4da11a2eb44c14c6da52c68b4d194c67a09595a0e65ac659b04479c65a75) (br 160 (k 7 14 0x2c218b2a2ed7549172e2927a486cd84b9aea342a61e95a2e46895a462c92a8d558389f45fa1cb190f7d074438b4498516ca358ea98bb1491649546aac524591b49546aca22b1d5334cb45f55641d6f6957d63aa631cb946d6b18c8f9eac4369274caba5745946d542c91bae87d55cb336ada4ae5b45) (k 8 17 0x4945264abe9a28d12363a4a469726d29292db41a73b92d74aed54b18b624a95df45bd2bbeeb4fa59abb452da2d51a27245eba1892a54b1d531528f968b7aa64a9a2549372d2e6aa263495756d1a32da298128cb518e69b0260d743119e5991760d24d19ed941c5253e89a0d66cd844160471968a2881afca3479572d26cb2a3232919515254f438d245ab46fa3048a7d25a5a93416c6520cbf12c5517c916388cd8c656545b2ce8a244738d9b5625f53d574488e32d17d2a4d12565aae84192a48b1c2daba59d151b36868b4cc12d67ab105bac65aaaaba9e9513464a4528858cb53d063aa6adac65aae8b59ea4a450b196a4a9ed9595348156a9045a4e649558cb457e922c9a33d1b4eb59))))))
(br 138
(br 90 (k 8 19 0x9209295cc88a54a3454df44a8a354aa72d02a46d2558e55ac7420956388955ac702b08b1a8d34969a4929074657d20e6db6949236a9b336d5f51a24a8390749e32c75848ca0eab5169a34dc49297d18e2ba366db68aba681c58ea9a366d1f5499e838b1ea6b1c3eaae5b591524681366d0c56248a9226ac33d2c32dac8c741c2bc855fa36e29925a0a2449893e92a8d0726c8ea5d13d469a58211a3eab2c1174609a4e2615a11a73d6754da8919b89514b5333505caa6aa36a6a14991a973f45d3b4d52756c49e869dd552526b07a692324a4d53b83d34fa41f3a0fb2b24e6bc96fa34d4b0b9c2a77559e86bae6b094e5f996254bf32e5692a7ac754e5b11) (k 7 15 0x8ecac95c8d62234958a722e5ab14b841cde9795ea95585792b41d1eb18cb1cb30a955a468cb2c58aec9892741d2f18cbb58b4c12e8cb1d62559665d9715948d5353569b64475595353563aa631d4546e4657d2f27c9b69a32c109b19479235254ae464d5a6b9))
(br 142 (k 7 15 0x4b5412fca7c3c2cb4941d19495525183aa6a92a84a325d8e57b3c46463d0e664ceb64cd4657a9c0eb6541d25b69258ca4e25ca198363286609465b53666b118151632a09414655e43d4160cf4879565796e33d7749d66a18af53825ca12ae3248d219a9535b142cf83aec23c8131d458c9654d497d165a2dd2331d562cd5b41e1ed9) (br 74 (k 8 15 0x14e8d364bb5344ac63d1d622c5354454e41cb35d9456ccb4263632cd4e29cb74fd272cd075d88d9731749cc76c90f24e87a0e1cd8ed91764695e3655640898a9c8335d2b6392743ea74708f2de9e539966b8c72de56a1cce5a364589a96ccb6ba48c8789b1cdb2998ab4c46bb1e8f2da68b51ae5bc8d2b46c4d60f1943e8abd0c721562518c5911a2a36b15a85eb1cb7136d749d4e2f4b35d85ca370f31db325) (br 146 (br 70 (k 7 14 0x10f2d4b946c2255e136af368ab3f846d7e4dabcc21ae3591e44b1d2e4590a11e6bb1c972bc24695b1e8e8dafc3e91241c3d335494607d2a57e418bf2bdaec721eab1af1b5aac40bd63c8d1ba396e46d7e172c72ac5cad65e31cb94b4d393a9c43d5e5c92b4652d43d8ecf) (k 8 18 0x2d291cb56d4f468d94a3ab6beacb7117e63933545ae93c446c85f4daa4952c72e268d14ab58d3428ea72ecd93a8d3351b25c8b19e8c72ae5a99196a1a565f95e6b92fa28c7559728d89749c4cd11a2a36bf54446d7e4ba5a8c8bf25c7753e1e93abc35e8a45926659568d89b5791b5fad4a324657543a39474cc4996a1e1134735c5fabd5154a4e247971aea9247ad23e32c758891972c72bcb72fc4b5192e58e4655e5acbc63a365cc9d4e1cd0f15125d7e91a3226e1f4546cb925a878e6c723687abd9e31cb749c49d2e91966a7b3c137532e4c7ad8c7a7c3db22dccf24ea750c8dacd76bd)) (br 150 (k 8 18 0x8d18ca987695967190be9b2a5430a46c99e8332c878a733c8f2ecd93e97d584d90e89b644a949d43524cb32ada4467a32ca731c58a42105b2248b23c9428fb294950d3d5b429d562851e2a54363d972a54ca9d34248f254ac22eca95098365c29d45d87d3aaf21a479266ca1067d2fd626c90756d494ad434676a3643a33d335e4d9c2965176759e847a9253966bb0f27512841956b13641e51e59aec8a19e6ca0c56e0e6ba9e53d2b2ccd78ca864d97ccb524cb450af5894e678b350d0729cab5da1431d9e2acd153817d3b83a928f24e57a9cb35d88d6ccd407383d15b249d0f23283a5e87d156217e59d15765386b90665ac49796e6b9a69ea66a722e25e1ed90b129e0ebb558cb1065a57e56d499e996286bf35c45b2e66b114fa3a32839119ea9c4457e53aed8eb5) (br 70 (k 7 17 0x232938912e5119e8b966666a99a21af551e4d1559238da9c5ca36d92bea1a3246eea3050a3a825c7d1fcaf58966419b253aac53c6c5886953b1d6a2e4246c72e4abcb9662a4af479a2a72321cd196392e5198257b3c29e2e63a46344c18c96ad99a8579826c94f654445fa32559b335ae8bad94d91563045963ad48c93391cd69abd) (br 94 (k 8 17 0x9b50c154be2690665c6455936a8a86938ab20e6bd4d1b8ca145949b87839aecc121632750af28287a32b1050d95218c92744521a0a9cbb63850512608d3214e42ee3287cbd2b55835d2ba0c9d0f14f198dad46794e5d8d929c90a36bb5584bd76ab31c505ae95c6d6a0cf999765195e6ca3c4f4b55399e5d9b2c71b20692fa9f075daac59d5f53a5641c6e32079639568d9a2a733d7e1568d8e6bb18ed918e5c9198db3e47351368ca864c965445a95d539428bb256cf36413d5598f0746d7646d9e6cc6457afe6b5d0290aa655d6ca127a0a1e8ca2290982c723290aad6a48c5a9425fb1c8ca46ab2e45a92f8c95c36556639738909ecbd3b41e3299a2293d4e6b4d14390a36958cf4ce465f8cf35c11e5f53d3b5d99f078c8afaa25bc3ca1d2c43e8ea5a06a1a3699a76acc667b45) (k 5 12 0x4f45d9b23653f4d068cf54753897acaa3ada9ec1cb35d9b2750a73667a691072cd764f5b299)))))))))))))
(br 129
(br 107
(br 138 (k 8 17 0x45d252b4a72dc53a0a27592b91928c97e82899afd059f864972a74ce8e0ad1983eaf8dec92dc5891a2e53a5295abf8babc53a6615abf17f238b933ab91783b1c5b933496464b9078c89da2e99a94ad5faa41473f41d2155d162fd2d32519998bf2528db25238bb044d87d234fe4493a23294d74311646397294d2495c09071d49d4f74246ca35a4892349ead246a444d93e51952570913f9aca7276e22dd1913654a32d52354d13eb28b9469ab35286aaa0e8cca450e0a9a87f225aa94946c2274b9232919234eb54274ad4da32c915f354a6420e28c96e4d519469d45b91a9d609073129aca4b931d1b8884d9524953ba196f2d23692a534b27a5f93e9289d514b78fc8c0e32d2bdaa5c44ad853a27caf63d7cafa3e4b4c183c6562b5) (br 130 (k 7 13 0x28252c94938ff1b123a7a6eab91b4c5272752d48e8ead8a793eb794264b1cafa8a9c8ca2260a4c98a464c66e46eaea38a1a767f290af488af9685f8deaf4e9232951b07b1b5236a9239494a8d9fc9194a9d232a09a2184913468a17f1bb4a256a4dd2907145ae44f53153d1611612d5ca3a094d2b53d4a56a9d16aa79a29f8d1a891bb4a25831f) (br 106 (k 7 13 0x24a9b32c9fa7d1b5a92614a91ad4932e54606f3f9ed3f2955f1f23e14a36a471f9285a946579fc2456a57a6c8d9e91f4cc2a63e9ec865a0e2245434d93793ad42bd36bf2b6529d2464de4e51686a88a12bea1a4eb52a64a4ec91a6f2754543068ad4f6289523692f259684b932418fab516a41e5a8511f4196aa98cac4588a38f81867aaa9615c66a2468a517029cad65289) (k 8 18 0x514a590a24b90909833d1b44de4224ab54d362c8ae38d5153944abb2944456d2394a22a71925f8ca47962324b75384fca46546c8b89647e4e9b923107073056e47e8618f0725e3232d5b4dd3d4ce22b118e07d18a6b4d31c7f94a468d92ea75a85a91eb11fd1f24d1a11f2bd62568ea53ca4934a8c9060aaa5b60eb7625274dc5163f435aca4a92353b2d16a579820a09fcbf5a98257a74b791e57a9c5a95ea2c7e429893329d1f13732d628f89753c665a1478ca7aa72424856a60c7e6a14e5acf44f51b5a952b188af41923ea74b758972578b124c91a6f1f548235524b93a57ac499a9ca695f3d28226e46529870da52afd5f1f5e9215048b95b9ba36a6a66b111ba7a2e93a9c5053aa98bf4f66e5ca371f2729ba7e8fca56b25))))
(br 92
(br 138 (br 157 (k 5 8 0x92a7a57d55a1cbcb71255fcfc4f6b64cd6b98c3ca59924c61f07) (br 172 (k 7 13 0x1cd4a629aad348cc91aabf2d43054a629aa4456a43cbf2d4db3d0b59e93434c52952bfbe8a5314ca354a55a8aec7d4731d0f829f42d6fa32460a62929637dc2888962599e8c1d688baaab596bad4f4da325054a85f9a77d324b5416ba415529d) (k 8 17 0x24b3126628f5d5e525a2a6c5953a4aa0a5454329cc751cb7a2abc43aae5b92f5398e839354bc99a6e63b31338faaa9ea0e92ea48faaa33288a535d2753f5ae0e4864a45c2b5a65597f6955492a674b2528ba8e97c3d0598e7c2dd678faae6393d97a8e1a6b55a60e21d0f33e57d2c9aacabe98b6941663952ceab98e83a5e5a55552d0f416638b23e97aae5398e5756b4cd55a397357d698389d2b5112ab6521f29416638105fb25058faaa92a924be0e5f52f51d111a688aab6541663771051f6ba5856ab58c751e664464a4948b52c88d5464da427e5288c3c31e6653c16636d25e5ba1ea3869ad7298384fda647aab1743da322e87c956b4166363))) (k 8 17 0x10753ca48f8a548d274ee42bb3651128a6c8bf2be4215ea747cd99aaf4274d3468a232a8a648c75a917aa91f41c3295629d6b3d9495d1927d4f5119ab142eca34f91e8b838aecb15f95e08f2bda6a195293aed331072968b1f3653b90b5487a3e21f4f8b8cfc5d0f06d1f4bd6c87d5493a5ad6443e5e94d153b14e5bc9d4a2dd3708787ace5f95e8bd3d274ee7e16b3d18a9d13a6caf44e96a6cd3c19d4e63d149bcee4621e91956d928c7d2a46c962bd25458a34589b21a64f8f4652525e9e48d3254a9d08d3253a34cab6c952c598c944f94e638a7c7d2709b4eabcb72fe7e2d49128e5daa539272c518e5b91a5eb646ca72444615868a9d918b52a42ddb24295281176a15285d98aa914a9d16592ce662274ad13d878af8fccc28d5953e3e5f95e63ad4274ad8f93647c9b20d6e57a2d8305))
(br 147
(br 87 (k 7 17 0x2c49d06999305494bd4498b354532b5263f82d48da6b242547f82a4b3f4c4ad2dc56b04bd0472c67ed54dc7ccd9a613a6f11258b4c58a5d374304e9922258305494d58f9dc9ea3e9492dcda62415252d4a56989d29529c39334a44ea53434ba9c6a8b52953f2630f4e9054d51211fa6a630f3f88e5389d29d2ecb) (br 82 (k 7 11 0x1053554f20b2510e418d35fd36b518a94a6a4dc5aa7e0ab71366594f197251064dad53f0f45c51d96971254d529416362348325c488f282a42d340840a7298c15294853aa71359484fca53d4d5aa2f63307) (br 67 (k 7 14 0x9fd047b27e0e324c18f9074fe6e65ca454e53110fe9f9964a63ea7cd45d996246bb34ca7b24cb53a1e4b89bc7c7f43d3f2356e20ccb63c141131f4cd6b2505aaecd326e0e13e9fc1d2e41d926598ed5) (br 62 (k 7 12 0x588eab59485d9972988cb4589024c91a648c924664ca65a9a93588b1413f234c53f9ba9e29c834fe8627ca78fc1494a6a82b545a95227e989131f699961071f50c62c1d6e3f9074b8630c69d19265ca54e9b) (k 8 18 0x20e9d4a46c9a647d2f4e8b54d50594a9c1ed3a589027f2865392d2f60e970d3304cb948c13652540a7c22e0e41ccb4fb544a51109b344cb29cad94a232d5a832e528f853ac55b2d4a9294e94516ab127aa69d448e5258a648d324648b727e532d193352662472996a6b116295348c4093a8d0a762946509526089b5aa7d0f25c539372751a29c9b4fadc29c9f9b8a7a7b1e0a26e9fa472918f2d415aa912220ae95ab53460e91983293244de53119693a0b54667ab6abb291074fd2394cb48d32491cd49ac458a14e9fcdc2d58927d532254e60a1e9fd3d4347e0a41d1f32daa18a96a6a92adc7f1a625d3a4d50594a9c414ad949029f355366927e4f84a58ab53560eb3a9e4142f8ee359429f05f20d6ea31fc938f9960f6b5305875ec8343c62c1c20e3e878c583a46b71fc83a5d3673)))))
(br 87
(br 157 (k 5 9 0x14b1435388ad0d8e34d5fb3a36a7cbc2b6875fcfc1d93623298a7a2748963afeb63550526e9f0f) (br 167 (k 7 12 0x8fa7a9997735131534c15e8c15acb43d94d8fa66529262fd76d513a58952192c3c7c58aa28dc5c99a7ac75e87b1445f22e2fcfca56a89d24ca12c4a731d335ac944e83ba76ee1dcfe2fd262a49894a9d15d1b23d4e26260c7d334651ba390f29d1b638a4afe7f0518e53898cf62f11) (k 8 15 0x136a48ee6589b1dccbb3b4f3317e414a1ca51bb3cfc34c24e4aa19971546ecf2f13669a0a94a322b4b1354d316792a92bf3b88cafcad254cb2325a99265d9d0f1f1963b86993aad2d44e936bd32cb18fadc34e2ab0aaaa4a369e915b39694652d4148ca5282d9c92acfb720a5a9a68ddde3ea72326999619647ac2aaa7b155365ec721e97869d744a96e57cbe65ad4b4a7f411a6a78fd1c11e65ac458a946994a88a345384cb2c4d23ea74eb24c10cb2ed6294a22529829512f45d922fe5288ab62a52d199a9715648bc45291a64e844afcbb32d52a513a2869d4b44ea228d8ab264a25a5f99545294951178ccd5110c943e3e5d93f99c957a13a304ee2750e5d8d353d4cb7115b9936a1cfc69d1c4ce3e4cd7f0f31e0b31)))
(br 152
(br 72 (k 8 17 0x111254aeae24b69a18e6cd35714682feb32d5c5322cab1a294f575179a8a76494d4b53d4cc96a6b178884ce9a346c664d14c128b3d94b1464a223165a9d14d4f4c91a253a6729a284ca2f199aa952116246a6a888c5234ad2753243d2d2acc94591f4bd4e4fd1f99864a232d17e65c3e2f151525d89bccd6b23e88d3d7e345294567e4dd2e4f91f51d372349f5b92912d9ba53335ad4f8794718a3f9274f15134d2d4469ea75ad8f05) (br 67 (k 6 16 0x17ea936454c14ad17e6c9a265982948f64f864c551a4869a16f253268a9aa7a5684e94e8d27e0aa5) (br 62 (k 7 12 0x3ca752d4648d0a741d524e89d519b260b1427d8a5b99260ab46c982bd22a5196f0527a304a94d58a17a6c9946c9442f5b2549e443db290ee48d3264a4fd0751d6b45c83d2c58929694ca288f246c3c8fa8e8797e99c662a11aa94560aa5) (br 57 (k 7 15 0x1930f22e8f1dc6598a7f4bd4f47d071b283982b71053155231582bf17e5ba7c23e5f1164e9827723c47a7e8b9829b27ecb5b85bc7d4f3f8cb4b88bc560e1154d5051fd1a5eaa454a9e999a29d25cc15f85f92f254fa94c7) (br 52 (k 6 11 0x5393ec5344ad2c4bf1a264a8c9aa4a8ab6482a52c10d99e9824e84f5356cc658a11a9d1e426b5d3caaad99294b252a2c3c99c662a2fe0aa5) (k 8 19 0x6cd15372ad1b13225e9bd754e8b9a22fd3f17e538ef1743e4a82d8c9fa8e87a0f3b26a2751728cd92a64a82d3c13aa727d8a2949f2c57e25ea741d0f6484eb15051564ea949523e99aae8ba8e45a0e4b94ebd2b55214e4baf4b711ec53254628269c7c5ea2b0f41db243d2f41c8fa1eb714a20d8abf2829f60a6c5197620d4332c8f182275469b5b9158381beb68b96e9b50d374bd074b83fa944bc8d2c54a2648d4b62aa92b49718a5894ac12ed7e6392cb58b729e4a41ca78b882adc92a2ebf2586cc95192b4bd2a68dc5505bb93f4a54741d0f9d9254169e2a4d917e3b92e53a0e5b9466cd145391e4b96e97a0f531b260ca536551296c8a725c9f2fda617aab4a5824152122e5b9764592e51c544693e8db645f9175b93ec15298e5f))))))
(br 82 (br 167 (k 5 8 0x14d4952f192a696a5e9674bd3729e4b454d48fa1f05) (br 172 (k 7 15 0x5fa1e83c553520f19415252329ea729aa0a8d89b0fc5f23294a0ab721c8f062ac4d516aca64afcaea4a5aa7e3e20b1fa392346d354a67e2ab1514e4fc7d1b4e5294d65e162b889d68aa32516248aa3154145daf61e574d12f60f45) (br 177 (k 6 13 0x2429aa0a0bb90a52bf23e762fd2923d4f3751c94a3690cbcada6e56cb532d37a2c3ca690f9e8d161e4697a7228b398a8bf16ad534642121a2a5f3d5ec1d17) (k 8 18 0x2fc9741c8fa9692a1e9badc2d4775f91e16b0743d2e539374bece4dd6e3642e8da4155a912aa9ba4b7120ad10d5494f2459a68dc873e5f058acad9c7d474fd375b92e4f9254cc4bad57e2fc58ad4d1839cc4f97e4b91f43d6ea392f48d6755cb751d4e0a4e564228ad490d760e9b09f8fa7ea396751d378788cad4d18396e8706709cb71dc872ed7e478b54f88f53925485574de5ea38adafe7e32e33aaea3d6c6a98a97a5282cde1e48cbd4e5354bc97a531583cec5355d2d4bda290f47d234bd3b45e4a1766c91f3664b454ce4243d0746c4e63e99a46aba76a3a7e50d559795d5ae0f458a91f43d2582ddc8da0a90a6a252bf9fa8e2fc6c93aa72d4afa4694c9458aa3338f9394d5214a65e20521244b53461e17aa724258ad49ad74d183892a7c8f1dcbb16a68a4abf29c92cbd471255fcfcada929bc3c8cc1e776d)))) (k 6 11 0x16a69c9494a729a8a794f199689d4a5512a4d98881ad7e2fcb7c3ad55d29e2b0748429d57193078aa432f05baaf3dad83056ea3d6e92252a993ab509d5ae1d5d5060e4669f0f)))))))
(br 135
(br 87
(br 143
(br 147 (k 8 13 0x15f69cd51aa2b5736b0b9989837b0cf2256b1e4bf5317a6a8c13b8988f660d3d3d5c8cf5091517b452d49d58529448ec26a521dc432ec63b591554c7622c16bd83b9de2c0af534ee8a26305476526a873354ce364d534cb7304ee532c220a799db16bd88913a11d9e449e6a619e49962b90ee9db589db17453191d2d6529b045d7549bbafeaf82d9364fa75292e44fb56d6475253553bbd88ed156113a3fb5666cb) (br 67 (k 6 11 0x569e5528caec54a7a5691ab92dc92a92354c1294892d4e22251a274a991a82a94ad0a71d5483f926d52b4b50ee32bf09d2251a2b4b9305475b8ad3563277) (br 91 (k 7 12 0x272c0a2a58c9460962952844aab482a2a60ae44a84a972cf5696a274895e9829b05daf48d2b49517b05368d98a8a2a0abd2b51224ad92247f2f4b152a3c5589d8a9332e60a224cf2c54a4a4ab5156acb) (br 163 (k 7 17 0xadb4c9b2a4b698b69a321aa64a82acc95295b51957eb656cd31fd5fc18a9466361a6a8adb250b94dad6e74525a828a511a775364a4a519544af4f1aa9497a829655b4a6aa36b171b9d7cb9e8cafe4c5c521b9e2cafab383172948d52e529b9dec5fabe5eee64d86e2bd6e4a6154918b92a5282a7b7b56c57a7981a0cc4293152f53d415394a6bab5a9e4144e9aa5cc556b3b) (k 8 16 0x14d50539495292e654915a8a5224ccf69a33452b68da66a0cc4584bf549334dae6a9a331d26634d19a2882a2a9cd7e6228a8caf49f14ad54169e4cd538e9454e5735eca2a3b535ac469363568217e44ad7154c9151f5173b13123aa53049bbd91126525c9d3c648e2a4869a334523269d4c92c6f4622b53515614dcceee282a6ccd5326613733bbd3cafb0641667312a669c7418c764586adb495524a64dcefae15da6dcd7911b4a6e6c9b16bdd3d4127a90a5296a8b530b93e9164c939a7cef6e59d6b4757323a8acec2c536b0a3733cb86aceca2ac333c39dca8af6af8b50e6458b553eda29aa0daf2e4c6a26995d362a3411374f28a69ad4a09325a99d7e5448ea3467912d319e989828aa6cef57)))))
(br 101 (k 8 18 0x98a3228a414954ce634726357131495aaa2c9cb73fc5482a3a11b311214551a489733d1661948d155424c4694ac65aa1528cb5493ca44c90221aac82a3a391568952846b54ab2e56ad91562528c95715119a2a4f255aa3a49d5f2628ac64a96a8b54951d52ac445494cf64e51d4b60cbfa2ad69d82d68ec1d151d16b3bb9a662d45760c88ccefe27b2755d2f28a94ccc46a2eabe0d47b3836ad55d23b4145d33b082de4b4508d92c7499ceeb645d1d133a2a3a59e4f25aa9254451d24b4d0438bcfc82a3a8929493ace9e16299a524dc953d13d495ab214b5110c63f8a94d96e5752545ea251e4f1522ab8c14319363f8975bc76629d24e8c9334748ec953a4951d5292524b2727aa2cce0acf) (br 95 (k 8 15 0x14f17d174c45ed24a79568da8b2505ac95114169e2af3d9d84ea5a1f642d522aa5414bd989c48a85ea0b314e8d55d8d515c7323c5164a26a74fe6312e295312e53b4753a275124cc355118baba56d615fe67314762a4c5628d0995a91a5897a55d4745c972e53a416f69b099d6d7f9d9794ce8a8e896a3b5d2b6b3936a3ccd4145e624c51d4169e13a50b548d4748541458a944468aa7ad48a977219285a94a932ecb1a4b4c88a0a96852c9576147a294b25475621c4b90a5df5994453aa2973258a8bd414ad14abba4aa456c5f5fc714949b1ab294985acb52547498b54a5588a5aa7255fd334ed318a890a6492a3a29a944c8c23e8bebfab57719) (br 89 (k 8 18 0x12e8bd2d574bca2d1cd3a96cf15293aeca599f7b60c4be4aa0b06a396b5346c5aaa65055d455252d4177192a68b53a385a91b472325491f3b4383bab91d23cb51bd2e4762f5b24e8d897ade5c5168e2532754d1b5d925678a3aaea9d15314ec8745eb78b282bc9272a49b9296ac3ab77f2769895d8cb0e2a45c9aa8da5331153454764a0fe4ed14a3ced6a1aa4e97b314762f731925c9aa2baa98c254e4ebd30493936b92a5b23548ea4ebd07f5e9dd3a133472a55715a37a1ca9c9d774f) (k 8 18 0x176d52b505266adaa2a385315c8b56db2948fe3252600fc45ad9cc3b6a95a872dd766d133368fe5d9633f0ddab7332b7292c4464762d8a693638a92b4b9324465aa56aed0e31e2e7b06cc9519475452157a56a0a8909d245056497aa52a246498c968e2247b17b3120a38972c12d64a6663f85e4e8b844af46c962a3b056e33cd303664a99a7b3155aa61265899f254857225acf2c68a515178eaf42ac9d51497968b725e4a5cad44759e6c93aad09d234ad6496e2d5176089da634769c56b69b17a5c976699472c489639194942c572a2aa64153194c9d1714715d1725d6a8e85a982b1172d95e95b5b33d365f0da94a663f86d5d9622c4bb3d842af5052b512324b75284a95ad91fc3da753677)))))
(br 142
(br 99
(br 67 (k 6 10 0x2a4c523428666359266307b45552d3176315128aadc2247b4c4a792699b04cf9b86291b37b39dc3653d1f6828ba4a83117494636291a285a635632bf) (br 92 (k 7 13 0x5b9766b62c679764994c5496e62a2a8f59c53db29da935b1b2628ee9ea0c62a2a22e8d1953a5894245450cce4e5b952cb30618ad92b694a7b3b4454914c7da095b14c6ca7a949be9e20c5333cbb24d1707152bf) (br 57 (k 6 13 0x3591ea79968b0ee6597f3315a6ac5c33c76c58a60a7332ec58a4d1e162d916290af4850fc93ad8d6314cf41893243410cac18966ad746ca8a54d3e0e4b491234d3455212a57e2a5967d) (br 52 (k 6 14 0x1f59e98868c6b99a53314fd1f3711949e6f6718a5b9a646d6c2149749cfa83027485629f5565097a5b93793a32cb06b20d1628432896c1d744ea4291913411826cd3cfb0704eb15213e87d8c91abf) (br 47 (k 6 10 0x16b1dd6723ccb0bb37d3c479965fccc5fa9e47997171766788d13f411575d1774f838cf1569f2bb07418d35f9330b6bb479967d) (br 42 (k 6 11 0x531aca79bc35a2d1720c6291a8cb2c20d170722ebf262a092658898d3c3692e8f0ee899b889359062cb5d2934126e4eeb6a492b4f83844cdd2520d7e315967d) (k 8 18 0x1614f4fa8cb2c770cb3eafc5244d3ec1c2dd961f4778384f9f5175f8b715c659bd170bb478d626e26b65654b549839495f9967d119772dc5711e659bd170d95155d4b5498391e4b5495f9967d16d3c32cca8d89e9b27d0fa61a7894a7b071dd4f2fc54b2e8232cbf9986b11935c1c83a0ccb45cec20cfa089a09f4b5a828b8386ca7b07a787d65c9c23c8332d164dd5b32cbf998bf23e2e26649a3d5b1ac93a0c26a9253e6e41c1c8c9a654afc314ca298ee5fb2cfa3703f4ec7732cbf9985323d4920ccb4596349e2e106b29133714920e8230694d8db7aec1c54b2c4b6822f6659951baea673b1b260937524cb96919a2d3c41cc133e6ea4a4a41997273e9046287b53d1e4191711e7d65847175650fb4f22ca7d060e45d414957e4b)))))))
(br 105
(br 95 (k 7 16 0x47c43cdca9971a2aea60a7a9088c93152519b2b3c4e96254c8d62d6c466a64fd9f62eb64d8779dc7c9da5ea9c56ba18b5bb58c52c4471dcb747d3da788ca1d972dc576ca0d8baa7cdc9b999f44e6524867a4e6668ac5c50962888a147cb745d52c0aeaa2a73251525889f2c53a2751a13b1f1a4a152a0ad1) (br 131 (k 7 17 0x2acad37d3c55a2c5257255d04d116b48d2fbb937c58e617b569aa4eddda7a7aec0fa45b15569ea2a6a9426c8adb1515548c552888b14d968849d3c6cd048b5c89d1568b13a6cb441f4d1ada2aa90be388d64aa957687088ae48fa54a14ea2a2447d5686cd3c91ab71f2844ddb258b454ab726e97ac6a9ab63796348e82cf) (k 8 17 0x3046295acf27a67982b70bb43899aed2936456a74a53444a66252b166e4cc28666a548d155ba3c499824959e24d1e294cf5ba0c5d96e3042429fab5255d9b24e94a68825b5d28cc57154ca562a3c2949541982b733e6f5b24e55d271ad2624ebb315164194624e8b116730b94e8cf56a2a7728292a0d6e3f848d3b454ee7d17ca78d13ba453e1266c8688fa99a4aa562cdc5ceee9db4e27639ddceebb1722744eaa54a8aadd1f1f0d122d6b60a9e3b860c7e4e43957266abc9d5b6784cd775cb4e55a1d1e9b)))
(br 108 (br 75 (k 6 12 0x2f499a82c116e5d860a0a5eadd063bcdc528d150582589aa20d7a49d764dc1c1163990247a956e26e8badd3a5484eb44611bd566ab2c4d922b3) (br 103 (k 6 15 0x484c1528a52e522589422733741d3a65966b71fc14c6b8396665aa422efac58b939ade1cea6345254cc7322e522c4bd3fa6c29505688a5c1555a0a6692c9c5754156aaa9287352839a965319) (br 91 (k 7 13 0xb9036c950541cb35c845c15829d454489123e9061170747ccb23d3a5988f2249d5588941c45882c12cd36c52aa2b7072cc8962a2a143075d972ad15a5596641cb3305363eaf44e87f2ec9b26223c7c8fb2d1623c9b32d5bc38ab1e43c9f69e23d7f47d5b26c50b2e661e5812c4a19285993665aac4711e8d0fe8327e3e982a1688832b6b32b6d5a6693b2e2ea5) (k 8 23 0xde45ae4b314a54aec62a3293858c9d19359274646291b373b92522cb1304d10e63fd6d06152a094193ae4d12c4bb045ae4ad37b160e0eeb92c4ab658529732514ad11bd6615b291cc45a8292ae44291a56aad369f06f294831e58a0b39b8ae3ba2e1e60ec519659976391665d91c55d98a505f224a52ce6ec3ace8ba0ec50b329479628e45291c59976398fa55cb810ac55597659a1c771625d9670745ef627c9d294ad2f4b326e3baec54aaca1b6830952b91f45596682a1ce22cca1319173f8ab344bd2c45cb2d1a1ecb30cb2ccce458af6717b070a55595a68966874d855966c52c44d9663caf427ca92ad0ebb14a4db2e328f)))) (br 84 (k 7 13 0x9f2fc499466889b2953e21cfe274d1294b95b8d15fc7cb107d54cb95f8a52e4b15bccc4389b1f4a54e9728db3c359064d996998b78bc545b90e6797b4142c38723d6cab0f268ddc3691221cb923cdc44a2ab7478ab0fa68d6d6f1fc52adc3447d3c91635a1ccf11655c560e13143a32464c59ba0e7d10f2520a48b457e17e87244a545566bb) (br 81 (k 7 11 0x4550e9ba3c37acca09a3070f23799e4b94b48e0e4956727122d5b0e49cb341d8596c64297073badc1bc8b4f86f2660ed738fadc973b941345174189d224b113acf25d3626c439734129e7d136a7a2c8f8be2048e41b460e2e566c1) (br 96 (k 8 19 0x20e6b14d7359d8320d6f24f1532eb7a6c4f89d4d95649d3b26d6f1f32c21d8a13e65c7e4e2963210e8b4d887294fe21c3898ab930891294b92cc235169b5b97e28ab716f3726ccb10aa58c55dafcfb4f12e17659a5549308954589513ac53e88d2dcc6a7e9ca8ac52b5720fe4e9532f49552567308fb930b96796f7b07f30d8c3e99c678fa9722c6291f938bd8cd1537410254a52e63e6b11c55a6e5c94d5b5b9364b89b25d9610e9bb149b2dd195fccc46a3227c9d6295a2b4972548d274a14384f9664a956c52f4be122c52b4bd348ab25491284ad274fa24ecf102c546cab26662a4e9d5285597ec525c56b3c4ba7536d1055d6c828ca4e2cc9b5b8429498aa72c54657f17) (k 8 16 0x21c9d2cc4e91223cdc558f3071fc4ea2a454b9558de9f1153ea4a245a2bf0bd97c9da7e3e1decea79255984e93e791fccf2860e20e6b2cd2f271376eca62b4d1314d61f490cdc3b5bf461af2e25b1f49d1522b535ec454fab7a5b3b52f162764394a929dee64e52da7ab60955697a6d45497478d10c59693a90a2a7d15a4f93a509627313a4ba1ca583adc22d4a3e845ab4a54883c90242ab4950eaa292a629f442a8a62a465b19)))))))
(br 92
(br 130 (br 152 (k 6 9 0xbb13a62aa45359b356665da7b39129a7856ca51f4ee8247d294ee66c115a469aa2753d2359b3566715) (k 8 17 0xd92d45053a5e95a4db2ea909f4d98f5f1415fa4a51d578f92383b4ca0adc32e668d9478f93d3044f58a5bca53948e0e46e6f3b09d9833d5048a9f49913e43ad63e4ce468d8a92de4b77060ced3d8fa6e99a229182cd756ccecc1949235553d293334a62a92db494a468d85ecb79dca60e305535666e2a4b592d8c92a463063e4e4b7948c718eb5252c162891c1c46d2548d8aaf9524da7c4f97aa091ab719647a0ec76cd3c306f23aa2a4e899cf54f09d94a2b0713a2470751d1e67c7da634ebe1264eb4cb54d89f5056f4513b4989d22ca38f83b2cd7623ec50ce3c8914eb64a09464596ac113d83aaa54e6e92a3e54aed3e49533166bb23e9ea66c123ed3678a08f4532c771304a334d6e11151652505b28a9419ec1d2553c3067a92b2d8f27)) (br 138 (k 8 19 0x292bf47d0728a929592dc8d8f96683a1c525a6549822b485244a32a49d17eb5306b29b222659b216f3f4cd398faaa83e7caea2e92a429ca5297e2c5a98e6091f69aa2af8d357eb21cc875b8b52b49128cd93053646e044cd255f92565899b4cd9304b58fa0f7722249507a69aa23e9499697aaf5120549584c1446b36d133ac899d667a3664a4be0f6305acf5962d55515ba4ccd7e598c10a9234c55a9b260baee3b4e8714d4cda660adc366ba5ad1e3e524444a5324d52fd6a60c7d392b72f83cec638ee4f96ebf8bb2d69f2de3e5987d1a6992a64ce1c47d3e63ad49ddae0f27065aca525cdbb62c8325fa3654cb26d1f45865926a3ab65fb1ca31665f93ebb4c8cb222649ab1f9991123e65a747d2364a1a6609aabf2ce2f31) (k 8 18 0x33eae88a772948d2f13e889a66096b1f555371293ed244dd1f4cd176c93a5a8b54ce8a183412d4c92f37514b5d13a5a9834594cf48fa7b390d99e8a2b0551366533110a518a563d11284cb4ea4212642996a5548a7a4e5bc445b8a240a62bea425893194a95b24f4479974f63883104468d69ba4eb99071f1949b0a14453a23526bf196c75ac94ad04e936b749ccf2e623c5fa78c52c5965fb1ca392842a4e67a0e9d4e431d8aaaa4a9cb64a34c67a36642bd28a90a622ed451464ed1f69ca51e2ec4888fc9d6a518d928d8b294f8d32a4a30a947966bb11ab59285dc852512690ad4b12357ed5)))
(br 147
(br 77 (k 7 15 0x9e90658b14a51294ee8268a66a284fc7d5553c97a9c1432d8a5ec652119699a2f15095628d64997f51c2953a39a531f14a60a474f17a39c1d6e3f84f53acb2c45ec1d2e18a3f917291ccd14fad44149d60aa496862cb4a527b0519699c56520ce5bc7d0753ea629e99c148faa72d4e82563ea792f5392b644b56a829926292615d3318b0720f674959e3ba9e068d4ce63150220b5394c7d3ed3) (br 67 (k 8 19 0x62a0ab720a96b04a527c5d8aed8cb8d3c4b579b5b07372bb3b48c5ba2b5348549358bb0aed048d54d6e4b94f2bb3b5d9ac2dccf35976518ec2949f4ed7b5d9df160c5274ad35576b79262b49d3159e230be415766a8ec13a231923b5d92677d18c122ab733cd324ca70716e4152d60d2520a92d4e6e830a32a69f2de0a16f5396a2a22aa4d4c83274314be359069f2dc935a820d8ab70f68ab04d533db20ec118778b2aea78239dc1c5aa76998b6379ad771f45c58d532a7675fc62d3e522a6659b8bb25ca32a48ba2ac1408b192ed916aa928c9ba9ebb11583cedaab3) (br 62 (k 7 15 0x25cc12945a92552a0c968b70c57b27eba24cbb1fcb725c835a9326884e9525197a69d74b53454b0708314e0e13e8314d4a25ca53bd9c5298231c7f2dca583d3c4f62a6a8194d14bad4c152b2c5188e2b88332ca528d6e338de294ee3f95d344b516aa557ca699e8a94f52d4d832777b25a92dad3f1f) (br 57 (k 6 13 0xc5414b50b541a941fcb725c835a85320d324b4d56884faecd320cb53454b070a6529076706f1dc7f2dca583d3c6a97a499461429f1bc7f5d9b26999f1f10613a48ad4b72f52e3b8fe6798ecb) (br 52 (k 6 12 0x1294448d324222b55160e9ba3e47cc962cb4192b52660e275968fc5412eb514e0e418ada78b559a3f051968fb5434e8a414b5456521b28c9a6d1495174084f96e9296acb2cd3a28daaa5) (k 8 16 0x53d1f0c92c60e659668fad4588ea163294c91a2a697ca65a6489d2b52d88b1416264ad49983846b1d29275968fc5426e5383a7a9883fc1e9e4dd3d4c54f3589f1accf8f95347d06344b559c144a9074866e4b996d51066596651905455252d53e2ec92a7cee51529274832ccfe1828359c4c9a30724ab332d9e17a4ca4a2748d5ab2d074b8cb196971dc4f9fdaaa520a54cb14a54a0d552b2cb34b8b73f99e32d8e4b0ce238832cca35b8ae3788d294ee3f85ab2cb34b84cc1c8316ecb639541b48d629625a8b5528d6418a55992e25d96314ad3044b8eebb28cd3838fe414c5266928d340a959e16a4cc1c8353c355624b93e50b2d8e5f))))))
(br 82 (br 157 (k 7 13 0x8ca6f45524315458c9833d534535458cad5391299ea9b312329488f3467aa6c84236ba17e59d757611f5b90eb9d75a66090732d16094dcd59ca929aeafc59aae9f0cb555074ea52b75a8b723c6a91a5bafc5a91ecb1dd4799c5416b214bd319eaf434d7e3444ead53e4dd234cd394c5154692961d574dd394551b4cea705) (br 167 (k 5 8 0x65a5345232549b2d52d4bd2a2409515d91f1525ba72bb0f24fb6663252a6989b305) (br 172 (k 6 12 0x4cd250b192a722de0a94a32b526697a72949aa8ca6e92b4c99ad668a528c97ac11178a80f59d6c9769d574649f54d929255ea0b31) (br 177 (k 6 8 0x485154ccb2aaea48972dd965ead44dd264de92abb4c8b894a9b252528bc54d56c883a4d57365a731) (br 182 (k 6 10 0x47d5752462a2a2b4b36ab644957e83966bb20a68b04276ba45937998b392882d748b4cc9090b25699a249492c84d527a4e9aa913456a26640c55053158345) (k 8 16 0x34c69d145751b8f91f41d376c94641d7612e2c5535b93e3fa32b50cf41cb74de3e498b74df66d3a29cc5d9a6355b2495154173e35526266929825ac7d5752477121245aa82a4e8a8714d4f50528cc1948b2a5315416c24ccd113da896eafa325ea0ab528eaba0e43b4e8a9b05454b3553aae97ad92ee4a4bd178a9175767a8284ed748b4948f90a65a325ead482a2a2f56ac115741cb74de3e21d074dd0ad3a2e2c3c8da48915355b23552e519252f519415521665ec95335d915534bd415824655f314b70929cc5f26e3e2c4914992542b4c8297aa90d59e8d12c6ba32e9a5ead48296a68b068b812669ca6e8d93348d2f8a93d525372f6422d4d557d4d8c95157d1918abb92945484bd25ea3c5468c145991f595492a57e237653554d6cc966377)))))) (k 8 17 0x5152109ed3562b8a8a4c9332672d4f5178899230427d2f5d9a660d14a2a668bd3652c50cb27660c7d162b48d2753232d1f998d92ce2f150bf5da7a68a2e17637d748b4cd178a869b246594b549ba3e6054b4e4a93069e2a5152ed320e26aafc54983371ab1f9985db147f234d3176a968c14948d9888c132d1941e5a0e6ae9074665b292756a3044f53ab55e8b523c27a3fac4c95aaaa83a743256a519828ca93298a81930755d472dd6a4e9466991f4f583290e6a48b320f2d34eba52673612ee2d4c183aaf538284793e58aac328ea4a98a2f42ad7a9d92a2ad928c5f60a8ab044865a2c5118a8a0b060b6122a51a9a364a39ea0a60ca6621062fa92c5214952ae8393ead4b50518a4ac94949318298a4ce2ac10ada9241c1c8cd1d575f882c7d49254bd112cb5b9295dcb755c45c1c734fad68a9b))))))
(br 131
(br 138
(br 139
(k 7 11 0xb4b4c2e4a569aaf310875ca5ad925a4fcc94c4bf5cb1ca597e24d491dc95a972d47da62632d17e912e58e14a43b4db31d2d45a91f2ac8f518b545856b24968de9f8beab12688afc22e5aa4b0288ad58ed7)
(br 90
(br 107 (k 7 18 0x25a2f1165190d1f2d7470739491a26cbf25a9722daa27cc1244a93248d2547b22cbf639fc252a29fe7e324d52e64e0fe9f2b4951ec8b2ad8e1fd46571299a83a1888a2c8da9095217e64a3329354608cec73f9849f93f09f2fcff3b4bd8e47d3b60d2b58e4e6b0c79da228fa249493b2354dc38ab31ed6b10e25c92a254b93495d4e49526a4249e3e9d) (k 8 19 0x28c52d3a30ebb4fe525545593a6aa7b2108aa693ab1232549aa913068a4fd2f2533bb1a941324eafca727eb4a1da64d98a176c0983053256952e7614f29b1ae4949aa34e8a25a459829fb1c316224c96264a7496a332935522136d519441b1c820b688a44961069134c6509748b546091688b1cbe31c64a7496a33293545396e4fa6cd21369f25cc7398c7304d518269a6cfa27c970d3465aa4ea9d4a1aa6f09d3f92d5567e4fa5c6496e8327ed3438bb4bcafa3e97a9ca49b2569614d4c14f456ca56982a7c66e0a69a1d7327))
(br 83 (k 7 16 0xb921c42a22bf4b51914a43972ab2525f529988a527572c905cd7c8964c9c13658c7d6552511a292f2d2b9aa71f8e8a9b3f1f5ae6225eafa96b5e448993b4c324a55da5c5fa32222b924e8769aa451d6352d2769a8c3564e519764b82ee4258a953149c8718a9b6984f5691e529416f6b2a72d324e8d5cb649791d9d8544ba4493e9134e4e13ac91319dc1572c7) (br 76 (k 7 14 0x10523282d14b6929294e255f46a492b3149c1c49f5f956b908713b451b5215c8cf1bc7725cb7174899384e8c236ae49b23ea4a9662d317658a8c49da6a905698aa526da616f272960ad90c92349aa4f052fd722e662c7) (br 55 (k 6 15 0x105464970d78295696a32c717eafa32c113126f161cc5d93b4c13a4bb056e8c9565199e26d192ad8a6a863947055c89b5490525d196c89b27e93a1da68b) (br 48 (k 6 10 0x4648eb0431ca3829524ba32274ab96a2c3060a8cb6412d5cd053ec76ba2e49b21c899388e9365cd7662d3) (br 69 (br 188 (k 5 10 0xb6a9241a94911054b58262a6c6992e55a0b1d2333b18254b5cb5abe93ad24ee0aa5956b9) (k 8 19 0x9b24d830531cafaec82a5c0be29a1e7ea598e6baac5dc6426e7e93b4c62d7749cc5aee93a948707721d7256a6da662ca521c9b35d2e0735eda64b98e5ddb496a6a31cbb9de4463d260a5591f50c8726d2735e335d08d2b455aec97274a928c57676c723ed98294925c7920c6baae5a8c93f49ca19724d93f54d0e4beee54d675bd4352f1647c4793d75a7cd14b574a59564baecc73660a1cd3b12f2724e9da1cd796a3250d4b26d775ac9fa5e8fc9da7bf14b31c9d28ca93660a304c74b8a592f055d93f52d2d31cd755a325dca1a978b49c26e7ea5a4f6b69ec493905639764b9568c96f4bd272e71f69e8c5a56b24e8d6993b47c6098e5dc9e0a4bcd749d3b8c8712da4d20d355265b9508d20c9734e3a24ed3528d34d8bb31cb193693b4d72558c720c97464a92adaf87)) (k 6 10 0x1764b9526391abf24e17f722cb4b446fa2fed1ab77d546e6d30c74a55a4a55b629114ecb494a924f529b8848aecd3366c2a88559a6b926cd935e2305262939af19))))))))
(br 108
(br 150 (k 8 17 0x18b11354d4a76aca62204d5bd881155315170a23e9520c94ab29ddb4b1cde7e3569208d539a30512aad176d5488874dd494ace631c8291a8cb14ad2523293a46ad4bd3ec9d2116d4e868c14d32358a569aa27482a466991ac53550e414d50f28cb14bd208c5354bb15a2b4a7629aa91258c53546295a59976872a8a2aaa3aab423d1a3a853a4502c516250b54bd2f88d0d145cca34c9f628da204554693a3a89d1d48d829aa91348a294236a44752350535468a8245a56c539890af48d244b12849d2ca23d7a751416997a3c94129d2e8c93b45075698c74dd1ac512951683053ec742f4d53167e6996350c8f99e2c54f7b1a634ed634ec73f12b2b0d594d264e58493966d59885399e57ebb274ac8b4fe769b) (br 144 (k 7 13 0x5aa94142b520ca92b48f2cd4a0971c4a793ad4bd4db5421c5a9a7456aae417263b4d1948dab311026a85eadc715b4a928a6ac9c8d9b9451d49b554aaa343f96e5c99e5da9463b55a62aa529ab7968d950c7aaa8a5e9ab4114a4697a4eb46471d) (br 159 (k 7 18 0x53cc526da64dd4218ad3a0c742b77b50e9ea0c146aa7a5658d0a9ada87b7d058328263d44a0b362824d94ac3db4daa29372c69bb0f6d33785675453e93abeca4546833916a4c89bca54da7cf60a988246dec1a52a8c162252c69d3c829a64b9363ed04aaa965bd2982b463b27) (br 147 (br 142 (k 7 13 0x415192d6d348d4b2968ca8a828a1524c134cb6c651152eba7d0b728acf5c84734d0e315051729bd155d3e88d354c52992b23e94d754930d044dc8352d233c92e508a14dc9748d4b4e8a125d4bb18b5ac6a9abaa4a974f149bca8a88e4539043b14a5b8c8da6a714f33c9f9b937c685697a829e452b04d36368a2853ac19554dd411a7053149d94a3ed1) (k 8 17 0x14e43b4c94ad48d30e2d52e21c9731da61be6e9189ea8ab52cc69a1ca58cb5423ed348d19235ab3114abd1aa6389d26eb22749ba28c12d49d17a9b208b711ab6a6e872a84dd45a093e3d9aa46a1cbe1323548136a7a4693a873489724cd333cb72ec4e92e67a6ce610e4bb4ca12a4d133cb71a6bb31cbd3e93b2a34528a9da872916653a9e60cf453ce52213ab5252d126434d02a7528bd27a9c8c14f4bd276826f27a51652144a1276827d30e4e94352d3948d5369a9c65d3e8f9a65d93b274a153ad573051a65449d34caea9e9126c9ba76a0ab2a2a52b98297b11)) (k 6 13 0x42a8ab29a2d34dd230a745da64b97634c97a58b733cb3304bb8c8d191a940d1468cab4a831d4c5a60a553c75414c463a3632c5172bd2d4528a5c65434ee3a4de52475594ecb591a5705)))))
(br 105 (br 150 (k 8 16 0x4151944482a3229f494d4cf2d605f5d96e51a1ec73f4be522b50529d2f4667a8f93d4651f3ec9c8ca4690a224a4c50b5a4a6aa726a95a0acf25e4e9b0a36393a4792f16e47d3c4de9e776aca349e5248cabaecb129e95a7eb729e9fa568f2fd278f86293ad158c162752dca153d3c2de9e6fad85494258a9c6f678614448891a2149db2b14ae8bb23d31a7a82cf19e1b853a74812ac96214be93c7cfa19e8fa2cd145c62a3e679f4e633c274855397e47b153635428cab2f8a745b14609765f98a6aca42758229ca962b3d0f1d) (k 7 13 0x12947d1108f8f9264f51f9891f23e2d47949d1572d527e979aa528a0a22bf23d3f9e849afca4cbd3f948a55059f1d23a4a53d354b5a488ecf5212aabea8291aa72914f5e53d8ea62908a724c609345b2a26982b3eae33cb128ac54749aca622414c52d2a2983aea9290a9c2e48b8289b628a2973051724acd4378d6d54754f530ba44a429c9dc8294a5a852c76a6b711d5bcae3f27)) (k 8 17 0x1432dd27949419e8bf6791b1d2ba679a28ba948f99e5daf435d7a47e5ab50a09467d2e414e5cdbcc14fcbe39ac73d33d298e8bd98890cf482ca48298aa48a7c1488a9335484d5a885456382d5d1d46482a3b3b5267a08349a229dc1450e6ec5325192f32394a44509924fc9f17a88b3c9ea9cbb829055256a277054458a09d508ee49a229dc1488b1482a931d948b54f6a2b99382b6bd474fe5cc8424e4e9fa73292c5ae4742d55d9eaa20275152a50ad425d4e50b545bab491b16521375a95a62ca5518889531632575411cc2d9064b8e7298ec9c4a48d2a53a58b5e5ac7))))
(br 151
(k 0 0 0x0)
(br 130
(br 108
(br 147 (br 87 (k 8 16 0xc12dca1182b90b616cde2b9123b84aa448a982775c84a8ee6f5086accd7b4ec5e972771a7430d52fcac8e1766f11d8734ca71f031ad71f466be928a9a765ac63af93bc3c7d19494de16a99c7ccf6985c92a2fa4a4cebe6f1251f59ed31aa9291e561722556a4cb4e8617d254ba6c449361a49b54571296535167a24acf534a5a794f05e438ec6394c9b8c85096a239375f1725a9aa18d7a5d9bc6793252b4e3e28b7b4cd4b34cb52ed293548aae686a723a545cd4f4a8aa74f9285e9aa52a9cb58c94f172b52965310288c9499958a72642e696b516a4c96c2657a5a98297a1acc52a2a678a2a24a52cccf4570e33c5c9ab87238b9d78a699e6094b1f5546a98f25466be2cea785731cf62fccc6324b4733c28aaaa71552d88e7f11a289727719e9fa5894c451d5553d16a5294f192a66ac952ecb) (br 99 (k 5 10 0x12b32c4f8f65b92b3b89ed05254193753996b914f1fcee4c9062474f53a4465867cdd0687) (k 8 16 0x9b45420d8aa5052b1506359a2a91364889bb449d52b043e93d5aa9e92936b932c344994890e5caec2a4c54f93767c9bd7c83338bb49491cdcb310cde13aa523641c563e2e4b332cbd85699d0c9e4645f57d250a55dc7c92a3e52ad4b91234f8be14a29a7d765cd0da61131f518b8c8cb32242525ad9d359191252972d3a7945355290a5629666597a9d17659c6d353fa9c57cfe9701f525408e64ea949294eb926d3e182b92242668fca545688fa9294ea50d34894260a744d972bd8e87d29a919829f8a75192f3727453ae51a4fc4e97f5851a8706f60ae44ba6c4da525c9854ba0adc27546093419368fb454a2949d5b852add962954e5486894ea52749126d660974093a278fe39a6c53a3aa55e8b35d89993d5399c9b29e2de3e95b4c49536732ed72cf))) (br 99 (k 6 11 0x29c23ccf99a728dcdca7906286573f24614f334ad9ea38a7b3c2a53567cdcc18d88da56288f68f20d239fa2ab922a60899a8f4f4ad9e1463dcae7eaf) (k 8 18 0x51a574f4fe6696c7414292a94c14452399ae53b1a65d9454ad5e34cc19d9815c4c18e8c12944895e528a5245562bc52a6d4f5ca9c53a9f5729ea29dc518cb29d5e870b9438b9538ee8f1733708d1bcd348e9e9d8acdbd198ea822b28cc7541a288cabb1d2e66eb7998872c2a29325aadc438298d76f515375bccc8e9329f9f853ae54f0872757d23cbd52cec2957a5d97260abe363046589d4dd295b91e4554e3055f1d5165b1f182659765992ba993e24b4f12999c65154fc13b4599a7e8ac7c1a6a5d3d4e2fa5659c6d5e54d4f51c46abea1cdd771a654a6b1b1294d63692db54b2673f2969fd8c9ea2294a56a0a37451358da47390fa9e91b155c93748ca99295be9eab96d4a48d177192c65dd0e6e24a9b9fccc4a53755e669fce5150a72ce9e958a99bc6e3acf)))
(br 105 (br 147 (k 8 19 0x678be499464bcac9f2dc27c5f95dfc6796f671dcaf12644895ccd2524b6767a6c295535789495a5ad4d3e6795717294c46e231f194951b67427ca649ae2a2a32aaa6292c44455459eabe92cec9ed5ece4453b13d5793f67bfa9c15a64b3c8929531538ee9692d2de8646eae95d3c629825a8711f495224bb48893224949aac54d84ea9515224549765ccc54e1314554ec52ecc12e4ee13a6a94aa74942449b4a5124e89d224a54a54eb508953aec4e94eb95798351c5cd4c579734116d4d9164993e30824d36b91b86f1f48e298d74f1925498a94972a72a65cc94928b95753554d4e29ca62ecd71b172418b9a0cac57d4f4d52b59e8a06e4494a9b68d2ba9ccd9e275292e45768a5ca529fd0d932838313a5ccac5068a5cccd6f1f) (br 143 (k 8 20 0x5396ab91729b28aa1b0e95abc2a6a291ea728b472dca5a88b926e2260cec539831d4c42ed5e67867abca529eb94c51d16f529a94ed4f2fd724d93b57ddc1149d3268a5a8a52e49b2be2bc716a4c62aa8edc5c915244bb2a662a789d32426d5f7f5d68ab7d9c579155c94a8ee1d4e2fc8aaa2af2a2a72ac5f97757915c3849dfd75b3d14ee183314754fab91d2bc8aae45ca765794a3463aa0d156f3316e15e5c967a2ade673f16e539525da661ec56952cf454569aa64cc55e2ae53a2b31263454d819d9f572bc4558a5d95ea71228a93a5498257ade3b2d1115855151e2a67a7e33ca75c85c9dc2e59ea7a785dd73545478aabc914fcc19d89d99cbb93e46a9d4b1b) (k 7 16 0x8d9318aae4456568dabc8e97241860a765292e474975d9128517298c45394b44ee662e4a55ab0f155f829a86b9afd4f1132b2669b578bf5bcfc8e860a631d99a324742be3b33495399f892cce8e29f2d4e547918a1a8f3328a8ecae2a07724e5653a4ab92925252da7aaf1d1194954e9fabe36cf))) (br 138 (br 96 (k 7 15 0x32d31464abd0c54d465ad535164e5dc7c93aae63cec2a76b8fb0f3f0d74ed458faaa8cc6d230af96f2b6b92b48e7e25ad732c9d926658895796f2b93ab625327a19278c84f92a4894a4995e5fc6ca6a7a56d149da3693a74ab09ad653e5f95eb98fad451656a184dabccb50e4e262bf31e7e15b4549ca2a36a9865a2d674ed5e59d3b5f96f595c457cab2fea6a2cc63f33) (br 99 (k 6 11 0x13b5cccb4ac9eac2b9267310fe51e6aaaa329594791b5ccf0b7516565792b56e768e93322e622d55d6bcfc4b53f2bd6a4ca663b895a32b56b8a8b5d714c44ed4b57c654e13a53abd9727) (k 8 14 0x2873348c1a47b5393e24561152814455e26a63314a95c8c518a7f2a63a29d3f23c57ccc9f98c7c575338e93eb705350e6645b3c57a76322a9912af0b937a7e8612a5cabc6b2dcaea7c314ad2e4de6488ea78f853d0d194c4cf59c9c0e665951465aa29c89254bf32e8b1f2dd5e5154a2ecb0b02388a72be2214f11606771f14f475c9574fc579469fa972b28eb0a568cc6c968892755e2e4559165ce1c4ea235d9f82fe7696a8e9fd4535257198dc7dae47d81465292a6a2a6a0deafc7ccb9ea5246d298cdc4314d535cb78f9263555e65d84ab92d6b945658831bc8dd7cb0a8b878f8d554d295153b8c95d54d3f2a54530b29a1d4456af2c2ac2274b9a18b795c464eb5))) (br 99 (k 8 17 0x64a9e9ecf4fc918a795a53a56a95b59e4ac832fd8223cbfb192b4f68ab928e57a7f3b13f6289329cbb11e53b3d52bdc742332353b5c9ea52499236784ee329127a92a62bfae452d9e92a62af539372bc7f3b92317c9304d64696abaa9cdd4d4c5220f69d46d7233c7b4c59b52d5ea7a78b929caf65832d823053125ccb4e95f3351c99b14a7a4a99b3e5653ca6a621bc3f4fc9f2bc92a567f4ecf4305319ea4c49ca5af27) (k 8 13 0x1733726e20d0e3448b28d4a558c5274772fd731f25c1846f27c8b5c854cdd2b8e84588751c7e4ecf038972bf1de3e47e4e49d662bf2723e7767abc12a419467f2fcb98de255125fabe3e544bd0b6518fe4b8a55fb444f90e5794c53d5e4397e6f26aa88e23fa328b678711fc8fa357b4eb5c4e94a609720a95fae4af2ce7e27cbf9b854ae4af6786798a538c7378e8a74944f8de67cdc488fe438ee57d5e53c7e4ebb)))))
(br 105 (k 8 15 0x49c9b025d3b3313b3d5f95e14521e67376393312b4866737678aaa32d94ad339389d13f93d163f1d26ea58d193c942fd72579364cc48d7223aad57936a72625a55f6719cb4ade3e0ad579728ec7cc7468831625c93e9b1923e9365c8578fa63973434c55aa71365cc7e4e2ac50d3b3158c4fe87278bc544884962a9f287234c55f2628a91593a371f2669d92393a5b375389ba7e4dd1f93d1493d4453a571b4b48fa7f1567848a36831dc3bcdc8f26696a4ea763896a3f1d4549b5f9278bb148d98e4552517e5395e29caf8fd1572b18a724411aa72be2a91ae53f2dcc755d379d8a191292a32a711957abe9f90e4fa6c4d8d72b13e53cdc455255785cc554e5bc7e4eb5) (br 108 (k 8 16 0x254a7a57272bc9b13550d192e49684bd954599ade6e5789ba5d3329f234664e24e9a8ea42a5c99a4f196788ccce3f1d4949ba369fa4e8f893a2e8fc64972ad5e4651f2ad364f5454945b95eab5caf463a2e25b2745d1f9188d4749b8c896adc9f31d1726d56c522e45d279192e47d571509b26e8da9e4e4547f27c4d67e8ac9e3e8b84a597270cb93adc92a2b1f5788d94e3dab6afa2a91c7caf24e57c5d72b5) (k 8 15 0x8e97acf17f3f2bd2717a67c7c5f9665b92315ec98fa4e2e4649ae65896ca457a74b9a18b935cb7959452e64b2707f6591b24a99c8d7357d2d6b84b652d75bcfc9d97246cb957daebf11b6b892b5ec64ac5cd0d2593c5c8d9272e45c90f3b156d75cd92266d791c7d6b150d75e8b9628c54f63a2a229ab533d194ce8ac52664e9766798b2514599976ae98abcc7462abb29938d717662a4629d9e13f5ad0d37316532796853926d7234b949c9d49448d3f6b976bd27e679ae93c764212b9d8bfaca62b9276a2a36af2471d17257cafad3331254ce7f2346d6a11ab52248b2c4a756b5ccf17e152b52545f95b596056d6b95f5552d98c5c6b8e632d0e579254ae96b48d7af8831dccb29c5a95ad79688307b2c55ad70ad6ba9d9229c7732cd745d3391c9e2ac7))))))))))))))
  ⟩

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2_R1.H4 := by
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
    refine use ([(109,true),(128,false),(110,false),(127,false)] ++ [(118,true),(111,false),(105,false),(108,false)]) hs closedAll.1 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [hp1, hp2, h110, h127]
    · exact hFq q hq
  ·
    refine use ([(109,true),(128,false),(110,false),(127,false)] ++ [(118,false),(116,true)]) hs closedAll.2 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [hp1, hp2, h110, h127]
    · exact hFq q hq

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2_R1.H4 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4.result
