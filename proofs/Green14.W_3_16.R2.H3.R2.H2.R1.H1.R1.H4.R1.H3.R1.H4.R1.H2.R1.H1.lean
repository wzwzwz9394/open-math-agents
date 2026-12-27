import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2_R1
import Mathlib

/- Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1` (p = 109).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1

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
    ClosedState 110 238 (0x40a000000000000000000000000000, 0x180004000000000000000000000000000) ∧
    ClosedState 110 238 (0x402200000000000000000000000000, 0x18000c000000000000000000000000000) ∧
    ClosedState 110 238 (0x22000000000000000000000000000, 0x1807c4000000000000000000000000000) ∧
    ClosedState 110 238 (0x200000002000000000000000000000000000, 0x1807e4000000000000000000000000000) ∧
    ClosedState 110 238 (0x2000000000000000000000000000, 0x2001807f4000000000000000000000000000) :=
  ⟨
(br 116 (k 0 0 0x0) (br 84 (k 8 22 0x12296a33812da928968d2d52ad374a632a1096a8a5152dc8ca543790932bd4d5953d4b51d6a956515254652d4f653712da44a3221f2519ac5355171aa949569bc65436925a8ea2e334669572557466d349dca51d4b633612c25952d2f63257847c65235921e92a2e8e90f8284ac9f50b548f2ad370a338d84610d28e8fa818cd243564e22d2d8792582a3a16d508c36696e5995ed50c32bdaa82a4b291768f2ae334109b3364a82a7a4b58a6a8d5334c38cce42bd9a5f97a61ac4334bb2fe326188f2ae0a17ec52b4ab8e8d52fe27210a12bcb12dd9a568af2aca55d97a2bd135fb645997e5a8b12547d6191e534c32d4a15d97a2453d1aa5a97f132565fa7a6ab0d8b11129669195e861c3d0521e27d4282a3d8b09) (br 108 (k 8 18 0xad4bc8d2d084a5c6f20d1e94a6f1914a5794984aad0f05593a87939151239cc4517579454a61212b43d424d95e5992a5e9cc11b553a9068795a9d898892a2a0956ad2351115ab18eafc5384e83990d9715ea71315a58c75095fadc5591a233274dd254cd2345d075088aa3aab528a1295662857e13abf2aca1589174549ba471d4655acb1134a50f508a12363223241a228aa6c95a1f131553aa72af1131d5f902d50fa6589f43d4225489244a514a831229fa12a1598b153858c64a157898c8d494650f5e90f29d6ecd1274a5252530745d4b22f3750841a3d374a63244d1d49ca9afab0a5309879092bca723495264b15f90f45d4d10950a624a94ea52bd56bb) (br 132 (k 8 16 0x117282a8a232b51c32a2e82ca451c654d54541475509225050544cc44bc93a5f650c23cdd54511e308f21a53a55a8b35415424ca634925659505b09571911e50a8a2acbf34e62242a9aad459e855a1427d56958cac487826a865a69a0a21e82a44a7a8643e56a093f50eda4ad4798a8441cf69793e41d3b4ace699949294b4286532b25298a5a8e9230745ec243d0525683a0a87a2ea1142539e43493e99166894788ba62979074c5434ae52a11f445da64a5174761e91a2962c50a095ea1264b154d1e23ccaa58954c5024752122683a1e8ea06c2979053147d2644d65697a0f314f652cd) (br 88 (k 8 16 0x48d251a69197f1326e69c5444ab31d0cd49e2e5a5598e850b548189c8444ad2aca2a8e9134f6434122a455212bc97c76633943c30c9b164692652a30ce2b08b51e5121f67a5085aa44c32858b1119a12298976a7abd274751326c49b0c7d4088d19a972268794217b552859a285965ddbc668af5e97737479134c5274744a942af23c2248f2ce76485422855ecd6a85d8959887d93a44a117e4ba6c8babd5719) (k 8 24 0x26493ca54918a6a9229399b174bd2b0cdb09ab130b32556a26257b557e5b976568af1c4b5669295e8b728ca72acbf27e83a6245a4651966c349c4fabc43d665392344d5ecd2ec496529b956bd226618d23eab427d9a57859dc4976b5855244b967216aad5422f49f0d25ea8457a6e9393255ad41664fabd42538578d2a15ab55024846a95e2bc8f668cd44d7a2bd131f55aa1448aaa0a1e4951d57aa10bd50b3424ea19b956b548c649d5155316e4e4791664bc64895a9132bd270f691966c309795a8a87afca489f1d4bb98922b5508a2c4c98a8ac30794e561157194a8b1a57315851216a894a542915e844c4d29252a4b0c49d1d9c8b5ac93149e5291628bb226c510e97af53311)))))),
(br 115
(k 8 20 0x4ced2aeaa2a2a369ea3aa91532d52541050acdaa5799a92987212d42f5020b33347191a56a8ce51b17a619672f54a829896a90c548d8a3272af294a72a4ab2145794654b0e2ad123268c14274f64ba568a8ad0ae4daa48929c4093e4ca42a15a966618525529fda45493f56cb348d445496a48d142d5522a4ab11291ad64f39246558a92ccf62e8ce478752853321628a924448d4539484b32bc796a8a94e52122ac32acaf68c445998a6aa422d45dc6d3149d42a492130e525e9112cc81224bd30e328ac3451d39979762ee364e54624e89c452f51c97a369928d6a285134bd1b2ed9b09)
(br 116
(br 132 (k 7 13 0x2d4bb2bc970a929d7614a429529b6097e8112f90a3a88a762931599a1e4ed0f39d1454942295155a9312958a14ac53659e36490976a14ed831b18262a9653d318d8c52c68ea1844b04952c4c595890b04a587aac52a9a8a8a125f4d56c97a6690a95155a8971dcb529d0f5d99e2852f4850f1431b4ed830d18a5595e8f) (k 8 18 0xc52ecb511b5d98a5fc7448cc4939464fd6a55a625fa1c49d6a6797e9b16a5fabc608ce569623baae4a443a6e54956569825dc8525528b52c421ca59485747d3e90b04bb9389da9ebf49c9f94ab557887176a531443cfc438ce93c8e3b0f0c124cc52c4d52bd1d87c5c608fa679762d4a4a22bf5792752a3a98c544ed4a0a92963e43a5a9db0429ca550652c514a4393ab59389da3e52b04c5988b52fd3157c14abaee3b8b53550e5392143d33121a4a36aba7649a3f455654f5291e11b4cd6b4521e99a373b2ed5e43cbf33c67c85393563b0d))
(br 130
(br 96 (br 134 (k 6 13 0x798893144c9c26cbf2b4bb93ca49d8b688a3f2123e9da664ed2794a430f08d33688a768ba6cc52fc879393b8784da772761a9739) (br 86 (k 6 9 0x484a198a8f84e96455a531f4dc9c4da4e9fa668a862c9ce71302bc3d331deae19ece1cc90ca49d93b0cac8f21c57994847c7e42a5) (k 8 20 0x19c9f4e423cab848d23ca7222b395ea529b1024ea5247a0c5ea3eb313aa9a522dafc8889d27cbb2ae721e5392a4e21c55152d3f4e65223d29418cd4c513598a9a75295fc94616129ca5292cf42872b08e3bc7d1784a7e9ca6626e4e23eb323e4e57a9b2fe6249d29505110bfaba9a2f62331b6894c253f4e4b2aaea2a969fa728acc6c210e61a7288c3d211572792a244d82f48417e4bc4d3b49ce2bca4243ca49096447a53592654a113292523f8c244a043fa3d4649d154853343c8f2fd7648488a768fca48f5488711e9126ca555b4489a221de3e1cc39c24a5a985194a8f206c224ea32ec89cb44f890a7d4a4c8a1a8327519671f24e98a27114ee5207f0912788a769887e2da268729556c5))) (k 8 22 0x186ad2ac56a734512a44c9156891cf672544cd5064b29066a64ad9c9334864b190a888948c972ee1a0973ac2ab555465310bb33d5a98a764e2f4bb2cc9d87a5a5b5554652510f578bf4a5452764e22a90ca492a758689ab55221a434b356a456a28686a569111249d2d3d952c34c51362889ab4c510f3da26bd4cc442047d1dc8f28a418ca47af4a72a4ab156c525247b0c528af294c38aab68617aaf26d3118a0932954b0d138890f25687a4f532acb4aae9fa96baaa32992b4451ca78fa664a4ab93a2e4a4a9514ab10f2cea655a52991ec8523e72146b5a6889264265569488f1947348b141672923c59aad8aa6aa49889a62ad62309))
(br 132
(br 136
(br 98 (k 7 13 0x1552ec8fa5e878972162647d0f39d14898bf2253993a76272912f98621e9f1ecc30b50e27ca125c7721d2739ca425ca79ea92a18a721e5629e3e47d29516264ecb387a3c9eaaa8983990f3d5551f44d665052951539153556089ecac9dd553927b1d67955b489593385664bd4e4bb98c6c27d323897a588975490f4484fb048f1c4a92851d4389745c8f2f8608e24c99e449dc8725ce6ab) (k 8 15 0x48902b52c40a4609452d428ca16265b28bd2c68a2831516345988d6b0ab8b04c2ac4a9aa9452f4a297b31a49f455a8a4788faac87c6c95a3e97d4c56e1e4bd0f4e6c7454a67a23d3d4a6f22928511455364b11944e56343e7b45322a08c146932549b365456da25648ad4d9b087d6143ed1491264a2b64bd122b598a24256453ab5a3e8da2c8755169242a6219e599125190a811474512baa8bb98c6d6a146b55494546cab588754c4652d57aa1))
(br 96
(br 134 (k 8 18 0x47d1b49c20d5f5346733d5756e5e9d92f8ba6693d8c3992e9391f49d062c848a6c8f2fccf55050aaf418d9678f8a193927a991b44e6a948cf0fd4b57d2997a7c1232f10b1b4b8ee31294aaaa114239accc58b8c593aec4cd1710e8bc6f0259d17c99354cc8713f1b23717b789e45d764ed1754d494d45a89f509335fd349ddae4f0f12e4389dc7d2f16b270852f6668fa77174d8bd47855ced4947d8a1629b27d7f39) (br 98 (k 7 14 0x12722e9d917a18bb27d2b51e5e25eae45d1f9c91f4e4e74514755c778f9614be4250e268f0aaa1f57509352a4a1429174bd3344c97d0e5a24e9f24e47a8cb38f92f9dca4a2ac249cb59c8752d70f2ecfa0a14f8b23ad5d61398a152aac44b4e4a50f283554d449e82a9a5e50e6b6526a90e7450ecb8f5084bace8ba86e629642cad5543eae2a7554e50f9d8a0d5d3b59d274be3f1b) (br 80 (k 8 16 0x534dad145fd9496aba94a14b52425eafa486baa685ac855d96a5265141cc88a5854351581506ba4ac9b53cbf9a9535525a90a9aca8cab296a253352d6ab9d282ce8bd5f55d4b4ca4cca1cb4ab9365fcd541aae4445d7687ac655d1795ab658e868f941282b0ca4a0d7410f2b8da53352a6ab8512f4ed47a2ab296a9a9488dcd5450eab0ca6ab792425d6522373551529aadb495a8eaa97617a3e9a44f976994a4ca46d295554522834a524ce9cae8844b90ea3a438d17648af54a0e74546d6b3103a90b615f5534793555d174be8a0e67715c872872745d5749) (k 8 19 0x234b54541463bd850255a529b22a488690fd4a8f2fc4c5492f28faaaa5a635717f435368a13651c7c5dc3d272cea623c23e1e9b5591725c872cabd8e68f8d9f42445f21d5651952514732ac871347d0ca51535b4a824696a43cf48da539d156a9a379127b8516a94de494a368fdb5662934512e93d4c47aac42a6b294d89f2a5295f8d9575492f585166559528511a751365fad515b08ab4a44fa72b322a32afab4a3c94afe6289))))
(br 141 (br 71 (k 6 12 0xb387a728eabcbb05295251d5cce2cca55393b43844a852e3bb145da1ec58b35352e5345b3baae43d671ed0ebd1152149959886c3d2b4557a50976d9) (br 61 (k 6 12 0x5cc975094a66952bb14d43c8750af4669522ec9f47562af22422657d5cce2247143495285315562e4f4a333cbd2a454b350eb30cf294b12ceaa4c6722ce3a2f4b32a576c5) (br 76 (k 6 11 0x4392e7d10f190a22acb13696652a54559624f90f27d6689095599125899e529522ed9aa70ea25d7625eb52acbd2c6561de1ea10874b969448b9cad395a443d559e214bd47d664f52121d4ac5) (k 8 19 0x12254b144fa1f4d1525e98b391123e843acd1525d2a166b1224cf364bd2961a162651dc894ac95c65420b643b3c970651cd2254912b362a143e8b3454974a8a78691d4ad4233cb325d8a2b0870bc7595a728ea1e2569522459c64c52568e98aa1428d44ad0f1a90fa6a7208759a2a9516667a5652a85191663bb150a3f1274e56a6698a5e96219f2b4750f5089749d3921ab148844942b523244a94cd112bd142b10cf2d9624b966c5429242454e6288920c7d08759a2a9514a59c645999ec54294c508faaaa629ea1a448b12ed2a33d31629745a952364a9599622bcb35392717c876282bc7359a241cc65599f4408e6950a5489b258c342f5223c95258b150a670ab2c4b38f8831d4914750f50898b15266c8b5334b11630d14d8ca842c4895991d67b150a71)))) (k 8 16 0x57966afd5d771574726a55a8e8fa42b0a625551d94c5c515298b91f3325258d1d5561a9ec9c52e628acac2d512588c5a29170af4750f8bac491868919495255866952810b35a95262aac2458b294c90f07b25c8962aa45493287b351f390bd8c8b1448fa2d4cd4a875475422247d106a1be88912ea110a9cb168a28e95a72c594853a449f13148ce51d868a725c8904ba456651af42457aa50834752ea390a51891104855397661a844a57d62aa6a297659aa45298a5e8c32f542548a14f53194b343a9228e9760ba914acbb5eb651e1432725c3356d508fa4aa7a2d4cd52e622d6321665f91250af4a9334b5bea044a99a5094a5486725d7a62a3c668e662a8e9ea624f8c548931c6a56315159cca5332f))))
(br 136
(br 135 (k 8 15 0x4dd3d26f5b5ad6327f5322f2322e3389bab96f45c772b65dabe6e45d374884e91e8dddc57cdca298b413550f3b05e96a92abc51a1c62a45120c59ba92c1d6d3b1455694245eaa5144ea15a292a6c4493b4ad3756a4582147534dc9bd8caaa4b6b21ca4a6f2b8a97709f2bcbf4d91948d4d8315b26c91569128ca4b6b3d8514abbfd6cb1e5e47270ce4dd0e93860c9cb1cdd7716d6064ea2d345352993c553fa98aba249ea3eaab053f9d8b1aa72747e46c315346e6eab85f9635b46cf62928719c1eeb6b1aa7274964619c475dc8da6e875993721e2b1d) (k 8 20 0x14f3b4da3b2f45c448cf2256a1465aab4bd4e88930abb11250af42268a9cb14d514544a62b548898912b529244d148caab39588aaa4b532b78915f774bc9890644ad4b129c5a956cf097534cf56aec3d9aa2bd1356afdb258c9f4e432ad9514a32d53628d296185c68a591e4415e5394a522ad09b30c91569f45a91330c9156b765a529c2a0c9c95a8910656976a4891448d5214bb94a844e52243b144fa7256976bf60c9c9ca3a61894b1abbd0d2f5ac47539adcdd6319f3b0cb95f8329d5a5d97f4b93856b52cdafe4dd438eac7274bd5f918a5c9c59abc4a6e24fa72c38f93b55cbb94f1f169a1a8b2789c843655925cc6a25394646a98a5d9199ccc52249cb49b2ad24f5517b710f26caee262b4d52d4c5284b18e859af4d52d45a93e890895a976a12c55f1b))
(br 135
(br 96
(br 102 (k 7 15 0x8bc953b091a56a9a6e8f46cd592d0446d2da0cd454d1b4cd2392ce444a4a28ca52eda22372d1471f1dd8a10e8f2753710f1b132d550c845f5491e5124d426d1fac8a26a9528bc944d9aa8fa6b550b3a1d372f9371df2f6150840a6c529528f1421dd1e8fa8c3f9024caec9395356d2346ece23f364b6669f688b3051cb4a919c8e47ca1cca7d1762ca4a0a5247c772f5123e92d47cbd4e5a315) (br 97 (k 7 14 0x8f1370d2525352986a7a38906651f455d7751d3749c874da243d8bd2ed1e5188719d27c9b12baafe2f53bb5929485134eeae28c9f2eca99cb444852593aae1254868ebbaceab95c5e91c429379999d1e24e9bc7c94a153ead10d484ae226bb238b0ca45191f214384791a3d946872f92b24e3f1769b90e8f55d3ea1) (br 137 (k 7 13 0x31410eab58454b551ba0c94a0aa31516724a9dd5cbb456830d24aab96b455612af0da0d2492a368ab443390e55cd92b71f9394749d7624f1f8ac84479565f89f3388b2ae4e28450acc8f2ac9f0a14f9576749d0e1668f91f4759d2728aab8d2b58a5b0e243390e3ba4eaba7cc0a2a93d05360f68549d2329) (k 8 24 0x5065a5eaa4852ed3d4550d52443a2f291768ac84a0a1a28a46c5d574b53626cbb908a554e533b04b6729b9d976912522523c9dc672fc9fa28a1272a6a4b454389487b2b7575ae8a9b1b86f45c672fc4352550a76969b25ea1c8fd645a284c5345392672515186a5a4cc1bf2a16b4e51d4caaa7757949a290afe28b2945521346d62a694a768bc35214b67254d2b45e4a9b208a31333d946bfaae92a6c96364bd1534ed179c88723e9f5065247e428a93347e4a9b2a84f8f6a12aca30ce54d9362d5b3d94643555284d1b5a4a9b2f92525296894a2f0d4b67292a6cbb3494149486dac56cde8b8ae3397f57354fa534ab9ab291366898a87252bf528378f629a6c8322cabaac434ee13a8c3d97c518f6419166718a869429f21d7f08794a5690dac285463e91255b552327))))
(br 104 (k 7 15 0x1ed1527e95afe5a45d1c51510e4ccfed61cd3719499338b3c8d3f28b3314fa3d4d3728e9bc7c89a64f61534dec6cd6044e68eb3a6f45257592471d47c949fa464a4ce3b90e8ba4e559234cd2b1135b1ec8ec553f9c8629568711e4099c559dd17b0a8ca3a2e49d138a917529371be7e252928ab8ec8d3f45672ad11254c89da4a9d8c89a6f3f4ae4b57033d5c4755e4fcdd1752a464de7f1b) (br 108 (k 8 17 0x9993691a569da4e22e5064eacabd3b2969a89ab4bfaae2525593ab5d1d6755e2626e8b90eb323c59a95238e915294bb93c94588f65691721e761338ba6e43accb58e859d665a95e87166671de271b04fa945148c895088745d574dc27a671f557a3aee8ba6e254711f4892850d43cec27cce8b8a143c745781d68e9da668f1fc6f59cce4a57709ed8726929695d51f4728ea0d9d0f1359845d27c08aa454fabbadab1ab2af4ac21c9357cec4f90e4ec7448d3f455934956ba396bbb87715c89aba4f135f922d5) (br 148 (k 7 16 0x1452742bcb324457a4659b36c262b551b0c55551518649e274d09ba6dacb3a6eaca728bd8444d5d5a1c4a128a8ea26ad16989a3ac51412851e4cb364a21d25224a31129f0f6a114a89a3cab0c34f91ead2bc4395e37acc50912cd6a8529669fd5cb3a1c8ec5e36a900f6af29542a091259b35514548ea76898d6449861664498650d8541668c3b5aa5aa15344ed29fa82cd19a89c564a48a3719) (br 156 (k 6 12 0x23e5991ead315250cd26e9e6186a99a61d1c7745e76282899385dace3a2652319136669865792747632b1) (k 8 21 0x44a2f6128aa91132955a2a48944d8a152a11f4c566c6c4fd9a152ad3362695c9492a4e868a55a525434d22d6f25e4f225a49a3ec52bc48ec262a56a115e8bab552d508f548b512a47d1e3aacc27c9330d9a3caa249d5b909521eefe19aa517e7bb585493ecd47a8445552896a810e8bacd42d55185d95359b35512f4ad25636a6f211375694647956142c3142b36aaa43562a909e43559a8aa42899294154c9ba9a3baa6a153c3bc4c6a96a6688923d0e3bcee371916a3159a334c54f50d6a9414ee329102956a66a84c58d85755e66a84c549c7d6aa7a143134ae4a12d485155f847ced1359850abca91c59ad51765e8af2a4bd66c9444e9aa9a771b8c890c9692990a12a4c54f50d6a862d84ad4f50d8d89ac4d2b9285aa2a5496613ea166b546a957252762274d3bc6e323544edab192432526e8cc6e8249692b1))))))
(br 108 (k 8 18 0x4fa849d2d4ab142c12f4256366aa8a9c84bab48daecd50ca449514a55ac193a4447c879c8abcbc8799a4613e439069cb04bd272bf13e4195ab89555a673950d5569554a6724ed07af24a304b59c9dc6a93951582ab12f4e5829193897ce49c91f374ed3348e629b13a4856623690ab48d5d9622669cacc6aafc93ad5361aab52349d2fd0e2b49d2c4d548c745985da53215444696aa116691568ad27d1d14eb32c44d95abd518a12b498a2a91afc4a95ab3245aa262bd47abc5da3a2b4bba4a624c46aca52393893b06a24ed55475254bd27a2894ab4bb5562a2b51d2ed25909334ed1d4be3713) (k 8 16 0x8e95749e72a322ad509d2044e9656913ab49a4295766798a79568691e5aa5352f46c3c95a8d9c4a35a84fa3ad514a4d9864eab4a3276690a54749b30c9d569ab492373958830ca550ab415e4bab5436323d39448792d4692242255a9c8f66aac523210ad528da4bd2146d6a355212628e90a61ce490ab51b5892f2d459a633948c640915854d25d4a62ab4a30a5b8a3a25d2348b56432905d8b73b47e4244d1f11f89c6cc30d28fc86d210e99c4d154ec8fa772144899c4d4b4ed4f13bb18a5bf97721a493b3024bd15a4aae9f0a15c4bdb4a44a4aee620c3568ce48aaa5dc4c56aaeaa9773b4c455cb4b56e22ae8fd75695d6ab270d5b89772124eb6a631594814d33c8d3562e98cce769b0ee5e90a8f877214aaaf51f4ed3626d064498a5fa6e43c9c4ee4e97b0e72c1)))))))),
(br 129
(br 112
(k 7 14 0x1831f49c485194259e4bcb928cc196ad45c99e0a2950af25cea2da515548d4a848d550aad6091f25caf097569555258d4287f20c975bb3c5552a3e95a5cb056b1d11f4753e4b8a62e88fa5f1d5b89d235325688ca3ab711d4dd192752183a5e9f23a90a32d751919484a7c74774bc12a4ec765eafadc16f074be3a8cb3c4756f1f12f8ea328fd358249db2c523a8ca7e2bc9f23c99315573663f05)
(br 150
(br 106 (k 8 16 0x90a2b37494495635cadd0912fa193d4654259c9ea32a157c9c579a259c7f5a89cadd6d5545bae44e56e64c94a3a7e122bc2bc8e4391e41d1e9e2b53951cbb2725697657e8eb793c7c49d455785692a9ec9d454ed2224ab5528c14948b1439ba4eb55c92549e12bf047c954f47d4a2d456adc438ad2d54abb938aaa54715245c48d559966493a5296ad184845aec9332c9b284c10b550a3e11ab54894347d769f2dd7307097274b71c4a7a66a14658225cb7285195493d495195788ca8c508571fd46b70a14656e4b94aaf6895a234a120a50a8cc108b46abd72465252b4569428caa450946c1648a14252525ca7922a513bb587e3391eaf5f8a315e47d7d7316c56a5c4a92e792668f9bc46a0c5c94abf23e90a4b0546576d7) (br 104 (k 8 17 0x8fa55450aa4890a23e17c6f47d232723f1d11a50b5cb95d885b24a125d3a4749b2e45451a50b5d8225d5ead11d2b56e3f91e192a322c7f214916b88f53d3735d2e2ac974e94e494ab57a942de6e9788e95a4e99eab4663f150b7534c92b5ae4794e2b59e16ead474d7578b72e4ad2bd1b4892e35d77052365188d94d50d259fabf27127a1a6f2f5b849ebeb751d2f3b84956f2753cfe2454728f271231d2b4bb8f82b4fa39909514538b5312ad222ac3f52ade0e2322391a1ecfea7c1c4c67ea5a364c52550e4ea39274c66eb74b943182a1c6450d1947e4e3992742ec6aca9ea28859d856e35795949d98a442772752d4783a3e92c244995653ae59e4c48d855d356e6589d9cad697a448cc744dd252052f939365bab55eb5) (br 96 (br 86 (k 8 16 0x10f1f4dd1b4444ba6f250faa08974589b2bd6a9e85e702318f25da1caf15ea592c9c0fa48c9d7e998af4585fc9c63c1d6a55ae45794a4fd4f5ad4114a2bd36a1a4f253e8cf2992549c4960e9b3789b5aa673b1729391f2b65ca6f114869e2e46fa0838972a7d0ca1d056b0e25cc1d4d3e84b9f47922abf2345f91ba9604348ea1a4b1be8f2648751a51b6d24219216234f68a90485a945291ab99294f5051599b5c4596a4fd1faa8b6a2c46ad60e53c8aad6931d) (k 8 14 0x4292b491162e6aaa4a322bca7b5c5b9ae8396c2dd06578ea5d9ae6d11e6b95ea308d464536ba722fd1964b1d3392a944f5196b97e2b2d714d4695664c251d8fa5e58c8b4ce6f1511a23e9bca44d1d54216f1d2349b20f0911f41e4e8494d2763aa11365299692122a3993271475ba6c2457593aaaaf0b71dd6f31ccf8387da18c1a559d5569b1d8c842e129da32832fc9518e5ba6caf928932ac419224db1c9792f9ba4aaf1228eafc5589b63c1d72b5)) (br 90 (k 7 16 0x83adaaaa5e92996429f458a82951074551f13f3148536ad24e9ba3e19e63d0c4f99e539ec53e4d892437523e9fdad5a23a9da6e93ab65e4dc4c66e93ab64a57c53906cf4a467ae2284eaafdd4a0aea494942359e2448d63976ad838af1dc7f41c29536c72fd9611b6399e57a4440a849ba0e4dd0792a3321428a747ccb2bd46b9) (k 8 16 0x8da1ab6a7a3ea4ae464cc423ea30bf9ba3f1b32d7305051a7495214bb5cc94275055cc548390a519965593a5f9152ec6b96e8522c5ba7435e0a31d9255a8d7257a94469561c531275922224eae62a11f8da4a5dae60aa9236639965d84ea1c9f17657a049524c91126a71028b5f8a929c912149d22cbb28d0626690aa4850ca42a0a91116bb07b1f5524888342b1d1a14ebb55853a8299a4a299513e9e4519b4378fa850c726cde3e8a353a5c4fa2c4da1618d0b26d8e9d11f41c90c95ae282d7989254c64ea964ab45ca6228c35cc72fca792b254a14e51b5ca526c4893a45956b92ed5ab1)))))
(br 142
(br 140 (k 7 13 0xc94445843e9374d18a5ca8a5d2160e07d9fd34af5b907658589925c90268b370792ad4214a6add6a82ad29114a5c8f262d442fe8683907928a1a672716f3f2d6a1d1c92a7693adeb1a7f075a820aea2dad52a4d5692c7810d79fa3e2d64e2d48b3456ba393cae8bf5a9a223cd72fd2792e0c6b98e9396b18f4d8f9ed8ac1) (br 130 (k 7 15 0x4c53d27292a36a191bb79334f543b3b3cbf28ed71435a9725785cadc8f5f84c546b4b14b90b784a8ad12bdaf3f18a5aa6698826d8a2554968972b751ccf2fc574d161cbb2e4c951b5c8fa18b55696150d474a53165868993092145b98eb53664b1f) (br 165 (k 8 17 0x97a3ec514a2f90eb72c415a4e89d62a436d2460e2de5e5b4ad4544f2459ec110e6793eb91a26793a58972af1251371f59d3f5bb6419692a9298adcaf31e5eb3867add672be7e53d3f6c59b50c524952e59e63dbc33d8753e769fe0d5b8385bc1e8e0cf2db1ea6adc9f31c5198e3f93e2756f5b9cc4fa6d4f2be3eb535c2fe67aa33b50d6f8380ff064fc1e7e2de9fc1e8e33d4797860a1ccf8f8989f5331625cc9515294b563883a8ea3143569424aa2a52b05aec906c95e5aa5c4c56ab79f98e1833f2ddae31d6735cb5a4a5aade3e16a92b1c92ade5ebf) (br 95 (k 6 12 0xad294c50a78c55aa4ac726a3fa9c60ade5e4bece26a9729c245b2b79f93f6b89ab04c515ad92d45aade3f55) (br 100 (k 8 18 0x1aec520e6798e6bd548f9ae638c63159e4550e0b5839af3b33cb6d34c5aaa0c1559d8c7079f89da870721d774f883a633fa385aad307a78b4d3d8e131a3acf550c1aad3d9e53d4993a5c43a4e485692452e182b5274a36794eab0fe938c735e3e33cab97e6c172b5424a7838c18f852ac579364c59291f31cd719ea698a8325f9b13b534878398e53d674fd9e9720e8faaeab9108fad4a5456da12eb52964ea884e60e9f33cd76293b2948a9b28d12f5694b51097838972958e6ba6c16a90a7e0e679aec5aae1c8aaaa454c518b556789fa9e93a5c9ce1f0649c118ca486ab0729d577d20ea38ab27c98a86cf9f8cf97843a7ccf8f8a3275af73) (k 7 15 0x286b3a8e3b94ecf14e14d33e877965ca199eb8c5529978a1cbedeb3929a3adc9895e304c597ade4bece24ab2b069ec7196112978f3211a4a12058a4889aa8648b3c9b27ea1a8e94a5cb760894adc4b8e6c892aada4ac568c1c2b8a1cfd6f5b93f838fe4f95e20d8f1f))))))
(br 130
(br 107 (k 7 14 0xad29c24309264484f3256294a47d294c52568adc484a1c24fa16ea4a629aa8709929159e9374c4aec95214e95ab92322429d25c92a8d8a5094a3155a47d194ed31495a2354ad5caec5095a9892e929254851915a50adcd12edaa5288d28572af04295a64c856923e64c264a31672c7) (br 103 (k 6 12 0x1f4916493b1321c32cc95a93b0924a2dca15a88fb2cb784b142d636485155696e2d5162dcb546d224eae45a96e8490e4891b2b492add72c70b532612a31314899656a36928ad32cb7284ab5ca72af) (br 143 (k 8 17 0xa3354cb236c72fc929a2b7048b6448ad448aed6e176b73f8b9344c9438b7478a9544c532462992b54f899b15252d492b64c963c4c455215b57244d6a16b1368abc5b57268892883bfadd87113bfd5d9b21cc727aa0e353e2bccb294bf31c6597e63b6490b14d1aa8874fc6c96a5298ab71a2af2fcc75d8a4cfd430c5b6b1a356bb2915f3da393f51cc764c246490e5cace4e96a578912b4b5364c9639354f68f4f14724a65ae4c9909252d4bb3454d324cb848c9346a331) (k 8 18 0x27e4e93e54c4d312e42dd2546ccb5c90962856996b92124cb156a24a2bae4c93548f5d93d2527d2449acddb2bf1256aa725696a9889ccdcb55f9a2af24a2d4d92a525315139ba6a988d5316434f172988b94e55f4721690a328d8a6c66be1f5314f5192b51e57846d392953e5fc4c9b0584fa4c94e5aa7c46abcbf2b63646c5ba756f57d63ab81b8c6aa95f2192ae48d946928deb797ec93666e0a92b4c9544c59bc6c6cc969ec7))))
(br 106
(br 95 (k 8 18 0x1cc8456a73151af0901ccfa84a949941a4e04f36a42af06d175412da9443adc908b6a16b93d4845d1b67208d92a928ca94a164b041173d555424c94a4a890a347f26f0b49d5e9112224a85a32d74e4c953d272454a8496e142d74e4ad2455e97192388b2a498a4a942488d728491122ad57a741331542491469250ca62d74ad3c94927290a8b2522a90cf68245460a2a9cc95091729ea4b41c886d2265cd5c46a470e49c84c7d2f081575724a92156d06fa0de92a131f4fd2fb99155b462d754d2b48aa433db4852c94c5156b95a59248462b049fa9b09246aa49d1f8caec3e89ea4b2716e4e5711d4c92ec3c9933793c7d0e252308fab749d220fa48cfd2784b644d50b50c57c7d673b856cd44495a8d42e6e2bd094b85365e9fa6f134256e122ad15b492e5454964e2da9f5554d2ed1f49e32b5) (br 107 (k 7 17 0x3044faa4ad34490abc16eb9c7c47d7d824e49d4dd454855e1415b9848b5495a4e44f58329515a22a58a11f5b95ec11419eadaa95c890a2294b049728ca9aa91f4a50742e96a12ec508478b2a32dc2ea9499a85820f22c942c15785196e52942c1515a2142b727c4f582a2a94a9628b68daa311aaf5c96d12f3d1bc28d8254a2a44a34795dc641364a9429d549212a55a2b5722949d28450a8d82c9) (k 8 17 0x9cace50cdc42d359baceb52529ed1c9aa4ab6aba9e84e66ea3abc9b89f3b8feb532626a79412bc9293eb584c7c9b95a2b491123375a939559768cc9c8ca3c4897633a5c27256aac83236262729a9394d6ab1350d6aa589f12148a724fabc4667e0ee4f9793e21c6346448aad5e33c4e6e2ad195c8535835a941559152aebe0c6af2ac679bc4e3e0b24886f56892a431f14b435daac48a8e5047d2a4d156a8456a8e2b52148976b54664e16a2e6831f25e12b71b223f195d9962e4c52b4c90ad0fa56a86264d4b691b455c88152a12b52449d192296325aaecd94f8283254bca6ca5215a956176b5484a93063213cd19bc4c569a22b56a55a325dc9cb94256e2d45164a9ea528c91ba7a949148418b25649224fd7f1fd195b9772724226b2549d216492544521a5a83094b84f95a5daac5dc651f07)))
(br 138
(br 107 (k 8 21 0xdec1344af06f6093a4fb1c568b6ab5524d53b4849daaf3726f3928290c95464cd494dcc78883894b2512b55126458dead60b241d48d1134fd4b4e53baba6e9a98e48a429d152972bd8213d3ea721f53d12454a16c72364ac11254a6ae8f52943283354853f47c2a54342d82306be1ba3e9fc9449552369224ea225783aa6a49d5c8d245828b1bd5a2968989327cb79b8c19fa3f251bc5493e8b16f09628a518e37ab460c4592bf16e183375294d5b63f19) (k 8 15 0x731f6261f57e267134894a4da5caaa824953d4e6275717ea717e5c94eaf232304ad514d92e57eb714b5045f94e5b98f455c864b1ca79d93613e5d956b93455e26b4157c546aaaf88e2c91e2a252d558abf18ec9898b394e5b98eb926c2d58e4dcee8655492b04d9314aca766c9a3419ecbc4fc6f4bc9f8983e8c1166aa6495d2424cad4a562c4d7e05a9f45a8b35589afcc95c8ae96a998bf4658215abf6c99313226b6ae58e2fcad15a9cb045baaad15789f5bd2f1bc20cad245826496a18ead26456b04b55c95531626bf0b55f98e4f9a2af9dcdc4f6aabf9922b4cf27cab98eb515e4393e63cdc2452a2a5255685694b55274bb5c96a26aad2d5b20fab52958abf18e5fb26260c59ca7eb55049ea4a9c8c12d69abf0b94f97e63b26131f))
(br 98
(br 158 (k 7 13 0x4852947c5ba0e5498e4f85f4fc93c1cb70a36ba0e5ba7ca54b8b72e49f55cdcbb15d9b8acc7d0b0faa2ca51126eaaa8b216ba621572b6be5bb5c1b35f89a527d93860a164ea6444c156093a46c954a23e89a6a90b04abc9c549629093325139608fe4eadd1184afc519760fa5c85d52983196b2d7554aead668d1c52aed8260d992ee8a242c1b5e3ddad330f641c955319) (br 146 (k 8 16 0x18ed72be5f41cb718e5b9466f20e6bcfc6ba0e5ba7c4e4ad5b9374b8b94f9634e4b967aacbb2764e6125c95923eabcc4c14846913f98a769b0d1306dabe87527cfb0913e2ec9f63ae6aa31c9f4ec4fae66eb50975696e4f9762dc9f4e4bb848b727e9731c5f1a509aa8795a48d5554a13e4c96f1f182b0a629ca8a84cfc638fea291147eae444b7118c1424a9274724fcb7d793f514bbc1d7dae276ada16264b78fa7ed723e6bc26962b450d8254b06aba42152c148545889574c96ed79bafc565314da124249d2aca93e8d152826288d556957e76a6c1d37089de60f2f4f884a5d272e4a36790915a5169aa91469d6b86bab4a52ed7ec91829086baaa5db0545486ba07b6baaa5db04a9be835d553eb05592a4cc953454869b19) (k 8 15 0x26a94a5f131af1f11f4bd27172cf35cbf9ab245c8d725f4390a2294a3f4b1795756d35e4246e723453388835c6f6098e6c9574cd74838fa9791f4d972b524e5f9af4f9acdc908d14cd21a2868d16fa17713286d74c46891349cb95aa42c1d16bb192125a8b510983a3697aae88e351a0fb1335c5aae4609b2a54246ccc6ba26e2e49b5ab0494a3e424bb894c490ce483abe97a6ea7c46da090ad56b4cc824ccd2444fb13137366ba4dcc45490a64b5ca556884a668ca428d232c0ae2b095760e4268d7498b1242622486736da2d544e4c1276b24deda9885ad55194dcc93e845a7eb526ec12ecbe2229ccdc5a953192ecc9a2898ad46f68d7922c994cd4f4ed270c78c993454d822c99609524ea8abf28a54c6454b25af4d)))
(br 90
(br 162 (k 5 8 0x20e2cd1c839469f2ec6798ec93645d8bf55451a7c4eaed724e4bb6892731d9325) (br 166 (k 6 14 0x4c43e91a90b1ad4ab298c944b8936396ec13445554b24e8f94e63b249f2ee4aa0c2451c58a833f4dd2f10a9f47cc764864c9539284ad2dc97609a29b02358298ab64aa3a724fabc91) (br 170 (k 7 18 0xaea86bea648532ca311390ad2ad0424af3a872a1106b9256da23e9091f5c8da8c9d489ca6ba9c855ae509468b218f1356b0484a6244cb94264260b2452a7684b6490af2949b2135195193ab045fb64d14e49f182c92ec609343e976da4c4af4ec90c4c4d0755ca5268976ba1473119260c4c3058eb92bd5a0b94258228a4226da2750e42b57264a251b25) (br 174 (k 6 11 0x2bc909476759160a82b913b66d473266e44cd9a0d8458d725d8b929593310a3c4d8264c6417257ab49f4e66e5d8b918e67abe8fc9ca527731648b9294263074dcecafa58899f57950e3325) (br 178 (k 6 11 0x9f366c63652164c95313444e49f324bb92db45c912988c11924fa725dd04bf27337272c6d2e4a9d24260a62182689374cd4b90ae44da873b2f28fabc8fc4c5c975a0cc64aad) (k 8 18 0x49492c25674c4d92724e5212368251c5593e5da7341182c99a9251432be4b39afa96284b95875a9d15e5a5215c91f1f62698850c4c7d072a0abc6094152d6990ae45c8fb9d4c66aad15e5c8b953e9284961486622724f8a3305925da744f9b21726756369484d9649f49895e94931899695cab64b7d2628face182a49422e4afb08b932662182c927d1f1725baed39193bd92d0450ca1a0ac3ad52d3a2854311b3114157d3b25be913283212848faf2a1c94a09212866acecc55b7520e6596e28321104515a4d92855a424d92e850a3e830afa0a96ad325822b6721963d8ba4ede4a5e2d31127bca868f91f898d99893144f36ad14b56dfc4c55a7514190a137123ea1a6339090ab4a35ca7c47c8daf8ea678cf47d96518c76091f262a1a3e6393e9b2e55ac917289a1264aecbcc664b6d))))))
(br 78 (k 7 14 0x36b5d391d42d8dabb6088f87d4de42d723f13242276b8c8682b91e55a2e418c7560a948d1e56218c4d57c79263136cafc8f847ccf43e5dc33453f57e4e26339575216b95f2a49b4c626226c75c8a32144b97ec13454ac9) (br 86 (k 8 17 0x31c8da9e9fa0e57b04d109b28c85909214cc6ba8ccb0fa9f94a93a26971064d946c70a36b8fa89b3d8232a7d4c44b8a653934392ea428aa3ea627524e98de55213652a630749ca714b3f4bc89c7c9f6cb240b6b5d929395e750e429592b14f58242864e34894f552689728d0811a4755e5214e5521524de4246937858a5234938fa7ed718e909359dabc47d439b91f35ebe1ae391353da0c9c6b9354a6aa25ebe93c4d821418fa360ea81c0ae24eccf90aa55d102194ea4a94a1cd55498c746b057218e47a6a5bc7d3f0b19929cb1b410d6a1a3f374389525ebf276cafc2e4a52157614a89afc6f25c8f33d82295b2ab) (k 7 19 0xab23485038aa4bb5fc242ca348a5495f4b90ca4d5fa6ea08d72ee320329844acf5ae3a86ba1c7720d76bf464da17e47a3e5ba0c16f1f44d7e8cb5cfa35c8caed1ac10328f23eafc8d46582b116d09b42d1960a635d514fa043a6ccb2fc6560a8a549843923e9dac48946b2457b443a93e1827d64956d9)))))))))))
(br 108
(br 131
(br 112 (k 5 8 0x434b50979c89fa5e8e25d5a52c8fcfd3ec529c9f93ec3) (br 130 (k 7 17 0x286a89435467a62c750b23b134944958eaba97232dabe93a494929f53924b0d272a1adab1a8a9d8ee92a6f4d17f5156325a758621a9293ab718668d0d510e2a8942c58e85b98b1d2fe3ba74a9236271b27a68a7629ea164541544714f47d43525345862345ab44715447d5b63b2d29aaa8a1a154d8e8389f49b535392364b976c36293754e4b21) (br 90 (k 8 19 0x12728cc32ec4689b2cc608665f93976296af4f276a6a524ed2730c93a865fc7857df93b4a74e2a48d4b50ba3862c9513af85f178494d2a29824aa6c52aa50b136c52ec7f3f090a5ab5a6d3b4251357d519f8648ea9ba58a9a76c92a691ce51d44e4e2bec91d464aaac344e161d499469bc68a426289fa36c52a5865282eb4495264d524a868a18eb161230d369f1964752728cfa2f891c24e615f47ce7094f86acfc1f8d528cde2b8ea3da5d36324bb284d11429f2654a899fc4e50992a8a49cbb2b65a8694b5552d4244bb0c5193e9ba68a12b4a915a5da5c1fe365da7c52a8c5193e9b9483b942619369f44c89aec93a268d8b65dab4a2194cb26c83284ad43532b70972ec64977278490946a2625a8ea527f2354a5486aa5c8b27694a8c254670ce528f67f28d925bc9d36a7) (br 100 (k 8 16 0x95504a712746d4e51a949f88731ca79389b98a2628c989fd891463fdb42b682c887d47d82588b14be63270613ac2c274fa4aaa54b251864867e899311f5258484494ab3274a12a41f5254bab4398ce0e685accde3ba3ec3152bb262a1942598b318cde10eb33f94d4ecb333889494b35da9e4e0cea71bc52922849fc9f8db54294529f49d2b64a4853f4e489a7f279e85197727236c3a6b1428d252ec6aa4aa731e4e0fb4b31c928971fe9e638d553c9d36354c746c12e39a5525354c537a3f27619251d449e5a9292d9ea548d16660b54c584c34638fe4951e8f8c546d3f4e491a6f274b67624f2555449e76c52891b52ca5a5c52a4b270c36294e52aed0e3169b1d) (br 145 (k 8 18 0x4f98f2d2365d98f555044358a2ecb749d0d2b4c58e9aaa10fe9398e29463b14ad355423d083639761fe369391c4955a6a8c7629446394e3fa3e1fd2f47d425b18e3f89929e5e8f863afe4397c7f47d06652363f8ce2c5162b4c5639bc63a369082fab51d93856a1a4ec74c5355427914a14ac72ed1b23b2149d3d5685b98263c251d26c6095a5d92b27868bb28a8ec248ea1b1b177276284faec9b32cc12ddaa8d24e9c92d23a50d5f96d2cb7a96c755ca5aaf2118abf89eb88618be871d63b27a78528d2bb244bfa4a53c75393f97f57c47475629ab2718aafb1cde30d1d166469625b9762758f0923b394853e97) (br 150 (k 8 22 0x6a97656d7c4a9ab4b13a4a9ab371962cca727c912dca9285aa3e93a1a25dc954a2769b29429cbe9fc9d5a294752b63a970a18ea1a2edaa25c8b504d14955a470a12edaa3ea3a4955a5109d868a16a82ecb331d2f2756849d42a51d4ad8e96c3a9764c4a16a8951f61a25d3a1429b05f13d2f270689a43d4bcc55a26e65a84ad2763a650c34a85094e9127daa0b34b9aa5b94e63c9c50cc55a8e9bc2547143461a7693a1aa16a81f52f27294294754bcc55a2b49d8e9e456a1a4e92a6a95731d372428ecfc4aa7e278ff2710d254be3f91e9f93f4b42d2e832aa0ea1eab662a285d994551d6129392a4e92724f3b5290d2ecad304cb6a85392e5d90e5b994459d456a62688d1306762ed0ea52763a8d) (k 7 17 0x12149c62d1490cf44b861b156d4c49d18ea5a7f3946c2969760d29a79459fc9e3a142a2aab1da691d27229e3b2711d51c9f6291d56c867a27ec1254a5b06a6a771d0be3793e9fce521928c344c2b52f2746daa4e52104f17c6f9393b1d12ed54192746cd546cdd0d)))))))
(br 143
(br 99
(k 7 18 0x25a8daac351d1272661a8e987350a942caf475275f9932508ec8c89a4e8eafcc956c5422d2556a142666a4285693e5898654b2489a3a8495ebf92a7445492c2c92c2592324f250a9484a669c8f22471346d4d4750943542093ae2ad4c93a509239da62871a44962644e2a7d27d1d13e50c257ec507f585425358a8683f8a6a10bb89b16364ed134251d659211c44e99252d854192c14e1)
(br 95
(br 93 (k 7 16 0x12f51c7749c5089f2acd30911b545394855a55d564942b53d899aaa59718aa1a991be4e9890523cc511a9f182ab8489f8ea1c849514d52786a3a59d4749d5a4960a071a38ee93a5447ab5aaaf037ab4954386ac9c6e354ee91) (br 141 (k 8 15 0x8ad050d53d2513a54916338fe15a3dd64afa0a5515241398569cca93489fc95054550d3ec4c21c7f1ce273b27264a273122a4564e356629116a21d524e85bacc9292a38997af1ece6264771ecb727c8627927274b7264a92d4fe21c9d4dd4745b0c8695519cc992892a76731860a2d62b0912d86a62235514d50b2a6aa49c6716491a390d0ea2ca82b5456723029fc9e561169929e51d5792a1c3991e45a355aaf) (k 8 16 0x51d37242385514e509b39394750e455514852d9b846aa254a1d0b51d373869652ef6af212989c22269ac54a8c24e157d5c55c82d1d1e4dce1378899c35718648adcfe2127099d173f18635515489139c85bb0c919594b4b63a24a9a9aa8ad0455c89b250eb8a73374b4b5475092226a92a91339c22bead15f92d1d394ac57d5ab4a737b4b53715a95a3a4368f4b4ece13994b44ce123a45682969c26712552d1356a8e9c81719e5670d5d5f27)))
(br 91 (k 8 16 0x2368757d4d24e15b4d8e92545494c75414b6124252915a9698b71266162524ec249b30d2714ba6a531d13a61cb61a22a86a652915a4ed7c4e62b3747626b510949d138698a9aa3a4c4939970d475099682b66a9ec4d09a09134766ea124e4d95e27a369229593a4ae3b4b4b541849094749b244af2745d93aad8885dc253326c2449b2be97272971d868a0abebb13d5dc9d334de26ab1418495ea8a729691522b09ab871212cb4dede24a505255dc2539456965e5bb2753742c3f96c8e99cbb9f8c321c88a2aaf0ac37156431155796c672929ba4a7399c8c4885a9fd3e419762ec9184ec6d3f2bcbb1e91b1a2bb13e742bc734f92250d235d93f52e567f176ab2924ccbb62dc6121fc8da5a5488584cac94a5a734cc6890d4f4d14fa4aaa922af51e9e244aba7ebb51e2622a5dd0c38a6e89ccca4ada4ecb4cb4963b05) (br 71 (k 6 13 0xc955c871dc3791abb1764f28473105a3a2c21d928299c1462ecce8755e12489164daac2365a1f4a52748d828d50ee68a54a555abce1) (br 67 (k 6 12 0x2aea387f112bb23a4630e6ec90955d996569528d0fea1064c2546424953457645aac61d5751a0ce112a44d0943448c151d50896a428ab2c82aed1a32cbb559c2af) (br 63 (k 6 11 0x16a82a4655abce1226156af1665a95ec34c5132b9c3570c38d94652c61d5c5aa5a5091a2dc6c85aa29ca428dddd5e709dc1d54b4756a559c327) (br 59 (k 5 13 0x2224263673186bb091bb8e6a312a52a0a5593238a22254a56085aacdaa355055d905619c2af) (k 8 21 0x1171d28d3b3845a94270abc26d4f30ce145976136752b51d27c828735a9464f88b28cb62b4c64dd1ce15791c26c63579c213345a6d3b3848d9821b9c2af9b831abd37386ae4f2364dcc3136cb4588b5196b18261aa285d2d7b1873f4cc8296a4688b55d5c4151d9b9579725e4246344eaf87105919569bddc9a91a549376710522e16276c146a6a54865d2d3631d1ce15795c5d95e7093b30c7338423abc569aa279b8a34cc619c33f16a559c2af2b97c296ab856a574bafad446cb537384e6519372721248936708356e693ad45cd6b4110b44d6b370899a8cb2ed1b2316c659664c9a25dc145a982689274daace15790667116518b528489a3a47579c21389b16d5453542d6a8288155976af384ce26670abd1b23a98a76898c344e36999c33713742ce15790b8dddcae0d53455a9ca3ab522651a36a1176ab3864e6f))))))))
(br 112
(k 5 12 0x42d051828482bd5b254b49295b0d48448c257e2b48d424c353c9d3721a5791e4f94f2f)
(br 147 (br 133 (k 8 17 0x24aa5ad453d6b3725f2d29ebfa7e978ff230a13547524ca0a74a94a50e8490d488869aa911226a966c31222b53a4a89159892ab4a0b1552873389e1430d495152a43ead4febf1aa60a7288a4add81f55a54a1c913d82d50656922bf13d571226f1fd8f0914ae6e3c94b6f29b3f5ba5c25656cddaa86a82495152929292a2dd5b2d15a9ccdc24c7925489264b756d2d6a2b5474e6461835730c2b4916a986b74b850a1ac14686750486a4aa0ce4504ce1ac8d24e3628296a4c631ac9699e5ead22a264c386a444dccf2b5fabc2fe4a494c32148d868a0a4aad3262a13689a1a3ea4aad4e58ac7) (br 137 (k 8 20 0x3fadcc11aa9e92ec518a12b0d4c4c53c8d517654b1515c8841c34ad454c54692b244bb2b5424bd610569331b4e55d4bd8b3525698af2b0d14264676155b2518abcc568227250976c52baad15f2ed8b2515a48c3515be925454304b72a2ad86af22b542444a3a83574bd8b5fb4afc57850b54ad4545289e4d8ce5f92b4e5574bb1682ab055cd4d513255c95155b892a72abadd2e252ad5785795a994a41ab354552595989418972bd5a5dd7d7eb50ad66c5ddfd711d48695a52a629121b479785d8eb8d244c0a5f472c37f6a85255ba3c34ad14586cbcd5456ae293354f67225e98c36232315a5d9265586f4fd2f0c6a0c6cbb538a7c6c3992333976bf43888a9d2e435255058ec90c923663cd58a23664cd5aa19cab9aac54d67a55cd546e2b37) (br 141 (k 8 16 0x50c264a72d4c1568e34915a57a549598ec5137224952dca750d6ad115e28260ab4bb4acc35f8a564c943451a0d54890e8d538a757868a9cc7508afa96968953ed3c1e4af5e47bafa9c60ac298a5a58a3b251aa3d932cbb0d7e17ec325a4ee9691abc57a9d6a30c2b50e488bb27586a715ac764c349fa9e4755e435312bebb19c2a25dd7d699aab2b8cac9124b1d5f925284c55853152cc76491d057d1d43a4a2a474c99ac346acc6462624ae93354568309145475154b51a6395e256c53025dde56115f4b69e57d4e52d2d61c343ccc57e3551d454c510ead31d9311) (k 7 16 0x56cf45597e64cbc5698a64b554955cbf98e64d0ca38b72d44292a9151cc916eaf95eadab9472ecc928e64d5daa1fcbfa18ad51c4b5316aa8a4aa44a39929b97c3450d5a9e993210bf869820eb0d97c7539064d14c6d44a2c761a6898a5149d4766e514d53166311062ade862a30d4d532315aa0c15d8ea41aa264c36c298a2309)))) (br 99 (k 8 15 0x86a4b09475214e44e4c52161b1b24a9ec1486a3a8294950e37331234cd4162a2a46e0a4754f9ea633f15a9ea4a48d8a0b75b5352a4538da85253160a294af474c38acdc8698a4363a8a857c35153163652cbc908c95fe369992357909282aac6d7e15a4eafd2324ac923692c167e41511b7905505234fece24abf2bc324b792a7a4960b3fab8c91934124a65c1523a78aba734f2fd3f46c8d91b6296f1d4d42bcbf1655a62c544e54262c166e2fd3722b233265f13092a9b2d48662416126193148626315154167e22a96a4a62d153122a88a0a9aa63139b892cc43262a92c4e5f0b) (br 151 (k 8 16 0x47415a5dd7d6a9ba4713099a6f13528ce4d946ab0af96f0d1419891ba7c2ca8a8eab96eafa6f135a97157cb72ec4c8b7afad64648ca0a469bc4d211aa56a4286a5b0b508a0a4655e6f1355abc9695664a3c2470d4455e85a7c89a5a2bc3f2664644d4244c6726d5664a9c46d3f2ee3a475252371515f53e370d578a38a5d166ea7abe161231530ecb915475359ba8e15315abaa2af0912de2b3f18a8a8b786a3a2bc759ac6e26bf) (br 95 (k 8 15 0x1390409231544586414d52b456c56262de734e45a98a61c563a4548aa35392a55f1b0314cec311a54abd1d8dcac9caf6415158dc8c8a95a22ac38d857c6e9e15e48c6e6289c2c90a2a8e85158d4158b5718a9cc562696a16971324762a22a4bb0c56afe8aabe1695d2c1531b61ac6a2a7648a3a236c358d3b2371d8a8c50fe5da3657c95494ed31302b7b26a58ce579763148d2751d8dcad3d848972ec25d324f51d2756e659aa32cd54591547636c324a4ac75474fe32c84c952e2a6367d23a20b4725d379aabea88fe54abc6aa0a8ea46261159ba564d52d98b0ca389795c243fc4c8d99633916555312b52ea3abe173f) (k 7 13 0x20b334854f4c51d55d3f02d4a5515a262c74929a2af18a10621a7c6f2bceec382c6ca2a3a4fd1b2bc8dc76471513e5792e9f8a11f461b1525a293f988929ab1ba7c2c20b3348435ecfd8d966aa731557abe22a82abeae12f573548ea2a549ab399f8af19e3713))))))))
(br 132
(br 112
(k 7 19 0x8fb3cc349c939392859e9913e6194e67c1c315254b64e25a92c9ccf4badc25cab26ca52ccb76293d5b52aa28d74ea9a4944b92a8d2754d5a8972c29ea4b271af338ea5a49cbf35d3333e1ac10b73fa7e4f88f2dd8253a8c4151d16b2733c82b5d6e2964a5189394a67c3582af03e92ab5929424ea0aa9)
(br 131
(br 90 (br 150 (k 7 14 0x106ad9970d52494942a4a5493c9465975305398689da46a39f4909664a1652ac910d53d3552d6d47cfe1fe864ecab33d1a1676356c929673b14633a5c4694aa7938a6aab294752519f47293435ad4b48d6ed10b748d1f4a5276894b49e1ad51921fd765188e983272a4bb63850aecc728d3e2c664a3b2731d9eb9) (br 142 (k 7 13 0x584a6a6b254342c69750c5be4e7e63867e95938d93b19ea7d8ca7c6ce623ea4d0d76b7d540fe7ea893f37a9eb7a8e28c8b2367f235276793b5251f284854f8ab5bd2c65a3e4e6e252d279d96f49d5723) (k 8 16 0x98aa2c9504494fa12351e4a7d64a836d13693849a7650954649fc9b9a96e9d135919575a5494d53ba5a828d2da16d9292a7d649a22548946d5426b699292717268c969649495346aaa0d3492925918d12a6aaa0d14429239388d275655d84693a48a2498902489127d24a93a5291b452e12e5d9dc2a6365dc7c854f84493e419371f1f48532d6ed5192b098232d1fb689f3253a24c854ed1f4683ea3f6d2768fa36aa4e49f13e2c521649f4aba3e9da34909829d92b144ed398da3e0ff5731e5213e3f9771b5bd5731d2791939252c123694a3e5db568224f1f524cb2bea7adea3a5c5091f689aa9fa589f33ca5a62a0a4693cec93e05730a78da4e9319f1f16f4b99e8fb2d930d))) (br 99 (k 7 11 0x8f8ef5f4d51e4db24b90835c92364aaa3056d3255596c744d4aaa352553976284b76091d0631d5364ec7724d4e29d42c92254a0a14693ac958c349daae888cb4b88d1ae9d17691c345d9af3d47465a7a8ed5542c5) (br 84 (k 7 14 0x1572d48cbb096a7a3d9c465254fe51b24b908d1b6f2948bccb49199325584e2197234491125aa6d55614a846c8c468daab5cb544f87527c3a9f49d2ed5622690db49d13f8fa6a93a2690cf44ee4e65a3e8dd748fa3755242aab5446eae4c5113f95d51a42b9aab256489dada65cd46b977452365dc9646c5) (br 81 (k 6 13 0x12ac92e4d11925c94a324a52e65b1d049cbb96a349714a2853a4a85a2899ec914a4eaad82588bb325a30d0995dab65c9964749fabeaaaed5610eaf9569f10e8f25d92c5) (br 78 (k 7 12 0x12e419432d11d5bd2e8d93993c8c45a7e4752eab0b13ea1a4a942c923e888d23269655a8212e5bcfc49c4f438ee5bc7c4b5414692e5088d5348764a3cb611f234b4ab4fc4b9569fa28c547d2d494d59085ba5475514a535522bb) (k 8 16 0x64b1aaac74324b792cb545244b125a9189b49d9223c7f6354527a918eb04489422454a12eb72cc91a5a32a845d93655d4ac91165daac6d16e4754a7d0b74b8aba5d4a50956851353fad2a0a8a249279e8b32dca52ac7d4f6f28d60855d2e64956c15888d13e3fa3ebb68c342ccb74b95612ab326cab6484f90ab9a228f8a52565a8d09146932790d74693b86848e3448da4a4a4a98d152196a5c245214f8914454e11a42a5a7f2454ac908525772216d63387f27c8f4685b86aad76d5090cf50d5d88ed2d27141468655b63a47ca15061abb5588ea72a091121576ab4b89ca3a9746d2735c4750d5091a2350d476762869ca771d49622234a18faee4608725d4a5c91a88942429fc5091a86da450c8592c5))))))
(br 143
(br 99 (k 8 15 0x4e8479c53152c94a3444324d78a84cc6ca311d5c51ab732e0a234c92854ab904ed932552a1ab1092a0a9912d456aa8eb2d725bad44551a64891a34c92fe1a508134712767d9292786b251d2e48ea848e9228d529272348324e46afccb1366522ab7a4e7d04dc552daaa8e8eae493a1a8ea856ac111a8aa3a50d1b4ec52a7b550c14e53f9dc550d4757e2fd42445555a45116c792d4ae9768d1064696b1514320d254e582889965bc749298265c3646234b51764f9064697e919af0d16b552865ce2265cf6820e299a425b663252aa27576a3c6caaae28eb2e0ac5) (br 87 (br 104 (k 7 12 0x294952753113b49e2a9284fadc9b49e1a4e9278ead44a8fa5293a2dd5f28f0b24b27172658e56b2d0955b8b75aaa285c8c4ad2a3c86a9466f46d221894a8dab71ab515594a2452b1232d4756b050b723ca313ecb8293a8ea1aa1) (k 8 14 0x48d1b25b0d504938a949e2abf21449ca942d7ea507d32d4aab07d1235ba15272349b868eaa109396f1d9291da483ea45394ad1d1661a50ad42551b8a865c557e32ca35cd565091b15644d57495aeb728c95a3a4fb2e0a12733aaec12651b28ccb5aae4aea6243531a09411647d436aa4340a58240a54b9172ab0b943495469be5a12a3e996ab3c90d4b49d1725d8ab5ba342dd1a6f16e6591a799184551ab92aa8a9f496ac242eaa9511a42daeaaa725dc94a88c64b64f0d5f92d5348d5456d1ae5dc95551f5310955ba164d8752a5794551a2dca926d565fae60a0913b8ce57c9b4f90b9589ba3a4eb928e4fa2a9cc944d96626c356ad5)) (br 90 (k 8 16 0x35499a8c42a724c8672a5aa1cd475709b1ddaa0eed52b94626e73670ee5c9322a49b6a93b1cd7751d1ca096291a4ab2aaa2eca182a2a8e899a967f46ca30ab488d2bb1914965a8ec9da227219e667f0831fe9655abea0c9c95a3a33a2aa312b20e1a62a4b1b6095209b2ae9a8592b4e9228924a989f45193e4db45aab716e238ce1dd2b29654d1d390f69f0ee95a727f276678d8a099c96a2a914ad3914b60c764e28e9c9228eb04cb459270dc671dd390992764ed55dafc4944994255b04b79399628e938ee9332cbf2dc9f8d855c9c571dccb458928ea892848332c9396e5f1623155f42cb749d82689f546cf) (br 96 (k 8 15 0x12524a8760c999775f13b4d12b4691d2ee5ab98a5274c5b48bbaf94b28cbbaa9392ee82ab09c9770da0aaaa692b8ea5aa107f43a262ec679f8e6c9ade186bba58abab8bb1571d4e4a199c8c4ad1d5b88e3389db252b4e51d23a55e56bda269d9cc1353f4a696a090b9699e4e06e94a2685c9d3f45893c3486b14aaa725565664c54aa9929cc96364750d0ce439fc14a8719c77629520f6871dcfe5b286a38b4d0d1b93a45215dafc2a49124ca326daa344934553a8ea1a1fc914fcc32cd5726c599373391827f4b4a52b3989e52d0b4b4cf270874e96254aec8a98a4ca1a8b5f89994659c54711f44e946d508d519630d648cda668eb152d50b5c2fca32acc98a91b49c85868ab1168dafd8acf) (br 81 (k 7 15 0x314792c48d324324792348e198de172874fd56bb0f2418fa5991a325aa588c92858a2beaaa5a548c5235a258972ab18a46c14a15db5c6291a6a996588872ad768f0558bab96a942588aab146294b052852d2a482a5a50b44b15dadc0dac91e4a12ad8a3ea5a5891acf) (k 8 17 0xd73248d992a50fe8d90a658cb46d93052c427219d3e4397f5751d163241feba36afb054563699a4e17e55a65aec5046956b721c8f19246b5cfe3264e8db5407bc3a969691d2310a1faad0e0eed546ecea382360a8aa9a86c6d392c4c9444294992acfe4888d4b642d55f82359290a7c91264ab222a118aa92c42453ed510eb391aa3922d1478d123a589a3110914855659952d56b84fa544a93244a0a21b41555234750550a42c52a423a9523446a455643542d12c56ebb22246d2548ca14158a0c240c951164962192d723cb76a899a1c7751c91484ab0d52da42488913559258972bf133485aa4cb5c4492a10eab24305629425295258add769d))))))
(br 147 (br 145 (k 7 13 0x4fd354446b99217ec14ec85292b718f118e89faecc96a8a4b0511324a4b546bb465b431ae1a25cb565b3105fd25474d42557f43252a3d8457a8e2ad5c2beaed7609a225a6bb059230411a9adfd1b57aecb72fc968d157982d7325ab0d) (k 8 17 0xbfa39ae64a934b2720b75fd1d4d92942b39391666bc96932d5046a8a5ad5a26484e54d5aa8d1125a5fa226b95ed5af98aa0cc4649a2294d19298b3d2ae2e5254c55e4ad4953d3167891276b5257570b531c60aecee2ed5e4367688d7c21a5da575fa48b52452688e1c638a4acad55a952588afd24af24d1160df44764a2d4c5868bb44687695f8314b995afd0d5344ed6b1d508b52a460952bf33c92b1c304a95fd2d9226216a6acae9335456831b06b98ac12ee92176d52a4b1304b55794288860952a790b5728511648a4abad50a9db622c29262bf1ba4b143eace6498b1518a64cf68313)) (br 107 (k 8 18 0x18a9aa72929aa35497314c7829934709aabc931a26298f053264aa08d598a433f18a5088e894d5e1ab12a4a16084965a4752d50b067e4945b966414bf5c942548b76896224a9a89986a34a160d5c6895792a634f1255c9a25885ca34bf2851d60cfd5e4954312d92a874f05258ac1356869c8a1d25654b64b3f5d90d0af4fd8264a0a62c9454a3a92a5a8ad0c62993394458f23057eae578de64b045db54a4a5a31535a7abe4b549a3886d7c63b145495f35abc942bcbb6a98b3191ccc2a357579769fa8264868a6aaf828abc34b328496942a91833f24a2dca12a4d12c4c1ab85c9a25898357af8b7544a9a385cb55254e4d12c4c19fabc50e9e2852d0fea2c9450d85399faee472b2ae354628cf314b38ab052e52d05a382de464952e5fb542dd725092568c155e0afc8eaec54158f0b) (br 103 (k 8 16 0x5554f55c5b697472aa9cd7c5aa2a62b245aafc5a98a68c14506aa315925fc34a6a6a86cc4302b59fa825f84feef355145a96e63b1515436aa16f3f31caf82915416de4fece30453ad46596eb394f3f2bebe16a62d554123654afc8d95e638b93156e47c168f131399f95ea385a93e5f962972a4af16a5489d57adca704eaa6ca57a934721a304b52bd0da3d5c51e4a8a8a38294f8e9055055f3f8dcac414b7304b5a594d416364155e226a6a2ab50cb46d925fb148dc167f0b) (k 8 15 0x15f5715ea5abf4729cb70be61a9f4327694cc42bc5799e8e2bcae30449b152e176d5538cb5bc4c51d82659aa5b9254545d95f054a51d8dcac8e9259699614760c955ea49122bccb5c9422dd8b2318a31582548d52e55f0b22a8e862d554792a9ea08b5828afc9469444a16494109cd7e76c986a6227292b140ef2547b2453d6f2fe1a1925b9dd2d2fd4f9295ec111d5091d65949969571825ccb4af32e4b3f91888b250513f92a63239989ca22c54550d18a9fa2b412e42369ccfd5760925a7891658c55bad45da724368f2316e14238aa31b494b76296a65c1460a22c989864c951528e489925ac1432d3e3a8ce46d25a3b1616c7)))))))
(br 99
(br 112
(k 0 0 0x0)
(br 98
(br 141 (k 8 15 0x13748d0545453c9f2fd259ba8e06956952bf21aa148d1993a1c55d4749d7e9b8a9544a1828bb49e3207a458cf9ba4eb51274128e16e7649afd05464fa16242a3e659f4be10d4c916bf4640e2a91860a8c9f4d31313e15a7d1843a97656a657e918bf46939454a94760a8c856a6542a510a5493a8e95551d1d13250952bb0f69f5a95547547918a3a9ab1a0c46a7c3691abb8c8909429d176b50873e93aa91768ec560ab9) (br 138 (k 7 15 0x2e51d0a1d5cfa37a7299856d5d3f2147792a22d709f5aa328294a20b552ed7224aa0a76bf18319415ae172b52fd058ec7c4757e4756a222d7476472f15a889325aa32446472726eb5a665a899304b51fa0a1413e9328f96ac14e448d199f8b58fa4f252d939182b54650534860ad45aa5e9c8c14be4b234650a0a55fa32c123c9ca652616a8ccfd1f4bd97131574be265c91155d2f6b86ba5cbf2d64f0b) (br 153 (k 4 7 0x24e92c650d2aea0a4e4754d5166e8cc4d05) (br 156 (k 6 12 0xa097e91a6e2fcbf134ec4de2691a168722683a6e91b5d0516a5fa0a91c744f51d9ba4a5154d4968244d0d4756a41d3d475414464727) (k 8 18 0x4750d48cbf17e14a4eafc9aa85236b91948e8e3a88b4450d1f488c955a2fd2353e3ac12228e91d91a4a8ca144353d47646a5913ae9359ba322473553683512228c9193ea4aa922685a328690748c9b2e63ab51ae93a6216ab935e0e284b541d578989b35cb91372fd23899236b9733d88889d753d8c888c4c3e97298cf6aa2d54b464b697e8ccf69a28267a77132221278fa7649d0626bf4dc65a771992852d731f42d2320e9ba46d70cb8fcee0a1374c56a296b5658b522d8350a470712f49d13a797f114163b21123222abcde268c9132e4bb35d1d8390755e5e41c5fd1d2f859132324be465fb5c75226832268ca77473071d93d1444cd79b8a6941a2a6f135a97e978b52fd4b4f5378f82d59650c1e3a4f51f8c86ba771f82a4644cb98585aa322866f0748c9ba471327aa2c2e4f3f)))))
(br 96
(br 144 (k 7 13 0x32555505370b98395985cb433d2d0fa45986ad8391126aad89c7413b8fab50b5f8a0a6661ab6462daaca3aad64c551915a44d439292585a3213b8fa4689ab4569f5552aab94662a1295cc1d194ee5a41d132863ab5) (br 138 (br 86 (k 8 17 0x13f50d1d4f50d23b3706ba47592671d4ed1a35d255053b4757e648a611641a6ca96183a95e67a768d5ac7c918c92fd236b9238ea772f052b0c1fa2d925a9435f94391c9c2d5722d55e618bf1224e92eb548c52a1ac99389acdd274be3b1b1255fcc993893a2c7b26c8748c8f1f493afcaba5c45b25ae61c2c23d1a26d6a4b845d04b55f8b54bd416485ac7daf12ed759e6e5245aa6c5aad661d444b8a69999261aa6ab13) (k 8 18 0x63535aeaaabcb71255f92344d491c50d27aa4972868c21727d1750da0afdae9c9228e8494915f8cad78c81f4c6b587d1c4b9a0a660e22bc6924cfa633091623c851dd0ed72451a07726e4a6513b44e3e93a5f0d0c621a9b21a8f308a67107111a6592afd92a514a4184d97e418a43252d47864a5b2544d364b8a55f90648de46492e5f9074932886a94832fcb221a51b5c913882fd614354a51b5d1d3e91d48c89a1691a3a4cafd7f5ca7444ca52bcc35145faff278691f32632245193ea3a2971f56d234dd1322691d248c94a235324dd5572b5)) (br 150 (k 8 16 0x14130c45a8261c1c46a725c95a134af29616a1c9483c8c324a12fe16a9a871f1392b60e3e84195b0751d7242d4392856a7264c2d5350e3e1730791ad452aeab291fa78de09aad8be91324ad23e835a8a7a3f071ed436190b47e4b0d1725b6931d17292a3b1109487e8e993075aa4b1905aab5372fc7d4964e2b4b524572b1a8a2b42b58652a8b4914b2514ab98395588842d6348b1aaa992b58c8b54949da94a7a3ec312256abe1a41e3b1b) (br 153 (k 4 7 0x4653d44491a26272af30d138dc351d) (k 8 19 0xc917285a26ad1354a4b789a168caa2b5064a9676a793b48a5e4bcad578c989c3416e9aad30da39354a60e979652dd439bc7451e2664a0e0ad85a3641a26bf11156aeac915a2b569326168da26b54664a14ac92fd1f44d199e892ab4a51294895ab516aa124abea22a6a7aba935c09254d5654f6d2c910a5258154529528c95aa6b230c9528c95ac661a2e424a61cee0e8db24972857d296beafc86c8ca1cdc61a4b1113b41d235a8874ed4a92c663b2720e8da3a9a841a3a64a4f2523a64cd56a12f48a3a64d1ccf41c10685d2d922374b44d7e326be44cc920d47292adc74d7919798cc9e1b4519223f0744c529931b929254e892c4d2942d5a9e925325375551348c2c56a92c663b3f032a7426f1f4ecaf93ab64a44e7a246b0c9d3d4963a15ab50e285b24bf0ad2956f24abfafc9e1b39)))))
(br 90 (br 92 (br 138 (k 7 16 0x24a4a428c21dc54a1522a0c6c4bd5b1a51a4f91f44c91a36ada271d525552aa8e906a211f9395281b085b28610902692d2aaaa2afa0897c7d2342e4221446936af48ab42b6fec695148c85a33135b4505254851b45aaa64c6a263a9329d8c8aa291584a2ab3412b321aa9614863acb) (k 8 17 0x10750c9a89ba833589c6c2835944d3148e430b242a092192c6444e3683d448d92583a3e85d2c4d62691a86978a09929bcd5198d97f6357158e0e32d1b85cfc65a269ba468d941496322ed252460f450cb4d63e8c92532e169190b4d44d519aeb1a286da5d196244c9429f426a349d21624552ad8dc144dca5a469bc1e3682a331d292989414146f4de264951d8cccc475355448fdb5314960e09b244e654ab4aca14cb85a3214a50a1447d29828ad83aa453d1f83a3297aee372d0c924b198da6a89a3a244750a2a0902c92eca890264a1496a3e4b4651f50b1d23b4510a215768ec94a0a42214fa989428ecd60e55d2f25e1163e944812453196c1c486168dc951d44d5a22685a87254653327)) (k 6 11 0x12544d1d12533e92aba3f2724f2d1223e88f9ed131b0fa5d0ca2449b3e91549512851164b4853e8418d29d10242a7d8623f315049dc8447e431521536ad)) (br 88 (k 6 11 0x2e51f49464a4b0744c509454e48ccb489c7592a517e4b51a49483a468fa3a42e3688cb592ad1454cd3a57c91556722947d274c32465b0d1721930744e3a44e4b21) (br 86 (k 8 16 0x10744d2547c8ec5488a4214f1549488862388cf53cb50a08b2649a57997152152227c7b26a7d115528d09d90893c2e5a8e92547c57a5a8fc9c97a3e91ab73b2aa8fc4c3e9162be4ad74762abf08125212d05524e92210a48d3a26a533509d92a630b1236d9091f5850b48c89a3f1b32e2b051394753a23f394464a829254150a27505a8888c9552096b4a22c34bc42ae51d07d839075290a9aa4a41e3e4952f8da3a2153588981444a186c9e5a216a8973554f483cc444e3e9da5a8d8cf216162a4b988c9483a271d26ab6885858c354c16424353f2773723aacc6c8dcbcb3a5e6bab646e92b6a7a92a1b2704fd5d2f6b8d755d3d4950d93c2c30e7624ec34950b1314a8e8d744c6bc9c97c74a54593549c2053a42a6ca961c7e2ac9) (k 8 18 0x1464d96e85a9a1d51a8ec850a16e8d07546c6d3348842e4248a7a859689f4745d8c942a3b1b32e2ab90a38a97e92a7a98a0a3e92335d7f085494b746c749aa8a929111850a51a2623f11494d723e4da16a32a25253d49622858ab2426576649ae8eafc5ba823892247d3b4cc9ac6d2326d0b90a2b055ca7418329e0e8528d728991b2144642451d3eab31b428486f29ea165a25a90a7a8528c48add3ab982a8449e5a09b4b4d728e4ea724ebb2fd3a3e8a38ac348aa6222c7d4682762a990c2cb5f94203ccb49d9ca4a42a3aa8c1ca3142a8a320c29d284914b51325a7128e1a4163a2748592c6c8d90d9c8e246d0a518712164b1564a944b59224aa52e62a13a85a46b9096a148d0e2909429d5cc6c5cc560aa9)))))))
(br 138
(br 112
(k 0 0 0x0)
(br 93
(br 143 (k 8 16 0x13eb923c2951dc3ace24a4593b64eeeb944d1d5fa1c1bd82688d11a28f5dcbbc6d0eaf1675786746cafbb97e7712f5f8bf438ee3488b27d332d45457f1316b6d5c8b544c8f4894a12a5c95a82c4cd53455e27d8757157558a1a228d99262a2ca091b2839b4ad726094162a64304c9439774ed5f4b4c95c9713054a46d5f250ad355724894a62ad57f2710e8c8e69696a314c116b27619272d54a5784c9574fd3355d044e6ae9fc8c629a3058988298a5ab44c18eadc24b2d48c2bd16bf0dc53414c35686f30c55c956e2fe22518489334e9bc5fa4696c94c36a8928de1be468d4643fa421b8de134871dcaf45afd821bc4752a5c9164492286a0a3a98a15e916a93aab465a2d7) (k 8 17 0x95abc6ac6d2d04ac99464ab5c9a32357a3a9d8546ae772462feae53abe272f15e8ea2296adc91892c6ebe9fa3a2d4c9528295aa608e677244254ada198a39a4b1116d7e618afc6c0c591dfd1d4ae229284e96653c6cee2dafd0e27e9130c3ba22438b6bf4b95f24696cfd2f5b860c35192e4d10b74be7a2455113261b0455b461b235791b43457e923badd2f0ff572fc59e465fa1aaf89c9c9da0a5f93b8c89fb049da22c52e4464b79fb443718a5c9a23467f5f083464979fb0c4e93f2bda25495f2b51117caf5ca9c4fcaf6a89695e48aaf3f68d9c6f9182b325abc8e660b960a232313f91b44535ac1a33f91972b1a9c6f30d339589dafd1925a55888aad19688b95394b37c8e5e46460afc28688aacb76893d99855b552f2dd115393f61c8e4ed7))
(br 87
(br 96 (br 143 (k 7 18 0xad6bd6495c9d1d03e8ea95a4d5a8e93226e3bced1357c4dd5f4b55b274ad1d46856a351d4e66a55c95a3b273f893a4c994d91d5bad435c99ab9224ed35476662353557c9b2dd6b231413f92b474d71af572d88b21a5ca65222aaad9088ea355f4d49da568ec9d6abf10e5ba56619214ce4e354a56bc6444d0daaa569ca3aab) (k 8 20 0x8cabe2fcafad6ae5bcbc5aa32cf2322d48d2ad19b3b5e26cb7aa8b55548dbccdc26b414957e2347925e32d70e648a728e9114ed574749bcfd7e1224dcb795a734515faba7e5bc4c59c765e0fe55c454de660947f308308eb5f1dc2526c7f2dd1992a828d11a6f13524a3ea36ae55d7f9fa5ca0a964664a37afdaf230ad35e6ea08d78c8aba425aab4aba4225e6668b5d1d919472725e34451ab45a92e5fd8c25cbf96cae4e16eab947270bf2e4b395d15399b94b58d271fd2112e14b92a828d919a3576bc2c139a2a268ecdd7e2f3375052d11d9ba349bc650d67806f3b11d5a8ecdd2b0914acef0d26e95c64b7978a2a930d44c08e5bd35595a8914b91a5fcac4dd2b5aaaf6317f11acd88eb1cdd0d44c4bcad6a0f2b551ab49bc764f1b)) (br 106 (k 7 13 0x11324a5fd2b4e626465134ae764968b2f11356922a4a321f4ad1ada286adc2e4d12454e44ece4b9679b8569227d5bcfc2b53bb388d1feae5fd712466e6196e16ead4e6271f12d5252968891a06c21f5592e52fa0941a8a425256110b1e53b68e4468b2ac3d452195868ac2a0a42ad12156a1a99b8889ab50bb193747d85164b923e68d250d4bd2327) (k 8 15 0x49c49e3e8993685ab44f92293a561228d11d3542d5b1b093d052142c9b56c94216918da4a8528c2387542cae33cce4ad1d3bb2c31ea4d15138daaa4dd0d4ec42997192329bc4e5e2deae25f454753b91a1623ab1a1689ade7e1fc89add1942d9e4e42974d26f612b5395ba6b1d57d194ee3e29aaf94b1b0ceb7034a5f516044d56534937694986329cc3a5e474083e92a975bab414d4966e4dda5811e523569d431a16204cf55c9b5691f46d6e97a448d91b96a4697c764ed1)))
(br 96 (br 107 (k 8 20 0x116a53149aa7e22c7f28d3f4aeb28ea4e28e328d08b49d1a6f13b49e32831165284590ea53f84364e7f5984688329c944a95a8b18546c90d3d2d5f4ad3b9394b4fc93aa516bf0952449d419924697e324834d8438ce479368d0fe59b26661113fdfd3f4bcbf9397f13a548c7a94ad478bc933cbc957358465e4b490fe62a935524a68cac2cf874311192a86a92b6bf574dca583bd5e4abf0aba875f2778f06347a87775297e56cfd2f231525b8a0c7c935fa322fd165246291a3fd5ca94b85fa6f5747e4e325192de67130548a52a51e67a5eaeb1a5e1fc67b2497c8cab8f6972fe4f0b) (br 95 (k 7 13 0xa521e764dec71b1374fe3685d145b89fd5c2b4913e9325acdcb78dc4c4dd2f89819d9649c4d4511e7e8b04896b378dab295a164fc22c7b9fb2caba4c778993f67a5c23eb55761a38a824a8a55fd2109a912feb556848c6c8cc4c77b1887294916491923e46c7349ad496a7688c9657270fa568aaae44ad259524ead3156b1d) (k 8 13 0x19295c9c559924cd272456b1d24e45ae42d4ad3263a2773749d195cc6d0b07713cc91fe36939564dc4c23f3f33cfe4f4c358c2ad2d8fa272b25a91c764e465231228994ab54e418d4a2d5234c9522da0c5aa471d8d84d8ce48c9cb911f5a9571d51adc8c88ea4f1f44d5641aae57e6e11b93a8a8ea26c94659e8719e8f28a46e3a0fa4d96634a22912469fafe834764e27f3789843cdd2b03eab4954387d2551948c9c8c8a0a32cb5253b9f87d0fab52a4b78d8774cebe93c4c2d4913252b93c2d9e97))) (br 103 (k 7 14 0x5866e95a3ed113747da26105fb14672dca78d8fe2642dda2549f56757c694b91f4ae4e0f69749d93130cb4652a15a97c9c93c4d0b68a444dd270b645a9c5488e9b9163b94e858d91b47d1349d3222cab65855d26358f64197f1f14b93a6e49d574bc4896d4e344913d9965f8864fc6c26eab8cf1b44d26419cd5ab9) (k 8 15 0xe64ba5f132271d07732d8ac30d548a4a958f644c7d569462863eab4834ad728e83391686a264d922d52362791689a1aad136a364886a92a1a452b10aad474c3292c55b81f52252b5462aae96add2f2721697a4e093939970d4893749d0d8993f25f1b22696a960cb338e68d2a63685cdca1a56929aa24d2d56a3b275c84ca4c2dd867762afc89a3a226529871b22d1d9b89dae4a5565462271b23aa33b87308e3f8ef1330eae1cc4fd553f9558dc4c0f6671cd5a41c9ca3146344c393c756e49c8da969da56504914ae4eb947430e4e8eb157f1f))))))
(br 141
(br 90 (br 96 (br 131 (k 6 12 0x20c8e8a330cbe9705ba5d868e9726f05f246be77041a3ab73247552a265c9fd1f0ad22c7f07d398b63f8731d0ff13245265b946cf) (k 8 17 0x1165991c28c8c91e5e226478f84eaf23a5288e24cbf0a395a724355a8e91c9ca3a3f57c9c2b4519d491435195795c4dc575fa3e1224ac918ca269b8aeaf9397c8e8ae24e94cad554342b6daa09230b579bc21b2f1231957848a724ae1a8eabc9320c3722ca393821a5ca266aa449557a34c58f9dc2452b4e51311d1d0ea2b90d48a3aaf9390d44cbf47cee7f22648a168e848abcc909152858a452b474ad57c350b15f5f9928cc4ca39384ae32af25a9130d1d0c54757f139ba5c49d0d9589c966261658630c2fd2e51c9c4a92f1341894c6444ca2319330d355228eadc4d66e938ee24c770c99d9427d1a52e3f96e256591427513585a1aad5781f4a11a52e3b96e3f95e64c4e3a1fd1942d720e71947522cf)) (k 7 16 0x1724a98a429429f0a34b97c4f99c0675c92a8d3153eb79dc24677285728e94a8992e7f11d44c8325cfe488971589f46952a71860fe41a7e46aeeb90b996a4b1943450aaf130855dcfe2fa954f272526aa7e8292755e268e98652adc918a55b93f2f08e338488d31309f4849d62b0ca55b80be335c87317c772854a239869f83c7c48893b551d14d969aa92c650520a50a64ad5c98abf)) (br 87 (k 7 13 0x12d48ca14642663f0521a8ca4647c90c4c48c35195f84b53986a33274b861a271f82b54b125a50a7e8fa3282b445f92e46868cdd275251f272b19230b17e9bc4c9496d5352d2532b3a8b25348d1bc975dc65aa49c68986b1a4b0b44d5a44e3a285191455a52d5f8345232d4b94226aa2aed47474ad91868cae332713b4d50b49d7e30e5a4ee331f15a46a328eb3e1ac1) (br 96 (br 103 (k 5 12 0x92ab43260e86c74284ea2c8908dba1c9749d7f2556899cdcc98e88eafcc986c4c56ae44b55a91) (br 131 (k 7 15 0x25c732e44bb0cbb32c30d2e5d8cb244b95197c6aa3b3f0932ce4e5c91961c7c49cb94396f4fe3a30d1d8684893ac32e4836a9bc4191a354de8f9dc4984b63a48acd2e519967f09da8b0d216ad6198a4b4c98ea268f11a8f8a925c1fd424b8da468fa90a44bb6a93a2bec7d15278698a25a50a1d294fe3ab7) (k 8 19 0x8d07328d4246b549d1239398689c345ca26c52531d023d1c8e8f73749c773e93749e9e379471dd370ee3dc9e4a4c84693a734749120c995b966494911bc992cd76152471dc912e51d45afc44d1d5090d49646123278c8b94749286f4ec99295138698a8ec9d7e24ab74767e21a628df2715c5c98689ade3e7f26e419378ca8e232a515b1347424e4a142ad2a5164752528254932489a4933f84cc44775dc9d7e30d1944c29eae9070d4964e2af2543535147c9a05514de26494d55cafe3e870ae3b96e48a3a439861572dd355f993134b4c38fa3c476262b4d5232a794589cdc914757e2474f4dc8c97c6f12d4661a62a3b6f4fc62a1a92916398fa51d2589a3a29511475132490d32547126f624b0d44eae1f513474fe4752d504ad48afe4e97))) (k 8 18 0x11d0c63fa4a8cc150d12d275455291961a26d51aa82942a92b4b11452a67630d134284f91e3bb0ca550b144b4371b49161a3a4e626d10774f9054654e484912159221d674189f254a531542b9096a1cfe2869e9f84bb551d434465aa8695a6f1925c97d3f53c9c3561b2f0b930e0a628c36493130c670a15c98657ca18991c30e0e1b8ce331bd3e18a5895ac308e37c4d1f1f0914849292a9d6a9112855a54962355111c48f6492713a54a42874744e952a562afc6192e898a94863244d458292148d194158a5881232d5260e8fb0d314749cc4da2b7))))
(k 8 16 0x1aebf2ac23f275f8c396c2d2315747ca349e4ae11ae618cf2e48f192d730ce1929259ac1c8f8fa4793349d1f5cd92558b1aac4c29f3d05552f4f3e89145ad6ad15ac383899ab62670c751924a9ba5e67867c4e3e5b9c2217258c8929c2972de0e42d3747d2341e5a09756973073863ab517e9a8bf4663e24a9eab4bb1f4b9232d78394b48c4457e5aa47272e61635cb713b32d2f3f27e8f89fa5d196ba2c4de3e4de2291a332726f332765095691a325caee2609332e9e4587d22d56508bb9183ea5ccf2e56b0744e3a2caaba7a8fc1d0b475c2c513d8c95514d4f67693c663e2fd1f30c5792ed72472785888c9c5d9929bc7c8f2aa1654292a32af2829ba468c992d78983fcfc619aebb1259f9761c45f495ae972c28ca4aaba228fc9e0ed5))))))),
(k 0 0 0x0),
(br 131
(br 89
(br 108 (br 145 (k 8 16 0x1191021fc954e9aa2c4ad2849719e3f92a9d398a714e5ea749625458a0a6aa845fa64a72ac4c9da2644c7149495398a1264bd118a1264929cc5a132731b8d52c51d12a732091320d2510258932509f4964a4d512a5097e732ac244b882a8258c4d31476a225d0520f52205294361e17a979d9429112ab2882d8d87594ce3c96f848814750d356a2262a1a727f272535c5452e31994a7acd1455453d122951f4810a3252b50682892ca53712d1557681354cb50a942665261d3a86837d8ca0aeeb99639595ca0d5c2bd0f2e19641a5c671dc9ca3ab1963958735eeaea7a863b95c8981c15d2e3b86c2a4a116cde3b9aedec3) (br 130 (k 8 16 0x4dc74cd2ee5fc9c8ea7215b0caa9459c94516d378ea1e5dcecb29aa61a3acdaee25c87e0c2f29cbb9ddec4b525456777323a24f1d9d9776b25a93a6eb799e5d861e52b09aa9ba1f8321fab2ee77630d1a0acaa2a7232c9bb156d525454f6520e265a6ec53463a28449ef29ed05513464b5327226f41465394f5452729e9ab3f232792764e272a09ab374ee2e4e63a2c2bea3cb2afa8113949d7d4ecfe9d92939474bb96c4c345415463a4754a4652549d456683cb3d374b) (k 8 20 0x96a7a9c94192a853f12b619253ea7e48a12bf07d2962666cdca097a6ac646694a849869ea574319b4b1aa1868f15a8ba4e7327448af458b557e2f4979b81fd3b3929727355314b537879374fc9b9374b97f431368496743ccd4249bb7aa34b8cc7453e1e4ba8a5fa7e9b927334c326c669aa61a848ca5a9ba5c6193693afe861425698b4119a29a6284c3d3795ca427cad476524766e6a8255193993ecf0ce10cde1bd9f832a6948e66a8527f23c47a9623cde930339e4a92452623cd53f99e330cf47493a9a6e479aa3d073297061ccfe478cd2959e472a6949aa2c67a512529b8e66a91e5b0fe1bd264a59e46529c19413562a9e994bb8788eaaa9ca1f1907132d138c8cb87dc45ea545e9aa4e91994a8a6b10f848f226d5f4e8bd969fc4895f50d869319aa74b85964a4aac45d9d4a5264529228c9366199b29355433b))) (br 104 (k 8 16 0x132bb1fc8927442b1458926a98bb4093a2c63a4658a7d1324e996475193eb3c475414648ec162715306448fe4e97667919475493e905475194e5418aceca88cf2c4fa62865aae9d9498e9f62b31135456272723a5e90f464ab314469f59e27665926b129c589568cb3c45d629aa84c5a8c248ea124851d4648cc26ca2044e96a3aaf458ceac9a4c85cb8226ca7958c6727509c6921475195bc55a3309c188493a8d17447af499bc88129c9d05d4159f1d20aaca6a4ccc49aa3a40c26a22328990a84d95792764152642d458a1134ed323aa733545c40a6e4ee1eaac749da6aa4c15198aa445090a474ad20447946bd224b18a847ac50d5393b2158acd) (k 8 16 0x284d329c4ec934a61258952bb14a9089b8c9533d252c3233152264a94e0fe13a8b290cb3cc6415c93618934de2639936970914992942afc42b4d6229442a5a49a7629e52991a634e524ed294c8bf34d4a9108f354958788524d2e24d7e0e277215a6b18488e893264bf25d862fd225292d4dca48297f3d54b146192229c26c9194848ca502c554942b511a69846b4c62a5244a428507d5591acb5886794e42996b15263232c85489291e429cb194956cb5490913e529aa152d52954f2923215b194e509596768b93707f3ea2f2529d1994ac542cd08ca456213a9184832d22b148461a8432c832852309948912c59a12594c254a2128cca4b15d848469c652923522b11230911248a959e2444152319232cd2962abd)))
(br 104
(br 102
(k 8 18 0x34ca3224bd28a51e6e8a8734588b4559623a814553e2846f4549f47ac426f1d4952782a329191d5893e659522c49956b648e932829839195350e8e11eb141499518a3415a6c5056a05464fc2c2f44ecbd416aa4ef16416625098a57162492666e594752248ea56d9454c52a44cab410b234b89f50ac51ea70b2a9d174550b5e9159ac348190343b3e2fb1640e76284cb40c32d03a388f8ea2f770a1a39965f1cc32e8e3f94340d4e4d525c190943d1d496cb3b0a334d7a509975b58a4e4c5215248ece51926465ac62aab)
(br 132
(br 154 (k 7 13 0xc9244d30d3438bebf13a1564b53b5b5f5aa0d26a8eb5ba297317b2d6061a4b59f575895cd4951ede50c244a1869591a68a6ad6ecabb16f2ac919a68ed1449b5450c3576142bb5f9975108f398d5156a99316168a6a9cea214246ab74523ca8b55533e9314968eb11525389d55848952ab6596226248a74a72c57acf) (k 8 17 0x50d4f18a55ce55133c4e6c254956a8cec9ca8628ca72758a256a70d2812449d6c9454c5392449d678a293ac533c87b6676bd0b88bd95d16462573b19649d44cf5583ec8d3ab1143ad85dcb545525319d898ceea2d50a327e46a8931679b35304e52d4eeb7235d9452159e17b234b5b34d0ab64a326aa625c56796a1e958d933c429b250895314d2b12722ae5a9db244e91e194854949546aa62ac8a23c628bfa2a9c9514f4ed4e9714e5da84b10308d7654092a44aa625562ab348a12ad22bd25a224b1314915eb56474712d3657620495a730d18aa12744aaad7a6484aaac9d13b5d8ea95a7345588a92adab1710f9d93a589925f99628a4ed958a16d34cb49fa42a9a4d49112165435392e498a724d464e98a58922bda3855aa73b4e52d0bd4b68f455e49da7262d456f678469065fd156f54db31d))
(br 137
(br 57
(k 7 15 0x8aac4c50a142d6262a7c93162cf1264bb2c54c934dcd52a29d0ff1531424ea70b4f9964555b3152e69ad42d52a4f9424d4a0a6aa10ad4688b45c7f50926b122a9fa2951485794c4544ee4fa84c59b88ba775b514a124c954e89f2c5aabb09525d31315624c4c55a89b93abb31482b6542bf)
(br 67 (k 7 18 0xb29898aa725ca127c508fa26ab0b16b7885a292abb27ccb24cd647559504bd26662315512849f2a52e2fca7314cb284a96c89556a741bd6a569762d4c916a3e9264f93abbb08bba289fa9a0421f5b5d95b53841a9e2a4b5058593ed5) (br 52 (k 6 12 0xbf314bd18a8a8b16c99e2a3430b232e2d31314a148876284679f4c536493370675d99619d3e4592e192a732c972a6b52f4ad48a042ed1531522d5) (br 47 (k 5 10 0x1f4c58b2508649624caeccf3ecdd5314e22c973ea043154ed5) (br 42 (k 6 13 0x9f19250a744c992652ee3790a8103d8a6bb20ccb2fc8b25e6e0ee9f264a132c8322c97408d94c5594e9f45393ed5) (br 37 (k 6 11 0x1fc5d90a50a7cad32c8313e6295a41a2c45906bf25c2eccf9baa622c9754c9f40850a9c7b22c3b97a3daec9f4e8bb27daa91) (br 32 (k 5 8 0x91192a08c93ea74a2a0450e2a49c7b6299e2c4d9314cf3ecdc9b90267d4c4994ed5) (br 27 (k 5 10 0x911524899e32cdd5317e498c93ea741dc5720c671fd764b9612154e8114ed5) (k 8 19 0x3141662a6c98a67cdc2fccb33cbb5e93e3a8d9469323146b40d929d16a5d97a56a0485a2a5d93ed517e62915364c52a23c926cf2a29d8ec6299e6c9266e27ccb24c8b25d024755917eada068eb25493653a284629429f6a9f41f5765f97a2b49f15a6297e7d0fa509966e165154c44c9927d4e8b13151524ca722a9f6a81425c9f9b86cac51d23ac94e89f32c9325d026a83c164c52866e2f462b248d2653a1ac5959ca8cc4c5408bb6a84a93a7719c7f10a50a7c8332ca8a4c4eafc973e86467a2a5f98a5e8bd1426798a4193e4b9527d16a4fa2a679966e314d914345162649327d14e4bd6d034e850afc46a9c9f6a88c62931524fa12e7d40adebeaa63146299e7d1b267994499b86299e314a92fcd9454cf3ecdcae454d93145d26a8ad6d035148ea6a649f53a12641afca727daa2d)))))))))
(br 142
(br 62
(k 8 15 0x314bb42cac8b12ecc5275522d42756a9a9aab12ecc5bc92d32e17311131520612e4149ac9566da2dabcb25593892d40d062ac9d54d45565964ad4446946a3a4e13b55b24a91569b93ab5127a1937b1a76bb67855ac224c899b9026aad49d1024eab434a56bb2fe2a2fc9d584d585d24255566aa8a9b89da93515d8a1a476f27691cdd456789dcdd8b1918a26e3891e8d15ac6952835d88f21d272757e4c5192334545562d9)
(br 57 (k 6 12 0x2a69b9aa4e8d585ad424c6b23d1956a16c9146c51465693abb1766cafc4665a4993111c6b277034ae2a67aacb1) (br 52 (k 7 14 0xd9988b2365195658a24cdc62a046485da8c972257a5fa3c4799e5448b34d7624f495e4c98aaac2ed0b5a952d52921a6c5106499a6bb0c5518a34d5615d92a6987953af4bf4789527cc52b44c6c28cad502106a72a4976a9311ac8f112a8a92498a8d0ca324e7611b51b2aeca0afa87c555687) (br 47 (k 6 15 0xc5519124992a548c95397669a3cb514e4ba04d517654c49ced2b8aaac4c4599b8a7408364bb51af51e6a8225398a99f311766b23d5691) (br 42 (k 7 12 0x65e346ca0653d2c2aede2aea64d68a6a88b43e6f7714e3290227cada992ba288b1d66e6ad8c5e96a56d3c559ab2719254d45a1a2e51dab3b0bb2fc9f478cb15a5ac0cac912954e88aaf49a9a6bb314bfa286320d5340daa32c8f2ec6360665c555687) (br 37 (k 7 13 0xad5142f4bb2b4c5a2a069d13e539768f14e479764f92e81b54524835b45b29ccb8a8d35daac11e40a8cb52b49708328d2b8aaad7a1929cc54cf0ef5151e7633cc5818bd29cad27cbb6c89d4dc812ad9691) (br 32 (k 6 10 0x21e9d544d313aa2a6e6ad8c45e962c951364591be2ca9a8a9b9ab4f2a68aaa26acecb28c9164d94862a85c9c29d1e1b28ac0c54a553a1b2bb2fca9a289da9c976a88f126a8aed5687) (br 27 (k 7 12 0x5f9aa559e432ab2468f2514b21fcab649b29d14e9da4ea7cfc5590f59e4e671765153762a16d30ad2fca9478a2a9cad54c5a9b2a325d021b254d14408eaac952954e85fa9c976a88d2a2bb0ad205929c8833cc555687) (k 8 16 0x9f5450f18a5d951679b24e519b29451319ba8a6f165358acec316ca324d95262a85c9c5f98a28aa725c9f28cad15a629b3534086b29c4ee2a6cc0c5e952679765698b450ba4c67235b1262ab244952954e8a32b49f2a469aecc92fd1e29ca925c9f40daa5fc8d23c6990651aa249aec93aa6aa895be9a682a1f1555a1c9b875514534e8bd4d51e40daa5585266ec5a8b1551d5135676243153650b938548911e4a756a6a8f3546c854aeccb2b4c5a290329a7428d5124c5b5d881aa7415f50f414d38aaad0e2321e23c3aa8a29a74d52ac4618b472eccf3646ca7315233659d8a49b31542e4e20656a32a2a045715a54a3cd51b20c54f4d68a9d1a6458935d882a1f4929ccb8aaad0e2d)))))))))
(br 147 (br 62 (k 5 11 0x24298c149d2c48ca8a98a5ac53651523296a2b3b4d44eb16868b52c5ab0b) (k 8 18 0x13542d3b5943485a2ad522aab1493662a8c8c5232cf3664633d41454d913b9bc660a33e6a2750d356169113b6c98a123394d549ad9418ad1412a29b169d434d5859054d62b3113754d8a8a9b2988cf524d945676153355459dc54d95e68233cb136646245152c66a2fc48c34d58590425a8735646198a651848a1b656796248c5d9473b628a9af54d504b1123056c8cb143355233b4d62a2b25fd4c98a5b0d356164b26a6aa9243442a459e58843c8d535053b628bd504b1415b22a650cd5a4ced358a898c34d585954439aa2459e54cd55046aced8a588814dd0d6c95358d2b2933b8a90d246d58597c96a429891952676514ab5e6823655b91886c54b19a891b549ac36166916a6595621a48d6d7648d414ed8a589b254d634aca4cee2a1266aad4c932cbb2c61673)) (k 6 13 0x32c45ac669aec932744156f91a1e8cb3c20747919199db145e9aa9ade4356469aab248d0f829058cd446a8a9d25198293b9ac549197a8ab64698cb9194932e424162b0b))))))
(br 98
(br 132
(br 142 (k 7 12 0x4891258953231526c9231914a5e952589535aca3ced4b4b8c3364a925cb61c4cb328b12f4a937c3c17b6d17aa717a58c951e277414b5439496d29daa18451245514eb24618d99192648d7324e9617a42a9c9549e86bf1572f5224a562d3) (br 139 (k 8 19 0x1656249950aa2b89aa58aab2b1923256da3aaa365762c35b1427132d131b36d1975595d04aaa9664ced3f0a0933652c5425f9a66499e5868f391a664cf464976a18cb9c82f4cb4531cc9356769fa7b1906ab24d9b08672ec6ab24d3a0941226c950945355632d18316c6f25c6324e82b18c9a1895b0c9350d7e1b27128aa3d6d435b4cb9196d17da613d648ce5dd6d6b96ca4898a51c6c22475b50e526a98f21) (br 148 (br 105 (k 6 10 0x28ce22f94e92a8459686a3a4c1347111521589231aa4dcad4e52d5c2849a48cb4d0cbe2853192af49c976879715b68f2d) (br 95 (k 6 13 0x51d929c922c3169505394f592489769343c9fc9c1364358d86364e72b16da3aa298a82505312af4718550ce6fe2aea13672a51d41516d293c8ca0ad248f2a1be4f43) (br 135 (k 7 12 0x28ea1244991424995b9d83492341282a2b0d9696aa429912284d9bf849a5a34a8eb6154a3225962864aa514551d254c6e22626dcc848d6c71c2896997854c5252287925d52b112b658a9a82a1122b1ad89d4c6da92af491ad695ada24eb61da4abb) (k 8 20 0x5bc930a22ea7aa914eadd0c4ad474e49fa0941644a22c49fb49851766594f6f2a495a8f43508a529c892a4bd0a2b794e54a86a1328496563a9224fa84de494cb1d4594e49128e488eaa186954a84f32328e1c4b19c8869d52327c3a93f472ed432d12b4fd4f49d6b1873b24c4ed86aed4c9dd8d43af8c328d5350c7f2da546bf5b4b94321abaadb41cd84ed4361b3f5f70c9fe6c28e86545399da5f224fc4d94f2b17b4327aa0ced25c392b2833bbe9211ec36a84992745b45f36ae290ac44da9c5093abb2f6d24e451cfd4714eadd0ca1dad6327b3b9685f2855117ab6d0d2d1965e95d50a5b3917a96adb47342566c2c8cec9dc9646c9)))) (br 160 (k 7 20 0x11349d194c449ebab0aa73d544b8aa60a75e8c92950e5b5330d297212335d4ec8698ea2ac371b281359f2f8677f1c4192872449a19a9c5ea5b6da38b0aa686af4d51bd475c4574ec435214ad7a43b06b8a779f05092a4b94e54a3c3b142652757a589aa2570d5752154d32c1a764dad88693a87a76c91bc58b4d9e5c5531ab0d5b6a323) (k 8 21 0x21ea1246cabd21ea2ac4d50914e9aac92635128ab0932ae9933d2e2365315c58628424a9cb6269645426c872b8922bd0a15c57a99486ca514b299ebd11e4fdf425cbf32ee25eb1d6250d3b25a92aa29d14396a9e8ca4ac4c35922c2c8cb5211b3316ac8c354b193a32a89852729119f71273511aab148647591455861e9e93d2764a93a6217195d152153d27143392ca6cab7434c6475328a4e9aa98a5a95a1e4b521564b0a1a4eaa6c914546539245594c52126892d95714c521cf99ebd11eb8a422f6a6b112126b3ea8b564747)))))
(br 140
(br 142 (k 7 15 0x539364a53756a0494d7448903852f44b96a488b5a3a5244d2529ccbb88a8ade94a075a44ccb14e5be269b99693a07324dd475bd29c28a8b1aa3ced032272d09b5a8a264b2cb25148f354c712e5a97f4733c96dbd2a4a44fe6e94902915eac4968a2aba33e641e4cb51547634fc9bcb68e28b3b19f4394aa45e8c35484b946a998ae2308a6acb374a5454895d5c6a228a91302b8aa4bd2ed02d9) (br 102 (k 6 12 0x31d6f51d1709bced628bd343c9a75907b1a5521ec9ea4a2d5f54213e692e84f987034ed320f24c56a69c0c4d1dc852843988a54b2d632907b30d421d48730d96225b305) (br 137 (k 7 13 0x5146d2f6776518f710a12ee76d5276c91379dd646590a4de766a8cb27d3463abab89454de774103099e8127a65a28bd66d3958cc92ec7d9b98e6ac5c988b2d454f5344fa725dd744d8fb174fe6e17ea126cd92a47d63931455ab05) (br 97 (k 8 20 0x2529cceca3c8ca1a729693facb02bb8c3a472923cd59d89734e8a2fd0548d21938b29b22ed47348fac0a9e2c6b329176d543491ae64b8de5f9a7452f8398af29434d5028348fa488afcef022f52d596b2a7a4f290812c469566537d0bb94a828ba774522f0d3542e5042c55a5d92240d926cca50d354535b246151a0c8c566534750caca9f3f192b1a8e91ced2d48494a469dc9eb64d1022651e6a8d98690d3562e3560a950bdced0332ea3c8d170d22aa637d40876246878de4bca4ae4a449d3b94a44ca0a3afa1e4bca505398a125c4a5528114298922bd21eb1a292343d2745e1acb081caab2c09034ed5994850aa329505592a454ac68b25) (k 7 14 0xcb2a4a13653b06a32d6237ca5051474fd43948a72a55926ec916b651525a94e9f126298e651b26a1d048792e50c934088a8eaa09227345e6e2868a153374951eb112a53b56769b12651a86287371cd22204a12c4919d93b50e8256c0de9115c87add8c9b9652c6b6a314e2ee6f43948ada04654354510286a8a458a728cbf3ca44731f64727)))))
(br 108
(br 152 (k 7 12 0x252a92f44a899288424489ba1b2d5d53f30929474e248a5c3fa064aa6e186a52b61e7917abe986a3a9aa09aa4d96130c9b31e5229c9b26e94aa63abf2762950f4de521b4952a6822449b44d3712aa529daaa1) (br 160 (k 8 19 0x28412ea929e4a87864acb254b52b48d0f4a5514544b9126487350cf482a1f6d529234a51526d233b276a5aba1429fae2930e643b184aa6ccb14cbf10c73a98c92854652d37a1852922a2dc55391c9c65808248aa59653a6e14f06da32d124dc5e937aeae36dc88a529c810d25284129652a92f64a28a9fa1d4d0bfa9c151713643923ad14a2ed22bd5c6f31d17d5165a091cca94bb29c5d94f7110e2ed233254a50922a914a28922bdbc8a9c74a9a3b2b0bb82a4727aa84d942568c95f97b5309752936c717f45928d54dd539ec4c4d93e13f2d2450f4b89b28cf20c4911445b1526f1e60a2a46104dd846564552088b2816484b91e4a92228a749b1cd7e0da4a902550f2a51326aa534524542c3) (br 168 (k 7 15 0x1392473d51d435658113d51d4391a2e92ddd6d24682d3c94a9a95864a0a50a967a9693d4e62f3b26c1aaa114491918deaaa6e5fd1496a4a8b89baa7234b52582c4caca9a949294960acd0ad294bf289224a6ba0e88ab88a72ed031d) (br 172 (k 7 12 0x4753b45d2948c790de4dc148ea463ca5c93a5291af2244c34ed1333496a471d38dc4aaa1a5549722a8ea530548e044b5554b8f22a5852f50d21a91a2e916497e2fc792748297ec3334e36108eaa4a72f59291a5a294bd2ec4ba9e0a26c9f378a7294f281) (k 8 17 0x25aa532525434c2a1b290a55f4c9508a5514416da26c85b293bbaa8a912eabea8a5110a2ca7250a8a810851657548a3a7194e448e9425153d26ca7a8aa194894a8503891258297e8789d6486497e82e4482ea41bc85489c65259440a748b15f4dd03b19164ea8b2950e04aa89950de454d6d408a11c58ea2a1a43482936428b291144868cd53a84c0a9e9d8de3493d3e89fa766f4890f42a3a639c652aadc44a5928292e415164e91d4f50d3354518547591434e266ca6e251513335436924a4145497a4e92224696aa4bd4094329618b28a14fe533b528414a16192d4dd4b29a784fe0b5348d3b1465393e4d94a1e49d2be5fa6f3f488a54b543299390520a879432966a8b61)))))
(br 100
(br 144 (k 7 12 0x2ca075b0a44d287a327a9fa16a89474feb74f2529eada86b2d250cb215572f4f254cc350cce4a4cb414bd9fc9c42d3d5354145daa1430ba98bd45d039bc4c4dc5ea067934ca7a96a3a6f2d286aab533f2f896a969fdb4cb44f2650d534a444b2289a3d55356a31d) (br 148 (k 8 18 0x1025093d5893ea0c3ca09432513e4096d156825086f50c274a937a8d2327e852c522176913983c93a913e8869345f5fccb29c1e8499466f33eb7374dc9c285614f88a6aa82b28a1355361b447a1f852a56213f286bb6126c0dbb52a95a54ac64ea5216a1a5609343e4ea3ab2919479da56cb17d25ce8a555d5912d4ece36d2a37f24e87a2ea393d9194f48d679d96395b2c2d365b19699dab325b89654ec48e5a49aae9ddb425c9338b3aaba777f1429d97f0e32d9d1231f4a5b1d9452cb48ba9f81091cb56532ec76d04d96aae65c9c546be82a465850d205519690db2d6445525afb0e91ceeb648d5313e586b34725b3f0bead92392acf3b81b0c5e95d2bac2ced6514f2d09d48af70e408c3a1f3b42c53d0d2b2996727693a8e65d4d4345d2b3f9474b5174fd2550e071d) (br 168 (k 5 8 0x16125a92d05052733b53c56d024de82b8c4c35aaaa4b41408b31d) (k 8 17 0x12352d3b14a5553d4364ea79539da8436952b1272d496f51c7f8e93b26e9dce52db692d49e7a2a5ad2f4a9a3a812a6479cc8ecde4a58e1b4124e9591542d478ea5a5bc13ab1c9d15aaa7b534de7286e044dcd514d8ea9e61a4ea924e6d26e93af50da082f4a99cc4d4f217275087323cd558de428240adb2548d27a99aa58d2349e1b7109dd4d6f4dd3d4368242d3b20b27c089dd04b1b6885a2a92d063a3eda42472d4fd3d5754ab29232476551e72489054352d2769c94a3ec95864ed0b4dd0d48e9e0bd604a582d4d2314348d25b2cec42c9140aba9ed064e07fb193b4e9a681d1c5ea5a20473275259cc2c2c5025ed963b61152c297a869376150d1876140881436e249d0d1d5674ed222c2389128123d375889da2e86a972548d372a66aa6f13276a9a172712d4399e4557aaec768359))))
(br 144 (k 8 15 0x1313355b1294988f24cd54a4c35ea06bf094a44a75ea06528b4c0cbd4bc8c5a461186973ca532d1862529bc7531498d54a60630d135ea5ad310ba991d9b881b349bc75279498eb52b64765a12261af49fd5cba986cb23a61cb60a0c396a5c799183cb2d57215032532d5a8bd4b5035faa46aa269885ec14b59399a11e9145c5f9f49b4a5270e68991ec33356299091388be65a4a27d394ac6aa4450d16c3929baa7ea51555053d52d3750d1781938d327e9f2b49149d9a54cd52734d14ad4b02489ab414dc9b9ab1789951354a3c142f5692a499b89aa1ab711ec2e62a1) (br 148 (br 80 (k 7 13 0x16316a69c0895d050fca90f4967656c1d4b24088b25d7b2532e8ac30e2659374dc9c4da4e0e97b3113d585314fc4c57e8bc96e20923c9b493a76592073222cd325c7f1e43d32a6dc2a94b890bb7a868bb341469b9385399727a2887a6cbb9893f2748b12d3487116e0432ef2c8a7a1a64b4509f379716cd03b09373161891a7c592bb0543d9a505374143289a56a2d22a9) (br 76 (k 6 9 0x4ed2d49c4b5863e9238512d2fada538e298dc456c8f61af487898c3d239d90a5e90f45e061c4b12065aa9) (k 8 19 0x349aa9b6054509d5e64a1a4bdb0c746544134a8a8e91d5e9aac306526d2e5fa942fd05504829059506443cde5a97e6956586504871a63a1a505174fa584c7529c4cd10525c4593a9bc3d3f9d8b525c9d6586f584c72957a26f0f1865293b2381cc45a83395387a4c45a1ead21e3e916a3103214e23ba5c10abd4ba3d8623cbf0fa18952b525c4c4f2968ead34d89b12622e793ba5c49afc1e526d3528852d49710ad366ac42f99e58541645313c887a5a7519c9f4b8c726c93828c31f4cd5a8819869b2148f2949f24c96a1e4d94a66a5c4d99a52b4c0f6cd1c53e4b94eb558a045aa0a40cbd9889b21e82388659a69b12e3690254b34a52f5628926e9d89a2f99634c93afc4ef2298c3cf255c8526261a4ebd21ea1a473b32e8247493a6385031248e77113e6192e815a8b52fd0520a4b9965e8bf8199ca0a0a5fa2d5291))) (k 6 10 0x81a5a6597b471aa65cf4a69ab510bda3a2aa8c746aab24e63a43d373568e9ea2b3b0bf2d65a20499255422a491354c75e9970b)))))))
(br 106
(br 80 (k 6 13 0x4fd234fae66492322ec622c5ea5685d8c54a1d0669b34a4a828c9926cc4c589b241992a52441873121d4526c274792552287a5727282a4c4db249cc3123139090f8c83f9224e98f271b285c4d92bf) (k 8 17 0xd92936154494aa2b10a764c8494891334bd2ec9f295b29089754824cb55f9f5633116a23a2c5212caf23666232b346c952366621525da0cd32fcb2871026c9625a9f54f1925a669868c864aec6397e5d90a4697a4094948a9e122624899aa76cc34274a4c751364a624a6122f5626c8a18fb1d22b272a5090fb29276a8962a495225db282cc4a4cf40d998962bd6690e2c4fa1f69319212489b264a8285c354e8927a17ab1366628ca1a4243648566a3a8494ac734cab13a5490e8e922bb11984a1abd1924bac54e8f12e29d7e17e52b65622c63254854922a714f511192f57e98ac448d7ed984a5413ac9234836399a4b9a6324cd5589725562434b12249123244aa56a20689a250d4653109596a06b1253090b12163244a1a4aa0a85b657e9b))
(br 102
(br 101 (k 7 14 0x10b1425a9562d50f0f2ab9882b4fab7a2ea1142ab089286ea2b53db1c3e52b113d4554745d1d514730b22297b29142ab58c6413e1ae3a8994a7a1573146487a33295884c4a191a7f2948616a91055488d508c34dc89529054754e4650f284a556842902a12344dc3d62d911943d626c8b12ae5309) (br 80 (k 7 14 0x9f09aa64ab45e424dc8bc965224b299892548632b110594a624a5630b1254f90e26d4a2948558932d90b59e8aba39b2464c940e7682a1635ac72d4bd252a39b36518e5ea6a82a344f9922483fa7cc955ac50ba19474d458ca50bcd83264747365052ca5894f21e8729b7894a16c72d40d681a7d5664ac4fa1299fa12c907b94a16bd09f9a4799498e82ad552a7) (br 77 (k 6 12 0x812144d48592cf42c911a68c90f4845c6528ec64c981ac4a9252253314761e8ca16d910d07b47653034ed924a51d54a12429056c8464fa468e2318feab36562a7) (br 74 (k 4 5 0x2651d2f42f63256b6509) (br 71 (k 7 14 0x36494864a32714c6764c5b28190ac72ac6c8719086c9ed1d98af433c531ec61236321b242c6442a252e40d5664ac419e20903494a433ea244cec40a1490882a76492246464a1e8c9dc90a32852329093b55c0d6240c8954858c650f325b2ad) (k 8 20 0x10290a7c8529487678855192ec92440c69730ca322cee0fa35a77294650a1568b28e06b1146a909f30ca3649530b23a22e464f94625cb18c89710aa321d9287b648ca622127d1925aab40b23eac4719da9a82a3b1920a5acc58e465434f46ccc464a0a32505638927db083890ec9244ca5e45ec648cd0c265052f4d98ccc498c944b8927d15a3650998a4265948b134e8a2b4d311942898cee065eac450e76246065eb25095583892290b25093661aa704853e5590e52932cf64a16489524647118452cc4916c8ad192b50e2bd1323ca12549b238a62c75144859284922245b30d17a84932ab53a0c29281c84411847113e816492222ca321503207212056254931245b20faaa8b1424d99895d450c95aa8a650a8aba90c8eb2b2a9a4c63a16ab1545214c65285b1cb2923324b53d93e85c354e89))))))
(br 108
(br 101 (k 8 16 0xfa4ea6d1d244a5082a1694aa48d4d84a553254c5198ea122854a39b1ca28d248854d22a8a363a3a89b2451d9482893159e824c4c248a5c6520c8d145a0ae24953d94a854a24e8eca4a09429d43592ad0a0c95194c49554929325052524eaa5422a2409f496cc445840e52a29652e3688315c754093ea128a4093e9552b0c22684b2541254a2a2e89a828d24ea2c15423248d13194b0c915491d1d448ca4c956afc5c6aa1b5712a48a9c67a0b2c91bc6d20464aa408b852a4fabf928ad10b153293e95abf0fa389be622b6321368d4a863a6e4e9b43aac28c91a4294a8113a6191a1cd4a590ea4fa5542b1) (br 95 (k 8 19 0x4a450a750d129868834ea445d929569627309d489627d21a4a44ac9491a4f195890d4647d12a9124696a5694a9292d14256c645e0491ddc4a5272750850ca41f46f589429d54b0c5096222b27565459482464ea2a84a782a6c64923b89325e8554959ea5a92c8eb24dd45496a6554a150c4dd1e5149150a8717a0813b239ea7e2567296a82a15b4516a254672a0a2b550c96450f4e65aa9a2b491424798e6497a4d94f191432582856a4a9d256a9a4a8f31e17132462549d31d2322a99aca9aa089109131e17131414e952c35e820eea9b9d461c552594cc450962192a0a84952624ea64a093a48af46393ab191842a850d5d531515252f653091411411c6e2b495da8a075528b495688f49c58a833731d298c8bd2b45497ab15464a2f55113a94aa69b9d494c945ec56631d) (br 97 (k 0 0 0x0) (br 80 (k 6 11 0x89865205295288d29522bb1295289b295130aaa364ab4398bb25c8f5293653ac4589921713986642c7789a2c9f23d4a42d364a40468b14e4649a06a51624ee8282c4d4ec7) (k 8 18 0x4c91a11e949f5252528aa4b0d6488152aec4eb3c2749924a94c251d4c4fa192894c54ac710220c3c906414391230a623885152591c24714c61a11f254c54abd04091e639928e9f4714692e5eac44693e878a8a1c11f491b4c223d62a8a945392f1364847a1a4126e9491ea51c4b121a4ba4687a457a324992350f25c8311a4ca2c4c913588c238a627d49c64843e83495c4a208f64a1f491146d14645a4687af4c222d0f1b49712e3cdb52558844e169798a958e0a99888642994734a4c74344392249e7aa4a1a8d048c751a3a97a94963191070f5dab49593e48852a357658852af421d1a86aec589320c258a5c8d52b1d5a950c9465294148307e976390b43414a591155d2a592274a3410c464927711712a592612268e9c5312455a20c87a3209d1a482aed055164ab4a96784697164ab5629b)))))
(br 100 (br 101 (k 8 17 0x59c8ea4e89d5494a0a909f46b054d246d1c494a44b1544a8c2484c84fb3d059208a9b6852a1367b0ae230d09358a2aa902908bd205512c5212268ed546b449515853d102425624d537a8ca44a6a349484fb2518624b294f48ea4220903493e867a7aa3a163ed4d6f0b16193d93a3a81ca48e94a93aaece09d2c8d7412c5510b194b0ef240c9d5bd372aeaaad0733586b94902425562aeab1917e5687d548da1fd621573d538b113b4e962c32943e8aa4894b2724a4e94e58a7b09948c32c4a529e8e2524eaee93b0c912944ec4e16a11634e8d68a8b1d1d0f4989ca5a9ec2d4b27a96c8c48a73359384d53aa0ca4a733e130d) (br 95 (k 8 16 0x24a8ca93290a158a176122b531252c4913e95a495429d4345095a8ca1b8b0834ea2a58e0424d154793a86ddc86a322755a54db49aa3290a82919765892350d532b5412c449962c3949414d62a28450a94909f52312386a4486b0e1727292a08695092223c9d4dd351423dc8d6220aa0a6a248cb3d2754e0f65391ea14951920b3d5da2a2b624cfa4db1ca4dbc47d4c508a628453a4a7617132a2c0a4243d67456825445121653c84b1568adaaac221694d0551144b192a331d14a428bb51eaa143292de94cd67a5453d2465eca64a25a9ea14bd8c892ca4bb4f61b09) (br 80 (k 7 14 0x526c70b0fa495034eca48ca4ab1252449811f5633b276a513a44962154499367d9490e52c9c504d23e9254656211e6193e4db1ca4dbc9d85c4c156464993f12654a4427e52879394d53d3521a4e9569ad1c9a94b4128f3b2aa8ca4b512c49dcf49685f294f64f96219f86aa2a52753da0ca6121f4912948293b3d0a55dd443e93a48afb0b2c626a7) (br 77 (k 8 18 0x1ad55274948b0c9692819f434c914991d4a606892aa4dd293e8ea46c644d64f0d1274662a276526792985886a9c61c2d1921729b8821d3a539a43494a5491a932530311e2c83a50c8a42d714f5259a9522761a612daaaa328684449867d9ca962cc2aaa1a210a92159e1853a53a16310c72acd612e7331cb2869c48b9159da5242e3a81a09174a51926aaa87163e928cc744994e3aa944f53a5389720e17131264ea16c3a889344d2708762cd255a06aac7642232771a456ccf29cee34a333b24abca33030ab2053a8ca4d62ad) (br 86 (k 8 16 0x5049f0a71f53f292ad0d2744a51962d23a8962107515264229c9d11e4eb3c3790a81af292ca467c650f1d24250d67a08a758843d2442d29a4d0424f49a1b0a3e937c5c8481ac485963258e823e929ed44a4a7a478cfb3d04929299eac676a50ea44a2a588634293a6988f42c9d4b90633cb12748f4f9260e35120431c935be1658c8458c64fa2828f25ca734c6527b3706d4792e4f89da5aa4a3c9f39b1d4a08547b3c9729c9d43c4c909021468f14946686606f23e88528d1f2922f0d49849a14a313d495272916a51c3447b1c51885478d27585834a0741103a4a52a0903514e8969a70e50a8f2943ba349d40c4ea4d62c3) (k 7 14 0x27eb193f4a6a29d847a96fb1d23a95c4ca1aaa3ec9c9187d89a4e84cf4277295447d2c63a898b1274bd8484a68284aa2388fa58de59d13a8f52c94544b13e97a20a919f6262a31d23d222267d2464e4b5251d4bd84c64909025252219e94a829acb49319e94a829aaf6130d)))))) (br 132 (k 8 20 0x509655657192a1a284ab5054b234d429596868b19281d4a598ac292b2cbb50850a1a98963231459890ab688586d04435432d53ca4928a1588a116550490a348191a6a8ea1c1d51d91d3ca4a6258cec15296c8c8324d424c9623724aa48a0a63452ad6f8c9044ed23508a119441947451d502429325892c4c57952519509625517e5585304c3f935a190c4698c5fa876328cd25f17e24d4220d494ca3aa553aa7470226470d4654ecf) (k 8 16 0x32e26939230b176a717661d1c5264f2908949652538a0a4a47a6240a4329569422b4a12fd222462624b290a121e9394882a4696ca4c785ab427652bf61867cc4113319492992afc8f52aa4569124792a8994e474bf1769144d5249cbb29d13508a92444152532d425fca44a55a9945587190ab125124795522b194a442caa8a88b31568bf32d2a4c51928aa9824b4cbf9488d63ab44e8351d55aa117e9512942d022493acb6194eb1)))))))))
(br 137
(br 101
(br 99
(k 8 14 0x4ac9f0c5528d2ad4d48d1423e96a22ea12d50f66ac429aa0a2e8ea2acd58c6458c442228cd94b117c691f4a56292144616a903c90f41542a529d112258a2850f2fd63092325447543e12888a89cccd589522b51d2c45099a54c449197e828eb09858738aaf4a8a623c8972949326d5243c75247054d48d5097e2848f1dc8a9fc8ea4d624ec9da0b1d19d2b538b7a16458eea52de85a6ca70d62fd3b53ac55a2824c63aad31425d5a49a950ed9)
(br 134
(k 8 14 0x8594e678a16299b110a58599e8aa9a4cd4d33e2e33d230cfafc2d4d0a59994333e1717a0867c5d15115aba4f0b9c92748d4d50537908afc2c5069b330aa328975a98a5eb3e22c92a6446ca325399e887a7248e2ecfa89391a4a6b26665644fda539326165053928290b262ad119266923628c93151767c245fa5a9ba1e2168aa46ad274a164848ab4c33249b274a10cf9aa9d1a2bd0215ec9234c313a9892abf2ce22d9)
(br 78
(br 108 (k 7 14 0x4d4ad48c9baaa958d12cd373a94a8795a97166528a24963a878ea3cc14828ea4993145c49cfe8b9172358afc2775944491525510a958c94fa449232448928248a958a525412c55ac921e9b808a06971ec892132364acaa085794ec9409232cd6221f232ce0aa1091509a28d) (br 98 (k 7 14 0x48cb884960a54e3a8bd26a221e91ddc9b4889baa66924653516821ec6d25cbd30cb588b245392223cc329d92a12822862233d23348165924b913111e4713e94aa94c43c911144a554592325224ad053249143d4309) (k 8 18 0x91095c247524616a12a51512b43d154252e489161fc50a45090f27d5994e548752855e11d9892e87122932357ed129440ab4217314457e246bf688d12b54246ac4589392452b2b50f0893392256a5425d27244bf1f49b879fc43e3a88c0da2b50b7cd57528725455a2569422227d115a4a7a890d64f5333e8b7b3c1f59f33456ce1ac81a1b4433c89a890258a72a0aaaad13d4b8da4490b91a9aa1a289e9f45956f67a7a859438ab444546d25ccfa28faad123a2aa258a873a2169ea2ad12b4a1123415119e94e0fad1224ad678a12b61613648b462b45c385267a7d2ce33d231b455204fa35b445794e5ea242c8da44a46358cf48c6d3eab42269a85a46a1298544b1444fb3d282408ca204fa58c941acc2209021ae829cab49fa46195059e9624fe66a1348a19429b9119f8d1a6ccca50892b52e4393e53b3c9ac5606c9)))
(br 71
(br 98 (br 169 (k 5 10 0x95529530b1fccf10a4f52bab95c49cdcb39629b99c87) (k 8 17 0x50ac723139b892356495c5d3bc38d2c9246438b14acb38bc64648a94fc14918cec3acf0f091335524f966284cd2154e0b5314854a26667aa49f28536102c943ca158cdc25a3d1a59248d178c8c927e0a87919192508b45493e599bc50ac4a0a46850cf5494258a6e6fb51871a59245e3266d7f5552b1d42b58e4682a1e25ca114ac90cf24d524f9666f142b111d909b2851629b9be9c2847964d6391aaa5c4444b6b1e1c696492321c58a5659c5e3227e0a20a9719d8759e1e294b30bd1cca5649422d1524f9666f045cee1e50ac450a14679625094a9b9be6464a0a8c92e45d6391a1e30e34a062d464851922d8f2b19be2c4394e6193e4d8913254a598a7588b326cb1294c93666f7d052aa46d1cc8522d92424851be4619c872cca78c8b314b092149b4ba1f45)) (k 7 16 0x4951a4890aaf15e42a8482a549f025936972448b6ca2a498c92443aa853114e44c25215797ea52cc67a324984167a7d539192850510a52b2446a62bf2cdb2a911d8791a55d175f94213584a42619b242521929f489116a110b1964ac41cd0924562538a5254b16783252e54922aaa84b11425496290c94952cf318588cac62abd0a2a7b192850f5888cac50f999192850f415b22c62acd))
(br 64
(br 169
(k 6 13 0x2222c5313fb158309762a4c4152362dbc3fb0649aded91274c56f82a8226eb7aa25b14d6391b3c39890a637b6ac5796a734b8bd364fe438a614d634f93625d270b)
(br 155 (k 7 13 0xcd444bd23225cb326c9fc18911cc7b2ccd619c974989716657296dec50b51e5512c4c92858a6897aa725a8ca629096254a224458a2957a2828ba46d1484c5246c9446a2cf0af358b149895ced4e678b11a250a3365c193b0d246c1511b7b646898a5499a6c829b3d4d648a895f3929b2b889835344aa9a29dde3a2a4ad2c4a512aa2ad6b32bc9b2326d15ea114e2f33) (br 183 (k 6 14 0x2f4a74148ca1f3320b0b03eaab2367a9a8ba0a509394161699b2448e1699b3484a3282a22d9246afaaa468d98c969534629b2b1c8d0b6493b4cd3182a1f45) (br 190 (k 6 9 0x64b3ccd2cad923296ae64b53153511afa1f3312e3660a2b5930b0c962951678c5545b220b5f5cd0f998b1445094c61745) (br 197 (k 6 12 0x12328aa8992cf123b090fa8b64a8a1e4bb141935f66ec210eb5a86ababc7f2ae9f2dae622f4359d3f4b8a75dcafac6bbc9e470b) (br 204 (k 6 9 0x111c1b14a7292a8b3c95aaa6487550a0ad9105af95f3793f65ee687ccca4a8258a7284a6288c2c5959e2859266882d95116c8d1364a0ae68eb250f998689b2a141456b261761) (br 211 (k 6 11 0x514c933491b3c98b1424688a0aa724ccf2af83a2b64b9aaad7911536be8793182ccc4252147592829319196b0b) (br 218 (k 7 11 0x18b9729c98919526cacf0575399e4af2ed9232a4e0ca49639ca1288a630b0c9216be37ae687a4f330bd6799233d4ec199a22e82d951165d8d25b836c95522eabdcc52a9a88d7d0f9992325c56c1467ad291b261761) (k 8 15 0xb3a2e93b3c62a928c96755c57a8923d0a9c49d256794e669174458a4adb239e5c8baae4458a5396515c736c92d4952367e0ca0aa2324a1416929ca1288a630b14f4fdb707d2e59c533b8ae57d0e5395f8ba4f3317a594bd678b2b3c93285921270fb3d4e66891ab252923a0a2e82a23656c882a4aa119a6cd5496a0b6713f45d1d48726b1d0d31859554b45562eabdcca0a9a85a235f43e67610d1b09923450f15258d14a2b24cd9988290ea733ca2ccc91a2282efc43e768ba468ee85ab08cd968b972869de3457d2355e8b836c919524b1ccd8a20a92a848299355169ab94d9fa2f434c48baae93d1617c3)))))))))
(br 155
(br 50 (k 7 16 0x465213244894d1524d9425396636d962261cbd4cd03466420a12d6cb1117b21b7b145554e16a59c454d505052958a18a50c44a566cf488a423c94a44521465925eb3c598af2448ea227d678579233353b444886941569324756882ce3ad14167212b64ceccf908c98cc542355e6295a5088b5f8e63b92e4d89da0a8d53850b14bf2b49a97e82c55261923aab59e24d6618a9ed05612854ad9) (br 36 (k 7 13 0xa9284c5126b494e67b2424ca72a4b12cdb2908c56497aa508d295b2588d94cccf64abc315114ccf2414bdb195ecd2623453158a7a16259b4521464c98a85e966d12c4c9678b1294a12fcaf2cdb22c459c45054758a73) (br 29 (k 7 12 0x9f1ec95284b124cb31b2a51262f52ecd1a4589b29d99eaf0bf57c6f2cd626294d5dd5f45e66364b13145e07b378dd2722a6c94aa2a5c3e9dd2625c4f19cb32bcd62b495364c52f4a52c49b2cc64abd9e73) (br 22 (k 7 13 0x50ac467b24c51665697a28562cd222551628a9b26299a6915a50a2a5899a454b12cccf6cabc2b68659a7a3e98a5095258a6240e42a51316c8c5285921212c4d6ad4c4c5284d222a8b299494e51122a5998a50b6531a28d126262ab49b1365f99eb12bcb318a6ca86322c4d93160673) (br 15 (k 6 10 0x14ec92b44695ad914290a62364b16297aa51524ce2e9d97a2f4562a51723a4ecd262324d14cd622c46b2ce7a3462a295152cd316c85095a6f0de9b2cc3d94a4da5d8a14a9714a9326c64abd9e73) (br 8 (k 7 12 0x116c92a43eac44b93b45d16258aad91625f966d1116589422fc9322da2629a4bd07522ca764a2254942325624eca122db2af22a6288d6c90f5890f50b34a694a5994d4c457ac666a88b18a91926c5a92aaf295112c4b312ebd6785697ac92225aac4a16286296257a94b315a5296259b3c9da0b154c5b273) (k 8 17 0x2b43cac4485626ca6667b2458b141f55a5096654850b656290a6228531207212c58a5ea941f5214c51956952458c9464bf589422fc9322da26297a691b28a9112158a2850f589155eb344cd925f5514ed9e8a8a1142c9588b14559a1428d32450a94508d645ac5b2af17a5694a5456534452b243b966bd588a694a68966b19e858966d14851927a68a32c98a868a6290a3244ab44652d2252e5792ab529491444b12cc4baf59e075358b23ea62ad262a526282a8467ac498afc5092eb36c84155ac92f4a52cc3c96ab13644b93645a858a73)))))))
(br 162 (br 43 (k 5 9 0x36469424c92249a8cd3164659a9aa11056ca668ab448ba4f111052feae8793b8ba4e73) (br 36 (k 6 11 0xaf95fcb8af378c52959e971dc4b95e5fa1c8a8ee59a635714a5e966afb365fc5c87c9c64a12448bd3262236436a46c9294b35a54226ac92b4cd4886494e5697a59b3c82942d9455a265) (br 29 (k 6 11 0x14a5995e971dc2952e872569f93fcd93fafc5c87d5d2722ebf14210aaf2a5922854a568c947454a2f1162911668a93257a17a59b3cd9455a265) (k 8 17 0x1115053541482a844887d1646d508d945516465255490ac90d942542a0a94a0a324890b50ab411791c25928ca9aa0a3a2848925cb388b144894241622cd19267a668ca22bd0af224d63e966a18bdbc91d445056c96f59d1749da7998c98ab444590f57c87abf97166579bc224915695ecf4b8afa1f673b852a5caf2fd0e20a972fd5f63c85a1eae284a52f4b357c9fe6c999b2bf8b8238675f2fd0f939cc12f3f57d928294266d5f8ba1e5f8b15bd0bab90f2fe4e2a4892446ca845494339143194251114ac514288b3450a22bd2ca44966a1af2999056ca2ad13287c2b4af294b34b8973b8af438afa5c87ab8b357d9b8b90f939153657e24b4122aa6ce4569426698a5ec646297b09142284b36299a5ec44a68bd3253367911415b28ab44ca2d)))) (k 6 12 0x282bba5cbf5cc8594db7a062de9712e59b3c7f13d4bc2eef5f2de17f5fbba1c4550b32e84b3d2f3f02385e3bc2e5a8e92da09093660a5fd5c57e176710baf97f27))))))))
(br 104
(br 78
(br 72
(k 7 18 0x204752f45797e5393626d352f682c92829ba1f490f24c85eb24991e6ee234992cb46326c2ac9b2194a19893643e126d093418991d57e0ee57a05351d499976bd5a8879a6991d4ca508992051a84acc57a662ecaf2cc2f46364ad4ee1dc9326c7f2be2e2ecb31fcaf2b8ce4c4af27d0e7b106468204b2772de8329d6a29c9b64b3c1e437a4e3190eb52857a4f89f6a84f94f731ac5526d9289)
(br 77
(k 8 18 0x12b33c7b21c810af2b496ac4a94b88933d153148aab4a937853a5c53b3d15226e6c918a56899a5c8964a848d1523255a832a229926888419927b162972ce5ab51114b8b396afc8e8590b32b5a8b529cb34688725d4225cb5568cf14f730c54091a42a5c359bd922b4b54188d21d1723a33906512157f4107515e811ec8d4b8a12bc99c5c6e1ed17238754f43db25153b88d1d54e284bf43b4c15a439e96f8a881629b24553d365262048d4ec75539a713fa2a064ac5e662b4434a729a7ac920c8d67cdc1b2819d515589719a92f4ccc66790ea081d4873bdc4cf8e8649dc6491b5769c4761c874de770f)
(br 87
(br 80 (k 6 10 0x870d9918d99b9a67508b9ac979e94e2247b4fe661ee16c91921dca71ed0248c6d1ed62bb05364902ad) (k 8 17 0x1571dca745c9c93e56cb49693e56da456d7c91a664ce568e92d4f95b410f64cd3d4bd662cc8e539abc392a81cdca0a3a9994e9e9114d47514e99475764550b1d57a1e45358b4c13e568ea148b2552836d28659c7488cc672102499647d2b6d21644a8a69f0f240ab6b24749f2b69219d12b50892a967b99235699d25c1ecaa698c68ad9d790d327e8225e2284c3442cc65dd0cee40cbb4bc154fa3c90e5319429a0685a5e89238894f5154fc2c49f5052f9ea2a99a5c25cfa5694362d152130d524ef5712f4762a99a23671129f92e91c5cd62049921c4390c36aec532244b86691a6e7b53b248589219aa22548724cea178932cc8b8be3a21c73474532ccce1cd254742f0e6752ce561125524e9bcc5735d99f22444dcc9724d92bf))
(br 67
(k 8 20 0xfeb52a442d1d5e9524694245441a468a9ac816495a1ec895aa9c2246d539165eb4c13e832626c9ed4ecf1068a88e6793e5495a970ee9322a21a3e9dc3bad923225155391145d0f21a53d3b04cc351b5be58491f46b232b651111ad9b48897a890f62891236d3442c5427d1d1ee4643c6a288da8adc4d61f4891a65a9067729d022d6625685ec8c44ad465112d34aaec42d3d91a7e288da2f5038a95f2d296a475743c3691228c9e621924cd055311499c748d4b846a0c671d50f0da44b4628c75b2bf)
(br 132
(k 6 13 0x33c9f1666ca3497166459263f92ea11065d8fabf17ec9067a5d279aa5e9dc3c33c675d89743d662f48d5f9045d85092e732770f5988b92e735f92c5f92e11abb314b16793e17e919ccd559954a7)
(br 42
(k 7 13 0x4b90645afc5e95a2c4bd2b48d3bb3c33d92a48772c86b4c9124a8f6bb0b24e5490ce9922450b668a36499ce83b92e2bc8d410af3b1326ca9317ad8591d4feb3053649329f098a22991265aa4912524895a8ca50858d149aa3b5156549649b27d)
(br 83 (k 0 0 0x0) (br 37 (k 7 19 0x455665d97e589dc5fa4ebd3645fa842348519d662b4c93b8f66788510acf324c52b50611ab35d9161dd3e5fd14454d9314c933cad19eb122cbb27cbfa29275de639d1164197e5309757c9cc8c93acf0f59887acd764589745d7f5b17e6793e7f19e45c0c23a7715c6725d663f85a962771373bcec851629dc453e4586b143312b5765f8b32fcb122db27d) (br 32 (k 6 14 0x1323d8feb3314c92b4a92c49322c4c92664afc3baec5698a234a112e87d6d3711b451fd6620d0b6984baf4b13248d5f9162843db25492145926576192bf33cad1ad2673) (br 27 (k 7 16 0xee679a63d92e4997f5b14c4f9fc951421dc6b4c81927c9325c992c89f24d925f822962b31ec9333db34517e2cccf2ec932feb61ec9333c9f29250accbf3668a298b41dd451fd66678774f8995d92625d7e9bcc4164d9a28a62af3959d17524d93f8c51ad2b1d262d296a354f235479b489225cbf43c3165b514c9112fc56a64d5a48a15488324c972fd5917f51648b133db27d) (br 22 (k 7 14 0x1aca110a770771ed76679264f8895242891a99365662157f452b28aa62142c9164993668b9d091cacad43d66698671dc7b5d8bb459260ef5749d175fd6c4493e3d9165f9b25317e3d92667c0c49a06969421525f912c92cc5fa64d5a486733cc922c932fc97888c92c479284b5a88c51d5b27d) (br 17 (k 7 15 0x1275b14c9540c9ba7293835a5cbf11c7719d3749e4649ca17466a1dd674de7745095588ba3a8832ed7a6a91234d034ccc459c6b3168a298894aa071d17e264633b8bb22ece0fd319b8319de4e43c8b1d4ce2fc8e324549d44ad665fa652e2c5b27d) (br 12 (k 8 16 0x2b68bd04d95449ccd49aaa7491431113759942b398b3b0834f9711fd664997e27c93358c920c9f4b8836c89956d64a8af26ca7288888b25794e43917e4ba249927256b668b950b26ca721ac972fcb16493e5689f2fc932cc499ac972b4d9ace04434d9c981ad6af2888d95244e4d98bd051113f3ba2db459a56355063395a1dc675d8774f92624d7f310bf1ac9f2ecb3ab8b325c2ebb88e2775753cee27cbbb38ce2ce2e514539bc74326ca3266a8a9028e9aa2fcb32045fa5d3b59ca1888d523a88d9d3b43eb20c44c9dd0324ca1988268c69947481324a1a888eaccbf2b4b1285b27d) (k 8 16 0x2645fa5c58ace9ddccd92b40ae3bd6d3724e9ba6a88d147f59883699161dd3e49885ce42952489265761d4d524d7f310b30aebfab8c5a790f53c2e2ceee19e97238a9ddc5e8c69dd5d4f3b8ce12e3396ab32eece2ce2e164c5254539bc744b5323a90225cbf6491229ac92263a5951515a5f99335474813569215a5d97e58902c90e45a54d96a64891e4b2a6a8e9026ad26b217e598fc4f9266b1665f96a6299e97132818885a8ca4c9123c9dc3116a4d40c9328662444b133db27d))))))))))))))
(br 106
(br 138 (k 7 16 0x3b926b32dc870ea1bc3eafc6b324811ed765882ce6e3709c6749d26438438d63ba6516af07d428b64990532482992995790e9f036a64f645a0a4090a2156a27e57ad50e41a9c47531a097e419415a5925353b8c91d3260a9b2825790f5c532266424fcc54dd2343e7250448e830d10282d0cc518b21648c94dcbf13ba9a669ec169291) (br 133 (k 6 10 0x89539624c65abf08396a8423a5d9ee5a44ad457d2d9fb242d55e41848abc835f89ca84a915e912f56e1425aabc891429153c8c8e92798a1305) (k 8 20 0x20d0e48aa4992cc264915fabc48d3fd589f2cd262cd761224291649a849b2ec20c335cd3649aa44daceb61273f48cb316e599375bcb8911fc8b24c9b2eca927cb3c684fcfc4660b4d48cb316e2a53659d6f064fc50c5d114152309145c8722c93509365d95259d6ef226cb319d3745edec511220cbf4ed0e4895e0f62fa62871929b2458aa709924d7e6496a1529b24e3f9cc7d14e8bdbd8ab11053da622be465983ea1aa1c8c91d34549225acc44c91a5494eb35d8b33f92b27d39324b32c633916bb448b31169daed2613648916a124c9927c22536a92ec91a9cb3628b54e52b27cc6ae244a723aa56a143c91912c958cf44fcaf53a2e9382be2e978c99fd057d27e98c64a6a0a98cb57e534539273f091a0a24abcc6e653446cfc444f69dcc498a7e5128298a243eacebe2cd4153425a231d16657c5e6e27cb32ee1f33)))
(br 134
(br 136 (k 7 12 0x29c9b1129e98acc8c54c935316d2235b32b25a5f9a619c37a0c9b5a91a4dceaa28d99ace45e8bd2855e42ccf29d6ac924631485509665a92643899324bd24d5e25698a6693a1d4ebb0892ccb55bd8a10f3d5d89932666536162d489264973259e9f) (br 154 (k 7 16 0x49ab47d21484a72a1272b5043ab52e498e25a959424d948942bd16a451b22857a511223e97415ab72fdb2848d942ca72857a690cf4ccf234896aec9325ccf848a8a132d286722ec5b97667ab49b246a16ca3448ea287a6e43c3e99b65b4846c8cbf1b25ec3eb22b2bd1154f6d2acd96821430f9c9595a42a8cad90cb3996a64b4a1e969654f45ac568233e12c9) (k 8 15 0x1392042352da28511e52d62c8c54559a2a4298a6e244a2c25595965ebd145564914265ec91153268a426b6b889bad33927b0997d342eeb68a99e95ac62dd772a2c54f4a710e57b3e9e2f5435366e2caa9b155b456ae10a774f48d10a37abc679326496a46a6c4c97acd97d045d99e5654d425395e9374b4bd26f4d4e5322724caed3d1394899a349364c86acaa7ac5136cfa09414259317139564569228da09792b496ce4d95e845d7f410cabaa34a110b2d4c9330cf45f1a4dac3412b6679228ace5930b)))
(br 155
(br 50
(br 153 (k 6 9 0x2d7454b5312c664a7295c444ae234d2569c99a27cad0ce57aeca2c3e0b411114c4d253e32a292b1d19e9f95f5156717) (k 8 17 0x2fc9f25a5e90ab313e59dbc598d23997e9316a548774b855488b3224b3a8659d955e24e96a1e9fc6457ecd8716e4994c95c685e96e831654311cb328653c18888d4d35355dd7db7c74b7d8d0f326f2cf05523a56992af67a9c488e634864abd9ebb0911f566579235a5315d93b244af5391d2ed6343d9e16698aec9da9c3e96698b3f5623298aecc48a29da4ca7d091d4d52d5a467ad29f94357d6991c656144488a3b31cb9354151107dc39235a496b3e3234a0765c690f48ca4cd51d4b48ea9296c6495c44669225792aa2ce7060c5a48b31d5152d4d5615a5314e511b7b640b543e926cb3e3a97949515419d91db2abe33d3b3a875a693952410a4ade6469dd0532292c2a6290a646c9d66a2bc91314ad15398a644cb642563a58d0f9ad244c8b74a9655255b19828428ea56abc62a459315))
(br 57
(br 129 (k 5 11 0x1ee662bb14895bc57a4cd91333667264c4464a1f3b1629e9b317) (br 140 (k 7 17 0x48d414ec48c5993e5706eca17b142cc5762dbc4e56343c1bc193b3a94d445174141bb78c517cf462a62932d2595114edaf2cc69b1646173a6c8ea298aecb29655051d628a14c5265dccc2f4ee2f85e95a4a91b8d1bd065b9264d9661f531164b3579512232d2bd761e5754fd22cf082a5c93bb94f57551918b367ad298b64526cab59519d895cee9a66c932fd3ba08c52ce4715) (k 8 14 0xbb0af55cbd4b505366f25906733cb74d88e5fb1427c96b4a6b312629ea66a10bcd448eb1749444fa1f46ca6667a6c832665d91ece20b3d4cca0c544b93648b644d92257b3d662ec894f4934cc82b654227a9fa93115053b272a0a931d6286ccd54d505112a32398d144190a3e931364cf4d91a4889cd14bb4ccd95094c8aa665d84cb3c266a2bb29244a7266932b4c54d94ce621e4fa24c832fcbd2ec9f6284caecc524d332624bb654295)))
(br 36 (k 7 17 0x28697314ad1428515a8b07a939b2459f45696e5d94e6798a9119228351678cf538cfb29622ce666cabc8a9b2524d999b342545d2160a0f6b32dca15e8ea215022f592284284a92b49fb1afe87c154d17e54c753509f5d99ec93e8c54c4a10cf549427d3487d19f4307b5d912539b2a11b299cc45eacd5e1662992641b645994e5897b1523a8bccc3acf59a57) (br 29 (k 7 15 0xb307a38966b1314d90778a98a6ca4c4f92657aec2bc862d8af5db3c8ea624fd315098a2845dc6567330bb5988e24ca63b87919cd3488cf2ccbf1b869a44822c6c52c4d940d3333cbb258bf1dc7b2a87724cbe24cd2286c934c972fc5da8425d7ab35784ba2ab14f4c516ed913e57a4c59ccd9a57) (br 22 (k 8 19 0x1665b942bd2148288a42a345d1d4c90a1324ea2c447628bf325114291914d4540e0a9a8b18a9f45f94e515663712e49864dbd3b34c8548904419165692e1dd3e2f45d1d48d325224b11a3790a9a9925512e499165f0c52870618a9e9a888a14c51770545445577353e9a43b94e2c4bb50864a228541535454fa50cb32855a50cb35eabc4ccd914195ac68ccf4ad599422b66241475444b162b342f4b2568d33b96f418a619c713646d25c9107a62b4c8b3e88d31453284a7324b1116ad4d89991c24d6a590be4d9f46794e99976b3284d9578b7b15333659a81) (br 15 (k 8 17 0xd32b464a148b05a95a5911d31b48d950a662b5662869eaf04dc65870f52f598d92f4965bd331669e910d9455264e54936666cd16698ab28e88528432314a10a1b08a142b1bb726250cd450d3c454b2a2ac29aacd22284c52fc832cc6e2b4b310a378cf9aa4482284bd4ec962849a90a37a44aa29cb314ebf45c932a42ecd933d339894224ca159abcbe4c4c528433ca7a1a6250abcd205693a4ca697a9fa2e09a063151569dbc24e0a8bccd9a57) (br 8 (k 8 21 0x1411924c9164895ebb29c26c9da447a15f194c52d446ea93a82cf23a2db41a8b645258524ca75bd8a314856c8af1f58b48c5367d94539665bccf14d3619d221b3052c51d3e96f66c545153f8ca2a96ad6aca92988bb4ae22a68a4c1682284532ec5dace2e4e519324d98eccca19429898a164d34d47919d6624c499425d9528313e7716249afca89423aaccfa25c9322c1e25c9328442917339a63ca443224c59a5c3c8b3339a691118a72cc6e22c4bc8c5d0b2378d99a90a91208972ec9f22c1e60a8a8ea62a44964d46f2145997e7d2a8b32a44b926459f4be27cbf24c9728662a6250a44d212e3b97e7d11c6ca6667d0c4d62a6caa299cc42fd764494e999b23648b9fa845495a5eacd5e2768bb6459ccc4d5626ccf4598fb152768b85982b159a57) (br 64 (k 8 14 0x2442f11c8329cb79265bd429b0aa3692e324bb578af488534db3c514c58ea0a1427d61450b16cad92623259e5d9b218b190c58cd046292b3918b314886798a589b31919ea696b2d0993160a97b12a6963313e89329c5333d3666d44498ce458774c49897c4717aa0a0a8eacd5e50d6f24d9a5bccf24c534d88c912b0a926cc14b12931d3ec54a4a8a8aa62b5931af8cf29c534e4bb4ae2218b11a688797705a094d315318e8bb977673162e0f2469b4bb284a4a5a5d9423d55d6733) (k 8 22 0x79142bd1743c94275166365428d324324bb458c63799e3d9262eca9418418f29f25c8e24c9f3b8b124d7e4148acbd4528a46c65667d17e53945598dc509264b95a5988a9646f4d4854888511659926b1a2904599b244a2a628a92b4a13aa768b99e142bd1748d14275325034892c5989f20cbf2cc589669ad14fa550a15e91d2e8ea4699225c9322cfa5f13e5f9264b9434c4c528522690ea428c941454923792f223ebcfa24cbb29cd94cccfa18311b3355a533988918f698aec8929d33365422b44b94e44af566af27220ab31f4a14c5b25351726a759e9312ce66122b31f62a1451d1d53b45c81c158acd)))))))))
(br 162
(br 50
(k 8 20 0x1314e4a0a633504d58549b28c244a148b90f0909734cb3ad91dc1af2b791952464c450a445392c969d18bd84b149398aa71114c5193a8c9449096289aa5ab0c25691931150d4924e84c66ca4b535212b4a2242632a4d970625b095854146531bc882a32bb14ec92476343eb6cf0cfa097a5052b96a3a8ca0a29cb317c919ec8925c7f24c8cb3c9ada456a568ecfeca68d1158498cd495c27420bd9ad0497cb5194151d2c28ea22a49278cd972e10a4fe6b4154d0547457d1149e46a995f59d27679499f9435cd3f57ed365c189aa6288a3b2321288a632d23a88c6491a7696a3b05b793b62446d0499057c5d5f4fd674c6825050996cd51124f05adb644fd1a66d633250f67a4e4fd2d4746ccd4c5a0949474c98889fb0a858ca7298ccc49d3f58d49584b0cc60a9790524cbf5868226487a4f491a4754e66a8e8bf29d9315)
(br 43 (k 8 17 0x13333c50b65150fa43d9ab10772cd5e3f99a4390c6690e489642555e2c59a4c5226f0c92c686628af3654266a145d9316792b6cc244ed032befe2fb3ee384663a9a91591cff2ec79535aede266419b2a1314b31b299afc25e468e94143e6b97a7867d3cee2b50e5453d454879839193d8892d36676b124a95a14a89269e9b282c26ae2bcb303dd6d424392a48aec8916244cf45dccc2b4af25d3b91966d933c5f8d6938b89ae6c57a5a9fc8cbac3e4e73) (br 36 (k 8 24 0x11d232b4abea0a5a87a5c679b233cd94bc142bc7d5d8bb4e48943cb19998a6ca844748b5053156d76538a72c66622d5b628bd5262ad3166244cdb093684a0c2bd5a508fa26c7d62b245f8d94f4c51fd332eccfa79334b54f2febe4cccf9f84997cbf0bf34caf5b93e67d3c58d7b4cd6e54d239f85d8f2468ea6b7f123d38de67dbc2fe9791a829ad7c9aa828ec3c5f8adcb5094b9a6c792d426de2fc97af95b505334761e3716e958d35da1e8e91f2e48c828be6997eb75bd0f338c9474509a65fadd6f43cee438cf6154d5a4d319e8aa666294134c879dcfc998c53665b5f0cf9aa3b0fb38c53653d454a89b29ea2a7711c4772e4aeb6c1976b727a8a94287ab84946d1f5425692a48aec64a0b3d4cc9307d91b0a59b644b8de9190659b3e2e192af1b32d27a95cfe4e73) (br 29 (k 8 20 0x1fcaf24c17cb3a8aec4895e3f92ecf1263f97667b6449d122cc9791a72a7d6c364cf34d2e4e57f1de2e314d9abdbc34d034b93b4fd2f5baae93c54889398ba4f33091aeebe678d94f49191269aeccfa78cf9f91d4d5a748c9fa46175ad8f0de67dbc48d414d52f5f29e99a3b0f12b43c67d3d6e370cf2ed6e471033652e8799c48ebe99979a79dca7a1f2e48c7f4f51127a4393b62a2b6f20b5b24c3b90ebbab86cdbc7f1222fe5664d6c4e5633d0c958ccc93087918b12451d59aeccf8b89ecb4af4fe4e73) (br 22 (k 8 18 0x26cb319a9702fc8c9f53ea2b2aec891769308d1d4ad21576a712247516244cda094154cb1ad95bb7848c6549b2b148b90e5392e1e8752c6b65f50529f5b506a2214af25ecacf14246b64b4ac2a4a0a989058c89898a6724e83150894e44895e6687ece4e62ecba4e57c8ecb50f414c94c74e29d0f21f6745edf331a6419665797627c6f33d7f13e3799f6f1b267a6633e7f6719f0f0673588e41d7cbf4b89f474a99254ce9f6714fb3c3cee25cbf43899ab77f1dcbf65c27d65919659daa65fd7c9a8cf4ce3a82d3ca8a7aada668a99f3f26a8ea0a69d9d6e25b515bd5b4f4b7ab698b64a0c5427cee43aec93ab95b0b31ecbf5095e488b356aec2b5633d17e5dccc5092d4b8ad224974697ed924c4b9062ce46cf8b9111425fabc67a7a6ccb467a573f939cca9) (br 15 (k 7 15 0x1424ba1cb31394b9a645a6c2ccd9468da3a92a5696e5e8d3629929117a508972852a2855aaf1b243e6649b344cebe678cf9f91533d33266cda7ea9d7c1b39bb7a674f43ece41499d05234464e3655b2b73d162579ac6cccc2f5424a95abb33c938b89ea2a62d6c2f22a6b24eae73) (br 8 (k 8 18 0x2bc914e54f232a489badb148495e48d274bd2d25ba754eca11cb33154362d53c1b3c48a569c89720c8d286cad92c284896aec91b3cd94151dd384b96ecf24cd910a848cebba9d44829928c867a0c5425ca74f9129c9054ed1d25b2f43d17d3a4f3312d97a762253948e2e45c6e1766ca2a77ab917338af11a58acc2f17c9b20d2e142af26d4f6f27e95a665d867c8d110d99aa224ad5f9dd9d2e43ca9a228e933a79159dd9cee4ccbf97fa765ca9a662848e48d33cb97f5f0509acad90c7f60db29989ec8c89535762cd9e48d414758b4f18a8a8912bc9767cfcb2a664ee7e4b6be69d9d6e3653d4544c5b26295b5da7a8aadc5b91c45646a092688a0a97ab92d27f2325a6cc149caca679b299c464e27648c6f20cbfadaec9c9895dcf4505814e563331122b4bf25caf9191d59b64931069188e59b3e2e73) (br 57 (k 8 24 0x133133bf97fa724648f6ea989799850aec8e5fd7c12b35b66b621a7a3fa6624688a841f6479d5d87d2cd9e5051d62d3cada7a2fd0557e668a99f3f0286c6c9c8d9b2fcd32bd6e48d4d4f897678919a65fadc9f33cee4391d4d467c8c6299e49a1e7e4771e232c795eb726a91cfc87bf935446de1714ba7f2350498ba735af825ebea7ab695c8d334761f9720a4b682a6ad2c29a633d154ccc523a9aad24ce0a69e9c2fecf4552e69cee7e4cc4154199dc488e6d7faf899a9f3522aa7c761f6727656c875d9262a65dc8d3b2628edbd1156d8a176c1adf2356d31415b24967a415418ad5c464d982933a08b727c50abd2d4fe461695da735b33cd94ce232719256a3a2deafc8d3b077508834c92a5f9235b5d858a46a4cad399e95f2ee662244957f4f5425bf162bef3230a125d623da3ab36c9261ac8315f232cd9f17) (k 8 15 0x14e43b4ea9c8d3953c48e32a9adaa492344517ad896d0488a3a91d94b4ab78b54f06c51064b85b25c8324f8b25fa754eca1f4b33158b50d53c1b3c67a7e91891a9ebb2452b4e6b62ed2b2451dd0891aec914ad1dcb8c562c82a3ba754f06d925ea0a0a8e95f43e464ac91a772d4652529a9fc7491c1531d392d505314750548ea7511a634c83c5969465050a2c924f4e414c9506a71508e4bdb74f8d3415129ca4e66d7357c9fa9a67cb48b942c9142ce94fa4c1493c3d31d3ccc968674761e9fa9e43c6e454c933cc52f459936b122a6c92667e1d2e2bd0e2b6bb31482b6515ab84da34a11224da5c835385d99e62c8cb4ce62f6f)))))))))
(br 50
(k 8 15 0x4d5414153b2063f897adadec524c64a1eb2adecf15e50a0a4d53b44505ad893d6f064eeca445394c6ded9132264d95260a64c5428576679265792d5056f0b25a4c467d0c9399ea7ad9674e543273318590f4b6662548d2f5116ca2a105505775b33c5995e50b64285766795e5bc2ca0a6315a992b4e51142531115b39424e5664566361d383ad6c4c49a3a9130b1133320aa0a22d945420aa0aeeb6679416c9053262a2bcb785d4f3243cd3165b0b3ca710ab2b145860a88a3ad915e5b86cc14752149caaf655d498a4725b0c2c98ac315c5898d6c4ff16b3a8698c2c64cccd9454679b22bcb7859318ad4efa445314e496a72d94544b67284a2298d4ede81)
(br 183
(k 8 17 0x61d5f43d692228ead488a3a679b39523b7559487992752145450b3665a42e628ec14b4a0b150ee5997e475234d61e48e9e9f8bf26c989314f53b399deae66d7341482a6b0fb391d48c4da1f0e1318aaea629b26796c48d664d907ab27e5799f7b050ad565255155891222a3d09c9556d8a424af6c9153f8bf17d2626d9e734b8bbd7ccd4bc9ac3d8759cce4b5054bc4b95e5997f5719c5997e770bfaba9e8743c2ccbf4b8eeaba1f7761caf53)
(br 190
(br 169 (br 43 (k 6 11 0x2fcb721c6292d2fd42a192d59d5cc2a938717e599514550babddc4b4bf5b8ee43b0ebbd3c91a5b2f18b0f) (k 8 16 0x20b512a38324c21ea2bb2a2c1a82cf23a286cad921298a823aa2295d6c43a62bbace3396f0b24aa0a63151634feee5de9e1677787848d2e5bcfd5fcb88aab70f57ece25aacb0b515951542c93ab9cc336be4da1e2b70f40d63b389bc397753d2f43d6761d2e42d1525eae48ca157c95cb495af30f2fd6e1112f5b92e33d0bc396556d0bb383b95e5bc2eae1f1634e6ce2389b2bd0e1dc47ab95b24ccf4b8a12d50f5b90f42cbf21e85a7ea7ddc222972de7eafe5cadabf6722a8592681d5ce62d2be5f93f67d2e97963a794f3b94f43a1e58d3f56c629670f53eee2cc4719ca7a5c77c38b35357924cd9454bb2870bab8ec33db74b897c3963b388322a77ab88e5dcce11d312850e4b56e29f772062469742cb79fa9f9718a59d5c96d9ce649)) (k 6 11 0x424cd2beab90b5467e95e2cada726caa28e92599acc8ea56536176716d6051d96abf431519face5461f3120b15))
(br 64 (br 197 (k 7 13 0x1678321ea09fc9303b8ceb3a8a62bb28298b06cf20a91b649fa7298a4e978c533e4688d6c8ea0a6ca92a0a63150af11ebe425062b72757caf91c2c21e69aec9724ca72c6b64b5396c9054ad8953523476a224e91a3b055957526291c9616247054762b61) (br 204 (k 7 19 0x12d2ca255123ad6c67ac464a9a8e91d58926539311c59f5125aa8b64ba911b28ea42a4b331a650a86496630b23b151393a9121413bb5ebfd5d6719c87adc87a8b0648c3d9164992e4189124d664dd6d8a2d5852628ea2291b156224f232cf3b2b6cbcbd836794124f054451d6c885272c50e2b3d4488ac488a5ad9276cfb29494956136539505318a8a115f050ee23906b5142b3b261753) (br 211 (k 6 11 0x2be85aceabcc52727ea699e98cb426d8a2c9093e942c919e6c93185a2b2343c8ea2a4e54229b2d57d694549dc150fb390b4cd159890543d6761) (br 218 (k 7 11 0x11d2829ca8488a72a0a3ab31396793f85939a894143e668a8a0b6515e1d9ca0ad284a733120ac284796911475153e89f2dc4725c2891124d3e8326d8a2658944496ce496a0b09525662ae93aecc099ac536496a7292c2d422735b282afa470b23a9cc566353) (br 225 (k 7 17 0x7d50cc6aca2ed123a83325d264fd575394150d314e5635b2929da869cb64445314e56a4292ac2a4b33117a1a630b23b1529221eb72cc254999692245aea8495ebb24eb627662d6d625058367923505836c94941492d05318a84fa0cb748d7361d7f5dc98a473f57e1753) (br 169 (k 8 17 0x7d5095a579238d684abace43d6e3390f5160c2b9761ec8b31228a0c97122b326eb6c524e9324a5456a5470a48cc2c3cc962ac498a4e61d9749e464c5679d98749d9797b06cf11d8791a5088ea4eb32ecaf829054451dc1b6459d432ceb35d91d44491b3b395258a43d236c9494e5234ed9f652c26ca9282925a09054bd1d6253998c545a9920df2711c758292d4170e0faa1d5d774fd4f919574c6e624ccf2bebf0b) (k 7 17 0x11d454999b2a11394b5b267aa2496668aacc5465a9ca2a8ba3a99a4f4326685a2b3114f6759e5da9aa8a6685a2a4cd152c884cb51545d274cc8ac76861a509335424cd0b4566222b7115f5b5987c8e9b28aa6633cd942d33456ce0ee93acebb42d333654224ebb24ecf42d3345662455511628ad6c849fd66730ea8a92541475508754556614f96a4e8ec148545475a192d34d2349e622668acc61e57))))))) (k 8 17 0xbda1f4f11d87a837f25b3f19e3bae2598a68190fadb065f8ff5f1031763f99e85d8cee3257ebf825a973fab65dafc5f19e48eb6bca2a7721e1e56d7b6ad035e50ba78b733d0b9fddcb4a464d52b16f6340ebe22a67a5d0b1119197e96abeb79fe5c416a2b2a7a475628a8d94748ac8f2e2628a9dc4c942830ae43922bf0feb35d92d48597c18bb2fc9b4988724caf14191a5ab726c7785d5c5951542eae5950b45503af89ca6acf0eebb56e1f6720a3256926b231b30543eb648d494d505b28c9415238a898baf2d4142f8ce3ba9e4387753d6e6793e57c8ca093e4999e57d7e1727))))))))))
(br 98
(br 144
(br 134 (k 6 13 0xc92144dd32b49924dc816053d96ab2a4a7311424698a1446474d2ae55e126492d55e22af8c3c466f41069d05235093296897122a719d92b78a755d87afa4f0b) (br 155 (k 8 16 0xb72ec19532b52f4b2aa28aa7ac92669e99aa9222aba76968bf1f4cd38ac448a46b499aa1149546ca1626ad96aa648d555cbd9195148eb22e7654f45eaaf23a0aa62c4a11a66794edbb245099269cae7607a44a7217a972d4bf54d9467b25158e955306caa2f650a748de56f0c2db48148b2aacd44cf23acd88889165154f44990a5eb2467aa69da469eaa51119a52a7688a46a108e1c2933bb29aa4ed9bac89cddc73335a14553fa08a0a449dd65311f4cd91c6425d15649512aa9c99b6988a2f03) (br 99 (k 7 14 0xd52c5174451d22a1628922ea55094f45d2f4119a0b6adcfd524454225ca717cbf1f562b52123c90b2ca4fa16a5103410f245a12b135542284a94289ca84872a5095e93f1551d27e9dc24cd88c8ca0a768e95307c352b28ec44cf4f55b9f8a6a7688caca0ab4bb223551531dab8ad2ed1d8bcb42c565564bd35676a0a4e2b5392ee2f19) (k 8 17 0x88cfc8156c7f40c5fafe0bf09d2e7314e7f7761c9195b33e7e5fadc26cb34b84ebf88e4b56e2dd7f5713f67ce6bda0648f0e13659a5cbfbb8b525aa12fd6f4f10ba0a46445155057f2712d4b95f11d4248eae648b75f8ce2fe4e490b327ebf4bb0e2852d2fd6e0bc475fcb3246bfaba4e5709b509921365fa8509324e665058a1257ababea78ad8fe97bb987438973385e90a8887396a5c4394ea12ae8b91729d57ad899a731729ca6644a1b885390a4ba2e5bc3b24476ae5450e3388757f0ebf1399d82b90f3bc38b33249b2ee2f19b7a3c23a9ca62b14457e27e91d54488829694b3d22a52a0749648a948d3b8c8aba2e5b445032f5a627e91a4464a95814c542d5))))
(br 132
(br 134 (k 6 10 0x143454b53113d48b0219299654bd508d54f6632f29ea1ab667aa25955bab8c90c2e0b2a9915b30af4cf1933d97d042b72b4e682afa5a938626b6abd0433e835150e4717) (br 106 (k 7 13 0x44448d5552519a09412a4d948d3b988429857f54d2748891c152d13a4d96644afc5db24d388833afd0f14ec914ed358d6ccaa76afab2a9a224660a29cc7919198b89160531445b36f0b15565a152b8ce54f88a8a414bd5c4b8d555da0941185815c632444d341519a4d949c931918f2969a682923295930b) (br 99 (k 7 12 0x285512a3594c45094e5f9315d893548c4d6d83595514f54b41246a9a165950ba08bf50519a8898c8cbf2ee97c644197698d050f50af442e621e55366682a892d45d1949c4189b4f8eb3f21f3126323509236cc144fd6927b31508418a6b72eca72a4b2a8646293654c48bcf5513660a14254ce52b19cbb5fc441d49f4b89f07391aaa755097e2573b284932f553277414be1eb1) (br 162 (k 8 16 0x1415552d25a972829dc3cd4925c8af2c925a87aca5b555a08bd64a8448a6254676a0a2225cd3abea712e53d5e460bb2cccf8c97f232e2a0a7b2b8ba3c30d7a2e8d248ccf6494a245312a33b50511087abc8c95c5d1e1f2aa968a54ba1e5e59244565504c9509514c5414445389729eaf232469ea5a5065717478b4aa95596a1e508bf59c6745d92324562cc9f2dec62dd7643c9755c2fcb3b197717478ec9dab2a995791a22338b2c8d2d4662e245312853a490d29699243d7a5054a61d3b246a0a7757246a0c3c95c5d1e571925eae24e4c2aab234b62229662264a944498a32bd2946794a88ad365a09944f89f5fd2b162a0c3c5e8b127d664bd115057f574b8ce14abf2ed0e4ed11284bd2ccbb21ece0974488229c8d191630f28288aca96a8497afd6e73) (br 169 (k 8 21 0x2c5364f8be5e87159a5c93aae471665d99c87942b721c4bd122ce5627ca625cb74ddf45d88eab8c93392e5b8976153133ca52dd3649d2355cb713e49a5d669d0e643ecec389714eee2cc82a6eae56ccf60cd942c6793825ce72343ca15b8443382e23aae4b90e4bd6e294532dc5ba6c4bacd3a1f0ce5b867162b72985e27c27d3a832384bc8d0f415662dcbe2d0b321ac65d887ac7675dd5713695c9c8721eb7398eca7936958bd0be5e9234149f599cd2e43cc933853ce7232850f5b924878f2648c333cbb2dd06415662f95c48cc95054a5e897598bb33c8719c9711c9b09b1cd2eb34e994cd8c361c8b4b90f4c6ce2cc9f24d0b26c4721eae8f) (br 183 (k 8 17 0x13129f1142c4f5499db36afa172b276afab319097ab897c392b0f74f27d7755d4f2325a959394b53f91c5c64a7287a0a2ce9dc44a196850ce52d9189929453af6629d17e284bf538c9338872942b4b8b38b95953d3b42c9da172b2b31914e116af2324717478b447923af93fbbb2e8788ccfece4ad23ab8bf0ae5e4ed194ad2f338598b6c9ac65da3e2e3b1234651e2c4b314a15a752e325112c4ce263235646993e58cec649432f5392496a4698a1e2f65e8b89fa1eaba928bcb49db368ba172b25642a9e9da862865a8cc8caba1f314795c247318292334cbf8897f184cf4457a4f5926517e27cb34b84bab31948c43d5c85d9d1e2ccae4bcce73) (k 6 15 0x12e9c97687af5052147121e91a0a9120a4ba5b111234b57ec2a9e95912525054c6a2c199e2f6ca99122aa92f4ed051c61ed92a228922c909357cbf2ca419772d5e8bb82992a1)))))))
(br 108
(br 80 (k 7 15 0x5442a50d9cb241453b21d1764d251925a1bc9b21592990f60e73b21d17335020cd40c8c7b1c8cd2e8a24f52d4c85127aa2ace9ba673b52d04466de56d0b6384bcb53f49ea654e6e2753746647050f64fe72504a944ad22168bce53d529415a6468cb54a492a4ed4a4ed5f54d4120d2342dab31) (br 152 (k 7 14 0x15749d3729c544a7abade9bb1c8e88894aa8ab28ed5d5f91a824766e9718ea29aa3cc642465e26f23ac857eb2998592342daa27e968eb5512d4ece4a998f2b2ecaaa6e8b888bd5544ae5ed544682354c72af6f4bd378eafc979374edaa5f57191852b1c8f3549da6737a089bd5d49555335463b0f) (br 136 (k 8 16 0x4ad1d1164c9224e92a22d525d8419229d0c56655431d066553c8c4acaca3b794f6474118e4e51d0fb2b4bcb4355666196e5398e4d88ea73455bcc74b8b331c9b2ec4badcdf1910e4888f0eac74dd524dd362250d25c9d2656e5d87b25d4e12e5b9531d3265b9f44b17c4e9cc3aae24ca6c4ea4566bf0a95c5512ccb713d54d5b91a4e99a5b855e4b2a8254ab7199c9530cd41accc713a4cadcbdb1863aa7234dc9ca829f939adc9eaa224b32dca75dc144c89b2fc8f4dc6a91e4e9ed6917e511b49712e43c8d52448a75e976c9) (br 160 (k 8 21 0x81244cbaceaba4e21e9595a25e3a51554829933b0c4914e85fa6cb31695b4e52324449d8c91ab6731d9054ecae4b5233289b5cd4f4ad0225d5759ca4cb52b47d4cb4ab2b6a3a22ca723c5e932648f491a7e8ec652f2552248c73454d2132b729d9a4bc514ed4a16e206ef052653b4bd373716e25499246a92ecb7618b72549924ce60f30520cc92fc514d93f455234889b52b544b8214818eaa448e9e9ea32b72ecad43915225815656d4f4d2132ad3989341454a059a4152310e478fe3990223ca29752b1c2e379455399191792936b6a5a5fc4b185278c88912368515dc8914298ebd112adad26926c488c2d52657e1029b2159345) (k 8 17 0x2f52e44a2ac943c8aa92b4c1445ec6ba8aa45c642259253e0b5921e64a0aac93d4351547464a1e4ce0a66d24e232453e930548c5920a8e99a719c8bd324d58cdc454c615fe3aa284bdaa52d667a5657d8693723b2343ef24750521e82d26e21538ea4f4943491d17425d49ed8c8b2770248ca4c145f92e2b4de267053250f25d3662571204b391166ad8c9b19164ee0672474ae91d324bd49e929ecdc8ed1632912baa49768288eabb0552932294c32fcbb6495d5c6b25fc968ab531a4c35ea1a5248314e530ea9b84f879069b2cb2b20a8917b1917a5d986c94088131d37232a2a6f7f23a82a5a9b903534f50d10889464c914a2660a2f4bb6494462294aaa5b1d5648ea7e99a5a9ba729ec145163b1923a82a1a4cafc825fd1917f8ca5f375155314a64cf50d488bd1666394f050354eaa71d324e351)))))
(br 100
(br 140 (k 7 16 0x9715c6727e87d9c48cd325eee58a9c5dc5c48a8212f3b48c99c5ca722e91b3d274089119e93a049225ca72c4ae21c5725d1712e9b12eb129d1e59d2739d144791649893679155d88e418735f86d2c54e22c9317acf2ec470e641afca72a839952bf152bb33ca72f91714f3f33d153489120440d4467e0467a9ab13e8a4952c2a2e9fcf40528537371625393f5346d48d5244576d5) (br 136 (k 8 18 0x9d22c618d25907445c34112bf2452e4591e498be0f68e932bf4399ebd2b656d715145f2269a23c5f21e461129d4caec48a4617c875f92649d172749fa46d56188f4b88725d9ea90a6938c321c9754a7c27432cde92604692461a54ad4479aa8ea8a25ea7ab681a6e9d23d45354b53e836a74a12d4d25dc9717d22a7152538e65a854cdc872fca73d85a94e7ba68b52a4a74b88522c9713a86ad49f448912a59e9b0399641d0c46d9b86d55585a29521646d2a5aa25ca90c51eb1) (br 156 (br 88 (k 4 6 0x24d035e47130a40a24408daa1) (br 77 (k 6 12 0x8b25cad22429cbf2a50f49a7634a44c892e48dc42926940cc2b8903510415e48949a5b410621ec975495a25d4aa1) (k 8 17 0xd349d1548d2240dc44499e4ea5b8129e5fd04a9a6f51186355534de9e4489ba5b815c551c2885a85715042757aa4d4447986715f8a1293519e84f522225438112349ea653517869ab710bf8aa67412de4f6a69bd445a4cc4b8ce93d4c8109120702a894aa0cdc50902a0b545c5a197ab2a9a9a8ba830d00ddc44942644434e3710b8a3edea9a6f510914b8f60c4bd4354aa1bbee48a912c0aa2123b8b22911228124685aca99a8448e6ea9d46efa30459765493abf0da4114c5399452a2486a6ead4ad422b4894ad0218695a747120537a890d515372aabf4ae8243082409422253f0ce7b454cf25d2227cad4547b33c972a8cf49d1725cbe24f054ed1733cd2276a0a2e69474d52850e4547b25d866f))) (k 8 19 0x2171d45527434635273d1266197e54a6c852a68a8874ec9167a7a9388ad3496df505474c2474e381045976616649152a7ea692d4f50553702a12da5b64a52a2a48a3a247154f55ba99995253d4551d6a81ea671d4be6e25ac8aaa92aa5ad10abda295f33c5299e9ec5d0b16d96a8b2386d0419f0d495454f4d597955b293daf856e4eabcbea64f69a8ba762a66acb5154960a54c9e8f68ab548aa4b4522a33d1748eee4dc3683710691f48ea0b81409254f56521d4d4ed422956d514851a48aa6e9ececbbaae9d90b2319f0b47683690cf96a1a8ea2a43515475274890d2e64c9525d97a56a9e81246e2524bd20491277535149db553722e9e92f45e5a9ba470da0d642f3712f68a4eea69b855e5aa1d4d3f4dd1559533169a28bd33d89969719ecbc33e5aa1a7e95a5f1d23a9794ebba6f3b28a9bc5e9351))))
(br 140
(br 106 (k 6 11 0x1815147d3029c8f29e8c3414c4698f24dac469c4444b523da462f4591d5714ad0f34b021fcc722e62a11362629b41a1e4c441508f22b33148cd243ca15e4795949fccd86a9) (br 99 (k 7 14 0xb2a7b3ba0867d062e2833b4c64699131293414cd342a67649a070524e98882408a943af51d0a714e9f2eea25067a25eca4f56554c44204c0d45794f682505811a6ca17e7321d4515159487919a4cd4c622263410d37727d658283328ac0d944c72ac0a232f24e24f23b29a57aa10b59d95d50a068893b48c4dc4717e7691a225963ba122266a3aa2ce422c933c96a5f9a4b739849ad4bf116499e4fab1) (br 155 (br 84 (k 5 10 0x1492f4794b422e2258a82508d222ccf48d944149788942a095d58cf4ac93f1e6828ba3b33) (k 8 19 0x9da46732bb65414a4e848ba5f811943e93648b0293a0496cc449a929dd04398f61e50f67a4ebd2c65d86d33d31348b72eca23a8652c695d248f25532122b329d7a20c7d28a62cbb5d48ba89396786d2ed27998b52f6de911329b4085b9cc9b0b72ec95288d23aa44bd44c4414e4593ed343c819e46f22281afcb7488d2445036689b2623ea8aaca3ba10951b4bd88a5a8ea473917e692b22c86236abab739825cda87e6495a728ea1f850dabf2f4b516859a5c9f2669b24cbf2dc4b9664a8d23e9264f95c76116bf1e4312075d09767af51e2a2596668a99e911f49b12e8aa2d2740ac4a285fc8cd2c0a6253475222bd48951668b1ad3836fc934d84aa9236c448129ab1414bdb79455a52317b919a4b4e045e8eac0a2291b288bcfca1aa2aecc666a1)) (k 8 14 0x28458a0a8eaca17a2f2669692eee9712f5f0854b99c244a157eee42962a715953441c75059fd9c8ea9ab3c3c4752d1e5525990a20696b3c9316696a5d62508974d9771716267ad245d31a6917ac8a699e93a7e59d5b9d8ae32c5e825055915b5be2eafa4f655ccafcee4626293a93552676324f3922e47aee220814b9a65f8e6b12a63b4520a29c9f26e225dc9b4c85c522669369729d62505234c43491e2b8ca25cbb34d0227d131147456d5188aca2068268d7aa105fcfd5f43d6ec391db394e938c3a5ca747ac68b7d))))
(br 136 (br 84 (k 7 14 0x323652573d4cc4acfa438594c4874dcb5412e6a7a564dd1721cc39ea624498e22c9d4b52f231875a55f5548623cd5459311a4bb4e93322c9d9b84dcc4c32aa5dd146996a8449d234b6ca2725dcb44dcc79fa732327e9da46afcc67a3555324e9bad89697737274989129f966d599c149c88b284872f53a276a6478a122e6e21650a1d8ebf2b625ede859654cd3d9b93117d1d19e6927e33b358eb5) (br 88 (k 7 14 0x2252b26c91da55f1023393f6f467544e6619375509b44933410e61cd321ce564dcb496a3a4e491477324af82d6859272672451dc2955228489641ea249930d7abf0b4a5b859b8623684491737264c35e889409391a4896ab4c0b24f8eb392643aa0732d68734a92b224755ea840fe4993e6792e9531ce618902b5) (br 80 (k 8 18 0x98cac91a629f2ec4ee62a299a489aa5e8bd2743d1b425d022fa7e368ea6a9549ed1491334b20f42fa7e5509731e5699a7b31514b6a62a2b0c91334725a53f4f44acc50d34ce40d434e85bd5156d3344f977773dad2a687b514a21375b2573317e624c48317a9127d2f490e627b31514a23d873194832f8d25f90d2048f618a7669369920a8684e505a4916911d57e20d0d31d6a0ea731a5762ef5a12b5fd2448a8bc16b4bb2c82a8bb4eadc34ad502369395254510456d339ccc4a4b129ca457a89) (br 68 (k 7 13 0x63914419a647c2c7b0f68716a5520a1ed6a5f1a49f0954356a829a65993e9b292409f44fc67414d359976414b334c831953a29a82adc9734d3625d3e25c31254b1a929c9a70d06234828a0a9badd3686a756a91) (k 8 15 0xb520cbf34cbd35499a7698c1427d2e698d32757a6a8d545d2349e0a5917e1cc952629199e9d4356a829a45d94e6a8ea17e95acd7a166a7c15411c865349052550d1d56b390ca2ccde1950a2dc9f29d8e434b31672d1554ad673725aa7122bd4b93609b2292721d2a732c6baaa2afa4696c349892e2f936c710659a756a1494e91e63cf44e52e5e904539665e9942cce66391e9b828539773727a95a748f2f5a617b451234c4b3959519c9165dc349187d4b9669d1664da3c4db1d7e990b548c4dc14920a632b4d23293052c8a72dcb534841d3c4b9669bac848ad50520c53d22438fa6512e9ba925a9a72b26d3281))))) (k 7 17 0x10365cafddd6707f4b88e49d5c6749c5727e87896dbeae23ace3394e8f2d240cbd448fe3c95243d32124792a499258992a91d43cbe2d50f3490f3e90366b1c698d35065e544d34b6474515953523a88bd40e2a99cdc5ea5a9d92d134bd6992d4fcd322c9b50952d5)))))))
(br 95
(br 108
(br 155
(br 77 (k 5 10 0x13526b591355670625d154c54fa754d414bd1d09ca85439f89359a2b05) (br 62 (k 6 11 0xb1324d51559fc15530a8d667a868c92c4d58cc8c5992e91cbcc2862549232cc974a89d3261a3252b8cc448caaaa4a231d45531) (k 8 19 0x4b9835bcbb91966c2d151547412e5724d335ecc44984a9e49d19d66458930b69729c8b9f8a72ee464d5056cd1d8a825ede99af46a9629998a4427526298a12d9165d8972ccb797723163151623acc4e62d262918b18a8bd599234548c92a50acc3c8b697488dc4189d4994e5d91617a64ab4bb11e38ac48c84943d7ab3056a10ae99adce641088af5050e7172b98321891355765392c4650d36a62918ad464a12888f20d664484654150c8d151235ecc4e65512a1073f154792b876869aa26286ab4bb262b12cca104359c5d053997c4495aa1891d453944569868b7a6653af5a7266626923a4751922e972ced21426f69d5f2229ea67179f8972cc8b1424493248916bb0ae599776f1165da9e4623291504b18a95125e91dbca74cc56d7da728288a6a58a6662af)))
(br 71 (k 8 16 0x1539fade3f95dbf57d5b24a9690542d419995350535a18b322499a5c4b8de9e12e8aac698cd5534761e9f884a5ca7c3cae42d3350c85a673f1335052eadc3ccf7702da06bdb565724e7e2247b456ee4450b06330e160d9264470f3fd387b2269e4553156d4f87a1c21c9b1f67e87b1c95a6234ea9cc45da67258e897495334751582d5c42d2e9990b4cc9987395a26b625d5b368999065155795d6cf62665fe56506af45162888ea82d84d543566514d524c1b0bdab56cb18ea56a3b3342e7f17) (br 134 (k 7 14 0x21e9aa72a4c550b45c5ea6aafa2eb32e24f535acc8c59a2e1235991d844b96691a84132a11427b5a4b39a89aa4aa1a5b232cd7b5115191923ac9aa85856a575f27b2743e6b310c9256a8a26d224f551772d598b7acb455452b1324e9933d918bb4e66311) (br 106 (k 8 17 0x995742445894e7b15e6192323226aa226862b6c6a7b2745d66951615c4612c5334be7a25699cf6228aa128e9f4b8ac223a89a0d2412a4ec45234765a1d4870d29d0b114a644a8951d5323db4891a089d2f48726438a44488e2999d6aa2884a9d44aaf4a0a7491144b2254bd244ca5543490e4d9325d9451242c3d2242572f4e9325116f692aab4c451d2be4cc8d0f194fb310a74d90a498af26ca71233aa0a4e62eb34a912468b32dca75e89b2c485225931925a9aa7a8c93fa491928ad243c7559882d255d449394664654d0b1235f21c9915557e16919d662a1) (br 99 (k 7 13 0x171145512859214f23455622860a8e91d989f4145111c5524c8595c5611c55a444999889d4c4fa42c8d50a1c8ba2a498714b875262972347d569051fc8725c894c542731924a9264c88726552224974c5429b) (br 78 (k 8 19 0xa1a54ad1f43aa7ea1143a10fa489395093fa09b5850ad1f52ea084b9d48d50a23692de0eaa11f5114bd6c4aa4a56942351421c4ad1f5110ea3889a2e8caa14b90c5254225d495687d5164a51035164a256d69c08fab092238a2250a248883a96236d552a222a0cf512164351f55a2bc8750c7d9283aa0a1b51a7309645b0d432315a9295557d3d4942aab2a2a124d9233548c48c5d622e8ada08752de0a55549494898e89509657c957a1f4894c833a4e49a7a952251d88acc9a927de9252896357d5b635514ceaa4d49a94493abe97a7b55a989ad6c88a4c25f7d5e93288a6b0b474a7d38afa4687cd48ee157517b252a299aa64b94eabd57322a6c6a3aa8a7b5561575c5897af541273114d68a4d4695044a8e244af511b0887a7eaf88ee656d2f6ee9721e872b288a3b5729edf31) (br 43 (k 6 9 0x10521d0f53c56966a7b2f773065eadc848ad496825ea2298888a0b570ea319155ecbc5095acba6697adcabad24953d91c5ce745) (br 176 (k 7 14 0x5994298cd5414450526a5ea825066288895a66b724682d5c3248925d695096717059e255557c9ce624cbb4cd6f53d2724a4147550a62889943e2dd5745d2720a5ea62889945a162b355458cc4a11d8a12c5114c49345) (k 8 18 0x9aa850924b4112b112222b66b310bda1e9753c67bb8a12bd0e4c4b33063fa5c87ab93952531126af19c794b64e284489fd6e4c4b356c97a5c67142870fe4be66b708948d4225ca124567170bb509364993196c9e8a14298e5d2f2468aa63572f259c5c5e95a96c9caf93d4c46721d4fbb89721eae525114c52d9387f5bd4f6a2cd3154c3e95a5990550a62436ac64a3a87e5c8baa62f1114152e3b90e8ba4c414ee238b38b8ce43aef4e1dc4719c8725c98d5cb72f2aa895599122ab5b4bb0a25ed212aa191a2a4466345cc92f56d234ad27131ab9315264e285835bd4f167315a9296d5092757e620cb5523292acc58a6aa150c2f541444cb312928ca4a988b4928b3569352554249e623b14256a32a4a6249a2df49ca22989452cc426be24f4e975dc4b99c50a1ce76f)))))))))
(br 94 (k 8 24 0xea48a5f194c50f4749ca3b111428691ec910d56d319c89bd26563aa3a2848964a744d5666195e2b43997caf245262b28c9ccc33f89b9aa97c654d0a18cc444de3b31998894648ca44c312397122932628e8d261a1e48ccef25546388f3566661c6706137514c797ad6afaa65169ac4ab28e9599aa6731050d56a3112ee9793711ec7a8c66de28a63a6719232ad1238ca86ca4bd575053345d352a321155466a311ad92584ac44349d4dca599a12a7061cacad24542274c75892b1d4832a51d0755096248c998691e4ea4486abcbba4ec388847ab50d284916482ca244491e832444793a48a8525326130b047ab45295e48a430d2432514f196484a95a4493254d554cd0b9ccc52525e61c656315) (br 90 (k 5 8 0xaac2ca74ac3b93a1d50f508fa28512b10fa869621d48594e99a45431105958a42a4a2243d4319) (br 100 (br 138 (k 5 9 0x20b490b2a488ec85412c51ead0af91a5f1925f25216a485d8c3890dd5509d1baaa91a0a430d) (br 133 (k 7 16 0x44b1614c6f50a8644541212a0c5cca285252b4971d84ea84ad4949229d2f45caf4524e9fa2e25d23494a52aa36a253a2ee3b94e9d13b4f2bd856f1492764e2b92f530933e92f45d4a25c894db1c14e7b48ca550a924e46d44b549997b4ce9e9f856a94972262e15b3f63a3c1d4d51f857943696152e5684cc85416154a5153d48559506470d) (br 153 (k 7 13 0x1191115052fa490547511c29194753936a42891aa47a6e7b0a70fb176143eddd3a45c4eddd1e57d779ba5c9293756937508d5274ad4975ea52c2242a1aaa924852f515134d14da4a5e0a58bd3682908a0d36230d) (k 8 19 0x11150488942972826d03b984faa503f459524891128525b98388c6a54952e274d58295aa70da8682852e86a762290a327528288a0a6a856cbd23505114ea242bd2e1f54a25d052b48358d4e9314a4492e3d8ad25c9d1243e94ac73544b92221896618a6398de3d8894955e57c183f5c4528be448732252f1727b4d498c73554e30c88a84892a26ac64adb7888cf5b969d952837123297a227527b4d29a3fb28a2d55612a6b0a8b2546414e49a848be7555b98c75149d1f83a90aa1464894b9864d55b3dadac4235165391e484da3d912528a50a2c453944a0b5ba49174164a2465541447a0b5b8ca1a29cc70a14357391886e2512528a4b98fc9183ec8e2244a4a8cc167abb)))) (k 7 13 0xa74cc750c729e16a0cac931421d449a5a691f4a115e4d922990a197a468ece4499428998ac42bd7648d4e5948ecb503588f229d1a449312c52a24698ac50f4ad43190894e93d46444abf31588751554b50e4aebf0b25648a9c255213aa2eb12569cccd43112628c9222f33122289858951347d225654656309)))))
(br 89 (br 108 (br 75 (k 7 14 0x952044b6a68690c98ab241a3a790654a8ee44a1a9d2a6465653aa728e85156abc474f29693a4b08625465414833c91d5797c8ca1e41c243c91e3990286a4488a1a123414750d4450221a8114531444915e88f20562cd09ba32794b49d39a1208699cdc338f273424814359ab717a889554ad1d4e68a4b450a06a61c487906951f4a148d3a23333232571fd1e48c91c3e1ac3) (br 80 (k 7 13 0x4154a37cdc2bac441a050d13249c57c5c2b8ba829dce620aa51d46f2643eac66e4149922eb114a3690b4140a1abb2dc95a0a879061fc83214791f49ca949b5bb543b89d48e724187726c2b4cc8348e5648a1ec3) (br 130 (k 6 12 0x13312d22b55b0b2e55512a79369513a6a84e9764ca45513e8de2452a38cf430d2a4d92211e39a459a2048f5bc5db548354c6493afa206c325) (k 8 19 0x5295a54a247d14a888e65ea1a40a4430cd586a624494156a64a9a82618c38b86f334bd3566eaba543e91d399aa61a748eac22b51d9b84aaf502224b126c93475aa061c5d7a6ad044a912539221d553110755495b1d41c6493aae9b96e4dcd515a6acd497ae31d263234ecf227b2f4ec58cd51d968792b43787e3f91e33a568253c6acbd3b8c81bd9e5ea744edbc52d849792a8ccdcd523c6ac3452354354f296cd48cd04a7a6f1d0ef234ec660df53135474e7371524c8f2d523c9a9aa91c347a24eaba6e951133112b3d494711371926b0d2396f4dd0d0fa86a32d50ad4eade9ba3247902869aa79288478de7706f3b88e33cdc97a47272d8ad264a90a2389363ea7435682b091d50662793292753c1be4e6a9dcb712b37040d04c3938d55bc8c8cc75070f)))) (br 106 (k 7 13 0xee7324ca544c2521444a907d24ca7226320af8ca9d2b43d424e82bd4e4ea84bb88ccc1a7194c43363298a850f99ac4465392a54e4c9125d93a0faa72ec898889da5a8890ad30fe6690a4ea85633d13749ca710a4997ab18ca1b15) (k 8 18 0x23293232a2b3c5d87323d4534d9ebd1264894e17a48a259e9ec24225765399e13723d275d9ccc32463221b17122cf29e12990914492a224c3246129d08ca1ecd498c34e8772445f07749d3739c652102b8ee738b94f095da7aa10a14b50f414d310f4151248b3d3d84a9447882c45219991943d9ea908caed3d2754254ab4166321d5154492a1e50f478a125c49e3288a7345055119b789a449e52d1fd2e8f242216322a29551672466ca4c51199a2b3712e50a1f53398992453a28b1933e12143611434554c574549d6182870f3734c4997a50cc4a944448ea709092a8a8f1c57a429269b94223b4588c659ab102059e9128467b362212253a84cd5bc998c88154d52b5))) (br 144 (k 5 10 0x48c4dd9e5962a524ada47572aa91d3d278590ba0b24910a11275792650c2d92cd) (k 8 22 0x4bcb42b2993882eeb27146c8c33cbb9ac3c6111a96915334b74b4d361244c09224b8da66a841c461244a2aa361918a2d447196a1ebd27a8a9354cd532bf0bb09332756542d154086d224498938a84a1a53a4913a792ca48e2b692668baae2d88b1869d4989d595334f65a33d834b55b4ce0624ca75e984b2a66c6a7a8a8611a53a4493345762cc9574b4f227acf11315b48444ead23c93612696b3c9914f5f45cbd3088433e2a9e92617aa733c933086d48d3a24caf448c44f51748d9e17b2f54cb4a5eaacdd2548e2a858934f517aba5a6844f11269999c485a6617b2f48e2a81a0852a470b4cd425a52d2b2a9a6b6113a8592f42e2b4119e5eae285a2e810c69d4898593a9ead2a19c88ad6539272ac8be369128ba4761246a16cb249194224ea2c8d7a4d61e2f65b31)))))))
(br 133
(br 134
(br 104 (k 7 13 0x14353892d1d7f2312334eae5bb5f2b14f4d14e48cd395d6ccf16a509a64d5774bc5f96a21a6b472dd5f3116a5f8a0ad52d98a6c44a2a565110a331454456ab695f87d33d5f2ab15245922fd4f56cc9a593d1ab3196887244488fa57afc5e99288b2e472715a4ac50a9ccb91844af42457a691d5594d5115a9a6cd) (br 108 (k 7 14 0x25cad0a156b24262ad95c8c469426398a2848d5688b99e4992e4d93e8d1112455e9d284c52b592cb16ea58a12dc91a752d9393651d274b449a4498a46a14455e0c248ab2971432312d579365b9433145586bf) (k 8 18 0xad2d55124a6295ab8cc4b4aaaa596b272bc2b4cba097acd1495f9869399ad508153a564d84ce437724294c8d7e17eb699653d048109b29c5eb06afa2ebf1369a95ecb17aafa2ea1a0a94a0936910cba0d645292349a289b54cbf53d2b4bca7ccd4b0ad53afea795f658a54557f492b65a69e659234557f292fe4dad22b4cbad99f399396151559484a3a4e959276587f22caf5fda45f9365699693a9e53cad90ddc26d2b5296a1d497658cb2f8a532cda31caf34d5b5b1365fa5665c54a7a4e65a5251d2932cc7a0c8d8655c4b99e9b0a7d060640d439094138a9ca09432b66b249893148a463c91212b4e662912bc57942c35e94f49cc3648bf56c45ac74f4ac5fa5664c9c7317e96a8264a6c91a562d4bfa799293b0c69936cd62848d4148986bd3349392e61b259711)))
(br 104
(br 146 (k 8 12 0xaf8deb9a8ecb2468acac2855e848af53853e4c754d9235a5159588ea1251d2755d5ecb26cada2b2ba98af17a58993092471dbea042b4a715ba38ee53d3d5745d5e2a67b17c4091a6d162892e240a6a58cc4cf84857c8ccf8ea3c2471d23b3123aaca6b0943931127475924191acf45536554d3285310bf26e8eafaae93d4c49d925a9a78b578cf1475897b310a72fcaf5eab258993090d9424739194798c76fa9d) (br 158 (k 6 10 0x84cac2ce53c454115284ac49998a7413258d1c87996771376729e6259e9e8f088a5a82a6caa942968bf2ee0a5aabc2a542414b557a4662d5) (br 161 (k 6 15 0xa89b2a4a831d0a7919130933491a9e103055052d10f2317e2716a37a385fa4747cb85f90691d1cae17e5a88b91d1cce2465f9975f4bcee48d1533d4e4b46a96aa9c74afc56cf31) (br 164 (k 6 10 0x4553a6aa7f2722b1d17e69a7f09109888cf8e94f1365a57f4765ca7ab7772dede17e69d1c5ce8f2b57d4b0bd2457f27a985fd5493d2c41a852d1335fab6a7c15ab31) (br 167 (k 7 13 0x7d33509242a0a6b5b28269d349992169cfc3663aa6a5ea0a6a8891d4452f4d61266c8cb9a466990f414d30b16593669d4c659376f408cb26c5f93623d1c959976724648d5ba9c9c57a4e849224da9d3a32c4a906819968705fa3e5c4a90647196771963bd9c91a0a69a9d1e2fc56d7f0f13648ad5050a75f9065aa4c48936a10a756d7e3296a82abdab31) (k 8 15 0x17a6cd1d115354159d1513a909ab3f45c5855548646b4a6a486a29791d3551229cb745e721628d284a3b24bf9fc243569a53535ad8d59f90f8ac9c84a3a32c9ba9b3433eb196e93d4d0613e834e882a04564592256a9d4d857d1c9b1dd1e21e4196b4709f51e1e5096a43d9c919dc57d23a990f4ec9d9608b5790e951dc24e8e3bb2d6720c19641ace8788a828e92747455424af5e83652a9b49c77424289f5624ca757e4152b34ca126a9392b59e3a849224d9329d2124895e8f5392d414ad90650a9d0f14e2451d4257a4cd5348d5b5793388a5a17c31a66af26ee64cd73b3afc5a8835f896d1e4687cadab31))))))
(br 95 (k 7 13 0xa2aa74123b290a161a3ad9139b098ea28a1a46a194ae30911d94a1263ac521142aa92a42521928a1143256c95a31c89494ad5896a246a10a14eac2276a625c8928517478a745e53252524eab592cb28a2b91ec5a52a994548458a530949d8a5acf4828bdb88a4a06a99492926d415651d6ca4212e54a3cc7589112a4b124493a526395a4752992b642c4894e98eb565cc4d5) (br 101 (br 152 (k 7 13 0x12743d235c53521f29484b3a4ea382857b0996a462f4a91dd27246c787cac90ab46393a14e61af54237ac448a4231d52b50c749d47a0a46514c749e1e4a487c252192b3414b2b14b41508c74a5279195f33d291064b8eeb798e93cae1ed9) (br 158 (k 6 14 0x15ea15468a61a4ec9091ca68a93cad2124e43d552d34107b4fe52a2aa6c995c2484c44257291429d64ac4b510f4865288a12cd) (br 161 (k 7 14 0x9ad854953428ac555549226d256a7e8ab24cdb6661d6f31d4754d4621f8628eaf21f27230c5326125268b2d192b528258a4653c50907232fb054b5b254d514a45094a4b537452831d28ac3648abca55361cc71137759d4f84a4325) (br 164 (k 6 14 0x2bcad0815055e61b24a0aa4a2a843252d416c2b891da0942c52d4bd4a52121f0914530d632531d27e8ac9d92909272bd1d888afa52c923b2d43db20bd45d3550d055517b0f2829aae28eb66132b) (br 146 (k 8 15 0x186815c46194aa118645ccf8ea4e22b1757ccf5c4c4a5a5090abda2aa741135a0d64a0d445894211740b0ca0c9ccdb082c6c28ab0d1d47850c9c82a46cda990547527638b0a82a8b24a0a5a30a5ca0a868ad90c32b74f87a6653c6496223d52acd5c66a9cc7919454ad354e62f29127336a6be91e63c84a2864ac571545292a30f1634f9195543d4f2aeb397187d1656938bd2c450b244ae474596858c8d2743e6b09) (k 8 18 0xd92c4b52f4065b28a75292b09555275e92729d5e325291929d61897122bd5491729cc7588aad154f49cb0c248b98f296c941214954d54528b5543d9a5aa845568214ac99c8b6c8e522d4c990ab4a290920571534b14452128a9393f53d2745e1242529487521456d4b517ce9634b6f3415554230c518a36190e9729e9f9863bac6aba0d4791861d3c294a32f52e2b94e8bc245ea528bc75276494f18f27514a0aaeaaa9e56d239cc261e3249d4a56ac5)))))) (k 8 15 0x4e9a6a521cbbaaea3a470919258b0c58a4243d05324b525ed2506626790521e8296b292832124ec915382ae2ac99294c2467a2e40e52b1ada6c55c270dc6721d179491751cae3252da29232d4a1325094e98e212c925305186a2cb52347d0c9196250894a84b184a42295292749b204a7a82a1a46a3c7452c9d92a710947512212894b4d33685e96294c2450562cd4752e14258c3d2d162d328258b2521529294e4a2b645e952d08b1b88a54a6c3091b2cd1b31d919213662b2b)))))
(br 129
(br 134 (k 8 21 0x94a22bf17e50af44897aad2d42f65e88b445e93627c99e249790f46536d994899ce5631399ba5e99a4622c5056d0448cb55397ebd445a2243234d44be9e3684ba9ceaa6853d3e4629d1249ccc97a6b1512368996cf4a5926aabc5092112153c8d921154cccf53e82c928551143319a94304d9031564592a8922509b33756d2333c91a3250903319483665ebd24741445a248c50ca4b893133d23b1c458a0ad28d19314ea40b649bc4596cd00af8aafc91a0942a4d152912f5c62a92a6691a5250a42cd64a62a509b62929097455932f25eaa992a6c444cc7f4b90e5bc8d7ead894a8a8aa66c9464d944596c3) (br 140 (br 95 (k 7 13 0x19248ac49ca47154a4a7252a09110d95066f231626ca8329488889a2b11a4fa43939554ad57cc43141aad2364972932e7e2de5391b3fa1965a796753d178785aece6588da1a9f3f4c6665953391c74629b225d5f43d334c465afe5ba7f239492943d4f2b83f9b29748d1e364936a93343e2ac3) (br 104 (k 8 16 0x276a1a7ea719a6ca2acb12215a3da9d9a6595247452c8553946cd629622c4cb4d88526cb124d5e8f082a2ea7d15365159673050e77454d8678c94e563455784b8a2368f6a6a47458ea044790647531246b113157b3d15658cf20ece33416a969123a98a86b7a6c50c974ddfc4d99b7309b21e3acb53aac3da824145891aa08b1535052368eb194148a1e455933b4d93b41541222a0a0ca091a3da448a98b0f162ad668a0a7688a7aa711e9314e91a828b94f9c87d64ac55f3707512e3f8fac9589266284d91eb113647c555e3152328691cce3ad5) (br 98 (k 8 16 0x14f2251529b6528a0e69129d159b94743d3f9491eb10c99b92a195525bb544494e8aa7e9f14e659112646fc48f62c6a70de8f32d6232ca7cd865514cbbb947142a3e24aca9a88e6c31e0b7728ea6a527b11e9ba8a0963fa0652b14d827cef37129588f64fa6c8332ce627d77136b13ecc451c7731d364889128a63d3d730b751e5263a6d4e20c7719ea726229e7e9ba18489b28115c8f317291ccc765c7488831c8f4ca23370a13699ea714e88b2c31e0aaca234f4f853a9e9f2b882d1c639525b94f63554223631ce6e9f53cf631c7351499bb89da9d4f32c9489a92a223ba9e4a5967314ec70a93ca4250a3d622a46cc4465ac63acd252ac869cee8e192978b84ba3c6b15c77a7833a223ba2e811cc58a3c8b89712f7fa3ca596c3) (k 7 15 0x1452455a58c742055294b0c31d5248891a62ab30cad6c8ad244535316caaca15382b4f246956752858521487a3b255881627920cb2a4ca5058ab342ad628aad43392e454a76690e4a49121e3a22eb161af4234ada294514eab4a63a4a4b145586c9)))) (br 104 (br 155 (k 7 13 0x283454bd0515a64cec828b14155a87b343a9234195a2b64292a1e20e2220a58c552d5349ca1e6ca67114948296297c85362aa99c4449c154d3e933535590b132e4682a5a8ad1c90a5ea3a2b392b55e246c4a76bd53491d05051535054782c5482c852331) (k 8 17 0x14f4bcad99f17414143a0c55373b139998a2b6533438c53649fccd854dc74a8a66a29562c62acd0b19dab2a993ba0a9aa3a0a54d4521ea3a74871626795e69a3c5493683a7843a5e32b6e66c7434ccf151b299c44334912bd412c51e1a6af26c914ea8b4f0af2c51e4568a4ed6d4e27ea7a9669a5b1d5354108ea933f8ac1482c3c53d224395f2314554e2aa8a9f2f5f8abc752145511504abc8ca0a5a16b1d23a3c96ab19192382a428ad1c266ab55d4741536669230f0bfaacbf2d58b54e3a929418acfd9617e544a4dbcd9558abc584e68eabb0aa65052d34d3a4cd6f40c744752fa0ad215323ed2a4d1d3f82c549da962ef054ed2da3a9e97c86873120a48d2d4145a60b1513b4bd3666c4521989ab3d)) (k 8 16 0x5890f20d432910f2c458ab55566891a949b4a66215266aaca0ab4b18e9052530f61b6443d62b5484669865696290af49192922f4154c528faaac8e8a364ac8ff2922eb145586102948622b4bd30d4450e52b12a250e53418eb2426f0543cb54d93144a7a262cd4ed1d30ec23888ec8c5ec3c474c3a8ac3056c85296e61c1494986a92f54214ed32d52345c4de530f2531d23a6196a96ce56226e99aca9d9870545d2f564bd1379da5eb1908b111726f214dcec50e5228729a8ac31d13f45d9626e9ec364b1430c28b0f94a3a4a52d9cac58a0c329652c550a422c461a3b2945430e528ea429bb15922625898b1d1424a8a162b0db2bf))))
(br 139
(br 134
(br 132 (k 8 23 0x508ef2b4b45f0e391d7f2dabf9dc6b95c8c146a8a8b6312c9731db349c648a541b0c53958be35d6c4aeb6192c32976350e468f5dcb18a122491296b6a195e2244d17e524d49521e9923296a1ebd2dcbb6c84c95ebb12a44932d96a85ec646525d0f4a47534c49a5a69a9491a3287b0d8a364c566acc064a1ea1ada94b725a69acd8a9b10618abd2048d355660af296d93168b6518b2d4e46c97735324d595936d11b26282a2a191966c5354c912362ca4bbb6852b153d306d913a4d956a694b472ec598a8a82c53254a9341891aeec5354d94f52a3656953692bf129649a266849a94296569ca84286a2d6d4152aee252a2a96465eb258a1353acac9592281325b2cb087a828c956468af1f4a536576aad6d66b395548d96cf) (br 102 (k 6 15 0x4e50f24566509296595ad90c58c9424da6409bb193315a0ae2506ca4e5279aa7aac84cc8d0f285196c84cd058ad1091599a22d4d32858a5dd699c9634e52667c444dd451269b4ae826c942c9) (br 97 (k 7 13 0x1290832d5669192e2c72325d2750b147f0f6bb12325cd3256bf272a16293949c59937635a9235dc445d8bf2ce22d5292455369593d18b4749ca2ccc93ca422d4a4ba4ca0c559613a50a5aa5252af15f155f82bccb516831556b2448d1525e5648c7b15e50a5d155f82165648a8458d7f0f0a1488fa2770250eda8325c5ea6a88d1487d656625a8c92aaf2fc48e6a94a8488acd96d9) (k 8 16 0x509aa3dafc62d6c46a2a3db2c8acac2f532246c52d622234a1a576319c46a75b2133194e5a24bd926aa445f99627b7f56d4391a2a679a491a56ad87b33d9634566730c95f95a5a9a212abf6a8d92d5667d1235f86f48d5f2fd2b598ad2d4d165899444a093988b4468a32ad139464cf6888cb44816ca22bd1374bda22b542958a0a2337495495f92333d1550596c9a293750c659675b1236597f27acabc505928ca22444a6a6a88b44d50af67a2ac993a6ca197e46a5e6aab29492f196509151b897cb557b79a74125e50d268aa5))))
(br 140
(br 104
(br 106 (k 6 10 0x324958a350e8aaf24659c9cc528e99c742fce691946a196662c244a895c8d4d50cb384a4e43a3abb) (br 155 (k 7 13 0x9727ab324ca8a5acf28e95a5a32499d1cb5a87392672ba29451b2b34fec6516b2af14352db2a6a7e5d8c19374b5e543679452ef435054b28a96a96cf4fe661a6a1d368f1d2b65654d475454ed11588415662f8db7756d695349c9973f48db21468f1958acd) (br 85 (k 7 13 0x15a33acc9712ab78cb50e7e2fd43918934cc6597b4359c8f4b8912a4a12b566d917e95923ad9666c93f48c4da5cada4a65ace8a364324adad8adb689a65d14b5cc891b2d670cd91cad1d2aaa2ab665acedeb11b265a8650cb34d89126e4e848cb57b3c425279199ebb) (k 8 16 0x24aada86b328e999b32b19ecb1365789cacccb4ad9a26695ace3a4fc95a0b0914da199695c74cd0975897649abe8a2bc95b344cd2b20d671d12548eb65a54d48e5745da8bf4249da4424d6665b34519664999e9b246afd38af18a499b2cd1671d2b665b2eb394920d25a194d3251d95d173231457cf48eb64bb33f1619a84a3ac5286d92eccfbea3c59d666589b3351d95891acebf0cf366b6b32b69db2c48ea2a391d6ca672ba28a2d6d6348c5dcaf1636484a3abb33efa7315e26695ace3a123adacd7f273432a2a39b29998b2b1b2cba28c52dc679b2af1771d426fa81))))
(br 95 (k 8 16 0x1325a94249b1c732ac99b541cc8b326526c9330f2d932556911b29489516246a82c9192ada28d94452706b1668ab124b295e96a25495a8ab132459aedaa28ab119292ca4bb2d6b2af1925a92631d8a9b0b2a45621c44fcb3a8a8248ab4a0aa43e95eb16c96a2ccb72a448936b162857936b16a899cfc25d35931d0d3879226485792a23d22bd2c4c920aa16c897b64c9498d50896aac4a932576514c99e8b35f44ac8c4db5491b1d8b090a125b6360488d651d628993f962648b358d6d49db224c992bcad23a94ac42bca1146c684b64c9478a0a22c52c4d9324628ec428b36295a3f9261f4c5284b36c9928fa28244591f68ab1145589fc36543292b4b525256b243da4ce624ea13244a95e2554949d425bb65aac3) (br 89 (k 7 16 0xb7a4a9ba8a99ac492ca4224a14159a4152a56b64b523a61a129499ebd1629f8831e4a09630f32e52a289b996912a416f3732d22b13563a3542066e479ab3b5654547536444a93641f51d4a52e2656a06793a4c6b41a044b83ca44979495c1d5224c9940fb616c879589328f1524e52e87d14548794cb558612b56ccb26ede5befa8f0915ed843e936d58491126f050cb9ba8a94ac59ac5) (br 86 (k 6 11 0x5155e5e922cf2c448cbec32d431c8948d6282b3457a524896266867d0e3ad91862f65ad6c96b3c974d89b474c33349398633e3b29136c765894b349f99f1d9ba56c5) (br 98 (k 8 20 0x5053f4749114309123549765ab0cad95b25cada7e67c9d593351d9488312ec313b54d0c58a84b74083a99241d6daa24d4363a6c4da3a15b9da129b475aa63dcc329026a8a2d6ccf07e87670972ee126684ba8d23264a2a52b12ed8649424e7684d6c3db0d368f0f24a8a0a234554854d150550884a4ea111ea95e962424cdb796a04197ca2922aca5d525a96247b0d1d21c25c6f23d5250a6c30c6923c93a451d54df56f4094743c619632760432586b2d64aca8a87b344fe869999f1d948a92850928c8714254af491ac58ecb24e6688332c4254641d6d122554932c6a8c79399aa288f84d6cf651429699d158611ea39dd6d2e52d3917a4c9622c58e6ac24b285492ec36c99745196585873b336472b143a68a334d2e6789da22a8a7e91d8c58d155966852e86969a63dd34a1a66cf4fe3b37) (k 7 11 0x23d7ac311d142c35eca4cf1415798648893a12a124e8942867c2450a52c35eac494a7a998af679615bcc7aa942b515294a1210a795144798e39a3424d1257936b51c4ab28562cd095559054a542143a2abd92638cd0a123d1a4aabd52284a914257ca5861d565494851c461a5562d9))))))
(br 104 (br 155 (k 7 13 0x604c928a909b33b22a2c50556965234bd51e7228b4152d3987b351d05e31486a38a3ae7514b434ea29ca9259f3f454cc9dd8d5e2929cabd22282456c6a28a99dac4505628922aa288f9dac6d93159a28a5da9aa5d263b2b) (k 8 19 0x648ea5897a59d6cacafa97d0c558ea28c2b546af658549b2ad4e4bb5984da8e8adf4695168643cec50d365994b1a6c22c5395068b272c250cbfa3aa31d1b29ea2a504451a48d2f51da2b349e843ee6736aca358eb6a6a8e629654bcd58a92350cd31514464664a822ed024da3d671154e562449b25f044d456551c65a76b2c56d2494b4d05b260d654ce72a48c934d4955456b6533258b1365463252f272d5595499ed155e1aaa2d345f15eb3149b08be6c8daa2d6c3569315938a2adb694e4b499213b699aa233d51c88a6a44b644f4d959aecc507352ee662b2651857d95a71769e9b27332d6621f632bcf62c53d445135b2969d9352de5968a9cac6a22aaa8ac68e2c511629356cc8e1218b23454629b248cd3a8a9345246a6ab6a390f48db29989b0cb9c9326ca22b14be2aab668d94cca09b2a4d34555926cc563b2b)) (br 146 (br 95 (k 6 12 0xc326d628eb142a58a57a842bc9b1624992e8ab0e8a93a3a1865eca53712961a6d1d49d8ac9094a8ac561a3a49d1d57b6521) (k 8 19 0x1868eb1462b3449d1d2bd9e8a91d2bd5930e5233d154a6e228902a89514a4fa1366113a8e936811c429527ada57615448eca537628cf4552923b511448128ab0a6e292c347652c556b2430d272958a3342a5862059ac594976a1123314cf2e29ad6d155459647464a83452f449945475965eb143358aa128a8e89b32d595151d6297aad94ac482923456563353b4766e4145490557887a55574128a93d8457957510af30ccd31682a89442555627693a96c261054a94cf48d924aac5964ad372569c9399d95e9399a87b2d4224ea5474cd062a951d32682a88a54a4750cd422849d254932ad62cb56b64584c3649425898e2c59a31d4362862cec668cd62d64af9bc84196b16297a50495a3a81184b11865299ac56c84a656cd95a87b64b12d4bd50a42b3)) (k 7 15 0x2251d27693a3ac518a9ea7628b3d5b4ad57945315864f51566a4e8eb645b5454b51d6c91223ac96289bb262b490af4ce8a9da4f3909d19d51618e6439365796d4f5496686cab4c58eca430c62dbe761b3612acc793c44282b8a6a8ed253d6c9925e864cf562364c91133d94810d876f0c90cc5328c431ed875b08f28d8643c8c93acd8b09)))))
(br 134
(br 145 (k 8 18 0x28261afd5b2ed4717ac781da4b2b616ca96ae6296b62a2a3af5295f83caf52d22566c518acb196cf19ecd1414c52d62b546689719cb71769112ec397c7d49c5b9094b8cecd2664956e93b0d6656884a0c955644192b31091285094cd31bfc9d255f909334c32048d65b6462861b151e30cd90c394c9c6299e6cc259609d2aeda929970914256b0d275fb245eab26c9426585da8e6c99ebd1b267cd4d584884afd5b32e4e265153159ad1) (br 154 (k 6 11 0x33c9391561afc22a67c9e6695b2c2cd374ae4eac94d2b69e32d9a186b34acad32e62d917a669aa365292eca5354c95f893364cf65c244c5b22cd5351e4e5da2a67a66132d94cd9ad1) (k 8 17 0x131424d11b217ad9c085eb6522508d514d26d3d84d6d6398825e124d99b5b2b7634ce3219abd355a2b30629769ec24a15995a2cda28359c649a25d8d1a9a66bf1454f6122f5895f54d98915536332b142629a21aaa6b64d126e6252cdc30265cc58a4ad86668c3335aa27c5997e95cbcd50bdb1b0e4e875166c545537270bf4da1c534bd5fa2a5646758d8749d6665b0c628b35095a28596cd6c856d965fc9d5953cb09b250b35922b698d3c9eab6284bd5295798cac9ea7252cd518a6aaa72725eb6a7acc5292e59a62a6afc4c539a5a56cb84ca44c6526a862a859a14f94a56cd30cbf32d9212e4dd6d2b17a2cc2cd7b2b6292b6aca4bf18eabb2e12335a341)))
(br 104
(br 140 (k 7 13 0x1279589121ccd5ecec24ebd4ec9955dc44252733e76c9212d55644dcd59dd1c93895b0e9bdbd599da8a6ad0428ac536455b3ca2c9d362d4a2b14d966c4432e66519335449bb64bb598cb2ec9bb653b9889bd2d9f1d) (br 146 (k 6 13 0x26682a5ea2a6c5f9531b269ccd371d153314bb33cd95964620abf26e8e51e3a28a55a6e5e54e6b090add4d47585376c8ab51537154d3998b19e859c14b14bd1d5153762a2acd) (br 155 (k 6 15 0xa310d2e5bd6e769b2229da829ab348aaf2998cf5454716651b86d1ae669a8f3b20a9dabb5b20b334d93593867dbd5151c33ec659cecd325e82ab293d6c32e3a93ccd2228cb320b3334d9b31) (br 158 (k 6 11 0x25cb72c6b6b35452b697992b4a6b0928b271628294119b112ff3541556505052c6c20ba3aa6a9b16309244994e905a2cc493966d5) (br 152 (k 8 23 0x15b59c2c6b6b34accb149254cb3b88e338b14552e3649b2fd2b438b0ddd57cbacea3899a2b7721c8ad5d47e892b48d3b51f862674f32c91a0aa0d6d2b2b695e5d6751f6a3654712a65ccd1512ab1d38afccd4728e43aaf3b18a44963232832bcc93b4ad23c5856edf7717e8759ca7996add1efa8f17a4cab22666a4d54719c874d858cd555316122fc41ace3a12e3b97133a6c3b8aea3a4495a1efa08788a3a9b14b22a595e9023a9324da4527427165051d4d4b1b0a742c4834bcd316e9391558aceb624682d6d675f8cf45447666afab7670ce91d1d5715c9ac9d96267114ed232645dcd4b3ac499d04adc9e56ab097c4488d05474d5054d9414d5054894716267a8f3541511848c566d145d8a12ecb145488a5b335f9154cd2795966d5) (k 6 9 0x11525ca9956b727258a8a9a96d5162a99b34c38ceb396e2cd2f10e5bc8d8a52491cd5b248d3b2b6d3a1cb359d77091b29aa664e4d54b545ad8b0d2555355454ee2b27))))))
(br 140 (br 101 (k 8 17 0x4f946c52525595b9bd8cb0e1c629e48b11e2a49ba5693ac58a18ec55a849a673b53db29b050ac4b362895ca55a26d6a4a4a3d8c8b5457b3115148ae22a2915c66628f6354575a5c7460d264ed6695ae6889412f42a6b6a7a6e4acce3ba4e2253163ca49ba4e63c44a3af299c76c64454d56488d045355bae8c7b8a932926694c76ea26ea2ac4bd1b3114770ecd28e4ad479492b93b0c18a66a7a6cb1d2733e7709) (br 89 (k 7 15 0x4a5b27323a84aacbba3cb521261b54499b2889291a161ca0a9b2b5266f3b0b79dd3d36a28ad9072927737514d5939374953b122a8d2e3a16e950ec4bd3b4b97ca5a0d25619112c59a16e93ceca5cbe12c5) (k 8 18 0x13351c94a8f27424594d2a09633b12734d314ee5284cbc4dad24eeb64ee9a11e3b97c47a5567576634f097a6d09ada0c2c6d66ab12c1aeeb2a9aa38b1abb31a09115254b668a5cc65e4ce3a23a66dcd63039ac536d30cdb99a6b1d26773716e63a4e8499a09b5754641c9cc3a69094b84798f110a9c09b288ca53b9886497a619ab3b534669872f8acac5e9b2698d38893309320eb64554799ca64e314b53253634c9998e6ac9e5e2569751c4a54798ccd2f455861075b354adaae1258c9760cc3263338eafcad9319b8525369399b3756e764c44ee629398741958989872b19b379793133e3a13194a451d30d7ead))) (br 95 (k 7 13 0xffa71876194a9b95cc3aaf8f2d493b248498615a1f6468a912b11854114aa16496a4257a2a464d1422ac394936b114125d3348d931d2828ac9c58cc450a4e989238eb64978c751c96dc57b91855eb6a7acf29a5863c8d2f95c258b25) (br 101 (br 152 (k 7 15 0x28d334d98616b2948d62c52842b54f28ec64d52358b3494a82ada6691b6494a469ac244e90247afa5c57d2526c92f414d6de58d6b57eb60ef294d4bd186b9b1eb5abe91a776f25230d8f26d5fb7ead5bab8b3d6c9b6395b5053d9396b57c94abf4149e672b) (k 8 18 0x62c7462962c309199ec64cd2353d62cd05525d9aa119a939864a56199ae651d394cd27ad8c391b6419f338e915619334564e1878b2e23bd3d3547646adb244d6965154f52d2d4d64693c2449652668c52ad298485058b094d4cda2818763514cf293245bd5b94c2425d0962aab11b38cd2cf093bb0e9d8d94e414591a2a575ad86516c72957c526534d252b7a8a8acd4adadf3bab89db651118a589b30913e9b6388ac44ab504c75153b93cac2472961929a2858ca59a4a53584861d8d571dc97169a0a6ac3aaf094ec58d9a84936c75152795cf49aaa2a082ba6f51eb68ab365258d35146b9966ad92256c9f4dced4549e5737)) (k 7 12 0x1652c4949a6a9a8a64d0434d314265263aa72f252988a4ca531a395b2b6a9ca4c9a097758d334c63a2e6a91f5534b6474f2b691898a5e84d6d3683153584adca5b22f5714c4612a6124244997b2958acc5e9316c866a62d9509632851d2f45ecc5624752764cdc618c36493658929a792f455b2284a9252d9668d9284b3157a5c8c94afab89932f84a4f2b)))))))))))
  ⟩

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  rcases hFmem with rfl | rfl | rfl | rfl | rfl
  ·
    refine use ([(109,true),(128,false),(110,false),(127,false)] ++ [(118,true),(111,true)]) hs closedAll.1 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [hp1, hp2, h110, h127]
    · exact hFq q hq
  ·
    refine use ([(109,true),(128,false),(110,false),(127,false)] ++ [(118,true),(111,false),(105,true)]) hs closedAll.2.1 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [hp1, hp2, h110, h127]
    · exact hFq q hq
  ·
    refine use ([(109,true),(128,false),(110,false),(127,false)] ++ [(118,false),(116,false),(117,false),(115,false),(114,false),(113,true)]) hs closedAll.2.2.1 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [hp1, hp2, h110, h127]
    · exact hFq q hq
  ·
    refine use ([(109,true),(128,false),(110,false),(127,false)] ++ [(118,false),(116,false),(117,false),(115,false),(114,false),(113,false),(141,true)]) hs closedAll.2.2.2.1 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [hp1, hp2, h110, h127]
    · exact hFq q hq
  ·
    refine use ([(109,true),(128,false),(110,false),(127,false)] ++ [(118,false),(116,false),(117,false),(115,false),(114,false),(113,false),(141,false),(112,false)]) hs closedAll.2.2.2.2 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [hp1, hp2, h110, h127]
    · exact hFq q hq

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2_R1.H1 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1.result
