import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1
import Mathlib

/- Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H4.R1.H3.R1.H2.R1.H1.R1.H1` (p = 105).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1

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
    ClosedState 106 238 (0x400200000000000000000000000000, 0x1080244000000000000000000000000000) ∧
    ClosedState 106 238 (0x200000000000000000000000000, 0x10807c4000000000000000000000000000) :=
  ⟨
(br 111
(br 116 (k 0 0 0x0) (br 113 (k 5 9 0x285214ac25465aa9234be4aa4c7421cbf8ea5e95c651515ea792a92a2abd) (br 109 (k 5 8 0x30c89334ad2768e98a2cca34a4c52c59b171870f) (br 100 (k 7 13 0x45cd717b2f52c97c4c2b4a7505218991744cd74486ba24da44cf76923e9e93330d2f8c8d78787b0fc6f13a6bb0d2f89d6c2847d66a8a28b175798614244a7b6127545899af4d061c65538fa5e28ea9c7dae10e618df3b5dc6192f5f4be273f1218c862ac4568fa55c863a2bcb12d4a766919474c52b5771dd8615a47d849d5162723) (br 88 (k 7 14 0x13747d2b5542bd1d9ba5689b153d1119ba6628ac2abb1191a4a2ac409571d8f91f4ccab4ae2a0fa508f24ca754589cc42850e26cc321c4a95a5aa443398649a2e81115408eec230c388fa9d2b89126c8ba8e9d2266695ede9e8af3349b2628ea066e2549b24695c744f976af30d57192629da568e856a24794e42aaeab2a2a568da9bc65022bcc34755721) (k 8 16 0xa4c4d174dca4a2f292ac2bc9f5997e1229d4a5375e93b44c911674bd8623e26bd5084993f611264fa3d3711d9ba656a1235a515654855d5426bca42bcd2454855d653610af4fa763d9264ccdd9b195155316a4e94a32844ad4215150d246ad513851342d485454d7989956d4caaa225614de7a2447535c4cad6324c53b44c912a75d4842d57545545245862fd4a2954589af5423e93b25244cc4af44c9da3a4ad0e6ba2630cd623d4691091988bf23c878e95323dae89a658b11))))))
(br 108
(br 115
(k 0 0 0x0)
(br 137
(k 8 16 0x27a8891a52a9c47c9cbba5c770b3338673791ebb925177114b9971cc9b1bc8891a5291139936a711c37aee2b8a547a5d573b1829491e8da3a888a75c5552ab6743e764ec9dc6c991a311bba1c1828aa7e7759c88a8647a1c47a5d575f1561a2ab888478eeab6092911268c44b7a5288d0d0f4717629ef68d84ea36992b4364ad1b198bb6ac7f5dc4711eaaa82a79d91d2456314ec951d0e51d2728e8746c96252992148f23a64a8e872b8c62d62b85e35a3e971fc64a3a8722c8f0ce4788e43acd4712e3394abb3dcbc9394e48450ca50d6083d8a647a5c9da9ca0a5367145a0c9e4a1ecb394e8eaef3b14abb4ae5e122528faa723a5391e87253278d85eab4b52ac52aec56a4a97a825aa9c435129e95ab317695afe22cf)
(br 142
(br 72 (k 6 9 0x2cc86a6268974529565699279156638ab4bda28715268846d15355694a43935344ad294f33d0654d4592a64a26b3d4955a2b4c88ca8891a98a161ab1) (br 82 (k 6 11 0x1111246597658a14995554925e3c8cb58c943ca4258a8453ca1d253d90890b1cf258ab421c8f5595248493568cb2b562d1) (br 67 (k 6 11 0x2c4aa8c723c9d3ecc42fd0a3d91e2d5970d16264854b1c7323d291c53249ccf4ec942fd0a2ccbf2d5964c91ea10f64c91e2fd96d1) (br 57 (k 5 11 0x25632e929e94268a632116a6898e791acbf0a997ab232cb3908d63c867ab48532d7e7d) (k 8 18 0x9f33c978f64f9261e4bf67d3c97a8e9192f4f4bf67c9c29f69978f21d64231d7e117232cc7b58cec649263d95615656b1c4faecb53c94526456a724ccd459c95152d5621ed2310a47aacd6132935fa6c97a462b48f1e46b5593e5f831cbc31c8c3aa7c3c97ecf3e8dc6789957c5fb3e9e264751b8c75dc67a9d479d85fa7acf48e4e0d1909625fc8c215412893e1bcda3dcc45398f1509f48cce63acd3641085194908ca42925155bd53569964c9022349363a361664ba2a98c845a9e43da8e978ceaba4e4bac4559acbf4d92c43646345251ee628a8c751d660b34c8ea40992469bc638ee479ec5893a56a4c20532318ea9f262cf3e9541e642278d6aca5e5f8a1274a90ad8693a40996bf12eb331cfa5f13264915498b13d93e34456932bf1746b1e55910a8aac41d61a98c84fa69)))))
(br 147
(br 82 (k 6 12 0x54ccf4ece94bc5a9965050f48d8e4e923a29d29bc8490cc4909a24a92156a5e246c12edd32912b92912aa8a399691c84b14bda2133212c55a2edd311) (br 72 (k 6 11 0x3a44fccf8d9d297c94304e992c3d230cf3a52f92a473110e97962aa95a74c44918b125742163114a4da2c495c59070d) (br 62 (k 6 8 0x3a4978e94da1e8fc942c4bb88a3f3117397a461d53e3b9113048f32d0f0d0e9a28e92a8ea4aa4b21) (br 57 (k 5 11 0x25e65c844fa8e91a7a979e46396a65a546b2fce919e91896ad8f63592f3a6365599687) (br 52 (k 5 11 0x74c6c74ab66b1eccb07b225264393e24ba113e5d9b49997897c364648ceea39d29b) (br 47 (k 5 7 0x15b1427b1831b0f6bba46ab15697b2ce90f62b91b9186d15e5e2d5d29b) (br 42 (k 6 11 0x5f9970d222891825498e5897e65c9492a54a28b14c52f92b4453ba4749234bce9909234be1a2cb0d3452b3a6224bce992874d9c74c96629b) (k 8 18 0x750dcb51829f92e67e2d49222929a24d90d4852934a5a8df6e284d13a742137254a5214ca924851119eb4c94e9196609d3a125290a6492d245b5921a90a2227cab929d22865fa7c67242c920ce94391b48d2f51ce92ac0a48d2f51ce92ac1e07551285253a42153e33a4a649d2870c8e913e33992419d2871189f44467324e924288a4a74a6c5a48d371d33555420ce936c949508343ad46f310773450e15a74c8d3f1d28925ccfc58ad494e9a494733d07450f620d0f3588f445561427519c833263648d2f51d962d5d224a889d290a241869abf92a3d9b55b13e5565ea39352d6b274b043da5e55a8e74cc490a7274a52888c93a6623a68b234d9044b97e6393e3d8c78d8bf2d59632d5625cc129a4b98274d643a5823d912411124bd14889d25268b232a250a4a74cc5364b))))))))
(br 152 (br 72 (k 7 12 0x3a4294d1256aa9aa8b1b1412c6764faa6679d221c6b4dc36a544aac52f3a64725236979d2504b10b1a9a7ccf2c6a2cbce992c7c2949d2f5122ecbd214e2274fa589d3111922a25ec8f6e17a875652f2c495d088509b58b04cbc59070d) (k 8 21 0x4ac90a4a74d3c891115d9d33b13247a5624c991766d08f4995e5e29e8e51cc991859b24833d84a96290b252b558572ac8f4f8b12edd29b13e419d251c971ed2311e9f2ace94d8dc27e6e338bb4ace99da9e639412c5770ce538c949cbd4748c7b0ae47a7c265929593eab3a5364126e4b98e51c599ec5f98e930ae9f19295a8e5653eab3a5364b09f449a274823d265593e1d25288cec325564fa4697c948b17649ba536551564f93725e5e7489712e9b99cc75297c448bd20da2748688e2bb3248313247a4c7b11e9f3a5366911b19721648ce254bf4f90674891cac8327ce9529cc4c8bd2c4f6918851ec8f4984295c732f48f4f9d219f4727d2b26e32aece931d4a7d14348d4d4452fa393e7488f51c294cb2f4a12c68e6712f2591a3bb242ba8e5591e9f11b4a50d274c79d93e833a53687)) (br 72 (k 5 8 0x7b86ac455a54e90e992a1e163252b4e9a28ad3a622a527286a1f4f) (br 167 (k 6 12 0x46c65cbb59943214d42ad822ad5a42c34e923674923a8ab231cab4dcbb5c52b51c535232ad475694365d164287892c85493a62aa5) (k 8 17 0x1214e52b26f2f272a6c8d1b27264d4d9096757d3791c949e96a344adaa8ab95859ab5554acbb92c441ecab6096f2ed664850fa6ab62b4c943e470d16292ba44bace9b98e4bd3d1064fa8f211ace629292c84639765a9e46b4d891c87165895527b47438bb2d5d24f489344e91625153746e7a4be9274c844de4255e56aa97674c94bda4a74aa643e829791b54d2f3a4e63a647299d9450a4af32f5355a60a372128ae91d31512b689d311bb92952494a9b212931525e8da6e9ec445aba54705598e9bab4e99093d3a5558da561d32187895c84e992888c84954bc313a6533bb69453a4bea6e749494f525286cb3a68b2143d1f0b13a53b92874d164227a329a256d165e95c444955588a82a49d315b1874d150f13b92af2449a274c449292a1633b68c8474c56b2a5))))))))
(br 109
(br 135 (k 8 14 0x2ac6f2b8d246aa64e4a958b042c58259ab4aac4491ab62f4a0ab4992c5119d84693eb30f659aecd1146b1a2abc9493f2cea69596354d4f918b32bcb1314438ee8bc95469d8a9142bb2c4c522e43acc43a6f3f29e9dc8e3610ea12a48d0d23d91746a8c275368dac433abe3b87e3a9295650e4ce8e91a7c21d1e8d93ab31664f962bb60b3426e33ab495c95114489ba9ead28d77444f61579d95c674dc8727690d8c5e9429da5a8fccc4dd0e8fcad822c7475dd3b53e46c3) (br 141 (br 102 (k 8 20 0x95314a714554af2ac895448f28cd34274795d9620eea1579660de8faa4792848947c94968af4ed1f3923223d523c9a22eabd2551218cbd588d49bb0e5390e3b85709c471dc48a1c59c5cf63f08ca849d5d9620e69524d7a4391d08a32a855e5993b0c23ba7a46abca9314b3276bd479242cd5e15f3715e8707e4397657a9c774794c4393e5d98a465662cc3aaf51e5d15e112b32f4bb11a2ca3eaf4799c25d665093a2a57a232a1275762ed4e589c42d89d48caf2f4b3949414a51229a67d15339c86d245338ca149c9a225c8f21d521443f18d17588d12848f21d7a21c89598895e539143294655ea31123c851a84d12ecb38baa6284a92c6764e64608fab9ecc78ae96a3eaba7cabd4e52c1) (k 8 16 0x514e9554b31541e5424c946265213a54e59b144ad8a449664aac462af412ea912b54a44736287498a970a95449548a42cf48d5a3153f48da215248ab294ab56603b5d485631d0a1609565997a12b5494e21566c58ea1d1904ea051d2ac6727c7b2644ba9aafa224e6829189daca768eac5a27487b132975687d254892b422495b2891a09633b15a47db559113315e84ccec2468a8eab48b8ce3d92e8eaa566af)) (k 8 19 0x8b91d3363e4cd0c8caa286a57252629da3e95a2ec12a260ba415656932c5a19439aaca7382bcb1276769899b174cd2b39e4a2c22aaea4ed334ae4a9b1579bafa4ea52cd26ac3609d3210a5cad434d52960929a692b2a54d928c323ec150ca1c94e75194d1ed2528e2e7489b9cf1f4351799d1448d4547e4a909322bc9139d5a19b2160a222bdd33f2b2a2a6273a7612a9ba52a2b34a293240cee2e30e1a1ce8f54d378c8ada96c33353119a98c5c2c5366695e61a96264afbba2f3b4fd374cc9da529bcac9ac8ce73a6433913b608c139e469285de46c34fcaf1325ea4a2458b314dd4588a322a5294cc91af28cc463a30cb32bd3939cbd494992521254c9874d4e662c18f829e3ac52ecaf305d32d)))
(br 113
(br 138 (k 7 15 0x445491c4a129695977272bc4ad2797a4b130e23caa2a089928d42e724e579615263a4be264bc409714cc6ca332dceb50a349d134e57a49d5e5397663b44a49a246d064be569392f2ad7649ccf25e90aed361f4bd0cfa49275ecac26d4b4ad9e4bcf6832ee269c8264831665e99a6e9191b52d23899234dccf551215399655cac5d54baab3ab3967392edcec1) (br 134 (br 141 (k 8 18 0x1550912ed0b4505d8a2a090b454955528b755a522bd1761cebb5ea7448873abcf24749b52caf2457d555626458752ce75a53b39073ce450d557a6796639d76a90b1142d4962a952e8aae8a92f4e79c85496345127395753a2c596c91762bce79c8da529391cec954b141cf393ca2625452ac51342891294af262e7248e733ca644d572bc89b9cce294e72bd9651ad441a4e4bc97c9d4b2c59227327489175d841b4b552ed4a4bcc92ec5eb3e26c1) (k 7 16 0xa29468ecbc17a85a286f5ab2c4be8b2525e4894a5dac6a791713664cbc64b3cbb89b0466ce74da76a585153188af5254bc9da4697b04b5489633a83791f2f12a8995eab45ce75d8b58e93117352d692af71a296a9ab0460c95932712739e5e91a4a2c727609973f0c12162e92a3aa7a625793b18262e944a98b91324b512288da4af2224399ebba5e57e1ca1a66a997697df4e793a9739)) (br 137 (k 8 18 0x479ed5b22c5aa6d3b2ec629614be6a73a7ac112f33d8215ea7d1c97a29cf252460a355d454c696c5ab7472452b2ee2251517266a7aaea2d1ce792839d3635e6c8b12216a73a6f374724a4594ec90debb97c9c4bd2393cfc62946579ce49561314a139d82494a139c2ad0e2a8be399ce57b142bd8a50ac6232104bced0eb5888d9c8f2ed2755c1bd2e25c8f438ee23eaf3b12e51dacf62a5452d48897b2f4f893af427d52c518ac118298a9cb5678aa94ac12bcc9182bd2d5cf1b) (br 136 (k 7 14 0x594e724e73aa48e98aa4a7a73d44494e718e73ace9ba0cbb4ac9193b044c4d139eaabf9768e8b2aeca5a469dab7474764f45068d1662346aa2a4af4758a9e92773ce42849e97f3b60495d8d5913d2fe469ba3695cc4689251f52250c9caf5e852c9591555192bd2724a892855224b3b3442966e95a843e89a2c9a250c9d832d15e8e94230247a3aa28da8739caf62867956e724a50a6d8321) (k 8 17 0x15249caf39e36b58e72beae5d11e4d94a57a3a73dd490d84576364be5a909c4989ce25a9acece78da1493a3a989ce26b3b16b3139e364bce790a6416aa5a372797a3a579cea313b33e36909469395e15253c6cbd73d3498a3a7391b2bce796a42cb18124ec911eaab44af969272be4273a3b250cb27ac1968a158d339083eaaa59c94d128636122b14f4a321d43122176d1324c59c9252153a5ac6c5a98b2117a509925acb662264a346c4950a5a93251982910914ca5e8d9465a982551468d9825f1926090e69182730c56092b51925344c58d9f4928f612f3ec954928582304b551a369b9384ce7293a42b119692b249ca4e284b99e642c51394d99651ad63a16acb30460a47270c58ea623064b1b11b4957a5a92f2fca360cb54b17)))))
(br 107
(br 116 (k 6 12 0x32448cc7a2ac55d15d589465294e56a7452a46b51454e8fe579566188ca62b1187274bd8e28b2b28b274d52f5ac5495a8ea196a9f9869795e93993391566195e2a323445155a89927cc92ada32d) (br 104 (k 8 17 0x63cbc52a7f2539c246569188ba572509748d433c922ad0f2bec455648c488935191e56cbc9da5e95c943cc458e1772f25ead15a4cc4653211925694a48d14222893268a850af514812c54624291a3d2992b342ac99368ab265224295e66839ed249d13a8a429911f4911ea6d64c99288f14647ca442946c7978528e25e8fa2f5122ecaf2f5326d216232d10233521929452155a49c588a1a7ea52b4b1308992c4893cc84494a2d0cda42cb6230f129618812ad6208f31e92a08b28ca14559e55a2c4ad23d1931d29979490ab5297a579762ecab58d0c2c4ad2f479a491294cae2315) (br 100 (k 8 16 0x4ed29132598f658c8485093847d36329d2d4612962492e30d855729693d0e42ad09d986979ec8f50d2b90c9498aba8c88bcc52f5a88ba46ab0adc08c647d854524e91c345855a4aa1a62a5e579672990b2c29e7618b4946531918cb2635b4a65651e2e2d4a2a425ab2c576325aa2e44a4299102464851e4c558959a8a42ad2632593ce44c64695a52938c5979615444ed244e98b314864a2a2604b598a42ab2428f27b450fa9d4a5972d18a272a6d849c93ab112756673511659c93993c8529569294864b0f) (br 88 (k 8 18 0x594cbb48cb49633510ab65a86b53354512e958cd9193b9f828ccb556ca316af5356d434ae633916a9899aa2d0486b124c891214c743672ae939464c527298c34c75a9692b555a2c445d8a19268ba251951a222455a4c465256a1c94928ca591f4d4ac2c0922ad2553a276ad98698c9d4b2624bcac8cadac092298c8c59c5c2b69232e3298e64c097761558971112b67665cbc9ca635b12556e77270a3444ad528be2ad2f2b161659319c8cb97a23236386695b49584b68cb31a2813aad97a4a65cec9dc9c6597988c8e1b211561e55a2753918e5ecbc164ad4e956cb8c92a4bd4328e93a3e50e2e97a8a63b2e624e491a3e95d24a2cc4c788c545255728d2b9c8c5a19329281f4ada298f495542168a5aa7295cf4c5496230f) (k 8 19 0x495392a35d25e9c912b5252cd16aad08f8fe919ecab639765986927d2f31d6a66c844fd5b50d55494b4c348693ea539e4e2b231e524cc9d8a133275a927448b5ae8e749ca524e73ad68a39c4ae32a1a1a989cf2710a9909993ad42ab2748b16726344971a6169450ec250e4a34b3b86a44b0d149c9ce4cad427d567396a48cb563a522876139d1f4944e6770d31d22c59089918423d22894c42728f27ab0ca4c748b14314ab4c8e234c9413331515122267ab596a2b11)))))
(br 115
(br 134
(k 7 12 0x4496b1b28c227515355a9ca5e8a8919771b156a390aa48aa5e9c8a9274914e52f2555a65c649092224369564815256a44897a4e90966b52767221d3913e5da7290ad5522d4892a48dce55b110b5659715685794e568cb2b56a54ce5198da1ec9)
(br 136 (br 104 (k 7 15 0x1565190ea9152a508743c4b53946408974dc8db1ca35291512795c6d3924e8dc3d562429ea2675226852953ec111b52d4aaf063c853f29d1b43d822bcc2a286123672428b49421ec851354b149794621d292ae422ad2b54d2387b0c46d275584cb054acb) (br 86 (k 6 12 0x43d1b0a92335d524f2062792ed6450e369ba1e91d9c93a4a918508fb2747d233ca7228aa6aba798d8811155d2ed2c4c8994a64e8dcbc152c12bc54ad64f13) (br 98 (k 7 13 0xc12d5450c2a7f554ad1d43969474bb27aa460582a8a8a0521e8a2c89425ac4d525152997c9c2045543d2d50ea98dce45a8368ea3e9025912e4fa243e96a53ce58202560e3575154b54a53228b435852b47d1313287489690f4a12d452f2ec194e8754c844746b1767a236a2d0d234ae430f) (k 8 17 0x23cda23c495648a40a42790d25dda449916518ab4d8a133d3e285762ed664851b4e44d90e9f0cf0f479969921e236674ca244c91225e44c6e721128f1c459a66421332187a444c90a43c8ad24899a4995289f0f498a456a46d4652487e6c87a276f2924ce145dd654e21eaa8a38fa62a73b8ab274a31769c9222ed323ca9cfa0d24ca945dc7362d138d916a72ed060ea4890aab25c5590a9f2649d132b52428da9d122faab54c90c6c51a4287da49ba5e27e369f8594862a87d64368ab46d379090f5b6d226e8dc8531c4a248da7e2ca4a87a2a5655d90a65420b7ecd834389628cb52eeee2d4bb39937c5c6c5ac8c51cbba58bb90c9c5acbd964bd1343d66c12d2518a2184f2c89122568730c9f5084090a29224a15388744d1f2ad6647c4f926a108738a9cb310e97a263393e48a3c8e93e55a8c59a656aa9)))) (br 135 (k 8 21 0x4cb04ad29a29c46d4ec1668ab46d4618292c8ca4c754d9ece431c055514f2ad9ace583591594f67248d440c166ab29e9472d47672a9284a298e56851ab244d594ad4992a6a8aa72ab1576127a11eab56d4666d4c95a764e55745021d128f29d5648927455135e9765a94a5695cb099a9ca2a8115ac7609252de9d95955a2ac1475434111548e7218a5e957394c850513694549cc8d3f192852664a149a0ab2bacb5572b2b38a396ce4b59169598e4e557251239caa2a3c558227e60a468ea77398db442ad992874531c9a9768ad858226ac14549ec8ca1a474531ca39c8c1139334bb60a7f3b4742d4c14ee87238d8cd18ea299b412874792c84122cd2b4c992a723244b46ba89434d4d63719) (br 140 (k 7 14 0x9293b8daf48dab4678bd2ec6d18479388bd40a62908ad1634acad5ecbc176792757a57c6d424e52f2671b28ccb29c9ca36bb30d9a31c639672f1335e9771b4e457986cd485531525a92a4e5688953636c9) (br 138 (k 8 23 0xa3aaa4bd5dac9764bccd075978755192b45aea2f94fb399a810ad29cb3408743350231166559143e9062d499275125691f59af495a3f719c88dce6a228b2322741a492b14595a8e9ccbd419892b13795a672f1379cc8e42c125ea685b0dca34ccf22898d31e5a28cc190aa423c79204a1166979464a8f2ad15e61b355329113a4a96a8ac2253474ae4a29628ece90c8d2b9c857ce561272a592a5395255a269598f2927260c8d1d8d80ec514e946bd294c72ad9628ca52a453946c132c4ae529c946bd15252b1e5ed1) (k 7 13 0x9692d92a3d2725aa5a4e5aa64ad096a6652939464a4a38e8a688999a5f2956aa451932d1145968959232d688accb54b515252ae82344a4a5aa2a6b4193b044ad1d948535451e553295e85352b94af4af6696a142bb895ad8af6297a5395b29225924ad2560c6c1224faad4513ea3a8b570acd1e769ad85822951d8d84fa562ad615168ec115eb4b464b21))))))
(br 116
(br 134 (k 8 17 0x9e1b8fe304ce3b90f21544d3d143063757237390ee5394dabc3c5f9525d962536ae33d0e3bccc19d572aea5cdc8790957a88b1304bb87a7e546661766596b2f073609525ac7c2a54b5a9825dc6c5897e5dc3c91a36a995f5a65f152ce43a6f33a2945162a8c56b259497d25572a2a5a7e99cee9ea52728aa86a5a7e8ba3626a88c6d214fd43125a0a9b0f2ce43a6aa098f33a294d4fd3d465294d48da8288a6b45ac829b392a5129f8f652c852927e4feae52a9b3314f1f18eab94b1b9dabc908c2429024884a9065395a3e95ec719e53aecbf5492150854aecbf32d4a2834546d3958c7429e76508294cf3053f9da9ea2d9c2bece4715c7729257b1d379989da669fcdca78f92f47e2ac3) (br 154 (k 0 0 0x0) (br 138 (k 8 17 0x2ec18e4ec9d968e94e5f8fa2acbf4d976b109b4a48f93a7e8fb0c50e3aa11865d85f9769d46d62a5176639554ad1f61ab42758b292c7293530c36393a692951b9384495a4da3f2746d23a2ad45a97e5d853aec56b1cb5578b5b369b22c5252d47d364fad6c109f2d6a654ce64794f5268a30652bb2d6c793853e4e53aeca1a9e56b1e3a09f9489fa993aa124c7708fa349f24c94a3f9b4d94728687adabc4da3e4a54252b0447ad44b64e2853f49d473baed9b0f) (br 135 (br 102 (k 8 16 0x54d1b1829fcdc9ba47612aa3053f9bca4b0937306534d25aa6c7c93d0c3d9829185d57db6abaa518257d5440982c594d244f99225b4f5554994d143b90ea3a4e94a92aaa869bd0413ebb235825189352894ac2b4a05715055e5acf457896b05695347b48d3e5352349993391234fa82648bf2a48dabcbb5289ba9563516ca2ed2a5151f50c8bc6d375ac845789493ab1ded7e6287b4fca55dc942764dafcaf06f9397e4daed4a21d379fa471d) (br 142 (k 7 11 0x18aab2bc8728a48ac42ad5a2b6a926d7e5d8c710abf588a91845fa1c9126da27b27e4fd8e2fca72eca28d24dac5a26d04a94e3eaa4b12b58e5dd9731d7e29293a7285244488c32d2a58b2317626ebf2548f5489d24562688bb0afaa8a220491256d2a91e58aa5) (k 8 19 0x192469634728f970c12a4b1438bb3bddc4498357111536424455f8d94791a66948bb9291f16a5495a60977210591b5992a5815aa431918a60ca6762bac09525595a60c853345d19496c6465174cd29496b24ee9ea513f3e92252892a5a854848fa6696a42a914ebb14d90d7539a287b1579da972a4e533237254a52d0a5d3a7e2c68e50eaf3bc0890a528ca4a89297162428dd6d5512d6496b1f29b19296ee4a51114b250c52d512a694a9fceeda14d96a3e576433b4fc2fabaab296c64b5394a496a7294d16b2153615129f8f72d4cca511252a7f1b45c52a9a9fc94629425694b29a7abc4d843aa658cec8b16a9b2ee9a2ecf61524d8de53aec8ca929ba8a9ea42b53154a28aa4a829ca5b434f54f9193731c26d3e6490e524a147d3b52ca42d5554da765dcb58327))) (br 144 (k 6 10 0x127187255946511f48d1b54923450bb54a945f541274551968a3a8c32ecbf1554aad0526ca4fd154a5791f61a4eb5) (k 8 21 0x15d2a5455a9565699e5d98aa5232af09facaadd158d5d66e95abb1d18b3130aba8ea62a4aae889044ac4af32a443291242a949b14ad113b5b58bb4a825a45ba1a6ea4969504aaa6aaaada282468aa6aaaad3c8a514663c955531ea68bb478aca3ac32948ea466e085b7aa33b52d8e47e376929612e5dcdc7331c96a88344adb7cec9b2ed6b6d54bb4a8e5a57d0f4795056752525c1826ca76194a4995e588973b8fa374514b5d54829525515965090254ac41428726c7d5894e5db44aaab53a15e275534dd45a69b44fd4d478ca4ea369b89ba2a948c95a4d923232a626d5236b0a60c52c7d37a2a256b270ab4088ac28af29cbb368c51771d2449b2bc4ed128c93695b0d5217e4d95ea94c8c74e8355547550862c749b24e54b0da215d93a2f4d2375b24e57cfc93c8d6b2d))))))
(br 136
(br 135
(br 142 (k 8 16 0xa3484612429ea648514690a444ec8ae453914a295432156692bc890d257926559b09399e9514e63292ac424c9f30cb356aa4a9a76438c321d3b9f8a2a4aa94b70a162af26cc721c92b0cda4ec9fbb85251f4f67254d14752ba4f55296d55259184ed1b6945150553455d45493250c852d5295f4e49be0cafacab1ae6b6ac2ad9479bc8575186bf54e2ad11323cb125495a2bea99669fa7691a8692264b39e8a514aa12b46d2ce32b513b30c43b2e63a4f232f8a4a6f214f4bf2888da1c9f2ad661625fa42b4aa454cb4588999ea454ac5) (br 97 (br 157 (k 7 13 0x305392aab0a934528b75182b5294a49a29baaa6084494a60d0c689427b8fa56344a13157591a32b123294a5a4b529608a9918a9a6cf43f9614f706162d128a2274aad18258a853d528a15a9294dc671769ca928f62c8429d0a38aee17e469f94a4b5210312baa4f6bf) (k 8 19 0xbb53451e4ab0a7e9ea6e9c8ab8fd649ba524945898e53a6f5928d3d559155c43da8647946abcd94750ef609b3cd64b15dd4c8aa8e8f91947d37a9db45daf77705bf4f254fc9fadb872bb6751c90ada8acdd39a1dac8f81ac7b26d6251d4d210d13168656a329be0d5645ae659d370bf359264f86897e6b138bf554f743b59430deb15dc9cb0a2ab7a6e48716bd94761d372b327b58a324e8fe6c9fa6e96e2d7b27e9bdaea763282aaa5a8f97b9ead61629ea42ab287bb26d6ba29676ed9b5255593c8c9b88a96aaed2519ba9156055d908a99e853acb3f45424d8eaba6f772ef9b63c63a6ebba2b53ac8b7b051518e9bddcc2aee8a88ad657aa69625fd4e4f2b)) (br 147 (k 8 15 0x486d6ada1c16252b15494498b18b6b3b91530451a95a2146b2a955aab057936abac851af4f62ac7b2ef06146abb38c12d4a34f87b13a4c8c1344b555a6c91295621369f5fd4c2cb15176c15a54da28ad316fa1365d89b24556b107b305764dafca3a9943b1c5c5889f18d7e2c52228cada44872c52155975564bf8bcac306a6cd969a08c528aaea255515aa51ec4498ac15888724cbcaaa8c9ed7e47d4918aa09836d1a35d2faa2d34569627b90cec2c5212fc995e539628c769caeacb4554c4ca95a2514b52bcc531c33ac59f14356e4256f3e8715b43936cfa8cad945bfaa6bf1825a9622fd8b7515649929add9e9215b4315b4ee86bf2d6a35d4add9eab23) (br 87 (k 8 17 0x62c22ea3535565fa7a2c5775318359d214e6876b2bea6a3e96aa75b1a25091e4d8a1afeb0aab8352575486d61a262a7a8751eb7232429c93f48e7a8f96b9bc6c5f89eab4c54693d2fe82a98652848c97650a948da3eaea7a8ca14aa9425a9129958cecaf8adcf51f9184dab6c79673d47ea648ca508326ca1589454b5391e57e344b1909ec9bab6aba2e9310a3467a90962879dddcc5ab6b589b2876b5dd4756e46484a34f63648d5d2fcadcf6a6464a8cf4176a55698b219ddb4525214ded6a1ab621cb12ba58c8677630ab8b859c951f4e52da98d15848bcf63608926ca13d9a25a9268b9e45a9a3210c73d926bf21c224a1195393dac67759) (k 8 19 0x19f54c8fe2d833168b12355917635ccbb24aa0a7e91dac94a5a51e475b4dcc5ab65d85f5598b2ef8e56ce656cb2aac55f1d0eb1d0c2535348e7a2ae3e45e6f1b1265b5459ea421ec935f8652d562284ae976548f321166498ce6394eb109b8b8312244748d29194c73d8c549afd4a484b1246d10bf68a945896a2d48f52a2519314aa1e5212fc2a8ca5aac49b8ce8b8bf63a94be1171ec935fa942d4c12754ab10a5569a25ac84d21e46898b210572b62e2b4f649afce64f4bf1629097e9ed1439aaa651524e9d48512d4652b48c932757e2a64246c6527562a53e8b5314274c152ac469063a95627b1a26284dcf6bfd6d8351c7f24d7e2f48d2fc47b14c12d4b314a599ee7a2d5392744930499215637714a516ee24d8e485199bd050e16660cf5212c41428cd047b2350e588a13ca95233b)))))
(br 144 (br 96 (k 7 14 0x29294a9565314a49534523e67925594c5514938f2b4a955a89d8c2925264e89ad2a556dfc44ad294dc4b1a3e54a3659da75dd1f55e265152f5fe4e5c5869f052de527514f24497194a449d8a593a3689aeab2949a298abb1459daea6298739) (k 8 15 0x1e70a1e44aa514a8ee952519e44d143d0ea92a743c912196792274a15697a7232a46792268a1e64ab2a4433d5ab895d49e3a1c97614a7948a72047b0ee22ac7956a4512b507ad2aea3688e964721b5129496a584ad12f27c652d6b2b4a249d9873917552d3d5a6e29cca522c515f2fccf1d51b2ce8a27ccf92830c9156ac65da7248e3b410891b4a52464e89a3b6915a488752fc4d2b63aa1628619dc2f23a9ca6cbf2242cce24494c50912475393899c4d922ad15a9ca8d6aa914a57a4e6194689922247132bd274f89122427d4a4da26929e49d568a296a62d2497a4f592a63a079524a9529139296b3b27cc3534ab5d846b15752d672b1)) (br 156 (k 7 13 0x5a54d16b3f1674c65e9117ec127e98a2ea6ac451582549224fcc128acf566e6246333b2eab7aa23049155e77632ea629829794d58831182652b256575a2dcd199dd6c5cd45556b216bb569545b3d0c93a769f966988b35a865214b556859923455d4852d56215a98a7a91628852d4b12b449d3b48b15122c4979625a95a62c9cb498eaf25e9ec755259ca2c5ca9214b55bc4da7b312ce59d4697c9d831b) (br 159 (k 7 13 0x1556353b145aad6457a6ebb10eaf956679771328b312b2629624f4ad54c7415ead4e85794b1d20cbb2b56a0a78cd8d1d23ab1b14618a33e95ead5482a5465149d3ca26ad3148ca6246477918a256ad5221236915a48d749bd15124bcc30a94667655c7465952592325498a44a442456a54d8cbb13aa2ab56216a89ab56311294a4448aed8327) (br 162 (k 8 14 0x4e95b5524452ee25e8b22949b2bd5a5dd534bd222a697a8591aa9e51d1622c4c5248aa2c4da24698ac4f22fd732629b2b56a47cb8b5225a7cb88f2ad2ec43dfd8349050a94cf5a96925c6d15aa548d6433ca12d55a2e652aecbf29a60a46adbf8adda43895a48e6e4baa84b0b561d4a6795b91e0d698eaa4d29425a4ad246fe2b452ed291b8a24aa9714c51d3c8aab225da62bf9e582314509e4ad966a6ac463522adad259ac85296a589835509f898f251ab456569aab8ad4aec4f98a1c5a9284ad5a9a958c75521412d6b37f0af56da5892ca899534f6b2c4dc5131b) (k 8 16 0x2832f535512ac15aaac6559a89552b5520a556562791a4a1224a9ae8214b5bc9e48960cec4ed3d566a2566bab4c7417658a3a34912b5aeb025c4bb60cc467a9aa48ad4742b69a43ac6314ad9b94b50e5e31652a91529d14db195a5aa24297315551d5aa46d22a489214a50bf5290a54ac49115b32e4660e96a99736168623a589134956676286912ee62b5ae8ad15aa917652a3ac52b2566869bad46394605289a95235aac4a9a4652d599d84a4ca56a9454a3b23a1a46a24bd571695d4925196b7109f4db2ec2ae76318e5a8c0aea491b497ad45fa8d3f5512f2c4bf6384a4bcc55196aad0bcd4599574f213679989695d55d44975142d4aeb5594a442947730c9226c772c4da48aed8327))))))
(br 135
(br 96
(br 144 (k 8 17 0xbb1947544cc52a429cca3aa6a6898acd0a295b43a49494a545a6830ccda4ce537b2a364549dab6c2322a0c55355951b6894d505294ee1a5054745e4a51d1721b3bab9a44f9362352b61a2e1ec872766545c9295c469869aa4a9d1611f5579da573728a9aca44fc6d9a55d250b343938d1525251d4c5549492929bd852529261a829ad0d2b123b0a4aacd962aa112b43672509762b74953cb4ab2a6cec9ddad574949d943434ae4e24695c9cbb488bb83ec568e93977492be54d5d3b898a1a8e9f0ca9e8aa3aa6a62cec9ba528dc5d9a77053c6d4358d9a558cd454ab8982872755a2a66c4e8e49c157454d4b54dce4cd9d8a1aac9b58c50e4e669275de733b2ef2b61c7c3a83e934694954a09aa562894a926530aa4a7aa5292529d43ecd4a3a768bb148ba8f256683ba8e9f2ac95b0c9dc5d772d) (br 148 (br 102 (k 8 17 0x2f49ecd44f4699a9545993a851949da361a90aa4d149689a3b97b152923b8b311e59a257a145a9a468da7c91a26c38fc9429485b68114894dc54853283284bc10c46d504a94d6aa514b5cd55556caacac95aaa9ac5eae9d8652963629f5326ec31ec2ee2699d1ca3a368714ea3c8c95a369a953acc5e4a29449692a6a5a8aaaa311498aaeaaa875ad2da92aab3524aa49255566a6d22aa9b0a8496b1a2852d8a91f4ee72c4889d853bba939b59474dc8763d2329eccaeaacaaaa2d251f92859d36358f7534ad5b4eeae8d95524699a36a18bb44438259768de649191d3e29f2b29ebb49e2ec5) (k 8 17 0x27c5098b172ad2323e51d1f2ad5b2ec2ed36adccc87a6ad62feaf2710e14b7549c4d94b579e87b21d7f3b1254db1645ab6a697a51c51d1e11e9b4acce51a379b60cab8509021a51e9ba3dad3e0d74731833a943b8ce9b0a4a8489346d6c5ab62846b2cd0a5ea1cf62af7759d2729c95a4e871455097a8faaf4724429e9ea55595b4ad9b1ed41292b4a3e2965b61302a0981b08bd2aa8a52dd4912925edaca497a8fc96461128da1d755ac9aaaa52951bb9934729d579dc4c50a3e31ca75ac8b2ad4615951527a4a852d24ebd136a343850aae5ea3f59958a7a3f675164655c8b60cbb5ed734ae7a4f67615a869769ee6d7b4aca3842cd4a921a68c55554394f6106711e8e214bd4394e93dd4a4949675734ed59b0dac4550e5394729d2bb98a74297a8fc94c097629d0a5496b93d5e26c3)) (br 134 (k 7 15 0x162c326693a469dc4c186b51f45a99702a2aaf3d0a1887afc951547d3313fa4a3e5ec8e26302a9a8b674cd15292b147c9997a8fc4c8fcf58630d374cd1f44cbf9dd0455e262a56561a775113355e2e09b23c795e90b675d4bfa9893aeaa34f51f61893a3ebaa6cc32fe7739) (br 138 (k 7 11 0x1492935345c61a2649cc344e93430cd19a654b6928bd844798e55913336f249561cc97911392a871f3cb122c44dec6cd24b2719a50da92956155c4e92157531574318655aa666d854524ac7acd0453d62b692dac945565795b56155432a8ab6b459b39) (br 156 (k 7 13 0x1a2aa9172ad8a56d2b45d379e9532a6a1c5d4792c9c2371757c872ad4792d648bad6236a1c5d4151d3566d3c09d669365e9575346e2ea3a47451a2b0aaa9eab254d3f4d52b4ccaca4ea2ae6b5a7f4728b2392b0c6297f3b) (k 8 16 0x428eacd44c95ad644ccda3893d1ea651495a9ea2b36468bc9419b2392aae8ba9b3d4eca1866a27494fe4a49ccd8b8c344d492265159b2546e4655d7944d599d848d1792a77499eb442275992895976cd2c2a1c4c334bfaba86d12de5d8c9938c3c0ab2274acb262657d1758491d4d9b25a4cd4548cd295b5a48a699aacdd4a53e91b5d565294b59e88f2acc715952d851b236b4ab34568893a2644e369f2ad8a12b66d8d812a695d654f156b5b162a258946aba9ac695c9c2a52744b222a646336c22acbbbec4ca9947146a794b53558abaad5363ed6b1a4695d1447caba9a573711f2158651e4ec708748d376695621e271b928cd19b5953c2f45a6b251aa2aba9c9c9397691ac28dc4ca1a3633459346c23352762cb66b41))))))
(br 141
(br 140 (k 7 15 0x4e5134d43d89b13f5de264daacee3388f2ecab2cc639b89b6394e18e5395729d9a57d34ab94e11906a514a11ae73f4994d64d692cc62d13b788f2156f49b077713699b06c729d0f3b27c4f8a715d871dd5713f3bacf7766956605391dc24f4ea755e7753) (br 104 (k 7 12 0x18e5eaac9f30b172764e99a90e4c2ac631ec4ccbba7a7d5e4a67689da48eabe2bc94b344b6ef1da9d6c6384dd4fababca544cbd47c8998f3b55cfc15f254a68a1336394eaf8ea9e3351d9697a50d7745e7723) (k 8 17 0x12d13eb4ab691a3b3d4d48eb14ad23a6691d53cc7a9a47250a92ee8aae96b0d13f2963a898c5578c5294b314a59ab431eee2b8c68f21a6f14d4fd263f94e870775d98e31c876499a7b9d864932568a551aaebe05397713a0a5a95899668a3a2a6a8ed7d3e64d8527a66d3454a9464da62e59463d52af4b42a55e96d145e61a2a50db69775ecb39e917a1cec18b89a79322652d4ee7a4f592cd91c848b8cd9190d9da3e45d23564579269fa4696c7490ab33b335933911d629666692528445c9966a768ea26c51136291331542bd06293f212555e27e3a89ab55211d4a913baa6aa28e33d23a89ab42ad1759a9a9fa47252268eb159329)))
(br 146
(br 144 (k 6 11 0x13516b89a4e9aaaca69435193f50cd1478a331ebeb1a6ac3166be8af2936b63a6e5847327ea6966ab1564d976b5d16274728a66a6f170ab30e9b2b) (br 140 (k 7 14 0x11531c11e5db3463c9c58b0e2a59a7f472a28a97527f394b69eb68c3ac88bda515094cdd17b4a2b590cebfad651d3c27ca72654d4da2f63668a4b1f1551d175a4b5d364e5a5851573f8ed4c61a4e8bcac22b4f4cd3f63d27618b3534abcfc2857a4c9a227563151a254e044fb368f13) (br 100 (k 7 13 0x335495652d515512274125aa29454b43d932cd45ed2892524aed650c89af89ccf4cda9866d4d632a313a3cfca2a3a5152d28a8eaa68230d4f9491d25b93a491f1365e9865494e38d24b128e53d059a1a59eaea66c75459cc8c5d5599ca8a4f4b15495e51e2608f338de43a6d172ed9ab3) (k 8 15 0x4b6465162a2867ea92268ea2e44d1d27b4528acd919612acc75155319b178a94f5151d9fd24a48c35b5452cf13336469ada42b56952d6428d535a58648cb35a6268e85da5647b14a8966ada28bd8a8509228f2659a14f4d6a7694cca99573f4acc7945a4a3f232e6a48bf59e8a2a695dceda59e271568ca466a3a51d5789a5651d3f2d6558ab529458aa7f5327f6325a669133362b434ac4751ea291f5265259ca75598f2368d0428b5368a6619ab6b4468a662a4ae7e34423ecd4f5a3454764659ce49c95a959762731527323564a54e8a54fe6e22c7b54c5295f234ad8e13aaf27cad26556b1))))
(br 161 (br 100 (k 6 10 0x49ccd1a262c741cca99084f69a9fa472161891b0e4e4ec908f2a2aca429ed3557890a7a57d868995f23085559333f22657ace3aad) (k 8 20 0x12b61a843c8a3d850d5153749c6727d861e49d5f9665a89db0c8a9ed1724c9f54ab4144c23c891b0c9f2cd5222661aa54648b1423d52cd22657d5351a2e156a3a0850c8d595051706952ab6429e94914956c4ccd15b219a8568d2a8de57158451d049094a45cab51d249fd663a157492428916155aa65ad11521172aec2ba95a21d1742d2455a24a98a88693a63dac91a8f5b4ac2bd8a1dd42ab45c454896193b8984098e349848918e86a7a795288948ab642b119a8988aa7f513363aaca7a4566a2ac8f2757d07b2ad5ac714a93cde4222d2b2ad2196a64a4a3e5791d30caf56858ab4f66691e4f53248ca7cb454d3b96d6d3f276a28a28f79123d214f64621a7f1d0afa7a8a45ca792a54aac90a648f8e9472acbd61c544856791ad29f8af8aab5a339)) (br 81 (k 7 13 0x26c61936a91364194a57c6426e42b12b69191f0ca47adacd19ab697ebab0e2a0c52b49919b1fc8a7b234ce3a1564da4e66a3a59d4c2aea75b24e8bcae3227b534351f24f231364ccae5210e4d84db455e3492695c8e4339) (br 156 (k 8 16 0xa94ae4294c8d152cc9d9263497a12664ced5e8912a911864d93a8a8b348d22b115e4f52159e468ab449e88cad49d16a62962cd448baace90d3d5923f1d8a8bfaaf1d152af59a645362e09d58a7a3c929669234f22a59c7527a993f534b2d6d6117ab347c9ad25559d93d47e462a4b11e426d6290a2a548f31d0c948cb12f5372726668a468a9529e88fa1b3b9097ec30649a254cee425fabc0c38cac4a94aa8a2c4d148e6a4848a91569ec3467ab388aace62a1ac3166b3a45622c57e2333b4a458a254d2773f48cb34542cd3f8cc7532851294367a524af0c9a496686ced2b909278c857c844f1e5124889f5489a96a62c849509547d7591a2b1d1233d912cd276a99213451225255cf55591c9d328f) (k 7 12 0x1132469381868ec3b0a8b212568984ae4eb4a7ac315e9390aa454a2a14f615f62652a6489861c357d31e4230d1342889c653aa2ac449d232ac9d1de26958c3565450f6919665ec4d522a53222aa12a63329057cec66cf75927745276b59372727ac30a73995293c4d2b9082a62693ab695c8559516521532157632c9)))))))
(br 100
(br 141 (k 8 16 0x18123a44d4f226ad26c58c768aa9159579228ed74b4ad4a5a7a154b4c95352d626c1063a5eee59c5acbd826569a4bd59678cb182bd47c608c148cee4e1667b23cad57824a915993a9fb2c588f6af4ee3b3908f32cb0b8a92a468a2973b2c29eb2c9d9c84db2d572733b5a95d4e44ee5e9eaf40fb352d5369eb2c92a849dc4d833113d9d8c1918a10f658a82ac99533d3dd486133f1a4cd419cced3611e9312a5a9a4baac24da8450ab44baaecb8e80fc874dcf65593725d263387b569973b27c6291d5696747997235780de979d9ec9d982870c1474afafa7c9da3ecf89c842d44ea425a923399d9214d4b54e6624e64f19) (br 144 (k 8 21 0x83811f559514475235149d2d495618fa24d3b1ed5f4323e3e93657a4e8ee2424c9f57dfc49cc720a8a4deb2177a69d445594fa8edd42cb234dd3344d868e945565734ddac949459193b4f53699877514a725e268ed849d92650d8755a3e67d5c0ba24dd4b9d854d9d927a1a460348b650b3c6f24cb59d9452d64e9b169534f62fa46c356cbc5a98aa2a3e3484657d93a533b50d3347c7d24eaf56ce46793744d4b9d93baf83d90e2b47b4fc4c89b3cc34de8249d3330c9d986ad97c949393b44d235044ee4e97a466524e89a46a08d68a49c93a26a0a5e4ee47452a877286ea0c38fced312772744c4d8b18985561d3489a6e9794556d064a2269ca4e999a4a0a76aea6e99a72939dd7355c93c7d6ac11a721c9763cc1536764f89fe1c98d9c4c6d73729626cafa6a87279193112f1d27694c9e5e15f3b4be3ecb) (k 8 17 0x24eb52a493d14475271e4afae9190af5c51d46502c8c9d6a49cb1154792d541a2ab428ad0ae258a634993c942464e988918da5a663275a9315849156541a2b2c928a6a9692a1d3d1a955cc74dcbe4e47c92a7a97c9d86515571174eeaa9aaeaa2a9733899654942f4a132da591afa9bc9c93acb5d988549772f27a979234be272712f93b0c495654d64f31b48c325f274c67e29a9dafaa5c4c54976c32cb31b0889a45a92baabdb455e4f3518698c953f94889a8ab2954b54d682c119ea68c124ccf32e2e33e3a578c1618c1989312660a3734dd1948ad22b33b54d2f9f92e98b2d250954089b30d62ad0a9a9ad6e5d4f0b531e76a9a2f735d537588a2ceccb979339eb064f39)))
(br 96 (br 156 (k 8 19 0x17f334f5434bd21196cec6c8dd348da4a99a2e33c5554d5cd626791b174a531494296b9957171ed626790e22e5391ab121ece22f45194a9214b597c6c8da4aba8ab5ac85373b24aa296a22eb14f5214bd222d5575144127a97a46aa4ec911224f956cb1228547f224cd5b2d4a346d2117a3b90a8fa470e1469108355be8b127ccf13333ca74a62e288ce54cbc9dafd2134863cbcbf484e60f73b0b1aac5cbd33cab0f244a449992290e1d7d3e9175ad2f0cb9797f5322f6356cab46c97a4291b4897ccc8b956cb15b9799f491338b99f431365f9774bd45484b515691b9ced0e9bc9c14f219d935147532ce136b1b9aeabea433b9383ea5293af49390a94ced1f17a8f90a8aaa65ec3) (br 148 (k 8 15 0x30eabc4c8345c215a518b51a1aea44eaf270cb2854abac851522e618b4e159526648dd5353164e4dd41d4a7e30c7f8a8a590aec2464e486266191330c52c9d2124f15b8ab444d3b20d179993345d7617a4894a61a2b134ed5a9f89da3e65a957590e342af492f6264bd6155e7606d47d6752a85790cb6c65eabd764e49d6dba93b26abac9ea24ec1b49d508aa2b6f255ebaa8aeb272762af5d93e5696099a96931330cb9d3c93a9265db62b55) (k 8 15 0x30d3b25e9db0e5849721d7158d43b395f4eeaf1325e2468a9dc8c5491f61a9248d49a782acc3a483db3cc354ab499a7cbb89c54b495228654a7c8709faf952ab15a5db3e264f49b44c56aa4899dc6c9da9265847b0ccf8fa26454899f461a2693d141a4cb47d8da4ad2a556814b9da4f495a54aadbf848d9d2255b795a6e22c68fd24a92465fccb97c9c55d1f526be67a471311fb1ae2c34f8a50a533e771327652b0d76043ced5fbc93e97a46790fab4a2523211274cd21b48bf1de922f51255e2661889da44bd234d465e26d2aec9c97a772129315b195711313652a271b4853f691214fde426b695364eaba96c6a8a8ad26e213534927486c6a0da45ea6690969506c6890cb59557b4a6690dc522284bd22ecb4ec52d695054a61921505154dd257731))) (br 88 (k 8 15 0x455392f28e976ac852d0b3b9cc6c8e8bd5255749e72a32b28aa662d4c52cd4559c4da6e59a7b1b455279c92745692cb12705dad49193d745d54d938a6c9e7f516584ee7e98b2c98cce7229b5115593ce55a24eac94d1e53352ab53932e2a2472724497a9493a46af2aa5a952534b34c6733b8dc642ec9cc76764f89b97a4623b2f30cab23a48c8d461f4694e44ed4b190349ed2327d4a4d9e43d1a51e54a4905b1a4779d89c912c5498a54658655a46912755a23a875342ff2f47d27bc93752d494e68a49f273b2f22f33b60e5f6b25e8fd7c43a9aafa7c8ead64764eab2928cc8d9721) (br 140 (k 7 13 0x9da8291c8410a98c9d4b5aa2a90cbc186ad20c914c51d97a8c93a3a24c4754a8745d6acb1764f99e2bd5b1b0e2b0a9a5696a49cc32b62abd1274ec4751eb597850c9c30c9197a2e93a833925f214544ef52caab34d5685da6ca52be36a9) (k 8 21 0xc52544a98b5193ab497aa31d554585416355597d744765e579555464e92ce45655a9cc5423a7922636475464a479658894a40e9e4295123cb145754a32d942951daee95251291e4891f4ea5647962dd4919564f99f450a5ac830a94af1f4f22946531652251122ac52b3cf23108a629863d03e8d38d528f24912e99a6e93a46978ac9978d5c653151151132561a74448ba518d23c87929652915692f05d1c5618e9769cc6c8e9064f9868992252a8c24a4aced293da5e2728e895949ed69272b1d3457942892531529a97c8d862d6246528eb0c9da52a6a2abb49891b0cbf4f863a6cad9369d976c367ab5520516c68eaa4696184faa53657ab4142c32bd5a8904aaa4ab1e55a9115b39056c7513295531b1268f942a332d6b211466596b31)))))))))))))),
(br 113
(br 111
(br 106 (k 5 7 0x26cbb0ab5dae56329458d725a9665dcc455a4685a5345) (br 77 (k 0 0 0x0) (br 104 (k 8 17 0x1624aa5f3712647d1c972dc4f92e658954c48f274995d94e2f4cb5596e870fa6912a29cb7439cc5a892d3d5b17d3729e5e5652a274959e9914bd3124a98c7442b0ab2c4562af262a292a52c872545ecbe3a2b29ecc61a91122958ab5d85b8bb4b13a9505b8f4bb4aac52f8e8bb4ad1d8892f8aae49ea469292f2c53d13f97a7b310ab98d655e24a8aa56af9d89a96b3153c5397a4ca0c16b3195a4a915cc2c2f64ad7) (br 90 (k 5 9 0x10d17651caf85a33312168acec28e51cc53b85a2aa512292a62528cb1d23a8a95653a165299eb9) (br 88 (k 8 17 0xe29289da62898592aaf0a1a32871dd374a8a38ee95929193889557a631d28ea2a624c4a3ceeaa4c656214954bd7610e5597a6596532d2dbe9372fa5e85131215224593a538d497cd451d96c792e9da5a95098a1d3b4dd96a58e850d374aa631d9084697b552ec9891d9b9479ea5685119488ab9da625da5655296220a296a1c7729ca7adc5c4534384e3b94f5b92c12d4e6597e518de5596e4b8bc294954396e4b8f410b314f5212f495496aac891a2559128a4616b9) (k 8 17 0x10d111a290a32a4a86cc416e9bcc6222ee1aa51374be329893192c74a2857af4b7a39762f4ab4c497c6525277378e9374c44c96f474744291abb2962213b9bc762ab91414b54a4852d6b92f16f314ec9891ea5122d79289ccc4d7328d74a8a5508af2c69ccc61a2529094598a4448c957f12148a2aa4a4b55121988a5cc52141a922f4a592d1d730b2168697559e8ab1a76514851966253d3b0a12149d2553225a98add0e2150253cb758d2d4ed1a25f4528f4f4ed7a55c2caaa5a55a4690a62b6ac7111752156152e8a9dc6572555254c45f9564fd47a59474de4297ae63a2ceabc2c4c4a12552585d1d1d4dc2fd2f8ea2251450cec51d3f96a473185ae54b2b))))))
(br 108
(br 107 (k 7 15 0x1492573d2d627e7e45e8609c8757c9f42eae10a9f45d3f2983e9a3a92451d14e6a44fc75628538853d3d6f2fd573384daf4c931cc5132b32ecf725092af53e6389f5f94e5da3c2bf2b50cc8b1eb0a833f60d0b45e4a45ce2a49254a5a244adce1) (br 106 (k 4 7 0x1174387d274a15bc4c97c9ce1) (br 112 (k 0 0 0x0) (br 77 (k 6 12 0xa52d44bd371d4c95293a14f2f1fc8f498bd4d4c5a38ae24a38a928d9972f17b473d84caf4c529d3ec7) (br 72 (k 7 16 0x1f471255110715f85bcbc5bc5cc78988f2c4bf9392b05569554599326591e6508f2157a2dc8f3253a892554b251790d44d524591c64a989a250949284d1a28ea24a68cbd3fa588f25e9398ea591aaab4453a9e9f9161fcc18ba4ea1528929f5552ab313457b1d) (k 8 17 0x51458a232528492acb313442d2afc5d275894b98942aa9a2b5235151254faf45e96ac50b5314bd8b91d4f45ac95150732ed324793abd5b8b73d957130d127a989a29d8e852cab29d173453aa7c742fd7b274de4a9a92a44e2a8723a22658c953d27b1d04785ea110e4c97a7d8e8688fb1d4e4b2285772f0b21fd07375b8a12253e2726493f254f44788f2658a9eaf432c7b4ed1b52e5e286bfcbebe24a4c97b2fa7a4f1d0aacbcea9e93e64a3a11b4394e64cbcb789c558e1063a8b12553e5d83eb2d93252845b93eb512e3f93ec514e2f87d314dea794f4394317cb74b9253153e1433d5244fb1468983250a12ee5f13af89c932a89833d10a60c96d31d1a2a0a764f4d1525698ec562ea5))))))
(br 106
(br 147 (k 8 18 0x12f2cecf17a6915670adc2146f85a9627ea9d76b68d9c22f27e384b59795e22d9e4b25e46ce1aca22c799c42d5ebbabe29e5e42d4b5b99e70d8c5ba5e679c227f0b4bcb3b3d53b8edc5be1697877c787098c3b63c77253535b90d4f6b28895b14e8b1dce1b1ea470941384b5b3931434e11c3671d8e1c789b29cb52e5162bc933b94da98cf54c8b1dce1b1e6c44a9250a1a4f4e14357a495135a84a9f4a15ce344fe16af86b9795f1172fb1dfc859268d936558ab2cc9326d1e23cce4452d21453a4cde48cee14b0b54c932bf234b84b4a1288c625556912e56e2b621549a7a97531532cd575f15659a9615753adcbd0ec913f13f47adebe5782ad1659a1c2250e5398c9fade5e23c3194e5babe46bb) (br 150 (k 8 15 0x1821e8aaa132cb512a6596a9112a44a32bb09192a92aaa325a89129cb550542243551671b5b5492aa59c9467c34b1a8ea1a7abc4bc4d2553d4968e50d7648c49afa97d1cc94f491d2525a7899cf52505dd1d6b2de42a58cf9ea9292d3ec62ceda12242975212425b86e528871ed7664acc21d3d5251999911a0d9c2c79d194954f5199993d26b2153916a1acae491a1642e2e678912945dabcd6555634dccf28292a334742c3fabe9ec5d0e42d232ecb1a8f4f09b8bcfcaaa8e54b3e4331) (br 144 (k 8 17 0x1192ba5ea9b254d45754baa95d2a492e068e255254885ed553d315764f52524a91302aed1c9eb2457aed734f147a5873d2aba278792752e265522a5062a497488c55d867a5e5b95ea925c3d1824b4fc590da5a8a154a0cbca7a9125e8ba46a0a325aaed734525e4fd0610810897475782112d365955d4f49d2c84d594c54f6e2aa8a5dc53d51ca2a8f3748cb2aa3554885596eaf5d94f4bd933115e33c7f53c91a16a3abd3f156459377f17a6085393c69a3dc457d8cea4fcaf15e47e6c5ea2233d5f8d16e459377f0c24c8f2609537116e2a55f55418ae93fa3ac73d5343e91f2519e9ba4731046b3d3f23caf508fa4ad552215247cfd4b5fc50d3d9215f472ad2345d7713) (k 8 16 0x2e4e12a33114f5b8911d59f131526084896a60c950d46d29a784ea7a44535aeaa4508fa5ca3292ad43187645a2ec1898833249d226b5546622f5c333135ac9712ce961727095f2917657cc6ce51ca3aaacf898a925c5792e1828748d171ecce14e6099c96214c1274b25cd1149519384eb470a154531419823a9c3550a925e4a17b552554949497948a3c4d4b4f6629116797a8e18d6e8baee6745119a2a9e9892f899318b9c2296ac9c3471254de2698d7d0b45e373f))))
(br 112
(br 107 (k 4 11 0x37c95434e4b12ec92a3a8badcd12744eae521) (br 134 (k 7 14 0x1768ea56b71550a152aec9d5bcb45b90e9f29c2ec9f21cb7978b12cca329eb725e3717152a898246c57cbd4f2f65abf12b27e36cf28697a373f12a674c1528ea3064a50d4d274c145c60d7c57ced0b958274d15ba6b4522e9dd444bd6e4794e5fb063a494c1b1814f6797adcbf45d7727053e5a152a5ae9824b51ba2aee8eadccf97a7e2a4a295260cbc4bd6f7725caf4ee4f33) (br 142 (k 7 17 0x25e3b97eb54852d16e5cada2699d2e4246925cdb56a1325aae4ca388b54d66216a3a92f1768a4a2e45aa5e9acc4d1494fa16b6116b4925f314950a468b518223d295ad245ab45254ac6c0464c50e57cbd6e2de4e4bd7e24f2f24d3d27c5ba1d2d484928e6bf8baf413a5aadc256b71ed6abf2bd3b45e4e6794749d4b2f4959785ecbc5b90e4ba7657c9e6719) (k 8 19 0x33cb717e4c59f1b15e9dc9c16f2f8cc844bd6e9c94913ed12e636085abc65831714660c2c49c268bf25d8251c5d0b46e5a0da4fafd264651b5792d0b796a9a6511796a961224fc5e7e9ca66909278589b49e367d14e57ae56a49d1b33c58aea4b47d49eb249e5ebec5c67c2d0a14b2d46d334842e56a67a430b4688dad490a34596429cdb54d4ac942b32d535770af97a4b1b4856e25e9895f4be4ab74864e16f2d12f96c6d215f82be4b273061649428e4b1b1472125e96a42b70b792afe2ebd0b796a8a60a2e999472f54525427e5a4997a4aa731792a424e44b64a90982bd85cf44853f12f4dd6e4f89f24d5e51d3967c6d6b35))))
(br 141
(br 98
(br 139 (k 8 14 0x4ae8a264b636976bf28c9cb1c49d2650d2534a1ccde763257a6587f4bc58a8a9093a9f13e4eafd0e324932762c5267d12ecb2f85aa7c60b3c5a976bf34c744c89dce5471463a96658c75310851fca151b259e43826553452d42732f98a4a4aa14b3a6e97c5464c345a90a86c753e21cb1192cf4ba6c9f92aa794f58aea1fccbb38bb184aa942468c2012225e9422d2565d8a18e90c9ba56147394ae1a8e96436952b15f897ab265c352514525f3917f159b84ca75153049626e92896c11e6ab1d0bf8ea7f4725292a1a142c18e9d58e444519844468a928c986aa4254bf28d4f8a9b422487518a321cf69d4fa944c92124d6223a64c848ea572f2c59e1267f4391524258abf1d2be9fd1d8eb9) (br 103 (k 8 15 0xa0cac95accc72665aa1a1219ba5f3388c749a97712e4fd1c12e9ec718f2f4de6619ca90f69f3372b4c8c749e4a05b638769fcec8ea2a64af4972668ec44fa23c7f2d4992c49ba7c9739c4c4f992505599ba8e4ee3a98a4ea7830aa4b1214c1928428eaa92cca32c4c13e84762a9096439a425891354a7c754ca6c8ca2612ab326cea1e8931fc9b258b28a86392f134463a22a88a4cb3958611f4b51c592b90f2225315aa2a909624ccb55089bc5451926a3ad489a1a5349458a168a9267d429251f440a14e228e9bccc7d21622af) (br 95 (k 7 14 0x60c94b321b394acbb1392ee2a93932a7a622749597a7d2831114e8a868611c463b04b14c64aa509ba1d2b2567d8aa1a9296b1d13b9f89e4dc9731ca54f85e84b50a229d866d83c9ab7472db1d7b4ad0f1311e5188f28d265a962af) (k 8 18 0x1a2308fa5aaee85484a34f99d2342c276268cd1c658a332e82a78275574fa16a3215a21469f48c9332d6b372268c9314869e23c90b2e82474abc4d1999a1c2d52126eaf53d3126e4c5375493aa509d2f6fe0fa68933150c24c8faa911e9d2d42862a4e96b8d97c4d3e16257a9e9893614a6328c47a6e269f9f84ca1c9309dcdd3f53d5e988af04b97a1d4f26d3f89a7d064c49d96a98cbc97d3c42e8aa7cdc5349d282879792fa7ad69bc4e7227caf48c889a25aa622d61a14b3721e272f1159bd7c4e50d5253197a424be274f21a89cfe3a2333b24a299325ca222525eabcb929633451a31d53c0eabd2951e2955e444a2a4aa94e48ea8b21076518969d10a4cad53e4e42d53e5894b3513343c765f13a3b1c1f51321c4b53e7241a3a5052528e95a82a7a4a5aa4c514b59cc2d5f27))))
(br 94
(br 134 (br 139 (k 7 14 0x2fc9513e6397e4bcc72fe628714a4c47b5f9cc2ce9792aa54fddc5248d496634f05190e4a92d4565e6950b50ecea7a7d4a1312867292ac288946a55fcecac90e97962659464bd6e285556397f1d142419468e86f4fc8ecbd6e2750b544a34752b5fc9c979461929510a8ea1cb14fa6c608b128d36cf) (k 8 16 0x5897e469469f9d94153d2549a4685b1c51a26475135fadc4da3a3995e23a649f4af5b8af2269895e8e962c719cb7a7aaecf15e4ed314751326caf09b5295e515495355559e268eccc548a5ada2b4f638a7a66af2fccfab844d3130d046f2ce318a52bc54c4d1d63966474af4f99f33438b516a2d5138d0af5aa7457c556e22a8e922b768cbc9591d2ecc991b1e4991d6791597a163091320c9b12f48a26b708f4894a89afc48962af15ecf5a8c7a5eb742c61052a74894556eb533f0e095912b7adaca8ad7c67e0c9319e5fcec5fa72529930b9288acbd5f42d231225991a5092549946b71dc5ba4a51a3da327)) (br 138 (k 8 16 0x91add0b4ec92a868e93b89b1c6396e1495563a64adc5c95e6717377172c7a7b3c5dc878e91d2e59e29e9dd54b3578a7a874b638b92bd3b16b1d5f90b4ecbfb380fb612fcd1525422827d2a4bfaaadc2e96e64a3acf1556794a64cec3455d5bd9e27370619b9822bb1d07d5b97e2dcc92958f1311d3e8b7326279123b855088ecdcc95c887294af04ca869eb9958b38aaa7cc963a6f132aab5ace9bcee3213e95ace59cdc5c9454dd5e8c87d28626b768cbc5a943929a24958e3463a5bc494a35b90f5f5de5629436a4aaf5dc9c307378e9769386793b5dd4aa7cdc5866f1daa850c7527958955654f4ad27052a85515fc744fa6c9393689a48cf47483324979462dd1132ca35f8bf2cd2f67cad7227c792572f688b0a4e5cd65752fe4b17) (br 142 (k 8 16 0x2aa5949d9badca7a5e494b9284a2a435552e8e4c66ecf12f5b8ae51cee43a6ebf0b95268e2de7e97931524b99bb1c2a2950dc7349eb20ff591bd0e519314dd2797a42214488fa52a541eeb28710eb12763e90ea30b12758d9ba572f263214f84aa575552531163252e59e2bac9a7242cc49cd2490ae5270aad1eb2baa5325638b9494b0a4a248a638993659cc2dccb39e044f26e3ea6292ce5275fc5caea62999a311) (br 146 (k 8 16 0xb59726497f370bf9badc5794a9dd5cc8b1c6396e5ca9f4717552e8e31e7264c9c4fa42589655190e6383fa8a2fcb721512389a2912ecc9988a2d649531c9dac298afd4a31d3f2c58333c41a6295afe4e2aabf28ab4abb5915daac844847f42d8e147555fdfcc94ad731714726f0b638b316e4cae59e18f2ce8eb7aaecf12152e8ec79d9214ee7e15d50eb26056d594b3a5d1c6797f8317f3b93c64c1a7609fc58d62344398d1e9dd1d6b08fa3add8e11e2ba8f1647d8c89de2e96575816e53b59549aad1c575814e68f6f04fd75455d68f5f33a31eab4f6794706312e8ec1e7423d6e63e2c2755b5956e7b0ced1cc94ae8aba98baea72cf4c64f13) (k 6 13 0x4cc97b4453eaa95b0a68ada4ad932a4bba2a76938bf33c5fa42691466399e9092b5f9fc95aaa5dd1663170c993868cec872bcb9515279bc2c28f3363aba4cd5d9785dd764e49da319)))))
(br 134
(br 104 (k 7 16 0xa7274519920cb13e8a988a79dcbca35284ee5ea517c554a797a3aaf5892f2beae0b54f91a8e96264cbd57898476b627c7b998b544cc98acbe9ec7012d4a4890a456d28898c8d1465eb70c149a46858ee4792e48d0b2728ea56935789125a6314495a3aa55bc9c474a34f8a34756e2cc48a3ac12d4b71045ba8c5b92e6b52825c9f1d50a23ab727d6a25d3aa526d6317) (br 100 (k 8 16 0xa328a231321d1d09d4d854a728acbe261f63a292ada2624c7523d4f2f5293b2c5134b56ac70b35389d8aec1a9cb553e5e16c69444f614e5aa9f2f49847982a72d64614a51a9e1653d234b8d1a5659a1c9112a2a8ca9a9f48a88a8d2226f0fb5d49496ad56f271672a54a26ca521c7f12a970d249a3a43a7d4629c4bcafadf6753a9442e5e4a9634f14e4d92229cde29d0f2713b539631d14f49ece8ea5d8227c2ed3e4a94627ece4bc9f254a337ab2a54c46096abcc74515594554a60a3a98a1c9765824d2a4b64a8a96b2714299af31d5bc5c3049d4d9593ea6227ea7cec5389d3ea85118985b94e58a763a26ca1475134a96acf) (k 8 18 0x49c9d0b07e95a268e849966a721c8f93cbc42aca9289353d2f8e8be43a2613b606c2a4ab6b6a4e89a9f390919da9e89cfc9790e89a9e48d5449a5e274c64890f1d52b1c29e3a4d859d7648a572f122b1316438a15d98d6dd93142bb48843a173b9c9655052f95afc9597642e5e589394eecf4f0bf5a94624ca3488bf5da572714932d3b9789dd44b1275652857f1d5291d24ea792f8e922a56382ec6f5be76bba9ea514a27c9d914bc5c245392ed2b9787e12a4294aa72bb3910b53522b5494bb4ae4e245392ed2b25ea6a8642d519c9394197695c9e2e2ce97c5cc74fc5da7295c9e9e4fca7a7ebf12593d2c4ea9258a6688cbe3a5042d53a8aa845fd251189adc0a12c53a5a91a7d1624294246a6ca7a5e46a1c5cd3b4d565545113e90e3d8eaaa44e56cf)))
(br 90 (br 92 (k 7 17 0x10b23a8acbc8ec9c95a6e98a4b171155fa4289b1c3b89aa3a8a9dc7313a934c8429dd5719d173f8996392f4856622a935f9135384bd218ba2a9331c2057e9088189a9d8222e8aa4c4aaccf6cf06f17c7f8b88b9648142c6e238bf51d1363885afd1353a9453996c9) (k 8 15 0xa519f1326c226b733d224da5417ea527665acb1d26d13929f417f374ad4a22aabade262949b4c95544c9167a842fd3731d4a95a4e12da3c9d1348937190cf2cc8f2564e24b4955d3b32e2618e4fc5d3645d4a2c53109f8ba6ca59688b93e9b112a58a84da5444e4a969f5314563ac92bc8592622a96a153e12292cc5450c7a9296cdd5f15031cbd3f9aa5292c4c4dd2989c756e2949791e8ea449b44c8ca8e92a9aa2a6a95a268aa3aaf93893a76a29623cc65254744ed1d49c6b97c542448d2956e9d8b751d254753f13638b12948e88552849a95469f19652922b712758b1e2ed1)) (br 138 (br 104 (k 7 17 0x13b1fd675d49f2de2e93a8c13e5b9f49da9f2d2766ae9e5d9ba4e8ccbc2dcfab7a4f13126029b6995a5b2f4969eaf2e51d1375783ecbd96a4c4c89a5f3f5b8afcac5baecc9938b98ba540a12ce6f2f03eabd3f136389342e4e4be2e9d) (br 100 (k 6 12 0x4da551d1131314e1471729d42536828888ba85515052ab9136898a1545415cd542753389a4e42c644aa265cc944fc9da6ea344d8e4fa5e28c950e28894eb94962ea5) (k 8 17 0x1394ad9e292952ed6f131764d98f27044d42cf13750a2696add2a14695b684da56931d27e265119ba9226a37b3e2609d579968b94e88cbc9797e214c14ab3e564188eab2cfaa89d5d836a8591544c11f48d4b4508930c2c1abccb3ea5a46a0c2d73749d1729f2f9599c4b4c21854260c749ba5e8ba22968c12d2a4a84af2872d4463a9d5bae42de264d84e99688a5a4191ab72ed72a911d9ba5689a4e2762fc8d28d118ecdd2b10e5bc4eaa22f1d2345658d8ba5a93a56922dd1349cc792a3224a51d656710e4b97645e3a09649c5e56bf22eb3aea9ba5e2046d5fa26a713a968cb4b5118e846a5b5526e89c7506b725a45c97a973744e3ac75c92b0b75c95e834e4bb54a949f))) (k 8 18 0x12724f0b16e5892b1744c6396e938a94ecbb49cb7a4ea2d645f8bfaca4f838b8bf52ca5ce61649e26c122e2a57e2fc5fd55062b31744e562fd76b909bc2d1363825d6285162710f2c12549f8fe2753ea327e3f94f838bb24525314956e5d842b3c7b2dcc916e64a5e90cc49debd8b07d29d315256e3a8f646992a125ab0aa2a1a4298a4b175c851c5c2868a2165ab952848c5c9d0858b8c20fa30a85494c525149a28ea4294a92c5d3ab911724a2fe2eb94ea556218f8b292b6a8443a5e5396ea513753d73595429585cd0e922864dd7355095aad249f9295fa5ea1528a198ebf56459a764b17608c71ecb72ea978954892f6093b4b4a14ec5da212b50d274dd3ab926f6d55452a66c11825889d5155d5cd253125e6089bb1d274eb46231d))))))
(br 133
(br 138
(br 107 (k 4 6 0x1a2a58a2af52d5bcbd39) (br 147 (k 6 10 0x9916ac1444a4a2292adc5e9722d545485822f4b92d4a2b0489a2e53b452192969292d1486232b0c729d4a5c863a9622c9) (br 139 (k 6 10 0x1412724296a64a8495abac10e295aea429329298253d49496733b1964bccb2de565153b61d9f4fd064bc4acd1aa98b25164929d6c632d92b9) (k 8 18 0xa7ce4c91395e9929f17c3e85baf6c292acecf57c3e9825499267cfc5e8a28aa27cfabd32d6f2f0b75e98abf19660a4a2f5379c9920b75e96a68a7c5ece4c997b1c67abe33e7e2de5e17b393258e692565a9829ca9e8992b5392e13b4f851cecbd64a732f13997aceaa9931322624b5532677376384bca7cdd7a68a0c44d9f58d4f5ea7d6ea514a5b92b58d4f27d3b5e9392269f638bd679451b51333c4f93949626c7628c768a1cbb925505139ba7e4bccfa795b52d6f4940fb114864aa09334504ccde8b5f5dd632ee9bcec5ba729dcfc4c95d5b91f4f5e921314a12056a0c59b94e2aa95cdca79d92b67c53d8e9f2f26e9cabe9f93faab1da2af27e9d8b79789bafca725c5291a5eb1cb733c5bd3c97cfeaa22253de4b54954f0bf4394f2f222cf06b2853f97a6e26f8925ade562dc9794eb196f1132d92b9))))
(br 144 (k 8 17 0x12524a50b049298251996b92bd2d139a2aeaa683e9329fa82c7152ae9829cc5ccf899175149532d115c911579395346399ec193898afc21e269da3caf2e4989455ca772f15eb1a765c93b97d5d4f2aecf0afb9962245395a44b3258e0b5bc96698d1cc9a58c7a0c9c0c758d9f5fd1d3b33d4f898cf93973179292f4fc8ca56b919e57a7f3196af44957e9799e33ca1a7a629585e8acdfd0e2fb1d4f0bd5fc9c4397f1733e2649ce631d724953d13e65d7f17e5e5f8b56794152e4e9fa8c5ea3c55b2d5ec513146449c957a184975c892af4952c452d3a4aae56e17992af457b151ed7) (br 147 (br 98 (k 7 16 0xc12d42cca98b6bf43a2e5a85893a4997a4ca1c5f1a58e16a3eb1ce6146bf21a928c13ab1d4a079589426896aa0a62a314a41a3d1157ce45146d4396a0a958c94a523d1157a2e0b552d41929d54915d45d259ccf53163d1c438a3528a7a1cb967a2e1b59c96aa3a62a323d1157cacc9) (br 134 (k 8 15 0x125b890a2dca14aa4453aae63a9425ea9adc8f33eae295465cc8899f5fa287d214528faba90a9114aa74958f390a1446d2444a2c965b2b12b5b98217e988d691227392272b9289c9832530916262b0a52a6aa695ade2ebd14a91848ce52b5b94614e478b75fa4429cbf2867295a9582b50b52f6722d5399785a8a55ece52b4785a55f39888a560a2e2a6b9b22c393db4ce49ea5ac3cad6e2ae2e625abd8b57e72a52c423e727563b4497a4a51a22254bd608bd9c96a117979569fadc6f1dd1123c4e96a4a902a712a97488d12d447a62a725c4bc5d4ac9) (br 90 (k 7 12 0x29b134dc4e6564e692608d12469a97cb5450519225fce65b3125eb90ee11e598d695345222fcd233c4aa3cbf1395eaaf133e8978a7899468f2dcbf5294b2263ca14a3264b12544795331e6259b455e10a499329151d2b3257325) (k 8 15 0x185594fa9891657e2ea78af45da33905ba2ed1506732d28b4d098a2e68ce451672516634f193239ecbc4b56e33e2e2733d63b049bc4425f2d4285f9f49c906488a795a3c5a4a2cacfa1a4cb79608609534717f2b5c80be8516c4daf93b57e5ec723ca7648a3df4c95a455d5e5f965326d23258e06e68d95472d0f2bea82968a3a254f48941958cf64d145f96251549584652c4d19e85fd1d65506273918e132c74799ec15e839912c8cb55d14f5e9134514ac1468c12bc1ad4b214d12c5223088f2fcf260af52a2c44e4832452b4788f4ad1720ca7c5b0495ae453b245b8489148b3451e2c448d1d634e4c9988914e52b59af53b25)))) (k 8 18 0xa909ca3d0d60952c727c4958ea704ed66c79292e5390d25d82b10b35542ac358ed113e4793b53ad45450aa28cb2858e27e5aced1ebd1394acfa47a1a4957a43562ac89cced6abf1255057a5896ab70cb535258b9175b9175f99e1cc5fa233b9b85f1cd6322e86ce67e2fccf196a6c5d0d43cc44dd479296aa085566ea3c945b946b5a282de4a5acdd3f9893721a5ab1c9fcc5a2af28e5390614f172fe56146c729d9217e67c9459d2fc0aa31750467a2e9fcc4928a68b9a33b5e8bf2acaf33d6ab92562446d55d1709f2be8e5c6ae859292514792d252ba6842c95494f65e262c92dd2f9c8a8a62c929a97b451ed7))))
(br 137
(br 144
(br 98 (k 7 17 0x24e51c2fe8e9fa4e8bad725272b5d3532bd05fa46bd4cd5c27c7f23d7a9397e1529b67a8c67a7e558874c9355f91e39a8449d46af1320af26d3f4748d8e558aaa6a9ed05334dd67678ab48e4e28a929764da7d8f13a3eafc55536cf8bc445f91e50a225584ca4e92a2f11136a167b04aba7e4c8a9133549769b31a58936874f88bc74670b13093607ad59f5529f6383089254a7d5ecb) (k 8 17 0xf647972a12bd111425ca22c11822acc933d72b513e45e766595f25262a6a722e53109f4af2a48a6220d728c956aa556ea45c8ba7757183612aa29ea132a63391578bc449ca2245a2850a6eaa91e3ec44c13a84cce45fb2cc14a84ad6356d6ed98f69dd1c27c4f98c4b4ee8e2b69dd1eaea793123ed651d5b5bb1c146bfa389da9695937474796b58d3f35a62a7b3cae98b66d6ba389f63d3f53cbf2dcfa33cd64fc7f2fccf98c5c5783593619a3d31678f62b63d97698d1d6ec1a2e55c9e4a2733751caac5d3f1392ee8a3acf4535429ca22651374fd175e68a7118207f61e2e9f99ea162c8f9ca542559688ae419672a6cc63abd2765592504ed356eb93059e4e4cbb383253e5797e9db2c9ece66e29a57add2548e4f15))
(br 138
(br 107 (k 4 7 0x5b91e6297a28d419dcbd39) (br 147 (k 6 12 0xc15d8ce07dafb44c115fa6af656284b964adc17ac195992cf48c4acbb3256e1832b67c945d837b1ccf2dd932f) (br 151 (k 8 16 0x13b2e4730a12f53e31a56871324291e1976718c28d3268a4b2b27d0eaf2d695a764ad3b17a5ca644fb2d5f371922e55ea7125959164f8cb4ee6e33c9f53afcb995e06f3463aa523abd1a237b249c92529cb52e5928eb3c4ca7e7627264b3e918c99f96c10ec967d3f15e76c1a469bad9391d4b932447a7d232764bb582bd9f6b3581469fb5a46bd13e43897734581bf0e9fc74439235ece42f5322f4855094a18c9b12c5315d5268a7d96c712aae98e6496a1f5a25c98f31f5b08cab14a43aec2a93f35cac5da57ab31e5d9563253f27f2b2ecd79d5e820d3f958ce6b0ed5b2ac68aed5e2950d07d1a53ebd2a4b51428eae45ab2596b7) (k 8 19 0xa5996bf16e22c9b2728eb2cb763c8c272c74953e3dcecab14f95a965257308f21e56bd2cf3b608a6caed61f4b72bd464ac5ae76a495e5a8b56496e5ed3e7265d6d0c99dcfc9fdbe4acf1495ccbd67a469d82590664b3d6eb58cf92d7c4ad1d3259e9197e0f6a5a0d4919c4f89596a6892c12f2b31dabb5af6a58f6830963da7cfa2bcce27caf5494b5fd356e0bd3453e43c8c27eb5a467d8e8b53385e91a7d2a4a54f992b716f91a76bf658a795e9fb0691adcbf2929e98ac1b3e7337))))
(br 107 (k 0 0 0x0) (br 156 (br 147 (k 7 15 0x689e467a84c918f235f53729e99a2e68a62a488ba85572f4af9e92323d11b296555d4919ebd2bebac51414dd8b4d2d433d2362ac21a29d48e93351418b867a6262d6e8f250b719eabbb9494acd144557317738b82f58e5395e59d579b22cbb15d9f98e45d6e5f0d) (k 8 20 0x27c3161a5ed9c4d95e6584585625dac3317f6bed66b26c4de6d5b07d4598e5e1735055d86a3b2f9d947ab865cbe9e12c8b29e9b32cb999645ab72f10d4765f3b43b1c554278c94f98f0d192b54d51d97adca4a7621a6297b6718a9da3a6497a5ab1e5e23aa7b1531524a5c968ecf2aa1965dadca72561d452c44b76fee6326aab4a7c5cd554f94faf17a629bc4ad825b97aaa8c1b49fca4a9ab98c12f6ab6f17a88864b0536cf8696525e2f59f7318268da45cc9d4f8fe09d4fdce5e67b167a4f4264b767ade5765f738ec5c1969f8b96b6794f33d9da3862e1450d8467cc63a16b62a3acf2eeaaadc2b2a29365293a9f62b5e8e9553151d67c5e7b37)) (br 159 (k 8 15 0x29cc718e57b2c53cbb4ae1aaa972a4add3d16e65cd40b72bd57cb16eb18fe47acea39ed962dd6731eb622f0d466772f0658bb60c5c60b3c4acfab72be1a8c84359ec1294cb2b72f9ad840cbc5a77172bc65b1e1a8cd5c17f9da57476792b51c659972eeb72f5b89f09b32d3f470a323d2f9db3cb763c942562de970da6a6a628b719f412b7834d4518bd525650c74b56cbb5b95b2ecf747176b293717929630c15a54992a7a9ad6e5f27) (br 147 (k 8 15 0x246a7cbd6128d4d30488a5e11e5fa445faec2aeaea894a52e22a2cad822dd11305a212fa2adc19f3345cd1a2c44274a72c68a9e94ac164c34608b70bb5bd2e9a518bb97ad42ed6a6490d295822d4af097ad6d29bb1abad269a19ec1346233519e58956ab89b22d472ecab3265e18e54a1b515351726ac1296ad97664d1622c510d5e97211ebd2e4c5a08b92ecc998886af4b9489a226c8baaca399e55d2d5b14fcda8ec5dc48b95ebb0af67557a3a2ea0cae8a09d5e488aa61a5ab24d1316d22f50d2b6a5d8cc58c7316b633cc5a5d1c5b956869165a62ebbae847a74c55350d11e5a92a4ea1a62a14a288fae8c7628aed7d17176aed254552e1b11117869dc5aa1aa789e9799e8b91763af58325) (br 155 (k 6 10 0x18e5799e54c442f654e16234d304296c509f3258b4588cf4b528a16eb545d96284cb608b5d16231d) (br 139 (k 7 13 0x2ab5d22297d14c104f567afa83452a62213e4baa59660b14b52d2ae897a14bb2565daf4c95b8bd2c4c93155d18aa916e63ad596163afad34518b51576222dc4b9fca75bcc714a5896e63cbc25ca74d99295b3d830d15d5eaaab985e9fc9d97acf608aaabebd5ccaaae73b978972e65398263cbc2f4d148a7d971d) (k 8 23 0xb751c8697a62d9da30ec475552a56eb398c5eaae5aa8e5cd5d2a5570335e9a257aec4b28a54b2d6e9f09f18d6ea722c23d3665813a5a95e6bb58966f061b5a2c326d69b11e5a95e1fc8f4de6d5b978bbb4e37cbe7625f452a4ae12c8b23c4591e35cbcc626b2f32ece54547ab8b9a7631ab665cbe9e608ab92c4fa9e8b66cc126c0335ea6f372f147d9b2c259774348f59e5eab92fa79973b4395b0a997a9ecb5bb1ca685aa925eb04c5a3ad6095a96bd4ee8a11ebd2d458b16ba29ebd4ed83479294547525574574c19289f3063abd889471633261a56e6b670338af672dd56dde8c21c5713ca94d96a474b525b1e5ecf)))))))))
(br 147
(br 139 (br 91 (k 8 18 0x48d3358d4324aa19bcb39214e69eb1a6610b2fa1e6c19d7a549a2215925c850c754a4f172cf0b564a3abf91d4fe8691eec9e89ed3d5f4389133ecf8b10daca621dcbd9e8b55882da1c5d1475ea543b94ec8a8c5e8f24ad9c4c5475ea9296cf45c94aa48b688ac4de02f92c3354ebe871cc5897aa52e47e4c4d7a22a483b4b9bc9e344a52d2ab96b592b25a9724f1e59122b6721ab1a7837c352d4951512252a8e98af45e922a92d4b122ab95f896a871d2e59f2b10a449a25a8fa338a94397209d2150f811e44495650a944eae4a92c4b51152d6beb3967a7b46566b0855e86f33d2233a3a5a9727b10e539061829d2c4d113a4c906bd2d4730439ac835ea94de1f8a51ce7ebb) (br 99 (k 7 14 0x2877f53d0f2f17c1ba526bd4f29d29978f290a7acf13f29cbf51a72d385194ec958d392fe5e474bc98a59c9492a3b6124a8ad2431722b2cf48c8c94fd51b9c36fe4450d5344fee73917fbc9734651d6297386c972e5056923b2f1394752f3dafe873b13fbfb4eab88eafe860f73d265114de2c6785890e2f6425fb0490a7b25447168b) (br 95 (k 7 15 0x23a36af4a9244b14c96a5ccec10e8e8de90a658a5a962bb14392a232b0b144547a190db1a462225090ea5125b08a54551dbba4ccf05a90ea5b099e488a533cb3379627b062c75395299e5c8ee7622234942a52c57624aa6a1ab4a825dd0c505269da22678ac51e8a21aa5314cf2e6ae3f95b041ed2d04a9bc6b1ecf244a4ca92d54a0d249a94cf0ec5299e7b6084ad7a6f1accf1eca94892b5c916a3) (br 103 (k 7 12 0x2649fa8c2164a4ecab12b2b60a22b92767302558242b2686d38485336493b29d069cb0464a723cc4499978c12ccb110a50a22c504597c471ba529faf5469b12d59d3d1379b22c60a22abe2c51cad7a24ac12656a91) (k 8 17 0x1112aca303fbf8ce314f64ca223149351915b384d8fc55936a32f83f1a47b2651164ca3af9bc42957969424ad2626cab2ec50b14f64cd3c2458255a7a909762c53251862c950d9dcfc588f24a89792b2d0f28504f4ad4aa105754b2f4fe7645a56930de2e49e90aac53d5f95a7655896ad4a54dac58225e304f2a525e90a9295c5622111379265cb248b4ad4618259972a5173154ca9c518f62e451a6c910a61329b4ad46a1a9cde14360a9cab14c7b2648694f3b0f6bb9f9dc4c8a1a3a50b05111729952897aecc1324a38a8912a48525e29a86aba4ac128e1a14ca31362aca6264ce51a866f2fe29a86ab8f64cd3d2e87))))) (k 8 17 0x444c917e2f4d13168623d3f0b2d753b60af2bf277752bc264c55d53a29d6a5b8bd60cbc5753360992305a22bcbf5e98b118cc749784e92a54cbcc15e98b3d0d15ecb535091688d1a18d18898a5746b14e5faed822f4ea1652f5495b93f5397ec11a25258f2f5832f182629a3118e83d94f2f14f1112f44522574bb29cd143add930d05797ebb9784b65ebb5b829e5eb058e53c757f1565dade861a262d0e2214f2f10eb74459315))
(br 139
(br 107
(k 7 13 0x25f5d1ccbb4e44eeba9ca8cb70b1325632ee566345ca14122b942a42b10b15949dcf50ad11714c50a4ea42c99285c88568c95462de5e32444962b728e732d13b52565a1a7225e9ccac5257a5c992b2d0d6f15)
(br 138
(br 142 (k 8 18 0x19694a72b8aa73757c5366e65921545737928697a76659515cdb4a19435465ebab446797e62ebe4852f32cbf9bd84659635be5ea697e1736134551624c12d65de3c4a94eb6a6f8105fda94ebfadb732ee2de7e3453e5fb2d6515197aea183512857ebdcee875525e9d97e304d113f90a5e9dd557d57e874f13e67852b04b5052b0551a1ac25bae4c55fab34915fa1aa60c1bddfc64a4236d0ca34bca1dac4fccee65cd2f17b6b2ef1e2fd2f1436769f7b4fc5193e5397f732e6137734fccc99cdd696593932e9229e9997ecb28aa9a9ea8cbc5eee6a2a43439dcf4a4a7a4b53d33d822dd7e536ea2fc9929eb74ccbad7caf93f875f6861a2317024dd8767d6fc7af4a8ae2c3adeb4cee5e344bad3ca196abf4bd972b) (br 92 (k 8 18 0x11117f25316b714a509369093b519264696a4c84c94635996a52548d146bd5f8852f511678c144499234a35396324ab5a5f4f5649799e9fa9f3b525330cb5ed339da9f3d418bd222cf29ca794e4b96e67a0ccf5517e4bcbf2de97d150e2fd5f5bce65bd5f33cbfc592f14d4be8abf33eee19692a5f45b68bea9a5e93a4965ab4d66c64bcbdac65eafc5fb3e7632c3f96b5924a6b19f25d9692afd2fa7cac25ca751842cf4a34862253c4a93b6b2ad6e14d495594869e9765b2403f1ed673fa1c954852e2642768a90c457ebb) (br 157 (br 67 (k 6 13 0x13920c978cea1946c918a4a844942c52eca92054a2949d6886590a4c9465562451a2292d757a9f14a5fcfe2645db2e9e4fa5c2663faba40b054a5486096640a95a2a70f6979961ec36b2d7abf) (br 62 (k 6 12 0xa14948352d54670a586a4b394ac2fd4a2953e33a7295b14204c71d4a14ad4a4fad41424ccbd212553e28d8e528559ca56bd0b54f98ed1) (k 8 16 0x1075916a3ca42aca7c9ba429e946c721a68a9c4f94e67db464837b24ab539896793e192428f25aa7c62b3ca7aed1413a6f64956971462a453344b51f92528cc52d6ba408a32a49fb04d14b899b04b3344b553865a7cc94e44fa86cba6ea3638a14444be1aa1942514b263b04a9256b52f57ea504a9fd4f4fd4a2a4a514290af42f4b352b453e324c1678bd314529a29f3258e21a508b2c12a4c7272bd5f95410ac91d4836798e48479254b54f92e17a5489ba8c956296a9f1fca731c27d8a5a97abf5297c304991f9025192f0dea325eac8f2518fc889a23c946552053e3b92f28c205469f3f8c12f59e25f4353d494dd8e2552e2f6426914a8692a6584b98ea533d8214a6792ac15a89f48479254cf2fd7a1e5a273))) (k 7 14 0x444c928cd12d45aa9c4f992c717668adc62a4a60a22bf0a15da72959a2284c95044d996d14f8c96391132cbd5f95412528cc19597688e7d7e538a42ecc96088327cc950a82325494f5234ccc188d746492b2ecb55b92b2d57e6b2224454221b390b32b14288aec4e9d58227d655494124c8528450c45924f4a3255a297))))
(br 144 (k 8 14 0x5554f0cb5caca27ccf2ccaaac651e8651d3f9d992b95ec94a7992bbada17347324799d9769ccf448cb9a28ca1391c5225daaa5caf45ab245e9924da764a1575eadc5ab2e5b310c9574974e4bb9d84fd97319e92530563a792309f4bd3f54919c0aba5da733ba282ed9660d3c4bcfd2f1825562264b3d72c50b2cdec21f4b95a92f303431925d9726092e95aa84e4bb5ea5475515559e85cad555988bf2f6b5a773716b4ee6f2f16acb17e4ee6ec125e574bb25d9632cbb60d558b1d) (br 156 (k 8 16 0x17516e6798b3d0c7305424a9a232e620a14bd1465a7d2f62a94b52aa2f682444bdaf9622935d9785396e5d56765d7ccf98c34afa6e4c6e634531ac9739e84f99eafcf4b7d66ca5dc5debe9f658b9cf65f1d09799f552e68889733ecf414c61a8ecec5eac6abaa216a86b04bd62cb39290d68942b385296a5ee0d51aa84397f254bccba7a5619664a9575051a94b168c945b9466399e2fd2528cfee48a321cd24d8a32c49b55af45197eb5988d108751a7665cc63b2d) (br 150 (br 142 (k 6 11 0x13e4b8bd58b2c8702d4be43d6596a30bd2d596bf60c688cb51a33750bfa6aeac119d5e6326893b32eda4fd515345dcec5e6c737aaa9e5be932f) (br 92 (k 7 12 0xa3146b10fb3d06f3eaaa58a62bf12f4c4b142982a71822fe8e28d92c72dc1be22589464ee5e2149151d9616351a5f6b32c54aacb78429535959ebea7cad6e54d3b58c8894654cad7e0da95a67112dd9ebd14e4ad7e51996b5) (br 152 (k 7 12 0x4444454a5196ec9159529621628564c9464a9a5ba7442a925d58931eda2149b98e4ad914dd7ea588a9a284a31ac872c4c728abf6584ed3ea331ccf19eb12fe4a21ccb28c9eb3d36bd17e2fd96518a3214c727d36b5) (k 8 16 0x27433d2a4eb04d124a6090a4947f2aa42a8a92cbcb12553e444cb4389ba1aa7cbc8728d8ebd0c9162c1214a32ad4e4fad46496e3052b16229d2b2dc7e850f460a5e5b996959cc16ec11f96a64aa455d2f32d8e5b9af3e16f2531c929965b9464a9626896a9f24a9ecfc95976bfa3859eaec13251119617e7d4358268c952e4445392ecb1464e88342c9429c972fcfa4fd2f2c853c45251fd3f2bb2f1623792220ec6574975d95795afc4b992c786b043f8cb4fa7e2065ed104654eb1608c9659465fad4284952a3734945192b475753e9f8fe5faf67616a4bb2c9ec952f0aaa1ac1605419299697cee9ea5)))) (k 8 16 0xcb5d452c452f4a430622444c75c85dc44b95ecf4a28176c5a8967a2cf55d88a9b3b2aa959761629ea9b4557454b2d8b312d431d963590e4a8cb5894617c875b8bd59e86324a32c4bb8882dd8262d746b2ab9f978a50c95496acb28aa8c44528ce4fc52a9d76c113f65a5e518cb4bd4a304bd88a46764bc5165eaba9a506233bb18a2aa25ab2c57ccfa2c44b798c345745d54643a7ab75e9322dcb526542565750a33f99ea12d33d1437316e63aba5daf5824f6762842dd7a912ba5da7e53b045b98eb504aaf4a52c4d148a7d9613bb0c655f060dfcb99d96b6589ddfe1b55197a3060e05695756faaa52afac2aca9b732ba306e62e68726d7765977432de5dcf65f1d))))))
(br 107 (k 7 14 0x1f4a7098d5d0aceb4431c57caf988d1acd5d0a51d8d52d57a7a7f2521a9e94b5b64b2f13f9294f390c9929436749e872b2c95a28f13a5e4a1ae4a7cc5195757a574b729d626495d2bd8a9cc845ea92968bd6052d97a7315) (br 134 (k 6 14 0xaabb94eaf26cc7a28438bea795e5e996b729ec78e8aba9ec72be5a98cbc9f95e98afc6382dca757cbc97b1e8a4da7715) (br 136 (k 7 16 0x14527aa1a3b2d48439925525434793d46525d7ace2eccb4ad7728b4731d675792151423acec75ca632f23a8aa9c2872f9684953d97a63338e92d9ca421a31d15f458aadc4be5a6291d8aafc96a7649543a2a729098b5717a628cb21d67484b72fc5eabcb92425fcee2a28e4856f1d0b32c56f454c66737) (k 8 15 0x9face9baaec7047af465adcbfabe3b2f4845293950e3ab385db04bd2731d23a9d95262a1cb3a764b94e9b97a5ba4ab92bd7e474b94ec8eafc65a925793f2be425cace13f8e97257b2d7b5f9434967737286b0a4a5f8cb4956b9bd3d8e494a593e9998ed12a4b531418795a1d5e9b94e6396e2dca764976b90b95b94e32d39639394d865cad252dca731c4ac9fc7b025b89f65cdd5f450bf972b735a6e4f97e63857b1250cafaee1d4b6759632c5c8a5a7b4f12d3765b1ca730e5398e9babf1e142c1043b1cbf4ad42bd28695b470296c765f15)))))))))))))
(br 111
(br 112
(br 109 (k 7 18 0x11113966ab457a26a1344992742249744d0a22c9133c9744d1d568214f64ba84894753a4c9134951d4a94e4459a68adc89a5694a4a88a3ab31125b91a569134752a4c9a2bf25292a168e9a21358ea1e85a26cf56d3f5685f53b2495a4a859698e9134ad0b4753a43c9d42e52b1) (br 106 (k 4 6 0x8e972bd2cd0d21642d4e4d9672b) (br 107 (k 2 3 0x85b4521) (br 134 (k 8 17 0x4a47f24ca713a43a424a888a6b334a5264dc9f5dd4c5049692735999775ad4e13a4fa2549325115d898ad72b94adc5b90e444af262a2cad2d22296a767a52571193114844fa9aad966bb9984b9669fad38d43cb6a7ea7cac5290a4e97a64e9495b4bb50bb15c611fca72754a2da9fcad0f42e1495a1f9510f3add4aea9699a7f2594cbc96a424b626a6856a14b31922244d1d44dd9642af165275732d97859a6ebb27d0f32490ab6521924da94cd2e622cf0ad9fa9e899764bd3f17777438bf1965f976772d2bba9a6799ece1265d972d1176a12b477ab9455a57756d4d1733f25f312629f97c5cb3d4e2b424cbd569735527d2f0b) (br 142 (k 8 14 0x11f2e45cac4a742d291729c8d14d5214b85ea43534ac8647cbb4cd0b2f84aa4a9aae49913b493692b94cc413b31999318584be6b318f91f5970a949ecaaaea5a92a4f858d1ca747e6a90856af49f4852e4a4f76909d2c57212ab92ab3195895545299084bd948593a58a545dd142c4f62fad5a34d266a2a52238ce2743bac5293d94e172952b49d29c5cac5295b8bb4a53eb316e2b5252729522c9f9a866acc9fa48b94a642cf) (br 135 (k 7 13 0x33c5894a89946ad16267977294b151d5314ecf8f92599a54a694a5d97213a4fd25124a95a4d6aa42ca9d6d359292942cbb2c4b923eb4a165dd257123f3598af425e66d24ad1625f99b61253255293b27d674be9a2164a93ea765cb755e632b095a932d505129a95151d3347cbbb2ea3c2e62d1) (br 137 (k 7 12 0x11f33d0b0cf2dd665e89f57da257c9ecfc2556f1f33e6a9d2164fa3cafad62cc95678673267625c52a2cbd254d185ae413a47a7e762eec3aceabaf43b8ce5cb461667dbc325350a19c976b32f5732f29aaf93da0ad648535534955059e2af55574d10d15ae92aece65e23e9ed54a8ade8fdfe7737) (k 8 16 0x2b44392ebd0da4f4954489f214812bcbd2554a27b471dc4a8bea798cac5d97e5b89d29cbb33d660fa448b3509e45099657a1ca34f84e92685976a15b4509665fcc5550a525d1220d3ab95e93127649ab6a3a7497a6e59aec9ea56999471dd7798a5f0b68c444a95e5252928f5b5e93e4ba6267c942eccf5cadaaaa7a6895759d2b12e53ae425d72812ae4b94e8f15aa496a5cca617212522f4d14846b334bf5b844cbc64ac75327a90cecf61925db452149921678cd2fc9526297a5a92a52b394b55e9295af4204c95697e29d722e4895253d94c845684aa3c812759761ceeb3893a38ced185c7d43))))))))
(br 106
(br 109 (k 5 11 0x9b137599768ca425266a2fe171305393ac52ecbf2ceaea4c7426d621432947566cd13144d42c3) (br 100 (k 6 11 0x18666a92524995cc2d41172aacd4a4c741e491c84875c99a619362acc3508b92429ea970b62c3466a2686906448cd44d0d4d94317) (br 140 (k 6 9 0x4353f2cca3986a599a19e58d54bb89c5c9097a45e8e484bd5d8b93361b2313725aa0a6f4b8ba9289a471d) (k 8 14 0x5e966c5284254c522529206562445925448a24cd2857a48cab59cc42ce6226f1d44d3162826caf98a7a991a52a2cc48a93130a720e8e95a92919233150c8443c86aec34e952f63e9ecae464ad35a3847d1555acc8b4b4b4a5abd8e973095164819695e534992ae3f2b23a48af448ae295c361626b572844f68a66a3b1714296879334ee36c345595e508896697e12e559e43d4b4a158af44acbb91898cac9b47556b39497121661aa72b51c256565997b1d28e95a6e96ca69223f4b57d174a44cd3d85a5291a2e4d52389857a3f0b48e62bb2169194b1230b2a7239889148d29acd1c948b54dd3f4a69248d4b45ca5a7f0b27ebca93474a65a2cc952ad5e4550b4c5495ec7429b2d2bcbd47d49858af18aa3cb4bd5263a2930b27b2389cae42b9))))
(br 133
(br 104
(br 109 (k 3 5 0x4944ea1b133351d) (br 107 (k 6 11 0x56cc929a4b52f4f5122f4b52448926553988c6cc64aab1155855398a268101c8b24c91287af6629e9928f) (br 85 (k 8 14 0x26436d8ca3cc49597248cb4a725ccad9aac888b361a28e4715c48a1e62cb17fa38afc545bcfc10e6b9099b2316f3195a4b1d05cacf2b9da1a5de6211acbb232b8ea3c8b8a3aef231b59a2973f13952d6ea3c8e3a044af51d444beb751e624fd2b45d679d82fc74cd29815d5f4759c672d244c5d965645c92215d5f4759c6747c7c3352b9fa768e8912d4b1334b9266622b29c932cd05f52e3e95c74b991895a4a86b34b98a912a7) (br 88 (k 8 15 0x1311971f4ac32d1d958ee5389ca5a8ea62af3363e21453a3a99cd51589a044ad0a24acb44c8543d0e0630fcee8b865cc52b44d0ebb16e3d4a8bb28d162dc8b5691a21442a6b1f44c2890e8bcad32494ad4d5150878795a8553ae465ab69e888ae53b47656474752ee2623a5da1ebf56cad9731f1465f97713bb8bf0bb5ca1ece4952b47eae262af4744c86b5ccad1f088a4a875c8928ea8712c6b24d5ebfa393f4562e9d) (br 100 (k 7 14 0x6747d3c06357d3e1aa72469ea5e18c992f5175c92f22eb93e92348c7c4852f5b94f2b0898f9229592152d2b4be7e4852f4f62b3b26a16a4595a5194f5b1464f94f3f28288c8d158695b5dd6725aa745d3a28cbb132af13248add1722aa75cc4c16a53ae49d31626a4a4a95a2b1d) (k 8 22 0xa12b48b28c912e6262ec758f8912e54e8113154d2b4088b2b49129d731d0891457257886c4d431109da48b29c9124848f09d9894795a1a8bafca49212dd2f98c7d5e5bc97abe7632d1f4952b8e88b28caf244890919c9130d2ee4e4cbabace8b89144a76262bca3668418f69d2148111d43c8306b5f9072b435134ea1c8922c21c7b4e9128f1469117e51a5443d0a439024a922b71063b84b4e91e4a92223d12af12a1fd6e4592247ab572bd19a17e9d2557219a810895392ab95b8a12b45caf61a8d15e4763e2059a4c61a2046b29d3d4950d20cbf5ba4c579221555a57f310d65f9163f9131f0894388957cac4aaca4c53d36a2a2471f20d1315c8620d0f448894d51553add7210eb94ad1e16ebf17e47c7d3d05bae57e47caea69919655c5745e264789891511a892ee1a39c4ca754d6e9f))))))
(br 109
(k 7 13 0x2b69fcac8b8974fc9f33d5a5897713474c32d29f99e102a293b3f33e268ea9ca4a225089892ea74acbf8e88899f450da3da750d898a7a8f312264191e4e93e51a5d86c515e58931568a189850926ad4192a2c4a344d8a29e99a82a5ca4574354ecd)
(br 100
(br 107 (k 6 12 0x94aaa97a5a893144ed2f526525255555c853504ea5a97a269262c5c4854a15abd1deb7254f4a4a2f13) (br 101 (k 7 19 0xbd0a35cd9c4097a29e9f2108f4f81424b9fa46112b92044ebb87e9723cbb27c575e84b93f3f5dca58bc4c1f4914f89f89cf411f3b51513474914fab62e51d245134857b2512e277695554f24513909135ec7c9093347d234542f52e1a49f53a2e45ca7c3cfe262c29a946488a352d053923f1111f88ab29ccf68b0d) (br 98 (k 7 13 0x12111d4094b94891474af4bd7a2b2b929452b0c33a8e8bb0ea5cee431f1028e93ea713e8b97a9093b53cbd45c29e77218fa3b2b25e5192b24abe9434f578af4889e94f1f4ac4894290a565654f4f5c91f4ad1761c344fd3d2ee53aaf4956539157c6a9741869114354161d6729e560794bd241287696a57395057a4fca5b3ca52e248963591459fd062e59ca122d172f48faaebbace3389f53c364313) (br 83 (k 6 11 0x4ed5f16a3e8ac8fa6322a3f45c842429347d9a1c54a1dc7157834abd451f50210291dc491284566beb891f4b59e55c8457942c2a5b292562d4ef115cc349f) (k 8 17 0x146ae7765cb759c4b9555848b3b8995bc8447e929583ba7e9722ca3bb897a7e95a5f0e4b48f22496b3ece2aa97d253f2aab3e152d5b92d5beae257511464793495ac29d226222bcb724aa4cb642bd04090a97b4945214899f844c84da1dc832ec35abc4f1652115e631b49095ebd6794b1711144921b9a7a245710774f53a579469a96a52c4452c862614ac33354509ace6c222a91dc5614096725ab755d17a08b70bd9fd9d572e31f90c4d5a4854913548ec259571566422bcbd55e83131714a50248897244a329642b9a79414a489c84b892253e425b622b9958338fa2f54b132bcc32ae25eee4444db3851ad545495153bae51e30ca3514a53344e4ea5e852cfe2f1324644d3f48caa4ac90c4e2a52ae5430d)))))
(br 107 (k 0 0 0x0) (br 98 (k 8 16 0x17b0d1445ea04b4dc45ed055311f23f2b4ed872924247e1a4f8618e62fd2148c7c61c345f922b38e24090e24513135ec444bc732445fa57135e93e90a648e90d88888a7290a4b2b25e90946262a49452da39218bc7c446569283ba473144539519394a94f47642cb0c6cae722ce43c469259e6290a2f135e8a7a5c2cac32b47c1647b20d1d4bb2c5f23c20d474752e8bb0ca75284bc4c8f226c3294a74cae42f626908978914b6431f29c90ace53c4c90a27175c8a523ca786b3c4e4a7408e65c92b17e30d1d2e4675ea2f292a65a52d9492b5cc842d55590c463e32c9527e7a0b95397e65cac4ad753f27c5cc866214a5eca4b945d219292b45c02fcbacea7a5c6f28ccb2be5622d4e8bae626b1) (br 134 (k 7 17 0x14544d1f5ec44b511313952626a2913115e91161afc8999a9896aad222558cd1434f5c49129ead08aa4a514a453626a599a81a88e2252309644acd6831069d508a294489205294892551569534cfb8ce429b135b54f5149aa4b719cd24b1a722d2afe05739589a94a972fb67246792dd5a96cc4214ee5f91219a98a14a54d65651489215231118d47e564c55a4952296c857ab9) (br 101 (k 7 16 0x1233144c8f19aab11d44d7aa2821e62cd4093ab10cd4f4b3aef3147d6329058cad3e14795cc452a244e45750c4d7b1104ed4247a732b12995d3c95d55492572144495a7621e9e9fa1e54c4785099a875fcae8e2bf2b0cc7b11c7712d0f48920e5648a1ecebbcc412d7e2fd2d59c3b4ac270cc3f2ad2e51d2155cae8bc7c246599ca22909114c63a4889756c4d7ab9) (k 8 18 0x19a57a264884b2bd1344af450a5321226b112e8e99f52c5b99f4bd2d2de8f2b25767123286a287cd53f98a2e08ea791331a491722f51149a29351d9c88eddcc32aaa3abe224d4772dc5bae652ad2a5d3e4212e5095e30912bd11246a559a102469328b2544e56244c5c908af8b94e88b3caba9e58565455559f92f1612c92256aab7725a8716128491bca56a2ade6a2aa95d35855853f22429b3cc2a95258b93b5349dd7c4b5559da5e8ecfc2de3eb3a2aa59559fcd66223e959cc472244554247a6249535a5898e15354965a1037d59467cd6ab39a4891d3d5f1654d55a2c65655e3b2d29e2963e5bafc4fd7733eaa56a3b1790935514a52723593a44a0c5886d2250a1135532889ba94a9acac6794a554834e9631d26a5550a9188af626b9))))))))
(br 137
(br 109
(br 102 (k 7 14 0x5c519069206d2c493b33e928cc744dca79d942c91935f2324663a64d34162469933b57e6e4091e47515b0d041d5755966e4dd5f55c64c7531a28d1196c31112e459391e4b2a7349224c94089b2b4a1254e6284c3314ad32858a84c52b4c32cedf1712b4c6230d) (k 8 18 0x9ba2ea0a764fe6a23423d1a4ccd49d4ed414754eaf22e26a2fd351553aec468ca505022ecbf14126c9f2bcbba29cc888fa814c89f234a7649372bc5ba04732fd2a4543aa2a9a8aa8e8fa48acca72229a89f4c8ea8eabc8a9414755e4f94ec92fd3a25a9d2461ad12822666a8e89bd9545454c326643e2aad89b2bc7d679379fcd4264cf9ad04a193753d9f1d12e4489b4359f1764ab44d89a8d2732044b8f69d508ad1f54e0b21f45912e469129cacd79a29cc2c95e4d9693ea04578fa2a86a474ea4292a8aa75a2b119e2ecc3649334fd450ae5393a509765fcde222442449b1c66e81095c454d9b9cd622ae55e774527695a2a99a6337a08aad5c43aaf452757d28b4f1152ecb34c6764b53b3aa9a67cde3a09b1f5665095a61976811949d8b829d7e6197659c461ac5))
(br 107
(k 5 7 0x444c518a8a97a9a95124488c7ca8902c58bb24a293e22a815b8e6d1)
(br 103
(br 134 (k 6 15 0x45c9b11725c774dab6ad48c2053f27e5ea70525175c5025ecbd92a689ce35155966aa8a46b90bd97977311769fc841ed6b1069d23ca55c9761925dae5365396711) (br 89 (k 7 13 0x5146f39922bd15eb50a5448ca8c8a593120692b3cdc9ea9c2466e4093b1762c4418b119bc844866e204a526d6f8b891a6a888be24cdc4a912469463ba044aa757ab122297a469face2449b20d1d8b86b53852e2e1d8779d8b6911224b22e8326e8ba771d43d7ab904aaf5115ca324491146488a04115224291a4dae562cd) (k 8 19 0x48c9d93710e915ec449509d18c6d15e44a054588c5d2112e61d7727e91cdd7a2f6ce4086b26e2e90b242057a4aa421714d8d6818bac48893b1ec3b95aaf26d194441dc83a58772be765d9354945521442a04a54db24294a63595e324831b4a54db162e2433515e90b152a4bc90c8c5b85bcfd1f4de224766a59c5cc654652e5be6e43dee5e2dd63474598b91145f167b0318ee9122ec9246ad1fc8321c8badcc335dac30ecbc8ccdc5d2e25cfe4388ba5cf60c65ba4459239061ad864d52347847d174b9ac8323c774b11d4d5114184bab42152f1d23a911fc8321cd626ab58578ba5cf645c41922569dd6b14c6b6192c53d674b8ee2383b94d5e3249143cf60b248a5c7f618afa9ec7ace3b48d1e12e7b1fc589128795a5294c8725cec23ca54387723ece9b96d7ab9)))
(br 136
(br 97 (k 7 13 0x22c772c4276662c63ebd047a7c4ad328c92b46542bd4e8aaa3e45c5c25e7a95936d3c844763245d3323e56bd5c84591940c5cb9a32bda294517aa6b073f47c4bd3f9c93ebf976959931786b1411ec54351f1e57a23c9d1e48b5096a5c8a131562668eebf) (br 91 (k 7 13 0x994642fe3ea109120e3e44ae4bb059d7d2395a76ad9164dd332e55b5888145d2f4dc5a54253c35765153521a579d4bd2d51d1324594ebb8fb445c93220c5fc763e3447d29c8123a9caca2aa8a1ea32b958b341cd6228c45e3e9ea74459a2b15c88b3454ec9) (br 100 (k 8 13 0x870a19998a9e9771963e9bb452b0c599a3e5daf44393d47c9ea9aa0b161a2ae86a6ec59089fa6f3d28a316af5b0a329cb55c95f1f68862d451f5ec8c47c8b2eca126ca7869372ec5bd3a5c92e8715e589728f9766f68886d6c43ccc509a31f2ed7b2f1725a8af32e3e13ab9998b5264a55d89194ab90fa714645ca25622c4bb508774d91f1968f8d65da2c97a82bd628579362bc7cc52ec4ba7f3368c5c4ccbb1cc45865489064dc349fa468f6288697647b1512589731549717a86a24771168323d3a4853516b0d4bc4bc334ed8b3f13d54713232254e12f33176a2cf5a29f) (br 82 (k 6 12 0xa10818b87f9092bb7972c52745c89593ea128b4112b58c9f8ba7697ccd8a0b962cbd23ad87b4ed232725c90697c5e3e21d76bd) (br 79 (k 6 8 0x139a296a2cd3a515352d49d99b445994e514a74cc26e2e95dbd0239b1427537335a250962122975cc4890e47ccd8abd) (k 8 16 0x4dc3dacc36adea286726e5c8b2914ad03171239b8b98bc849b8ce958811cc9d2e462cae2e2e5374ae5e26695c5ec622e9aa749b5d9338eb4497a4690a562733727281272b94ae2ecd17757d2e556ce316ae5da6e18a5da668fd5c6323f8717225ede86977770f695d9c9daa337978adb153314645a565f8b9516a22fe672f2ed0e284b55142e656ada6ec52ec4e51d4ba6f1f9184d673774fc5c90e57946245452e54229b394ae665dd2fb7b143a822a66b922522122b962ac4245662cc895dd8a68942bb15e224c54886598a91378c491a912588bbfac6272a1314d13a9062bd771f8baf48ba4223b452744e9d485315a226ca73159a214b5284ad95112e5fdbd4597a6e9d89121e2ec50834ae2e58d1d97ccc8b92241c7c43aed7a99))))))
(br 139 (br 100 (k 8 15 0x435370d6b995a61e5c4f537196ad27a9294ab9cbac41a39758868d449a94b495cde432cb7459a24f84393ecb26c2949b65ab465a764dae5638311a978cb2d4ad4f9864d4591b48103ade42bb52a159ea2d158dbc4dea226f514fc4fc8f2e1729ba7a2bcfca512e4395e4fc8f063445dc6330c9f4e89b1ae6e4fd23408af2057351b7b144ed3d15569448b92850d13d4f90ecb3164652aec2b93f685855dd4d27ea6b14bb14d469622d6ee3145797a244b8ee519765796e61c8c5ea1a618b932cc6a59c8b9344cb27ec55342f58aa525e890c352aee920a55897644ae42b96f3790c7ca0a4226a61ddc25b06c51d4b14b85854148766a293b97d351211f25b2e7e18b0d2b4632e45daf54b33) (k 8 16 0x232b116644af647cb0a668fa049595ab911d3da573758840a6f4d434516a29ea6e86c8d76d10bca56204918cd44bba9b815c8b950846522b90b28e95a5656b0ad5cab3238cd456213a57a6ec5a091d27cad0de91a1a4089d43481438d257b15a21225291d5cb164204cc8c892b457acea2d10b3a8a8459ac4a50af2966f215d8aca3a9d0af4e973294c55cce44fcb3534af4ed0457966bb0b3535729fa82b116266aee629764ee7f1918aa68ad5cc86666b5452f2a2a74c5066d2ccb9cafe52ec6568af5d8ad2ee92d1139335a2a113a4b4ae27259244ad5cac44d4d12c66e2aa912eead5cc863ebd123204b16291f0675293f8ca46c55c99a1622f5a762ae642c3)) (br 97 (k 6 10 0x4758b192c458b0e25e2a8f88755c3fa5c9d262abc7e4610e4bcad3f10a12e99c657b1d23b214358ab9242243234d52f5ca1ac9) (br 100 (k 8 22 0xbb4fc2eda3354848aa664ba1c4858a538c54646d5d9a2314a2b3abcb462a9f22a8fadc25c81659510a2d46e2ada74b8a044e903592721628f9768559465494a2a4b39b8ae447cbbb8d845cb16a2c6541197376889fa6e8a96e6b27e8a90d5b12e9b96f1f2ed7a29e4ee7eabd143eae53716f27d3758a9739092b46a29ed84a69574fd37629372dd7629b378a96fadc645456196a7e9bd06560a72a2a1c755fb095b4e8a7a3aafd468a5e66ed128b419a8b2aaa8aab65eb14bb4f461d1962aaa5562a57e7b3718a5389f29e6f8b27a2e53d5dd86422e33d56cb2997152ecbba9655cadad93f8aa7b4128256d776147e1b2317a4554568a6e053cad0e1d93e5451547d594f541a2b4462cde4622ad111695a7f23246bd5c85eddd352b61b2f) (k 7 14 0x2de99dad8f4d4a52ee275454dd8a5d8b93462a25d3726b318fc8c4baae27e8a8d1585974c63e972de3f9763453f8fd5c47919bc18a6b098cad8b6f1fe46344c55d9238aa668713b4ac99a3f575dd722e50ea29159bcbc4dd3326ea2c55a219659a75629f0bb455a24e83fc549dc7d72b7))))))))
(br 135
(br 109 (k 7 17 0x13755d2b51c252b10ee9ba2eb34ad373b21c4a6634f13b98a2ac315a6282ca50a14555998b2945495c5d022b4c53a8abcad590ee285662853649ca4ada9e2cd31314a1958949dcab285373b5892b277154951a2c4488f2204ab2149f28d6246acc59a8622cd0a11fca33b91e2b5364398a1372b2b586c911588855acc8f28e44a6c879d922d1) (br 107 (k 5 10 0x156a2ced5368c7c9dcc5290455573b4f4b768a6297a2f11) (k 8 19 0xb12845ca9e8e97ac94c4679672ed7a95c7c4794256a8618b11958a189b9db3c1925eb15439dac74d20ca6cae2e25e9daf42a299ced7b1750d2b1675754356d9e2e57ac559c640399ed7a95c44a396ec38f91747632bf2528ca92246bd1564de7691cae2216655cec55ccd2b4962e1728ec5d1947c52a9e5ccac2e546bd64b2c4653150d351595e99a8cc5d235c8256ad668b9ac98a61ca4628cd95c5c4ad72618c3a0c8ccb64c3458a3a5d915232cd17e5c99a9883b96f1f2ecc550531919318ac757a15d46676a99ec9594f2313b95a1d170bea2426aa31ae3e5fa56b1235722c48d66821d0a46ae54e50adc4accb275629f23e95a62439354557247d374663a334875baac1565bc7c98a57155c88f9fc4fac59abd8891517b54e3e4be5686c8c47e2a91c441631f91a5e8cc7592d1)))
(br 145
(br 143 (br 104 (k 8 15 0x29a4c89d4de7698ac44c93758b3460db95353b5896ab923a9da622c4b55c85aac59aab0bf28d2fa2a624ad9a4ad7226f19277392649797eaf276958794897c489a45897e7304946499498c24dc972cd62cd0ee28c96488f64a895589398a96eb98eaf4558568f6b1275722be761965c957450b958cee224ac559969da56bd66824d5658a56cd4ec3395a48ae56f170ab58a5e142249174e956b118a56d0daca8c9fa2eace0c5da569da9f3d25653cbd5e2b254e9697c74475594f546a5a5f454ed221623ba72af62d7758d3b13a5d9631d434a8a7a29d4f97c549ea5e2e88ba149d1f5631912f28e8a4f4b19dc4572c9) (br 100 (k 7 14 0x12f29697b14a12b4a594666a5e5e98b2b54d3506936ae24096a5e830d3b458b695ac4791169da56a308b619465da564714d8b1713b12962d622c51aa9aee489269da2e2e4757acb1469793d4bd861469e942b918ac394894ab4a129d9a17262cf54b4bc62a5ec3336230d) (k 8 22 0x9c95a95ae62e4d63abd05b9632b5ecc413a8a94a555394752b2151558ae498a246199aa15ec44162bbc5c955c895b0d1d4dc4aa6e66c5c56a560b14a6ba61a442c57d8b986ad15b3f4ad1da28ca15a958ad8bac5290f697a249d4295d5c44e9132b15a48c5c58913a54a91733c89ca8568c8ab34533c5d7114f30e965fa5f2bb2a2ab95ec6419ebd5c89594ab9336230d027662b9173191728e99a528a14b90d4ee6f11139bbb166688893ab99d94b175eb2ca9a561d62e262b91621963dd757295c645f8b9a9a1a4ee571101ed629151d2b5cc5d7a2e5290ee389732b05caf62294d4c95cfc4ad3f8ca62950bb5ca3288875162ad2f8a624ab14657f171730d6188ca6294a22bd2525cc5d534359ec5))) (k 7 14 0x5ca76c51729db445cc3414b51d7a66c657228a52d2d3d3358a16262b35a29dcac055d8d3b9ba565dae4af8c8bd2dda233e1ab3056ae52b5e94a5b849ca515294c56682e6863dc652b43586bf19a4ee5627256c64464d6a3d0d374352b1298ca1a95b344652b5cceca55e92b4dd0d2564ad0e10e8aa8e8b2af16b9058c65737728a0acad17e328693d51e56af232284872ed4795ced92cb))
(br 149
(br 139 (br 142 (k 6 12 0xb932cc936c62992334c936a92a08b9314cb94864a9265c7d33173292f8c56dd340b15ec64bb5c8af628811bd352dda2334af345b6b30a2d555f52571585a25a5b694c5464a82a5) (br 157 (k 7 15 0x9ca931f17a0cd4bd731f2ec6d5954717e9a23e4e896bd2ecc559c6431622a4a822c6322928cd1c9eaeca4a331f64b2c12e449679c9231f2f8b94e5490876497acb8a99a19a5898a5daf4b7598438bec9264439329ca93152ac4dd458a8c955a7cb34db44628a1315362f966db) (br 162 (k 7 17 0x22a4196648b44bf26a2fd62a4a324eae5290b32fc4b28da2948a354cbf315624545962a8f98b395252918a5996b2b563195c92917319615224652928e9aac458a9294c559abd0ad2e51236a1a232b94dccb2525f2526da69710af2649b8fb3a9cda497df5374a5498a99ac914d4657d5c5494a59a5368260549535155059262b6c18b1936e9a8ab0c2f5512c572176274b126d3e5eb2d1f2e4a0c3592a5) (k 8 21 0x36cbf3145c92a5f96262a948a86594ab136cc557969464c936d3647d332668a912d122b0d042aceca4aa4ac2a2aa6b6cbf314a5b18db2fd864a488a5264c5494a8252992891a294852a331165ac461b1494a6edbd98689fc8913768a5265ac4c526e94b6f521a31f454316229aae2a0a528cac4c3232c926e94b6f3e464c54a4b923e8a846ae5374652958adc54d628aaf4c332494a1a9bb6f2a47cd1454222b8c55a2b1186c50b1235668ab6f16232689fc64a242724caacb968ac4c521a9bb6f02cd)))) (k 7 11 0x1870d1923452946465b255622a30ae41b4b3454fe5db44c95b8a5a5ec51728cafd871d05f5eac6314d19d99247425ca768997311194b8d153cec5e9164c53b68d1d562a6a38aaae6768e89d97d5ed1434c5a3abf5b851c58a5c7d459212c57a4553b3bb150d04bcc51d5e8ee86afd8711))
(br 139
(br 107 (k 6 12 0x296572ac176aba4ab24fcc9a98ab32686a5b44a9949276a1a96d1558e721038915a4ceda29e98b110bd27e5dd2f44b24d18f8d15d86497a9d62c643159325) (br 109 (k 7 14 0x1188523a6c669870d2768e8b128ca1a1aaf2b536d10ad6692212ec92c4ad4d986a11364899a1114da04575891561976c50cd2bd5a6898a618af594a113650976c59b9ac6494262d9c5696e61a0c1ed5e4cc16f37399568d1d5114a59a254ad2763a13b9ba66a1937408a155a52cd22242a451d5889d252cd14940a524ec758ab3186bf) (br 134 (k 8 18 0x28d416593656b244e4a3acafe4544a696b32fec65684daef1f23f432ed2945462a9a9f9128accc5dd8d922b488942acb254a08964c7d152ed56167295142771639c7d154cd6e19371545334459eb9091345928897a5b8bd2dc99a2a8fa6ec926e5fd8c4659267d0e8aaf0cb23288c7d291a24fa53155e99e4dcb947d92cd08ac7c27f4b2ee3ec514a47e2a4ba6d9288831696559771f11564a6d7219b112e57ec3) (br 140 (br 157 (k 8 21 0x19e55864dcd7ac5864896971169140ae45ca241212c52e5b95e4e8971ed471f2ec535c88f976b9449dc08eaf4bf1f14cbb5ca5427eb914e3ea1064ae6b914e3ead081275372e2b28af2ecab6788e544b2d169a0cf56a8ebd2eed2b98fd0c1331f146cf12ab789119d7251d634766eb16293719e31e9090e9bb1502b917243942619768b27d923256925d5a9b0b715e489725f27ec98f93727cbb32536a1b448889cc7d3327448b3c4b19f1d5e97623e58976bd2dda21729bb3c2729147572bd62acc6299a09992e7b21d4748a3a56ae4cd5e9262f53e1124eaf55647c2c54d5ca3a6d15e5ca248fa5d92cb) (br 153 (k 7 13 0x19655af4a2a3a66b243166e5f8af658cb2e5563246d4dcfc32d4b5e85caf5565b97c26cab2fd2ec308f996bd9f93e5596e619ec6496e0cb9fae57a66a244e45dea23ac74cd176af5e8cd5bacc6692a5e8c333452d72b093a9bc74524af24d374dad7436289ca3a4d9565dae566cf) (k 8 19 0x13707d51cbf2cd71555732aab2c7d735907b3599a5997e554be4e555bb8cb438cf4dd14545472eda2438833166692c94aa37721d7a18b5567e36c7d921725f0c95ca6d7716eb367c7427ead4e52951d720c1c7eeecda5eb9648bd3159a4a465c7cb2929a2965aeaa297d343263e2e537628a8d65755ad7194929324db3f0be39b166695eb38e84bd925eae44d95e588bd2bcbb2ad731d09b5cb346297a57acd9f43099459925d8bd083516965db146299a958f833c97a1b14cd4d9421325cb3d5a25c7b5fb0ca18d10b18fb06b902f9374b8fb148fdbd479f85c8b92c58a68c7d373d88fae6b3a86b926ccd19a62afd122d61295151f489068e8de1191f22496b9336965daf49f094912bd5caac68add6763))) (br 104 (k 8 14 0x2ecc551c66c544fe7a5d98aa38a1a6f3b2e62ac92dc555392ee764e4bb5c8676682b4be2454559cecac8b24c8b59c8ab578d239c745597e5991d2b5628a87b2453a44ae45995e519262665f559434ed3365899ad2ab358b1a76aba5b357a22a598892cea6ab316476e62bccd29875475673b122bb10255a3a205224fc895cd2d6e26eaad14a2d4c9126d73139a2d0d4b27ea68da50d5328e2b6316e559766589d2ac934d92212e9f9c49b8f55f3b27ea68da8ac75931f) (k 8 15 0x62d169989c986b9a594b9094b4ce22bd0b326d375ca424dd4b2ed3b1298aa7e9b93e9b64867a644094259a94bd145b8857ae8790cfa5a8e923693b2ed7a22a7940b24a2a6e1dc44cec7b2ba4092a9b0f2b35cac499ac661ae656433d4dc8d16964dcb91673d0ee2993659a8c5a992b19d8c366c445295ec3a6e52cbb0c9b9a6f3b5c9612965dae41dc5f2ed725cea73b6199b2105cac521c59769b94d29a4953f536c6c330a59a9b45292cd161649631da58cd2ec8e972669392d5874ba1ca63ec50cd5891505f1ceb29d93352d3b9cc7c52e3ea4ad647e8623b2552e6e99ca5721ad45a9515162a0d142949724541a2a7f4b0938aa7ea3cec9fad24bc7418d7248a964d89b8e8b4aaab94dc93276765154b4ed1d4094524451c757b1f6484ed72bd334a59365eb2622cb))))))
(br 107 (k 8 18 0xa5a62aeaf52102933b2baab1cd2289195195e98b110a5aa74955519495563b87714e650eead9488e95356ca4812bc9d102328894ecec5695f2f151554914851144889444e232a32928d61953aab15a92add7a2b47d4f66ac90a715ebd49a8e17b459781ec751f48d255122d54e5951d2352613c335dcec58e76276abd2531a2cbc9fa8e5165f4b12e988bd146b52cd122b4895dd4d56099166892ed575339847444d15033b17b1263dcfcb349676ab1cd6ed1) (br 103 (k 7 15 0x11927699c452905b8cacd2c68a8a8c91631114658c74a588e9d8a72f6295abd05eae4b18c8b92c4ad8ea54475114a57a46429d72488bd54d631d276a4a431162acd352a6998b930ccd4ce424867232632334c363c29ec92b5634f5726199b534dd19949519aa230d) (br 142 (k 8 17 0x689ed3f4d458a962cd460a6b151d5e52c9bcecbb2fe5ebd1321dc6b20c8f2b4bf32c3b9064797ecd5e92a9317aa50599965cd4d3b68a3212624cbb2451e25596388d6d12c4ad12f4eda2b31156884ab44ad588d68cae57aab04ee6e53ac4af22ab92d5a2166568a64a8ee498d68a976d15e953445335fadc4bd8a28d962934d2a6a39472dc5cac453e0e773f149c1a5f15688c1ab297a2ad19ab249fa7628e3ba76b9444b16295a2ae3bd2d33223535fa6ac3) (k 8 16 0x12f3344bd9a0f72f18e9e54d6e14666a5cb761c344ec7554da212f4dd725dcec314d12ee76af5e99a17acb26c2f6a72fa3899a965d8b99daf4cd5285d8ce66b44464d1434bf6686b20cbf57af42c244b2d0d2fd7aa549817232d8519224755e966cb2a628e97aa6cd3a976d143556434b50bda9a96bf1763587519d53669534ed72d15b8bd0a35ca5f1929c499364ed7a97b140ca551a44b9f4b79d85bced2f2ad72d125f0d335920c92ed479d8832ed7ac54d44b96f0d15b2634b4cd7a86afd8711))))))))))))
(br 112
(br 107
(br 108 (k 5 12 0x9d89f30d398ca262e62e958b943642c123295a43110b52ecb9618b12ecb9a38bb8bc6c29d3ecb) (br 144 (k 6 12 0x9ac6c9d43492a1a6896a21a8daa72f57c97cfc9349eb656c97304ada74b5b2aecaba9e12b498d3574b58253d27232c19c92754d4f6582b4772fe4e95c34a6d4e4a2b4c14962e1970d25a64d165f0b) (k 8 20 0x4f486d6c868596629d8b9a3511354e972b506d28c912d53a5c865cf52f1228ccee1a28298c2cb12ed3d95b0432e2eaba5e42cbb3453547897c5d354e82748d6096997a228921668d649ed261a216d1435732d11113e8bace5a6e2ae8a795c9cd19e92f58d5752d4351d2b49d5b5d812a53b0656d1ae2b3c9c93a7d2f32d5d54d4912765a5f1785d142ed3db295e9d888ab2a4cf54796cfc092519225aa7498d14b98b89ea6292c2e569a84e973174d44ea7e5b3929289a5a0fe9f2dc8765868aa68b9ac9f9fc3465ea5a86938d1abe0c979a295a2e9f94b6f1173796f655889ecd458c34536a25296ad1ad896a56525579f93f8bac4d1a3896a8b2f30c6094b171225365a5ab45771b)))
(br 109
(br 108 (k 0 0 0x0) (br 135 (k 8 19 0x13aa13455f112a4b108cd353188a72ad09b20c935695258b3c254a94c49d23c8956adc2a48f3455e5896e19f952345c8db4d1293450a54a6236a33650451b4d142dd46787b9faea369d43369b455685b9115155a7b1b53b2d5549c9454659e9fcd42a3a56c5810c4955752da293f26e724fc4f97e45d365bb3c895484aabcc32c4a313757ab56154cb71865696ea3a3d9b2504de7f114c65a15b4655a5bcb69a6694d4c44a70298a5aa93364abd12b4a69a5052d4a5355364b0d) (k 8 17 0x514cd2652527c9a94e928ad4fcb494a22aaa4a2144ba9a98abc25d31578be86dbc9f53e5a2a42cd312f55242cb525112cd8f866a4a86a9f2d24a66c7e8ab71194a5312ccb74965abf19a2b5492e63a28a9a99a28b296256942ab69a1452e52956c7519a18b490a48a8a2466aad8891f51d199291a2b45cc452586b3c4965a15aabcb496c94955f8478f6b591147eaead15a94d0c8d4959f3f016d9e4ba153555ca32444455567a3ecd235259682b65b1f4ece517)))
(br 134
(br 108
(k 6 12 0x4bcc32529da2614e9aab65e4a5134bd828da222b49ecbd35a7b3d3717a10a9ad352f56861a9c8f27d2f609970f2aa6199e4f54997a22d5)
(br 106
(k 7 16 0x13d4ad230b2dd4d4d52f06597a9154983291266d091a8982b155c334c15f8c13f94d4d69e5dd4f5b888b3475256a92b59e11966aba60d5466ab65f3309185a9a9aa5e29b0b4be673f0a15b98614e67a83594cc67cbcb15484bd4e52d95572f5822ae8eb3d9b0f117a899a4ad0f23a87b34c167a671b)
(br 135
(br 103 (br 96 (k 7 14 0x53a6c5baa49316226c8544d213354e9d12d24d7642a34152cd1e4b18ba6e94a663354ea51525d93eb38ce53aae0ca89a4a9b2ec9f3b8a542926ad04da04934695a2dca724d4abf15a2b78d4a4935293ab90c2ab89b54881669752fd212cea922e9db35261e45b9949d2045bae50a95) (k 8 17 0x732ea26952945094b4509ba965f2d3342855e4f9865892f44c52b3466b0cb1428854a843a15175c933474c5d5ca8af3175f8a8cd52f2a3172e8c32fccf1b14a5c92a2249529d9a2e53a909c4899414c59aa2a429692d4ed874d51d19ca717e5899b17a191750ec245d1d4d45897ea88832c4bf544bbc1ab6b7d0eae44c9d93e61976253535ed2b27d5f37276b9959296ca94c5c579365fd5c1c8afaba9e5e12657a5b3754d1d2ca8ee9c14b415466eb5abf974bd8719c4997e15d37572d254aa2b7c5e3625e899629d1295793a5dc869aad057a24a724d520af44d5aa94a84648637962955554528697a4258aa53a4ecaf5284aaa4a2a9444caf56cb450a5e5c94e9d4284bd3a54a5b3b5dede1269d15e89ab5760ee9ba269d214832769329443a7689a9c10649abd3b44d5a9514ab7afd9ab7)) (br 153 (k 7 12 0x2c2bfd05294d4a897ea29834d2d253e6246d61a0941a68a9514cd9a94d494c12a6535f175a68bf61d678dd4c5254d514c14f97e17f1b28d0e33857e5cbfb2ea2ddca2d34c12fd6e56c569973f28b4d0b79686f65b054f2f0b72abb760a62a9a7e302ae9555d72e93d6daf162c7ddd3f978296ba9d30493d169b3b) (br 148 (k 8 19 0x155226a5052c9c98a9e762d6a759e7e27ca79b93f4de2e49d614c490a956ecb26eb390e137aeced5944a4ebdb0227d5329c5b992accdd49ba8d1a2642555592c34114f3b5249da75272b65daa42b70aa4c854a2bac0ade56e5b41564aaaeb4915290845adcb14deb73bbb88916dc292acaaca605955b6b6b0d055911353b484a9965694aa7147179f95b56537071b2ae69b9379da935d5d6622dcbf1fc5bac4529755a50a3493f5059696a92a71274287e4fd965e96ebb60cbc2756e5199644c9796f751976919751608b2ae6a49374fd9652a76ba0da5395d49d3a951826597ba515497a269fdd58516ea5556434d27e26f4d4c53fa893fba92b25eb3cfd375d4c0d8c498de5bd458325) (k 7 12 0x5790e89adc53a4e9bad6a9853a7c7f318a193f272931354ca9abd6e344b943cbc496631d0893056e2de6a8e8bf21e2e22f1b24a5d13ea31372553e5fa2ecb172ad1724a95a44a9ab70ad2553e5bb0562254ad17cc12ed4f51))))
(br 139
(br 141 (k 8 18 0xf66196e49abc6f27e771fc871263fa7c56a5ca590e1828d5f889668ad59cb70a932596a4a6ea51965b95a4509fb2cb72b68a4fd7758531ca9946595a5b9d465e146596e56dd45499b359e81fcb727d4b3db7853f368ea574555c7f182668ff51b2aec25751988a5255516089fbb8ad9f860d447f16e60a4576b10b4972adbfae212a58dfd714f92f336565263a15abaafcbdaeab1292cd26f59a8969444a2d654947495a869bd4756305512c49d29264b37422a45fae5693272e25ec14b45265e9d292cd3271a23aa4d5d6b2ca36a4ac7d0d2f23b37327062a3576356919b5c51db2a934515a598ad5f96c608f25d5512c53a7fbc9254b45292b7b0a598a923c92a97d5c969fc475499792b69b7860a54326d2a2a3b370f660d267acf) (br 159 (k 7 13 0x2aa297559e90b21caf648368836b5da52cb1494c6165897694cbc29e7a5457654653434946356327d558885693f113daae928b959582515550b5d855b2f0a5596c29ba92c1858cb05399745615132955b8d312b4a32acd567a4bc53d5b8d1376157388d8e532d) (br 162 (k 7 12 0x2b2d0ad3552d2a4e6cacad3714ac97a863d95a29d972d76f65865a9c576092f30549448c132d27270cb93865abc7f27cbf2932f53ca1a5e6094b65a93279eaec5f8c94acaca82ad4c4c19793b4dc616df2f2beb792f57d6fb5a772765865ddcc1ab865accc14c64b0b24a8885ca929d694b342c66d965e42d7e2a5375267acf) (br 165 (k 6 10 0xb325f77149949615d67a85b044bd35949619ea176914e668cd304aed3a8c5867b5721642c94d957521494952a4947551732560897996b1ca70a09194a7abdc44aa976bdae32f55eef2d) (k 8 14 0xa714eb7152a88a766b2c9315728d4ec1131669524c577a88a360ac45b996554a5608a1cc5252cccb24ac1a8aec9ea92989313365e4c55a608a4b05514c64b0b27aa494f5646597aa7d5549978c958e8626343a88aeaa2a7a92911b4a360ca431ab4dbd7b97859d64b95258d929374ad3b88829d2556982b1292cd2feae16598ac4cb162c10ad634bb98b0a60c951102a66f13564cd88955609574ad3792b3ea2594c6931bd9224c54660a932530a60d5ca0891556769baaecb17155692566829bcbe162c2d095168553551555955275294b0da468569aaacb592e2c69275ed572a69daaecbaac64b8d267a4bccb4442cab6d3d415265e4bd2765a238d1535265ea7859ed6a4cbd4f93d5488d8e532d)))))
(br 103
(br 141 (k 8 18 0x15310e8995eb74cc4f575b5ddc2ed6f5b2a68e9765dd3e97282a6a92a2b06bf977bd94d998bba896522351a18592c5352d25cc74c9adcdc5b92b474aca9a88a3b69283339bdbc4faa6cbab695856d4cb34ad6e50511545691fc5a682a8a2333484a8acacbd1448545b2aa3499bd7ca18631ef1e0ad8e9dc63c1971b587316631af695a1c9b0b72fa6eaf0bb31a577797d5ca8ad6be8b94deee24a9be3ca527d2b3256ba089bb26be5255715a6193e95c46b25649f326a64acc9a68c92ed2b3365fa5656d5c548a12bc635d93e97978a919aa29529bab49f3266b3f2420ad26d2696c8496c4d3d369734b4820a556a872167d3d57a9226e9f18c64ded2b9792faf8abb16a4d95852f695cbeb21925da56b728b41a99453252ba6842a925789d514ad50adc548bfb4972a4a4c54a937d28a4ab263b4f) (br 144 (k 8 15 0x4ed554acbb42cc092e5dd354315a2a29dab4ca2b4bba2856aa4ea1c4ad528a55159b110ad4acc94ce76a9a9a276ad296232523a4ed1d4a5831459da83514ce864ec2c677575b8712742a55a6513745145569d4569664da8acd0631b4ae4fa96222aeb1ab73b15a649825c91252c464b371928e96e29c4fcdc4eadc5df5e2e8b321936589a4348fc4a94a4d9d853ab47b304408ba6913b56976b71365a0f62548127cb25ec5a2948d25c865953332536ad579251725f95a44936a55142a55a75334569124da76232f25a4b97f44c2be6e4bcbc9d9634d5693b17529676aca8357175296762fec6ab4bb9695f2f12e529774d5b8569949d9545b92e49a94506aea6957534cd49a55834f) (br 159 (k 7 13 0x1132fd5a0bb1fcb9b2a77134e92b2ed9b1113e5d8b955ca756cbc3686db294a5fd635268aaa9374fa56c11525cab6a4c944ed4d4a64a4a6864a44b99253ab65e26ebb4aca18cd59cbfab8a797ab42ecad669c419a5c97e9717e774dd5a166cd649ee2213b96a3292892ceeaa64a575715a2b6feaa89522c9f649ec5fa2694a9b432feaa97664cbd8333) (k 8 16 0x9ac4d3b257570cd8ea6a4a535a1ccc9da565fcb71558ea175750e66c112960d349d8aaded578893b56d3d55d825a557a18b192860aa34d2528ed0c529513a88ec4ccd4293dbac4488c9667370c92ed3a52844d42a95690a10b5d88a4a11d34a2257adc4456e4d92e53ab48ea159a1a48529242aea9da4b11608a5215254cc5b91e5989a90a40a75a52830b2cd5b8d16610253a7454a33a542d372cd5b7f16e1358cab26d334b356983710599167f6aed21ff3e1b9772c2b3ced4f0deae686675513a4389b9665fab6d2d88974dc873f8ad29c87cf91199a7e5b2f27a5c458559b7aaf5526f7f292aca178d1764193eb8d94a4cf65e9593d25a928a725c64adcb6da459f1da759e22494b732555a4969a0cbe664b69f45))))
(br 95 (br 151 (k 8 15 0x18296a9c2b442b053e2945754d6e43896a424d1d49b474ad58ccc033408c6a749e660a9cfc6352aeea68a565ccc6723d0e1968da223391160ccc8f4faec439669985dccd829f9554752b29c6591e3a95abb9085b21d13524a71fcb10c15295abb96ca415f552ed2e32caf538cb23d2b439552ee9dd9ca721e5a10e2ce9eab55596a9c4ed67aaa5e7e1023046718d552b54a970af59d3b18c7618ca32b4ae4fa9c88a1e661760d58756d64578bbd085de9d6fc39a2a518d4b490dfd7136aeaafdae4f0b) (k 8 17 0x17f2b28cd552b8883fb2ec232e9a2232d4ad830b1451fd969095aa698247d4c536165892928d4ea8cec85849b2d4e43888cec87b3858c978593e43b2c7bbb8b1a7d3b24c569ec88a9b77a9a873346c9994d14f1d60e5253424d2290ac4a1ca4928a4a7cb3a6cce76242b1053ab6865bca586514a5155be9495174261d4552ab21634b4db3f1051db5b2c2e4cb9090aa293b524a560d345f4a55ad82515595470a54545a694b58cad98c961727143539779993b4cd2bb390e2cc5253185a3a9a92194a664853358b2c525825958152642a2d343054d4ad3185a6a4c6672593a375f049cce762ce59ced352be9dcccbb93d5c99a36438afca5354ce4e5d893b06174f)) (br 91 (br 151 (br 148 (k 7 13 0x2ab6f144aa8a55d9922eca78eaa48eaaa5a4bb32459c757754ccc5eb040ad5799688d553a36888ab4ea4ec568fe58abccb4a92b274bb5e8bb2b52b52c844b966529614289d3044ea14b4a66909225290aad1214cd12bdaa8509125395aa50ad52d542854ba9305772d) (k 8 19 0xa12a493b34b4a925484ea6ea1345132d3042a457a255a68c84909965495a66973112ad2854aa698219519284952e48e9020df1d4bab45c92a56ef45092a569722b45f37947a111356972892325c912a513b53d1349d692d293f2dbd24fa1ae9275a513c8acc1ecaf2269f568be5099627c4663aad2ed2e2b49127d6652ddcb0a9290d348e93e64976c14eccc27e4e9083349534a225090a8919a528a52ed83192b666a711b52a626895a50831a764ed1b54eb64b4a94b82fa4496a7cad285679f13a66955599341675d6863254a431d3054d99ac4524a96597a578a714eb368575999436453329ed2635713255517664b4254aaab4cceba608a48cb53a665dc9d114ae8a14aa2a749597644aa4524c94e912cd30460ac6362b42963254a929d15ab103248a922c95260aee5b3d)) (k 8 17 0xbb2233d09f5be22a1a9f291775ad1d5d89daa7574467a2aa8eabf434ac2beaa95abf1194c844752b9ed14bf94d578cfb6687262b4a9aaf2f6d9c4ebea794155529c184aca5579134fc442fb04cb29a94a3b4353eef331414d67a4d562444b1c1abe26a95aeea24c5452bea2d054d4458399c6c27cc35499a15aa7b34a94b56227b6f05bd3b6b1635f9ed6ca69624b982938e8b129460c754e1629f31eaf53d1d5d95767caba4aa6d7c5853e5794d304b3afc76662bd6f0b16bcaf57eb61636f2184edbcae50cea56d37525133d60ca689f2bd6260a4c182a694b6f27d5f9ea9cab853d858256d21928bfa7d6fa6cce7619653d8f4ee865a69b551215469aa19831d2d62dea7ad76929531a1e365327)) (br 147 (br 79 (k 6 14 0x275664aa8c2953d3253542d3a4d5624bd775db2c275469092aad25eafc6c2951e4b49d04f50e3ccbd6b52942bb2c4a9658498ee952144aa7582266c1224a52c55aa7) (k 8 20 0x458a33195a27cbc3f0c96095a2b5973f0695690a6f1962a46337a7e930856092f214a344b0c276161624894e6f2165d8bb3394e1f86f1ac732e4a72bab414689b3a7e98b0c2b53a2cd3f2e4ad859627b17685978324a5568f72f24d1d4ee86166536570b27ebb928bb4745d9632f57e3615cb10571ed669fc2d96af182a69969f8c122586064d7d66cb2b6161eca350cc79662b8f6cb46ca1a4a8d8f6c3579dc53828d5f0b4bd332ee4a28e860bb2ccae39cbc59a16af24d968da1c6182b91b3d2953f30c875389f9669d30c3490a4398645a9e5e256c35ac6f24d762949522c96982b316617b2c4e92b63e4a658ad2ec1e49d2b90eb313e5eaf85a3c4bc65cfe1621477619260df2f15a7b24c2046f21d663b8b0b2d2f9fc2c8db0d5e97)) (k 8 18 0x42c9f4b9236f16f42e228ed145999aa721c444bba299a53d0c5989d2cd0b2b52e43aa442a9a6713e6182fa5c5b53b51622ac851acf1e2ec879fd5caaae2b4a93378590b25ca5232b35390b5886595a97163672d2a7aef5719c528a359a9e6615a47996bb17724632b0ad25a59f4feb35526e29d678cad2aca93719e9674cd8d14353ed251b3e28e9699d56532d08f43aa64f9862b60ae8f53eee3248eb363d2b4fc479968715a65a5c479464a9526595aa7859624ad1d1925d95aa50eb752542c696d4b7eb3d565212e53ab496952cb0ce53a8e672116f4b4a91ac4f90ebb1fe7a5889711c9f21c672c6671b)))))))))
(br 142
(br 106
(k 6 12 0x6696a54ac458a620bea9d3c7f9ea744a5315090a167811666198d29a494b2fd2b49b3c0b185aa55f27a8f962b74bc97ace9247c9e99b0b95897ac55b47e6b271622c552678b92a63e1271f2c57b0f)
(br 94
(br 135 (k 7 14 0xd112692ca50b47c5790eb115aae89394a3e85953588cb2b576bd8b9b885aaab2d0f6cda4a434d1494e9528f89dd7666486164cc90cdc4315a5bdbd2917d7628e9f21c51abd633109b4a953479175696ec1) (k 8 17 0x4b9669d5366624f1b949632f2224f889a7e5a4ad3593c7c49c6f6595aa18ad495660b9255969712eadb489d0b1568fb2d60a6217697262cb305574be420de9d13a9f51c4faec4fa6aa3ac42569e51c9d2ed3e778d827c6f65afe97a4a51a5c7b2cd0e1625d9671b50d2557c5c608a12e53711950973274845c9432d4e84b96698a74c14b68e2bd47445134a41167b25d723898259a7a5bd4f4a9432f49e664451319a97a272d49e3e09749e5e89a844654d4bb4496a4248952ad09b9b63699a433126668a8a9ba429397cc15dadc32ed692a222325c92e8dc9c94a3f1749897a2e38a8f1b0491549196a42ad32d62bf))
(br 102
(br 104 (k 6 13 0xbb09d534b79985ac6d632f1374b96249d1d0b23685c9c99c7c5da16bf2ee5164e2cd478d97e5b91b98c5c4797e5b90b16f7b45e630f) (k 8 17 0x33cb114258c3d274b452511147a4a6f1b4cd9e14767c6d3342d7e2932d4e63e16e3d90e5d9631993acc11e48ab59e2852e0d45532c54992ad59a9243eaa25e2de6f1b49e7a284b322e4a4bc56c3c8b988b1285338c89bb3c4f53aa2ccd2709bc94a8cf53167a671b4acd4a389d15e668fa6e9784c52a59b3cb719ebf8d88da16b30bf4ce3285b064f2b02c5655d50a5ace55798a922ea9aa75458c8a72fc928a1a48a1a5e7328697a7632cf13a19e9d4aa17312061e0494ba745bb044e56f9e976a4a064e2c49eaba9c8d0c96a2254b34b6622a6bcadeaee0463594bba4b3c5259e60d1e371708d9269d951554d257b3d332a6a2aab0b4a8b519e85a55854d41974554d1b8b85528e6e93cf433cb3bcb72cc957536d264d555b21))
(br 90
(br 103 (k 8 16 0x12b25f17056aa33597acc9ba57111474dc0ed424a97292d255251d370ad49aa4779593524cad135a3afd3e27a3caa52f27cb115a950f25dafcb98b9471425693257cd4c928e9bc45671b28e9b97262c5bd944a972af5262e4456615a88d1d179a897ac25ca628cc5d492333596ce415ab9514a3c6e6a52d3d95ccc4a9425c8a1254465314aab4bf2e48b17246cb989a5e58aa66a5551908ab18e2b2a1694afc53ac52f8bc3c07323d26bf2bcb34a8a1c3d3729d17444ab95e96a23c12669eaf2595335e53d9895496a23a742d5a2bd1169c3b42d7321) (k 8 19 0x2c50b8789d97a3ed121e5fa4e2fd6285c849ea3e9ba4f3516e88a5e22285d75a2b892550d2f8b8bed466a5753545eea4465aa5887d257b574519625fa2697a7b1754e724f529274af1295ac5d10eb71c5624e969545579e93d5dc5c26a68ac6a294c3d378d90f2fd4754d1f4ae6642c9e9765ca17174dd2f90cc45b97e058c656f2d4e5498f90b93898c3d2790846d0b93a6e6d4842be372f95d341631993a5a8d88fab485962bf13e979134bc9f2c65a214b124e1ea70a747d024ea36b78b89ea16254ad4fc5c85c9d0f0772c49d4aade42c124e8f90e27d470439ca4b0b21d1f2ee2e49d1f25e60a4b1753911222938ee49d3e85a2ebb1fd7eb3))
(br 74
(k 8 15 0x1a32924e4ad0b4512e8b96668ce444d5b3461e08a9b99259b3e36a92362e50f19e58c6d1f8b966c1069264b958a6622e8791ec125d4e4c42dc998d9dc879574ee2e93252ae8919ea62aa95d5146d5cabd9e43ccf53617210abc652f47e6a549a295a6e85860c64a914b8ccacd14d45b8ee10ac15390e579451b52f17938cf0c91e67a304b3948ad1c5394bc49b059f1714e578c167c2e4221c243294f52b192ad4ce5e2ccc1a3adc24d81524af909669a84295a57adcc997949a3b3c4a53598931c2aee599822a3654d4a15885095e5d1c4b2aaead30485678cf2ccc1a3c5c9e93e5795a5c9495765268c9e3619e97ce460a6253a164bc24d5a32adcc167c84949824f94e4e4c155e161b68e2864a632aadd4a1c8457cbd9f1708cadc89aaaad67cd427c8798b461e9d)
(br 70 (k 7 15 0x25d764f4c1214bf4bd9e58885304b9514c2d5458cc65a1624fb04b3938cf3061f170c18da4e96cac64972c28a9ba8a99686233c92554aa19522608aa9729312d113a93d264c92a57919e60892b9a2c8448b440cab32a47511754a56855ca7a27a95aa51719eb35091743da29d) (br 66 (k 7 15 0x1131ac872854b2c4226b927c898bf4f8a9324ee58ab48b678ad4b951097d456523e9d2c58d54abb0f98cd413f2f56889962ad60a36236ad678cb3042a32f2fd9f1b98856972a4932cf2ca8ca925cb053119e9298298c6e722c5750da3d962978bf2c59ead17e3cb061e2742c55ac193c5c33d7e0a2a1d9e2396e60962a91dc9f2b6362fe660b160ab64f2b) (br 62 (k 8 20 0x3452b27b215453919ea91511b49eaa62e49d0fa490f6892f4f6564bd273450f90a7433d52584b32a53d1671960858adaa8ac25497250c5d494ad910c154aa699a573d1194f450aa62f751279ec84d14e9d44cd0f3453a909629e8c12442e62e958b9a4cb50f1a333172a4c84ea275211e4c11a868a429d4f499a5a909227522844d3abac3d3325621cb144d3a275232d25e879339bc84cb5527a9b9268fa4e5f8a913e8fa4e8b94e9d4b890a369ea6e8fa4e51d3d47e2e9d59844d4b4f5525c91659adc2a4b3509365cc6c5ca648f09d46d375993e1651d6c24dd43132e4bf52ca5d553d54ab59e26e9d1530f236a8d754b12fa8a7b2198cd44c585548a99c98325) (br 58 (k 8 20 0x44d66992d31728a40a2f194a4b94acbc8dac49554f6d225cb3949732116667ce48594e5d8972dd661367b2e44de429367aa42e4948b29c95233d7213e818ccb4979630f46e2e46c5f94658cb656223554f642c1135599362c42bd662c59f351612365866687c4c6b5554b4f5799aaa430596bf94e25e5d0944f1046b196b128e5a304cf8d8cf87c5c2083b20ca7bc8994a7232119e6094f2b568ad2052b15b3d029948d24cc85492c4e215a6089345b3c24caf20ca721d535b16e88996478995395eb35c85b92e56996a92042449713c999fd6e5395e46d9eb35091f49d1743c579218bacda29d) (br 146 (k 4 7 0x87ca49393556e1ea922f4526b391278ba56c1) (br 54 (k 8 20 0x454647122e87b4445d2b4cd429095b68cf4585191969bcf62e464b99592f28da24f642ad098ab6a24c53d0e25c9a2bc92f98ab64215a58a628ca52d127ca923298c5d2b25298c865a345494844acbfb0ab456d5b3d19e438f29ec668a22e95cb49e91156d149ea92989a2a6a2321c2843d3aa2b44a2ada5167a68a3298c5c3267a6892f98a8b21ba99496aba2cabcb3cb14ce42a08a325aa089d1a4aea8a55b4af204189b3d1f1134e9746b2ecbf24ca354992adb08b0957a8c6c2b6372719251a9e8ba4f219e911a489d43d4b5749bc866219467ab4b113a355c8a3a3e8bcb54543e3335) (br 50 (k 8 17 0x25b292e445a64810b727d2e24cf624c95a3ca1678cf59aa45d8c65896e688b1598b30ee37aa59e9122e95a9246d2743c232b1b09425ca932d14b59ce66a32c87a3c33d314ae5e23693cd67a2669ea1e98cd626ad0f289ae55225eaf49c98c5c98c3da227a4f6cabc97d2fa64d952d98ab54916654ae487b445c9a29ee56424e50f22e9591f51e6b2d25285a7aa4a624d5a321c285694e9ea622c28ccb53949d67351614f5194c66b1716144493cf66a4d572988cf4c62ea91794c4bcd955a5cc848fa4e8ba1ed1ba858a562c66aa497244d2f2c55268cb43452ea69662cd4d2d92299c9c68c3ca1a9a9790b88a924de7a68a6321aa859a9a20d9e3ccbc4acb997aaa8c9742a4773452ea69ac68a1c446aaa49a321256326422cd428ccf68a9d) (k 8 13 0xcf42d3d28697ca642217211832715294cb62e95ab44ad3a998ad96c642229d96a662761e42e42d10b328d2245d11465824453d27a48ab51923e8ba1ed116668ae53a285210a32fe2e95a42ad0b34eb44aa1555d08a114b9b8aba9d11756a7a5caa4569728ccac4a471156aa9ec84bb4502caf264887d352f94c8434a5aa90e264b055a8c89d6889e86aa1166a6b44b92423493a54ab68b650aa5467a2cc6a26e59abd270fe4bc5d0f21e8fcc5a22daa92ccd119f85554598d5720d14e89ea74a7549229713347d3a2fd625dacc4e9424652227477284910555209d46c9e58984152853ecf21eaea96a8a433109892e9f3444cacd3a508d22cd31125022cccf488d55b35)))))))))))))
(br 144
(br 102
(br 141 (k 8 17 0x12e5dca0aec56b252b4e56e3797e26ab71bebe2fd871f1254d56f3717716f5326ec38fc3c92a6e1598faaeaea671915f255253d4a93d4b4894954954887a3e57ab443ca99871f568ad57a543255a44a7a811579fa3ebf15eb34b66acf14ab695a8c9a25a92a1929cc7d6554468ccc8cb3e6a5b4a9225195248cdc50f9685b97f1f29298b3e8b2f064cf57956a92275a31109aa4a43dfd76b8992262a7d9511524a49392b6cb252ca88cd492a932d6785b98da4932bb132ad17e678cfbe96b393267b17) (br 155 (k 7 14 0xa29659a86796ea92ce7aad27b790cf24d525ec9549266d10bb3264aa1a224440aead92a229cd959e1925bc94cb44492ce63e132bca92389a3110c9b8c94a58cf2c6d6a2abaafa9ea9ce5559ec5c27aad524d188a76a089e9a31150e6b1309aab48952454c94a726a95678a9c94cb4e5114ee3f0f) (br 162 (k 8 18 0x4e52f4c54f52511272a0a764c549554c913ab712a56a62c12aacb0cf6155a60aaa68a633911226c962e2dd4132c5bcd5392834d8c949496231f1574963e9f89ca4b1f9d91f9aa235b143539964a8c9b691f196bba4856932bb192aaac71f2b257929a288d445c555192aad5cafa9e5259e8fce44e55366eae464c99d97a65d0ca99866495a9c92db8c962e346233d092d5d5a15d96122aa971aba72cb4962e45c894c5259782567297a4aaf15e8fb2e4e22e93b2d0e49d1732e1e11f52c57abace4962e2549d45d861dd76254a54452ead678c1126cb4441331f9c91f928ad9789360a2224c87659cc92aaa98a32110895496620d1128d161f2ae19f26978774ca22658ec599524911128d16570c1aba9a4c94697a2265a754e5548929a9ccc432d1f9ca233d272aca232527aac9129297a574657f0b) (k 8 18 0xa6a5e65c7c2b2b199325a89434e52532e7a2b3254be3f1722e8fa5f111115392e2be57c962e0f72517f8bce4c167c2c56d9e859258fa230f22e8ca7685b1245d3ba188bd956b16e67d7e722b4cb22e87d0c8fa67399a868cd595576224444c99685a231f26b2710b4ac3e9a45c98d95359688ba17552aa689d48c91268a94a6a544f62e87e5467a1f35a9965554c293342eaaa9d3447d33568faa7912254bd8ca6268cd74e14b7d1d56510b4be9b551664aa6247e3335cc8cb2be67a3ea9ce5354b424c9967d3468b2a52c47169d10b524c91a52a3a94a47c4e67b174bc85a3ebca930f4d511a9a044ee3e938a69355e541abc7ea62731f49d3f9e84d4c3a9c7d2f33e2233e26125446a69dc7e1e8f))))
(br 146
(br 94 (k 7 13 0x17e4796e56d3f9b9721127315e5bcdc64ae62e898b749e1e2dcc38dc7c8794d4c56e49d2f45c971128c952b75689f21caf25c46c9760c5d3615f1759aec47c9ec5e3632e5690e9ec5d0f2be6e15a51a5d72b10a2a7d0f1dcaf2fe3ea58a5c9d574788723c975c9630b) (br 90 (k 8 16 0x19e5dacc2cacf42c9b47e2e53ab48fa16c12171123e2232d5761623e1cc2d2fbc91f272b8c5c8fa973b465119e8d1c2d17446a25e48bcf5374523e85a1e3da22176ad26d3242c5c62e9da228ccf485a5f795468a570859869ad5d872dd138fa1e9788fa970b4664e8f25e8fa1e93867a2e2e3695e47c9b5988b90ecf4aae42b4c31e53e2cc712e59e5796e15e5bc7cd09722b477a88ad1decacf136b11529ccf62e26acf2c55b2a71f87cdc678b72b53d8f95e5985955a5997ecf2c53d8ba9b1b) (br 74 (k 8 16 0x1495663ea89714ecc94e67b170ad4f95e67c2c42d1f56c3c276abb42304ea44ab6161522a46d3a912ad5350f8f8b9e354da886ac54a7264c7d5756c5caf95e5fa3e5ad9f0b9ed1455c295593255b2785a262a70b87a3c2be2e87a169983063e4650b57926ad678b712ead58ae467a3e32a5e1791c4b12242d568765cb3b1f544569933d8b91f3719ea095f54d4d8f856b3c5bc7e1e0ad4f682cf26aaed7d6b9b857996ad4f62f1b) (br 70 (k 7 15 0x565118faa25b67b170af27d5a65c2d0f14956459aa4c9328b2448890cf599169115e5397e67a5e304894fd318ba1e88aa55b4508fd5d2785a262ee1e8f03a8934444b44aa55a588dab923e179594b156c7cacb1e889935114a64a733d8ba1f370b3679864f856cf45993e9e963518ba9b1b) (br 62 (k 6 12 0x152ad8fa7b174650b43c528a5548da59ae442ea68f16e05ca5cb78f976ad2733d8ba1f3713e6196e9ba1e4f62f1b) (br 58 (k 7 13 0x4d0f49b07e8d8aa22459ae8f2b311e8b1665faa42a65ab91724989a6d1795487f22c9f19c970895493ea7034a7cb3609792255345398b327c61478c12ecc90caa9182598da54c5c54c3e6e27cb754c5baccacb16a2a7a58c5e3627e449829328c8326c5ba2d72ad) (br 54 (k 7 15 0x1495e43d92647aa44c65a990b3bc8b2794648da6e4191e4d9c495a1e58ae45f4a5bcab28c86f1fc679dc54afc588ee9f0a9226a6679628590b2c51997a5d273995761cb749d1e224bb2a4bcab23293d224bb54c5cad9628fc3e6e2828ca7c25cb7a0aa4a89629ec5e3611e5ba2d72ad) (k 8 16 0x6553d148926c60a3c4acc258ae446cb9a688f4dd1b9e8aea452b196bb968af2fcf2b30269967a23c9b1365a17e8d9947a5caa493830963494645da24a99693f4dc47a6e8d9367a46c7327b371ea7c14a88ab31f22264d453d8b95b8c89f192cf858a98788911616e6559a443288aa88454467a44aa68a4450f42c305664f90b43d5345478cf304b708f449469f089398caa919e3d92e988b725ca35998207330c7d514f53e2ec495953d225531713e33d1f54c3e6e4dcb72829f19e5d9124dc6715e5f93e972de82a916567962514c99ec5e36126528f63885b44984448892284a32aa572ad))))))))
(br 94
(br 158 (k 7 13 0x22232c6895a4dd9647c453e2ee6ca7c3ba6e4bb0e371f060a529ac7e3627d5f2bc599831f88a324664eb72161bd768f9694c53f42c499766cc444e9925dd0c499771b4f90e2366ca6ead28c5d95a6cc455e4dd1b4c4c12cd6f1723eaba8a8d90b4664e1634355d1146e2ebf) (k 8 17 0x1291c4a9304932c50b524b905c8fa42eb7753069298a32caa949495258d2b5c9a215a60cbd0f45d3b8ca63651199792947d578b92f54e16182ad94b9ba87295450b88d541a51168a3254ad4d916636662ad84bc6d2f1128c88f54aec4fac533117a1a37293655a4a443e5299a3f6d2e4d91b379052b2cad5d97d8f9b331ba979152bb04e984bb33a8994b453321e9fa3eadaa661a5e99ae4d988cd442d1b5044b977358f8205124fcd49d26abb52d6e1514ce6b1b4a50b9785c95a98a95552d535879b22e58b18729364d193d345565a27c8da22972a54b49e3e4a498a33354e9550d194db444d253122256cd5195d94d4452f859b345))
(br 150 (br 108 (k 0 0 0x0) (br 82 (k 8 19 0x4ac5ba36889848c9735d23622c9f60a224c9cc5baeca90449327f09f44a324cabc5ca8c5391651e04c229d175a5374a4892e49922e9b9b4e6066811b4b724c8b5d88b2329f4b929204412e4991024cab244a362666e234812253d3465228c8b34572611e9d926555704d1614accc5a96253d5a4458da68962b91889f2fccb13d23e9ec650b30e0447cb14f5298da264bd5746e2e85d2c4a5694653e68a5c922dc9f1b4464c2b3344aa33caf23cb7097a8b29564b28ca045b91e8b345222c53110247a37195a452ce3290ea94ae582ad) (br 78 (k 8 14 0x1194a4b92a48cb453d4c45d6521c4414c9525c94346e3275014e44412e4eb850b71565eaba868891122240ca48a444a79772962cb9a68a9265192e4eb5510f554a9346522ab294c4d24c89ba3f3d555125553134489cc8d15c91f2ecb745e3345094947a91488224899ea5554a5524c95b47ca1ca5534488b25245d55722b6cf3031f4ce3245d0f68cd45388cab4b96785cc5ca6a630f172cfae856972cf2aab1c5d1fa592f47d17c08ad23c9f29d760f62059e98ab56eb5) (br 70 (k 7 13 0x3b2614a4712e4c1345314f42c489acb322cccf1a449304a90a6c595652252a95cd54949a2ac833c8a68ca498e2559548a95644560d1459916608aa46d5222d7246c999e9d419e53aee52ac93242e629ea923e85d84b512a44d1d4b18c1aaa93295c9a2b5) (br 62 (k 6 12 0x42d31704b917254a62d14653d2b24c9529e97246e32752378512f4450ba9b324466f5514d2331b8faa299cd41cc6960a2245e3627b192a51e5266e45d1f29d72b5) (br 58 (k 8 19 0x1332f46d11304264c16665e5ba868dc6485a53491c53d25e5a8af4ce6a23661ba8979489fca4b1204da6094b4d529248d24a499a53352d4c1126d22ca46d37ec937646eaa29915a9645a905895a4714c91146d454a4c4aa294e45c126ad2aeba954840aa58b4a5452d412f44ca4cf88b054355eaa09755653910b5554c194ea49492459a7e59252b4b82d4aa49bb1254aaab4a6489c292f30d0b224c10af62d334fd26608f64090651936a909b304a3409b45ba2d7222ea9c6d2942c5151b54a524cc45439e8c150c47d3353d3ba9cbc97c6e32ad) (k 8 20 0x2e44bd119b9178d90246ce2c48d246d119491b44572132614a5c11a4b93455260db485cc53d10247982c5afa8dc6421f2f42d11a9b164466e445752eeb6a9e5dcbd439485dca58b2e4c1a690b444678ab292539962c8b8652ee233722d54229594654d4a44536929c09654f529a588d997171a50b4bd4d1746891576232811cc9727c22fa18cab24560888cf53108122ca5655f5b92e5595493d4a468a62a9244ab4531a998c8a645cd66ca46d43948b95895147cb1aef5b10f88a9aa1ca58b21f5315233c150c502b9aa8c092f1f0c2a70c344b0648b1abb172b114e5888b2cd77654ce32264b168cd4167552ab375f48bc6cc22644a6a555a8963286a696660d565242e6211b94b12b4932ad9ea922b4a92c5a216e60d95454f4b162c97c6e3221617d76bf1514c95a54b3c4999eaeabc4090e38a9c3455a54ca572b5))))))) (k 7 13 0x5442a2acab69a9cc7ca6ca49791f15a5bca673170a75694655d2f43d1fa988bce4a3c58a6c7e8b191292534d2e55a519295ba869bc4c9b90fab9372ecb70bf27cb75693d4caa5398f8ad5354b4e55f1b15a8d932d9067ad29fa9a59ab6aa172ad1b54d3282ceaaadc28fa13754c5220ea529365799e852a4c8ba1e9d2eda311)))))
(br 146
(br 136 (k 8 17 0x5a99b3f2f497a7f4915a52a565997ab90a3afe7e5b856abb3f524bd97ca46099a95a7f3726a20cad26d635990b5eb5411f5d5483e8a91b5735d22e369525ca354d5a85b95ea92fc4497e9f13e8ba8d5a4a4226528529a9fd44225819493fa8aa4b518456d75545129f9d4c115e5fc2c2a5515fc7c3c96e578ba43aed7a25eacaa5452f5aa23e67a16a90bb4cd0bbc9aabd66c3c33d372e423d9e5299aa919e87a2c2d68a47a6e9f9f93714666c3e5610a732d4a5584cc9534554459ac64f4a53366ecf0bf294b5334e6bb28e5999e52ae62e11e464aebb42d7b2d) (k 8 17 0x52a768f5154146c9eca42d4cf304da3e90f49e9a42e5b2b252859dc4fa733525a9c8a52168a5c8b533cc194c5c176589b65a13247cb51b49d6a60acc5152224ccb608b319e859626d1727d4f54d5aa5487a7e93a5e25b3f4bd274f8af42cb72a65ba672f49d663045c599514e65ccb5278b9332cd1b267399aab4398b31672743d1e23c734aa6a33c67a4eb38d90b4f54528ab7c3d278bb344d447cbca3aca87c5d761765a89f24cbb2dd830f16e5d96a60c6e5245ca69830f4ce162d479334c158af46097aa2a2ed5))
(br 148
(br 106 (k 5 8 0x1455553d36424f455e927599828b95528eaa95b3d2c5b319) (br 94 (k 8 19 0xcb2b4b509d2d61e8fc6cb0a873321e8989717f472aa1b61e5a976b797851d3a58cbd46a193343c588bf28cb142da442b12a1ac38112e598c40650fccb023d143a38ce87924879542147150d4d5869241a669165852e3e93d1c2146527512368935b4652ed4b0f8d91723e8bcd4a5236a1d155513519641d15124997658a455a22697c5c8f25e8dc3cb760cb4d923e2fc27d26a32ee1e998874bd3f14b8ba7e9babca394797adc9b96e2e4a1438872e893184d11a21c97250a75470f085878c25a91322691184a94490f4fe16bf969b3111538da9aa18c12a660a8f2d47e222ab2d1555965b191478da6345979179b84b623170b52c68eb1a56bf9f85753a5a9832f060d7549a399256c6c60a5a9fd0d4d939b33d) (k 8 17 0x23eb3ab6a5a7ea3c6d431478dcccd92925c93d8fa7e8b8bf87a724fe666cc448ba1e5d8e2aa9179e8bf2dd0f6882a55d616aa09b164a9aacdd4b898a2e155d182a99e93752ec31711328e6e87cd433c65c5d379e9733f0978b96e87b455a2b4a284396251a7d6b3f5249f96e87a3f3514b51d3f888ad15b5543e5e65c5c1ecb35a92e21eb5514dad118223f3556897982ad8b8a69b47b11758a5da28527ea4a6a2dc4fe221b65ead8b856c5d0f68a749f8bf2c458a2651cd55a27ea3c44aaa1f2f32e2e46cb7042adc9f58ab5a246d632ec5ba4e5dab566a58c9b32d)))
(br 150
(br 108
(k 0 0 0x0)
(br 140 (br 102 (k 7 12 0x2dcbf49c1128f10689ab59e14a4ce6b2f5b88da8ecf42d7e236b71775bcbd0b8f8b0cbd1f93acc579532cd6e42d7ebd21612f1b588af47d2751c974eb44276a6183534be16c199e14aba96a97d4e3e0bda9a94b55567a16e37a229d0b26897aa513b55214b5b78b32f487afea3b2c348f661adc9ec468b17) (br 94 (k 7 13 0x97c5c13eb743d3b331573062e1b491304a393e9d97c7c51d4d55d1f43d962fe2213ab92cb619790f60c2c3a93a6096a2cc9b43d0e06d4ccb53056f2f0b797c7cc345cd62dd6f30d1742e26bb091568b58d982b1) (br 82 (k 7 13 0x10b4bd1328e2e4fa04d122e6889f2cd7e898ba518d19e8971175b97e67ae51b589b48baba6896291051c5d0295b049f94651d0b8b91617e97a2651a7c2e57e8990e51c5eca23d115151b17e43d94a35990b6884ca1d1328d3a2cd1734445cb3a99a2811369d2238b51497c6e7a304b70d19ac6d62b5) (k 8 20 0x894f4b122e8d9724ac5cc5cd1b2840d4c8f46cb945e6a22e85afc5d28d3d3468a6d0838ba56599655d6ba1accac11495851b4d53e8b9a21668b9a3530d15ce34599a31b308678f64393347d0b51d535153f3f167492772b236a2cd485a3f171534fe5e8888face6a28b1f51e2fa13a827d275f90e51cac2fd136795e53a3e93acc2fc6b21ea62cd72a2c5c3d966d1b288590f1718288accd1166a49a28f2a78b222a1d151b9e833e6b1b58ad4569535f4c24496251d2747e56a4856a7e6a25e49c7d0b2c5a22042ed6ab90bf28d5a88d14989825ad1e2e851666888bd952b21e4f96289b44ca1745985d679831713f3f4acea3450a1718b914b315d8b9b442b46ea1a30f16259b3ca3c5c58c7e6a4f68a1365c94f170ad2862e8113d28d5a9f0cf23ca72e8a749e2651acc42c9321cb1578b34fb456a9d)))) (br 94 (k 6 10 0x42c9d0af43d7643e161179e942894ee259908985889335776921e4bd3f43c9ec5d76a8d644ea16b9) (br 102 (k 7 13 0x33d339a8ad58d0f10b5693b3f4aec2a915aaca72b326e52a271703089a515752953b3f5489d5985159f65274b293abb8bcc4117398b8a733c655a552aeaa29643a96b855756626657cfc5a94b2b45d522ae5aab31715aa94ccf427223d33654f57617f654f61645d3ad1) (br 82 (k 5 10 0x29d0b33ca9264268ea4eae459851a7c8b2ce7245cb34c9125c9a2ad) (k 8 17 0xcf47972a90679273d548aa308b954d82a68cf42d692e44ad9e53926a9306ca650cfaaada5c90b55c586ab6927f3317f0f28d522a8591a48daa4c24bd1328d3d369d41b46ed7e97946a92ce7e2a355585310cfaccf62e4f49368d14b4ac25c82fd1259aec97a265faaa57b3c3297268ccd524e523350bab3c932ed5256eb215acf166bb1c5322cd175c8b7a8a9bb3c678bebb2570baa95d58495a2e389844d9886796e8baa49fa568bb0a50a7238a667a0b35490234972bb1270b68ad426ea922d5aaa9722e5552722679154ab66a262569a47f3065633c1065cc4cbf67ab5312da67d1e2e42c61225a285054966ad9fa5668a6e3461e4fd3d225518ba342aa2eaa454db44b96eb32cb173465e15259b3c5959f17346265185555275152656246a55268a648913f54b63459e9314f456a64b93456a9d))))))
(br 106 (k 6 11 0x97cd495b3d1f2f42e50f9795a95a6216e67c7c56aa2aecad2f9eccc5ca56d90aab34a4d166651cad28eaaa7433f4799d166a28e9acce7e19e99b34bd87a4e6ca2f19) (br 102 (br 140 (k 8 13 0x149b7cf4504c38f9629ecec1a33d4ea8eb0cbca08bdbeb1651e8b1729aaba1667888c7cb142d7a4446d51cbd2730b8b9a23451711e16f538fa5450c7b4bc9d4ab3e6b0f1a25e8b743c4cb3c1f6c2a1cbe6a2173923ea397e87c4543a2ccc99a4e54d472de3e9e868c7d0f9a93d2249d47c68d365e1a31f4ce560b7a99454d68f1f4cc4ecbd2a2ec7b2bc17d278fa6658add664bcb751c25f499ec45450762fa2614d569365b93a772845ba72af4acd42566a47d47a2cad9f1b) (k 8 14 0x54d3b4fd474bc9eb3c33e7a52a745ba8e85895cf59f3727b5d17a989522633f5692f47cbf68d14152ad346c251f1647d2fa98d15268b3501a63ed12cd6e2dc5bccd1f978b324d7e0c9186abaed5e4396e21d7e2fd273d27f478b81dd434528a98afcad0795293a3e89b1927b508c956acc9e96a192329ed42137aba6648cd4652d55a26e8bab68aa967c6c98b22c2a920bfb2a8f3150d498b9655242859e8fa66a99a87d5e8bb47d0b68a9b0f)) (k 8 17 0x183192fc0bba2aeb77536231f44d0b0a2aeb1f2922d65eaf2fe22a0c6c46e8b37236a3a2695a6e54d4742e3f3f1118f88f97f1150637310a3d14a52d5771716e8b96a2dd82be85dc5d4746e8b27364a88a9544bf44e3e545499e82e56e9d28b1f2fe665453347e1e2753d09db0d24d154d4515eb927a5691f2b56e578bb5fa2e13d54932a12fcad2e59f1b2264be66aace4534ad2f57e33d3f4c65e51c3d6a27d0f2f5b22bd3d52d3f50d0f45c13a5da870f9985f92a8525c9d2ee3e8bd14b0a7247d3a50e8a47ccf5c8bb274af0a124c952dc5bd268eabb3c5f94755d9f3f1752c50a2dd455d9479cc7e368b8a52c4a74c460545576cacf0a742976c0a7258c7c575392ed9e59d4729e7f3387ad45697a8ba3e33e3665b663335)))))))))))
(k 0 0 0x0))))
  ⟩

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  rcases hFmem with rfl | rfl
  ·
    refine use ([(105,true),(132,false),(110,false),(127,false)] ++ [(114,false),(117,false),(118,true)]) hs closedAll.1 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [hp1, hp2, h110, h127]
    · exact hFq q hq
  ·
    refine use ([(105,true),(132,false),(110,false),(127,false)] ++ [(114,false),(117,false),(118,false),(116,false),(115,false)]) hs closedAll.2 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [hp1, hp2, h110, h127]
    · exact hFq q hq

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1.H1 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1.result
