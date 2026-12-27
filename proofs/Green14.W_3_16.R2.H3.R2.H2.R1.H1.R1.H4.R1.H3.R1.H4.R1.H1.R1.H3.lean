import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1
import Mathlib

/- Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H4.R1.H3.R1.H4.R1.H1.R1.H3` (p = 108).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3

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
    (hs : Sym 109 238 c)
    (hcl : ClosedState 109 238 (R, B)) (hR : maskOf true F = R) (hB : maskOf false F = B)
    (hr : ∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true)
    (hb : ∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false)
    (hF : ∀ q ∈ F, c q.1 = q.2) : False := by
  have hn : ¬ Goal 109 238 c := by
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
    ClosedState 109 238 (0x201000000000000000000000000000, 0x280084000000000000000000000000000) ∧
    ClosedState 109 238 (0x2000401000000000000000000000000000, 0x2803dc000000000000000000000000000) ∧
    ClosedState 109 238 (0x401000000000000000000000000000, 0x22803dc000000000000000000000000000) :=
  ⟨
(br 118
(k 0 0 0x0)
(br 116
(br 109
(k 5 10 0x2e49d414283354763e4baf4d314a9ea5a4560a8e91f4757a5db3cb312d2b64692a3a89a2ab7)
(br 154
(k 8 18 0x332a8ad325a6a3ea514f8ba768aa568fd746195e4a96e8d4f52d23f1d2568fa8a45d27a6895468b79ead42d4b92cdae4b8d79399e5b8a0d3cd71872b47e2ecd0952e45d94a90a9e3ea3a7e5ba4e5992b2de2ebd04baad7a8e94a6983463ea7a92a1a6ebd23ca910647b0c4ccc35e94a9ba2ab96796613eb316a479a662c7d378b94f1175048b2a58a5a88b264b55ea3b1f17a4d91f2f23eb7aae43b3d5e22a5e98ab32d45aa3c9b5bc2c5c92a2e54a5197624e9b5e89ec9d375393733d6e2e29297a85a372f29cb7578b9264850b94f996b5204952cdaf05)
(br 149
(k 8 19 0x3352d6bd3c6bd1c3baaea38b56bcfc66a3a968cd2f59f2724a5ea5a30cd38ac5c9e9418ec7c1dd9eab9156858f495234e52e25e949dd8755e7e32c658be9728c832f68e24aa99b8c32f64e598b32d42564ea1ae4afa869399658b3c5cb4daf054c447860ca563c935be4e5498a8f5993623c5f1dd1f518fe1fc9b04393952c34f8a91412d57a5c987435444a972c5579050951de2a57ae4c5345a6564b124f0533458b4cd16bc1c588b14ba9e25d470b562aa30725a8e97317578a92d4af2e4b16b95f25cd749d9713)
(br 139
(k 8 20 0x41c16f3783a9ea4b3415a99c1d236acc5190c32f4cd6ac8498a6e29e56cdd9b0f44411a3a90653af6ca4a9a26685ba342b55e1954f2b56ebd6285790291b14cd6a83ab343aadabd25408b5b4b222a8236add1a61941408ea126af11a51926b730d7ac50b36299a51d8630cad2c5a6d58395b1d4bd2551988cb421f4f56ca7949ae99a5a52462cb5214cc2e47156e9a34e9ea5cbe0e186d5989118fc542cc93629724b859b14b957894acab3265415b8c5294b92645995e3eb554e282b70b3628fa68972a79b8752049913a97a52a518a8ca4e66b5626314b98a85c986166b7669a73f49d410b72cc9566cb62325047ade6e8f8a54949f94aa0ab4295414e56e53af4d508f57cad5ba16cd17ad189925464126449dcb32b4bd5b94f3787a2b1d)
(br 104
(k 7 13 0x23a65c7c475254b5665ab5c242852d57a1967517a56d544f99ea58e9294658a0c555a04752651d11d4a5475998aa533e4b0f5340d794c9d0f47ca2c859a24ebd3165b070b31d49f13726d1f529524e976cf8e98b0b)
(br 144 (k 8 18 0x4951b24b2724b1f15d29b4349d3747daa2dc52db5271665556d4e55dbc941add0caecc63a214214b9226835517aad33493b555d9e89faca9ec457d4bc26d4b4d504c2ae69ea4ed592c3c92a7a56c644cd614f63e9191f938d5294b32acb72b4b5a4a5e696aeaeabb14a56ae61f1511e969739484dd415e97665c74cd4552587892c3e8e4945e56eb7cde7e24a66d05114a63e495159389fc7459b35254546692a8ab2cb96bc4c6788ea2b0f4bd3647a4e43d66898cd8fc2c514651d49528b3d5e94a16e4f9ae8b30d3315a5d97a996694342c2a49b4ca829989f53aec5eacc2949f5989f538a547b0c54b4ccd6a89491f99a5ea50a720d494f5864bd294cd3d5db5469a562b07) (br 94 (k 8 18 0x47c8fcb496c448f9334bd364bd5b1d1865b99e2bccf2dd166323a9f22285a1e4de3ab312789a1627b1d49d2f87a2249d0f4f51183d4c8fa6647d2f8e91f33d1d9692d889074dd2d4bccfa9e8c4b51b48d1f49e229893733d2f49d1f8ee648da462a74598a9a54d239695d47e2216e53cdc4db3d2f49d1f8ee3c88a668fa6267a1e8e84b69e4fc9c93c3ccfa9e149399e97a0e44d1f23eaa99f2d4449da5f1daedec15e55a83134cc67a732746d238292715b3747d3d8edc487a7a8d82bcab89cbd1f4ceba43d234bcb749d1f46d0b25e5bc4e3a4cd5d88d9c8ea269691f4c45791f5d9675751e1e2269ea86af97a6e9388fa2244d1196abcb330e0e4cc56e2699a2291cb53126e9393699c756e13693d0d4f23a96c7d3767cfc6aa8a16aaf5050f48d3319f1b828a8c4ccf51d1f5345bc8d1b4165b49) (br 89 (br 164 (k 6 13 0x49cad8a99a9ba3643cd792a72a550456ac44c60e57a728aa168da4ad510f35cda9e90f92a2a8da5b05) (br 174 (k 6 13 0x415194949e94f26d3d92a26495414ee228aa3a31632252a6a8f2550450e4b1144c92c749ecc67f0f10b44e52889292e53d8aa5a8cc1c2629296b3f89a2ad7) (br 179 (k 5 8 0x41d3713253a0e4fc3c8ea3698a7683abc92a3a98a6e939056b92743e0f3f) (br 184 (k 5 8 0x23b0f51c94c1ca1c9c8ca3aafcdc35e4e87a2688885d1487a233d94a3b3f) (k 8 16 0x10f41cd720e9f2bc5b93e579ae83cfc6b93e578af35d074b67fa30bf9b61e35ebe41d3e579134f52524e4f9294c52d839ae6d9f86a9633f13a812ceb422c992d4a783925454cd2b61e2e5ae9510f53a0e5b9ae578b72bcd7223079faa49b90735e9e41d3e27a8ea9c4a59a8eadc9294e5aa5d3b27e1e4f4ad474d74b55e2ee56d6ea3c953b4c51d0b792a6296a3689cdc82c9cd713d94a22aaa2696a63079fe646b92741cd7a7ade41d3e579054551d2644da33258792742cd727caf22294a630709b27e4b0f9fe3c4f89ec9466ce4a8c9d2987885882c95294c61eb727caf9f882a328ac9d3127a8aca52d83892c4d1d4151941d1546daf850de4d92e3190e4f8a3a969ec952919a4ace53b13b278782b7254753151e1e89a16b721e85a7cbba8eaf9f84e99a9eca53113b2721e88a2696a633f83852e7f134651541daf7b))))) (k 7 15 0x35e6687a3e91a4f155053120a8aa272526691856adcaf0ad9bc2d1f35c4dd6f138ea222b51341d45988618c35e63aa52151b44cb519e93b542ecc36795e5bc164a10f44d5f256292719a56a3a9ec7d1b19a6aab6419254763e16e5cb348d3548565c3cad90617325525af050c3969722dc7f939318792d8fc1c98aaa82a3b0b4f925565114c4a2a5a8296a92a7d2b3f)))))))))
(br 113
(br 91 (br 139 (k 7 15 0x1052952d2d4bd314ad1054858a56c4d1d09d82a2a2cc895296a5748553464a758a23b2f4855b2525e12fa9a4f2556a9a24aad4291a494a3284c35356a214b55e92f28d8a234bd27e8a96cc4479454fd394b6b228a9cccd23273254b60a1819fa8b25267114e6262735f2727f27d46122479428d274b52b5630d) (k 8 14 0xa3c344e6a6c7b061ee8eafc4c89c2c9ea4a4f469c96262629ea4b138ea42247254f4a13160a496222d4ad265318588ea2b138dcbc3160a8ea621429291a62c16362631d4f432c91509930516a56b162626291324ad85cdc86a7a9697aa2889a2347339392f52224289a3725454b51159296ac514a4caf55a49446d8a5696b1542d1164897c94bd0c342b2aa2a6a5a94b28e4b0d4dd158ec9c20b3d0a582c94c52b52191a3a494895553d88a6249410f57538de92c8c91cfc5890f335561a13a5494a56c944694a4951d56a6459c6f97ad6a3abe9fcccafa9e26d7)) (br 107 (k 7 15 0x24258c5c8e8bf34cd1214c58691348e0b3913247513415926895e27a49d1eab26ca31151f49b64926ad2bc4795aa562893aac9f5f9352b52320a992957725226295176285594ac52b4d12bcbf2ee2a314af2c4bf2ed252149982cbc21c2b5258faad238ad0c5683eb024963aad6491a2b525528992c4ad869a627d2d4351d4557f11) (br 139 (k 8 24 0x2f4e2549865f34ce10bd389762f4bb469c20ceb3699bc8da4a2ed5b3f0d3519c20a32cd7a5094e549625a9870d3440b369ab6a8af4b12d4c386d2496cc4e18d9494c4e197846a16549c2bd2c4b523ac95685d9870d8884856654b4e4a9f1395357a52a2256956929c2698a55998616655946a6a5e43622bd385251464ca5e98a2244566d324a98b2492a22bb30d3e7f17a549a6619767088eaf4c32ecfe0f2c08c6689865dc3486d24a2a5f3116654986569a25dc94e14fa1c29c955aa4a3857658986475054959262a3c23ad34b5460b32d344b5434c524258d355a10e3e92652986c5384a934e4a30e2297) (br 147 (k 6 14 0x111919262b556bd14ac334ca090d3164a5044351b4550f2517ab59d91b474b124b1197856c9541264a7559412d61621a5ea650b17a8ac458646d2170afc496767095616b0d4b6171f) (k 8 19 0x59ebea3c6d534ecab385131478d95b0b0bd204992b61661cdc15a932ace15783152655a1670abccebb88b18c7328c57216af3868e1625ea2c455054988aab61670abe6e2651b4450b0c55799737384de26481324bb2ace1132659c2af3b8773845e9314c9965f9c3373f82f62685ab52546d11264bb2c4cb1968d93292afce14385f9dd670bf89a16873851e27a68cad49495313850b4fcbc8511531546928bd316362950b3855a21abd88899659252ecbd0852d57a6889565c3492a3665935ab8ce3bc542f4c996a6b0b3853e2ac2eccbaba7c5593e85a1c773851e42c92a72254c9274a52c4b32ee2285a7ce14b8316baa0947275353164a871154457a1bd9258cbc43aceab1152f4b554a6a9f0a3ce549293434fd3586a5b0b3857f1f)))))
(br 109
(br 135 (k 7 14 0x1054344c90a2754d528b92a4348ae4f93561a3c7b16d5fa660a91c944a91a9e93a6697b2f042ae4bf2ce0a66923929512352386c6c30d1e91a26187054d4a5264bd5995364d6348d132cc994d890c151510d45932bd5f9254bca550adc2d63e8b757e832f3462a6685bc8e4a4e52586a16ad) (br 103 (k 7 18 0x2951f254cd3248fa6e1054551a3d8d2a099a852942a646bd2bd4e0e6b1892a9e9592aa969c14bd5fc6c8f84de0a85ae4c98da5e8f0bf869154351b2fca75ea6426d7a5290647891a3e54636bd5399a54942558a15d992a314234d1e06fa7a72a1c8d41494a14bc994d8d301e51a28ae4912a51d829256684293645cfc375e892d0c428ce6b2854b235397eb7) (br 143 (k 8 20 0x9dc9455d471ccd1569725d9472f46c254a52b5a2b5a9ea08bd2e5161434d50b68936bd324a2a3aad9785995abd5150d9ca4a4550d4963612fabab4674e52546c5c943473d8b34dd471154d4b35e992774cabc166bd26cc9284b91669f5190a345327f064ab4b3494a357a3650a1c24a8eab592689422b5765c99a8f02b5f57a5055a0d38ea824cab4959290b8d83bcce5ebf099a4259af66aa094a1399aaf49d434cd17b1d5188ea83435693592a36a7) (k 8 18 0x16656c751914e5e95a29e9fa9c8f2e2b32860a1725995b7185a761bc45cfc8fc38afa9cb3138a734a331b11955d8726e9e2cebca9cb92845e9365f9f8a72250d14f29a33794c44da32a13795e264a115a5c936af04d2ee1abca634f3bc8c57caba9e9cccc1e845a9c992cc4f1b8293d918a0cfc8b1bd755fd6b46caf8ec4c2429ca7b0510b4297b1d10b2a60a2f63b378d91d1054767f1b1355ea3a86c2c8e9411a5319b861c76164750b89a756e4dd3342c21636ab94f1d56842ac23aa6e15342cfe3a2168f1b4550d20a9aa548ea8264ab64abf0a191a8ca16775692a235725083462a8eab4998991d494a1344b94d84e94b131329294153d332653189ab4890995e91550535295255ca6ca15b864ab4d130cb922685add1e2c2ad26ca108f2652556add2e4f84756e42a6a4caf515494951335ea3a92ab57f2f))))
(br 112
(br 150 (k 7 14 0x12f15a5c98a5194f1aa4cc7d662c586294bd2e469a4a5cab53e334c347c5c2cc8b1eccbab63da533f09d5991656a3c8697a56a7e2e45e6e132569a63dc5ccb4663ea717a172ad2745696640b14a52f46295b5b4a62e17a94c5d0d9b91746cab48e3eaf13f4852b5694749d358684f65f1149d1b44d1f5e8ad62afc45c55a059a4353a52850a229f45daacf) (br 134 (k 8 17 0x4fe8f2532d43048887553164e9889330e4a28e3fafe57074dc9592e92a6e90abc63cc593a4295c3c2569592b3c43e4e5445fd1ca8a8f3f4dd278d863575a8b0251d27a4a54c592947351494fd5e8799e335613143d932a393ead929452a2b0c951b4646199b310acaeea9dbd47a2a4b2b83c5c1972527d3d4d51b4ae8eb5a76618950bf2e68e95a7666987250cd92ccc4f987214660e4ad254653546d5e0af9593e41a8e953359e19e95173354ed1946c8dab32b8bc448d8834acbb6794345e4f23) (br 146 (br 86 (k 7 13 0x1532ad3334c9304fc1d37a9869a7e5e9dc8426669c865e4bea69da8e9513ea390f44d2197a76a909fa38872fc83a7d3b2bd37a9acc9da5e27e8f2b48c8f91e4b8c94f8931524fa5ec9146b32d495126b95794e12f4853ec941c972e4a7698974fcaf29d7717) (k 8 17 0x5053b83946b30fa36c5c5f89741ca728c8f265522fd2f21c29ce250cf42d25e838f6479467d4f827e0e8dd1ca34dd2744d1f5983248f2e4b32eccf2ed7441e9689df4899b62eb517ea5a26174fa628c5a6a149e94e2ba3ec3d2b0da9f5f87d5c8b36492b0a32fc7b2accb2ed744d093599f46d62a54b68ba3c8b32ad2a51a269785192b174bc679744ac3c97c1d13ae8cf13e95c1e7a27cc52ce9ad518a54972355662e4ab2ccbb314da13e4794eaeacc27d6664b4c4ab3cfa2428b27cb3a6a94192a3afc2730f445195f9465294e62cd4cb4a85f98aab294bb29c8b908a7294a3314c914e62aee2e2de47a7f1722e55a771f095b55775962ea9a9a61a77072228da0e51afd66cd)) (k 8 16 0x2569989597c45311074ce229dc852324225622ab95a97c7c2bd074a894afd115ac6c2b4915fc4c2ce3227abf3252a5749d53572090a62bf2bd2a599731b12faab0ab08a39ec457a2f54a44cd45995a509214ed2344e7a8b80ce45cc67297c5e8a4c45ec3d179a82fca732e6a954acb345e3245c7d26a2429da3e9ca8e95afd0716acf9ea549ea9aad88b342429dc1d134667a8b92f5855712f45e430722f19a291717e8ba1f1b32e6ac513187a3e918cf8daba89a2e25f1724d292531f48e8a4a52713f94c7d2344e7a2631746d139c9313144a98b0f11262c6e6a26a9f13e45cac83acc6695a3166b178c9552aa67a548caaaad25632cc383a5e67cf622d5))))
(br 130
(br 131
(br 94
(br 98 (k 8 17 0x1615e4b0aed474ad7112b2f6c8a9f79aeacaac8bb326c321161968bb246b30d16196ab2c2c5569121388af2dc92b29ab552bab4a7e9585964441564b92e8d524959324e24acbb326c33d03489137b545dd486191d4f564238baa7db4d8cf423a9f55389213473fc885396e95b5461dd4b2355754dca4b2961594316a90fa785953cb9584bb410b243e6e2fab65c89330d4e17c8b4ecf62ecb330cbf29c6a17d5b29cb91167b1f8bb2ccc32fc922bcbb30cbf2cca7298b929e954f50d2e869234349f42594ab92ec4a9725932413d2e5fa454628d7930d3329ebca2e61abc51986bca66bf29ce228286a2e99a444d94e550e2b914e879225ca956f39) (br 92 (k 8 15 0x2fca3b4c87adc1c4a54f8fe27d7e1161aa449f5b95f6713e2c49f5f851952c35390b5784994a54a5c33abda67d0fe878339f4951c40fc5c3e8e2a7a6651c9d0b26d3e22ea09170b5787f538911bc9f43d6eb3256a389f4ed3349c9da8f2ba287d0c3acae2a2c444453e959245d2b271256b8e265a2771b52d4528f333132d4869210bb110b9d267119e8999864fe5d3f2665798e730d1331dca761a8e30caf9796b4e45f95f472961613345a44a743d6f43) (k 8 19 0xa325c872cc59a4e9f24c8d111204c95fad649a6c22c428e26ac2c9b09ca66878bb4d66575874ccb5a18b327c38a65332cb6b53eaa16a4fd24526164facd17ce8526164d9a6264b5a1acf220e26aacd4315357652a4a229cd570a2435d4cd4f10b5a5665195e5d9a6a1d244fad685a6eda22eae96ab3189aea9f55b08b54cd3b27c99837a6d274f926b39e91a9512613d93acd3e5ad868b96ea70d35785da571753cfe4b96e0fe714f92750c3891a54b0c54abcbb13eb7538b2b0c9327d1709f85a8669acd0613b938971fc9f85a86b314ebb34d2a2cc931ed6b2dd0b4d93912287a732733ad8b124ca7293ccd111868796e4fc846194e1b9472ded72d15961a8e4fcad7f0d)))
(br 139
(br 98 (k 8 16 0x2ec6f22c972bca7059ce4472254fb08afbb8b335cde67176599743b8d72ee424e5254a89159952a3296538de6ba3c122438fea35cc5d8fe4e9465a94e9325f333b8b08de52a4437b5c868de218b275458bb24b1318c46a4d022169159adc27e875997618c71204a9578af6b8379a50b4bd1e5bb24908da599528689fce4bb4acc915757afe97a9fb92182dc932952216c474dd76959927715e47acc48a568bb082ecee59abca70c921a3eee4bd3f17cc92cb0cb69224fd2d17751928a7284b32a62a24581a0a42d5) (k 8 17 0x8f1f4294912a4fa6a96a294b5ae861a965a1fcb76693ab30fa51c3fd444fadc5b94ad359859aa51f2507f1ab0b2a44b95ed327566950a7618b330d9a698bb34c4f93ab35b92b0d162599525a8b32756e30daa1fcc3668b7186cd868a992a842d49d5b9a64a8c28ca26a26b733542324bb13a6694a389662d4a550adc5996ed392824cb396a4ab734e1ad70bb34caf4a8a323d0b598d729c9723424dae2153f5994ed342d4a548a3174b32ed0b234712a53e08f49a2252a7c8b1664fc2ca914e9f8eed3618214b250ce4199a6378a32bd1631b5c3a91a42a44a38cd9c9af0d1ae35d3a52acca9038a749728439a34a5c284714ea52848d25f3e2358119a7d6eb9))
(br 134
(br 97 (k 8 17 0x27f0f4e499a5a85acb8b106052d6bcf644fa1c58cf4bb088a4521b1891444cd48475aa937525435453d4ec9da7b278797625b1195e1c2eed6a19278590fa9a5649d114852d2ed2bc38c0b5649a7ecbb1a9ed4d6515296dad0bce94c5954d61c62df4bee744cf1eb292bc1abe85eccde27eaad4d6542d5f4ed264f55118b39484aecad2dac95156565123534ee2220cc3d5492c3ed6691399baa6a1a7a236914f50f34d5127c69ce64e34c2d69ab5aa71b99a224cc31977394de42565119595117266d654996dc43b9522349d4f96e2346d3349d176a919a46b362d9069f538b727c4993e54a9d424e56314f2b2eca9628aa91a31a7d975b27e9ba4e998bb9695924e5745) (k 8 18 0x2867f2a49b9433195299a4e95cec6595e6b9a65d96a9304e52149d0a4eccc995e4b55f946579a65d93353d730b14e4c8a1c3cd72ee4211e9fa8f4f576724e67a2667628e4ca45394ecbb99a2251d3935cbb13935d1653a66c508b265ae9d9686ba1e9c922a7a649ca1ea7122a8a73339386bc6d115a86ba1e5d933a39619d88519d9451e66519a67b92adc5a8b953cbb3f8c64d85dccd4f2d6162d48f26ca72bcbb548b126492a664593253a745dd474ee663194659b342e4bb9992651a3451ad56e9f))
(br 149 (k 8 17 0x6b94f6f63c53c3c6296a5897264abc62d1c52976648fe2c4c96b91f5f1765987b6496232dab3b0b52ec2eeba956b84ab14b5578af698955885faa4929325aa559232dab2f1626486496a5195e5d94a7d224a7284b95488799a5cdb4b1941265675f4bd364689296b3b5053324a8797f5393a7c5c89da3d3f2fe4e143271c6be4fd5f63da1244c9123592958a132831ec3ea8c1646f4e962971dc2258a5097e65abcac88d49a22a754824d1165cbc2b6999bc43629a68f0c52e6b22a54388afc3591a49abd1627a2ea22529f48929ca12e4929729ec9c92a925cdb4509722e5535f03cb2c5d2847124e8f14a2d5ca353ec3) (br 144 (br 98 (k 6 13 0xa78c299c2d2f12a5387b234a74984d8f649b4ca312aaf2ee5e2555b2e616a5159654551f68e2ee161f65ed524a308de538ada4a755549d43c49b5d1632566b721e6490f13ac92ed5209397c3d16c3) (k 8 19 0xfa969aea5274cd0c359902c917d5152d589336494a1765f9935d1359d6349daa89f17eaac2eda952920a5b893361704753e8c32049a2ecbf4a94f4cf6a1622c6c27d162369024d2575230cd52df3a354c31aa5b93e4ad87224cc9f24c5f9ab0b30cb7c286aacc96a4e9f19ac4ab349bc86a94a7d14a6d6355d16614a554fb34499629d2deaaa11962fe5e5b4a94f899285815356d295115046694b2f5b8b75b49fa732734d8614ab70b753d665fb4e8f2511a3b95251ca9498a58589d12529d666ba948d4f90f14a8790f07229b5d3a1d56746a2c4e91aa90ba6693324d1a4ea7d6e16d1cc97468458e64ba34fa9f4e50f2eca92cc87a728521e4fa7586b9)) (br 89 (br 169 (k 7 14 0xc913364a4c64a64b117d6287d25c7f2bd9243e76d513d284c594a228a95d5ad4f9b82a4693e99ac91929326462952698cd64b564a21e6747129b693227e52c953b24b3324a50ca6a227b29af852c94a12e64e9f09d4a8d524542324d5629730b2529ca6e8aa22546661539d2669c9a453a73519290f32487c9539284b993a8a49d3ec3) (br 174 (k 5 8 0x266a3a77154450f06aa8495a4ca434989bb93e18b3f9d98725) (br 179 (k 6 9 0x2aa9ec9d134cd0f46c3568e4f9652a5339d987251338aa16a094f504c396a268786aadc9327d3b30e4b49) (k 8 18 0x1432542c2c49fa396d9da169530c3e93a9ea16a913d4e63685a8a879336753d8a91b30d0b14f1396866a7aa133ac49aa52a56522766aadcc31869ed44d392d24929296294251d6b4ed0b4a87d275524950227aa0c6d4543d154b499a83292a269c9693ad1429e93b42d024a93b42d5227b294b461a171b27661c9693a32c22db4730e4aaa9479e8cd4b489ccc6747f35d424aca461aa269c96939917230e4a24a88a5b99256c2aa84f9878719d28e529ca4a9693a9524ad719a61d16938f16251d5f5b93e6192d4a6162c4a527c2c572529aa50adc4e54f2d52a5cc2cc3a4e144f64e87a268d86196ea3cf6522dca930e4a16a539871b25b1544c5154229cb54aca49d98725a4deca3ada152c32dd479e9274cd0f4a58aaa89ea724f986afc6d0b43c9ea9b1521689cb42d67a4aca69371)))) (k 8 20 0x24ec32ecaf16e588b742e661425cadd5f49d0b61906bf18f54d8626e6641a9c49a3641b5c5c8a73b9252243ea84b94f93d1dca52e47d1751630d471555fc945fa242657e9526c9e8fa4e9aaa10755b94ab90d54a54197a7652a1621e6f10e5396586c59f94d09b92b14b918a5cdb4be8dab69254569b49c79294949292a5097262cff0a14e7d555432249526ca113e52ab2b918652b14186bccf4faaa912a192a4d89f355424a5255387d5cd26f62851a0c3324fa4d9966acf49516a2e8fa6aa845bae4c50b92154b2c67a8db8899cf44293725186b9284a5b14929254557e2dd7349b385ccbd3b4dc97ad69da8eb6aa32509b62ca430cc91f4b92964aaca6ea0a8a2962685a2a2855594d26ba0952257f3d1555fc94a115e4d94e5f8872bca76194ac52e45793e30cb15f94243d4e5cd26a6a9)))))))
(br 134
(br 101
(br 97 (k 7 12 0x4f4778ea721dd4e29d3f272bc2b31d4e4834aca927c7793afc4d65691895ad450a7c95aa64ecf0671143b17e59b38b11431baaaa99585bc6d75278b717e5796ea9319270973fb0f3b0ff7760d661273708d3fae2b70d2974592b13a66942412fd3f0f) (k 8 17 0x55d3744d27afaded723ca3a470f2469b90eaf10ebf1394cd2d276afc6e6e4de464f44ca6a90a4b732f65364c6316b57d3b4f63a8da4b4316b9ba4b1305326d16287b73bc8c4f63a58ace1e274cd234712843149e23d0f598bf3ba9c51d778791e5fc945fccc4ea36b593adc54a6a29d339393d09b53933272fd6e2c5ae9f25aaea4a2d52595ad648492a6b2b9b8a3cae6624b2b1254d657376b9230b79293d4acbf5a8bf48e674757c4e52b99a4b378d92147491a7495a6a9ca6e4e63a50c7324e36b526e91a56a1c9460479918a639926a72476b878b129ca92dc54ae45c94e275515496f2506323e362553a5853da8ad64ecf))
(br 98
(k 8 22 0x9ca76691ec87a2e93b0c45cd2b290f619028584fd4f51ca76b8bf93a2eab3d8ab2448f469271b14f23dae93a865f9171532761a8c16a8d176b21cb12289252d4a724ec33b93749cd7b393729cd744e2e16ad743cb0c5c5a94e619dc4e1e45122475234622350b30c7649448a9c6b35cbf224a38ea9fa7242d768792328c936b97e772288d3344992e4d8a2912d4b891a890459291a8b8a12356a3794e619dc9e0913b8e43885da9c9b3b944668aa1774d5d543585393bdc4b24cc7b15cc33189b97f3913f5397f47113469870f14639a1e89b5d162bc6ba4e8bb5a7b1815b47b1d4bb35c919293dce8a4a7620b02915b69b652b248a3456672489770b408495222ba17471033912244849a45870f59adc43cbb11a48ce56e2dc9cc5d46bd)
(br 107
(br 91 (k 8 14 0xcaa709b1b44d5391e8d11d2c5453286514959516f2b091244c8b28c9f46a6429c8a2b9622368b27d1a22c57234b127ceab90a7266469094f2653b938778b89bc5c8b09ba6a9c998d853973230f6458898b9331bb589e963955358112359106c248cd344c2c95413471a4ac29114fa4a425fae426cbf9fa6e9dc764a29d252653f1dc4ca7eae9d1024fac2ab96527d224482ba2cb327691a7d7210a4fa9c23cca8dc5d622c4891c532cd22e4dd0f13e9fc9c53b98a7204929dcb0a22899184dd125fa7b1d16d51512b0a7a3b9168d2c626b5) (k 8 18 0x11e2a887a469ab3ce210335b6abe25e4e4dad454d771146967a5428d9e669665f8bf21d0a47a741067b54e6a9392549c22c9742d35394448f28c715b44ab4d56b9028d238dad59e29d725d84594eb988a342e62293222479469d8b934e2e91848e6ab6abe4ae4e46ad4bf11e46ae59e9f1360c72726d7e469769919a14e5a9ec3a90a5a9665322e958d32350a6726495a4e89a3e222d5492cc9f5188d34c66a9c6797266c5cb526636b1))
(br 89 (k 8 18 0x8724c508fe8ba22c324e88aaca7abe9714e04ea164e9ba9d87250bd53976990bd21c998ba8c88932928c3538a755a3c1268519e364c91e0774acb9389a64499c6994f42c6d2517a5da64318e285a3ca38ba7c1871b4444c93f251864fa1655b2e8f9391b50d251564fc468e0c34cc6d252f66e51afc8ba6e0cba27395191388c5d7aaf0cebf854a9caf2fe361871b4785fc6e9aa18bf286c327c8f92c3c339225c492c753a4f9258785fa8493a16565219ba2f1d11b1269d93d54a1a4a8dc3c509633912546d429f618a727cbf22d1723aaa93e9d2a5a621658d1c61a1658d55391630f09e9454e9f5c81948a1c88291122bc94456439445554890a289c42224d525224fa045c52240a24858454fa1eb90419ca225cac59a24e9145d6508124672a1c750f11738a7d7ab7) (br 83 (k 8 17 0x1872b50c6b44c234cd2f5565887b6195e4ac5e916830f69f1a66767c443d98645cb3c6d7a11acf26d1734d1654a142353e54a3c618ce47854b3cf6459261ed3e21449d0a4527cb555c9448912589362147922c4b43c51d0f3ba449b2251a668774e9524e57a1cd4f30c93c8c61c3d3eb7162274bd5ba8c4f98626a4daaca1a6669b3c41a7c1bc99cd50ac30cf5593e13e37a15862b19e4f84fab22fa15863502fa164ea3a6e3f8d85590f67c6c43d0ac32989b33c0de85205572530c4d9a69f33893aac9f13ec333c93a8e9f9773308334d9e4fd872b44e2226a888ee54b0c9b1021dd3a4aaac61a7d3223649c77619a71d2722a4811de4e9b99a9151ca3a729b8b193c4c9f28e58858917478993e63ccd27d870f5b81ec8195b3c9930d46bf) (br 80 (k 7 13 0x1624f98657c6c2351e619364ba14a308ba730b30cee0de619dd1a4d93eb7033ccd9e4cd564f92711ca91ed862acc34c82e90222a3a8523c40a7c3b8ea4aa6454b0e4a24e95a16cf264c35188ec94b8a8ac31469923a4fe4e14d1392a36b521e55e3a48a756ebf) (br 77 (k 6 17 0x99ce52509795a6e85a365bb3c4f8c292c9ca7aba92c3cb509c96f3f8da2695867a16589325b9d467216832449296e9f0fa5adc437c752b938cf264b11229cade6e2de1ebf) (br 74 (k 6 12 0x22249c236571b47a6ecf12b4dc34a3d9f2543c9f2bca306fa79474de662c4a95a8b1478af272b12ac9f4c84ca87274dd462664c96b2713f4fcad13888ab28c8f1ec8121d3b1a69f15293a664abf) (br 95 (k 8 15 0x51c8ea5a9cb06c7abeb710e3baae2ad1d5b94f4f843e1d57bfa722a5352de8f1b054a66c351cb8a72a3ade373704ccdc9fd1e3646cf646d1e5549ba271d4e49f2274f51d6e51c2c61a8e4fcac88a724794629e9ad5cb71525593e5196f4716e51cde362733716ab753e16cf1862d4a8a66722ac5ca6e41b0c4f93ab517a558ca44a86998d85a8ab27efe27d3bd1a0c2756561a665aae44c8ca214fa66db51388844e666f22655a645c9524e93ec323a4fad56e274a32644c8ea5c9524753a5aadc2e59eceb0e5ba7c12242a75125caae4b270a9204ab2d4972649f30e4a27d3b2c51e26461a6e3b93247aa44f91c558876199e3d91e7f8d82c4bda1a2c532d49927e319164fb0c929325ac4d6f0f) (k 7 14 0xcf43caf27cab18669a4e272589528f6793f1b0932c5392ad9e4ba1416254b3c8f08f67a7c9f91ed32ee5633cb123d5e0a99592747b3e8689c442f4c327e2ea32466187324caf30c4e99a8b18ca927d1e23e8622d250bd9ca4b1743e26b7))))))))))
(br 137
(br 139 (k 7 19 0x11d5b8a9578c914c2752f23c855b99a6495e5d9947d4adaf250529265596eb392a9c355112ad665896a6497a951aea10d349c428451651a5eade7235c2f6726bade5e2cb2d1279cac2aca83792a62234c4ea5a334a9a0a5eb792ae42f4ab3249f937a7a92b716e8f9c94f29ea4a3d414ae5e25e59adc8f1934f4ae4a15ebcce549494a3d049caddaac5) (k 8 16 0x302aeab2529729d1b47d15e5f8a12e56e559626acf56d1393256e5795f6b892ddcb157e1e2bc32d26d72fc3154e265275f9116baad0ba9acc5b94a2744885c9429d3a96ab724ac9264b15f8bf6290f5fcbf24e49b5c35d4ecba664951d49d33a3835ecaa3c952d4cf06b71335bd7c2fcd7559275342d673f11128d7e918555795853f9795685a92bf29d2a29c4e66e8d9492965e4bece93a7eb71238784d9a6912ed0f97a4ed508b29d6e93a8d8a4b40de915bcdc4dc77488aa933b398a915b89154d2e2dd5f2f49c2de6e4b20c5753f5bc3d72bd18a939ae09bb5547578fe3d92ec518aa334c64962cb28e5e93264afc5293269962d7978d315ec529c64b5e472b))
(br 107
(br 155 (k 7 12 0x52c9464b14a1ae6a985bae4cf8d8b1ae6a9926cf95a2c33d4647862a8c856493228cc5494735b8c540814aa36296e8b3185bd252516e64b14db170b5518e257c9b1725dcd5216590a2721ab2c49215624c82167a4ea569fa2eb52c5925cd4322e3e89b2251aa32654a9512521ecb49a2e27eb926a4967f3d2770f125a094958a3b172d69aa7690c9d6eb3) (br 158 (k 6 10 0x4ed234bc9349cc90b723e7e9da5e4fd9393a7c9396e87acc4d5275a92311a8b5c8b527446de493c94a74a827d3693ad4c52bc4facd920ce47a542152a50946b50cf4a972a75045753e51acd632b) (br 161 (k 6 11 0x141a3a1e9fc853b4bd2727e9d90e87acd2312a469320993d94e95588928b9a789d2356a53a559e2642fcc61990f298a7a5ebf5cd46cf459672b) (br 164 (k 7 17 0x51c3169f5333ca6cd55743d3f18a9aced2f10a9ac8c479970b73272ed9b4ac519a96d44a6cd4d33b89329b35544d32085133ca52a6c95049aa04b329864b145cb46b734d35d481d71264add4129b3534f0a574b2df52d14acab2541b0c5c0f6a58b99634e5e9188f32d261733526cd332d3e09f5c92b3515e5297653a6d9e10a47a544da85632b) (br 146 (br 149 (k 5 8 0x1a7171ed230b352a4c2cd9299065accbf2bd929f057a4ca39a89393a46cf) (br 139 (k 8 18 0x282b7325350a5acd8358c6f48d6e06f5bacca32ad539389d1f5a62e66a54d2f48c87d2c519a6919ac69a46a9e2c8da0c4b6c6a9d6f2e5952f51cb6afeadd445454b5dc859fa5f81147ada5e91c4466a3aaece541e68cbd8d4b132932cca334ca8c8f76346bba973f243472bb2f2ff394d752772c6a99a69185b8d2b91d4cf3247d2970a5311e4296e5745298b4d27e97a6a4bebac68b929535a0a7452cb47d3b87d2429a8b7324b29d1b4852cca62ec96aba5054a42adcc932d84648a32cd239a8b93f8a32acc92ce4e2e5a628cc9628d31029ac8c4facd6f4f) (k 7 12 0x2e46753a9524e2fd56a796eb35742cca6cd4d33168e2735352cb733e4f212a62992669ac62ac9327cb5a36bbadc99445673f12a4593e49d5359d5b59a9f3b0953366a255ab4fcd390cbc9793a24cc933c498e6b7908bfa375359c3c2dc5bd44d312a5ccd53f23))) (k 6 10 0x55ebeb6a6a69d7494a744f94a46a5e4d9552964eb6a8445d4f2d52a28d1b45893598cb1468d89d659fc712353e4d47f49d5314c65c8d9eb904aa9452d565e8d996c5))))))
(br 101 (br 149 (br 103 (k 8 18 0x16a46d754911f350259767d9e8750ea7d2264a174929d4bb2354211f3759d4749c975caa422c9325d523f96146a6a2851b939144296a9393c0be9329c8f4e89d58caa494a12e636172a91c453a6c7f0795c94e8d459649a88f2bace23a8e494c32d64e0af3711ba399d1663050a2ca74953a6a850ae4a92251b211621129d15447c6d526d07d134651c67a2a41f4932255253a7454ad64a50c4ed544e9267d1168f5c8b9909dc1f4719e89d929424693523c509168d5ca7c1f67a48d215096d49d3592a044b9399baaea39434d46e50d35229352988d308de2bcbf5388daa49ea349ea933549d6a2a691ae44ed5549a79554453d49e665b4b1adb431733549e4a95) (k 7 14 0x9f30c2b9775725c2bd869189f30cafab89f0a91cd26116a927cae3fb0d2e12e499324fc8cef0f14669a46a1d1c54ade25c7f49861abe5f3708d3144eaa586a70b59d850a7c972a5862aa4789558a7c9aab2888ee54b0d4f270b19793224ec943d3e2a53550c2195253c3c4eb628ac9c53a4e97a7d86bf)) (k 7 13 0x1864f57dcab0250d414f5730f4cc87c6c2aada3496a19e9d24c274eab72d572629921555ca7430d12cd4f8b6972cf4acd44f90664a7219ab727ca1cbc13eb96553acf13a579164fb0e1e4dd0f8dc844d54f54e4e579351934927ca5ac6c1b0e1eb3)) (k 8 15 0x6a8f651b1aa6a7b2b1465d96614aaf24cc3356562bd0e257351bc9b8c94e69e95abd1e1aaa3cacf7171763d9236190e4995652a9c0d559952c3294ab53c9c53a862748959a4229e561f4914b94f3345294f55c5c55cbc9ba8659577256b1a878359b0d1f0f0ab4794613552566909428f2a445a8d86bf05fd43a09aa60d86b387a761932114790c3c59cfe6e99a5e51cc94e5350c94ec864e91858d7353d233b9033714661902a7112a0939325866aace2eb7))))))
(br 131
(br 133
(br 106 (k 8 16 0x24c4cd1c4c952bb3245dae31908b53c9945d7a5a85ea2c89c5cb55b8bba2c9325c8f2c4c96983ea2e4caf4a95d83c9628f25c4b696aca42af1168ba9e7f23296c7d66ad1a615a4ca1c7911e5bc4ccd59888ab5528907d22d1f25c7f1bd662428ba8a45acd1e324ad1668f24da651c4caec8b932ad57a545b89916aad19a96b25669b12d4c515a38fe4b96e34c8b96ab756a8446529599792baa6cc489c55295e8579667d16633a2c5b9766991e4b92b332b6c390890d749753c5eadc9fccea62dab0a432d0ada2cc52946490d3498a5290c562ec5) (br 134 (br 88 (k 7 16 0x834f9f49d13a5e9951513e4c89a2c8ca27c995a8852d53abf1115aa3c18c18ee288ccc99152b55f8bf5d95e2fda695088ad57e66a6c2fcaf34d594a93a66a848d0bf53cd3334b74599129b494dc95998654555b2553212abb334bd8bab42f69e618bda28ad2450a2fcb353ca2ccc6995f1729f754a8acab4952f62ab9) (br 94 (k 8 19 0xbf2dc688bf4a9265b95a99169a3aaa5b9a4811a22437953c4b57e61976a7cce8e34533498a2cb5274ded6264b55bdc44b68e5d95a2c32d48539b8ee4587722b4954c902267470b996dac5aadee3ad0932dd4714cbb98a5aaa8bb51d55b0ad246c8a98a4acb52129f39b8e8451e622ed63909315b55b96aaaa49214cc8da2a90a66c296b4725a99dacb7b8e54b4ac25554923ebbac3471a28124cb7b8e24988855849b20445932b790b064cd27a59314fd27b396b14990a3747236939325aadd7f4d12e4595e4994624ce2268a927d7e1fc8b916a7abc9f13e5794651c815aafd2a4d9495c44aa7d395c85a90ac8a7c8d28da24e48faed8a22f75595553149556df420d0a5a97f64442db57ead9332d52a16abf4d94f4cd5a53d3330d7311) (k 5 9 0x90946c534cb905dc846b28d8a5cb0c5f9760854e96abf2cd86990a2ccd725a85aafcb96192b11))) (br 138 (k 8 18 0x5255a2b52d64acc254a09164cab566b130c17f493e9362fc5f95d266cf315849997f494a81f49953e5e9da6e99a835d26649d333ed24a0a9264cc55a1754f2a6a7d04a7ccc569228b30d8a49d33053a0d24c35caf44a8955c93116e4fae57a2557e2f4a52dc5eb258a34d4114928299ae57a98a2c5e99258a6299176525315e9f55b210bd0fe47b252a449211415e959654a52d593490c92ccc55a50848af4a51125dadcad0852b662a0b258a2949513e2dd5abd12a5697ab15cc5c4852f528585492e949485290c7222948126498a56ca52c7b0fcc3a796aaf1a6226a7a634b05c431655e7f2aabca62618955d8832e5669f13e042b8a549926259a7e8e40afd7ad1) (br 150 (k 8 17 0xb323c8b2e434d165d966b727c27cb3255622c4954cafc0feb327d4a3a8bf4ab24d128aaa8cab28b8a535d2bb492ba994cd172d6a3926649324dcc52a104a0a668bd15755748ba544f9368fa94c893eaea2e51666a0d24b28ca45d4d48549a292b31165526d65c6ba99d555a27c5e642a4d0453149296827d14a4ac5c5f93e59cccc35c8bf171a39711a4992e92640931b2a5295252a6d542b49120d5e5993e61a95a2bd17e40856afd2a2c498b0d668b8989768ba557a2f5172c57210295295a2cd0b36492a2cc3b966af1294589340966b78b8478db172053f2cd862fcc8a822dcb38b986470b9a689245d5b6503122eba9fa2e61dec16652a09864be2f395e84a8a349c7749ad62bc9d4097ebd08f61a3461a95a2c5) (k 7 13 0x5dc84ad2ccc8aaa44c712e45ddb591283552736190af45da8e2da5cc8672c311f2bd4d5047715e8fa5cbf5e893af4b34856e94cc5191625e929446ea3456a5285d9a28d2958a13f2664240adc90b0c9492a4d972bda284c9034d294a2af468ca511326ca4a4992951112abd326ba18b2117b45068af529a699331466aacd)))))
(br 136
(br 134 (k 8 19 0x4b53308bb583dd1666a78d72a48d5acec659a65d96a930955c8ad2cca95d99a5ac5c489624c85712e48914aaa4aa70b2a5c5c11489b2917496a6990da59ac55a14e8b962ad4293d484229334527ecb91e5dd95754692526c7524a998eb4731a4da4a42aaaad4e85dc6466c95275aadc2b4eaaa93a18cbb1fc9b4a90a548a75a892ab43364a6d1d456a146364a42aaa9d234b55ba7c9ca7a28f3327699a4f6b53d170b34fa725d8545f88d228945b9a685a2856a8e9cd14ca2a49920465ca94f47d3b4b52b45eea16f4526d752fcea24e9f21c9329f7545d2a0b753de493a776b2774faa8b35aaf45fd4768d0619545b6869675453364a5d4d31625e99b452756529a49d7b5519b255389d2a4b52f56621458a349d4944797e46ad57227454c954523495ad596c3) (br 94 (k 8 15 0x57c27d1324cfeb334c9b053a7c9311f4cd3e9b49d1759a5413f5d8a92f30c438f67f27c57aa44fa6cd32de7abf24214ed5614a504fde532a798d26d1653ab7559691f5b499cb68a56e9a56ca76462a0d53892a369522553948d744fccd4f13f4125e439264f9f4485335ba9e7aad05995a3ea86b0b0aa5286959692da283291f4b45528b0a42d14959e95d4bd2113f41257616a4b0e7451d2bb0e45850c323a9e4faf6c2ace4bd3b4cea65ec9f95cf62ab9) (br 106 (k 8 16 0x13b30cb75295213a69335452d4e22cacc90943494d35991e2cd367d054c956695a242668724e3f9369f599624ad33495760b34f90ecb57a544f9869289f4ad1227c934aa9c21d3b92a6629cb52bc21d3b92acc8b2548f9452464aa99f94f5053d60d7114f911714593e27ccd6067b7910e3ac964229c99a4a5a95e53a7c32d3f2f95ab4554bb599535399956ae2276a9acd2a1064693a2aa8a52cfd522da8790689acc95b3c64969213345b9528cace4a2cc12e2d94ebb20d67194a844b822c9632d454548b35b8b71eda7256d45c5519691f92ea499a828fa579d25a166b728aa992e458515d96a82166b734e4b7909596acaa2c655b17) (br 97 (k 6 10 0x5c887c652759a568b88f2cca752c9416654ae55529d4b150b729ccb243279282970aaeae2b345e32cd) (k 8 20 0x16aad0a52b4a3ad566294b521c994a5474f8a527d21978a6cfe7725095569668acb49592f909761369f59b349699a2ec54acc59b4e4a1af254aac31712d6b91e4d94e4486d5ca9a172534874bd8392925a2c84a58b990aa4514a54864ab30ea648b391e4f967252a2479676551696484b316c5d5a13e599458ba42ad4291a0a9484b392ab53a0b327d2128a77252367a1733308c89a38c95225c9252154522d5a2b54ab3056d349992ac22b4812367a5cc844c94e5949f5982ce7e9dc954513344cb3a5cb55a514569ae34c95731766822ca532444a64a790ab456a3452c8556c5e2a2949f3346b9128a95b175aadc484955ca7a29b2b5546a4b3212e4b6859c86ab7912b1912b8acf55a5a845d664f8dab912db6a8a4852b9eab445f0a36c659ab1)))))
(br 139
(br 100
(k 8 18 0x12d16b150fa428892959a5ac942bca3274a52262f8ce3e87d24ce2bd1645798c6d15e4ea04a7ace5a29f5950494a436d25b852da9bcc62a13aa34bd4b09d5190e6313a591124293b2112630d3a8112f52d21a687a3e89330d3aa992b1411e66c94628ff2d59847acd464f8a90de3facca324da69524a6a91a6297a24d52125534fe98d451524ac52a5660e649a2608a7f59c94caa6242c5411a553369698b1b2d2c56e31531534d54945725a92adda6ad05aab692296ad2744e92f56b4c27d2f56ade4a13f5be9697c95214e5294c69a34c34e4a534ad24d52a32558a0823ea62ad15a8d27434c8d56ac292a944992ac59692d4959ad7)
(br 106 (br 98 (k 7 13 0xb30b316d0e3dabcc30f66189eb2a9d13089a1d4a4a88d23c955395d534bd5482d2671f4baec699864796e509d458461a8f4f96a621874f92a2a30cbb2389d44a442a62622cb725c54aecc621cb72f56669ab434cb34b9865391352d5f2b) (k 8 16 0xd3529232d2266689f598b33e913418ca47913310b3548fe2cd6e10695accc369c9429a9691238a4ab316a61a0ec6b88ea2a452acd771915e4ba8e95859d44598fa40c64a9235765884fa3295acd9a1a6b35ea546196a0a7494fe496325bacd3e21c7f2d4c3418ea488d395a84575495069658a5e544af12a8d34c52d8db8962b7624bd2a26994b5fd6e58d245b8b2e097a34e93410438f246d2d6e66a5e2e2a4add6379968a91165d8e652d6689adcd3928b71c4d32a4535895056e69c96422cc3925c9f29caf2d428a92b35665d34c4b54d66859c84a9a281865aa2ac54ab78c8391455bf72a6a82b751c2bcd32ea8ea0c7e62ad)) (br 94 (br 102 (k 4 7 0x19aa6b5acc4aa3453b0c51572b7) (br 134 (k 7 18 0x988adb3a8c99d2cb1051abc8746966a998632e56a72af21da65493e27d6e54cc318643b4c69adef62ccc32debe2a6c5256db59047c87699525bd1495a9a9cb144b58aaf9a62ee72a4a544ee5b15ace24ac869c7d5346e728aa92a6959176a31a69598a677d2be4b4a397656cc561628ad2ed6e16e99ab5a765) (k 8 16 0x4c49fa62bb2627516434ef2c888547e62ad2f2c8ac2684b91a663394ac47d765b6724bd5995ca40cc935ad665b47526295584afb44b930d1a29c53c3791b394ad46af272958a35d95b134ccb28d2a08e256acc5794e4bb0d8a274a52e4711f54928b31254126af2e4a59ca8e95b1424d5ead2cc4e54762a1da60a320576489392462699b149f2cd490c5175225293e9cae40d69334d332ce96ad5bcb4176490cd2b5f48b59837acc2fb0c2ea9eaf62857b151a2b55226347254b33143d926ad21da62e4b331459ab56f15))) (br 88 (k 6 12 0x91408db0d334b32e44640b2471ac8f4586159cb55a142ba8d3569d499a72851ae9c9961a5a859ab50d2d62ab7) (br 82 (k 8 18 0x1664f8c52e52e538b490932456e2314f227d464968214315acd845491a2359a8506f1464cd766bd854b204b396844cb334e5b4b2155a0775d922c52e4ad8a96520461a6436902ceabaa69a4116ca3d87b569764f987b90f2548a24c862d34d3ad14dae96d5364240e84284b96365a4ea9a6855b950a16b8a12253e5d92f27c9956df46b8adb698a2b6a3414a64a5a8a4cb5294649c912568ad226a2a4a5325232a4d359ab7) (k 8 15 0x43545254ad4541dc8162a32869524b5153354228ca72a49d14762cb44790e9fc35a25c84ce9651c34539425c95b1503bb0ca32058a56cb429c9d28d8a9891e6b972cd5b9154f88d2d4b32a4d316652d5ab74cd342355a5a9254552d14d92a2a96adc0ee40adcad9685bd14ad536422dc818aa358b410a14659a5a88c966cd4b5155b84b65e90a4c3350242f157d16d96a2aa290b5913f42d1c5b65aa2a4a1ac8b18ca337966515152cf462451542add8b29))))))
(br 106 (br 151 (k 8 16 0x12a64abc22d5e43e42a917b5055f2b07d53c37a2c45a82935786f4ac874daf45492e1264e99254c853f4ad5e5291ec324226d7a54aec22d335eadc5492e5e8a8a325aa4d1317a63579a628325465151415357145c841ac9b45a66bd5b84864a2f4c25aadd3ead0b55ba56669a6116a7abd2b09154b0cb762a84a98ada8eb761a6629b2544d1f4a51924a93a524c632899633f548a94a8388fa4aa7c4388b5b9334fab461c3c498e699aee4228e8fabc51d5ec316a5d8f240a4c49aa661a7e56cb) (k 8 16 0x27aaeaa6a491e87175132262cc8f2354349e7a7d11f1925aace7a668fb2505a976591b42c4a54f977495c566548928e2334b12961eb8acca91d6a7191475d9a609929d254cd0f4713343cec11e4e29cfe92a329f59a545981c4b5265254faccd3a996e9b029c95495474f90651e7695b35662a454a32b3619a613eb35ba849e89f324a91264653e6196f4927a268fa96dc42de935d5989f1dc8b17651d665bb3498d642669f8cac4598b3539624ed5e95162a6aa67e27d5f4ecc3958a38d35995e6195243d6e51cb79ea8496a7a9590b2c505255792e539a6658af4ac7b04999d2b3244b598f66f17a958879a73d44d21378f65908759a1492c7e8e11e7917a59a1ca6aba5ea5a2edc55acc99ec8586167534fd2b9d845a829994e9fa42bd09da9a7e9099252acd6ec5)) (k 6 14 0x7d29e4c6822cd86c529e9518ab50992d52a2bb414852b30cb562c54292955e93f30d2162cb45a9ae1665fcf4994ab340aa48b2298b149ea549d5251529552254cb4f87d44c3e9233d3356725)))))
(br 133
(br 137
(br 95 (k 8 16 0x2f4ab324a2a2a4a89ba4f3329ea3a4f6b5e93921d6556541b089fc354f4e45d23a8a82a2eaf5322668749d564b51d45592ad0c95691d454c555a3c1024b8ae64cdc409927727298a428ad1d7a93849e5a86a2abdb089749cc94c89cd1d2755a8c4a6922c5655661a2cd5223b33564c92c4612f29953cb523a5a94f86ce67e456c293adc4cd392662f5324ccb55b95727272a1a7e55c7e1a47d555b5198e85e96f5d4cd4149e5b110a3c557a2f4b5a49a32f) (k 8 14 0x5c8ab59c7c969fc992de8f21b4f25a53d1962cbc868d18e91e24664cb5314750d56858c362227e90a925aa9eb36a886b14d12e42557aad25a62a325092d4c519569195e5318eb562e09b98a3296b151522ad197abc8c9371667f56893ab519a795e478b3484bd2bd3650896a7e93af5214358a1666f22b334dd7211e489932d2fe50a631d14f2bd5a4491e50c3423d5e2c6baa3339a7afeb592d466ae86b143165a66a1ab98b8a0a66a7b144b58b172a65eb7))
(br 134 (br 103 (k 7 13 0x4d4b12f49f23e2d6ae27d2e11f4f26e4f1113647a2eb7093a6e999c85dd679da429cc7c23e874197223a83107552e6cf3f051a54b94fb1a9ca3b2788861a3b272724ce3b378d89bace939434ccd39f9d46713f34d3346d399ba4e2fc756ebf29e2d48510a3aa667226ebf48636d1) (br 143 (k 7 18 0x5fc451d25c2ce93afe9e68851a22bf3456a2fca32d52ebd15aaea342d4d15e8bc9a2bd0b55ee445e8ec9a9794d4ad5ea549acdd7e991331704d4395ac6c9a936389a291a657a8e85c8baa2af51d48d5a0b55e8deb32bcbb34cb99a6bf156b988a7c2cd63166b19a71b08b4aa6ead13756a3743043a0d3949f06c99354e6e6a1a8e50cb3c889527543b69a7115f8bf1f5722e62e2e55eb1) (br 139 (k 6 12 0xb30c32c54f59c6c27cad47566b705693247d3cb9a5caf5986197a4bd3d06c585baceff391764c95e479862b48f2244c962a129a58ae456a72b314d59dad6e16647ade3737) (br 147 (k 7 13 0x26e9e9b9bcc32b4b51365eb14618aba797a4cacc9691d26539314bd2d5615b8992d49b9a696ce54614c9b92a992fa7d2d55a2dcaf89f476ce2f4a3bfb0c51d7ad12e255547a6acaacd3ca98be194b525722998d85b94cbf96ec887e991bc999f4b39914cdac3796e5e825af4fa4c9531fd3c5fd7a5c96eb50455f48f418b55cb0e22bf) (k 8 15 0xa1a64852765e956ad0b15685e9337f30cb988ddc88a334f17f8eaaa30669d54bfb231d888b156d9c4ccd319a4fa7262b0cbf90a629bcbe23688d549f4e46f30d722f692b711d2c535534bf973119996e26539445865b4b9a9ac74723a26b75236851744d49b8dd357a1850e478c8c6c4c636bd22b4d4c8a6a3a96af67228f3353d5a08f476fed59731b23a54d0eacab5622f4478bd26c8f4596aad1629a97ab91469a97ac50c32d5792ab5d0b5a6ccd458e94d4d62a4d65a2de33a9f5547459d1cad8d85aa8b1d4652d9cafd6e22a8daf4ad2c45697258add5f37))))) (br 104 (k 7 15 0x31457a6c9ca3257acc97a368e8a326497a1e5564f1b4e662bf08f8796751d195f99f4319e97a725290a8d95a2f4272bd1bd4643932bf23c96a369ca5ecf98cdc26485262a35e84d546a58ab48cd397a862555556859a7e360814aa6aa32657ebd9682f4a55195a47abc5190ebf62840a8c992364295a9f2959a2f450d39518a54ccb59e16b3923c55ab63b1f) (k 8 16 0x1175b99e4693354e22cd1172bccf9aad487a5f1513ab683acd459c459aa293f4de5a166b58a89fa6e8aac55a2226695aa1a733f2b69ccd456cde3a2e4b10759a902263354ca2264b342d4994c66aa4888cd572bd2b4a099259a7e2ba98972a3504995e8438ba8b1d49f2acc956490a654156cb49ca6a466231d8fafc61a6e186d52b61e2bc532ad7330c2ed6743d5b6a95ab325e6acde2e2040eec35cd534cca39bc5c524b98795ab35b92930cb75f917116649664b531485355e89cb249caf62e077458fabd272a1aad7ea309ca5f214b5925285fcb5315eab4156bf2bcb59ac6c234bd4a49895f2d5b4ada6294a5b5d0a3236eab395b90a5f3515e8712d57a3e2e4853f16669c5d553e87d87b563ec5))))
(br 134
(br 136
(br 103 (br 101 (k 7 15 0x49c2fcab551276194e4ccd45f9472524a494991cca750ca38f854c7d47998a92ecb991a362a4b993a5457656b58872fe4a9989d8fa364964e7512b47d27aa92b28e4a4ad39655454952d4cc58c8d1b17e58c9d2a7d2328ea4a9aa8a9ca662875516261cfd5f8d88c8519e8a95fddc8ca6a54ac4319531d8f8a9254a30454a952bf25653d9e4eb5) (br 107 (k 7 15 0x1c4b9134b126a1fd32549625ca5427c29d32451a4a92e52a55152939742329e882454d4549631d5a994588714a9266d09f519620b5811a4412e52a7515238919146a912a715a9f45c9025885ccd55f2dd275aa145194e4f91d27c7d4caca28cb52aca72ed2a2aca72549f5c89927c41a0562cd) (k 8 20 0x93a2e8f16a20d2a0ee7b624c3298419ecc32f87b624c33596224d0a2c44f952952d51f2b0954f5213d854a3eee1c490ccd6348d3e464d358c7c619a6c9b065151d4e5474fee6bdb1627d7b4fe9e4753951e8628c9917a5a92a2b1434aafe9297245067a3a4e5f1e6565154d50d9b53d3951c57e4e9f8a9a3cae662a44e52a5157292ccc12ab52a49dbbb7eb6b1251cbb92a3b430f616a5593b4331aa225c9d9387b8ca0c93a8654a6426a4a54906a334e3e08b27d3a5edb44f96eb926649ca955d46958dafc93a9e5da865ae7e4e4bb9995725e568d83d96e6f5752522d729b06d1f4856696a1ecc327d7a588a334c8ec9c9f03dc7cb78ea72bfa8f330d34fc6c4c9a63484e8c84f9ec4b22ca34acad7ea7))) (br 97 (k 7 15 0xae4fd9ca751c5e9663349d65826a6427f2e2cc8a9d0b9428caca8b99a8b9a2af425c9d41a4a5c93eb55fc9c5a847a445f93e9911d27c8a49a7423c9f65a34b593adcaf13b0cb54d1c215352d525228cd494b5d8c9d7e57cac6596b230a34f96e334af21cb15982f49f6696243acd4f17) (br 94 (k 8 17 0x9f0855449556966ab0a7939279da9e1325ac9ca74f841a9d3b22d56053cab4718d3ea99679d8795449d55c9e660923ac9cab898955c5534ee56bf0a753d332d6269d8b32aa32a8a9ab2aa715544d4e3ade4114d3a2a6b3315a992d64e51533264b591adcaf0b529d7e53cb529c2fe662ce9e0e2b31ed6a53d7c9987f26d665ddad3e2bcb1a86af966a728a9a91d5fb07332d55607f34d3eb30b2bcadac89352672711c7f4aafc51c97a7a66b99d81634357d9553a674527a9528ab991c7c9593e15117335388fe69a7c9a9a6af5981c53eb32ed6e1fd352dc9aa56b95384fcaf89927ad94b4e69e4fcbb8f9674508d49e8abea555b17) (br 85 (k 7 16 0x1d44f97e45ab48d274232cd5697e22cbf5ca144f91a4d9ae5786313245aa49b5f8995da54b516a668469327753c5f57c7f56a8635d4344d174788b334990ee36932ad53891a36d74d8369161aab48b9d46922690a3572334ad598b911b10a998e8ea9d1165393293ab57eb7) (br 91 (k 8 15 0x53b0654589a3abe4e56b13226a3afea9ccd3b13f96a729093f59e4a2be57f073f999334f52115b25a38a72d49f97f334ec99d1c4c8ea9dd3e36d7266428de33499a15455384dcfc10ea72667f7f1bcaf27d6a15a66cfc6f27caf9285aafed1a9cb94969f23133489025889aa8a4d4c8650cb4f4cc56d4e37932a7cd432cb91668e4f844afc9b8ec953a26447936659329d3a8991128991e4d94e5ca750a0bf25c9f1fc8b2553cb1059916ca2fea626e3a194755893e992a63d8929b532548994f86d58a9d5a13ed8a9c6f15a44a64569334f10a3ade51a1524093ebf0f6bfb5c9f93f278815f91ecb5ac9c4e4624eaa99321dc872a51a58ab456a3e262c49928a9aa4ab934cbb538992e447972b11254cd39899464f962b508d89962ad1325893ecd6b848ac49f058ae68e2e3355fd254fa744cab56717) (k 8 16 0x26ca32cc254b56b8cea3a7c37a264ca4c599a627d4f265ae7f0bb2d53327c2d5964192b2346d136ba1c47d3e49a3c2e5ae599a6970a39264fb2cb334d0ea689f334b34ca9c05acfdae574b5a394f2321c9f659765cabc6b96648c34d3f1f99a9e5a8a98d34f8fc6596a69a1c9953c9c9a95a2349d2b5725a89a91eb327cb9232ad166a72ed9a2cda7170d749d214a95a24f4724f1335c9fa6a93966548a196699a56771f4388510aad099574c64da5426d2aa9ad53ebf))))))
(br 139 (br 146 (k 6 14 0x35c8f2045182dd9ab321ca728d02c31661474d4ee9d2d48f0d2489024291254942b30b4aa34b2e90ac4ab56f1d11d6b95156851855cd59ad12d586992962b63a2b53221ca355d349a92a66972cf) (br 86 (k 7 12 0x852b254d2c39a1c4693e66a648988f2cca744d5b55e9642c744762644d66254990b727c9247d514bacf5916e44d0ad2b2aa2c7672215610bb959669bd2c4f96653a8c53906b996687a680b4853cd64a32b2958daf45391a6984f8da851d459994a2aae5cc556eb1) (br 91 (k 8 16 0x9aa9277065215329a963391394c9636126626452c715fd6743a34ef4d162a6aae27d1d21e65135135e89ca62a4b4aa2aca651c458a6b1b66acc0b6a6f1d5a93e4692339585ae8907928c8744d7a619622f4b1668b0a9e652242156228d135ace44d4b58c91529d35aea72842e68cd35391353cd651a51a2655d190b3a6a3642a75622728dac59a21e9cacc87a72a744d7ab9137a590e518b0a72d7139a590e66946a74dcb39a85da1ea72cc9cc4d7ac5) (k 8 14 0x4e49ca54a7272b95786720c912ec4b598d129d0e2d4752349529cb93152e4e49527254956b94fa8c44c9f6994e4585196266acc49cc559a9e368526a42a3626a8d9c52759a645e9620a79aa64b14745666a8e91d669721534f58c6c4c8d25885acd4b18dd8413ab128e374d6b94217ab52653521426a40ad4bd51c6da2cf19a9b90e5996227ccf2c49b966878d834d4e5793e3bcd51510a9ace429c8b4693925d7ac52e546c3)))) (br 103 (br 142 (k 8 15 0x13b1363bc8d330c72714e5895e28d235a8b199c6c28d6a99abb390b566c949c861a6653a749bb2a99af429e7e47ad6362a5274d4265319a951a3a749ab364a4945f29ca3a77370c65a99a5ec9c4dd25a9a76496862872531c3d6ebf26a0bf4e9d44c9523acd48d8d81c5465fc6d6a17a346a32fd775ac6d45a69454d4b59c851d354cafcaf2d4a8a8d3992b444c936aa898946991c66a16e34afca39293d48468953452b29e95335468655880b2a9284b75f95e26562389469d3a8b11514c57e589269d3e96749c275865b9624ce1c5887d4cde42fcb14eccd254297349d1b46454897274d2228a228532bf23e5fa3246d5246a4e0e2a6a728d68932a3146249521a21add54d0da854e4d250cf44c85b9647d4587d54ac56acb) (k 8 15 0x4ad350b928d4e9b829d46b116a996bc6c43d4e9b84c96b4d1469e99b3514e5cac5aeb727e689435d96e6190a4e9454c56a1f5811374510ab90191422d2e51a2d48aa64853a8c32ed644da321425ca345dace25620852d4d14cd66fa254ac8d2116951968a5cac44c91a751625ca149db288cac43a90a6892128c755485d5c8a321d6a1f4592e5628d1862c50a4c8aacaaca5aa769a2e44f9768715330d6a4293aa314e0ee8ca568d2656a99a544acd76a6b2b89033d0c34cc824ce8a5cac66acb095262991324c482a33366b25)) (br 97 (k 8 18 0x2a787bf98763d5fa195fb396e57caacee6e27e7f2ae8ebf0668ee7f13d9651a4a2acb329caa9329a855d464a51a74509324e946b523651af57e1375fa4aada14a33789d16a4e87e37abebf47892afc9d34d2e49492a365188da3292a7596b9afd3e2fc9f1c47717e8f2244dc9d5f89e3791e4f8ee46a845f93a5891aa710238912264b124d3ab35bc9c5f850d513f87b54afe360cd9bafc4c96246a9d6e26f1b688a889d9ecd458d5460d7e5899a75276c18bf14e8e9ea147d27a58a428d17e9eb06a3ad596183534febf17e872acce94349d56cd0bf2cf3a55ad64b0f0d38d851d7f1b93947a1a4a46c974966e4954357cac21cb12654e29c9765a4a037cfe3a57a8e5fca722c9f87b2cc55b8cb1ac37a7ea709f89ea757c9765c7432d6ea7a7c65c3e4f23) (k 7 15 0x2b29ea4289a668d95ead143538abadcab266ad16e68d0d39898b746d3b9ba56bf08556966518a32f299266ad5f85e67aa71375a89a272595e54e4cafc1ace21cc653c8714cab56f272364f95626489a86a75b85bde566091926ab2b2b74e5794283cadc935e6aaa71f45e6aa995691b28e91ab5a30f1a25f95651c5fcecab9c945287590e453ad6a8c8d5b1f)))))
(br 137
(br 136 (k 8 19 0x35c474a56baa52149d1f13f4ad531bcaf6ba3eb315a66a5e95afc12f25568ad4b4952368a5a99b1715a24aa5ab5198ea7a2b50a5c91a17f1d2e5274e94a3349fab42b64a4299abf24a4959b275989fab4b94954f49e4214b2ce4a4c9922cd4aad05952d5a75092b5ca92cd5a494eb4508f2cd5a850b2a5a342e55a64a745994e569450d3255cb34b58badc8b8b72fcab598b34ad174646d0d759a573d2059a5a859c652116690ab63ab104c94ebf24c57aaa5fab44bca7baa8a29f2faaae65a156bf2dc324ad18cab21d7e5bcbe7a15ab6afe3abd099add4749e5e958a724a24aad4656f1747c4662e49abd66d5) (k 7 14 0x257251478d9969c92b92ca42f647151259599a5ea2b2f0852ae4a156d75a94a2ac56a2ab7599419085757f3115654cab4bd7ead055c8d5a97a36d15ec748ca565e80abcac867ab4b15394c525918b74540fb3d62a2b2125f2b948b727b218e88e94119d4ea1d4c2acbd53aeea0a4a272a0d4d2194adc55ea690892ade3a57d1d66d5))
(br 136
(br 107 (br 91 (k 7 18 0x2cca52ba939674519b3526b2d21e459669ac74268aa408ca1e5720b6559a6b0933172425f93f54e5f0f15323568c6c5cea49d2f4cc66a5e9ac3d2342845966ad8e9212ce2a0cacd1a72128d2f4cc90ab64fd3559c3d2308f2164251ae54a23aa929b172b56b2524a2a7274cd1b5990f9a85699b0f4ce434312591a369aa2a668b924aad4ed1b4cd1559a433d) (k 8 16 0x2567d8aa5a4ad9ab916d548bb2e54a8e8a327c8baecb96689faa42a49595a3f4349c5489a328cd5f52b35152a699a9aa4f175ac942e59a54a3a2a49f054ae52a44903355acf445d355aa7a96822d339593eb514b358e84fad4a566c644f48d099cae7a8bc552d2952a0cb29c994fcad172555a26a9ea7c256599f5178aa557210acd51496cf53547436ad4812a632b111d085aa94a8a96a555219699b2b25b61569352da6687d19e56aa7334acae7a4b42a5279097e9e91724ea1c868a2cd2145f5254d2b45eda2fd2b45f2a2bab30e2d4aa63aad026642a93e92a099b0883212555aa513e9095643d2b59a2e1174aaac9f0e2b32966acd2860ab91a3f3f12b2b548a9254cd8ba4e474cd4f443d9a959aad64ac9)) (br 101 (br 143 (k 7 18 0x166874bd2326a4aa2a49d1951d230fa2c8e244a9e998de5392a8ccac2349b1c4a99eaaa4aa4b2114f356aa7c66a6a990af439252551508acee4295ab49ad7d3e47535484879789f4ae46c90552a44aae5459a9258e84dcf51d12a3acd62a12a8ca4aaf29cb12d4a96a8a94ac5894e5d96a54b551d9f89ea549d22642cf) (k 8 15 0x5b467a1e9394ed52d487a4e5397e2fd62ad16a5699ab90c39794e274d514d54a6a4aad59e21cc30b3569aa6696ab71aaa7256354b92d4959aa42cf9382b65e5faa4950ad1ad6eb316e619aa67c84678c950cc397cae1e4ac9f29cc31aa2a56acf06b54add5391c94a18254b99aaa49f15b4d4a4b34861e09f8790f61a5c619dd3f51ca7192bf24a5c8bb495334a8958a897a8f4357d5111f355ab3e573d14e35471234b90b236ae2cd2e2ad4f8b14a85b94e2d64f1d2349524aad3548ecad5243c67caeba4fea613d8e96a4a99b0f25f2b9a8b74ac354ad5bc3d6719)) (br 95 (k 8 16 0x20a5e48af44bd6d90c54b69473367e2f49d908ae9479f96d9aaf49d17a9a8d2b513e97b352b3d2240df2f5e897af4b53d899af4b52665ac553e22d1529d5613d9088abcaf49d58ae44f56d0d38ad74a3a76c285495e69d75519ed157a668b694f558e9454eccd9fab42a48947d6a5995a214b5514cf2559a9685ac3c66c7d2d23e5aa5f1d9ac642f56d8a84ab3cc92c45dd9e7b2cf8351ca0ced2f9e91227c29d7a5ac54cd13ab15c85ea7cb14bd5a097ad53561c742d5358eb3c954b44f92a4d4b561b34ad8ccac548a9879024a8b7598cd2566a11659ad430d6a429129f29ab9254cd2b6561435a92acf27c27e3a4a887a559b3509f6689f56c8427d5ab310f4a9728ea2a56aae3f25) (k 6 12 0x19e6b174979e4a32548ba76558454f8c6368b345860d1f17254716784951787a668da4eb35bb3445ca95bab42ce2e9384ecbc3ab34954f59eb5))))
(br 106 (k 8 15 0x166a1a6e8727a90d344aa429eaac5b9353c8a9d9d7f4dd0e2aca74a94d574ad90c5c95a9a2cd354ae7b290a795c8c246af30e572f0b712b354f93f19e3aa525d129329126b25295548b759856cbe42242c30b19ab3c3165298a4293cec2554e55d25678954b9352a53f230c5bb8e65dcc591a862b3614d48565d774b898c8cc3ab8c39bcbe56cb12514e9b92992cd4b19be8e9d8ab29e4613b599069f2868eb3c494c59aa572365c7c9585ad4e92aacc0a6252b0c59a4ab79aa762434d2faa6cd62e1358b9872b9785b94e9ab0c18653a9e92cf66a55d1513d3f97962a92544d51d5b83c99b354a5860a9618965acd676b325f2b09ed7ccf9aa9a9dc859719) (br 94 (k 4 10 0x45d2347636a18999795ad1314b7) (br 100 (k 7 17 0xb5274ad25e91b1409b23cfaa95a92a9085492acb23cb748495c5d8a45cab25690b2d5a27a4a856a1d212562ec54d4cd475672502acb762c94cd9489f2b63abf19a8a8399269522aa9484b39485295a10aa554c951513d54a5731486460b75ac8f204b3a5a422dd9a4a8568fa66a4c7397c9492cd498a5f158b91722e90cc42766a5f8b759a2f251669aa433d8eb5c9289293ecb2b4c59185fa6aa92ce3b1f) (br 103 (k 7 14 0x16f291d4991024eada949311b49d4c962464d12e51b35054a2ed729e4a5c93565d349496d5649896e8d4a66a58cf45492545dae2a63e45c54b2e3235d1f16f194857e13d4853a46b2c6585fa7a91b2d3a438e32524a8fa65a31d09aa32a4a2cd11a22652791a529565a4a5bc54214d19291f8ea2a5ca3247448daf172a56ea508113242a55ae8c972cd) (k 8 21 0x19a24c6354ca0b35216294214fa0a6a53d4194a42c52656614ad71d55a2b47314a94d4e5e2952f335732524b1d08a99a8ea4c735cd232cdaf310b3529254be3a9a892acd9a5357d4bd2925246b341a56735629255cc6414e3a8bfa4e8122d1e0909fc8f5291994acc52902a75bc958a06b4ea5e5a44b49d1966c9447a362157d97b1515688b54d4b33346594232d525384f66a58b2d6666a2f192944c4a12cc7b23c93b2e4a274ea4d475aa8a5a6b25a19279b84ea7294c967a1969d8c8fa46ccb46a2a25f2552b463a053a664a97a36d10d192b2c8a96a5c853b2cd162cae46c3)))))))))))))))),
(br 132
(br 86
(br 170 (k 7 14 0x8ca3e474872fe6e61666b3035615452d576446de44ebaa58bf53d4b176cb2fcfc585965c55d1649588a5c4fd13a09112566e58941475498794212b1b8ca948fa9699a6a8891f4d6334d162508bf2d4a1998cb8c85fcde3a565132fe5715) (k 8 16 0x13516b452668ea560c76092f8556c8dcfc90a668fd368225f41648a2d0d3f4cd2f56d1325e9fc7e965154d29ac1564a9dc4a2ab391257415444aa2b119b890dd4aba9a88922956544ae424aad44853347517a18c19ba573587db426e97d7575a08a55d6425044ba82c9133b89aea3ab74b25f37a289797f412869a28250a9b374ae2b6125e9596a8a8b52ba1ca94a6dd5352669fa3b15a084bac4b521c8eafd2f9b8b0a6f4355d2fa584deba21d66ada7f43305612434d87d245d45bc56ae32ec24fc52ea73714958b4230943352fe51c869a26a8a9924b97e3eb1c9aae49d4de5e5d57d332b897b4d29b2115b2cede56cce54d27355463719))
(br 92 (k 8 16 0x27e4ba6ebb31cb31175d98e5f94759d4b21d1731e861668b98f43ab88ba3f43a6a8c0c248dd52a979622348fa3a9ac3c43a2eab3d83daecba135879ece22aeaf2ed1731d471b2a250ae2589152cd6910428d44b1246ea3633f25d154c455a1f1b4bce211b410e589244715c6c22aaab1c4a11425fa7cd71519a8ea52c3e9a28c1ae3549cd4ab154559d4bab729e3293695abe64567aa9465d4211c45d13f4d14666a86320fe57946a196828d768ea94b722e43a7d2e11725d7695a3a9321c715a8a32c5564cd1d13725d1749aec51a7d7ecb2965d92b16297a97374b82ee5a98a3f1322ab10e25bcdcb1a8e4f9774b559134bc5d92ea352d6a0ab3d99651aed1d27d7e59c4ad1faaac4bf29aa0adb4b87c4450a6e27cc72ed1a26b134dc870eaa35592b5a851a7c1fc9746aed7e2fe1ec1) (br 140 (k 8 18 0x3991655a14639c45d126546d2484ab31f2a2a2cd59cb1a9d342967315647a0e9b7f26e5598e2c69b7529a5f91e2cd3b6b2269099a2969b610b3296c25b859a3d8e55d4b9bcbc5f9566385da56c797a8c4492a2f4bb31c3b24c8aadec2095599ec638891f4b32856e350869a35cb32549231cbb2986be1c6395e6bc3c0fa9b2cca1a6892b0adcce2e8ab14d9aaaab2a2a2256ab7388ab2f44ab24c724258aed1e0730ccbd324834d926b716e49aac43d9a488ab2d4bd6b992b308d9b8ee5b8b16baed0a3343baecc751c6c5a890d5d7f4bcaac6ce24dd53163574bd1b2ca71557122fcb79572114666c6d2f428a88ea6499a24915428ba9512e48a2a71226ea25490a8496abaaaa744f93a5bb342ae562aec65d6aa42a96c216e4dd4abb15e5187e9f25e2bcc758b5ca0ac2bad569acb) (br 164 (k 8 21 0x51996a6cd439142286c2a6850a6cc72ecbf6084870b2d2d55f4dcbf65a5e1d22a14a1d0c10eaa2a1c28a4564b14be6e6157559535a094355d2fa58b53061e0bb5b97e51a84c114db428c79558bd3056a9ba968785352f5dadca326ecb1329b95652b05423505ab05419a8aa17e65a9b3554542115a6a84991128ab2c5596a5f89950b043a979412c74b1830fb6904aba9b5505fa84c75b8a12958231e5e4d14148428a82a15b9414b4b510e52a85822836d0d596aa96451d0f4ac579365590e52a8450dfc2ecb350dad82ab842982a15fca0aab57585964ae5e6512d19532468cb2fd6a234871cc81608c12cc9bb2ca6a5ebf0b45f92c6597c87196d7509c4608f25291a8794d18297cdc8127545509f49b8448fa508cb8518ebf4ae86a6a5f31) (br 170 (k 8 18 0x5844e96b1116b1b11b2fd6b4d16a58541244b14c4638c92fec2a1aaf2b2571f658bf32cc75053b1766b98e2fd9647cdc52a264f8975193a6b962146ab2c5965a97f2b12e4dd965ac7e2222acb3342cd76b514f98a82c98da54294b11c5964ca36162b3b1cb52fe225845fc4662652228da9a2fccb28d1b4a9f44d5575b935a692b4c51547c95d5c5fab3430a395a2b61535963349da9b4f5cd350a3228b240a6a9b0e2e29324c6c2650bb669de36a1) (br 182 (k 7 12 0x30b2159452f322075ac2aba90d151515d257352554d509112ac4fa74506565db1c32a2b7d27ea0da57e46d134acbf5a8a39ae5d92aab136c28a1a5ed74492ab513abfa591117648dc450e344da5ea6a22b0b5c99d1e6e32d2f25e7d2559331) (br 74 (k 6 13 0x8fb2ab2a6695a2a90b2c5da969b9925fcbc8ac6c63a964b5414dd9652c96a6eb4a8264b2ec2276a3a2f2d47d375054ba68b52fd3717f4b888c92d54152d379789aa9b3726b4b3263731) (k 8 17 0xbf16b2d2c264cdc325365369e5f945334a5456c258722a125a8a83696a5ec54855945466ea0cd4a522a9a89ad04c950966639d28a284c94ac9aa2a968b1325439d98de48ab2aa285aac3374b4c914d4bd1b4d91ba7a56a1989345f9922babb222d73266e29ab53049d968326369b1ae649dcbf4ac5950a505598a92b6368a484873354b6150e144bd115f9924bd119ba5a12ba1b044c9831b0811158515f5d14bafc868abe86bd165a227214c541666ca574451b58556499236818ad85426515968499608a3485376599a5f94d234336824cabea111e25d3a8dad41964289aacb1a8e46d2f6bd2c31caba3a564fafca599a9797e4be8f3798a242572d4bd2e5089d31d7e4b42f58238d15927d))))))))
(br 135
(br 102 (k 8 19 0x43a2eb3166c7119184b959b5c59aee20e9a9faec35ccab82a9ace326885d51b275665f9776d0a52756646c795dd3d63928a0c963a850505218c9cd630734ba2a714cd364982c8ca9b46d0624a9686531e2a90a6cfa0c98d93b1913425c9d8c9c4aaa4a269f5665f859a4ab6d0492e0448dc492ab27148443a9a49a4b6144919475154cc464f25f92e9312eb35c88a94a999069b4fda2b7123454bf48495929253e91218e57ce52122abb6888daecb52bcbf50a64454b9b09624888eacc438f63eabd42192b313b47591599c4b0e045112d2751b598a557a845997257ac632494b12467215ea104b59c6642071196323eacc892424097e48a544dc44a1c9759a8506d5) (br 107 (br 144 (k 7 12 0x1436391e68993250bb3263229eb358cc9929a31b12652923588f22ad995841e68692b1c59ab691c6cc224c1f0ab30acd1548f562ccbb2c4a524c6a18e5a992579774348c933bab441a864eefa24cb314a5998456e86499dd5632b4d294b34e85b56150f2b4d56ccaace36b712b6396e0ab8a9774320d2368ac229a59d0e4b11) (k 8 16 0x232a7a471146c568c7599a3250ab24d5a508a15996a5aca51ec8aab48f5c9a2345491a32d0bb369a325173153c91149515125285665a92d45459a871123d7268a1c9e2d64d23c633448a9e4ba21d25524d135d64a6a3691943534accce4a48c8523cad2b759a09593452316691c96725666a2e52558d412368fa4b59968852b488a4b598a92b48cacc9492d05354570614fa8c94ad25b412b31524a91a9f11b3a549c8972941855a4dacc5656739286a0a732392895a475547459ae4d1166b1a4695a8725888b910697295332225d5918d96eb38c8338f2b1ab48f11dbaab257ce495a6e9cc445cade2ab11554d636a4a3ea085cd34719b9539ca66568b295a2ee9f434cd935dc648ad4a8ba588c72f50eb3282acaeeb1d34ab8f6972eeb1c8e4a16ecaaee8b1e4af6648558e2b4b)) (br 142 (k 8 21 0x25c3563226f115255a5cb1c9f2d4d10d55c95556a925a64a6888a943aab22c2adab9495492aa92a92c7143559064db450e4d56d2226a95b55525253444a26b6d5543cc954918e5db44661ccbb4545ca92929a263a1c8226c5baacc70b326cab5ca92929a263a1c9e27e59976b6ae52524b49344ba22aaaadab94949293349344d759172204b946d7624a6a932af5591b324d51aa4ea36b959812eb31347788c64528ee4b90e2d8f65d859a1d56ad2e4d16384d926871759d8b48adc48a8fca4c5c990d18bd656eb11a227741565512da8aa8339568d1173435b88a8ca5aae456d544e52d8aa46d12aa5ac66224d43e95f195549c92eb96a8a8acc9ba676926688a8251d75506732392afc4fd1518ea5a184558e5f977436894346cd55088ab2a5ad0c91a2a5ace69321) (br 157 (k 8 18 0x29f6d58452d839bd54d1163432c24497268c7c5dc9350d8e5896e5fcac5351f528a56a8d5c28b6acdc15e4c5af28fa822ed79a6a56ea236e0af34bb28bb55cdbb2e2a663c6eeea3aaf4baa85baac9512a4890eb316ebbc18b92722f6b318d33a5b0755588d5266c5942b92229b5fc642c6ea4e54d214ad356962bd7f351118ca56a6a829ca86338e24c9aa266b95f9613449ba3755accb450d1f5682c4c28891a3cab495256895282cc9363976a58c94332b4d4e6920b752d0c5317e832eda22bc57c64d13488f87952ab57929a5994b192734914a5db44e646579345493e86898450d56579068d052d0d4f68c450e31c8c939a4acd6320c63a4d3721) (k 8 15 0x175a6cdca1cad1f1756d6c2584bf4aeaa688b358d531e63e1834d586932d1533466e95aaaa4cd4283619aaaa4d4a9556722fcc72c4a925656305414fca6ccd2da4c546a9821e54b12659ac56e50cd5246c126d7e50cc146d7626f1b4545fcac51c9759c8e22153accdd4750d1524b490ad3064a91d042aeb350e4a292a1c554d99a373915a5b9aa304932cd4d9288725d47998b38ba473515358d4b51d4392a7e9ca4711133a59624cd7f191435593a505234fd398d8b32ad79255196ac855f4f)))))
(br 144
(br 145
(k 8 17 0x5dc9722accac6a0d1c25d9232d2f286a5abe8e4f94d576729584b9a2af31ce63556560d2b3e94727d3943cc4a392ebb81ee9ab2d1c9f4ae62a518e25cc751c8da870d18ea3cc5495789f50d2b2b54952d1419743a2acaae936998a8b557f50d471ab399894346d422a31b29eb3acb3f4cd5a50cb2c453946da218ebbcfcaf2c7392beb3d0d7ba4c7427cc9a79332bccb46c8e992c798a5631d4f26ad546e322bcc71cd1b68b3427e875f92eb1868aa2989614467ea5ac74725d5f13093a1a5e31c63ccd962834f14f30aff678da22d7)
(br 140
(br 137 (k 6 13 0x274ab064a3c9d2ad66bba2b251314fc50a8d6e669923255616552ec3315f8585314d666a5a7eaba934715b7115757b2566d5) (br 107 (k 7 14 0x2cd154c4b78529e4a93258e2dccb86956066d06a52a6763514a25d2d512634f8de54e08b32dd1bc2aee2050d31e2a46d39989846599192a3614a55aed4b31e9abb8cb2bcc724d334e51b4be6231e2b7f11b419264c66677) (k 8 14 0x147ca8965dacc63aff4d0b363d6cada2a303ab1f56d11e8de556651c9f518afc54ab8c755d479fcee662af3f2aebfd6c1ca82abd344bab69fd3ec6af26619639ab4750c72b27ebb1965da0c5da4c5d93fa395b332ce76a514612ed509da3ce666146b71de3651c9759d1b5d8c96394d4bca6c6c5998f613554a61515354a69aaa53e9391d48327ca54384e6da4e4ca4e54b8ad8c51acc4552d594c96a88aacb4753d5d9ca373357cc414d50507635b96629b571dcb75da724959226a8aa34bf1255bb258e2fcb72cc1d09f1959785254a54953a58d894c44ed17a389564cd49ace49cdf45f59295a8f2d29f25544a38c7958959cd35aacd)))
(br 160
(k 7 15 0x294d70c96b8b3d6e3b4323a6bcac35cc18dd3d131425f9561af1b23c16ea15d96628d8e65aad4a4b856742d7dfca317f50a95136099122451afea115e6b8eea2946ab2fe9a0d751d43452266baacc78ac942dca3a724fa3aaf2ec5db5d56284ab35e36052a2b438e9aeab638af26ca331d7ed123a2af1311b3b2fed74755629455992d74758f49)
(br 150
(k 8 17 0x35d2b1ae5354b4314a66c4c61551515962debead4a558545a192b193616a831d565997e5da8a5ab2c1149d3368a5296ab730495b569a296a2a9a9b266a19dc52a8ab29936123a3d8ca898dcc4659aaa18c9af90e4da5e389452d4a52254389945295ae30aa53563a18297aeb453e94d2d4a6b554598d24146af6584c96ea52b2a2cc57658573102bb27c895992b6084798ebb2272b35d2e354c128a8daec6bb1cf23049b1dc89051996c6974ad0615e98d1c63b5d2b27c2854abb5585795266d1c55aec9f2272b5f8a4e545091235d2ab3095227064ed653dcc444cfa6a93ac164c949a9524a97658d2b0acc457552a6b1d27c63b5cbb55892d64295351ea3a995089f4ac57a3ac72ad7ed1)
(br 100
(br 185
(k 6 10 0xe689d2c33513a5d6c2d61aa48a5b5ccd476fe1ae66d2f5646d875d492942afca89dd2c2bd51a5b0f7756c96b30bfd2e7615f952368a2c2abd2e26c1)
(br 190 (k 7 16 0x2eeb1ced8345cbba7f5f1139db065584dac25fcc5935dc6d236569968956c89b06be9fdfc46cd5a589b564436971360a7e305774c53f1969fa362850d1f51360d7c979515b318ea355755955e4c68a2bc972dcbb89a3a66a343554b98ab63367e77) (br 195 (k 7 13 0x6b92f1350c5b663330978995e6ba0c63932b30af2b58e3b98cb0a7e44d332ce63712c2a79af832dab0c5c25d3f3093125d3f3baac898af334d7b092a29eaf26d1335d2f86850d45c2aeeb33064a35cab25ea1a9eb0e0c97a8a609976d4ae635f) (br 200 (k 7 13 0x9344c46d4bca8a5cecd744ccd476fe50d5146f566ad7546d51c9acca5d6c5b64a97a3646d9646d2b6a8b1b555146e97310d2594fa6548db6886a4b952368a2bab6e557f28a5aa3565988a58965de548d5fe26c1) (br 205 (k 6 12 0x55d2f236a1abc57a37310af5992eadb5c98b3425d6f929aab5a8713266ada62a78d526e3a56d6d286ada3ea4ced4f12ea3cc55e4952f32dae46c92b559a49543356275f) (br 210 (k 6 12 0x584afa36bac948da970d3096d0a1434c361ca98510d6670aa8d2c2ce8496b321b5b0d599b26b78d54bcb71e696a88d7b075f8dcc428a98acc96a191a22f4b25ca592e26c1) (br 215 (k 7 14 0x2cd5b4d4b3aaea3a2f3b2c699a873124aa1aae5262e4bc4c46d2559ac699a26d726ab289dcc4b392b345992b5b63a18e4b8ee5d97e65abe629d8c732a9791a971dd36196b36b92546c59b559a12bcaaff251175797ed550e275f) (br 220 (k 6 12 0x4fe8abad7c950d2ac8fa1de8a25cc189a3a25daf0d10da594b35c6ba965f956a1328aed7d2a3e9454d4f647657310c2d2da122666e4d66584597075f989452bf312bd8325) (k 8 18 0x1331972ed82c9aee46e7f3b2c6a18af59ab7451334d89b2ad8e4d5775c4ab2bace4b9333ba8f310a29565d95eb71dd1725e4a2bc7d1cdaa59d17a197fabc4c44caf46d51599394bc59c6e62adb5c9291b51662cd25e4cd39664bdaaecadd55146dab356baaa28de4d664bd1b2c265a8697a37831494ca864950a65a5f6d4ae6246eb65b4516c2ad957a1a62af44ccd9f826c6f2ad8e2352f3b32a58d435791b451595970659eda95cc45f8975fd5e5d9571360d7c8d9755451bc99512cab0e0d6d4ae62ad898a86af17e5d92f133367e12eb3ced4f4c48bacebfc4d83cd2665ad2f51e625dd3f4c51f9d8b0b557f55d4389857a36b32373125dae4c59a30ad095146f26d5acc8dd6c50d2b8ea768999b3f11f4cd439dafe17e4b5fcab89b048b9ae45c9731cd72af06304cbb6a56a3cc6bfc3)))))))))
(br 90 (k 7 17 0x133346589435feeeaf15e5da669b1aacd13358d365993e306b1a6cb289889a6d766b91311b44d36bb3344c5155bb5cbf3889b44c7513657afccd11b5bb5d122eccd4a8868d727e364e9ab31509632ed3910d5bb5e9228a9dadaaf44c5bb5d5b4b1131472be766ba270d5e49cd269773) (br 95 (br 185 (k 5 10 0xbb4ac4ed4f50e96b5996af0a1929a2cd08b2bc9758cbba5c4d1d) (br 190 (k 6 12 0x1254fd5b52452d5eada92a1ceca5906297392cc5199763579764fcc42bd3f2c292d2e8e22ca32bc97569771315a4c5966aa231d04693a509964393e6ad7e6268a26cd) (br 195 (k 7 13 0x28739262bca2a4556da18a3a792e97a576315e6694389cfc2bc7650edf33050e72af28eccd8d2b9886acc52b8e898ce51d4ad2566b1c2cc834cc3fc4d452d651abccd1668e58d3314646abc98a4acd9c93e22c972bca32ad5b4b) (k 8 15 0x1450fa4dc4c52e8e5d95aaf4749da664c696a7931a287d26e262b4cb4463a18ead2546092e8ac35310a94549752e1a3e90d56ee55e16545545356bf31668999773129228e62af2971347498b37368d133664ce5ee9611a49d150d2ad762da7d376b693aaf5693e959433563a26c8715aaf04fd85026ab351dcda844ec974aede4ad8e43431d5eccaa3310a157adeccaea51acd4d9993326aa1a6698abc57cecb295a5dc4ccda5e94a3aee8b8b1d1c9745d5e2ad7650c494d59892e60d8cb3638afbd90d5856f998a1d15332c659a6650d5f314ec4cd5b4c68e50d3356977131325b895584a16ab369791)))) (k 7 12 0x11368936b72c42bc9b609316896628d8f4715f391662ce7689ab49f0a150d3f2553152846a842848b5ba22772555ebb16e639761765b9a2650f4a1a367916e8d9165d966a1308bb25caf17657a0c495355bc4cb131ceed7))))))))
(br 138
(br 85
(br 137 (k 7 14 0x28e43acea313fa0a9691a562bca34392ec129650e5a8ca3a51d4398a56b7096a1c9b5f96eb188b24c8726cb6398b7519472451d57b5428cbbdb92e3f8a5a3347554bb25cd712f5f578afc9857adcbba9e7bc38af25ca3b7c9451cd7a0aaa2b2bb5c4d75565a4b4d58c95550cd59fa3a4b65757) (br 107 (k 7 13 0x12d4e58314a5cd053111b1e46ba0a5646e5b590a9918478c63bd0c8324d766388324d231ed5e4bac446d8e564e618f1b24d16b192e8707320cb348c63a1491906429c636524588f34358d232cd5a26e989e46b2cd6f4b) (br 142 (k 6 12 0x31c9746c59d31a19aa889354aeaea34e4a0ad29cdd45cadab4a72a4a622ed575089b68ac49c89ccc5555265b591464e5114597628d113555e22c458ee5b2bcc743936bf) (k 8 16 0x48d254650d26f6d17e589438156451d39a089f2ee328b8b78d9539b96351e4628656434a0ad3354b42dd175cd7eab8a196caeb2b921a4e5590a15192a58ab2afa7a4426ea3d3cb75792e63a6c176a3a7eaf4dd2ba7a944494246c9cad2c0ac2a0cd4a3c8d2b5c92b112af48828562af2fcc74d95948d3f4dd2b52d145192e4f911305768d983273430c6bb27c9b8ee8b96e8324c5b98e8b93ea35784b96e639674b0bb5cd64e62874727c51a8658d0655543c18cb28d3eaf438a1a739f16e4b98e68a8f4b33a6592a2dcc78da2292d05552369cc64ac9a2a0947506ceaa94f346964e6324d143a591958cdd221e49545c9ba9755164aca968caaa9ba44acac2a1d1cbb2332b52843ac65bc6c9726ea392295b1d3731))))
(br 90
(br 87 (k 7 15 0x2b4cd554b111d5f89caab455c4d7a5a261238e9aea294aa158d244d5712c53f46e968ea72aaa5b5914d5c937a4d042c59a6ba27190b12fd5952e7241d4346c9f4e5824749f4c94356450a0c86a9258933391431d6acc4a59311a48b4a8d72549f5c95b11) (k 8 17 0x17a5692eaac4ca5045a7e60d1d553aae46a95a89c744e5aa338d58db3497a7288a268e9132b57229aa12e54a2659abb1724b8952e51d29576264b966a7c45c67a3ae2295069ca3a5691b304ad4f84ca6c8cb348b93eb929576a306097b31060d2e62aac35194d9424395a4dcad2ee3a2854a12f98836cc5359cab2715048966adc25e4aa6c4da1e6224ca52349515a875c91b26aa0a46a32c63a17126a992c66eb4aaaa0cc421cb78d92b4e5aa9bc6446ae59acb1394be1a6a822d5a5492e4da3481117b1a9e4da4c4da7d7213932e8288ae63a2e4bd8986526250a72d52e481668b315a4fa2c33511459964199c5b8b99fa26970b94752e33ccd0ebf106598b7445163f9372e52d5d845a5a86ade9626ccd26622d06a1adc528712850d5ba2256aec4191ea6a2e3a90e5b94acb2ce36d7))
(br 95 (br 102 (k 6 12 0x4fcaf13e5e89f6589f518a322651d2d3f25d6eb90a128d1a5b9940714aa8d1a43952082309a29aa8c8eabca94c851cc4935eb1c519724c85947542d50b91464f936d149672554954c9aa81) (br 92 (k 8 18 0x8b32c8ba8cc71364992a24c9caaab759c5b903471779fa665ba5a459dd17518a33f893147635555e15e932f58e75136609aa65926a78c1b1a2632eaa31e5659136ca8cb22ca3c18d518e6aa8ebe8bc742bd17468b74b8b195f3318d232231d2aa86c4d16475414648d4cc88a5caf49893434d530546ad05696e8ed8dc726d1617a97a8e8ba0e4bd8c4b9834f51a7c5194218ea33aa221ed2a45d5a18288e0c60d7c6095b17468a3305025351709b8395b5f58851983631834f26d3ebb) (k 8 17 0x1471f48cc348ba8ed5197372aa1aac12c67229725a09254e6234512e8b92355541a2d8c63a1a8ba6a96d641823c86e5bd2d1986a6e2ec972b899304932f58e2dcb1285aa26e650cab12967b24c46927452f44c97a4995c1d5554c97a58926c73555e1829ca5f0d15c4c9265eb1cc0b541325e9265786859639476aabcfa136671d48327d0f311324dca0a22c7354889aaaf5693f4ccc70fa44a5ad59885b93e4dcdc44532c7224a9689372045668699b546adfd431d05baaa56d85894bd4349481a294320ea1a06a608745a84ad24c45d2c9b136459068e95aaf15fa396ea36a93526b5914b50e8eb497697cc61b13))) (br 140 (br 137 (k 5 12 0x2663c99a689725b8b95da5b0717a505474aea60f2bd2dd1f251766b8b95bcbc4acad5b966d5) (k 8 20 0x12a51dd45b9ab4b16d14f5b8a9ce5334b60eb3a0cb6a34b6a86362dc711474391ba6b2e6e6a98e2eab6a4a9ca6b1b584d531f022dc58942af31eeecd1a2146af146bb32cb3a7ae45d81071b688cab091226ca35cadcd56685896ecd658afa477552c29646c6d6e5197220d391d5aacd57d8c51d395559358d0e26ebb2e4b331c6899666972599d45116663a1cd5c18b11c458a14638cd2c597612a6a3b222c495a59a33915e10eaf28c8f32cc746b56e210ab0a5e9caec6ab1c47abebe26c9f28c47adcaf0514dd9a5891f390c72ed46478ba4296e974bc795ecc451c59e9e9baaf1b17153d5f2f577331965b942af31c4795e97588bb272a3a9e86cccc1b2a2869a5ec6cc7978579623997263b2c20cb38d972b766859c6c4c6662e453b1966b717659ab696d7)) (br 145 (k 7 16 0x3ba6e8da1a6aabccb196d70d7aaad29ca9235ccb31e8244e5a97081354975794b46dae3350d35d8e511825c8d525d5e32dae35cc16396c2c54b57a3a8999a335666b8af35ccb2652e6523a66a266b98e6f149578af2e51d889ae79056c7495435963549312ecab2d726694b4bcb147443ae50d33495638cb5250d2e4cd6ba34609a26693346d49658cb524d12e5aea1) (br 80 (k 8 20 0xa1a8f31263530b750e629ac6c5851b51d4398a4ad516155531306b2b92046a9725663a2cd55172bb899af4912fc3ae6204b94b85cc4c9533468cbc256b29799a9f2044091e5cac42eccd32ca32bec2569828d11e8d9465cadc5c8af1ecb92048d3194427cb7c38a21d5063f11e4093f8d97287c182966254e268eaeccd182b90a36095aaf35ebe5141ce636146ccdb88cd5169b4124a6aa26584c155572166d52e662356926b8812e44b95e6bd7c5128a89966631728713153e364096135d1b55cad4d68a66dc54da0d2c2e5624aa5e1459a3363a2ec5b2367f25c7922c5d88641aa6af4fc92ac2388bb2bd326ab345555f56d438d92e5da7f672aa6baa6a38d50b5e0d071bb8d2d2f9889f916534993555eb1155c1ae26bd2e9337) (k 8 17 0x1a8ca51a64c118289031b88b2478c129692409527d1716695e52d544d91d3352f44c87c18c12a49f354af35ebe3072a4c62eb919a52a266b8a5658992bcd72958e548815ca545c8cd959ae8ea2635d4d3051144e4a44d7135d1da4823cb9b0b3a6a96788cfd4922ec8ce66223ab323b335cc5d916419264f9666395e6bac4b3a62950b11c561494b8b2cd526a9998b3463aaf2f9b82ed8e5c9ab3144cd71725299a5ad774d5532ab83155b5aa7074be626bcde9641c5cc4d61255314949799aa496724acd4be628ecde8297)))))))
(br 141
(br 85
(br 81 (k 6 11 0x6385ba450f3116f48a721dcb745d064fabc466ee5693e5daaeb3a2e07b48abc412eb395bae431e8259cc791a5b1d) (br 88 (k 6 12 0x2e42d906871365caccbb0833052305c939babd570658f68318c9f55d5e5d9dc2ce6ea5c5c3463a57b1c2a64650d9b564a9638988f68348d5e287312968c9ed76d7) (br 74 (k 7 13 0x166c716c44a46af0a5d56762c90656976a507b4391e4f843aae736595e5d8ee8bae4a9a96a0a869b8a5116b348e4a50d3959d2d48e22325372a52386b5c3d90a324836a86ce6ea0b2cb92d4c931c4c8e23daeeb215e65a473721cacb5cc7c185d93643a0c4da66cf31) (br 165 (k 8 19 0x52972b727c7710631a46af0835b93e4316c7f0b34d8beb1a86688a65295e6bb1c20d23214992b5ae4b62e1367354c131224d8892b54a835b90d28b23639e46b8da10a3cb5c2b988ad5282b5cabe0d673304d55785c48cb36b863578af5c9415152d528944e479324834d95a529721cc3da0d436b8a535cb9598cc1cd6e2b8ee8b8af48d8e24686cc498a471908948cf72d6b8b727c77246af10c5b1fc4d9a25295e6bb1cd64106b94ac72e5665788639852b1caf31b06418a5a1a461926b9cc1b106a1c346b99289125515115553fa1d3c6bc8cf24f0494b598a1a8c9e5ae284d12255e16e795c9741dcad1ace6418508651fd224fae49b295660e76f10c599724f2945ba2dae27f236384f9127320d5e87) (k 6 12 0x8e8b66b9176f2228ca148caa414a7343492aa45cd23399b9392a682555314965a14b3757c9895a9f98252aec68ae24b66b6f111a0e04f24c48f4fc4fcc15d896cd6de792e9810fe294e6c0a1cd759)))))
(br 140 (br 107 (k 7 15 0x1374ed4d53c59976388835cc35d4c4f2cd6e2e95a43d2c528f620d5398a66918a92eca132566b111a2778559ac6a79555aca5bb865a73554b4b0cd66210a449525293e3796a50d4c9a96b952e69a32e46cd033cc4e62d4c959a661ec8731c9f32e472f) (br 102 (k 8 18 0x273554d44e5715b9765998f6d2e22ed6d4e69a5eecc4e56e4f96663a1ca695f5c54baaa6a2ec832d4b8abe8d286daaf1714f899e14b55d535495764c5259c9939f24a998b59ce545ad715054d4e6aa96a6a554afe34afdfd714e6db8b2c258539aa8b33444fcb341af6db810af9898e488832d4aacc6722dcb364ddc16eb326ccb296af31eaa2bcc7bf837a97574dd0714ab731d762dc6716b0731e72136c72bc1855359add933b1392773f2729fae77731b312629fd9d4b4bc83c8eaa54d4148e4a2ea97d54abaeca097b39a6d3c28d0eab93e5c80ce9ba9947311875bc734d9470729433946890674193e2db2c6593e49946b95b93156ca547cb6a9ecc97b071553297b7755d5e0b532e6252add572d6afc1d76244bb3258f63) (k 8 18 0xcb2ccbb20e3d91225ec92d56631c97962bb5c8b320d0e41c64906b31673f48cec9b87320e2c56ebb32c49b1c5aace76a524632cd12e52311a4196a951579dd8c2d4c74aa1eea4e55f5193757c599062b5365d8f65bcee96af12d4a90ab2a6a28c58a5eb72cc6aa5e51b2cc74d8a325e51b2cc72589baec97b2cc72a8b731c64aecb32f85b89cac52f6598e59a6cd209b5b9674b16f2f398c72dda52158516f65354fa1663caf4cb31d0e13eb72ccc714658aed7228c5aa5eb332cc75fc58946c29114a97abb52827e0e2b90e6387364d6e9bd2d5f31))) (br 100 (k 8 17 0x35c83a84890891f4a125696254b31f4a114259c1c5e92a268f28966961226b331045d5eb331cb735c7915559b06b18e631a464d4813ca6cbba58a95885d99618e9159cc426cad0d56632e46d74a89b28458ab25654554ea2a0acca2a9ea0c8c1129b112b35e8b222eb34aa6b3166c948398225f3952c2de9626d4f9baeca59ce620912052a5165e58acc9ca24a5a6f3148dae15398acc59b06b18e691a6c3053f41c7b9cac4566627957c34568548b291a6b252b50d4c56215192a82a12249acc59b1d) (br 90 (k 7 12 0x5d9aeb92b4890ca5c92a44cc4286aa41eda44941164452826d112a0cd66256c741e6b22eece26caf35d629785eabcb915ab71665caec44966d7a58af474cbaf8aca5e51acc57cfc9ca3b07aa839194bd1973191c3466ab256539505555c8acacd2341d2a35d122dcbb254228da2c92a6519a4a93944af4acd06632d) (br 80 (k 8 15 0x555511dd692aa176b8aab599d959a28af14abb13eb3668cd52d2f24b596bcb435e4b232b2a1a3e68854d1458cecd729a91b364b4126ea0a865654192cd458d555b9695fd1f6b89557eda9a8d72ccc1918d72ab691de6e171aa94ad692a68d64439464ad9c28d6e599af4b2e212652d64995052a254a527e9651aec518950ed45194a55d8d528d665cb365b3128a10e54d64b1b485690ab124a5190acd2be56d6682565412e236cc4d1968b335c5459a42b2d69506471d1725bd96635315c42eee2aaa3b692629d9723bd466f0d) (k 8 15 0x4cc9c92b0750d1f61483d545c9ae659324f946609555d8a53048a0af2ed364e93e52b346a94b4b2c88717479368d7354a0b2cc72e52b310a327c9d2e6624e60e4a8ca52a6a60b44569362b44319c771fd960ea4db1d264c4c1335464f94b3355e2bc731edae27242ac4a5334c123a4749f66acc254cb3350e49866a9658cc54553c58c750d83860952b13366eaf0cd1fd66578a52bd96d74183360e3366eaf35c659aea0a34f323))))))
(br 153
(br 134
(k 8 20 0x13732672a88c1ac4a398abc9b939a5ae563272b3a933b35c9f8c08d23e9759c97f54ea22bd0e545225cc1c656aa9a9738515f3f9d848a14952d464b546ace66232cad6bc6416753d4b2e60e9fcecd78ccbc31d075f841d7e136bf60ce6762fa9c93e5dac69b21d692c2a295f5ad65b4b2662192b49535a673319b858b0a98b25af252922fcc732c64ac64bb4eaf98e9b8609ab4ba3abc48ae66216251843c1c97a5abcbfa783c98e569932532d2f6bc8cb48d55cd2553e4654453ea2b694fb4a6e64c9543988d58b2545715a535bab5458acf578c8bf28cc899164a6f315a6731d0494bba3cc498d7d7ea48bf6153f586aa302b8da45997e5d92ea5b053f14560a4a6acc59313)
(br 142
(k 8 15 0x2e2c093f48ea29aa5b1956413691d45358cab23566d5c6621374d90a4498f312b6ba2ba63cc4b23456910a2c962639a33126a5d8bb21d6251c6498a7f2b65dac9f9a296889962a8acc5198e334a3659870fd375bcfe3218e5b91765c66d24655544d69a0ab3572462fd732bec3a9eb3aa72315391a96a2c28a7abea8c64a8afcc94ded231ccc9a2bf3333732662664a93444df06afafcc9acc943467e529371ab2d989555cea2a0d0c466d25a4bf4de4a688b2d7571346624dcc8cc64739)
(br 140
(br 152 (k 7 15 0xbf2c4556c2cd6445a81253a6391f550955770ab8b2b6d4b496ae365b095d0bd4e91e63d55652d4e2615a15c5952d56542c1c2ff3b48d5f161606e2288d275aa8d6a9755a384acb58164a562d29533259b6864d9d13b29515a581596d6d515f41eaa3356dcf995c88b5d569739) (br 137 (k 7 11 0x8392e9faecd72c25696e5f9ae59a742bcd728cbf17e6bcbec2812d22760e2d4c92ccd74795b6f059d5d694fd6e5685dcb60eb9047b241f5925a99d6615ab3518b328d7e143076156928ea4a6b3f2955e19a5ad553549562d5) (br 107 (k 5 8 0x2dcb912e528b1658a52cd6e12f2f2c51f690979291e65e14a799723) (br 167 (k 7 15 0xbd1965dced5f1963393e499465d8bad54a152d5e5cc1c8914241eaab3a94839762ed9a41d5e2d54a41d722977ab3276b8a722a73b2e60fa108725c675997e2e53732cd557c8c9da6e555494d5aa4d6ae555495760f3f) (k 8 15 0x2f55f21d071414d55d4de15694fdb32aa49542af18357cbdaa85c9ab5597b2254cd531cbbb38af50d8cb38b34fd074e6db9f15559cb3639075c96d6ae5441ea29f89fe0eea9cad213fc19d46a98e872cf7120ebdb1a2f8b0cb356aaaea4a4bd074e525584d5b6e04488d55c5394b86391f9554c5d9076921c912bc5b9aab95985da8f692b54a1625fb2c325755994ad514ab4c970a25c4bafccb15a52b1cbb0c72ee96730bf6aaa67d21c910b3ba97e3549d54cc7a5abca99574bcb32ab67638b3a0cc96ab345d95a48a72296bb51e5ab9838a3d454115e5d92f3359641cbf2bcbb23cad32ef65ad5432d2fb0864d85ab2d2c2abcd67f3b)))))
(br 152 (k 8 16 0x12b58f5ab4b53455944ed3a5ca8a2fd4531e463059d264a2d862e595415654795c1cb0866a2e5fab361958b7d864648efecb28e3256345d232bf2bb08cd59d13d3917325474af2610ebf32ca328eaf31efed520ec3abe639ae52e8e57d5951e560b237b35598bd345f95f504d789d0c546aa23ccb6b8cd52d599c8ccd4d455a542334b32dcc109547a6ea2aec2770735a5ed86aa59d5fb19ae979683d9aa60a0c3055e4bacc57b5c589aacb1aec71bc3355e6598e7916238982a191858dbd1321451aa657a8e5568a2be6e830af4dc9d31d7a6897d5552abda93390f65e9261848525c4a9a2a4ce5362f4fa43955899d413242a6cb163a8abb1369f5f81ce0c657147b1d53b04792d535989b44d7e4ed62951625909b23d6e3389b23d5e5f8af2dd8e23d6644d76bd096ad29b5f962aca266bd259325) (br 156 (k 5 9 0xb491213659b360e60b2464b5ca79555a6764dcb350d6966afc5558b54d49a29af23) (br 154 (k 5 8 0x306c2aa9ab1350c8ba466b8b3d85434be27490b353543aa969555920d5a7d464725) (k 8 17 0x44d231558992ba291354e7635c4ed4583850ded659f9831314ab2c5eb361152b28da52a24284554d795a2759b0a46b912bac9ae9d97561626d10a5a2828555acae656919ae1aa9f982ba945356c268d652f89d245459a14385535aea28a12e74544c5460e68a9a60d642e74544ea389968a9cec6ac4c27ea268b357e2c4a2a9e83a2751305925cd535ac2fd9a57d8cd72cf4f919453555148f022a66ad8c57ec6aa9af451ab4f44c689559ba965f895664a964d66d248d8553448d9a52d3d810a166b176d1854acc96698557d14b6a9e2864696992d725e41cc16497f1309dc1cc15365a6bca6b575559d7e1669520ea93059359b094544c2dcbb898b152d45579aec91555a676a799751e26bf0d7a2c8e93250b2a8495346265854d61656a19135669341)))))))
(br 159
(br 150 (br 104 (k 6 11 0x1769c99b3119a4e6629d967335598e88b5514baae148ea87751231ed074659a2bcb9246629da26951438ea7689cd455a32508ce29aab335192855e6598ea5) (br 140 (k 7 12 0x176954bd4b2aabeb2a91284b1b062ed6652ea6b90912feeaa5abc54c356e36338963489421967158c91286ee1c4a1d0b342bcbbd3961173711765fad3113552fbd92b449115ac4cab99683a722a457ad47d29418f71aaae622223552945d4d539488cb41d431d0a52f6a596b55888ba6594b25ccd5f5795a5aa4445d224b7294cb2aa64a56d5b0995554aad2e7331) (k 8 17 0x15f45334872944d6828889ad05b14476a14275294fa44491284536568fd052a445592053726aa2934aca2666cac294ab89a56a1a6ebb2b2b2a7739b094126a44d375da7361ceae44ac5da8b1151d1d5ce14509225c92b44cb9596c21765f9ab130b55492b2452e4bca32fd76a5ae6222e4cd9cd54b28a320c930b34e9725868b134760e0bf95d859612aaf25c4b9bcc752c58cc98991395d8445b465798ea595db0dfdaa2a62feb241a277717f61164c712b2451a2e5c9388cb091c9acf6e970bd31d2a244e35d16a51a265faecaa96b4b88889aec89acf6332431ebb1d3072b52e862d4952f52b16a95a3ecd0b1a56562d6bab8d646aaaa8fd2e73312565d87d0b55dae626176af21c50a94b0ae68a2aa60e8a6adc5395063a31d4b176aea97434e66349))) (k 8 15 0x4453516aae8aaa455d8c8b586cc4baa96988a1ae6574f0ab222204b58ca4c46556b35c81777552d7319a9cec9d89baaaa5c46629a8a9dd4832cca314153eea51d8c2ce774b1aaaacc63291abc504b156951b684d563195a4b53261a688e29a2869944d5758c992c3afa5d66eb4db4354854d632919ec5aa6b415f8baacb3732541acc74324b5989a255445214954d44a91f9aaaac715c54d4baa90a652aab92d53711d98b5632cd))
(br 162
(br 150 (br 152 (k 7 14 0x2263caab4b32eaab1c5f9132debf3355e585551938535e9665d552958e4522295a8227ca5c45430456697361356e3c12966aa4a88eb4a6e64bb155a58a69f4839828899488d56e25917e287132debf3355e30497147329565ca8e961ae97324ab63976bd0a5b24aae864b49) (br 146 (k 7 15 0xa9abf473256730ad758d2b0a3e1555af9835dd53b1953b3953b99a9555951436697e89e26df512469792fc4b725cd6fa6877a0de450585b1ade6baab692be9196355da197a9a58d2ba0d8417a639975527cbb35d2e28e6b994895595527cbb5fc443a8aa4e99a3e94a44d645d951284c15290e2b36332555579af49) (k 8 15 0x1726ba5666895e648399a0c6b288dc45dcd4bd32d8460ae2a882e51a6694a9127cbb2ae63caec24d2266098db092b58465a0a238525eb0891abc7131daa2cd232975b8895b5a4a1acd542954360a5eba971b08c11820d6c2a1da8c132c89c1c89a97615d70a12f7057150aa2d55d6aa286a1124a194395906c14bc2957641d84ca2564f88d2d576b91ab1d35ce3491115a5591824694ab48aaacde57241c5da5664b045099260d5d2f5d6927d14da0ad22566528295936c24af0a8890732c5798ea5d8451a96a13544f87d2bd9295b069289))) (k 7 15 0x2965a9931f28cbf14f35e968fcd52f4c451d7e438b0a8260afc870fa41e1ab117e22556a35655e15686d2d373244d8f6868af5eafe624c52321d596b94117b230715e952bf17a54b259b250ada5a822b6aa17a55d2d37296a7a6e52e86bf989312e7372fe5e17eb8abb312b6471124a26eb12fca38696f58c7b55e931d))
(br 165
(br 150 (br 107 (k 5 10 0x6394c48d93929ec5855992d3492d5d434bc4d85862643aac2af131e55646ae537458a54dd76b7) (br 137 (k 6 11 0x6bd4117254cd52e54625d5655d5e5fd544648d5555e4b898a4ab75555659a448b96e838b741d2ec914a60ac62dd114c6a6444c1344bf558c107b52c1d72bb) (k 8 17 0x555491aaa6c7c29b7b45d5392a3e28c6aa86af14a68adc91946c72a65caeec62865796e63d8f3e5e57146431cd154e4a8fd672a083b7aa7190d192d66eecd1aa41aa6a18c916e83a5d6616f47c9d5256f53584d52e54625c7f172a35589b1ec8b354ab14345ae42dd476a8fa559724fa8d7e166355468728e57056f2239d1d77519dc9706bb1b0626c6ba98ab584d541adc689726aac25bd0cb1abab0919255aa5cc1c5ba8737578bf41c83c8c28f5ee29555ece42fc8d3ad1c2549b3455646a32910bfa6ccd2bdaa1e58209925ace0e1e56ea1b258e1735529452ad463a6e29557250f65bc6577311253eaaa4e45aa735512e50a44c929463972bb598c74bc4d95e639cc9796ebb2ac2ecab3994ec62bf6159cbfabeb3cc5370b79bd56a61aa192979b95626d5e28576b71675ba8f7f0a5599365dc1d073b))) (k 8 17 0x14312a55850566af5557f3b13e5d8b158592a08bd9bb344bb5cb882e566b4d856f13aaad4e765557947ec65cd635e555a79254bcad6bc64306de14fb9b46b19476f8c9795554951ea62e4d750e2e97cd4aaa3e6bc8c54cd5aaada2fc9d8bf2bf1e2bef695164639565bda3b0a6e5456113b55a9af42ab5355a6e5fb4458d365fa465590e6bd264b3117741e4a9ba320c297a3e57afeb320c57d8c2ae4b5321c92a5e8fa32919d841e77194dd594bd1f5c85a90a5b906b1c7d354652f2d2b1c95ae2d4d5156254d764857d4cacd8d4321d7f254be630d2765b5550af5cd6386adea9cee3258e5e9194d16f4dea6bdd548517bb6aaad50ca5ead66311))
(br 168
(br 150 (br 99 (k 7 15 0x41d431234b90f6712398a326596668b34929a28ca8ea1868a8cb31769b9890ebf0bf66992af262b917217e994e535295a28cc7425cc966b5c649435557b2cd7f3b1ae9dcbc8e8d74c64a4c57223aab4d5a359) (k 8 17 0x34425d724e9aabf17eab262a3a8697a56cb11d565662d56e55963166c1aa73b4744aa92519566ba831324b594bd5c60e624463a504bd60ec60b24dac2c1cc53b4745bb065ea8363668b7d0d2351d46496b21369adbd5f8990744cbf564adc5c44edf43163c8b76acd1d37c391341d5b48cacd1d37bd91750d370c19da82a1c4ca3566aeaf25e4994633583566a6b9953898a499aa1c4c89aa6a1cec83c75594deae26e5cb34506aea1c4cbf4bf8650c98df537db8acd4d7344cbb9824babe27d7244ec259d5955a6f57d58a9972cd565674bca344c5092e4f956d3afa566a64eec25666f57c99135651d2a6afacea3a5731c390725d31304a52ac98df49da5eaaa4a9ad8452aee4e662a691360d4ec634455afd591119b9024457247a269b0b741cb966ace306265926e9dd84a6cd6debb)) (k 8 15 0x5063abf2825aa32cd2332f5644345893b2521b55c8991518496471d4ecd7ba91748ca0c759a24ab591e68aab91282aaeb4aab5acdb1ab2af119182ab324b5589412e941ac93b287312e51d5f91d519414651d668a0afc8ea8dad33559b19614de5ebb24a88a3a4768235c4897ea0c7511919553552512a51a5e651ae9d8bf67ec66f8c88ea62b128cbf565562bccd35c6badaac9825654998c94baab266c7592c72329b96a1af2543722ac8b1ab6a6c665f57))
(br 171
(k 8 17 0x13b16ad72e42c64a46aca35caf4d51d6496a476835928c355558c838962c95053792b342b6a69776328cb361e324ecd788cbcb1aa6a0a860a13252b2534447d41a49a2585794aae6b244449563a6ad259d65ae166a9a873b58c4ab5ece2eec9b5c6bd8c4652531d66c1ac73b97854e7697324b505cacdc360c9babe6ad4e77192e24d543b0d8c929a3595059a4ad0712e5a942496b2a0b35462865262f8359cb8a7268a82cd293598e8b8a0e2e567556226ba5dc36bc4b9566bd7c55b86d78c1afabc41ec268d64584d15b8a52d45ab25822be0e6ad245d9472f24a608d149676978a3444c1a9d04182af2eebe14a60abcbb55d0e272d)
(br 99
(br 174 (k 7 16 0x15ebf15535d9a98c649a9ab1d232aac34c122223c69d7f50c8f32d944d614a517eb38559e4c9208ab325229532a4e537aa92b4dd23b29aa71988aca5e66a94954d4790934ecab21caf4aafda23469235d1d4c6332d) (br 177 (k 8 15 0x4752f09ad554d51e5ec892bbac648ea4b4156451d4392a62ac95e9d9724661a28ea9d7d235063abf0af2b4b147cc695a864748b2b4952c646978cd474e6495534652b48d2f4991d5db244c51d58946ac88ca46af26d7eab14335caf2e5834c52a156af8d72b18d5347d47276a3a1eb24645da73312bcb95185ecc4b947497172bb2a57e176d797854e729dab6aca9aa1d85710b92bd2a2c8d5b88a35ecc4b0ae2810a54697ed12625bd059b2d) (br 150 (k 8 18 0x4acc925ed74742cd4a235722cdae8eaec54e766ba3aa90a9a5649d652ab9a465197e97ce44dd6760e622cd8354e762cd8354d1faca3acd17e286c1afc59b06a9d65679894360d672568fd659a2cebad0c295a28cc4539232d58e8a9d64cd6b8669cc5cacc989aeb3d4c59e0c5597f439ddbc2fd53b7b062fe3a5059a6b96f2ec59adecd14666e0e6297f0c2cda359d8350d2f9d8a1b34bf988a0b34bf8e8bf27647c93bddcd83acedc98a3a4bdae9d859f1654d3651d0f315dc50e225260e6ac74a1b5ca1ceedfab13b959926b8a38e9415359a23cbaa4ad19c850d375fab3395fc2fe632b08f1e662c9272167256494395cec56519b2a6a6ac7459a86d7b7e7c11a41d9241d2ecd26ea3a86bf2865dd9e629782ad7198d4d733073757d5b2e71f4beb24c55522283a72d14663b87) (k 7 14 0x5864a6ae45591596695b46541565538e94d6b919325419ddd46b99a5663b7b08eb26ea9191d23b755f99c4c5352bea0c75195f8bf3357535e462fca35657555931474cd1266b956b164abc97a568fa862ab913352f9888cdd4cd6b89bc952f26eafa8297c46b251d1f20f4319b238ee1c09b5fab325988afa56bf50676c1))))
(br 93 (br 177 (k 6 13 0x17307193771658ca4a4beab3123288a56a0d3488b0444d7761cd72dc535730795860ce5074d45d6574d8b90760c4ad9ccd1825c956bf9d90735d6720ebfa18bf2e553a38cd23c8bae65f2d) (br 174 (k 5 9 0x3344659b7516266abcc117314689a3ede23ec22fd2f5666e28d13558accdd612b289aaf0f2d) (k 8 19 0x5ca77075dd6916d8ca234d30e23b372059a505196b99c4ed2f4990645cbdcdd874bd6633575a1a2c8c9315ed7e54c835cd435891d204b966abc17f254455e5cb044ec41e76975c9835655e54d376682dd9a51eb35328e622cd2f6ba3a2b2a0ced2f52553898599555cd49496a759276a1d9d1d1728eafcaf9a350e6e40972cd346c1aa68b935a1a8c9da6a88a8683c4ede26e5ba0e1d8ca40972cd19a8eafca1a8c9da6aa0a87134bf8651ca19828394344d1f6f2e6a1cdc89aaf6e26e95cc51d2a697cecd7276a9a93131539899a6ba3aa19439d94389dbf5651ca9d642ccb741e6e4084fb2d72cd59c57966bf4bcafa8d130b9cdd3b51d832cd53ac91db38a196737204b96693754cb92ad7e17c7326d4650d2b89dbf261ad2e59ab3cc4a3a6e97d649ca8683c74b7c4f0f2d))) (br 87 (br 189 (k 7 12 0x276bf28c91a628eb35592b2c11315851f5059a51d3bac9594ed7e89cb489a468f9524ed2347d475059a5350724d23192a0a46b1262a30939da46bf17ab6a82cd0c948a83599cd8c6897e8eaea66ab254d6147cd54de5b5d) (br 174 (k 7 17 0x464d10d15063abf2768edd4a0d644de326ab34898b723d3735516282cd56513399194c55944d4628731555494645eb0648a7498af2c2a337d276a1d848ca2753122d5b18bf5d4cd22e8cc4f861325b91f6f2b2ab12250a92d54df6e16166a26ac97e03ab5594a54dd133120e9bb448eab268d2519cf8326628eafca3272b0a6e6ab349dc4d59c998555519226a1d4ca9d84aca26ab2b3373570f2d) (k 8 16 0xc9ae6a1cdd41464c92a6b991641a86b1232a323a2864b9975f505359d94398941556228cafc8c9195c6628ba3e345418eb34929a2646632317364c45ce6c9d4c2466ea9a4cb326eafa76a3a1eb248cd111d5670edfa2e73263c31964996c205aa4c96e8b5059a48c930f683a2c4996d7e51c91abe8be0c8cdd451e62cd23ea3d65461af3b5546bd254341e272d1465fa2644c9de0cbd504e641d1f48d132fd2e44c952fd52286650e5190b998902bd5059a494d5554b522e96aaa918b59a2aae46da2ad7a2ae8251d2353d17d6afc5fa8c918d1254662082e254ba2d49548cd65052d4752343919475412f5235f94775162688812e57ab6a82cd0d19699232522a0d667363))) (k 6 12 0x11d4c4972e4c12d425d7260cb483a8e8b8d54b95226d173544ba050d20ea3a2e86ae4b6a831d9c90751d1726c89b550daeafc4ba725fa26ab1318c96aa085f92e50ae489a3a4baac9d3565ab7))))))))))))))),
(br 131
(br 101
(br 145
(br 147 (k 8 19 0x19e9b294cd21caf29a354a52c4c1aa85fa7ee2279194c511b188d8e8c12bd93990a318f674f6ee2349c9926927b1d35e3bac50e34e872665e1fc6b16b4a4fe63a4c4e1066491b8ea1d2f1989331c7e27a97a1c960ce871dc5b18d43a5cc72b82c50e7f16cad8d643adec7abc43a8cc6146608675fa1c1fd5a519829b294b967894a5a8cd545895e5c99f1d3273265145aa8aa942a52e63227ccf5c4c99889f32539969674f652645674f63b410fe296af142a34384a9469eabca52e4b14f8a34bca531cc92e29d932b149888a32ad324b967a4409c6731c974beb62b8d64ecfe1d52fd585fa5a7f1ad5b043d5ab6af31e96544208eb194c5390af5fca66627aaf31c4fa3a6aae4b67b) (br 141 (k 7 14 0x294a0a631d262a09415463a949922e5318ce041fcc72be765c9ab10e3793e21b0eafe0ca9b3e624953156e8b4b172494d18e89198ce458a72649665a931579736f119475625a8875998e0bd3357859a453ecd) (k 8 19 0x5154f172334974e9aa474b94c443a824fabe724c52b256a4cb50da2d8c336c6b7963091b1936936fc466c75b5be72c719a494c7988cd1ab314ec21c7bb7b0635ab6970975c9925f96a4314a9893c5c96a5996c3549f25d727f08bb0f8356ec2b7a8a6a89f21cd534572af28a98972a30993fade3d8aec7969318ca1b4b091968915047b1665296a5cb269713c5b27a5f9626717286a8c4ea6e8685528494a7d176a972258b943abc9cb1e624353d16351e1b311612fd63b8ae6a3ab74119ea6a8f254e44954966ca68a0dcb29aa971aa5893cb3a7a5f96267082c71a71f90e21f1eaf273170ce34e8757d1e7651cc916f4ecd527d5f190c751cc992cc45c8b998b1263ad25557f326c258d47326932d15551d71b38af66ca69f33)))
(br 141
(k 8 17 0x114d115e952a643a762eebeb10816790ea31634ae4a989278ad2c5ceee5ce2e9d8a316ea113e5b87ebe57c4399f3b45cb328e9616e67a2f7357c9da2f4b329172d8b94ecc72dcb33795f4a498c5c6aa825dcecf213268942b724c9f15e8ec5d072d2f68ba728e9090955d90eb7a4f5916e9d92b8ba66b11972ee764f93b18d9e8bd2ccd50cdc1bc4192624f0699a1e7615f833069f95f3b54d3324d6e10f09296b92951d6792b4e515475314b62eb52a6a0a524c457e770d4a5364c45693b4acf44cd3da6a630d848ad26c5aa1c3fac63a33c9f127539386b0e64dadc26e239667f4ce764ce2e8727d5ec9166498cd27c51a4ebe949334a4d58aeadb0699a7c4f66284a4e93a98cd1ac41e0c5793639a5abb4cc1666b1667fcbb0699a1cab8bb49d62c186f4de7a939d851dd493a529da6f3d306a9864acd539dd2d9f19)
(br 149 (k 8 14 0x11d424b5504c94b525084de4f24452946abe24f79a093d344c71a25ca7a52a4a45d2f799691d4a509649f42dd9a4a89528cc196a8227639c9c1cd5a4ac2449d3e5bb357e49d294251d648955ad544985cc75254a576519454969626e96aecb1aa74b25aa38aa7e2e4cd2528bc256399896a2a84a3acf0cf5f92a2fd6266cee4ea112a445094757e25ea9a8f154fd3342527a5909af9274768260c9dd8c5c98ea34ce5a4759331) (br 153 (br 100 (k 6 11 0x25e24b3b39a6c98aed631315264b592634f21a9493b4346aa83294393e4b53112c9f5662eaf04eced5321b2f8c85fea6979ccaf8b94154d2f94c24679a725c94a1c5db3e7616a972ee5f27) (br 140 (k 7 13 0xcf13a52d3d2feca2ec3790f931056231cb9a08b9a4a9f975334eb55142a0ab5ab3b2624fa4e6794b1bca597eb70bf39b3e775315e939531773b668aaceeea51ca456a1a2cd3b436c60ea13ced6353c3ac9c5baa8b9336732f2624c53b5d9314f886c258b5b55a4c673171aa59a2e26ecd60ca895e96d2e623358317621ab2a1cb357d2e764eec6a7a5f47) (k 8 14 0x13e5bd4ccf58c8aa5286d1d1725249a7a5b9098ba5c49d3e9c976a3ac6263254543d93e43c9c92a4ecd4249daa6afaaafc4262e9ca8e51d535aca3ced2f14798ad697a770d42433e7697aff27212a3c5d7f4b139a399ea9926979098b93b93ad45349f21c9b97ecf2aa4de62acd1e2a159b0a8eaac565e9c9674bca3176bf17f714e5474de534105966e949ab474be2a1aa5153f7115e5952f9daec2fe62a4d1e2e1595259a5fcbc4c5ab3b2b2c4aa2a4d1e4b2d))) (br 169 (k 6 10 0x9ca8ac72c6bdcfc3989798e33d8c734996719d9f272624c55e66a2e31c7f33e762fcb5a293b9f93b33c64cbd1784815f2e9f4edab13e51b3e4f4b) (br 173 (k 7 12 0x45d374e427e63cbccf31d8c9799ea3a8aa0a7a9fa72a316397c9cc985f9cc4f4b11cd0e1f99f939393dab89fa4f0623b0943443a73192f2c2aaa88a332d1370dc1b24c6743897aceab81e9310d2e67c9ec73b) (br 177 (k 8 15 0x8720c63adc9f33c4f863adc9f4199e1b0468aea0cb49fa394767931464c7444c198e5dcfd0d9798c27d374bccf8adac978cf14ed727232a29194c52f33e1a5056592a223552f5ed3f6146a8af4696b11139616ce98aab1d2f62cd553296148aaf19968b71459f98e930c78ea5b972325baeccf12f4990e67c344752f118485ca6e7f19c1bb467315c8306b9e8c8a7a870fd771ccc75f99710c6731ece9317f2f21a9baec9b90d41892cdcd52e5a3434e633b3e4f3b) (k 8 17 0x2dd4733d17117a792fa2a137310ea789f5d98e45d5e2ecaf4fc57c270625e8ba84c93d864abcc731acc1232f378a2d1c7f45d0e2fd3e67a8c5ce5f2717e3f884a8a9cb3d662e6371392ed664f1fc554e63fc26961fcbb4b88ca1a9297684d2c1ee96b30fe5d96f935787b2dc5dd2cb364d8e29684b3c97ab87b20c6b51cbb70c59e4e7e20cb708ba4b2d5783da0d2f4b296c9b1d57096a0d6e20cc63fa8e978de43cff062fc8eb06599a2bb4e4c989c9237364d162fd773f27ec9b1d2617e2fce7774fc3f8d19cd0e21d9e0a6d1aecac98f931cd277393cec45d734bc445479ba8298a5f15a592f10f3b9f93f2ecc74986790e2a29faed9349cee4f6b))))))))
(br 93
(br 137
(br 139 (k 7 14 0x464245492bc4ba9473b088d254752d451982a533d7294cb42e65aa1a7a2d6228c8b99da4b4b1b3189aba9e8ea5e930bfaba5ea79ec9ea4b3b9692d4f53b44525a5d144797294a8a059d952fc3b864197ecdd849e8574b97ecde8ca4c265a5153d4669733) (br 91 (k 7 17 0x97a832d44450c25150e30f125af8a33a97a53d5f52d9e2c2249653890b192b4d14f5312625ea7b090b18ca8264c96764953d4c509456b24f4d11925acc63b1b08ab18afced2f96a964ed2e5ad144643491a8ec3ce22eb1b5457b4cd094b59329) (br 73 (k 8 16 0xc92fc99a9e938a293642ccd2b53d27c782c38749c8523e3e37412371d44429f3f464bf25b5746d0f2b864abc972fd0f46f4e192af2fca2d5c5ca370fc799f3b064ca51193a56a78a1324b58d87f252959555865a8ec3d579dddc25eaee1b3e879bf8d92d5f96f4ec2778f5c69e50f0e27adf1b67d7c5caa296a660719d87e3aae67e33e4e2fc9727f3b2f49dd7e8a0b6b92e74527f5f478972fc2d8854252e5fcce532f) (br 151 (k 6 13 0x23c730b9cd96c3f96639946bf077bdd7c12a5eb368e96e5a3c92daa86797a5b1e6324b5194b97b25d8749d3f2c4995f92923c586f72d4253f49d927b) (br 163 (k 5 10 0x1733343c84aaf29514b7a9617e5ad551952c2787333d056599b3c57) (k 8 17 0x5ed675fc2bc4e1b88e33894c3d572e5455391f8f23a88943237414451dcd8061434120ca0b24adacb19266a1afc8dc75113d899a9e939738dd0511c18b99cc50e5aaea8a99d9d4f28b4b14b19efec7c6e76cf0f65f883444bfc1a9670c5c8fe278be47c3cac8be53d2cdfb4ebf2965fb3e763f0a78d8a7968b9a5aae3f896a3a8f8790f4b492d5d4b5f894cb5411415c8c994c9d2b53cb997394c6d4b25aa5a373b67ddc1fa9eab823d05112fca18bfbfced9e11e5ca3b0f21f5752c53c6c2da765aae6a594b648b95fb3eee4b0b0e6c999ed0610688c9d6fb997e13cbd1325897a7127e5e96ca29a78dde4b3172a297e47a378f12923cb95ce5a5fa8a19d4159d4f99945a597f63e36cf9d8835cd4b23ac92fca592d52d7e23cbf87ceeee5714352d1bcd94b46c9646f0623a6711e279371b52e775f))))))
(br 141
(br 139 (k 6 11 0xa104ad6457ac4cd50cdc96a0c2865b5f0b92cb454550d425434b23a868cd9891d2965ab527a52d5f8483ea7b252d63a4dd5f52ca7668a5c955ec9) (br 103 (k 7 14 0x4367694ae4a51428aa1264a4a8c939495199da524963acd1294a852c75094ec50cb4f2a08954347964d64505425aa32a31925aa325054d4766f3d212988a1664791ecc9bb884992a1ac783a0851e0d432cf36acabe4ded616aa318e565cc5aace774b) (br 79 (k 6 10 0xe651ad74b4dd0f2bc1832d98a4aa29314de1226284ad50f1094c572b4a84c9a68cd3445aac4a38e89350cb328e535f) (k 8 17 0x316a1dd68215f363495fb2aee63d77c1a545955f4ad9c0fe3263d9223d6aaf85757d8f9b8c19fcc72be1eb11928c96a5dd8f8798f16b7743c662ef0f238bbb1f839bcf4a0a5a4699218c4fe32a2a1a92cec5794b4d2764c8c931c7562041cee32b1b396750d4f43c95926324b5b1a87772ee5aab4bba9c6496b6b9e86389b10ec73b10621d3458e767310639dcd43a5853cc464c949da53193459a212a1464b551adc64a1e1069ecb41d58f4794e4a9a359a664950db9b242cc4adcd07190832ceee1f8cc5dd8f12b7372dc36ad065fd8f9998f5dd6655e870f16e1f8b9b250fbb8576cd674b9d84aa7a325622561f3b498a14645cd922e74f435656be333b094a3a839da4a95a8299c3ca2a82c197759d2ed67b))))
(br 149 (k 8 16 0x7b24c84a2a87dac66e0c424cd12951a7f0621e9f3188ad8c9b43c9fb5858946b749d7c17f252d5394c52d938b92834531c498c7378e8acc553118ea2c969a23cc7888bdc55394ce52cf30660d3f5bad62b89b1ccc65dc733d899d5c7f5dc9b4fd1c8aaa245541a2af61455f98e9bc5525a587b9f83357e5ac56732f2c69cac2131a2ac3632c6c19278b163498f6c1dde5a64866aa2a2ad69cd8ccf94545539b1a4cb1b5ec5cccb1a66379b84f68a9bc24cd0a3508b5a1ae6971712db9a8615584cdc96c452526f17b1896a876313d84c75294968a47543ab9554b47b9f92545e725cc55da79b98f631cd4317e3f2865728a6317e4ba8a5c9ee4e20cc1ae69c856d562294a4c63926949727b18e5bd0e1f3b) (br 161 (k 7 14 0x28294a5a86b3c96a972f13e2d62a97a5a8692d87d1c564b19b90da5c5c0f71d4c6121928e99f554de528b897c2529a293d2dd2f16e5fa5f1d25e5fc465a23a98a52aca1abf4dd17ab95916ab14f45c95ebf17ecf27a09d7e6792c418fc5714269d7e6317e67cbc29b555f90d64a5a7b939412dc9e99b1d1726390d2e63a7b1835cc86a5a7bd38af29f1e2bc9e1f3b) (br 165 (k 7 13 0x49c8ca4a93dcc84cbd9318e49ee6cf45c25e6e9c94296ace31d6e9392545d1167d8c97a7296863b24f61732d67a1eb312d465256790949cb9514a2d750d55539979315150d26e86a8a9f4bc96a4acfa38969665f95c63cbd47172a2a4ecf12586a8ab79d8c5b3e57c24a4a73452928aa735928e64a722e6329697aaccee2f33) (br 173 (k 7 14 0x2feeec796f0f24e97e7c87d5d3f165474bf2c61e45eaf932f2aaa1a3196e4bc2fd2f49ddccf93893c9897a3cbf9fdcc2feee1fb1e4dcbf979161794b91f371a52d8b8bf6792d5bd8c5ad655654167859cbf63afa96ac3192832949cb992787a530d9d82e5c34baab192ab152325ac9c42632aac34aaa1b7322a93aaabf978676c32d276c5c64aca8ab1cde2f33) (br 177 (k 8 17 0xb5c552da0b3c4b90d514b92d9832657e27d0d319254359e5156f2f1494dd2d8aa4a2be329796f470bf5d4cd185a4a8aa8c25599b931585499694954531336331721288a6e93a5a25b1947486c9f1e2fc7e425615150d445254c53927a5fcb6ee4c45fcb53967ebe474b0a6e4dd7e50c9492c35116792549c92ccc2e50d1ccc718e8fb98972fca5598bf57d369ba4e5e63c570fc5f8a54ba6f2f17e97d7cc621a47973195152d2ba8e83647506349315e4bd96cde2e2c4214a58c992c716b4518e96cdd6f3b) (br 181 (k 7 12 0x974de4eaba7f835148ea5293c3c15cc899b774bc60b3e4ec984999b1d49d292de1f732cc8794549d0fa0ab226e64a32a0b3e5209186a825cc65294967617f092dcb397f31514cf4ee8e27693c648ca2b4119a84b265e2771913d5155957cde2f33) (br 153 (k 8 16 0x555154b52519296a33292324f58393d043dae6b38be20d7359cb3478bf0bf3d9627117e5b11958a82b324b4d2b92d43c8ca1e93a1a31e6cabd042e632a291986a624361eb1c78a0ebc23ef649a9f0f15e3999a49aaebf1f8c74c463c9545435295b92755c86a4e8d2336524f4167cec23d9a5f962b28accdc6cd454dafc84c3c96a3246992af0cd5fd5d3e21a9ba8ab11a2cd28d6e464a299b89192969ec9f5948cd059f4725a49d6a6488acb4c990d3a91f1922a8ca7f4116649b252e1298c9618aa8acd49ccda8f0911546541cda72b92d84eefe9caab675cd3f145c593666d1d7f2f276579091733b8c94728ecdabc7328b3b968c1d1d9b5ee6f17) (k 8 18 0x5649ecb49ea32b2a3aac97e55d630f2aeafcfc9488f31e5a9ba2e4b4b15b93766c9749a7e43431d7e9325c596a2abaf7379384794d8f2f2638e2a697763e6e8319a58add8b8792f51c93d9d57319574250f23a87a4e8339e0c8ea325897e35acdca5194761e43d515054521e88cb51d4976e4251d51525cf8669625fa0e4e17e579f88ca4acd2c56e5959b2c51d0a74197f274fc66adcc64e54549d9f2de5e475515153949c63e4d9e17252cbcb12fc23d372995957567d1c9c5fe4caca3a49d624b5275fc3d277309fe6d7364a82336b9b265a2c5424b4af2a53f264b15faae5648ecf4bf23ab187857afcb108f2bd2aaca3a26d575f93758c3c58b06ac97f3f4985b2fcb98733357e7b9795d2fc23e3288a3b2d5155731c5faaf3967a2eb3))))))))))
(br 89
(br 141
(br 90 (k 7 17 0x474b6b2e9994f3d266612e44c57aa09aa8e8422694b2315a8e906b994e99a476b0c2539165c8a75be475f12357d0e5754c1a50e6aa3ab591e2b94b170cd435096488ab3672262a8b342f44e3a56b3c2948fa9866476d652d1d3353991a7c2a485438ba8a8b94252a4ee2693) (br 100 (k 8 16 0x4fa834b4f49d92d4c67a0e2a890248a56ea256b213f2316e3788633cff3ba5a6c868b74c536b127a0b11ecd59d9fc9d99d368711950531a5ab223256a15551167a215175893b2969f45d2b092a298856d45414c67a21eb2214a915284b1d631d1233d8d59ea2e4f92624c9e5649d94f4b27d17117329ab3d43abc4a93b53d17030ceec3592c4a9a9aacd464a50865d7d50d549fa77254f6524953d2263a476120c29eaa611e0d9ecb7d588654d4e54d9f3b277634263245c9193e8bd4c254b1aa9ab3d03d9cc8531d2a5eb3e62cd2663391ea594e2445487eaf4985492293bbad6af90f20d5f52c61438a90752db0e9130eafa1419d6faf941c39cc67d539dd2d9e1529329d3310f9d8c6a99cd6f13) (k 8 21 0x4a59a84a26528e6b713d1867651a1c8aa72af98e6a96e9327c4f4a352d5e29c42a951d23a45ac49f669296a8589471d334af638af60c8c21c4f50e9fa9c7f182668d6304b9538b9ccc7f1acf66f1419994eb70de428b99ca4c2e53949837a4f2e330cdaab0a1f4ad528ea5c9aa3d2664e5263f91e760c6a765c5c96e935bebe1ac7f2e6a715e8ea266a9395ca4c3989eb7a995f4f91d336461bc639729321d5f13b9994e31d06b719b23288539327b0955c8b92a4d589a4cafa7c66adcb60c1354cd4393365ca75b939499733b0b953b2eb79275f2664cd6f5b88544d6f354b72e527530b98e99b2332c3c548b616298a1b1d1464392a9127d724c8a943422d0f4b23aa313e9514152d2256a3b136787b21c98a6e91c7443a4426cce3990e57a7c9da470f668a597287564a344d82a1)))
(br 145 (k 8 19 0xb69b07b26d6327ef69d91d58c4993e9b4ee72af0bd192cd92a761453993b259897244ca514a98d84a0dbc98a82a4d144bae44b97257a8e4fb54c99693b8ca1b4b097458bf5ec974dad6334bf4e67620cbf3245797339a58bfa2b1c17e51b1c588de9727d3609f5f8d69e9469b3989b439394b52901ccf649afc9528d3627c87a58c963cc55e2f4c75284ba7d474e5722925cca4a38d531e5a4e8d5579173166833c9f59d3d21ca32c6625297225cc728caf66a6ca092266a2ec6504aa95a25d92d52c464a7296864b56625c8b98694594dfd1719e5f8b1338d557d1e761bc43ad4970a5b29aa58cec4c6aabfae34ba7ccc51c6b24d6f62ec639a6644ef61ec93458b9554cd2825095a5c8a79ecd55067b29525392c45ca929cc744aaf2448c756ac25cc442e6a2b0a530d9d8b90d58999b25276489730d4e6970f) (br 157 (br 153 (k 8 20 0xcd2446324c874b8e657c950945c18eb0a5266afe4a4968a162bf9ca7a13931cb15fc96624a61217f294261b550c92bca592a1a8bdcc51cad3264a97a1a8bd2c51c832797ecf884afeae12f3a95abf20d161ccce2128315a58afd8e0cdaaa732f745bf6b4a7b8eabb5a47d945572647952b1172d54b82e5aa87106b98b62a6c92e4a55097e7b57c6423c9d10e67b553d2e6323552f868d54be26b5192584c72e545b288ca4b5523294a26aba2ec924b476a9551aa63b265f2d09fdc5631aaa9ac3552e63254e72466625553994a5b410bfa98d22fccd6aa82066dd6db5358d7319a43aaa52a534f16ec7e7d9717e66cfcb2d1e3217daa9729ec65495046aa83298989ea33650872dec2d198ed55065b0f) (k 6 12 0xaac74c996cfcaf25b4b172a495113aa88b6459ec51d5ab711693949575444396e49c76325561210e9fa9eaba9d831fd970bf3f94e2d9167b24e5b0f)) (br 161 (k 5 9 0x97ccd0f25e8b96a5ed2d2d626879068b1174be674b14b2fcc931e676b) (br 165 (k 7 14 0x51d6b43d094455333d1719e1ab638b992aacb4b5851a1c3990e1b916abe2d0f19f13050a7c5c9ec8b43abe8e4950924b0d43ca395f1918ecfa9850a4443b16a3a7cad2279b226c94e62e27296a2a8bb350d28eb94265f33) (k 8 17 0x4bd479faae87e2c5654d4d8578a343caf3da6cabb2ebf92c5f9469ba1e5798e8e4fd9b51d4f979378bccc1469b95f474bc9799e0c0bf07316d9a5c95f0f3d857e6c7b45d1c64a72a3cbe677b19aa284244328d0e39a9ecd88757d1d2fbddcc4bd8f2dd1733c67a4e662bc4f90e17edd98c4b979266794724f57334d82339b60e5e2329792d83a3ccef763094c24cd44c21ac9244ad5ba6ca395a488cf41a2c5f9ec1ed0e2d9633262e4dabcc799dac8792915e9f21e579474713e1be1fbb212a293fab16e5f9ec58a4c63b3c336ab2f9984fa1e3da3221e5195e9fa399e97ccef60964d87b45d5e4951563cced753))))))
(br 137 (br 103 (k 8 16 0xb75b1ad2b12f4452393a76359cc7f17b52eaa4ee62478dbb24b92fc83938bf4acfe9b12b4754256a3210a4eab4a76496e5e84b51954a2a939193fd0447552dbced6a093953414759246a7696a325b0c9464a1c38a7d064e6f2eea98e6286774b1fd371b15b5ed2b96a2a15548d5a48ae35b1ad631825fa6d2b9395b51c5fa6d2b99851d5357d7e5aa5a282b2cb6474528e1787aa99533a922812a63da7696504bd2b5192d45ac7636a3) (br 87 (k 7 16 0x5ad1cbf29696c5c93c8c99ac6a7a368e85f92e39952aeccc2f6aa47a870f46d579d93134561424ada3655d3f57676270bd8797e3f236b1adea625a92c3d455bcad8d727919338ba4c17fa71f90fc7892a325fccd4b2ab0fa386b10c5fd9b20d0f9da533321f8f2668de0c35ab7532968aac64a61f475b899a8e0dadc4b96e73318c94ed0f2fcb7499292e51d34ec7c9cc795b4ed4b1fcb466e4e87a4e469b) (br 81 (k 7 12 0x12957c992f447483968832646f99c5c378f693c8c48d2f958f617a3d9f5432855a8e92345a4ca5a8ea9a124ad47475724753a28eb954c9d9fa524ac5a97e9fd1d2f99868952aaa854b54cb1c64b58dadc8f) (k 8 14 0x12f3312f87276432560773b1ad2b879cc8b11d56e1f632c6219173f29ea9a7661ebe12250972a98790f2d51641c6c8babea9a2a2572f60d3b1fd539f825e5e8bd6c4b8b6aeced2b2568b9984f6b6b5a872311595d4c4a7025e6ba42a873b87864a1f5b4ad2393afc4cd0f9dabea988ea4b0f49e4628e5559333978833250f4cd262774b4bd8713b506c24aea61ce525e5730f19faf906a599756c934ce1e5ec6c2d6bbedc99e7d87a5933b1a3687a2c96a2a21ab66ac5765e1e17247ced291932f99a5d6e9b21e918de43a5e4255345421d3b45aa73f49c95ab64d90e4589722e770f4998716a324b539c6c9312b4ece621916173791ac52e4a8c95b554dc3c45cfd6ea7)))) (br 141 (br 73 (k 6 14 0x284172af294f25393e234b543c835b87967cf40b543d5e529e49f9e96f67172409326a883234c9638c92359e9521c12753e77371aa4cc8c5cc3d5eb118e5796e8c8cf2f4b75a8549a219add42a3) (br 103 (k 7 14 0x9f0cd21cb62dc429e4cd254e616ca624b3d52ccd918c799b2423d72649825b92363a342e6469999aa114e6695a5b8bd2128d2dccd8c8911d422a1a68adca92b4cd5088bb3509474a55aa8ca5a5a50919285467b1825ba32304a9508b5285468b) (k 8 16 0x66cccd3a9c10f9994ecd2c4b92f6461fc29e46c18c66ba58b11e464ccd067b073918a631b5619b239982d8a72320c733fa7c15cb64595e0b5a9a9c3ddbca995c27aa5ab3872bd0fa9a766b3981bcb5538334dcd673c1839a9c1cc8b6695d0643d41283534a58315e53d9787cee66b704d95a835e9722d48d4f8a1318ad2f4b943923234b58b8d108a8497254a1a68a8450ad4b1aceadabe13f4da995527e53195ba8c2b94e87a96334a91272ee7b6692aa719a4accc7f0a56695e4615d834cc25a878ee2fb3666464ae835b91918f5dc53d7c539bd1a0991deee434dea719a93ac64de5c2f0df3341c8d46c7))) (k 8 16 0x116cd17ab90bd2671e9b139ad94547563bd939272634dabc27d19669362aa8bd1525075438c68ba8e9c9224f9732d57d2c4eaa6399028693129696cf092a87398e88b07b33e5b2b14e9599e9b98a9e262a756ccf53e96162a756c6f33c93a2a1ac727a9ca4a2aaadd25414f539317294368a2726327c9311627e96234b1265a712d36af136cf0c5e3ccf4da96c7988c71bc8715f4b56ccfa7ccc4d9264183050650a6d9e26d5e2bd7e3584b906c715ebf3d84f8c620d0eaf31c63b3e9727))))))
(br 132
(br 136
(br 92 (k 8 16 0x2b4c15d9365b85faace72b16e1564fa2f3d52cb14bd775311e2c52f2fd769317e5b9174bc4b62a9f94a60cad7743058d7c609051d55a8cb309fa99664994645c93a2e93296cf5a8a345c54ccf45d3ba5c9d5613f4324e63a4c4f956a35fb2c5b9530bb96991596aa7b0a52c8da4092a8d2c4a597693d0556294950bb52cb52e5e53d615991b4955a8ba92a5acac234aa4a96abb0faad5fc4ca1a2e289532be9f4752f5a86d25452cda2c97a4aaae824bc8e962ab9b840ae24aaad1a294b30b5599374b5bc58aee1f1b) (br 86 (k 8 17 0x50521654699565f844c856aa0d14979712566e94a571516aa0d357d0ca1432ccc169a1e5591fc9a9ba552833d5bafb4cb097f4b4de8a23aa0b12534c1d2951a2c84455acf410a6569a6e87842b4d0f4df222fc5e88a85be97727d530e2449156a2569baae89a368ee44b7ababea2682504a0d145aa834d25715b0e14234c2b2ab534ac2a967a8ade45192969a5689ae2ae89495f97b4ca7a5f411a68da5e4692f3712f89afe8aca94b43c2fd0aaee152a53495dc585574958adb444cbf1e84aa28c15a9452d56728c55a1c95afd13b88b52775a52c452fd0f2a68aa3a8fafab0a8a31ae8aed2c95a1ebf17ea0882af95e69c4c94cf4b22ac7b1565ab2c4ad1b5590e4bb1c95afd2b55) (br 152 (k 8 18 0x2cb9d0bf3048a3a8ba42e156d01d528ba4c8ea4293a18d746d27aa28750d595b6af445d9627a58a96ab2345591e4ead4bf95852aad292f4b513abf8985ed054b45c2cd765ead48d8da541465fe153d0e8aa2f6da25a9be1489a8365554aaad4aaafd2a4114a5e8f21b5711556a468b54a9345c48d5297a2f4aaafc8d4a964609322cd4a5a845c28da5156d5e84f4b155a6ec72d4bf4a994368bf13e4530a6d5a8b2156bf2d52a4889b9b54b6655d26e95588592d4951b53a7100e95e5da94910da992c4a294a4ae2abd6992d34d1a4dd452757e7d) (k 8 17 0x8fc88d3aaa826265a2ce1e46a945505e94a60944295047969879295658797e852aa488b51e45d96a4ad7f55209a90229ed765992b47d968dd57222823ca9abd14d21cb323d4a579965fd54b22354d2d45d9465a858aacb54b5965fd56f2234a3a5755b6a54182589b521c89455e955594822c86445947eaacb28cb316a46a1e5ec6c5fc4d6d4a9941664b8da2c4b532d1f46e2a49d1f16b1b4a69b551965f92e59a2b9117e5a8b544d63850bf5a93b794a9c496ab6a091a9f96aa691b47c559af2b44c9d25689a7649ad49596a8db2c95afeab612b69f85594e5fa1457a94a9a6eb790aa5ad46ba5f456994645c9dcbd660fb2b16ad74759617a4a983411a73752c8d0851b57a60c3c564f251b528e87aa5ad63620ca3a443ecac69b5ca2afe2689))))
(br 141
(br 85
(br 139 (k 7 15 0x28c48962609213045aa05b914559448e33d171545212c55b6d22a9a84496abd2cc6ba5652b2cbb9e859cf59295146588cf908b24552b4a6c2a1162c09432af3d2975b9a93d2c55932eadd2cbb29b159b864d34bb304cf9d89ed2cc993c3421eaf1b55f4a6962bd1d9eae4afa6f31) (br 161 (k 8 15 0xbb9aab34b263294749eadab092b475724d55a50a43410b356942c94dc21d4eb790d5552b4c51a224ad2632b4f9625cd2b2e555b29351832b22b31486824c458cd69a5b49ad54b914da5a2731948b94363b5f15525361435314f5a617693d5458da55f648aaa62b0a85bf4f451add51a08399812ed5f3547d2b87d4cb788514a60a62bb5383061f8113c64a14bb1415cd699edbd6e2c66e11d39a9c52a1537ab8bb638c297a86b1f3d2c64f3b) (br 172 (k 7 13 0x29a8ea25796444d6eaa1454a2a2aa6a53610c09d4529949d1b70a2c7329a91d5854d1824394189962450b589cd55a2b741535294552b550b59ab22b0b325e8c12f491585122b4e22c491505512c2a6cec30977534acf49d9354ff024d5374853ba59534ec9dd364e26a7b4ed4d33d764d62b0d) (br 73 (k 7 13 0x13b4d52b4a4869125c8e2569312e8308e2571148d4acf494856d045714b1d9ea1ca09a64f632c8aeaa3099216623690d4c5918a8a731d66b10cb2bede43531398cf429772116e5d99e29eb721ca755ebe21ea7adca749d57a99815bcbb9d8aba4f4143e5313) (br 40 (br 183 (k 6 12 0x14d6757519435c9b8990e58a7a9089d8c9c42f535244a6cc4f243a428994d44ca52f632890a0a9b19909354a626215754556244cb1aaa8454cf24f6c629966439624d53b30626b9) (br 194 (k 7 13 0x853044c89d389125095c4f4ae5cd344650f556ee4d5455567608a9d2f485456ca43d555969a7b07130444a7b4d5d4d62447112247ae4f23053b899455d53d10d50ad28c96a69aab3551d4c98ada9e9732913d4496a6094d304b35c8c12145d194a51b52150d051d) (k 8 17 0x13d16a52852d05915e9222654d98a2419535aaa841c4609667a35d0f2451d4491d55515a7c3452a2a4d489ba8e25058357ccfce8aaa834b5d53d484b1a6c644ac894f45dba8e24f4a32c69a4f582b9060e6b6b594b2b3c9ad4c989735f2aa8ca629ecec8ca63414a6964d48ca74bd2aa652aa75297024a541232aab7a5aa8c87645131728cac4c7cf49ecee4e1ae53c34b914aa1465760e2aaa9b19283314362bb129a6093d194da2293d2250252c60c4d75262a8a8260cf66a33aa6c64b95e91928531908aaceccf5ad5f455531319ea3244cd444c761a2a6a0a5258d0f9dabf4b27a27b35594a5556978117250a32bb153dfb4ec7935c1a7644ca367c9caaa568ec5763c7))) (k 8 15 0x26b7760c434b59adac9aa7c132cf5ae6b650b927e6b5f099305a15466b531329e8a72dcc755d273d957254abc4d3da9919535211333db2cecaa84ad552156ada3067a27d7329322b688aa96adb08aaa5632555375c841aa669d2c428ba3295a4aa8d2150d0490c743893550512508ca2f6da466aa5c9351b498922bd2067a27b3b60cd35ad5f438b721c4135c35f06c9a0d7319ebfad6b39096b5949ad7c9ad4c2ed4eabcee2616b3557c50973414753b5888ea9aad26a8e9c5794eca0a77612425e91f322a0d4c59ced2b3d19eafaa647c67b5d55a082b99eb30b1a6c7e771912a43966454b3588732ce424ee26a10952c6a633ce659860cd53b89ae44b6f))))))
(br 135
(k 8 18 0xc14fcb322c9b0d65353f5d99ac716669d5c63853accbb176c73793b4df7e14eb34dc52b4cbb176c7d38599a6a755d371665db1c57cd8af1673b2ec772765db1f1e2ecc7c1a4c2ccd36381c4995993b29576c755c7749ddc31d276b1775f0cd2e48ecdd664dda616f47d925e99a5caccd3bb8993358e8707721c7369a6e5391629d674dd7659c94a9d669f27e2762c6a6afd344d69a7b18e2c57250a9410b0d2267a5cb0536595551434d15a50a942153586942c15d842a9d3347c8fd4c8fe3c2327d1c50a2aac24d55a868eac91224294aa119a63aa644f7e3374e830d68f8c74194247d9737ddd66b72664a533a6a6a6084a9733d528224c12dc8616a95ca8c948cf5612845aae421e7aa59374d52a26a65324a158c35661663d95a5291260cf456d84a10b33d91260c35a717)
(br 105
(br 139 (k 7 15 0x1274dd434ac15aa53eb52c88b2294ca388a5a6eb496ab32952a44cf4484a3568b4a9b3d4552b610c95fd374aec2a129a9ea3a5fcd75c58d476d24d53d14667dcf36457222cca35cf0e5451d456fa33c89454c19b9155454d476be35c60a8ac92a371a5c34265ae5d93564ae22ed713252baf9572575fc393d4bd5fbe92f2c66f31) (br 103 (k 7 15 0x276a686094e855d4a55167a17a95cc6da4f6aa7d0b328d6a6097b0d14e5d9925a8e23dc644f96a95a244365e5047114a913c935454a752c8549d46147272cca7899813374b2ee42ad08729c9f484a360842a1d574dd6625e90cdc6749d7621d6aa1) (br 157 (k 6 10 0x9b3247524493aed1d065584a14654a325552ee622b512931555355733aee15f4d294c193927639ec8c85f1ecc126653acd9259d5f1a47326eacd2d27aa93d4363a87) (br 151 (k 8 24 0x24aa24f9cc3726d6755c4c4ded731c8ec9cb3aae6b98e9383c3054e659763f96651893e6c7d19d3e1b06729f36224a254d0dac89c2654e19d36518539f439936674fe0c2cc5aa7dae4764e9b98e332ee939af6b1533e8a2ac89fc1ad63f04cdf551539464d8be534994a53e4b11e1ae7349ea626c6629c9b258af9327d27b5919d3e5709f2edae29caba6e6ba7ce62b4994764e8998c5673edb846566d71196baeca327d4161cce15d4bab8571b64e4558e8e9ec19ca29f559648eac6922166479466731dae8ea1c5a8675d90e6394e17cad18e7b648c795a3a93) (k 8 18 0x851cd4b176a7927772b258a43370ce41d9c60a9c3aace1dcc7c792b2eeee1dd5729cc7af829d663691252a5436912529e4aba9642a4e6ba8c6b97a4cac53e0ce538c1938b36ba7c7e23452b22b128d592ef3d232294893054249ca3beaa29f25d4c589129e8569128ca7a79153a697a2b532b14853e5712b3995e49c5064e9f12c4fa4e7316644b5ea6632ce33aae1e433ab23ea54b128cbbaae938e693a99bcab8ee638a5a3327176770b15e8a359b5d3e7b0eea788f4d91287)))))
(br 100
(br 89 (k 7 15 0xc729c24d4ecb853a966fab84ab358e5a66f3b0cd18e49a9d379dddc9ddac20d4b9e98e2c51d9b88530a1c214bb4a885669629f19a0d68f8ec8f22c73428ad434aa185533aadc2d4ad4d67a98864e7a50a6285604bbb485aa6aa2cf5699b97f54d31a585aaea9d93fa6cf5538ccbc3e9554c542284912d6322f4b5868439fc8531d5acf0fa2973d4a942254b127b4b86858da66317) (k 8 17 0xa110a66adc56abc9503352ca715cf64f8a105ed3499216a69ead2510de419ec4f565554fa86942c15b82dd06ad9ecc16392f15ba9873979edae0e63ea3250a1a4650d45adc7f31c9f0f24e90a3f98ead262638ea4fa1a56a32bd2aaba90d9aa8aa767a6c86891214cd5083290aa13e85f1ecc145d060c7a9a7658944498fb2f27c23d6e0cc6f4dcae9398ecf0aa9a97a3290a93b053625e8b994c12d54e14e979ec9f45d2abb2bea1a5e2749aa1ab12bc38a56a0ad66227c428aa3aadcaf0e2b53691754c42a7d2f608a10fe215264fab4c110abb1314c95ab56789323c9f2852acb))
(br 140
(br 157 (k 6 10 0xb716e93b2cc7166658b326ccb16ec741d54388ba9390a9108933d964d8c759ab42f89097ab724d4a31ca75982554a5ea9c5094e47adc2449541b1d273d89331d3749d9ebb) (br 151 (k 8 17 0x58d2b35c5d99e6598e32cc72ec662eccb1e8175f0bb15acf31d2658d9659cdc29ca1519662a375594fb4b1ae639965991c57d4b4dd76bf867962a14ddae2eb3550551596565115a4f8c79589aa85ae5b14a2cc872b4b129542650a55d996639ae27e3d94a1de9abb2a69994649b2c5893e43b5ca6acd426f0cf31cd74d8b7294b12b546504cf15d3314a9f99e9bd7d768d19e6b9661bd769b85baec9aa2b2b2b526b5) (k 8 14 0xbb9674b1673d2ae5dcfc5dce256d54235772d58fb89314fcb95df06454a54f5351bcb55ed04a0d945d85c56f6c47198d2d3f5548a9559f8856c56155663415bd7c28cb3a5a7e9e9892b6aa2d4a55545da56545ae49226a5d849a97a5d53529642ada0b3c57c9f33f4233f12142cf4092257cbd5888533e625557522a9aaf58357c659ae5d9669f34ac7966cfa0d4c27ea0aca9b8fc599644987527c93518a159ddc9fa6f5f5b8b19656baaa5d8f7314fc5dc9cabae73515598a4e93a98411b4105474b5cd5f4dc6b96c6b9bc5199a90a859f4d)))
(br 155 (br 70 (k 5 10 0x4d93ebb31c16e67dcd767314c18d768319e8bccd43028c553f4eca55d99e5798e93) (br 65 (k 6 12 0x5796e4389693941475433b0a126d6f830a12cd6e43dac5b95e639775f16e6b95f49d9659a7c5d8ee23b691dd4317) (br 60 (k 6 9 0x2ec6793e7314c33c50a7d773316e9d90e4fd0c5d93e5e99e5b98e57a4c2bca1498a624c49a7d3b3999e33e669b) (br 55 (k 6 12 0x1cc5319e8b8b727ccf39a2c39a765b99e9b16a66a2a0e62fcbc52ced76142bb4d93e6798e9319e8bccc318b99d99e1269dda5ab16eb933d42b3) (br 50 (k 6 8 0x2d51d052aecb331d272f15a499762ec4399ab319a934cd42cf0ee3990e679162ecbd2e4cf2bd2658495cf59717) (k 8 17 0x16f6314d434cc4f99e52aec5c95a4f99e5b95e9310e49a669b1179e86a27ca521d721ac873359eb326633c634ed6627c56add764d82c5d96e2de869989f39852aec9f33c5dadd26176934cc669cd3617660da48beac3510e66b3c60ae566a12625c89f38982255620bb2f12a90d045d94a67d645994ab1508a44cd966b89b5b99e4985ba4c67ccd7645cb733cb9598cc166711661a448c15c8871755a50d3313e730a55d93e5b99e931265786b334e699a6c182872c6d21a99e5cacd423d0bb2bce627e8619ebb45e6616a9f2dd1617cb733cc72bc894992f0ada0aae5ecec9791256a8566470bb26c938693143512174713057213644d8c98b5d1d4ad555094421cd733e6633cb75992633c99c5cb1cbd965b)))))) (br 160 (k 8 18 0x2dc67a5e9da842ed724a8c1568b1a9a90add57242a721d435f1722dd5a4a92b26aad226b1a56a1d84c2ada4a8da33e6b3150d2c30572484c15689f4a8a1a3e95d848fae428cc1a78ee9595b5512a36a6b315091c16d508fa856c54d98850b044953531aa88ea267a511124a8935696e4cd431cc8b44c7b19e579215ba8c2aa98b3dae58a765bacc67966935096c5c92a568c2a6a368959776140a42cf2c459976af8b6935099424c9f174a330572484c15692a0cf90a6aad15aa6983550cdc289f408da4ad84c2ada4a8da9acc5426f09f568cf22542124ad21d4daa8952b67a142856c45e92a50d3662790a35b92635d2a569530b2369559aa42b724e98ced42831825c95a4a89aab4812542bd023692b6126a3692b3113bb18b643d55428d) (k 7 14 0xbb24c50a2a9ea1a8e95ab726254e6a8eb3c5da4f3b0ad5da265185beeec1cd55967851a26b7b58b32ed592aab1ae295adc2cd756866acfa98aaadcb333cad2ee760bb86cd5455854f4853b4ac529612c5ae95cf62e23ecde5d7353d2b0b186d6486a571797d2c14331434ad5b99e58d9615ab745d7623acd19e8edbc4c4ad5b93e5299ebb456ab5f))))))))
(br 101
(br 149
(br 151 (k 6 13 0x2864f54ca5e7c7f15339a6297177a5a8c50e9651e1c5b9ae22a98a4d4b1cd2e51d8c4dd4b18267927534b9475722a94a8b3f0b79b93b8cb1c4091ea2a522926154d3d9b98ed3) (br 161 (k 5 8 0x34c5cad493a4296a97311738bb04aa855c5e9696c553f) (br 176 (k 6 10 0x9f2acb717e5ba6ecf0cdaa94a8a95f4aca434d295f91966ab29ea3e5953790cec9eab2a586927d461cc694c57f17) (br 186 (k 6 9 0x2a6456c6c38c1456f6bb0cf58e6e8fa2f3313755a9eafa768bb4c47d563d96ec72329e97756d155163a5553d948a9ddd4f8ba7757) (br 191 (k 5 10 0x2dcc75dd272a71961cd35cc94d7c466a669b0eb9a96afa7652e5357) (k 8 17 0x296a15053d252a2a97312a719137508fa1f67a4d52952e622853d134652527d256aa9926a47e2e9da422ab592548aac450afc6b8fa8fcf521b58bf60ca0cf54b4878a2ae8cb5daf47d79ddab44cc69dad7ea59531a54127d4690962c123aa092745c66a2b57a99551a68caaab9a7757b78ab1bc38a4cb763895695351829fd551545e6e5553194ec44f5839a9194de2e4f63a948d35053d4c4c897ec1a43194289bada94a84951133d4c5322ab592548aac450afc6ba3f3d2d721568399a6bf22ea3263212c583a72d616e67a6b6b45e6e555854c53d948544b755dad8f9d19ea994554c8fa534b61d734662e464679a7559d88ea7694d54589724a97e2e59a9ea433726ea9a4319b5e4c4a59ecdabea993d4662e282a32fc95484aaabea0cf423b556bd3d5e57eb926ec8a42a9c66d789))))))
(br 139 (br 165 (k 8 15 0x4ec59cbc69aa76b17e5a96f4316e5512f9d8e6a79bc3193ea32a626aa11946f1e6324665a16651b3c6f21cb72c56a166288da9922515698cba3ed328d2750d562529be6ca8a42c09634d24e96d4c9ea33891a693cbd43e98ab25e7926657a4e518a367dac3daed2926a9ba5a94b124a52dba937b08d32ce5e4f6879be2b5c252d322caf5999e23285154652d48ca4f351764ba5736c925a35aadb6953596c22ecb4afa5aab69215b6b50cb5a86655cc8aafcb2d861a574adadb4d26a9dd5c96a769bd863371) (k 8 18 0xbdcdd2726293d5c9ed3435d7f9e947611af2f2a658a5e2cd3133cdbe251522b751a696d348a8deb3ae6afcbdae2329f3248c99269b5c8ce2ca98f67349efe455214a535624a9ae76157cb0aa7455655155c96ad34db895f5455927a94d5e3b330a9dfd714747b398be4389f1ed1d57a4e2d45895ec96bd6c4754953cb0da5316989ea6aad1a6a9a5e5866693aec4be9a9ea6ac92a29aa931d8c88ca7a98aec97b251d9695327aa9a5e8eb4cbab36b0dbe6f3b1769389322a94ccc20571a2a5224e1a47d5769698c9da54521b5d2ed3319266d5ebe584a530449915c1a3e24c9f5db4c8ecce6f43)) (br 147 (k 8 17 0x26464ca47b12a51962d352ca08cd94d0c53da666a6634cc94652da5d345072e3fa3e45490d35595943aaa34147686ad96b2b343534cba9a535298f91f4671229b97c9aaf4ba9aac2b6b7a1cab698bb21ad35ed26d19791835547ec6304b2d6e6618e31cf643956d368ca5d4ca0a9733a693f304ada7f1d5948fddc2c4a1304ace0475aa9654cd5364ac74dc9863a1ad31a6a597f33233732e6abbf89ed342fd56c127aa52929ea26860a5499578f23a5727a66a9777abceca6a3a525314ca52129b4b4d2d506862e70d53cb94f54950519998a6c34b954d29a5864d94a521ab59dcbc62d37b1ae6aba5e2d72950450565b5d351d2832f9984c519b5d2c2b4b4c66974d2972fa99574cd535ccb1aa624d3354eae33e4c506e6b1919506676b27a86cbe76cf) (br 153 (k 7 14 0x13fbf30789172a296b63d835bd0456ebec1c747b06ba7cea288590fc66962b7a6a3a3dd4c35cc91458ab0355a095934eb3a8ea68eb3c5b99e69cb0d9cc7a09628ecec8fa3234c8ac644bb245ae968c9215ee5bb76b8d3324585655a632a4a7b2d21a9e9f469d0c9f9925d98ebfbf85cc7d3d2bf0d27eada2b19b190d2e53d34c9e97ea8c652d4563b2f) (br 155 (k 7 12 0xd74b89f2dd5f5358c6382bea74b31e9b3b2d6afaa631d639d864abd3f430a58dcaba9a76d334aaea2a2eb532dd830b34b86e5bd8c5fb1cae92e5db4cae99b579d82796e43b0f7b2765cabf6331e8650c4870625d9e9dd8c33d66319194552921a94a5ea6a1e6e972f) (k 8 16 0x5356b13e58d7d590a1559461832d51529cb929ab95767ace4a56f532be16e67b5c4f16c731fea619ed721d474109f2ed2e5b8519677fbb992ab8458e6ab8874bacc27ccf4bd4ca36b8bb17ea3db897176b735d77b1cbcc396eb199ea98a9c656156c146325f993315265f3f14bb595731cb7af8a331ea62aca34f8a5a2c7316eb39aebb28cc797d0c6b8ce639294348f0ea50aaea625ccbaaeb3d4e964352931cb1b0e4a55dabd4c264b127dae27f0ebb84fb5eae43d2e5ed315359e96b19190cda9d867e63858b1da61573f52d6331ed62f62ada6b1b1e8623ab3ac6871632431daba5cbbac65baaf4b2928c965515493fcfc2ccd352d2ebb058ab5a65fb1e5f3b))))))
(br 166
(br 105 (k 8 20 0x12a9eaed5b07e94ccc5dd0c255452d5925094b3b055c9e964f54b2a6a5c9c93a196154471284b151493c342c64f194d493c867652d3b33c67c9e6e4348f31c4799e9dc7d434a666162243415dcb1559273b57d332c2b3942294c758d4e1e17e9e9c49ed44a1252a2c84a294a55ac62e5456152463a533329229576add0c5296aa2cec5861ab6a868ca6e94d2e5ead12a5a9925fa623eada2cb6131d37a49299e84aa5e5fd855125e5fa842d67aa4c84b156a6493a8e28ea5c9e86252a3a87279990d2bea5a04ab8b8d72c6a3d6c6b2668b1aea3a6d4b97a8c485313e82c52f5d4e25aad28507aaa9925a83a812f4649f61a1acbf08f3aa1a42a1c5aa6c7d2954252c93d0d3b4dc23e4f33121b0af2b6a7aa4cbc5fc3c9e90a5f8d23e94b17568832ac9f28e3e9d45e956ad0c242c3d12c1) (k 8 15 0x13b45c45d2d9daf6adc3c9e97e58a42c125b2f2c659ae64ba6e4ca6649caaa6f332bf171279d84dd63338bc3c26f3b8b99e97d4d5a10d99cbc9ba5b1722e4fc3c58d4d822deb1c5c4b62f332429ba2e96a66a9c3d6ebb1571ee2e47d6e45d298790d9788ba5ec12322f61a5aab49793199add7616e43a7667c7d2f13e43c3b5baed374b07b8ba8e56d4b978c723c9bcec87a2e21e979ecf22657e5aab48ba5e4fb0464a5a4b61eb75dd0c0ad4f5315dd2d6aafaaa47d315565a2972f555275fa8c5c9275696eab))
(br 151
(br 105 (br 96 (k 7 14 0x10a528cb5d1b4a296b212a69ba524555d4a521b0921d4ab43264245d274552156e445155b791f489a4e3ea564dc8f5d93e2b3455d4b54d463a6ab15055b49175293452d535568a4a568fb4b453ecf49ba8a5168294b1a5185ecac9127d122cb5d2d5211b549389153ecc40d28d2f5292c55a1ed5b26d8d4f8a127d4b5cca74dd76267455d5294d493ad5930d) (br 76 (k 7 15 0x2b4954544aa43911c4892422b4ad94ab4a567a8ad842ef2154421c6d4a94b29039936bb2fcad94c56c2a114b2d4356850a52aca328e25685b11eb31c6a6639474ada1475359bd2432a9ada6a622b5344efa4558e192951c6524a69628f154d66f31) (k 8 14 0xa143463a52294b52851e4a467ad28aa3ccf751426b94e5f96a2945aa249528452942354785da4c6333c9f21cae92ea333d8433d425e8bd5189899e43a3d6a5897426267a3d6a1d4b5649627128e8e9ae2cca5479ec408d786a5228c9525ca1294a714e4b942bb324678c64f90eb347a1421595195352552e5a91722eb128248af49f5982552250963695282ee564a69689a5c4dcc75886f5e93eb31765897a63a96ee14b214f631c9f2f4ea2c49f599137523aa526e86cd4b5ad8731f45524452e42a88fa50922a0d148ca3a9ea9486cd4b56783035d94ab28686b937a19aa844a6c2714648cac4574a1b0d062aad))) (br 89 (k 8 15 0x4b54115b1917e1bcb5324bf33e6ebb94f7b12e8c95a5fb1c96cfcb1aff4b141324ad8f9722fd475051fa491d5067a4a4bf9766ba8f4b8689f21ca125cbf13d8698e4eab47b12e4ec872f61a4ea143aa2a9f94ab715316eb69f99e2056a4ba3e333317e8b8bf4b54b99d0c4cd3f4a7361bc47c392e21b3315758d2e8b4fc33a2e5392ebb648bb10d99a7e5db257e1bd873246ba5cbf8c8585494c982bb35c2567a8cb265b13) (br 81 (k 7 15 0x4861a63973192c2aca8ea2a929ecb4b0a7aa2a53412c25ca52176b92763211ea2a525caec5bb5e5a08150a525ca62bb274ad4357f132929e89757c58d765b9af138c8a395a6bc4c2553d5dcb56b5330e8b96e6ba8f4b2822c25ca7a5faee5a35e97432524fe322bf63a084a4b9a598ebf252a4a434111e638a55cc65772b) (k 8 16 0x3246355abf2b7634ac4b8fe5fa6ca735c4d9ae4cd2b4bac69fadc3257e998b74d94e2ddae8b18e2958b5cd3f498c64364e4f5194c50db18c94b5415244551e2dd8e23d731925227f494f6330d9989f8d722a8f292ad99c649e9611c632a4cb4989824c6c737a9898d8c93b0e8b96e649aea3cce962d54b27ebf3244c66eafcee861fd8731cb71194f66e505314f68a22ea0b05724798f630c78c8cf2951561e6e14a47a2b37c9a4c466c6b993135e975308bd2d7e64a83439589ea6a989454a5352d61a45d2ac906795a429825b63cb758d425f9934115d28b495e54211529533614a8cf305732d0679cd9119f652d4974788f5bc6626bb))))
(br 161
(br 105 (k 8 14 0x4a50d0894c5ae5298e5eaac7b21c93a66932625288759c5c8ba2610f50676a59ec21e7b9dabe5f0f69f24eb61fc9524cab29c94a8aa4af4b113b57d479092251921244ae58b1d4a47c2c4a52bc5c2c4fe6391eab22e87a7d6623a9aac48e91747562a9e85811132f6529baa76115649d062aad1423394e5997e1a41d6425faa6732953e296b9a1f171034731c8f3d8bf26f179d894a1aa2c4d374cd2727c29e1a5293ba2a529bc5d0e1aca32c48999b124a12e8d67324e9da6e8794729e2e8725656a7a98a9556c1) (k 8 17 0x1370c190a6a2ce3a9696f0f0bf45d83272bea9a8e47e7652cc98b855ad68b8d657d2c45aa633cfc57d17a5945b1a7ebb25a9fa6a90c3d6e21e21f4757cb154d5e59aac87adc4b61f3b24f1721e4ed2751d562856e27b4b8baed82156a0a535f17f6b13f55d565bd4c93abeab97f471614a45dafe971751c4c5b82fcc943e2ec124c53d426b95ab75d85bc4ca5ae717518a5a1e5ad6e2fd47172f65dd1d67330a128258a1ead5d85055aab639262fc5b9329aa534b4b62a52d419891d9f93f21e5892751cb1559473181557e58d2cc943e2e2e4b14faec5dadc52b1d82063d7d3f55afc2ad53a3a6b2d0b1aad8298d04af8bb295298bd2d472b))
(br 96 (br 181 (k 7 14 0x4f445da6b9aa651cac93a6f4b1a169cec8bcccb316629464abcb32fd562acaf28d0f5b95f52e2f130bb28e2e8795626e98a76a9c5da62fc94c86562fd6f565171564bace5bab28be6c21a8bb4cbf94e2445666b1d04485a77713da5d4caac3e2761) (br 186 (k 7 15 0x22f334ed0f2c6a993d4ed5569cac4a5214ae8e686762aca34aea611b5f565534ed415b9498bc4c96a429da6e4861e47d2116554d671728e66277174f50d2e576176bf4845aa5aa0a8c2fd5a50b4e564852b4b52968496b2a4b6fad0ae2afab24ed5f266a5b3cab9490d8be6c94a8f7725a9ed4c4b96a5f92b56a7a4f5154cd2b4495d2679950d062761) (br 191 (k 7 14 0x52c28e2e94cad3b22f3327687acc51d534ed5643c5caa687a6cc1a3ea3aac95a8d6e5162f1322e879171670f99851c5d7628255d7c9fddc9499f5321a59dbf54d415dd57aa941a2cec6985acc5294857e626deacd1c5aa8b178993d2fc94c84a0a8c5066245716bcc4c9da8234b4e5761) (br 196 (k 6 11 0x1425ca1ab745c51b3c51d538994b8bacc949292b4a1436aeab0a189a6e9e95a86aec4b541b0953aa9339e8fa4d61ad311f2828ba52a1b094155eaa4ce7a3e8ab28e8baed732b) (br 201 (k 7 15 0x25a484b321e2f3b2969dc7c4dac6a99295193b45c9f1a5a72b0bb28e2e8fa57330bf5bd59131aa96a8a88b9b15657a391f4a6be554b551446adc9729d979d88d8b8a54544495a8d349474ed17bbc4c8ba6e87ae6b1ab61298bb4d6354c69aaaa39585f95558b4e7647d66998ab4ed5957d29276aca527b163172768bdde2757) (br 206 (k 6 11 0x49d372eec1abeac8b54551f4868e2aa8ad1ca3d7eae8ba6b1311527d65a39155962e44eaf3311328d2150a929e8cf45d5a448a358c94a1e8bb4c8bc4eaf2b) (k 8 18 0x2762968f13147a5a5b1743d2b2663585047b1ada64db3ca3aad1789899a6ed343a3c50826d174bd2d3f1370f22e2650666555654556611b214f50d5dadc8ba665da7e5048baac8b942d3958439575f54c558ab5fd1d1789a8ca9a8e8ba6e87ac6ad92128e2862ed358c58d4c5f9a6a39585f962d39d95357d474ed17999334ed0f5993b08d9d95cb128258d7ca3a777715651d4ca9a82588734fc9758d56504b1282ab459155994750546b716a52953a2c5e275712121d1f9da66484a3242d39589d9565bafac1e6caaafacf13bd6afad0d7d713375919e9d96f2912e51e2a2dd7741277770bb9fa1eb1d4d1789845cab2c5a6a98d351cad3b4ccb3141a3aeea9a764556e8bc4eafa7))))))) (k 7 13 0x4b98e932425fa2f6354c509725fa8c4a51f486825ad8b2be9fcae8e4c5698bc4ca9a8e25d0f8985de52a0a2f1360d160bfa3947cb89153c4ca0c7d1727d474b18ea98af25c4b95eb4a62932629b89cec95a7e8a90d14b47565414a5154d929505473312ea5a2e52c51dac87a7e51d4c43e96b58bf1cd5747157178982152f1324294c3d3731e76b3))))))))
(br 135
(br 105
(br 137 (k 8 18 0x24a8ad051d1254851d5868343143608d58acd4304b34fe4a4a53d484479668a8cda3d56c591661515b5c950e26a489159289aa1c9160aaca4dbc9ea6761a182858218ba1a1d571cd6624a8f50f36ab1576b07355d6c6f15621eb6b59edab4713635d4729c8aa7e771435ac8f4a6828e91558c9444a2a5288759b544352d4a50e5397726ceec1043c951d4b6820e64da9d6721e6a94c6d575f2428681773f2cca55bc853d8ded711c6729e3615e459475f99c571222baadaa19ca7608b511fbb19cbbe9c59e4d7f5ac59a9c0e6b79fd83bbc6d43121bba8ec143cec3494a4883dad6ab2930d4a64a21a4e956c10a71fc7755ab6864ec50a7a86c84609665fca5ab23) (br 107 (br 136 (k 7 18 0x125344b50a51dc995591e4d95a5395e5d96a247252d4ba48d1727cf4494d145e7a1f4d1919266b0156aa8aaf55d5e4595688aaf44538ac22ad17688ab45e3222a59aac7b45d2392ac4294b5449a248e4a4ee328716a2c2a5454b5568e23e8bb68a4b21) (k 8 20 0x13d5242433b45d233db44892464ad1724cce2433b1219d976bdd34a6dcc9da9ab9d849d93b9cb1ebb921456c35b2429314d9da4f17273233d895c8479298464f6b110d454f695b5ab42cca556855677395cd6b56cf7570b14f4475352c556b092363a6f210b15592624e2e9bc555b43121569395acf615a3dc868643a3c5051da1858a7b4d27aafcfcb3a99370bb59d4d2b8b82ae823da5452963a8a829cac53d27b1d91c94909369f966a1859a9a52ac49c90a9516623d769cc84f6494b109dc355695b595b1325bd393d93d4750b3b438645838ca1ab127242a5423cad1e67a4b525434469b4af4a93f534b358aaea60ad59a64a5224711535367a9ca6a43676a19ec92a3a858b894a869aa3a68a1a92aaaa092139e044767a9da4b391a256aa492a6aa0a72435398ea16471b)) (br 142 (k 8 21 0xad344429f4b50639773b3d8bb8b92614eb3346464eca74f4a1c8e7e8a85993a7b2ed1b52919434d1348599f5552baad1670d46522264a129d5e19c8dae27b26536b113d5588da2353bb8abaf8a719d2791846d8350d339eacd158b9ac494d516b11526462bc7d9f94a8a9e4a4941525424e5258c93616248919528a49f532b324ac92d67a0a558c4458c948f68a1c2945093668a1d774f5569983d8d23ecfca5454b327ea650d7358d5b21d33a3856acd158bd6426a9fab6864f50d9189fa4652ab471284d12470d8d96d4f6222ea1e9f4b527e91c3491a85ab2111727ca0942af55d5a1ec91a4d1727c869a5aa1264fc6622928932349f39886b55114950e49536bf) (br 147 (k 7 15 0xa09a257a22554d1529225f56f2436b62d5b2ee8f430ab3550d62cbba1c5d771228bcac4852d4a5824349094a95a5b4d55daa1826ac852da186ac8421e42c19c8d115a5fd551988cec92a6aad8d58aa528692550d393552a24b59c184aa6d8327891304ba2d4c145cd622a9b10d60a448ba76a55887b24c49a6d7f5317fad9569d90d4b686434d1b59299c894cf4a8ad2949230d6aa2323) (br 87 (k 7 18 0x13312345cf71b2a69184fd4c9fc6d3348d332522e1eed6ad9178d8734e4a12d556d50ee484954f87b8b8bb2fd26ad13f29526438c719d1721cf64e5294c82ae53c353d90aa2a0a522fd3d8c87b812b25890d90a7a2ad2b5d12a50aa4539664aa47396a8d517e32c642967a892aa52b462222423e52b1d5715cbb3da2e2a5272112151cf68bd644693a45c7f4c97a49afc0c239b1d7755cf68b976792555b3b) (k 8 19 0x468c73c92a58aac8da2256a4c4e51b2a48da54c1444792fd8e33857ab9ec4455a44942a4a320411f5494658f8113d2355a50d74a9344b528688aec3d8dec10bb569328896a6a98279908639525dc6d4308f5591956b552a46cd53045555a68c44549771958a94234b7ddd3729e362536f4e48560858c66220b18c93d27642142b394b5499214aaa5b4d50c2cd435547d9e9a31114290b054a871624a860a1c952324aac54a91))))))
(br 93
(br 137 (br 73 (k 5 10 0x12710d5867e8a8ab4badc0ada0c54b32943d8a655a5ea61ec975bc944ed672de7e1dd67529671b) (k 8 16 0xd7eb95c306aecbace14b256b92f5f0a592841d4d828de9cd391e69d27a1a3650d1bafe6c35c97af86b92e6489f4f83129435828de3c55ea65286bd4c732964a1dca559cd78dddc4a52b4850dab87b23d93538a52ccbb98235d4a571a72b9926092152966afa9e3663d5f182b495cd7a1cec53a6648556454a54f5214753ba18af4fcc12964b4712e2f8e6528a58d8a717d975dca52cc29566d79da8e6f2f2aa91e9ea1a25b194552b13bb0c84454e235e4264ca49fa3ab492e60a2a456530dab83885253523b059290a3c4b982ab26a90ab299c3454c6950582b49474ce2b292964a4ed2d5f41ce2a96d4c9294256a3c4d62a99a5b612428ea770da197716592a1a464e2507762b33b57e422859233486464a33f0ab4a64aaa9a726e6a86b048ea4a494476ca5ab5d4390a9636b7)) (br 141 (k 8 21 0x1772e699d3caaabc8bae4a1b5c5094e5692a2dd43086d4f02b6ab2a1aac4b4b5286a7174cdae16f3b35c9f4d9252551922e9da859a1567b5c8a11565ba2ed7126b926c8621a56a3250b5c57ab29b334b928d3457e9a5f15e35ccd2a71d60c41ddd6e29eaf153418c6a1b5ca9926b955abe2a6b9c65612e755037dcd074f4cc939d8bf3f2224295a53d591425bb353b0794ac4450a4a5bcb454d836b86ba0c7324e77190734ccf6b9a69114ed1d5b46bb3ab3b16c0c671e232a194b50adc532228ca3aad2666e4ad4312953543612542b5ae4aac33d4951990a946b8e6529726686baae4ce2e6f0df8f22e53a84c929e4785c9bc32c34c92855721b179db67773d86494286ddd5729c334df17a981bcaf9eac256c5cc6af81bcc99d936c759d5745d2623ac5a9cb095f174facc41a664ec5d484b157850cec9f528ab29572c1) (br 153 (k 7 14 0x2dd3d4352d16e86a5b4313e43495344ad23d5e344ad188acc554d25d6e51c9f27ab7c38d74ed162dd4da8ce450e4ea7a765bb042cb4f475270af9b92e93a7c93d252da98cd35c52c756e3351d49e8f25) (br 157 (k 8 22 0x12a295625fc6493c842fd214752745e1a688adad2a6a7f7329a2555e5e67f53126b356ce44851d0ab0f245b1caf90a955a96d0c4791a2e4ad23eeeaf8732b7432cc24d2120cb36baae24d2e93ddc59d1cf618e9314b4320cb32fc7e2fc972eea1a8e599ec965a92720c1c6aa3e91e6ba4c7314ab4d0cae57c7331c1cea69498ea39ecc62e51913cad2c5210794854a429ecde214b512a56a94b98b93f244af294830f6731ae47a4c4296ab48ad2e54b4355c4435c9b3369a5cd532451d3367e23a66d4d8324d2e156d7194a696290ab4a1529174854d5a44851d56a5a50a9686b714a13994a4f4b22e5c9064dafcb1a984d94a8316e63b9890abca524e8b94ab9a1966c1) (k 7 13 0x1530f63eab25091e9327e96d0ca1b04ad87960ed6af87b5b8a7d7d17a193d2ef4b5452d24a5bb0ea8a5aa527296d6c96a5ea62dee6d714d9283cc95438b8a6a86795b8a694ab716f1796a7ecd08fc3a5a456869c95a608832965c8e66b94b5350d5629288a72a5d4ca8d0e2f27)))))
(br 89
(br 137
(br 145 (k 6 11 0xdd9ec14fa73db04439ae4bab4b39325692e6ba437f2821728759c632ad4b609ae21d5b430ce34f2934f2150d4ed5) (br 163 (k 7 16 0x2c452c8b69cf64784a52147519dd9ec3da7fa705c9eec22d94f939d8ded517e21c43a3daa4c95aab17248486a32908664eccf6103b9da9655e4c58516a5957896aadc17b2947d2113d90ced8b52d6e2829fa3e90a7aa9add5a6084588b1549d39adc274e64d922ad305575713548556242b4ab33d4551fad86a963215951d9dd0c5b85b8f625e2d162d94b5dd934d845b24bf2f443922c12755725) (br 157 (k 8 15 0x86a528513d2850d42c6c216379310b7f07b53aee1927b6b8c92e50e4352110d42b26a599b1b5b8bbc6d1f752329ea1a588b190919434a126a4a90ac92d44656ecd27a96ae63761142434b7475925a91b5e97ea4a6406dab64c43ad92612621a668fb24bd8dab44596ecb8ce4b94e506ea554b5abb0455921285264789d23ce61cc6e218a52e51629ebda7ed38cdbf89dc988b8d8bfabadcce27eb0e9d5723c7b34ec9aaf8f106869722e542b7172ab538a922cc146c52efec996e2ad1e53d4b556377716e47a36a743b542de429a9518ea5a5051d4355916eafc86ae29256c75354b5af43) (k 8 17 0x236abcf51f4952d52456d1f5592d46521b897b4132627aaad6c935463646d93a78d5d5d1b49443a5ca449a3f3523a3994a5c92e6b827aad1b52d8f65cc7d6c3551ba0c7c458973332e99a3f35316ad9414d63699ca56e46d7b52db326c8b12c8fade5388ec7c9e5052923f1d3992eab438335931b2364322c8325c55d3f4d54329e36b18b64baad275f2b6b1a9e9fa6a62d5b66c9f993a1aaeabafe0c19a9fc6d5b539ae4b8752f48e93c24d1f429296695247ce71b62c10a1da1a47b24bf498e68fa6c29329c3aef5b3568fd2c52eaec1926ada5d6e2e4c11812a636a591f39adc5b90a4c95a2a64aa1b5c5b8c147a5d5753))))
(br 145 (k 8 16 0x1a75fd1b2965feb631e3628e4ba2e49b55655067631cad98f1b11b439aab3dfeeeaf1119d8af8dd8c46ca6a926f2bd8e9297aa50b14ec379ee2246eee9c93d12e952c5aa4f487608d546cc1b1ae43d83795631a9d338da860f6a1a369552c5592e871568a92e4ea1ab15e96a4f52d43494a1aad4944fc6392a143da65921427b5cb5c545418da72a4a1a15bad4fe4a27b2527a9cc6d11272a491b92a1ab111b445399ea1b216382b4fb3d2c555295aa3556a4e511494b3d0d7e44539355731d136495394745569e53ca19dca41f4719ec863650450ca49ec85aacd) (br 157 (br 141 (k 8 16 0x35cb92bc5496a4652916aa5428e66b08aa08d26a842b5ca73da2e950f61aa9aa5a8ed456123a96d04b1aee60b26a6c445c69eaaca67a871529c953594d58693d969554f653590d52dc8716e43d56320da57c65695867a535774fe82ac9172dc879c8b8c6559545554dd3d9a96d4f5558882548535722a7cf53594d2c35ca52e63235cb99c88cb5cb99a865214d5294b988951445398eac4529625495a4ea1a5f4614caa0a5b3d0a930a7b192b58e5096a4344dc64588d33d2bc5467b1d64843a329eabc50a95aa2bd83211613542d69a388fa6a95f214d559475299e8c74dca71063e912b7106650d520d6e631263594e999ec9b96e29c6b62d333d9bcb50f65567a878c8a08a238902589bd7226e8745caaa867b21542cd) (k 6 13 0x4b4b114a2dc7bdb866972b716e97cb886d868e4362e14166a7b194a50dd382e4a54a52db0c6559c992945efed517ead89d2bd6956e329496d8ece435e2e96a834d)) (br 141 (k 8 16 0x11d23a3369e336c657d9c53d63b3e1ca7866d3c994753e57a9ca793652a3a5c82337b1cd706fada3e11d70cde50d6c6b47cf632443b349b284b9498b91ae5cac54b2729aa5a8ea524951d4a5064951d64b36a619b1f5bc9319a8e9af53126a9a87362a6d716243c74949638c972cdc7adc4f5ae282a8cf63aa589eb2b1d908ad8e6b794e1ad6ed718e58c76a610eb7c7aac58caf55ca7669623355708566a3aa74f90e21d21232389953eb562527da995344b3419aa649ae56e53d572b2a9adc90c75575f1262a658adcb510e58af5ae528a14b5295c856d699ed4529564ac972b10c99e943218e86527aa6ce5295b4b5252a12e59b17) (k 7 15 0x23cad4d89b91e9b25d3e3da97531164d8c6a589cab6cd47428536d70cdc39ed4ba9892a32cd35ca1c773623ac5a6c8bd395b52d532963db371e53c7b22f06b723a5785fadd3604b63abcb91729b4385fc7516a5d1c4f5398e9ae66a9717)))))
(br 85 (br 137 (br 107 (k 6 14 0x47464c84b18c19267729c8f1bd161b88b5ad3b64d4b54e862eec1aa7572791539adc8ea7e9183cab57a6896f2523254d6bad88f94ec1aaf3b15150519c0a97539f854adcd12e4b52bd4b1b) (br 95 (k 7 14 0x8aa6b47135a3ad78755d2724eb912a4992729ce629c374593a49cbe51c5749d5e5dc434f6a1d1d6b43b548a89d6a87b48c6d4393685264509162529696c42a2a8b4388b2f890a534755d27579574db045ae8e93860dad23438aa94315296a1a3b233990d285372507b24d36458508b286a24a194286c54e6b7) (k 8 17 0x52af44842e6825891a878a891a4a94a4296c55973b88b64eae2775751c87a596b4d52924aa1d4d239390d16252c952ec114b49c97234b160a644550d25b6118291ca5728ca4a27e7b45523294a7b05424192ad506095eae43c6c60c60dad538a8a554842b045c8a143922d5c984d8c6a10a143a9d5b1726ba5a8615c52a145cb2e1794e19ab74b2a44d972938d8d1324c111e68982a515a68a1c8c9123061ab94581794e36a1c571ec631bc6b10e8b0de4790e45ae4a5a369b1b854a975b16a548a9c9aba2e6973f11f68942a510d4a521a5b044fe4a90a5a50cd59aa3a949630bc94d2ea7155789b2325c9a246521436b68911d8f94290921a18bba8f4b2164aa523e8692bab92d4ae4a28f3547d1d4b52156d4ba1c54e64341af2ec19972b95b6cd8357d4b5ae3f5724c174738f88f35b0649c952eb7))) (br 149 (k 7 18 0x90a5b43286b5c9c2b235a427b9da369b07b12645a3d6b55d5a48d214b553a18564f638ae4d1464ad2d4acaf4639a25c96b3d14358e46b107b6396b2188891b24a512a9ea9658af4a1ad6c79295314da99cd434fe36d727a4895924d431269ed8d72142b950e9e1e45b14da993dae1268cae4ba50ca9a86d7a583db5c9b90adc5ba2260a462aa35942a19cc9348d7218249ae64ebf) (br 141 (k 8 18 0x14326c6b284d139916a52429f94b1d0a726c224f26b39926b912628639926b723ea1a1ca59833732f179d9ab2475b65c93a7981162a928691ce63aaf2868f8a71ad0d47d362555e4e44394a852a63ac705393d7a4594d6396a2bd6e23ac92dcc729a11e38af4b127a0c9c90aa590caf0214d6c7a5a7a23d5e53a98ad9812e56d52e9b53398952c429d1f529214d52da6cecadc5e864b4b6ab25c8bf4d56c5c98e57a96c6604914742b49d2951dc2a72a1a5a54b1caf2c4549172a562d12d44b50dad9812954ebd0f656ae646d7) (k 8 14 0x27a86a444367648a6ca4a768fa94689365289ea1aad2150e15a68d0d39434993564215a42a1d631d02f53b689727b888999289f1dc93a850d224b926d8227a58ae52520c939225ca55aaaf2221aa4ce04a7ddc6ad8c88c9d5e4ec9ca23274d89fa722164a1ae228726e3a29b4f475555d4954f4448fe45b54234933f916ad24eb1a7629916c15cafc50962528a55e8326fec9c9492dad6145c9322f3923a5862a31cc92d643435685cac5210972bc735c8b1638b154d275e9ec9e89758a42ad27ab096a858883d94ba1b1cc92d532d7)))) (br 137 (k 8 18 0x4fd5b9dd5c4749c871422e4790b4a12f44797235542892528da8651ad8a120cda585532e45caa44597222cb554edc85574448fa38972cd9f85e9ecbbd6d2b1724496a8b8aadc93c8c2e56e971290ce1dc348acb451ea64ad724b53a2143053a38d54aac554f9488aca51d23b3b86d5c28e73a993a294c145652197a5cd53351d1586c945ad5f54eb652ccd5289aa534b2528560c6d6e91a6c92aae8d89db552514aadc6c1edaa92c8d264ed532f4458d5216b6892369591b14676218f645cfc45c54274b9436ae306363051592a6d6ea71214a61aaa8b950894a1ab7ab97722b4754c21d4ea3c8e4a54cad91695d5c959164dc954312f6b2528695b4fdaaa1cec958ee4387b53a4e49e872349afc4fc89455435b8bd2de4ad7) (k 8 19 0x15ba999c774dc5c84f5125cd359a8e81e56d1bc835669ac7b351d19a8e907773d8449a2cd2e54a60adc20dab106a0c7d531ac4323e359cca698333133a6a4d6f3b1634748e99a8311d5a6763d9cc935ba9ca794e3baef23276474c6299062673b5dcf65355b0bbd36767b295265dc476b64ee9a52a4c2959aa5adea619a8ed5494a3a569a27d23b2543646c7106318ad8d63f86f539ec216c686a766391863a0d3321a998ae358fe214cd16d4f234382795f5308b52a0c318f67304322d4a9dccd6ed7))))))
(br 137
(br 145 (k 7 14 0x61d675dd4715657947a597759da66b99f1115a6489fe24b12976b50e8aba90ac1098d8cc94754eb393f2623ed2e8ed50bf95b6bd15290cd8aeaf33d36ad957471ab55a973f888419a6a58d655abc2bd6b5594669a96bf33e862fcd7292d34465f2729227e94a8f49929495a5612457f51e8628f496a93f49d6b514a3d0cd790a5f15) (br 105 (k 8 18 0x49d4546d2113193a43114744b9ae4fc9707b8db5c87a586729c87306aa21c9755cd799cec53adeada666b898b54a33042ba3e3251d538ef1b455575f04c536c92450e2cc895855b5a4c14c6364a4878a8c12b6b4d266623a5fa1cc62ab2725298c5421e933310e31da4f72f121aca8a98a3a538ee46d1529298a23273e97715c6729c88a624c5113ec9c6e12f4a51135537274747720888a5c6729c4453727258938ee9b2a829298cbd2944537271dcbe4449da6cd2236a2a2aa725c50e522ee5f27398b0a229da6a41d5446d334ed6a5fc748da4293a4a6092ec943b3c33d563597614e3d976c1a59496155133c6acc66717) (br 100 (k 8 14 0x13b3de6cb0b032f4745a56660b546ad2cba8adcbd3bc0a8a19e5dcbd173365dd1ed24ee97491aa92a8a4ee973115e33caf4d9433548babc975589955d4330576286b5aacbba5c9c4be7e4ff0abbab62859e1cca95bebe496fa26a9dd56e6285915c6d254ccf176b74bcc0a8ab7d7e620b74f663532ae98cee971b039aadaa565459290e2cab7264ad2636155ca2b045590ed59d88b25ed627ad594825d6e27ab7598df3b14e5f9ae5b8e65492e9323aab23acf157a5a7e2dcb333e67474a6bf21) (k 8 19 0x14550d3b4d45dcfc9f9769ad456f30488a5e9aa7aa4aa327162a8ac3330b09632facc5416b6ad1cbd599ae2669b35cad2a658aed6e8b8bb51cd55dcabd4cd75ac244559a9355c952a1ada4d6b2b08adb5cbb988abced5f5ae231b0d5306628fa4e1835749456966d550e522b31b50e6b1515a2bd762dd296bc85574b0b3928419eec2bfad6ab94645d828888b4fd6e4fd27258b24fd152aca35694754d17b194707b90aaf3b0b1b064f175d9474ed515c56128eabca42ed569789b2acb1aed9e2232f4b95950d534be7f2716194a665665f15aa8b59774716ba395633d764bc9c93d145da8e6aa674b2f6a5cfd1d142b8ac2a5c56d225e9b5ec51e62a8ced4b1266794655899a7eb71669faaccfa38abced432ad8b5ae3ab1c8452d8ba3aa65866a97c56bebf))))
(br 141
(br 92
(k 8 16 0x222989e44d52260aa298da49daa755051a9c3960e22b8ad24eea2ac89f1029da2f534bc59b5696b508baad5f15ebaabf531565dd0e968d22a54539aa931476d20e51552d3d4bc56a556a22a39aac931565dd0d333c89b22a4c4e6ab0b155a4c2b55665d0d3346cdc5666e1dd4fa585da3a9b98a849e8b1a69995a96952ca90b1d0d5453ad43ba86a22e2ab284b535d1d98c8ca892f4f46d938919d915989ae33d761629327256b543a92a8a9aaa9558534eb552c5154d4d51752f46d3d9622b5aaab2889f2b49132cd71223553e568a96baacb631ccf35c67aec1533b35eea36abeab378cf24ecb15e659cc7b1ae8b15e93272939528aaac9d99ebb4692329aaab1a9cc44a7a77511aa88cc56a5349f27655aec28a454319)
(br 107
(br 145 (k 8 17 0x162852d448963551712c696a9cd54d0faa2a3a13655ac46396a67a8c95938d32ad672572632cb333c59af5192af0231cb52f4cf5493d28ce627e9ae0697511272444ae4d4ba8da46b5696345495b81aaa9a2441950a8ce047352ea36134a31c9532ccf27e97af7022d4bd33d5234ca317b2f398b128d2f93c4432ccf31d814bd934293d28c8bb36b14be4e4bca33993d494a9aef851325794665e6e973112a2accf2d50a604e625545a59814fd5321) (br 105 (k 8 16 0xbd09d214915892ab312a47aec9fa6259b248d1312253f9da9a3a8b329d9226cbb0aeb318d335ecbc5196a32475598b34cd7a538b12d44eb2c4d95288acca79da1c20d7a449661d4da5485996a54d347526693af65e43a7c13f4c6a73526259c754dac842ac48d4442b8db532d29bc74a254ca34755227251565a14748ea9ac2d4ca9bb89088d26d6243944d5a6253977592a676ab0b153d61174671c5592665dab4a34456613eb32c4bb234f6156bd1564faccc9449452c34b296b4d662a2f4c94de6317) (k 8 20 0x1473f2224eea2cf12a4394621e5eb34545586ac8b10ca747e769a95b29c8b8baa6ab5995316b174bce62dd5327ca990e4fa2eab51865d4ca33c86396a5d96eab1575313f2cd3155cec55c5d062ac9da5f3146d2c2ec9b2ace619f634685ba3b8318c6f21c9f58d172633b418b5ddd1d4bc9f19e9da2eab20d6699cdc42a2a54ccf27cb6a632f5a8b731ccf19ebb15ea346898d35110b35b8f73b0b11d4b52a56f531969f4185897a2455a2770a510cf9da9aa955c6420d6e4393e4bc5318c6f20cf62e63d9cc6354d9e2c228d647d2451d4c521139132619d93d54e5e679ecb0a4258ab44bc872c52254add662964767254acc3d9165491e5b95e8323a7345c464e753558246728ca42b32a697cfc9ba333126290b3d96c9)))
(br 142
(k 8 17 0xb34d95ec732ccf2ecc88cf564d55956d90ae2b48bb32cd598a845695e6397608726d624ee44215255895b7d10e51a42a15a5665a49d8ce8baccc73d8d529e9eac6622a454accbb242a12d25093a46a1d9ed314f9b96644893b2c67a624c4e24c542d3439312cc8957ad427256da7025153549445508b357d622b3391aa92a736925e58a733798854a72552be9c994b527ad590b2454d2f16b115984ee2381665699f8a7936a116a55c459e33ea3551aa5a8cb2d6aa556cab4854962c72d4cf32e8a2cccf02bd5669cf4b593abecb065c9d6254b1c938a963a8c16b276594e2a58f67a89815c5632d6b8d3c42952c0d1464ca9a2d9454b26578e6b7d46421625ab268519267dbcbbb0e9b9ce6323)
(br 87
(br 145 (k 7 15 0xaa9712d69f3d1559da7e99ac29b856d2e6a4ee9b1907352ca5ceeaa1cee35116563592bfae24fc846394e8ba6e555254854d5467763162a59524fd3790aa34529a3036316b7127ad6b22a5d5545a88b3981a5d454d5162327156498ce6a8ab658ab4648d284791824cdc5226b58158d3e52d271cd9331) (k 8 14 0x5da9f43232934444c556a7847aad26324a3555115b959544649614653e5bcc66b5f11259844966671dc44983274f85729c33a7cf613644ae64fe32a7c9c5db2eab9dd562b2a7b25195bd4c4996e34cbb2649398e9baac4c91e2445d53a1c9fadcda31c9ba4c9ba96b721e625345b52c3390ed32aca5cc4f61ecab0f656b4c2b5a73f44826ca15b99643b24b528620ca16aaad8231ca719269aee53a6e88a1c4848764a6e5aa4d673b16312abb558b3272a8ab34b5a83dce4ad2eda621d3d2c55906acf6d2aca6e58cc59317))
(br 147
(br 72 (k 7 14 0x4f54e4da5e50946c12a41aa9b60ac455ab4d095a4ab1641af44a8c14fd315a58f69856aad42aa9316493b8ca6ebb146499a69baaa8884a937511465f1d6464e4c92333f24c26ea28cc8e764653b97b1c265264ed0e8b91e1fc8f5583faad154f9425188baac9f28ca16088ba0c9956976cb) (br 62 (k 6 12 0x2bb1636906d31235894256b2c6591154d9e1ec892b2cf9d8d08dad3284c5b265e2a23c932ad27c83326464ec6991a509929bb3c64c8f5e31ccbbd8ee9b) (br 57 (k 5 10 0x855a9825e8791ac774db4c67aaca31425198256b2c4a8d6518eebb) (k 8 17 0xbb25f39264a1865a7d3919ebb324da27d3919cbb327422acc94c907590d333d3e31ad333ccb649379c89333d375dcc464a725db6e59d4b4bca3c58d332cbb41d1455a5e4788313e97a7641a3ca1698a9284a32b59e34d6d455961929cb5e3bb4c6dc9f1b4ad69aaca324648e7697b1caca7a51b3c4f99e9d8eebb4d90429ca16999e4bd3d5659634c49d4c88946cf06d69cbc67912515833b145a8a3298c8d364b15653883192a7255a6659234ed532ec67aa69dd64639a66aab2549774b0c1569769ccf488a6260cbca34d95423c8326d6a5895a48d1727cad658d3608c1518a3060a1cb128f4236b4d56182d316a56a8c51a6d9e26c34c6355ac76b28c98c8c55946cf6389328c7720d765f0c12d5964f94e6788331d46324c5ce49da0c58875162c927f42554c94e4cfc5959369063ba6da669))))
(br 152 (br 67 (k 6 10 0x166659569f26e4ec9dcbda655ce4b4b1a48cb358d8da594d4be72c918d6054530aa29ab4b456e231ec634d37235199c8d512d3d2359291) (br 62 (k 6 10 0x13b9c9764ed2f48b4ca79129e9372969bcec5368a3a92a6acbd36c92c664923190b3488ea4f99323) (br 57 (k 6 14 0x5a54b5b8ce53a6ec91938d20ca5a6e1278d97aec9b8ce53d8c5ba6f390a2aca6ab2523234d39792f3c92a2ec7923eb221495355459e94691) (br 52 (k 5 8 0x2748ca45a6468635ace44696b6313625e9da6e722de96c9) (br 47 (k 6 9 0xa5a2eab176d316250c64b4a7a46b252313b1a72f9c88b4f93752c8334d7631ec62ed395345d96ea5cbd92326469b) (k 8 17 0x12f48d1722e88a474f0da2ed0a4e86154d11c693d356a29ccec48d1934c4a96297e35221dc6729cb74f85091ab196699cdc8352cd35d98d28ac6ac74b19ebb648ab33c88d4c52d6a5159269cbc5aa4b3b9ca6c57cb7bb8d34de2e979713264645cb74bf16634bb325399d855a9c8f22ebb2cccbb185b9a6911624aa7c41a6e69aec63563a58cf5db24325376a8ce49515acadf394d8dc64a725d8bb32cc7b18b32869e48ca1324bb545399d854d11c6aec5d96e3b98e9bce433e6e26ebb338ab63d8d36410c91ed2a448c12dd4247923145153059627c9ba96bb1a699a6f3918e67d8c4ee72a5976c9193234d92c6991a9b8b391a32255921aaab2345e9671934cb527c609665bce469a32bb18da5a725db253655)))))) (k 7 14 0xc0d55390ae4dcd33398e4f50e4dca15bacc4398e5594e5b864a32c719d667b232b1a6e1aa97a7aa9b249159a244395161539242d5559425a99549443b54a5acf6f296afc8592485519bb04af83caaac729c872eda6192c71e48d2dee6509393255627b5515b7118e5bb2490ce4bb8c8b7ab4c905723486bb9bb3c33d635696348977594b126e58b02a5d1458a46e252d5f153674deaa14e7b234b13559323)))))))
(br 145
(br 138 (k 7 13 0x28eaa9ec9f2874b56cab136466c6aa971242c12a92f3992134894b2c9b2aad33e8992b455b0456b54a5dfd5f270d5155a1c9e52911475fe925269ebc891b48aac9e52b92feb8a8ea4ad216325584a1c855e162ad58d7248d14589715a4b4a33612452928a4a96b216594d4845ab2e5e4a64ad7) (br 147 (br 101 (br 151 (k 5 10 0x111aab4aa2a6a3072a8726248a64b1af2b4a3251e634d0ad10eb5304ca6bcc16649ecf) (br 166 (k 6 11 0x254854d4750aa42b55452feb8aaa6b93c27972438672bc7d21cb92ab4e51c879f96716d4b6b9ec2ab4e5189aac4b56b8b4b5cfa56d6f5790ed3) (k 8 19 0x3028e973551d5312d4b18d3664aa554c9a2963988caa8b5558cc93488890a56b4ccaa33c56663a554c7324c12b4889631d3e8a326288a32b12d5ae1ed7226294cf44f53fa8a2298d9ccba674b48dac12b11c8a4223a912667b9ee9c9ea9626a5ad46ce4764223ab588e745aa7e59e6a554b59ea8a516625563294a42145aaa634b59d2188e4c9ba5252da7aaa622aab1b329b2229893158a44b9b5b5459c6b9733d646a2ccad28c9375153f909212a76788e249899994999908a2d2d2159d3b88a937f0bfd7a22908f66985b52c28a6590b3e10a65b3a969ea8c559825f8ce7b34d0e0431b4c65590e4f5733df144f242b3a97af2b6b7b4d5e4a51d51415b51476cf1127b314893d2fd7343))) (k 8 17 0x29d432bc9110e5fc4456cbc57922d514e6393e5f95ac119e29a484a19794788a865b18e3b18e6092eb615e6bd6ef612ec715a60942d32d6bf35cf6286af0a6ada86c70f65395ebf35e96a30c735cbf3d8c72fcd7a5a0c50c6b446b633c6798e25d6d462fc6b95ed31437b3d85fc454d122d59da4c3ea8aca9635543d93e67dadaa4282c55b4d51851d358223a3b9236b17e3f19c7b69c5369eadaaa33d555ed4b56e8a5555b948d798a8e22232c716b1ee3a60afcd71214c72a888bd21e961d4bdb5922d397a6cca9722e4aaa6cc0aaa8ea625c94631cb948dadaa17e4c5454d95e2b5734d608c115b15c7f51d5ac734c56a8c6a92aaf23a9895594a44475aa389825699eb9a188d354b90c1214b5254d5c1ac45ad7b9fa6e476869dd9c639365c89b57d2c2d74559495639aa679832107f438873991d5c94657afe22ab)) (br 159 (k 6 10 0x579a73b16165a925468abda76d753c6a93d35525a8c744b90a548a4e050eb789d9976f25ca914d5fe774b578d3156a31294bb2c65b2654cbc97d2daf21) (br 153 (k 8 16 0x35cb917ea594731cf62bcbf33d1d35d47252b632662b185792fa75ad7f9d8a35ad258e83dacd7248b54ad8b2d1d713249198ac629292aa24babe8a69d6b5fc919d972c1149485ae2c485355218ecbc9da8a2c51d2b4bf52c6ba3a5f95b7f1ec8ea8e4a4ec914c492a6f1d6a8add3d212431d5165e192b1b4e519233160b4cb29aa5f96a58863ac45198e6055d5896b636b85fcf643a9a92ced5e4ed724bc34cb56b92f51a28145b5ac4996ba14952d7652d4bfb55471ae9ba8f4d2c66ba8f2598898a4259d5da8daca8c9490cbe3acb) (k 7 15 0xab34d3750d4b15a64996a1a6f4526e0f3115368ac0d8ca1a9abfac625d964db26bd8af28e64b2e962c6c714560696b1abd5615a3d9969b1aaa1a227521da73b18e4b897d1d4625e65b2571698cb13ed6a8ed550d5f310c7324cf2ac34d0ecbc38d315269cbd114d91132d5e15d65a9f6b2cea7a6f114bec625ed32bef65ac2b6c72d4cf51d0d11b7c74afa8e949814a69a2529bb4e2258d7b52e5ed7)))))
(br 105
(br 139 (k 8 15 0x1912fe4a5a90f310b159d7357cec35465a765dabe6333057acc7b5a531a999e2c52f4c4cf9d8a8da4aba869ccc4cf99c745ab2a929319d851acc8909565cc666d72d22bd1d99a869ba77450cb2b5aea28a28cb494a34bdaeb32dab1ab2a292e88da46bd367260d2c4ecab6099e286edb2d83286c1aeca1dad8b58cc58854f52f4d6d733b49834bd3b58d338c89990e9735c6bd3448ac6c1a5c9c58cbb2b55e2d5611252ec79a5ac4814c5af15) (br 143 (k 7 17 0xdedf94ea1c9c9091d35cb31366baaf1e2cf391ae9bc86ee23abb94b6b9ec7e27e608fc90ddc9616626c691f5829fa66b124e79156419af212b83dabc9ec74c62ee24a88a6e4e7b12152d273db5c9ec74df3b2766baa68ea2b5f0a692e4498327456a64ce3a9f29659ca737a665354b58d212975b4546354d3314599aa69f6b89dce5228ecbc4bc8f9da3acf) (br 153 (k 8 19 0x1574e45fb06556974d2973547459c8948672ab8aba6c9152d8252e9b3b16b4ed0e5d9211aabf2528ea8c9aa9a9df24a6ebd36cf041486b6a68a5a7d6317e65ce465b24aaa7229ab4a53552b5634e72a9b9382b5634e72b2725c0ea94d54909633993a1cbe12960a43272a95b53453672a5a32b4a5327348a4a7290c9c243275ed374f3e89c95522633274fd222d267a9b2745561a2894b22a11f48cb22914e4b12ca9fc863a276a7e5420e056d514659468127e91232b111259a2a9fc85af2f) (br 147 (br 103 (k 6 12 0xbb4ec2fcf6ad8a912c7b9da1cab1424e582b8a624bc874f4bf2552112b7d46676255535588ecbca325e9e8a74392a4951990cec869b) (br 157 (k 7 17 0x12257a4cab12621ade872f46f2733526a8893960d3d4be3a4852fa495e595491496ab0ab29ee324446a9eefa59d9f5653d3432f4d6aa3551136a6f5b1114deb689222a8ace9e9852d444b563235c879b9114e6ab4d29aa8b0a2725162292a1c9135cafb99114e5251aac2c66fa4449c9798895b2f564bf546aa354cba5cfc554f655955438b14bd3d488bb60cc72fca72ac87a5a6ec1) (k 8 15 0x2bf4e27197770bf23d365d9969f0da8a9823f29a5f8bdacb064b52c2f562a595c3597665a966311e5194d1aeb65da966f17a2f571535623592a5197ea59ec6b8a6a529b24453a1f421475b1acbbdb852e52a6e84cb977b72b8948bd4a696c1ae69b2d2a5d6c64a1e924a63a56cd0a451da1cbc29d3e6495a5d856c4535489ae15c889b58b2ab4d476861af4b15a6bac49528c732961bc8f208b1564da2ba4447946a7abc9f92e51c76a6ab))) (k 7 18 0x11903dd55672cccf4c4baa93192af5b4dcec2aab3ced369ed144c54d9dab6a5b5ca5aae6bca42d467b256311a3d8de49ab44999ebb9d8afcee8a11e51a534d4c45aac688aaea5d6daf2150cbaada5aaca98953354b54d67233d69a2a871d05aae73b4d4b995b218e85ace54b0f7536bcfc9c97627cbd6ba8715)))))
(br 101 (br 139 (k 7 14 0xa893125d5b439314dd2226f315789ac6458cc5375c898c65af330cf4c55b99adeaba6f3b06ba3b3355d92272a8a63339ba774529a5dd4d9c858a5ea98f6bb966a6ce68aac85a956b31ed5b6bd2c28e5d96a64b0464976cda5e961633312f4b8cc9c28eb8ac3452b2a49832735e9715) (br 147 (k 8 18 0xb15a53d252988abace97d2458ce551aaafc4bd6b64a8f732aab51915fa429e89d58e5f192a73713f5f9594bd3d29a9cab2a8afc9fc66c62c52f61457afc97c66a646467b26c2a9a8cafe664bd294f5715644cd82a38a15c5115459e9fafc5675eb6ad425cafada7e67c66e62d6cf54c54d9f5749443aa6c15366f3b2b297a7a1b53327e8aa1c4459f1d276af5f85cf5ee2ada874749164849d4c60cec2fd724544f43ace90b3e6f4318e5aec6399469994763c88a9b6302897eb1565653568ec7dcd435594750d9b3d8a325c5fa66304bf51d1d3e51d6327d43bb8419467f47c3698347097454c12994641a7c1cc835595c4893e632d688a4aa69eea65ad5318c5fa327b9794758c88aaf532c74d0f6a9cfc609539f98d2f073b196b1cd1f5349741a1ca6cce774b) (k 7 16 0xd751429b4b3255f464cfb1b273b0b1cecb316ad7a5a6e35e3225ccf56d37211aea2a8c9caae6386497e324bfb1ce67e1ae5cacca31af21a5cbc55d6735e77532768ea5f430d751553a582c69b2469731514d797c54a9a8a52c67c6676163198e864a32a59233b0b9646321271948a7258a431d1622dcb16496ad797a6333))) (k 8 18 0x4b9425aced4513958a4b1d1454ed379e8b935d625f8d7a5c5c5d4c1648c96bac63269ea28912c5218e9722431d514b950890c74b935d6a31c50a7258a431d5fcbc93a6a98a3a304939263390a9b474af5f84a583274759227ea685acfca5dd459eb7639ccbcb78c8b70b32b65f19908b1ae69b35c60c9e6e2e4938ce42a625ca3a57afc26c912bd4b93b242c4bd12e8f33c9f1ec6ba165e474d75bc6460a4a8ecde6625f392dc579ae93d2d3719223a679726bcbd311aeb78c8c19bcce2ebb0cf93a2e4754f4c4b914b8ba5e5aaee67431762c690cbcb71398ea62a791d35e5eb38c84865f1d49cb92bd7ea319ea5a864dd3d2fcc929aa9aaf4b4664e46642ab)))))))))
  ⟩

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1.H3 := by
  intro c hsym hp1 hp2 h110 h127 hr hb hF
  have hs : Sym 109 238 c := by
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
    refine use ([(108,true),(129,false),(110,false),(127,false)] ++ [(115,false),(117,true)]) hs closedAll.1 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [hp1, hp2, h110, h127]
    · exact hFq q hq
  ·
    refine use ([(108,true),(129,false),(110,false),(127,false)] ++ [(115,false),(117,false),(118,true),(116,false),(112,false),(114,false),(111,false),(133,true)]) hs closedAll.2.1 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [hp1, hp2, h110, h127]
    · exact hFq q hq
  ·
    refine use ([(108,true),(129,false),(110,false),(127,false)] ++ [(115,false),(117,false),(118,true),(116,false),(112,false),(114,false),(111,false),(133,false)]) hs closedAll.2.2 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [hp1, hp2, h110, h127]
    · exact hFq q hq

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1.H3 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3.result
