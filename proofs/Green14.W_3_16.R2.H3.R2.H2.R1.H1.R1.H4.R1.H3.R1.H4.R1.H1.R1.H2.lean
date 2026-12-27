import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1
import Mathlib

/- Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H4.R1.H3.R1.H4.R1.H1.R1.H2` (p = 108).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2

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
    ClosedState 109 238 (0x8000101000000000000000000000000000, 0x2806c6000000000000000000000000000) ∧
    ClosedState 109 238 (0x41000000000000000000000000000, 0x280784000000000000000000000000000) ∧
    ClosedState 109 238 (0x11000000000000000000000000000, 0x42807ee000000000000000000000000000) :=
  ⟨
(br 139
(br 101
(br 142 (br 106 (k 6 11 0x698a742d563a9314b55db5b1e5d14d506629ba7a8cb1e6f21699ab6a7885a66af8ca6e1737d9ea04465025491628527479563b8a134cab538a134d3e2ad2ea5) (k 8 17 0x484cb650a9588a920682989a3251523296e6984b95eb7154d332e50d3f859265a6b699aa556284aea671942c9eb4d2794868a7acf9cc9f1524f9a77716eb6a16549a74f9b88596e459529727c54a3d255ca94274491ccab528ab4792e5c98e85025f5b42d3340952ab12e4594e4f931e391f290a7a788f39cdc4f9165491eb95285393ea5428ea8d1664f57252653151494f42dd0b4b91e4fe2d56454939527524f252158e455255c95b65c934cd0b49e520e624b5b24e9eb712e4fc2d439bb34294b32e5224e91634c5ecce458b669d3cab14a5c9565f49d3e2a4992ccab638a5234ab49d4e1164e9574f49d6e2742e9029f06f4a4814fa358f2dc9898255a955ec5)) (br 132 (k 5 11 0x13d4b42dcab2667aae94ac50a5cbd27504a8a67312d691d0d37a692db2abad5) (br 102 (k 7 14 0x9ecdc27f4f9ec8d2729e50462db4409a2b7565279eca49ea9f390a52167b3135462a6e18b314de226acb42ac771a244a7e9727ca7ae644abd5208b4129e3995e691265792e9f5b937294a0a64b94a4d5859414b4529e4b562911264a5262d593c945255e9fa5a9392d14b4d98c844c52756d4950ee632862a4f3124f4950e9e4c52556549c291244559264a53567b15) (k 8 18 0x222c53544aa4a4e860e9eada169f25aab62899cf5434645464a4965a2ce3294d3daaaf1299ea228a8859a7295f64a25f29232aeb54b50b59ea3321252a68d39e982a1c551116fa6afa88c964ea5088a964a5a84f92f2527aa1c85aa143a6a9e9ec9d29252d0962c4d262ab915d4a565beb22594b95b46db485753f49efab4912a0c942891ab0c84a8a7293c65aa0a23b9123ca83256286ac6424cb794d74311b4d1485119e92929ebaad2b2ab69f94f9ca86354db7d674b290b2ce9e9990b9fa935d129b987746afa4488db0ad36d090df5956a8a588cf62a0a756c9ca2b474cd5e39a4e91b565b3122ab287d2528894f98a96ba24a9ba95394a53144452a7288da69a49d314a5119e893973694e8b95a8b52765b59))))
(br 105 (k 7 15 0x2d64598b22d0b18b22d3d5296ab79ba0c286a7a665f8e85ca3b4314c8311da7dcc98a2a52a3a5c5724c527b99ac989126094a5ccdd67b58a548c6296f312e498a4f730278ea1253d8b58ee68b59c8e8ef3623a20af254d0c830a51e529a7dcc5ca1367bd88ac74409826896a4aa950911a6a90a2b51631502b929a4498337092d3d592057367558a78c55953760c752d59e36a7) (br 99 (k 8 17 0x9322c6b11dc1a6635dac57a12ab24f4b05f8e8e643ab246e125ccdc43811b1ea1c77162371dbb8bdac972315438482f57d6c47547424b9b195e1727b1e4499aca11cc8b2ae9e2a527c594f424b949efe0f63c8d6509174fb98d11e48e97284a2c6aa2a6b2ae8653c73424b99ba9c57856d265b1266b1131b24e1e54b8c8b9548ada37471bc811ac934451a7b22e9e20c931cc871168dc24cd2e66e8f1630ad26589aa2e515254ad35412d266ab34afa594f14f49d266ab3425526af2d8d521cb124cf62dc6b65c2f5bca752d163549108124c872b4956296e54b346299b0955819a79499323350955b145c9658eaa636b3) (br 87 (k 8 17 0x152ab54c732e45e8da2950245a3c2e686b99dcc99512a6c656d615248ec645cd0c8c85ead9274f129669535e9825c9ec4a5612e4974994f07d8b59d4e4668e0b1292e71601aa62b0a39027b4792a4988f5e93e4c8ee9654c336b6d558529126378ca4c50949d06cdb14c12d86a90e52a9c5e9fc934589ca529791325585194c42e56154cee2e5612fd0cc991fa365c92925a1e2c2a51649515a5d3c479692e696a9d6e161314fee6152496069eb3c952d05063aa7d2d39334b562cf636b3) (br 85 (k 8 14 0x50d4a39c750924492982b908d5c903150b1b071618253c74cda18cd2447651c9312552a9ca608762972449dcd7370d11ce3a5e9735b0510fe5496a45a9448a269e25b6304322d4a44d3e6e1dca943a3c2e5093990eada0c224ad2a58a31559429aa26240a22c5262bd23a54b4454a2ab75291d2146125d5d21d4d3544bcb6120a525e3a9695ad14552224c1b8962f96c4314ba7aeeb19527f13a19c9314c4b4891e14a549222324c3712cb6b72864556e85952970774dd4321cfe85a7d9a0774790e4fb1543154a914a5eadc5aa16b096e54a5c11f4f4e4d58e8975ea2d72b3) (k 8 16 0x989128f17253d1e8b085cdc8bc5b46334d1359cc5c8cd2e4e75b1654b5252d4e642d0e8324a50839c7427a7321d72b0cc50949d07431635b894b3509244b94b8949ab272443717c16e4b6684b5c92297a580dd3e478cd2452f632e650f2eb3c9c5089d4f8ee52d093785e93ecd2949147d3c56c5fb184ea7c7723e9f9b2d88f1dc6a82e479fc8719cb93d8431fca789325adc8725d1613f66a1248972972dc315024e972244b94789d2f47f335155b8bbb349117cd5a1d274b90ddb0a125e3a4dd5b6689d2248f25e4a8ae4c2dc8f4269e2fa4e19b7749d2f4b262aca12488be0c279454835b8b94252e8b858bd18a5490f1d152cd3552d1163fcf636b31261ce9615a871cc8aa3439a0cb54585f21c54c6c4b1ec2964e2f9234b0873c96a305068b0d65c91648a5d66a7))))))
(br 144
(br 106
(br 146 (k 7 14 0x15d4c551595412caa88a147e9aa08a1a6f0911fa6aee8ac9c9bcc4a0c4f2e4bd4d29b85d49dca394357d0b34e12595515fcb96554d9892f54d5f1534e56653a86b7d55895464e89dcc34b023e8b51a1a6aca95848b1aef4d52a2719057abeb7d354193aa73d) (br 132 (k 8 15 0x33cc724e85b34559725aa345f56b51d2333682d68d2ad2b64eefeb993b49d4165891acccba18ad14b190d2b8d5451236622ec5d98e67a836f51c34e5ea3a835b83d349ba8651d535053ba6dd42cccb8caaa4bd414fd5f34e0e89d94506865f66220f4142d31aad7418d795556150455a1943388c7468b096ba1a774d51d7959489a8f558c88394e56aeccb2d5a72d286b9ace20f435ccd3ad943bca1649e6f1d) (br 90 (k 6 15 0xa92350b0a7a19962d6a58ca3e9bcec29665972aecf452c65074dd665d9a6454cd5497b27127465665d9525ea5b13) (br 160 (k 6 12 0xab271f449e7aaaae48c972968fb1307d2e686b399694869abf07ad891aa47f57d29898879b97d48e7b1d286ada6e8f893a3e6fc294349e7acd) (br 83 (k 8 19 0x7d674ad17558662c0931b191f9dd3565263552731d23b2d2869ba765366289931aa87d1dcaa8fead8e9319e9314765b5d131a6acaaaa3a9691d4c4b18f44394a5ca3489a3aa14b6bbcd0cb2ee4e555858e852d351d9892d2867608b57b6643d352323e65a6e8ac9d6344c50ceca6aaa50c752db5efc93ac6576629d9319ea5a4c5394f63bb125e8ea262ee4e286762ae8fd351548c2bcd35d93a65a2b2758d131433b1293b95a83c7457a3b2db5e8c89a3a5c93b475429e8af21cb9be8a923c45662b1a3e456267718f074f51a4ed134f65a2bcbb15ebd8ce5432c8b57aba8a9374a62615ecb938a6c6676262af21e5a32e3b8722a96a265c92f4b53b4e4aacf63b79) (k 7 14 0x12acb334bb2b45f54756976c7176bd0bb5290e2cccb5793742d314f57221d379da26137aea4696a769fa729ec7483a7e91c4ef28b2ba9d8ad6966260432d5b4ded73144eaa3365a554a5a7698d763a4c67a44d1f16689a3f732caa8c1c93a52979555955d98a77614f72a4c55d24e89d5466cb465c770e2169db349ba7ab5a471d2f6a1c4ef299))))))
(br 142 (br 138 (k 6 11 0x2ac89855b1cbb4cdac2ad314a5335d29c2873b2872f0215ccc6ba226adadcbb32c34cb732c964f8fea7266d6a52aa4fd2f4ed3d596f2cd) (br 82 (k 7 17 0x2dccb1025997a54d6f1a72942d1626f7534cdf5d0bb2e4bdae9f434caf21694d55655d531aea645c9525e8cb60d6f42d165952916f6f538bb1dccb334a92f5336b0a59163b9573723cadc1c9b29d135b8ab658ab46c46a7582144652ad7a46c5b94eab1569d28566d10ab6593b42d3fad865ab73daa93d4fe0e62d530ba4e956194ab59dbe863133d56e6f09) (br 102 (k 7 12 0x83a93092b69e99660d2957e269ba8633cb72345ba4ec708d3aa7e12426ba2a4ab2b4638da32c8d2ad525e954854c8ab2ecb332c26cab5bad691955a35513716eafb46aa556d68588a2dcbd42cca42865aea1365) (k 8 19 0x9d13aafb1ca95ac43b4431c8b24d5a549f410ead689968d4246097250d3744d5b4a54d4c443d955a31cd32a4c12e4bb3e8639366999ead2aca9304b9469d41553a369a26089d5c887098912b7152c72ccaa26c4aad0553293a354c86527c991c8991b465228d1154a252c734089bab413ed14248b56a1c569cd1319e5d9a69b0a956ae684ae4ea31cd333c9b2bcc132c6396e6897222cd16599444c9b56956549825c9d51b551565496610b45b3cb35c98e11184acd5a8502ecab46e82ae932654d885a7b53664ab46d5e27b415ad7210744d3741089a6e826f1367318e7d0fad129b093a89b14e5598eb9424859367d42868c4cb329d554c53d41c08932982b73e87d54cdecabd)))) (br 138 (k 6 11 0x1134ed312ac5298e558391d4695c8b5a9452a775d22d25408b566d34992c6336c4aa663d0e4e2dab954cc72a663cf67711196838cb9d9492d4b5d559a19a5aadc9da736d30eb595da5c9e2729) (br 146 (k 8 18 0x17727acf0f6a488c96f3d5754949ea6b5abe4dd6d97a1709050f4228c2e8e2665f311395dd5b2733fa9c4cb39969b8cb4c854d0b2dd7a4cacc97932a732e1231d3742d1b9893f4c553266276509d2ac791677d848fa24eb1d4cab5798e49c54e4e9d19e659776f2ad4a3422949540df5a5554a15c96f24f532acb95a89ed4c9d2acb931d9a1721d53a28df4cd31e634d0ad9534d8be34c4c2cd3f89abc7d24e9eae57a27a2d19e9f9154d26e65d8b46d3668a7abd1a25d30a9e9a26913dad99e9fa659b4116553682968ca5a8a9a6f414b6da32ca8cfca9b1663d0ca9ad7378494152d7329a63aa7434de4f11) (k 8 16 0x28a9542be9434c6ab0909fc7d6e65966aa8bb838b9a1ad465ab6b2b0a568c295b6f2d553a19858fd045354b2ed31aa9091a298a1232d559a234992629397284af45ea52ad42909655a519465531605515756584c6555222d10cb595112f6122f51168b354a2ed1b2accb2bcb31569ba362be765d879444891365996e218493793af56b3d16a658b5a1a329b94d44494a22a0a9b956958527a62e6f6516d94a9b5516d83a3e2236d6266f772869bced9a0cb41d375ac458909ba9b112656b7d13d88a33652869ea0f4112ac2a2244499aaab49b9494dd194a8ab275375a883c6410cf6cabd8483e95346e82b50bec7d5ba0a55552769fa465b6836516a4a8955559b298984de76a3d9457ecb751d555536632d)))))
(br 104
(br 130
(br 142 (k 7 16 0x10e849224dadcab2a44d93e54b3c26d6e40a46b116ec132c0ce9fca4c3ae283a7eadcdd6e29ca91495b9951b678972a5960ee4dd094a67eb7558ab15d329564f10ba587fae8f5271568daa56634d532ad1b12582a5052ca445cdd6e69996639767d1124dd254f54a2cc8dc8c205662456ea5a49bd69434d4a59d752d948439363eade82c51364f94e5589f5299e1595266e55a951326e7d26d6ebd) (k 8 15 0x29c8723ccb2ccb7069d753d4b57618e69d76768593d4946291b2d48843c1d233e97a143679675323c9eca537270b729ccb468fabe891add539e93d8891f1023991e4ee6f3d4445ad539bc964ea50c2d449b99c8bae8b73e8c9d751a166a9ced4319ea9cdcac8c5b4cfe5a5b5751345d6748d32a52ab35d2da2085b8f4fa48953accb69251d6b2dc5ee048dd64ac9a4a99562de528da6c4dd6e5e9f6822dc63d745898a5acb45baf64b130bd2965e2ee67adb2f4fe6e99a4619e6396665a872f4dd3311e63a6f279e816e6d2ad4a4298b5d0cb2dd5f528b52c50a62cf427c9712c5f26d664dd9e5baf64a27e63a6f25235334ed2748e2233cb33146998e2f4c55999f5313da9e1431ccfa9dec2cd6a628951f4c51e8a13144248d245999e63cfe5b09))
(br 142
(br 98 (k 8 18 0x19d271bd4a438f28f2f444a464dc8f0c14fe6ead91e89a0d4a295662952310b9baa694acd5ab7059ca47323d6e3fa6c4d90659a7c4188f4ec8b46d662886b2751b26cf246a9c4394e2cc0e75d63455458993fa943ca249ca96c15b93eab14e599162cd6e20d3e1828726260cdd4f0e666c4cb329d56c726e938ee3f98e539024397a5b98227a93aa6992f4f2264b72a4ca112ae95a54a1d0933556bb0288fa5d4466227c408d2388f256a1248a9d8247e461bd1148d3204710c7f9ba4ea1a3e4da7cab2deaea7293a9d4a22cbb31e0ed3) (br 146 (k 8 18 0x12e5893ecb14232b3c2a52743b1c33d36b3047cdc8749c9f2856624eb326d4e6989fcdd2925d961dc8729c9734d565645590247a6e526a615640d75530089c9948f0a854a2c3d4fd0914df40ee67d76fbcd6e42a6baa9a7f550ab4893f3f92ea1067aeb0aa1953195ba944f91e4398e5d9522a5321e4a08f2992a56e2cc4feaadcadd4acd1274dd66136b34b956538a52249fd4ca9abb6f4dd6e54d3746d9ebd) (br 82 (k 8 17 0x54c45cdd2911e5b46c24e834792753a7424e43a0d1e65102a106722d09398b320c94c4cca20e832864d44d0220ca74794b4eca49829fc2c20e9fa0cca4b865204a746aaa8b1523290250ace6eb70ee5391f1668f8ef3726c438e64da0c56d3f41865285664d087458e6a711647d5b6667ea9c4d6eab1160ff3754c5ea2ca925cca26e8fa26b727c9b29ca92122aab4bd4a4e6304609525897b1916260d5497166652353a29e36cf08326d3e5388327eada3e83cdc20d1f14e6e9493425a9c5391eab5b88d9573949d82d30a715bc7a924f88144e7eb79b89d2856614e9d6081ccce194a1ac8fab712e24b04b39484192239adc8f09d54a325ba5d56cb) (k 8 18 0x33216a52992c49f9a5092745b9968d0c7274a1106ad2a532558a215699224813488395255add1acd0b720cab4daf4216991e50e1a685a1cb34e8d21135b956292b74c95d1688a464a92ea46ad48a1212325d6ead3e825d668391e41a1c2ad0e6596622a76aa31ccf32c912a448d115558e6792325d555b84c497b2adeeaad4686955451204638fe4391e2ad6e8d6684e976cd4244c976479627d5e9942a8c8942bed65294c53a6949d5689c93a448b75491a5e994ad6689b424494a448c49c09b424936848cba510e2f8e64de644fd6e6597646d995690226ea9cfd1b549122dccb2ad1a27c8d2248184b3484a7e9d1565b8e667af6aa13a46b342d7414256556539a9af45652928294cfd855b889adef64fcdead15a6691a5e90288d9eea75))))
(br 150 (br 164 (k 5 11 0x195174a9a0b357d2d45651b66af4b118a31445234b51759b291252557a2fabd4091b09) (br 159 (k 5 13 0x504b116331cb297737505535dcbda874f5659a9dc442d4c58897a57eb3090a7ada46b159b29) (k 8 19 0x916393e66a54bd17b5517b25252a0b144f966b512956626489292f5414453b938b4af4b4c455984863a5c7b17a94acd9b530bd4aa4a6296a44d27244cd42511a9f04424cd4a97a4452f2f64a22cb35a9295058a2124252788a242f58a5aaccaca2697282c133ea7b724e89a1262a4a44d274c47d4257a54c88a8298aa72757d9bad1252d466d4ccf889272d4a9b36524c525588ab29ccf5ee8c232a8d4d7a17a5ac96b2494b513b5992e93d4e2216a62c4ca9b3462c9e53990b1a269399b535e899ac895494b51438499a93d4e2218a5ac9d13166a9b36538f09da9e84a4e66d4d7a494b521266a4f5388892d4e8244e53851093352a5eaaa49d135a9115f4c7929294c5416285ea4e84a228917a2f59a5aacc89a4e97304d333ea77b))) (br 102 (k 8 14 0x4e98f2346c5a93e599766398a294b348caccfd6e93ca53918a4697a52cc43ca7e8d888a529f2f4975982f53eb325d5612eab275374a5962aca0d2433ac63ca83531631e6a6a0cdca9cfcaea7f295b8636839509fa66825d5945593e5d96e59c452963c945b85ba956592a62a491a2b2b291e55c94b75ec245badeac8274b7565535a6ca94a6494a0423d6654d5d4fd6e32e52a516649d1e5baf64a5257d5c61355) (k 8 16 0x57653310b72ee63110a5ca6624c622a515d4e65327223090b72ee3246c7d988c514a4dacccf2de1293af40b136a2225e652fa97aac67ca511556622ae264de4f5d5284debaa0c9d095a832927464ac8f498a269399566699562ad8aa507f25d4a5890e4f9a6b54e8157595293a40859b029fad62262c267a0972ac9f29ccf2dd370913a67a6e5f0b78499e7313a9bc9c2f8e61369d46d9e5bc4cac94e98a269393e21298a3c812ad6e1bd534dd1b67a957b25)))))
(br 99
(br 164
(br 102 (k 7 15 0xb749d47a7a7b2513d92cb4102108738516fa0b2298acb4f4f64a84c74505098e9d42862a9ea4a41d3d2b4a18e93d496829922a4956e22a3689359a0456a458b291414c65a0fab8d34998a8994263a8d109a0ae2988c24a8e2bd) (k 8 17 0x41e3aa91c551153132664f507213711e88eae4a721c9117253c4d09ad9134f5094765e55a34172a1ccd1311a4cc9e2aa084567689a352794a62849132354d15289c1531968d350d2792a54a6840c74571669915eb711e9f34cab14e8da794f42515b081cd4e5d96e59a4c54966992acee102931029f14e8d2ac84a667a4151512230a624c56fa0b0a9ec74cac51755f4c55555924f299695d15475322c0a62608a24696291d542645d2cd232892260b14b4abaac962858e8ae94f1d2528d262b28ad957312863a9916ea79a693a6653ac62aad155594c58e8aaad36598862c265a20461172a957cb73148995e84dc4712c5518289523c156bfe5d4e25626479dca1dcc3d8be3b8ca55a274f4f64abd))
(br 159
(br 137 (k 7 14 0x8151c5563a51e0a475052c4bd92a2ab72da96a6253e2a92915497120d5495052dcbd37942bb33ef6a9282a79312de125064a496f230509494ba575394b525408bb91925a3a2ac527298a9e4c64a84d0c2f64a84a6351) (k 8 19 0x15b15c15a59c54bd88a5ea0a5228ed52f64a454fa50d3743cc49297a569072ce0a49494abea3a5f318a832ab4bdacae4224774f59659a0e2a54b2a95b34859956c523455b4cbe4dcb341c9611a5ba3d4313a2edaacb41cb3a7852f2edd95a9ecdd671974f2ceee15a83d8c9e95a59ddc5897b4f5c93323c9985e4a6b6cb2cc1eeb645c1d5e2649ecdd4f1768f15b2ac6b6296eb343c745b55f16da7a66aecf46aa5262c95964f525418ab24a3aaaab717655906c56cc94db66e4955f156c5598af9ecb32ee0e222991851553c9ca63251f686cd176388ad2f5254156e2d65f56b58eb6a3d744c92a4f956bb2228eb358a286aea0c8f41d1a2eea30905daa3315542dca957d51419775b8383593e5b9770734cb3a788953d973b))
(br 179
(br 102 (k 7 14 0x99a6f1d137a0d34a0a133d0a9315438ecc4a7a833914f41d378ea7b111765e84cb2d6b332b192b4b2635b2ad1b548a94c54d204bd444e24cd2f4f64e29a814c444a651162c9448c92acd07628cb2ee4f2914f1ec4fb2c89aad5e264cf15) (br 142 (k 8 16 0xbca7a99b55651d48545488ab4bd10782a2a56856a15111d515a1a3453ccb50d0746d7c30581244a087291cc511c2818cc41e48ac11269113255c446092288966e226f694e4c0a7341445024c441184814457a2665eab6b294bb5cc58117481506bac5122438fa32cab3395b5accb2ad5e32c409ec411547d21cab4e9334bd378daa441d4f50d2566d8b3da6eb5884cf55553c97c953765862c24a15dc9c5d82ed6cab0e4bbbe860922c5234459569d15ebd499a1042e858a3e91a5ee04c0df4ad8b65de3d02156af21e2319) (k 8 15 0x1092ba4455e4c4bd5c9292f64e84b140f6b599727564576aa9e98f51e3331579314892748d198994126293d355d84b541d48121e224c956535694cc4e86557cc4aea9a4ec242a53aaec4c4bea299c9d3d6a87d17d09176b5a972711ea791653c8f3da3655abc56d433d9168dae57b25059c95294cd2341e9e9b84796648a4a7b4dd6b15e9bb2c872ee4e4bd4127ab0a3737849395b4a946d274bd3742493a6e97d04c2a4e62ae6a7c96270512949492a5299abe9e1aab2d1ca3d652915f1121cb998882db494a628d28698d7498ab62605ba591165abcc12ee4f15)))
(br 184
(k 8 13 0xbec65594a44e8bd428856697d4a5595adaa41cb3244c14458ab2c74182c55d5658e8bec65394756b6ad345f5115663a949478ccf4476265f51183a7b0511d49d6b3360e24eaf8c92f49e27150a7a0f5533433511328fa5ed945990753c83ced02a08a998b163a1319497ac59e827aaf44ccdaaca44a5314ee0ea7c75aa2aa65c9d094754f25297a12a094b53e3b130bb32e4e88a5f3d82857d194a8a957daa32c5b2ad8aaf18a8cdd44c58aaf8c55ba328b15e43b4e2b5d)
(br 189
(br 174 (k 8 15 0x4f5554951917729e5e99a8f5b0bb23b5b9895b534f64762a51d3952d314f519598af151ada96b34ecbe4c515176a3accee2629ddf44ed5f98e85591569dd1d4f4f09da4e83cb93b23893a0efe2de9e25cab316aca8e93a76832f94b16c7b2ac21ccf3dad6a58b645a0cee12731454b2a8eacde4a953d0c8ea228a8a7accb9d34974564a1dc94a4f4f22b61988669aab325d314567a23485255158cb2c5454e566665bd2f53c5ca5f33458cf2dad61312855153e1c954bc20d2a97cce761e4a125d76a591d426b70716b56541a185dce541a98a1a123ca62a0aee4ea78b7a5f1d20f0520eb995aa7aeb159d9415469713) (k 7 14 0x62caf127b9a7a49d1d8cacc24a7bad95b1c5128a85896e93c9455c65662cd834ccee2777d119234f64fc9cc0cf43d9a65d9574724f595ad4f4f24e4ec8e2eefea79472eccf3b8bcc9d4f56cacced6b2ecab53d0c8e92550551be9272de97a4f7d378a742525c785da36a5a7697aa54349eb212ebb22d6eb5c4c4cd0659884a678f5657d444f653d7dad9194451da58bca9d6f53d094cd164254f2dad707))
(br 194
(k 8 15 0x57d6b11598a4a9ed2d474eca5a777323a8cd6c459563da9651eb69d915535962ac7b16d4b262b492e8ab2cee25d151ab832125cda54e354b11aa8b504a7222b2c2567430bb98a72455392aaadc7459ca6764ed5b2e57f5bccd998a1dad3b93919a5c1c98a824c456ca6764ee969392546515a3c4c24e8eacd154c59666c95284ab5d95f5651d51f1644498a53870b332c8798a27b322694a56764750541d3d45696494bec1d3dadd3c8c93b276a751eb629cb31a693c969e475294655149447682b7d2c4955d50632a8ce46454f94a7347176a5c9e26445154f53917655ab7252fa5ba231951d27a19130b2c752949d4e6791999cec94a675b52c99dae0f53)
(br 199
(k 8 15 0x4f55115e22e2655ac627b1949c4e5594f50254c76f2a71279ba8683dac49d519b95ba191d4653d69d655992f4f60e89c244252744ee61625ec4d278ca7b2515e23253c742590f09335279b8238d65bced6b22e0f3327a92a32454cd4f456995195868614f43b984ca9cee335094ec8ea1293a76cf56c4eaa23c91684a5c94acb3126267b1693a76a79b93b23a5c99a5d1439db160de9cadb36a5d9445a773959849e6e9da877322a8e994427028aa62a8a233d22282a2b6122b196588aa665e9635dd33979514a70e4aceca1aa69ba664a5514ce776b212244a18ed6c334b93c8cd50884c9d8b4baee0e5ccad20eb995a8ce448cac420f6d94a4a84a3381276aca5265a7250ecb310b782d86275d)
(br 204
(k 8 17 0xadd1ee69ea32b329a8aa3a92a7a6093d49d674f20a34d198ea76a88a8aed4b4ee4e475255c8c549d9b3712d475274ed06a791d4256b565474454e2b288ced5b2ad674312e8a90953c5ccce76426b64651da5ad70722a8e9279491d5e63284aa26455192c4c23b374f55b44e0aaa898c764a2c3272355f34d2a0faaca762be62416265ca551d8a88aa3aa8a524a55998a274f24a9492998a2773142a8c1ca3d84aca633d6a9114f45ca2622d0ebc9671555488a542e8a9acafaa3b555a0b3535151c653814244b52594a0aa6d448cd8435652afa9a4ed33454a98ecc58a11a54a32b11c49dab69ecc492a0a5cd44a1aea83a0b115e9816c484e453158498a7a5cd3d92c459b5d)
(br 209 (br 174 (k 8 19 0xd53150549519161ada7634a29f2e8ca875b54529be9375b55157d2750ed64956e5952988a7b312322d66f446625f24e898be5c95e0eecb29c5b9ad8b10943aaca394f3bb185632ea3b156d57c82add19c989894f6362d470af86214a74589118a4a99a9319ad52c576b30cd2f52a42a4a4953d6aa0a9714329eb62cd76458ad5853d9db3c9989325e4adf51118a82ade7611659cecd3cd8831cc9333cb64eed6252829cd634cc8319a57a9e5bad8628e28c96e7925ca15dc1c9891d27b7953465acd5e5e54dba9115351d152d5339274ec59cc51d263139691d5e5a715) (k 7 13 0x49515414b75ad1151c264ab6291a2cdaa6691b22cab5792d5bcd570543bf8d522d1b23a046a925be9275b543b58d349d43a391950d07888a3a232d45525e0a549b94f5ce4a1565dc75278c91d4151589a0ea926eb9ab6a78a3a23092bcb95388925d1e89a0ebd)) (br 214 (k 8 15 0x4f49d99b5b2b68a95b4564a4554d9e98215e5bc652759d3c69a322ec9754612545723156d66a4f3716e505153058a5f509494b751d418c905a8a4f130bea22aca9ccf4ce7653d4125e66cceb6b5c1c4953d466b65349d9562deb7312b645b165d94f151dc4f58a54a4e8cace9e5cc4754d56511a7888d3d2f3bcc5612233d23a84c65963351d464a98adb5d345f4ed6956c58541628c6a895293a32b32d6ada76cf1732ed3b4996eacad7319b833ca7c39335952a5665f3b0a19db0699aec8ea2b6b1418e9155c99b5b8392d25a84a8ea0a7297a4f054645b94f62a331d2632516d62676a3c56275d) (br 219 (k 8 18 0x8eb546a98b2d1aa66a671529e8cc9493abf052868ca2224e84b54cd929594462a5b5434657d4469a314d357e0a952b62ccbb6069e56ac22ee8660632475054562634caf5460ea910949caf2e54e24f434183dd3c974dd1e33cc18987b83af417ccb8ea2284a7a6697a1515065a98ca4992f459c2441d19a0883dac5497a932de631d4f58a17b1d09d2ce3aa8b14cd42891252cd2f42465ac54a858abf2d49d5129aa8cc489a9b294f44ed318395a2c5314ee9f1d6a8cf252ad88232dcc598bb32d5ba694b56e634f2233d18b199293756d610b749d66a6d3c97ab73d1519395e2dd274be265063b078293104c95637a4ccf2d94d51d2f2192f4593b4bd31c389da5e8b2af9eaf2528ca7a92dd4579564c51d21d1345865956adabca7c4c872d91321d7699cb453d2529c9dd35795797243b4e2b5d) (br 224 (k 8 18 0x1396a98b1d44505223154944b58a50539465aa9e9074f60a2329ed3c59a9c83cce2a4653d92a042231d62aca92a7a82a2a23a9ea05aa4559a568c496a2a92925334aca2ab4cb53d4091488a0a8aa4a41515494a3cf50259058c75aa82a2a9288ca531d4f51527b25409b45dd2e679124653d8398288af425cb3304cf969794662a0b959a2b4f92a544a97aba8d34642b6655699a5ed963a20f2914f4e54b98a8240b022f9671d628a0a8f094c44a5318393ba795b1d6a8c53567a5857356c5b9528ea4e3dd3c1f45f1a4918994b5784eca5115c8a15063b072b73d8294750ccb1274e54b50d664a6634f2a288cf51992865abd1324ab918757aea92a5a733028cac288de420a623e931445225c9c4a1a26870c557893d3d0e5cace2b5d) (br 174 (br 138 (k 7 12 0x12f2be97a7aa1cc4a1c744396d33172439314be263163a8b0b6aa55f49d194a8a12ad2723446aa5aa585316288b1ecb356abc94a32244b14745bd6519c88958894f44ec21bd1d28656c46632d129a7a4e9da628e90ed3) (k 8 16 0x22666d56520cdaaca55998a72d52f43555994cf4505614c5aa1c52aaa9312f58a24e89b54cd2a2a0a9ac594cb420ed315aa949daa1a6af95293b5498a12a0d54ca284b10accc4a12c4caad334bdb2841ed64996f316043235b83d046060ea7a058b1d17aa6a5212240b14858ea7b1929655a86899962b75353529b98b9cc55b208a9dccca1628eaccc8d3494cc69e2a2bd4a4c58c9519ec945366eaa913b094d556e623a93acc7ba78a7aa6a5a825467293a5f13276b5a96af0bb94ae45568248c760e4dd132b6a6dcc5452759a9b4f9293b2b7475667b051964297a2f6aa595195d5552f52a1434f4a655b34952f64a4f45cc1e0b11)) (k 7 17 0x22683b149d9772734c92a23432fa88c648aa223631d04797689d06b6a6c95114569e322a8c9515446e6505114555a456c2314bea26a3b55158c8b1aa33b52c5b5ae0ea917215b398fb091053d916af2e54e1573715e9da4f4341866913372b74f478545135b33c82b062616d5b5ac8ca227b25e99a2e0ebd))))))))))))))
(br 94
(br 103
(br 164 (k 6 11 0x555728da6eb294b1d14a9ccf52d14189859cbd334b537849412c63b0509ed0485ac5515c9412835340a3725) (br 159 (k 6 12 0xb94ec9b2cd13226571661f0b92ce868fa27a7226ada7a8fa875316689b544e5095dc5789c6c41ac6212bb46e2737) (br 179 (k 6 10 0x44c82a3a26d4b22f1622edeb90b95bd199299b7d22666a6284a3ad521645cdc82a9a66a7a615734f44da7ab128e9ed064a44e322963b53) (k 8 18 0x49505424a53348492a8994a66cdd6f1052963a52d5b13e9b4f64ab9212106379dc2f1953d92a3ad514323b072b53d4646863a84a5a4664ab7a08e21a156d734664a82a7a5120a71a8884a048ed649e97562425195353d47583532324de621756260519408b95be2224a9ea5a82d446120aaca3ab127a8eb06a7992128c937354b998931c09194251d4148d589814650220ad3afab95be22102ac8bab120a84d448ea36c1a9e3c475054f525296b5e9d7d5c88b2cd0744ede44ccd4c51d425aa2fab5ab24668e5bd04712328fb3aad8e35110940a8e2eac48eb06a78527abe951b791d545096a889a873954489d053d424a694a9ec645b94b1da9dec4e64e506262727150452a83538e8d5988d58c91d416125f62371))))
(br 91
(br 159 (k 6 11 0x8b2268499a52aac5046992931444b38eae418b1f8ea7a9ca6684a5a57d4356d415464b531725988b41c85ace9e2acb3b18a5c75094b62737) (br 164 (k 6 17 0x4748ea670549448cb392a129690782a6f410a0c953d4e509415724166e25d566120a929448ea4a919094968228e44710b92ad375063a84dc454cb992a5b510aca82b992a5a2e63a9bcc4c1) (br 184 (k 6 12 0x3155515daa98aa0a224f5554e56922279529831d1378ea7b3111d6291d4c6aa5355d0aad763a81545311454a5ac645aaa2a0a6262c249ca12aaa829eaa238a2305) (br 189 (k 6 12 0x1a55b24a828cd96df44454aa69664baaca8dbc5a64a9ea724965a848529674f1675b50ca0a7b1f41e2249f02426a24752d1958353) (br 194 (k 7 15 0x4454a26d664baac82a3aa0afab910238a236f14d2ce4a8ca3a2e48ea59195b55b0e6a71124b966ab26693ae6220a55597311c8896d6cab4648489741d5e23a9741408b3388a0a2699c753949f0214189a4e84c94c52222acb6a24758353) (br 199 (k 6 12 0xb956c335259b91d4f5095c9573109f2357255c4488a048c892d6c9ea5a5a8fa57a77192ae222b7254b6a24758353) (k 8 19 0x294cd1871a716adae45292e27a9ca94cd26cb959aac5d4cd4b55513f2598a82408a5335673714a8394159dbc5a4b392a12555258ea96494832e50729abba0e4b6b68cdfcc3a5a8c91c55d2e2223a5364a96c4722053a2689ad92e7311259aac8392e4da12b9308ab56d1924b7956456c792ce9e8ca0f4120e52ec53920e96a3284e848ea5a9ca3292e45022da8941cb33882cd8ab294b1d49c5296b19c0884a4e89ab7254b6a24b51d60d4c20a9e902a53366e41492e2d7222325504cdbe88b2ccadd46de23e9ccf460a72306aa31a1e8f24ea24b36294ab2c74b4a8259ab6a8c96a7a3232414b513d465872ad5b928abba98a41d6b5348e2224eb2a9e89c94aec4489cb505a88c523b25556624758399)))))))
(br 87 (k 7 18 0x25c6f29c25c794084c9bd0515c97539aa1e49747d4c3794f1b089314ee1dd1e4baac9299a27a89c152d4e5314951d6a8c55449dc9c4aa6d7225e379ec8eacab1aa29ecec8b46c4bd07bda968dd1ca3916431133ba4e1b86f5388123d134baec25d7645a97831250de8e4ecbb5389b5dd2f5b24f0ba994756d0b2169d2a285b5485ae485a8f1b9f896a4a812ae53c6c5464a84a0a4aae692b3) (br 85 (k 6 13 0x1534fc539cc1fcc553a94cd19a4d9723356714a8997266cdc33612379167747859cde5aa12cb9314bcb1a38fe9b1370b4652e222a5102315513c8aa4bae54eb3) (k 8 17 0x67334669e43c94c19c9b335272d8866f2644d99a21ad44de1621a2c8c8cd8591642d3d5c95317247dbcb79734742d36970f2378cd2e45b22c9b4b9dca388625d2707059a6e2610266acd139b8ae4647d47ccd6a86f1e4b525d272162aa3262c2489a4e3b9cc939124b9272242054789a5ea68da6c54d1b4db351e2ce8f4fc773560ebb0a52d4cd5982cd3f9b8cd6aaed2e2cd1b4d8b3294811cc9b46e927f12723262ab7093351e46d368392e24e3fa3685b3446e2298a943c98a38a164bae42ed6a3ba0e8d9729b59a7c4594a2049722c4e88b40a96a6a48c508b46d8a795446f49c975c87335493a262135b534e75324a82d2484ad43e9aaa9a2697222a4a621449740a36a514a1c5021c6369b5d91aa7)))))
(br 89
(br 164
(br 102 (k 7 17 0x282c5595550a9a36c28ee16f6f51e9f414f4a0d654d40c951512b0905b9bd023148a18a81122b792ca4b516555454aab1da0840a8eb2d06125a9d48aa7a9c8a11063a98894956a10c4914c64a13d93a865ba05313161246d6aa5) (k 8 22 0x4a44092258b2298d344d1562e4cb5969e33d32538772dca749e4a10b9ba4697a4fa51b43984c7458ae2b0aa33d172658aaa4a9ea1452db55d1147a2aa9a2e4b75349a2e82650b1d4f4ca33cb723ccb3686594b1d534eb0505dd3c55a645ba863fa9d2552c552d09f1650a5486f27c8e91d4b45a53e264daad0210a6095248c75293a87113e91156a9828651dd3d58441a442dc7a9b4c82dd3253a4a8acc56124a8ea04424ca9152b144a531a6a126284394e93d3c53e9b851949b1364a5353129f053165a9524a24cab82885a3c9f25ccb2bd324554ab50ac92257ca65a23cc52dc9ba52cf2acc18e8992ad792d62aad))
(br 174
(k 8 16 0x7732cb5314cd15192a769c925989158e925da98333c9b51f862ec97d2d3bd3ae48e95b52d4742efaab1734eebe4c5416289721ccf56e86a88cd415094ed2f85b5496a2a98d8466a4a4c52562adaa8a17292864c525a587f6599e52d1350d76474c7ca541ad94385cdc898d2528b1474ad2d4408caa521289899254ad5794ad55d82bd7635b16a5a77275442c4da8e93a9b24a888d58e93a52aa5722645d14e4a93a4f93255a0448aa38f08f29d3255d1c36a4a9e89a4e9512889d27c8f19522a5628a8a3aa54f454c544c902475725293a20c8b16c6548b156e17294a9a4e92b254f52d2b25b89d52c742269ea04b95292b1526e3ba26b09154a60e9eb548ea7a6aa2aad6793d4e52f4b5110c596a5e9ec24b509f2c6ab889a150c959b53)
(br 179
(k 8 17 0x58551304475252e8eaa68cfa09095c5616a941584914c9637d132282b88e2d5264b1bee842b685b549d8e90966a2a4f51d2652524b41424cdbe8a097dc0c74cde28a71632527b09c7a04a1aa2858ad4550b93d641368ca84b14f551929432873d8493949d4342e9e15ea15aa949ca325b652aaa128a9099e95a4a59b4722a8ca369ba529389f66c44558872b28f4dc98a5307136975d84327c565415c9aa94a3687252974deb62e69ec95794268e0ce3ba6f2524aa8a6f414259e2ac4391e4a60ebba7884cc4b0cde173f)
(br 184 (k 7 15 0x37b2d9b2c499a78c535523a0842d4356eab3741d41596131d1418ec145063a91d34a796b150a5ac68dcdd5b2669e53d6b3d09d5f60a4169a5362a4ec94a5eb99e9110792ad4e4dd2737d3ca7a645b9339529b0918a4e96e82d063a46cb5504a0c259b53) (br 189 (k 8 13 0x3b91647b2ebb95b42d6e1fcbb83d3c8994f83a8ebc92eb523a8da2691a621aacd96c2496a274114d2df0e4baee5cd09a3c945aa3aa0af28492d445154e52f476864553f4ed3947494a4ebb96f13a794d16288cb4a7ab71d29ebc96b158c845a963da9d8314e84b3d4783943282a7db5b50b75399e5ddfca396f5b9e85296a479aabb17758d27a6a3a4ea7ab912788913a0aa2c512a4794a558775dd3e4bb3452a2aa0885c44a5d059a5055162ade4b53) (br 194 (k 7 13 0x6f1315cac294add0720eada27415e44f50b50e3a91a6296c24b6aa2afb4e4ba8ea19293356f252aea392e83ad489a0e8c91320f4f45894c153d18a36a0a6a94b1d4552d5395933466b54ab2956a49d1327b1924f2d46e1223a4ea7ab925a8eaecc3aeea38a793b3c51d4251e8288b34295728a91152d4166ade4b53) (br 199 (k 7 11 0x4cde4969aa989314b4da4152d334d54090b4ac2452d9b46ee64a48ec6d36444b15467b2525a4eac62749512a99bc8529aa4c9b4952a5795a8adafe9b127a59168ddcc88a4f194f4b1d464a3545c9aa8d9b48ca54604c14451256d074fa061353) (br 204 (k 7 15 0x1291658ea522dd2941e2b4f23b79123a196e62a1698c245a622476622dd37a1931a8c9449e5a27cd522299222b09826f1445b9324596c379944c94eab2869e14b294645cc456a2224cc753d546f2444d5222969b46aa04958492d534938b727d9a295765cc44b2a33a10d5416e6a7a528ca7aa131a96a9a9ed464b53) (br 84 (k 8 18 0xa0c74a7c1482ec51522b871418ede4989738ea264d8af2de9f252d4475152b59e23ca7244af6293b25a92c4d1d6a91d27572494992eccf5296e222a0c959a19ad5444992956b53125a69193553a49c5bc4caf2465a5699a4963bd528262a228c9aa4969a569272b25bc4caf2465a6694f4963bcb23a8294f8a96a16f4f9291d2728cc542c69e8cc96a7c1107be907d39139bac28d882d044d91db9a3325107379425596f4f1725d96e379224192ea711325ccd6aa224c94ab5a9edc4569ea096a5464a44515282a8c9453a4aa096b1941ea7ad1658ea2abc8a7df51b2a337928975a88733c495aa82a048eb42992acb115ec09225c99b47163111164ca0e6796aa52dea7a3) (br 74 (k 7 14 0x3149726f4342c628bb41d4b4ee4e283254e4a3cb511a18a6c9543859118cd4c4ed3793927a192550e165f633cb137a1a1625b43176a5a77272870b14796c66a7b719a4e8c557d19cd905b79aa1769dc9d5f9690bac8b6b149724b5f42e7fad19741d8aafa1641e863351528693a174719b7d14240962a525a4fe8711a9e8c19f114a4b1969aa4b49d82824b3658a7f4f4664bc1) (k 8 16 0x14a62c74629ab3d4b44ba74a0a124f64acd1114a50518499a78d5416828493d92cfc4a69ea0a1257e4a4b48b25c4e99aaf1324f5aa66a52615fea7a30672ecaf628c56a884c753d5293a5050941d9a1ab1d5352d1749d4586a9831957c92a5a6ad4453d734dd769dc9cada3260c2c5bd4a6ab144b88e30adcda2055f14a6a8ab4948b2949935502c5115ac8cd96997cdadc6aab35123a9490998c2e7e1768ab148aadd5125298a2b0b16e3aa3a8299e4c96219c8ad656f5293a6a85593257b1505322b0a949d355035318840a7caf1569bac2b724a5ad7d5142c5389d4f99e5b823abec549c92c2c4ec646299a4eadd035322885a04612a2b2c24afaa325504b525a13a669aa82a069eca911546122c5519289d2c5052b6825ad4cb3ad)))))))))))
(br 159
(br 74
(k 6 14 0x22cbb13650c714dd0b20eb516ca125d769f09b2a57641abc8f91e85952ab17d4de4a25c8f2e62a24a4d88f6722b574dc974fb2c94a4a438a3c951598a0e5ca76d3)
(br 69 (k 7 14 0x2765f2bc5b9a69d8be9ba0c2168fadccf2b572a985dadcd333e528da6c4da6e33a3c5bac21d9024793a6a8d54b85dd3e6ecb23e3f8975d95f0717610ebb4f9565792e20cad22a82a4a4e95ab95b85bae5613548991db88ff3765857b2c9b4ed9ea9) (br 64 (k 7 16 0x47d1b4bc11e3b912d5295764b8774dc97658cd295055bc746a98a668fb394b49699b1116e1bd76678fa4cc549b8d529576335052756e67c9416d3619aa111e9d96e9b9bc975d8c50fa46a6c831ed5e214975585bd3c529aaaf2165f11a52a6d3b659094ed9e32c5790e9ec7443a6ca54eda69f) (br 59 (k 7 15 0x15e4d9fc94a6f0b0fe6b19a6a8479369b9bd8a52aec8f936849969bb3c26c835ca6e4793ab705f8e90e4d888a4a5bc7c9b32d5ed31553358515485132234fa48962a5044d053328a468393252b1447e824cb563a5855314ab9132d58a89bd049944d4f828cb4dcb70c58894247e831d0512c5558ea8e4de22a0cc48dc4c5bb364aa9) (br 54 (k 7 12 0x19c9b1fd571aa4ca5d370d547aeca3a0e9b8af43b4c66996b093a49572b70d565b3c16c8f4da6e4e84396e8f0b95ac1c928e2a99728da6d761ec83578a521caf20c47a6da626d9e24a6291ab9274d51aa972c6a7cdd969f) (br 49 (k 5 8 0x16e9b23d4332c5d96e65cdc5dc1c67996456c25d8cb6a96332d139ba36a9) (br 44 (k 6 11 0x20c5ca3655a6c8f1372de9e274ab355122dd36cb0b516c975dc1c5ba0a315151555bc7505999052c4c24152d2b4cd315153e91d416820fa58a94529629d112d5314cd9296aa9) (br 39 (k 6 12 0x19ccb2dd072e69da9e50d3653cb59ea0f7114f4ed964d95a679a64ec9b5ba0f5d1763d956419a6679974916a2d9563788993697659071bc9f699131565c93a5ab2d075b89b32d9ea9) (k 8 16 0x354b54151541c9b16b3d10e9d9315548fd0d37b089baecd309d5ba6ecba7894a22cb20d1f9e95a21c6717252add361726aa6ebb83d744d8d6a19062949765a0e20cd32b8a7a7ab9252cd4ed09b08cb34d1e558bb33cab34c62b2e6e47d6719d378dd24529624f83d96a8f0ad43972d52c4a520e9f5d8a78ae9b96a8f08747aec675586a8fa5694abb3355e4b8ab106b911e41a6e83b4cbb5b8bb2dc6b4dcd3075295728da6d9e53c46ae4be9329d0cfb3a8e4bb544c51353e2b6117316f4f8e88913e3fd3e4b3765aa42eccd0a533b2d5e2acb92756e32c4ea369b6785c9569b1ac8319c4eadd372ce9e8a64da6e14ab94dd6ecb137355764ec1d3e45)))))))))
(k 7 12 0x15d52d6498d354110ab28cb0a20fb4fb8ae54b1d23a40898b0248c754a36b145799e16eab2bc99294cf92a36cd19a3a96aa69628ecb461457a6d566c51d19a46aaa5adc4a1a985a9624094b5924e66d3565b088d2631d5cc542e4ab32c65a34a53163a14ebb172af2ac9b936cb2de2626f7326d079d853a6ecb2acaf2de9f05)))))))),
(br 113
(br 109 (k 5 8 0x12b494a548c6598f3114a60cecb32468da9e99854c6d2d4860ac3) (br 130 (k 7 12 0xaf35c3ea9a468b69f48d50d551d11da8ac24ed6348d1b1329cc74d750a525f4c91871b48d2b491ae61a46958d74ed23948a18b8a18e961504b2504a13288e992a295351205612c29da84e214ac345d2948d2b3d) (br 131 (k 8 19 0x4844c5274756e2dd5e6b962598b1276a16389da4ead5e8b74193b27d432c4b34bcb457982589666297a2f53e2865f37131284fa63c93dfd1f4be66524a14c8c72c4d52f4b34589922d414cc8e4cd412648b2889922d414ccb62dcb3328c131cb73789f2dcb33ca4a264c535492932b74b8d52a48ea4eb741c8c2966262a3e8da46908a72b6a5a36b793859d3c46e624ed379ea9e3a89b2427d239d8971f63a26e4e2c4bd3144cadc9f5792389931474992f54ab5) (br 139 (k 8 17 0x17a0f3314889ea464e2c4cb89862adccb6188b5ac98ac22c8cacb2249531498c6d924748db2493ce542244c344c61afd5626294b0d1d0cb46cb728e62c95ad7c98a4a254a14884b9572547d3d18b316185acc43691abea7aa12554b4119d63489d74aea27459896b50e7a0c5a2889316b257662c318a63c4e4b2305496252c44ad0ad88952a8b2c529862cb54af952aed5c61ce456d366229b318f927272c39e8548bd93a445496e5898e8fb0e4b2d) (br 137 (k 8 14 0x21c659165e9824cabc53d2b659bc3bcfc8f2762b4a5559864957a4a55351d3b196aba366a982c3a59254a51db485f1bc97156a9a8e61d56beb508d1fd3549d26244d755854b2cd5618b114eab51c65b0ebebf0a329d0e18f4f29cb5498a1254912a4c55589ea6aa916ac561b244b94f18a4d95294a6b6b2af5f222abced563268e2da8eabb312544b97e55cf421499888b565a36c561cdc292999c93d273316a8a95e555574ad18731889454f53f26c9e95a5e96aa93143896298cd64b23) (br 146 (k 7 13 0x314b70a9b5abe2bd1d35e5e5ed8f07e5e94e9f13d2f9d82ce96ada5b2f57d3b93897a7661ad74b4de6610ac52a4b791aac96a76a194b5ad432f627b1f3b57c9daac9f9b96b27d5f8f94b57d552b55d4b646972963793ea3abe2a4b791a8623a9f2ac54a97239d94b4863e30cb71ac7b2ad7757d434ee4ebf) (k 8 18 0x14519ca335c5fc6d214bd231864d82f68aacaa2895356529a7129ea0db45656d5963a49e9b91127a6aa29ade561187559bb1461a9e6485bafc275868eb258a91c7c9197e29c991574f4cd279ba3ead2daaa8bf3549d1223a85528b24fa0516497e7d0e8c9148c91f46a30ccb234c72cca91667d268a1a6a93b24b719291214820faa52449d2c889354a9329622fcc926e97aba61a666310a4893a210916491a4d0c326d624492248d374e9e46492e5fa3ce213737d3c7d24e97a9d335682a4b76497e55a46aab0c9ba4656ccc3087d54d058b31)))))))
(br 109
(br 112 (k 6 10 0x27c9729ca32ac27e4a4651748d5a4bc97c6546b92bc4bd1f48d055cab2b311956a2ea18b92ad379291953546bd16646546c3) (br 97 (k 7 15 0x1dc2960a4850d45d2e1ecaf2648daa4c112ea58791b8cb2c489aa4c9825194a8ca2425d464c9969b25423e90a1a9b2a60a3561e504bd8cae412f9bc452145d2e0f28ba42891eca525e0a25e32a71124d92341a5aa2a3223e9ba67455660a2632351460cdd0d15d2eb3) (br 92 (k 8 18 0x20e55ced1710b235148c90f2ad19a08ab2850f8b94191a94aea7e27ab6a84ab14126e7a90c3d4b5910f9d956a288baac8352d348b8fa75182348a33053e45d3fa0aa62a51926cb75944f54a46d3747e0e8cd069e4e5412465994a9cb3b2d4672a1a55327f165955327f025053329d172bea196e8cd3eee4f519484909f50d4b6da53c7d50517b187f28245eba9cadc96a7290a6c9eada3ec668a14a4fd0c4cd5d45d39a0a1ab726eb30509eafaaea86829b89f26cab242792baa1918a72467f1824ad2183a46b721a83a429ea469b828cb105418a510ec6a9a6691ade1ed5090a3f07224a582a5e24644889378a22dc16762864dc16b226cc50a75287f449374f4ed56bd) (br 152 (k 7 14 0x53d3329c91c5e9a8d50445d335693a5492a28ca962966234ab31d4e2ac2ad6e575828d1d5362ad5f111568791f1069113387aaa8f1569b29d6e60850d0430a964b95e56c3d96d526a26acb2ce8226d239994e2844cd964a95b0f48e2ea5) (k 8 20 0x47e0a8ca5a5595acb0a15b92a4d95acf20a45d56c71058b9323eb048c99eb31074b56e67896a0ab76588325d52142cb4dd564492a32ccf4dcc15694e5e92522ca715a548a143556cb2469bb3c23e91a647d4cd255095ac129a9a8ab25e2210a8126682c525a87a0a55af5373b095a6e8fc1446a7b356091f5b99e52d452c22ab4b4645bd768b3318c4692e31d0c8c91939a8c504a999a1f636591f43c13236b0497829aaa1505114d8c133d2a1454dd2f46c652d26a8b9aaa143d5a10c5318ca358cbd354c7539662ac998a78ba230543eb29188f86a8fa92a8536c133cbd18252905355412826a94ee65cf063192b4452f49533b1946a18529cc334bb2c4ba9e76af)))))
(br 112
(br 107
(br 130 (k 6 14 0x91a7649a8c8d9469f12350a36bf29c46d2d5caacaf18d5f56d5752d5cac428d72b526491a328d932c316d5f46d4f6324f5214a85d5b572c1) (br 140 (k 7 15 0x2acc3052b04a32b68a504c35c8ad559454f637232364e48541d1b91d4c2f60e52a62608a9a3655afc5f1bd5f4fe474714730d23609464c5238d89715b2392ca427d5aa59238da722673f2528dc8e4b3524a495338385b60e56a46b99c8a52b45794a5c8c693256278c69b2669f609870b14e1cd3350d230872ac815bd4342a8d7246c51ae56a50cab4cc4b9cd235e8a3608a34a55346c4fb05872f) (k 8 22 0x4bd3b27662a934d099ab50785a275509e41972a48a31ee5e47ade20c93132c350d3320ea6d4455d26164dd3f91861ae57d2ad3b4de421573b48e264dd334be1e8dc945661691aa2a4853d2e3997db794d93c2e428dd14a4aaa146b94e97a2e5553e98a4fd2346c49c1c9190f41c9e41c5d349077d634bba7e83a376d0c5244992e97b4d92d0447a3646d3b90a273d2fa42eaaa08ab48d074845c98660c2d1b1729ba374192ce45591e48e3646e4229aad46c9fc956987cd49192389a3623689c8c87ced3590cc44bce63092f28d2e1235691f0b28c91c4d1b92cb46091e186c14c5238da7e5251b90855987258782f47d2b58291c961729)))
(br 89 (k 7 15 0x26a98a3282c6d292364989356a0f5316b66d5324e3624b298991b83a0b4716249a5257d8f51c3f126578dc8c9189122d5a4964247982252ad23d39306323060aab2fe2a492a6a82a449b5f8c98f8be33a5e438ee13f1b07f27caf92a530b12324d7a12eb946cfa1575d4f4bb1927a5ca3305609252751b47d131124ac1532c3) (br 95 (br 130 (k 7 14 0x96ae48f2ad61534236324f46d2354d5b5551948f4a8559756d5cb042d58629aa2a5b490fb550715096b3d9193d8bb5424d45354b99192349e764cd1f49d3b4f9234ae8f071492922faa5974484f646b591f494a85267a9691b23508ab11ab6a843eb24b58c8618bb4d4b5731b) (br 140 (k 8 15 0x1472913953d268da535313946ea7352a65ca3613d3252651b053f4c6524c66b4713f92a3698931a0a52ab093324abae8da28c49ad4ab9e89755c8541d1b505535e8a9aeeab03d9cc492e457388665a91b2e64293568a128c812ad2946ca995694d751b2323627e90aae5167323246b4a629cc6d46c3172948b94a5575685ca8a30e533f1735b253239285794e8123c632e424d5a4f972539cc3ea7a46a8d8317) (br 148 (k 6 12 0xc14ac6d392b4b927287d545ed8291891d766214650526c148cb19873f4c62e0f71719c8f8f9313061e4f4a2ab3234c6362670f2369fb0cb7acf2323691c7e9b25) (k 8 21 0x342becfc8b26749565219dc9413324dab6113e91ae424d236ad267690c1cac9493560e546474743d1b246a4aa22b54d90a374511b514516b62be7f2beb5d6d459f95d60d84b0a8b514864b171825c8fa41cbdaa8ab6286196d6348460a3e8d93b83db4839345d0d2a2956268693e98abd0da91a0e5e91b2698a24e1f4d92abb411332c28151676a39595254191834c8e36898bed14d58b91b44caba37175353b12b4190cf491a768b89ec8c9f838c12c6bc97d46f4a38c8cb687d286ba83ced5520e268bb4192ce456a7a87a9a4f636246585414e62e8fb554d43c4fe2e8f08b272a8a433f48e26ab0c33d97d2d69a4e6471b92cd49ea2ea6a769a95922f474ed351355662e55a8e9da46ad2b244d0791a6b5d23687d364b3111e5192e27e98c5cab22f4746d4d2368fc8c4c55191ab290c4c6a8b638a42a6cee4b2d)))) (k 8 20 0x1569486aa8b5b252a2cfcc18b96116160e154d8791b35481246157139f9949fa1e8d9f5372541416254a6e4b3108db056a5193a20455d434bc715e89a3ea14a3244c92349d538a741c645593a4c9525190f24b1724eaca930518292c654e892262624fc6d0f07d92c2d3614d21f5d4f53725948a0c7d215249ea3e8da429b8284a58297a1e92a9e3295045e7e9756c8948d7ab6a9a29c953e89b3692517a464fa5265a9727e431454d4c48c93723225462149f8d931242a0a7298a534d4944b926518895756d539f422495a6ada6d6084fd235eb1a27e6d2f6da43eba4ed4148d1f46e9b254e49189726d4d4fd2392cb4a6cc45ea9b296aae443d135589b5c94e4953929d323d88948d1313a9ac5d462256948e3616a9c94e992268ba369ca8e5a246ab2e47d10a9ca864e53a39a5ea346e32c5))))
(br 137
(br 97
(br 146
(br 135 (k 7 15 0x8caccc71334f53f07faccc6be29f5f5b551464b9232bf3168e51d4f4ff06b5c745e8b7aad7d46cc78ecd44ca6a589a2a8a624f54757d514d65226c993389eca51d388ab3d8c72e4d7345832326a9197ed5) (br 150 (k 6 15 0x45cd14eeb2992c4266b32309da7e8ba46acb92972ce8bd2d27a28b3344c518a54996bf1524c8e2832fab58695948cbd62d3f2322658b7d6c48ca16795598f110b52a6225c8ab2e55b85a46d5) (br 140 (k 7 15 0x3051748c6892218bc0b2a2aa049130556b098e8dcd41a53abe8c19e8b33057b2909fa737d514c74a70238b62d08409225ce2d4531d29a88812f5831d1966b8aecd6fa33d172f4ab14fb5a469752d27a282ad666b997475f5774d6c22fa9aa74599aebd9498f11) (br 145 (k 7 14 0x65545311c454c445598e4ea243f92e4e98e55a6c60aa33d03e92a8528e52be956544a3a28a1d754b4d5396aafc85a524e98e5597e9eb5c989622a4b1244aad457a474b12f4e26a982b904ba974588a929c8aba8911516625cb1428b11123354e8da4d67ad1) (k 8 15 0x2237d4d4b12f454972d51524a50d46ca9275664a85f1bd3642dae4449946d8a5c8b3314c706ab2d4e1fcfc9f9bc378ee418aaa62cb4d92a6bb3c4751260a6262abd574b17d88a6a5897a216b307b40b14b909e37a5257a2e67a16aba5a5c8e9aa45c98832a15631d354989aa67c441e63a474cf949aa889474a252a31164995e51b5494a1a6ac456a22f29354a898a40c749faef11c89114d51d46ccb3548ed7d29be8af9971d2f4d52d6abc4467ca6e62371d45cb12bad51a51c45355e224451d4d5964c579435434d5ab4bb492113a558429969d2aefaa29276a89d354fa4eca986c441dcb3679aa98ca6aabf)))))
(br 136 (br 104 (k 7 17 0x9ca8c4ed539faa4a50662f9169d8230e428ca946c3493a6b291359d916651625394a51a065a9717d595355b4388f60f9032d4bd2c2ccc667a529d87b174a2a6a949c4cba582e91a22aa43dac65abf0b698b655f53a609521f502274c12a48a3484b9f54a2695d2e895314a59688bcfcbf46c6454d29aeafa5a462a337d2368a5152931e5b23) (br 98 (k 8 16 0x4e4975949cd15355444c5575a94546e9e2d4bd29ee64d86f2bd565b51d4d5454c48d9c57f4b13a8d89d2047d4ed1b5f8a5a4e9d4ec9adf56a28ad8e356d5f55624e8dafd7b5530a4fc7f5fcaf1474f22e40afe1a15b4c6de5f52d2716fc2a977da28bf8d8b34c44bec4598bf3d8ce4c9477d55cb44b86a1f8ba3389765ce24c98f54d67288975ed672f897368bd23e1a57e8529ecb26566266ab12ea7c2d539f93b17d9723f7314b9dafc9b98cdcb489717e7e9892d5988ba8eaf17c6f2a62fa8b3f08d55afd1b3d8894c4a925d462747d2f456e72b2a62a8c750b191925e956548ab4b945119beb2eab274f614698d143dae7652e840d15372aa9d3888d17c61672acaa31d276a5aa2aadf4bedd425d950a4752d5156f47d3323) (br 134 (k 7 15 0x52c64a5a55e1449e7e3f92d4dc9d28cab67dcc2d491354a32a65aa599255d8453e6e5f51d114bea3a9ba656a42d272a59233c969fc8b55acc1a4995a91a52d5625d669b25a64854b256655a9c564f6b8897b493b2ae7e26ea5db47f26c96a974349e621532d31e3ba7f37678aaafa8559afc938cf4fe5a55822cca972d4ab19e55a7f739b8b528c59aa57ed7) (br 140 (k 8 18 0x17a713048588555a963dcfc2ae7f9f17d1ee7f8f13a5a97a3d982af0834e956489525e94acf094a2e5e9469d10a4ba051616ca9a6e2e9028ba58b32d4a38d849146489528146cf60f6679644711b3110ab355afc549026489a46c813e94a4693ab6afa5190a60a545299e4dd1b26259ca43db3cab5fa6c2ad4b5de7e578a5a748126c7b46cab5fa9c26aaaa2916329614a5535148bae8b2aaa48b52a29169dc6aa22baaaa8a48a76fa5957d0e4c9296da2965a0af9892e4ce7e52964470fe6b468a9a6f792cd318eb2c2ad9e2accb9f97ed7) (k 8 16 0x5493a46aac43b243691a3dad450ca949c5a5b4a949d3a268d5324fa2373b5c5292ad1abf12e558af5fa9c1c4a332e5abeadad70cb4ea5a3e99252acc5cd9213a949ec4f5a9b11e5355595d46d2d25a3e8a9ced7145cab46db4458b54b44e8f6b1236f69b2daa594bae93b33e5b432969b93f46eab35327275f844b24972ac9fa76c7aa68bafd4e4a452a6c2894a64db43199e94d0cd4b27270b52ad3aaea3b355988ecdd2328693cb4938bfb6a55af31))))) (br 140 (k 7 14 0x22e85cd4bd10b29324324cf45cf6b688ea6a8bafc9b3157a53ce44a5395f9af611922b7514c63a94d5c41a6a5a94625cab24d664d92a53846ca5a22baa58ab9cc7572c11a28b9724dcab143a29564b6c3179a84e91a96c5d922d664aaa4c5699aa8a9d13b7d2c35d19eb59933d4b6522cca510aceaeb310b94a726c0d4446b045597d4e8c19b972a2ce49c94a2bd6660dae3acb17e1c4c128d9f1b) (br 134 (k 7 13 0x4e96a4c91acb38a4c963612c2a19a2c14e44c55260a4e15e3bb2e86518b39c97ec916690949484ba89342cc63646cc9608af2fc62b245aedb379cc744d95213693a865ccc4c194b5428cc99c90a12f291bcab2d51d27ec9658c9608b96ac2c26294a72cb315922c29fb2cc135696192b2a52cb3565b17) (k 8 18 0xcb2fd2d305390cb96a7260c2c25d392f557518b960c8c4c496ae64685a6ad546c486722ad82215392a6366a864c6c55992cb242aca72a8afc8da7254b5e7a4dcab0b5324e210a64dd5131b0e23eb0465a36a8ce44d8fa5fb566212ea5b2c85196a3098a92b5d7498aceb5a3e9b1c6bed546cb8e25392926a855a5a5ab548528d1b98b129caa4ab94e5a5a155d3965983511aa659830b5c921262a8a42a315d9f9664b5699ca624e455aced6cb0894895b4e64298c6d8b1d2aa6a6fa46a5ab089cc8ccf46c60acc67b2cd79e8a52cd23305721832343c8d4b5a21533d1522e59632546235828daa3314e63b29)))))
(br 103
(br 89 (br 142 (k 6 11 0x10732d1146c4650d889968dccc2a4375f9563097a5890f465230a48c984b150c9444855ce51b50a1a88844a4686aaca143e4a992224c946495964dc9d83a36b5) (k 8 18 0x5ab2d39649630d286434d19ca37290c93eaba5aae25e933574b528ccb949291d5a3190b5ac919194612d4d6b8acaab2c7afab58b5c49a49942c5fa1eb194c948d8b56245aaac992c64a9cd1c8c93d46539948992c5192968c97b0b92cd407252c7b46f167d5f85893a49afda207ca2d2d5b92823cf64993a52839a748728ca568c65064c844a1a989f454a659206929536ad43446522398fe4d96254c942a4c986a4a99558389f4a935cc6a969ac2c236479ecfb890389524a9f4f66bddc452942190b626965552d4349d46eee690549f495344f607b1d4fa52a74ab27d956b11222508528eb1941c5fc45a24e5114c8a5c456a2655914255ac4515066394255c2e4b23)) (br 101 (br 142 (k 7 12 0x107545393051104ec650d8887759e728dccc6a90d888a98dad49c93941e329ed3c16b494493d5b54210a54cdd0f86a6428b194c50d9cc5c5092e2d4a154aa22849d4d8b51435f5f94759d334fc2af1694d461e5f5454a63325) (br 136 (k 7 15 0x15a4c93a5194a548d14fe6e973044c50d14e662752d52e4a13b198b8ad254894954b4caac868379a32d464beb2a2294b5511e4328b35858869a4a323eee13c39195aa45c54abb831a399b28972a49a9534b09356912b095e83d55193dad44b62e274c63b89d12e3d91ea928cfa24aad1f49d4889d354ab4dafc4b53951555869128c8b545e62c9) (k 8 16 0x13d4c498a1e5f96b254b487a5a54d89594d51a531e289ba8f6b2f7434e75e2cb6b324d5cc951959610d29894ab52cac4aef3313754e86d18c82956b6b26e8797ed126e96ccd4f4ae424654316b890c6b3a57771564b96a9926248b564b290b5aaa5a68929252972acb53261a156949926f252b89926125283ad4d18c89daacb513b958ee994d5294664b0b10b3565a2bc48a34584adb2ae2a511e6950ba1a632905962ca1b5a86b0b263208d5966b199084cd649ea6294a7e999714c65ac93561b17))) (br 104 (k 7 12 0x8d2c4bf25a429828c97f1118292a232303d9234346d254e6521949141d2591858db46516a4fe327b88a8c9190d50a3214239a8d5e28d8e5ac2c4a632465259a8c141d259192d31d232fca5b064dd945f9ee2293) (br 107 (k 7 16 0x4a525475110af3e91d2bcb19291d48d1101d8973b1acca95ada975a8a146d32a3153a59467315a4e9421f5464c88ea5d6a7b17e2763b12d531ac7b51a0d0b0b52fc5fc951e23a88c950a145859dc8f28495445322648d5191916b0b2355a15b2528caf444999c91d44636ab) (k 8 16 0x23493276af9068ba16b510b96926a118e5aaac4a5368896a51cdc4dc3c4e897518355464b2365315a509465b3e8a331840a8c45d195191e7d3d85692a4e85b519f4b141852d3b8b8eead07b48d3b8b8c6a320ce60c26353c309dd530a31ee6286c5c274ad23d312864a28e2e910c6a990d8b917489a55663c3b5ed3f0635191146d52509f488a46611335ae228d9bc17b114d53b9fa574f1525e9424a5474d423f36ada971d48cc611e86c4430cd523db84e1ec762bf1d1198ed1d3b4d5239f92947451c8e57254dafc17b2591aa6a3a762f5478c8b588846f1e95aa65ac748ecec3189e49c457f07)))))
(br 107
(k 7 12 0x5a97297172a548c65abc25d965ca3c639825a8d12b6465997e18f3b266bf27723498a92d5562ccab2d616b1119116afaf7112232d43d2615a44c450f9d84291f2517e4ccb59f94a59c4529558c124b11264b515aab9182bc8f458af1fd66974dc1335f1ed2f2326645a3459ad457aae16bd)
(br 101 (br 106 (k 8 16 0xab2fcad24ea5ad4b91425693b51d0b4d9254cd17488bf43cfa7b0ab4d911525225c8d49da168b97243122348fa5c9441f6764ecc943a2e8597c85a8e8b925142c8ae238d25398e855ab49695257d3f615572588a2436a3a9aa524a45a99287a38b6a869aafd3743c309522e526b526a46a849996ac914b1856a50992879d8a38b588a6c8d24a9daa52915388aef271422864a5acd55644449e1a90a3ac92bf7315293cb62f310b52053654a1643d39555854c6422d4c91563c992951f455ab622a528e1933117e64c46762432d47511235373261707) (br 100 (k 8 16 0x1526f2fc4c6dac6a1a28a8dd7c99232a8a1e3b4707b54e5a4e8a93161a13f9994e5ac6457b163aab21a9898a439564c498d44ab12655aa4438d2a28af55b163b3b1219e98a8ca36988ab28e55c653188cd45f843ad499a3abea7a66435319d89543557292323ea1a13f8ca5290cb49d4f45a52e9f9830da989fad353c4849cc586a4229633532290d27a98aa6a2c6521349315b48ccd430632a131457e629f9294c5830d468a952c29f5362d6d51632b4ce455d564e65286e4ca2a1b89152465675a6737f09fd5e3298a1b750c18ca1a62dae3b170a59f8a51525594a991f49b94ab5479172f8971f450a94b53785996b1916655c34ee0f6b31358cb046f1332d61b6941d5f0b) (k 6 15 0x1671155ca515e29f1d23a6d2b4de304a615ea7ce52b59571584a2a9f354a62e48499c456a29eafc7490cd51192c6499aba4fd338895d5beae27f174467292cb423c6f14e664c85293699c456b37))) (br 89 (k 6 12 0x42c8ca6a8e9562649bccd3f2ae162651991b2445848a527b5e816b19496229a91194a46bd49822d62254bd4dc455622c48982ab48d92bf) (br 95 (br 100 (k 7 13 0xbc954ace69fa9c8b0892225e9cc4367694a454e2be5ea9d3b4a4fa1473125d164e53599a4c2bc891852628d163ea9f470a72c5824291e4ac8b2bd47170a345c8c5187b28ce64c5298d8556a853c750d608a30f67346cd5304d249d192a522ab) (br 106 (k 8 18 0xbd90d4b4ea5e8c7110bd9a9371d2a68795343d83290a6284fa0e63398d2b53827d2d6a215399081f48d88a3a9ab045f2f6a9a567b21a8ea24abcfc98a2246a8707498af91283a4d164c5294341f4f6428114f6a998c3b39d7c39a732d4dd473b0afa8693d74cea5b79988b549d5a15f26d3545a936b16b79908a5ad5358e93b4a4bd0ae37d2c1cc672525ea764f0ed7b22d3f4dd7c50a3e52e63350c74fd7b4d83893a93458634fc7722cf7432be39873a1a6a9ca8e4b2314e3792521448a9c8b14e378769fa6ebe22ca7469250734e4850f63a2bc9a4e91a968c126e42a10e6ad9a89fc45334a52393aaca1a5ab695b22ebe4d56d2443da9696a472721a8d2e55717) (k 7 13 0x5ed2163d3f10722cc74fe764d87123cc1318973065293222a99168d890aa27d23c9fc4488ced3549a52bd0c64c48b494d14d92141cb523e62c943e96a28a7b4764a4955a62c457b232969d95e4887b2bea322c314f62b511495272322423cf73f56d7b17046b061a21a7b9892a56a4613547aab252b51b4a4494733d9224da7f1115a92c8d7aab))) (k 5 12 0x41d4249c2d0f091982a326ca724d1a87af428d0b62aac42ca783b54c9)))))))
(br 133
(br 131
(br 107 (k 7 13 0x1165aae49ca5e91c6431d66d11675507b2655e5295a54852ad50513252a85662d450acc82a3296a768321c9b658b52a4b345b3c25c25d27254cc4bacc9b8c85c8f69726e46464b92660a11719314ad46891967192668d93a4091e45c956abd12e17a60d049911ad18289693a8e94ac72e4971ed42414c12d4bd4d87f25a4ca9e9725a4ea3aa10a168c1566b1) (br 99 (k 7 14 0x4b4a14649332cb34148c96656a94435622821bcb1b6ac6b727e0a08b379430552a325eae425a4cae2b716e52b3cd55085e5672ce82b98293732d1b1d23a8685897252a851d9688ea8299abd5f282b925ad182cecc9) (br 103 (k 7 13 0x27299a86a9c65252df2124696a325a8b520ca116a50a9452a449b5982cede611cc92a235d4e49126d974516364d534cc735794a54cb54383e96a68c152d44482932889925ac345a92325598ad48cb34dc9c19668916af26e1a92cec5756686859cdd234b63208f5aacc9b9284349a64acc648c9599166321a8c9e4a523d431d) (k 8 17 0xfa999a2b92a48ca5eb52cc486aa68a324eabc9395e5285ca4c8360d339691154d339b8a15550d2e4a9079a4ad60ad505998a7d8e92d1aa4ec75113145092e4e9ad4c96a99c35195791952b2422d7b54c5e89b2f4a36288354d3365d1432e5a958a5a84b5928d182ced5e5984da96b530659cb486a42c948c26d964854132d1b68c164e11b2ce0acb24e9db44a2a4291942ad28b195289b3023ca7ea3149275428698a48ca192acc86a3292b2e3a0ea4094b1d139a093b2864b2d092a5e5b214348e84d174bd10a28b2d2756db09f450d1e3f95e97a2c519be822873952d3f2731b4ec9ccbc52cfa37c9e9e4e50d5254b998a5b6214b6193a7638a9b2d435a305282999a22f64a15ea4d05258ec8c52ae25f5416356d27268c360a2734f4cca0c957a2832317b254fd2d8ec6572b7))))
(br 134
(br 107 (k 8 17 0x1968dc14252974ccb51920c26e2225c9d33a36205114c87f4bd96b50cb26e994b912a92324158242ae482a961ccc324d2e32e9923cad44841ad4c73d849a2282cbd5f27d66ab07b414b5a68b927d05599252221c4834cb0d2e30d531864cc144dad582b11624195e56aa603fcde226093e4cb0c831ec9ba368b2cd6a444b1234ac8cb23cad88aa22149940cdd562ac8313388ad44196ab116b292365a5b51d8c91b14d5ab2c4db060acf) (br 97 (br 104 (k 5 8 0xcb28d4333c8912f32e52a88a1a7e8bd669a286831be43051826796719) (br 98 (k 6 12 0x25a27f119b9064da5c6d02ec466e4d8ea4091a89111485568c96a2d4eab302467e268a68ca5d9612e4892acb46cb759b24272979b96a46d924e6331d11125cb52366f4d) (br 92 (k 6 12 0x9b32d2e5998244860a6c8332cdf0509b4b96644cb44d90565966ab077659368d9125990560946b5048d3d6d5160a40a3b19) (br 77 (k 5 9 0x9ba333f1374b9bcc117c379822fdbc415195491a4c98251b3c6792e5a956b3) (k 8 19 0xcf3045f18222e971b53f3042d214e26502a52f2d38a0b611395ae3a25ec71920a6496a3054f0a95b9326598305122585532d4644e9964c982ab0731b4754893245b24b53285b8961966549c152d183191226095258b24b538acc0ecb393d174ba7e6089932505b0832953050914bcb5190b7264cb48a4224d8222d52c92d5667d09b995050cac92ac32ad4445216492e7d4c897132ab4650a1613289e9712e325668ca44851568d1929695682929324ab416c242a6437ada0e29712e8128c8716693665835b71ab5659dc26485494c1bf8c95f559a189f8d93f1fd2d4649f5b89f8b23790a6510a770b3305922755682d848ec6596830c9608c12a50a1925588c8315e654ca245a8c92d5822ad322ad0a25c43b3c7f274a919eb32bc829936128a938da774659695))))) (k 8 16 0x24eb512eaf0b545d2e36ae43da7f1d27e59897137a6a3688c9ca95a8bfc75271ccafae84b96697cdc4b9672d929198baac568af15e56a4556990a15989392195ac28cb04399069713250a665aacd5e4751113faca331724f6b4cd22c908bb994620a8cae44fe0a8cb44ada792d4643049782a5ab931496a32ad95857b149db44304d182a32b9a182652545ce641a8649a5e9724e5cad28e9928ccfd4d65895a65251063e92e65c14a12ac99a56c926c8ca5a938a59f48b3460a4169a41562b920a2527d4ad921f48b8ca4b1d59adc4cd924f96e6295a588cb9d8ab232cb14b2cd56c58e972c7097ad517494994cd96568d115a4cace9e25aaa95a958be4ae6ecb12d22d2e50956a7a669b1425ab467616ab30c94b5054dd96af2ac598d12ce0a1ccb396a6e4e0b3889827d12b4659644abc59a329b1965ba3264a863acf)))
(br 140
(br 107 (k 8 20 0x126c1185a09662cd6acb11131cb925c8b2d4671eed210f2577764c295a43711666a0b2c2b666a0b1c8da22b55285de9eafa5ecb2b4b959a46ab1232d48f2e4ad2cd569f18259897abe57aac32accc11235698247a5e4a26c29526974147912e32a0a3daccfa4442e5564baccc2a9425ca547da5164448f09746d36c15aaf4528bd569521ed5e2bd564445297aad598a1ad44b543aea7247553330ca4693b411665095b25659110a95a9568f45b3c5a9a21358dddd8513e8eabf2325c222689e4835992f254284992946d06a512648ae45151d4a4b94b9224dacc8ea7d8230abba943ba245494a4eb3cc10914eada4cd478e8a596acd96c3) (br 104 (k 5 11 0x32c44541414aeca5536792654c56ca56e2faa5abb2946c32c8559a75874f0a5a78bed3e0ab9) (br 98 (k 7 14 0x4d966ab27c496562222ae4ab32ae9fcae3ab723a10eb72f536a1d8c4ccb322292897578aa348e6304974daae3a2bd92cb2229ca2e57936648a9a5cb33047d45c41982af5bd3c0a19ca4ab731c9f8e8ada7e26caba2ac68eadd7ab90af5b95d4b55f6584d9669d6348d146bd1025ed769e0adcdd4fa0ae2b2c4425c5f9f966cb136a313a8bade3a28c1dd2ecb48ec6c3) (br 86 (k 4 6 0x222cf0a14ce8a4a62ea514a2dd7ab9) (br 89 (k 7 15 0x141514a54eb0c87244515863d90e52992af0b72d54b6d4b46d0a5308a0a229d13a91324c1156a561888d74972a56a2225a98244b0ccf2dca192c7414f22d33828d2b75049f4e94a1f49db6a5a0f23307c4748d0f1213e9169724aab30d7a09fabb04505713c97a5594211eab4a4692f64a504c128672b731c4953955a0a5a98652b2e3ab9) (k 8 18 0x2f425ca53069e53d6328e8623cbe27445af52d4d96d4b50627251aa699a4b4f0a9abcae3ab709d2f52da192f46cc150e6ec32fa306da5093a2b6605912dd252868ab1d7445d1b7d26628a2e5adb4a9a66a19b425d6a9d578a59692d5c8a560d4528b4358c55565beaba1ae8a5148e8d0a5324652ca6e35db45293f5b4a52e49fd1491aa93f27f4f18d63a1a752d6185bcfd7f18e5f27e7f43c5492ea9946cf020d05512449b9871111d4a25d6a272ab4dd2554de444666caaf2b58609beba2a4469526f194b9a08612e73914a439726f5ae2e304cf2764a294972a49b2e56a8f10e6057129eb68cb41308cf2988296d4df5b392147114f5cd379ca679d26ea0e4d893796a2d482a6652adc57b26d62accf92a863acb))))))
(br 146 (br 104 (k 6 17 0x2461413c93b0f05a9a8aaa159926d716a091275664f95e9691e60a0c5891e4c91640a84b56b8b5246762d64ecf24687972b714d5752dacac6104912e58d1329adb41e6b2b68d35d0b7accb61ec3) (br 98 (k 8 15 0xd75355d17448eb234922534ab1ecc148cc735e828115f43d966b8cb2cd0f48c48e832b5bc745aa4687859a6d3b06365abd5648dae166ab63c446b96621e91c75275ba649b8834cc9715b236b85aa6ca35b9669f0cb2b65320c4088155972771029b4b88bd3c2acb94b9dca225cbe046abc4481484914488926d0f4b4b522228aad6623ab9ac6a2d048944646c30c32ce8209b61a5c8931cb39b861a5cb396941446462ccc387847aad3711da798e6b9870f48cf2bd) (br 107 (br 94 (k 6 11 0x9d2e4ad23c8b30c1f5824dc814c8814293a479295845993691cdc8f568ad23d729722226c9f205822cc4126d322db434cd1eb5069598f61ed365796d1a434c3c9f5691e2468523d72ab) (k 8 15 0x932b48f21ec12d449942c70a126c959189793f2356d5a15a4ac8c633d89923aa12b49795b6f25f5f5987b25c264952861eb7abe60d3397acd962cc975a91d23d2d162ad5caac3d94215b4348d2e2650618c4c91e831333310b232842b28591ab4af55827b46318ee831674466eaaa5b33257436584aa649f274489324aaac2756248e3a4ca84a7a0d66132ab2845489e50d2eb52bd16cf12e548fa4a9225a85756638d84678e34f25a389dc33cca9b2464d90436a529510f5993e4b9f5322cc9f204b926c3693a4a972ab06514c9b598954b83ed849b67c3c9caa225cee4dc8d0a2744aaa44449132acc599f4b96585aa6c2656a5cd3c58d8582c3)) (k 8 17 0x6ac8569524484b96aa85514a4354ab2dd5e619371110e25297254a32a49b618c14993256ccf5356e12254c745995eaaa74c12da950dab695f8eae55628a939728116667c74930b38e9024eaac9950d04a191d4d52721d6a5548f0cfb391f7318d9328d3323a5cacd5619e40c754211e5792259aad3233c9728d3350daa2a42e52e4499e7718c678af4b9063cacc3f8aaaaca32cc8367d9cc6a6a4dad5873716e679862b35b5a45bb3daa276a2d6551484ba14228d442845c986b3613a8619735940991486fa2b4b524f515245c8b9a2c869a19f3b49cb930e820af2b5573b49c54b0c30cadaca8a93936b588cb4558975b9665cc60a9b6126ccc95e8ba244b977615662269a60d3c286972dc7631d8d8609d535872912e44b55724cd4753499d44a6ca5490c3a7d063b0f)))) (k 8 19 0xa0a6a9c94da4c6d2d172aac9d23196608b15ad425054923c5094acb305731d172aaca4ad13644a9e2ad3322d552d55a12eadb0c4490a4e292608a590b2d2a32d6619660d044ec8da2ab66bd2415e54b2cfa15e6bb2d3aa4ce4b693a1f5af2103e96aa5829ae4eacd4221e6a8fa28aa53554d28290a925d6360a4eb2d721730f48d5a1275153b2e6c251692cb0732e541a29419d8cb6bc865a2c29ca92a19a8b3105658fa5eae4ad9482ac55a0ab735572cb14129e354b7b5d2596a18ecac4cd2f5592e2225092eab27e3a157115ea4660861c465a47446932282ab8e8a0c7592cb95b142c61e9196a46c8f4a494b060a53523127a08639b6b2499274caaa46927ae8d75669a1965bc9cd76788d58a93054d4484cf9da4e6bcb53915d82ca656d1)))))
(br 101
(br 130
(br 149
(br 107 (k 6 10 0x1bcb328c5c96693286a995326ca651926504a32d5822947d59b3c49a5e990b333e4e4685196690ad4a78ca6aab) (br 92 (k 7 11 0x1bc9b1364cd3a18c834752f528a79a2a19cc8ea0d2e505213453314c8b59adc8c9524d897c1c2152f4d2cd6e9311e8c8654d96716f79554a15290d23d2e448b52dca159aac49a5e106b71bc6924cab4b912d5) (k 8 17 0x691f450d3567a5e4d51a4c9194d5566a899b3d075356f452436d10d5596f6322e6888ba426ad0d35a2d6421e9b2a535559352a59220eada856e10f4349383ad2b756c8920eb4a8690912c93ecec4ed5641d6e4ccd16796d09750982449a35914ba9a67452cd5e5655558433d3386aab21345192a94724d3b267172f95351c7b4ed1724c99324d5348ab11260a0e59abce620eb72649312a54b3c67899ade0e59a42af3ec9c368aed053548539127a0a6a5159d134959685754c7b4bcfaaed85424493b46c8da6e506c3274b423542abd149391a49e9a96c85296892947c8fd14b0a728fc9e7a49d5d0bb4527632a51815098228682284acc856986a520af5b96d398974da8489a4852a52c116f414be331d)))
(br 131 (k 8 17 0xc618cc7b1cbd8313949c435bd7c25f1d1519787b8fc9d0f5b992b320c4750d524d797a1e931418eab26bd1c9689bacd675ee4e879198eb3c9b91f4e68a31ecf2cebd8cf47d677728a6acbe4e2dc8724d4735573331062e6675b0a535cc9979264e51d679455644997f272e6675315f26c539377754e4e54c28703494363a08b47cb3a0a6668add535c9af1b12e498931ed36344a14695211a2e63a97dcc4757243936c1a4c5151b2e4d1504c64bd1147d8e47ecf6323e8da4e88ccd6e1334dd7356e1a286f2c28a922495b6aab51028c76a2a2a6e99a5e8dd2454e7ab6a92aad0454e4e8fa1f6121a44c45aa2d486a924bd4244abc5253d50ad260aa31d295933b) (br 140 (br 141 (k 6 11 0x539a3270cf93a6ca2963514892953ab685bdb58d4694558ca2b061ac3112528b79eada86ae461a8e67853dbc5999d56d7) (br 161 (k 7 14 0x86b0c4ea6e274b516b61acd5b93936499926917d1b53d93a9449d4acad3c8ba4e2949b30c52adeee2faaba7ac3296b65f50d4f6d3450a561a8e4999ed70c125cba2754aa392f4990224268916b32956eb9) (k 8 15 0x54b0a4351f8bb0c35d6f9798593a3eb3061b3d69978c38ba4c5597e4a5865c941544c115f9bce45c55da7ada9ecbe3a4e467aef2f93991504b6a6f111179cdd68b330cf29f695de5eb7b0a4bd278ba6e26ec32bc5f53743672948a197c74506725de5f272bebbd166773161a797f53e4e33d2f30ac39b859982b4b0d2f8fa2e32acfb16b319261b05691566496e61ddc2ad0dbb98f2cd836d33c5fa2f4599dac29f695de5e4bcc78f8b351d2f31e6e24cbf0ee5998f85166b597ebdddc9cda667630a997b0ab7a8a8ba3e939114e49eaa2a0c756325f4f516675b1268b927c299e45d1fb4aee18294902508a533ee2a0c754f2eeada3e88a7297c9c93ab74512f2754a5992661ae66753))) (br 134 (k 8 16 0x1394bc49d0f61ac6499ec43d374bc7745d86b1a5c49d86a391f43d6e55acc97a2e26d8664b045997753467ab67d6542fcd1a6abaaa94d4be436d939395449cae2bcaa327a28a1204938cfa8b05792a3710a952ea260da4b2a9b214a63a304d55cccc9ba5e4be4e2a5452e52799d4c8e9ae475452732735d9e1a2c3474b935d6624f3960c6c13393b3d1723499354a6ab2b75793925a9cc9cc9a9ab4b2ac5995174c9bb9a4328f615ecf56c97939f493a6e9795590a5aa4db418d713b8cfb993633d7e9eaaa68d142fccf93a3687a2f596196d2ccc15cd0c264d1b6ab21363a082579af6126cbf34430d434cebe19906879575b3d8bf27ab093479554d115961aa66bac651d6c13711c696354cde6bddd2e2bc872e4559725a92a4c8ba254b526e22c324e8e986a1b25833b) (k 8 15 0x15523aa99474d52f4e6373d524b914967a5f431354bd0e284f68b8a52a2584654d6833d16a37a6b491272a4ba3794ab9618c129549285174687d2241f6c2a11122952a88b0d320a59d9ec8749c94c744e889276925467ac323a4a987176495359c7b4bd171bca49425cd6ca29125cd35aa2cc5292e59a84a0a4222ec322f4320d2e2852159ae56f1f0a9304b9295868b8a2b0cf626d0226ac343853cec52b0c9b468970ca46b0d3226a5c94ac3938a190f99986a528657a66619ec618a2a2d17a1a5c5c94252acd6ed1)))))
(br 136
(br 100
(br 131 (k 6 12 0x276a7504a5a9f5316ebbad62ce5e67a772713a9b94b5954d2461a448a096b816b4afcfe628cc742665e54c835b99e25b0d225319dabc4aa32a524e5794b33) (br 134 (k 7 13 0x54d739fabf4b47d1b14d4ca2e9994345d3398931b1a442668793d142aca7194bf93cec978fe0df4b46c94a4296906c25cd6126eaaad260ca4ca2632f1bd1f2673f8c85924f4b4ccee1ec9717d7ec312fa29194dc9bd2cbf9394b49d3745e624a6664a58152d551944bafe76af25e6795d32861abe3e8ca8d2457e17e35d2cee2d4a9246331d) (k 8 20 0xdac321d5f4bca50fac292a1f4955f92744cc446d3761844db58558491a2844aaa48a753746e762bf4d5b66229ec32de4e4dd858eb144bd175dd865151f4dd6652d875dd9747c55a52b8d3d372535f14faeabf3f9988fa6e99cc455a6e52e8ac31568fa8a9bc770627eaab0c9323e9bacc2554a4dc9a94a7f33bd927266a7a9425b292ad37a5b0d4526eafc76e649caf4754528a93cced626ea91449328b6f262bba7f33b196122eaad14a7a8ebccdd6f11d49d3155927b092da2a6f33ad85fd752d06f55b065fabf1d11f5cd37988b3c9aee4b51d9fd2ea6574aecc54513abeaba96b0c4ea96862a52712d9896660b0c514c396a963719)))
(br 106
(k 8 18 0x5fa969fa6e52a1ead25a4ecaf49d53aaac3070ad5f87d2b51d5a93329e99a96c3878935cc8796b635eca5d4d2714a9397e9fcce0ea1cc493a1e1069b2bd1dc18408f27d164892449525a8e93aa9618a9518a3acec5c9c56a4ea8d2ca913b93a6ee623a9307f4a952c328ed614b3e89a26d1256ad42263a369224e92a56aad0fb18ab43c5ba2e831064b8e687d8c3e8b2449224a92d54b0ca3ad896a6e568795aa6c1e4615aadc2b61e4ea6e9696aa91675fa6f279984c4894e95abf4dc2a512568b74dad4989870fa1c945f94619f274c48d55848ab32d2fcaf17e9ba5b31568ab4b5522a4308e24686954b0c41e76af26e8dd6430c934b99e8394b5552d3d87d5654f270539535d5d6969ba5b311594c6969bc756b0d)
(br 103
(br 141 (k 6 12 0x15a598ad5596aa1b5c5a9655ed2763d454d53a4b4ba3695b1915613ac3475175f8a921d1d49d6b0d) (br 161 (k 6 14 0x26ea0a5a2761e5fcc4112c31f4d75aa5a4c4d78795f5fc942829caaa9fa7525939ae4d58598937968b0cc6ba22e99a74b34dd5d4b68b1909bad5864dca2c655f0d) (k 8 17 0x25f2d2ce6bd0464cc9adb0d93d554f4c4868c3506cec78b528d1627cdc989270f16a87c1c8c89fa9f191375f5448e94ab711d8ca1e71ae8aec654f9a93726eb52624891e8eafc9b88eacd8f2763223e1aab548a3abea8a0ea7c648ca63414de4e2a2a7c65375067333141b693793939a2ab22fd4153d0f08b61a5f3741e776b28298a0e5166e8789bc3d0d99d8c39856c99174d5464dd3161ac64644d8e35d10d5596aa949d392333599d6c4e91e9485493a2cc8f4c92a56aac2c3af1ed4193a6a54ad498a3b0f06b4c44753a7d1c91dd2afe4a24ea89519fa6b254bd659b8506c25755594a6f2725ac3129ae891aaada4cd5a96cc49ba2f450b5495339ba8b1d8c859acf612c37b5c56f2325fac7454de0f4b)))
(br 85 (k 8 17 0x54d3324e9a98b311274dd339f95e2633b9797f0d31e279668b8a99f879a5933b193526c24aa34bad96152d7d0dea5ac2d1d46a62fd0f8dc64939679b8a7a1e9f97f174dc9b9669fa778351c9aa32a7a6f2fa58314a917cbc6f1fcbfb997d72d972d29fcbd0fb582bd52b7ab34bb193725e49c7e4dd275546357d2cbfad90f1832f2fd3f99c942467e4da3a5792e5989f9665fa67272a71d2bd1b8c829c9d244b246c64a92d422e91106a526e32ad3166220c9360cb316698cce4ab7) (br 82 (k 7 11 0x4ba54811f51f13787a5ad112945e5a5153746d1ab68af25d3a09d28dc63b1913118e8d25c83ad5a2a1887b463e16641aa70750c9747d5a29d6d04d0f48d2ccb4a793149eda469b44692e9d4742a73149ce6a28795158e20d278dab632b7) (br 76 (k 7 11 0x9753d4326caf4752506593a3a57a82b543c2351d5b50f8f9a252d3b1124aad450c955ad044bcb45356d5651da5937a1c3e4a4ec35f274dcacac32f47cafa5ad49f906598548da46b447f5ac9da873f4bcb61ac3) (br 97 (br 140 (k 7 15 0x1474a5174fc9bac2a289d4352d9490e8bd2c54a7e10e8be2d7f0a337a5dec438b394a2e4fd274dd0f45e97732524a545a5dac498a21674b9489baa4c76321a47e8a9b92f45e675b10623a5237a6e4a57e06294662b4aee9fdc496ca48745e97530d721b3113a488f251b890d6757d12e8d4b65256d3f224c126b3153c4fd8b4ed162f4305ab2a634490e94929599831b) (k 8 16 0x14d1b48d161b691b9acc4b09365548d4d4aaa369bd351d5a9371023eadb6146e1ec51123d89d25662253318794d11ab6a9b319ba5ad12ba9690f12e36cdd8ab682ea5ac5b091b1cd2998b5c4ee9e3293644ac252d55a294b94894a5c4bceca59bc7920e6e52d454a44a52f37506862534b9993750c26e7d408a298ad545969294dc3292ba513a9b89d948e44e9a21ec814a94d7e2c2b794b9bd35171354ea9b2929a8bd0e1f2529a9490e22e7614457a34a93465a26d734dc52d37554774b9821dcf68112e518814e914196e624ca33b9448d5a85f16a549ec93a6e8b93725a9b9947f9da5d7f0d)) (k 8 17 0x49ad4d1314ad234830835aa5c4995a59cb44661a1e40ecf6bf2623da0e8d25c98cb463c3d5a2350f21a87a5d8a49483afc8d11b0f4e841d1a4ba5aad11a9da289893abf43e769121ea1a3e129bbd0c498c6d3b364bdcd5b58d8f57e4e41d3949e6608746cc5478d8d113c624d296a8246ad4929a248afd0f9da6c1a27b24f0d13b3141d6a4354320d2d4b84bd0d5326283cce324cc94cee1eaf0a2ad50f31e4a1525fad61a2a6b52a6331d))))))))
(br 131
(br 106 (k 8 17 0x5aaa731525274cc5aa1e95a67254b499abf2127695a6e67a5e4ee1e2bc50a62b76497e2ce45ab6b71bccf037c3c9d99ebf276c9318ee63d8c5b99f9316e67c6c9da8e97cace6087b1ced2f33f062773f0bf43e766798ca55aca39319d94b73297832ce4bc7725cc5cfd67a598f6327e9799f2b0c9c08c652c6d2653d1f4fd2b2829296ab994a31ca5498b73d90f3b16acf418932a5272d749131a5854a9c9953ca52d6bec916d49e9629cb5afafc57e7ab6854de51f5ca63414dea71d) (k 8 15 0x939af0d4951909318a2744998a7f3ba9897b15194092f51c57cb598a733b868934be5610f2f534a0ced2b9b8a7a1e3624c431ccb313d466a6a2a1a436568de04236b22848da39924d2964592b4364a3052522e366367c744c4a12e63a1029ba3acf46e32a5232989225289e94aa10e73111b5096a87967254650d1269094b24c31676734ac629428ca06a616b4b4ee1a27a9898b410b3afa1ea72d54f8db263ab7))
(br 134 (br 139 (k 8 14 0x11d30d6117247586bf2862e527306972918630d598e94b5ad2b94c3c50d2b988a1cc58624f3f25d31272c34ae3b194b4a8ab2b098230d1d8794227f5996a644c4978e9319493223298ab2a3c744be9657a1e990810e696a9a62acca586ab161ac8a690f2747494b0d3b4b85bd855b4752750d334ee7e35a9dabc9130c619237128699ca49dc7461a86afd366206d8ec653150c8ca97274ed82c912da8896d464e19731e964ce1f518e92794899a36a1abec90c9998c615eb741986534c951e870f3425b527b89932d98b544cc8ec3d2d262b6a8a8ec655e50d2d46586cf) (br 142 (k 8 20 0x10f2765a8fa48a672f15c9598c3ea4c999268da768715f23eafd2d73a6893a674da390f2d4bf92831527b9d2c654653d9787b16a5c90a9730464aced647cc927e3ba4e9ba5eb3d2ec632464a8f4bad857caf4be32b9a7b4b2fea6262bf08d4956a9b4f4659d8b52fe36c30935a93d4cd1b26e1e5652928437c84c12a5929915e48860a633f2bc8ca7b0f49c9f967332972f25e99d6c97d4c4d97e32cec599831b61aac4ed6b4cd1b87897485315f89125cb34c6323474b6f51b4cd3b11bbab3aa6a733107b25f02812664ca852164adc0a3515c56a98849ad52e25d424c54d5a57e244a148454cc48d8ff69649314bd3d131b9a3f3b16f5b16e54ccd1b8789d90651a569724e6d9bb545591a5097e5a99227f5f24f372a30f998c32d533326b64dea62e6c5b1e278d79fab70f17ec9253379d937546562ae9ccce32cf) (k 8 17 0x6ba5a9ba644de4e55e622fc35ed61ec5db0aaf0f17343a42b3cb497aae92cde762a5274c53bb1957a9851e6e2ce4ec32bc9bced5926f31a18556a28cb5c6bcc657290b22ab5d2653357897dcd534cc3053299a442767d23293cc559ae9314ee66af12229ba962cc1e0577a5aba272a6a8f2743f2a2c2b8d2eb2232aecbd434de62286a6c9d594c6a624e46a86c10b759d1fb0ae65fcfd319d85fc9d3b29b3199b0e52c92864b5371619fa86a6a634b938b1b0caf2e61e8f89b97e5a993312e52799887cc65625c6d14b46eb2566dac30b72a696a1abe2459250e6f312aa999294c69650ccf46e5b279789ca434d5dc485865ccfc48586cf2969bcc4b0aa2928c92a34b4b67e48551144716790f4dcabd454398ca676d5))) (br 140 (br 139 (k 8 14 0x4a4c94d42668764aca94c9c998974c56e95c7450d2e4ce6228a8eb04972524f68699cc592af049a5e3a25d3194ae452ee629f2ba99654a4419731d515279984ecc4b949d45a188ea9e93d4d611825ad152927592a50e61793ab98b64988e95b93a949ccc53f9986d4b51d24452a4e2c29c92e63336485babe871cc9797f272bcb95154fa5aaca1a66a9a82584734e54356ca1d4c506ef2b989311455cd4b4352e9e13350ecabea524f54fa0a964e54c938e69cccc24652a2a4b2b8e953272a34cc49e52a9a624a68b4357b3c58539989573598acba3e09fd3d6d474d78b314b6a8b1fa58a7de4b0a7331316e647579161a5b151f4c6b64a5392731d49d4552ea627b355044094a2967b2927ac928a5c9454f6538d1929492792848a766aa2df46489d10264a6260d153d9aa835d26a9895729565a297d94a3686c3) (k 6 12 0x13da5a5699cc48da6aa088da672950497cd662253315cd6b2633350d8629452e673530cc9b6b3c559261836b4bc5ad25c28b5e75255492651d7f4b6182ce52beb0d6ead8496524ea6f4b56d9f1d)) (br 142 (k 8 16 0x4ac95b149992950586a99419d8a6d054b4a6573d11b236aea9a62a6b4129a8dcb656afcc49aaa2938a36a855d2cbf46d8619eab2fc98ad45fa628db0d6e1865f942559274b296b7afc949889ba668da533152497cf58626260894a4494d44558fa599af410c518ca33130696c3094a62a0aa4632de96d50548c64dd2d865985f8c74bc18979834bb98c5ace9bd2ec6cf059c6d37678b9d2dab5b19e55a6a6296e29a98aa5356acce4a1aa99b06b19374ced6c316b6a93f31e9a64cee3f0f) (k 8 17 0x95cbc154636ba6230c49a87310a6a451b98a662628961cd5ab2504a8fa8dcc4b92bea8a6a4ccb746d3598b3caf8fea8a6a52daa99b0e4b293249693328b414b63e25d4d49d3f4d4314634aa8a608a9316b6a1a364ed1b9ab0c12ea69834f5151b6194398ca413a94a36b52370f61a64988a5cd443d8a9946d2961aaca8a865ba1e0c6a2abd3130e8224e98d050f9a93194b3ca5a56a1a6a186b72a55e0c35bd052150d359d8c350e8a4ed439894b4ad4393b564b17)))))))
(br 97
(br 134
(br 141 (br 139 (k 5 11 0x29c29e0a87b444e69a15fc0a72938dd694b4d19899ebf) (k 8 19 0x20e6e4da3e29a4cb24cf0f6b50ca269064a916ab59855cc54d14f2259255acd4e09928e6eaaaac55ae267c6493952b56b91933d4d6883dd356911942cc41ee633b098aa432a6d2742b3c1ee9a4ee6267a8c59add7f110cf5fb545b96249d5953ca4a229cab265093afaca88ab247d37d3b363471ea9a0c4c8f660aac54ad56630416c1f11c835b956515592fa1eb35386aa24c5a867b07b8896e1eea6b31678528a93a9ecf2669cda57e12d88ac290ab36d4e44b5454ee22acc9c60c65ae4849110ad12cc90a72c15cc148797e2ccbf64a0a234c52b660966b749c6490290a224dcb84ed3d54e62a699ebf56c326b69bacc5fa1e82b5f0217e629ae2d5374d29a7b17d6455f5a5051ed56444b75f9925aacc2dd666bb044696a2cd935bb581938565d3d9bacc2ad0f59a9c43d6653a6cb920a87b5cc71d)) (br 157 (k 8 14 0x839ba3f1123f2f11b170c150c90cbd4e9b8931bd3650d3741c1497c3c13f6b0fc6750caa8b5cfe3e4b531a19ee224fcaad34a4ce5255190528b3f21f3102f9feda68b06a4a4b4d5b9374954919e9fa9a98a54912869396ec96aafc1829fa63294bdaa5895b2d63a50d2f4e425e4228b54890a1a14959cb060ab907149e5e2d4bf43e3a2d6b0a722eb0493cbca35660a49c93a672d25abf24233d4da894d33cc119e4f370b7abb518fa7294af6968bf4fd5b9392797c1622d709fa672d47ca29275454ba68da98cde2235d0f4dd4347e5e1ed2f156b39925fcb54343e2ec5) (br 165 (k 8 15 0x129414d50b32fe2247505445826adac2ccc58ea8aa7a3e6b9ab2f032c150f09f88962c92228eafd66192b32e582b71364452959ace68894d3462e2294acd7e7b0b78e9aa17e57a9eb7888bf26cb356cf731122162b329d6e565320c228afd2f6a93f2fc344c5b1adb1f27ea797f274cc465666396e4d94e6883f15c7b354998beb75fe0ca7892acebf5ec9f93a7f771373251912e4fad566325374648d5389b8f697465a32f8890f3241ee225353f5b8b56aafcc121ed10975b9825a9aa58ae62e182834dc26f2f66d8388ad6515495bab2b312e57a548793e68a6c3eada2de8aac96d5155968a9c5b9825aae60b43) (br 169 (k 7 12 0x414c9ad95656c6f43cf6a718a459071f13f47c9f2be22978ab43d8243d6eb316b1eca3889aa22d6b5bafc2fc55c66225198267b5c2fcc593a5e878a2cbd0f45d1f4591133cd551d294bed626f1133cd551d2f45eb743) (br 173 (k 7 16 0x96a6e12eb34dc83a193646497ccd4e12f9ba3297689af1109b88d1cd51062d6978b799c9d6353d66444c14a8b329eb74d897a672753d4eac8b7565726bc14324b5598b39b936192b3539726bc745c8c5a19194b5a317) (k 8 16 0x34482a2e49c93a4b45999314161ebf1829294788a5e8eaccd71722873768828cd52df173328692c3c50d46929ab375f820ad14a623332233716a878b5a1cbd6625d1d8f8a34a52f6ba2c4e443d275bab34382937415476a8bdddd470cf8c8bf29cb382ccc518cf51e8737049e0a8cdde871f889253551116a82a8cb71ee3a9b045acf835ec4c99e678883f44433ca64a6a98224abf3d854a32bf314d71ad460f660ace5eab222a3a5e5347b2bb3f3049bace3a51d4dc588cc74a6a8e67c452fb694d51eee1831d26f116b92733d054be8a5354f13f3048297f778899213260c1537a6c9c93a4a87d6459b3c5cb554736e999323d927a7ab32913f4dd0f35867acd1f45cbe876b14e43d665f9ae2fcb34dcd713735a1e828d5495475fd0ed62fc5aa8c7b1aaa394788d0d361af6b1ed2f28d5763))))))
(br 130
(br 140 (k 8 15 0x11b8f936a314341a364dadc1e54a47cba8eb0491923267275b54f888aea734558d272b693a46851ee8649c45c8c7b0f7335b893a24a2a4f231463da4ecf8dafc4e9565ba3623ac128d1b5ca9c9189d5b5415844ea45214756e27a5d475822f56d4f49d24ebbadaa28f71111b4cd3ab75facc63a3650c9ba4e5dae85bd0d2f253113e897a36889f545be84dcfb1b306da1471b10a289522e94ab724f2f0832454a1e4bac19eb444e494a6e5cd0d822f441d0e221565294e7b143bb93d49e46851065e91ac128e36d7) (k 8 16 0x2243d91291b557555ca4d346ad849daa6b5ab691c4444c6cb70714de2242946234936093923f1ba4b5c5b8a5525aeb313b48daa5ba3626b1b182225358da5f1f08552d1f49d438da5e9c9f5af3d0b74b943356468d822d1b51a7a60d0c60a5f276bae44da4294a4e87a4611a854d5435bc9aa8673132a0c9e36a584d52329686a31414857229b45584e611b4355d239492353d3b63adc2424da6a521cc951bc799e8da31d534dd291951ac11754cd1a3e8dabe8c7a6c4452848a928da68ba534da3e85d4d6fa515279693326b499ec6e3ed1))
(br 139 (k 8 14 0x1411e4a0956a2afcb54b4486b6a7912bba631b28a8dc8c2fd7748d312d6362229cd2e8b4314b504a2c8c2c56e54a6b3b9295b4ee6256d2d48cb0a8a91cec48e4a96a3b4b1239d94657222969958a13b50e82afa96bf4b54f1f0475214a56ea19aa51afe3eb92ce1319da968dafe4a46efe0f29694533e22bf088b157f25ad925a7891c444eacb0f4a44e8da122a0d347991ada4b85fa761f25a184a57f259e892a7a9aa433b13b92d2d2d8fb449493a2dcc18f9562bab6a5aa2a4f112dc296ad9c622444f625c8b1ed6e28a5cd6d4f22d47435f87b2dd252874b5eca5ae4ab53897cfc49eb615da2a4f5b52e7e9897343629432fc4f6875b09d4f6874b688a2a4ed12e424f435ba722b6558712de974588894a834592afc2fcd12e6b6a5c7e4719) (br 140 (br 136 (br 107 (k 7 12 0x4bca328b6b2ae428ce51a6c2cd3f4c50aab28a5757d2f652638b5ca4f64dcbd495572328a4d8f62f47b55d8c2ced6bd9062155626eab91d4c515374c51629d37b58cf2f537430a9316fa1828db696d4dc53a7293d157a28e5b1b) (k 8 18 0x91a869b2e28e97b1f12e919458f907372526788933f1633cd63d933515271eef62247b33d5649d43b58516ef33ad95b4fc3da521e5573125ea655d6b1ecada14b726ea2a62bbd0e96574aeafa4e87b5e99e5596f450711149da288fd1652caae3771455eb2a2147b5599f1d0bfd753794cc646224cf2da96cc4a2a63238dafc3197a949568d87b4c4972ad1b62a9c23b232ada764c7e26e399c5a764c5626a9d5f52d1332be8aa7af6860e29d2d4c94b4bd8d84b4d2319c418cfa59254a60954e9c45e9cd1b2acba2f4891f42897a319c4ce2f51d2acf64a4c95b83da745acc94fd0a10a4eaae471d4b448af4b762982b312db8b2a5f52d23652679450f659a1caeada9bafa9aa5b7125b290ba4a95e519526094acf9991f25b712fa96ca4cf8d8514a252a745d0fa2edf44de5243a3646d1)) (k 3 3 0x33c60c7543)) (br 104 (k 8 16 0x428e24ca7494cf52d92c8c33d3f2cd7e4b61e116654b927a98ab8c19aa9a96947374bc0ba3e85f46a149d9ecb75f852e6b8d2ce9adb52d2de1f1b989414b44c57e93cdc98a6b0f999271064b9276b92933d7e4a89b49eb653545157a6a8ac549e6f319197d515355b491d34a2a4f2d25a33caf4be462749513b6d276a729aa2ada96cdd7e12ab6aca9d4b51b2ca96cde1f31a194513a36a5a50c8530697370da2e93aaea5a328de3cc8c6287119ca34e8becdcba254a93165abf067d0d6d4c53a96a470f9297d145497125153ba18f32305da6831a7745155314a51a1c4a34e9373eafc62a865f49d4de6a92c3e3f11) (br 107 (k 8 17 0xc130a59d439ed0551156639735991c951f1359185498eb15752f92cc52d12326b1b92ca43153d1ee364ca5e2e4c730448d362b2b5ace855fa7a5ae6ea7c6c60cce4b1d14d54e6e9189bd348d5b55da1a5a15b53553448bf58585534814b8ada26669fcdc514acaa6bdacaa2dac55cfe6f23236918974fd239bd549b92e9fa674f16aa0a1e918b513639a5d4d1b5234fe6f436288510a51a94b530450cf62ea4e50d275b58242a542e846afc9726b0f5886546caeca56a712865567616a539568d2825da68ab2d4da17e5395687a346db689fcdd0f48e3a5547b4fcab96b1662205434a44bac2a7cdc5055b93a6eab1569bab6bf28aa198f2d43c5ad7ea396a5dc60dad434be1e96ccc25c854db122fe862ad525147327f3762c8e4b11) (k 8 16 0x11d50c4a4d591a872546c57889236768da4652d2912e14c1fa6a7e289133b1439dc8e4a1534de768ddb52727692cd52398c4446ca0aa298c8d2f50e4a52cc943c54d45aa85ea9aa756ec22247b0cac943edb3b08964a964ed7e2ce1f1b15b4e54ba293b231675fab613aa2afe3e9790f5849fcb5459991f2ccbf17eab12ea58e74591c94a994d4e5214ea362e3552f54d48d4ba2a6a52cc943d6bb68b55050f48d8b25a4fc7391d164b4313ba28a38e8895a4b325c9928eda6047d516c232f6d5149da36a3aa95b4fc4d906879475fd0c4d69a36ad33b2d6aa91dbda7f2392cdc99ac29ba8a4ecc8ab69bd356d8d953555459185fa1e99a464d51d5ab169d1cd6151491946ab92cc622c516e99a762dc7f6aa868d88dc74bd4bd8ab9)))))))
(br 89
(br 149
(k 8 17 0x94b5cc9262938bf2d4264b1295425048b5f96acf8e85259e8d98e9bc752364c1c2b4b767c64578d726d276784a5214656e5599e57b263b0d0485a28fd151952868a1a8c87117d364668e52add5309bd060e90a1a8ca722956ecf2ae4e11214eb72a54293c1c97ad294c35198e84fd0f4be829093f43d2f539169988f2d74f4fd2f476324652f22d238f8909f458a9c90a2e1a1d4499f49725a6520da2b721aab5c8c12332f48c9a8ba529465b4955260ecf23231a4e4d96a4caadaf05)
(br 145 (k 8 17 0x24a9b892add730703173550c698db5caf929258e93149c98932a096a9ec74474d7af91d5baa32583b3c4194b5ec52a6e3a4757b1915a152d768907608d763a4e8e88c9a2929ae8eafd0f20e689ae8323a6bad59e31cb55288c96a63b5cc55582763a6b9459bc6425d374a48caadaf2513792c1c93b157a24ac523f312ba2fe3b1911da2aa6639070734441d1d41956a528268a0f275bc44232bf888b5c75310b58ea331b23a4cb1d3783b245caaa1c4574b58e9af49254b9266ac9ae45d560e5355d24f074f5a249caf16eb9474d72d467a8ad117e8ea2e32162d716ea69826ba52b915183982a6c763f05) (br 161 (k 7 15 0x1ae93aa6978274bd5fa1e9b16ab5936af67883528999aebf25d622fc8343c8ca8241c9d1b2956f1110d41d1f2bca588b2446e233517e5b86b94acf8c97a8d82dccf93c353712786cc51b2951f64ca453d1fa59063d94b1acaca2d7253d5951cbbc9e361a2b94d83e916b9106d1528a50ca9b2bd0d6785dd479996a57c9d7e26e2dd1daf05) (br 165 (k 8 19 0x41d1f4646390e47449d4f22e66274d1304b146d36145afaa7338eafd0f25d6e57841add4a17f0d3155611d56e3257a9e8dafd3747d075ec4423a97c1c9989ca228ccce3b0d5b853d1f99c7412255c4667274d4af5f88ea4f0d46e52c92328e91b1e48eafd258882d68abe98e9bc452524b1b83b3c589562cf1b5545cac6a2a3b1923b4913351d5f83cf44cd635ca4e8ec7c93a7a51632d107d99a3a475494d87d34494982a6a73335cc356e1332d60f272bd1d679191c49b232accd5af05) (br 169 (k 7 13 0xab49ca55b91947cb73157b1108ea4e57afe2249cbf2be1ac921acf23f0516b88a0b070489633134458a94d78899e0838cb5cb92a527828c933e1a19282a1f0d8e8506bec92d4bf0c59ec3c93c160f1b) (br 173 (k 7 13 0x1ae8cb3c4ccb54663b0d0243335b99f1d2be1ac94d43454f4dd25434d7678b597ad7315565155f29455c9d6e9793133d1f344bf2951d1315597a86a3ed78dc442671d3049b5b93322cb5678539369992f24f1b8cadd725f88da6f271195bae5a2237272e51d4be3e49d3547daf05) (br 177 (k 6 10 0x474a917f275ac888a14159e9b25e6b21a4394a6297233cbd6baac133275144f8b567956d78286bc16524a4a56490d19ed78885ab3cbf16b264a75b98e265412d59f0710d67c963b1b) (br 181 (k 7 15 0x32453d6e5f99e4d5ae6892729ea2aceb935e3224eb78fc144761a6898a19e4393e5295653b5e328fc445f82db5f61e82a6c9d3d2fd474de0a6499f0719e4dcab3142bdae6289bb5caf49d9f1943486ac4c909fafc7e222e4bf4744fcc75cc353747e0a444d715ebf4de0f33) (k 8 18 0x83c9c67cc51d0c920f0f21f832fd6e3d92624b194d5072dd9e3247b16d0f979194d4c52dc5f96ea9bda2c14ab7459ac0bd4f886e2d6ebf2d6221313452535e222a4b186afd3510d5fc748ec3c869aea167893c1c5163286c449ba0f3982a6c2dd2f868b724e8eafca519ea3a6256a5e8c98ed73162235d7a24f0d314a5648b92fe0aab0b72fcb58382fe1a8fadc8faf62203ecbd412c4d1a78a09634f4ce0e8fa8a13983a1a8cd7d2f51e4eb714f19b24e9ea3c1d6f1d23abf12f318f60f72f2d49955b5e0a25f274a453ca3c1d6e5fc74a5648d713753daf1133697c1429f6d4dd496ba1f19494929371f63a21f1d415362fcb543d2f415196bc346b864a64b55049ba1e5ac963a99c1d9f1b)))))))))
(br 85 (k 8 17 0x5391eb76a96260a449b33c92a0a8d9368e88cc746a92b31125939114ec93b551d98c6c46c5329e3a46c6116ea78293329e229b8692528c6097a92c655ebf095ade0a08e9b4adb18ad22adcbd8b88cc740a260da479285554b6564c52b237174a57ed52c423229d6e8ba14b56092f0586ae408ca9ab90ad93aaf25ec651c956f2b2fe2e4acbf648b72fe22c51254749391b5455f8ea530d4659e12786a32cf31cc5232bd888a3535352649b49c49d19a98bd2e4e64193251c6e0ad708bc451b93837c448b4963a57846d7f055c85bc452b45cc96284953256b3c2d4a928c58b125a98ead929256282b64a5aaf4838c93311415af23) (br 141 (br 73 (k 7 15 0x105294c90915f9622fc3047b2248f5a57f050b727d7f114d9930d09b5f9722dcb117e53a6ca582a4618f9284f27e3a82a56bf2b4a76a993070b709d972c11ed6f0548d3652b445c94a2f429ca124682c1d7ed54db1c11d4ae0e9b5f85fa6e1a26d07295a2cf) (br 77 (k 8 19 0x18b235f97231c1c15bb6cc5a23453b8f8b586860a5268e76b72629bc8c3aa7d7e5ec4449cb94eda28694128c8b5ad234ce0e14393a3a9dadd230b5869a22e53b5ba469f1379da46bd5fc1427688ad298afe1a5688b0bdc94b5504bd4850591906a1a66bf2b60ed50d5444bd5ad3e031a3eb5c1d722e61a24f1f435a253e330510586b544c5a25fa1a8cc456ea70d198a3e868b929cbf829054457a246bf6ab1c50ca348d823456a48d625cd3344491c157ad71734cd1d4ed4348dae18258b5d33829191af3188898a4e9da3a92afe1a2f493a760b792c8ca38eafe0e4450d56826e95afca528cb16bc148ca8698c449dc35a2cf) (k 7 14 0x47d7e4fc44b13544342c49f83a47055b90745d7a16f0d2a5aab904c56e9b992bf868828a72fcb564ade0f1d2328f85cc160ea5082c1d226890e52b3c314d14890e10782a3eb72f5722e54ac709b95a58a6aa1a468c8f31141d9e14a53a325ca14589ce0ad7))) (k 8 13 0x2d7192d60a8b9aab90276b692ade228b992c512b0832bc9bada4b115b81074552adc5b962b912b5bd642bb455bab2af82b444a5364895f46492a3a475378cc457a2e5592de2e465111728eade0a17b1d45d0520ab94f92923b1145daa45d0764afc136d188a2e1cc978289593683b46328e888a3290a2f312a24ae331d5fb3c136d1304ad1519ba868393b98a52cf88a323449d3042bda2a511a96ac49919e58ad60ad7))))))))))),
(br 130
(br 144
(br 98
(br 95 (k 6 12 0x26657a7e248af070af399c4368819691ac12644ca926508d47d27608c14492a2ec8d0f52d3353211a9551aac4a96a1778d468609774d3687a47cfa184732eeda45e5a2ed9b1b) (k 8 17 0x12aaf29c64c5c46e0e41d4649d329f26a41ca72c88b93383ae48113383a5e8bd4c2760f3724eab09e9cc6d3e28cab146a709f4eabd9225c9f0b957c9c8fcdc5792f1741b2c12e1b48d60a7ccb8f94627ca74662e45d274dc4fa1654d1b9792f9b9198ba4ec157aecada0e60a469a94b1bc51a4a36a2265b32ab27e49555a5977531074ac894a8b23193e1744d40ae4a7a5e91c6e9a4ac5ca37854645c8f28c8e24c9357506f14b8b0144a902395c509b789512652a7d72a994b4e4738da7441ca53053a6dc6864a6a16ad5bd5d41eaea3256a7d16a4a8ca39a6e559b6da2b61bc59b7ae451aac5bd5ea589792ec15dd4c60a4a65cdeba1258b94997a168b09742d4a2772e9fa7e5ad7))
(br 146
(br 102 (k 5 13 0x1668f20cb13290a38912cf2ec479865d8a99b956a72725db2c4c96a548bb8d956bf) (br 150 (k 5 8 0xd71752b2044d8f22eae42bca75d93723cb94fa5626daea513ebf94e5f8a56ba567d) (br 62 (k 8 15 0x41cbf27e9bb5c9daa79b5fc9d95ba18bb99d645d9af4914983949c2893d967f391525292b55126648513250a36907ac85910591a8a821b55952825d1e9b97285aadb44de0e30e7e2fca759939d28732a6da4b8da4dd3b52464db44bd65515a91b0dacb2ecd752ef49da669b93f9c85da0493326da1628f4dcb6c6cb942885d5465aab6d52eb49ba92a19a19c9bd68485266a1ad6db9d12735d1741ede41f1641ea641cd79bd745f97635c6b97f2f186c5aef07a98b5264a54096320e29a32d72ca99cacbb5541eabaa5116855c91f35e374d) (k 8 18 0xcf34c9ca56598e2b92ec791532ad2a3cb24a9224699766b9d455a6e5ca945ca14559522baaf25632aa52a1516ba56aea556212b4ade4714c8659826b9a695176959ae655284dd745fb6a711ae959534dcabaea545f89b2fd076b8bf9c9777d5a9b422240d4c5f9626195e6599e59aac95c6d2a23695448e20b329cab64a54ba174c68ba9515e69976895286ba54232a4d4c95c6cab4a9344d53e6ba562e9c56a2eccb1ae952cd7223623cab46dae46e56950be902d74ad6a13e8f2ad1b4ad2a71224db4d))))
(br 140
(br 102 (k 4 6 0xbf2ec8da0e51acc5db2c5f99717) (br 62 (k 6 11 0x54d6f24e29cb130cb9698c95f90b6b8bf276df070952cd721395cad4a5408b330d3aa314d47d7d5f8d3838c348daf1b) (k 8 16 0x27cb91354f8b295906950c12152ab10ab4ab245595d40907428af34d2aa512a4fa6a6494ab5112187394acc9192cb4a8ca3a8b91739d5b4c3052d3516d75a8535024591232b5cc342974156c1a696213e57c6c6523c64aad2a46c9b23cab2cc60a72951954a0e29adb58529a389345f9a655a556a075a98b4495f4812aeba6d0cf41c9f28d7225c60b4ca32e54e2e48f5795649d1713983a36cf5993520e8358c4589a3ca6ac2972529264ed2a9f14a5595ec9658a1b0a49a2e9518283a36b361848e8aa0a6a28cc9b7a164d10232cee45d5460a37852cab9195ae9d09727c9b609395560e4794e1645a99c4a8ee75126c789637a7d7e19e83164b6a8253a7d9608b27d722e4834db04a724ecb46ca35d83aa5446c9d49a7d868d)))
(br 92 (br 188 (k 7 16 0x6144d2a4a5214a791295a549ca220cb392568aba927aa857a2e4593ec1182851764fb2d1141eba5775a5052f4e4515279c8a95d98329d3f5dcea348388d996cf23e5f93e4ba6ec117f5b1112a4c3959112fcc34fc1d1b6d12b7d06795e588f2954195220d1630a5492a32b3caf3a875aa8a72be5615545a364bb3caf30ab9a0ecb4f8931468da7260a5438a7dae9d) (br 170 (k 7 12 0x29467a4e539166ba746199688a345fa3e7d1ae8f9272fd1f6584fa4e59a3e9d24e8fa358251dec1a4891e53a328ea47d1129c5390d1a3e8a42aecf4fd7d47cd74eada35eba3053f47d1b9518d0f52a1ae8b2550a2236719e5f12460a2d1aab) (k 8 20 0x1954e5750bfa73a52deacf349a2e93a05f22e0f813e8852d76aae9a5b285993e7dbad340faa6e053b9c89fc1cbf6b9777d06b9f465bacb4968fa4d8a51823891e539568895e618bf65a348894b2d17e53966619f53e27e60afc60a228db3c60946a70c1174a92151130d1a59d4ba6911214fb0719f3795815e56cf25ca72bd7312e60afd175d92b214b52942b2b5a690a88aea7d574223071952a859744ad4b2d6bdb46791e4f907194bf53e721234ec1cc0d3cbf6b842afc6526d764b47d26c17eb18d51a3a92a3ea7c2ea5ad717ea6982b9966bbb6e748393e216b2d35c55d5ae5cc9b5d9814b55d9587d1116351a4a94a234a5a68fa9f11f2beae539414454d83a6f2b17e67ab62fd2b8f88d1d4b528c854ae6e8baecae8ba96b5edb9129a35eea9ca164e6ca10760a345d1f46bdd441d6ad2d36db85))) (br 182 (k 6 11 0x33cb194a9f0851b4b35357e46da65359f2b1325894ad710a176ba36a9ac90cb2fd824ca22a6885574fb55) (br 188 (k 5 9 0x49d1f18257d3554e7242a235d23f7d196c291226f2f12ac2aaacb41eba1aeaaa729dbe99b49) (k 8 17 0xcf30c67a2e51aec61992668c92954d46d9e28d76b31075cd2faa99222fa95db2c176996690a64952bf0af30d3a2ed4ad709d20465946ab13b99d4cab9aec9acf1b133a986be06379127eb5d9450d2b8dd669aca981a282e89b9c90b452aca8cdca6e2eba132cea9ac91d48326ed70838ca5faaf6fc0a7739be8732145191657aac8f0cbce8a92c4c9429351477d9c8c932e2213e33a9cb30e2b16088394665ce4c119711de8cb41c65a14a5b041cd4329ce22098339c689350c93a3f7d20e3bdbe9a9d20e28d074285199671104b1d267235ccf60a235d1452c8e21bd321cc8123d821c440b0511ae88fa6a3461966649ae574a9a75a62057e7daaa54a0a76a1943a691735e365bd5d5f5371f430c9333d829ca742cabece53a468bece4cb33d1f41c30a731ba6937aed252b85)))))))
(br 139
(br 141
(br 92 (k 7 14 0x10b61505110bc94a43ce70a8899d19495a2897d04a2d2559446da8d17e6b8cf6156935c6bd6d8351e924198a2a55f2d052da3636722ede70aa29799aa2209f9ce15454d6c22cb394bd454d69228b492a65a9d) (br 98 (k 7 11 0x2cc6a982bb1465dabc64860aeeadd044f4fb2c27d4a5995e61c1c41c4592aa53054614a9f2859654ca320d235782fa5ea31fc6d20c9f618af5db5c68c93a548650539524b250539146bbb095b48e6abf) (br 146 (k 8 17 0x50c54b5b395256128e2d4a5b0b12bc86d6940970a9ad070212a6d176852d46a90a489624a8b45a92a3d16a4da89355057956551badb49cac256551b6974a4adb9d6345055924eacaa7392dea5a4e565539c8b564d44a8a738d4a8a92c4aca72b53e832f02b68f45d9ae9c941d89b4b5181a0ac38d52941525ab3d0d359a466798227b614e5595254a525ab2d0a92947124d9e4395e2bcb526aa95f8bb2fd9d61d651935b50996cd) (br 176 (k 7 14 0x60d4b2d2fd7d1322cd3a2ec5952535529815645a97e6d114449644e9925a97e811965897e9cdc4fb3d12333ca5968d733cbb176a59e8b53e896afccf25a9b93e4793251aec49ac45d93ec35b51a2d4c34e89a8fb6d2750aa1) (br 182 (k 5 9 0x444a52d4d528a1aab3a232b1966bcde7a9aa5426a9eb3d8510aa54fe92a1) (br 188 (k 7 15 0x619664a8ca38afa5f5129d13a469aa13e64996cf2bd2a274a50af6099e6498658a545919661976656b8648c128d3e54a544ab557e15e58a549d354e220e8d11ba50949c9b438a74a5355433d033accc3679625190e579764bd355f996cd) (br 80 (k 8 18 0x14f515352caa2a829ab3451d7e95989a7cb44f97664a56a0ab2525a320d3719ca332e7213eac97e6499e65ce45f997b1389390952367381595894c8bf6acf418935703493126496a6ad45595c67a13f9ccf6cabaa6a4e5714d575273514e9499693566ea4b88e241c7b294cf48e729aa8216aa2cf46acb4a3ab6cd1669d13d8393d919cc61ac6b2a0e52ab691a3543a4e7419e599aa6f164b196989264712d4d59ee444d55b66afa19e61d8e5a0c9c4d4549565b16059d189594de68cb253e97393567b85) (k 8 17 0x4b41be5b6353d452c664a566bd2c8519b350cf5669227d96418fe438b3478cb23e0e5253720c4fa8e64b2d12274c32eca51627d6b85490e4f96244a34b55fcf41f4bf9e964274a92c59e32d5e5f9ae651aa5f9965245997f11449ae7117ea7b16b28d335c47b2d434e91a1a69f23caf0c32bd5251ce64ac914de72cf31683a922a52225a8e12e561c4452cc874f88b28ca964afc649064fb2c528af2fd3226f5156582104590a558d26721865addd391bd3588b5e7a95))))))))
(br 147 (k 8 16 0x37ce465951978d7284cb9cdbc276738b2a260aae97923247a334659634a19cd14097408dac130cb34e8bb5282c53a46b2ca3264fa4e45190a4ccbc5993ecb50d8459986ae86997665ce4659775727eadcbede4be8263440d757db08951394ab3b5d234a19a332e733d3368b192cabba16979324bccb2bcb3132c34eb14a2a6a8cac22335d5849ce15352e9614e52fc6854a755951535be8adb2c20495aeb051a4bc97c64fa13ecc89faea6a40d84a996ae49ca8e5d98656dae1765fb0a9aad4851774bebac68cb969775967a81b095910aaca72206c2a09f440b3254b12aca832d5cc9410243a9ccb2e44394658932b3043a054e2c8ee8f1b4a95d85da25191669532c4bae5a62ec5dc8d2b619612e51928f254f42649759aec929023152a36a44a3cad7e2ed4b32cd321459a862ed46495a665d1c5d947699bd3ed5) (br 159 (k 8 18 0x29cb32fca334ca4ada5c98a9e9aa608bf314b988dc45064a60a236314a13266b56925846a96abf4454192829499b0a8325444fa4dca319489b558a3551123e9ba4ac128d72495415c4a356542bb182aca2292d1c458c24956b4be965d8eed72866aa6e5bd8b12ac2a9ed529e679af3731692525722cb374d43eb0a53d475cd74c5226a79715f6925cacb2d636c20586c67741edf5d15362537ae934a98ca575aa9b9b5ad161b7cb433d07b7b34c0e342fa7db1a76cab02c68d53165a54d3766d9454d6189d464a09d6aaa747069c4edea7d7451cc34eabb8d0bbb7b344293aba91aae99b0b8c867c4da70c189d843889989d4ca9ade606c28f10e618bf2ecd333e26d516561a26585ae67cdca5ac2a4a4a2ec9734e269be2c6aa26a9a6f4f31ab0d667b39) (br 162 (k 8 17 0x17f4dc9a89a9539d5cb6a2cabeb5aaec659d4a8ca52d429d12a268d332869976850d44d166bb49102608a4e76bac6d841615c9439dae9794a8aec6561c6a34a48326d3b5af6919bca490c32c6f67a0f572329bd2d2ab08b326ec148cb223433d6969aae95388cf41d2350cf45bd65a4b34665ad17232adb714d6c22ecd70bb4af3ab6b54aba965fa9f2fa48a9244c1256a39ae9d29497a84509825925e8898265182509c67b2d) (br 165 (k 8 15 0x41c54c956915350547c2acabea6a9d24a53d2b5849ac653bad24a9a9b430abadbcd58cac24d4b330d8b8d2924095219e83c671a8d31e51d655ac6a94b8fc28d7d79254dccb64d9e34e0eb48699ae67dbd698993757e9f3d0bb508e2494fa33b53274d58c98acd27a3053d9ca8e2569eacc92946ab9978523e97d6c97a225c946a5113b098592a7ac15d89f30423c7bb1a56b36197730a4ad85a4a252515eb96985a99b2527b111495c942d51135da72a3b2c5cb059e2948933c31462228b29ea4ac11b5af2d) (br 168 (k 7 12 0x2fcb19614f52531672af2c665a8e17eb795e61c8c62b04b095ecf9cd5c2fd615f6c64dcd591865c953d3559e3158209944cf4a108f92a5e4ca22b50bf92a6e44b34265232c2c1408cac5352cbac25c67a27ca730d8a316dad596aec53e7a9aac21aa8996a4ad3) (br 171 (k 8 15 0x65a5f4928f710b94f5a66586aa5f494f576814d452561409aa4e91421d0b5da56a393c6a89aaed63b0b12b8a8231622591a6629966197e2e49ea82d55d98c6292f509b46a91e658d54bd426293a7724a9eaa413ab914a4cb04a96594e2851130241aa6a1a46cb5783ab056324447972af5f89509547abc89aa586186a710e61abc6a992bf518a713251a84c5081c0a276f23c60a4667b54aeafa3e9614ad5996ae4a95d87d2fca48cb4e9aa951ab250fa1832b469494965a4e89d2352a54ae5a739) (br 105 (k 7 12 0xb9585253542c5722e6fa2e6c232961408678f64bc95196a9f42cca75252a5f4e25f4fa1aa7d196c225c9518cb32a5729d25e8cab2a794f44d3a496c254ca1c4d4f6acf45ca7a8d14153cafb08cb28c95a8ed54e563a48a514a60d4cb51966ba7495a8ed59e8b9182a0b564b2d) (k 8 20 0x49b5c41d4641aa611ec141d269189d3356653d5967987390c5dbf0e19e91dbeea3148d2e582578b0dbeb22bab8b1b3d5a5352a695d254126aa3a6e264a323d379ea9359654acb46b7e2ca9ace9b92f5652354ca9a46acce4accdedf13282aca8e28e97adad267961524d5292a9cbd11b7db44dd5b9ead29a9535b52ba4a82a3edc5c9aa9beaca9ab69b854eb33d292adaa6a0ab28916d9ba8291d84bbb166bcaedf9316156d695667a566729a97762d2b5b559a4a8f8796aec5d847947494ed475064a18f56d23a4a8ea0aedaa2ee222bc5c8cd5f4aea5ab951afc5752d25a58a8d82b497d83a46d717260a22cf28e9baa64b48d334ca2935d30b5950ccd958a146522a0aee7363)))))))))
(br 89
(br 103 (br 131 (k 8 20 0x58c4968e97a22d328a5ca824f4a3a74cd8c89d33616354cb19caf91a2266539544aab55372e64a1f449545a99ab3d27a9d15ecdb386913aa2973194bc4d8df23446bb330952e55e6996f1ec6714985a2292972af99cac1973d5cd7f2e5255b52a6694727cc90f66994b39a482cce475244a499ac9548a9a473927c91a4a9999a9bb275a0f6913249fd1891324cdcc838a44c915e9fc78c927ca9a46a3b16aca9f39504a0cdf0a28e4fcf4cd4642969265ce6f6465370a4ce52a5a9ab3d2974d26e54db48cb36e22ee57d2ca94e4a2b36571b) (br 101 (k 6 11 0x14f47d17331fc4ea5a9c92aaf0892e5395491f4dd5d28f4b5148fc253952aec24b754ce8e4e4282a55da7347a4c6c979624f94f3395e46d3a46c97ce52b35) (k 8 18 0x5352a3e99a870a0cfcd392897a5b4729d379c892a9653a2c7334cbb848979131cd6327e6a6713953e92ba937534ac0cecd89cfca093e34962370732ee329e86696b470cd2d68f8747e4a7715c51d5f4bce6669763367e1ccbb33692870fe5499a5d85c92b4939cde368f12a51509ae8e66693717666cfc95d751e0cd8da1238a5b2f11438a7cc39a834ccf6719a870e6a73dc444bd4f0cebfd1d37998fe4cd2d13e88cbc96d3d1f69949224b117244a6c5c99a44a4c1b5125ca72a95d9770669d49f152bba389f2ee6f498d82391b33d1ca0845a549d69a6e53ce4698ce3fa7c29a9b5c99a4488f34d6a2e552bb9f899a965dd9c5d8bb33892c6cef470be61a9c5dcde56d5))) (br 131 (k 8 18 0x2de85a5e88a573f06d174e63a8fa2496a16a732b8ca66895cf54d3368a12e668e74727d2b6accc9c8e63f96f498734f8a499a6ae05975ae471b2164ed0b95c9c2df534ddab10c930739ec7cb7b2e49cae362bf1b9f92e2177d564935acc946c3393e5fa3646d4557cae4ec30a6ce63688a664e5274ae5e49cf64e52f4ad2547d2785b4c2bc64c7c2752e9f9994647da64651fa592347e8a18691a1c9f8da4ecb) (br 95 (br 147 (k 8 22 0x1823d8c5489a6810a14650259096a9a8192cac4967a09f4ad478d9456a91e55cf67e1ab252e846e7a62a333f2acd53693f256d2b54fa27292cf7829519abcaaaa91254655516146e4b2ba68d56696118b2b96e6446cd59e96ac6855a5525a685dc9519554c566a5a16b251aa55a565785066e65af505aaa29568d92d6089f46d4619d1b28e577b06d57caf9e94d8caaa12ad528cab6297f95dc42edaaa295657d238d9250ad1b95d9c232953351e495554f5416aa8a5582bd1e4e56124daa55c96575d18a558c51d4b54b4cd8da8b35) (k 8 18 0x5bd332ecce5bf4f234ed0b27c5798310c399529cccd0b2ecce46caf4ecc313833ccc33b2e9fc6cd32bc8e0d32ed36672bd3b2bcbca2a375f1a642c9f9fd3c1aabb9788da8a6aaa72f9993f8589c93f2f2b69fc4454a644465e61a16a9b56ce25e92c6d0b44d2327f33af8466cf39334a9a7a1c2ed0b9fa664cc5dcfeceaf85da173f57d0e2233fa7ddc4c881609463982064a2ecbd1148daa42d1e246d523e9e97109b78abbda5aa9891b55535166629a9199c7f5be3625aa6ab63fc6e6a46d45958bf8bb25c8727e5e24ed627d46d525a99d4c8590997a6a95a5a8f5144bc8745a66ab18221d8a5a91123cb52b27d5367212655c4ede548a366c6e7f4714d6a8bb9f99a446561763d9a6d54bcc196854d3bc9a7d231ab2f2ae662be670dd6b4fcbb1764fa1d971992550e559a62c6734fd1e371f)) (k 8 20 0x9529c9d25cb795296a36c30a54faaa336b7a94a964b2c21d4a285326090b6691ebb1969293251a365d9a60db254e51b4f8d515cc52645b25c8d982af11e0d5d9972a0a123563289cbc9792c5718c43c8c2665e47a7d4ebb021c66258ae31cbd3b27d4e85b4e7e29c3f91b3055ec311953b4e572710e3b87719a875788f23692abc478f7359388723ccd027a83534fd2b6a827a56b54787560a7d762bd1b1cc8d99c4f95c8d9fc4fa1c4ed3f2751c57a3c19aaf4391e52d339ba8f5365824a8caed6f338ee464cb46d2557d3593a7d0b04b4e65da7ca91fcce47cbda6244bb153a5af6b192d275a62e576a28a9a76cb2ee669aa4e1865ddfc679fa7d2e1ab2725e4f92321c9f6aa2216a9f47982bb1235d92e5789f99a4e17727465339ab2c4f52b4cc9d4fd2d197274fb4d4f1f))))
(br 84
(br 164 (k 8 19 0x32c8d85cd3953e5a95ae5aa2db1b1124a9425cb553646cf61731b2732d4acd525f2542d1e1927726e47123a399d96cf097c9465c8d9e97050972cf8d8cb2e52f2be4a9f12d5664a57a6e89a9c23cb997a8a4e67e2665a85a561565ccfd2f928b3cfc9fc8c4cca334e7e91d1c174672168e32c67abb3e36bf048ca55d9925d5fc2edad961a927cb99697ea7aa2a5a8acbba90a4c9332ec9f6a93d334b1985bf96334e8f2d52e4a176d59f83568eaba6ecf1571ed9ec334c13ecf33b2c21c42d1d9e9fafc52ace4ca7eaf8dc7c5b636aba161818d97499354c49ab239e88dcf64aae8b8cf6a25552b19f1b32e9627d5542d2b1224fa571ba291b9f85fa8e952e4c357c554c95f99e58987234ed2b4bd0b1478d972336a69dc967307) (k 8 14 0x4cd1125e9bd749c912cd1254a96a4e93288cf49299b5513ab6a5ab909d5391229c895f9072bc165912267abf4a91b28d07355422757247c9528d2f41ca0a6a9eaa31bb686ad751b0bba39b58d4f4cd0a1254a76795e8388f2ad1b5f90720e7d4b573390bf2bd9b4127a66a5b1192cfc5397e2473d4d5110d59ea8288e449ea22595e56d4a82546d1f57f3d44896a7253b3d2f49caf254559072253f4b636bf92861b3caf5049c94e92afcbb24a97a3f6d5084ccaf9ca23252ba88a344e64a88a827d27488db492cb5732b))
(br 149
(br 69
(k 8 18 0xaba728d9234cca314633b66b9896a8d268da67471564ccf625926772464f9262e54699a9e7e46d338fafc0debf3b94eaf0775f97227d1f53b4c4999a6097648cd35f8af1aaa108f5095658afcee48c84a378b5dc3753c5da6e8e142d52745c92a5099ece23cd526c96ae4671576a8f633d9cae23e9ca5f8b0d31bddc6090a8fa5e9b2bd4ecf092ae4cd2d4b199939254b9578af0e6a2973334fd7e07d27572668b96096a5fb3c5faa639a4ca32be3633d4742d3969c1c27582678a6a7b1141ca6c2d259c94d4269625f094f68a4f4679265593aa2c267e4ec33cab54e4b4753cabc2e5a2dea58e6c1976a1d1c6f0e61ed8351cbca39534f54760d63298b52ed6331b3e36d7)
(br 64 (k 7 16 0x3f9324dafc8303ad143eae51b5fa8c1ed7e8f24e99a9c5fa3e4794eab18a2ac935f93aaf12685b4c1d5a634cfe3055ecf0734ce3e9b849d26bb19c93899c9d4fa3a5e49d2f3da0ea31274bd8229d2f3da0e735f95e12541ebe55a8e85c9ca3cfc28d825fc2451c6dae41833a4cab26e49aec7f2bc836784d9af3d292950da4ec65a69f) (br 59 (k 7 13 0x16d20ca723435cbe29d37b38ea7d0cf41ca53ec944693a11e5f9b4753545acb64a9e9c434cbb539ae8920e6b8735f8a35db14338e63f95e5da845391e1573f1467b22449b05235fa0e27293a36c3578a32ac9d515530f6559871b6b8479aac320e3ad1c23d7e579ae8fa7d0b6989c8c242c6d9e95) (br 54 (k 7 11 0x589767d19e5787d6bc646ba2429b4735d278c87d182899288d2ae7abf176294e62eca547819c9a41a1556a11aa1cd7e4dd76c511b54c33b557e0e6bf23d56578bf52c27dae5f9fc4ca2247982af61833c6d332bd9e17e4d8cb1b17ea995e52a3c9d093a7d7e61b55a695) (br 49 (k 7 16 0xa334c27e8f8fec324cb551e4e99a46a72ac9f9a62ae3618283dbd3f93b5c4e67e6990b51cab93a66bf1a63fb3c33cd32fd2a30d8a35ca3a6b2724e85ce53303d6d4b55152a529ab3d23684db4999a684d749a2246bb04a511b445870733d1a35c8cc9d3318a85a67392363991e6acf46a85723cd52a8bf2eca5d296a42e7483a969fa136d26693a0f5d3e89fb5c6bafd2747e5a41ccf34d3a9f) (br 44 (k 7 14 0x2728da6630d0b93afc0fec351e4e99a9c1cc8948d7eab1099fa4e30c6f51cab8db5c41d263058685b4c698a13fb3c93ac6aea96a2a7e20e729985f9a667a54a52d4c59e96352d3f4cd3927299a135d11e2d5098d9ab3d0f683a969faba84db4fa41ca514acf46885b5cbb2fd1f106cf96a7ccd) (br 39 (k 7 19 0x1f52d274c904696b4d6149d1f5554b56d5c91241c7b6294d5b63223cd550dc42fd2f35cbb33d07a394742742ac87d648b92762220f470f66f3251122d745f9ae9ba3e678f613b1b4ce0f4919f3514627d263d93f9daa649e161ed569184ed3e55a8c7342d5348dae27ed727d2f47caf15e8fa9c2be3707139514b955525838f727618539aec10af4f926892ee37a8e85a5f07698af34c69c6c57ccd9e95) (br 34 (k 7 16 0x3fc9c48cb951b5cab182af10b2ae4e20ec351cab8da66bf216d31a6578fecf18251a0e1425cc9cd729d3747c46d865fc1eb22ec5194e8f8a73f35cd3133a693a96b0469906cf41e8e5347d0e66acf55d2752d8885acf462a75924b45f9eccf9aa7ccd) (k 8 15 0x268fa96adaaaae46aaf2b6a846094ac546412ccfa38af978af34dae33e6e50d4d42d3929a9fc94d59383258657c9cbf33d3383d744b5729e907628d55087d1d4c53548d2329daee146793f51dae33a3e33d1f5383fb3e6e2bea3c6d3383d242750a628ea10ad72bd1f34d4a35cf6274a52159f3514628ea3938a38d8d54253f13e24e8e28e17270e73313e24e8e97c6d7e24e99aa6bf5382c74d39a46bf0be1ed7e3791e1ed3ea3558478cac1272b946c49c3d1d52655afd5e212d728b070c12e51e8f8479cdae4f97f2720e2253f5f8736bc6c6ba6e494c12264e97a3e1949d5393e7f13946e0e44a4660abd8642c5193a579925ca245f94e495aec1294a4a721271b5153347ea6a3a1697c1da62729fa36d30d330e367f20e2e46560abd9e95)))))))))
(br 79 (br 164 (k 7 15 0x4ce8e61869ce56dafc6c354af41e6659cd751e372f42c29a17e3112eba83a7ad52e66629cc334caf41d3d9c94d4f6372514797cb499a3683c7c51d5b0cba3b3cc0a96d719f378d82ed81b3a8e9bc6e3e236baaa31f4be4b35) (br 169 (k 7 14 0x5fc6c8da5a88a4b2f53c88a82ac8b6b03671dd3d275478daa2a2a5b1f25a8fcdc9995b4ed2f54533928cf848d72bcc3839074ec4f57e67a0f338ca16192c317e69ccc92cb5078f97719e5fd1c2d4b914d16619a657b5c6ba9e57986a5c1e373f) (br 174 (k 6 16 0xac93784a669cc952d4451928625ebba6a9e8d3a3d8430e13814ccada8699d4428caf30ca734e76a3a6e67ce64a1519dc9d374bd474ce0e8594757d432df2f42d3341e324bd1917257a7b3341e233f) (br 179 (k 7 18 0x42c5da16a399e9318c9da8f6320e8d90b4ed26ac8a75b59229e22c324a4f60e8fa365791f5dccc464e24493649d1f5391947d1b4a91b92b4c24ab6a325c98a5a94a3dc6c8caab094e446d0a47d962d11b4dd6192a323da688da6e9526ec5196a59e85cc6d194e9615b65b35) (br 184 (k 7 16 0x12747cb093b1b232b09b4584db6d0718da4eb0cf462cb429ebac6555585450d58c8f69a464da22262a13615549cc651a35c6bae4c54e8a0a6b1910b93a3697a7361c695f1614664e99ad39124e83d6c99a9cafcde7a46d094bd0b26719b68a3b0b1142d6d47e5b3f) (k 8 18 0x17262a3242519aad358d2aaa8a8b6d17262aaab6a34b0adb2d14a16a595d4fab685a9f67a2329ec9d1f468469665a4ee1428ebf29caf2eccf49ac623246a7a96afcaf12653b3e661f4a53243e91eb52acaf2e4bb5191f0c93e93b1969a04a1ae6999a618a64a22c30cf92a5a85a228da4d1917f3324ad3d689318c49dcd6318ac334f0a0d330d2db0a22a8a8325467326d047972a328f1b25d7e8f8bf5594e5799e495094bd1146dae1aaa293b1947d1b06d6ac95a6952362166e49ec2aa8858c9721ec42b3c515a919254b95298a2d4912c45aa6eac81ee3645a153fb093f52d1f4cedaa111ea516d8da6ebea548912f5dcd78dac31916d658f6c53692728e67a965ac6c93cdd61236b0a948da6eb0b167a33d3746c4be36d72372747d3a47c8fd84a15b65b35)))))) (k 8 19 0x2fa9bc94c527e97c644bd279c90631549495ae464a54885252244a8e54d92bf2bc62aaa2fc9b92a92d705650b49445198d88cc6d119cb3c9a19f471495550a189492ab7aaea8ad71ae8f99e830f2679a6c90e888a3693ce462aaaa4b5c8c94a62a444494e4794a67b245a0cf2bc9b1b47cbe97d61a5e526a69bc9497a3f1926f551ed349986bc6d09a6db499a72939515e5591ae9c92fa3d245cd85a4a96c9db5193163646c974fd279b9254448f5b4c54deba6d17e9b865cdd7d939539982bce78117e57c9d4b8dcf457a3e47d1123c9c90b1b67897c9ca49439ec6dae9d)))))))
(br 132
(br 94
(br 107 (br 154 (k 7 12 0xab10fa999454d6a64a54c5257371122975b3dc6c46e32534854a81b4cb3f0811b47532a5d4d07b2c56a64a564a8f12a4498b110465624b4d2ab24c4aa7d2e1569751c36a829327e7e1575b29c53a7c933d9194492546646ad) (br 150 (k 6 10 0x46497a8e32a47251253e913110b260ac2a2a7a8c858582a6c2d4736e32cbd2392ab444c9fcdca75689fa46ad9293ac5) (k 8 19 0x44444ab42f92b0727e4f93f6195628ab0a6ec115b5b192a295632cfca2c1e5e4fc838cacecbe8e15a5dcfc4fd5d4795a9727e95abb0709f64afa5aac2c194949514aeace596425de92c2a5c5252a5164289962c185854d5d97a5d6357c32cfc9fa66af13f3065e5795abb46e472525e2d459244794645a94ec93e97952448752a2af2794a919254c956d3483883a4ea63158646d5615e7b2acc32ec44eba959bc2e892928b560a0e8118aa2aca9296b592a695a7e83b265e352952b52124a56992accbe9a27e93cbd1b2530728abea4aada393f2bcd34cd1b27ea2984732ec494b59f94f60a9a83eb4ca96a92e3c83a37852de399777b153b792e4bce7670971cd3e559872120f2b5762223617d530756722d825456756a548d8ad83b16833d))) (br 93 (k 7 13 0x59a253d4646aa7ac51aa9695a62a7a1aa56a24c59a827d56326c26acbe4a24a8ca7b2f44492a7a8c8fac125e15ab42b6464bd564f99c4f512958fa8c95a8f8fa9c5389125c8d1bc5711b97a432342c9356832a6d2729c85926ad60abc929822951944429a899292e8f3054e26c53b06da14f2546cc1a484ba6aa892da6a7e529832526a6a9836d5689f94b2546d1114ed50a744daa88cb58b0f) (br 105 (k 7 14 0x23cd52b4855bcb790a671dd4712aa4a5c494a325492ab64bab65e9babc216ad57c9c4aa32a7895b8ac625d5726a90c9d5a46d4524b5d26ab8c9c8da5f49a38a3d263e25eb395afc9298257858a7c52a6caf5692d28f255257f0f094a6f255153d24e4395c6397abea9945204f64a52557cbf49895464893558707) (br 95 (br 86 (k 7 19 0x296b7cbc97abc6ac9c92a530f0a7a292a8986aa8a8dc64c91964a4965a51c4bcbe7b3f2ba2171932465929255165b9929a2526ac96ba9e99f5ae5b8f0c992a7a96e1422d1224aa2cfd664944d44cda83dec5768a96dc44965224b299f92514648cfdaa8dd9c929259ea5b2b14546e4a4965a9ec849da4646d459792fa7845a3651cfe8e5e464c964e1ec8925e1f35) (k 8 16 0x26b546525f354b40ce1ea065626d0a5893f41e1e29d92244af236d2b7232a5b2b13f5595e8dc3c1b44d6a9568da7d13251aa0e60f3a994a369f4ad0f15b3ca4453b264a09f2451e51c965a7d091d048d6a94d3566aa284f8f5630af1ecacbc9129143c8799446cf3b920e1c92341c8214af2c90ce4f87ab592a543252a5a83ea168f12e955f4ab46e4a13f4d5056d594a0c3d2b6a925a284fd3e4fd695361e95b546adf4a6a7e5361f1b5166a2247d96c648d93f9492b1464bcfd49a29454a507ae8a4a4a6716444a4a9f24a9143daa12342c6c879664b92a3c92948b54be993110d23c922a39a83c922d511a2a8f23ea8e5ac512f9395e4b88f51493ca60e4fc892572f41e3623e2226ca724cab15e99a36a58e693cac9f58cf6079d4b82c8a3655a8a952532508d94a3655b148d9f5473d)) (k 7 13 0x4fe8e4fec693906314954fa5d1b18a4a91ea3062d1cce419474d65649c834b89551a9c20e832443c98242a7d2e8dc7c1255154e9aa251925451b16564fabc12ab52c48727c32a32a7929196a9251ec4fc7b25d656aa4aa79a9254d6924665a13a4f94ed546d2541d8b0f)))))
(br 89
(br 103 (br 106 (k 7 13 0x656690e3ea949d0b13e8ea3490219abc86a815a92d1f5320dab114e810fa993885559abe8faa52c92d1f4668faa544c942ee9abe82ed0ea5968791b4411a4711d47d66895a92cd1f512194929f5621d49f4acaaa567d4ec645c5855da36698979cc7f0fe4c8e6d328e9ba5ebb9a8978aebbae855c872b94d4d52d574da554827f4cc5b5412c89922a6aaeaee7e136bb27656ad) (k 8 15 0xad23cbb119a59771b4442ec9faba9ed84b0a7b2f176aea569ac448cac34d56cb45f9292ac9e1b52d134591f4bf39896a657609ed319c13e7e44da61e9fc44cfe610d390a364de6a730ea4788f69d74b39354866e4d65e8fa8ebb135574734387346e42af568a712d1b47d658a625a651b4a11f53215e489cd5d12f48499328debb568b54fd1e8717626aad1f4e694a368391eb152c949f97620c9b24c4d9cc9d26e4ecfc5593b330751bc874d906449424991ebb5682249356cd4162ad9ac949790e7b8d897a46af4cd1b83852c9622cd)) (br 131 (k 7 13 0x1234bc8d8ada292f9eb1446d3e27cb129e7691a5ed515aaa8eacd2429589fca51b4855a5158a29a9f5b45b53e6d57427e7697ab52b6a86acbd234ed9abf11b1958aae85aafac51d4955754d368954e8af4fd2746d9a12f3f4ad1b6ab0c6a92f378f6d3) (br 95 (br 106 (k 8 15 0x15549428c999392e42d4143833ced3f3f049cee4e8dd249fa5249e464faec5da3642e4f2b0ee4ba4e439564f8974ae774f13f91a564fd2b0fe7661d5c92a9e27c66aee92495a1306562af2d574ae9f492a32a4ab2b6aaf4d12a44b343892a49eb64d64a89ab67f472dab082c4d356cd6322b456cd64a495274fd3e26b255d925ae896d1c3e86d5d5b4cd18aaeada3e99abba4869a963bc9557516572f15613b4be927d0b5a4a4a6d4b53e089a4d34a4cb4cd5d89746cbb56a571f) (k 7 14 0x25cce6d27cbb236a28f44d5324d46440a6a8d946a12421b485a5e4be8a8dc864a27f25ae8aba8e93c965623692cbd459aab44a64a3889312b40d84734a56a8d9f449e36a298d12c3d485355552b11e55a6a94a36ad92a54608e622232cfd214d6522655628e36cf44d28e91a8a92ab47d8db142b444d857d47851c66870c997dac7b24cc324b238d88b23c998e693a54939e48128556cd)) (k 8 15 0x95b54cd18a6a99acb2d426ad523d299793e91aec4adaa27d6ad321612196a9a9ea6aad3265e9283dab59a25e8c942b519a95274585254bcc965a22c561821e5ead25a2695aa50ad97a2247b357612b97c94952a64fa169bab5a6af06aa5c88a7697ccc85c9d1b4f99a25643cbc43c8c495196a8d562a7d7625e91cb456993250ea40b3448d5a6681c53d32a36873258a4faed5e13a268da4f6aa32e5ac50c54f92a53c9465b3410f3f4fa56d56184fa56ad25c9504aa7e4ab529c2c4951e53e958f685b55a71f))))
(br 144
(br 64 (k 6 12 0x33c2564a1761ecd67a3689bcbc9342cbf4ecfab52342259e2fc7d5acb49d14a2c9123e855afd2a2ed96cd) (br 79 (k 7 14 0x4baaaad24f3d15b1915d12988a17556155a2d6da4ed419ea932d11b1b436cb53d0e655a7a3d388bf46cfa21e93b4cbf17d1d6229aa77372a66999e8f0a35f9ae4fd3367aad1b5687d4f497a76888bf9a8eaad4a844cdc8f46d4b251ad654a58f94e4d61e939114952f83855c454123693cd4a2a6b2f42dae25c6d22497a4b076182967a96c7d0f49d7615a468da60aac4b686b1a669aca497c6d7ec5) (br 59 (k 6 12 0x47d2f48d5b2d19e5165e2eccf858cb52c94538ab21c6f24d0b6b89912c6f21c9342c97c8d7e4bd0f65b1446d7e6799683b345699224d0b8789342d235f8c920c7561855a8a8dc949d27ac56b9a695) (k 8 20 0xad12f2475561497a7e60db53d56cb421d0b24ccfa981c59141d5a991a4791ae8fa0e679d4892168a1aead55a362acd341c44b3d4b2512f8395e41a1e1bc4452eab24c97a4a60c2dae21e8fa5c6712f4b982d715691a9d7627b29246731aeab46d7ec50ab5797e8399ecd15a9e855d353d12e44a0e5895e5a9826991b5fab64a4e887b2c55b254a43d07196af0c14ea4a3ea7ad711a268fabf62864a9c8393746e1ecb2365bd1b48d56bf66a545591e6991f27b2923ccd2ad7e2fcd3838b5678ad1a47915a38a7aa4a64891f48509925aab9792641a16c56b85f88941c9734cbf56c94a52744f5ae5fb145392e838ab5fb352a6317e5589ead497a16ad275ae494cd2259e2d5a627abf30c9e8bf34e33351ae9ab1435cad34cbf5a8f28cc952a6d))))
(br 149
(br 74 (k 7 14 0x87a9c838ea4fa8c7f129ae86ad768a3695a5a8893047d216b524e4be0e44982ad48e4a25255b14ad9e851b54ab4f51b66a6abf19a8d9562d291b349d515351295151b83b14c161abc41e4a52a7a9a96ad325255a364e9079e89fa7a2ead44451b4a5552d46560ab45696b0715a5a8fb2392a6ad7) (br 64 (k 5 13 0x494284592964a9f9e8cf0babf3e925464a196ad48d274699862243ec657ed515e55976cd) (br 59 (k 6 15 0x1a52d919118589ac8e5ebf25b1f43d0711b23d9a4693a23d6a6ab3c4e90756b5c85b4c34ccf6564aa28ea5aa6a26ab54291a4649b2b5aa4e87b08d5fb05076294a9f) (br 54 (k 6 13 0x28483a3ebf2acaf34c5693ad707349e4a568ea33e6a162b54293a46867982b12bc7952892a6abf30daa30c83afd8a9f) (br 49 (k 6 12 0x495192848923c9b27e8599e97a3e334c5a38cf48e0ebf19e83b4c67a1ebb20e6796ad7069ab64a2c46b2eca3528bf294bb30d8a2352d2b5aa9a93a9f) (k 8 16 0x25ac518a5ac94d5176cd0a4aad0b5f8a72fca1678cf42da66b92d0c12958b5d4f87462a5a6a99a4b46296b2518ad5336923b0c148d8a6a84f94b2520e528a54fb1462b56ba41d9a31048d8a3196867b555d8c891cb565a496d4b55d5268b7113a6a99a1aa8b6785095acf49d4a91cd4335071a51f5f95e6b92d0d333d3556c94d51495fb153e450d730cbb2533d4b58a1d56592875174ad315aa66827cab1eccf48d5a42c945757ed53348a112d52853d16a42c94858f65fa4661b145f976cda48d512396b1496adaad57496a5e83b3462d16e212f5699acf1ed239a93c27d5a176ad3a851a7ab52fcfa9a8ad5750a4688941d232ecc3628cf528791123e8c5ae88b56afc27d7ea36a85395e4d97ecf2ed9a59))))))
(br 79 (br 164 (k 6 10 0x24e67a3ed517d32d633ea9b2525a9ea8a27ab59286f64d3350d8a52cbc47d1b6ad050b11b4650a46d2d49d325191b2958a25abf4dc8cb3daa46cab24e97b5462cf64b35) (br 169 (k 7 12 0x2149725a9eb0cbb5a8b54ac949d0936792f6489d46d96ad12f28ed72984bb5cc64993d61976c510797ab23c96230cab43d2ad517630cbb878ac9269dab497a36b527456cb425cbb43e3244aaa25ead92b559e34cc912eb52752d2668db15af35) (br 174 (k 6 15 0xa1c94c3092ca48f19267aad4556cd42ad6f5148123d966097e69986952349d24a97a8652ad2326b1987291865191aab28661a767ec51294992561946a1867a22a1d55794966ad5) (br 154 (k 8 17 0x1295fb0a17e6d1ed37250db19094c957e658bf52d272bccb9f85a94264c9492d55196785aca5452ad2e44ab46488da846797e69ab5195acf42fd3d464da4b83db4ccb25d5a44a548c8af2d4cf2ee4aa52745b55a8ccb433ccb0b52964f555683695a96afccb30c29e964bb3cbb8c804f589024c922bf30cda71224951818caaa1c56aad92b5435499284b59689a4e8d74ed0f2fd5a2fca210ad743c354734bafcda1ae8797ead1ae24afa9bcf4579276ba7512236a7a5ebf2bcd73d90f2ed4ac5) (k 7 13 0x569652f2549d04894f11304994a8c3c2cf450836aad454dd8a314814e94a13a55aaa52b2c47afc49b3d5b2d09328d3d4b502c28931364ed42c336849a866d27785568a324cab2bcc315657996ad4a9992558a47ccf52c94258333d936318bf51d26a199352cadc9d464cc935393350ca35592d5351929a96c958615b3324cc36794107d97a52c2c943ea5ec2b1576d5))))) (k 7 16 0x12f4a4c3112978ab4b84baad1e4646526c6a8ca4d98aa708c92292b554e8961c3c30e1e4895aaf16ad30668e693b249143e5e659235693f2248725c919a334e5e5564ead1554955a2ea44668ba5687b2255658c3daa49c28f0f3259aa6a7a56cfc8921e939a67b48e3619250c94c55553d49e52a2afcaa99236893d353f25d5524ea592f3d2b456a4eaac8d6a4e95d2533d0e242a758ad7))))))
(br 136
(br 150
(br 107
(br 94 (k 8 18 0x1132175713590a7a5fa27431232796948ea629569b6cbc89c6c2a67e2a6621f48d4d4752d52e1951221c9752a3c448a76289152a6a27f2f27e69a3713484bf478d4574a9498734d956494735d87346c61a5da52ed1e3f12e5292554924548e64b97621c929acbf17eb92469fc4d5a5312e399525d92f654db9563285925c942ba174525f355697443a425fa5e8588bd4c872fc4527e91cbc8d17f0b5699c91a568b92f4849fc4d76d284d8c33f4c489b78452d52324a6d4d489ae9c42b6522bd1b2787a46d1743da53983cc94b54d45a8e68f2ac9eca49a94ab9ae844cbf9da4685d5c54eaf2f25e90a6b0f25ed32de9ea533f4b9ec23647a9555114753e8485131e51e9b9f64a98847a9490a27255689b2948d2163792342e42973284b936651d512c1) (k 8 18 0x559725da2c3e972a927c859554bcab28a97c2d3b6143d899529836d4f6421646f2bc4e4b92ed4a43a2c994d445a6a6d8b892aaaa293c479566122e959cc974e497b0a90a73354f85d92e699965f9cd291454d666578dab924a57a3c6797242d266554ab49588b27c5dd145193eaf2662e54a348584511622d746d8b9369a82fe4a5685a4da6a8b4f642574731143992e9c81eca74e67eb923c732aeba575399593d9085c23d399fa429b4d53e067a3eee4dcf5615544193320d46b919467ab456a6552b512f25eab42d3b9088da6e5caec6126a91ce62e237214bcbf242b0a8c908f47322e37ce42e47b2ac919fa5c9797e9ccd53ec5))
(br 103
(br 102 (k 6 11 0x45d211ec929327d08f20d251f46914a5591e59245661ec9b26a9584ea4a9b9aa979fccc9aa4a4d5259fabd52ad0b2c2aba9aa2f19) (br 106 (k 7 14 0x5d62f7122c44e2e6d0a72fcb91b62e811a68d8ad22e7e2b5762b672b327e92ada4c53d99931d084ecf5552e6eaa924aaa89127e7a4f48997eb98b8b91d46d2c89eccc6d27c369071756d7415a834ce7a296b94f4f24cda15fcac599761e436a7cb6a728157572102b9196c2aa84d5556a5d513555524893a575551731944825ebb59923612e4b0aa49f105195555b35) (k 8 17 0x5cc84a9242aea26b32262ec5d2b2265fa5e34c554b214f374fd4fa5937210a7485723995647d7469ae6b1c5d2b2425fcd53e1229acdd7d5852926b1b23c90a8e44cbf8b9cc28aaa9d53d496429fa569aaed390a5949575d599175753526b1b4a49b97e0db174ad35b08931b4b2989941bcea224aa328fa1d4654d4dab926a928cad0a3d52ad2aa4fa2e958412e4899088bcbc872aab697321a28585525d1049f173219aa7454a628c937274a95c899aa55a13329d173d982b908736b0a54ab53e2b4614fca92ed39598b92fca92cc5853e59952adae88c9e456cf4bf958c2ae4218825c8b96a52b55696ad1911055b3d908418a93d84156d843289a56c666ab5)))
(br 95
(br 135 (k 7 20 0x2f4a9334c5494929192b4baa66b932c99c96ee5dd25d7892a6777de925d08b935473c9a5c4b98b855a40b45697a629652f5b2526589a9229f2f52f4d0975ea56314b92662e430975e9528ba573117a549172a6c29ab0a555754d44baf4d55c8ad4d4adb54cdb68ad16abd3363227f775b64a22c9f0ee99a172b45e627b26a56a4a468910595ea2e4fa6aad6a8714958a892568b9252d642c1) (br 139 (k 7 15 0x4ccacbb1213e9729aa7c23d6646c44cf68b498c621caf3b95211e8de858b4f88f46d32ad3160c14596a54ab55e4caea8d15ba28d3bf8c3a3a56bd2962ed71a29024c636cd13e12e34ab4891e491d088d27c5da9c91c5919bab54b8a8e2a6c11c47b5850228c972ed396a93994859db636c5) (br 163 (k 6 15 0x24660ab6a5d4c6297244aab351721124bb142f92eb52b53e9a85691e974cca334d7a5cd673352b4655b0a44d17d3114598dfca2c95662d4cb2b4994cd533f) (br 167 (k 5 14 0x25e13563e6661ad73f4fa5c4cd659fddd5726aab93b9fd545ae7ebb0abcee7f392672b) (k 8 22 0x24689926b315a66aa424b2f5693faaaf4858a5cee5e9f26a9098227c334a95690b30d8f4beaa9c9334f97687047a5d665e93e570599172f4ccbb438874f986465434c616b5a76679fe1c9fa3627ebd132a9177214d52fa702ed0f3f4cd1bc39dd2b296c38ab27d334ac4fb0d6b4ed232464fedc5e93f979fa9cb8aaa585195566a145a5d55259084f57a59952c6ab49d898a7b5d4ec40aa6669f1524faec89afe268be659729eacb559f93395ddc30ca71dd33c7a9a85827d2f3f2aabfd744fa9d7a0ad33477c7a173f5497104fa5e7f551564fa9cccadabb9089da9e576f0b0ab49fa9a6a90aaa9c89298a6a92fc6a7c57a76c6ab4acaee91a775527abba772b4e67f6713927aad8ab99cfd6625eb39a92f4f45165e89d56422b49fd557f5ea5757)))))
(br 135 (k 7 12 0xd52f4ad0a74f9564962e85c8456eda60a7ebbcbc5eb348c836952b95aa6217a9b2a4a7929594bdaa668a6a7e8b932871ac4fce3213358ac30a1cfd179799a595352a2a6a9ec525e61d54cd49642cb0bd4965e10b56d549bc9642d3) (br 139 (br 105 (k 6 11 0x29c539dc538ee5e9bc5f5fc29ca32cd5a30d769ccbc264c3539fc16aa79fa5e870b3568ee4693a4096a106ad4dd2558d2b2e57aaf15a538a3acc49b2d4617ab332d0e496429f) (k 8 17 0x2eca31224f89f4ad468d8d5304a326458cbd6152e224bd9f8da529829f5db145d94652a3c979165c8bd478c63bab4204a92f49f9f9460a5c4cde61dbc22c15aa5aa948894649928d025ccfc4695a5a99a549168f2a63053f898c161cbc399869f5da9c949394ad8a182c5294cd2657617ac32a48b478459529348d5a31572af11e3fa5e4f89aa973927e7e334c557a3624a98972295128ccfd7f27ec9a32a5cbc335029497f4bdaa5c84c95d1e971255698a6694aaf27a52d1b97a422f52b51a7d76b325e53d3e0935693d9ca8e97272a3a8cbb9f89fab54f20c2b48bb8a7cbb4e547a584990259cfc9f25ea7d2d0e2ed1e2725693e8b22639aec9fa8ca39765693f4b538a5a7ead15a9f23298ce452aec5698b250872749956976cd5789aab4c530c0e6da279229f23e36cb)) (k 6 13 0xc5334a915266cd456afeaaa7e91c841bd2390a7e3366a236399bd235e9524853785956235992f53ebb0bd42c9f568bd8c8bd5c89f27ebd928ad27d6ad313e9c976c3))))))
(br 146
(br 135 (br 94 (k 8 18 0x4fae438ad4a9314428e6458a5a6a4dd7447dd5a50e6b7a153e5350710297564b79ab315a88b1ec735693354afca9936544164f29534ac146586a727e989365453f4c4c161aac9ba3e9498a5592f30c61a672920e9fb3eacd4d7eaf0f6aca2e54d565bc93232a72a58617eb1d0d374c6164cd5397b5c4d4c9464a8ad65e2eab210aae87b55324b59091935471224f266aec5793e2ce97a1d214d9211755a4fd0765483a6aa6db46acc57ed3) (k 8 17 0x22eb52552112aaab1495a2e9a88c9526d2158d5d436c853552852d8d9aa56629b5ab6d0cb2ecfa2e4da48454ae44ad075c8ee1c5366d06b97e539c62e4fc644d11e62d774f992b18bf8b8bf95a427d5a8b91ae5397e649746d2952a2a4950bf4f9964994e449225292a959f412b5acbd595c92a6d6ad7469aa6979262eeb6a632f2fca5a5e579ae27f5d4c56d2bd7e2d55532563a8a54979568b9a93f4bd5927e4cafcaf32cd34f92f27cbf19e57855b5c732bd7e95958bb1a72f21cae87321cc52653e54afc233292e48f356ba958b92f32c606dea9d0c679564794aa9cd53f12f548d34f8b5304c932d2b3790ab4b393730e9652cbf252a58c39ba565652c5f9869558ea618645a86a9d2d632ef679f8beadea9d0d2b2a6a8acb3f90d349aa7e3556f679960bf4aad46532642354818b86aab4bf32d52cd)) (br 159 (br 144 (k 8 16 0xe2b516a953142a7655ab7236ab59ea8a51722aaab41736517440cf56ac89b4b28b2aa3539eaaa7d1926285154e95d54a2e455b8d1812679951551645535956a3c992aad342d465634ab2c6c0aef65163606cb3527a54b025dadf452a7555688128a27d72ada693758d812c6bbd95750b55cd35553e85599e5dab45d29a7d4293d5fcb29534f545535ae1a553b1ab49ea9ac929b551f52b7d2aa2eb3d5554d54461aa2aaa9b6f4793d34cca2fd563033d555519b8bb554196fabaaa2c0aaa89176b7a7b91a297d5d54d5e55123f555caf410255aed6a5355195951514ca5954d54592cd) (k 7 15 0xc935c33cd358d5a66d3725ca72bd635d8ab1959217f5d25ca741d4da3acc254ab1eeba9e8655695d52851df5aa66aa40813ead4955145294eb92ac5aafad5ae8d52bea3d9d910ab3556a8c9932f568812acd59e93d2969a9f1911569f5f922336bf6484bd53356ba66afd4da3ac654c5ca7c54d5f43a4655cbdae35d3727cd547d76bd2be33d99bb94d3368f2b)) (br 162 (k 8 16 0x1ae69c1d5f2da6b976609a72f17641d7e6b860a477f97883afcd727e8f53069ad469df59117d328bf33cc128ade147238d065644b569ade51e6d5a45c1e96a6299ac332c1a657df59156a9a9e94a66b3ec60bf28e7683a6e97d5c51aa6c6937b1abc5296ad36b862972b51e5762b432d5a6696451a54669940f4651d485254c52f792314bdc4aa2896491f4dc9be4460f22bd2ae52d7a47cd750d374bd832b723b917a44d44b6afb811434bd7b59576ab21) (br 144 (k 8 18 0x13b5552b2a2aacbd43107ae933b291fa68a8c5d07135546db2f47d922ec7a1d485254cd3174a30d1f45d2f41d6a14e891f4b5254a53c824cbd4d4d543aad4c5790747d1719295afccb16a52b5d55a99944298a668536a7a91d56a1e8b5328f24d6aa81276a194d47cada871741ea6216bb30cbf182a6b5d075e829b53abb5ccf47d0740df4c88ca4f53564aaa629b51956a4f4a8a7ab5325551552c8822d6f2388c99e9955a41c5dcf445eca33cbbbba76a984f34ca723d3eadbe85dc7c9e95b1722ed317b0a5821c6b6d741d7a192af25cc32eccb66cdc41eba2ea9a12654552b50c1be9523699497d54555268b0cf35d6aaaa7d5a5548ba9ab5528b19e57d25f555e98ab9027e66cf30cbb8f97e25ccf26685a574d6b93328cbb2be5eab) (k 7 16 0x17669c7d4725ea39a707107bfb365da8e8fafc28e64cbcaf83a3e1534fc1d7b3255f55c54d7534e0f4747d7e47d475d9292acb910748cc19795f5320e9f4dc83a6f7b6b947156546a6d747cb334ecebd14d15a66a9acfa395b5848c96ab92b61a7192d59ed554e5e2eca6d8cc98fcd4669a651cab534abb3dae534cf9b8564afa9afc27d0b5fd1cd316ac899269b3e0f2b)))))
(br 106
(br 135 (k 7 13 0x60ca44bd315457a47d31be8bd705854e71a54cfc274a92b4bd978c34a8f22a2bd5fcac5c922548c34a98a254ab294a9314b54e92f21c3693a955689f94ec525eb94c42eaea3caecd35e8951559fad298af56d5f819f195394a952a44643d2fd2a54ab56166cd425e5fa97694a4b5988b51e6c21e6da4c53954d350bf34cbb5eca430cad4a9075fcaeab5d) (br 141 (k 7 16 0x2ee7a4f5474fcfc9ea3298adabd4ac4e67e4fece4aeae4fe8f350bf9896d5e572628ad2d42eefa2b4bf468f25aa7e7b171474f9522cca9a8e9f9f85f947545319ea7e6a4f6571f2720512d59aa8ab45a9265caec5cce4912725d9228b9a89ecd53e16b3d2e5524c53d958beb225acf4b98b919232989733515a5cc5e8acf) (k 8 16 0x9784a95a5acf5673f0aeaab3f4a93f3512ab6a7aa7a6b2b12f44d23aa93d8c85692a4093b194a66a4f4a795b3d370aaacd2a5484aab49d3366a4d6571f262254ad8c96d5c98a2637d263b915a5104bcfd4b2cd7e659a66508d0cf2ca9481276e22775a2370a55d6f52d2b1915a54ad67a2625acf579ae88cab4650bf8ca54b93166b1717e979634e67a58426f714fac64acf67e4fc4fd6a46cf6ba0b541e7b3f5489fb365693f4f6ba4895da3afca9aed7a41ccf9589f2ecd3156272abacc4fa729797a8e2eccd5753d9fafc0cf6d5993e5396a4e8b08b2a9569121664b97e56c652a2fb5d2b5725f4b54652b9eb3e6b33)))
(br 102 (br 158 (k 8 15 0x6797616645d15535449dab8cf41e97171534797d4e95325d561925ac5d1f9bcfc20cad988b2a916a5d9535f99f2b12e4acc983a2e315452d44993255ab42ad2a9a8ca578fac94ad7e47c516fad2ab48365846abcbf2b45f9f5762fa596c6c6ab53926f2b12ac92ed9f2127228a9fa3e83b2455ab5394ad7e4bd375d88b25cbb0ca5a94b211569b9772b4d59f33097d9d4f15b97d5d7e11356d6665b233f48e8e9b85db2c28e955b55b598591be464d662bf8b92f0a9aac6f4bcc359afe3e28e57a555b44d37091599765292f56c5c3256351d2a5955a8ccd4b6b232b07b26592958b2a9a691147b56c859f1b) (k 8 14 0x2668da6e67a54811378da66b3232464ad4acfc4acbb4c61e99af451e3648d2f4dccf59c9fa333359846e32bf2ed7a2cb313162e18b170af55d1b2ee2f3105928eb7a562f19262a99cd1426f7da29920bba2b3ad4a34b56286597f451375956d5d90687b1722bcc8498a6622f3146533a292b205612b61e90d74ad99e4a90a1530f51539b49921877d5155317e67ccc30efa2eea68bc3c186b31ed7e87833cbcc367c6e3227ec2acc2fd3b59952ad43ec247d0f14487da58558420af2b0ad40b34aaad7e87a2f1962856b3d3719e619971722ebf13746ccb2fd2a5e91f54c3e6335)) (br 98 (br 162 (k 8 19 0x17642c5c4fa5e9aa7f1f22e5366a6357f51e7e5dafc2ed7a8b8bb4be6ad714ec18d729671214a32cc9fa9694afcbb5e8abcbc5658132cfd374a55a2ef2327f5360c6b96b4ef1aaae04235952f4a5c889de4773751ae64ac7651914dccb9fac630e9629d832f5766f7737102fa34c2328732ecaf12592235169d96b895467a2b4c94ea9a52cbb0f42fcc32ed1a6111a4a8a461976992fe41ae26194d5de94d29945465e0a6535529ac9b6885294892d4c911f9f96d6762e9ba0e8d1925d8bf1650746cf45391216477225ae59865658ab42d76adc2c840b2c2ae21ecf458e0e59db42cab49d8b847e7ab6a9a7114d4f51a41d3d6556daa9646bae64225ead2766b391764f5712567e4f51f4649e90a30cfca9aed7a47d4735ccecbe6b33) (br 166 (k 7 12 0x2f4bf8fa8e9b9ae4de571b09be167e6165739055afca9b2c46cbeb3aa2c34ee3e554b56b92335ccb30c9d4a60f2109cd9d4b485865d8972ec1869527ecebaa43396b90f9b9392ec46ece46f069ea42c38f8812ad6146d7f35) (k 8 16 0x1392564a9676914a4a90ac90b590921112bf32d3e2bc9f2d45aafd66ad22651a4210b3f2cd4b25d7e4fca525cbb6b88cc3ca348586bd139658b54662e465618f897143a5a72b0cfca587a7497a3e2fca3c7d6652c469925a8cb37176a5ca430523b8a762e177a31867120d3730b6d958168d724cdcb5194a991a328d75aa0448dae9ba3eab22e59a749f8715d8b532591b28af192bbb6ca6424d49097a95a6ad725eb31ae918bd4d4b397aec2ec214fea65d5a555afe660b34e53e4dc832d577170c930d3927e2ecb272614812562e176b2c5cab30d239097a4de569ab5c658cb2647b61c7c64513c9917ad8c0d6cbaab22a96a9553ca3c4e7e2551360a46bf8dcf4616569a842af49d2aea59576b94b55d4f5f8c32ae3f3d9093d17a4e82489d5ed4e7b219f84850ac694abd2ee2891252a761f55))) (br 94 (br 162 (k 7 11 0xa5cc44adb4b94644bdae35d478b8958f93148d7e2eca99fcf4b08d752e3220f710ab1cd4e0ca8920f31b8afd6323e9baec4dd5a60b5e7b3306b97e9519441c8a5296332a241455ab1976719e9911c4c0aa289aa97321) (k 8 18 0x7d46451d2b5f9752d5ae95176a50952e62e16656a26bb8f95b4c5ae4c57f35035d7e5ddd6a612e3265ebf51cbb12eadb5e6b3314b988a52567a5f44ecf6660718dcf41af1b9ea54b9bacfc153b3a5ea5da4a58c8a52e6da1774b4be630f1922fca3304326eab88a471104106eaa565452a2425c616b8895fa5415238994c99aab67a2daa9df572acc844a89e8b997afcbb12a9e972d716752ca9aef2f8cb3ab694b4be630f9a883cf4b990d742a640a532146cfa8c85f95a64c85331213992ed74a94a2ced72fd4b16d5fa62262b6afcbba5aeb0f2969eccd219ad34619a64a4b4a7f535f9514c65e2a4a8afe965d894afcd71ae8f95e599a65f936b9194599c42149d0a55d5ca2435d3e35cb32ed5697ab42acc348dae41d7e30cab8fcf64355)) (k 7 13 0x8ca544ae7433d72329194a9a69d06791b5fc659d4ad344f8971b4cf4a85fa7c2ea2cb30f64b91b2e59e958cab413eb9268da9092b56e142693aa6b0a3289f0d789c6d452373f1668d90497c3d5b612422fcbb166d326ea3d2c4be433f17e699764bc631dca967c3d5a4fd69ae856a32cf13b67c3cd34ed542fd2a2a46512b79104719085fd2cbb2a6368ccf452f1abea7aa693a4bc61d2ca6afe1f31)))))))
(br 146
(br 144
(br 102
(br 141 (k 6 12 0x56b3cbf21e9bb251926a679962bd76186b56452d879834f6721869eafcad64c5c8f99e8ca1f4d19287a3e2b4568ad55a6e6195e9545c8b2ae8b8ad3266e3dacd9e2b30f58c5655a9c97664c5d7f41) (br 155 (k 5 11 0x504712152a40b3cc332d2f0bb5692a62856aed665198665c5c65a2f07) (br 162 (k 6 12 0x12f25ecf25ebf0ab4ad5f271766798ac29963257e9e8ac88a52aecbf32d5a9cc5c66d63325398b917678c35354193c645794693a9630e5e5662f07) (k 8 20 0x10f176619971722eaaa0e9cd654d22e87d0489cec2d4c94b6caa0a9a9a93f22cbf2bd172f483a7e4bacc87b0c2651ebb22e8391e41b2f322b25650f64c5d4d4ec65c2c8ccd76a5952f4ed41535350c98ba5e8fa1e2950b8396347c8f65e643262ea6a7685a6bb51d8acac69c9931717b0f41c5a14a58acc5697e618faa911ebd2484d95e9522c5eafc83acc87a0ec311e4caec41b2caf53043a3c63a9926858ad2148b93641d164b9768f67887a3d9608f2b48564927535f99432e2e9d8c923cc54bc5d92e61a72b997e4c98b172771342c5a94a851868bc1ccba9a044659e5388542d7e2fca793a3e2fc3267e5db3d278998333cbb30d5942d2f19e5d95b53141b1dbe1eab))))
(br 94
(br 93 (k 7 17 0x10f35c8b89e95b17b5917536b229c9b6490f44e6a2329e95a465666bc5d4d23e93c2d35bea3c1ae8f8ba5e9a853994c542a04978e28598a43d1f44d0b56982ab15e6b8d731420c8521c933291ead4f62e1ae59c5d2b5350b8cd1461977978ad9a8c10892954f9708f968972cca5304caa0ab46bcf62f3713e2b53d3149f8b91730daf1b09f46e2ea3) (br 105 (k 6 14 0x23f0b43c6ba1e95885926bf10b4b9064992aaf26d5a4ad46b92769790b43ea68f11f9792b52d1f85a322c66f47d4b8bd141264bab4d74f4a38b91783cdc4f9862a58152e2f1b) (br 97 (k 7 13 0x11742c4be0e9aa264bd078590b33d548395e8da0ca684faa74d47a6e2ad379889ba159724d5147e7e4c5178d9822e48f46d2f83c3c42d074b90b3991930507878c145d4d4d636d70ce5191b41ed641eb29790f85a772b) (k 8 19 0x9757c8f14344d0749c93c3d2f0b4d442d2f3b2a699cbd1710745a6e9fa4e4ba7d1b22641d266ad439fa669390b4bd13878ce1930b4ed2fb791312f173990226c9a93547a2c858f66726a49a5d3316a41d528112e56e1e999cea650c8ba16931cd27a2839927178dafc5c917db917cea6a8da8c89a2e8390f3250251917a292f43d1307356a7b176ba9c43d16548a9c3cce99a4e25f0f4cd13399468d8b1a5ca0a6b3f49c56ea69a8531ce5f0f0a6a634387a5e99a4f0b2169dc4d1b6baac87a3e858c98b898c5e3622e934bd634ce0e3254629a52a630b056d34932953f47c645694a98a7f170a524d1e12f534090b27d2f45e8a9bb04858de4f93f24e2e97c1c20e2e55a671b6babc64851c9c4f25d1e44ce64ad021cea655a36b3))))
(br 98
(k 8 16 0x2944b5729f2b422f075a8658e2b94fb0c5ca6ea3196a289ea5ac39b972a722e619471b09915acb8794e45aac1b45d4f52d2b596af11b8393225e85c1d1713ea765acc305278589e9128ca04b946cad8b9372aca6b0293a7c872b61e1829ac3d1317256c5d4e22ec14f44d174712b55ebb2828c9924bea69a85d4f43e8ba36a7b53408a556d3f15a429024ac3c4ac4d5616b070a51b45da6c652d5c89f15a96c5e3618256c5e6ed726a89a5e9d8608f72d5355d4f44d1b45365e8ba7b074d436a15024fd274bd1f43c4498259c2ca690f42d5a4ee5b995592d45d3da28a5b029cb72d18862b50b171af4d2da9e919a6cd636bf)
(br 90
(br 133 (k 8 17 0x1656b54d2944d8b32fcfa27c9319ec95685d2b54d4a8b4b2a9a528952fc49992ad16e9ca689b2b49516e2c26cbf3e8e224cc95687d0b44d174ad24e5bb525a564c95692d2b4e24ae646b9765993641c9b09649afc6797669ab43ea5a368ba7147df41f4725f4ba20e93a3d262b59226d4a572a62fcfa1e89a2e867b24931744990f7d5684792c5d0d7479365da9493969944a8bb3e865368a6afa8f9f57e2fe5a811022ed4a565a10c15f8ca4e53383df4fa2fb6d2e88f966431ae295ec590b26d10a3d2565d9665da685f93695a3c531ae7b1c45d28e5a21c7522c9f24d5ab912a564a51ae5d9665da68cf1765fdac4f9335919ec9176935696325ed75552b96d144ad19325ae32493569365985d32586132d72b576ab) (br 157 (k 6 11 0x6933cb130c568fa96a9a5fcfcb2a9256a5b2f27b2719e599a6618a98a4ad4b5455f869b5e7b170c92fd5a9ec7c679a623ead5b55d9c88154cab6b99313) (br 151 (k 7 17 0x1352057e9695b4b5b15c92d55db43258f6b9665d97e2e577d9dbc4b47db68bbb7e7c2b52d6b8ad67e2caee0527095b0ede9bb16b99a656cabaa2c18c1bc94db7ab76d10253b0e9becd9f25aade2ea70f5151f1538cae62b298d4d355157e564c92bb3556c5ca9a8a5c84cd3154589b6d4cd0ae5373e8d7294da54d6f514a9b269a3255b07) (k 8 18 0x1595cea70f0bbc3d5f5f9377960d5b1aeadcdd332a69fa731f1af131574dd9e5797e6b8ab0f62ad3e2e552e6b5acf4c61e2facf89ab41b67e54cb6de61ecec644dd532945697ecf87a335d15fc2aba46ef2c0a333d0ca38972b988246d5347d515f8d74e60e8c88cb5ca72ccb2a3ed30d73ba32bb2869c85da4c4b2051fbe93154636bf3e85f9f49a4645d9f4ba35cb3297075cd192a6a8a8abfae8d72ccb95cc259264094bb2a3ebf4665a19e699766bd2c850b24deca42a9652c859ca4d1f02bb3cb935eee254679a6932c8cf2ec878f97446ecaaea3ea8a6f3519e8f9a6c9568624b1b58a5d16a7393529c8d356b24648c8b02a4b3777beb5c2d6afdf6726b899648a99633949eb4a50bf6e4b19c95a295af654d67b170c98f93f6b8aed455387a334d))))
(br 74
(br 86 (br 95 (k 7 14 0x42c5050b4ed26ac9139a873648932b8c94d4cb5329ab684993f1742d3bbe8506ae43a4ea6b7ae45f55924d912faacd04c91162e27a5cc5d535353b8c9271268785d1410f3f45a2685845cd5b72661e93946ab1356793e558839564fd06d655d35af97d645413262f1b) (br 105 (k 7 16 0x11719e29c2d2f2168c8c950452a82acd162e166a09931735d2746493c1efa58cb1879cc5355385a3287a3c9797d644c95062e4be0e47cdd1311e23289a5c9b2bd9e43d354653b45c47a1f0b07d26083c9af29722ccb24d62b904d8ee89d05376795e4f9ae27cd72be2f1b) (k 8 17 0x8ba5d0f17245e369f2ae8ba5e9b9170975cc4e7e1364f92689ae44992e39a2e97abb378791942d074de6624c8f1af44e82c68851769ac90fe3390e6591e6545e36cf28c25ecba29179b91ea70cb87a4e9f92e43c613390f42c0fa5c8723d2727d728d8896494645aac8ba16107174bd0e195322e51b4f8434cc6f1179b919555728326c8ba4d1b67abc15c834392e4fa6e8d9561913fa9a8bc6c8ba32734cc45cca9ba36af08957a0cab679272a4a322d9260acc0fe4f91f0b2173b45efac893f534aca6a9703d5c932a5a08a544d07aa95e25d624cd1b126af2269721e99a168daad9e10b45cca58b2207a59a0aaaa51bc936083a90e3f916429649b9568d864398fe4588423659195822926e8d8c4429a42e8a545a6467aa592d7))) (k 7 14 0x12e4f9464db04a913e1e5553e91e25f071b4656b8bab911b6b8fe4d90e4fb2407b3d1f582a723e53972ab032a323cb2cdaaea7a538baaf13eb321e4793da2a6e3288f25cd75c89f45e36d305d398c21e92e16dcac1c9718255b223d21e6ba566527295c64da2571932555ae864c5c6b93e64cd41e92f414667acf))
(br 66
(k 7 14 0x7a6b85dae6326d13489236308f21468b29d722368b609922e53746d767d19e5f992505191943db24c107b4999247d2f43d179a8931bd178dafc1725fa3647856824be3224ccabb15519572a2a36cb4584db3c7b32c679769308f679466597ec9548b12ac971568db2c8dafc8d91e1af1b42d5649b3d3ead)
(br 62 (k 8 17 0x2ccbb0b334ccb649990b449ac8ba21e8b2cd27530549968f649620cb47a2d8259976a513e8b97621c9f2265d91f174eea60cb47b24b111ec12ccbb52df424ea635cbb5291730c649830b4eefa5711e2fd660d3479665da950b21c932251611ea55482951f170a547c2c5f9af3bbe99432cbb529860ce971e4a72fcbb30d3e0ea58a4c5393e518656585319ccb27d76a545966b90b9659665da0412ead27c9db2cb313ed335e2e83987371ae27d0713ed312d5f4c952b5c58e9658afe2ea69871b) (br 58 (br 86 (br 141 (k 6 10 0x835794b0ae6f2c57e2a5ae69c5c2be0e9b8b38b849932449934154b3c6b97e35cde9f06bd0465694c98b89caccb6aa59e2fda54653f35) (k 8 21 0x85a7637926bf126bb33c9f013d5ebf2ecd325d6634cbb4593e17e699768b12e83a5eb314a9f3990b33c9f0ba49993174bd350f8c934cbb33c97a2e4bacc9fcc8bf324cf19eb32ec4f9668be647626abf324cf1dc9f168c132464b5c49992bf117a0a32bb2485f92eb322c9f2bd4c678c108f5f99e83acea62fccf2ec8b31849c5cbadf48b6f58d25e85a86a0cb4ee2ecbf54994598989398baecc13255e1bc8bb248724d7e177176b917678d335ccf0b2aba5a2ecd38fc5cee2fc64c5c64c7d522fc934f8506ae9693f1749c4fced0b8c8b30de4393e49afc5791ecf83d1467906699ae5f8933283d91283a4cb11ae83a95161bcbf4fae433d3e162cf304c928cb30b396a8254aecd78b8a0b3d1727e0f37)) (k 5 8 0x2ecb905892e8f679760f41eae5832d0479a6d72ed721a6b92bcbb2089a6d)) (br 86 (br 84 (k 7 13 0x1920a877b50aa494d45d8990da44956a77d0c92a8d332d2f83cdc17e511751234d1464abe126649562e326a60d37d19317d68348f7172e83d50434b266b1b0552e8d2b9192a286f17559325358d827ccf4483d1753534d0572450bea2e9da16934d4d2172599969a9a4bf3d8931ec8f2e85d4d48a1fc8326c3d515922cabeef58546c0f7bd1b62e4be0e0da3dc5e3685de4ac88ba777dbccc53265) (br 79 (k 7 15 0x32cbf22c8f264699976b1ae6986f32c8db4ed6451553886f5dd1219796914db5910fa085fc3d1728aaa266b923cab46e333525a0b51236a4cbd851916ab46c8f44b248f96b228554666a2248f64814589722c8bf2cccf0ded33889325c8723cd21b5351bcc94c88d91f4b49c69a5d12151a6448d3b58b90de89ac8cf2fd32388479b526648945c99e23647b4cb332c6bae4daa5) (k 8 18 0x21e93324a50734c9122648921ca352d144b976518736595e43cdc2fd264cc6c5da3c5399257a1e6b9760ca93224c95f8185766998264c5d1912685c1c2bc7b8b9ae699925f8654bd0b83a645d982712268a1b4b107b41cca41caa58a4c4ba0e53936519171acd71fc87a1c8ba9d764bc8741d96a5225720caa51b4b9162bf34c58aed1e1ae5f841a9577178d885a1e97afc1b4995286d5c87b5f89964b5d568b13619e43a246d0934d57e699551e1549322e1ce0e991a471a29179b8cf09434cab178d91342d1b33ccb25d562fc4bd76cf05d8b9414be0e176177928a555651287a2a8a4558bf34cc133e2e33e761765e9a9c41571b378bcb526fac88b23c2a2fccb22e9db3d2646d174666a6d3288dabd132c4a322e58b4c2c4fe9987357b3c2268a9b91f8daed4ab3))) (k 8 17 0x12d174479561a70735e366d1769e8cf96a0465a0e4c9823051e4d9663c8cb4ac60932bb26e8221eb1aaa2a5aecb18552519658f64ca0c13596679a68f1025495658a6c45a9c95ace5a152cb2c4b31855cd96bb2e92b116d71416a5816b9652c67264c5c2c5ae5d993351136bac695cee7a6509f598cf27c57c3d962cc4d15d33d66459759225e85a1e4fb2c4b4671e62e2e93e55a9c9b28d76891a6679ae1aecb0cac11e86a4b6ce632b9b2c4672abdabb070d74e5071cd1633d3ec10d74e4b334c878ca3cda2a4bab9))))))))))
(br 139
(br 135 (k 6 12 0x2945286d429961b5ab6d12e5295b2950a2952a6595b252cb62d746b95352d479f93f506b64feee2fc8334ec693ab4a4a7251d779fcb452894d2cb14bd799f8a9afeb660af458ea62f5aacd) (br 147 (k 7 15 0xc14fc5e99a56aeccb5dc23cc308f5daccaf10abf34c9fb5d7a4e4b2e34a3d756a574bd628af35d5b6115f15f5bc48814f8c5334d76188f30ccbbb8bd6357d33683452cabe8a5968bf34cd75e8bd2555ab915a294c117a9f306b1a86975d88151c9f6192f0bdc2a7e9f69857e7e60d1c5d95b5b4f57ed5) (k 8 14 0x95ac7573355b1a6b1d24b6ac6aea93471026acf44b57e4ed6d679862e55e334479575f99f13135aba8f6d5d857abe5f986b32ba56b04b795f2317e61c1ec6106d0a929a96dc2b544a966b969ce46b4da83a6ab1856dbc4095b611a6b1b56dace860b55539e8b1b559a2b4cd2f549342b5a8f532de2e9465297a62a046296d314ad9c88f6ba56b1d8419f47cc8cfc49856b672a48bd524adcaae45eb5aa4b565b4b0afafaa53146aad67a22cbb5d5632bd9a2fc839aa5cb4ccf5755a2a6ade8467e257d1676470a33d99be985c4d1e5b452fe56ec66b8adc68a5999c8b0a28d0252cd52c4db6d5f55d5268e2dabb312aea934735e7a58d13296a4abeb7a7ad52ba52e8ebcd84b0ac6aea77532daaeaf2a5a7a8115d2b52d89b5a4b549a5ae6733f)))
(br 94 (br 147 (k 6 9 0x1491ae5568a596562cf6f56e7f3b256d8a9b5f0a5cfda55168295d1d5d1a62ef0e51ca0de54d4f67e969896b5652cac0b12b90bbc4d86bb2f) (br 135 (k 8 17 0x56d352945fa26b1986971634f94e5789b61d2c2d5675f9a76f26a8996abb14e57976cd14742d2f6569251ca0a67959f94942efabc8a3ab6bccfeda5052b42eaab2830cbb34d63a3af294cfca59ae04a0a6a66825285a096b3f33452afa8da5335c0ec4a0a5e9996330507a4adaa6a6a95e942fd872bcc3bb85d9a656d1db565d332fb799f94742cd3ad8c326b63a694757d3354ca3a9b8328eb7a96bb929597032f83d74668adb233f575495365f2d) (k 7 16 0x35646a995f54e52336764d45d205233265e9584b96aa2aba54c5f579aeb03355150a66cfe8ebf25e33a8512691a5c3a9928115ab915a4fb557f0709aabaa2a167e4bcaf918e22de979632983858a272954d4560b5c48ca2b05aebb181a3a2695992a28c348dae35d3e578c0cfd535142a69fb0cd342ca52383c6c89ace5fa7652ccd9f881295472ec1954aa3b5e5f2d))) (br 89 (k 8 20 0x4e55f4ce6aa9a931b27a4a95acb4b40cba3aef131aab105d9231b9aa66cd3b89db54812e533b382ef5660b54ab4cc4d9914a50e61a271b1028da8d7e96cfc54d498d913058aa7472fe6b1b4a53b9f8cf4ef0e19a6722c73bba5a8f12661a5c998ad8d82fd452c63696a669dd1d675dd9e9f13f4cd16969a6a70c35fabca99a61f4ad4f46ab36662a65caca94ccd4bae8a2d2529272a4d063630cc94e49dcce7f0715d59d92aa8ad3368e4f92e539232ee66d1cc9839552e55e27ea4abb550d540ace5dad656e354796a572f29225a66ad7552b447956c9978a4b353d2b4b097f2fa38c10c353cfcaf34c409562d4cda4afc66a73859d85f9a73b1932fb38ab2e565ae8ad0935f9a73b2be5727) (br 149 (k 7 14 0x5b61e9fa4ea2d343e8ba62d749790f4e527ae8cf48e6aad2172d2ae1aabf33e8e9394749e96979b413e9a95ead314d55fa4e49d46979dc6795e97b345194213ebf1e52f28c5d4b56a4289f4bd8a28d4a8113f55d235f90f698569ab0f4cd1b6795762d7797867c6d2fa389dafd47182aeb0e4e95) (k 8 22 0x1c4c9be9f42ad2a36ab42ff1eb1cb49397ebcd3496a7663cc999a86619a60eab52aa666dad52b46a9bcc9188559726accd4324ed330c9630ca334cff2f2b6b199221ea2b56da6b59956a9b412fa5b69a5695d5f425ab6669eca4b695aa685fdbc8552cbb94c6c2b4cd99a262b42fe275d334a72bc9f2ea19669ab5473695e2bb6719e5ddd53e9e99b339f852cb53368e648cd9cb3c2db475353d5dd9e9f2be3633ccb3542ecda5299e27ca562d745f96219e579a6659b497224a54a8972958be58c1a8f8144f422a6abb3ccb34f26122cf2bc57b2eeead2a66788db3ccb30daa99b345de96ae999ca95dbcadb4d17e3c8b6d352a81055d7e5d997479fa9abbabe67a2e1e2b50f534b6d4d8b0ad186cd5361ed52eea699d5753d99a7e5e2b53d33d1b4e5af35))))))
(br 148
(br 144 (k 8 17 0xd747c9194e5195e599a62d495a547161c1c41dae5d8e2295455955b172371315d1d56d5c9d91394ae0ee0a355d0bb468bb4284d2eceaad2c9a52d4e2534529936dc88bd5769232c5ea4e576c707aa891b5c61c7c52c9f8dad66488d10260ad4c99cc5c24ccba988da4ebf91a2e1bd7726d6d32dae0e3670749f97d870714f47e7249e868dc4d3b9eb14a692f1474d46d6a43d5521e89a2e53e5ecb1964be1f4d50c89a8c5fa5e6ba1f1b6294d50c29e9bb4d3f43e5e60a1689867aeca7dbca98da876d19e6b996a19265352f87a2691d555a1236b97ec6ac667a3f1b50e7b2d1174e55a87a9a1766791743c5fc7d724aad4798d99646d439688bd0d3953465c3c6ba26878c354d778fc6d8a1969cc3eaa45ccb23f1b5367b35) (br 106 (k 8 14 0xa2c7d0733c33d1fcc8bf33e932d28a51e5b3314d4b475a3aaa5dc9c5b53e568a3977271770fa68a5a4f472b4bb9e8a39774917e679b45fa2d0f6b65b3f20e5361e51d631d445ab452e9b0f9f83a95b3f5990747c4f95a83cfc9fc3da649d7624e9fa6696d1c750bf4fb4c8314ebba4af417e5da8f339f82868ecf8d82ed3e67c6e3e25cbb6044ed2c2755a4c54fa6981b6a544ed7e5599e699768b1315357e5d9a68daf61f3526a6793587a672b0ada2a82a4a5eb0aca5ac5d4d4a517693dfc5d66a64ca1b58bb52d8c50acf4796a5659d2f5d565584bacd61f17) (k 8 20 0xa69024aabb3f2bb492babd4ad1727e5793f839ae2b5495364e67449d67a6982c2e354552c49d6a5298aa2cfc83a8b535757a2f4c118a50ab456b2e2f3d0a49822ea8eb52765e8d94628d4a658134b14f5829f28c4fa7a65a5e3d99922ca751b167e51cb6a8b3f05c966a53167f5d568576aab294a9f93f56cbca4d0c2c6aab696aa28d732825c8f26d4a5896ad730d1f16aa72ccfa56b044bd7ea32dea58b35da4f1b5e8a9b1aa7a96b514a2ed0f5acbc60b1452c9faa6a7a975d2f65ead182ba94b43ec21992cdad6156b2e2f2d0bf35cbb33e1e91a86998bb17f1f2bc4c57e5d9870f0bb5ab3c51d7a4fb5e3627c8ba3e9eb159735)))
(br 150
(br 140
(br 139 (br 106 (br 94 (k 5 7 0x9f31489946bf13e29c9f5d8bb97acc879765193e97b0c4b93d2b53ed3) (k 8 19 0x17d51d6b0df75314878a75d946698893057e22d9e34cbb1a65db3c51afd6614bb8dac390f246a94b2a72c4aff474f8a55d57d5142d4a132a7a62dc75a592c252a8e3166293f6b176538ee4392e4fa9420cc5b5afeabd1ee2450752748d9ca565d8bb25d4a2eefa4fd275fd57a385da957d51d161a6258736b273472953f4917e2e4c12d4b113ead23c8d276d60a84e5ac722b49d44efa2ccad27c871725698a9723d4a34cbf6b4ba55c4ba92bfafd3959cb5a734ba39b4a5b42b1ac2a7a8a52eeeb4859a2661aed4b16661d8c832969fad8bb27c58a5ed319b3f8f8cd59d4b6757f4e68f3509f33d665197e0a3526dace97455195722684fb1630934a144841a7cda468972346d5a867ae4b52cd4a09fc4d2426b3a32b73615f5656093d134c12d53a14a610da4e9158a81)) (k 8 13 0x6bdbcc5334898752d4a5478c54e9729aab49eabab09455bcb7a3eb2abb615a8a728a5394abb34cd75e8166bfb0a26812e4d72758a0ca408814e972b0ad4c59cb049a94a2bd5a2b68fad44d51e4d572ad316c25cd13274d711ec3c586794a9d28c8f16a62a06de11ea50d7529743056a62a06a72f07551d354e89f5c8a5cd68a23eb0afa9d27eab95e5dd4c52ec29cae4baac3456285798b6f09cabd4a62d4ca3d159acb)) (br 133 (k 7 14 0x27d472f4a55846b99e33cd74f9662d72197859cfd2b9cab44bd8a43cc535e424855a51cb1958a3ace97b5d3f43d1f2b57a156bf59b0425ec551d4935d3e5999acb0bb91eaba8eb39f869afe5e8f9474bd494ba1e12ea599abf5eb546182ea5c95d1d7ea3) (br 151 (br 144 (k 6 13 0x1652b6b8aca4fd5b32e6b532931b0599035360f42c7acb6f2de8dddc5aa6a2f5775299b9517e4ccc3bb852cccbb5bdaf8b0cf2eefe686aa4d58f635af4f15a878b7a95af3b) (br 94 (k 6 11 0x1771f0a52b576af1770f12e568ad2e55e87b4c408ba2a6a6acad546ca32b68e1ab552c36d3142e962ad9aafc4fd5aa68894fce227aa5175353da3629582d7) (k 8 18 0x294a720459d4b554e57151c51cba169472edaaba8b5aa88151c5d3e93a2725d93ed528d4a19ea551d9a2bc6aafd8b492c2ca913a9d743548f2e46795eb3528ba24eabd6cade353db58ab274b954ccd17121e6d526da93b54c5a385d28c5d8b54fa1ed55545351eb0b8a609f48d274a51aac5408b6aee59a94d091a4e94a62a04c5aa65c5495ddaa62d1d173f1776a99a3d996568b954d5e4b856db57e5382cd1e6a946b51aaa51aa9d266baab4aeb4a1ab99a5a37774f89f334c52da5692e5f9392ed3ed516753d484f89f6a99a334f656b3c4f946c326662b5f3e25cbb2cca3a92a6c6c56a9a8d956a515b53236cdca8bb30c2b6dabf0b35a94a4e95abba7f1651c972fcbd8bb998d562cd7a5a7e9e59c9729e2735))) (k 8 13 0x1334e56b30c32cbb558cb61c7c4fa36bb9a6658bd61c3c4ad0f2969f6aa8647d0f44e72479968db3c99b5c90a564e49c95e69996b3dbcc999b339f840c8490a7c5f98269af61e0b5a689fa1c85354ac12e27d5d6b53582a1af5ae56c6857e2ff0666cad3d93cec4e54d5f99e52d394f9575e8684c55fc9cd733d8359ccd9593946c272d52b59e8fe0c5353946d665e996cd292a1a728dd9ca3056e651b4e59e27cbd6bd2e6b47))))
(br 141 (k 8 19 0x5dc9ea92cf19ed71452d4c8b533704d2ca6ed4a949b89a65883bb8b2ab34f2cb513796331569371b43369e3368b313894528aad335124c4b515aa52f5722d4cda485c59ead32cbf0a0a955b8d14a37b5e7a1264faed0f30cbf0bb52b5d8b175342ecbf5685cab59e6bc8c5298216667d9452d375c5412c9a5d4972a5514b5568bf43cd76297f11762b0f8d12362b5d0fa4cbc34cd712f505524fb3ca597666a9467a269b8b1d6e2eb356825ea0aa49f678a5ea566adce9322b4e216648cc32670abb52c9ba2e87b358b35) (k 8 15 0x33d5b4312ec132c38972629876594d60c7c6599f5713aa284fab49d294bd5c8af2fd8a18a5eafccf27d57a4cbc5695265869a94aaa935948e5ed705296a9ad0d5a4c8b294aad25eb560996159a6926ad16556aa335aa8bf21627e769bb2cb6cbc25ccb5dca5b6a6485a5e5f9ae5daaac16284bcd76297ac132e9215b4315a47efb4d32e630f10b9f9a6a79358799e9b82f5af3b30d0b33d236094f4dd6b518ad315971316a568bf62a7a0e65ca9455059b68a2aeb6d38b3ad4b0a5c9942e5768797f2ec5cae70fb5b14b697335131b88ad23cbfbfa1ecd6589928c9b8a5a98a533d3fa293aad33a28d5ab909d514a34dd8a5cd265f17)))
(br 144
(br 102
(br 154 (k 7 19 0x2ac559871f27e5793347ea64ecbc15e9556b3c65a5e28b19316729bc5c9c98aa7b0a5f662055b3e865dab4cb2a739bc840b2d398fc3c878a9cfd1743d37a18ab246569c579464c521f539cc4c535920a9165a95a8a264b0aa084adb4b5bcb3ca0a6289afccb56833d5ab515a5a944e2325124dc56c5d1f1175051f56afc16aad20efa7119f4d9e8abafc61c7cbbaaecf12b0f8c85fad50f4658b1b) (br 158 (k 7 13 0x58aa6272af49d8628aaf4cd275f871264ad1173367c1c41d4f2f57f1b19f131965998a5a98614acb46c8f265760bf31637392c80f665a296b7d2a63d962a50b52c672b8d955a14739264ad64c5c26753838cf8dd344dd5745c2b59e61c7cc52fe3646e9b4115ab1a573b) (br 170 (k 7 12 0x2fcadc8c9fa4753246c315a97b3c32e5e2db2f32d2755e7e4be3e25e9fb2c56afe0e4bd3915f0767c2c83ad69191fa9a8319067dbd53978bf54ccf1ce462b4bb09d56b3d53156bf858569024e91e61a54cb4bcbd8786189543c8b67a74978fa43d8a8123e0f4d) (br 174 (k 5 9 0x8ca0e87dbc8cdf456e33530ad32c9cd8e2e2724e8bb65c5ccf8c8a4ada95224c52b49cc660f45) (br 178 (k 6 12 0x192a0c6d072630b12633c97a73170cb5f87167c6c6599f075697d324a532c4fe168da2f310beb2246c5d0b98de52a45d122731746c5ac1d91629174ee9345) (k 8 17 0x10f41d0b12b9519298a469db0a85ad44a976a520e3249ca562e2b71b41d3991a765dd5f54c839970b4bc388ca44dc485a3697d36634510b13a8de152a46d6a6149552847e725db2ccf2471b059c8ca59cc1e8b19232c8847a37195a9775ad7157c2737d5e5718bd4d4d4bc57a7e5fc2c97a16bb32c8397e65864c7d2714b074a8ee458cf2ec52b2e2f19a28a6a2665c2cb1c2ab45594e3990287a0ea98a0a332f48d078d9274bd1f19651a72504b52759156c5c8fc648ba6e97a3f1b15a61a5707a2b1483a16465568db2a15a8ccbd0b5a8952ec2c96645976ad5291b5058a5352f17e2fccb8b8cb2fd4d4be3633cbf838a7192bf41ca0b2d1607b67c5d0732d52ad1925f4992827524cc929432b2d5a9519e9c88b45cbf6593983a371912a9da33491a5536d6498a6933a56454aa0b168b6d))))))
(br 98 (br 154 (k 7 14 0xd71971f2ee5ccbc4bd5a4bcb330d3a4092f9b9392f573170a9a6ead2f67ebba9b0f05f53cbf43e86186ab54e73130bb30d3d8b84faecacb0e3e264ad2bccb2961e59d5b2cf3f55d234bc97c3d175f8a0b0ac697a9ecfcc922519272a52334d48daf1b) (br 166 (k 6 10 0x13b48d53247071ae91c6c978b5565416b97e6448b54495c8c4994ab5db60e48d2f8d8c35ac6bad70b20e45c8c5be4e9fa3f3b8cd150f) (br 170 (k 6 15 0x5eb5cbf32a528408cabf32d1a0a791a5e85a2c9f14acb35d5a0e29bab57b0720f1f31aae9235697b191534de0e89b5a41d19a0cf50f) (k 8 17 0x379929f2042c881338b53a91b4f992bf20e2956bb6b3a5b452926acd04a74f89f29d9249d2341b2c204b95b62e8f91f2fd238d91b8caec4682ec9f35d834f182892fe2e45d278c93917e61a360f5d0d785a468da5e8f92f42cd7838247c12c8e222ca741caf35c53adab2afef235e32650bb579ae5f8c71b8b8438a525c7165abc8cc1c3889abf59897c6c732acb314ebf4fab4838a0a7caf29d0747d96324a512b236ba7456a32247494663625cbf27c40a9c91abd1928cb330e0ebd28a8986597e5ea347b09f6596661a746b864b2d3955d072668a818b89ca0f179b9375582ee2f772fc8bdae3646d8f5aeca41c8dcfd372d629e46237235ad51a297a4e4d73272a6575a2ecb5d2ee317596a647c9d22f372ac5fa3e1122cb256ba883a35cbb2f852c5c932ad2345c6e8245d131ae9ba2f5722e89d0e773d)))) (br 154 (k 8 19 0x9ba6c5db693b1b28c67aee8d93917e5d943a696647d434dd9f1b286a78cf8facb0f44edaad09c8ba6d8d939143bca3e4be7ebbc3d130b333edb1b568ad46e9a9511b19b8d91ba1ab6daa6e14879372bb0f47e5e1165da1ead47d51193b6e6c2ed4b5698dbd15a6954b31b377d2c42c6969d8d843daf1ba6cc4535434bd5a89d542e8b6ce57517636429466746bc6d5745c2e57ecdb3a8bcbd43172a2a37ad568ad28d45ae84e4852ee3634cbb56c7e9b192a60cf568ba40aa4568bab1d2cbb15b191c636a6cf42fcd32ed378ba265554187a7a998ad2e44c4a59baa65cc3c5c93a56cb6abaada9c665e4bcd725f0fa692f1731744d461b485504a694b3892a52cc956cc4b923e879af1907b6b97e8fcf636bd) (k 6 10 0x1261270744eab531aeab12b35d2ac31ae28aafb5cbf838d72fe3689c8c25d65568c95f98650c5293e5ac6d760922ed831b2b42498256c1daf171ae69a26a7a6e8ba8647e9b3b))))
(br 106
(br 139 (k 8 15 0xc32fd6319abb0cf56b4ca4902609934c465d1d1f4bd4316353698b4b0b6b51d7d1024ad96af3d2c2af8ad1869d2f6aea78bf33567a3c3c568cf51c4ee15695e6da668d32fcc344c69b3d931a6bada4b2b067a50cc351d6387d2c5f5792855a4e8c333cbb66a3e292a1da462d4cc597da498b5717330edb5f067e4d7334d43b5aa74f9e8d351e1f3f17e608cf2fcc330696518cfb7856afec62342d334ad5d8594c44d0b45d274b92b5a745056afd91334b5d2e8e336de0a753d2f619a6671a661a7c5158dbeace66aec5f9766997aad9e89d2b49ccf6cb27) (br 154 (br 135 (k 7 17 0x4cc0734bb2d564391e2c6cb5394229d6233c8f5c897629311164bab455b349dac6aba3f4d5f94d17453ab49d698669a6a712eab174226575d4c50f54e41a74b961a543c9025c9961b4a592e5da73472731fa69395d43694b6dbe8cb29c7a14ebf2c49532cd3568a734cb530cc54ea7c3d89d6184a972bf4f844a623351f9f92ec353899e4d813349755889a9cc546c795d9a6bd) (k 8 15 0x50d0ebb89f5dd2e50ccda3ccc998fe4cd775f14799a4695a8b570cf9da26438cf0d367c4e8e2554e2b4bbad93e0954b94e33ca366ab4a392e53aecbd0ad276ea9ea7e673f1a613b392b46799aa392e53aec4ea7a9f15abd999470cf5370e6993a53ce4bd4aeae2f4c5aa739a58ad2ecbd1769f12a2db476794e5b445b3eb65b53f399fcbcb18cf51cc34bda65d89cb3cbf272d3204bb4ae6617e40cccd32ee8a13a9eccd454f8972ec5f99e619a65dce45d8c39ca7a9f9f97b1f1965d85b6cf2f55c59ab62cd1356d4d97d1c2da54d5fc0a3f472c98147ece214bbaba873f5f8bb25e9f47cc08954ad9a9e847a594b2bf81c58cd52e8a2b4bb89d1c2555a4fa577727a56a965c57695d5d9f1b)) (br 149 (k 7 11 0x47c9f46d330815f9865dc3c34ca54ee9a60ccd55541a3c9c2eeae3b94e5dd3b87a3699b3c47cbfab89cd054ea3847d7e8799e9ccbe3699db4b394eaba764e49cd5d4b46e5ea38a5a734d29b3b51e4f650bf3364e49d1f33e8285a4745) (br 94 (k 7 12 0x568ce698853367ebf4f42a6bf206aa91cbc69a7b1f2ec4ed1f69a5e2fc4fcfcd3a3823f3faaafd07594ea34c6d5689f89ecfe5ea0a9d77271235fa0f1b0a99a7471bd4d5ae5e54cd39d8a6cfe8298acb0f) (k 8 18 0x13b6d2eb7d19e4b8ea5db348fab4a4ad33d13355e5e19f49a692e1a6a5cbd334f94e09da4cbd85aa90b4f42769558da6668da5dd363f39149aaac6a3ac29cd148390759e4653577157a4a9abf149a3aaebbb3e5f1b0ce34ee2b192f5d8ea0a3a6ced2f4fa0e51cbb4f6ca14e83a744ed34cdaaa8b2710e8f92e2ce3b97eadd5ca6a1d470fe69c7c979c92347e3623f4d93867ce5272ed4e274cd49cc346e0e1573b54d4711f9d94f5dd634ee1e8d96f57e4e186519a73949d91a3d34215754e6da51f1a29493d1e9b2f4f866d1d632ec2557e6599ead2824cd4dbaa7e8a5acb5dc45d1768120ea527283a4f4724f4d17e67c8e7b3f)))))
(br 102 (k 8 16 0x67dbd4b09da6cfd612729fd1449d965f99e3992eab20e65a8b5313a558cba2ccc939399f8a6afca4b3e5e41ccf9184ad068b1b1335865e18658ce52f8f8b392fabafc2ee7f47055accc35fc7e364e4559131664d92657a546b8dab4224ad1bd33a546b8da3d9e156ad05f55926448f698c6cc31330f652df5568db2c28297aac5727449c6d5acf87cd44bc4cd6651aac8f5f85066a918a3cd54d978b38fafe36838bf23d762cd39166515358da768f2370767a2c33d2a9794651d3543ca3b3d458d85fce45fc6c8db3d172b05fcbd0793a1e16abf41caf6142d57e83a14a55153d0c958d2b51d1f5fa1f358d88da3ca35daf450e8a4ea5e2957d31452a7429693b2c57afccf4a9850cbb7eb4b20deaf0de9d58eba5bd1fa4d1672878a2ce66b17) (br 154 (k 8 17 0x45c4ea2f3904d35d470d7b69b67221d4735e964e46b8e34b4e94b9e93d35d771b13e8b85f94d6b8e29f1744f95661a56368517e6ba2ea310a6b93a22e87d74177168da8b8d2277d535965d51b9e8bf09d4f53ed713b1751b1419c9319e4bafca329cab126af35cd34f53e18c711a49f24c308e22ca36cf2369cb24194c25c8d23db4d2a236cf17f2f47d6628ea2ce62e11f43d965fa7cb345d8aad0b917eab979532974d3164e8b4ab59d536a72f87a8a17f2f2ed46302a5a7ea3afcbb2669f93f2968ed713f2968e99c3c5f94a30f265dc7e36bd) (k 7 14 0x4bd451a70750c2772f4798256a0e5bd3a45efa0d7a1c5d2341e8b271ae254b516b8d97a831b20e32e5e41d2f8d846cab5157e6192f659473da48bf2557505f93e6bc6c89d4e5f3d9f83da0e56aa71b15a8dd157a127a697abf2b51b52e5655d3f52cc30c12b6962ca9f5309d6095a32c60a0e1ecf4a31024a96661a74ad9ca7f4543e2ec5)))))))))))
  ⟩

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
    refine use ([(108,true),(129,false),(110,false),(127,false)] ++ [(115,false),(117,false),(118,false),(116,true),(114,false),(109,false),(135,true)]) hs closedAll.1 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [hp1, hp2, h110, h127]
    · exact hFq q hq
  ·
    refine use ([(108,true),(129,false),(110,false),(127,false)] ++ [(115,false),(117,false),(118,false),(116,false),(114,true)]) hs closedAll.2.1 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [hp1, hp2, h110, h127]
    · exact hFq q hq
  ·
    refine use ([(108,true),(129,false),(110,false),(127,false)] ++ [(115,false),(117,false),(118,false),(116,false),(114,false),(113,false),(111,false),(112,true),(109,false),(134,false)]) hs closedAll.2.2 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [hp1, hp2, h110, h127]
    · exact hFq q hq

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1.H2 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2.result
