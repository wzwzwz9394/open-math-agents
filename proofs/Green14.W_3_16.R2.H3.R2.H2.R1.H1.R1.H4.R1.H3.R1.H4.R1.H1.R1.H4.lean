import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1
import Mathlib

/- Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H4.R1.H3.R1.H4.R1.H1.R1.H4` (p = 108).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4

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
    ClosedState 109 238 (0x501000000000000000000000000000, 0x280284000000000000000000000000000) ∧
    ClosedState 109 238 (0x411000000000000000000000000000, 0x280384000000000000000000000000000) ∧
    ClosedState 109 238 (0x441000000000000000000000000000, 0x280394000000000000000000000000000) ∧
    ClosedState 109 238 (0x409000000000000000000000000000, 0x2803d4000000000000000000000000000) ∧
    ClosedState 109 238 (0x141000000000000000000000000000, 0x280684000000000000000000000000000) ∧
    ClosedState 109 238 (0x101000000000000000000000000000, 0x82806c6000000000000000000000000000) ∧
    ClosedState 109 238 (0x9000000000000000000000000000, 0x2807e4000000000000000000000000000) ∧
    ClosedState 109 238 (0x13000000000000000000000000000, 0x2807ec000000000000000000000000000) :=
  ⟨
(br 90
(br 136 (k 7 12 0x96a1289295154fd371660e71b25dae2a6a093f2d47d5e136a5a36af15ea728e4ebd09b21d3f9d8a72b4a2a6e4e4fd275155e5148f25a8da42ab13f376b890a4ea55a54d45612d3115515096992e25c7f5153ba592d4655e2e29092a47dbc4bd4d375164ecb11b1ce124851b4d95624f1b4fd372ad4abb10b27ca94591e4a8ea43865c9d3d45d3748d2b49895559414f51ab9) (br 132 (k 8 21 0x54d2f0f2ac8654ccd5452ca4cd24348de3c9722f51224cea439565b8cd34d1b4129a26f2742c5cc4d2f26f1ba0e84614896b50725ab3a0a2b91046c9d1ba0a2b711324fd0711e5597256acc8da969399a89a09532e4abc09045ea9256d84479728d93651966539a641ca72ccaf34d3e4388f254544e73526b3746d322b3494654a12b18d964f9768f4dd6e4ea844fd4d9aa9226a9baac872649f236e2455194b72223371c08a8b029921c9b90e4eadd427114152c354dd3d49d96156a55d91a5051b26b37668a51b54d604bb49da7211374f8a3468a5558a7c6d452e4ab578890e2ab2947521c8b113452429d4dc83284a75b88723657af5662bc57aad96c10ca2f51e44e8a2f6364e956b1) (k 8 19 0x28b47093a2a366ad051748c6a90e21c975997a608af2354e5582acc228aa238af5ae52ca5a5d3f3356e5dcb43568291846a3d1b2ac348ba524ca388f226d14d596cd45662625d5e938c1ca8598be9192f615248dd04bb2dc71668a726cc12dcbb182af1664d93e5b976cd053b5676a0a471349e42485270a238b36725cc3c4492e0a76a91a50962579765b97b3b528bb938599ae5d94b1b49d0f4b6271908f3559a5ca4e35cb70bb2e4a735e5e228a76aa85912468ca8b811535d9ae5b944712c4c12472189c544cdb1aaa6aa4a5658b02b89132958287851ae630a574546c6a8d589a934b43e429b9334ec48676a52668aa36d744e330b0bb99a4e9583562691d1491aa2388bb50b365a15ed54dcb72ee3307)))
(br 135
(br 92
(k 8 19 0x354b89635526e999559fd64beab2a888d12e9f966d5296ba2bb476d53325d37aa933575915563b2914f5570a586bb4d11d2cd4a14b29ca9293a8aa156eb49175474ea2a8614a849883292cca72adab4111d6aaa33d15daa9aa3548d8ece491879234ea4b8ca27b1d4a5172768da4ebb0de32acd4a575375554d5052b11054ce6bdada66d1c60d3ca492b4d292a7d2ca7ce6520bba7a3aa4ca67ea1959555432b3631362169b5b9274f474bb31e668f94325d3f4e4c79194b0a53c982bb31e4f1513d49d3346d13aa85757655966a51d70a47513ca84f54b1d52513ba92746cab45d2b09)
(br 91 (k 8 18 0x94a6696a730729e9ccfcb33043061248a2653509668d1665218e8439671d44c4eb3509306aa344bd23a66a1355d294d26696c1cb33072a7511d534cd3a9148e99a424cdaae14898bb3453f2ce3a66994999822bd2145d1112e1a93a2191259c745997a4ea2e90b3496a92a0a3290c4cc132d949b85d8933723c28576ab2763a8991d8b91d4463e4de3226e4ec7666226a79a5892345dc749f94a941773f1764ea94b38e98514a94a7ed160431d1254d05216688f2752989c944cd438e92989982474c163854a44515c4714859b15) (br 99 (k 8 23 0x539ed6b46d4b2acb30af29cf6106af25e965dc9c2c50e4844a51e56967555d483966950832ce5299a36939419693f90b555f3b0d51d6769381dd56d123c992c446c8b99b06adab456acd0e494d54544555a59a1c461674f49d3b15a59a1c5a3557549485454751564555a59a1c6e604d115a59a1c822ccd129c964a5594b45493a4c9155696259a1caa2b4970eeab2ccbb2f859a1cd215a8722c97264931524caacbb29ce62b4d127446ac48aaa4bb3e9072b4a722515494b357c742350e4c93b46c8f41926234891e4992555e4b8af4e8872549d244a5a7e975989d5e976cd15e559625d9661cccdaa88aba8888e2a09232d4cc5dc9d1b4852a2ac9d554eb09) (br 105 (k 5 11 0x32c752713729e3a29aa79d84c92658c54a54de4e26ea584aec8924226cbb939294e5214b676c1) (br 89 (k 7 12 0xa512eaf22e4b8a120c974f53e27c9712d3d4386548451244a9a6e8da854a26f411c5715eb3438a42a08b6288ca53c6522494a2aa5c1d424dd074f52ed506f9b8a52bc9123d4e13f294de0e23d374baec90a129d95ec1) (br 85 (k 5 9 0x22a48a1214f1d44d4a14a4ba555ebb14f57a12bd354d1) (br 83 (k 6 12 0x236a524a5292a4baf4a116941d326097a252812431b528b2a94a209f94a36a5508bd2952ebb234d5) (br 93 (k 8 20 0x12d13f295bca38175313e8f46c6091f370ee1dce6b791e8d8c19b856c54c12b838a9b2914b37839e42949927e520ee1b8aeb3a7ea61829f9ba360bea14787c3466e8d848a851e4a51b578541dc9f29652304a50fe739b93f4551e8d8a4528af12950d618aa7cb10ee2fa95423d20e2b8cc2bcad264a594850abc7f3984f962a147a36470932c542102a126d4a5108ac9ea6b09272969f13e93948aaacb074fcc19b96c5089ba162fa854a5897a4c89490258a851b578992f4b14799424e2a4dc779f9824dc4fa6e56c9c7726d4a6f060c9d0944ea62b471294934e49f9482b65f56c74aa95b0914a92c9e6e22a992c51e97) (k 7 18 0x50c85092772d1154684dc55329289b4a94b291150d4955092e5844adc45125a8488a9492aa1469294953e11e7b2c30b52a83531429d27f1b07b23d064d84bc453a8daf423a8ae157358494c1c2a4f68da174f50890a84fa14b83a85064994b4ed1b42c934ab5441a36b122c8a94a14f8aa3445902a594a36c1)))))))))
(br 133
(k 8 18 0x12b47d1b485250b8c55219aa228d9114851b98a4a235219c909494a2c851ba089f9a2a7a93314953909590a629ca4b41be890cd51146d25272a6a4b414aee613153e2a88a2e9fa3646e4a2ed259cd2ed222a88a433145d1b4e5252428dd06be455394aeaaab0c18d9762ee7e9c84263a97a3e88d5d2552c95a3f3f12b5ba4a6b977334b8a5c253f4cd1b32d1a1558ea5e8ba57094cd2547d43372128a915998848b741e7689a3aa11399ba5c56aad7615e832ac294a24d4824096309083579368d9466b9764c52f33262559314bce57a26651adc89aeda26a91d0b19ca2a84abc4ba628a86b9aa971ab314555e455633326e4baed9719)
(br 131
(k 8 18 0x49c88a4ebb21c9f272b712f45e1243acc5e8f64090e49932aa8b32ecea2a4c18a8af31c874a9aa33c9b344d5254a718e66abcc146cb493a1249e3a11a668bb2bcb73062aba8668fa4892ebb2bd2a122bb2dceb290955d94e5488720cb757a3c57a744ed5b26d5e67b565a4569615d2052d595769fc75172aaa0a3a969ab279ba845196693933226972de4bc9c5b9bc5296e794dd7a689aa474aaa2b0921252e4e8aa66af638c752d3715e5349f84a3a89a5c296c2476529ba8577190a2c9ca14b5825e97249d1d15294916cd2e58e0a196d2d2931d6723)
(br 156
(k 0 0 0x0)
(br 137
(br 145 (k 5 7 0x59cb56f22c599832115622cab17297598b367cfc5ed6b17a5cd2d9f27) (br 140 (k 6 14 0x52a4aaf46d2714a5e89ac5493a52a52c5424c4a55583111d2ebb2365292e93b5c8d344d516f93a3626297c9d471dc975d8a746cbb5991acf10927561a5a528aa42b7) (k 8 19 0x2570947d271626a95e5996f2518293ca48d9ab212422a4bb8d81665be454f94a369891b95a4b154453f25611b354462e8d94798c245b9aa5d96721a582a6831b322b2a9f15aaaac33c935d859b349b224875796e608478af4e82b2513a54942609ae599767511e94c542048f2757a9490e954b8a34d4952bcb33044baecb633c93932abaecaf2dcc103dabca335cb32757a4c90e2f4a113617a42bb6788f17b4523a9d4a56e9732897068d5ccf4fd2eb724e53aae4baec2053abd3789d354509124eb34d71aaaf304bd3c853a5650b3c22d2eb32dd064fcaf262262af9f966bd0a35b95ec13445e95ebb355562aca322c4a64e4ba2e23d6e6b952cd15694b44cf0891a66a3ab051b2d)))
(br 138 (k 7 16 0x12b45ca288da7ac62cb438ea4f230a55796223656b5c8d95aaf6399e5db4c2dcbb2ccda408cf1f4b72ed524acb45b99e2ed113050233c81469314ad1e4bd2b6386095b4531c8f28a4798e98cbc33cad2bcb132c8fa98cb29cad63c9d1728aa5a5e93a6b1b08893258b1d5b2b6984b946ab98f2b475350c195a872d4fd1b5593351d2716297a96a3cc52d095a874298cd497a5a9ad363309) (br 132 (br 85 (k 6 12 0x4d4abcc45dd2e25cf64d5419894a60cacb7ab34750c96cfc5dd2e52a7e608894c49aa8ac129636a6cdc4d69696a6e294c12b4af2c5a717) (br 105 (k 7 13 0x11b2648da6ea50a12050a3a8a15291ac1097528a52368d60ab48dabca2a362b53751582b10735288f5155e285825153158b2c1f542528a52858246d2d49d4e46d211371ec9b49e36bb23d5acf08f25c8b5692a4c92623695515625794ec7) (br 140 (k 7 18 0x2f4ad33cb32dcc717a52c6c478e6beac29b93a63a5c5995a6399e5b8951d4852952e33097528a5b2aaa9a8f493a6e638bd8d8bb31d2e4714a40a6e8d98e48962511666596e678951d4854b96c5895a13a44d9475255355e94a2c596679375d9942cd7a6389d5b9965d9bc236bb33cb75295a4d4a52557a790aea954d25d76599ae14a3eaec8dacca76788f2756ea11356394a2859e8d) (k 8 19 0x2aa47a87274842d96e90cad2f5842b4b195c6c10236a9495b4a8229535256aa2dacea5656cd44c96285254a5133a7a5656ac3555085b9dd2b2242e4bd2c4b72ed4a1750a3a912972882ecb750cd45525493a228d8ab55514b613d53e4e95a6288a3755214950c150cd545328bb3049f32cd722eb32dc9993f95a9688a4e8ba5cde294892b4b71ae5d98e5e96e56a2e973c89fa972b4c51149d1746d06304b12dcc746cdc1832b3aaaaa2a6a4a9550bb2ccb74acc1a9cd495a554211eb735c5b9aec72bca72551b2d)))) (k 8 23 0x296c732cbd18e35d1d26d56658d728d7b2b4dcaf15e699af171969b8136af5e99e948b165867ceccb4ad8e8314aa0dcd4b48c4754b3714a510ea33e4a4296c658a5579945d9be324c463d048e98d546aaa2cdc5d95f2d1969bc8d2e5153713652aecaf052d125da955e4944ed153758b2ccf0d75893a5694e3989190ab128d0e225452b55ec7698c72bcd31624fb2cb9172752145ca951b272aabaa5a0e654b5d5f2e4af152a595ec734457aed5617a52962d72bc5eaccd141853a94bb2bc8710e57b1c26d76cf69893ada988d257922c72e51b1b0cb2ddae5791a236764dd4318e65cae3a5cd4147d2b4dc8d48e4f21))))))))),
(br 136
(br 135 (k 6 10 0x2e4b5484c11560f655d4d47398971327b0fd262e686bf1724c9122e52a4396a90b5c2e4f28c95a5fa42bb) (br 144 (k 6 12 0xa2838d167a2354a2648d5a9916a70abcab452a245fa545d89f558d74ae6e0caad294a9a2c941959124aa29448d568ea4f9ae144a28ea79235770d) (br 141 (k 6 12 0x4fae4b50868f92616b395cacc59b04ab15628caf5c96ad713e4c94a54956428b3568ab27d6a60b3c1cf0223e9528ede33d2f45d53a596551672cb09bcbd7757cde4999e1e4a34f93727d56bb) (k 8 16 0x9c9ae67d5c449728c8a34f4c12fd579cabc6349b5a90a19654d7d1d51e9ba527d1251d5324891a26f312ad6a7112faaaca2fca35a94ab996aec2ccb52fccf4a8955a54d4f519409655d6e22e53d548c133d5b5352b16f5caa64ed4d94c6467b42ada9b61224448e28c96b3d1534dd5daa96acacc42ecafa9a6f2596d2c52d7a38867a94c12f525297314486099e91ab755195b50c133d5b48eaae683b91615315c84bd722cd54b8994714f5319cd142fd4f4aeaa0e89a329474acbbc291352e625d4a5cc4fa448651c4b59e8c5adea9b4257d55b561575146b58c8bd2a5614653192854897a752a4bebb552ce97a7aa5a3eb5214a789d246329edd497d96733f))))
(br 134
(br 135 (k 5 10 0x24e9ba6694a434d2ec5357e6b976649479fc94a9abe2ae8e9da2ec113f4ccd7a9a2f1b) (br 141 (k 7 14 0xbb21cb329b5f242aca7a2be571ec9f9ab3c0eea5cd47b33eae339aeb3d4c2ce6aa1912679829ea4e33e4ab08a2cf663170ad254b1579465c9825bd276596667c8c60922152ada66b3648c96787523290e357f26b9b5d8b928ca92c4bd2edaf2f) (br 144 (k 7 12 0x4495240b24791439da4697a341448d4655a4f92f4a576162cb2edae8515948d2fa293b2ed575652fb299433c56b2479a686496235cb165cec65c2eae518c935c9f6565e33cc9a1a542ed5a464c925595979d4336c958cd72c6762ecc98589f266c935e5f25) (br 159 (k 6 12 0xbf2e4c124ccb33c2fccf32d5ab192297097a5d965c97a58b5ca3922659aea32469da16af11335e5ea992685aeca698292a862fccb2ee5f27) (k 8 23 0x58596519832928f3b2c2d8e252353cad98313129496c3812b6a6a469aaca92aaa324d7c0d257112356e5f194c4918ccc9555214f2525714c5824955e2cecb2bd3a4c525d29434971b270b2aab494f5299798226b29a6937a194d2b543274c12be4f6914d92a62a1a268c8c150d2593d8cba9659392f5d52a26638cbd43aa92f50d3149ceb5d0a9d84cf5353192856b3d5b4c63227b1753460d1c4ecbd3b93d5c33d475364a2bf4db1a9e9d8a3c96629e8cf4ee2630298c954d9189ea632326a4aacb4d10a4aaab4311342aaac10cb2f66260947a6c964f512765353192a268c88732cc155c92c5c4e9832f4ee4f4b0a6c2c7b17ebae253154d4992a8651d69978bf59d3d182a6a4b3124b4924aa6d664f45)))))
(br 140
(br 101 (k 7 15 0x9c947571179c8a3ababc97aecb7aa625f7751d534c5634ed1f96d2c9789735c92d5d479ccfc67a16498a1244952950252c42eaf754e52f5c867d5d474e52f4e8d751e5333185214a54d53a55c8430a5124c3b4b50e3392325b2f6b89ea96cf2ad2fabc6c2b53a27b4d48d475594b4bd7294a3727) (k 8 15 0x123b3962ba9cab909f5c9564291abf3344a57e5d8af2d64e27eab5f49d908b92acb12d4b3097395725987b2cd56bf2ec9fa665db3e72ad1169493a2ecb34a67e90a4e728599ae5da52a9cfd2139527478bf4285d8b32ecd7998959ca4e72ae45da3c39572395ae66a7499a7e2564e72ca5472f0bd2950a19ab32c287b24d72eccf47891afcb3324bb33d561772d52d394cc99a72ada9842ccc8792a99b9653251279193e1924795b2f1925e99b5315d771925cb9497d5d66172b35585cd4c874bc57947236b8a314ab3d4d5f4b42ce5e6f077a9a4e9327d7615b5721cd70ad21d66559ed9f1b))
(br 144 (br 135 (k 5 11 0x2955a4114b910bf5696442d765f9f45d97e715e48917e579628d96a66a54495569c93a9ba5349) (k 8 18 0x4f53b19f391124f464c955a27a38ab4cb45071928fa4aa04328fab692a56a744e54324d5e0caa4e154f4f4ad5dcdc9e9829ca5ea4ca49a9ca22444afa4d1ca9a89b9d4f491a5e659899d4f722324af304a9c293d3e8649cb4d19b351926586493eb32d59f3d4a9354f541256f219666a54e5b685a9832327c91a82d4aa2cf0ca3daaea7c5c3056a46a822357d507822d7520eacf32c7b307236d2465aa829a92f45ce54d6db795685d9ca4fa6b5f1929694324cb3a09419ab3c33cd73364995c45bb957b293e3d96272c5e4b1b129a19414ec9ddbe4a1aecf2db298dc4c32d2f448b24bccb328fab692a324bb4ac5f9925d9caab14a4499a6495345928c927e72aac21cb6904293968a38b52ceb0a651766b9928f2755b0b)) (br 148 (k 8 17 0x14b25e9cc9c97a729ecb4e512f5da5614abb286a9926cf27a97946b38b8cf27d2f1925c957392731743953166adc5d2f2ac65a5e87b384fd4d170ab2ee865d6a699b3d2f28dae9389e97298a4ab372c6d3b1ca2733d27b612e5313963723059d7759b0641a1c773963693c7c2955597a6a92946608871dcb394697b5e364bd1b4d64e46ca19691b35dcb130e5a9abea38bb27ebf3264a555259c8c92ee362b4e520d3344d830f) (br 152 (k 7 14 0x153394658a3336369c9cb1715627ea6325392ecc12ad9e728a1c6d452fd274e4e58bc948d9ca46ce592a5f235547295333d2f8dc7c22ebb35d2739533928cf8da5f132722c2a1b04cb15647c9492ce65b0b) (br 146 (br 135 (k 6 11 0x46ccd11e4b94abb3245da2ec14fca71422c452c4d76ab14a162a5aee9a226a5aee7e64b5c9f9829c87b54c449ca56b053f558e6bf) (k 8 19 0x16327652d6fb1d84b191e9bb2aa2d444aeee608a967d64328a2968c16499e91ce4a291252c9ce513d679ca5144dd65598b159583518b91733ebe5dd1758d45a99634b53d50d8b53545396466e5a949c3954264d866a22e91a85911175092332d870232495a842554521d9250ab46953d396eec0a8abed86f24ac8735cb1b32a2cdc558cd67d5d27396822ccc154cab9aecf143b19ae95afe72c5c2acbb3359f350e5af99f4dac9170c94b62ecf504a0a8b234fcc1396731b272728a0b3d538dc7c5da92aba9629749b1836a645f99aa11f6a258d23a0a76176a5d254d17e66e64a9ac8919cc536c2a9945a8a0537998ad2fcc117f239c860accd772c2c9d89dcfda119a5e97e5d9af2d396c213fa3c9c5998285b955629297a86a0aed4b4fea654c8735c6bb3e3713)) (k 8 18 0x28cc128a5a9cb4918265964a49c40ea52acac132d726511b0ea52a8c5a94ac11826532d724d0a34bd1b23c8da2687cd59569446d0f3a91b5add4b0a94e55ce7472844c7b97a3629582b932c6a2091b32cb25d54917272e755938e4421e89ae582659238d8b932d1b32e1489a1e228aa32d4dc28ca729f4216a3304e58991387d541ae72c5d2347c28d7648c4e5e2ed233343db3e3604db0c5d1f09a32c6d961464ccbc72c6c52b2c7dc882fec28dc5d0fc2a841ca898b91b9191b8fa273d)))))))),
(br 89 (k 8 20 0x464579730747d43067d05426496a2825c96a9ec76a6a68d726c245925ac761a1532c4c198ad65adae8eaacb5888a9abf1d35e1f1b0a3cc52f8ca8a92897a84a5ad457b2457afe1a474d787ccc4e4a52732d98ac615f319298b5ed6b46e3a29696a733126244a4b4547622908a4c74b950e1f2305e98e65993455655e12e5a957195150f48d2d5c93926e96b2c8c956c91565cb1e3a264ad14a4c88715d564bb2cb526ea293a2b52d5596abd2e5af0b02648f55d1bbb95d112628da22b147556296ad8a5aaec14468eab3d8ad2229ab06a620f534985e993454a49d182ab2e6464a52d05f942a2d2d194cd3f4b4f634a3b251113dacb6154c47c1ca58f664d0ca5931435922ad118c885475425ac6d9e25a5596abd182b93261713) (br 101 (br 133 (k 7 13 0x579ae529728ea225ad045263a95a8697a229a841aae4b3708d5794a639565a89745d722e549495ae585494968a8ecb4285722d49115d504b2a52e492a863a16a3dda4c2aeea56bc644355e48aaa8c92ac9) (k 8 20 0x4ed2627a3eceee651ab61732ba98ab2e4b58d95d99cb4988e24a942b0b2494a729aa4b4b24e8d9172368baae9622e55abcb9475270cf93a53555f88354d1b4cd439b8286b9a77172f8f64babc98a4e912371d64c342dccf4be66172a5a4f338b92723eb995a37195045055614aab35cad8c96a10d5cd565695ea9cdc55cb4aaa5a98a82b52fe764dd3f47d1711b5596e5aa336324e554634654b7314a57a4f53a58bf2468711276979254656e678634bc8ea228cadccfb18127a5ac2af294c12b50f3b1ec4951d434c79da32b74185cafc93ad492cb4c94993b33c93a3363ad8a0a6f1d466a651897c652d25f259982e51d5bd054d0c15095a6496b3b233538d8a0a6f1d4965707)) (br 133 (k 7 16 0x12e3cc650f49ae4a50b9235aa5b992688c934526af0a1304d157a3a7b16e68982831263060e478bd3d90f46460a9b3320c935ba6c8ea7c25ca15c88d2d53957a8c24d365297222421e9ba82244db254858258992a1182b92555eab14a4799225b0f2acc99da3a5cb1c15a52aacaf156b16392e15a47a5c44a9256aad7a5a891957194b51b47572d7) (br 137 (k 8 18 0x2b437a8425c9d41e76959cc6aae49d8bf2f4c93d95f4ed1745abd1b099578ce304355424a9521ab3b58afcbd3d87b378ab8a63d90abf4990e9b10e3d9264ac37c5c919ecbd11795916935fa8c0e64b90abf498de17257a3693a990e464c952e2ea7182298d54447f4858f3d8449825195b610a65193b3da3b252aa44a1a98c44e6284c128cad5c852ad6d555c284b15f9214a5825e9ec8f264a31825ec4429687a84bf23cb1225825ec955e8daac2b4692556a649825f8a339a96232bf4b4c952cf6324c152d0628c4b481465424ac1d113051b23ca520ea92b45fa46bd4d850d2c8f1252a4ad3047b28ce6bf2d48dad6c955b3c67855a4667c951b50d7ad7) (k 7 16 0x19e63c7457a4a4e6626ba3b111af1945c2850d1331ec9341e768ec3d192d56e2d54e12d4e56e5896b31474b9518a5c3d190a787a3291a0ca3638832850f6bc6c9286097f312b452d2d98c96224963a15b11496324761e3251d0d74758e5a9825e96f1115348daf0f14a5699f178d85064a4485f9ee63114750f03da9aaab1cb54a95a23a49b1cb935ccf869374361e8bc6e762e4465235c9256bc3e56ab))))),
(br 137 (k 8 17 0x2764c9ed2323c2456e56a848b9321ad6e9713abf0b12b4bd5382451256b24971928d57966275453556e21e56d6c29cf6732757e930b5a66932dc8745cf62de96834ac354835156e5f8b7192aa8ea8eafc43d7e2fca92dd929d2045f96ed549a2c152a11ab1925d6e4b4a15c847c652d10e5ba0d7a1cc9d2468bcac5cc74832b57ea315360d6e2e25cadd83b58c64c8a5ddd0e2322dca78790eb93545bb2676354aaa56bf5052d0872052ec997a6c4c6e235f06325325e97352d1920e53c3c26e0ec92aecfafe2e6eeb38ce6f9d93b19cd741ebe29292a84bf1425fd2c47973193262e28b2d2e4bf464c997896a96a143cc94656ebb) (br 101 (k 8 15 0x2eea61731ef1719a3c9c49aa68e85092e9321e0e88cec8ea4a9da8e8ad0c4952754e0e8aa3b3317264976589974fca9dbd5b60c8ed1c8ca4a8ed7d5627eab51cde11d456a6b5906ab3d93d2c543336772b08ed4cc950d2b27688a334b5594b4cd3b43c7c8e8b14f52b1ae9da4e849734b558a319a58cdd4252d7e23e95d8452aea9ad248888228aa238cf5259689753507649271262c5673b2775b20f334ae331709bc65114549ed155e27b114a42fcb388a0e8cd3d722c53d1629e956b9222a59d91547c5c98e94c6517668a5d553d938b931caf21c932fcb117f1147c13d2bc28ea4f6ab1998919294b923292ac53117244a32928ab224b998afc5fb363b23) (br 145 (k 7 16 0x2b4af2c51d3542451d5c95a262b958a5cc73348d15e3a95aa122a8b95e379722363a56afc276a598c6f27d2e21e57a7ecd5091d5facc2849fa9eb33d83da8d3d2da9695a0c639722657e19a5c9bc992fc7b599928b17e5897a6383e94287906cd31c57afd669311f0d53922a94a23455c8b3284b9529192b48cd55434f64e4648ca56b12cd3d31cbf988355452b48d45572b13244590e57afe3aab) (k 8 18 0x1746b2942c52639a848394952a344db248792f1cd426497e35c4fa5e5ba848b91d334b15b93e972fd6611d8baec8741883284bf12a285629797ebb4990f25cbf25e5baed373314264864c5d474bc97a4e6643d0c6ba0e8b93e2fd76a314a98aac1cd426497e1764b98cd74750917c456a6910c6bd92aa522a9f9ae52d0c112528d75b535319e97e73558d72ed4f1413267a5fa5e669cd333d8952fccd4184a97e731625f86aa54bf39aac1cd56531152fd574320d162dc8322a254b12fea61ac6aa54bf39906ab4d8bf0972dd7225cb74888920cad23d41528b9232a5b1c50972b76baad472b)))),
(br 136 (br 90 (k 7 11 0x29449d5d52af427c9d93952a5b142664e264698991a3e85392e9d23d4acb05994acb8997aab046a64ab659625eabc20e91a6e4e5789d23d4a55adc8c89b466520ba5e8fb450fb29328929374d2b32d2f48d55a36c3) (br 85 (k 7 17 0x23a852548926ca952c2a54d4c48d2549d4890e25d3645d4d25d1313b315791d11aa7227172654acb1172654a62adcb10a55995ebd1624883fa62894fd232ce2644d5ec714a46c59b1e6391690cdd173f8a53788598a2a4833fcde7e4dede2249510c97132b329c9b4f851e2685b2c5321699a0d5ec3) (k 8 19 0x68912c32f4ad29c6893a47acc5294e5993acb1374c47346d296196e52c98a3b5d63839aa7434944a586659671308b619973745d074bcb41f4c3a58d1204b732cc7af8c331ccb9b8cf2dc5bb2cc5226c714a3d9662f95e8f99ec3418ad11d52952628c749d5a83238a532cd111d5295a628ad54a0ca22dccb31cc3196294ad5b98a638a561a0cb6152b730cbd328c32dccb14a67a0e83378988f65751d52b0c9d344c52b4bd41c11ea541ea64eafa2946d94adc988f683b1d1a26ecf344a732cb326ea292a949a252b0d2f190a1a2694a6e83588a1a3e8cd15295b88325d6644d8f230cb31465a33294dd1b0cb5790ec7988b72bccb15e9b90ec79d8b72c4af33ccb15e43b1e3b0f))) (br 131 (k 7 20 0x48d3714d5babe678b31ee469bc9cc718f13058add72609aa2dd8e5254d29f3d0a9ade964d8c79dd055948459cfd2f8789da7e97c3d1a43ca74b887accc5142c79b851682b7282c72cc5156e59dae471d06798e9bc754291ce418ea7a829b9ab0f48e3b3105e9669ba8acf29cc52dc50966b6abe62b1e3b2d09ca1e91a5b1d49d315b84dc754e23a5eb3cb5304c5578bd2956614f1d28a98d058f19) (br 133 (k 8 16 0xb344c1ee4a9ad041f586898b99292555cdc55a34a09626884ba4eaed045996f4b187379493755468c966ab50cf1355d589326aa6aa1137167255c94a9dc3c8996656c46c8da9a9faae934f34a50cae821dc60a254f3145597252b2c95892a57412c4c14d55652acccf15629566a19b9290cba0a672516667cde1f1d16695956a192b24e89a8b5528689d7d6a4ed554961f211964a4cb19eadad34f10246ae25eddd6d57ac623459936bd5b563618abcad370975599e5b94acb19662936c324a61ace3a595714a49ca6ea2a4b1d2ccbd28ab086f9ba52c326ab8a4a516528e9255eb3e2719) (br 139 (k 8 16 0x98a42b90c153ace4192d95a3f1d2572727e60854a5646c751355a6294a420a5cf64e89ca5215a91d4c65a4754f2c294cc5438784c49dae894cc67abeada9aa9443939506fa12298982a52dea614ec194c7494ada92a5a9a9534a63b1349e32cb08c957315794f4393d14f195fc6094e4c51f4f14b558a196a332b8e92d2631948e26196a1c3d235cb1c47d134b8cb53c54a5246d2c9f8ff135584aca5215a84096e2f54aa3d4c97ace5f4fe4f92f2bd964185eabc7f89aac6096a16d6352ca45eb1e32c3) (br 140 (k 7 15 0x4ceba94a5a53d819e8b333e824cd831d14b53d5529f3d51e52afa5e19660a7b2931d378ea83311966798611b6198e30d9e8d1b45999f2d2b66a9184ea5acb344c71821f55e59a4acf11abea5ac3949513055f2c3655c433e4240ac260cd5235e8408c233d4260ce5234952b4a45c696a9983354b4ae9873117a5294f60d163b13) (k 8 17 0x28238902589aab90b96acc4197314d86598f3146a765c93bc48a5304cb29ca799652acd6f290cf1f4d5919514ed7a9a92d25d23131878b51c696304cf4c5659b8cf968cf91d449b96a9192396cd49b8cf2ce5a91c9c9b859a4acf91d0e531305ad352da1a6e989354a432e6a9da53372da92c3c32b354a6de27f354a52f2d0fe6399f2389c8494a4a918908aeca4a99dade1f1f1319a95262859a84b10e7214c65a112a7a57350a1b6aa4659169d912b5a9f5f3166e31ccf91891916548e253ae4c128291b142bc7d2e4b3294a0e25521277b5b5362faab354b9af98acb166af936cf1234c58aafb1c9994122d5352d665395b4c499cf59648ca53063e079a595250acca5166a5a3ec1a7ade1f1d0c7559421669899f1d9b96a13692d6d370a794b1d44d314da965492351d8ab313162abe5cb1e1f1b)))))),
(br 130
(br 159
(br 99
(br 155 (k 7 17 0xa4c75390c58ea4a9ccac4e4bb5b98ab6a6aa8c4d230af98b2bb7aa2adc2483ae65be9e9ca7a41d6144d734a5514f42c7224728292b76b5ce4a9a7d235d861d65395ac1f5132e53924506444cf519876f95867d3e97270d73057ab68ac9ab27213515b491cd67a11a54966c3424d74d6b62da91aa539314929af5157ecb1b23696a5292862d64344c5c8d063a6056f2ed4f84a4733) (br 131 (k 7 13 0x2b74b2976f29289a5c6192257aa4bb4f45dca49d9866bc4450656bd9615ecbbb5aa24ed7b2ee525ae7aa7c9c5754f5063a97a5694aa25054f93ce427cb32deba2bd134c96d34d27a797b27697d6cbb11a6ad34355523196eb361c545798653e2333) (br 137 (k 8 17 0x8b1acc3116bb2ad2318aa8a6a52e4e20c238aa849b4c145523b99275743e9728ec97765750924e9aaa325d49412135b5fc91d244ac944b58267a46238d66bdcf2e650b7c396649e12a0abb610be4ed4b46d663588f1aab3619512a2bddbd834584eacc6b22c82299234542fa469531e2dacd574f11148d525b92723cbb2cea249c42cd4b78a893a2aaed2c5eaec84c6e8e771865b8b32ad8a48cb72cf12187595054793cac93a6a21288cb549505514751a2ad8a46d0ad1) (k 8 18 0x5b4b90a5c9d1b48d3bb98ee314d59e9a3252e66892f9edfc91d249dd6c315512cca94e5272b656d672519e778da769193b66c8b46e674f0a8c9c3fc8f0aad8856894b212619a292c6d2f24b239ea9e087698b130cfe3897aa89671b4be92d70fa9394f28b2723b3b5c82ba8e3f99e7711c530fe5f28ea7a3d5e1fcd317245a34bd2adae29e9da8aaf17a49d1ab915f5ed2746d1a264ab629ab0930c5be5a5eb5ce22769ea8fbb1acc30af2e776d315e61aa41568323d5e2469f5cb145e2bc62a4f091a4678eeb924e6b156d727a46a5a5e8b92f8b930cd62f5ae71228488d31d2369394553e66b9146559254ecf6284be47abc5b89f1aca353e4e4bc2493b5d3a061ad7595c5118aa67990a7b3dab8aa7aa3d848aa4745a684b54d4a93a30dab271225caa448972c52dd672b))))
(br 107
(br 94 (k 7 15 0x15d2ac9ea22c9a2c9b9566111e9b9564ea5c92a7a91d2c5ba5a9aa6e1164d96e8f2acb95145bcde564765e204b92ad3791c2454d3789a3a49647390a3dbdb76054b13e52ce463236a20fa850fa33ab3394d8714dd59161b6a76acdbd399ac6ca09619ea8e2dea3acc8f8da7612e25dbd47958b32dc8f1664799c973589f15e4fa3c973d82b94a3291e7f19c976184ea0c954953727) (br 104 (k 7 12 0x475354bd230b12dcb34096a2c4b52dd1e52e521672b9bc9c26cd358897559822ac3692eb13051a23c9511a369a6b13e89392e8f24e571164baad6b2d0a32548f27c9b588c312761cdd4a294c6a8a4aa8d82294955588d2949b2ad6a26a4dcf4b5475671b) (k 8 19 0x14ac334c52b044dad4234ee32ae42e51328a71536bab8a6e29462174b72969263c7d1572d17255a8b4d4dc55a752a2dca54444ea5a952c8951c4455395ca8a92d3537318b72752946d37368a52149d0cfdd9292671e968b0b6ab92ad45a693a953b8b9304699565ba2c9940cad5128288a6a528959182952394a364ead49aa470926b41608954949d294b16788d91e559742708f5a9571111e8da958612a5ac9d352744e9c48888b20d0252a468d5c8b923c5c91ea509b9491eb5125298d645a756e9f0a1274af29906275161369d8481fc8b528ea1fd2a6527a8ec6c3f95cab6189ea3a4ec9c7127b355c891ad446cba2590ac32c5822640b60d876359fc9b28e124c9169d2ad6eb3)))
(br 131
(br 105 (k 5 9 0x47430ce241a92283274cd1544572a925e9ca5a8a8c360457c9e569523a54d451772993a66d1) (br 93 (k 7 13 0xc32dc5296eb5284618c22954216ec34b916354974c8b930c9b2dca55a9592dd11a0a7c4445b479aa505025151d85a6e2053747672bd0af21c9f2849713e4be1d32a08b92956ab309730e4e48a3a26f2d20626d128a6aa525ca6f33) (k 8 18 0x1274eca114a8325c51c4c2a5463fa448714f4cd46b914a5c8b99d90e89a2c998b95f57a4fa6c5ca5a9c913c387f2268aa5a8ba789b1a4b9a08872e49f2956a3149f2f4b728c974c8b52f48ea22a2a95a2b30b91368f2757a4a5452e49d4f846ae49d5488716a88a7ca517a4394a8b26566af1375484796e8b5ec4312e5bacc355169f2a62a11f0b1ed2b172a9a529ba2c5b90e7247d5b1664f895a5297c2d1f45c5485adeadce49e1362ba5c44553152529bce4b627c96a2a97338a910b4bb025bcac85af6664ec9b20c871ec9b9935ed630ac1596e30a0e164ac962f4b64d8f6979384ed0b47af47722c47b44a911e2b86faca229f21c4f9525cadd462547d1672923e85a66d523d5ec3)))
(br 103 (br 89 (k 7 15 0x89a472d2e60ca33212471e4ee41ddc85a46898b921c85a6a54b0d138d853e3a95a270b5b53584a5b3727222d138a95f670da518ae57a3a4b485cdc96cad3d4be124dca64dd13227514a682a192b10f4f59c8f06b16cff37618a0c6d6b4ac22a5f5125f3d9282e91e439fc672a4a327a852f5a327226a49358493942447a57279293d5352d2f5a3471164d9720fe519170b5297ab7) (br 94 (k 8 15 0x9750c953451f458c6234d12549727cf62557677095345765191c4494a4a895345865c9ac56d4f1561212b25d27518c63d9f62622d1152847d2e8b5c8852346725c37a94bb2e4b127d868f0b71988e919271dd572dc5b9c44a8e2889829d37823d1c89a569e8e2b6973272dcb60deaf21493aaea322cb746889ab7630642e54589a565b21245a749ca3a99a4e8fc2d2e9b1162a3132d88a49d33389334d52747e161146f22d3a24f4b64c5b13d3323a89a8c61a2e6e83) (k 8 17 0x25d86a514252aec4da36af11ab909b5c87719e9e295860eeb920c67608c12e48d53e6e2948d5b841a34a5578a7a4a45abd13284a329493a26c114585b1e96a9a9b8a32be4e2bb0c5793a2e89734cfa46937aeae52b2b2363f9625796e5d8bb5ad0b46ca2a372b13361a363f90e5896e5dcdc8d90e5b977133b84acdc8146c4b96e45ae4d62544cc38b0cda504bb2c5238eb5444ca1b68a58ec6c4950225c8b58a743a94a1d4a54eae53625c8d22c1ed2e4d8ce45ae446a26b724a998c2458fa4aaed1ea912e91a5630d4f505251866b8f8c322d41494adc25062ed1e24a3ba949535491a35369f11b19c8b2148d58893a0c478ce3b92ec326c8b1373326f1b528619473723d5226c46d4a9f0ca4aa8d825857d117374a5455b91318643a264da5576d1))) (br 91 (k 8 14 0x2be61b6652e9f2b44c2eda2a794955545504c395a269ac2c53e3a95ac6918506172b60d4348d5189ce484a8a6196d5853989cb42f8a93b8b1a2cc3479773310b11f6b17abb9b93620c9ba18c28fb0b8989d26c8f0b941936bd9596f16f95a8a8f02ba0d1395833c754128e1644d7737051c2cbb9b936a1ca5a22a337514b92755221c6f13c9f12923d4a4e97a7f199455b351e5617b3720e169d99c2e4995e8ea9759c9c275294de3aa28d12a6264aca96195d2d52553c85af69d9369f0e25ccac698e292a2628e6ed113a5caa64e1a2a0c753b23a52d14c32e4689725ecde662e4a94d46196a47a7e2b1f) (br 143 (k 8 16 0x10f1d1aa92a449b16aa5141494ee9e936b917366e4e46c5b48d0f3b1aa15c5f1dd7359cb61fc8b4185dae641c9d573781fca658506adc6d2d9b8d54bb0c9d1724d46f11b1b10ebbc549761aac23c8926d5224a7726d3e42c6f5e85288d96c859bcab25d2a2ad8a2ad127709f2a50e46d299392e8311b4ad0babace4b97c8f6193aaf2b2a3a762ac8d294992c4c354a6a4746a83e91b8f6ec9d8d95d494d16fcd59d87120c52a565614d718589da865f494dd9dd7727237571a241a5d3ed3) (k 7 16 0x12525c2a4a3ace4baf57625d4759c4d3d14b42d664dd0c40a8e529872b34c899069491e42c5b52c4ec6cbda6d6711e4e9aa30e8a8d9732b0c389d548d8c7ebe562da96b9d3cb5aba52e9e958bedab4630d065ccf4c0942a0aa2889734ae8f2502dd2d6b26d2b3f84a6964da5657c189921adf435981dc9b25c6f5e925285524b5671324b3d12559d0d762de85a8f2b50da727)))))))
(br 99
(br 151
(br 154
(k 7 17 0x2662626976155a25d16f89a6f2d12250848a12a125c9f57d33608cf1ec99578c349c9154923455728d182348a1304a9469b4a6a5a1ae65aaca92e51a752264cac6b6a4e456ba49c693685dc9cb99ea1423499849259389923460966ab8995d0951513572c5113ad8af58551678d75855191982bd)
(br 145
(k 6 13 0x10944d1d1272e51d8da2a5466684a4a475874ce73672cead9ae83a4a89dec2ee12a58b321c69966d78da7299d252b)
(br 163 (k 6 12 0x12b11b538ee9ba56545670951492aa246d158cb5c8aa4ab911b213158c9524558aa8c4c496a644ebb27) (br 190 (br 73 (k 7 17 0x89a6e9295b8cd74938fe62aa2bd2a49ea8a929134dd19496bbc11072b719aeedc4569ebca124655baea4bad276c5956ade8c536329eaa39929a4ba0ead9a534ca92b719aeaa38f113a7a7a92deca7945aea13712728dd24d1) (br 55 (k 7 18 0x20e9ba4a8cd74a8aa483982bd20e8ca4a9ef0441ea6a5a9eada37b72b656d15a9eb493a37a311b8ca0e9ee64454daa89615456656d4b4b98283e3cad929a795b89a7a92dec89a96a8a8a93a3684dc44f62a599824969a8391badd9c4ba0ea6d24d1) (k 8 20 0xa8a6460aa2512ba92ca4a2a4e8da12a8dc444c89c551b49d09b8a4a545335318b493442847925cab61d4e465164c8d384a4a2269499e3fab74f42525bd8c3a9c8da2d09b8889a1292c9d5f2a4d327319ae909a49a28114f57509346e2314bd289154c8ab9489ea52ada934f29e992b68ad7509494d14085444d25466ba61d0949469a335d237a340b322a299085292b6466ba81c792529eada4b5dbd91544cbb32d5b52d4549d1b426e253c654f56141e926889c286e2b0aa22f5822b6a4d3c8aa335d1a70925a94c9502688e444d3749519ae8ab26489a335d4950940889a4b5dbd9451f4c349d1b426e26893946e924b))) (br 199 (br 73 (k 6 14 0x2728da1293acc5122693a3684a66c1057a975d8c9619ec548ca4a9ba5c9d94e998d654516c59770710e6b8fad12a22cc978ca6e89a0e46da3712baad915a7a4a55d5b89dec545664ba0f49) (br 46 (k 7 15 0x5930459914311b5c1182952a2a92f483a265ddec8ca6e89a0f712c241ea260d4c59a0ed109754aa262d24838bd8c9526289752e4e41da62ccd7177074945ec4ef6286e22ac2f56d1b4ccbbb39a23169281) (k 8 21 0x10730258b22a6ac24cebb192a4144c1468ca55b14a592f2718283b4cada9e92a0e89dec6b8fad132629699d75162675d50dc42ee325498a46e4e698af55d9c5998b4909930cab599094cd274b93b4e51917250ae33d2c3538a89bdbc674b58216cd31acb32668b839bc4ce0e55a2a2ad6649d824b8b8ac268acc62c549717ac116645c1cde1522a5992e6097a8386a97b192964bc9cc0ac2288ca60b1483b4d0253cada9cadb5c60c4c5dc1ef6315a222ca149d51346e22cc9741e92270af6a91a5e93235cb91990e2bd5623293a5c4c9866aacc9ec54c1276adc1cde3922a289374b96159a0e608b11fd6d2a4c534c45a349398a69a644baad025cd5b35d4f4945dc1d13bd86291a812ada2176c346c872ac6a95681b892944d0746e924b))) (k 8 18 0x2836d474b1ab74d2b689a6e92d74439ae3eb44a6925aee64899418ca4a1f5a37b29eaea66849a371212a5a728da6749113474998aa3684cac4b93b56cbb2b6a5d76324651346e6e4ce4a56cbb838adc64c5a773744d07d1899a371958507cc8d721c7d688d732d5b2b71353c59c96f623ab325c8eb3d9353507a49574554b5153913a3ea3a5ec6e5613346d1541eda3e93a49d394569a4652541cd18ed9c476264754d68a4b7b4b45dab649d615bd9989a6e4a64b5d23692a9a8ea0f492ae8aa969ca372bd084debb191947758507133aeb4456e2692dec4cda2b0a0f4922b2b22622b5d5053383a4a476325748568913bdae244d1d58507a490995e878a93))))))
(br 131
(br 150 (k 8 19 0xbd20461aa461f0533137a5a569d937b596b5853b506264ed33948c14a5618a8bd27622644c15063b5d282999951f51daeeb42e689aee4ea7a76ada665048b30d3395e8c444b761a6627b274ec95ab6d744d1daee645855158e769b853ced132ed4f93a678f15f58e76b7a4ea5a664ed13296a6c753395e1453d5f2ee769988b264adb0d3395dec89a3a44d1d619ae44cd7474b0ab32b3e92b29f1362b44549a6a884752c284a72c4fb1d2276d244af30cd7469134a97b49) (k 8 17 0x53d19595512933718a54e329bc4c4ed5389a6f2918b2b48ca287369d91ae9415153da589ed2cb652d39a9acebd89ed2cf62bc608feaf95f5d09934527679d9671132e4f35d2bb515d855702b4873aed054b4ed4d17a274b7b7b56c6d14a6c44609873916fa0a9aa5a73831862bcd3b5cf6572730258942608a4cee720de41aaf3b94a7a15e67a2c9916ec39593d4ec95b064f152eeb18958d65ddbe4e49f7e49f5e49d5b1af1ebf92958c5da96c7c9d1e4552349e9e49d7f9d92707b5ecbb93dbd7f0a995ab65db3cbdab69dd3d8652459d491dcec466969d9ec8ca2294a2c12c7b93927a2cad5f33))
(br 147 (br 149 (br 89 (k 5 10 0x162499332d1624c9b54d0813796e5894f848b72a5329d1824ea14245264cb141c4a157986d5) (br 103 (k 7 13 0x962d97b4e75e2f1551e572509a36713e9ccdc41946258fe3d8b92da3c5e9625495e470835ca12349865794c1a22b1a25b419a63d97c5c9a2849595ad11619374f515535226b14152d53418d60a6af619265054f54f068aa8f13) (k 8 18 0x92ccd3d11a578c33ca5a7b0b7478feaf8b64e861cb45e87347a6651c24d32749b93a3fd7eee5bd970f614cd77760cbba6b3d4f90934c9d2124e9a64fb3e3fddf262ef6f57c712d29d25a5bc28d34b49d1fc9fa6a5c3f8d14993b54d4f4d5555043166e53d3b1d46513b78bd2c4a32128ea7c24cc3378be4fd3c49abf2e25b794dcbd2751dc1a9a26a4e98a5ec251b9e8bd5049d53ca99bcd15368e17a5b9bc499974f29a65abe66c104d61260d752d4f4234c5356124f5453e96f762bcb72a4852347d29eaba972d11a42cf51dbc89dcb51d5153dd28a7a5a7d1354452a5c9aac34ce9b15))) (br 154 (k 6 13 0x8aa47735b4579dcd117a91d8465966a6a47372ba44d7aa6d5444d33a5889a9a4f9ad23cdb16bd9963dd3c2e6468a891b5d4f4dccb4688d264da4dc992cd416297b3d27aa698a33d7b25) (k 8 21 0x5b54d47461926588cb468fa62cf4506daa2c4c9ba2639867966c2ad28ad3c9ba7c495ae59e9e962d28aa9b4b2d92dbd8b91726b95eb312e99da49ba9eb0a334d13ec127b156597d4953d3d90932c67966a6cdc1b45767a2b135d92558447582a6cde775d1968d8eeb983d830d3ec15ad238d8975da9c579dc8da3c4e9aa9ca46b322a84a46cb11a5e8d191b5e7a2128aa361af7b26e9f4e4de5ba473daa891b2c919ec27d4f1ba7848d4b5394b5991e7b4dc2467b247a35cdb753a6e5bd673b129445235388aced114a756cbb071b166bb8c93753c35e7aa8976b7acd332de4fa5ccf92859a2a91aed1b89d9c2cee6145bed9d8b445478c89f13f19658d151c608faa6967196b8a3a2319a796f304c5906cf196af336bd9974f8984ba3c47accc127d4f14d5db3e6f53))) (br 155 (k 8 16 0x2ccc133c59eaea8a9212e8d5f4bd9aa732311d60a7aad96653cc36797948c9ab3d3d56eae44cd79ccac919359595f9cd14546274b22257ca93163a53c5bb1e9aaa6c116ea8aa69a97695b3e272d29e64c59692a3aa4a3acb5f545192332b4d59e28e36a7b2b63d67bb8849af2b63c599af3559eb64ac49abf67297356086bd25674d6471b21216f09244b930c4897261ac75f11e5c90e4f5348cafeaf9bd2e2a4691cc87152c32365dc2410645cad6e54ae59e2c75f11995b1e1971daeaa74f14e8db3d825264733) (br 107 (k 7 12 0x51c8aa5b4f12a4e87f55ebe2af15292a0c25394682e69f15425459a8cb496324b54552c6ecb38490a3ec568f2b29e8ca6a9ca5a1a6a3c55454653995cec455510d3a7c8cb3a4a5634c559665791f47b3a6a52c8526b1548eaf1b084c6535b7846c54b35791f13) (k 8 16 0x9c9c54e59d2446a3259d4c9aa2246d724b5592de3a11695284b3578d52cc9d84cac4b515a584696ea9a6b2d0b796aa79b4550924ab8a72a9a6b6b358a8d25391528cd4e3646c8d95f4b70c5b2325be6e571325a84a37230a745853d25538d8af23d1d23b8b18623a587b46eb62bc49ae4a113534d7261a128f95ccc53cb38d89ec565622aa6a8b2b9994f5c5672de0f65faf99ea787328cafdbcd34793559cac959665dc6c4ee9e2765733848cb5244555f3059647d3c2ccc14a519a7a76a28c123cb38488ceeca2d34b38acac57cc12ae9e53d6627b1552e571b5795d0c18cce49cd8d350cf9cd455726b4b2729aaa3455b461c3352cbb6789d59c6c4653bae8aeca6da9ac562747))))))
(br 104
(br 141
(br 107 (k 8 21 0x29ea32ce9796ca4a567f1561aca733d16ab88626e3b55d47194fe698ac42d4a0eea526d82539560fe9f33ca726cab5e8538e28b27c6d26ca330479264911d56634d2319c6d588a72acc12c4b323f855ecb7a8f674af261f5592936f293855ecb7d9d2bc093c2d5122d453936bd608a329cbd2c59e918c1c09843699e588bd9185528ca72f58251c8913e4693651b05235a9cc28d4a2d2a55a97a588234e64094a3fa7c9b14aa728d822f4b16793d4de46182bd1d4b559c9c26483125662856248ca5074b15a9825245a14a488cab32d4c1204cf264b136859cf42967ac109f23cb39ead4ba2cd231162d8e76f094424411a5454f9165891e4c883529445291e4a99c4dd1f9a86520e4f5926d7a14ab12f4cf48c52936c1468bba948933c5ec8cfa85) (k 7 17 0xa50d623cc33f946b324659aec59ca59ea4ad31373055b61860b0d27245132954e2de54b0d13558a71875b478bc922a744d5b17a96b05771f05d50837a6f6d6349edf4da4f4b63a8a18e8bb3e89baae939631d32a5a3c8852047d2941dd133e9e45b16658926655e92d2f453952609bc3e94aa114a58927968da654a92326e13677aba4e3394ec324e9b8ae3bb0426cb129ea245af51acf))
(br 132 (k 8 15 0x39d4c99aa6a7ac28f19621cc35dcdc60a9a5989f1572f13e97dbd6323d2e3f96344d4648d0b304c369826ac9c2d82a6a473723e4ed71460bbcad2e59b26a6d2c59a9a91ac6a32eca792b5256747cce6e59cb34ac2cd2e699768f06597d63529124b92b42cbb5357748e6e7310b2168d1d47d2f66e8104fa057b5767a4acc396d864eb71464b8da32873204f25890b12e39d4c4594620c774b943371034517a2e893aaaa4cdd458e9943f946458471cccb4ba3d4a1744ba5e93c758d5f4ea08b5288f519364faf4cb2ec41ac4a1244fa4ac5257a2b249c9549ae8fa26b2b4452f9ecdc97a2688a477d09b42e4a89a4f5325626a7b4542849d3325e568587729d1737146529425394758987532929ed851acf) (br 153 (k 8 15 0x14f24e1d8c645a3c1ce3f530c55154f61a3aab51c49d1d47a8a55cbd2924ea7cdc2ee6e11695cde9e30c95c9d1e11d5296b4524f371595063aab8fadc9790b4acbb2449b4a64e11945b1e88acea4a573723e95a4e8cd4c4d45b1e63e8cd1449d4a888fa2951a96ca58607325c49284655291b375044ad4ab8a834502b58d2f52d4c2c75d305755154b298eb3c4654f067d64b753e5295c2d2f2a71f61867db4a8a525d282888bb949b442e528d534bd93a7707) (br 147 (br 148 (k 8 20 0x57433d85566ba1f75a12ecfb69239e8a53163a25d874dd23de8c2a775d4f51dd89592835d4f535d2832a94c52d463630c2a8f5d5b571564aecf6c799046e347d4f45999f1db1955452aace8c52356d5c67a13546b0c41aea8ac1199c2b2629cb7bb91f4b9435160e51646d3177315850f489e542d1345d1044298a8cb0a91566ba5775aa285bddccf41cfa1dc9f2ba9dacc85e3ca1b329de14a1b1ee3aaf6719e97d4edb5120e2359e598cfa98cf48e6b2d) (br 155 (k 7 14 0x2eccb42d1f15da6a4aa2a7ab091da087d889e49a889b2ee25cebac59415c535858b3d3535a59359d935a9d442a659b2c4b2a6bb679672cd7154d6b52d3b12eee919514ed5383d8c399766596154535858bb4ed0b28b351775320e6199667cac761cc9214e8399ebb2ba4aa6a8ec2ccb2b9556654532b04bc861d66ba9ea3e4eea28891f535119aaa72d) (br 162 (k 7 17 0x2d49196b3d0cf2ec832469939af41e4d3544e67d1534ed2a3e96b2d1823054b1d1a616a58b5ccb2ecb70decf3981e4fa9697b1f5460e4b6be8e8b4419a65b8a533d2325b0726483474e63b0795e8fa96889adccb33c96c1c4120ce68e92412e735e8ea3052d4a89b21d6a5711d3ca5a4752697a3c19d515e9072dc7d96a3a65) (k 8 17 0x41c4ec6732d4a67a7c92a32a7a0eb35c46591f35ccf2cd074be165a54d2ce776714a5999e83cac197239e959a0834d766a96853c7c96c1d3d4788fabf3d4b5353148f8a783a7a8f1689ea6a96a7d414bd0b25a9aa569ea3c764f5514d5414b49235d1321c628ea4aa447d23e4b60e9ea3cae2bb355452d328acd048fcf4506ba2acd52d23e83a7a8f39d8428f1f53d2b6791f53d4e34dae4be0e2cccb19658b4c5e99ebb4084313e47b4c5b2ec3e35c368cf15e2c9da5aa09615466a88d7d1d3150716861a8c5b11ed319ebb1d842b3c2f51ed741c92282a1d6489cd483a3f1151cae0fa5ea5a8eb3d0732825e3ea791e52d3ea712e44982d714bc59254b5068eb3c95a76a5c1ce753)))) (k 7 15 0x1418ea347d0d64d95648d9e65a544dcab6b96eb5061c7c58c8b8fdbd6e53a8e27689d8d2b8396644c89a559e2da48a3a8d04f5a954651f46194e55982956ba8c53d5f89a8e44d9e2bed722d4791a5e19f13244b335e0f4b1358fa222accf2dd07898951f4b554e8a44d474da760fab726c83b15538eaec29d8625d2b225231b47d3048fa2291ad5ae5b92b515234760ed3)))))
(br 149
(br 91
(br 89 (k 6 11 0xa5a6e47907091bcc317a3793226e5cc9c4f45612a30c3168cf57cc3cc99ca79153f91e67abe83a2c97) (br 94 (k 6 12 0x18288a4aab9079cabca324a9e91d96d2c28e6e6bc2447d1320c8f26d2e24c9b28d9e44d372e60e4454a26d832723a172cf4dd5b24f07a08859564ea6e81b884db3d07388b92ad378889b4dd8333) (br 84 (k 5 9 0x18648cdc33ca62bc7aadae4ab14557871445729d28a8e8b98aa7293a94b5) (br 64 (k 6 10 0x8492eb928434cfa9293784a941f59644a7441b1419ed725cab5c8b926d8217241a271526f334254a26d3a47d8a8b) (k 8 18 0x294651f4b52746791383a6e8f8a549d1f4dc2e64f074f858a94b52741f4792454a5a98a9f188a514b2747d370fe57c1c19e83abcd352e2a33d268b1dd7483916244a152845c5467a6f5752d2d4e5334698b491454b63e67a6e23eb95152924e96cdd3f350c5398c120eaf28d72a28894e9a609cb5d1ab92ad452d4a58e69d45914578528fab92748f9387d2e48923ccb25e6e838af29699a270733d5f2129ca6737052dbcabc2dae91d3d164f2121969d23e4e6993333c6794ad741c99c7d16590cf9ba3e23c8fa9483a74c54f98c448d68fa0e49d1f41d1e47c9d45885b06afa9e0e633b045bb7c9c8b9b8af52cd34ce526d15e11a4ed3d9eaf9338393357ccf9b9331863e41d37107295724797741d0b9ba8b2734d3e77)))))
(br 107
(br 94 (k 7 13 0x23292d1d4f4e50747c5588b13745c24bde4d2e9dd5c84935465572168cce55f4512557cb44d54384a8a96d2c0cf262fa7630d09da83dabc8f64c57966a296cc99fc73898a7abc9d424b330c619cd722e4a0a74a0d4e4a30461b3e6f2710a9cace9288b6a54b4e5259a92547e322e5134dd674964f1b) (br 89 (k 6 14 0xa6a128ac6445a0ea3abe7f13a4c96a52abc67972a309f33d3a1025892e4fa761227cc13786f4252a529326196b2712d4753d9392d9aa331b) (br 69 (k 7 19 0x10b4942957255c5425e16898812ae2b57172a311a4a4da3ea9a9e85aca44f51aa6a3a3e92ab923ca6a7a8eaae2a4e4ab26f2632c46ae54d4770e2ad4d4f6f6af0b0d5d2f23b4f8ad2c4e8faa6a7a34c9f214ab2d54d1f53d4762b45053d7b57a9669ae4c31724baad1a368ea11ab934ccb3e92a5a93a64cab2d4a35de6f0916a579572d12d9aa331b) (br 64 (k 5 10 0xde952948d9565294d46d2a42ae4a6b4c9929ea0a4a848a52c64ecb0850de4ea5612c1) (br 59 (k 5 7 0x2e4992ac918de9d214a507fa59464b52569834ebab92764e2763695) (br 54 (k 5 9 0x1114f9964bad4cf11b34e223892250962c31292753e4995ec1) (k 8 19 0x2d54142421499aca222e54b5d16a919264294a8dd24294b5496ba214a59ea9a96cd42ad5e6994144461ce491a22a4c248498715468578d93934d093e82845ec32bccf28acb28aa9b0455983a51076199660a8a7116d37968b52ad3a49c529a6445727d504b524ea5c949ca4ea5b0e9a950b52e51a3a8fa428894e909172619565d1727d17284a345153793945584ab8ad343049b4ea6e559a72d0c1968fa46c6d2a4506f44523228a5ae923296924f54d4b66a184710b1bc8b638a169bd747d1969b99e60cb493a9669982306723065b4d19e55a752a4f19e619822350b5c9092129d2351b1832d0c33064ea5d352a5912a9ca5a1cc479824b68a34b5d16b4d1f572951829ecde4e514528fa5352ab94dd29196ae2bc212a2d752ab9196f626f3d4752d25a3ea563663)))))))
(br 131 (k 7 13 0x5048b0a993ccc4ba72678bd2229f17a8f146cf9381bd169bb3c54c9e66c325a2232752e82506d64586f52c66c474a952a5c9e664cc4ee4f4509544e4e62b549ca8a99ca485a4e8f61abca193d8aa5a2bc9b22252ad4992f6c393941a5acc5055e5a9824cd72565676183aae44cd39504b5a687d2d53a2ff67ae91596a564e8e8cf1fc9728ab947516d3) (br 103 (br 147 (k 8 15 0x274aca2252a6ab9304b106aabd1b3e8b92c51a2371a24471284a332cb13053a2bccb2c4c196a54294653555e2949f589826d13e07d1bc614187d1853695578af295961251bc9b579a74d4f5720de9560a045291b619961974551e619264db4d1b5c82da96239154b8fecb12a3ea6d5ea929e1729b1868f248378fa52a54848fb134dcb90fba92f8471069710c5796d371068491e6199ece25b411c4b14464abd23688a5a46450ad26f4464a2e437abe8207b578fe6f16d37298b91252e4dfaf2a65ca0c5cd2c35547378487f2bd86b3) (k 8 18 0x7f2be3614a23abc7fa59a74f15f2f28a42c6748d9b1974b34e9e48c6730e5e51467d4b57a668db36338fe69a474f2472f3bd5c14b579dc52ceed3a7819d233788b24e9669d3eae1a7338fd9c2468ca6b5752cd384a728985c9aa8ea8b334b63e9722a1a6afa788c952af2e4d34d68a465352ccd38490917b1b89d1c212c34b909a593557e5a5bd574b5390ee2baa4a2c649ea5b358d81b8c30dd2e65c2d1929e61aa51b13c5b0a947a8e6737)) (k 8 23 0x22e6696abc4fb4c8ab0c7f115514a2ccd6722b1b34d5e770e620c9b17da6658a512a4ea64d50b62389d2e47741a969f27a16abd354a526706584174bd5c9038b5151b35515498266be9313b54cdec3ad6af95ede172609bc6a91c8496a8385acc23e99a168314541a96cb3985747e366ab0c6aac22a5122c511204a98a8cb52b4d5e236a29822754565abc46d5ec33fc9c57a362bcee32c265965c91517ca54a95f52c5b20d6621603acd7aaf93a3c61946559a60b922e3a5eccd2d25b45132445352953e2d45317a995988f11f6124a37b55456184fb2cb130da72757a5c5849716c8357c28d2d13102504b54ed255e94a32d32b334e4f47032f0b84a26975dc45566bbd1c65d5c9a93654a87455ec51e2ad32eeaba8f4b29eb3a329da2739147598eeab9871b57cbd37)))))
(br 154
(br 107 (k 8 19 0xd223cab8492246caf25d728d109244b9468ba7523647972a51866799660a140756d1356b2d0fe6995e46cab448610c31850960d744cdf4235832d3288d49536950888e24ba7d6a488955094a67996579291944ac6d37608a523d6e6d142579565b88d1d5724c90a30d252654a77109184a7468ba368ea429321325d1728d4aa044bd3b47e2aa2a721b467a6e8d8d88d968a1c55114953b4dd2d15ea5c4c8aa8b1f11a96a6f1b4aa2c888af49cba4a537369099e8222c3529325c9822e56b3d8d8b52ae5ab3084c652548e969692519f134bd2d47d5e56467ab66093d4650a33ce633cc36f182a8a834b4e6364dcb9b2eb0a3e4da9e92a7a4dd2553d6b26f7acf1675553d496362951eb0973851452e63eaaa4b6948e4ebd) (br 103 (k 8 21 0x12d08da52af2ec9f60855245425d20430d254cd1b2eae453d2593a968da6610b32e9e152c332ac24dc9d454e5094cca8982889023dae8a12e35d127aed84810db11268c1285112c285aa6812e69a424425254fa5e40c9d339ea9422ec21eaa2888a544d093688db0d1326e5a75139426e6a78b32ecb6aa49512ac1368c3304b99ea14295862bc30d13b6b0430c6f22d8240a949ba2622d4240ae52a172a11849118646d7341545528d14e9288dd045329d25898a728a9b84853a24c1184711662a9467928aaca544d92e53aa438a35865650924e9ca66aca1341544acaa29cd8444cbb448e220cb329cf25490b54d2f40919526d34528eaba3f1b5784dd1b514a2acd45b16849798771584b8ac285a0450ca961c454a11685a0493a3e4dca722e365d64b411862554553e824fc44939168dd8572bd) (br 91 (k 6 13 0x1452f5331454a4b92f63eaa9452e555549662e5292ccbd9ea4b2712756e8259d1c918bd2cca913b52d3e54d344254f32d3f239394d2f68a56e5b37) (br 87 (k 8 17 0x2a70958c4f612a7c548cce52d514b4ac6a8a8a2ce5a8ac4c89c6d250b353d7aae9115469a53c296da6d13277204a90952a5864c96b2d1525c9028d025176a75756660af6261864c94ab32a2b090960a9ebd9ec9c5b4b98a915ae8ab51533a68c1968953148d23665a953e2949f3189f020ea6896194a4fc6c6523d293684454a4c98295234c52e462972d33b92529c99408454ba3691aa2a363049129e5a954582e932951b4489728d22240aa246a955229c0ca16bb2169723685a957b1f) (k 7 16 0x2f4a926e3fa7c44e36258d69d8bd30cfe5192eb30c52d4bd9e89ed35239ba26bb1425a91a4f952cb048d2f4388b1b4a54f9e92ad30a52acc52d4c118296b2cd34a91629e69b0d3b1631e4c15d89730a79252c1619115c447a4541304814a5a72714d9baa694d4449e9b4518a55957698c12b254b0cda49cb94ed1b1b282b0927b6882256b23148d48a9e2d68b2d4f853c6c29d83274cd7b1f)))))
(br 94
(br 164
(k 7 13 0xee4bacca55dc1e52f53ace4b891a174f20d43abb3c1732346d1367d1c42d518da3a91a7299a5b3725a99a4ab71098ea4692a5a44d2d5795133cb329433d2fa8c8e36d70194dd2e58d3767a464ee6653c16f332c6a33d5868a1525db3ca58dc7c29e61dc4b18ea4628e91ac5419694153d2342e6707)
(br 179 (k 8 17 0x2eca2cbd3b4dd1d4949eaa23557d5bcb0afab796ef6c5ad6495374f59747d6f27ab796c739d951a5941584b1544c14dd7626f414755149617270a0a5cab28a6ad7e3e27aa1a9f453549ddbe4ea38cf9785da5daf52e0e9bccc465259b95e9ea764f53b2df434dd4f9396f35d5758cbbafb2797c2422719a5a765da6e97a4a1516787353b169b52c53aae83cec89a6e92aa2c6aec5db17832769bc7c5db2683dbd0b938a0c9e121571f56d4f51d2f28ea7b3d3711f49d87079988caa292a16d72a285c9c52982adc7e3753) (br 184 (k 7 14 0x42cc5544103612af2a52c6450d1983a6e97c748ea3233260a9d412d4deb42bbb327d2f85da9d4142c5792e528ce7d2d56e44519beaa3271515063e859378e93730e3226eb75464f33232a2a3a93a230917d5aca58ca168e88fa6f9310742e72aaa221f56d8cdf4c2a6ec9ad35193893ce511505454751f4f4b4ab6a3cbe3623aa0c9d2f8486b2228b0ccbb28a93a6eadd466753) (br 189 (k 8 14 0x1072272f4752514588b02a089f47c5bb3d772c288c1f5650561c397d2829dd8483b56c65dc6514ea78de812fe89a7583272de6a96db09572d15751e5e5b90b6b9615f467ae4d593c2441d2f47e8a559076a907b7ccc50c97b4a264bc9f25f4353d13938a3d3d2750d1367885c6c8dac72f217472875752c97226a7a86b4b26444a59296f42e77276b8abac6d71ae5059f27386cdae65599f1b0ab5392767cce3e4651d2de8fa9685b265650b47e77274ce0f53) (br 194 (k 8 15 0x14755d1d4944ecbb27ede50539b088eabc9ca828eb3c9741daa4f5732708fa3ede47ec255cb4559076a90749edf3313d93a169dc2423c9f33d5515130672a0c4c67d0c92a5a99a874f93aae2e54f50d3d0b95555e44ede4959ea1925a7c9d2d4ce8e46d2d2375757d4f14192ae6b0aaa46c7389a9e10e87276b94150c939af3b4f4b0a832d186cbaae9391e4b99f338f96352ca0a86a591f9dc9d3d17261cce0f53) (br 199 (k 8 15 0x20e4e65ea8abc8e91196aa2bb25a8ca5f5752d4526e9da262be5f092320e6a7a070226fa16c5822dc83a8e84c2d6b2aa84a5a9cceec251e225dcc1a8c9c4649b53d9e5b95e26ec14460f332fa47d169288158893a8eabb3c9f53c46d9f1f2bc9da9e89a6e8fb5eee26697cdc99d3c5fea2b0a231fc986ba8f73584a3d549da4b4f13b53d2d51e4eb78cf4963699c7ed214e4bb2e97cceb62bd3728d2f2d6b7a17270c161cce0f53) (br 204 (k 7 14 0x1254f488cb54520e8c90735cb7276b5a164d98a5bacf4e12e773984eb04b14fc9c45b2e4da0e4dd6541cef332c29289ba26a1b3c8da7caf10288c7c96a6ed7bb899a5f372a240ac2889831fc991f2cd6155496d0c52d3388a5f25b4933ad88ec9e0f53) (br 209 (k 8 16 0x25eaf11f4bd3b57cb447d4796aec9791196d5c839aeaba2697d146baae97c2447cb360d1350d7633d076fd1351d8350f5644f165a57733d07b596941e1623f0733e97ace772715b47e8a6aa6e41d2f4dd162e4ab4dcef331274b5338f9274ce6e46dae216d7c9cd7cb423a8e468de2dc6d33679370b7c9e329bb5c295475aea2a0a231fc994f33d4750c50e4e58e7696c7d33b491b4ceb655c9dc9d3383d4d23) (k 8 16 0x9792d83a3eaf20e22c9f2ce5a4b6a2bb2328e9415851196d5d4b22697d149ba764dd3b4962624c6f204a551e5f092ee2dd4f4e60e464bba6e0bc9b67a0e5be9c92ce492a6e539aeb51595453da5a174f5985994a60da4cf2230726e9d8975d937774fc9c9b91f16f3741d2f45ccc8f85dc7d4f5790b47caba3f1b6b8c1604b112d4e582c09637d2fa3311f408de52ab28b283252b2a3899a365152d459e4bc8daae85b5c9296ba7c9c49cbb42d9e978a7c9daf372d6a3a225854a51d831fc992751c9da7292b5c9da4b4f16153d4151e4e92a5e9691953e671f13b16cbb93aaf43b48539af1b11b5393ea34dc974ceb616fbea8f19474b5ade85939be91f42e772724e9dcce0f53)))))))))
(br 89 (br 174 (k 7 18 0x264c314ea513957d415152f898c32c4a8c9561b9852986afa1c9c24aaf5bd2f15f4393d1c2becb1ac9b93d3c92c2c4654353e4e85a7d3704dc4d734954393abe1972750c8ba7a169b92751e5ecf15e5184e92a5ae14a1a4a9dda5372869bd364ed7276a589d9837b58d4b16c97132a39382fa7bbdaa2506169dc9e730726e8990710789a5295314b596a8a4752d496724ed4351d3d4b62b49) (br 179 (k 6 14 0x6ba3a83a5eaf1063dad685a6ea5ac6218af60ccf2d90b4bc9c4763249e8685a2649d9ea3a6e9eaec4ea3a92a7aa392f27caf6bc6c57aa2a5a8a8a8d74de3749) (br 184 (k 6 15 0xbcaa289a82a5aaaa2c9c67d6f13b4f93a534729e2768f2f14d5b51d9391d9cd0c97a873d0cf57d4f93cdc57a962d688d351d93c1c2373741c9ba0ed53163a4551b9ea9b49) (br 189 (k 7 14 0xd758c2bf6f42d5e495133792e236a742d3e5bd8310d0b6b8505094ea5b1350d9f270b7abd4f232cf4b64e85d1c31e2792ea751e4e13260986a72ec2069aa551d9357884a948151d9f2f2c68aa9633c3dad6a592ea793c1c858bbabcc3c6d4b978a7af92ea384a96aa39731b6b96e16b2d4e60f49) (k 8 19 0x11d4f561645513054d64c49561554afddcc1456e6a789d5de260b641abd4fa184dd0d2f27092a2b7353d4393a7cafa9f37236a1a16b191924b4f1454ea5b1350e4e2752d50d3d13b13a3823a96a751e5e2ec8b9bb3c579164b9274b51bcc84e9332746ca54089b50d2ad72c6a58446824c96a9d2964d141a69b4ccac660db51d93c1c8ea5a9e907579462969ccbd3725a8ac1d760b596a7261c1ec633d8751c9ecdc85972d78dd24282b6a5b735855565d4f44c57843a7d0ca0a5aa1b3e4e494b7aab7350c6f53c8a8af61e36cf4f52da3892ac2aa92d89a872753ca7d7dae09985a869dad72752d15839472bed72dc96c1e9385))))) (k 7 13 0x12d51d578da1699a474f1919dae22df1330c6a98b1d96892d348d2e36d5052d99a8a49451d9e8acb6371f0cf23a3e98aaf4d8cf32861b3c52a9aafa792d52d4542d2548c67c6ee72f0a7c6d9e99a5a8f91b48d4d16f2db9cdc294b16063a9194548d1d969234b50b9993b2e545475394b62b07))))))))
(br 131
(br 138
(br 140 (k 6 11 0x2b53d212998815f6a65698a425536ab1ca692963d74534a6967451954a186b5abab79aea2a9502639454cc9ea6697c9c5495b3144dab21) (br 105 (br 99 (k 6 13 0xb5a7eaad341ae84d669a8bcb4969f449d6d1a4b94269a8d264be94296ca41a56e948b7468f6484a1445094c82e96e88d3562ad07b57a122a4a722d86d50af49932c5) (br 139 (k 7 20 0x29cb73054a62a0462d534f52f20d3f50c14aa7bddcd1614e5bdef36b595f8582725f35ede5bd7e5618639a5c932bcb7c3890d3485d6462ad685c7511be897a7ea55654f18b1d12ab1446962d6d2b90a12655e4588ea6284ae4894b85aa2c6b30d4ed509325cc32d6a72bee729) (k 8 19 0x8f1c45aaaa56d1498b544696a50ae42c4a12d5aa4c57249d394b6c2a2d2498a72a2ab65555f52e7f530a52d50657d4b5a5724747d162ad2528d2d4d5a4852ae529354c52288f514d523ab9548679ae8b2c8a588d28552b4ae43caaab4d152919e5696257b54c531953584142a5a2c735291a6296ab919e57b5529368d5314ee14b5559545a94c540cac588c6a355d142a9a8a588b954d1b4d15a46ca52d95a5430ca9888a95c847d34ea2da889f54db29321728b8e82d516b923d1a0e6989366ba2c548d2b9568ad948b551430ebea5a2daa2e4892ec46ab452b04b51aa5aaa4b2152a50d2b94a48d18654b54c647434ae45c96ad54a4da354ee2aa9e8992ec7f29e3aa513299994bd88e398b9475aa449b475174356fa288d5509f4939aa8ea3502039952c32b4bba68c34cd72a52646b98635d45aaca52b21))) (br 150 (k 8 19 0x17357d4b8894b8e853c469ac7212488cd88962256cb610c32de7ea4a2f2915256b54b0a5208b5891ac722f292529f4a8c722f29568a3a2f312c5aa9715a4098a5251794947204b16a94412a264c346c44c16388db093f524b311b1794891235aa5b15a4a888b1d6546afa23499316c22449b2bcc32ec8d6a9179499423559639aa9489512940a36c24fcb30d746c5d2b8884451ac73566212a8d609bc446c245e526a9e411487589325998267863c4531132acd854916729668c733cc14a55a2b4cf2ccb16aa0c24e8bd65095893224517948d099ec70d0d357d5958e8d2642069b611668bca59a13258a9ab2b1c639668b8db2956866acca718eaf2c41177b5491a4dabe93b0c95b3daaa10a957622508bb5885b4cd4fcfd17949aab5) (k 7 13 0x27c952a44854a4ca2258a3d451822af876c55d4ce42142b8b36922bca34ce5729176295112c549a285791e4fa7e8b952b7a9854a948d5c844e4284ac2308b950acdab4b2225c9ab6916661976a28669468f29cc3a9911235722cdab5f))))
(br 142
(br 105
(br 106 (k 6 13 0x61b1c504912c53154cfc2a58645cac61c5c2168b29d175c852a048b14a85aa5861725381e2ea94ad1dc9bab685aa576142af30d8f21085a9691d252b4855263c9c58a2e2c4a7638a590853b1eb709) (br 98 (k 5 11 0x29423d4a5697631e3ba3d263f8bb22d4ed111657a16b5a969fa131711657cac1248b1d526c7) (br 82 (k 7 15 0xb911e4b88d28c912856e5385d29d62608aac2c4e8e62ecad4b93895a4ea99cc5b94e93a5e56a3e12d113a399454dd295b873618c32ec538fe5dded17211164dd2927442d1fbdae6722e613171454dc9d689362dd1e5c8b730cbb2e45d90aa4538a718653b44a91178594e3f9772122e95c26f681) (k 8 17 0x31c4cc84a9344689353d18e33c93909a254ab45489114509689622a5112c4d14e9942dd1f304b11323d962c722c4caa55a7d1214fe82a7932688b78b92d4853f08b90952425a345569d4c28a79084c996ba0ca3aac49929da24ad171d435cb92bd6e3d8d14999f2112d1ec9333e43450bb4c8ea3d9633f56d944c88a292adadcc16b8be3d95e4d926678d71ec991095bb1cd24248b26d62162a931c60b453b5515a2c67284a144e8a5994688ab2113732a433f0ca68a76ca15e6bb1c23e12d129e6baa4639a29daa9394250a8d))))
(br 140 (k 7 14 0x18ac7282bd45cd10c55d66ea0d7454d37ab8bd5797610abd6384eb1caf30d8b3912f8baaa4eda2ae92318ac74dd539cd2c25ea6849392eda24e529ae8d1504f345179a2a6e16ea713b5ac9753ada41acd3752ea659cafa6eb3cecbb52d8e28a8fcec62942bb52da3270c7569665497a3442dcc368a34bd3053162875296c53562f2d) (br 145 (k 7 16 0x127286a5aca28b799385d966d547c60d165a4dcc7336734912752d8e688d15267367113639025e8c74e94142893aec93952c76a85caecd75289d334a518ed5508b735c7f4bc6ab3cca25ca333cb731c3da97273789d354938e24d89f2956e973c8d72dd271272d9163db1d064dcaaaeab2b1d1b210a1dbcc55ec5498b5751450d5fb7cb58e504adc26972b) (br 150 (br 80 (k 6 14 0x27490b0a3ad94344ca5893a4a51a4254f30ceb550c5a6e94a428127caca66aacd22e143505214baa47329ca1abd27619622a54312d276389b2a52b4859ed5) (k 8 15 0xc75f45ecdd29274cd0ada9aad11ebd2269d5bada388bd4ae864dd945e8ea194bd638b71d53a0ea9bc853166a5355222645493299127f0a5e6aa2c49928239624a9242c896260a12a09d42456e4d8955a31cc13453a1872117ad14459a0ea4d8f64993ead22268b346b4515e31d5d4ad17a09221324e95b432a49b90a62d518e8b8b7252ad275a29093731d7a15a152d14c59ac714929d8363acb9925690e2c84ab6b289fc84b1446dec5a3c2a99e4397a619214c59b374a6aa1625699ac72438b2757d242aa99e61cdd290b2669312c57b653a84a4c74592b39adc9b1a2126c123cad63a8c4daf42451163a9c6658e2f288b1d17bea52af0e64595e94b0d8a8d)) (k 8 19 0x14b4245893a40a14958855749d29e4e2767e5bd5b27613550fe4dabe33cc793927a59279fb5490a125a442d068a42485212438e6ad274bdaaaca27e33b0e4ec9c93c25aa2dca717abb5290921c6796645a7e5da9452b349d2969fa722949d5b953750b35299a90d9454a4ed5508a52144e97b6551425d6e31cb733e862cccf2ed53211aa2569ea173f2768b270d59388730cb3a1c24ca57d6d14b4badc30d2f0b16f0914a6693a2952e4290b52e8a6ac9cde4bd4b2b73f33c6a8bb2cd2e7f1543549d4b9c4555450ea4e97b212952eb742c21d5a2a9866697a166a152850d550a186976a92b42d4b4f68b273c850b1d3f28c9fa2d2b16ea196667d2c5bc2422cc39f98e4fccfa5ce419d4a4e8c313e9f9865194ea54b90a4ad3d42d4ba2c9d06628cd0cdaa94e61a5c85186939465399ea513963aae4869630e7f653151b37)))))
(br 150
(br 144 (br 106 (k 7 14 0x51d6b4a8f2469325a9a45a8d32a4bd0b3a3c64b56185ab0d41438c34dd141529eb0c994b96a29a8ba054719523234a3a46b5b18afa4763bbb345d94748d41a18b5af8bcacaaad1c5954ba6ac32f45e321164daec67ab4b569c245055b54abe8cc4c596d6be9260994f58697234d3a38bb34e465ee2f31) (k 8 14 0x12f452541d4954b9a71153484a629ba341f545899af2908b254b3618b72ccd32bcd715e9f0e647b0e2228239d15614dc9d226a28ab294c8d330d1ab503a986b52749516a8d2865211a5bca54540875114955144aad5322ca5492a32a5c23ca92553e618ad4cad45aa3622cd26628e9bd955528e54d16324bd9526e479f4a6874ad0d2979945b8d73f93765222a6d549b902aa8d43f8c3102af44e322828127536954b8cf184a90656693657d94c3091d951163a6e40b2a9513661ada89a23554692f4454155425d365b91a8c9528f14d4bd1f6111e539666b9865716689987371ae57a756abd)) (br 140 (k 6 11 0x5e96b4d51c8116b110d12cd8a44d6b292226296a40852d8eaf2ccc335d7a26eb52b56228e5bb0cd73165252d094c51330dab17) (br 136 (k 8 19 0x274624a9a287f49d754aaaabd152938dba96bd255272a51e1868fb78b3176adb0e6e13e2e93258a546d9493ab51555e89f619524a5ae8d2aa628bd166b52b4c562d1e2dccf4e8c32cccf9bcac9593a2a56ad30952752e1525bb349d469a62554548d7a09595a358ac72aa34d8a167372756a2f45697aaa98a8d13e9ba524dccd44d295d9664ead45696a4eb4e7ed1035d7a56a34a94a9853349d34466a56ca6984dd296889d5eadd512a4d35a8c74c45bb3463abcb314657b0ca934d8b170cd1752a061aca6b884a966a549d4696131c9d5eaaa698468ba4c95a94b356b5d) (k 8 13 0xb59daf4d55645757a63a56a4d042ca6a99ac728ec3468d52d5a62f49d3344ea6eb55b86aa34b53358b171665ba8a639a65bcd531cd395949535a22dcc534c8119a59b562f230d127ea48c595d04a4cbd23b78b5565559ec9c6aa462ee4e24ecd19a49daa698d362d758e1a6c524e89926b509566a8a5ad25a21ae5d92e9f0b35a98aa29aabd9593d8b34d8d59dc9e7e34ca799a89dec6b9aa6299a89dac6b986226b55b8c362d6e2f29))))
(br 102 (k 8 17 0x2964bd4752d65a288d11a3aac3552969a3997227e958a4d564e9eaccbb1664f9875f6a9472cad55166f2108f1cd4a1528f5ea6f394c45c89397699a42b55966e24e61d6b90cde8b110510a2b32564248533309a22625a8a4aee4f4d24e62cf66f2909bb554d90a72127a6cdd3d94a8468a568b85ab4699a2f3d16a3456b45d3333ec6c0d3432aaa6889f136b1aecd72dd6b4590851642b54f5179c89e933a68b746c86622c689c843446bad6434549e2215b214c44aafa46942aa96a2754a16b21102acd25176ad361323) (br 106 (br 132 (k 8 17 0x16230a628c94728e91d0642ad2424c53763a7f7d18a63a7449c9745cc324e9db1c1ce42bb8c8b7b0293a76c72e4a4b3c25e42a4aee4614351e42b32f5534fd17232af2328bb0d6a2548b173232d45a987171226196257a4ec769d3469898d35478c9318ba276d13ab682ee5e98a77190c790a2ea4c8c4598ed3a6d949584bc8ca695a5995e6197ab515a6392a504b5a6b4e422d4c589851d4ba0a62a1c8499a9a9dd4e334524e8b817d2a5951663c84aacac9bc5da75d) (k 8 16 0x11713d515735556a31e4669c9c97a7ea093dafa6e2fa91973414a4a589f2d6825053391d345ae825067b5d93891a6e2b5232d53734c9c5a96649cb54dd86a5aa8529365c9515055e5553761ad414ea55d83e8ba9527a45a64a9618732a4790fb415c8a5abd8e2e4c32a4af5ab4c528b95d8b56999e63c8e8a08f5d94e49d4157986b5234a189c8422e534a21491a328bb29ac3aaa7a2bd8ed39081733d596d699a2f2191cc49e8aaace4e698c7b433318f99b0d13638b514ba0abc9eaaa23e9bcf54da2b0ca0951a29418fa664de7a0d25cd4aa2a9d7faac9c34cbb1f6d614aa3d35554f5864f6673105ad16829ba4e989454c6cb139089ecc54f44e2f19)) (k 8 14 0xc349c4e8b7a3c9d31d0a30ca756eaa25c88a744e5095f5274193a8f529274ee6e109b2aee61c844e6fac4d4d3b2a69dc468b1915551493d06424851747d33888b144490a7658a23458c8aaa4ea0c8539163194453a2dd4f4ed272ccc39bad42cb451027d4c4c72e499b5e4288c8c31d176988bccd2717a639a269a73458c893a6668ca56a2d468a6669868c9c9398ed34a67f458885ecf4d348c444999ead612c5))))))
(br 133
(br 105
(br 98 (k 6 12 0x13f27f2724b2b04a51d4964f354fa5649d57688bbaaf1d4a5379f935464d5496371f0cb8ea4e8da1292a2a12565dcc55d094fd1565d3d2b5790912557b2d0f17) (br 106 (k 7 12 0xa90cb54a7e908952a657270b9186a92b4b12be564acee4185c96256caca99bb3c495199aa369fa5624aaf26a4ca045ac66431f05fafa7e97931474ad2c53f8f8a9658cb254812ae959869f9dc5f1094553f65d3c90a7f1f578fe03da2a9f9dc8157b2d0f17) (br 138 (k 8 19 0x13551caf4bd3f0952a4285934945f4a952af1dc9f93856c9cb54656e2de8e2e54528aafb3e7e9795f5cc6b8bcad5b15a4c4b127cad13eb524a2e4714969e8b0b92acad5894a94a565651d615a456cc4a3a5ea7cad199a8b949d35445294764253d470d6418b7a7d7f2bee6535654d51db492bafd2425471a7a92a3cc5258bb5c57a9e9fa5e8b93e13557c9c9727d2f4fc579264b93f174aa3245d191ae8b8fa5caa56acb) (br 90 (k 6 10 0x2a44964e3e89a9833784b444a858a9489548a5224c114d529572568b5c46521495af1711e20da25355d5092a3053f5680272eb272747a947b92a7c9292aaf) (br 86 (k 6 13 0x4fcdd1b4cd2126f5f13e8dd3d3f29e305af272bc4cd3f9ba3235d3fa792795c5c4ad5290b3c4f9a31f) (br 142 (k 8 17 0x8b9a32509f8e68b95a42284cb23d3e5f5555491727c5caa69e143174263216e8347c40922a116e6b93a8f68a948ba42458a12e440962a948450a428b5286591ea5689949293747c93a7e84a432b13e54d3d1919632d1e8fb454a6d12b52824ed14793e54a966e3069e9f9192134f1dd2b25e2e45c4b9832751460c6d09485ae4e5452d2a0cfe3e2a59e750eaa2a4a29e32c5c4fae72b484a7a5614aa412732cdc39902a15bb448ba56a2a1319529f42a5ae10ea54fc978b99e851528b9274fe56909a24acb956d4f32c9ba3c9713954d359ba3693a9253d2752656d71ae47abccf09bc5cd14d6729fc7d4a8d) (k 7 15 0x45e6ea2a5227d49484952a4cb2bd1e25556444fb5d172515372e64e15245cad354848999a134d22e35e436d2224e51b8b91190a7447c8f4a4ab35ccb1e893adc2c4bad7ae88db0c47843c9d339ba52b736835ac53ad1)))))))
(br 140 (br 138 (k 5 9 0x2af354ac9da6225d5759e6a109ababe572f16690d1cb716a2b5339591b2b566156a52b642d7) (br 141 (k 5 12 0x16d2cc59a629baf4ad6b84257ad75788d6798b353549b99f25) (br 144 (k 6 10 0x8d54d45147a6a6230cd78f90944cd74c62e678d797af417aaf4cdae5b8a6aee59b5cc38b99f250a5d353558d314ee5e58cb58f8b344ccb4962ed5) (k 8 18 0x11f22e4bc4969eafa5f171655362e67abea3d4c9acae7215b093151dae89ab0cb704ab55868ea8692a271754cd7b1abc4e59e5ba3e4e6c6bb0d14d67257976295376d565213355557a2f555569534dd295a8b747caf2ed8a4bc9751d3754d1f11d44e73176ad5c2bcbb92d44aeaa64dc35d2f45ccf9b95ebd1ae57aac68c946ba6f539a9372a7359c884cdd4d4bd8a0d744d4f9cc5c8bd4c5c69a54e724e5af3726a9caa6cf4a63a13957c5dab4b098cd5394ae6e4d5092d5256b9354ae3f450cb8e95a5a819ea592b5c13a3ca231d6798ad114b67cd69e2229a9a325a384b98230d0967cac8ed4c2952567b44295a25e89717acf92a8ad79b86bcd4d1978af8cb50d5f1d3562f33)))) (br 155 (br 103 (k 7 14 0x13a6691b52c742cd2b8eb548dcd42cc9f3463a294cd9ac249a9a20ff2795c949a9aa266a913a9ca7c5296e89af63a5554509f2049522d2bb7952a1cd62235535948a8c9c1123baf4d784a734b2573392a5c27cd18e9094a66a5e9aa8d) (k 8 17 0x8896a62c9d1d515252accb46c53cd15063aaaa8a17a2f9831d116b344d2b84854e134b9282f8de47c745ea8b111a32912b1bc5fa791f259988ea942263b55594224ad8ed148ea6217b1d4c64e9ca526517a2b4a54ae1294cd449e6a1853395c952e21256b44a925cb2aaabd3149592e94cd51a1099aa8b2747d334e49aca41a309a58975de4e99c956a0bb595354e4d12cd4a4ec7407f68967272ed4a3ea729993b2550adc2e656a5e6a16e6192e65cd67e6a83fcfcb9a56978e8cd2d4c53565213f3163ab799859aacb58da4b1704bd544bce4222a54c556155afcad534bccc52b1e4c5418ba931b0b308697aac9e3a1272ad3353e56a4a371da294b0972ce1260a6294a3b270cd558c15ac6e6a15650a6b1b16a59a63271a33325caf8dea6a9e2ccb593cae4ad7)) (br 90 (k 8 17 0xa2abb1f44d4390a669ca362574d5765284b3446e2e226bd335ae5b8b74fd1a30ab6c7d439095b2cd3f29f7988cd458c58ce55e5d8a6a5c8915e6bace4e2ccd747c898dc9489a8656c2feb393c948ba7e45e274f50d5e2bd3e5d9454554f56d435b8a7a86af979094556745c49d299aa2b1353cb4ab69495d104ad8aa434926a4562e93858a94b34569e1b4b368c95af4b24ea194344e2e455ae27255972a9a37254255d24aa7d16835f2568993609b2b6265cc9b9293f5369e354b995ace4e2c444a9e97acd9629a94a2290cd5450b35a64e68a56222aeda499d369f250a12c65644643156b89097aaf49454c54a7ccd470a525d1e4ea8a94a2b274fd6f55) (k 8 17 0x9390a66c745c8e64cac28d985554ad46e3b35093296909335327467c6d02949272ed6352c66c6e3b25242176af27d3f19ab7226d723e89c846b976ad1ae8da67119a9114c509a69094458a2bc8f5fc95dbd6757d4f4fc29eabded5b9fc7e3a242af2ec53cb36ba8e8fc6e4a2bd4944c8a95e8dd3c8a8d19289a91592b5e9e22c97598a7abed72cc97a18b798a8ecd52924339354599af2589a67171151a3256b9662be63470af2dcb3a1a9e15f1d4255d356273f092a2a8b24a9746dae5d86697a92a92d757cbe962634114b4cd0946d9aa2a4a4cd2b53d5f8ea2ad74fca594f4555e2bd15a3adeaaab)))))
(br 132
(br 139
(br 138
(k 8 19 0x1494cc8e99b2b0659673546d2b1655d88a92b4ac258cf460962b6ac22a6a4ac32b29d1a526b65ac8f4fc6b94e8d1e69e1ae55c45955f4d598a7b2d1965b86a48b335665bcaca732d5b2be5bcc53d96a5c3f96e4754d4d4c111ab2a6a9534246b353d96a84585654d4d59692da4a9a4b67a3568608f45adebeb509f1fcaf16e77099d254352d065f958638ee3fa5e4bcacd618e6ba7896adeb1aac4d53355d0c98a877b0d5a1d2d1b3168da976753877254c71aa55a7d9627cab24cb72e431a629a89a3ca54b56bb4ca5a8e1aab2a6b4f29e8da7c959af5f4fe923334d4d68723)
(br 142
(k 8 17 0x18f352dc850aa46aea32b349d1966b8cb35cb3ad8a09a258abf3d4be9e25c9d2cc9a91a6296f4b9589e92f53d5b4cf166ad2e86ab0c70c127b693faae6a0ab35b69354ccc64d49d3894b4ce86294bccd56e27a99d04d1224a53058a2f44ba7e4fe6ab716ec50cd9a98ac735d1a4d4b32dc972149ab343191a3f9665ba949d50cdca984857a6099b35354c59b8ab2349a98a6acde9e282489a260cd4c5a4cb44298e9b8c13466a54d7d5bcb7a6737528b497a60cd4852955a2149eabaa54e94134468a9446b058a2fb4110238cd52d6ac644d58214ec142a9a4bd6f10268d3c539bc3454e41a1c53a567f08ba78de3fadcaf26e40a86539969f528cb50d4d1ec5ca66a56a853b047b2bd8ad3)
(br 150 (br 106 (k 6 10 0x3149f334278e64ad2e66a4ec715649cc559abc4dd2b4fe8e49d194089bc84919ab0c2057d8ca4662a6acb0af95a9e9b94ed3) (br 98 (k 6 12 0xae92a3051b4108d11b376092248d4968cd42de96998fe5395e2dd23b7891966cd20d8e939a7111a29895e3e89f29d376198ebd) (k 8 19 0xeb195b455b287d2056e93af45e9a6112bd284ea8d1425b51a1d4468d46566435ccb7d11e53b1c484d1b68cb375ecd45794d29e48e569bcd46391e5555935598a6aca35d3731e6a8d2cc468a72cd2e7f28f272ca3466b195e9a6950b75e8ca4aa74a0ab2254235194aac4334ea9916ebd196ea88895c288ced43a91a491959923222df43469289a32c731252d2b56c954fa5f379aab45ba32558ae2cea6328a72de6e08f458ae3fdbc9ea277d23361233531948ca7451a67370d10dd56d3279534cd370b73055e4f26e47a8c558cad3c98a68f68f63d2f29a60abca31375969ad313560937a6d2d23399132562ae26c32bca72cccb4b8a4a573523495a26b754c5babe9acdd9a2d695a32b093b6f2fab0cf64eb5))) (br 106 (k 8 22 0x2e2a4af39d2d4a4aa2d6b32c4af2cd2f45c5615465ea3a4652e6e15197a8f199094349d5fa49195c4cd606625bd51a0897a6f6f263514cf4a11a5ac64ad2455116f8cc85319ad344665eada66a0a92506639511997a7ea096f4fe6e34cb50cd9bd452129341283199ae34d6890ad59a8c881465315e8d353d4126b194c69b8518e69889b1cb92ccb55689ba3341545315e8ad6688ca975b53ca5cdc69a6ea0cc69b7d2424dd195066299895314b5262a8922c296b4d0975bd8e5a966ad24298af45ab366b7512f8c9194de62a085995b1934c4dd1e89a7f412448c9a7319adb46a519c6941185214c57a4c4d3b68b548d9a263195052334e9b651519aa42a4935988618c565cd48d9b8b2cc465d35a75d) (br 166 (k 7 10 0x4dc8c85bcde964b9865994b93ad452ca1ad73f9b863c84d14c6324dcab918ab2874b11f99088d2e7b7d2a227d2fa58b6dbe7f3708256a9eb949d6b3516a508c75f56f91835c9dc5d0e96694b7dd4a32bea4cfc5b8e33313f9ab1e6ecd) (br 102 (k 8 17 0x12a56a7a1a91b3505ca933d46c4b966616629fd066a35d4f44d31be93527b41baaaca094a504b946e6a56ccb53d13be8b7cd53354d1bbaad45b9595298a12fb4d2d5b5bc2b53d2552158d2e59b1d1b1695667a316f2a0cfcb4aeaa8a8f319acdc8d95fadade99c8c2ac88a63690251cd4355d066a4c47b25d1a242b484968cd45988d24973415a8206825aa6f35235436d17d2e51b0e651b466aaca924d48d52642a8895aac989664492f3da088d295422678b262a48e77d5bcb946e47650becd43167b415582951aa894290a8298cd66f5d) (br 98 (k 7 16 0x5048552cd32d51907aa0a4669a32129193696a234ad23291af50a10aad282a4af33d232bda592393cd42468d2f48ccf6de246d4df4bd222a0cf6961f4ad2f50b7526e59a625a9a76d10a2f56da589aa674b34ca5c667b6513fa08b35e8b34c94a0c75f6625994a60cd63227f359b898cd559295a75d) (k 8 18 0x15b306825b986155662ccb757e6e8cad45aa865bdd49ba4e8cab2a502ad3759a86999e92b4648f2245596e69b451a44cd731cb31ae639544c51a34adc6b96e9f94629d8e27cb32dd2f3705a248caccafa39853cf52b8d8d72de6eb52d2a0afa9b8c125d8f1916f4fe822e53f235e88d4445396652c552cd563456a31cb3919418caf52a1729f4bd190976193e5796ebd1a28d528639ae2356eab11a5be83232dabcad31908d6b85591e75599325bad55b350b7566824ccc78c91b2e45f5a24aada8d2a2908b7d8da516eb3486825bcb946e46504c12935148490c6d6a2bd335bc55e657d182c78caf66b650bed066a5b863982b4a63358c84696e8ccd49add66f5d))))))))
(br 107
(br 138 (k 6 12 0x2e46994234d568cb1c8b0c7524b94f9172b232b314225f2d34c31e5b235c49fb02b8d3562304a148d2d9a858cb622951711d5319aa3a88aaa12a56c451d5253596b344686d5c5358892a58966b5) (br 102 (k 8 15 0xaf274a32dc4a93e5195e598b91c4a30fe38acc3fab66e9726e8d98e5197226d5a5b91b2325aaaa9a3463a254852e42887a27f9b12533a0a5a559a83d92d4d67f114dd2f13f9aaab132631b12a4f8d6419732346891a5caf2471b4d85f48cb35baac2cca30fe63a464da7c9ab3caf26a4daad02136ab0aaad4c84fae4af46a8426d3e26c3fa7cea4450e5b84d54d68aac9512e36a7d1a23d2312b3716eab24692c6d7a25c3d8da9192e9f2c250a829095a9a89b929129512147a6e8daf532b5) (br 142 (k 8 21 0x34ca148d192e4dadeb4a968d12aaa0a9b21bab2a554b9c29d49b972650c1484d13a85a284ab22872888ab2dcd2142c72dccf4ccd46983a8f2d31fc9b4ba334524220c4b9568c9d6aa49d1926cca4644da3297a28812c45894e5598ed192a741a64bd155a929f48c942559625c8d32e55a8515daaa6a45975574254f90a050ac4ca2294e60b449f1a22c9d4854ea3463a8a8d893a86972366e2f299907355954548e5a08b9aaca8d4949b11259a46b755899cdd2f48c344b192c9e32bd) (br 146 (k 7 13 0x26e5c9574d0e63aa7a428fb1127a96a644f4851b5a295ac44d49b2de4624e4da5cb79696548c63a6e91d35358c85ba968f4648cd149f9673748c91c6d6a29a9748cb315e9b2dd56bd068d35629a93248c9b2d4ab5ea541462a9363fa4ed129a9558923246a6aa2909031908cabf4756493588b240a469b2dd7a9d) (br 94 (k 8 17 0x31c95a6650d194ba7ea58cadbd3751e4eb5111b7b4ac9a96939115e547c4ab2952364fc9fccda54b9195b45bdf52d4ce9644d212269bc6c30521506dabcae2266d15c6d2c2c66de52c99c8c63a6f2d2464ae6eb593cd4909136954b8c94b9189ac653f4ac97c4d2396d9464c8b6a52a4b446a6e5baac98c666b5d25a14b2be6ab298f199784ba67359189ba633593d344d9235ba3225699b4a97226a0a6695a336f0fe2a96f4b5766b4511b23693cdc93a5f7d5cc4de4f6957c959278dd2d6a1369bc6d564ad274bd659694f4cd4750d3726f2f49e333d) (k 8 17 0xb9142249825ca7c873a8ab3496e4cab4a8a234d05ca86c1145114f84f916c1505a94452a2acb723691df5a28d1211a467b04913466a2273551682a68d325e22555455889f2cd272de4ba4f1112e4f966990dab15a81b562b53e86893f3526b5526e0e64bb45561ccab45ad51a0b1264be3a916c72bcb312658b04a0834a5d9349e2252d274c85f28562b54acb425b1109f9aa2268a34b15acf4284b55891a9d))))))
(br 103
(br 105 (k 7 12 0xaf3042dd37458b92bdab2b1dc810bb92916408af2ec4ad02b96ac8425d1b264892349153a5647b1c2b68da3c8304b9da36a76393723c5d63aaea8a2e66a9e8979694f2e5474be2ac79584754d2bc736ab0a96b1e42ad) (br 80 (k 7 14 0x3e9d43a93246cd48518e8da331502a88b4124ba19a889aecad2bd324d565534ba8e845ae4af46b34495728d897abb355347d0971fcbb9a91a2ce4e5bc74ad3366e4d4b122b4d2b51d8ca94474ea42a4a669029d) (br 140 (k 8 20 0x236ada9d1332c8ea2a32daa56d1346d2c49e9697e6c89ab6659131c55b32c53a36978718e658d123697731356a8d58ea2a4551b230a59aaea235aa92cdc5e9a24e92252915354bd468cc5697a8a84dd7d4b48d37468f45e8ad6aa2a5292214b5766abd2944094a308e2d54551a470a55e9222f51a8aa4a17a8aa34b16a9442b5aa528b323d275ea2a26a3aab4a526abd15ad54551a5b17a449224e94a2b489295aa8a8bd35515469941d4455e8ad6a8811c53a488ad2451d52a2a2b4a53542066a3aaca60af515469bc1dcb2a6a8f26ca75e853af51a4ac5ecd45e93f1d529354747d4b55a8a8958c636902458e28f11e7726ca732daa9706392f6f22b571874b95826a975ea2b2b9986aa57570d522d2b63dbd4b282b8cce6e1aa8ad1d7b1154ae8eadaf6c78984f54b1d4b432e9a2f63b254564e83) (br 145 (k 8 19 0x31cd10d5268d556a4a830da429155689ba9f1d4953a0a59b550bd9a9355359a5263b4116e9393549d072d0b749d8e1134dab6a5a565daf4d127cc74b8f4518e693a6612d371cd5b49d8e2eccb3449f31d2b4b91c49d158e84bcd4b749d7a968c72ecb92cd9a511361373f52e56355960a396f2b4d8c78990f3f4cc5babe9fa673726f274196c3ba562a29aa4ebd22d366587f4d49b26f27419944398e0e66a9176f4fd339b89ba3a4e32c6acdc5bd1d274b9bc8991695936539964fd3518f134c4474d5639469fa67372269b99727419e49ba561f58e4e84dcd54d5ea5a0739aa5abd2b4c76a84dae49927ca3294b731d9a4aca744e2a8d) (k 7 15 0xb72344d48d8e87f92cbc5056e2353532d86bbcac32244a8c638b24297a68aec6b1cd1e24a30cac9eaaa9ad2d065384f902a5355972744c4accb3f868a3d1329ccb93826b3f49d7b134accb22cd14d89b13a56c4d1532d6e1a248a8244d339099b3519b5522653a3b6525653a5e9ba6a31e2693b55154692b29ccb141475359594e8d2573709d2367e2dd37afc4c9aa4a8a91546c9d072d)))))
(br 99
(br 155 (br 106 (k 7 17 0x4ad674d4c2b4dbccd1071909f6190e2ee46c589621cd648d16b5a6611911ede9193ebb4ce4e187191c656274a765a5c6697a2432344d1b3f8cd38913604bb30e325758aab1273366a2476f25ccdbaadaaea5a49e9a8d15a6449f32d2e4cd4798927449494852b1de46d3) (k 8 19 0x12525d5d232aed144d465112752552e2545b93f358c81ccfe4956e8913549632955584494e5ccd4609629546af4a684aedec1a66ad869229991150e5cc76aa06d2ce3b553292a2864cd6e69a331da28aa954655d67a5bc44a9e91a649fa46b70d69f91e53a7c3493e5b933592474314d5b9324fcb66a5344bd14950bcc8d19b7913a1951aca5a5ccd57aad23a1763697256966a6a85312ac56adf231424683ab695a9ea5e6a3282352e55a4650cd52a2568d89f23647354b4234aa16ead8fe9726a40932ab234ea50ccb1d26a98a5a8ed36aa25c4a97aab0819a8fe38932a192b348894e5e8b3a6b6f57d3f49c26a8329ede9399a8d91826a6134dbc98a4b5d0ee53aeca78be3fa5e54eee989494ae462268d609cc44cbe988a259b35562bb354b491ad2599831d262bd8c891a5a8d4443053e55c7444a65a6c5)) (br 159 (k 8 14 0x4d55a2649f6693a07128e568999727223430ea8aadc89cd52e2225e9498ea826acad5b1553556595d0d2f27645a571346cb44d54589a9e65a3a516561965b98aa1b3488a8f1525c484d19a962ac89ab34ad059d955366b16222ee8313286ada9e4565632ede4b97733135a1cbe5aab0d5a487f1bc92d9d960bebbaad6b1dcbb0bbcfaeecb0dc5dc9e865453549d432369e28c20d9ac0a2a50a2c9712e62aeccb2a2316de6bf060d8fea385699a5e97d7627596ab8988d1615bd4796a4a8eb359324b8118a5087146c543f91a5baa289a5e5723) (br 147 (k 8 14 0xcd2749526aa68b1568996693a08eb344c7b0b62187116d3e518b727c7139cac4a9aa9eb2d2e12e2562a989832b29c95a86539ec5a4c19591e9e94f3b46cb42f4959298a5357d3162a2cc8d25665a5dab1916645632a7850a9d8b5ac53cee8626a4a9aa9753ca16596f6bd5f4192d62d7b5ae27231110ad8acd53d5044b88a909831d49423d3e4cb1490b565618a83a18d525f435cd1b12c6b538c505f5893e6291557b5596d3) (br 167 (k 7 13 0x44d1b4744c54d5e9aa8e889af51d55c64166ab95a7622a5daae5f2d0a8d2495cbd572311548e265052324713a39155bc97d754e06f8acad130e695cbd4146d1e8d09acad2f8aa462b632a0a4a8e9412351d6693aa1246ad91e8da561ab5d6042e51f1514c9dd0c539ac4591f2b0b16ab2e5ed3) (br 171 (k 6 13 0x1a72b46c46e3222b2b5588acae5a69abd8f1a34657f34e569d822a599fcbe5ccad739194e89dbc454d348e5653d7c5052365981346b64eccbb394554626959a72f) (br 175 (k 6 11 0x46d4148c9d915579151d8aea2b7b4cd1b2f88c92e509a71547cac454af0ec5f95a7691d6c2665f9594e91d0c4d55948ca6a424ed6c4b942a0a4767539192ad590ad25d1ed348e56335972f) (k 8 19 0x8c866e1e5a2bac0a2b1925ca12ad41bf890abda611596a82c1dfcd33f8af28d7b34f3e05997e86bd98a9acb4494bf1922a59a837f2328f34edf2b15669c6c275aa5e8d55894519a50abe83131139088997e5723095cd62690895a26bd26aad29a958ad9aa3ad51aa92a3ac51626ac56321a31315a3452154d8f1c53551d2e14e7f11c7155d0c8e9356ac64c514e3b91347a365a2b6a711c59d0c77242a4b2c5466aa4c4cbd8ef2b91830d569d8ab1ad1bada9c47cac2c5aa62b2da72f0454b3b7cad634cd1b8c8495135e9026a845a9d1a5095b4ad2f1997890caca746c46d4e958c54854165cbda605da9ccbb1a8643a5629ce6456272f2265f19695a7e4767)))))))
(br 91
(br 159 (k 7 13 0x47aa65093b2d13e68aa6b548c44d3591ae420ede45b36658c532d76544359678366c1ac7f41897ab5bccb09f204a1478eebb93971356cb98953d27b7c75235065633633ab2a1cd49a9632d89825d565d996d111e41af492986a7cae6737) (br 163 (k 6 9 0x25a918a2a9b331763fadf4b9baf44ad3129d1e53ea623d4f1a6999832b44d239bb445ed4f48e4eb3) (br 167 (k 6 10 0x772f54914669cac51716658bda991d444c195a933325b13222a0865a57371a65ad4cb99a865a573720498d4d61688a9ad48d5ec9c9394245956b3) (k 8 23 0x8eac266b2da2909614c49f958ee12e52a632b5ea268f2cc52a5a92a2ab099a8112b44d7a59a742869f5be4669ae45d8a99ac5b32cbb6364e035a7d3b32cb33f8486f2b39673b12ccb53b1a5dc9c96c4c48cfecbcaefe257272ec29cbb4fa2695d2cde297ab151a5e5c9334c4d56b4ac65967ab3f87732d261ccd31fc4b32d4e5d96bc6c9d13c784b925a8a424f9672712e93cad1e34c32c8168a425ad7a196d1484bd5af1b270c193caebe49c26b4b2ee4e9f2ff2b24e95d7f065655f30d112d22ab1dbbd2d3b11d5296a60b4c2f6d217b355285ecaca74ecbb60935a689a9969759c9c41996598cbb3a4295c8ede2d55726b4b2562832b52460cd4d1b48975991d56541bbc9c3066aa4d367a59d2b0d12d545555254b953524bd4854a989535269a8f2be90a925bd5f959be6737))))
(br 87 (br 159 (k 6 12 0x1354baeeaba8f2d1352352ea3d2c4accb13aa12365a2549f50c23c871c497275aa30c974c94ab332d6b27) (br 163 (k 6 13 0x55aec4652d4acac53a2644e4e464ab5daf429511256a6a7b4b9394b49e322226aa8ab5a09194188c96d6b56cbb26d2e24260a22b524e4da869720d3b4ae5a50acc24b27958ad2d642d3) (br 167 (k 5 8 0x176951969da369f2f45ce4ea5953575358c8b5968a550acc9393ea1a669d9271de56d3) (k 8 19 0xb308c96c4b22c9b2324db2caead9261c49b5044656665d2d7632e6627da69709759a5665ddc9aa42484bd2cd414b85ea43193791a275425a94d1032169a9c4a93a44c9f1155353da59355353da0acc264a559b2d6a2f45e93f53282c59aa16660dbd8310ea72b256aa9ab359682cd13b7aa28a93e99d4c6aa3aa0cac92a7b218c84ce5690a5465a7da727029e96b332d6a22b534852b8c9214ac5a9424ba36455355744bc84a15d98719978a15052b2369f5242d52a3bc848169d9c53aee1354ad4d674b8ee48513939675dd1624e9db2c4dd0d1b4f8971dc5052a14a4fdbd33658b7b56954cc776993190c9c8b95896c9c49d2ebb2acb55ed7c5392b22c95a4e9f658504d5274b993ad4a0a3a2748113a9797c645c93aa15992727d4324f2b1dc52a05a757)))) (k 7 15 0x8daf4d11723f89e51ad43f93e8314a4a93a60a84971235e94a11291966bd21cd5222a55a9322f4b92049917aa54b8a52d4d150aec3452120e32112c8aed9b1ec9b4b942c30d12cd2e2949d508955ab2c8da6e4f4892ec9b53ccb4f88da7cee4085dcdc8f2049a8e292a3b1b6892547642d3)))))))
(br 138
(br 136 (br 105 (k 7 12 0x47cd727c4cb1c8f98e8b0c76b8fa565274c5731719e57e3e35c8f11f1f1aeaf33d521ccc34949aa9d3e16948d6e4854f1f2beb4aaad74586ba24a72b4cb16e3692e4394e54ae62ea515e4594e25aaf27e2e2bca72e58ec51ae4790e5386bcac95a3694c9d3e27e2e0d72de429fc7d234ac5cc5d16b5) (k 8 15 0x9fcaca74cc4ad254f69e496b250ec7171ae93a2e4c93154d354ad3345d2a31d5314f2745d2956865b1d352a63348b30d8f2b0d24ad2b3326b1b19a56a528db5c669ae55d3f51d1b988cd35cb12b67b1746861cac30e573f12b4d59a5895ad746c4ca6a19a61aa52a58d6d4f51a4ad316295b1755cb44cc5665aab2e529959358d92d13e6b96f2b25659952b9ad296d0e4e49d6353caec953d112558d7336569ecb495a87691726bd7e2eb547c4cdae32c95172d78f99e2d74335ca74cca1d3d2563ae22b54f29e8fb357758ca1a36d729b278b8d745c92a9ecf52ca7a768e9aec79595f1779391761514a3a2f3d56d554ae4323)) (k 8 19 0x6198aaf2babca4b3f55d4f27ed725e153939529509b2dea63ea5c6f20c50a044aaacc5ac8c72cc98aa4c8a62cd23ec58e92f24e55d27639594e67ea4a56a10c79fa3eab6a85754b46b1d4312e2c34f63abb2735c62862a0559a9cbe522a4ad3544aa34410c35ad4f669aa8109929d8e45897b1d272c2a74756612b4c91a552452a1332716163cfd1f33c9735d9a15245d3d5aa108d4a98ac19acb49685998f2751c49e6b2f47d4e49d1fb58c721c28d8e8d47cb714a46a9c5ba567918e8faae9e4b64b2302956638b0260962356432757854a948d2c5ae8f8a9485295bad415aa51d4812c56628eb392e2be5f2b49d2a2cdaa256b135552122b6ce53157492947aea5b2931446ab44955d4b56256d94a7af2928a961b558e15a31d319399ed590863a36296af2ecc7a788dabe8d4b586cf176618c363a3646d9f2f35e6b19))
(br 136
(br 150
(br 103 (k 7 17 0x13f35d27125137484cb454d4351d57a1375e93f3f4acd13e82ed2b0e5472be4e3f936bd2a52a1cd3715e5bb353a17a3e99475136cd8e95533432cd4950cd35d323e9d55a972564a895afa9da5475555455685993ead1d481344a9244959ac644dd5a3ea4ad3) (br 107 (k 8 17 0x1323d92b5b962d30b7b7abaab08b29d8e68a5c1e6322de3aa24b10651d51291aa55d5589baea4766a6549430916754baf40ea9746d195e9f4aaaba29ac79a9231ec974d5a21947525d625b491ab6988aa3aadb5523a9f8aaa6cd57a8d046aaca96395e598a3a4f3110c7b2cc4ce623eb4a9748d7a9509522d12252b1a76899f45babe69d6489d167ea69595142357a3192b5b5348d9a67b48ce61566197aa6890aaebda28aa3ea243e8db3f28a99a37232cd522f49f44c9ba4745654d4b2a692a3594b92922e8929a7b2569728a32e6ea3a533f28a94acd2393892a7a94d647daead42bd414749f16e5f13f231ecb35583dcfd4d2372313e55acd6a12a3a8952d5359f97c95c8c55946579ed1a27f434f52551c9fcac95cdc2b6ab87eab9fc4c95c8c9ba5247c9d2ecd) (br 139 (k 8 15 0x4c46fd8f5bd319594ead865a34b511e65aae9eaf13f5aa4a54d7a27e91d2d8a4c53f254af2f53549498b158e2d4af598b565c4c2bd8e34e6a4a8992628d34d8a9111992aea9a893922b6a628d15eb69669895253aacd36285492b5922625d27599a465a267d5ab0c26ac756cb757e2665a6232c9f31cf612a49b1c639268b46c8f27d662a44893254c9454dd4658d454a42ba9d454a544fd5b89a57354b84facccb283132dc92a7a95a5e4618a3b91eb718a9a92aaf12b6291ec72b64a9564c49557b2d1a13d4faccaf32c49d2e91add6acd) (br 99 (k 8 19 0x5458315f2b54d354a4938ae97743998af30caa98b1d4ed279592319a30c8d48e96aed94ab634bcaba0a691b35a2334bd92e5c66af2aea4f8317a62aee273f08ea773f95a46b993f4784685f55cfc9fc8e2653893a9a91b35976f2569da3a4ad5e494d129ccb3364f5f095aea6a2bb2b48cbb19a25d76aec4e7f570cd28d5645af66fc535bc6da58cd958ab5ecb7af34b4acf218b9b2c5769d8ab998cd2eca99189fa353148e4f4f15e928ab4fd7a488a692e91cad735b5254f54353cb3114a79bd9a4ac47a9e59b351b61d1c234c58e91d25ce626aa9da4971a33f8998626a90a9a9fb0d7a2269593eab1334a965514ca3aa4a9712b54d2f7712e9aaa74d156b36682ee7f3351e6337) (k 7 15 0x54ca9966bd226a7cd40becd244c39f97a476421f4c317730d354bb353b959690b3c3a9e2aecd52cbbbccfd318989bdbd2908d4767ed1574b79375bd5351da23b9032b26ea7a273509748d9a4eaa466936bd0ad274bd4ba46b393adc54d135e8a1a9e89dbd474a67e2d74757cdfb07611434ba7f6f16698c6e5629b2b53e6aaf)))))
(br 141 (k 8 15 0x13a6897b1f2a6a731c4693635d3731e3215e91a6269c5d1f6288c8c2d75a99f3d13731c59a0d7a131695ae59a2e63af46bab5562325caf51a2bcc745da64fcb312747d3752a8abd0bd8fa6f7d234ada7f3d45d6b350c31e66a2a49b56c7b2ce8231d1fafa9614b1f45d6516652b5d6a23e67d043899f379e8988f65a94ad731d1a13e98a0c8d35d2745ccf91b346ba4e67853b1c52b5d27699374ac8344c9b9379a936919a6d71aea72bd571d) (br 147 (br 145 (k 5 9 0x5aa829ba9e9889ba9f3f28721a2b355526ea2a665beaaa7a331d) (br 140 (k 7 14 0x344b51a253537959438b89b98f5158ca98c3a298eaf274574fa652a25793a6f0892ce8a528fa795e82754a3ed4c5757a549a3454dd6a294b314ad32d58b2514d5dcaada6a629ec6a3eafa293a9b85ed4d37958a2a949d0f2cf68857a75552148d28aad3158e575671d) (k 8 15 0x4ac9aa8a5ad6faac7432d335ad4ba2899344c39ab3432c4e8f242cac41194773459a4a8d14acbb528a8cacbb5ec945645e9f58d5345157aa6d54a0afaa29cc5ba74a0ae42bc9f4fea6a2afb4b2fa4e98b37929290a54788d2b57294d54b0b2a5cd7c1954aa5da54528b4114d2f465528b35ca8b379a94113252c94b7cad1f14ba29944f91ab94a49a966be8551e5a55469aa2cdd9ab513eaa8b99591f344c709f2bcd18f93195cd58a09b4d1f49d1863d9624fa2e1b55d55465275a2a513e8b93a275a2b59292555413769555524f8652355568a94aa8c7275534dcb94ce568fab45398e50cc73db163ad3))) (br 159 (k 8 17 0x163515132764dc9d899355353d8b8cd65d4d4d49ecde3eb52768d15f9ba9aa19258f94128325556262b6b3ae71f1518fc94c2cd466a7a92cdd5f5568aab0b58f95a95b4c4dd6150e8a45e7b231655e5554ae6ea08aaacb7961d6b506464ada71d09598f1db491dc891a568d745caf5a9172d58a50c2f64a65e3b6902b5a25ed1455c956e2dcbd3894d54e4463a3e8b986c527a5698ad314d3163a3167a8d24a628bd9ea8a35e3e8bad66e23e63a6e5a9a74510a34e6e4dd8a4de8b1d11d43a42bccd6820a8d166eb3a9ecd2f26255f5d4c565e6eb3a9f1d0d32acc735ed253d2959551328bd3c96b250b735cb95acf64733) (br 162 (k 7 14 0x2ed572ae67cdc1747d4f56a4e95ad32329282ada22a2bd9e8bd9a98b1913531632b523a4ea4a62b4e3e1358f9ae6796b19a78cb11f57ece639ae67b466f3326f1323ea7a8e6b98e67861da2336d6a09a65acdd3d51e4323) (br 165 (k 6 14 0x24a8ca6b3304ad53acc753133463a56b7d3456e3b3d9993f3726e4dec689a67172634f1214acc399a46a0a9e475254d6322433351da6cf) (k 8 16 0x1634ad1304bd6ccf2366a2ed3b92cdc8fa6a2ed579bad55511f4dd175b49d9295ad348c33c9eaca9ab1cbb9b86399ea0a6b3769c748ca6e15b53ea63da6f1948d4a4dd175a88fd344b85ba94b29434aa5e9b3714d9bad48ba43236693748c4dda295a2e5798f3d6291f33d2b31c335a26b99e34d8e35ccf53e5690cdc5a4cf6ba771918e5ec8e4a5a5195052333c4ad2131d1e2565397665ddc90d8c6faf892919ba9a75f2ce90dbdae32cd32ed2b4859f370d1156c71572b9b99e91d3c13d5298a92acf3748c62aeb19505a2232a514aa7b2abd506ba3154114352a824298b1995c7e3a2d28bad4ad3156d2d26399f1d2da5a5ae9d98e35d5da3a9e8b854d8b8e9619dc7eb64759f1902ae3f6933cc78ed066b33)))))))
(br 142
(br 141 (k 6 10 0x31410eabadcd6829784d67e59de66ec726e2a53555b5c9aa52af846d3d5f35e5a0ad334d529d525966aa11e66ecf) (br 144 (k 8 16 0x27eab17d4ba7f2d27f2324613ad152c61d552326ab6d067ec71a2a59864d4b748e82cf0ad6a4d19a8adb68bbdbe8614ad157468a56c35059e33d5f53895cfc56a56c752dae3129aadad1574c35ac68ae695de4345419f99fab31e6795a4ee8419e97286ca9a8bb52e5c33d8e5d94130e7e312d1674c35756ba5e356e19eb750e533715b5b66aa1aba9ca52296afaaf6554d5d4c4d52966aabb355265a4d57535529a08b7b1ccb15365cfc625979fade94d2e6f17) (br 159 (k 7 15 0x31c8f2bcb735d5b15b2858ea99ab4116547d6e29452b46866a98a2956d2152f3726a6294392a83230334af62952c723c68a8298a4659982b735d560cd48d4b629699aaaa4c6cac715598a828fd4cb2a3e9acdd6f4685a55b3555475274638a98ba3e67b55422b4bd48d5915a66cd55514132d144d62ebc86457a56d149da09d52f2d) (k 8 16 0xb723d1f33c8b917142589836f96aaaa0abc2b72f33ea6a18aba7979315655be6e4de829189aced232df2b0ad465425898268cbcd7272a095b1836f2df9f1bd7ba7c5c60a62678c133edf3796b1c1564b94e57cb65e14aa12ac9729c9ca52b79b9232a4a18faec4b9170d597b1cb753cd78c8d518eb7d966e47d6f91898c5c9ba5e8bd945bd8e97a3e5d9174bd5ec518298d5463a828f95e98a46d596d5c96860942b4aee3065b6f0af58cc14b6df9f0c196e3e2e50531af99e5bc2ad664a5832d16f5952996b3e9e46467aee31672b4dbc50d9e9496f33e72b4d966f4b0abc7d2f91a9ea5a6e4dd4f8c84ba528cb449ba57915065b45))))
(br 146 (br 145 (k 5 9 0x354b163997170b16396e6bcfc3567ecf27f1f28a29d8a5a92f4fd7a2d562286c733dab2d) (br 150 (k 7 14 0x11fa0a0519145a0ad425cb55b9262db5b5e502cd262598bec9d65262c4a725f682b2cfc548695bc5ca8cbd2e22eb30b7a0cfd6a2b72162632bd13f4bd1724d2e4c53f2cd5611695a2e974fd6ab1059a7e98abe2e9388cc5d274fd31638a4a7e9595290a859ed5) (k 8 17 0xe08c7224b354a429d11b6191e3d92e6b88da42810d56b5036b07e255aaa1cd59e3551b49a52242af2ed32cd1452e4d59f9761aabbacd3f93a364fcd116fc2b2e959a2a78d19fc5cacaf254cb9a8c9e962eca293a94adc4fe4f4bb98cd576d2283455bca0a74b93551baf8504b735e7ebbad3274beaab501fcbb26d7a6aa723554566cfe824e457b1d4f1663357d574bd3158e5bcfc9ca7ed7a586697ac72828fb5e36ab0af9092e5da3624225d7b473158e46c3f92f7733dae505432deb192e6394fbbad3398ba5e484b10a893a8db3d7a62d0459aee63ad267b564f19))) (br 140 (k 8 16 0x5e94a9496b274dc2971731d7a54d6a18e67abe9baf4b58d8cf57c2f4b5a3ce68a0af46d9e22cc3639aebd15e5bd37a592363c5e433528a2631753d3733eca2ca95cde7697b12245451a4b0982bd22eb53166a12f344551a5459aaf49d408b59174ed265bd94b5588b516e40d4cc7091586969bc5c9ba2f3528ac594cb452c33cc353cf25596b45a382daa2b3e6b479c8a12c65aab9454e467a632d9b861b1ca7176b7b3d5726b2d978a09865ad1d8d153a38b32a56b455b5292a72d9394b1955991298cb62ed5) (br 150 (k 8 20 0x22ecaad5755153b48cad91b678bd99ac3344ad1ae32ad67e1ae63cfc4695ac133e6e4dcb695a66cfe2f350c39f96a27e91ab69bb35518b848e7ed7186cf26b3727e91aaea9aa298a6e4fd235466b175ed9412367d14ab19a6268ac754e7e2d54546cadd5ca9a92abcfe3e0ab668823edf49fb1d538bd0450d8e98a6e8f9358bb549a868a4622cd542155320f660aac1ed535966a2e84a9728432a2eb1568da29e49e2ead3a88b15a75514fa31cb733c9ab4467b351a1629724cab2349199e26d662346acd4a92726cb71a28bb353a2472115b1717648d4f5bb446ba9e4795e53acd6a117579065598eb348c255424684dd42b39aa42cf6a85b9965594e5ab0455acc53d6e8fc8d8b29) (k 8 17 0x5ac9d2b246aa8599a2b50f66ac8e4f351355aa831b0b557923679274c58e1a256cfd5f0d12b59b171a534986aa91a18e8d554cf668a9af48d56cdc2e49b1a23d9664db35563355b41046cfccf9b82b68fe5eda4aaaab9a0467a3682a12821ec69235555059b2318e2ae6ea08d4a62c791b54c2a4e11e32972d72de7e27e91b5c60ade6e2db4b16f3f49caf8b85b67f418fad66b211355a92e558b58d82bcd747d9b410bd30e6a9d825e7e67b36833728231d6b1659fd04cf66c8c48d27669415567e35cafa8f4124659d94a79b860d05298fad4286c755852d66af2a51f5ab564345))))))))))),
(br 112
(br 109
(k 7 16 0x10d44485a7687a26ad10d23d7d5bd4523542559135393112f5a61aa291e974fd5a23cab54afc89a82a6a225facc9791342525435664350b4455ecf042d0d5695e5494ecf152a54fe4a5365688a26c90ab8789da17252761242d0f86842d0f4e8fb2d889332eeabcc626cb)
(br 94
(br 86 (k 8 18 0x1534ad2725a64c95795b425c44922b34c65e25e9794825cbf254a3a2a528d12a2e57f531593790e55a4a98cbe470d15391a7697a56b6c7cada7e2c4bb5ac834fc9612e86aae44c952949d3f49824eeea395693afcbb28c4b8eeb160d2f9192328d9228d311469fd2d2f2554b0b25e1cc6f4cc43a4c834b89aa5731368c9448954bd4b0f095acf4148e4aaca1248e6e2cca32c458ab331949255c92342e1b07043d4d414dc51ae646434b954c8797a7623d0d2e61713) (br 92 (k 7 15 0x12f4ad29156538532253e28c9f4be5654c97ccc731edae4dd2b41c4495c9c44a5694c945594e2548728d0619e572312f2bc558f6bf6b9469f8532253e35e570b10b9590b41c7c85892ca51fa38d79d8831632b91c1c14e7b21d0b20cbf6bc4c29c8625e862d895aacb123ca72fc9f3989f13f5308685d0d1629d064ee270f) (br 134 (k 7 13 0x931222090a4492343c7b224914aaac9710e48cf655aa420e95134ea135221344164a8c498895584292a8d09d235925dddca3a565db5646112c943cbb4ae5e225074fa9cb289f9a92b8884f9774b1564b952bf85a262ecb99cc5494e6360d134ce5ed70a9a0c3d956914ae462452949848a93554ae5e5d8952253eb3) (k 8 17 0xbf20c9f29c979ae9d14e59ac43893e21e8399432977135382a6a6579566529d0609fa92aac4ccaa747913598852c423cab44d52599957f251665f9ae5065a4bd1320e41eba9fa56a7156bf106959764face622ac972a487a26a7246a0a5e89ace4a8914b95aceae9234ae9a4450747d130ab2c489aa8ab1e8f35d227532aa3547a274f24bd4b32cae620b397a768fa6e2fc4116489576624c6db1141e8a48d132570fa08aaa1f2f4ad3349c9da5f1f48c6bc4e6a8490b44c32c246aa13414d69227cc2a5683b5c5591ebf2ce4a95))))
(br 134
(br 151 (k 8 18 0x12a4391aa9132a312a46aac1b47d2648d1d68e95a1ea114e5ccbf53dae2249b4f89b5ccbf8792995ae44594611b594c572ad12a5095a2549d11aad5cabc255565194950844a7d2b43d72d50ea95a1e57931555591d49956b3413f7313e9b53cad5c8ad57b3c3a83a91a56a8d534cc459ae518a95395b139fab649559446460eaa927c8d09b22d52a7224ab2b59ea6b246a95e1aa3aa8a4295a57da51216b2ac9e1aaa689ad8812f6a9d651191856994a15d4552be620ee9b2b59ebb1aa669252853e2ac9927d222fd5a2fe561bccf27c3799e3bab576b3) (br 145 (k 8 19 0x5492a912a6830951b5561a54e1a50b2ae21d235312a8d12a46aad96ad13a54887568a9932ad66a56af09325cab5694ecf3545593d3351328d5a3e91228cab5085588b771ec409528d53b2444c6b26b3d28d5a10a8d3554e44d3d50aec53a4a28d9609e8d42c89b5449996899764b93257957531a51614ead284d514e34a2cb228c4ca2cc64d45694325354da14532a5242a3453a64872ad521427506534aa68590946ab4398f655cac558ea1a50e914aafc4988a4c95619a911264cab6ee24cab5f9532057655d9e1d499244bf4acf619a832fd2b17ebb6aacc22cb3c188744cac91a5fa26ad17ebbab845ab54e3d8a3afe56b9) (k 8 14 0xaf252b332443d2b9493f13f3125694acc89af9274b52950c94a5b3f43eb2ab26627e4a44c752b55996887a7e874f652cf25a4b666a1a1e988a1a7e8752d3d2fe524c62695d4c13b35356522a73595d34509925f445568bf2ecea2b4b92ec9f33d0a30653a9651a56b92fdaa33d5b4a5332eea2cfc9fcb498a7f274ae6b4728e52e5233ca3cc6661765fb548d2649d96898aad8313f5351e560995d992cf89c4498aae4fc9fa8f491725dd346acc64e177a3a5c3256199a4f0719a89b3cac9765b4cd1e465a3cc64a1ae5dcc6222b4b9354a39ae56afc51e62bb33e5a2ec5697e5d9d45c97685494d594828491326da5ca4abf22298a549fa2298b36570b)))
(br 149
(k 8 19 0x21657946571ed6719a4d97e3d99c39909a1946d72228fa1ea706f2467b5fc1c3d86755cd785a1e1472351c5f99a58c2e0ea917e48cde2bca72b8bf32491a1e28e1697aa4f659067b1a7e9693a1af0b48d250ae53c7c9fa470943c5fc1d166311e4d9aa6b9920e691a0e8b5f858c2d115d9b4336162fe46770795595e5da9666a0413f88a4a85d9d5641d4642c88a4e92a3e8491187922ab13255a9f235f84cafd5a2e55e2ac8f2e56226a88afcaf66a541ab3b54d2f505236697648c6f4ecab88866c8c91a4e84b552924abf1bd4183acc3c94a518a5a5f1149d2542d075c9aa42d6226653c45662c4a32cd769f)
(br 89
(br 164 (k 6 10 0x4bd570912ee0b1f49c59d3729d9ea08912ee5e4e4974de77130cd2e6769fa824ecbf93882b3d398fc1d29) (br 154 (k 7 15 0x2b3234b4bea532524e97cf43549d26e4ba735349937274de48cf69d89e9369526e33acead4959e4de5e19c832ed731307b91aa64dca76793997c7c9e99e6693a4dd4f26c4fae33d2fd454ac144f52a5d89f2ed7311) (br 174 (k 6 12 0x26e978bf9fc95270b991a76a0ab697897a9c4c92a8291a4f0904097e6a97323a9c1c2ee13292aa4fd7311) (br 179 (k 5 8 0xa98ea2fd22419ec8fa0e948f2245392b67ecf13f83a2293a7c254b98893e4195aab) (br 184 (k 5 10 0x13b1732f1731148d270b988c7c6799b054250723e44d1f4bb0e426ae17e659025cc8e0f53) (k 8 18 0x1414bc210f419f5531a4a752aa9125e67ab49f09ccf4ad2274f9b89f354b93392e163234251f83d4ca984ba4f55495633a922419534bd5a4fe8c2559e3d9325592f1d4979644c60e94a23539c8b1c944ab1a5fcf5222e53e425274bd2947d135691f55d115deb45d9135c8b9272cd9289cc952a1aa4259a952e6aa812228fa0e1aa4ea5525284ea2247d15695285222ad0624d7624d5aa924a2aecf1ec932ad0619a4994b25285224453e47d2f4a55a4dd575de649290541e72bf95bb19562553d2852241d5a4f8972264ba135713391a9e9fa7684a522b63f07a9e3c33d2aad956554b14893e48d5a20a8fa6291a522e6224ee273713e9712389a775713f4ed299296f55e464ecad8fc1ea78517219ca7678cf498ad5593e4e65e0672bd2619d569799e4f89f3bcdc5593e9722757039b3e464fc1ea77b))))))
(br 154 (k 8 20 0x284b92b4658f6589aa25d7e43d1348d7243d9e951725692320acf1727b4a914568b932ccf1562d8e6419263d99f534a8ec5ca7a5095a2ac87156979ec9289729e2688b3d2b6722697a5a92a52938b991891c4e3e27a955860a496133f09d334d55097223ecf48d5a20c35c935f9625c9ec5c97c44d5acf4a93c3562688a0a2c4cd2fd45354879423ca22b94a96448d5a15acb3546aac4a29aabf083898f2b94a98c5fa5e4ea5a23c9d2e4d589a228295942537222b915e5f9aa5cd2447e1e88cc451c832b4d7a9cf52a6d04e91f135694282a222bd2f2c4d7334d52fd2a7717244d0f355420caa7936b94aa0421572334d55095a156bf156b133ccb23c9d2a6a190689a461e622b922684a46d55152a8b0cf2ee4a96a520a756ae4d51623b8f2cb324bb8784ac952d828aaae53d256229f) (br 84 (br 169 (k 6 11 0x1376597e6bc4c85c7c649555cc4492c1427c93928cb8fc1c50a4a12e4392a5fc961617325838bb324bf89a5258c9d4b61f49) (br 174 (k 5 10 0x4151324a85a5e89a0a672537521e89a2c82abc94a4a2e4c9889253560a4960f3f) (k 8 19 0x42d754152f1725fcb49d21e83a0a8f93b326268b0d5aca82948bf979dc28e0e87a0a9f13b4bcc94f62694a4606bd849b40ced234bcb99292364c9dc4e3e2249ea549caaab9888c92c42255647afe0a42d3b4cd471723299aafc951f83cfc2ecc6584d54a5163253a44d0533cbf9690b4155e4ec5952d93aaea392f0b2271f1731113b3364a8fc1c6ac167f8f1254c493ca52d85a1e51d3b64e3e4b6264b60a25b1149d2347d25091c95926bc4c49a8707192588ab5fc167f85226c391f44eea44d05b1894ae4c94e907578a2a5291c2c89a671f17f0541c44ac298973119fdec4e5414f626919134ce3e83a0a13e9cae622354a0a771347d0541d0fa4dc4938b1907251ae50a4b2985a3e25f254e529879258289dae4c989885a226321647e664322247e665364c92a0e93dcca350c82a2292c4e7f67))) (k 5 9 0x2acc929c85ab483ac4d5222cf04f1ed5529e2293a4a4960eb9))))))))
(br 143
(br 85
(br 101 (k 8 16 0x43b44aaa7491a353d464b90e6998af91966950958b9175892343d4a2b29ca63239a94b2fd2d22e86967239484aa8b4b43c4ac6531040a452a6ba1eb9262a5888a4a2f194945cace3ac306729c4895b175891752861a63239a845d2ab115c7b66c48a1ec3296222c4a38e8a92cd19434ad94b3c58a3a46a2218c833d9121a28d4a4812c5251d44696295162ad26250a965a27e95d1c672a69712a279025183394da316c4f28da2870be2b45b28c2343b1e460c6bd96360ecf351754aace5f96294cac334bf2ba86c1a46c712b98ab667a8691b461f0b11d1254f5ae8ed4d662b2a4aaa95494525554aa041433b4f5ae66ace6a212a1143492473d16250c9519638286c2449119ea4a8cb5c44c762e097468af54942cd28e87a55a30504eaa542929125295a0daa1194a92b61ac9) (br 107 (k 8 15 0x3c99a5fc756697ccc9a89aafe3b2b25629abd264a5a5a32214b92a298c65258eb0c8ca5a2953543e569dca428e2e0b328e968cc5e561668cc5d2b99adc61aa6276a9b0e1e4ad4530e320a99ea62c35451999859cce6f112a688a524463a4347161b24224a73188b21e86285460a15252a928e28c9364717439884a84bb4352d870520a87849605065554917eb920a398a6a18bed14369a5348517a88a550512a82e1496a764b4c9a18a6cb6a77727239a2241d6d1219a64a0aa58a75317a63a6a95d0c92972c34b881244951864a906a114210661d852a4dc9452696b92b54a1a35910661afc54d7ab9986639a34b0c3b1a96ad8e641c3e630b) (br 104 (br 133 (k 7 11 0x872fc9b3341ed492e69a2e5096785719cc768d739898c9da6a19cbb2b58354e5a4ac9b1ad83879cc225225d95aa320a8ea9a4167e9a99f4313f1cd0e24a88b34af25ea5cc4c2a0a92c24bfb166397292c74be17c87245310be38c74a60d6b731c5da1c43abd7f23) (k 8 18 0x17eb74d63a8baf49b2b4204a725d2f5e897a44a8a331d43e0a88b341224491f1d5ea2267ae422a47c16c645d055191d49c674b433d2aaf2e66633d33a5828e668fa9844a2b0522a56c74cfa1aec9a84b56299d6458aa68ad353517154cbf94e9baa655a288caa2a9d14ca5fd534dcea555514c5534de6a26b594c5515564a8ac757a23433a1e65274cd15e66b2a750674250f2e562951455e99a334998ec5446a1e5d99a3aa2ab78884a94e2455a59ae446a9a88c242556297a3aa9abd9e245535c47524a3ad44449764886567555468eb0908d4646954d2f48a8e55559535814255154e3a87b344759a3a942af17643955a38691ed2f54d228789143e769582c8c3353b42484a9298a9aba8ea9aa2b1d5e85397355109aa994655629511d91a1f154d6232b)) (br 95 (br 133 (k 7 12 0x28441ae4ad1430d0ba508912861b4d0289c4b92b57a2e4a1549354a98f3123a2bcb93182ba2eb9494954350649caf31d467b0b726c88a1c57418c7518c68915e6193f4d50d438ae21cce4d46d22c5ccfd2b4356e212874758f23) (br 145 (k 8 14 0x14e928ad434914949645eef09137644a7495231d12a98891264ad25e6aa8450a7a32a349619c5729eeecd17a6a89aaa695a2ebd122519424ab56c6b90916a97a82a2221ad54151184895966d531d7154d35989194963a2f51718c238ce9ba545ba2c54d714d52b5ec744ad7a4aa2e86c4572731422884e3691744612162bd16284c45722a4b949492d4d3531e3a2f53598a1c3384e2e5259f93f95a1a2b85e9428b255354350e2f50d1cd2b56c9f9164aa1a8705c57ab90d1224aaf48b9b82f46322c95bd88715f1695ab74533486c262eaf09595925599534352b15e8ebb84312b3f4d50d2b664a2d0e12a86886a44835ca4b6327acd5dc3264a869735910664c262ec3) (k 7 14 0x50b34445231d49c5ba6c93a2a45c3248336a1d279f89ac5d2759898d9c1cd7ac89529c9675711c9c9928ec5d2799b0c93a3a98aec8aa6a21a84a1ed594899cc4af30c44a1a549668a98f2725f0988851ce253cc43251319053a4e895e952b911264ab63a23b4d23a89186b34562f2b))) (k 8 14 0xc350c954542f420d2ad533cb32b64620d873f28a4bd2323a2c64697af497aa491a4e956a833952b7d557516d5e9395555249d2ad58884891e4da5d2761cac285aa67a674927a122bd2c466c45714a8bd2b53d2225e96666a54aa474a3c44ca11e59d150a2472b20d1d2edab17091a0d3943d2b669224d887a57234bd2944433495959194893d41c5c9aa524ca22c7619299390f26a88ccc3553594a232b06a99f6366aee4a61225ad52342ee2289acc8c4192296a564dc2d721aa5e99eb95384aa34bd13264b345e9930949d5b0d)))))
(br 101
(br 100 (k 8 16 0x8eb0c53e8e5392f232266b8af2fcbb284474c39d8a2a52b4ca2c4ad4e8589435d44c5914a1999e37d253547835a974527b09474d79483e9074ac654d69246a32af226c5142bb24ab1408572748f204db1714a244ca42aaa82822cca9b91e96a8ca4a2f134158a45d2326b2916d51693055089e994851d555315058c89128441e2eb192961246a12755aa92e2244a1dc50930eb28c91305f21e464bd15254562e21323a69432b323a392367895da53748e6a35cad31535948a32ec4b546a92265f9b6162349d2a5a565446953854d454b149a9b6230d) (br 103 (k 7 15 0x4a511226519171d29aa38c392f0b9a85653946b45312ce3a948ad535474a4f24753141cb448aaa56a3a1122467a56c5c8eb450d4a51a15b17434b33c88ea6a9b8ce9facc2598684c5d0d41c8c2e5374a66a4d56642c4ec75a286c3c45d62255451d4b18888711ab18ea5319054d256626f1d51e2e292aca8a959a8b128c9729caf2cc4daa5a305) (br 97 (k 8 17 0x4d52947531083476d2474b1969112c6aa4ad17434a24d517434b62045d1d494a9535474ca02b2ce7694a5c87378a525c9d2cc953cc8c9aa528e854ae4952270d91a3458a6a9488d295354f513256b1918b1aa891ca4b1a5a8422f239a891cd61624696c5c8bc2d6222e86c8c634b6525152355622152b9495178eafc515778b8a2c5d7d58851e568ba1a59c8e522752b154cd25641a54c58884e962a92054945cb38ec641731118c7548d2a22c4766a9d5484bc8d1d598b342e9251e1b0f14a35d551d50f50a22589494f5259a9520a521d3a39b5e2f05) (k 8 14 0x8b90eb912b1912ad1919239ba3437a470f12345cf6bf08ea9547a5a1e4b85299ac734535918102d14a646b11359192e6baccde286418815198e1ed1159b5c0de811ccf6638c746aed1d1135da3ab18b88ec5c35c5ba9a465da3a46b1c6898e8ba3ab143c145d94262896942c56389531e6a548549bc519423c8df8707b18f5520f8331a8631d1789afc28da215a50a1cbf18c7b28d8e54c8c68a128ea530517e63a8691c3d630b))))
(br 97
(br 107 (k 8 17 0x1452948ccad3531d0d2a29893521aa8a9a98cb57e508bfa59352f4a5b1d2b878a9294b764c2c1b4284c5458ee3f946a541d15648e63245154464a52a1968bd8cc5c4b4aa98b19b8a4a494a2aeb19a88a9aaabea75292e45c94a63cb50f466631d2161299598e9aa673d2fd598790d6493b4ae33112325ea6a4ed4f174bd0bb3f4d442f4f174e90f20c4467647142889748a97b4f13bd3d2c497222ec2d8e14b3b53cbd13b50a7a8ca960dace5222cbb42ce705) (br 98 (br 134 (k 7 12 0xa3cfd4d5a4585119fa9a446d2c91174259228695b26526aa84be85ba0ed2514ca24b474ad7e2b2914245fd8489c45922e4cd51513425432324625684aef176a9235e8bd9792b60577335279494517664c8d2b88c64324e2325024a4d5508d54a6a32d2470f) (br 139 (k 7 14 0x8f22d4ac914aa125c4713f535933908ea5ca13267629739a193995c64948bbc89134ae732d1025c845d849cd0d3da58acd2cb616342559b0a7b4b3d8a5d8cb8a3266a2284ab347226c9ad875284c99d89528cb9afccd4f65644d072857723161239aa2ed1d354ba91923174c94753b05) (br 94 (k 7 14 0x2571d4a52f08b297534b89755d471de7e25d4741ca34be572329e2ea22beb229c8586571142eaa42d43b488b52d0b4fc83cae4625671105615446196afc245472063a2574b4bd3f9192b88c64439112ed0b4a89d2cd7e4ee270f15942549465221ec8b4ecbba889da44bbb08c24fe2305) (k 8 18 0x4a51d414949aa5c89ea74d527b292e6224094248d112474d19b3bb0a633f0bf8ea528286ad3c5fa3339175235849dd1441a3a64a74b92067f710baa7a9623a724fca14167649e276720a48d192fd059fd748289dd3c5d9fa475312e2947b5b8cd28cae838ada92bf14c9b2e42ba4e66a0d52175391ccc62472932511354da2bd2d119948e6479728b3b8cd40cac2473f6a93a4c8b8a764cc8c48daa52c2d1195a54296b4a5696afd1943e3a476764b65e25d3f1324baaec3d2c55d87a5d755b4ecad9724acae46256bf17f1916f0f888651ec991c56113a478e691a4487c460ab3)))) (br 95 (br 149 (k 8 14 0x123445270a9418851d5295153513a4299a2752d5eb54e3310a6a8e38c8d1d5268a8a8b36ac64849294d5164d5235983aca48d54a84a8a6ab8ac230a224bd11b6c343b86345d294444768a8a9449a9a51624f550744d5b44ba2e93a0e9d12e1b8ee8b907b3916a35e88ed148525b3554ae443e169784c97a6ac1c772ae9721298973479183555355ec684c8d358b846af4571dc2bd1d2724e69d278798c9945e2295) (k 8 14 0x10707382a3a327168b10548aaaa39929cd6c869669b1726a8e69ca1a4652d554c94e6b6272b32a50d4dccc8e91749e9a94ad62cd4f9792f99d2c8795b62d6b82955326224963a56e2e54ca99928ec5e97131534b9633262e494c5e8e8e45eae2cd3f63d0d58c5ca329f8833261a44cb98be2d1622eabd2cd69a88b2cca9a7f5769c64ac687ddcb721a15a87072ee2bb4eaba0e4b2af4b21a9a9726bb583b966a9af4bbaae98cd4b1925a399317adc8c9894292a5244529495721754fb3aba222a3a47315242ea2291ae491c957a272a7a5caa9722ecfc43e9f312ee2b90e5bc8e6a1922bd7359d2297155489424bd34aa9930716e83906b1a8e64c8e1a11d9fd2d5b5348ea9b2d41482c1e2f0b)) (k 8 17 0x13d4c4a124650891d2d5b41d5491a5f2d1314f647394750f23a1dc5b94b56cbb8ba0e464744f6724894f5ce3b234b8d55091d48e1e25ebd111a59469e9634528a5528691897284834f68a850bda29552f50b9528a524ab75048aa47d8888d2c4bb8ba5497923418a32cc9b2a4838ea1e5db542f6466ac5632b9176599174a44b9671125f338c8a92544f52b419229d28c4585bd5506b194542563958deb391894a13231514a646b31236a8b994c654225684c8cb333d2926e1e64c340a59ea528ec3d1948e7648d3b4a51db5820e7a5886f25d2b2306f25e470f958832ed29474255164392b564914752e4f5072317514529204a309595aa692ac4d591a848ea4699c64254792c48791a3b0f5c99307))))
(br 89
(br 103 (k 6 10 0x8ec3c6aa3a87c8cbb153919238c9232665db547b86a0c9ea4a8c8cd476462bd231bda3050bb6aa3a1365da545dcf48e90725122d18295313735296a9c8cb884f1d87c4c839761626ac3e473b) (br 91 (k 8 17 0x43c4165e949054ce3a6aa6c8ea2c89a535b097a6b1382882cce3a94dac6b93789913ad8b64dd17170b5af63a948bf1ec5f8f6adc4e228bd4c88a0a8b88e962bf284d543d05446274b1aa53a923561e50a0a1ae8ec14a143e273b1134197e508a2a5f138288cb550545ed62e4cd1725292282a2e7bad84fcf7132a62267b8b98f6307b60d979faba86d3e96274b95154b2c61329ca3abf20e26a7b36a5c4456d4f52eba9fa6b05226588e63dc5d1656d6b22d4b53cb62f4a121e8ec14d513f28572ada6f191ab179dc8c2ab6f615458ca5a5f92952c258cf2f143230b929e3241a5a87b150d2fdaa12e9da4653c6491a0c58c3cbf8882e4cd8c9a25097f6335ca2ac691cee2f2b) (br 106 (k 8 17 0x56d4352c89a86bb0a32c4cd44632508cd5f8a5a5cac50841d065098e5f9ec7e0c666a0d050bf1e4a53db1c58d439598e86a9f0725f1e14e7b56cbbbb89fa6a869ed4b17e3dcacae1770d4d53f12e83cacde4e45b2263a99b4b226bb0cda2a132b8bc8c95ab6bb85fcdd5731d762ed1d4ae2e17283aae8b98f233dd4c2ae9719ca795976a5889d9d57226a5cdc17284c650d95a5cde097284bf37cad4b2b94b15b8ccae2f2f0204b14762e3ac65075554b4dd2e82a1e5085dc150f284f73b) (k 8 16 0x91a328ba5c91a2ebf43c4963a081174738bc4cc5252d731cf6226bb334c552d434ce5e18e7b18a6395d2f4750791923083b34bf2ee466f27a8c89b68cbc294915d99a8ec5d6222ec531d2314226da2b14cc1487a521be0a29689afd374b4972261466f5dc165e10f889bcbb4ac95889a5d19414bfa28830ce839466f2957252d2b2eea62ed3b9bc745dd2e8285192ab94144bb34de5fac422d2e5fa0b2f0bf3b85cc760e21f0520d4e7b91835cdf051621ccf6bf25642466e469c97f1335cf68ea0c958fe97082aaf6b44cd63d9169d9199595e2ebd))))
(br 93
(br 103 (k 6 13 0xa8ac294a13234dd192530f226b0962436464348b87891a34838cae44651a4364687c1d050954d6269986b1de4648d1d15a5492a654461e26691a363226cc72048f1274a9526513647a166f82b44c9) (k 8 20 0x2c29b92a948e663b15350bdc5c8990689409179ba5263b5c8ca0a31d0f465056293631ca9435425389bac263c14918f648a344dcc782a85a242d5ab7091b450709526d2350d1744d729491ebf43e160b926d1b1944c253234cd133dafe2231d3529a476468ab450782ac48e96223cd718a929124792a538c283884a3a8cc8d07689960a3450710e57a1a88a9c416b6a6a2a83b5d1a0b0c1502949053984c9532363a6e2a61ec54648f0814dcc6952170d41c85a1a83ab491a9d06bd20a41a8e43828caf2551391a32830ca37c158a5847122e9dc8c94a77374650f5c89aa2e4d50e950994249548aa288c342c64685936899134550ec75fb542768ea1289c5c2450242d1ebd12389a4e84c3426d4685a5f2b62a6a22684c5c5094e5189b42516318db0d1134764683aa443b1d7ec9))
(br 77 (k 7 15 0x10535497b2418f056891186adc9690687a0a26b2d43d5a86992cf1aa67887a0ac52e4d72fd8e314bf11362b25059f84aa52478c7285aa6496ebf2b4d79a850b54409ab2d2648995e5f8b76b95ac915acf868bf2850f16f050639cd5350e1e82b3da30b15226f0568a1b3316e5284d5114a98ebf6a886afc97b14ad5cd2d64a1f2b) (br 137 (br 81 (k 8 16 0x3250b2a2cf01ed2ebd9185ecc65a6a85ea44611c5118294211d55539524ca56af445c3427b1152a5aa964b1412ebd8590b2b8de0e657af4f61ec3daf5054689107b48b253242c7b6a84fd1586a2c62a1abd09132a1aa95bafcb1091c2d7a0ad53e46bd45e3a20d394762211741c8d4a25e6e0ef2345d094b5626a891a7252e3a978972ee5b98f2352d2d85a2e8aaf42157a4ab557e27643b54b150ae45e99e246a5a6ebd2c45e99e9ba9696a5c33e92acc1446932bf8e8bd42c5e9330515ecf48896af422d7a8d2c50b2855ad109fc5d3b063a962e631ed920f652c5d1126e68c156ed7) (k 7 19 0x4c66a8896ebd0289a2b71757aaca6a40cb5691552dd7eb4a642dd2e254ad3467eb4a342fd7a4091a4cab288d2c10eb75c92a629a2123771a286add7e2b4b7638c534533232849292a5b98a6895250c145c8bf4792a17a8b92ebf569a250a0ab112e4695e6b9423160aa50971230d23cc75f88918e97295ae45ca914248c358ac9)) (br 133 (br 65 (k 7 17 0x1175eabc66a0ab70ba192a9254ad23c9d3a87e0fd1a35d3237844aa50d2649735d6ebf0ca5e93a6a8988e2488bf88af46aaa517628bf4792a0975fb35278694283843c8d07284459aabf07b25d075f840add8f61c5fd1c4b41c8791af4a55c923324a556a8ccf) (br 61 (k 6 10 0x31caf25c5793264afd2b0a16b94c50a1e73095ae50d5f8b12e58e529925bc8c508774ac958bc232465097d8a2447d2bd7e2842bd7a2f4966aafd72a3) (k 8 16 0x25afd4b4150f21a2bb2463972a533c6690563992588ad2c48721a8d3257e2fd6e6794c5f841c875c895ab64b57afd7a2fd92528b1264a5324570b95894a876384395eb95b99f2302f52238c14a10978b97a54b258a48d2d868a1415a241c8f1dca15c89192ebd2349915ec91bc1dc8b44a464badd7ea30d723c4ad726690e6bafc21d7e4b8bf17e462460aaf5e8b91635c94314d0e23d5ebf588a4afcd76499e18a86a5c23da3050a962a1ac910725d7a3791a4c992bf5198c2fc9743d0533cc9318a610e4ba0ebf3244357e68adccf918d12922f46f2de4a38afc5fa46378bf6a94240962b9519ae6b17267a0e689461ab071465bb152e6b8589aaa3508d135e0a16e5e91ed135e1e73))) (k 8 18 0xcf0ad64a0a4492a50c1c4757a106bd889325088eaf4a982853c251d2bdaa1170d45cbd4ec5ec74a964b141f4cd08d25d25a2aa69baf51126e53adc9da96cf8ea5617a4cc14cf4888d19e8b99ab12855ad10578e66319a39c5c7b5e8bd4ca0a15e631ed9234473256375bafc2f52b14441184ad9534fe6e4ac453162a943ea2a4293a62829c771ad2f1d54c9585bcad6b52e3abf06f0d240ade3a20f1d56d0e835e8832445d205352eebd8b88eaf511528bd444a15884a8f2bd2a517284959430d10d27b17418bd8ec642457a4aafdaab9)))))))))
(br 131
(br 109
(k 8 18 0x6aa833719254cc95349d14aad976d587a6e43cc94fe2b2b10fb0941a2a6e8ccb4a99ab31052a62a11a537a0a32ac85495b53152c2abb6114a66cdd932528a3485194ec532cd130cb3274ad1a42b555295764e9868d9688531cc3224bb2b463aa46f15a48a0c5d98666a3632294c72a4548a952b1431d4e2f64fb155261a6c4e98e4b52567b2a25b37274739d90e4ec878cab4898ada9b2d924c52d44ca68eb2b4dd7f1d166294294c3a2ade9bd04d50c3a099b2550941494750c59b98e92c74d58c89bb149ba264e91363ab44eb2d9213264a3a9cc4c8730d095fc5c61a2698a4a142a52634d15b1d1966895a8d9684dc7495a2e9923ac3142d55f8a0c9489a4a8ecb5930b)
(br 133
(br 100 (k 7 14 0x9d35423c9d5694b628d5548db1708eb1555524ad54cfc629ae669612748ea9329355532b142448a12ed2b628c36ba04449421367323c9d5690528d2b62a7c5491226d1d1a4d73357e292a533450913c392527e964ba6d5ac71125d94613a9158529204bb628c756af456848b14a12b54630c8935cbd244a15f896b5e962b59b0d) (br 130 (k 7 18 0xbf17e2fe929509d54e2e2c58e30d7f2513e63986548c75fa845d88bb1d5314b54d8f490c363a4e95224af5293e045d4e8325525292257ad72c222eaed054d4551d48ca0cb58e61463a835d9ca5222eaed0491549619f8af2fc52952c727c4fa8cbb5e8bd2a517619aac50952a55e0fb1d3356254d7d25a91d857ad1) (br 95 (k 8 19 0x4a5252845714292a748f2e44cd244a58aa4a4a5cc5c4c92394c3423d32951168e891a551d5ca524784aae4ad12b258b84ae629d4952954849a7448d2a4eae5a21163dae5271771332c9363ac41ae9d2a4b119d1613189a7e95a2e8e8c7a095394a2ed6346dd88db9a56632734325aaa925a0b0e8e13a5c98e94a1a8b918c310d45c8c4b3584b21457c8c5d28e2e6462e90ac34182e98c4b44c63a1b233d84951d98a9230d1d2be83470ca4893a5c98e4344bae5412bcc661c8d4612367e624a63aaf15f2713a2b8af4798f132524ea1a58b0c2ca9c9175345d0d4e9294355ad721a9149af498a92968baafa8e91891a5aaf2861a1764dcc549172488c250c352a4a62e1273124529122af2e448972b15e89b3358ed5) (k 8 18 0x2545d40895588e2b90b958b2c5e94ad70b935d2ab2b44409462b52628c5d18a659724da1c5c9ae95619aa186519aab926d62970a324d2e254bd5048d6199e6a96c8e840a5d7a948a330c8d5299e6a9949fa5663a1a30ccb345623459e6a9bc2f6aab28ea529aa35c4a46162a1a479124a9025caf4ad354494bd35572b14b9e430c8d5c85ea530d6b99668a0c28a81a09329499a4c498d15551d5254a4479465dabe4b95e4393661d05620a4b5cc5a0c4c94a629295a18ecba0ac4cd52a966aa84569266599eae9aa618c52e45d852a5ca121495495721634f92aa165ac4d5958ad2548920c8d146117314ad25147794198646ae57a30c5cb5425a3c986b998ac26291abd868992348e99a5ca62a0af4a10a14a90a92ac5a323))))
(br 130
(br 145 (k 8 18 0x142a530c1163393e8ea94bf659865bd1d4a54549492ccc679263fa2c62aaa8edac27aa11c5af9caaa8e93e67962cb1615e55547672a2a7b4b5984494262a4a4e6d2b324b2954d4c409124a97e62ae228922167252c2c5a9af41aabb899466199a30c5462666987191877915e61a773d0913353da5a6e9dc956615752e729da6e67a7a64c4d1930ccd1519ed15962c27d2249550cbfac8a5354244a166e725d9925e9ab131aac33358b1712a5395e639524dd6154d62233452b2a2aaabccdd611257ad1) (br 137 (k 8 20 0xbd54cd10c55e86b9373f639a2ae82cd8e4fd62578a1244a96297e688af5e99325454d51a33717960e8268c9ea6930c535c6bd4d7a68a1c8e945143375d895176a16399a2725d8f68ed4571139639024ea669bd042b857205763da858a0918c92a5e64ab32fc6b91948976c528aa9a6ed15e85de851d244489bc659778f5ac49542a5588bf2eccb649ab171625e8bd34658c5e8a1969db78bdb082f4b7ace4a9d476a618a5897ebd2cd1e45cb36a89da94bd2ecb5a4eb326d8ec322e2e2aaa8287a2a9c8815065a8ed24a9cf45da3ab5c64a089b3790725598b3234c924abd31d4e17648a3a93d15531773731da2cf) (k 8 16 0xd122a92a4f5352ca5a4d6b13d4b529a2a333b45c9389b91aaf35c9129246926438c58ba949f166d52c41ec9bc5d4aa132676bb08b26e7e4b4bba4a2e1666f3244a9254f5665e925a4a2e9317a2552559e0c5eaec4a4d554494aa3619face5da2ec59d8bd45c92a2a8b97a45d8b3bad828cc96b9361c5252552645517adceea645c25d363554546676556d6b3152359664650fb5936bf99b0c8ca3aa58c333c8ea4e3f9274a52599d4c4754a67d2d66192d7335371765884ea953e6489361cec294b14668a6199b338b8a9a6eb168849a92b38d74755b8b93b59c9dc5d3e27ac1ab73ba9a958ecb)))
(br 139
(br 106 (k 6 13 0x2e4919933d334504915797250afc514cd95a763aa3214184a8a9dcad2e5f93d52d068eacc25aa0a4684cad1d59c4c91843a54992457e1c4912fd1a44cbf2c592bb) (br 103 (k 6 14 0x5ea3a94852d535ad671342484b44b930ccb91a0c466265251d4650d6588e87d96c4c89c25a22772d197230f647c4d724649523c9dcb54161a34a096227c8143596c9) (br 100 (k 7 14 0x4253b15e505512c55a508a3628935f8bf204e7130931ae2695a0c5055a57962275521629d4f875214c524ab140a1acb0fa38a32868a94f47944cad8998693aa32958a4191e226cb50828e56a1d7c5b20c50a95ae196a95fb0c315139b906448e630ccb13d2f58b0920e528698e2a4af4791332d424257ebb) (k 8 19 0x52cb93353b24623abdab6a32bd2e05192e96935f8d73dc4c5495a16f89a674b2275b51a0c6286b92a56a4d5b89a2c4a6472b048ed7134cd3b8c89f244af1228cb352e296b58f6c1c4d334ad7eb30b3918d746aec1273b56d2b4cd2e4189e9251542d104c560549425024cd04a0ca54216641ca444d8a41972bd26462a529e932a121a5ca364611a28f67a298f411ae5999abd19a91ca46689389c76320a3dee4649a268b13350ec64cdae2b32316e8f5b23acb141ad9234b5414768f2b5fb0c5c891a8c832e48b4b8970c5496829e863d055f89a5266a84204a15c99724d335989d4258d58489a847962c8d86a51462fd665d89d9969297296a3232e8e32cea5da844645d90f235ca3422d234b5722cd42970952e52295a3a4645d3aafd86b1))))
(br 145 (br 104 (k 6 13 0x81a2a6e4e972a31224e972b32ec21a42a4b5951a32878cb3c8cb4a8b9274c71677b16753a588ea0c790c71dd76359968d23b7b54e26cf08d1e59eb1) (br 134 (k 7 14 0x2b2c315961a640a3334eacb0eabf2e4ac99a8527aac97ec549587291665d895146b912e8c8cac511635a56bf61af4494c5284bf2b4cb849594b53d27a6527b55939592fd8666b245e972ac99a2e57e55420ca12fec62daab6b21e8b1734b14d98a132b59853a0cc91225cafd76d5) (br 149 (k 8 18 0x62d053144cbb19644d8a2c4a344d724a8b133459afc54a3b1328c8994644ca350b1c5caf4504ea4c97a95b78afa877b1cd630d8b921961515293142f68abf3589297abf255555e4bca7ab92263597ec5ad898952bf2544a94265ac465b3ecd262b0a5aa0cf68e09528d1350ae4835db0c31612146c59da3a2f4c78989da3a9f6589e8f240a26c52fcc761b244a97222cbd262a12e57e6684aafcafe7d4b0e66193d4ae5c515063353d4aa6e6b2768ee0c5092ea75994132e5f94e5154b54d1db7cc626254b917248afcc92349f30d76d5) (k 8 14 0xa0a674b5ec49a2c898b94966644ede4996316c58ccd6f6584aa1e9345b0c3cb161737b62d4b458a5a952947596cf061d166238ac29492246471224953150222495263556a88992ab328d72146bf2b4b916b22d0f628a3a2d6b56d7ec30fe33d33a587f25516b3a98b087129d8a949943258a8ca04a995b4ed8622d9eb9b8af4678a36493b6a8cf284c95d854e26848aad50a16ab34b90a187a94b1599531161165ca0d1db5a76b3166a161996c7)))) (k 8 17 0x939daec2fd1687a969dc4c60cbb5ae322e51a8794326d7e314b92eec6a399643d4132ea62c4549665257a63c6452633414b6762c4b5a8ebf23656c31969b9412c55230d6f958bf2b58e2ed7a4352b2fc13ea9d0d3b146a0a1f2b1e58a256a4a4a42aa57ec31023b858a7e5686b2e52c91a2a485c566499765e95268c4c5ca4ac332e1e126bec4cc332e3221e5dacc525195052d9dab6c321acb0b39d95b5350e5232d92cf28e489921365cafe3a4a67621eb399a964ec172bf8e92ac3958c9234bf5d8893250f0b95f9928cb0ccf4ee26d5))))))
(br 133
(br 109
(br 135 (k 6 10 0x9d12b51ccb39926c735426297a4aa56296e5fc244192b4793611ea54c5962846d2a48f5fb0c63939a99aacd) (k 8 17 0xa307d10451578f2a520cc712e6198e41aa423d4a1965ba5d478e91d98ab48996da0932b8a9a88a622caa55c612515710f5478eb14d113243b0a4ad394bd332b71708daf90e14a46cad738bda4b6a9f250a54ccc682282afaa72b4369a2124fe2686cb66aaa9aaa105091a9b96a9f4b063ab48989896abf5b1525d94b694fe5615ea525a8ea96ad478af31ca52a452a3aa0a96ad4d89b039a5e8a52897478b8a2e974e82868a9733e1aaf2b45184da74afa3d4ac36589724aa52133f4758ac91263192f53c99d555f15e43da42dcaf9fabf2d898b3a6695a5aa5cfc57da54d8e84ca84bb20cb784850d344a943690a14bd6c4e92241932509aab711d2852ea917d8625a9911e6396e5d95f1113a5698f1d226a3a3aa6abea5b5662bf))
(br 134
(br 100 (k 8 17 0xf230c97a5a5a9b1374324ea2cac409224e4369532d88c4c57e2aa5a7e918a9224bd2ec9b2ac5167e4952991a46c212e9fa471328a94e44919137f5b622bf13652e72b08af334a799ac2a5c514aba4cfcaa949b4c55235f85fb0c48d7f2724acd94a8493893a449b5f9231b4974558611aaf28ca931448a748aa849fa2a67ae34919eafc4626cb15f4b55e5b9562a48332c9b30cbf2f49d27cab24b854b888abcb72ac94a6a92a5ed2272a4a04ada4489c451217a812be918ab5caba565562a67a46604bea6a20ce52948c336aeccd66c244d271f44ba6ccd4a542ad) (br 145 (k 8 17 0x29f711476f5fcbb4fd572b3470c3d18a32acd530c98d1ca78d651a6261adefe5fd432b4bbc88989874f17a5ba62b98c32de9f2725c2a731bfd1d434188328cd529eb9a62a3adcaaa86ab1314a57a46ab4bb5c92992afd5b05c9a25fcd547446a2334bf9492d98866a5f57b19714d54d14d4b57a9acc68b2b27e554bbaca62256bf2e4d12ee22514c534431ca35697e4fd57689775114b5164e97cc57a06d25d2241afd2b2eca1256c5618d167931314a16ac4c4a5474459a4457219b114a64e988b1cfd2b51d862bd3115b270ee95b0d3e25d2755d9ecb) (br 95 (br 150 (k 6 10 0x94a8430cb9aaa8e95c44d12225a57a6a942892225b9aa20aa250a5c3445cb54d2142d5d082f92e68af6e2063dbe8ed52dd32172bd2acc3172d5888b7315251125cb56b331) (k 8 20 0x2b4d751c2f6528889d2ec5ed8e4e978496fabd26571564d54468f312922c65cca52f9c8bd56a8f3f13fbf963b3a874d24e8889ca8aa4c9d13222a8cd5334ae7e29b395644ad22d5369134cd2b4491132d13c29134b89fc4d4d22661c9eee929598ad54a68a8df5911e4a198a2b7324e8b91720e72a3894cc4d1545ae2ad764ac97c4c4fe22534bd4d5a250a932745525aada497a5656532b8aca5f55924e524c53f226225ad1151c13331344915793a930a8df4ba1c92622622ab12751cc798a9adfb4a8a92ea35e9130b9255223aa26a31464ca0c41a4c66972ab6a9935dd3f25c4b8ab8ad844a5498aad3712522f4d528b4a256fa5f455b54994a4cb310956a932b2a52a10a14bd45875f)) (k 7 17 0xc31879385ecc559928ad94b5c4d9a3431129f8ad4c52e344b909351d2f6b91e4a9311a4872bd5a5c8b921d46975e8b92b42e66a32b459e2564d9966ba5d8625daa2b417911449114b8bd095a3a4eacc4662d71a34315a51cac5489aa7502469a223572568b994b2d56172d54a5432d))))
(br 137
(br 95 (br 106 (k 6 12 0x5897228cb1bbaf430c4498a755ec9c2e54644adc5e8bd93cac23a9597a97cc5115188aa4c95a2d4258976c71499fab717) (k 8 19 0x4cabe82992a919261c5c569319288d2a512bd1319aa222b57a9516ea9abe6b831a5c7735c8723461a64b12dd520a22092220e22c512f6b9c4895e84452e1b52b939aec317a930ad2466a5ea56b14a84390651af527224d7688c51444990665a5c898ba740da4192e44a757a2ee3bcfd354acbd45d862752f3456e5715230c61ddd7a2a50e2f52e093afaf4c36b85ea5cb11ec898ba3c146222b4914ac93b444bc5d622a5175b8888ba488965ba5c49cc65bc8d1510e5b9ae8ba2c22c9149e6223891254b2479ae7b09fa46594c56e93a2e45a0c53d1757d2e36a468ab0d7ab913f1f4468ea4e8fa9328cbb26d429281bd255248d1f65e8b5681b50f3f45c3691d9f9328ba2c84a5e8aa2ebb10e64a3a3ea4d6212d1704b17572a316244a4d7ac7)) (br 92 (k 7 16 0x61a1c958aa98abd3447d22cc39faaeb717a529865dc9c32cc320d1d2b67e4485d95a8eac4bd67840963615254a2a4bd4ac4597665b1cd191a349a8bd4d487294b126c8b32cb2262a5595554d4c58e8a526caf22eb733d06545311c4b156888a62a532dae031a4a7765d7aa3234a50bd3b88ec711641adccf03e9de7e6395f95b0ccb91a5c529aa45c3d2ed62a1) (br 104 (k 6 10 0x812dccf274408b72c58e4ea3457936244a32657a5496e588bb33cd763c144d5324c53f48d1558a0aa1) (k 8 16 0x32493a464b99250a6335095919933f1425895f2c64664cac5489d30cb114ac913a54a247918697929252452b2ecb14a8c9414a52253f50c5c494a15d836a56a14748d58b1c4b49d5b9aa12e5289b9fb24d5123a2aba6ab0c49d9291cad522832b4a8af4acc328c9f9aa25ea6958f32317654d6ec92e24891284a83055e844d6d3f614adcae2e2f493264a9256a514a6aa8429523b98d54dc158ec512331c8f5e9422a4bd6484d46d50ac4c965ab4445352a64e98e9aa4c834bc54b0ccb4b96e2a44ad4ac350823d2f4bab4b759c4b941afa5f2b4d44e45d20d2e5baa517097d6d1556952c7095a854a62a2a5bb0c54a2acb648bb8c5224b7ada2abd1696154a30eb71714a8a98a22ac332d420cb25284c52f4995db1e0ad7))))
(br 146
(br 107 (br 138 (k 5 7 0xbd5044ae1e97282a15542e4ad2dd7abf14950a82c9) (br 152 (k 7 13 0xc73452912f4a61e8eaf41574bbe8a1c3ed33517b550ad3455741149575535ea6aaaa8297055d4c6364d434cc54d354e95a5586124672935e8934cd6e28ebd13a5c95694cd586bf14aa105faf6a659da2323a1a4ab32d) (k 8 18 0x4a53518e62c14833245595e54d06bd1925ea4ca192624d562e58617b5117a9ad845258a4d52b410bf64a86d231cc32549f2c25f95abd2672bc98bd17b516859120b812870a30c950c248af6ee9710e66a0a135a89359ca92cb95ac72523b95b172552b50845e0aa1c08c4a53052cb4b4b4c9b08954d4828bd3c99a43d2d318bd5253549a6761604c20fa9792ab0c3c66e0487a846297a197611dc9b3189f2b71741a8705408a11945e93e54d3cad4ad2252d432b76330c9da9694ab76126a8beec63a6a9b26b4f12f336d32b29e95a924ad615261e94b2250ef48e9055d54b43d2956ec2a7a57af306a19354da57a1167b0a924da57932b682a5))) (br 104 (k 7 13 0x157052f4828a35e87324ca358d6c28e5baacb931d7e504a3a831d95835aac3aa9ea1415972315e2fcc72b4cd8e85f9ed1d24e5fa1ebd8cd49caf9ad0496a828edb5625b891d0c245564e96249946a09998eafd7b310bf48d7a1374158c5443c58cb523415962ad2d48d05a1a9ecf) (k 8 18 0x82af4252479dd73a4d0c64a875345cc70a324d4363a6c61a463251548ca151941979234759ac0cac504a18290f4152a27c284b182893a874155849eceab8789d2ae46950c349d3b4252a659a8a9156cd1e450ac456d23a096295958ada2a58a84314a151952152409f54145562c9282295439caa230aa53d87bbb9614b92767ab70523a66c3c5049cd654956d47939472b741566765668b2d8b852a6a9519a51a845845150551126a1528934ba464fc14294cdb0a563bac58ecb2565e8a164828ccd638a54aaac4ad1755942b113e54b2596ad246508c71628e99b0f554ac9632d65ae42a56222eb14aa0a31d4953d1743926247354ad17618a96484c68e94a46bd09d5ea4c48d525eb245ea2eb731d8abf)))
(br 107 (br 149 (k 8 15 0x28e93cc549222408c34693250498972a4cd54a26a52aac7b22c55aed7b0f135264bd87d54a10a0d1d561565d1147523461a649f8887b25e6a285114d54a0f652a6aab1563d91145b22972357b2d1566191a4b84455731c8909a4861dbd29ad85b937630b94a66252929a6a2ac30c35598c559725eb17438794330d932f13942414a95989a256d04a0a8f55558ab5b8ad2ad92cd098a9a8aaacc64d4c9999631473255743263335e96e1725e92a2dc7f214bf311429712a5ec5586bf) (k 8 17 0x23a4ee22ab132a3a3a88d9c968a63192659d86a513221d4a4ad24444a5638c74ad4c96a7c549725098e28287a969522c87a3a2e996a9558bd8ba65aad4a4fcd428552b71354546693b1d1415552d43d2a5cc45564fb449799a18e934cc0ed566314c49a666b1ec97a2cc35f857e6659cc393afd0624ebf6452faa8ab1263d88364d5b574c34cd2955c9ca7c7696286aaa5e61926bf52d2e2bab3a9250e6aab274458aacd586b92864d5265d986c714faea929aca61e5d4bf17f110c35fc9c49e92b3c3e5abd)) (br 104 (br 149 (k 8 19 0x43d230af4ea4e8b97263a46bf098a9a8aa46759a8af17e639029b14143d230e52a40b34b988887a6ca322c48d5e4d9729558a3a23a37a6a40a6c1eceaaf20c914e91d21f354552356aaca68a3aae7e4751231d4753e468d18e25421a6a58b349106f33a6cc755a644c53f12a894552355a7c4bca3558a3314ab968cd4be1e9184c6462ae1ecd59d0645c469363aaad7eb72c258a6a28caf2c65a51d2745c48932b716e8b5f8ab2ee1e19a5fa5eb755e46bd) (k 8 17 0x43c55866ab30f52d0696d0ca1a84a5c8c87a474f048a4d3a519275c843d9a3495e4893a9905d4a8af3a93b111355253b1d0ce43ace4fd6793af55615e848f64da5448d566397c55936b95885e8a2a326cb117a3aaad6ebf1434cd7e96a4649d4211eb12b2ba98eb3843d234a9d4b9174b128d9b110ae63c755613350d7eb147455c8d2d2850e095a0aaaab17e6f1e48348d2d285262ba1fa8659e1eab4b5232853e21d9ecb)) (k 7 19 0xab0ea2f89591a1e254ad2e44a8529369563cc557751112352a1354acc4ad2e5561723caaeaa49cc387d9c94a1e1755353508439a0c44a3a62a11947109552a6aad2e5552632355b342848baad524448d4a98ebf29a9fa2a9192745cc7509235685fb1c9197e7714a8ac5d7243c91a1e9561c4fc9c7721e919565fb1c4a4c75f956a998ac42a58a509623c97ec9)))))))
(br 135
(br 109
(br 136 (k 6 10 0x314c932c999666593731d8a6a8fb3121c54c8f35566262acacecea797e2a4bf65b0c08359d8cceba84a9aa42accd1234b73c8aacd) (br 139 (k 6 10 0x1e519285665fd8c2849323d6613a50acc8f32d8643cec3b85591ea51d425682aea7a9cb556665b3416652ab7414f5494d6561675b4ed674ae5f09) (k 8 17 0xbb8998684cbc97cc423cab96aa29ca925ed499ba2a186a159cc5156b397859cbeb2a515f33e26226ad2a59a6184e9024653d549569718b3721e76c919a84a262ae9bace7617e89a6f2fac92f456a6d5153599535face21a6acc6569b93713698cac9b9aa4dca155d4ab332e774d1315face26d539b92d9dd1c166bfada66618b330e5631ccf57c556e22dcbb316bed58992b5366e11d7f17caba3c4b8475bafeb353c89b06aeaa7371652acd55b94d9bcacabb0ecb9dd0454ee62cece658c795852aa69bddc529aa95aa69bb0ab30a4abf0d23d5a5b94a355671525e32cbb2ce1a63b3e262954da7897a9f134ae1225696acc5365696a85559d8352fe3b9329d1a43490e48ab4639664e95644d3b9ba945b97659b566335)))
(br 137 (br 130 (k 8 16 0x2a238902b8942a0ac24bc934ee6e478508935d98aa519ad513b52dae939aac30ee4aa4e9ba7acfa9acc9e92d4bd42163534be4a30d374ec9ecbd1da4ace24d2f48c50adcd56294e0a1a9a4c9ecbc529425da2ac3325ae32458993235f92352596c705051349598b35382c541a9ace4a4957e2a75115d9cdc5095056712fa98c34962af499933a48b1bcac216132accb0b5cbf928c7324a9162659ae30d7e959e8a5a769eacccb35ce218649accbb996a517e65a13232e2bcac2586731550cd45984dd4cc74dd624c86688d33d365db1c4d977375b8b34dd7ad1) (br 106 (k 7 14 0x17986a7a95cc445a57392869c90daba7a4e53795cbc17a54ace1a5cacf5922a166ada468b4b49d9cac284d4c30e560b34c99f532fcbd0c7599872b91d044acbd5992b5caa73b15933509295664f5152fca7988b0a62b38684ca76b3508a50a25e99e9dacc9daed733517e54d8a5ca331d) (k 8 17 0x3f94e5b0e6358ff3b0471dd3b599625c88186a6c599ec9da4cc3172204b7434a54d98649a341865b952568eb352c4a54d9269721a2c572176358ce9d9cc772dca72a68359886acd26435961666597f3516eab9732b09399eb311695afccb9ac3433d66c7618bb1664ac8bcbb0e0feb9aba4e63b0d7b230a92f52b434c331486b2e46c90b16384bd4a4cd242c58f5d17256a4b3554c4de965da0d664ec1d66a92a2a9b2a296aeda24dcb92cd962a6d723c62a9cad1163dafc5c91ea9953a5a6e2dd3729c498b6979d8a724d16b30b733e6e4798e46aed7a5a461276b933c52572bd1ae2fd4f2dcd759d4c2c5725f8d759cd498902588c5a989691731204914cd72a929e8c9aec76186b94e5697eb3af4c74d5931d))) (br 101 (k 8 17 0xb34cd231562ce7631e464ed278bcac95a2f1904f6eaa8a87174cc8bc8e4a14b598b3a186ba86b399c5e3265c6be0d3b161457065592799c5cb389527d3b5b4b34cd158bdbc4262eabca466a7a5beaec38ce4ee2f239586bab3172468d4a61ac30a98ba6a4d4ada4717929172fcb145632152b0a6e94cf52318693ac4bf9594d455474d484c8e1ac90b9426228e8919ac9aa528b992b1246959291d1255ca3a84c5d498c9332561acf0932ccab8ba86649172ad4733cc31835f556b7a6f4318667d8c2c62e67d6d331a28bc8e4b05) (br 145 (k 7 14 0xc3324504bd25d872b45c5ea5617f5f893a86bf53ab63350995aadaa17eada56ab6499e2a2bd17e3e8a127a9792b315c93106794a848166b545ea1266b3d6627aac99a8327ab089ea2ee6a78951fc5b9ae56b31172974724d163596b52cf612b2751d5645e56bf61c342cd7a669728b99e176bd166cf988b94748899e9acc53d11733e4b4355a1a42466a13112ee56d1) (br 97 (k 8 14 0x45d2b2864d84ba66b94c515959175254f4ec4757343035b55154cd732b59c649591725e8b9932b8cafc2ce663da2a45d1d1268b8feb3455339289eacc974567617f4352d3326ab3c46624549a96e5053d282954bd4a14ab931495a69494a62b174c429a954567a4ce6262a322ac4b9668aa633d29a98d9c4bafc98cbd7238c4656d70b92fe569993397a8e2666292f430bfa1c54495514f69699afe2674355accd716e9a963a69924ba2b2b8b89acac59a56d52568ab265250d9f0d) (k 8 17 0xa10b38b926558954c57a5bb5c8b8c9a4c6467a760adac2a5ae67666c5c88b4466d2632272a8a62ab4bd193145655f4bd5168c14cf928d54bc66c5e1a54d2f4ec2f53586a869ea329dc5c98c45ae4944c6a3194348ba22d726286a4b2d5dccc849724d53315339a8699b5c832fc99906b75585bb5d4a1092aa98a66d75e9094c57e4ce32ab888266a9c455645b456213b4d52f6b94e5fa22ab648286b998a4e9daad0914d54d562ed098b8bf2ee5f0d315aa2045699a5ca13290ad5b89537af419b655046f5e909949339aaac5e9569f09aaddae55a643d8de14ed135d6e4c8d14f8d72e49f13ad155c442ac9799ab716f116ba94156954ce228aae224f1717d2f1f4b968a529297eb12524265e444b79d89896f35425172132f8697e4658a52b5566166d12fc4ed66b72ec4cd1155b25372b))))))
(br 145
(br 137
(br 101
(k 8 15 0xd62e4813e89bcacc721eaa8d0be3dafc9388d24cabac62e3153da9a6a15f3731c5093720489628a131e4aa55d935aaa3b050a1359263fa1a24e5ccd50d55eaa1454995352f2e55edf1722f270bf4eade206a65ccfc92aaa93cd67257c4d5114bdbc7f0ff579592b20ab321e3ac31025c8de2e4814c66a2342067ed1aa697415a2272af28c93162ad286bb8b83cc1566234c34461acf067d156f9f9024fe6e4fea625ca705fa2e6e3b98cc395850979544a0e0cbba2b16a9a2c459b4a2af2c5ade15a9da99dc465412c8da3151954a6b371428c98a818b8568751551a4ed8453952910208a67d1c4c5aca04a1048e4da926e8ba2c461ac9)
(br 97
(br 95 (k 7 13 0x27264e5cbbaaf6f356d3a4eab8f62a2abce51dcb89c9937721d57b7d2c5e952244833261a32f4b5bc7f6ad662cc576b064def2e55ede3b22e45e975b12e3b97aaea6a52e2e869aa4d4649aa5cc5eb60a5ce716adc5d573fa2cab95f5fcafb1f7b67d4f4bca29723fd5eb62b8571fedf2b) (k 8 17 0x12e9d4acc7354294ca3ea0b2506acad53aba5e93a4b3117a33d3d4ea2e0fe979589d48c644893a2569a8c78e9169d03ea2ca22a4bd33e6240a950621c5452595a776f0b34c656aaa735b10c45c772ce569d8b63d9fc31d17a5a76cf4b91721c1f56254943529dc52a0c5b92b17b172a53a6b46ae42f50625d225c8adade3facc45d4fad9175ecc7b7b5683958a9469770d0974891795852c8b8ba4e45ccf63a0c48c141d916ad8fe97598b309759cac8d868835da54c90874691757d3b5281de2e9dcac8b98ebb589aa5bd3d56d1912745ec25755b8ca7b3920aa094a9122e5b95f45c7b6ac1b0ac8ba2cae1324eadd1735cad66a129e25d274657a22c6b66d4b16f3b2776f9f91912e50907391aa40b248ca7abb8b8419fc6f10664942b716f4ea8a56d9753d7222c7f56d66979592b28484b261ac5))
(br 89 (br 103 (k 7 17 0x2b51d1aaa08a713cc716cbd28a63d05533546396f1d18e5b8ac3b1aa6ba584e6ca35914d5506b62e42f511228ae31e826ac5c54ea28495f3757c4dd4b514c7a097da9c9d76830d5359632c4c754cd55fd554e6968e8651bd7705) (br 106 (k 7 18 0xc7475174f41724fe3286a0440a6a4162559b08e22894b4e51d465452735b0b74debe8bcf6224c88bc653da08adadca9aba86ab7571773798a0c22cbb4a88b4e9264c849e62992755e66afc9e98a2233f8cc1498a322773f1335307b9ea969dc5d359c9835048ac6414bd0a831757e3286e5d3127298dbc57d6f5b29e56a1) (k 8 16 0x950e648afc792941467d255763463a2ee123459a4889522450b1d1d18f2533454cc788b154a284d1142a54cc14a0aa625c5ca84bf589325281fca7458762e499358631d4f6832969d87f1626b2b68b959229707345a7256e56bf8897b52c99233514ee3a23aaad149d0d120d55475169dcdc8e906c782adc8e95a4acad8b8add4d410451ad6e259262dc93a084e87686a44a5296b94e4bb3dc5c53866a9cf6498de18e6e29c7f24d6f1d4189120c96cac538fe5b9271d16e49c5d2e56c49953adc5c1fe563da971d5f83d97e4ea4454c9d3da0c9baa71d0a532aee0abd))) (br 73 (k 8 20 0x3497646b3ca1159b08a250b244ed5e52941355055444e9aa9bcfd7a1455ecfee24a8bda98516224092284a4a50b24d58688122c79284a08af2ed37a9b2505282a98f6bd2962e4748329d8ec517a6a888942c93561a8b9355750d2a6aba871722eaba1b514f4a9a2fdb21a8bf3c86aba9a953545578ba7bb72be2a688cf62f9f13f2649298b174d4bd435922bcea43458b131729d2245cb1254bd56dec2458a98a1a1cc42a757d4362e2ea4cb251d63eac62a6222ac916ed58692a4dd7710f3f63842b2505282b2922b12f62f8b12a5ea1a639ab4b45953116c70b1d156154cc745c5eb60e6bd111285930d21b173d89aa1ac902cb1d629ac14d55dafc9a91a4c8bb073a29029893a4ee6f1d5e8830d69dc74bb23a5daf6222eca707717d768eade0a20a88c74508bebb2b56216cb1a72ada9640a1a6b18f3b1062faed9ed1) (br 69 (k 7 14 0x17a528fa831ab050d643ab653a1ac92842be8eadd172944fd6e9ba2e2594abd41942b915295a2e638631927b539052f4febf08eade224891d82962d119252962ad1922f8de14ab71bd0618f051bcd55f8c5509052dcbd688a52c4a12fd5a35572bb) (br 65 (k 8 18 0x152408a93162e438eb11235350a73da824683d8bec518a5c97e56d6c3590f6f1fd438baf48b86b5ba643354e438de29d6e63a6f1d16e5fc1431ca96292a5094e27eb74dd175cb542f58ac90bd6292a56a94236b61ada24a94e2de96cf09967887245315e82b6a63562ebd254a91374657a5492b2b1926ac34414ad2856e6ab1d8a19e3ea34215352634167a649bc7410a99234a72bca95bc4431d375bc1413c59a298a98a8626495244769b9021328d29c7b2bc9186af5a23257e45c12a8d5694acf28572bb) (k 8 16 0x4d60a6495a14aa1324ee15ed53257e53aec0ee2ed7e6f518314fe5da8c335b94f2b0a717e64aed0e28cd510ebf25c773799e4b17a3f94e193179d85b9aa6f9594c2e50e2f462c14d537856c34a72e59e5b15f9ba2e2c4fe25a762d8b13552720a6a9933b1aa64cacb75399e6318a234a1435a25c85896e8693ad112e5b8af64b14079214914bc75175e88ea5d6e6a942b9519ac3444729d9e16e7f16ea795867cdd5f45e762dc4b14ecf358689728d1bc0ef1729c4b1bda252a1a5ca84c916243992bf5d9cc45d0d5192e2986aa1ab7af4a9152bb5f81ab1749d4654afc974a8952050d5081aabd2a5472b4fc39976bf4354e0b14b942591aa4396e58a4414e9721c772fd7a5bc746a94a50aed722ed1d26448a3a5daf42f24c97b455da3aa9c15a27b)))))))
(br 134 (k 8 15 0xbb33cc935450b0ca1866b0ccfb884195933586679ab5bb195a28576b32864a9729286ae8e3a961b195a3559292aacb094288a2efe212b1b5576bf0b92acb3a2868966a32a2509a2bf2561251cad15ab366cdc29ad3a4ab9316969a9465f8326c6618bf4b18a2edd46a992792fec897216f519bafc8ca561217f4b55d534dc30d91286a28cc259a30cb2aa2bd5343176517ec32bd7a66c645699ac9a2cac4a51193927ac9592fe124d44fca51113f9b2238d28aaca12c9115ac99a444c9a2d1c3261288cad8649cc34259ecb) (br 146 (k 7 12 0x4acbf2acb31772c592cb17a588c5acae4282c965972a52562c4c95f9665c8c9204a50c994ac5415f59618aa3992cb2ceb2c3166589a262ab256596cd07d4a4b36199a0bf61ca4bd5c85cd7e2fe56c333450ae58a10559946629425fb34b968d8c2cd8a4ad434dda214667973af19e4895a64a565f4dd973b) (br 104 (k 6 9 0xada8641972b3139598ef371665b9625dafc143092bccd82b2c212b320caf28cbb5b96f21257de5433142e4d62fc5eb32ed7b2b) (k 8 18 0x21262b24a39725158a9eb0ccd1933b1095c89dd0c32eb7d8d09a5b0666e2ca599ac59584a8515874b2ed095ccacee2e55a14666b149e9727724c0bda2a7aa35ca0cab9b8b197656d6d2b4dccd13e4e57a4ac3ca44bb5882768a84cae9656d434ad7166a7ab9598952ecab2cc51cc7b2ea5aea82d8eb64f55b4acabbfa8658eeec30a15588361976b916e5e9435592659895d157d192d54a586cd0c550d7a5b895285562ad26164bd255864acad598d518ec95dc245d9334f545ad859d6f161725692a50aacc32eeff275f89e90e5fa0ac933ca29224aac44eafa19f206fecdb24cb99e9995f3951cada8f2ba2b0c2c58667ae44a586cd09f515474e586334c38294b4f5056790564c9c2a345535924dd4582c259719)))))
(br 137
(br 109
(br 140 (k 7 15 0x8f5153730ca2c5ca2a7e0b3a2c5d9999a72be88d4566e63d04648ea46cbc9ea929c8a12cd379d8514ee8230cc72dcbb2be2ed5053b14cb31cbf1aaaf2de7e25c511b47bb4912ad99e282b298745584d559c44b49666789dd167e4ff16bea5e149b4b0b4553d634cd3f5046299f5d9b91721ccf639ab1d) (br 100 (k 8 22 0x14b3510e4bc75171524bcbcb3b16a193a26e8acd51d4793545e1aaf26e9594f4de6a4ae2e97b1c96823d43afa94cf4553f2bf7322a95cdd559aab222b35a093f25ccf889695dc4d74ec7aef3b11ea298ecf106878e8bb15a4494acf22a52a64a29026a93b3b97a9c4492e4e8cf2658e275355482653b50ca99b8de8f292549f48ac355a9b08f469365493f5dc894e847abd4a4ec4555e86cd4a2c754e295156194312e44a750d56b2c4e88aa349d2249aab4bb2a51e4d51daa82b65f1586afc86897548da3d86d25d4e5d89b9519d90f1d45c97aa2aca2f0907321e77415292f4ad1d8ab140aa52cb53d27e4494a6aafb459793b9993ba09414353d4ed2b4de2e15a32b6a99a7a65a9499a8a9728a84cfe6aa1) (br 95 (k 8 17 0xc74dc2b4858689121cc34e8e647aaa96839d4d2f15e6e15398df52d34cd48689bcfcaad6caf8b247c566a8d26695a9e655710b318d335b94f5f97ad257d531d5839bb545c56e4dcc74c8a11669ba62999a8d25544ccbd1b413064fc9eaa69f95eb34d52b2de274c528cc6beb4823499b8952a9a1b2f4d6aa2a43156f68d554ba748d9692d0e75f262999bc444dd4fc183a8a29d234a95044e95a46cb6e24c5354ccb49134f43c746aa9256d3f9aa5656c4cd2b55eb74531d61a082c657b12a8d066697d6efa31d0db9850a7ed51d55944539476d211e629433f2cd691ce6f17) (k 8 17 0x2b49f9365b9a26598735136689872f15a68c7511065144798894a5253b2dd1727ecf8e8c7344b72ce6a2bcd13351a3146294e56cec29d8e689965b98659cd429d8e5796e689865986129f5362c743a8651d53a264a929d8a4a91b119688b8af67c7423d439d88d2745796e61a94b28e6bca9ec58ecb46292a468a2ced1733e6f11b48c54d4598ea6596e628694266b2d25e9aa2ea5566be152539666292b2d14559234994d6aa9709db3d5b55d3fa2aa64e89792fa7aaf451865b9675314b610b6458e6c70a526d8a45d9a638c72dcd167cdd2f4127e98aa69d8bb9a84dc8d356d2b1863c5f269fcac45c9ba2afa9bcccb4a7e4fc896a93a5149945d8e5a66f2f13332d4a4b96632d4f9fcd49a93243a764ed4b31a0853d3d97d05314d6aa09b408da9bceca998f410cb528a5514cb4b9669fcd65aa1))))
(br 130
(br 104
(k 8 18 0x11d13f56e8b1723a5da2b2f22a10293176af1ae99245662054753048acc978ba767308ea4d2f5992f8aa7f371ae5da4e53e6a969334f5352457f24e97b5d1d093d6d1223a2abb25e8e9763b1768e9246b92245a768e97657a289128a8aaecd7474e622d4b26c9e91da493b2ed8559e32b0c549da5c459373f9b84c91abca2b1d2ed8eb7032aa57614659aed7a4d41372f4f5274d6e2bfac74554c5d95c73176b59373748839a44bd8eb3c1cc9b5988d67a2a4954127e67d463ab1)
(br 101 (k 8 20 0x24ccf30c2949527479679622c67635d2761acc8e849ab29d6b88527a4ddaf831ae5dd5f3388d9bdbc1871158461c2a4c93dc53318a7515355d435053b49d3340a7a116518ef776144b24e6ea2aec44a4ac2c754a27a9298a50a9452aa48127a92da5920c99e942a5588af2749712a8c962bb232c924b1d67c5c5255530cd74a8e21677745543350616a6a7a3a93a6ea525d1549815c69235ae338ea0d265234a15da3aa525e2ec7) (br 107 (k 8 16 0x935091245d2b372929a96192a04928a10ae8eace2e438508fb3d4965ec733411149cf422c5b49dcca363b14315611032552a2a116a985b57c979da96226cb3f14f5b455260bfa98ef4909d8ba5f192a72559af4aa97a8c8285419e9255fac24f632b30953da8c255193d8da5992ebd2953a2965dcd452976bd4789eaaa9508b5ce5e93a964f6765da84bbac21470a9ec945091a5d97b1963b0c14aa72f535498af2f45198ea58b84ea946d04c90a4792ea14454ac761b24a2aceb08a19b8408e76123250ab7454de2e1274894240d84409168ca7745297379f840976a19a89b9024e97689195253157ab7) (br 95 (k 7 14 0xc3063d45659f8c9476d28aa4c49a9c7f06acbd5f4990e22c22526c98b8bbaae64a2e8b619455bd6c12293598c3bb94e2ceb61175ba2d136b23a6497a2cce616eb323b176a95b479ec618318dec31ec993553724c4bd779fa6ab75989d23d375489363a6c549121ed6607324566b13262ebb) (br 83 (k 5 9 0x1ab3f2752f25d37176bd31c9792e5b99e33d22296358f6cf2ab5f418244ca41adccf8e976b3) (br 70 (k 0 0 0x0) (br 80 (k 7 12 0x8117626d4a6ab1ca922e3d8a5165265b86a96c6f25d4b618cd29452cfc9be849fa5e93d6c4ba6f152585b9268bb1c4d509aaada92a32c33a8c34184eb0cb7489614f5190b14bd3b4554a6f14a992764c9ec52a4d76b3) (br 77 (k 7 13 0x9d1aac34dc5b8c645483499aac7127aaac69c9762c2a2add7754cc72a65dc9e9623acf4bd3b2c44cd229ca3ab79b85494a58b3c49a6f2f4ecc32d8b712d2f1dd371865ba6e6747467a76bb378b71bc812c52eb3) (k 8 16 0x9f88ca449d51af4106a35ea949b9aab7048a3a9d0cb533557ac317a5b95e6d14abb15e295768127eb489fcdcd5518a55d8d561aa45489352976c708eb0b8b42448932bba8a822ed3b4e6c22c47120c5894a91162bb9e88f274489522751281112a0a7a511227d17a710fab19282763a2829d35672c307b4eb3c4ea24bb0c7a0a22cd16e3d91e499024e9761069d23d8691272224712063a23c8924c9d25c7148976bd1370d5223a83e86b392ecde2086f389392452eb18c8a7a44730f649b52223171ed1dc292731e7a1ec83a7a944e8fa39b542d6bda2d4b4ee6e639aab723253d974f6a6b79aac362acc5298e4b95e274d56187b26e8b0de3a96c791624097a971aa5899e6714a6793961a0c3d96225d861ec6567a45661263d845d2f33d02a51cc9132acd7695)))))))))
(br 136
(br 100 (k 7 13 0x2fd17117c2a2422d5e549466189330c25d268b2ed7e4d8bf25d4e67c348ba5645ccf86912cb09b98ed79f936538bdad99e45d2b65c646aa6e276afa5f3f4dc9fd4d5225c9da9452a7ea98b93f26f655a4b6cb456d53458695b1b46b95e274714348f48cfc86aee4ca246b94ea52ed7ac5) (br 95 (k 8 17 0x12a449224e9d48d21c7b13359abe3d92643ac41eeb64ea7e176952249d59891166bb32d6249c5c5990e4b8f68ba642ccf6ad9162a35356c489aeada2d4b4990e296b34fcd7266adcae2ebd126cba665dd17048abe8ba122f99a9310c96b3a59392975535eb64fc59efd832728caeeaba9e97a2f5b29c9fab64beac56e72aaa3b4b26e97a2ed5b077b4585caa75b6ac3f9ab83306574cc3d8bea795827491b8932b34d50d34536b716e6ba2e24e6baf4adc5ca9434f622cbd2a50d288d7477261ed6b45c514670a2aa7b19cd7bb90db48bd4ad3543495c5d2e35d3d23a8ba56c528a274bd255176ac64aaa9648c35664d4d710d2f5263fab6b7d4d6b267274be62c3) (br 140 (k 8 19 0x6197a689ae851d46792661a5495a3ad51665162e19a3eacc9b344b95b8b324d6223a4893685254c532d861d59e30dae970598c74da5d6e438b32ed7a13665a5d9e18a976192b474b96a91c24d174b86393668972975b895a8a638d742a5d86679aa510bb8b90e97897498975151731d866792b6a96c598a2cfd268ba5e2744ad5b598915c9a23d91d459269726d6e0b923d455867e8b961958d763a5d864743ca459e1732b475aa6513a5c8ce3a92a4892b4d9a2659ae30c6722c5b92661acc9b0b35b8e6458f64393649986c50c59ca56d132cd74b9bc25ca7256458b9204f6a324cbb5b81cc7d5995b4fd731724daa1aab324c975a6d64d93f4acc712b59c5c9526c5992eada2eb2ae4d75ad862b6a5ad6b32ec5dc5cc726ca717a4ab459e8304b92ac32ed722dd5b2ecbd689968d) (k 8 18 0x21aa92ecb7186bd04993689a2a6a368f62557a58b445889ab269d5dd865d912b909561912cb11d0fabb5c85cb0daea51166789cb3d3665a764fe562ccc3136599cc618b28b32ca30c3628cf2c5a298a6b1d1d4459535bd57ada0c54d6e8b9962cc62d5d314fd872b9689fb0d2f4ddae314955853118a8eadca533cb1b48b745c9da572d22c8ea4cd70b74191e4994e6ba94b132ccfaf88724c4a9ae6598ac308b24e6e4d8959373762adc65b3cb1aa8b5aa71d4ac33d554189b2ccb133ccb3a8d154d3f4d63a95cb6961025e94a61b14a71379596267a3ad132c61b5e8297))))
(br 139 (br 100 (k 8 18 0x65d24d76150d1425193a6ba1a5ba0410a9360c0bf8349e24629866b21a51bd8bf35c5b20c49a2d3d1acc31876fa596f2b5339d85fd153d5850d05f6f225973f06b20d6f27a4f6968b4ec62b0a42a6acb9f9b46295a24d7e51863adc4b204628c75fa4c86aed135b14b30d2b10d21526ada2d7e093adb0d7728d8a27f6f09154a4d331529f8da40e0c56cd451e142a5261b481c18a9b7da596972a2a09062c4fa32d1226e47b2d4228ca107345b2d5a504bb15b9da2ca962a941627d1c4ad225191b48143596cf) (br 95 (k 7 15 0xa5cfc1ec4992e96b309d296c5ac248cfc974986f3fa2c3d8b35689d2cdaf5b13556d672b0759a8914c93f5e85b1ecb36b85cd6e565a5192e63ac316628b3524d86b11694983f926b325d1609da5b16a2a1a934ce7e16145a75531ccb9ad91d1ccb9434f62cc39927a99735b0b126567832b6c9cce56b717616ed585e57cae99cac95a1a750833fa6739474bb599411c4a1244bb4494b60d3356e7ed5) (br 80 (k 7 15 0x6ba14bb3143a8f73516112b5999662a0682c307b5197627e36d058644a3424cb3a097661a64598814d495a7a62966a297323d9b25d8f4161a6ea507d295665c8f649976256b3167192e4bb61ac426ea0a969daccc1adf3f9c8cbb069eade3da661cd335b8a495e66d0519adacc59b0d0d959222958ad5) (br 140 (k 8 19 0xcf2f299b0a9fad25d85693a5ca0c7967c7456972344ad2e56e8d05a4cf8eacc8f4e9524a9ae5158a152812dd722e51ac31722125da8c41a82bea74ad16e912549595a5dd6d661024a95a47922b324d12083246ca34712618918eacf0a1aeb32b6ee20cd72b5392969dc767e1e4ad2e59e31491254d123ab95fcad0b759986b5cad2e2ecd72e51abd1962dc7b22cc324d2e1d4a09a26595b253cac4a09128e92a0a1a053f5ca8c8919150d72a92829d16b40a82954191a2829fa0d8ad5) (k 8 20 0x6147f4cd7720c35cfc4cd669fadc8d16e8b18a68a4ca51723892a68ac4cb068c7596cf15a5297212ad10bbc18f6b96797a19667c34b96188121c8d2647b22c62a4ca52c4cf18a4a8c53aa3ac311d61b2d2e0b34baf4a52c4c32d8b72b4b932c8ea8222c59a4d7a972945c862cac754752ec31723a92eb18d12e4b38eb3cca19657972cf0ad1d51d4ac7b22c935ea5ca519e59ac4689ae5c83eacc7b22d2eb73785e94a58a8c8b2ccb716658996315872b58c689665899e61c74d73c8bd2b4b91665b8c63d90e4c926972941f4af6897259b3c8e92a6291ac341cb4d5))))) (br 142 (k 8 17 0x31c525319dcdd2628d0e971452f335968d12ed721a32d65966cf19e25c4eda259b3e5b2f1a25c8cf4bac4276cf68972344a909d4b56625ab951af52eb70b71ec874b82eda32d2cd9e830cfa89625458a2f4c798b0cd5149498b94689ba8ab32f33f4c56e1729bacd3f2ab312365e0912c68a0fa42a5c9d2c572b3292a9172bd172bccc44ed6698b1d8631c9b98e5999693093175a259df42ce8a2cd8e4e972b7678b1314b8a05415245b99e4da0ca7106b96ac6426e58cbd662c58e438f608acbd5f5ad1622565a5a4d7a0689229329d1654533a5a56bd5b852d3f26d2bab89d3556e6bacc4d54f4fe9695ad6bd1314e972a961afc494ada09622a4b1504a9d46569a84553f49b14bb15162a9ca8ab48aafd7a49461c64ad2fd8ec9) (k 8 21 0x2ec794e65ad10a5569624897661ae4b312e46a8319136c908b33448a7295b0cb75f8bf508a19b9926789597616212b3aa6aa12f5673956448ab2891762ed8e5ea569a9359ecc6aa244245323aaed2b9bafc454895fa341a1adce67ea497613fb8d253195c6410e295323aa84b19c9772d22a368c74494ac997861acc61cc4b729c4ad425da5a64844a628ab1c45a56bd5f828ce4bb4b4959559ca85672f33e820b71ee563a922a12344ad42c532676d5))))))
(br 109
(br 95 (k 7 12 0x4f5252ce59a1a8ca823566f3326659cac958a0a335bb19415cd61466662a6960aab9ccd4bbb8a2a76dac3266a0ad24cd86a5d645654d9b86aabcc395a971d21aa2859e82a59675b4366a9ea328e95b58c891328eace5709) (k 8 16 0x4ac6512b6a98ecd1ab3b42414b690decda96bfd6c57d36564acad92d14479064d51d4ada313ba0a3b3319a57a128edcc51682506568eda59611d6796e6aa94444d5a0942beb34528ea889aa334e684a3b695994b256cd2bd09afaac428a12b4cb468ea4949da6641ace95967452865998b7d1676f31e3a30e2209723d868489ca559a429128eaccc56ac6452a2a448a54242bc892650da1ab51e2b5060a5d3a1a8acad8a4cd2b257411411154a46b133b09754946297454ed4a8ab0c95c2452d3350d19a29562af171d65b2417699adc9731d424a91e6296611ec9354b733cd12cd5e284d5344c5488d131452ace76142639415955a62a3c1d55a6898a5b9dc25d022e8ea529aa8c8a550acd9a2744ed2b50d33478ee1f4911cd06ad0d55592eb30914b8a564b163b37))
(br 149
(br 101 (k 7 19 0x464a895b849112eaa5cd4b1474a4d365a4953d26a28b836ad475bc8d56d4a2b73b5152e254cd4f5291d4b159a849ea234d3168228c3c91ab144458a9b478c89ad6d4d4457e8ab0c528a5b4912a68494ee458ea41b14a8ab4534ee45902ada2484a5d46146a522497a593b49d093c91d49d095f8929424ed5aa5465622c5294462ac9) (br 97 (k 8 16 0x11125e6696f1906ba5a7b2d28e889092227bad945474889ee9a445662ccb1d361abf2a2849664ba5a28c9520c772dca4abe41d6c285afa59464bace97d342ac972847d5892a142b15b94d4ee22b38c94d1b52556d7eb91472dd118c9194b840d04bf4a4c9929192848ca5f0a4b52536841c648c9e4bf59b1496902888a0a842b74b9a8722e90288850d6e82ab1421325ed6c571ad568896ebf464f62fd354452d5044e97a5597e88c6425502a159b5c12a97a8492942c911e519412232d4a94b4bd72ab6ba9421a9cac258afebf15) (br 89 (k 8 20 0x95409e44b0af5192a6f1220fa5ca748922c91334ad3cadd1106f6898a8684be3b8b4ed6e971350f684adc2b46d6b9bd7a42622bf2125ca84475092444cdae8ea12b75f9429921a0f241adc75205118c9429f0cd2552f408952fd2db58d125f0d9a84583635a66d74ec4cdaf1d4245ea7ab909a9e4674895a54916cd5b82f59a4897293c345e93ad188aac01b10eb619ab7b7a66ab6ba94928ea09527d118cae556095216329da5ab94b9424257eb111d57a126696e8883c8a23294241b66812ac25cab58a965d23a5ae8a51529d995e939bc259065de3c4eede2872e4ef06ada66b7445722fc9cc652723296ac3098691916144632b96294ad5) (k 8 18 0x284bf32427a4ab5cd12e4e615ebf1fc8fa9a8650d73434a49425c92ad726e4aa8a9ab469aab032512d71133354c5355d6c17aa1b5d5615aab64c5423d432dda23455a86a5c0c64a91eab6b8e6a517e17f0d115998e6d108c97ebd454e631b5d567b14d5592a4b94256888993274261a6294d0f75b25d1568a0c5c95b5f915115a1aa7472dc326c65baa75b6b85fb153b05ea7aab398c6a1a325097ed75da2c35d564c9aa588ab176c9474d54490d35c44b446baee9a137689ae64aae2a08b2a5924aaacc55292ea3))))
(br 153 (k 8 17 0x2f4bf2962fccd254d117a8eae5114f5565dacca132c52a2a54902c917e6b9635c49bc752735c9389fb352f4f572336b9618cd4bd3d30daeab09ca3ab95596b5f9ec544c38e91d9ca8a938b7504bd6bd2c5cd519c95a59e3ab18bd6bcec4ec42aeeb0963634895b5b5984767e3d91d35d66c32c55b27e4bb2461a4e1655e5cb3d962ccc3196cf35d771917e64a5aa5ab64654b455ae5acb1a866bc646695e156cd2a6bf2ddaf3718657cb55b17e969ec2f5196b95a9cd2d6635cc349d7652c9fc652d3248c98693b3d970d) (br 157 (k 8 14 0x314b30b9acf6f9ca8e8e8a556d3d5894149ca92051d649374b4c967856d570511da1966cf2128e8a357b26320b367c64a123a92c15a2cb1465598eada2a5793d598a52cc9f928ad2ac812a4a19b51514a8ac95928c92514950ec2448a996651cdcab50e7aa50ab5252659a8646af5192a6499461ad25408a38cadd76d7050d72b3a7aadc656628eaddcc82992a3d8467acaa3ab71924b3d65855a5a64d849fa8f4b2973d27e2ad3d59c65aec3) (br 101 (br 169 (k 6 14 0xb34f55b20a9ea8eadb251115110341164b1648b14f59e2e69e97f4118481284b1828a149c55d84b10cb95c932faacc15ae8ea8ec308ee1569574a952a7e4bb2493b3e972520ad11156499f0d) (k 8 21 0x14b3153d1462953fc19612b686c94448286195a54956a5648cf19ec32cece0d7948b15468ac9151a5962a0b3d05a189fc74cd514d7172669af4b9b8c933c9eb0c67942284b14f59282d0f1628a1945f14b4b455ae8e95240b2464ac4b7ac30520acfc185593f6497e324bf58d2d372d305bd8a598f272e4cd1652b5569b972a8c76e72520ad110933526475096188eb0d051751159859b0ca6b25ae9b89304aa0566475094bb0d47186a3ac452d3d2e2aee0e7e27a915069ac90af939865c9052c63acfa18b3534c33242e63acf21233d053264e6b909585874bb9c641acb6d1c9cafe968ca5a2866d25d156499f0d29650d92888a1c1450e7e52e9ac90b9a1b3e3286dac15a5d9934b93a5a0acb0e9682d1cbb24ec992925689439b89e8ef4b4b461c14c94ddae28f4b4b455b5c4ba2ac933e1b5b)) (k 7 12 0x4e48ea5cb9a0a4557e56c972ee32c52b64085fa4d5b2ac818cacc0ab5992e67ab65da05478cae454592828772ce824557e042a2d2640accab1fd472ee32d72c25da7a2ce3266c4892e9cd2d1951d7e12e8aafd930d))))))))))))),
(br 135 (k 8 19 0x42ae4af3245f9965c94a19e559164f8aea4d3357ae45791e4fb4c4b8935c87358ea655afc23d0a4595e54b2457b2e4a15b61cabc28624aabb25a6ab4065a9956bf262a694ab9156c932d5a12e67b16659729bab50a0ab5f8a964ab52b3526a69a7461a6a2bd4d56899cbd0a2e4ad1315c92e9b9562fc97a998697cd62226e4bd1e9b30c2149722d1eab133568f6af0a94790ab90ad23d724b90a52cab2a497a9afe4abd0ad214cb2e4da1394465a97a4aab26c9f284c313abd4b84b922ad13a22697aad254bb2d4a12d36aad7ec5025d2f21d564e91e57d355a4b4c58884c5134bc854baac771fcaf6585355ecbaa85698b61117b198699cdc4b9862b4a967d4e4acd0af29a99a2698a5aad262a6ab6a9a3e5e25c4b8b956a14bd31455ee6968c6999872f29717929134cc5c947998c6899872f25ea6a633b45d970d) (br 153 (k 7 18 0x428f644d5a65a9cd31cc2e60a9ca4a5e8cb2b59a18152d9656c348d254a5494559675268a2b61acd15a55af45694eb9978a93356f111a29732f9fabc5793f3751c4b4bd3157f14e222e4ab5164a20ab9ab99622291a4a85a2686ab485234434ab568e25350d25d0abd097868970dc6740956214e6c59785c90255c954515b2d0e655b150515a46b2e3ebf) (k 8 18 0x2a71f33d170bd226ad9696f8ba6e10d4dc8f44e5aad2ad9e9702968ab793a978ba6f6308f4dd5a9e9192ab1f0ada2a6eaec5c9bc959a9a86591e92933174de0a21a85a22a1986918b9c351130d23ab861a5ca7a5cbc48d7a56afc61852ab59f3716b2955a52d31598b3416de4958691c7e5aaf19e1318f8b98ba32ad4f64a0bd92a0b1f09da6b3753d4756a0acf96b4c528a5b7a969c8b3294b92b535494c58ba8c8f91f26e92c5d9a9a84ca4abf8291f4bc9f2fd8a4650b48c246af2ad5a156ad22d9a82b3c4d62292844d2ea390e8f2e4ab5688ca46ad469452b4ab6292582afc56a4a2bd971f96cfc17a974fc4e92a66a4a3354a2cc531cd432b65392a55a8d7aaf9793f27d2f24aa2abcd38f85790aa53359f09)))
  ⟩

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1.H4 := by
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
  rcases hFmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  ·
    refine use ([(108,true),(129,false),(110,false),(127,false)] ++ [(115,false),(117,false),(118,true),(116,true)]) hs closedAll.1 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [hp1, hp2, h110, h127]
    · exact hFq q hq
  ·
    refine use ([(108,true),(129,false),(110,false),(127,false)] ++ [(115,false),(117,false),(118,true),(116,false),(112,true)]) hs closedAll.2.1 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [hp1, hp2, h110, h127]
    · exact hFq q hq
  ·
    refine use ([(108,true),(129,false),(110,false),(127,false)] ++ [(115,false),(117,false),(118,true),(116,false),(112,false),(114,true)]) hs closedAll.2.2.1 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [hp1, hp2, h110, h127]
    · exact hFq q hq
  ·
    refine use ([(108,true),(129,false),(110,false),(127,false)] ++ [(115,false),(117,false),(118,true),(116,false),(112,false),(114,false),(111,true)]) hs closedAll.2.2.2.1 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [hp1, hp2, h110, h127]
    · exact hFq q hq
  ·
    refine use ([(108,true),(129,false),(110,false),(127,false)] ++ [(115,false),(117,false),(118,false),(116,true),(114,true)]) hs closedAll.2.2.2.2.1 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [hp1, hp2, h110, h127]
    · exact hFq q hq
  ·
    refine use ([(108,true),(129,false),(110,false),(127,false)] ++ [(115,false),(117,false),(118,false),(116,true),(114,false),(109,false),(135,false)]) hs closedAll.2.2.2.2.2.1 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [hp1, hp2, h110, h127]
    · exact hFq q hq
  ·
    refine use ([(108,true),(129,false),(110,false),(127,false)] ++ [(115,false),(117,false),(118,false),(116,false),(114,false),(113,false),(111,true)]) hs closedAll.2.2.2.2.2.2.1 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [hp1, hp2, h110, h127]
    · exact hFq q hq
  ·
    refine use ([(108,true),(129,false),(110,false),(127,false)] ++ [(115,false),(117,false),(118,false),(116,false),(114,false),(113,false),(111,false),(112,true),(109,true)]) hs closedAll.2.2.2.2.2.2.2 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [hp1, hp2, h110, h127]
    · exact hFq q hq

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1.H4 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4.result
