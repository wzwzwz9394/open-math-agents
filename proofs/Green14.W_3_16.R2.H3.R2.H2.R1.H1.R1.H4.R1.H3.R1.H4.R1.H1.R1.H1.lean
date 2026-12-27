import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1
import Mathlib

/- Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H4.R1.H3.R1.H4.R1.H1.R1.H1` (p = 108).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1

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
    ClosedState 109 238 (0x81000000000000000000000000000, 0x280004000000000000000000000000000) ∧
    ClosedState 109 238 (0x103000000000000000000000000000, 0x2806c4000000000000000000000000000) ∧
    ClosedState 109 238 (0x21000000000000000000000000000, 0x2807c4000000000000000000000000000) ∧
    ClosedState 109 238 (0x4000011000000000000000000000000000, 0x2807ee000000000000000000000000000) ∧
    ClosedState 109 238 (0x1000000000000000000000000000, 0x2807fc000000000000000000000000000) :=
  ⟨
(k 0 0 0x0),
(br 139 (k 6 11 0x44d0926659a7e44e728d8488e69718265abcc7a5aac18b3346e3aa7a622871d4cd394ba273714298a9e4561289c8c31cc12de3a23ea7a9cc72dd72314b784827572a714f1f2dd5ed3) (br 131 (k 7 16 0x17a62c8cd30bb31626236621824bd14a1554754148d0a769a463c91ac58e9372831d18e5dd3d3b4c4b0a6d7a2f6132d14d4f646425a62aa9ec8d7a11b1d264aaaf65b211414ae0a9ea433911f4594e4c93d8488fced3d1332b4e60a978c75865b15) (br 103 (k 6 12 0x23a908992be6a4a8ea34d11a2cb426e53b4e3a46c6c14e4cab5a71511b91942a508dcb5374691348d374baf453d135146257b549a71d8d84dcfaa094f1351457aa66597a60c765a2275d29e2b05) (k 8 20 0x9b9aa609963fcfcbb28296c6c8e936d325a29e774fc52a3e664fe264b54148d3711d2865aa308adbd6191a6e47545969454de0a5093751ccc52a0a50aec5693a48b4e3eb714a50626971a648d372aca117a5c942a31fc2e55650aec96c6c8e9234c5721e4894db4e3e4ba9c8d93f05f29d5fb7a8a6accc5c9831b828c132e5a11a454fa4a95ab92745693ab769abd4b2668d94724b4109d494ab46d7a609972d57cbca1941416562e6468da26055cfb778e869ddd728495f2b09796942919414ae0b1318a8a9aacb9f896a471330ea588eccd3946da68f32c8da2747a7831443b4d43998a7908a98dc7482a422b53569942b927e05fa7cfcc14c65a9ca37139b9151f49114124557092bca12e65ec7)))),
(br 111
(br 131
(k 8 16 0x12721a294d58f8b112a43962c335461b2cd14b84f542c3344c72ecbd4191d11da3a1c9342d3b46cb42950647d83166c19a2974a8ca17a952ccde32cbb31cb3a5852b0cbb2ccc79e84ab0d6215e599866a97b594f459d2cb13c85e962af424a54751a306b126698a76a2a4e6a9665d98f3d10f4b50c8c4a52e5097a2553d91cdc17a4d996639773b037a7caf5e98e5db5c1c4b19da66c3928af1af0b0d720cbb9ea522c64ac38f8d12c29ed146ad6427d974f1392ee7abc8a14e6aa2c64ac3145508a1566f244a4aa59181c49758c95710b329cd7276af5e9623a8468f2b13eb463b05)
(br 133
(br 95 (k 8 14 0x51c22c67a7a7eb1ddc771629756486a9292a56524b14954b5052348c9c12b2baa8b747e922ae862aa9158495a6a93a5b111861a2f44eade4ad704acac4d52b1faa86d2569225b11123aaa444455261196a1868c8a444aac54192b0c4ad114d52d47eaa4d5295692b4b53549e9215ab16056192c24b6a92658fa0e2ad997753a8a932c8306a3a946ad15a32af6aa075244ca86a748917a5bab4b12527d92857ab66a274a494738a85ab31) (k 8 14 0x12f52c6197a444509274ab0cad34428ea6b389e9fadc5eac696ab2563549a2bcc3a48e24a99629461ac452af4b732d5628c21d866896e65aad0612a43b0c1d586b115acb2dd2e32cbd3442dcd16ba4f0d46cb4ac898af4cba298e1973152858b2cb7354c7848a2aee84a544aae3592accb2c443531a5b3ea16193153e4f230d19aa5a9486597a63cec689230917a6898ed712258a82c3928284911954a3eaaa54a4ac32aa92ac46b94a44af458b468705))
(br 147 (k 6 12 0x496c69fa1589a991d44676ab125a9a52a6a6aa3a3b2d08eaac5b26ea69dcdc98a6e5149513d57a5a84aec42b2a3aa6a4aab44aafec592fada9747869314de2214f57a86bb8aa3b23) (br 149 (k 7 18 0xd72dd2f09aa8ec3aa837a22d74d56755830d06a4d556e1af5547509b4afc30e3ac196ea3a6aa6cb44e54b21662529863453d9d92f4f4a88f257cc45fa7a98b0e1a2ccbb1454a5315092e46ac42c4c32acadab8c34968e494c35b84c96e55d55259bafc24a50a635747d3f61d86a396e51f1625892ade9f4b848a2abcc34ee2a28b25296d14c63b23) (br 151 (k 7 13 0xaaa4b6350d4b829634b4bf86a22d72da2b6921569aa0b37525a22ad372fe4b1d0d761d6731e0a2f4a131e6f3b05ba22aba584e63aab9b9433126e9293d4dd252d65b976add3d5e4351f29662262a7176294af55a0b250af55cde3b23) (br 153 (k 7 12 0x11d4ec2ed555652561a3a9dc14a78b730e3a86cb415aab52cd132e3a52daf37276a29454ecbbb0d3f9e9455666e30d394ee3e4f5378894753d4b869394351f988d115f53d47aca73250b729d57311052955665cde3b23) (br 155 (k 7 14 0x5bb5cbd9126596b66c476d6cddec349569b52d6e75c6b95eb7c1d8c6ba3b430579665b9ab091225295e4dc745e96e2fc95295054488ed755d4d470ad1631d659ae599aa11d7b3b0a13460a88a4a554952fcad0d145d1e1213faa95aa3c26b213ecb56e9e20aacd55472b4919d8b117f2515d5153f82b463a2c258a83252b54a2fd1d566622a288d15594ee7b23) (br 145 (k 8 18 0x2ec4156e53aaf6b56c88a3ecb20a4548aa55479e8aab03055854213255cf622254972fc55d661ac30fa359662f926a7a7e57cc74fd47618b09a2af4fe2a2bca3cf55f55d352aaa3cfc9ea461a57d3f31d574568692d1455a7a8f89ec158688cec20a9558686598b14f4fa44a3e13e419769ca8f3d10551e7b3b47d4256a22a514e658753555e6194a2ec9ed1ca3976c38688332e3f3112d2b6a0a5a9ad0eaa28296a3f55568a58bba2aa266d559ad0da22fead1a22c4adc0ac35517ea7aec2fefea9d1e4a0cb30d0e2ed2c659aa639e45d99695142bf8685da8f4b5d456afe63090cb29d622869f943a7a8e7111a4b95e55b2ca720da213bc8a445fa8a55ac482b464a1e57512ea89974b19653afca5a0ca8d3c5fd1e631d) (k 8 15 0xb5add4750c9284dadd8759d5706f5f9765bb5d56052c44cb55cc53d4389d2a4b12dc4e5aeb390eab156976190d157535092532cb7a3d2c618c353d5e2dc6bb0c929ab47848a514a9aadc9a94ac1aacc38ecb427e3466b7b1a25e91c896b92e8e8bd28f0953caf4749ea6b77438d70a59e94d96865a957d1be522ae6aa10d72ee7a968d72ee6a95122c09632561828f635b5ae4a612a1224d149450a4ac328f775bc145ec9eb392e6b852942bb2bcb318eb1354bd1765e9662c497659bc23ace4b996ab0d72ed4292b0e0b3b)))))))))
(br 112
(br 109
(k 0 0 0x0)
(br 139 (br 141 (k 8 19 0x6983f1451649d467b25a82a4a58a4cc31672fd3715ce6c58b58fd73b18bba7854afc225aa5090abb2588124d869f272489522a4b530cc54f97c0fc96a3902d5926671762ecbc8b690b16a793d3f1492654649c9d7e6f091938e65492d9c9760e625af439afcc5146bb1025d926c34f9dc9c952489764950d568c530d3e7f1aa272a1c950d5684b176a52053e87186494a1414b55d843987255144692b0d11b055fa3c378fe4f91f07) (br 147 (k 7 13 0x2ec9eab290cfc569ab4f0a1cf5594867e177253546ace4de2ed3997a9c92ac24b6724f5aa2ee5e7f0bb2c4bd30d4e870a3609865d856ac2a1a5ebd24a5ead45aaec4ea72c313f63e7a52a5ed553a3c27ead9296a4952f5e89ed1da1205236a8b52f68a2b5432fa328f2acc952f868ad49450a625a95b394be5abf18a16254af4c50a360a7e33ab64a15b254be5a292a2ab3254be1ad7) (k 8 16 0x59b4cc130cbb176c50bf50546ba85aab55d5d85f9aa7d698d50f4519ec94ab87d5253d699770517a6097e2d6bfa72d523ca330447ec7255da5e17e8758d4f30c2ecb52955a17f1f10daa972de9797ea3ab82c92ec68ded521ac169cb4388d53167a4e9254bcc196d1458c715f962a08c54967a2bac6c953d8289ea9282ce498b12a08b5a4c946195d27b392ed7e3c8b58293b51b5427cbbc59ae9dcbe5b3f04f976b557421cb15dab49f9ae5f56b5daf4d39286291abb34cbd9e82ed5a5ac952f9685db160b21))) (br 131 (k 8 16 0x79504fa32b04908d328c539ae5793f3309fa3a471b1ae97c9e4abd2741aca349865588a921490d2d3f28d2746d7aad28e2427d576724f8bd328954855ab5051d1d7d0a9579af235e8ad09357b5c9715aa758e4e48e128d893af5664bda62c66bc9c4fc6d870d0b342da66096a46d86d509cc6d21618d52856b0506751851e9e8facd2e1829728d5a21cfe25c7f46c4fe4a84a1a99a5e90a36a34f89f6181bd2f338eb3912f90a9684a668d8b551a7c9189cd0555144972d64a4961aad5782bc6f92ce5334bc9794661c8499c8c4994661c9daec5) (br 107 (k 7 13 0x24b2725aa4a954530c929256095abd31492946629626997a609291474d28a9acbc5690bbe8ca3cc964e2f4b128c9d4d4ad0cac126251982a4c965b0d0c52f64a96c843058aa6848d7e5d89f2655562ab4959283055a1e45162c954d86c24908a54b64a429252c4bb4354705) (br 83 (k 7 15 0x4a93a21cab48d2f5e8ad6a891599a621cab1e4a35d92561c9c21e5e0ab9da8e61cac4c91a9115e4cab4bb93afc2ee460ab609a61bcab2457f3b2ec4fd274748cc3938c357a6f09484424a343428d2b215fa6f05) (br 95 (k 8 15 0x12148c292b0a1caf53ece98aaf1b1575be36a5aef0d2730b21224709485054e4a7c6ece4850946eae4852d4c52948c91c3490c2d2f3f0b78ce9f292b3ab6871534f8d91b9ca16424499a73b30d0548d0b4bd3905731e3ba7f16919871b9fd1c96a7e6a84fd5a579772531427d2e5db56122ed2d27e5db552f8284d52d60ecf2f5ad570734f896e1c6755d8343d1c4b6ceaba4aa3b0e371f12b4995661a9a9a9252865a4b4c39e88495a98b556515b354b427e59a4c87a3abf258d92d46e3e9092929a9592228eb34ac635697b251229cd145095a98cb6164acbb11b958ea488652355a9512d958953a8654b55a5e5222ad772528eb18d5315875dd261b27) (k 7 13 0x4248da5e9fa667721d0b1395d89e1258daf69caecce9f88f45d1c2ef2f4391b42539af821e3682cbece304ad21a8d856cb53985cbeae4bc5693287a784165f6715661927579fabc82861c6d3313282abe3f3707b2b50b4fa0a970bd4be4a94a5a28ac125b254be1a91a428f8c1496122d4c525aa2c8c96cbe3727)))))))
(br 143
(br 150
(br 142
(k 8 18 0x14a3aa2a914e54d105618ea8b93a9a98245517276722d69aa1061a74c92f60a9a9c4ba8a52d497a869c939536e3154250750935208a22e2c2c5c65afb090b732b6b155d52245c83c25754d5624bd852ad17608b565535a8ab4116a796b07568a1ab4c141d4d508ad0b13055b716461355286a68ad11aa5284b5134cb1c60e272a58b8b71e4a32ac51a949caf4b52732f8a85ad24712f2acdd42f2b757d1aa8d360a5266ad1272a68baa94b5554b58c6cd90ec1a8f4b0cba597b57ade63c8e0f31)
(br 132
(br 106 (k 8 18 0x245a11048114b712164da424098215e5d97e911765fdc49391a8113646b0692950bfb8865977714a90223582710c64a8b22a693a5c8d10ec915e93afca9a7e99a87c129694ea4bae74e212c351228d28ef22deaa2dc8d9084da869390521a0ab4ac89529459194c1144609c72242cb790c9415ab72e24397696ba8af2ed275f8ad1954690cc449cbf0e3711852a234a19c55a5a9022acbf28cb32d481255830d) (k 8 14 0x651d4284c98399660861b06aa9527427722609a231297324ab52c954d24a609434954a3a8fa868c12dd4d46c541a39d5bb122deea274b134495a6852e445896f2114752b464a32492a9597051a23ea622aeb741c3a976cbba90732ca48e69a524a6c85910ea528fa32cc44f976d19288b9568322f2b1d4c960ad416a9f2ac55a9a31c9f83a36be27d5317b83a4b232ad36192ab21d292949f97663c8c91d4c4958e4857747a183d0912948726d465351a970a54958e6ba965793e738592514a5ac2cab9382acb16590641d43a4a6ea524248843a5c79175a258c94d09a2a0c54909a250ad56ead))
(br 152
(k 8 17 0x1471aa5a86898d9b35e8e51d27c1d2ca88b89af4b2ed8b32ebebdae6b7296a68b8d2d3daf95fa094b4853d1ee8f6b1216a96a5eb0ca8987331ab6553dbd96f55cc7afaa3230c90c7a99462acbd324d1938a357ab43257a7d1a2324ab56a764a20e8b1632bd5b25344c329a8daa8cb1d432cc318d2e52ca364c94ab2f54a0bd5b956af20f3f1925fc9c65a94c35a8af2945197e57c949f95ec36ac2ca0941af986193251862f4b757ad45e90ea0a9461b56171b0838b74f672418c727c55add0b65a6ead528a92dc7d274c315258a9451c2e4a4cc286c6cfa8c3fa7e5dafd2117699a168727a9097e85b0daa28cb127e99aa285b0d6b17)
(br 147
(k 8 18 0x526a6af8c89a3595268f251865ba8f390bfa398f43055b455a2bd6a136b52956e2b35758d371834b644d11595f692b9abab6ad29bd4c57eb25fa96a9d04566be5eb2347928b5494c32f69a21ac32b460c95ab0b17e639255b8d19a85b95ab5234c9166bdacebf24ac785c6c237414d54d58d2b5b91b15e63b045aadc86a7a5fb5586504c31a3253558953543a9c54929aa5a856d04d1434305a164a825ea9b2515eb53561629ab38d5acc2c7b5ccbb16b1b50d8707)
(br 107
(br 167 (k 6 10 0x5292aaaa4aad192bd16e4953560aa268c34a09a26092f5bc544595658d3f5bd7663c5caeadea592b4fd6f05) (br 182 (k 6 11 0x14145c82a168a9155d67aaaa1ab7147251712c55186aaa9e871645215064b0717a4961a508b78ab043792e0e64ba2c7d4961641d258b88b305174962aad) (br 197 (k 6 12 0x344568f6609925ba6a2f4839524a609465b95a9120a328ea8a95a929f49eb0ac8a92418d13064aa51511349586905454a1c8906455059e92fa48a5ad691d7c5797651adca942e4b59) (br 202 (k 6 13 0x216ad1ec5eb0490a7a82b249294660a944a553a4aaa3452192adc82cd44e53f9195614d46936ad1367b11a4da8c8bb06be4955524aa54156e12ead15a6896f0d416164166a416a359) (k 8 16 0x95494a6c5468a1a9ea4b0512f4f61a4f62a28e0bbd0c928cc14aa2a3057a4e8b492aaa8aa0a4120a86a2a5524aaaa2a829a5350c925d1712f0b928c8c957134551868b757d0d42eaa9a892b12ad186c117a5095ab74d62a2dc68dd4a35352582d6468d5ac88b792892d662a1fc8d544a98b84bab4b7859895d4acc960a4551741525ed9a32b45095aa1a5e9cd24c48c1b1c97a215a68c5456c1d0b2eb051a2a098325e3959494bd139496b31524b172b297c2c5064b05de925125aca5f1517655a571742cc4aea92c1766a5063b449d829828a8715c5213057a09751b4571304a15285f1c5371a32524a9ec855ba92aa8a90b21cc32ac6f146b7489894ad7b50d0b4d7524549ec15255292354cab2a457a66b75453542eb39f)))))
(br 167 (k 7 12 0x2dca9182c8db468cd44d492add8268aa30d16e97a1b1b25eb5aa646e8e51cd143657052a229ab7b5b06234a92de8e91c1c55d4741cc7a19170c9829c569a89072a6d522a8bb2d524156d21a50b547d142b55b9059ab0c25d3f4ce0e6396e152a8c1c9713f4754ca3c8c9497a82adcab57a6c234a94d55e2dc43a34a916ec3839474be363452551cc94ae0a57e2ea5) (br 182 (k 7 14 0x505aa658b8a94d5274715b98283d249cad66392b51e3683c3463976b59054569651d398dc953d22a1ab7161cab3046a982950732edaa589824e97a71153296e254ea289a48a3a2ed531c58ae2a8c1ca3a0ecb3061a415159e89ee45535a4c14864b63) (br 197 (k 6 13 0x1850cb2eccac2a846a97a712b24da168aa2e95057b551b41ccb488d24fcfa28ed52dcb5b2c82c1eb30d20a8aaa6a888396f9130491d7c86d46b33d1565b845eb2c1506be58d4785a872520a95976d1) (k 8 18 0xb52f41dc61495bd4f5aa8a892b560a3e93a41cc15ea448296227ca14a8fa2ada22c4c13464a9ea94689828b8afc94a155458abf0d5490731d362848a98982a2ea54347d21a9d2d56e2d4c1354711393b8b1abd1b31efeb4c944e86a974ab3054a5aa84135216a94b550d51f49d2d555508b558955b8c348293a86b4616415553450d9a8354cb4ac1446daa82a6b0d346a35927a92a1a344a1306be354bd38883d7d362d5915c5215485aa8450ae260c35792e3554952114a5eb461617e9ed7d2951e869aea48ba0e495524d865a461651cc7a196e554b74950b344d2d4a6a31cb7528a12c5212dcbf8c2414b586ad25a64a68c2c4161a68d4468cd6b39f20a4f5aa3f936a18c127ecb8589d2d56e4366a29265941344c13f8c12dce35f107afa6c4e64aaa895869495e525435aa4356b0b4d49ed46b395)))))))))
(br 138
(br 147
(k 8 13 0x1372f4c91256ee22495418da86bf11d5aa6e46d11256d55f9ae63b0c2375f0c364ae3419d8c930d8e57cc36b9ec2451392a824c95f21e12618d52c6b3a5757283114955e4b91157d4330daeab1226ba564749ea928db253529699a269aad4aca9a58d139e91b9aafc32582536122acb55788344e662ed718dd045c5638dcdebe2565867f4b17e92a275f125c692264961b8d0458cc94769658cc9474b555cdea64f54346d3f136bda7ea9a868dd0450ef6cda268dcdcbf19290caeeeb7)
(br 87
(br 154 (k 6 12 0x53cc32c29c9ae639614e67e53cc3abc8cb1a3658d8627ead899ae5753f8ecdc53d132eec22bb6161579143490a1a691a40a570258642535a26bc144fe9e9c9af41) (br 182 (k 8 17 0x27c628fec3050a27094955a5acd730d25529aab70d7314a54956e619aa6f0c361d09509e432d1b61a768316e4eeba45a128d18a3a85ba85252254a4a8891d4a22651a14d476d6a9a5e46d2efa424992ecc3b98b0a234bb48369323a9aa5292a61d2ebe212c549446a550daaaac54ca5a5b66b5a7290a4a2dd1d44e5e52e7e9d856c753b2966eb52929ba7a293614f4714dd214ed960fab716150a7a992d65e18b555849fa77498d83e8ba46a84c56ac144bc4ed1a54c45321bd1155986bf) (br 196 (k 6 11 0x152c51d4d5559442f51d43556790c54248b2644ca250d55a343556e1566a9e58a548d52888eccc8ea2c994251b230c362afab48a2354993889946952bf0e216ea56892a2136129a8db458a54a4305) (br 175 (k 7 15 0x8dcdcd713b46d575f92e8293b22e6e870d58289d91aa32b4995a92e9f1112956b0ad8255daa4c889a5ca6d5c874791d434712344358ad751aac26f1d156d744e5e44eaf2311e6398a54b0c92a26106559426b4bca49e48744e46aa82b51b89a86822b51d59ca34bd135a94b44d1b48d414cc38a272f828b1daca9aceab46e6eb7) (k 8 16 0xa9a3a97afab4ad46a96a4b9574129689aeeb1a3b372aa47471a491d535a3051569195316a68adf2389933272d1272b58e90521c439aa82d4c86aae12292aaa374120b33494a4aab232d67611d9b92e43b2c8f14243add8621d21534b5a764765ea089da1d63aaaac9d92e55cdc474b727d864dd56b511d4255661afc4bd764bd3e959ae8e810d36ab05cb831d2b5b9865053f6b1414f5375b90e2dd875329e9b93d8ea272f0d51f50552a233b2824de125263a9dc8f9e2b228c8323d4abd2b50d474be88d2b4b55f6b2c08d15293d276ad43612565494e63ba5e08875344cece4faa69faac6196eb515661afcb1a26a998697a3646e7737157bb91e5348f30ed6a99469da5e8d8a16ac144ee664eedeabc8f66c526e8285593e61d647d2958aa9)))))
(br 107 (k 8 16 0x972acc92961f4d1495439d89fb588d2f4c9918c948cb32fcbb8b868a4233b141bcc9459c53526c8d0e24d91a9755ab412564ab5160c92acbf17e3755d5a8ba585fa46ad5d8baab58f2f18627a90b249ecdc73998971fe465f88b19d0963884c8cbf5dc441076b4ae2e9d88b424f60534255ac9344b32969dafd054f888a7ea0b245dc154a314712228d2a50d02b8ce8b45d2b13c9f62ab455ebe9da2ebf212bb11d2b49562a1ad155a8c5d91663946246279168717b4d8a63d9bd2e495330388f68b43cbd231bd176488d5e8a52ccc9284bd61b0450a561930510a4693ec5295460f625cfc5b27f2b2d651d2cfe22655d04694713c9799ea5e8990f2311a488c31bd4a5e8bd68c1576b7) (br 137 (k 8 17 0x13b236870a5aaebb43aac8db0ca0a6a9797e54cb1a37572a63719ca5a0a2ac71326473f5d892a6a97b3eabac7531a2608ce848ec771370c69ac8d9682976559254e6973f2c69c97656c6cfe18d2f57ca0aaa31a7256c6c48c7bb38eebb3983d9dcafdecb1937ab941a5d4c8e8a9a9cfd46b710e619390ecabac69ba6b530bb4c95682cfc2aeae9c98d6e9719649465c8d5343923414bf2f4c9978a132505197234bd6e4150d2f586c7) (br 132 (br 99 (k 6 10 0x21c9da4aa1c8c9da369ecdc1419ea1d5a52b242b525295924f66e6b0a5648c92dd42a30a565a9b052daa193b46c7362992bf) (k 8 22 0x58c32cd582ae691a6ea0d0d89156619775f26f6d11b5d91d12a3e94a6a95a5a87443a7691b4e48eee8ba6fa51925a8e45a91e86193432a8ab324adc489ed0ef60814a942c92b4b5b6864942b8ab505354d12cc4aaece214a5d956288a56494241a1cb516aa321a3e94a9507165a366ac158a2acad324b54693759d369f2469f992576822829f9768ddc491a569ba827f3044b976ab2be4ca9a60906962e28ea9aa0941349834b2e84754999c8c99d0425c7346e973743850d04a58fe55cdc6295ac99e84fad44fcdcc9505460c5214a530d84811f4a49c4910c5214c2648a2c88e2409233d11d5298a5ab445d9462347d2949121cfe55a860ab70b756a0a2b51a4a97745d232373b3e94b4ec5ed5f9da9652e46bb0b327e765bc6d0e2be9f48d170a395996a5a36b739850b1450add86bf)) (k 8 16 0x1671b1cd3f2ec8297a64b1cab25c629522d46496b252ae439929bc6c428fa5ec444b89b5da36d51168f1564ab2d3e116970fe54a6a32d173f152aba6f1b5f83e8b89829746d42d54344d96d204795647d4b90a50b141e58a5b46956512508973ea1ab55b98ec32b2b1a0a32cd54f91e2ec20b63218f2972d45185a987634bcdc4dd8a5496323e87179d82373750a7e64a4682ced8e48ca5ad4576ea8dc156ea527e4dd465d8c33b8793043719c3ca0b3f19639ccc5a92f8299229556a35b8559868b16ea31a256aed0e21cb7478338a5d8cc15ba1c4f1ac889e49b9925ba8c5bad42873f19d751e56e65c152e57cc1068d8d33a1a5e65c145bcfc4e6c69fcde2e16e61b053f19632c4f46a6e418cb97c8cbd0c15097a45d5ac94158e13729265d3d174b2f44b9464e67e639f45b97a730b75697a9130d7f1d))))))
(br 147
(br 155 (k 7 17 0x57ccca3afaad43092a128ea8651a24472d55753156c305897f255751da9dec8e91da99252db1d88d2c92a9aa19aa17e6bc951d14d5fe4a68aa3358894361cec84c6c46e6b132723257f16e5597ed72b339928c72fcc935e6b0b) (br 160 (k 7 15 0x98c243256e5f8b73d98631a579af532a77757d562b4d717abf09b5694a5eb242bcc12de7256992b585863c4c85afc2de265fad6362b4d728e2f5ae5dafc31d3ac3982c98884e6b2a5a42c983c955d0c351e4a51e72147b69a339584abaa6a3c9616187138d8b6b0ab0b14d12432588cd41932530c3baae264ec326975f30e0f3d) (br 165 (k 8 15 0xb716e630cc18e8e6492c57d6f8f092d1d6e04bb13479298ab75fe0c434a4c756e2dd795fd4c99a128d8962a5465d98e4950924b1b5fcec3156e639112651b18ab71635796e59a5664b557e2dcd71432dafd2ec30d717a31cd79db2464a62326b347928bead3253569b0b0a4a264aafe1a8ea8492a866aa9a29aaba4aacd7c92d4c6bcee1a494b750e3a28c92a3aaf25c4c54392a9a8eade22044b4f31a9c95294f62649616ab084a8e8da16b728e56abcafa765dc1e4a2935357d29253474ec64c2cab86886add252fd0750e3ab5) (br 90 (k 4 6 0x44c8d9474e4ad92c2c61a4228d6ec9) (k 8 18 0x13bcab4a4256d44daac2c355d051c2cbcadaa6ac31b2ee8eb4884d65699d851c2cbb4eca4c6e732527689cf4a7aba3551361cd484c74535494761a4294a9e888afcb14f5135664a27685c955d21ac39a88498a425ab0d47498a6651f06899619ec9499a4a88a268dcd6be4951d4d499ce492c342270d475862378344d3d9291d5ed0d8491399d7f4a2b30d4f4a54d44ed0b60b4288c948d90d475864f4c2434fabca124c5396364a99d7f3613dca8ea998fabcaba84c34af9114c52162c94628da3e90a46c7409a4dd7cab929112ae3aa513d83a12d5c893b2bed71aeb4d1c5fb0cafc2c46ebebba1707c3892a6a29289deebeb705ed7d6ebb24a9ac6cafb5641cc78db0ca9b0644ebe61aac57e4a9ac2efa2b32514b1d5453d18735186ab9765ecab24a8e97abb5b9ae839094cd464d58e8dd7ee6c9)))))
(br 141
(br 130 (br 137 (k 5 9 0x2ae9b90ec7cbc66c634ed0eaf0bb57b0c8687f9da5e61b1c68ae2245632ecfe2a4bb3265eb7) (k 8 19 0x1294d44857ac6a6a869255a69a12d3b59294534eebfad3a9159b584ed64a59aa523256385e7c5057ac6a1a2153b95266949334d541ace2c4ae1a5a69a5c52b13f7f4ee0441899214ee9b89f4391e4349d5c56e83ddcaa94b2de56b89764945ba1a63cd537b1db4afa165547597ad649533b185b8ae37cbd6b9584a51ab4e04a9a39072fc4ac965c6d230adc30a1cc7618a12f45d1f49d2928d52d3c0ce37aecb34f88d274bd3258e51d3513731d67ac8bb2a5b3a3a6a9f2de5d9bc31eb29aa8f0b4bd5e30f0713ac74dd8612268af47d2349d2b2b7e354b3b0af2c4c932cb32ed3e3dad6314d132cc985a762bd4d2758611a6108d4fad661a767308746aed7e244b32c4a527452eaa48b1a958a1649767f09d5b693715b850a34a52758f09)) (k 8 15 0x107212a0885c2484cec85abcc344eaabf2424f88484fa0a7261d557f370fa14aa69f662a490944d5a15b0941d12b50bfbe8a32d4a95690952539a6b245a97eb19929d8aad35866a82b49d5bad45ba76439873732461afcc789861afe233510930d3e41cc357884a266928d690d35f2427f0a34fb1e9fd2cc15b90b29b3b294a6b0ca696e63c245bc4d9229663c24849864256eb59b8ad26ea3a9eaf30c27c4f32547a58c34ed47398c25dc2451d0e6196f135fc944ee1261a2642c4396f1314f494b557cec61d0e4e68e5bb0c5dc257e4241dcb761a12bf5093b424c344c19692a1d472dd8684a26bf234619135aa12a6a869621d7352cc713a5892a5fb0c2ed4b57d6e63c4c92c25930d))
(br 132
(br 134
(k 8 18 0x18657a5d572562ef36c7b0644c9bb5adc2bd6ed74ec565134b906559513157b28e95db4b5d0e962dd47d289fcd959252b7c889f45cafc38a6ab34b4754749529be89fa66b745cafb98aba0ea3d2ed24ad3b4cebeb51172acc33f8c150cafa5295b551a5458a25ca5cfd6ebf2aa12a4e96b91276a1b04b19285b6ab3f57d335c53ba68afa5585169b0b167ac9266a193f50ed228f43ac8a598e51eaf434fd33a48acd0d5f17b4d96e4fcc7a1c96aa107354cbc524557a895150c8b0b72fd777b0cba5abd5731caecfe5227e5f98f43306ba96a5f98aacc94a1c1e3b23)
(br 130 (br 106 (k 6 13 0x1b45d2349d04e9449512a812667124692891f44693a06238a349d908abd44beaba71a4838a349594b144a9924c8b740b822df62288b1a7d47324e257742c8961534bb5555d9092325) (k 8 17 0x314ab2c4b52ecc918a5db5c4b92a39976bf1a21852114a5aa84411f4a8a3a90a253211a8ea7a3e9214ee7428d2e216c539ec4e24f450e7ad142855eb294abf3d26eb69771d4871257458a9668cf55127b2948541296bdade28e7e1c537526665dd0ed62536d3451dba93f674bb274b6cf427b2b52cab4b89fc2c9ecacab5792b2ad4642d3d63d5ec2b717e64899d24a0cf49e93d4ce925ab456f4d242a1962329222bc9f31d1e3150b298ba42cc5338c7324d1314e218ac735cf613b628fe9f13b0b2ad4616268d0c7126d7b42d0a2ec859764de74689222d8f650d49859767f0c55195e5db5c4eaad6f2523a476565d8952942958a55a169719c8515e7f14a429628b28cbb4f9332ee2e13d3473ab8956971574b13e7f11d5296aaf14a5aaed6e2ed7e23a51a644f9768ea958ecb)) (br 106 (k 8 16 0x524309029518a592240a2888c260a344d2658a4adb40a2a8a22a4a358b7d1465a8b5a0e88cc6fa325a52d6da7d27eab88d1055328e622644154692948b52ac59264c99081ee958d12e6d889232acbf48ab46486491a5197f3148491568c938851cc5125052a267372d55f27f41a4d3498af2a48988c2185828d29499121444f23a91a4c8591b52264ab42b57e65091568da8924227e8332d7e4fe46649f6ab5d146b7947a5a7e5797615aa393e979b8bf17e5193ead15a9d558a5a7e974cca32ed920bb3245d51eba4eafb4b176bf2551391818d063a9924f9f46514390ab56b25) (br 142 (k 8 22 0x793245f8a32ed565084f649545f94255992652464c956751825685ba8cad4f47926556182ab266463042247d2669663c457e1469ed0d0750992c5060c94a8942c56489f14260b14b79b8bb5244cd0ec591a148898217e918f65696e649111e983a5292b6d758d629112bac5329113a92383a9a22260a0ec542aea8d0c1345514f4b6a7ab4aa31141d8a3a8b71ae5baac4fe866296ebf3062dd7e50eb3230522c98ac992a742dc929e4a1a66872c64625cab1564f284392448b9966e494a8b1592a516d4ad6e3ba6eb3a0e24a65a6ed1204c12854641d253c892b4465285624957eb5) (br 166 (k 6 9 0x555692aa5b852b4afc51e869d96ec9137072d2d2d335b898d2d594cebe3452151e8628eaf55e16b5) (br 90 (k 5 8 0x57d2913e3a8ba64db4b68c9beb729d2ec2dcafa9946b48b768982ad) (br 98 (k 8 16 0x2d337088afefa2fedb4b09f4e97652cbf56aac4eb1aa39762637d1e55b230c6a42ad5b451a76c252c852eca598b245b8c3948b735ea69d8ba8dac6b2d4319707243572aea5976aba0957544a3a774b2a36916f88aaea1d057e065a5d25abd7c4bd047f16942a8d3f2a62a31158682a3a774b142528b750d1abb648c112e42adea5c443456b2951a5f992a08c965983612dea5d5cb48f2a397e48593259bcf42deae15756ac7372ac5bb2596504bf52e863260e286aca7a90cdcacc8c3cad298a4260afc38a62274bb90b264b5d111344c14855a242adc6b3a05abeafcc32acc9b6864ade5fcc4c134521ae94b48cbf36913266ab9534ee96ab0ad0a4a16594b88aaf37222a196e445ae2ee0ec912a9b8c389afe7b55) (k 6 10 0x5749d4f42cd8e3e92ac92ac858b12649f0feb74b85dadc659366b9669f5585d1fc4b95e51c2cb75f863956afa6d6d111aea42b6d0c63c2c63add92ad))))))))
(br 144
(br 130 (k 7 14 0x41a56564d54f862a7c32cd54698b555b89f92a8e5acd54bc5da8f259dabc585962ef469b9614ef221762ed8ab741cbdb6af212a65d355d095a6aeb6d564bdaa87d564ac93f52d37b1a76c6a0c5927c4b91663b245e8bd536b29daee4ac31462c49a96e9d2868596ebd9291241cb70faa36294d2556d0dac527542d7) (k 8 17 0x15a88d3c65b469bcc48585da66b7bdc4c9d8ad2f6164ee2254d474ec5798e51c2d1145d7e0bd5b957134ecc30b7579870745d6a30c5ad3bb6c4d0744441d11569135ed55920ab53d55c0b2a2d74bb6c4c1568989af35914bb6ab2c32ee63a2f3b059568c95eb5e8230c9d97ad745cb59bc9410b92cc53b30d6a24aaf35d7e8ba221ae61c1d176486bc96834d286aa97a15189a6e92a83bd3e9251133eb14a99ab55ca86448d88a82c518ac908d62cdc9da824966e64af6da9896d2273726ed74c62e5054b2be0f3d2764dd41629aa16eb530d47266a3d04b198e9fcde2630c4c55e8994d57586b5324a7a266bd061735))
(br 159 (k 7 16 0x5767ab0aaa6264a6aa6b230bb5b8b197651b16b75593561ddc48e7a9ad1c92abaaaa6a6acec17ec54f4d5534b1b069eac3259b8aec4d815653b356462269dc9683171234ed4daa955505239ac2c9aa4a16e6bdac6bcec5b96a64d1ca398f0ba5853eb30b29e6bd3463ceeab0d0a5c95925653daaa830726227a8ec8e1aa092553cb5a6e4de8692c753b8289dc1541838a0a6eb75ed3b45e2733) (br 165 (br 156 (k 8 16 0xbd95fa497b30592a08b75ac9457e4b6d5554d11d91cf42fc51324b55eb5e48851cee63adcc516f7b9291d2ceab5053b51eda5edaa48d3baa8a1324ab0cb639ae5bc8cb8d1e7b130653258a52aea1c532ad264b14752145f992b4e55758ea9aaa89eb0d33505ab1115e51ac62fa3570a9d0d5c29f4518c925ab451cb75fa6e55a4664af45697f226a3bde3412d5a614a54c57bad31a53efb49928c3a6c2c43aae28dae2aaaf5b8a32dd5928e5bc4d3b474af2768596f4f30d7e55cd72dc859865bafd0619695b0c9f2dc57a266ba169daad2e2dc578cb2dd86bf508972274755d07146b75a91d30cd72d462b0a9296a9d16192a9e6196b631556ba268eb05930d) (k 7 15 0x13b18a64cc4a6ad2a894aca94d5c5372967abac7412ec3aae3abfa6e4ed3164c949eabad51434bd3d4963aa089725e61b1d679dc14d713d98898decb7314c929eb5928a0cee0b0725e10e55a6cc08ca61b155f20e63d467624664cedae2a34d4bd43444b4aeaaac963b0d0cfb36db9dd7b18cc75b8ab50505438c761b1e35e7713)) (br 168 (k 7 15 0x27688a161870d3153d4d6aabf26a8e98ec92268eaaa6aa6a2fc51325554d58eabc8c45e7aa6cdd410c52d5798e9aab4a224753531e268391d43507aa841d9132e6288cf4aa9816bc35352231d9183567b114d6822bb3d2dd350dbcf55d838c966e9a97cec9e9a2b8a835927a9ad3c97997130c753575658d1315559787116ecba1c760a22e82c4c3567b114c66f33) (br 171 (k 7 18 0xa1a7b0545d414453525e91d3c4de4a9a92386a0ed728288a4acb911495375aebf1324a8ba26aaa7b3116d5ee2685856ababdd64c728c5a4c785ada18f23ae947a4830aff23bdc4c5d81569731e830b89adab1a9e98c5c64a825ac1e4aa688ba4a83d7c89a0f552d689a5eafcde7a42e6a0a34ad3364b5c5a90baac4e1b39) (br 153 (br 130 (k 7 13 0x48942589a33d0b748b42c09632516f355045b9566595e95d3c65a1ac0aba6a850cf552a08d12ab4162959506be9acec192b731e5e0ab5ba44b13464a4f5256ac4c38a6eaf8c52dd9615557d6f4dba8b75553d3165e2dd5f6046452258da5791c4c59295d5e4c54953d5549b95d92d66871d) (k 8 21 0x276a9a2e9727aaca268baac475395a67ad6a2eb3ab289d7c585319eb3eaca27af1695362235d3b86a0e89e948e91d4c67acfab289e6c2236992911aea9a494b544e3a35d1d4ed1386e444ee1a18a4d96b4d50e3a5a64b8725eb3ab252a264f63a23a6bc446ba9f0d44ebf7d322bfa4a4a8954ee2e8395f89dcca79868e8c32dcc7898b716f135a9254f5394c4b583d54baa9e5686294a65aeb5953e3a0cb98c76ba2b298ded5f4ed4f186989a966e9eb72eac5929aa3374f29ea4cec9ea9f1d868a92dc19237a6c8d2def6bd2d492a2298a9ec52feaaa62d5276a4aa6a7c360e35cc8997314ed0d3562f231072ea6a992aec45439ea723552fa686496a2bdab139ad042735954c13cbd6296b4d0d1acaf3438e9aa31458af343153aca63255054d186564c99ccf4d588816e4dd66731d585113562737)) (k 8 15 0x12f85a275522685a0f230acd5549534d785a7a8e93d476273713557616a6a0f4111791a8222f2344d1608b27e465fa8375226972191d28291b5cce41cd72fd8248d415791313bbdd54a1a0f5f22644e4a6aa3b2310792abaa6d070ebb20e86a261861dd2b85abd1d2ec8e9ae61c5c9796f135f9171ae98a3a42d4ab9c94b544c89d54494c383a1a8ba265faed92354a3aaa6ac4d2505e9231d55916bd9ab179bd8c197635ba8662a9aaaa16928c55553518b252448ea6a62a0e464748b93a45d8a85cdd55535354354215e89c950d474474691f532285554fb146293f355f83383ea95824e93156c954d2bea19433196f1d4d44ea6b0d6485fa0e51e272553682c7))))))))))))
(br 131
(br 90
(br 109
(k 0 0 0x0)
(br 87 (br 97 (k 5 11 0x8da6e91ac50544d2127c4dcce82a264a91ec51064fadc58a4289a3b27) (k 8 16 0x2b539315090ada5ab7272429994b9385b1acce17a9b2832731672354c556cbc254892b4d534526a891d1362da369369af662d1c0891f57a6aa4d362969325d1abd8a5a6f1d25b392b64e62cec0675e8ea6a95a4cded3654475474ad468a5264d52ce936991d9398b230de498c52772d0b34fe96b7c6eaa49505314b897a2f68a9dcb44ed3fa5a9eb7c6e8e1d4699bcb6a044153f2cc8b5ea4c9497aa2a0aa526672242d556c2c8d9965e8c52849621b2953428e4a86af4948d13057b1d2c892a1b291264794a468ba294f21f4794348d518692346f22642bd1399f8ef054189782d90d34509a3292655ab709cc6d6e45846d7951ced4f859214a52329a94a772527697a471d43446cce51a3b05629320d143495519330b04f574ce9b24a829254187d1e5a286add7a43490ab45ba85aa9f)) (br 97 (k 8 16 0x13cb11052549ec550c471219fc2c324a59fa6c90a27271059fd7c82a924164a25d0b49e2625d2a46c64a5b2741a3c4d9063143a94a9b4b97c39a4e5bd4f54490a26afaa33f2530b24289c9d2e6f0c549d0b0d2588ea52a8e9b9f81d5373f42d2737850a6d431548dc2c953151e7711e998a15d92e2a693a5c9f91f1b18a50aee4253c8f4fc4f25c9f89e47aee0a42cbb4cd2746e26b718a9289bb149ba8525908f218abb25d2a9f) (br 82 (k 8 16 0xb141adc2a51724d4669a3ccb2cc58a9c1867296ac2a29aa1e49ca4f410c28e8c43c8c2548612a4754ee9697cc45b91e4fac4811463c96289a5ec1929f4599464743f88abb5b841204794154e8908398a8e47966aa8ea4f94b16e3fce50949e3a2168ea2e8f1fc972ba9f0b50917a9dd2c5bd4b25eea4ee729293eb123a4fcbe5a2156f11dbaa4b2d4ce0ad10aacb65e3c8cb34d6289896aed8534561829aaa1) (br 132 (k 8 18 0x11b2c54b0bb28d6e12abb2153e49a6c27e965dcec56d4ba9abe9da4727044cc4ad6a8b71d4934a4994ee4b130d54b5259087d58a968988c2b56e4ed3e2d27691a2e53889a5d2734d1b28c519769b5b8dc29c99498589474d26c534fa5d944995ba2e2dc9b4f904247212c513428b11e83f9464cadcb334d23a595357d3b48e4e12a9f5d92ca58b7939762ed3e551279092a58828adc9fa5a260dab722c9f4d97c469361449905192c8441a8c92a8b135b85dadc934849544c56a1ad55384ee96c9a8c972ec79255214f9a45ba2e48d3725d3e07f1d8ee27add174ec64cbb51ace5049755e962dc9755d629faf89dd2d131a63f92c4f92e1f16e3516e4f92e8d49e9e22e58adede73) (br 137 (k 7 15 0x12f98a8a24c7f25c4199256adcfb250b73eadaa2b544e4c93eadb052728b96e498b78dc7426cc5498fe4ba468ba160bd41992569f56e411764bd2345c9353820d467d2ed6e4b0a31769b5b95491a2e498fe146569f56e4b97c0ad3e976b72664a1293e976b78e8ad6aa0a2dc9323545414994b9a41dc8b45e4a628aece5338293946e3a73) (br 147 (k 6 12 0x137a6a525eadc972cca71832506f9786f858d34980d564d4c7737cbd230d397a429353885b25232ecd54b87311ebb25c4a4bea309728d925693c1e55a259068e9766d26451af56e9b) (k 8 18 0x1ed2324ca5a7e285769f1468f1aa9724a9194754d0b48c6b908b7484f225b0d28525588b742c7f23d460bb34d3792c865f311a6a5a3646d4b11ed322ca5a5e9e2dca74971629645d3eee24c5da7c1764f51adc8f25d364e54b2ec3fa965dc6e7623ca70f62d92e51a36bb91b2ed36b71b8b73145b91ed329f7711b5dd6e3709924d6e4fa6d3b2085b91b3f5bc3b93e59d2cb789fa5c6c62a2c4856ed313e28d6e28d1e9b258699464dadcbb23caa28c26d473922c9713e5bd2c9c936d32ec4d89fa59771b2724298a2651256c84be13f4b2eca5ace949364365e82ce425da32d15a2b513213489b14645d2cd32ec5b8ee3f94e29d3f1b1315e4fa44ada5696d4dccb62c84e71d))))))))
(br 150
(br 106
(k 8 17 0x1669516660c949e966a10d32a49b136b71a69327a92d168e2c74752f061a74f2865e285414945e96ea8d3e4685abc5095a2c90b1655e444c15044390682a864ba9ca14dcec3793626c912bc85a1e961fd71296858de8707f43a6eb24ec6528f0d2963795e4dc8c9dc5e7a51d2342d17125a3a2e8790cc44bd2342cde1433b1932327650cbd4e13d5bd7d0b2832f216d392c9c2bc9f54a169384b90650aa450adc86a4b0b14327c68bb22d1b49c4b96f3f12e99a7e5f12e8f1769f4d9234fc25d37330b739c6c1e5929ea472737b0c91a76225552b460c344950da3a774b439551274b91a64ab50dac856a5c8d32456d5464c94569030d3c891a2f4915f50e2294d542bcc3b8b42208c2408af2cd4b60c34b6a4e69c952a27cc32b4569a7314964309)
(br 130 (k 8 15 0x197475ad23151868b15064a689b73b0a8c353d3455ea69b74507d565455b8a163848ac5922c42c47f929428b946c92ed2a2dc45c7d38a9ab12ed1a162a0a4ac4a434b12568a7b5d0babb1412c64a9ea93395eb5c2724b868af12e4a526d2175255067a6d8af42c5461a929b6a950c6492691ac4859bc659769b4a82ed368591e831e46f5eb0c5b94e0fb4d5d59d5891227e63a96b716e4daecaf2c471509b60caa136d3a2eaa5976d15ec741f485a86a136cb78619bcc2aeb44ba2de476ba42e964bb442dd43a4a848ea46dbba91d4f53b36e72292448b29118432e76810cad0882c88b29ca92b1276aca92d136e4aa5) (br 94 (br 100 (k 6 12 0x3aa6c1d5214d9f487154952725d95298a9426ca9122b32dda69989320c9f2429b63b5c2b489525315294f4a89dcbd0b13b4d96e858cf41217a114f97c453192c9d1d) (br 70 (k 7 14 0x22d332627d1650d0bb56a22d11315248f38858a2c6f5683ea6637ab54916531aa9127503e90e30977558e841d55ae6549ca49124f48a328b4c35855b5550e232cf4d18890d21ab6aab1122521c48889630d52492194d11d582a6d1491a16136bb52c9f6b8bb346763464e95) (k 8 21 0x1fc2958f939272b5525ba16af07f388a62e8f68596e9f24f4f0b7a3a5e9181e947279374b136bb2a68a25e5b94785a2f6d25e90ef44aa7a2dc8f48e96a514b55d3f51e4a486ba91a2fa909e4952148e961c48954e7c4952197abe24a90d2d5785a2e91e548590bb6e2c4965ea6abea3a5290a4648e2f4f296b3a66aba9e1535b2ed4b97b1e4951125ea7c8ed627b234febe08f4dc95114868e16652d2d6e8bd64a184b4f6961e88b2948f0fe47a6d7600b88a83254348954d15ae28e9c976345ae0ac9492d54518d43ea9aaa954549624d994888f6478ae95283245469ea966228c2ee4aa2cbc58d8392925506730b12b2393852962d10ca52962989f63ad30af31d6e93a1679))) (br 134 (k 8 18 0xb12dc304a92c59221c6345da621260ac52f250d70bacac9547245625b93f4503ea72b1244a124d8e6484e64eb1619d4136c10eaa94b82bc8f1c58659857a6d175da5d62122538911d5869732cde3c8174c16954593a8654b0d424993e5c425cbb27d3685952c3146d708f2ed3f61a9e3051192c9c68562b493b45d821c459b8c259229e84d657115e97e0d292135f5ac5895e45c2d171095894e519526595e9369a544b9a259892aaa4a8ea975892625d555b8b12124ab0493c4449d0992cc5921d46550ab45d99668b3a888926086594f7157d175b91749909142c4d14c92a97116465a448badc5b996930b16ba1355328a128ca934caf050922710d6ea56aeccb24c5da7c2c49d8886a24d14ea2b421d23848a645a2ebb0a1849ae93b24cb27d2a8d) (br 86 (br 100 (k 7 14 0x99a7e8d9bc6d9f4a7092b1d3337a2e24258a2299c95553eb5c35e4a35ceb310ea104715b52a5b44bade4b0913b24d2f25f0b9292523c8753ca74252a6dc9d1d0c68b8412c479224a136f321b6635c46da1d17be835d6331044291648bdc5510854124ab686f1f4a798b42589044da7aa0a4a18c591b6f249d8920b0492a5) (k 8 19 0x13e5b9ac6d8ea929f484a3b5518e42d965dcc43194f5881e4a352b1ccb3da2e31d27162d72bcb332e161fd0b49ca32bcd11ae51966688deb121657b2d0e29caf2cccb49885996752bca5254d12cd3e4752712268962a508745cff255b8a5475b6970f2438c7164525aed10e67d29c8b1ae45588a94f851b1cbb32c1ae9752d27639965dac54107f2bca75d9ae1af1748d0b4ed296396e910149e4911a73231ccb328b7aac4499a2e84a2245f22124911a6f2124911e692c112e399226089722cb228cd2d136d4a17665ac49336cea1764d91653ac493304db27ccb4aa346d94342c989ae84adc931529ca7eaa4bcb121d552bec18d13050e57da542e2e49e534929697a7a2698337176831094c56e21d3685b2cdb528a521c8d24caaa629f36ceaa1)) (k 8 16 0x1fc8badd0b182cb9462f91e36eda4ecdb9386f32c9f08f589b6c32be16304bb3f86321d175b8c332cb71f4dbc48db25552970c155482a485494e88904612f2c12c5a94c4fa2c9272754130d31449b6c916e1624aa175f4bcc618353e8f7b42c91a16d1d7c274bc6b96f8f08fafb7242f06b31ae5da2d0e424a0d1430a224bd230e5826522220841589827d282893a851a1691b5d318bb4c285625b8ea6da9236e8a13952d113e94331065135853053950d244bca311659a1d2945da621cb128d2e30ab2ce42edd43530542d113651b6d4a07d9898217511212c132c51b1ca72969393b51622b1688c2d247d4c4c12aa35509b6a51d51b1d))))))
(br 130
(br 144 (k 7 17 0x17a8917a65a541f4972353e3ab14625966398aa129ab697a25c79324bb6289fa679513fb6a16771375392837ade57b0abcaba7d534a6b149d50b0c5e8daa699261a8209dc0a9eacd6c4d1c59117a955b58a505172c669a9ea0d1c5d96353d6da5adf2f2c6a5aa6b6cfe4a5549531542d70c335c46d5542556f2b6d14ecb3abaa9aa18a7ce5434a4aea9b6d15d9b8bb97de42ab3aa6d558b1d186db) (br 153 (k 8 17 0x8d13b4911b551433d1511766a9522f56e699a2a8d164627c6f1423798a872dd775ae365ee4ab183468b2328f25acabc21b778daa62a3455bcc52a262d3e4650cc56fdaf2c664cfc9fd656f23e2e191225534f1c4b7344c592b0c43545c0945589422bb25434a11433d505522a5413451a4354d4f6a22847121b513454162cec2c64a1f5a25498a5acc4aa32f5c545ae8c51a25498abd1a27dce8a1254d13151a24a7d1a258af6fa494a13153a5443267f1718a31549a8cbd3b5067b13) (br 159 (k 7 18 0x11d36d410c38edbca952c506964294d32576549b73b186595479da9e302a597769314d18e9b7251525dca454e4a54d5b61a8215586b5ac6abb259d93b5369e859259b8bb4ed378ba5e15e6194b3b8d9493153d18ac49a7254dd1b8982bea8b0caf86c6d3dac9710c74e9626497b0d1366b89b2c4d72bcc34e8ea3e94aa12a2e0917c8ae22b3917057150cf49eb145bb022dd63258e9b739) (br 162 (k 7 16 0x2a30d2a349284d136c5448d2f51daaadaa488552da26dcdc57e6ea7d0c9bd04554d11cca99b89f1fd4fa1c8c46a9260541508bb68ca41429d1c4274a55c5437d1435d2f42c4712457a95a488daa6a1adec32374f51d5d45d2f8695d436aa28f4f30ca1a5e86d751715d91a2e86d867aa09b739) (br 165 (k 6 14 0x11d05d9929f15eb331ac736e4aa8a9a1fd878eced43185524bb36e7689a9b4113b8ea266d8415242dcb2a48e25250dd8ac45955348dae6367689d84db92a5e5368339) (br 156 (k 8 17 0x17ba3c950d4bca6969a3c6c554c5524db8d91b869532bca0c6e4a8ba46c32a61b6aac8c6dc94315438697a6d84b4eacaa6c6d8759054af7253157a3eabaa692553d5d236c355e1a2955d94a2e28662af4afd764697cec2164daf75356cbb928afc967654d4728cbb4ee2e97a8657cbb5fd2f2bc9295e97b4c61d5d3b91b5c639a68d8d32f4a732cbb2dcfe42d3b2df3e2c75359c48d0f572dd474ed370c55ea7b2946d5e236a8dbd1e13b60eaeb7abcc734c23e4b1746e9e0bdaeaa755151b791769ac73d5265e6dc4ca893a5eae231b5116e3e8e2b10e240962c0a7458af61a34d43c2849a1ab70b7296935f177435089d0a5b89f4a1a867a5753d605715458a1669d112bd294104615b93669e04c50af69abe4dac64b1d) (k 7 10 0xd1a3c742de8f1330c6194d2de42d563aa4aa33726ea88bfcdd862ecdb89849c4cc394d04545595263a4754f94a829bd0c185366daa2344a18598a494db0fea8a17816dd0a11d231fc835fc5e91a8ed7caf5d89d2f50d4a5533b)))))))
(br 105
(br 106 (k 7 13 0x4950d10f3124a9fa6e98c4c27b254a68aac8a9a1d3d48d1798888a7b2f45e273317624c858a15ba0c591425158a7510e5baed5e16e85a2e83123579827527ac92468b96ebb89c843a9766482bd1a4a549aea9a8715e8e3d8af49a2e5bc2450936539525789b5e88dadcada972f48d0b648d9acc632dc7b48d7727) (br 134 (k 8 17 0x3aa7410e4e92685c946f93a3a6bb144bd2342e4e9542448d0b45e8a4cd27424ea4cc99b5ca706f919270919685926af4a8d74249124e50a129542863cbc6bc2d1748caf4eac4978d19384db165d8ad9772fa5c9e4a9f8d1afad624a68c9d3f858d191898ad6a19a3238d86b9777d32511514575acaf18c57c8c7b4c66635e2ebd1221227d45d522bd465991d35c426e241afe49d174263a2f4a96bd15554688b8a743c74af17a8ba729115f2f64e8b88756c5b45e66d724a999ae4950b93b253ab7) (br 98 (k 8 18 0x438ce63cbc2ed0e85a3c5093a519fc0e31d598ea6b9bc8ea4a94a369987535cc723a3a966639ae6f12e6b97c506728d9fc8eabe4656cbb0a18eaaa9ece44ea7b3397865977390bb9cc75254fc5dccd1b8b89d111194fa369d457b5e16a514635c97a2f1d52a34116d726d52514af06322d0e4ca528bc7434511194fa2863a369d492a4ed752a4c1949296672236af25f2733890a4ca92424aa6ca5a5e33a1647abdae1a292abe8748d175d890c4caf4c44cd1b5799c44ca54395ebb0af1ee429fa66d7aa85dabd2715f42e4e9cb5e9a485270e2b4ce67a4449792691c8468a9eb4ce51b243178eaf410f2744ca535d7a0c4514e9314fd2149c8bc267a485174fc42e4b27426da24d2342eca05dc965e91a17272944864ad7426ba17b25aa82ccbb93cbd4735d17a688dc950945e3ac9) (br 142 (k 8 18 0x58a84d10b715345ebea795eb1326724e52f9f8b74be4f250873299290dd42dc9321cb2bca92508651e4a168d143e942499d42851729e8bce53f2f284c9e7ab69096248babb39a482c6fa6494f5754339446623255512945d2f588c22bb3998a226592852e728dadccb42497a4e8dacc9fa4e8dac418c87a5996459178da137d08f4be7228e97a4649ce696a2a7e848b146e4ea12528da7e97d55a2a51793ea62a48a6adce23254214264a129fa4f3d25e91ab294a2f490509937d27673314954a851a2296d1142a49a3094fc46cb168c9d4a8d12392a2e4c4fa2dd2345da2194649f41964aba94a648fb3102c8c2a51f4cad19c89794ba523497c94a7a4b3d939551d642bd) (br 146 (k 8 17 0x4e509c8a22651528bb24188c37d1828897d28cb14bf1a1637da28648f2c12cc392c4a942917106648c331605110ca648f2b6b06ba7d0cad121249eda45cd73e9b43247960a222139128ab1444caa0cf42bc5ba274f1ee8eb58892b65da974f9784dabd3153e462453d15f53e969e962d713654d4fa594658cc445cfe47a9f132164c646a38d122682af9c92f22f399f851ab2af27245d7664cc5138d89b07d136aa258ea9c8e25dabc4792f4d87d26879644e2a0b5e42264a32975327218eaf53ec664c2c2cd0b6494b6b9772f93af41ae47b04912c5419e8a28dad48b2c12bcb3184b13e88f2ccba9392ee8a89abc2cc932469b23cb12be729f8a7c8e66d72be97c9d7a951364193948891a399242c9b302249633916f33283216b848963393733346c7d0fa79099608f2292c1329637d50448a228911ba08d7beb454a9d) (k 5 10 0x912bc4bd4f9ca228ba7e93955516427d1179ca4248e4e95))))))
(br 100
(br 134 (k 8 16 0x31cbb5548e82ee7291a76952c58628e631b5746bd5c4c64a8ea5e53d434c636aed2c92925a5aaa4753130e373f2f6a798a5ba86554b14f5236194f4fd4398ccca9a1697858ab32553c6a92a4965ea727a58b0ebe2c52f4ed0b08f4a962c3c38afadc929aa5dcbc57cbd92c2c9e962c3be824487afc94c34cee60b331cbb9798d9895f4ee7f2525f4f4ce963025dd3c7f26661a54d54bcc591c9c57e4e27e93a5421104611895a555564414a93a56e44a5aeac12b2b1928b10b192a4f4b171a596323988ad234c58e8955567b09) (br 106 (k 7 12 0x98c6c89c242e23aab6128995d61c8490a5f110a51e8aa4fd334bd2136eba24e6dd7455b684391bafa2eb72943e92aa736d3a49d334fd1b263412123aa2f2136d5b250a5d8541929274951798898c9d17979095041f6aac349e426dd348991398a4a2758d5753193a7e6d92744c91cc6433d) (br 142 (k 8 15 0x28c98c6d2124b270fa84a4e24f4f10ea7b284ed438d92e9fd3c284c1428a331ccb092baa7aa9274bc84ada93b048dcc463a4f1136e4aad14e4286094f555b61293a3490a1224288cf56d2249fa373129e53ab455b2885ba9b652ca311284cfc98902589831b1913051147816722b1446f22c4816bc9cdb92a74639761469b50e36ae83ece6a246d6b545435769657d37494a89b6a1d567e46860ab4a1496120faa8cf488c94db93a9449576a59254867e2774b5bc8ba7692aed3f8494f2770930d259384793ec32a290c251749636c5) (br 98 (k 8 20 0x28ca52b24ead28889ca1e82ca8a2afa2f7d09cad2acb5a41a0a2290ab4a0a2298a42bd14198a6e57d378ba5e163b0b1b4b5a4814fd395064a918ada975f4bd234ee4e52d230b3415c53190cf48da7e99a42849215694b4c53f22e92c25219edd42f69cb33259392745eaea8893c96961319cc967e4961249497d2d730bd45e4b3790db488a4291921504815d4a512a2a90a529f457d6e52a7490ab46b94a3eaf64b652124dd274c642919092b297cc48106b93f6327509a5a2f2192d749089cc4e6297a22918988a290a22ad6756d57452a266baf64b5524e97a228b82764f414452124f3124e9fb5c90b0e4b4d) (k 8 17 0x7d4fd212549d92b2714b3053f46d214d8892a47d2464e29c8918e7d8989f6b91b4fd334843c9625194e28ca743c9c25c591c4893e91e57d2f98c4c5189728c931164e45e7e12e938b27d1142cd0517908b799b5c91911304b1afada10b212c56e57d3b93c24db5692744cd70d7378d71fc8a538b6a6d2784ab4db4a8bc87f4bcb198a6c3e92f98c4c4c64e9fa6690b5c58a62909830936c988d26b887448b24aaf53b2512a2229f30d2336c4ecc34c4559caba1fe135f1868bdb44ed265759997937619b72713a8d92a2a9b6a90aa2bb5f4ecbd938ad274bd8dc2e4aa5)))))
(br 145
(br 80 (k 7 14 0x4e5334844c4a7d0e36346721b7432de422947d4f48d2159536e4e2dcdb5d53a0e22699689ebc4ce0c7b62c744ee92aaa7a3453a0f2a5ab297d757d24e99a72328f73d274658f71d62d1461a9e52d579d8c5989434c68a94a7a978c50a757dee66234c5254bb18aad93c34a58a3adebfded979990d8d8b7939b6d5) (br 70 (k 8 17 0x4c4bd13162c9c4c58b2124e998a526caf04a666712dd1b578b78494a9f212d71d58b4536c4d95ebd96f29d765154315daac46965544cb154929cd136e36314d136e4e286a2a6f55162a2b44a2d26131d09f2f2bb62a6222684dbd5752c90a631b4ceaa5545695598c853349eba6d9331772736e7ad515262aa2176af4bdae2a22598aaf9da9e2c56f53e62474bb14e5b9a24ed77450d7951d45eafe5d95ec529e5698a5d94e95176d59385796f4b564a295eb1176a298a958495921257d15272b258c74516e28ecc6370d) (br 151 (k 0 0 0x0) (br 60 (k 7 12 0xaf12157dfd6e3fded971b653d8f869098ed443550d8dd7c86a430b0db8e93d34531a287f2bc5eab3452561b2728260d41a595e3158e35525ab862c745698a4ac34d5939271365babc5ba4f4f27e666d84eb14ad36c629b64ec764297) (br 55 (k 6 10 0x3f96f1b0b7bdaa243616af0bd4356ec70bd3555ea896f3314a8e83e92b3da29b6214755149586c9c2753da08f627f324e5091b7278e94b31d339293352d2736daa16e62ccc3d922a494e4ac9e1a97) (br 50 (k 5 8 0x12742c5bafe439ae5f35484a4e6d92718a93cccdb4869e971aa6d8b716f25434d536d2e7f) (br 45 (k 7 15 0x9b2dd8942c99a5c18b39426f612e9b3166629c878d8a28a30d47497938c52668dd571285dfc4f4515787f2dd5142eaaa09b7af2428989643a178f10992a3a6aa1a2dc8745cfe6ddbc93a1623b275ea4a0db93a431d435254ba834f1165d98e4764e474432970918b394b9094e51b28aab5f) (k 8 17 0x36d6735ca3a529ec3492a8a274b18e99955ca7868956a9b69709d4b883a5ace9ea26589b6470952c61a3567a5ed5f42e4a2f63a3153d15e2de1299c9449d8a90c745f6964aace9e96252d3d2c6670d4b85ba4ea8a16af63ca8a169f36c4fd7c84a425797b2a527bf86b32d0bb79094e4c1af9b649d394249d3fa5f4a18a6da42970c14b8b784a668dc941ed8a5297b1d24e8da670dc88f44f96e242bd2049f2c46aa1aa91215eadd5e3551da8b1e1aa86d469e3550d8586dc6cc74e6be2874b31c62d5c529aa2553d62cccdb0d5568c58ec843e95a9ece52f5513d09d628a5b16bb454b88dc2c9792d0458a263463a4967a6d8878691d4352556856c851336daa24b1d43459d138493d9991d90b1484a426db552e51))))))))
(br 155 (br 94 (k 0 0 0x0) (br 70 (k 6 9 0xc1509b6a51214ba9a2649f30632a863a338eac525297a429388549ca51821c90ac1b1484a5e3aad16e6d893abca1294b7628a136d82d5) (k 8 17 0x2847510ac13449e9b74508d8ca53adc97d0c60a6c4ee7a5890e68c9d4221293a7aa1225313c9b6a515fa28c3338a2c85292528da853e2427d3aa9a196a5a4e9d8f4c11172792132d14579462949e4bc7f136b730ccaa18e84394657986c193b26c8b4bc748e8da753cb1489a424cd1784a7693909484f2136659fcc136c09c4f9327f3052fd79b649c722bc9f264dbc18b724cdb48a863a0aa98a4f245431d36e9aad090d76aa93a9a9e94d4ce520adaaa7b2149d2e6d890d5449e42a136cf2d5276306af2dd4fa5a166d89b42cdb2a74b9c94b5acdb9f96b22c9b2a74b2aeafced27848619b783265179089f5ad4d4a66725182689b61fcc7344c15693a2b52a4846b1b731242a16a83fa95890a58dd7d6d1866dc9c60a763a83))) (k 5 7 0x13352c84a872149c90a4e6db546d9294c489a4f5d12b4d2758b45))))))))
(br 139
(br 82
(br 79
(br 146 (k 7 14 0x4b4d7474988659ab3b475319cb4c282c5225a62b5922b52e3cb1c4492abb0aeb4d630d5699532d9d987570d32d498922c95192a1f49558a7a0e6d331c6125cbb26244aa65b4516e5490520a58b242f4f458a7a9d4de733f09bd04a2c44d16994550461245923456b1503ea628ea8c950f2b169931244952c592344b15a8c550d1d30e0b1b) (br 152 (k 6 10 0x9ca8d1128250dd49ca232f48c11aa32c55a4e56b2d1469691b97b5456884b24a148d416297b3d0a334e3632c316bec9286725a856c6c51ce52f9b8ba95a5dc6c9dce65b1d) (k 8 19 0x4744e53796a8a4de2a2153782937adb44139456da509a2bccde8ab2aba4de3a8291d416b6c5212469420a1a2a7f378aaba2234530c9bc24952b5aa143454bd3f28aacc555128b3982d846a865b4c974dda24dd8a0b19bc755b4f23614268c6d0a56ac218a6991665c74c335e726a821e3a39ab2a7c6d3b979151969ccb4ad3551d23b2f95d2450afa918bd2b5493446996a64db62a146c5284ad2552f6a88d2544cebaa1212c53456d82822b9d6150a1aa72a134469992c51a2ad8ed0c4593b475a65d8d720b3b2871d99933ae93b53eae476a25d4d558434ec2489a3151923cc468a48d294149d4de7e266c928499c15370d1a29af2b0d54468a6bc8e7232c4ac45393549d96ead968698615458acb18a94a3a5b95b4326e96c46133d)))
(br 107
(br 130 (k 5 14 0x25ea323c146b1245410a64ab092a44a920b723ec26154481628c750ce41a2b79291f2d) (k 8 18 0xc92ad313444e44f1fd462ad3728e5e2849ca8d233d91e5b81967aa094339608c925e47ccd6549e22c5272ad2869b89ba56c11ec449a2852ba4693b1fe7a95a92a326e68a7a95c45a622253e733d15b6d5259231d270b769a4e639fd4f16e9bcfe471513963a7e4f5494ed7d2dea78655f43d3245fafce4195856e43d326734503d326733f69826a7ed361481a0897d8c4ad4739273451bc7920d3f9b8a32ed56272a7a7ed30fea7a7ebb31e4607d4f72228c951e6d224531be94f4fd2f13682d309acfb264f25286608b7286a322617e86c124e99cbda64e64a192a1304ad1a64095725b489f916a1957394ce6f1d0939768aa350b56869c44b15aca35b853e733d525820951f5821fd46d31e451b245b91e51ab2ab928c7634b11a711d4f698f255c946995a63cde5f2d))
(br 99
(k 8 17 0x9ea3a9293d8a858a2697c753d27297c55424751b1431546cdc2dc92c2c7f568a34794e32d3b49da24f4fa28b2f2c53d0cb46d5b315088dab4c134511050ced27569773d15a8da233146cb41f50e4b542468bd494f24e5252f62658c8c226ac963254f52d2f49eab3159c8659168d8eb434c416e6bb59969d94f4be3737494af99625e9fcdd438727a46e869291b9bdf44ee7a92da52d8e83facc89284bd48b4c445414794e60885a929bcb496a3646e4f250fe46a4e50ea260c74a0c555a214a344d124752546c92a146111d9ea4ac13e92d46d4527a2b6db1550b242daa19e95f44d6d42e9222739424a8a371d2ed8a245a230e478fe62ce462cfcd127668cb64b05)
(br 91
(br 86 (k 5 9 0x22a91cf48aa37254748a8b19fa373727abaa3a9793ddc8874f52fc6892a62bb58911356132d) (br 93 (k 6 11 0x1319f8fe830dea1a9c8296a4bd1327b058ea5ab6889c14b5b0a62a1096a3b3150d0e20abd4b51d929424748a891424f4c353d3f44e464260ac5) (br 72 (k 6 10 0x23cb311fa32ce1dc8d98a860be43b4c7f2ad6621d1ed111b4ce0a25f254b505699468922a34e3a424d396a0aa1) (k 8 18 0x28a84c152f27a98a26d34cc89c9c448ca62966a31132c64a6aa0a34d054de7a4c54f969270b193a6261a275f2368f2265ed3d2f9583ec94bd3550520a893171a34d2d30d0912e9698684ccd3f10b4ada7272569fa2684a8efe4f49eb5482b16e216282d7c96cac8dd3d2f07f3fb196485ad665a3624a82d7c8dd3c8da3e57470d644d37494fa988ca28d12628454be2da4e4bd8c25cbe65a3685ce67e2f23291244d2528cfa6297efe24ed346d3fa784b8b67d0d46b3145e2142f4813588662a8c95996859ccde28d1341493a5a84a9f2b27a51a0b393f835cb51e832265885bd57394254650e66564165432f8d868ccc9ccfc4dda262c6c68c960a15944e92a114235292379958514944d3768de56d12b50d425989fa8596418cb3d19695b0abca36b6909509f49ca37311a3256985263660cac9ccc65b1d))))
(br 71 (k 6 11 0x2376f31b24e727234182632d8c39f906415567f1133fa2c5692515651ab47d1564a946c5648cb5096a18665a546b1113047b93986b10de39a8d3396846952cb4960a97) (br 67 (k 7 13 0x5dc9c828632ccab64916112c9415767f0ad5d962429a265a34284d10fa68c7525608c1444855891b5982c9669522576d312d4cd9642d3b1acab1a67b1826a8be9d8fc315154b4ab69a1646b2cbba7862aac3f2ec23ac5305a65d91a85b2c3155a3ea8cde12a51aecfe97) (br 63 (k 7 15 0x13b4fc931bd0b1ac7b0a1325054b52a3690a3b8951e477414c637aec5da163db0c4a9463d8d6859925db4c56aac4287b15a68cf4ba284891ec5d97aad3c8c12ccbd30c991ecad4a8d349d09898618f71b2660aa7) (br 75 (k 8 18 0x30c85b2ca7182659aad306ade4c969aec61a4e9db7689865c8d2d2da0a152cb28d924ea1644c639b8c334ca311a698c661aec1bdac98cec11364b151d61b2c7e2ee61a4f3d2724295b5924a8ec4cb14145f3f16b51a76264c128c53559334fd962accb858cb0d83ba8c5332d2609369a2d2b32c7e2acd3318d52145332d86354afa8ca732d0b12a82aacc3c794315a658a30fc932d9169db1451996558c66b27653926619f6fe28ccb11d62a6235aac3f27e2998c9fb0ede2161fb2cd312aab21696b0e9e5f0fa504a1325234dc65a4b050be4453f496275f1a65dd3d8a2ec5d8c951b164e45462a2b11304d5468a332cd3858989422da9cab24ebb1a62853f5393b5d94cc66f) (k 7 12 0x9792f8d89e9bd132552f5dc9c8b1052544f5d8a1215168d23a9292547491192b52ecab65a2214268aba3ec54509a31d07d0ea861c8df25608508fb2f104304ab50c4c37a55aa23a609225d9bc9320d32d3)))))))))
(br 97
(br 99 (k 5 11 0x1374b44fd2d4864aa491b509a3051426484ed2342c6c9ca5b2582c351524e21a47a929bc6e0abd) (br 141 (k 8 18 0x20d5713b5f0a0a474f4dd063b899274be5dcfc499924f0d1062a84b53266e9199c8b142bb828c54c5259085096a41a16734aa7c2650d20c5b9f525314d1829314964220cb54a9fc18a3f97654996c920d3e27d42870bb5b92d4187322c24b05428b11e56a62883324feb7afa3c2ed231233f96e54a0c418e7372728e96c4e9e60a41479484b113f2da469ba55922469b9773f05b953054292a9f23d42a70259663d8b75f24b4148d2d11d3f90e4e1069fa74b54a423d114e9322756e23d665854e949fe722d448a226a96e4c94e7f8a886a2a94d84b1548930590ea43585094e9527f2784a459c689f486c258ce42849f628ff152c2a9458d524a494b586a2a2760a285aab71974e895135296a91e3d9fc4963a23e0a7109a94aa4e6bf) (br 147 (k 8 15 0x5bd055f2d5232b72d25aafa462169750c9e6b86aaed5b42d6f3f14164abe5a9113553991a5a10e90b252316b2d5b8c96b9fc44cb142c4b14e58aed92354bd5584362690962975a85eac46a97b3d96a3c3da162acfe1fd7b1ac5a9633b16f0b2ac560b2bbac2ab56c92c2c97c98d50c53fadec62569d9562b15b5bd8c6e2ac99355112dc1ee5685a5c8616ab712ed54449e12ed544435ab6b72d8958d69db543565691ab6b7444e6bf) (br 153 (k 7 13 0xb2cb16d2eb729cd72462a451daac53395fab84f53164902a3b568631543888a929d9625c5a92ebb5ba7c2552144d96354c155a762dcc15d8b52c4d51dcc135d173f0972ed6e3551d3898a12e6ba12c52de82564c50d1af9065d87b2ed3f4bade0a2de5a8f) (br 93 (k 6 10 0x2728ed7c8ec552124a8a9214267a2d57b4109fcf58a4f44d1b5aa5a89f2d57a86c8c919aa1fc4f12a92a7c8f9c94d8492590c1423daa5e93e589093f9522d4a12c56f2d) (br 75 (k 8 18 0x2132b44d734ed0b0558f685a746730672424c18a8a92dcb14250b96eaca0a0a4ad8a494d5484e2455529688f60d7344d4f27e168b09ea222b958f6257435457348d1665925859cc589526084f44d5948cd5d0d5616ea8c8d8318a6ad525bd4c45b57436598350d47859ab2a28596e773f18a91a2654860ce50918a54cfd2d65839d0d53cd88f27c50f16b987f9187f89cfd5621aa3cfd6985e4c5068a9ea0a9093d8a931968c12dc44d6ea1b2c96a6eb4c2d3b9fe1c57e8a92a7a829238a91d2b298a269da4685ce67e27ea3a3b5324a98e553d446422a4b742c92a7a50a63572c65b7b05a9816aa7467544c19ca124ad238a931424b1968ab32c27c8d3b42c42e7284c4e7f6f252689298aa1290931345299694719240a8ed527655c94c12de7f63) (k 6 14 0xab2d4a12647b0e2cb1432164a56cab6a9969f1565717a5a95667196770bf6285fd7d05a1a168f3049295260b5c48c934c9254783da9c8f27daa6087b1ac68c2d6e7f)))))))
(br 107
(br 130 (k 8 17 0x5dcfd21156588c56998e5d85da553d2846518e7d14290976c551850cf50d42ce44e5214b67e63a3c21ad3146c542e7296a42226a1cfcbb47cbcad890a734344ca498a68d8d6f518d139868a7aa1234b111a9919446a250d242c51224caf57613b491434acfa32cf50d69adc44e721cc292852749512bb158b0265559604311042aac6c290a833969813e539668528da623e1739146c5638c5485762ec8550c13e45956539768528da6485416296b48d6e2c521a1ce67e2de5b25) (br 98 (k 8 15 0x84cfc7f1428aa12c70b75198f2727284a2a4090e4754d4fd1546aec564939793e4e56150d4d4c93d53515889824bc45aa49d28c2f93237aac858a2148992151a50a7c2ae22bdafb4c4547f9fa1216e4fa2a95a8e6615695a8e4e4449793eaf8fea369b249798295ab6a7ac2bca62565275752954488c25219e85ec9c56576274a393aac93b4c93aea459a6c91924fd145599269cfc55993399289512a408f23e95b255243ea133d8ad048a9459ca1292827d56a30aba2c4485956995449dc8509305a609e4fa8c2ad4633a2c8aa7a534d76b24b5b9f8559422ad2b6996e9f1833f1be6628cad214a117e5695285a64bd63cdc504a12b67249d335b98218e99cf622444b73062a8689cb4cc72ee4b23) (br 134 (k 8 19 0x2172722cc74fc4948b1ad0b4189fdad8b56d2b49d0baf885a77274fd7e2be5bccd0916e51c9f3621293a55852929cc549fa2a5ec972228d2b5ac8b4ed0bc391524a8b42efa25585456e6c915a324b1344b751a664fd3345976ab15992a8a8a9334a888a5e51c9c8b17ac74fcbb5f906117254e51514699976951d44bd769fa6645af49d5583a8aa32c4488a12b72b4c122260a551546cb48aa72324bf4a92b42c8322c8724c8d28c9d25ab1095599265d962bd60898a7284dd4196d296d15654556e2729da749524f454fc4aa7f7d45427eb7344c14e952368fa3a92b2d9285b6d345494988ea5a68a93a3622d31455964e99a2a14fa2a8e9dc9cc734d33888c74fe4b23) (br 138 (k 7 13 0xa134cd12cc92ada2a451b4e7a36b246994268a7c4fd2358d0b5f9372fd6e499114845ba4f3d28290c9442d82b8a8349648bb49cb742d56ad091b1d5a4445e4a14455b3d5259225a91aecd35596e8d12722c2a57ec7156bb126558b24ab4e4a27e6391e9f2cca71925597ead11a305a6959e8266b32ec8323582951228eab692525122ac7f13e4ab4da2bd) (k 8 16 0x14905fd1622b2a733116111511a28c942834d6653b04994452a989374b4952729ba15a33d13349f0aba97eb28a130442d274de9a60a92754bc2a67aa4a6e9596ab45f8a996a465bcc12dcd112a1f67a8994f27d2d588955fce5a64b5235d8bf4f5132c52d9f8d331cbb9088593b4ad0bb4afad32ac446d2c90a96997e55d04479825bcb64e49c93b255d4fcacc843258e2f499324a393976a0a7f5f09c8e70b2a527638b20735fc9c8b379772d12d63a429fcdc5b90a64823d6f2d5d91651aac9fc8d5b252629ba8650a7a3e93725ad127349a28ea27297982a11c4892724e53f9ba43314285a672beb4cab2fd379293732498a926166e851769f9569bc955b1d)))))
(br 132
(br 57
(br 95 (k 6 13 0x234632b4c927e1a95182659924f96e4ed1413aa6adcb186ad45a95b1d15a5a9a64353d2b56e29a88cf456c3593150b7a4a7b0504acacada4a2634d2124e69cb545988afcc52b4ed232929dcb61ad5) (k 8 18 0x2dc8334ccb16e64a16a322c4451b698d5237273193328cd326f1b58db727a89c9c98a1a9e997a48be65a6f6f26e9ea27af24e59c5f29ccbb7a6f8f5b9bc46c2b50cc63d93255d234dc416362b5775f2ae41513afa6f8f5b9fc939165d9a634cde354c0a2b1b27b6f20a6993c69d5c8a9ab2707ebb5b882adcfe1fc355058da1665976b743d3c388fe4556ea09274cc99a4e85ade5a2668dade0a8f16e2d91665a1631857e66b742d2734cde2dc8d42cd31bd27a78ab9aab729c93a8cd33f86f2166aadcb332ca347a5c13251c555a82b1c6a94e589a646c7b62d6e254b5355766384dd6e59c6c8b1625b9aa3091a9eb4c91aec4555aa2a0ac7a785b8c2469326aa7ad325cc72ec519a62631b4ad6e5d98f5fdf8a334cb72ecc706123636ab9164b97663d3f5e10babac6b722a82c6cd5446de9f))
(br 52
(k 7 15 0x1154ad1d4b418f372fd43a28bf6aaca50d15828c18eb151314164a6e4cd275057331cbf4dd8a4de3a15b1596a0b3d14d47465c152d4f53e226b53156ed10fa91851a26bb2158a4e8b1d7d374869a0a349d5a4eb546aad65a3167b3112b4b91b5364e51460cf493cc425e628aab28ea7b7d2628edcd924cc5454f94a9aaca62a2d7d7d5cda64cd3f227312e295d45595151591898b549eb065b0d)
(br 72
(k 7 16 0xab2468a8ea2c44f592c14a828d6e4c956589828aa350b0d0c14aa9a88cb51d08d11aab2662a4b4b14aab4436ba3aa4e4a95a9d12a5b5294b54d5686092b2d2ac4ab4c1a78f5e57f233261a156868ca4c92725d5a4eafc9b9965b9a664a8e6226294c3626d509f2c4b726692c28d12c499256da6a94d2649d2567b05)
(br 47 (k 7 16 0x955f9465396658a7c6aa1b4712d868852c662c910d4a92d435aa26f3d3558a4dd434f44f68241444c13462a42ab46084eaad6e6590d8dc748292a8a91d34c58ad4c922b232af2d8685766ead90aa7adf4528aa0a0aacc541c461a1a36a89831d4f45ac4d8a17ec53249d534b52c42c4311857e51a270d4f52d9885a98ab72c5a2354b521491a5b151ab11344c12c55a7d) (br 42 (k 7 11 0xc508d98f4f58d6f6f1425691a6096e6ac5434cc95f8b7324d528cb33f91e63c9c8291e851468d8bba78ad42cbb3f8cb2b43f946b32c46292a6a91abb4f89f478bb3249f2c448e2a62ab49d6389d8c9639a7150953251d3f8b1639a72711a55962354b156aed7e87) (br 37 (k 7 14 0x45cfc5719c7714e3b99669906599466f0a334d3f5b9fc339965991651a3c1fca35b8a33556a568a359a7c2b4475a6abb150d4f62a28d5722cd3ae8ad16a8588a62adcd53264ebf18a56b1c3791b34cbb28d6e1a651adebe47446d92568f65da16b73f85baeca319d1e2dcb32ecad24cc9638d346ccb29cb331c4158a6a92abb4f8cb34c4dd3b4a62a86a631b04aab51d3f98e69c9c6295a82aed7e87) (br 32 (k 7 11 0x9f86a2a96ad49ec14338ea48cbf414b54f992c518a1751d2dc93264758aab4beada4aa9a8a8a344e1a82b5427e1a9683ac544521a95246855695d28227da69bcf44de7b1509f919a664c343466e9ec758a2551b8286d2b5135245698a4293331435aa87) (br 27 (k 7 13 0x1a6c91263d99651a3cb1097599625688a90ab52c54622d5b4ed0b22b1b5f8ad315969f1a69392b5aefe49c7649d06344834c6c655d0b355118982b44c5b34c6746d3365adc6295ac70bb1ac7b226ab42cfe2ccb118aab156bb15658b4d0b4f8de4785d9a74f2375f0ad5d8c98da167f23d6e314ad638c92369f10d8dab469c744a98a56aed7e87) (br 22 (k 7 17 0x9fd166e82a3aa1b14ad13e58b453125b0d10b2564a94e8599659d5d2e1969f15d16196b729cbf8d8c5435314f479345a62b58f4f11b32cad4f90d6a90d4c90558cec5b9aa588d531593270d58698a9ea0b13047a54d52149d4151517ec5648ea434d50ab91b15055d886a631b32c64b553e304d10c94de7ac529ad5085255159197f0d5688f0c555976b7304ad15acb5d486c6e3a87) (br 17 (k 8 17 0x8f266639469f14e8d94647ebc8dafd3f0cb4ec5bd5d6f4b86725c7f5bd57345a62fe3663d3c28d3331d3e46d7e9f8b710c8b16ed31173f17f1b31e9f9f0adc369e474ad9e8d598a578b13e4797e9f865cfcd331d1ba7ddc32460c758a6895a314ad2fe569892d86d8c354e24a93b538c728eb72720a6aa2313095214d5414c5648629a25994e4a9fc8f162bf5d8ea18acb13d62a5b11132d54f864d7c659aa3a92a8ad044aa2b2305d92ed5616629ecb55a2b457d05a1b163a87) (k 8 20 0x4556e6591e5397f1b14e2ba2c65a164ad0bab93fb7a5c58a0ac70c7456d64af0268b4c16a9f2226f1fc9723abf698d123d4629d0d4c636316669f8ad2c4c94158f3b27e69a366393d4c50d22b4342d2b9dddc2fe362dcd169a7e6388ea86c54c50d3453f9dd8c5f9a69188ead445214c55b962649ab2721a32d41829056aa231317d42aba2bb3150d762fcbb13eab17693b244fb4d379e8ad48c5fcdcc926f3d8a84c527afb245f8c52fc954555a2dcb2338ea41a8e6493f23192659465bb4e1a22abaab49d5365a28ac55252d0fa429324e992324a35d521a68c92765b3119212ac14c65b0d21b136a8a1254c53446898a505494debab6d0d1326f3d8288f099d0e6eb4a5aad0c555976b730456b2d7518a15b3749e9286c6e3a87)))))))))))
(br 137
(br 144 (k 6 11 0x7d9ea62d52b4b51114f539a093d918b7304cb9b937ae9aac52aeb1a7ea788f18abf18a7d27a1f7222ce758b5e447b16bc9a45f88fa79ce832509e8cb62ce66f1d) (br 147 (k 7 13 0x1390c92fd239892aa48aecc491ce67ad50c96aab4b51829792388aba6ab142f22b66262afebe57d2e1935f558c95a8a3a16b72ec316565dafc9714631e165db24288d648aae822fc988fa5f98ebd2d463b15a7252565fd2f566162bf0b28b2b2ed7364848b25563256a57cab2bea7cac9f97ebb262979577369898a8f5735456e8a98c46470d) (br 159 (k 7 18 0x4150d48cbc86a62d55842b51e5090586a621aa5e8f649a2c6b6ac9bb2c919933b42cfa2accb13a64cec62a630b1b89527a86b5425cc728d96458d532676859f48217e63b4c86d44658fab742c9620b0d4c4459233267665a167d2f931146339163f9f48f2a87b21a6ab2c6aa0a86ced0b21a98a44d339) (k 8 16 0x10548d411635f91e415375065ea32ae91dbcaba7695a469b8cb2ac86adc9714262cf69e5ec62a5d5729e2d38707c97a38875f6aebfd78a13144356e7f0b15864a8694228522bfbf89eb551d264b1157869328ea0ab723aa79787f13255a9eded304a96b0d475a62a4b73160a5bcbf9185fc955da0aec8ea1a23d615245496ea8c34a18290548d4124cb762b1c69855d2264c34d54151daf85261a5e96a12234c354e8eb4d5f15d5e67aa8aae5467216ea8a46930513982d04a8a8234d8ac79795f4749ea8e4bea29c98a5456fa4c1482d051f331aa82a1a28cbb31d6e4deda1fc5054282ace86d3c6a96a8e97a82a8263cbc50a6286afda634c9755cc741453e0b0d859254bc63cdd23628c50c5888b7b5ac232d114bd7cafa824e60a8f23aa895158e0a586bea0cbe6745))))
(br 142
(br 72
(k 7 16 0x64d14b4a6e968992c636065699930d3452da28a13a84fdf42c4c169da4ab2373726260b264a9d05bb44bb2fcb116ea18da5a05d23cb24493238c3463a853d0b2448e3254ec151527a3e8654489f9123eb24b1928b11624cc161a85322544b130482993253e92d9884f96705234ab32493afe1a10ac91e442cdd2d2a3054484ca8692c148f68af40c192c9c5bc557e4565aad)
(br 57
(k 7 16 0x50a4a3451b0512182a6e969a65faf42847723c891ac7b5b93e5e84c52524e36b75f98268a748a915495924e51b4cd259ba5aad2866496a32cc116a82a8a5166e47c6d3950da22fcd328ac90bd2766669a73059e85355997a771b1a6a8a869dabe9cd149709cc1636a331c2f5a69dab664c9c2dd5150e0b3386864a4246e5a4ba6669ad5851d48598841636b750c9734cc71475d5142c59269c9e4a7d)
(br 52
(k 7 15 0x9ca669fcc4c118aa2a57512364392b93976bf25c49d1564aacb5042ad4fa304c9182b55f61a2d5a225628d0e9f0a32d67260976bf6285fce5634fd4549cd192b4c2d4b725d3b51ace4e65e2cb3190a7a23665ce57e1973917f1b4843793f3343cdc2fcc986a6e9e85a95ac192da4b889cc36a25467a1f5a292a430507d68a632d)
(br 47 (k 8 17 0x11513a8a98a5eb4c8aa4e4b8bd69afc929a769286908d331e72998bf8dcdc628a1ce533868a8963334567a68a4b054b44ae4e8a8bd275a64b9154692713a6891a60a1ad3be857e62b6a4a6289f68b4d6a2a31b25cc74fcafc9d45485921a64ba75152f4ad5b5250bd92b243248192ada56ad6d20b6a52acc84813058a98d0d2f4940d763b5a662dce42d4ad314d19c8c22d50a8ac6e6e16a3acc65a50c8d971606730d0975be669fa8ab8a2b3d2de4ca2a4bb4458c960a7d) (br 42 (k 7 14 0x3f19c4f24ea30b7494cb6991620c7923441ad52d51a7c4295a649662158b49c595b9fc325055450a4167e90ade4162a93a5ac720a5aa4e8f0dec6aee2c9622575f3252d9393d8aafc93a2a17a9f69925b490d3453d4960a09318d6f1b22cd313f339b91e494455935f28ab7a2a99cdc8f2668da4a90c158e1a71b2ac7f1b51522cc7092c6cabaf9a72708d27ebe69a0abb5fa5a87) (br 37 (k 8 14 0x2341bd465a9661fcc153af46390a931a68283fce5274557e4151e991325685a9925698a85456364dd3d9c99632c8addc85a1a4a9f1a6ad96f456366392b50d25b19154b5331fc96b1f16324d34b64eb714e46cbb32c60a2ac90c564a844793eabaf89d2f4ad496d234450e730d28668ccca1a733d4960a50d214e428c9d2b56e4f94e5ec6c32d1b4fcce6e4c65a08b698fe1fd8f3915a63a7b1511b2aebe69a5b2715a96aed7e87) (br 32 (k 7 12 0xd31dc7f23c972fc4ad8a5092d4dda26d5654b662869394fd4592d8c9ca42968cb4ada64e46998b6f456374f10d3152b4953d8280e58a9ec851b4c66eb4a5b3b0b53159269a5b2724a508bf2ac4f92655b4cc91326493e55943056290534c9f2fcc95e8b2a728aa668dcdc8a98ac956a5a87) (br 27 (k 7 14 0x22c6990a9f0831ed3ea31a667139455a6629bc4f8c67749c4f9fc3f996458a34fa3c304bd13c61454cb6992d9390562b1c1fd3e4ca5cb7a3649531b1a5a50d2b1ed5b4b64eb7292928a323c9f1fcbf2ac5b636adadd3a8a896adcbf27d7a2dcc94b537568b72668db245f98ed32869ea4b050ab4f92e5fcdd8a87) (br 22 (k 7 14 0xd1284ad15a62cc50d49422ccb9c90590a5a1eca8a53390fe4591e53dbd158dd3c2f4de3074f4f8c77713d4960ab491b4566e96cec4ada616a6334d9296c9c8da2a0ea9d454c513ebd6982756ed355846d27afa42c551493a8b254559232515496d25154d49434d5665ce45691a5097f1b4ce6e52450e665165e2f6730d13a62942a2a2b3d3444e562629a32582a5a87) (br 17 (k 7 15 0x32d4356c2fca7b593e45a56d3286c722a2c48fb7c6c4aca13466e25ce231eb62d5454554e92d8c6992158e0a96e2c8d96b16d5b4ad1bb1ddc4f52582ad24851b9ba5b3b15f6492b69a5b270a11764cc3458c94a3ab28d82882a5a64a9c8f31c9f2fd7a28e64d7c496bebf1a665a9a92a72142b72fe3699cdc4de72a4a7a5de8692c158a4549298ac94b55a87) (k 8 15 0x65b1c3d8b66591695b4c4a6722dcb322c8f29ede8ac6cb89825392e4cd3f46d254e521829254aed258ca1c84b7a2a5fc6e6e96cec494c5648a7a871b4ada696c9c8a91b2364b9772711b49d8aba951a2a4a8ab244cd1564aaebe13e6397ec52f4a49062154e92a744949f31cbf629254edf49eadaa4a4a8ada5a648469cbc314d1a1d14cb535250ab6998e65ce462906469a65a477234795fc6c4fcce6e4e4bbadb430c72266f49055d45479c9399794399c349cae250a8a8acf4a1996d1055ce56268c960a344ad4c65a87)))))))))))
(br 147
(br 62
(k 7 14 0x5058e4b8ad1d4febf24a3aa8a4692a8a8bf5ecb4868755698a8aa869ea732318165c633453b9ca8ed30c725ca734cb625925354c58db2434d2d2fe53ab723a2864c34d14f57a3a90a2f4d14a82c4b75f992bd1929d25e4a2645fc94855694148c91af4958a83d83dd7d6ebf14e5b97ad348c5fb25aa91)
(br 57
(k 8 17 0x49c6c7b42c355252c636518b3c6cbb42d6e6f0de3b8bb2363c976c9192a153cbc16cbb2be91a9d923251a7f01e4b65da36a7648c928d428f05bc34ad4951513125b0619b563612386a8698c6ef64355b4953d2474920e762b4833585e962ad3d84352a4795a46b5456ac576bf22a455253255ac72169721a9e9323a8d3133234b475a288d4285197ec92b52a2fc952145fa8249932ad9288506f4a90ac92662a234d33248f2541bcb192a2a3a92abf5e8a12b52925e9eadc1bd4ebb28c5b97651a3c17ca74349ee8cb21ef1a4acbb2b64b1ed233786f56d3b48eeebf0de976aa44b5)
(br 52
(k 8 15 0x19493264c94943891268a4abd1d4850d1a2a345ea544b64a2f52a42ab42b4bd9692a22242a548d64a471512e111558f6bbb4635d7c6d2657e2245fcc592255a691b543168a2756d2b4bd64ae6a0a4615b1bece5fb565a242b70952754ec920caccb44293a4a98ad30c53f8d5324953157669afc5690a4a93a97928afb2492cb4a0aca96ced3348e7a17792a2b4117ed322b23a183f98ebf25c2dc972fe5aab0b32fcc78d8a32ccbf31c7619c970dd2d55a76c902ba4672b18ce3a9064ed92d31592553d2fd5a4f4bfa393d64c8e1a87)
(br 47 (k 7 15 0x28c835baacc715f55a5c948f22658e2be96ab4753f92ebf15a9ea868da73230bd354c59cb4c86a86478a319cc7ada4656d4348c3bbd8796046323e7643525454d531636c90751a6648ea96a47450bf64a5485868c92548504d5fab64a2648d1d48518d1bc856495a68a562a494850862c8de69962bf23c3d896ad8d685b1d7a32497a7a56adc8f27a9707f34d7725e1a98a86bf6aa44b5) (br 42 (k 8 19 0x1066f13cb128612a6f11c4a9dd460dd3f278bd494d5698ad1dcd525576bf0f242a5e2b438b55255f92a7f0868ef495fd5b1c483106a32c5214f5253788d976c94b4d397925176c927b2308dc68db2d3f87917a4a895489323a87918d5a2ac5b18d927f0929ab81134639cac6d327a4552356a1a9691a244ab6a99258aed7e870438d695cb5563f8951d49d2f4d517a588c32d28e3148d3550d4b4b15da1d7e5aa3c264c9868ad32464cb541214d3928ad8a87f2fc8f2b57a2fd2334d8ac7) (br 37 (k 8 13 0xa633a364a946909bc29d92558bb1d539315a61054596cbc28682968c9539fc25abb5ba3c4e961548ad1d43555631a768db24fe4950d4b4c9131a0a5ad55d8831d4bb69afc5fa466984c9264eafd2334d7a5b886a4b1b4ecbb64b1c3f8bb3789e3248696650a7aaccb41be5ed35b85b9bc29cde875184eb249925ab7479251d44c8da40b5428c6d6a9569507586a346a92b150d34487f4aaf4254fe278995d946ad5f86493242c345b90aad11e56af58e91) (br 32 (k 7 14 0x264ab23c5d8991e4ca648ea4aaf5152be649254c53da08bb4e4c991b14af8ada375f64925285494c53da0850a936d4f46497a54cc65ad517691a14968cea892d3254125b239893d45492a9ea4a7a63cb4c9b6ab428d925592d495152555a2c4ea4281b54ec948cd32b4c128269a46b709586a4a40afdaa3242554669afc69992c75ea44b5) (br 27 (k 8 13 0x17ebb2b4672869db24af90620d5f92ab642d5ba792da4a864ed5b9ed6432523869aa2fe4b8128234d414b5763a8ce505232ed0654d4348d3b46d921bc8fa3d142f64a4968a228ea2dcc915992a7b4148d8a434928eb2d3255a4288db24d1a7b2d34c92a37416acc45ea2a428871c53d28d256a855cb4832c55a0ca368eb0d4541364aad16255a545d9465596ed55f8811766f21c5dadd1e2eec68dec92c45b9425fb54850b19697ead4b8c948cbd454852b58e91) (br 22 (k 8 15 0x91a83450952f49ed7da6a088d24ad52565a4f53191aec5898e751666292e4799c2d95623c4d18e3631576434c5357020f247aac62cec62aeeda0f24797eab46cbb11b2adaa9297aa798b2450941565315f93b46d3164a46ad29a8a8ea4282ad4e228de5fb24b14a83248d53aec64a22ab48cd313d5394629d2a50b0450a7a2e8f251889285a691adc3692a2cb1abb86ddcafdaa2dc8f25492b04dcafd3a2cc8f04d4492abf31d7a0b7cfa82114652549abf2844aa2a6ac8d5a91) (br 72 (k 8 16 0xb125444646969a63a8c916937b0e5fb4c60a23232ae88a5f2d1d68a1a6b13252a2544aacad342c34699922c52a428634855baac9933e26afd5b251824c88d2dc99568ea428d188fc68de42b252b1524a428b728d772b4b112a949bc995f91e09a831ac8f224ad63af44be629e897cb52356a4a0de3fa1c9513d4e14269a9d4629ca3478a12a4ad3044491e92adca360d2e17a3692a6f2042854e38ee492a1b8d09586a8648e7a9896455ddd7ed5) (k 7 14 0x15f48d4153492acb2d454573153325b4929299d0c5d8c668cf45f9a66486ace6d2968afb2464976d3106af9932d2b3238690d4b523a492d4ed3348e7a27323a1d144b93d4957658cbb3585e98b3920cbb698b1a6647ab6355253157628a5ea4aa78dd7d9231a64c955d176a3d1462cf68214e22ab4bd56c5f9a6559925ec9488a9a92d142ed5f53c9716e85a3ece2197e9eb565a0de5fc353d28a9ccb64731)))))))))))
(k 8 16 0x234ab2fd23111468fb2d2467525b651115365aa0a6e3aaf42885ba468da8a55a7f0d469929ba142fd599c97731c9cd6463aeebf4bcb15e90b2506f24da331cb19682c9632d4fd1b9290aad0ab32cbd699760dd5723cbb5f8639ba464dc3793ea319286cbc4a5392ecdebf8d85f89d9ea4a9bce67e2b49d28d3d085ce4d35748f4fcbb5faea518d34fe7a6f27a35947a39685b92e4f91f672be4f91e9fcf666d5))))))))
(br 141
(br 99
(br 147
(k 7 15 0x115287612f4475634e66ec553c504a753cd130e2a23ac58493f2fd47a1d249acc452cad8fb234bc97d1ca7a7817c83bcafc49a9ca14c84cc8cd32c5a213258c8cc934e1248c3aa6a53b25870d1419785bb150da39871328e9c8bd21a84a1c5d64417b0b24d1e9fa8d9208f4e90a56b259158869d1cc38992d4ec9dd7c62a4c5698a5e9930b5fc94db)
(br 151 (k 8 20 0x5b53924cd14d68a96a949d2f44e4bfa2b155922a62ab468a9a9693a5e8b6c555a4858b3b08aa736d4d55a53d8a1a7154e5a31d13264865b44a74cd5b2b653d3d5e1a65560a64d6c6997ecb10a5b6725da9e3b0d14b215393160a1231d21d332be1b4902163a9c91c8716c5b4fa49a6aa89be0a18a54b129aa866e29286a1c4561a6f6985ba6b0d2b5922f4d354535176458c9a0a1c935fc4c8ea9a4766a23b2334c9ab261b3117edb) (br 155 (k 8 18 0x1865ba222153956a126dc7452a3a84c944394689a46649b64cd4b28c8593ebf44cdb568a121299946a7a965fa26ad46c549695544ca7d262a2fcb15652192af4445094f851a7d3b1e6be4c509859092169dabc89a9542565211e64610948d0b4ca1c932129f5fb144e94a5e8bd486aa155584a58a89ea59528d23aa6952b0a149d508b8b328aa42854e50b2a54d234a6d856d13a5e9614850b253e8a7d2d1529a856889f21289a644fa16671c4cb0a14863a89a12b7629b705) (br 167 (k 7 14 0x1056cc935acc7aee435314f9776fc86a629f259052b95137915435313dcec35f2582b0c52ca78eaaa92a86b8c8c8eb6c868829871336e724a539c98dbc08d34292d5d87d4754d29262af54336c62c34c241496c354336ed24750d50d1a2db0d44e2347) (br 171 (k 6 12 0x4953386a926dabc2dd878299215e87698935f9b713424c314a628a5565434c45ba771330d526d86dc4cc3428bf30d13414db8a8a3a771330d773f) (br 175 (k 6 14 0x3631d515092fc325399d9591854b4e4bf8e955284c961a130d2b34921a84cc4a597e91a1661d0cdb03d2b35b2be0a618a52ee1259caf27242c74c34261a4250da48bf17686c24c3a19b747) (br 179 (k 5 9 0x1052bd2320a2128769c4cdb50cbf15e8484ec14c961861b24d389a62a19b73f) (br 187 (k 6 12 0x14152c91a969f2964694b508c9415077f34c8690b48e4a6f1b669abc61d4124b4b5ccdb6494b5cc1fd6eb5a129d9872536e0a50da650d2536e473f) (k 8 16 0x8366cd352cb6ab6d791e538a392a926da869f21aa48538eed34164a6dabc4e494a7292a1cdb899259d8db4963a0e28298abb27612bf18b5c482ad220f2f7b31eb8dce765b8928bfcbded4360d7391861c354385830d0986ae34956d31b593144db64944e6e6a59873b1498ea72a1c8d0b36f8e276849870d21b492b652cbf49a76c19871336e8f3f10e4d98684a765254336c5052d3264a6da868fc789198b9dc15092469d94b28d3684c3442d6d8290664b0d434c42dcc38299269c4cdb9f824a87898bb84d1d6b42cdb5fe1ca38af21d0986860ac33b5142ee76a2cfd0992837c1462942d332469862aef669dafc62a1a1bcbf929a293141424d1a3e0e26425154351327ed64261610b5b61aaaa9292c14c91928697b47618a15cc6f2fdb77f)))))))))
(br 147
(br 109
(k 0 0 0x0)
(br 95
(br 149 (k 7 11 0x3f0c32e30968e9669935a0a5a5052d3dd1c4253fa59a6a0a5a0ff4d21aa3a6586b70198961f9cca30e67b898b52c48f24a86a3a9d22a8ea84992b6121448d2f45ec54d54889903f5b8e26a9cc478765393241abd875f) (br 89 (k 7 13 0x92a12496822f53991a1c2ee463d9bc8495e4890e932463550e37b0c3150e5e93294a72b70c3929252d5232dcc38694188d7c57c671265eabca356886a53912be60d667264c2c29f91306165d90949457e4a7953d972bea5a3cbb86a8694d1c2d61b2f) (k 8 18 0x15b44c48a728eb0c932732309ac95419cc2ca5a82898a2a6a61c4dafafd1cbb2832f18a9a96a848a5b0c7d2474f26a9dc24355c36190ba796a8493442cc31b8c3c891db694e30d0b26e5c42e9e5aa1279212618ee27a3c37a76bb868276ad3266a5663aa6c248ede66e11553e46871814a646b74ee87672924258abc853d0f2342c91add2f86885c952f44cefa312386a9ea197930d395fd5f9b8c5109afae691c345ecc4a0a8f251229199256a8e7918a18657d7d2d48e1a42460c346b929352907b624a330ebf131d90d29d2514eb105ba16c920ebe9dafeb895a94c2485abc2478165c8f86a8698b0c19261add7f20cadafc4c9f7b2c248cd32cf4b11d4e6cf5f0bba5abf6d5ce1aad9091228495f52d870da484ca9b0da793b57cb751e4a435094d525988a5d1cb895a5dd7d2f8985bb0e873f)))
(br 87 (k 8 17 0x97d3d4112b8a889a9b416aa3a869154365aa1037cacad475bf62696a0886d2d2da384195a259bd4faf8a3a731343496ac4c48b2b793295618a5ae6afc367652d3122b13979392b54f163a5963254c49ccde16b522659858939b3a26632964b16753dbfafe6c259674deef8f60ca7d1d6e6fd5b4dd474986894e4e4b35ac349ccc65e495379d8d1a7e59a5f3951e16d31aa9a8951d49912a629aabb11a5096aad28a9a98a2656b1d292ada9f478691d2c66f23) (br 71 (k 8 20 0x1e428651ced9260b466986097b5f5a52db393b1ed66871923791a41ae650a5a69a4d2f192a0b0c2569c95b134bc276be2f71e17a9a8e906c1a5e4ac83a3a1656d2ca5a5e5896c17aed6a16a474a94e95ab1166870af944bd958c7134bc97a274105698c812cd629792b898ac95966370853196697a7e54a864318653ae630c6629cb142d2f2d93c50ca99fa56bb1fd921154d61a88d7d4731f0b16b2f96879166b3a1d2f0b58694a5ea2a0d72b2ed4792c4da6b7) (br 67 (k 8 15 0x137aca968995f48d0b30ece59cc35df1e6f1a6bd96615f86a629bb475927661a4630d23a4861d7d2398d9c3254134c77afa8f13378d315959ebe61a8e6fcf82ecd386a4a6fbfa9c5654b44ebe69864942a0d651351d0bbd8538be5dd654b598c92ecd348d0bb3d3c8e95a62857e1b6714aa7c8da32cca3166c32ce59b1e51a96a7add922ec53d1342c76d1b1e27add1a7f059b2a2dcb32ec8dbc8c63bb46a72661a326272f) (br 63 (k 7 14 0x2cf5f10d64cbd3712abb89637a5f2309564a26c3167af93f318774df0685a4613731d7c512f50b2ee66d2330ebf4b2564ad719fb1e4b523b7e0c8492252987673c84dd6aa09930942c85a9546244a59782832b2b563afad44aebf834bc9acde26b7) (br 59 (k 6 13 0x1632330c33a46279a62ec5dd7c276be85b4d2d48cbe176219e45d13cd31a6b13363da16a314769c4cde0a3379239f8d75959c1bcc15a93a52ac6deb70a114eb586a272f) (k 8 20 0x2f54dacace42e9689adc49a4609ec94dd23618418b649946c913d2334c27a2651cdc89946a0a6e698d327a46a753c53a266989e1f5bcfc4aa26106b75cc29ca3186931fa17370bd5b963239f99c27f8313e468985346364a829b941a3a16244a542da652e473f13f588c951851d7e277b296a0a6e968419475f69cac48992b31929ba1669913afe3c2cebeb888d2d4a55895f5349951dbc48d0ba5a274f5b97ca68b526434ece48e7e59a9c18c93539329186864adc9389cbc958c6598831ec418f79b63cc342d23b387925659ac42c966a314669c4cbe2275f30d0b48e6e2ce7913294ac413cd3afc4e9e1363dd64aca8d67b785ac35139782dcad31902469923d92661859adc9330f2a5ea7648cc34ad6434cc896723868bd88ac41ed6e49a8ca785d8f73f3363dded2bafade61c4c1366313c91cfcb3868c989cbd4e6f))))))))
(br 95
(br 151 (k 8 19 0x29c37a9a86941a5b5443672b78b78a8c92dcb15485b19cee3151524d1610d82ae25ea52b716aa0a6e53a4c5bb4ea3a6e6f14e9b8de8b0b72587e2b866c19169d84c4dd163b0ce5d9dce6272b724d052be69c3486c5522434ad455b61326a96222a5ed04b129f062f4f649a2d0f131161d8ee11a69c34ad4c421b154b15a62c54fa6d85ed554541515488868e6a59768ad3c8aa9d0f1d262afa6e2ed4ea88b319c95a9cfe18253a64b19a895d1da621b47166b386998b2b59c6f3729d262cc598ec7704b48c93a7a2c89e54b3b463ba9c898eea4a63414385e92643916515593bcde16235891aa8ed450b2a5b6af) (br 163 (k 7 12 0xc52d6a7c2d1110e53cecdb18a3153988a966dc7492a72152c5889b6c315e9d89db1545495053989db15612fe51a76a6c96962547d135468faa2b152515546ada82a8aa6a4ad530c24aa939a495a22d8a6dc4c2b4c58495e61845b0c476f2af2765dc261aa485bc2434d26af30e4a42452d1a9ca6a62a4ca5a12b71526296ec3899b73f) (br 167 (k 7 13 0x12313e619b75713e61ad66da9c4154b42d8652d1584a3a474d3919b689adc1ce128e89cc750944c5bd8152e12596276b5b8b71aa5bd7d861cc612be69c5498aa6462a269952b313c6295269a7e7606f1642b90f4b6a94b4c962af0c22b4c98aa9709115496d232efe88b0e16475b737) (br 171 (k 7 14 0xdb152bf96d4ee2a566226db0c6dcc42bec52d53b53545414e61aa82a8a8d5b464d34c219256c8d3b30e2a5b697092d649a766dc4c48d154ee12212b6ab29dc558657d3b89862aa238a6ac3579b64c5132bcdb549773f) (br 155 (k 8 18 0x8715a64c2cb793a56a2b23cf85693e499aa64abe5bc5766366b70aaab49d43ae282c8c935ace62f6cf96f32d3f5fb19054556f1554d62a92ab49d14b456aa64d36770924ab1839a7d0e57ed61cc879184f9667352c316125396b159dc745eaa221256a6481234b10aebd8590948d0e2166f15c85a1ca7499671aab39dabc628fa9697a1fc71262a6aa485a128aa96d507f16d6a6aadc1f52a6a8b2a4a62cb3b92d565815b53b2768ec545098a4ea3b09b4885b543ea4a7f0c2c52a46a9c496a3acbbf84c9aa5bb145e89d6acc622c331e5ad4b6192b67d3f17a8eb0ebe1877b9dc4c4c55e6188d1c5152a4ad89a3adb) (k 7 11 0x4e61a9586798b0c91a633b36c2767d3d8469a73b5ad26425234f84e89d379fc1ed924897a4f93aa9618af4c51d2a5b6a70bd415156cd2336e3a6dc314b5a5a2ab797db3848a10fe2dad4c5096a586a54a75860f669996519875f36e26b7))))))
(br 91 (br 159 (k 7 15 0x48a0a52c74a5a82af5645bc93564a29f499abe3b0d141bc9392a53a389154cd795059313296aaa8264cc4db20a58a4259cb14868a41535ac89957cafdb54d2b419e0a51b24689aa6495b712b2a0cae1252c53edec990aa5a73050d13160aa5c563a9888a9f51d1153e882dad5f4563aa69dd696189d22a4cae25ea0a414832193569947770d58a952b49475f898535a30548db737) (br 163 (k 8 15 0x1470526cdb1a627a9460593d98b8e0593bba9634f3f0930c58a0a284d32e2a2c17025ac6f2679f2785ab4561314ad49696444db9c9524151360437a664f36cb0a4b4b2a71eaf0c9279529c8a32124da264f64d39378d330d3e1470928b052ce95c4cc336d392a55f5f24a5c48d8295f44468c14db8e9876f068a35715155b82a424ada3899b64b6d288d3c554d13168a1a3058ea9253c919693460b1d8685b4c5c3c1462aaa9ad0461e56b3b248290a1cf2654a73371a2d3899b72f) (br 167 (k 8 22 0xd18ac74698d1284c582abd11216ada3aa291d4ccb5a494f0d08d86a2331282698c934cbb2e6b19ec69dac93b39571a7671db4618737abf05504c9336346d65452925976d395c4cdb10525f4d2f55f4fb4609d8297aa6ddd5f959b62971d18ac915f5258f1a371829394b51d4c65e42e9658a429f68c2a4d152525216c509c4f8290e4156290decaca82475ab264bd97a9a0ff054bd1313ebf2b2ccdb308536eeafcada315f82a169f18a292acc157157e3a4752144d315ea5a47509a6984db1a90945485d2c256af4762b2f23b1336ed222aa5c750b22a84a962e35582a429f20ba309f245632d6bbc760a4151d5de2690dec414bd8e945a09054565ea6897c56bf2b36d1a48cafa9ac988cdd43) (br 151 (k 8 15 0x29656d10d19597a96d549b992c50d1699925160a314ad14582b466e88c7414b2b82ab3492da29a9aa8aa715eb5272a2b445a69aa4a8b7928b338ec34db22a4e5415dd63155b3b1f731768ea575f1aa6f828a1314d1475392b66e58d1d1bd7357c2f48a17af35513256a3aaf97b375a8a11f459d2b538bd5ac345ea1ad1698a709326d6b4cecedba824f0ec5e8faa0cad926dc4c5e9aa1aa9ad049a97a8eb4cc9898bcc7541514c54d4c9888af1969b15e43b4ca4a8b2316ac9869b731) (br 87 (k 7 13 0x5694b28e2a32654d7c6293ac389a16a12425194d5c51da587a28a8ea8e2a2f59f57e2613ebdd55392b616b50bd68a66424a94e48ec556fb588998c4b2276baf9554e616d32e25e90e9092558a2b2318a2d6afa471d18fb5c4cc33f8509474917ad1b894917ad1a2c14569a2db) (br 79 (k 8 17 0x3197a1ccdb82a943e8d14546898a92c16ee0e62794705529b329493c7ad6455051fc4960a69962219463fddebe6dc74416de5343fb0f0529a1fd8723571828911a4ce69dbeeee39052c4a30a33fdddc7af89152d1534c8aa8f3f0915f5acdb8e90552a121458299cd3244a5bb97c4161252851c163a564b14153147434dbc51a0a7fafd8c4c509cfabe484b1b7a6c16a62c148296a7f3b83f9dc86414ce24b05909b6b4a22c3) (k 8 16 0x36c899b67320a899b71526692ce4a928cd30c582a46649a61b79f44c9b3793c95966279a7570db378649426f20a4699cd3848519bd2219ca34d8919b71d28cd3528cf94a4d9bc9e57cdb9882d9dd6919d1161dbc25659dddb358e125284b484a589777166b3d8c8748e3a5a5116188eecd7758c41ad256a228ec4c42513b58dea311d58dab8291d519354451d454a989cac5a656c3226619dc23b7b70d938990e61d9c61acebe1ccc35dcd1e0d0b2265e50948ece61a4a3b9675fcf92b14dbbc748730c4ac968991d2b6d661d7f1e7f))))))) (k 8 21 0x4442bf7765d55998d3bc933b98c557ecf45179a2db4afa976328b590b3d562a96a9a1aa5a97a82af296d545ab14314fa5e93a96b468a44535accdd5b0b528505688c567762344ad316f2414a2c8d4b34e1b1d12123b99226aa2d55a34d056891d44521628add5c49a47671a6a751e1b4f14f4753b828999334e69f670bba7d5d4786d244d4a982a1a51d6720a699be3a516c652d37506b2414a38de4b22282dac57a790d1a6a5a6e9a95262ac68ec15272b26a34ca7a8b238688ea1ad388cc464e0a9b84f18da64fd2b10d2f5a650a0b671a7470bf37378b55cd3749c4c9b8b6b54bb4351d2a542db)))))
(br 133
(br 107
(br 147 (br 134 (k 6 12 0xb7324af9a69192f55e961e529228a74f07da79841834b6485bd2d7e17b69645875f5a6166c934cbd2aebe2755f2acb7296bd96c9469a5a91b444289190ab12f5825bb0c2dd2f28f5f5f9114be4699) (k 8 17 0x12f44426469992a2898b4cab36a96da2ac4dc9789b695f5a623d2f64956a5ae8ab2648f304af156b703ca65a664956a54ec942829ba969924cb75f89dd057d4dc4b97e4d9675f6484799d56ad0fa4c986296c394bbead2d312f52d2169d053725e90a2630b2452c3e2548f2747257d6936afe4abd26e2acaf2dc9ba8241956bd9289ba82bf2ad5b4d2d29ba82648929b444ca55b92f4ca769d25e8d26f4d6292b0aba0c955b35053aca96979565b82fd626893b52d2f505116496e55c944257eb3cac2ae4a52cc55a2634b59c2e8e72f5ecb46091e56a9e9595d1925596ead12a5fcb49097ebd92860afd5952d21a685fa4325345378885997e5b992558e7251665fd3e5f15)) (br 105 (k 8 20 0x17d52c9444cb1192c592a7494a4b5d0628fa4a8934b28ea78ce478f65bafc42982b117eb7c4e4abd05ea54c592d554d1254ea9b3518aa496e274aed858131aae97ab15064b050b5ab29dd3e9616f4f3065689a62948478f660c95314a6be88860a2caab454f97c342a4b11621f4d12ce5ea50b71f54a9d0a560a564a4466e49662494d116e9d234958685bc952b82cb43254153c276972f2977d29ea398a4ad564a9a8a3c953196855d3551d332513ab782c84929824954d82c24688bd324972acaf294508bd1a8a0dbcc246b3e15e52c948da5cbd1e25ea52cd824343e90a1f54b255b8a2c962209da165e5fc4452966c11255eade6f15) (br 99 (k 8 16 0x5fa764bc94a1445230bd5f94dac8c1536972d1413264a628a0c952d48d7b2124a62c244e5875ed6352d094b485929392152389c1413f25555494352e495114251544d2164913508326964bc960a44492abe475714344d23abd9c91830e96c948e4a24684c960a3152325b2524b0518a82c268f5f0ad9285fab264c954d9c94b15a60afd138aa0a10e8497f1512f2508b3455a5ec450596cdc8690d82a826882ddbc8b2b2734e4a924a4ed6d56d2d639682355a88cdc45d0d0d50421d5a8991e82b442b593258a94114b1be0a11c26a7d7f254c6432f) (br 87 (k 8 14 0x5aca7ab49295a8f10592925a7adcc129f775344154127c55ade56a585e962bf234a105f8e64ba3e4b052de8f6f27248d1311f4fa5d7c5dccebf8b15b8c12644faa6b7a5cdc5062a4560a86a4a265414968a26f1548d2552531a5aa2495375153b9685fc953190cbc608bd2956e18a5ea3c5293a84adc995590d4b51a4552144d2d508c1264b12cd2e344498a51dd06509561232ae5694c247d4b50d46adc5e9a29982d5c558ad4557e2dd214560a4be5b63) (k 8 21 0x29622af8beab0a55593a8f264a111e4caa44fa9e15f64c451ea9ab42b64ab12cc4c8c288b0c31986a7890b2492a1b2d47b04558de5bd9f424559a25e8bd5fcbc4164b4704aaae4b574781ab15152f4486fec90752ac871befebf22690a5aa10de3a90e498bd65592325424b54c84a355a14792afd434dd57414a14c5134bc5697a82c85094c8a1234bf608ab2c4a92cc3bb0cbf272589664e57e90a648aa1a62b04968bf57ea6ad4b84f90e4b8ab415092fc97a7897a3a6e97c948aa1a6297ac12dc9e25c2128f45d3d374bc6197e4bb0423c9b12c8d25d16b3ab4b72d86095ac9234479430515a9739d2ca19324794282aae0c9266aead2a4b330cbf4b89922a82a5e6e7f)))))
(br 99
(br 147 (k 7 14 0x30425aa52c4bd6997f2502c54ad39297e96a1a5049930d7b390bd30cd18683caf48525e4a1631359f69a6f2552a2a911319697a5fd5f52ca32fe2a898d18687f4dcb72644792e1ed354c9115eafe4aad057d6251a2697a944255aa4cec56a769d929258a92530d792361a24a869f492a1a615eb24db) (br 151 (k 7 14 0x13962a5b3722a86ced491152b50557c954336c968c91e50592892cb68a51686a4a7e9c9b6a512590cc4554c552541828a0a465fab4c94e62a1a3399aa4a324c511641532a0ce68aa890d344a09a3159f9b713) (k 8 19 0x226579a64bafaa099211e434c55fc4c9b2be0b2544482c8c92a8a13657a8232cc57a52a0a2de5797e56eff253467661cb462857a824d993255ea5a8298721286a48ad2754d9298a18b2582c248498630e1a4a6624853122a62b2e266dcfc89a4250d4d36e7f672621872d8698a8297f4e49b2734b56cada97310a52f65a6d9925fd14c39294530e4615b5698a82c95238492d4252336e7e8ad7c495439da46908699928298a56c96122f586272d325d234862630d0d105436471336e7f570bd30e4a94a9a8285fc94928a55c596a6c16129f857cafaca965f9b6a6c94bd41529968a597e82cec57ca35698a648ad2bc9124cc95fa0b0930c3055a489925b6729ac4e2b37)))
(br 95
(br 151 (k 7 14 0x98ab6a48b31f69ea096a2cc63929b7271aa9a89ca648b1319c95aa3ad469a8e45d3e1a5552d19cad243470bd19e8e488eeb1c9e4a2474551e566d8aea9b6f52d0512ba29a62ab4ba7c552d9babca396320a8aaa3372c66dd1d5e1625ea9ea0935a3a6e1d96e95ce5a62baa096a69adcaf51e7e1927726b3f36e4f13) (br 147 (k 8 19 0x4cc349592216e9595eacc55354355a51891425834d132438c94552b61a1228f311233726e96cae9ad528a6295e9a8a2d74bd2b46a92b0d4b4fa51535435321324997a58abd6a1aa9ab4e86a5a6707f6adfc7112d56d3144daa8f21a62add865152da0ce46aa5a06725ca31b89b37628c589896b54c54d6622974f28a6ad7464a4696b0e1b1117aa38bd51e822dc5ed1e5a54d599b95906728d5e4397b19c5361d1cea51c578ec4f14762a1a7710e23ca357d4d0651ca9a7298b55152f5224c579314972bc4dcce4252e19c8f5798c98edc5054b3052d43922a4abe3f86757946b319352f2e51a265792d2f4a3a3d4d5a4b55f5fcb70a33a922435067707b28f2ea795f89d4ec62821b49692ed533825d7d774788f51abc378d52571abb9629125b09141339414796ec39582561a6a97a9116ec364c94db) (k 8 16 0x33e2525aa5eee5ac97a7955324ff094ec92a5a9484bb54fe8a9325bb0c4c5169aa2b1325691a7643a8e6d95d545452232d0debb90f1512544d15c9eecce20aa6ce55d1aaa6a4a88983452b32db584695b2b63c618d65590e4bded964953544d292d72d45696af1254ad2957a768a915899154a5774ed132be12a31594c6724965a3548aad49593ec584855672d54d515898d54b50948b4c11ec9ad665a5c5065691d1c8aa5a98cdd5e52415a94a2b2b6a9964ae93614c44a515246da5698b96abb432534d8485562a4550584d848aa9ea0aba82a1a9ace62612351d7521b6b6a99c2cea392e676ae4c9bb274d08ab547f33dfc4b94c9b9ab4315e16ad54b92ba3ace8f1428a8978693759d4716a8aa5d2acb0989aa614badd873f)))
(br 147 (br 109 (k 0 0 0x0) (br 75 (k 7 14 0x1824c94b245216a95b571824895a89962a5e4c29ab545682558a5a62c321ab1969a68f2522c695d5d893543266aaea2a86c4486ce4a596243c954da78439535915ab128d21b78aca42b78ec4895ad191e2724258e3c16672c79224f16290cad5e4e4d55367eb7) (br 71 (k 7 13 0x95ad52d25a5eb244952241a5664b4c559924be5a7f05ccb24dc95094d51524a86a26569252dcad41d2d6a4d51552d562d4d14c44195a55c942f7472b0a141956c1a96c39685aa9292a4289a8339020e96aca5f25d1a9289d1c90cac59a7e95d3da6af) (br 67 (k 7 13 0x96a4669ce446942910ab1d94fa98a4a467f598e6ad20c35852a26a32df5e9b8d34dd23a7896a5ea110648aac7619c4b5239cdec911468327841922b7264489060d956a34bcee5fd2f3185293248b4d66af) (k 8 16 0xb14845668213539887132c66e9186493e962f4ab48cbe1bc3f13da74f1359c9aaa6cfc454d549522435319c8b509b5aaf4ab6493f56cbc4a92f4462a6a8a98ef2525a2dd4fa9862adcee9fa0ec64d52d12f55e4630e5b0d0b51e45ba0c91a5afa20c91af8bd57e822cd9d96c968e0faa492a44d8b45111356624aa9297cb5351a637906afa6e2c65a4c5572517a5896e88895355594be5b0d9c8a12beb53473724a1aaa39686aa8e6e28ebea0d6428d91559425a899a09a6950c12de5a0a151aaf2daf8bd9bac4b8a6eaf855c9446cd683134865611ad5294b716e6ab14c12f55aaf122272b530c5aaf55d53492d145ac56825c4914e66e0835a95aa359d4b2552f96897ad4a315eab46860a9a97c552d4345b922d550860ab496ce6462f5927f))))) (br 151 (k 8 19 0x13153cd31639c861e72b1a8aabaa32b59da61326f2ad2315732e72d39f9b71317a48c26b57a7a2655e8ab7cdca2a6ea69dca7ac6aca26b79585ea1aab23505489372dcb7c8cb5569412baa6a9653d4b8acdcabab298a972329a8aa6a86aaca5ac689a77052628694f21a98adc6acde564dc9e4dd66d336e724ac5867295ab6b195a24715415612c6aea3c4d3b4c4db9f8a7a0b471562dd4769ab22de82276472b2b53b16a69a473136e4255c56cdc92a6ea4d14db96abc16f15434285052d4ab32d0d8aa4b572ae5ba8f635444462a92d2cdb0ab929b72110d65a9216ac5196a15252d9b837932d32d64a6dd1492a9e53d2bab8cb17a69997159bcec90cc55e9f) (k 8 17 0x25a8ad2c2cd2b84a726daa74f0c5399225290536d1161a7cb793ea31059caba1254ae130528c4e60aa6a2292d64db20b13abaa244d0536e8a16251a0b095153136e5a13e55d559589f57539a7986a2c1487256a9c4e2a15a9cc95134a4a7aee92a6b1521298a8b2da5abca2a9a28d6752e2a09791c54d528aa0c162614982c4d4f9c9b69a856a570921258b0e5298909514db4c65b3f0a3515599293196925356122970953c8759e2a45626d3))))))
(br 147
(br 109
(k 0 0 0x0)
(br 137
(br 146 (br 105 (k 7 19 0x26cbb0afe6e565d835d0d95b1627a7e35d7cbb25adc08f35c504fae384ad89526ae2ebe57c8fcdcacafb375b0d7959ad6e6360c5b9764d9ec11e68ade565d9925392b6dd3f6baac2d2afd6e7ed198f2f) (br 100 (k 7 17 0x4890eab1772f30c97a7e5f81dc96ad8b567c6f2fcf618c774dd7c22b5f63e564dddd2f399762ecab33adc1375f0c526ebea09ec872ecab5ba5c55a5e2620a25eb132b26ce6b70e72f30cab15651a5cbbaf87d4c521a0a9cafa564bd5f55a822ae965eb5c2ed0e24cb74bd7ac7) (k 8 16 0xa5244afafcad3f0fe4ad5f8f30c57d4c4fea6d71123169e9c8afaa72b2ed214e55e538ad4e5af4105e93262adcc3958b71fd3615f2b4e4ad5597610d9595a5dadc2ecad5bd4c9330c5b97661d1e9652cc32ad2f0909ccaf95a724855a5dadd1e264ad13255add2e15f959365dadd2f2ad4eb531c989aeaf82debe7bbd89ea829f9575f54c28c97afd1c932bec30a09cd6328cabafaa64998769958872c42b6beab5d82bd7aabb4f4728f7705ba3a1d5f0319075f4fca32585192eee35c8725ea6b712b3f95e2db0cbb256909869faa6c4aae96bf))) (br 138 (k 8 14 0x12b2570915ea7d8c585374acc9a985dadcb1a5757af8b5325862fc56eaf713259b918ad986d72b59b325634af263450d4f469a46c8afa5ad8712c10a7a6f57918a597695d5ebe61dfc4aebe15a3a9775fb090d15a95d8589a98a9d2d41325266185fd84bb1d4913259b918b0adc61926af1765f92264c8efed50eea98b9cfd8f4cd53123a9e6cc75d85868a9eb37232c341d5855d04a0b2523c58a090e699925b98f9b18e69ead3627f3d4a6b72f) (br 134 (k 8 17 0x52e8eb8abf451a691cd45b9562b35f17f47a58c1649a61794c94e68a9e5ad14c94c547262ad91d5c4f59255e96699612fe4648cd3578d348d4e4a53551d2330f26247494f535c484cec33d4d6fed50ab2ba55986a7d2d7e53d4513353e8b5f4c5922b6a7993450c9a2a97319193352d4548da71130ea7846aec6b1ed8b1766394eada6c6baac53b26462bd6a317232d57e27eab26c9faeda6324bf62ca7d6ebf2f13f61a9e9996a15b9fb4663cbda739) (k 8 14 0x2beb751cc30c54de46a3ce5610c74fd8b2f2729789195e69ce490a72c10d35eb1a54cc7b6a63111769f98e2acaf4dcbd8b452d416a9bce4c94acfa5f55d15d989f44bd3998a536d5084eb324ada69f94b5fcc5124a93925254db53114298992b7628a9ce529a48a3853ab4bbb0ca461a8e91cc44de46a3ce43b8c69fcbe7ad50bf5b9262bea7a3464a74ad559861af232acd32fcc99784bd47b6d04d348c91d2672266a3d24ad0bba0cf4aecc453d3364a8e5a657610c3576624a93162c4456b0a62a93396a94716585254c92b45b9563f91e5295e5fcbc56942bfb540eb612acc534585a09a691ce56b35))))
(br 136 (k 7 15 0x23aa2b152d25ed12963a92a30daa52cbf20c951565da765fa9d595cc53d0cac8afa5d6e8a286a3d94c529eadd163a68ca72b2b3a975ba8c342b485b294a5e8add2cbf4bc5fa9ca5a298a6acc4a28a2b463b37) (br 156 (k 0 0 0x0) (br 132 (k 6 13 0x29e98d2cab4dc34b598e8a79a29fb14a5ae8c529ca52d6ca15b4934529504998a8a5ab58996d0ca4a6a3151d436869bb045461a9ba62d514317ea895a98992d510e4ab061b61) (br 142 (k 6 10 0x564b4b1b5b15db8ad2aca6a5a8afad34f5ce8b0d1454ca6a1774556d4e2fd6b490872fe929e9a24fc53d3d2f31c61afe1b43) (k 8 18 0xd714269ab6558b731cbf5d8ab1835b6b8c1505932f1615692264b544bc5f53d3f5d8bfadd2e5f98e2dcbf4bca7a5e4a97ead6b85fd24a0cf5934315bb09aa56e7b3713d2c54b2fdae5156f2fd765145fcf5352d59217745b88bf52e8e2ecab14e3e96ab708353a666b9227b2145f8d717e9151d82992a25d95e4ccb560ab6ae1ae64a8f6118a5a92aad15ac58d633ead256965d28a368fa4ea6a62935254c5569c49a98a5696a7b15a488d36b98e851ae56992a3a964d6b61bcd129d7655b04a29451a6fe15aaf3a8fa1315dab667144a91f4ab2fdae5153156cb55268e2d31548a665e64559605310baa72fc2bc9b51d315d8ea1c5514c55a64d849996a3ea8e64d5daa5fd4f0a75d8ea5c55abf992a3cbcbfcfc9fa9ec714e5a986bfa1c34a18ad3567b21)))))))
(br 149
(br 107 (k 8 17 0xad17655cb49e89dcf48d324bd30d821573d1a2bd234c55b95727a68cfc9fabc53a4a68a12bb56c54928af4e8a75252f8ac74609325694b34d5f1633f51e4a34e5e4965b0d09c8cf3f61c4e67ea3dec69d5c979cc9fd2c9ba4a9cabcbca42bb5b85e8faa2a7b3942533050bd31525436ae4bd57435a71122a30286adc2ec732bd6e51c54ad22b2116f33ab84351534d6f575442deaf4551d33b5891a768ea833f485332969d9099f93f99d7c69a4299d1e4a654ad475252be9ba8e61ccc92c262248d572ae61a82bf2969b8df6f092cf5059197715e773f9c8af14ed326ed150414ed367d6355ed64152334da23264b1597c4d4d) (br 151 (k 8 20 0x55c31468942d34d55e48d142b26d95f34ca7aaa8aafb7b0e5d9559fa971d27b394c455553049d8d8b39515510bf9a9522c6a2aad8aa899c36e6ec3abea895c9c952a89dd4757891abc57b155f18b45546ae4e57626eabaac6f699150918df153babd479f9572bd474789aa72549b6b1abcbb16257ac655b4caf9a7571a69ad1434c919266dabe2b3f5454e2d4a7345412c660c549babea2923456aea8abc4e55fab90548d41a2aa2bb26e56d294f67224a68c56c65ac8ad8d47a2aaea8b4c5aa826895957c9cc14bca4b553262b3f5bc4c62ab24e95a88a3a6da6321) (k 8 18 0x53cc32ae4568aa89b65ad57546429cabc4253957dec4951584a3a6dcfcd312122b8336d5e8497f36da754ca9b4ea3ab89c89f535de962bda65e5552f8af15f4b37a6655c91b4f7e1b75728ed32d688a8f33c796b4e51136c91b1e6dd5d3352c9aa3ad3a793355d512a44ccafabc56be24648ebf152826dce51d9fc4c302bbc555164d455ed5e9c91122a9aa4aad26a82a4a9d5ee128e909245396982dccbacb0d4515f3b11657c342b52d59e864687b50d8aa881bdddb3312a1a974f30c675bc242dd6730e862dcc592c74db9f95f0deab915afabc2dd3b2aeaea30b589655aa6afa8d6f63139a9d2c2856eafa76d336c5653bab8a7c8d5f2acc3b08b0c8e4a15f48d6e9dd5ccb355258491d4ee4256541282a8c8ca8cee726dcfe261a7135ed4b18954626829511862dade133f4b68ebf)))
(br 151
(br 137
(br 153 (k 8 20 0x69aac34cabb38c645a1c770b1558c75733631d1cdb14956d4f29f8731669d1d57073554c928ed62bcb0aed56af8bb69d9c558b3a8e871f5a6afedc9ed18471bc6b2acaf15e67192338d625996239cc37aecee3246b26c52936bb19caf376324bbadb4e7e56cab2ce9fb4c378672b56a259ccc66dadc318963d93f1dc55d9d765186768c55cfc63699b634cb536d5ea722a9e97a05f23d8a5eaac6f0bd28b0d559769d8ab1c49db5d9c31917a3156ddcfda60a919d1e4349d5195aab056ab2b7a2d67558e66f2dd92d726a26c4d4677326aa89be0a0af35dac8b56c9b1361de6d3b09da94a92c50e4592c5711e3598cb76984dab629916d313b699769a9bcb7649b6c7) (br 159 (k 7 15 0x51d3520a9a9a2c735cadafa315514d60a91935a09b69d2aab4a0a4d505a09b76321a0c5ada775d82a6a689c4a0b2436d23339573b9a62ad4161d5f414711b638c8cd33256e13652aed6319ca334c499b6af5395f2a46dadc379265b9f44989336eaeaf5f9053254134cdb638d5a2cd328268941448ba9ca1b5b1565296ebb19249cedaf15) (br 162 (k 8 15 0x16d26e9196a5fb145db5c62b12a9aae5dadcb685097b375052362b1cb7cd4558f6cd93d4759616e630eca735ece51d6f278ab29cbf2ed160d66f2dc68a6ccb4ed8ed336c2ad3b32d5e6d8bf29d5735c629af672af5336ec6091ab9b6cb94eaf35d1629cd72fc45885a9ace6dd5d760aadb4c536d5fb1abc57a9c6d976b7c382a5220cec54d63a6dabc57b5ede4dcb7b3eb1b5c346ceb1adc3b68c5b98cbf0ab2edae8b698474c92dda658712326db87246414bf4997a64dbc326db5736d8f15) (br 168 (k 5 10 0x15a5fd54576926285788b69aae7d3167b054d4828a4c15a6b1c74db) (br 171 (k 7 14 0xd326e6a8c769992a9cf41ae53a2cc7698d3aac34c48c74f5a65058b0526eaf9825d8ab32c934ec62abebb54c6336d7e2a54e2a6afaecdb5b862ada4996eaf82f8d36cb6abf61156cbabe6d9655e2fca136cc92dc6496e6ddb58f15) (k 8 17 0x53d410bf62941b6ce45b62a4e58b6917eb689ea0a5fdb62b5d0715d4d18e89aa8253d9c8b5d83796ec7649376b82deaa8293a9aa1a539416bd9c6dda3505ae53a2c4edbb32c8b64d0e06bb5e4cde5bb1e722ce45aec9bb5c68c74434d741535b3916475054353563ce6ba31c63cfb4c35cc71ae64b4e7aaaaa6414c934e6a555614d55f36d3b9b82d58aaa937b6a6aaf35c5597e2bc3b35f462753735eced30bd62937326da9a8a4e2535b59b623a86962d34dda2c79cdbc53f0ebb865aa737126a72836736d5e414912b4a9abebb36d6e59dae2aab3aa73718bafd05461ae8b698af35c554c9506da3466a7726a59e6e59e0a6b9925f8ec62a6b530c55b5355794e2bca96ba2c6b8af29cd7b3aa6bb1559ba8264a0ac70b71ec4e6b94e1565e97e5db5ca7458659168756cb763b4c9bb6e7363))))))
(br 152 (k 3 5 0xc5354db4850d) (br 107 (k 7 14 0xd15c4c124aa3d145798e2dd35315764b4af55992474558b65dadc5893a6496e53b05a7331a66489fc95370b3235a653af4bf325820e2449a29ea6ea1af49b95e5da94c55b892ccd4b4fcab0de68aec4697e9ba4aaf56c5492a1a5155b4b4316b28ea8b3d27b4f159604b0d154769c966649537abc44a5a7e5d9394ca4b05) (k 8 17 0xc750d374e44fa6e4dd2563c545ba869bc144cd39a28af9a65396e63cf4afd3d358a8b8a9ec394fab92256a73159b862d16425146898a9b933a7cf42ed47a2a66bbc962234c99cd55752c2dcc7555154f8ce488bbccd76a3d145da8f3f1a260a226269f2d869216d971445255548aaaf4f4dd21524a5a8a9fc34dbacabc61d4e688c75d42a3716656e5799705999399f93d3146998b1192882c86862933934e6e0cb6394f553442d6c5dfd6eb393f658b769d67ad93f2bd4e57c992f50532cb4a9e68b3f5b6397f3d2866658715faaabede5bd6b32ca7e1da7378a95b59c7326a489566734c7d26a9294e65b1cada964c8ce3eabe1a15eab1d5b71d))))
(br 153
(br 107 (k 7 18 0x2bcbba59630d4dc10a5696f0d5889ad5c5dc5b9a6a9c24afabd7c4d61a63d3e968eab29ec9453d3d4dd3f2b64b151619eab290a3a8485bc355e4955f4dd6b37b044ee4a33eaf28aabdfc516d65baaf5f9b865ebebfcecbba38b718257b149bd455fa7c4427a98d149ea3a90c566ea3ce46196eb58619dc8baf95e34cb72be8e2be6e16ea3c967f13) (k 8 17 0x10520cd325a9747036259a62fa96578df9b0af22d3fa398d6b19655d255160a64cec64a0a5eb0cdb15952e625998ab9ac2b3a9e30caf2af4b223678691155e1290925829b62cf0d5653d48414e4b0536e7f231054d909243154144158aa89bd966d862c74bd3552518a58a634524a4e53f8ea8aa7aaf050adcf53f53d65575558e97144505a2c54b5891659564e95a495118ec248ea2adb5b8db12eab939354cb2ac245966a93655e3c65d7cc31aa65b1f4723adb578a3b1cdb55e9e9fade2737))
(br 155
(br 150 (k 0 0 0x0) (br 137 (br 107 (k 5 11 0x52d7b2aec11836b2a62c663916af2fd6fb5af61566197eb7dae973913b90a629aa3b11) (br 99 (k 7 15 0x5bab4938a9150ad4756e5892721b5b2c62952a891d4168e314de29f4b0a133aa269b2c9b18a8aa0a69abd3f5b97b15f6b2de46475052f5866dce46293b5ad2330c246a125d96a5adcdb8a8cb82d5c6295a68a6218b391a3458ea6a849b711) (k 8 19 0xab55d5f26c32d86a38b751afc22c8791a76474d157d4f2fd6ed31566181867f9cb2c4e4feafdec9b5b853d6e61ce69624645eac5b9177bab9b73f0a59b73f34c659b6bf9c915416c20ab52cdb5bc54909b73d19705ab82dafd1d88a5c5ee7e4d9466d82acc33faf6459b73f28cd35fa9c41922568bd2b51d90a7e8a8c50a362aaccb544d39c9b655cad474a9b2d9b04762a9cb2ea627353b3d8c8e8a7aa647505b19a76b9c89184ded3f091318ad474d64d49ed18eea78ad2449c9ad1da98a120c912a71dc7986a3d2c4e6a6b38ee1229c9826aa9f6b585a31dd8f54d11a5a7e9b1239c92254d5f4463aab36d6eaf))) (k 8 17 0xc150ccb17b59cb15b996a1cd4096b4ab4b55f8bf254d72b70634eb3250af5ec3092f3f34d7eb38ad4ab5484a7619655c243e97b451a73b30cd75f89f9a6bf4a925354304af2dcad31daf619ec5450cad32d8a27ead6a8c34ec9eb5e2b21063cf68b390bf2bab7cfcd3a199160d599289ea43392fc9f97e69a92b39a3438ac74ad956698c5544d315e92a128aded7e17f1554509485ae1973914f9e97f1511562aaa9ec858e162aca7290d156527690acf1505fab49d84ab325abc442bdaaa1a4a658cb04fa72af23597575b9ae27684a8e8eb2d39273256391d6049e9562d9394dadcb0b0284c945b936d59fc148a9319ca7edb)))
(br 107 (br 137 (k 8 19 0x10918e84b3ed313b9281a68bbfe8d53126549a691986c773c5fa0a9196f9f9ca134b1265bd8c2c64eda72192a238f0d390a2a24a559a739454a095aaa87f92a2b2117669c8efe1868b2ac2dd0e388b734e4a5566234cb75450591ce4304b76295a2dcd35564b211826196f155fd5c2a63f55b1e48d535b93b48cb7a3abc414d34c672554aaa0a69c96ae4ed4555431535546974790a2b6f16f9ca1288891c5505abd9c92ace52d475053148eae2acc34ed238aa235f05ec8e2a90a7616f1548531ab923414c51fc5dadc326462b6831517ea5a764b935559a7219293530c6ed219d95c494d16fcc32bd4c569572a77f230b6359162a4519773b34d56918c52a498a42993058777141415269198747064c8d5351e9628cf628d565dade733f) (k 8 15 0x2ae94ab6a3cb686ad1323e92a1531ed2e57d5d3f51d5b250c59fa8e2b64a24a60a5caf31d3b1d17a2b4bb29cc71426289e5f8a714c7d3455b3fa184f5212fe7f435b890cf5555267234c69accaf2ec4f54b4397ec70c12b4b7a597e5854f9ecfe4a5fd5f4fcbf27e5dab4b715a2b686294adbd8ad3058a5496f25abc542f6699ed4b2ac9b2ee864fd3d287479c88525463a751d0b76997e57838949d8ac53b585819f96160559abce52d92c14ab84feaec1848c1568b12f455976b72b65a26aa2d5c516af5f51c2ee973f0fa2dca9568a2de5915a5832d17663aae16f4b2fe7f1592c345ed8e578c51c4a7495a615eba95996a132505baf48d2b65a8498b31276a8a8a4ac36ae50cbb15196a2a90d5e9f11)) (br 91 (k 7 13 0x4150d36d4f484abc24829a66d8c934efec78d3a7a1313242526134321220b3d8a943416426d869a47391924ba0a69c945dd5c18e4669b2cdb8984b92233c2453e963d9f4d3139424cb28cd325d222f57163d4734d5f0ce4b9ec4cabecb3ec4c44cf6658d62db0d7f3f) (k 8 15 0x504d318b525a662c944364b351a682c75310d324d515e8282874cafc57b4d8b2136cc30d392a2261c241ee22436aea19968e9b68285457f1318aa48c592c14db9c91336d059081d4a53155356d0d61414a995b250d326cc592a271184c8c84a429e8c32aa9d987218a9254360a6d84c8fa9cc550d1961974f12c569965fa18a7b05612c64aa49431c45ddb353e8658c95230907f555476a93b9c89ac5596c336d7e2fc5fcf4354cb127572757f0d21b0523adb578d532c69c9535474aca6a648c54d52632646559b614e37a74d532cc961ce452d774ed26919566d88ea64cb355872124228e61cd4c592951b0c2441672ab8bf9299622c4d9266755c49b2e4619c8f494cb197233784299c8f55c5eb05866db1e273f))))))))))))))),
(br 135
(br 139
(br 96 (k 6 11 0x25215a61604af25eeaa5a5416cc949a8650c63b19a6bf0c3a3865a0d7314ed33788525526b125a928d354ed6379932f) (br 103 (k 7 13 0x5dcc5351652af3556cbcada869baa6a3935a889aafd61a4a5b1b162c292f5250a9a8b5ac53a4c5512e74926b194a52acb196389321aebf12ab14bd5a285912b4508f57d1450a28f5928f89605795259b2509f2e4bb2b43f916a12657e264bb3c935978bb669351bd47588a72b4c32ed06d5) (k 8 21 0x565819aa5b1b2cabacbca89358cb540aea3d0c73236c324a8da4d7e1174324cc35388db0d5e29cb58c694ab44d5295fb55a63552f17a6a90c979aa515d94946d2f6b88d3549d3344f91e6b95e6d0af3690c429aa4e99a5f276a4a867b65cc41ae5fb2cb0a931b4952617ea19aa8cb0c8b24cd7186a1b2c6a95a44b4d4e1aad31aac354d435d9310bb98a32a4da52dd58a1cc5254b4a1d6519cb8564931becb314ecd52c2a4c9464afb3525e98ac2ababb194b71a2cac4aa6bba629da6abf2ba5ddd461aa6a1d2d59a884297a629772525ead0be3da96b9986cb196a997661b565230d1b2eccba3cfc2c65398cf60f6a751e863992650c8324d764bd5e12b2550caca6b2f6186697e9320cb096f97b0c539265da8f4365a5c5dd4fa99266cd27a193b27d272774326253a878312e4fdcd962b49932d5e106cb4bdaf5b)))
(br 151
(br 154
(br 153 (k 7 13 0x14d54ca3aaa666da1933fc0a4e51d2dbba9b61372d2981696ab7929ab28cfa3a966a56da98d762d2728f1329ca6b036d29aaadfec25cda4aaad37114d33cbb4c94d8d8cf65d2456996668cb4b8f6354ad67d12c9858b549d32c55702a3ab59e526ef19) (br 163 (k 6 13 0xcf32ce1a5a93b162e6f68d9312a696c313f49d4b4b587a319e98e0c66d6bb48bad85099fa4f13161679a944b1658497899195867f5313144c2fd124bc26d343) (k 8 25 0xd30c344cd350ed2de897c9854cd3bca1d6725cd755e7e98884d4cc3a6aec18c9fb0da327f1350c4e95a93b4c6b9a7af44b7a224a21cd1334c9fb0f2644d4364cf627ec368d1350c5fe4d2e50e6254cd3a6a9cbca3298a125855f53549143569aad8d96d22d35327f594dd4d52543ba8d75dd378d993968b4d4eaecf29aaaaae4fd4d5552752d2d6195589937a1eac58519538ce3bb6eb39ae12d22cd36a93a5795a66972a76ac5699abb18629d7e5de4d124fcda6ac619ae65a9cf62ec89a86a726e93e4d2e30c7b17697bb8a9aaaaca86a4ac3695d51b26f2d6789d5d4b6c669a98e84a6aae52d554fc93dcd86e18aab0f4629aafaaac3c99094c6865655f4de279717f50d49b28acdd4ad3d9435ed2d55d9e52eee2da22755bcd65199f93f5254b55e638d35e0d51ecadb4c259352d55bc96550ec2bba626054b49e9b83)))
(br 100
(br 98 (k 3 5 0x6d22429caf6199707) (br 146 (k 6 14 0x2fc770944c9128b2a422d7e29d8224e7f22cc156942559529516d4c4baa97594a99457552ba88733d5a5d9d4609425488b2a55a5d9f4539525788f559865db34ba976d299abd) (br 58 (k 5 9 0x284a927454b345f90e67a3290ab45daf4579425e93a4a55bb50cf5697a6195295) (br 42 (k 7 15 0xba98329465712ea60d24336eb31175a4a3298eb466ef4c0a9666931b2e745955a4c9821697a2ee34b7a9693d34b7b1ac0a4e66ed4a4a524a44da6e944a4b4d25214c6ca168d32ed7a13a66d94bdc6898d942d2f74a65) (k 8 18 0x17b4d1166693a5491a334e234ab45499a9924ec10ad30cab2f4e65bf6e535714851952559c08ab2fc225163f8694eab6ba182c3a599b7509918689dbc94edeeac08ab2fc2c912adaea4e594ad2f59bb5061d3549b7949c08bf2b6ba30e96668676c445982bf1f6ca54e94acb02a599a4fd3752c4e8fa4697a668c1baad349293190ad24a32b4cc469c86ca0c1a4d9519276a5cc521d299447996068e22a4459b55a13d276084a898ab4da1e9272a53a66d94a4a425254b98e94ca25292acb02a599a2b45e92b751b45e92a9db28b7dd5a50f38152d27a68d4469025e87a4e99a2de94ad25c692ac949c08c3a5dd4cd4a85d692aca3298a4e950f4cdd6971565813377a2f4cd2eac0a969387a66a55c5ce8bd334810e25655a4c98295c68a4ab294b03753358dda894acb495852128ea5cc494e374a2acd2ab6ba45)))))
(br 163
(k 8 16 0x132a92c4ad1726292ebb0a6a6283a151b1529923d7e9b13312cb63997762d0909d161275f8673350c631cd769f0435daa6399334da26a709759c7721c39a9e66c188f25e266f1525f8b5afe26d1913c1844afca7176c125ca9998c12fc95a9aac54d7e5394360d535c982254a92142d1d54d1a560a044b4d8b9304d512e3bab57671c9f94f1360c4dd4d432a556cf0655555d9fa1221495112c5293550959fc944ad344ecc5324fc84d35554945fcb46294f191659fcc5aa4fd4d355194b63614dbd94b2ee7ea993f73131bdb6e2754d5567e4fead1e24a9b0b79aa654654e952e5822a7a5262cd2f6d58a719ce66797e6ad3647dbca904fa9e135d1ab66b6eaecfe0ec304fe0f7b62d4b46c9f8c64793f7361b0649cc3a187312c39aad279987763c60d9cb4abaaca633f22e26cb)
(br 172
(k 8 18 0xa16452d2ea6aa4b4d55ca6d545d9ae65d2c93cec2551a5e9753552546d2b5e55ba696b4aeaa5ed1b56d6b605c35767e9b86512d5535676d31765353b27ecf14e93a7c4f9eda655e4ca59a6b79ae2f2b2cdd9ead853cb52956e7e52d6fb4d4c5a49dcc54e4c4d55d99e525534c56952d3b2d2aad36de5354b4ec43b0f65d5896b54cd2129526ea5a76a493b9892d90d97422ab4d4fc5beab21cb8a15a5554b5213571a155a6a544aaaa854949b90ed508153976bd9496535490a4aa6d542975590a4bb9646f2c32b6ddaf2554b2aaa8d236adaf6925e58f9d96754d979bc4cc8a4e9b9755a53798aaa9286599e69e5d6141eb743)
(br 181
(br 55 (k 5 13 0x5e4539aeb0a0f6fa4a7627e9625dbf29e7ec360c23c9fa4a7ed327713) (br 46 (k 6 13 0xa4a6e9da9695b0d5334cbaa4a7b1566797650d3f659a75b2ae9ba9783191a4ad2b0de42ac7ba9b065253b8993f4eda729) (br 28 (k 7 19 0x30cd30952a53749d868994344d966b9a6a7069a9d2a3b90c539aa629aca1aaea5e5c62aec4285a6ab3d8302fd2b538fe952a58625d3e5555767dbca19aea9a275b1824fd1b1963cc1cc162895304c51d53a669073057a495aa81) (br 19 (k 6 20 0x1ae93aeccb1a67b137a4aa629c8f25ccf2ee86a5a7ec305dcc141eda32a565e92d53d95972338d60caade460ca5863983f91ec327d962f495355a613e851824ca546bc94f681) (k 8 21 0x22620e9ba4f6561a9c89ae6a1b2c5948727d4ed335ca4a769fa86abb3c60aaa6a99a62aec50d576793749caaa52951dd4e55d375ded44fd4e659a66b9274dd764fd4367e8457555a1abeaba979715f55e7e54e96a1e34a1a6eafaaea5e0c9294b5a6aa41e937904f61aa69586d3193125d523b9314f9374ed5555d9f6f2866baa689d6c42581312b0d76921a7655555d9086517a75182c5968b0a132d6a9495e450c2561928428aa3ca34bd1d5950b960a54c517a89c96528109fb0d2a4ad3f6790e30c39a36ab21cbb3189932c8f3555230e9ba0ea7286cf2979760c9392f6f56d3e15da4a4a968d390d94a1a979724a96e34a5e0c55d6c60a0e4ad535c5956793f6f12da4a76242c334e7ea5ca50215)))))
(br 64 (br 217 (k 7 13 0xaab349d53466aaa8529a4289d2158d69450d4e57d9582285329513260b14aa9426299b251554b632d532a4898d5a692ae893da53b6069a32b4d574d584a5a62496d25915e64a2bc532eccb60cb7976d5b2ec6b06bcb0d4334e422bcbb21e538f) (br 226 (k 7 13 0x839c431596aad34491743063fd352a7b05ed960ed293f2758a850bf2e50a13e83b4d1330d2a62b043169a96c6c335963898325182508a92849d2e50a3a88ca85213046093aaed552a4b59a0b9a6982951d4cd5872a41d1b44cc1628a1314cd92e8496a32d5) (br 235 (k 6 13 0x177330ab5d9966350d1309fb29aad327e83adec317619cbf2a52d12b295bd86225254fd5ba19555752d0af66c966617f4911a4ed85298989527475215a627e9bcb519535aba1) (k 8 16 0x274bd334235822e8e26599a4c9945e9d4549725e8c335cd3304bd4e99a850b9658a6b0cab334bd388ba8d85e9728dd350a0f6a725cbf2e4af27cc36095529290d35329534ab498d69692aea322b74d57642948c196b1426d7744d7e5796f65d8d60d79619092bdaf2514d28632c6aba29ccb266122fcc396a4ad50af608da5099a4c8ea4e850c255d465212a4609735527e31952aa87160a742849d5a555a4b350a18632cab4e9734d172851194852924294a33555397257b0432ad284942424a1a6a652a32c891970731a96a42a6a64c144d8a302a4a84910c14a6aa2bd0950a545254296b164a50d4b5344a98a5c942a6c6496a3292c25aba1)))) (k 6 11 0x7fcb9374ed6753976c18654ac4ac9f60a6c5392f07b7b0c26e9a27e7e9db4c6094b5357652d251359f65cccada7f13)))))))
(br 157
(br 131 (k 7 13 0xaf19acf35c52daabaa66b2cc427ccf2bc64ab2a7b22c335c6195e6be0d2a35ca9b3cc3588c53064fcfe850c327f4a970963f8c324f075d2a57f290d72bf1e60c9932caf30d3f27186564aa9529fabb29153315f8d55554d5899b2b) (br 106 (k 7 15 0xa719a9f956971623ca7c13f9761d7728689d5d273da8e29c53a7d1615c9fa9a60a9d7719b4749d5625ca755d4d49d26bf12a609334c4b5ca52b5f853916831cd335892d2a4b16695389b3c4659e27d2b9892b4b5514a496a27479f913609274c52ba6b0c679522b499afcb144d4ebba6e56e4ed3) (k 8 15 0x95b3c98afc999a66498a314baa6aaa92e952aab95f99f4d097369022fd2a34c96a6aaa98b61119484db7515bc985669ac7575367e11e6d56c5f9ec29ec66984fa5cfcc612f771aebbab75f51c3f29a570f6631bc909624eb3d1617e49d62ad48412d7e3ca428d232baa86953153ecb29634e42594499164fa8ead2746b9a6bd2c2ab919a6e950a10b21174792fd132a94b51c51d5a51d164f9295ea16ea1149f12d5f8f28993a8116289af6aa052b599221d35470c9a6dfc4849151d374ce9b75147b2aa35717ec1919606eb43253554a8bf2acaf35d8ac1)))
(br 163 (br 148 (k 8 13 0xa5a26d529c672d66ab3cbb0bd31433ac6d5b58a49736adae9a4fc176d5b5b3f76bf15629c6761976c10c1b58b7abb6b6794e55976ad126458d5305862fd56538a730d768f262608934b9862624b982bf2c49392e954f8b1926b9a66bf11a5397479564b116d29cee31c4d9ecb0be259534388f27d362ee4ddbcaca135d33e97498974fd5d5bc5750f672df591095474a526bab7952bf2c65ed63b78e654ac5862c429d2a5f96261dbc5f962a917eb3ab35d678935d454e0d675645d1e44fac59707) (k 7 15 0x16b58493d3557049a26bf98b424c551c2931585519fa9b25212b1a2698a9b432c6a6aee176a5a7e7f1b09fc65274c513b5aea2c2a4dad852d664cc64a5d5254c776296b3c9467a6925a18478cf3f2965dd3636c308b98a7e53913226934b93f2ce976192724f3117d3f25d3ecb24a60e3612db5996a1d9d7544d2e1631315abf59d52152ad5d91955caba8664c94a492a8cc6d9acf)) (br 148 (br 103 (k 8 14 0xb14652b4a97e9089acfd3156d374cd5b4d040afd42beaaa55572588a6ccd310c95f9633f12a58cdd5a2ea64a54b144d83250b1d9d591e456553c0aba5dafcb19f8a79585d6a2aaa9b3522693998ad4ad7f0fe6ed517757ca735d86498b12fe668987726689ab66ecb16ba88aa8c32beea951535ad63aca1c69aa62eac4a9b6ad2b0a304adaac866e2bd7d324a9aa2aad9c649e44990264afca6b1ecd896a9ac66707) (k 8 14 0x9b27c5c97a3693e872661826aa5c8709b99a7f0749afc09b83a4d7ea70732a60e4b9824fabc4b85fccd498389760b5c9290a6a8d54793e27d0ebb0bf608bf929132fdaa16344ed6ad6b93756d494fd96ab0952c52116193b2d074f90e579334fd56305072adaf5f0854defaaa89b4dd2b4a8bed358a29f4954d2b1754a8d64392bac9633710aae95224258ab2a76fdabb58aca42a7a9cfe0e23259e0eba9929510753972851956112a8999325608bf44c18295538da548bf4fa4c26f754a90e899bc20e32a9d2a43a2658c875357f5927e3d8da2fd2f356a85392e49c1cd75dcbb9af4b16290d7d8344c4c535afc9c27d3f5dcb183cdd96c3)) (br 153 (k 6 12 0x9fb2cd72bed392e18fa8a932550d61b39515d52546d43537066b8b0a361aba592d454d24aa6d26eecf32629efe959495464aa697f5dd6717eb3b5e3753) (br 188 (k 7 15 0x34ca6a366594f4fd7e5daac95a2629ad2ac2a4b1b7d6e5553264a49519262afa9b274dd9621d2b35ca6a7f378db0c5dd6735e3642551928c0c6d2b4969a29b253552f5329a4fcaab7264cae4a4953789a3258cacddd974ac5652a56ac695b5ca4cde3646d1957d96cf) (br 193 (k 6 11 0x5ada764d7f5d56155d4315624a65d454361cc4b191b496a632d57aa957a191b4dd2b2578111356996bba8b3c95937c0a9630e4f4d) (k 8 17 0x196a735cbb12d4667e4ba622857da689fc9561534cb46eeec32aea19194967e24c9f288a73d92e496eea6d4c499866592532dae30cd72628cb2d4d53d7c96a3257d2b55d43525378d91b4652b50c95cddaa4dd965659960531425499285892aaac95314b51b5d41aaa1c0d648d9969bc4c8da76a2cf2a2899ae5d925534cb50d1b61893b0cd734ebe55cabd0d4957c8daea89d459fab1766589faee3627c938cb53b0caca26d335ebe2ef1b50d2525d4da991b32cb3d0caac944dd2b92a9a659774de375167e84a1a9a4c498c953f5854d2969ba7ea6b2d4346d8624a9fd555754577678cf19f132a265aee8db0cd7afe5ca8afebaaaea195108763d55a8c952d4667e55d43495534b8d5464a4aa31b32c44c5135555a8a93256794324aa7a86c3157a1b3e638d)))))))))
(br 132
(br 151
(br 103 (k 8 16 0x508854c966bb24b2b07b26536751329a8eac913351e5a90850cfcc917669d752d55d595364a48c734cc47acc4b98c3aa7e8a28465428bf2f3594b66aad2566496f25d5d1568a514ea4284292e674b66a9d136449425f8c93295a2ec8f2fca72b4631a8aa15b23324ea11636c8d6b5645d2050a10b475ad591d4328eac9b2a341325592ebb5894e51d594d53e958b329d022c50a12b4d94eb1669121a699cb46526ab0a5b195691a1364c956bb4ac9f29d82d5) (br 107 (k 8 17 0x20e91b15350d34cd3f217024ccd36952e0f637b14854d64e2bede5d8325822e932955d491ad633b14206ca4aaeaa6a42850a23397e96cd75225ca3c9cbb14d485494a90a66ca4afd2d19d8a9aea7aa5f17a2bc648de9f1b4bd628b2d255953575429595acc9a289f1b481214619929d2f66a10ec94d56b51c938ce5195e331466197d2b67192918ae4f8c34ccd313ea32ecbe17a56d146497b653143a4fd075345d52a2a98aa2b243252aa2a056b267231984f97ac5154652668524e4c4655a428af629a628c876489d27c9b5e9654d56228c9f2f5862f4815d9d412a36b1483a9abd2c4f2d295a312b0a6ba5328911a6951d47d14657a4660ab493af5922b2ad2f65b250ad274a728c5fb0651a7c5faae8e27e83ad35344cd328eb223695da45fc64511772d9a8a7a9a339ed3f0f64fb05928b) (br 131 (k 7 13 0x27e51a9747246b5a4aad0a6a8f252556649d33b382ba8e7ec913b518a357a472b1472969fb266693a7c5ad235694b49c4095b334f895171acb36b7b149d64b2c64ab6a3892a8ad5caede119a3cfd2e2fed5b0653a7c9eb4aa6a4ac993b0c5656b1be5617f6b568ad1d45ec9592d3) (br 95 (br 149 (k 6 9 0x5fc53a8669b04a3857a9d4719d8630e873f0ab30e8e5bd47abacc9fa6aa792556545b794fab93f5bd574668f23) (br 100 (k 6 14 0x1272ecb285ed956d2cb5d92a6aa2cfc2cd32569977726aa2da42689f93e3b9167b11e4cacd2a368fa468b31b55b4d1965694599a8e1ec57b7c8c49d231469f4a84d44d1ac1) (k 8 20 0x1674ecb322c9faee919821824cacc47a8455986a329f5249d3346d895bee22848dd9c378ae439dcb322d220b333b0c3f15cab028b32c43f15c632ac26143273354b1086f1468db0c872ac45a445e2acb3156d53047a4fd2752d1b23cc12593f1b4975dd23304b34714e40959378b3ccd975954346d839ab1e5bd83b592d28567266a1a2e8e266618aec1cd44b06b71e4e2b9bd8f5ad6f0a39294245d1f6e26653b073563d6b18b60d4b9391651a669f93f8dd1f5263d355ac5bd2799ad6a1d1f361cc8b28cd346f1a24e96a32d54d44656d2face9d9821e5329514699b16e29f0ca19532488ba21c7f0ca89a4a891327929c9162962508993e89913e45b150a0ee45b049748ca744d1a66aec928a744e8e44ede9ea52634bb1774719935565471471248b4ee9a2da42a72469ac4c51d42968d3253389514296c94a3c4ed6ad))) (k 7 15 0x9f27a8cb2466a4a62d1cad16630cee2baaca9ad5215254d597448d54ccc58ca7a56aec469766495ad30c56489fa4660dbd1b1834b9593e17ab330cab2648d11ac131448cdec7a6aad5d84a89162dc4cd06e4ca7e5652594ab421c8b2655a535234eb2456aed96254ad235a6af)))))
(br 157 (br 103 (k 6 11 0x54c30557a39962fd3d3360f332ae226ad5552e25d474ad3e5994e162d5274cd45cfc66abc6a8b12164ad3) (br 105 (k 5 10 0x1552452627e6659a5613ec125cb3538cb57c9d4f) (k 8 18 0x4fc2853e3544fa572527e4fc1c4fd0d4f2715a4f845d7c9fa9699a32166499067f28e4e9f83b2c27c8f20ec393cdc60862c9e0e095aa992569561ed3f272322b64f3f4dd96af2de99892a9aa31fc8b27d4e07b2ceee138962bab49309649a7d2e59d2b15a48a7e59a57770d6c19264d6661cd4e9f0fe4f92b49e9c6093f2ccb1dbcb1aaab3cce4a6f9382bcc34ce4ac9946659aaa75ac99a7e91c9d43af8b3127674ad5f19aae92f3f61eae12f7716f4f93d525674d48c1564f9866723cb293ea3928c3a8cc3e9d895fdaa25c67526d65669a576af3fa397f44d49a79834cc2b58d3264a932672906f5dd5fb3a7e52567270939fac660d3d5464f2b13351c935992729d2b4c93352f069f08d5195e458cd99b56cfb2628c97b18b393c8c4fd9361d463984fa9d831ae4e57b0e0ebf))) (br 154 (k 8 17 0x15f27d83929aa2ce36c315f235ac8da5658d55334c92eca6a37279184994f274f8b5cfd5627aaaa934d48c66a9693cfebebf064c8d2b5f891c9ebe48d5ea99a75712349d5f5fd3c55d1b53429d2992a9aaba373f5fd1c2b7253551b61ad691cdc93a468c855a472744d334dd756592752d47ab93f2ec9fb0c9fc8d5313f5fd1e3617e65932568ad32df45115b553264ad71924de3655d4f227532cc2a8ea42eb4264ce5fa5a4529e7b0cb5fa36286b296ac44ba7d5a2ed2b27c4f86a388829914e21c7359a244cd234b8e65dab5aa10a58c6d3acf) (br 163 (k 7 16 0x30d3353450d4d5fc9d3718a618ca56d3f92822d82954969ad70bf53c5fa9f6f998a39f96f598628ce42a4a6acfc7361c1c5350799a7ecf24a6a864977252b4c1518a659e9a1475d336ae535458d8929336a9826714c6a9835727eaca8b1b67a6e06945afc67d7ec194eb333499a8a9746ca330e0e1aa292abb5555a6a868dafe4e058a8e7f5d17abb49daf23) (br 145 (k 8 19 0x649773f4b53317743176569824aa36a6abc4acbb3795f53543538afd9caeebb1e4a4690bb53dbf4e439a763c874b84b977252677f14c64976cb354b7d0d6bbb9215451b27f4d4b5494ce4ebf0c5578fe15acdac6c6aa33f3252b5fd5c255135257f4f19657987370af9ba8a2be664cd274a456d0d493242af4557ac72b5f96f2fc9728d1b58cc915f2b61c1c5785d9939929d2b9fabe4de36495453542bd5a64a56cbb1aa8cfeae12ed53051ba78c91551d571589825fa2c526aa92a8aaf28aa4c6e0ecf04ab2ca6b044aa266297aa8c94234812f5771b1934b8fe8db02314995de5c54eae92a378d9f94d46e4e27f2541d4f95895a9e9524a6d2f66e24f374af069692dad892cfd274b5079483152a40aee6917e51a344ad4ca6a5a25463aaac666d7) (k 7 14 0x1614ad25608f69fb5c9fafd072be535256b95e49cd75f8953154325cb1a86a32bcb1cdc4dda657cad3f83b0c5ae4e95a6626727af8afa7a6e32d256baac24b4d9bac2a793f1933327e57b2ca1a6e99b4c69b0e0f5302c64b375691a4dd134cc85234c16a8d5a7858ccd2b24aaf4f60ecf))))))
(br 147
(br 107
(br 166 (br 154 (k 5 11 0x16b2ad5f0952fd5a34d3365a36417a29f09fafa469deb45fa4a65b0caa89582ac46a4beb3a4b2f) (k 8 23 0x908b1369453bb0c83a7c28c619267f2bf1e58c49aaaaf5bcbfb383fafe562c6b7efcb7ac78f9f8a330c34c536095e494855187f8395a62e0c296c0a4d9b2fefe9ff44546fe9fedcab15e99306298c630653adf61699564b4f8b7a7e673b13f56d454dd3d4fd7cb28b7a7d8f4ad3f2674519695d46774717a628bb3153259d2b15182ad3a115f7d5ad476084a97ab12749f2be0e585961628d28fa524a4a98b7d5555b0b0c62cebf53d3f428c132d072b4bfd18c327a82e250b2fec2274ad2f55525563231475653e3ba7e514d1ac242d9c82a8a4909f699479997c21546515a699ced254087723283a7a5f18aa292464ab2a2d9c8cab33b2b325269a32cebd9bc55a6637b2469d64cf2f14b198be4bcaead2a8d842d0da5925e569bd4b0bf4f8efa56d58a41cadc292f584b1b28cca75bd243a55a6ab29)) (br 131 (k 7 15 0x2aa62b0c31996b99464a593296b3ab77317ec7e0d26998a325d873b0b12e54f52d45af95146676276b1b5c14494b1d456b53e62aaaaea58499869f13cc798e769596560d714ee6657d3b5ac61d668b0b0b12a49f61b0631e9fa5cbf2bda63258f15c630a958592c78ae9f5654699cbc4f54f4cd2f2aa42d26ce4bcaf3baf61bd8f4bcc723) (br 146 (k 7 15 0x585796041b55a6297a45ea33f1355467e9727e96a8a9da0a8593b4ba5f9315d9da1697c844ee7f495643ca5aa8a429aab282e142ecc12b297af4c5b08b0ab2bdc2896d85515655b5b10a5454545d47193354bd5a3246957e7919464ab52b31) (br 141 (k 7 15 0x5ddaca4945ad9455258229eada929ed9585516625656b9fc5c2fd86b593e2a2a4c5cafad91727e7f3513f2eed6ab0bb65d6f9f993ad965695994d54598945325832f25e4f98344cc34bd82ad8c344e7f471611bc854694541495c493f2fd862ed8356d479791920a96cd56323) (br 151 (k 8 16 0x13148d3f24789146b5a46c10de3ea669913d46549485299f90560a62262acd14aa9948531505c992462976608d34cd96254a951a325f8216929aa5a8cab3691a73f15e96c8c9acc75217ed32ac5493ea3c997c5698f4b95553d8f08d51b256b6094912aa4cf5354b6464d45ddac2ed877b44cbcc8e7e2b33d2b6b7672921e49d2bd5b64d2e5255b64d126fcbb30ca344e7e4fcbb2be465148515f654d6627508ca074264993b596b566b614ed328e7f3b) (k 8 22 0x5fc9da8e2f6475508d2b5462b57f45226850ca3b8c62c87129c411653e275193690b0509d408da2fca34f8bf41616c515f27ee6416329e8e215b4fea33d2a373615314c855cfd6f13c51a7d5a097304ca2c8fa8d1054f8ee368fa2bc9325cc130cab29c4baa4ca9d0fe2795e4fab4b29868593ec5b082e992a3b5eb4b049acc4519a689cfc57c8f764ecada629f12a8f48c5551a27d8a4acfc85abf624ec9db5ecfa3cbdd7c488f69f24685abf4e0c342ec2c126aa3a5c9a935b0cc523ce90b1fc8f22f6f28ab2a768bcfc8ba169f186215453162e52d594f6768589fd54c55164682d872613a409944e9d4851619ea434513f05257120811f46d2a53a2c87d468a362d844d521368c654994a5c643693e57ab42655a95bfb2cc7a8e48d7baf96b63d7d2c44ceaa62a8b23276b8ad7055955f2469dacb4725aa4c2d8357))))))
(br 95
(br 79
(br 83 (k 6 11 0xcb51c6598c54b0c25e7b4295a1ed3350d82839071e52d499867315a4487318c93214ad60b4c4698abb) (br 92 (k 5 12 0x15924d350c1518c6619262b4721824ba8cc31cc9e19e5625c895ed1c51a165daac30c8d36a932d) (br 101 (k 5 8 0x672ec428ea6a92a91146319864ed17a1a664f1764092149a669ab4c24d334d5a62d8ce7b) (br 164 (k 7 13 0x60a0e4d11a5e9a6292163068e9512f45d32509823043d99c49b4d2a10a24d824ca44428e4498e67b6286a982914b51b1aad3468d51932541d1b5ee84648c14c53f929aa1a73b60d33a6a86839178d93c5654d4a57d5da662443960cbda38c5649774c54d46e6a2969ab147d21496af64a2ec5ed1cc917b351493508533aa29f9828dd1d2b87) (br 74 (k 6 11 0x33acd4318c59a7e9891b2f982a330c97276979924bd25a3a6b3311b304795187739877485a6930a325d82839073055119331929570b) (br 38 (k 6 12 0x34e9a2656643b5459891518e6c5027b053f32491518e669a34bd41c9aa42ac881214a156521628fa54535204c530581224a11326294244a0f596a9a55157b25) (k 8 19 0x485050a3ab4a25ea5a9a9923ccc482d843525a64904326c2c0aa290b144298a82a84285594c5aa5e8bb51d0750d8a24428cd3a68b65990ed50c935491518e6509a655a341cd221c9072cf063db1425f4d21cb36aa0ebdbf86f3247318c60a36932ccd3e384d4b1a690e59b54c111962a149086a3e94298c976a10e59b552f2643690a46b050746c6a8c92ed8a5eb12c0af22774d2cd07acc97462844c92224d422cb548d17f1b8f69f8914150b5da52c5c897c3a894a32d53e891629075e87d25a4d6a2c0af2aca42ad2b30534a3ea5abd25a4d6a290b164a290b22350a3a9aa5e9935cc732cd3326719628d546d420aa308d24093242b14a118a754c43ab54bd13341d51484d24cab64a3b)))))))
(br 163 (br 96 (k 6 11 0xad0a32c646599bc29298c94df2f091598b34b9964ac9151c2c244bb2b69a8596664a4c1768d2b4c93b89328e7e958c6234c540966ab) (br 89 (k 7 15 0x525314a8db25414cd0956697b2f0fe438e66191e5592612ac324d2e1566725a5623ccd5db54a6a5e8d91b546262ac6913c85d7cc52633392ab48d86712643aec4990e976a85daf2aca63250ed5a19d2a9901f4ea56b5519594634bd3b3786f91a16a3) (k 8 16 0x2472d29f6346c92996aba9229ac3aef4944d1229d1b176cb44c96a3749918cb2a2338f2510ab338f2855be6230c934b9dca1a4abd8f250e5a8d93c53b0628ccb3ca462b531494cb96ac6630973181e4da6346e9a18d1b91896a4d1b28c9fa312325cad1b6c21023697b612c3890bdb0dfdaa58cb4abaa8976d52b69a17631dcc5dc8c91aac66942c30de5594e5257aa397852e26b1abaa2d8414696cbee6bdac74920b519291330d238dcfc4b5968d8cb17651af264ac658e932546e7e24cc332cb199343988619631b50c61b564717216217511e51ba6aee5cd1b9f8d550e632b))) (br 149 (k 7 15 0x1669e9861fdac9e89529d25619bc61ddd5f14d2cdaa534b3618c38d8a6d464b3512635a86519a63045555d92cfd07af853d35071f96f0e6932ccd3bb9070fd7731849d35612c3072dec6b06bcab32537849c1cb361860e4a7f29d573b1aa4ee0e27e9dc1cc13552a304a88ea56c1d72534a6a8b594b5511933392c2c4c50b6a8958d8bb42c93325825990b26aa1d464b17) (br 93 (k 8 15 0x53a04b1234c9166318812a4b30d859e0c598cc631a864a6b2f82897c94b929ed66f266989a6146638b8fc4682656669cbd6b3792c5884d19c331bc6a99a813265e58cd32ced6354c52354d1aa62cd529d08b59929acbe0a870bccfcb39786555f4e2b499354b13784698cd51f8a71bc96354b18b8ad43c8c45d1a6aa4c4bc919f91317d255aca73b877318c5334479468d40952ab1462ab3f4bd4d4cd31658a95c8c14be2651585534a2cc64a5554d1663b9565c836d503651b16930b) (br 100 (k 8 19 0x2acb313c691175181ec4b59b46bdacf2f21c630b397a0e65b0d3b19683c2ccf8726a828cb91967125bb986b39da2e85d8c41c56b2d4e41e1615b2f2d69a92aa690e97b2d0709345d314bd43253f8978de22691a532fc5a9c1bc3da84c397a476f22656a4665c2d473f05d5349941e9241c99538b3142bccfd3111e51af4753164a19c3da9c935680ee55576aa3a8772068a8d41596af12a3e95a46aca2476713d17c18c31ec8d5952620b2f24d23b7c6c03facca728cdf2f5950b0b44fd1732e5eb2a165696485a2f4b0a73d96685927774a849ab4fa14b4aa8c9912636abd1ac1) (br 86 (k 8 17 0x1a5534bb2f14e1ecff17083a5da6899461f89fc4ca3acc2c4bd3b42cbaab2b21ce2e8595634a1c44e7e8b8d385885e1d0e5592c8b86d21699a548b956a727f131a8a31cd133489e6f1674fe764383489ea760c7f8b92527f6b0af6992d591252ead625e1e177d069a9d831fe2e29d839794d9d93b99cd429a90cfe7624aa196c878b83b9a616930a744cee8b90b5344fd7bbca1690a9b5515e8da2e544c1aae6c29cdebb967dba7ebda2f635c46a1ec7328c4fd173d95689af4659726d0afaaac61d4b11b53551596899dc68d17a8a7e8d95e95348a318ca92f2498ab90a9a951aa3b2be31aee8bb2d1327c8c1e85218355328938c83f9a651b55572d691a6b2f46e262556323624d2a6913c765545d14b4ee16b792c4c9bd7d4d4932768b93145efab1a6a691219d93e4ab3) (k 8 18 0x334c5182951b4bd14db392d25b678593c5392359ede609a6772d291983171464c982b30999785790f2325c95658b121daa9293f5857b8386a8f6952a44a8f644952a3265662acaf2f4a90af3052a5e9524f2be20616a68d39dafa4ed0b378d550d4d21e4629e6a49cfc53646858a6982a334cde43926772cd2225ea1a0e59a65253549f9525e89e264d5304ee59a44965848510a9120ed553449956c12c842aa495146992bc276d54a9524caccb918242d4db390b5e54d2797344d4328e7e2f2a6b0c51c2cee59a44cf551079196b85a7630d0b0de8590f6726a1be46558899bd5f858abdd90e42d2d5a55f464d24960b3f0a71fd861ad333d90e4cd25859dcc1a5285c5cb78ab99acd2363)))))))
(br 93 (br 87 (k 6 9 0x29cb32368d22e2648d8593ecb30443a164f92f42cab24c9f60b14242c159a3662af421c93468cd8589923459a1e5ead) (k 8 17 0x2b4cb18c471dcbd0ad466feb38ef2f25e41d3c5c889a4ab32b4b91a851accb928742829bc2ce162f4a3b589661a3c6a861dfd6b28c8f67d3f92a5e7f0a94adaa4692561892a8c671193062e91956494c126586548fc32e2e0fe462f9f88d48cab12e60b0cfe2f86095c40b0c872aca91aa6690e354cd25ad6b3478c53058b4c5330bd4ba626096620a872acbe3f8b32a49947889a66699bd1708687182c317d843548728c8523443b369234e664cb2e89097224c1b38bd2f99a50891a6b67284cd2cf0e82cf423742c3a0a30d8a61e67191524cab65ea71825983e97a892cd0e3c8d617aa32c4598b1315829888d3259b285199feec5c942628b35ee1c518d65897ba11022592664a8e97a6abcae2b4ab28cc162e9f)) (br 105 (k 8 18 0x14fc5906ad58c5f4c919257b78a1c184a946ad2852620b2f2632585a7c4f9728712a0ad478ce94b044ed2960962d5276cb10a56c95432be9a9076b4f90e24a6a9bc3549d2b582449669f15b3f8b9251054f92ac125d862cc305122056b8ca7c54919146894a91ac913e318aead97a9c9789f244a6a62c94d48b93e8d658cb2e4b38da4a32d2a4bcc3166a350c5cc6d7a13f909464a93f3b4a465c2d1719292a6a5553523ccf2f56abc4a52b5394230464a56b330c9595ab919256a84a68adaca52af15a0deb330ccbaa83fb1a5c555665ca1e1614b4cd6653d5453966b3b240fc571ec4b4b9965199219d5e53ab65f07) (br 89 (k 8 13 0x1aa8f4bc9f24a2747d2553224289a5e9d24a7d12e95608cd44c9f4adaaa713a6256f23c9f8d93225582af12f4fcaaabc8f58d220e6c9a76b19bd062a49123d1b314956489dabe562166f5853e2452b58c1c47a5e5684ad546292a9114b43ab44c89162a0ac957895484b11ec4f18a508fa4aa453e15c931fc870f66190eaf1620fe9342cf624cb148a7e0e23c6192a7f063619324395649962910813fa7c489070fe50c652a3eb254ecb) (br 87 (k 8 14 0x6493d872350520c911d49d0a34952241e569527c2aa6493c82a52774ad3f83895928469dc81274952f65e25649a54c960a9c3252b0e29f4fe0e2447f224bd25444a7d462c30720f2f94b1442cee0ef350e2929829510ec5235222749523425d07618ae43aae2342289e5ca74f675135194712553a91aa8651d46d2a4829529a86d329056254d50a744fcf6584715364642c87838b2274a1244dac5648858e68ba648d21c9508d3da2ea91b55a325350c1618a651a44298ea569ed3ecb) (k 8 17 0x12ea10da4bd2ec512f5688c93c911ed3ecb2fe92a9aa19824fc773165e0993ba5c6aa4a479446306f3ba0a8c93ac10c13b84bb06329512a47a244b932a94886292a205192553a47cbc4a98b2507f50d254ab05924fc7f494c19581ed7a8f2647f4184e90a5e92ac10ce894f85f226c9a861567f19e4625e4792ac32ad2e60a44548a9194a14e8fa1ed8a0f63f9dd194ab2428ebe4b98a4ca5e48c7318cab21cfead0fe9f65a9cafa7e9793b4bc7b244a74f8b13051b0de4194e47d8c28d8a50972538a3cd851a366f12c93c691bb8a7c4fca93051b4a8ea484cb3360a236959283b93ea362b244f97b18c774bd3f20cb4a7d4f550a2a84a747a7e28d3e23d3f27e76284773146785cad8707)))))))
(br 141
(br 131
(k 8 17 0x19649d4d775ac27cc99ba7a58545958a8cfd4992b0c3990a54933495922caa9ad2b0d15435bd334953d959aecf06bac7515668a6489f2b563325259b8acdc59b9e9bf33d8d6ad9726eb0cf4a2a97511519ba8b25958699865e575564e69ee4c4a893589463567b6f095216ea929aaa2aa456992cd98c5c6a95f398d742adea5d34b799a5f8cf24d4b27d66519966b959584accaca2cfd434f5494de2f470b1a8b334f54326645e7aa1b249ea86b5ab454adeacd1d7ea781bec656992cb579471dc49abd8665c2ced62c625a6cc6ad157a991ac9678852d631aa44167a2fca399e05af23)
(br 107
(br 165 (k 6 10 0x5fcd55b9fa9ec313f9ad1c4fca2cc55b3a861b065da8fa92f9832ecc356f261ed830334f8f6a345cbc9789a9ed2fadaee4b4bbc95454bd6924b49609254f5355ccaca8d4754e7f17) (br 84 (k 7 13 0x27ea7d4cc309d15a4e9b4618d663172924f5354c4db2f1560db3197ab64351c648ca30cadc5d474691751d3a5f12f235462e5132555a1f49f42a244791332c670d258a3d2a25451428bb568c319240cbd1acf12a4e82fcca95274511068d428af2ed9608546aec92a6d5a30c631a48d2b54723) (br 93 (k 6 12 0x7120d368d28c1b51a40a647d082a46851b55651ae44151ab1099558c14d94657b142349128ce265a26928872bc329569922e97a3c9b368929dcc62ac8d21d1745ab42ac9b2bd122be4630d82bd) (br 183 (k 7 17 0x13f1cc99a26a7b3c28e7e9bb0c9f99e4b587471365dd5b4fd31654ea336c96e537644a6da498e94a6a43954a89d2560a0e631a7cc3628bf26c992c43799eaf15848549b38a32fa5475147050f661b147a17a7529290a544daee61b14a4c14c228eb5d251944521564d2cc50b2f13d22ccb3990632da62c586635a318b612c54632c8330c27b4658a8c7a2f48f30cb9264ad28c82ac4c213eb12e4ad28d0b17) (br 192 (k 8 16 0x17726d8d2ce248be45d151924682c84a2a7b5912a62a0b492d25e95a9199f3549445d5348cfe4d47fcb88b679375270628b2320b254ad35a89374beb644535196419472399a1430d170ef233f833916854f59e44d232bcd3ad92f48e662b03fa673f56d8a5e935568c55a54960a4a26e90a5697aca99a6a451054d6a20e89f2fde47d22f25428f4abab648cada2456e4471a2a324164253d3dac8c5416929282f62256da52333e6a22ea9a467f29ea68ff9733ca6a6ea4e0c19f239fa6e9aa575125e9bd6c2fe47334293c4cd9e91867d4d7724699d5d6b56e5e246adcbece33c91a0a97d6d339b8919fd9733c97d6e2e73) (k 7 13 0x48c6794dcb89f2beb665d1399cbc47ad64f72f1727e9895b9b9314fd374ae2e65ccf60d5b9792f999971fccf60d3391891923a3ace48d05a7a5ebf2629ae14a7a8eb48cfcf8fe5270f1726e99a5e7d0c526d7e4dd17275725e99f4a4dd172caadcbc88ccc559072309b22d9ea7a6e2fc671f65e4dd2f4d5498be976e85))))))
(br 95 (br 139 (k 8 21 0x305234c461a3c7910e64859a3c439e77e9325e8893f9aa5632e624fe4a114b313f6324698a1caf53d3fa88892ccc1e4931304b348f7e4c5254d491a6a95ae351daaec9292fa4a7e9a8a7aecad29e9f4fea2cf25e95ad288a62262afcaea3ab135a4a4a9896b23c4d29eb3b1ebb4fea3a129e49576b89232eec64952264e5c192d2ad32fa4a6a95ac288a4a3366219f2b2a6589aaad19e9f08a588a36a93ebba8e3491a5697a6a0b6af16791aa76330c98a4687a8a97831522bd4f21cb35d843966bbb88bbb192d254cb262bcac2acc955a2629508ab9496576512b30d9e2bf571fd666092d50e46495359fd1ca8a9eb4947aca6228f2333cc14c59618a6aaec9f2469a982c951e933d) (br 103 (k 7 15 0x1535ac2ed5a64cfc9fd7c88d3c21efe11a876486e95936a798d11ac95c45cab52b97d5c234d52cccd5d92a44d4f56a561cd3e1233251a56aa445dbc4695a6aaec45b34ce142479264695a4daec599264ddbc4a91a56aa456b342e2eccd16c8b29e89986671389f08a2d8ad59a7ea99948993c2acce5993e234b35d99b6d0ad3baa64fe0c4aa4a61cac8e13ebb1cc429324695aa917656b350f47) (k 8 14 0x4fd4cc32962db339f87f4cd66606d25c59ba6cbc4ce7f5f2be564bb9193d5644d9866997f99cfcacd349eab3233065eb1d9c5365e48d114ac526465cadaa69832fb3d3c214a92eea6b593363428b9b5dd464619aa5dc44fd4d438b32ba462bd4f44d56bb0ce21d8b53d2a268be658accfcc14c626c9356b7cae5f57226a68b7a97695989f2ad4f44d8255d6f918b4a5f495e441693194ad514942c966b4cd45251197a4a585699ac4c9196654d235d9794651166d1491a7a54b2266a9695d667f47))) (br 103 (br 139 (k 7 17 0x10a3e93238aec5d8f649b345db0c9d2a447b24af35425664aa4bb284b16692b27d3ab30338ff2b1ccd327d665895e132b327d9260a54254c12cd92a3857a34d55db2c62d715a4af5260a97857cad62b90cacc9a62868f2ecd093293bb8931185993e73cf8bbc588f2595b4dc952e69e33446aeec64fc46aed5ead) (br 163 (k 8 14 0x2acb92b4b1105a2a4a9aa5a2eab4c4c8f27d2da488b888b0a236b65c4d25e58a3c64c4f4a53d2d5451116361dbaa42293e588a8a66cdaa421d364c93eb12ac55ae45cb2daa2e4a12c450c1450cbd1a4d5114bd5abb14d4b6da54eb25d53d8989d2c4c1232b91aa4793ab3828b92b6225658b53d3f91dbc618a1354995d8a12ac992148f5892a256588ea5da3c2a4ce95976d559893137b591e899cc4391e4999cb0a228caed5acd) (k 8 17 0x13357d5b5349aaa6978cb34d6d5d93e4bd6d496573f183a9aee5154954ed6cbab62a46a91a66aec1a7323dab45490a3b9769f9f94953464cfebe871920cab6a1d2b888bbcbcc94aeb2a6aa621e0a91d3cbbad69192b82866d66634afa9aec468cd56dc42b566a986e08f53d2ab32b4cec91a72b978cd12314277c6b5247a9ebb18f5666a82a477f19b54847a9eb326d9a5d8cd1b84456699a46cd2ecaec917282a9a97cae7f571525599a5dc9b114aca14cd8c654d14b4956951124ab555a4f53e4b53d95854d149f6497f3547521450caed69aa6952d58ab456d8c4a9629ea7cabcac2ecae4fb266a25664cd69a1964f9665c8b3449369eaec968d52beb22ce432b3260a3249f4acbb2d6bdab6d32d6a7abeb7ab79360c95b0d139782118ca794f30ee2bb29f7f17631af7633264737))) (k 7 15 0x13721c33956b393e19ab343a6ebb2ae2ed0e4ae6ed31673faee5db0c518be3d982418bb5cd724a9425693f0832352f5697250aed5e20cc94fc578e63090e9f1824c8bd32505314a14faed66254c107f15cbb4faccb921da64fc51ca69e8ee5f62c2f92c9eb0c2359256976af15e876583255e2f49f4157654acc850bb57a84ad27a57b2d1f17)))))
(br 144
(br 131
(br 165 (k 7 12 0x9f95e5fd4d835dc3fdacd70adaa8a321d3334d92564c934e564cd3e32457a7d961bcb7d65af2f13f2fcb3a999654d83515ae930af568adaa992214b1afe5c98aad146c91469f5f97753c42b4ac2cc5454bdaf0b) (br 105 (k 7 13 0x12515a9524abd256859939792f9b92f4df4a732665254515b5597832d554526725888648a232dd585222cad565220cc94ae0aa9152aa98264864a5645cbd0b4a8da324ea4bc934450b3e88335cc9152754e92942cb88db2f56d7435d8615556cfe1635cb8b4a36ab65e97) (br 97 (k 6 10 0x26e8f53cd72fc9f0b353d434186f20c8d958c56493eaf25c4aede5499a1930b132c092b66cbd46554d729d2f3f) (br 103 (k 8 16 0x1923a8c1569af6f106959ae4fa2c9193d53edf9f0c648d16c08f2aad5c144a727c3b10abf50ce61f0e6538b31ae8bb788bab8ac6b916371525fa864992b35d164313a2ccf2a88d745a624f13e1d97e499524596c5dc86378b2428bf2e4b34599c5749f2a6aa1ba524642c493b78c2651824cb02792a52a2323ca5525368a982856a0aaed544d1e4ea20c9332e94d744c8ce649724f95a732a51a1276f4cc37962730be24e049789a94aa53a6044d25e82d559aaf) (k 8 16 0x24697ab4830a39fa669f2464fa8615a64c2cb1a86b9ace4ca7c85ddc64c8ccab16bbcbe6625eafa2c931267f15f324932b49fc5ac69ea8e7e15a64a5723abafc468f6588a385aee4384395a64c8d374fd962470b162cb21ea627e51b2451ab464b2c51a7f2b978b7d4c1e64682d5c6125c4bc2d3f4993eaf0de41886589332c53e2bd5355c64ccc9348d7158c91a1649a672b246ad27d7eb301bedecf8afbfa9e5fc2c8799853ea6a689b2c652c1aef3328d3e2c6af28c5195f3391abe22291cce5e24d2914699cbc54aa697d7e7ed7)))))
(br 107
(br 151 (k 8 16 0x2b6a6b4cc3176579a61a6578ca952a45595e9d3174213a65b4d3313a3aa7e42a8f8a0d3828f28cd35295e482d255d16d534cf4fcbdcad5766810c1999532a74b64c56b0333398a72bca9699860f62b93e55a54752969d29a9fb14a951b245195e699539994f556b62ef554a52d4ed459f89fccd9f1102255a5eb4cc312a56a8d9227eca95ea2d2cd3aa854d5b5b2f53f33e5b5907559ef2d5b06ad8ab9d45f59d5b5d9462eca3c994f5de66604acacea4de67f23) (br 146 (k 7 12 0x2bea9aa2a6cfc67ccd4529aa492d5f4c9b2ab60fd8f15f770f6589bc99b06adaac99906cfab8326caa2a933fafcec28aad4ad82c2a9aad99f0b27667a9230b655554956d519fa5a85c144ef765653bd48cf4fe564ef0a27f2b6160b37) (k 8 16 0x416fa13d933b19353266a2a5664c2c99a7e4fd5d5787b2c5465dc8c55cd39da9655e66267579193b4cede14bcbceeceaf824cc3b7aa299cec9ec8d299f86290b3b41458c8cc351d349489d2154513d32a54a9b1458aa7232670b416ae54d3d4166ecb24685a569d842d534b9a651cec5eaceca98a5dd0bb2aa7331539da9f4514da990e5599f3dab86059744eaf3334ebe25c9d986c12ee61c8c99976cf9b8951d5052f42665a82b14bea0bc915a829926289b5ee041ec45326c327d2e45a6630cc551905e48bd31702851133d89347afe16596618c34f5476f13e6197aa9093a9aca5598667aee7f11)))
(br 95 (br 151 (k 8 20 0x61d9c5715a5beceaf0334cee4b6ac6911d5b2e94e2d239fa8c6495a5fcad27ec7a47555c6cf33167b68773296f4fe56bb182a6b4d4b16d54d766993f10a56dde66a5864a2c73192af2233334f0e87073458c35782dec95e67e27ec9a5aab8b2977127ead5194328d761776f25ab3ab2a685dd554559d49bccfe46698c948cad29a91aed7155666a711e5899a4c90a1ec392f57134caaccd3e19a46acf6d1966534ca75d96b29c2ecd3bb96660ad667c445da672356a5c5153156656515114957556923aa99313164a237354ccf20abbc8ede2f371296a6d5491b272e44469dad59095a9c7715cab51b2469ad755b2832523a6e6d712caad19291d566757) (k 8 17 0x25c952b4998fe5dc445382564649a5d6b1dca6acec3a1c4b8ee438ec59d4391a76a715557e46acc4d5a214bb15aaa93e9752d822b48552ccd2ec14699a54ce5cd9c2e4aaa555a4f8d35da5c2ee26770c54156595afe5952baa84697a612caa2aa54b335924f8ab5da9e2219e43ab49f28a4ed5aaa93e5da9c21caf5693e5dd9c64a77876595344436cac61abf130da29cee4a0a7cae22cf5ad532f25552ba8c8cb2a66a8a5664ceeaf3f)) (br 103 (br 167 (k 6 11 0x975c95e669925dc449912e42976c12764fd332bcbb889339783aae48d17669dfd13a184ba5485554c9a6ab42ed332665e26c7f2ee22b3) (br 151 (k 6 13 0x2564fa2cc0b6e669232ccc3b7abc48d5a4fa5c145b7a16adc8d83247535792f5709b23c99469965999a4455abb095608ea4e8a708dac9749b8ce53b255a28aad88b4c8c8aaab4cb2659291a2333) (k 8 17 0x17f62d639daa691ab4bb27cbdad634d5a6493ea708529d2319b8d56aaa64e1c9d96530c9f888bb176aed0d821776b4ed116595954d3b92cdc15ad34cca8965aacfe224fd822ee9a4ec9dcfe4b7705d996652fe4f11318d335693e7b5b52e15a97c389dab52b27d4e14e5d95e99c4491a0a94a77432b29dc966f6f1a6416866593b928d3b5866992618315cc445dd344287a2b52e5db0444d3b29caf569769eb2d259fd9c9991169889d9d371664c91e609968b2de32d255492519d9aaf0ad88982d39fd7c598ee2b90e2148890a4c962cd4583255a46996a93355e69858e7685a46aaab52e2147533525445055d8cb304659826992f3b10a29d45609970515a4289d334c195c34ebe3311485b2c466f57))) (k 6 13 0x3243dab52b27c234ab47827d361d91e8d6093229cb3668559124693ec16295911b110ea62a8b2342d5abb19234cc92ed4e62b0c649194dd3e12e5998291a63b91a6ab94f9f4dd5acb)))))
(br 159
(br 150
(br 107 (k 8 17 0x153614c676931745862f5913a62ca4b0ab294c8d47176a5cd41a6ad2f45853d56aaaa292eb25194563d052e9594653330caca8aa3a388997654ab7615654b9a947566472f26a51d6128f594665f57123a289da8eaba4d236292382b0422d3b569335e851e3d634dede17ead2f4bb8ad2f5452c9376f3098f4dc36a0a4593e5ea5c368ea3e8a29644326d5a5e9872615a5c9d45f10eb1a2c609dc3aa6abd5d82e45d569d5451953511ebd548aaac24dab505aec445dc89a5e51a8a5926d5a2a643a4caddac569471110ec797b2f15b23b0a0a6445be2291d858aa496b51c44ca356c466325) (br 103 (br 102 (k 6 13 0xbb133474ad2544444d2e4d8d61fd26558a92acb23387b48c93578935d97515d3313c672ecc64dd2519d332bd66ad) (k 8 18 0xa92c76f5742a532609625caec26244a65765527b2b27c1bc5917735448ca44ccb2c3255087f035114f6499564fa5cbb4cab49b90e2ce21d16bb0fe4dd2e59d76ad2ce9dd1d2b6a82253254b54aa264b958c64efe5dac6ad51e6a17756976b1a57615264a6d0bb4d92e449132c552136bb1fca925c894c9474ad4213c8708718ccaa989e21c9baba56bb0da1593299aa45d952d316321ca98998f58d3192a6e24c8765a5c2e65eaf569d426d12538b2565690ea26d25726094958943051762a497614ea1d48a2ec7f2a911465594eeaa55443aeeb1d848990e58cc64a7d05f8f282a26ac8feb9264a12b5aa10f472b49f10e89aed9635505608ac95b2320448d0f4797a344f858dbd5a16289ab7269585693f2f21c4c55b132c505549654448f416ba9d)) (br 139 (k 8 17 0x50b4c58ab2c2a32cb2fc24d0b4b94627c771727f698a334d4e4795e63d2921cb34f50b5fab457a4626b4534f1661aee56d694c54989913a797b5ac59986c794f5b65c89a9e61dbca7ca49f2d694afc659824f9870bbf91155cbfcbc82b0525d49454d4d6aca9ab1444d4f62a6b7d22224c992c55a754147d182bd14f44cea44d2345b54b0b1298a9325c6aecac8a31d49f2bede94a162bc8f34ca72e44f91e5c91953b54ad55c58a0ac12c2a4ab7255d84ed22669771130498a9325618d5595574957f632a655c8b59a464996351852c6743d4d23246a36598b162a5886edd4c5324db328d2315b6aa2292d8d762969a977114958747) (br 155 (k 0 0 0x0) (br 95 (k 8 22 0x59a5d67152a5a1d0b266378a75ad2629d571df1e15266ccc54e350e25d7759d7f2e6162df2559ab427a99a1c17d253350e631663e91a9f979134995625287918a4aced51f4ad16743dfe164bc932ad8548d0b25e9aa52918a495ac585a0a3ee3752bb12fbbaa69d9262cf0b6353d5be46113134cb2e6eea9a76b3c2ca9cf4686266aa9f651662b4bd85acb8988a6a4d511b48b348c32d2e354ad336ee5b4b9b3c2c52e5e9d9962b4d588d9465cf6b22db2f4ed358c9232ef0b566935503da9daa4794629cb9568a9adab3d8596b5a86415499293dabd8c4f5494c49ddadaa2d6d560931ab96d574335aa62b425760b495a462ca4619466ec879193da9a97595165e304c790ea72aab3a6299ae4cb8895557565366b1d2466a9688a8aa4cc64b470d555d43b697251d2358d4e48d334464b2b) (k 6 13 0x4e93e66d5450ca348f72cfab459535b0a9248cbfc2c9f2ac91d2529bb97354f1620535b68a9acd23acaec2f91eabace2ed0e53b4c31576c3))))))
(br 131 (k 7 17 0xa3aa651d0b43a5ebf10e9b1dc43a76978f64987b21c936584390347245369705f459264da764c93b2656912d111bcb124c3365a7c5fa769792ea721697a7629a94c2c9f4ec4da772f5fa8c58d2e518932c64da5cb1a8d7eb3152b78871bc49cec2a4cd21d9256cbd7eaf28e28cbf2c676445473265ed712b858c95165ed3) (br 107 (k 8 13 0x4ed290bf498ae55c8c898a399f132562234c539289194e9b7f15f48c8733e2257d2317f53929825ff76671314654d4f535888b2afd6744d5326ab1928c951d2360d5c2449f88982a6a8e9a9652c49f9d88d2c646a31624ed235193b16323b3867cee2654d4d2c2a6c8e7acb1255a5294668e3373d464b2ca432c96224a55d5bca964856e236955466cbfc0977199a885194954d5252934514657e2c2ad7657dde472f) (br 103 (k 8 18 0x50c9313d4bd5a2ac931ecb121d3265aa4598b33d9276f1921ec9b24d5a41656cd0cb1dc37a38ae2a4892749932cc16487729d4795846a9c574fa2c9b9254392627c7713ac94ac65d1d165b0cb2335d2776fa38874f88d26461305929584f5051ed745599682aa4615799c5c97e2bcea2272f13b32a2653b2d57063e86ab9eca62da464451331913559277f0bf948654d4a192a464454742e276325e89ad21ec6324e335556827a16cb18cab2326dd8788b3625902aa9ec5fa7a934fa5c4452f56a262277759d3755ec62b5633a92faa88995e97ab4c16491142d2995b4c458ce4b926559124bc5d2c513609234c8875488996297e649ea5f570de49b4d2b568bf246b14f52f44d1a2e448e92d5235694ad1944446b060a2b697d5d6d4ad9abb) (br 155 (k 0 0 0x0) (br 95 (br 149 (k 3 4 0x10b146ddaaf47) (br 163 (k 8 18 0x14d76669520f8bb15d5c22c532ccabbb831a4629ddd95d99530ae53aed36c58c1a295d5a5114d6272f1265590ecb25e29996430ad22c6326d532ce5e6596c14c6324c171dc57ab93c569960be368c489da4b3ae9232eec5a8a538be89cbc89dfccb5d85f13689cbccbb799c91843b168b0c660a6d132ee59a7e5e48d3b15eae44c436595d55c43b2d26970994d4cd9da6248d2526a0fcf93bb18c9182ab292aac2c88cbd3589891a9a888670b25e1399a538cd2f48d2b9bd36a3) (k 8 19 0x19646676c3ace97a5c4095685a1ca7043936630cd5397887559265dd975154f59e4659e16bb2262468729cbe935a9a1653d3b9199c85d46fead28602b9ed4f9b22e5e23495658ab18c2f4f6af0539ed5e4f9dcce07b538daa93370e286a9574cd4395d64c36aa44cb36ae304cb5d8af9ec6324d231139792691a7757519114a4bbb396f2a44cb3460996bb28f6e277570cb306ee979465d95ea715a65a1efec9196a18c78cbbbc8c48cec9f4b92327c4fced4e2fb3bb39352633babd8ca9865d848cad2a8a93575364610264a6b195853b5165e4bd535153b55d87302b1a77495464a2af2f24d3b42e2755))) (k 4 4 0x2b4a313242d5abb149aa89721efecb)))))))
(br 153
(br 131
(br 105 (k 6 10 0x2fc5fca5050a32c5051534b578cfa4c6b95b7d63c95c457f0b1672c6534f232324a92b62219295a54bf2c652cf0a7e3eaa6b95a35e222527528511495932f) (br 103 (br 87 (k 6 12 0x15195a329533492ab44d0b191a0ab28b19da9a978952b64a95d54828ca2049348d2a3a8e63091a669e4554d727d2b4a89592a5e48d6329) (k 8 19 0x154793048b16629cf24e8a720d82042a9d625c966834acd745dbc64a462ccbf1062fa9c418ea6ba2edf9f18153e92888d55953b1e6621ae569cc6133632154c122e4a44657571322c4959aeb9428b32fd9a26c87304bf2ccc92b49915aa714e2170e9f3987c668b329ce626ccb2fcb30b3418ea6ba2ede4652512b589725f9ae8bab8ac4d926538933b96635d163714e15a3a9ae731b8b32fcd71066ba2f0e5353b22d311aa82917252bb192232bab90c6bae228e2c93e649aea9334aa5449f0f8622b5471d49f35cc94e84caccd72e4b13c8599965ca0c58a7c5f896599632b35d164f0b94e96f2a8f227d8232cb34f4bf335165b04aaa4b92849f2657e658615989f6084e982a735cb913e9ea5ead14e5693ebf087264864147921cbf4f4deb0acce667)) (br 107 (k 7 14 0x1770fd4f2229f15c631113253e87094afd26a78a925d4b4fd1c4fa9e4a55557b06588af53e9615a3793e8b16f4b86e93126af5fc2c5f8ce518d3aee45a4c6f27d5e27b194a69f3b1365186f24d5ea7c8c1cc9f4d8332a43ba169b54c9f57853e528cd1ca2a76a9a9eadac2aea3292a7b1145857a7c6348d472f) (br 89 (k 7 16 0x7b21c245026490eaf24c1bd4b4b95e9f256aaa521925693f314bc1e662325639e8c12b6ab1919298a32576ab294ad2a2aaabc8c6a98a66d8425e73bb93657b3ecaa76a2b031129aa8aab2935a1ba5331929472443052ac912e9f24a2e9328cc14d533692bf) (br 87 (k 6 13 0x13b48caaa529793ea918f85aa615b7f2464b42e5f6f0ad5549e1daf6554ad458496eec9554ada98a9b24ad97863ea67b22ca38583b22d0b438ad325262ee931be56bf) (k 8 19 0x18725cc3827952a333929172794ba7c97dbc9d8be438e6918ad0f260d4d6728eaa95156a2c569922b4aeae26c5f1163d9cc534e693b789f25e4fa2f0e15a8b4ac6e11649e7c22e475761c8624c9f1223a95a42d3b4fa2c9e24c9f4ec3c9832f09ecf84380e49e7e8e27f0e51ede97a2cb613b4aa6c4bcf69da7c4fa1ccb09da7c94ab52b8893bbe85498d29555b716931a52aad756fa382f49931a5347554234e69d90e27ab6468b3386f63c5f4ec930b3b0f839dac639a7ccbaaa0e6674f9274704dac2c919cad31876db89e42ef62447b2b517230ce27ce61b8c94da772f51819d2f3184599c7332d0f4724c4990ebd87b27a44b198233ab44093b889269f4bafd4f))))))
(br 155 (k 7 12 0x64caf5bd4f8899c44e237f246a3246a7d5c4fb2c27caf56888ab75228ec195c94948a7a577f888d36a82c4cd56a577f92892a7aa6abf1148d494c6ae28f2d4946a99a4a97311163290c959d132c65285ab68625377214bb44cb14f596cf) (br 107 (k 8 19 0x5fa264ac4422d5b250a74d0b144d9e5bebe4fb2c98912b4894a229f60a46a329a98a46d187e95aa648d4d4c51113192a26ad246a30c632526c15f9532a626ecf2342d5e4ecb117ea39975342ede1629e92acb216c11624aa62a4c941a5894aa171167d5c5f8ce51aaea6855d7f4a8a35cafcab946b6d9d3d88d3c51ca7255138895a4a49b17aa79324393f116cca3937691a68123218c4b54c339024daac9fb4cd45dad3a14b8b4c44c9c989ea4abcc44968a2b4aab35326b6325454d47d2542ac6764ab52524a992145797256c459e34289a9ea2aee51565b49251dd53abd1c679454ed5753e16bcc4452d2a33eaaa2a4ac96084959262a8f29a69494f43292a9aa4b81292a9d14a9d3e472f) (br 163 (k 8 17 0x5254f44c4f976568bb4c946b3113858992b4a32ccc6a9831ddd3e970ad3197762c29ce69b53d3e0b3b7a6d8b2df7753cbbd5cde55d56c12e6a484bdddc7199b6e2d4f94d345d557a48d196761a2a9f230659dc871c849dbc2707c3721cca5c48761d2f32c1f538568ea63556ae0c194aaa3047789aaead2263c9d49694daa8f29f4b8a750caad5c32d5756906972183f156972aa89d0d5709b39cbc9e24ca72cd2f32cb611a3b90ebf27caaa2697a8665aaf5d13e59dbc5992665aa4318f260a0a236269797e9733846b04d532c92a5696a928cad2a6d5429d82630c1bf8b165a8619d4f3265f2945854963255b513545114ac65893264a943823ae4bf32cce26ccb4bb544d9325095765a345f92d3065e588b389ab488a862b52d97b3576cf) (br 95 (k 8 17 0x88a1c4392f43286b6a93672566495b5716660a46b4a9aa4a320c667a5c37a9c4ca1caf31e44e6a526463362233d2332e33715d94d2e251982bb2c8735bd5d25c6a90a356469a9112bd8abb3392316667a46bb3a8a714b53d61575194f6222d3114b66a37dc53e0b4dc6228ca469499ccf568870bb1650e3da5ccf12e5dca759d76671d452d534ed4f2ce22c784bddd8719eafa86a9d9ca79a8de9f09da9ea9c446f48cceadbf95759c2ae571dd66b4a521a653b3cb3b04b3d0a9a810c0c6513b4b2665d665b69b3529e53aaea4a8b23aa8732bcbb0956094f9199f67226a699e91839a96952ed823055ea70672bd3256996870c1535234592344f46c79615252544d665a5234eece2daaf62d3ba9d5d932f) (k 8 17 0x75096c92aa9f2b412d925693f71097489614653e6494e56dfc4699a27c8750c8d554cd658ce27cbd2358229c8d4c8992348742d5abb15a2b6ee28cad29eb6a6b4c465294f894ddd765244a91a309766595556c654d5152515aaaa4b29648ada93132aab0992bac94aa97664996b6c666a2bb714ec56d147555c5856d415254f55da1aae9d889585671e68ac92b6abaee222ce2bd2ebb15a88b2454d4f4591b3c4c95a609a616656b25714ac2ee2261daa2ed5a8726a918ad8892944eee970b1ca68644e2210ba1b2713446c297d9c598b9284b35d92d4beaa6495b5fcb959d5a95d5d9f4f))))))
(br 103 (br 105 (k 7 17 0x9da26286528584f916b14f5138bb5454962539424f89f2253556cbcacaa2439138b8ce5654997c9411249ab49f8ba5e7b0ad97a3c4bd3d2fd5a4086d2bd531115a58b049da6e9ea86a785d4465e7d14353e5f0526e56a8697a344bd132c55a479829d) (k 8 20 0x831d4d715223d322b90623cdaad05d4c835175961364c95665609555149ba46a3a5e4f28aa7ebc4de5ea19949ba8e60d9997a9f6f4aca78a9c95118ba576316146531ba95953cda1b532166b14f5075756858b2cc18284f0e5a522e670c3bba62a7b32b6a5c5265e95a8630e8e44cadd65315b52b9ba9f6f059dbe5e4c5595b52b9b91330e2fcf0fe45cce19697cdd6729e95c5edfc31234d65e958bdcbd3145d23a3a6e4ae9fb729e8b9173392e53d174bedfab12e5b52b9ba2ea7e4c89a86adaa6b3a464dcc34c523a391330e2e4dd6f48e9f871294466e50e8e17f838b8b94dd4344d0bb6a57631319baee5cd8354d2397a2e45d2fa7d5daa11e4b86f13cab24cc2318b244ab48125e56a845095a9966aec48d7d205966092f09a994e9431745da532f21697a1d5a2b59aaf)) (br 107 (k 8 17 0x2deadced4909d8298aa2c5d23246a3a1615e4c9626d2756982d5c45917b791e4f9375793545d23b0b2c4e8aaa8a9aa5d7a34cabc4d53568c3658af52d32518adb4ca32bd573d91330c990bd316b35bc985697abb22651d5c5eb4caba6a7bb48619bc5d51d8255ca32bd9f64e472f13e48caa368d332844d5abb34cbf246b93a8bb9a85c9d4653e832b04b98285fa5e91ac6af2aaa2b4c4bd133a8aabb4d57a0bf4b90bb7d5caf2d2ad8bd91982bb62c444b858a3ca998a461627d2458215bacb0ac4ac251d13a8a5caba8f312c249b049795f2356a0a4dcb0a92c115156d6c5ec8d8b25) (br 95 (k 8 15 0x226b5acf934ac27b7ba9b1eb3a46d5aec4f6a7871494ed6592951525ab6324a6093e3057624ac1b1a563552524aad58d2b59d2c569435ccb7da4c7a16c109f1bede8bacd7664c56b04b31825997a56deda61555fd71465494a52f7715a53a2ec1a58c7a16ac9676f91cbc5694e2277f5d8b3958c12a2a2aeca4eaec609e2ef0ead414d52f71a18f5d95351c18ad4ae7a5a4b4a476f21caacf65f570bb27d2b6a95a8894b2ff654f65f4f29e246bb28eae5acc2c96c6a58c12cdaf306b9ddca2a9f23183bba47570c3bbd2e5f47) (br 87 (k 7 15 0x111494478ce4ae4abb22251b4c4f9a6569235da4acb1864f9554a55a25d5b2deb331ec12cf2314e54e2eb3e4cc7ab29aa47875d89f0c326d2e8caec60b2e962b4ada35a72f1232cd6f42d8f5d9592b456d66a990b56d3591aee5e554bb2b51769d5c5d85dded5797856cbda74f2224c95a60946699962fe2ccc3b8a923527a56ef4a797c6d15ba12eeaca928912eb3997692e2b4a52cdd6c61b065f37) (k 8 17 0x58c47d1d4f27d2f4b4bc25897898e62fe37897632ff1330c39a265fd86a73f8abdbcc1c78d528ca7438b32e4599865cb545cb069e17ab3226a98c6285869712e87979131cc97a1cc30dea79251bd35899132598697478bbcbc499468597753d676f11e518974c64a414b1608d54469f634faec5d947a58bb478599534baee5e146a39774b4fb2c5bd2f53d295694f5d81eede7f53ec6274bd2c453d4658982ad25ea5976cb2853e2e4cb4388d15a7f17c9f13e3e91a56cbd4ed3)))))))))))),
(k 0 0 0x0)
  ⟩

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  rcases hFmem with rfl | rfl | rfl | rfl | rfl
  ·
    refine use ([(108,true),(129,false),(110,false),(127,false)] ++ [(115,true)]) hs closedAll.1 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [hp1, hp2, h110, h127]
    · exact hFq q hq
  ·
    refine use ([(108,true),(129,false),(110,false),(127,false)] ++ [(115,false),(117,false),(118,false),(116,true),(114,false),(109,true)]) hs closedAll.2.1 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [hp1, hp2, h110, h127]
    · exact hFq q hq
  ·
    refine use ([(108,true),(129,false),(110,false),(127,false)] ++ [(115,false),(117,false),(118,false),(116,false),(114,false),(113,true)]) hs closedAll.2.2.1 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [hp1, hp2, h110, h127]
    · exact hFq q hq
  ·
    refine use ([(108,true),(129,false),(110,false),(127,false)] ++ [(115,false),(117,false),(118,false),(116,false),(114,false),(113,false),(111,false),(112,true),(109,false),(134,true)]) hs closedAll.2.2.2.1 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [hp1, hp2, h110, h127]
    · exact hFq q hq
  ·
    refine use ([(108,true),(129,false),(110,false),(127,false)] ++ [(115,false),(117,false),(118,false),(116,false),(114,false),(113,false),(111,false),(112,false)]) hs closedAll.2.2.2.2 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [hp1, hp2, h110, h127]
    · exact hFq q hq

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1.H1 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1.result
