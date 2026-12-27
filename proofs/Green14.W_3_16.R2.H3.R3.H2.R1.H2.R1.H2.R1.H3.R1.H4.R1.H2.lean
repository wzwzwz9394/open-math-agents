import OMAReductions.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_16.R2.H3.R3.H2.R1.H2.R1.H2.R1.H3.R1.H3.R1.H1.lean
-- Credit: @wholien, @jmillertasirio, @bigdegenenergy, Michael Siebert

/-
Branching certificate for `Green14.W_3_16.R2.H3.R3.H2.R1.H2.R1.H2.R1.H3.R1.H4.R1.H2`: first agreement at index two (`c 110 = true`, `c 127 = false`, `c 112 = false`, `c 125 = false`, `c 126 = !(c 111)`), extending one of 2 partial colouring(s).

The 238-cell lane-parallel compacting checker (`step`, `advance`, `pool`, `compact`, `trail`, `rejectFast`) and its soundness proof are adapted from the merged `Green14.W_3_16` certificate in the Source link above (based on Michael Siebert's lane-parallel propagation and @wholien's compacting 7-level trail).
-/

namespace OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2

variable {e : Nat}

/-- Colourings (true = red) on the cells below 238 whose cells below `e` agree with their mirrors. -/
def Sym (e N : Nat) (c : Nat → Bool) : Prop :=
  N = 238 ∧ e ≤ 119 ∧ ∀ x, x < e → c x = c (237 - x)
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
lemma pow_dbl (n : Nat) : 2 ^ (480 * 2 ^ (n + 1)) = 2 ^ (480 * 2 ^ n) * 2 ^ (480 * 2 ^ n) := by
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
def tiles : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := tiles n m
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 480 n))
lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 480 n = 480 * 2 ^ n := by
  change 480 <<< n = 480 * 2 ^ n
  rw [Nat.shiftLeft_eq]
lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 480) : tiles n m < 2 ^ (480 * 2 ^ n) := by
  induction n with
  | zero => simpa [tiles] using hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (480 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 480 * (2 ^ n * 2) = 480 * 2 ^ n + 480 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)
lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 480) (hj : j < 2 ^ n) (hx : x < 480) :
    Bit (tiles n m) (480 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    rw [bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 480 * j + x < 480 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 480 * 2 ^ n ≤ 480 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (480 * j + x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 480 * j + x - 480 * 2 ^ n = 480 * (j - 2 ^ n) + x by omega]
      exact ih hh
def AtBit (j m x : Nat) : Prop := Bit m (480 * j + x)
def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b
lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)
lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1
def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 480 → ¬ AtBit j m x
lemma low_lt_480 {N : Nat} (hN : N ≤ 238) : low N < 2 ^ 480 := by
  change (1 <<< N) - 1 < 2 ^ 480
  rw [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ N ≤ 2 ^ 238 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 238 < 2 ^ 480 := Nat.pow_lt_pow_right (by decide) (by decide)
  omega
lemma masked_M (N g : Nat) (hN : N ≤ 238) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_480 hN) hj hhi).mp h)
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
lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 242)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (480 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 242)
    (hm : Masked N g m) (h : AtBit j (shL1 (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 480 * j + x - k = 480 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 480 * (j' + 1) + x - k = 480 * j' + (480 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (480 + x - k) (by omega) (by omega) (by omega) hb)
lemma rawR_at {N g k m j x : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 242)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftRight m k) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (480 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp h
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma rawL_at {N g k m j x : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 242)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftLeft m k) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp h
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 480 * j + x - k = 480 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 480 * (j' + 1) + x - k = 480 * j' + (480 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (480 + x - k) (by omega) (by omega) (by omega) hb)
def force3 (_M d r : Nat) : Nat :=
  let d2 := 2 * d
  Nat.lor (Nat.lor (Nat.land (Nat.shiftRight r d) (Nat.shiftRight r d2))
                   (Nat.shiftLeft (Nat.land r (Nat.shiftRight r d2)) d))
          (Nat.shiftLeft (Nat.land r (Nat.shiftRight r d)) d2)
lemma force3_sound {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : 2 * d ≤ 242)
    (hmr : Masked N g r) (fr : Fact N c true j r) :
    Fact N c false j (force3 (tiles g (low N)) d r) := by
  intro x hx h
  unfold force3 at h
  dsimp only at h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨ha, hb⟩ := bit_and.mp h1
      obtain ⟨hx1, hr1⟩ := rawR_at hN hj hx (by omega) hmr ha
      obtain ⟨hx2, hr2⟩ := rawR_at hN hj hx hd' hmr hb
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
    · obtain ⟨hdx, h'⟩ := rawL_at hN hj hx (by omega) (masked_and_left hmr) h2
      obtain ⟨hr0, hb2⟩ := bit_and.mp h'
      obtain ⟨hx2, hr2⟩ := rawR_at hN hj (by omega) hd' hmr hb2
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
  · obtain ⟨hdx, h'⟩ := rawL_at hN hj hx hd' (masked_and_left hmr) h3
    obtain ⟨hr0, hb1⟩ := bit_and.mp h'
    obtain ⟨hx1, hr1⟩ := rawR_at hN hj (by omega) (by omega) hmr hb1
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
    (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 242) (hmb : Masked N g b)
    (ha : Run N c j d p a) (hb : Run N c j d q b) :
    Run N c j d (p + q) (Nat.land a (shR1 (tiles g (low N)) (p * d) b)) := by
  intro x hx h
  obtain ⟨ha0, hb0⟩ := bit_and.mp h
  obtain ⟨hpa, hca⟩ := ha x hx ha0
  obtain ⟨hxp, hbb⟩ := shR1_at hN hj hx hpd hmb hb0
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
    Need N c j d 16 (shR1 (tiles g (low N)) (15 * d) (tiles g (low N))) := by
  intro x hx h
  obtain ⟨hx1, _⟩ := shR1_at hN hj hx (by omega) (masked_M N g hN) h
  refine ⟨hx1, ?_⟩
  by_contra hno
  push Not at hno
  apply hn; left
  refine ⟨false, x, d, hd, by simpa using hx1, ?_⟩
  intro t ht
  exact Bool.eq_false_iff.mpr (hno t.val (by omega))
lemma need_left {N : Nat} (hN : N ≤ 238) {c j g d p q st r}
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 242) (hmr : Masked N g r)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d q r) :
    Need N c j d p (Nat.land st (shR1 (tiles g (low N)) (p * d) r)) := by
  intro x hx h
  obtain ⟨hst, hsr⟩ := bit_and.mp h
  obtain ⟨hx1, t, ht, hct⟩ := hs x hx hst
  obtain ⟨hxp, hrx⟩ := shR1_at hN hj hx hpd hmr hsr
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
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 242) (hmst : Masked N g st)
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
    (hj : j < 2 ^ g) (hd : d ≤ 242) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 2 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.land st (shR1 (tiles g (low N)) d b)) (shL1 (tiles g (low N)) d (Nat.land st b))) := by
  intro x hx h
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨bst, br⟩ := bit_and.mp h1
    obtain ⟨_, t, ht, hct⟩ := hs x hx bst
    obtain ⟨hx1, bb⟩ := shR1_at hN hj hx hd hmb br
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
  let b2 := Nat.land b (shR1 M d b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let st16 := shR1 M (15 * d) M
  let st8 := Nat.lor (Nat.land st16 (shR1 M d8 b8)) (shL1 M d8 (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  Nat.lor (Nat.land st2 (shR1 M d b)) (shL1 M d (Nat.land st2 b))
lemma force15_sound {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 15)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let b2 := Nat.land b (shR1 M d b)
  let b4 := Nat.land b2 (shR1 M (2 * d) b2)
  let b8 := Nat.land b4 (shR1 M (4 * d) b4)
  let st16 := shR1 M (15 * d) M
  let st8 := Nat.lor (Nat.land st16 (shR1 M (8 * d) b8)) (shL1 M (8 * d) (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (shR1 M (4 * d) b4)) (shL1 M (4 * d) (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (shR1 M (2 * d) b2)) (shL1 M (2 * d) (Nat.land st4 b2))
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
def step (_e g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let r0 := Nat.land (s.1) M
  let b := Nat.land (gatherAcc (fun d => force3 M d r0) 118 s.2) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 r0) M
  (r, b)
def advance (e g M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance e g M n (step e g M s)
def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (480 * 2 ^ g) ∧ s.2 < 2 ^ (480 * 2 ^ g)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma step_sound {N g j : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal e N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step e g (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  let M := tiles g (low N)
  have hMlt : M < 2 ^ (480 * 2 ^ g) := tiles_bound g (low_lt_480 hN)
  let r0 := Nat.land (s.1) M
  have fr0 : Fact N c true j r0 := fact_and_left fr
  have hmr0 : Masked N g r0 := masked_and_M hN
  let b := Nat.land (gatherAcc (fun d => force3 M d r0) 118 s.2) M
  have fb' : Fact N c false j b := fact_and_left <| gatherAcc_fact 118 s.2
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
    have h1 : tiles n 1 < 2 ^ (480 * 2 ^ n) := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have h2 : tiles n (Nat.shiftLeft 1 238) < 2 ^ (480 * 2 ^ n) :=
      tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) (480 * 2 ^ n)) =
      tiles n 1 + tiles n 1 * 2 ^ (480 * 2 ^ n) from (eq_testBit_add_pow h1).symm]
    rw [show Nat.lor (tiles n (Nat.shiftLeft 1 238)) (Nat.shiftLeft (tiles n (Nat.shiftLeft 1 238)) (480 * 2 ^ n)) =
      tiles n (Nat.shiftLeft 1 238) + tiles n (Nat.shiftLeft 1 238) * 2 ^ (480 * 2 ^ n) from
        (eq_testBit_add_pow h2).symm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)
def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 238)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))
lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1
lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (480 * 2 ^ (n + 1))) :
    firstPerLane (n + 1) M1 x =
      firstPerLane n M2 (x % 2 ^ (480 * 2 ^ n)) +
      firstPerLane n M2 (x / 2 ^ (480 * 2 ^ n)) * 2 ^ (480 * 2 ^ n) := by
  set S := 480 * 2 ^ n
  let x1 := x % 2 ^ S
  let x2 := x / 2 ^ S
  have hx1 : x1 < 2 ^ S := Nat.mod_lt x (Nat.two_pow_pos S)
  have hxeq : x = x1 + x2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
  have hgd : tiles n (Nat.shiftLeft 1 238) < 2 ^ S :=
    tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
  have ht1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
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
lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 480) (hx : x < 2 ^ (480 * 2 ^ g))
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
    set S := 480 * 2 ^ n
    have hlt1 : firstPerLane n 0 (x % 2 ^ S) < 2 ^ S := by
      have hm : firstPerLane n 0 (x % 2 ^ S) ≤ x % 2 ^ S := Nat.and_le_left
      exact lt_of_le_of_lt hm (Nat.mod_lt _ (Nat.two_pow_pos S))
    have hdiv : x / 2 ^ S < 2 ^ S := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
      exact hx
    rw [eq_testBit_add_pow hlt1] at hby hbz
    by_cases hjn : j < 2 ^ n
    · have hby' : Bit (firstPerLane n 0 (x % 2 ^ S)) (480 * j + y) := by
        rcases bit_or.mp hby with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 480 hjn; omega
      have hbz' : Bit (firstPerLane n 0 (x % 2 ^ S)) (480 * j + z) := by
        rcases bit_or.mp hbz with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 480 hjn; omega
      exact ih (Nat.mod_lt _ (Nat.two_pow_pos S)) hjn hby' hbz'
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 480 * j := Nat.mul_le_mul_left 480 (by omega)
      have hle : S ≤ 480 * j + y := by omega
      have hle2 : S ≤ 480 * j + z := by omega
      have hby' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) y := by
        rcases bit_or.mp hby with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 480 * j + y - S = 480 * (j - 2 ^ n) + y by rw [Nat.mul_sub_left_distrib]; omega] using hb
      have hbz' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) z := by
        rcases bit_or.mp hbz with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle2 (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 480 * j + z - S = 480 * (j - 2 ^ n) + z by rw [Nat.mul_sub_left_distrib]; omega] using hb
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
    Masked N g mask ∧ mask < 2 ^ (480 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let x := Nat.land M (pool g M s)
  have hMlt : M < 2 ^ (480 * 2 ^ g) := tiles_bound g (low_lt_480 hN)
  have hx : x < 2 ^ (480 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hMlt
  refine ⟨?_, lt_of_le_of_lt Nat.and_le_left hx, ?_⟩
  · intro j w hj hlo hhi h
    exact masked_M N g hN j w hj hlo hhi (bit_and.mp (firstPerLane_sub h)).1
  · intro j y z hj hy hz hby hbz
    exact firstPerLane_uniq (by omega) hx hj hy hz hby hbz

def splitLanes (g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let mask := pickMask g M s
  let off := Nat.shiftLeft 480 g
  (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 off),
   Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) off))
lemma splitLanes_sound {N g : Nat} (hN : N ≤ 238) {c : Nat → Bool} {s : Nat × Nat} {j : Nat}
    (hj : j < 2 ^ g) (hs : StateOk N g j c s) (hms1 : Masked N g s.1) (hms2 : Masked N g s.2)
    (h1lt : s.1 < 2 ^ (480 * 2 ^ g)) (h2lt : s.2 < 2 ^ (480 * 2 ^ g)) :
    let sp := splitLanes g (tiles g (low N)) s
    ∃ j', (j' = j ∨ j' = j + 2 ^ g) ∧ j' < 2 ^ (g + 1) ∧ StateOk N (g + 1) j' c sp := by
  dsimp only [splitLanes]
  set M := tiles g (low N)
  set mask := pickMask g M s
  set off := 480 * 2 ^ g
  have hoff : Nat.shiftLeft 480 g = off := tiles_shift_eq g
  obtain ⟨hmask_m, hmask_lt, hmask_uniq⟩ := pickMask_props hN s
  have hs1m_lt : Nat.lor s.1 mask < 2 ^ off := Nat.or_lt_two_pow h1lt hmask_lt
  have hs2m_lt : Nat.lor s.2 mask < 2 ^ off := Nat.or_lt_two_pow h2lt hmask_lt
  have hs1'_lt : Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 480 g)) < 2 ^ (480 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 480 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le hs1m_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right h1lt (Nat.two_pow_pos _)
  have hs2'_lt : Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 480 g)) < 2 ^ (480 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 480 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le h2lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right hs2m_lt (Nat.two_pow_pos _)
  have hm_lor : ∀ a b, Masked N g a → Masked N g b → a < 2 ^ off → b < 2 ^ off →
      Masked N (g + 1) (Nat.lor a (Nat.shiftLeft b (Nat.shiftLeft 480 g))) := by
    intro a b ha hb halt _ k x hk hxlo hxhi hkx
    rw [hoff] at hkx
    rcases bit_or.mp hkx with hL | hR
    · have hklt : k < 2 ^ g := by
        by_contra hge
        have hkle : off ≤ 480 * k := Nat.mul_le_mul_left 480 (by omega)
        exact Nat.not_lt_of_le (by omega) (bit_lt_bound halt hL)
      exact ha k x hklt hxlo hxhi hL
    · obtain ⟨hle, hbb⟩ := bit_up.mp hR
      have hkge : 2 ^ g ≤ k := by
        by_contra hlt
        have : 480 * k + x < off := by omega
        omega
      have hk' : k - 2 ^ g < 2 ^ g := by rw [Nat.pow_succ] at hk; omega
      have hsub_eq : 480 * k + x - off = 480 * (k - 2 ^ g) + x := by rw [Nat.mul_sub_left_distrib]; omega
      rw [hsub_eq] at hbb
      exact hb (k - 2 ^ g) x hk' hxlo hxhi hbb
  have hms1' : Masked N (g + 1) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 480 g))) :=
    hm_lor (Nat.lor s.1 mask) s.1 (masked_or hms1 hmask_m) hms1 hs1m_lt h1lt
  have hms2' : Masked N (g + 1) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 480 g))) :=
    hm_lor s.2 (Nat.lor s.2 mask) hms2 (masked_or hms2 hmask_m) h2lt hs2m_lt
  have h_lo_1 : ∀ x < N, AtBit j (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 480 g))) x ↔
      AtBit j s.1 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 480 * j + x < off := by omega
    simp only [Nat.not_le_of_gt hlt, false_and, or_false, AtBit]
    exact bit_or
  have h_lo_2 : ∀ x < N, AtBit j (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 480 g))) x ↔
      AtBit j s.2 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 480 * j + x < off := by omega
    simp [Nat.not_le_of_gt hlt, AtBit]
  have h_hi_1 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 480 g))) x ↔
      AtBit j s.1 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 480 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit (Nat.lor s.1 mask) (480 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound hs1m_lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 480 * (j + 2 ^ g) + x - off = 480 * j + x by rw [Nat.mul_add]; omega]
    rfl
  have h_hi_2 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 480 g))) x ↔
      AtBit j s.2 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 480 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit s.2 (480 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound h2lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 480 * (j + 2 ^ g) + x - off = 480 * j + x by rw [Nat.mul_add]; omega]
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
      let off := Nat.mul 480 l.size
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
          have hlt : 480 * j + x < 480 * l.size := by dsimp only [l] at *; omega
          exact hfrj x hx ((join_lo hlt).mp hrx)
        · intro x hx hbx
          have hlt : 480 * j + x < 480 * l.size := by dsimp only [l] at *; omega
          exact hfbj x hx ((join_lo hlt).mp hbx)
      | false =>
        have fb' : Fact N c false 0 (Nat.lor s.2 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fb x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h l.tailCode (s.1, Nat.lor s.2 bit) fr fb' with
          ⟨hrpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_right _ hrpos, l.size + j, Nat.add_lt_add_left hj l.size, ?_, ?_⟩
        · intro x hx hrx
          have hle : 480 * l.size ≤ 480 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 480 * (l.size + j) + x - 480 * l.size = 480 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hrx
          rw [hsub] at this
          exact hfrj x hx this
        · intro x hx hbx
          have hle : 480 * l.size ≤ 480 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 480 * (l.size + j) + x - 480 * l.size = 480 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hbx
          rw [hsub] at this
          exact hfbj x hx this
    · dsimp only [leaf]
      exact ⟨by decide, 0, by decide, fr, fb⟩
def ClosedState (e N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal e N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
lemma active_step {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (480 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (480 * off))) (480 * j) := by
  rw [bit_or, bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 480 * (k + off) - 480 * off = 480 * k by rw [Nat.mul_add]; omega]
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
      let off := Nat.shiftLeft 480 g
      let keep := low off
      let l := compact g (Nat.land a keep) (Nat.land s.1 keep, Nat.land s.2 keep)
      let r := compact g (Nat.shiftRight a off) (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off)
      ⟨Nat.add l.count r.count, joinBits (Nat.mul 480 l.count) l.red r.red,
        joinBits (Nat.mul 480 l.count) l.blue r.blue⟩

private lemma nonzero_mask {a i : Nat} (h : Bit a i) : Nat.beq a 0 = false := by
  cases e : Nat.beq a 0 with
  | false => rfl
  | true =>
    have hz := Nat.beq_eq.mp e
    simp [hz, Bit] at h

private lemma compact_cover {c : Nat → Bool} :
    ∀ (g a : Nat) (s : Nat × Nat) (j : Nat),
      j < 2 ^ g → Bit a (480 * j) →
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
    let off := Nat.shiftLeft 480 g
    let keep := low off
    let l := compact g (Nat.land a keep) (Nat.land s.1 keep, Nat.land s.2 keep)
    let r := compact g (Nat.shiftRight a off) (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off)
    have hoff : off = 480 * 2 ^ g := tiles_shift_eq g
    rw [compact, nonzero_mask ha]
    change ∃ k < l.count + r.count, Fact 238 c true k (joinBits (480*l.count) l.red r.red) ∧
      Fact 238 c false k (joinBits (480*l.count) l.blue r.blue)
    by_cases hleft : j < 2 ^ g
    · have ha' : Bit (Nat.land a keep) (480*j) := bit_and.mpr ⟨ha, bit_low.mpr (by omega)⟩
      obtain ⟨k,hk,hfr,hfb⟩ :=
        ih _ (Nat.land s.1 keep, Nat.land s.2 keep) j hleft ha' (fact_and_left hr) (fact_and_left hb)
      change k < l.count at hk
      refine ⟨k, by omega, ?_, ?_⟩
      · intro x hx h
        exact hfr x hx ((join_lo (by omega : 480*k+x < 480*l.count)).mp h)
      · intro x hx h
        exact hfb x hx ((join_lo (by omega : 480*k+x < 480*l.count)).mp h)
    · let j' := j - 2 ^ g
      have hj' : j' < 2 ^ g := by
        rw [Nat.pow_succ] at hj
        dsimp [j']
        omega
      have hshift (x : Nat) : 480*j' + x + off = 480*j + x := by
        dsimp [j']
        omega
      have ha' : Bit (Nat.shiftRight a off) (480*j') :=
        bit_down.mpr (by simpa only [Nat.add_zero] using (hshift 0).symm ▸ ha)
      have shiftFact {v : Bool} {m : Nat} (hf : Fact 238 c v j m) :
          Fact 238 c v j' (Nat.shiftRight m off) := by
        intro x hx h
        have hx' := bit_down.mp h
        change Bit m (480*j'+x+off) at hx'
        rw [hshift] at hx'
        exact hf x hx hx'
      obtain ⟨k,hk,hfr,hfb⟩ := ih _ (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off) j' hj' ha'
        (shiftFact hr) (shiftFact hb)
      change k < r.count at hk
      refine ⟨l.count+k, by omega, ?_, ?_⟩
      · intro x hx h
        have hc := (join_hi (by omega : 480*l.count ≤ 480*(l.count+k)+x)).mp h
        exact hfr x hx (by
          change Bit r.red (480*(l.count+k)+x-480*l.count) at hc
          rwa [show 480*(l.count+k)+x-480*l.count = 480*k+x by omega] at hc)
      · intro x hx h
        have hc := (join_hi (by omega : 480*l.count ≤ 480*(l.count+k)+x)).mp h
        exact hfb x hx (by
          change Bit r.blue (480*(l.count+k)+x-480*l.count) at hc
          rwa [show 480*(l.count+k)+x-480*l.count = 480*k+x by omega] at hc)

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

private def active (g n : Nat) : Nat := Nat.land (tiles g 1) (low (Nat.mul 480 n))

private lemma active_bit {g n j : Nat} (hj : j < 2 ^ g) (hn : j < n) :
    Bit (active g n) (480*j) := by
  refine bit_and.mpr ⟨?_, bit_low.mpr (Nat.mul_lt_mul_of_pos_left hn (by decide : 0 < 480))⟩
  exact (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 480)).mpr
    (by simp [Bit] : Bit 1 0)

private def unresolved (a : Nat) (s : Nat × Nat) : Nat :=
  Nat.land a (Nat.xor a (diffuse 8 (Nat.land s.1 s.2)))

private lemma unresolved_bit {g j c a s} (hj : j < 2 ^ g) (hs : StateOk 238 g j c s)
    (ha : Bit a (480 * j)) : Bit (unresolved a s) (480 * j) := by
  apply bit_and.mpr
  refine ⟨ha, ?_⟩
  unfold Bit
  rw [testBit_xor', show a.testBit (480 * j) = true from ha]
  cases eq : (diffuse 8 (Nat.land s.1 s.2)).testBit (480 * j) with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨x, hx, hb⟩ := (diffuse_bit 8 (Nat.land s.1 s.2) (480 * j)).mp eq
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
  have hM := tiles_bound g (low_lt_480 (by decide : 238 ≤ 238))
  exact ⟨fact_and_left hr, fact_and_left hb, masked_and_M (by decide),
    masked_and_M (by decide), land_lt_of_lt hM, land_lt_of_lt hM⟩

private def trail : List Nat → Nat → Nat → (Nat × Nat) → Bool
  | [], _, _, _ => false
  | fuel :: tail, g, a, s =>
    let t := advance 0 g (tiles g (low 238)) fuel s
    let a' := unresolved a t
    match Nat.beq a' 0 with
    | true => true
    | false =>
      let z := compact g a' t
      let g' := width z.count
      let u := active g' z.count
      trail tail (Nat.add g' 1) (Nat.lor u (Nat.shiftLeft u (Nat.shiftLeft 480 g')))
        (splitLanes g' (tiles g' (low 238)) (clipped g' z.red z.blue))

private lemma trail_sound {c : Nat → Bool} (hn : ¬ Goal 0 238 c) :
    ∀ (rounds : List Nat) (g a : Nat) (s : Nat × Nat) (j : Nat),
      j < 2 ^ g → StateOk 238 g j c s → Bit a (480 * j) →
      trail rounds g a s = true → False := by
  intro rounds
  induction rounds with
  | nil =>
    intro g a s j hj hs ha h
    simp [trail] at h
  | cons fuel rounds ih =>
    intro g a s j hj hs ha h
    let t := advance 0 g (tiles g (low 238)) fuel s
    let a' := unresolved a t
    let z := compact g a' t
    let g' := width z.count
    let u := active g' z.count
    have ht : StateOk 238 g j c t := advance_sound (by decide) hj hn fuel s hs
    have ha' : Bit a' (480 * j) := unresolved_bit hj ht ha
    obtain ⟨k, hk, hfr, hfb⟩ := compact_cover g a' t j hj ha' ht.1 ht.2.1
    change k < z.count at hk
    have hk' : k < 2 ^ g' := lt_of_lt_of_le hk (width_ge z.count)
    have hclip : StateOk 238 g' k c (clipped g' z.red z.blue) := clip_sound hfr hfb
    obtain ⟨k', hk'', hbound, hst⟩ :=
      splitLanes_sound (by decide) hk' hclip hclip.2.2.1 hclip.2.2.2.1
        hclip.2.2.2.2.1 hclip.2.2.2.2.2
    have hact := active_step hk'' (active_bit hk' hk)
    rw [← tiles_shift_eq] at hact
    change (match Nat.beq a' 0 with | true => true | false => _) = true at h
    rw [nonzero_mask ha'] at h
    exact ih _ _ _ _ hbound hst hact h

private def rejectFast (g h code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add h 1) code s
  (Nat.ble z.size (Nat.shiftLeft 1 g)) &&
    trail [3, 2, 2, 2, 2, 2, 2, 5] g (active g z.size) (clipped g z.red z.blue)

private lemma rejectFast_sound {g h code : Nat} {s : Nat × Nat}
    (hchk : rejectFast g h code s = true) : ClosedState 0 238 s := by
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
  exact trail_sound hn [3, 2, 2, 2, 2, 2, 2, 5] _ _ _ j hj' (clip_sound hfr hfb) (active_bit hj' hj) htrail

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
    (hk : rejectFast g h c s = true := by decide +kernel) : ClosedState 0 238 s :=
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

/-- A closed state excludes every avoiding board with the listed cells. -/
private theorem use {c : Nat → Bool} {R B : Nat} (F : List (Nat × Bool))
    (hcl : ClosedState 0 238 (R, B)) (hR : maskOf true F = R) (hB : maskOf false F = B)
    (hr : ∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true)
    (hb : ∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false)
    (hF : ∀ q ∈ F, c q.1 = q.2) : False := by
  have hn : ¬ Goal 0 238 c := by
    rintro (⟨b, a, d, hd, hbd, hap⟩ | hns)
    · cases b with
      | true =>
        simp only [if_true] at hbd hap
        exact hr a d hd hbd (fun t => hap ⟨t.val, by omega⟩ (by change t.val ≤ 2; omega))
      | false =>
        simp only [Bool.false_eq_true, if_false] at hbd hap
        exact hb a d hd hbd (fun t => hap t (by omega))
    · exact hns ⟨rfl, by decide, fun x hx => absurd hx (Nat.not_lt_zero x)⟩
  subst hR hB
  exact hcl c hn (mask_fact true F hF) (mask_fact false F hF)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private theorem part1 : ClosedState 0 238 (0x10040c001000000000000000000000000, 0x210e7210002000000000000000000000000) :=
  (br 87
(k 8 19 0x9b4de66a185151d4c4c586956515314753f330b1a291e2ad3e4c61b4365c5d2d29c8b93e65c1d1f0adccd36234c526cb724ca390649c8516a79454c51d24c8953c9b242ab1364994e8b09b5b91253a3e778691741d2f29c49a6d1f0a29b60a1b52d4850aab54c6c17e74ccd3b8b89e10d56d1a4d8f653cbd43242869369311a4c9ab178dacc5584db54a1a5f372ae764e5438b84d643372ae62839319692f4b462cc4878893b5bc62a864ec934db54a197e469124daae3a8f94729c649074986d285569b1114e6768eab68d1219d8932851198a3ac58d84dcbd472ad354fd1d4c61a10e4ca3d1b27c2663b0d2ad53032768d84855f2666a8893646c0d0d49881a35354a50e4588d21d5610e99c6d52242a95b85153997a970d4b5371d4b122d3b9391d46d332a45b83aaee3)
(br 72
(br 157
(k 7 16 0x285270e695ab63293a719426aa6c8723c4d91a6294249aec558c553996838a72acad959324da2d4f24262a6a46caecc5334ad0f4d453c852f4da3b0320a4298a9a89919c8f2ac974d9354ad112d5512663ab3)
(k 8 19 0x2736555505099a7e62d55458b86d285118da3e81e654d0b14fd3d16243aca6290b593a62ea58595d3175363642e3e2d4d5556235d2b29e962629aa3498d5b57d3a68a47d375160b2120650cd5605458b9215163e95cd42d6728ba0a55a6a2ccab415330d095ac4832b49b285762ed4729d1f2645893288aaccb39d16264ab3a61a2644c9d282a429b22cad1bca2a0e9ea0a9c91144932ab38d8e10799aec4448f39ce641e670b03399a86cb22232c8f8592b8bb4d3f27584af8b18b90347c81a7ab513485558c531d0e28a4fa1565354c518b351d50d348628935a91f6a9c7591d4f210ec722c9f40d43075559626d0775a962a2c850d4480d643a8685314b542e8b595453140c6a91a1e48d3a9b493aa242d1fbaa6ea2cd41dea288a629ba3f0d4c8b32ad311626d28a46a63351568da8abead321435d31d))
(br 77
(br 152
(k 8 14 0x15a559334b53282a5ec73a493a5a416669f4ec9093a38e4e8b2a6959a64bdc643505a18bf324b13553d3a42b6d29bc16662566ae645aaaa629ab5d1d25693b494367250d3925264ccd2b4dca1d268a26a6918e71a6a792acabb24e990c5c27a749de2ea7a963a4b76391759a6e978791a5452ace932642272a29932f4861b1b0daaba3a86824cb18b90e9d9e4aea1a97a656a27645ac4a127c99629214ecb1c5c8f4de6a12f5aab299324e9276ab03)
(br 157
(k 7 15 0x7d284c526ed34ac4f51d525276596e9aa4283ba42d53725d5643c9d538b12fca7284209428d8faab474da10f4f56d374aca73bc0d2903a52658aecd34791741d0b46d034e90b71a562425f9d34511e94a3643a150555aa43a4c61cd1b23cb1234998594334d034390b4a51b5ba2c909d24e49ca925a9d3212e6a5a8a82cce2e94935215052d48f878b74de36b3)
(k 8 20 0x28671c5d374bd2b0b74de2e71ccd11153a1a572d26e8b92f50ce92c53d555512d6ca31d0d544b122d9616a62c852b96a231b2a254a5b071325498a5691a51cb34bd172acbe4bd354b53371855aa421cbf63aae99a66a221d1745c0c12120b4f5ccb129ea69ba8643a569f6998e286877195b18d432862c666cb09f54c6f2ae86d315b50e5e5588eae6772a5435894547535909432ae7ae326a9ea3aa2cae2e257454f471d5c95aa63990d1cc9d41a66719574909ea658e4fb2c2661a4793a5b90e719aa55a849ea572d4461618f0b1bc8738d43152a19c6ab8395d27aa1c5d2b1454e60a7493997c349e9429698a588aaa98dc9d4d)))
(k 8 21 0x85264b72ec2248f23535909d2ab0c5499aa22ed5315162ae06b111e1a50a468ea9491b2150d1b532b304923ce9469123a483559325898aa90b3996a7cfe160cb4f952639170b34e869d8d531c31ebf3f45e5631e5a4b4774edc6978bb20c9313e549268baaccb38e0e2428b08b5392e55c345595ac714e41a0e95a5aa98d8a72c444a6a64aacad0ad3c9124cad4c70aab48ab27d0aa9818ab2ae9695a9318e45b2d2f4ec7718e6ac0e3e29d1f2d4ab2644344c9b521398cba18ab699172ad0b71a2c2565a9431723da62852129d1b52c4c94290cedc68f9dc22f454352946c8f225a61145524245a568ba155571855414c546d0646d0723c4ecaa45a3642b8cee509ce8f882a851d39c8555aa42b48b6596e7195255b1c41a52878434a12ad964191f0b4a495b07176988bb2cbb29d2f41e869f93a1d4d))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private theorem part2L : ClosedState 0 238 (0x1040004400000000000000000000000000, 0x4b1118000000000000000000000000000) :=
  (br 148
(br 144
(br 166
(k 7 16 0xc0b42c4aa4c1302a8ae48fa1a1774347c38a5e8f94e9f2166d96ed7549921c6699af4356d4f5ce14999964a897a3ec132e1ba94b419699a5a9d2345d99e6598e6496eb39aea909f32686b39aeb934e0e2ed4735c3d324c134e1a85d848394f46d672c34356d1f52d575a53a468e3274db52d0b26697a86e734d571ef1f6099f01)
(br 150
(k 7 12 0x6763e83a54b521abc8db8394f56e462a657b8e3e85aa486a9e3a94ac90794f859a15766b88baec83a2e9f25c8bb5d521730745d8213b074359285d845c92a584b93260e8ba176906bc358970552609eb41)
(br 122
(k 0 0 0x0)
(br 78
(k 0 0 0x0)
(br 160
(k 5 13 0x46cb33ad1a3e94a73d744ad0d13b38d67dc90ac092bce9c6baa901af374af3a71ae9cec1644b5)
(k 8 21 0x579969d864c8dcea90ca2bd3b4a8fac114b54983852e671b0ac090aa59ce65da51f09f25ea5aec97324d730e9194e71e355359276738bb2bce7c6d45571b63dd0743483a17615291f1d737187071ee61c3561468f755c9f1794fc7c47dd70d23e27e6e97c1c8db5ca5aae9da3e88cad724a827e6eaf26e958eb1f0729308735c9f9bb9c7b9c693a36859ce8fcec95c444dd4b20937388d4992411c61a39d1742ec223f471264faaf3742d4bbca342a8e271916368fab9608eb3dcd74bc56e7638e8f1f073aaf23a3997070cb39d1f5ccb326ca325ea72470716ee324d7638ca74f89b3149329d92ab9af371c147f1238ae25cec2a5cad52216ada0e8d9868d31c73a3e39e8ea590b39e7647d371ee4598659a373b42ce752d1a34b06035d))))))
(br 84
(br 152
(k 8 20 0x59ce327d471c70f52c759c72b1ae718f538d769593ea38579ceabdc61edb2964ac9f51c32ee30f6d99f8948c8590b49d1f46d765aca321673a3e932ddae4354f3dc51b2e1e4f94b3de4643d232edc61765b996f73acd0ad65bb5ce3958314a528d272bd964391ea79c632c3c7396e25596d7276529c6bb19653a7c65afe4397348d5f9dcadb75d091bdd2f1669196e87996dbb9857a3e6590ef736c2bd456d9ee91c3e563dcdb1467b99e6ddc537718f739ccf46d364ace7057b6e7ec1c3ccfb0db48799eb39c693ad691a5e35c9f43d8e1ae87acec719675a5f0d16763bd448e1a5bb8cb259d2f3d51f6068e254652946117b59d79656e635d2f27d477a9c6b6965b74d)
(br 160
(k 8 17 0x27e5da46a1835eda96a76a6d3c73a4665aae9da5b612768de75272bea793e93d0db61714f8c7649ae5da8edb1b67199e87b396d51499d9d4d5765f0722e999073253b193337b94628e46a5a5f0d1b6a58b72cd1b978b722caebdd5e12657916eb36d6729eaebdeca16e4f95edb52ca33acaebdd962baa2c1ca30b758567aebde762bd4771cac15645a7eeb50d2313f2b0b593f5d58d6f57d8986a9eb0cece37ba2e4cd2b49ce3b393b59d575365f37)
(br 96
(k 7 13 0x216d751d0f27cbb45c85a465da2e7b93b75c7c9ba468d977071617b98e9182fa765bbdd2352c8b75c3447d3750e7e51cbb43e1ae31465b56514727e6ea7d75ee5965e5c589586972b087a36934bd4348d3b49c5e4c293cb5458390f38d3b2be56db)
(k 8 16 0x1434fe168da5e9dacead9c6f543c978f79f93b63a2f1f15b4bd3331d1f50d3b96a3659d2fa2c1c43d174edb67b9c60936b90a5d90e4fb6ce3a586b9d72f52e8aa3cac9d92f52e3e4d94551c38e979d95d7449d3b48d0f53d8e43d4d50d333ad23868f78b84bbdc87254d72cc4a90f679f93f45d67a3871a4685bdeba3dd0b39cb3126d721b0f38ccfa5835cc559ce39fa4e9da5b070962ed474eea693d0cb36d863a7e8bcdc9da6671a4675c342edee758bb73a8e6b9c743176a1a4621ce3b3c1c4ba8e9da46324bb51c96a8ed7838b335d0738e86db3089ba8f6d276a3a6e51ecf5d27f651b6599672ccdbab85bb5cb34349fa6ea9d75969d8d73ad173deca6122e9195d594c2a3d2e5761))))
(br 92
(k 8 16 0x20eeb14698b8c5f96e6ba0e759711655d2ac85a8ed7123aecc5ee35e962ed5d52c7198648dd65da96ae9c4b2d843acd7aecc4759af111d687b053f2b08aae8da1b46993643d3e5952d45dc4b0d74e21d669d955d4b6223dc9f22d83172560d795a7f5125b11574c10e7a2aa239ebaa6cc65e2ec4ad3153e1ed335c46b04b54385b6e28891488a6e591a66d574f238ceb25e5d8f6e735d46b309da5abb55d3334deea59ce52d3b758cf34c8fa46bb39c2edee4acc36b8f752c7948dd6739847b99e879ae73a8e61a96919c4b3a889da66bb2ccc3112d348c2ddee51916eb6089db4d4b276f735c91b9c95bae630d)
(br 100
(br 134
(k 6 14 0xf71fc2cd266591e6122c6391638a5ca32bc5193663966791244998a7ba963dc91b9e022bcf752ca31eea594791a0a642ecd7839ce4ad4d7ba34208da48d1a9694ec1)
(br 174
(k 7 16 0xdb3ac1958231c4ad4f24db6af214f728e021ef012caa218e45aacb31d67b9b63aabce2994441dcbf63a2e126eb42cf7959515066e8392b80911304b34053741c9bbc8eb41d01b0a341b65998f5138871186c2a094e3ae22a5)
(k 8 17 0x1646d2bc973ac5995e28cc71669593f50d8f6518e7ba9651d16021ee7597139d8f650825998f2d27220db537a08399160fe6d314751343d4b8b330a9671a885954536c052d60a644dd1f5451166539b6858539a8b332bb2a8a27e8f8739b68b0112b4dd1747cdac12c351c286d2da184991e4512bd1136cac639964fc7ee25b5074dc42b022168b010c8b52a5d96569ba5b112ca7421edb0bb6dc5cc747c1f5765598e5fbde0206385a8a8220edb3dceb0db5d98e599073dc50ee285b0ac78086393b073acb3a0a2259b2ac223f714dd1196a9439cbb599d67b842ee271444c15049b63ac231e0e3225da1f7130475a167b87136d9501191b8941b2a0259586562864ddc62e9ba344e9664cb334d)))
(br 96
(br 134
(k 8 17 0xa728f265b91675a4671a1e9310fc690f4bcb7b296552d2fa0abb3b1ae7593ea684baaca3aec7c719ae75cb441d0f38ceb9690720f414b52f20e5994f7143e7613e5bd754d8f83ae8e49db6871b69f05d1f492a6add5e1746d0675d9c6369c45194e839842cce2538c23921e4394e5b8728949a541b675a46af52d3b28d1f24f5a08a87a02934ed1f4b4254493eb51378f9073dd2616e4fbdd079d89dbdd5e4ad3b97887851a1cb35bcecaf0d34ee1e839d635cbb25c9f7ba4c83c8eca38d2f31d173dcd73ae9a8d1d628ceb3dcdb4bd4b4eeba27641b8852f52449049fb2a5a4b6d2a0871db56952d5d3ad234ee6299)
(br 174
(k 8 21 0x5f95eb345d074bcf710b35d8e8b89339d666d0979c4629f20e3dc95b6ce35785b8f6f741d0b30c7b93657b6d2731cb34bc83946759669f9d8f751ceb41ce38f86dc04bb35d471b628a7dce2ec9597e6b92b5398436c8341cc2104ea1848a1e8643a8db2cd07308e436d5ea59667127d2628ea5de53b1ae4fcc4e34ae22950d763966719b652c8d4ec91f065635e6e3a8af28d3b15e51b6c6d9269bace02256954f86dc047bb5c4edb6b5a472b27e62991574ed1f4452a28f1f41d0b23e88cac73c04d763855c7ce71a71126e2e2b6ab28d112ae5ba7688cadb62470744488cac919a71f4dd3e890eb42d3b639c638d01599b759)
(k 8 16 0x2ce2ac85a76a3308eb48d0b398d31ce954ba4ec72eca296d4b75a2c2a594b26e62a2d4c71cfc39cd346caf47e9b014a91f4dd614048093e99c28699d6719771f1a671a970128b31b8acc1ee61a54ab23d769f8226caa29b439d3b46d124c95f85143738ee8d95e69a5eab93b2be8a95808ccae26d2d4972ec4ed3a5ae1413e4caa76d73a762de5a93aae95838955c5410daa0a464bb8c5d8bb52d2b4515e49d353b2d662db12a97b0a12a69d3565809231474ad344f9865d92f658f8a6a4675a546d52e6f171695057323e9de94bb09598d2ee256c41ea6adcecaf47d4bc286d2dc8b2cc952de4b8c35dabcb792eb8d5ca2abf1f21e4dd474c6d311b696f22cb4a822c288a74991564fa26de6d2e280875a9e9fa4ec213e93c2d2cbb25ecb2b)))
(br 76
(br 152
(k 8 17 0x16739f26a392e7be64458a55993e25cf739db621f6f25d8f715444e90a3dcbf5bd276445997e64e57ad3684f9ce7be4da551d810e67392edbb88c09cc512fd27124539465f966611d67b9ce854adb43dc6b8af7b90e5197ec72cd264f89fb587592b7bb1e4615e5593e53b1cb339c579a64fafcc56d8db18e579165192f2b38c832154b5d18e428a33dd671ee57d4c854a87b9cedb07ba9f811f6026b93ec7aed3419eaf55e1e7b9d63adce3dccf9dc3410b71b6a4e2149347d4154581c8a96b5)
(br 168
(k 7 15 0x31c63a5491accced045986b9858e166616dea43dcdb39cbf5592b0e63ab1cdb57836d652336d66256a1b1caf25c5792f8520d4a36d232972b43d3a08b855a9c4959b60e746eda9511f23cd71f73b5d1ae4f8fb852958e6798a5aa242dec9a972b27ce2aca7235c91a7c5997357daea5cad39c29812148fce5454ae44294c228cb32085292ec7315125796a2bc973dd4b29639ad4e30d)
(br 160
(k 7 20 0x29ea190135ece5bd3925e57655a54d256a793925c3dce3316569c9ae7aa0e3de02db18e59a02930a59c79125e5680a72a5b2825db6b39467be4d8122e99a8f39b6863c1e5b7120e63a0238cf54ed8d95a553718e6198a4292b1052e39d3b3dcebb794d9ca965ac3436d67838a352cf73ae1a2ccaf1ae629676516671cee5634cc538cd73acb322e73cbe6f5d)
(k 8 20 0x36d5953d4746c6398a5994a4e8db5a9cc12696ab2b3368f72d4792ce1a52a5c7a84bd949f51e5686d2c33c9f3689da8ea5caf3a2cd4b86d740db49d1b919c649abc9f1b64f9364591ed321a4f9aea35f867a56a32669fb6c9722ea5a868fa6ed3598ac90f6dabca3618a727c792cca3628a535cb3434aca8628cbf53e468da8e52c7c2ce56a1a4e57636af286a78db21cbf15e44a9e8b1e4a32ceba1666d4352e9ca4c2fcdb85b9d8e0a324c8b31cc54ecc3c2d1463aa6599866168b590e73dcc7a2dc4639874d4e826d64b58f75292691ab3655ac0436d8e4e97e36d6625c9d528a3166d30c3a2a9a9d1a648ca58faae3226d134a5b29cec780b42612da2fccf7aab2171a1a7765254e0b0b4d80880a3e63d1eba2baa1b1d172d66f81))))
(br 90
(k 6 16 0xc68e7b6a3e26c79c2c356506da2c734bc6b21c9b1b697ab2972961a716640ee639af611a7595a61ab2c0497a56b08e71c501b6a9a49d04868a528c639ae69c349d8096511)
(br 78
(k 7 13 0x1969592b46e3e9dc055131459482a696d15b4edb66393e95e1602591c5110cfc2ac22c2ab388b72acc533d2d88a822fe026d051a08d210e3791469308bf47cc51446938828a736d8885128c5b94eaba3e51d360295)
(k 8 16 0x10106daec8f91e6db1e0231e22b0e1459c8f51e82b0af288a3e22d1731c59444f231c8b41cdbacd742a297aecc7164c2174492fc8517e2e85d639868225ebb3888faecc780c3419d763f916868f25190a1ad1f50c5596e53b5c5594e52c3435a862acb728ce76ba5a1ce4990abb1cea6b1e1b613081d45927e0e9ba57671b68ba5743077288c242c345da364b946d7a08185a946dae3ab1c85136439b63090abb0615da942ac9f6ba3ebf38821da63c936b739cd728ca51ae49a868b8a58f91f50e5639c9347e1abb126535ea535455763e73b1e0259ceb4e4719d72b45c958bb2fe86db13951daeb08d718eeb38e3f5d4b6229510a214ea528bf4ac3990b5127ca53889f5852b45c97c34591b4cb1d667a148bcde821c72b36d170c734cdb654b622c5)))))))))
(br 136
(br 152
(k 8 23 0x2566bd74d127c4fde42ecdb28e161d45d916519446175891aa689c7cbb4cd0b344db12d2495d2eca73095d1cde53b60a548533c57a3e44d9e6390b555475f48d5f8639052d3ac67a8e75db43ad465da965f9b7552c8c7266aab6c5fb8d820b3712fa2af0f4bd474dd53b68bfaa9371395ad5787a5ea3a6f6d18e8fa6f7d54f5ad11d66da54c236cc734a74097a6689dd5d66d8dbaab452d3a90a4ead45c5615556a718bb4cc52e164fa66aab6c29eeae360896bac5398edb38c43ce35190f97a26cf4ea04a51c4255b615e1fd1323caf27d0f6daec6daf2c13425d69236d1f40a26b53a94a1b652a54c21d72b2d42fc9f9392755e1e97b6d3a67a4427c4daaa4fb6d2a69835d3e35caf27d2b2b17e42d3b53b6ccf48b1459a5a68851a1e46acd473447252889cad2f35d3f33d4962902b9)
(br 168
(k 8 17 0x11b32e3e275c66995546cc375a468598b2102ac9b4ab5e161494a9031f0af2ed0b4a946a597f0f7185395e5ac7c8b35dd72b10b959c62d49d8798adb23e9785b94e47d3e45a1ee334c8593ed709f2dd766b916eb2d6562729da7f1f21687cdc32e168d897aed6729dd72b15642d0f4a946d73158e0bb2acc59790b6b86badcbf2d61f2b3d5b6892cc153a59534decf1f23687a6f2f48d6613f1f22d0f2fd2f42cd716e6b94e59916eb9585599e9dc7d2323691b9cd713b8f89f48d4e2ab1f35cab48d7671916eb0bf4fe570b90ae418b3f598eb2765608736a349d6388fa6eb93149d5864213b2b4e5b6c9)
(br 160
(k 7 14 0x1b6659d7170b395cbce722f3718634cc78993a45cc729dd64dd3f73d1c8ba4e9b9ce5f9ae44c612752a565755b49d9a66dd2582257491ae73a5513331134ddae698db1b6b2c4d2236d2344cd344b14485675fa9225455582db204555b69dd24488e240c84b39398318250d396d9672746ca573b8c554812433773a267198e59b3c674f54ccb21cf474ce42b6abac9)
(br 150
(k 7 16 0xd152cbf1ce4fb6d210eb34eb6408d78592f45cd7999174849d2ccc73454f679c713171489825c94a448d734eb624e2fcb76dcfcbb54c87cecd734e16758d734d572ad4345d4b0ebb0cfd4f9985fc3c87ce54f4ccb752d3b71885b5ca352ca5bace3a3cacb0ab29c82ce16d739c95b8d2a31d2b4fd17408cf51ca1af2e345da238ce756c9751e4337)
(br 156
(k 8 15 0x13f2b18a4e8db171795258a5ab6c2d48a56d4a558eb36ce3a491338d4918ea493ac536a2422695a92c738d135d22e758eb266db38d121d64ec7c95b8eaa32cbf56c156eb8fab68943cdb11f44a8ebcb8eba950db2553a5a94a52495294b5449e4b311343c8f2de66538a705592ec0ab2898fa8e99a55d610e5dabb1f4dd9e5e4891a949e3e89a75c6d10b322cd1428e333cf23691a292a98db791ae699ce678cf71d955526867a7c71a2c6d0a77597ed1448d352459b8d8ab9126539760daaaa358e689b636d554e8db2958ac9)
(br 164
(k 8 19 0x1d49d20c95a249128e4bd652ee668f8ab4fccb49cc36289096a5f8629869529d572e4b597cac17eab304b529d123cb1c255823cace16d70b923ebb4cd2f4dcd724616cf1664488963b4c117a3cad760b92449dbecbc58d124ececbecfc2ce56b3a7e9dd2e3e27ea5c7e1623e6b94e5ba577d23e9596f4b99bac53e3e51d43939635c45c63f4b51e6622f1f31cb39791f2cc2ed4b8ba373342d479bb9c2c717959ce2ecd727cbea972b9982fe7ea7a5e35ebf2b8588ba1651a249f1469d93e9162b6c8f96355d4b1a259c6d0b9b89dc7d4736e6630655abe9d94ebb1434ecc56dabe91243479395f51cb32bf0b4ec90956be8b35fabe57e971f4de56e3)
(k 8 14 0x4ed71634cade4c50c956cd79b8eb35e577d50c718738b93451f53ccf71d1e4e19f131ce659d71f9f93f1a6b48e32e6e34752e5614352e8ea9a3e59b9cd356cbc93a275a209752ceb79275276084d215722458ae39bd542d45a9554ab06f213e6d9c6678eb794890252840c7c71cdc3acdb9fa6f554e8c2af297a45611ae699b69f91347d3748d558b590b89a3b5324852049133cea0e3c899e7529491d0972095244cf2e4d18fcbef35d)))))))
(br 133
(br 144
(br 149
(k 7 11 0x4bca8abb5729e9fb2c34cb397a7e93cec1a6639af7da893b35d5750d4753ebb1f16e6395f5f9ee2af5f6bd24a3a3e5f94732d839f94955ebea793f55d731a69fc7ee3552bea993fb491f2fca3b073f57eaa35d53b0a932d)
(br 100
(k 6 11 0x27ecb27f2d0bb2ddee5998e61cec32d5153e66a1a7e97a770113b35cc33acd131ccbae87598f3faa868d55a16265b1f)
(br 92
(k 6 14 0x152bb2a291314d72268f8e32fc7d1ae4d53e622632d47ce34ec932dd8ac6a9aa8dc42686ba5e8fdf585262c2d36a2810baa865f8e7a698440d466238da96352753585a498ba1)
(br 84
(k 7 17 0xcb55c65adcc733ca1a8ed725a6593f4bd7553cb8d7549bcaaa32c9328e9fcb54924ea3a7e68a9f554e8cf5258b311764b89daaaa1a5abb51d4f2d49d738a1aed2d6599e21c932dd4f6bc7c8f96aa3a866299ee323e1dca70d723ccb49ccf53d2f98a3e9d985764d9c62ba6ba4e97927311af1f524e36296a91)
(br 104
(k 7 11 0x11f0723aaab795450112f45d06a391f4bcab5da029d1495da02aaa344693a8fa5ac1028a7551625595d85bcc55938d063dce33aa02950ab49d172ed961771f759c609b44d86a312755916b52ed9e2ac8724d4736d175f85552d5d9825fcc5ee91)
(k 8 19 0x2ecb72ccc32e2aca76a338c8f98e59b4cb08cb3b9369194d52d27a79c69d0c7a691f23ecbbea9498a9227699e1449a7697dcce3be89fa677117338e6299df6aab52262927549d0147c8730ccb5390126c751ecc334d467188fa9c9322c9da5a49996679ce53ccb8faed3a29ccf1968b8a734ccb8fa2667aed4a10e49a7440549288876da2e67a957e2948f1965d8bb28d7e9555873a5b3150d1f12d47d279888122c8f9cebb52d27646aaac88fdf52d646929d5e41c667a055553e625263f511164292e12fb99c77d408bea06ab015a8a333c8fa9c932b2a4a958a9104d97ea7ccca3ab7274bca4aaf3f808f71465d9ae5f94e5598e5992a40b9c2024093b7d3498b4998a260b380a86e724cf731e7618e719ce9fcc51396849a9ca330cb74b4bf38c5d96a6ba9296acc4a93a46b1c4ea063ec1))))))
(br 152
(br 84
(k 8 19 0x17641a1ed11064d8ca51126711ae46aba7199e1e90f6898233cd736d22390b350ccb53ee232e9a21e97a4e89aecc12dccb6d8a3a474550cb3ae34d6394d176a1996419ae48e86ba2feb8aecd71b65ca4547a989151e7e5155f25f4351e56614ed550f749cd72accf6592b8f90f23f714fce333e5a51e76304910b9bdce331e5771a4b143ba867a9364389324ecb6d8db1268fb5c83a986daec8310e9dc3da21966d9c70f20e7e36c93a8e9fa9a7598f2f3de9228f7127e87a9e9dd544ecab7b9b77d1ef495151f28a91cbe569d)
(br 92
(k 4 6 0x4ed274b4a4a7e87a56b310fbc949a8a4ed1)
(br 104
(k 8 14 0x29a87a7644e3eb5234539569106953956489829502ad495d8e47543d2a21e755a8cb33c1ca8cab26cb548de43aca32acc21b697a9cf733cbf2ac9b4889a5ae84a6975c490243d2f38cdb3dccf26cbf2ad220eb21d4d1cd4e51a056b5111e9b93f54d5165a921ee5f9566798f719693b24c85104a392a5597e499eea59b78928e499ee6ddc6aa53c49a3f4b54d4919ea9d4421d13679266d8cb525ee44d3f6388724c855f906fa23e96a776718f533028fafb491b67bdc69a9d)
(k 8 18 0xb321edb31c31ce7b88db53e9a950615d6fa5269aa518ea7a56b50cf2fd2f2950f48cdb1ae8790f6da469d3acd35986da9c69a4e6da92bf35cf79589725e4b90e51a565fc7d2d17ee729a93d2462cec4ac872fe3e73a76a4d449392e9d63842d3424d66639b771082d0a03495444ea02d0aa2a692bbaa056a9904ba4e9d2d48d24e4cd255d639534fc9fa772b1335d2e293d256623693a9b492e293a932d39db64049594763a7e7b9b673dc45353bc48e428ca749e0235d8a994a8f514d52f132d23e9694e7a91f4ecf54aa7502c11c69f9865f849cab65a9cf7292bf156d74a86b91b49d2f5391e89aeccb30c295766594924ccb4e936bf3045253abcaa2b56d99e91))))
(br 164
(br 149
(k 8 14 0x549a37d17222ca9315224a97d255a24dcbf36d2f25603b930457c60d3d3f6d9013453f9792a304a95857d7ba04afa3e4ff8217f7db092f22e024a8a92ad1f4bcaadf5a2692e6afa3e36d2747c54a47223dea280a646dad251880da65e8f92faf868966bf0c755dae519ee69cbc6bd7d1fbea5ba10d397a7e4bcd718af74293f35c699725f916a7bdd3355d2e2669f96e5c9c65fa5c5fb4c68b1c5b97255bdede17e8f9eec11ee8fb44978bf8fa44b95d8b2abeaa934979169f9ee639a29d47ccb122c538d5371)
(k 8 17 0x31ccf0bf2ed558ba9636cd332ce752cbf53d3f28e03330c1245516ba8e2ecb324c5f8895b9822cc9350d76db28c5d946cf22e49a86c780cbc5d52a33d462e4913457e2a717a59ee4055197cdd59202126b8a8e913055252e2e52d6f688d13058e0bb28cc180acca931d473465e35cac9c6c12445ed8e59c045daae80a8ed11a3519b868aa3553056331ca5c05479fc7c5d9ae3a9b6b0aca644c34882fc9557dea8fb5d4730ce3244db6087b97e97aec9136d47688a52dc6be854719e4dccb639554dccb59d64608a32fccb639c64bcc159df60327071c7cdbacae2b0847cb5b8c5cdb609712e2a936d220cf24cb732cbf8f966a1aecacae29120da32d))
(br 168
(k 6 10 0x2aa91cfd2f17e518bf59848dc4994acac35e3e2ca99324809977195a369184aa24c95db1cb89328da5e73a46db)
(br 150
(k 8 18 0x204915c49d8a3c3cabac979b8a9ad1064d8452a445d92264a04c18b94d4ed8e4bd5349db6584913067e0b2bb31cc92fcb368c4c3d582718b8d2d4d1534716ebf8b8a9b04a291281638a730cbf17f711d6cb9c65fb067e325470ebdbb173f09db8a7ea9d35a31f10f2aca747d8f38da26d871c3c9747ea618e6ddc5691a3915867f430b0a04a996ac16392229b618b887d867e5554d58455547b3a7f5968cdcb289fa3e91304bf0db87a8eafa7e8f8bb5f9c4b28bf47e8e9dea444d3f38cbfaa98ac6ae6e21b77106127522595834516bb896e60cfd3bc89120b960e2f7122460d1787d955321e55d0d7f49d371ee4392b3b26f5f1b6b898e31def3f0b9b8afec22049fd845396e6397f7147da32b)
(k 8 18 0xf544d2f45cdb4ac599ae3250f35d8e4dd1f8b9b617e7b92a6de2656c12b28110248972b28b9c4d0f50c6998f1f9784e996b2c7e7636c32d4f47f52812445f9c47198e5ba3e5eee67ba7665b1443c99d497224722b4e841266d9925bc3d73c8adb65958b2a873b4bda136e3632cb95953b39e662448fcbd33bcdc46599e36d431474f4fe5e22e659131f4be765e5599b8f532d3b39e66204954ed2f0a3b3a265f8c72dcbf305b671840a75977195c04599a606490255c05ce9d9eab2c5e6629ab2a8f3f91863d895c62e91b2c8798ea3a4757060c3d3fc9976b795365189594a987cee5761))))))
(br 139
(br 143
(br 144
(k 7 17 0x25e9fbad5351d4b50d5734c3de66a3a769f9a7011d6304d12d49f33e661cea79669d404c32dccf34e763ad4b9f9a1a1e1464ab61966b9ce7bccceb34e9a5c56b3034da5a9ea38cb3ae7e9ba875529ea6880dce76aa8d332c979bd743de6669a8e51ca52e5d69d8739ae7bccd3b172a3bacd3be98b49)
(br 156
(k 7 14 0x1a6c52e7791d473996559ae868d72c8daa492354df44a8cb33d52286bb30ccb34ccf628d339ccf2d4ea4edc4575766b98e65aca679a65a989574771b46ba55225985f98ed31a6438d65793a4bbdca539d330114325d7631cc31d448aca5cabc3faccab2d4a7254897599ed1)
(br 164
(k 7 17 0x32cd35749930c4ed335d9965c5d669986910d75c952c6895264b73a92b55c65aa74b197672dcf72553a2ecb730ccf55d3f31d2b32c50d76f734e021a74b2554d3df028117659863a04b375881698b761b0465844a67674ac44cbcb952dd6678a1aeceb7bb4434d574dd2b75a7f47)
(k 8 21 0x30b45145648eb246a3a6f4560de418b6d6147b96689a669d9a7011d779be94730a5497251edaa7af37d257672dd434ee963ad33af8b9ccd432cb3b51e1b7127e9d9929589f2549fa26a94892332582176699969fdc60244e44192a3a6e91912eba2850d7665d15ee67b442fcc92744ecad134fd3b50ee20b76293ac1204d1c4899a8e9fde42fe677186d54196f7254bf999651d501326763466f812cac485da576b132558ea4893ac934c2fa947598e679a654aa747b896e52d89685655345996a5d9525b97371408b8a1a992445398a9518e9d22451cb74a912bb25c639ce812a58232c5392a28f716053a44bac65976f733da32d2e2448295d6679ae54d2d4f51eca33252e5eeb54cd34053751d2350ca595e6799669ced3fa68bf40475b468b19))))
(br 123
(br 161
(k 7 13 0xc73049598e90ad4344a95393648d3947abc4bd0f9d99731e46504a0ac29cd95473d54995aec95afc49c5798f234e545594814ed77130af5968aa485fd0545526665053f5264e2a771506725355d5254155642cb0bb2fc97a46a9ad4b942a424bcb99d996d3)
(br 149
(k 8 16 0x9734d335944e9325c96157569b29127d13b32ee254ed257d9c1a38955ca3a6761267714ed544eccbb89124ed33596c2c512f5d96a5b97e28b2f53e762974f2fd962aa9f53d2f7a87b26c48952cb2dd2f57d0454cb99da8a2fd4f2ad4531eca2a6aacecbf1b669d1c62aca4cad34552ee251d4bd0912295232dd4b51489c88b8ad36525421d5ea793e5fa75a1225a227caf2fd6515e5f9930d0d331e9e4f97e5796ec5a0cb4beaca18a3a93b7114f276fb61515552c297ac7654885fb2c64932af2db2d596824ecaf2ecb731ccb596025844ea8b714b4aad95a3390992bcc1a09532fd634ccd315e5c97e7dc5857ae6c114e5793e5fa456352d2d1a657a4e99ac6a996f416284eb448113ab2dc4b196eced06ab49)
(br 145
(k 7 17 0x1571655dbd68257d675e5573446497eaaacb4b4fcb3d065a504c13468a504d19c92d4e5452aea9acf415782ed4147ad65baae69d9d7317669d5677132cea7063d052d4ee266dd6c489a24c8bb2cf3b909135cd6d17f67a093b506b701)
(k 8 19 0x1532829d8b718e5baae5a17e5baae4e2ca40d04a0c85395146492a448d15b94a53c8f26d032d156a7a82628b796ced77131539d8549934119268ce6263d486ced4f062a9e44a94bb488a9649a22d503135265a29eababb414fc534c5576033b52642cb1eaa4a7e554b716ebb27c52cc534626a7b254796a761225ba8244c4d4f3454929e72eb0b729e8396a4edb16e5f8bf2dd564355515244a933916e44c3c2d491459570116ed114a558d144cf554b24404952956e89936816584096ea716e57c4c40992cb758af40455a4e49d5e5a952cb26cf56dccc5f9654ee266585fa44b953d5351c995265a40642d30bb4d9ea36e9ea9a66759a72f))))
(br 103
(k 8 18 0xa0c8d3b5da6f0710165a36998a088123e66bb1731b26e99b2e0e62c847392e8d9e490acc2e4c599a82c310714156d2123e0e59ccd764cd868dcbc46d3a48d1b13f3334576619664bafc618a91214cc9f2cd534b2bd964bc54a66809729bc8636d70b914aaa93a8113e5b93ad116e4ea8ea95d897dbd335055e4b53b6392d32c5493e59932af6bc4c3c97e9095e9792f14a5996f3b122af4844092290cb626d313959d5b4ce329b92334d1b5f91b5153734e5f0f)
(br 98
(br 144
(k 6 13 0xc95c4c4ae29da5f5d4b4ab99622659a0265aae6dcfd4f50ee35525ace95732d4faaa8629f554ee6e8cd0549)
(br 164
(k 6 12 0xa92646b98665a865f9a6266a3b4c959ae47aed27274a96da6e91176759a649c4ba4e77245b6c10a0a74c7286428a76993a65a4448b05b701)
(k 8 19 0x404579aea392b3ad47b29969f96599a77712569fa662a6cb6115e65a7e9de249d997371334bd27112808e2489536542a6e2ccbb2dc5bb0cc727cd39d8a90d389a966dccd5b1a663c059612a9797e6ba26911538992a979aea91aec12272757d0460a021866393e69cec54a14d715264a02cb0d75492a5f98269abe83190c155c5b9b75559489d6d5328a9da972b14b5fd532e46f2decb0d2da95a0e69d1ee28c8a3aa686a3371c08692769fa96a997371b082566ba44c12a6976551f42244a912b53d194358347c495752d6154c27ca5274af48982a7912cca4e54d946d9d695a266b97e6395ea9d6c95ab6a796d5961b47a0a6f2d137a3a5ad0aca2764fa5e5f95f3306b90552152b89053269abb65a085caa7714dd414ec89a6f472c3654885293a65b6cd713ab298e6ba660339)))
(br 128
(br 105
(k 6 13 0x2af412832b0b331cb72d6af394cd37484166a1cad336da424fd244f9b687cec21c751bd2a4683e92b4ed234dd66771668d4cabccb)
(br 115
(k 7 14 0xa2a732f52ca1c8490a825fa969c895282bf287214e5772312a978812bdae5f8951e4b54e4bf59ccc2732350d3325ea197e9cacd76133a6aaaa2a82aeb24995784b90eb32bd8263b6c50d336d966ab17e5598e5a8a29454eaed92cb)
(br 107
(k 7 18 0xdb22cc91375063699adc0f69d7aacc9f2ac4f8ee9116e64a146db1c42ad42d502469224cd27348a99572f49cee7aaeca196b390b597a736544c50cab2ce364cd43575396d890a869cabadb2ce2624576af14b36c874853a4854151592cb)
(k 8 19 0x44d1b55d2b2bd230f5267495f91e272a7619492549712e815b87f1327348d39599334ad2114397a72908bf99d242054a59d944b96ea589147a9f3b5d8998ef492564cd6e5d88f26c8759ced8211ba0a329fa92a2a9ea1cbcad94e53e7697a8721242b2a32aaa865b5655767e5753f2ecb7a0c8c2de828caaea2cac2268d12d2b398b355c8f2fca75261a2de8291ccc53a56a791e4da86266bf53d434c8774cd2b50da339578a2a8650c89a4cbd214e5231329cabd8edb266919415255d9594d52d534fd5d9089fadcc32fcb323c35921525414e4714e995214a527522af31db6cb1964ec4ad3a63b2d4fa293b2654d8c895a9eaf31ccb2ce730f))))
(br 163
(k 8 19 0xc32ad132bc7aa56db0fe30495344812a49147a562929ca5a43a7448a5aa52d57e1dc2693abf076689228f578952741fc8f6d92a3b98689a4455a563790ea1a26a92929b95e96ae4816baec4ec3c6196a10689986919fc4e626999066189b91abc899bca79654e6269f13ea7a969ba433b5dbac5da263d4a49ea9daedb687889adcd12d443a26bb75a249091327c8f2fe6e9ca4696a7687b1c4b53b4e4869274ed7663a7f23048a3d7663b0c26d3bb3ccc30d7ea7cac2ed0a9dd0c4ad4f50d21488919365a9d47b21da2548914cabdb61a2755148959c91a6695a72db2729ba1cada569bd2c83a46b3a929da9e48d2d5266f2175a1e4651b06f4ad769fa36558c94adb733256c350caf6ba9c5596515e75185225c84a9d46112ac1182992e54e214a493637a1e4faeca0cb53b44d12d3)
(br 78
(k 8 19 0x15ea6a0e47b6c91a369ba4ea1a772115e9da9e40c4d4b1272cdce6ba26bf1ce9daf25c65aa4cbd0f09f90a26a58be8c9aaae2a0a925569b2113e5b95f130cb4fd2c5060e506272f7597e9c8c09836b32cc311260adc27e5a27d96c91967aa05ae5361e196559672115e55ae2951e45aa732f1664a956bf738939a2af29296a8a2ee82f52be32d2d5f9412dd5e87cadb73310f6da963457e5052d978814ecbf8981855261d84b88c2104e754d0420d24b8a82910f536e5e898f2811b661902c10bf23db687b466765)
(br 68
(k 7 13 0x23c41a574b4ec9509d91f63a0a872f2fc4bd3bb191ea1b6c5f8de87a76479b7232771316e5a9725f9821134b7423492aa4d845250d5291b54c8d5492e27cbf46c974ad0434a5ac11d6879b66b99673a057641c53bada333)
(br 178
(k 7 12 0xd3152528b548932db2829c9a32f3042d49b2ace722d224f9a260a1ebf24e49d0f6da960db6092268d252d15341978c735d3b898b93457e152609a32f059aa4c129632345417aa56db1a3130615c48b4897268afe66bb)
(k 8 18 0xbb344a48db13d02c111a409a6b92d4909b61ce816250f226979b7335daa5391e4990a5d0a1e116b3b6ca543cd79692d50d3749ca0cbdce2fd965048f43e76484484a5435225b982176cb39d524c8cb17e4a97648b9f1b412c2899669ba8687a1b4d0f539ec268ae34508d2e49134cf59093239e83550ab1e5965ca763f9ce68ce666610a725cab6089baab2d5049dc852244cdb4856a2ab3b32cf56886da44d1a485c65a25682584f590a722569291171585552e91ea68b89aebb2dcc33acd34aa266db041b7a1a4a72d1998c14c9d41525cd35215c65a4b65ea481b66126d525cd8549293213444ab04585713468a8c95552cb996a722e3559084a9b639a4aec34522598f2648db609d66779))))))))))
(br 115
(br 89
(k 8 18 0x96aed01232aaccd315749890155c9d6d8acaa29cc654399cbc5e4b5a9aceada92a7a72254a5242932a29d7584eaaa545214c47527501bea04b293a90aa29c88126603591524c93a53a62214f526602a50a92e66663adca2aa24ce429cb26771f13953666152979822053980992bb29256557536433336e77272029c9762a4c10f6d7aee3e53b8c274ea52a765154b4b53110149d33a6a5a1d531aac8498d74a2aba98a42816085789f5da3453602a54cc93182a747d9226e9ca633338d1f548a9679012a31914ea8d1436e0230aba54ce52d1465495329d0dcaa5b314c879176a32a29d993215cc8cae9994354b5749531d3264a424cce3608cf4cce34c5522753b2aca92645da7e4ca72e3152cf32451ade4aa7e5fa5ea58b52749526692ae99301939d741)
(br 99
(k 7 13 0x13b4bd3149c4353665a6e4857e98c8d0f04daa3214e48997a1e21e9cd0cbf1d65dcde46f727e938bb978834e5430a52d6c6c1a872f7584e912eb4e444aed315467622531545964eca8baccb2ee471f04c9024da8cbb9195665c042ee4628d2143e36cf)
(br 109
(k 8 17 0xa0992a1947a78a726cb52ec4e96a54b0a7a9374397c844c5524cc9d29c5393aa964943099244952a55e4eb8d822bc609524ccc4719470d5a9016593f29a4c94e4eabc90a625accd7e28ce30ff5b4ecaf0b71eca32bd4f4f27651907430b1a9f4d2054f2f1672674f29f2f50e9abf5dc8c5d9825b952a98b52fca3aa671d0452e8e80aa72f90a7614b5dd1ca3a76e3968a094d97a86a29639daee470710796a6698a322a5332750797c3c51cc138e8250d3f918e34fc4eabd0f9d86ba831950e66464934365e5e52f1c6499335198c6c13a30a44c95f821c40952ae92abb17f63a0a76a3a72e3a19ae17654a7287b8cd78c8d732cbf5656509b2ac9f35ec25b97e89324998684d932659d66327)
(br 144
(br 92
(k 6 9 0x51d5510216e8197bad27266a4a8ea6c6c4f902e3102308bea048fa9e6168771a88a8c7c9b64cec5f54da8af323)
(br 84
(k 7 13 0x91bdd330bb25e771f176e333c8fb2ca3a4699a5a2ec8f33ccb3269a46471d0e82176499573329a96aab1f16ee333f1a61246a690683a5e8d875c1c8da4f4729a67c8eaa12655d1ce3a191e6b89523ca732d558fa742d4cf71936af9d65c4a35255d8d85d96e4d93aeb2d4cf46e5e6593333e4779)
(br 100
(k 6 14 0xa702449d8fa4f3b48d024f92745aec13ebb91a6c91a4e7ba3ecb2667ba3eeb09d26d02a6955435171b)
(k 8 18 0x38c5757d2767691aeccf176439aeb50b52755d9db2c1065390e3fa0493a2c9f0ab1469fa38aacc459585494087320d3349ca35295121d27ac88f9ee99a5ea6cee0214e519d4831eca54ec9f91a545590e5552d5850748c7d4092d4592341d3e9d5d820e3188b919ae75294874a93ebb578f74cc255c68dd1d2f0a522c9b29ce32752a4f99f235f86b9d471a3e26e7693a469f04cd614b67691aec93538f63e896ced236591e810bb2be4652cbb8d9ee405412764e8b5aa448f893a969fd1dc610f1f49c9d9d8a329c5d946af15e9fcee462aaa69d49d8d899a3e755649d758719af4741d1b12729c9d2fd7651c8d3b3ad1614f3b23eeb1d7234f851e3eeb23e93cec5771a4e96b1b1ee8da4e1d68e1d49d49e76e3053b8cea4ec8d02c1))))
(br 134
(k 8 20 0xa352d6a4a97e5b9315dc9d072729f96e54a4f1f0912bd0747d6a8c96e988489726495229701244b92a69259e329cc7c83a6f2d1c7274c5773b05ac7d2d4dd225ba628c94d4dd315491f40592cb040aec40ad4cb0b54fea3478fac232d614e4b78ca62eb26eb894d524892975133e7698c6ca399267a325f89bafd4b8d9ef4114e5b9925c93247ca523ea911254ad4a8a62b9264af33d463c827d122949f48aec4fa3ecb1768faa4af2652a09980a3e9399ea3095a699ebb172af5fc8cb891280a82988a497f7128e67d046796e5fcc636053d8ca52bd4f51d7667d050114633c755dcc6472f)
(k 7 18 0x2dc953acc932e3e96a1f3b50457946759972319698c9c2453f4e458c872757112a4eb0491a4cee3e09d40a7248d25ee12260a8f4993a1e123490c12549d1e491a4a97478d97998835e92a5c9c5193aa5c6d2d4c6820bb8fa4e5063698d265e3dc9133d6150646a9))))))
(br 151
(br 117
(br 143
(k 8 18 0x171545394c49ca635d059986bb51d82102b351ea229eb331e623154d4dd234912aaca769895f566721223aa7c48abcf7274c760c61d5ee251d3324c770c75d9264e972c31ee57a8e922bc9713ac328ece2a4af28c3aaa255aae9f27566d114b51d4fae89d94baf244aeb149d666b228f7da48b92549d137ae8ab294af20cc3bea46a29699918242922a3afa649d46114fc19229d52cc2d469a69c845c53ba8a7298b2a1929d3145c96a579865dd455d244a889f314d348d24a8ce45c92254cc4598e244b444eea2a3a9321be8a1aecb334cc3a586395f5153d4352539294c9af8af31e472b)
(k 7 13 0x525412ce57d4456e5b210b735cafa894918e5b9473b90cac51ecaafa5b13256a8aca96c8c246a22ccc757941304910afa0922a9b284c4c19591e83c66761ae59c6e92969494ed2d90b146892d5254d316428da464fcd189ccca08abcc656a1a5a4dd2b282a896e5cbd4be98a55abea6d2495ab232559a18c72acd39ba9b3b1495360e9bcb642f7))
(br 123
(br 105
(k 6 10 0x4de5b0d53d4947c6289dc3682304b52de62314b79ca932b2767aa5aa48a4cae3e1327acc541308999cb1c2549f5d98a2faa69d57926cc560c844d94995a5a5249693644a1e95a628186a72b9)
(br 145
(k 6 13 0x1415453957aae7aaa75b1ea5155e62aa24c4935f6aeb2cac2ad8e2bd77371769f9b6b29eb434b42babb6885dcc5654e6571f)
(br 153
(k 4 11 0x14f5b53cc550ca7cb4a94e52743cf5)
(k 8 20 0x63d265b9395157b29cb7b9c7c9b2434f23ea0a1b312e6a4a62a2ad2a8a8253cdd5b60cada6f6326e98a928f94ec715d54583504a358e6e98a7cb599254541525314849b4f91f29d8f431315ce3ea78b1a5a919bb07530b7514a0a8e98a72a2a4ee62b6aecc49ba1f510c94c4c54debaada9ea8aeab4d04adce5459d88135d392770db2827662549af7da494f2b6a7d8ce1d4c54cb7b8b2b4b27290dce3e2e4c92d44493e4a827d319d9ae6351d52bb11f525324489d64952c712a22552b755cac9d8af0c92dcafaea9f3ba093b2bd4b55e723d50753c2d5532a69aa095eb1aae7ad6c7a953a7cec5f6b6a9a9eababa5f4c5a893135e92526832b0ea579595355150676a49eb4390828cd1869eb5b2dc53e1b3b29f531926894d90d0e5a1eb5b58d53296b19eb312627aa774393886d3539515514c457a7255caf98cae1edb))))
(br 143
(k 6 11 0x21a90aed5331cd70ab48d8f2b13b4ad6f6393b4aec699b0c484894095e2252a5593248489265655165663b4c173b8c352d10156d7186ce5316b9a313)
(br 105
(k 7 15 0x13351c315534890224c5daa6b1ccc5db14cf868306b6a8aec90b15b6485453d5499598f0727c5ba66535574dd3b575394c5592261a224c1639b60bb4e55da8a6260b16570f0af5958a4c4c1204f531e8e9990d2459f13)
(br 103
(k 7 18 0x2ca5a95f0d27cb34b4a2a625f9aea884993f575394c5671354533ad913404914c53354576a5901514914c4d154461d5e3616648aae53d6d319d91346e6f0f5252110d17ea8c85761455d956d1404639234125aa6c85519192343d53a5863a1abb9d831ca9a285bd9cab96b462707)
(br 131
(k 7 17 0x2b34352d375355d48496acaa5d04b3a6f2b1276da57494ecaf15e2ecaf29d4ba29674fe8295a42242db4ae9243e7701024db6bb2744993ac72bca9a09652a68a5046d95e63d965a2835b90b1490a1e578b3a9319575212bd7691d446d8b28ab96a92db5d8db48e964b61e57d1c2dcab594935da2733)
(br 135
(k 7 12 0x9ca0262a7f1352c2ccc72ecc38098b1b2375112d86ccc619515dcac4e53b25b0d9989356d574b68e51d454e58a2ecab95757d355b132af9a3394ee02594af4e480d352d4ecc58caa251c4e602a8abc534814e95e5a95268d5d3b98862a03390b1cee02a8d14ab95e4ee02a8cc656db)
(k 8 17 0x1494ec5257e6496ea79462cca32ad821ae5f967495d8bb55d8e2644cacc9130ca0a9f2328d5e31ca752d2653e77012ae2ae92525194c4a9349269db143d55717f496b85fd2545b392630c9364d5395971535235069f470b3579495f8b895260d254548551465ae526833312757926b998e59543505394b5ae9d8a2a629ca829f85f9cca6a776f4e493ababc5dadcb7a7249976c70751b6599acbb579262724496edb30c93abb5e02145578af4284cb1d539cb6c59460a62a0922af6d98ebba3854a4cbb4b455d2696a76db6295710d50567a3aaeaf25a57add270af24d3fa0a9a5ccb359e8a9c857aaf414e61a28248b6d0d96b5e6713))))))))
(br 107
(k 0 0 0x0)
(br 160
(br 103
(k 5 10 0x3dd071372bca97ba9e574bb2a60e8db1c51c34719ee56d4f64455e0e7ba27553d52321)
(br 145
(br 117
(k 6 12 0x13305a93260a7caeabca99595616f2b4de7e2873b2ad4d90bdc27e57c4d2b50dee15e95bde6e2bd574b68ea7996c7)
(k 8 15 0x549125fb8c51ece53cc9a597e2a2bb52c4b57669c344ed76609975d2a5b636ea627caf34d3315264aac34cab27d82649d455666a8d36422ecd32be570726613b5d8b52a672db29a3d6ab2171857a5a5ba9edba3a03270608af4cafdc651893acae34054728e273f09f2bca983a7e93a3641a7217e90953075d84a97f074fca336e02a3b1c5bc831de765bd2696aa612aab28d392a55e152a1a14b7a62a19533b4b45197664932f518264952af6d8f518f5be765965a32499305ea9f0c1cc86db06ba13a98a6f3b264ab2dd52af958af59cbb4b45755e4facaa5a5b2b5f89da5ac72a4db15549ace554b5315679da5b2b16e5fbd47acde7e0a936d5eaba5a7ae0c579134dd262ba54abe56969eaab2b6b1a56b7a867aa7f3b302a1d3642f7))
(k 6 11 0x13f2a636ad91e4365b074ccaf16f59460abc9c99296d3e569994f4fd3390bdc4fc5193653a7caf15f437ba6727)))
(br 145
(br 144
(br 117
(k 6 13 0x4ac9d18a9dd1d33544b1a8e99aa29fa765548f29d2d1734d5453b326862ad5f15eb1abf3b9b8969d53b95bdc544c59d8a7314a514ea7a7e62aa55e96996c7)
(br 168
(k 6 10 0x51c9bad6a3a96a7d559ee30912e4c95796f4ccd3536ae2b2a9a44c94cd4d65a97071374ad3350d5e56cc9172639933727f2b2b269947439d855dbeaef7)
(br 166
(k 7 17 0x5cb8c274a9245012e5c6cf31c55567604b92ab5732c5dcedc72704891a54abcb72e4abb3c13e9d406aa86b2cd3998ca96a55a4ea991a5493e639a65c992afa1943099aae63e555b4e8c92a4c734f1b552e65b072aea3a7e27f619db420913ae84bdb0e344bfc0adeb196329d6f9daae9d98857aaec0cc45cedeabacead99f3b4fe0209d1538daa9732d49e0e15e6ddccc0a62b09732d28e5c99280cee86f7)
(br 170
(k 8 20 0x2147d1847913aa91ee96a44c50f72ecea38ccb4a84ad2757aae8d2747d608998cb58d33bca96ccc1d3f0ab32cb571c9d7d1765a97e55bdd222be55bdc99b6ccb08f4c556e3549a4af85793ee31813aabe5fbdd27a1865abb7915269e066ea792731cf79fee43491a297073dd7d4898a2ae51a4f4752d4f4fd2d3dd134c4c554b3c629a63eae49fa9e183953a9014cc5dbdebe4059e5ca042ecbf26eab2e5ee65b24648ab5489398f4736d43b99a69f94b4ccc74fcf796855966a934dea2ad9614ea934c14ea930e0e899032d26630e0e80b2c53bd59f59)
(k 8 19 0x6254320f8d2f29f8e328cc734d3741f1b59137a98c936e9e18e6ddcccf3d557a397355cf532e861eaf79d893abe9ba66a9981acabcacd5cacbd4cb28e5cb3d4f2666796662aae316b33bb0dd4698808b3b0cdea62f3372c699a1b6155cb0c9e8e14734cbbb093ee336cc733ac295233d5fb0972f79d899a7761a58e31c663d1d6326ef79f8f795df465abe2bf0156eae38cd332cc72fd5f0ea5fabef717e7bd6686a79571866dbd43d66ea1a4e63aac93aae95d7e8e32d2ba58c09ea65aaf3752d9e2e4cb2a4a32e664a6e958a734ca357e865cbdc28eaf71c9c5f4b97bd6d4f1ee8db1c5cb3e775d0a3a5654a757952efa628c56850152d7daea9f311c615b2059e6d9a655d1d4b839ee3dc7be26c32d)))))
(br 152
(br 149
(k 6 11 0xa897e2edb62fca771c3c13ac1a554e5798e879c71f18a2c74552d4351d51c197d52d5d545322555d16a4daa5560c5b1a72caaaf550d1266fb5117da8d7676f7)
(k 8 18 0x25af74ed1b2ec39a725dbaccb1d665aa4b0ab647cb1a72bca96abbdce3a694d969474cccb55d2db68951028d9d6dc92a9daa871d3555a8b44b397e17e6396e4c98a51cb4346725d952af152cb4ee1e0d1204a9266cea7176579522dcaf27ecee350deea785797e5bb8d330bf2a5c747167a6a96a393ea1bdccb3164edb051a8647bdcbf24e9b53ceb4c83dd2753d33016089dbdc9b53ca35484e54b5f557bc94b304cf3a9369dbdcbcb4250caf4edee5554f63bace31ef51688c52ece310f9d8a9579eaf749db75d1a2699d61d65ddcd6114323d76519576399e5bb45ee49d514042bdc6f76dd4c44cbf18a2dcc75db6e1e9386dabc4ca7ca72dcbf719132fd5753d9e9b9d70d))
(br 156
(k 8 16 0xb92a43dccf54d94950f71d69f958265437b97e61e14b2a875d5658e59864cad196d9895652b511d6539ee5f92a3ad5d164a92565649d0f3ddb69130a17ea1b6d1f4acc74eaba1b6c74ad2a5a895aa6d3256e312b54cab63bdc8798e539eedb4c87b92b2b0bb2adeedb48c04b384893b87516265fa9629cbf44d5d54eb650d1f23f372dc57a1e49d9e5bc4ca70a92de4e4ce3e87a545b94f4b7199226c2553351a964fd4ba6abebf12b5191e4dadc56c955152b54d5e56d53516bebb0af4b53b4ad1f5d9534fd2b5bb8c8991e80a6ecf7b82755e5f93f2728d3323c2bc8d51ca32ccbf2de0295c3ca7256a1936f76d85dabc55a9c4abdc53aa67bb1dd6d1)
(br 140
(k 7 15 0xac9470d15929e962cf4d4a97e89946d1276a3b1c8fa66b0bac18eada9e8dced538395e2b34727cc593a66db0b0d1d017191f38cc575cfc86996a99a6649665198e4ddd61a6b7ced3332caf6d8eb9fd4438ccf9fd142966dbaea32b)
(br 162
(k 7 16 0x1074cd472860f7bcab2d13166e4dd3b316c35d0f743cdbe0828e3e9ba87591c7132fcdb3dda221ee333ca1bdf221eeb29671353d4331537b0cfc4fe261ee65b463ea7a0ea1d4c5593220418f559d956d14e8c89035d18b9d956d12a4b3b28a92558a4ec7b996719129ba9f831759dd1c3dd57a11a254d96c32b286648990f7beb0785186baad6c4a8e9502bd435dbdcdb9d956d19596f9f8b797668caea751)
(k 8 18 0xe3099bacbf43ce336ef2c12ca28cdb3ae6638e869be0471a76b18c73ad63a3a7e36ceb99d844ed634fd33b097e68932cf10f99a8e71a866798e38e7e9bc042cb072b2b2bde764ed6526ca3a3a8628ea5a9f790c9555ee67982b1d869a47dd6167a6963a58c1344c56868ea7c1c3453b71a9e62c4c2fd4f57d764f8bb49e8e6295f7b947436d8f73154f132cf47d476385494b6529779266a7a976133c996843167759624d095968d1e1a3154b33d3347ceb31ca1bdd47a98eb29a47cf7acb443dcc3acb139105faaf5543dc6999d644d43315ef619f9652cac11c650d537bab76195cb4839d6ab9b6a3a76b390f404eb36c8f97347a18eb9fa6f51))))))
(k 8 20 0x51d652eceb0aad3d3f2be8f1b20216f51122a896e60b142ae5bacd8b3168a8684cdf5659cc0656152abb155125701988a7c05518d8c7256aaa262af71ad96ec59690113f98a8a8dabb13a38cb2b6b3196599a6b72aaa7d1e670f38cbe99298a5ab292d909015456528651aaf215792d4869e304c51f67e51d4f27e57a8eafa9e6493f219993153c346aab498a2ca7d5545d9125b982c5a290d1012554a5493e5bb15559c96f58d5d5455798cae1ef709f5d9528694959d4f15559e9263cfcc543e364ae2629ca9315458c91e3049d1775b2e6c198a264d186a86f71a243ca9c093b471eeaf93ea7a7e4eb8e5b072ce2ecc9254993055e9f93e524c14865635e60abe8629296bdc9fb8d5b838e351e363153351e1f27))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private theorem part2R : ClosedState 0 238 (0x40004400000000000000000000000000, 0x14b1118000000000000000000000000000) :=
  (br 84
(br 160
(br 152
(br 140
(k 7 13 0x13f73c9c252a754ccf3149d6b9771b0af4ec9ed5d4797a8b13167435ce679de719575868f231ae46d814dd3352d57868b3aa68db5c93abdb62bc93215de4e9a2f328e999e671a4e7793f51d274cd7573a772b)
(br 137
(k 6 16 0x48cc517659a6a4e8def3256379a2918af2d66a9f996f72469da6eb70284916891ae3579b69d98a79cbc18af32dd5e969ee3de76ef0c2455a2c7276969de244f32c5a2cf13b8aa7aa39ee4cb5d33)
(k 8 20 0x1995b65e9a94b799ae99ad32b1ce9587398a99cad5e2c50e1c72f54ccb39d2b4d8db53d2b5299e25a3ba7a629374ed3f38caf4f54f6589b53d9eb14885b94a4dbdd3338ccb0912bc9b58b9cc71a259b3d762745997696a7636d537bac4cf3446dccde64cc9b1ef3d2669fa744390257b15af1b25e524cb39e5667857b6d2f4ece733c4693a67addae2dca739cdb38d765acdb7985ba8f3326639d5f5aebaa6cac9da867794779cbe1b29176679e66b92b35e7a1ce5091a5bb5cf394c9d5912d2bceb4a5ce999de3bce36798e978b32dccb31d2f38d4f29468a446da9e71aed292527595ea7bce37232523ad4393a761376da86f79789fcbd27245c699838ce757936bb19e58a4494b5e3639caf52491345de515495846dd7439d494ec934cdae4d88d4cd5ec12baceab2b1245e715)))
(br 72
(br 104
(k 7 14 0x29e75a266d1245d2268ba1b6520e81996719b67799e45d0733e763dcef25e9da06cf898a7a77a94dd4950cc92864e26e6d3be8b150bb49cf746ca719653c5cef2e89f21ca724d03264ef33d0a29ccf3bd2a46cf41562da065d19e6d02d4fa064999e65255767796a89)
(br 68
(k 0 0 0x0)
(br 88
(k 6 11 0x1b45d5794a174a575a4fa935296cf46599e739b6779c632cdb3bc9e936cf38cf3898cb38d035f4a575de430a4e29037916bca6c8f29cba41837a0c7729cdac9)
(br 100
(k 8 14 0x5dbcbdc11e3fa0ecb0ba86a847739dee61097c6d1348dee35cfe32e2f3d13d3f8cb1e6559fc6ba4cca28cdb2bd1a0de4c9fc934291324cdb1506a4c91627cf324c44cdb3bc5a6f264ca2c220995021bcda12748d1e8392e3fb2ca130946c51ce32c578ae438fe8326c2e8728f8b9173cd0346ce749c9b23cde3dcf340ce74587739c7f23cc2bb0c2578af22e4ee36d715e378ee77a0f2732886a0e614548ba0e919df3d2e8739e6779266dabcdaa7)
(k 8 18 0x26683aeca738c8394e71b3c6bad493a762068d90d4ae5a7bb5c9594e83c9c7bbad3b5d9792843b94ea794240a56d749d3b5a98448d1729c89b3d5e1bc839026ba9d1731aced25751ce9192753d4937a2ef71564990241cba46a2d7620ea7b5d27107d4af29f9eeacc4cacd256b151ee91832d577b9b71349ceb4ec46d5f23cab4b4af8ba76d75d8bb498939d66baec935392324dc6778af38c93a2d3b524a76793b10a2cb5c6bace7192638c932ce246ba85795256b3d24695926739de22e7bb2c9b142db28c936b8a724c498f64397d670ca38a2ca175846db649cf4ef435234e52b9da4e21d2333d3bac877c8c6593e7795f1733e2627c8124dc6c5)))))
(br 82
(br 148
(k 8 18 0xaf95a664ac8b7592b4eceb65bdd233bc11699bdcb14bc999da9e2dc8b2c5d6256d73ae421de95cee4635c4f52da4aee4f072561665a9367727ecb6ba4e2bcf711e6b966b71627ba2dd7170b308244b5e7aa786052d4bd71595af3d56ef235d3ba1b3a5949ea4307a489ecec8b5e54926cd7778b735d4f29eb8adb4995c6c46d1749d6758db5c0ae2a4893bad1b33c4995eefb28ef25d474fc9dc6c3be4e35ccf3be3781b6877a57656c69b1909199e77cecaf86a328da4ee30cb45e569d91759cef38ccf8c92b59c6590adb4be0f45)
(br 100
(k 7 15 0x6144d3b22c15e96a868dc5c6f9e872458c2bb22e23689cf50d38a424588f2eccb30bdc2cca344cc21041bd131acef458a3478fe613284de2e8dcf49dab291c3449c4ce2c50824786597663a067723cc2429369d08349c7757a26479b624d6623d1b24d962bdde7b93ab1)
(br 140
(br 156
(k 6 14 0x1794bedaa2a9abb1ce9da5e89b3ce34fcaf10e73a4297a74bea9ac50ba314e333c825790339ce320ccb1053a2ec2eb14cf274c36513a05a2ed9512b1)
(k 8 21 0x234a22c8e2bb264e333c39d1b4bcaf6b93e1ce0ca81235ae6725f1b0b21bd0a148ca4a8e2af12a468db329028b5d92671cf435d9e9ea56234930ee6da2c9da5e955d865aecef33d3f7198448d2f4ad0d0d6a39026725e3fc6c4f8fe40a2d7627c8f718bb35c9f67a248b9c68986792ea3c5ca3c1d13338658ee7399e51966759c689a469598439ccf49d213293d4ad135348a81458a3e767e2ec73a0d2b8d8414989522d5ec505951cc533c978b93245c850d644ccf39d965928845c82859092f29b21196719ce678521146a1764bc5c9920c83714086b22e531ce6f38c99388871ac73a5ed738c739c7472067399690cacc29d196266e740cef958359de591c681274714f849d9677c5e8e0de3fb9c86adc9f5d8bb0e244a7d9e6e47191e711755eb1))
(k 8 15 0x30246a5a2c984b11c4c698a4ad5735c854b71241d1355d031ae8398b814b4af16a852e2c693bae8e713a7bc5d2319f35c098a6065a41d48c6b0262ced6710346d2b9d9173dd1b75a27a938cf420e759ee679667a4ea1a62891c1c91cf46d6bb134347ba1b2bd4917315359ce4435d131ae89e565a2ccdb28e999eed711aeb44eea45cef3dd1b36c8bc4c8dbac4ce062d4cb33e36194852745d93a618bb5e7a6045cd3f89ab244e9ea3dd66a07285bede42ee2e5a82777581a568da0e75aec939e8bea9a9ea1459a053a0b295194ef236814ad8b49))))
(br 162
(br 170
(k 3 4 0x344cf53ce3)
(br 148
(k 7 14 0x11b1e71748c49db6978db4cce3b3c1c978db5794f5b5916b8b722cc12c4e732cd70f3979b658abe2e83a469dcac838db39ccb4fd4793af225677ac473a76db52dd64ac79a57671964a96647b6d5e28c24cba4cb6daf19)
(k 8 21 0x93b444998e79a07352868e1a2ae982a3a7ec732d273ccef8a98a2dcef998ef2dd4715e5b93e46b45c61acb367c4c44d1b3cca139d03a39c66789b344899b644ef2c98a88ba2ad19ccdc798e745d1322e53b1c59bbc4fa7ecf4d8f324ee745d0e39c3049f22d024bc5d1b22aef2673f38dd645c7999e8bd9c33e2e6b1e65da2e8f2cc8bb155f192268d8a1a382c55f173cd033bd3f39e661df1371889b05392764fd3b75a2671838cda4add51357c652f62cac10f133ac8babc9b315761828cc5457937334f8464c13be2e73ab291a5eaf14262bae8e346e2316570722641c99c4e5a44d4f4de2a3153707789a9f15649159c99e1ce579268993b33060c5ca346e8ebb12b45d076d96543a364ee2651b1444e2ecf1e640d3f9dc5632d7)))
(br 172
(br 107
(k 7 16 0x18267c4c3794e45873a5e6321cf34ed83154e453c342ed5340ccf3149d44e4e83949117033bcaf54c8d33d3f2750744e662f6db3bccf275494353f978e744c77a932f54e7b190a720982458cab1a60aea40c645ad248b8a91322d8a4a8712dc95bc93729d3a13a43513629a94d62aae9c45b21)
(br 156
(k 5 10 0x31ab2db535585a31326a75c35152aa16b82aea6b21)
(k 8 19 0x68cf4cf25a4f67626aa1b1ad1266c993c1c13a58c0e4e0829d20640ac42348583de549315d679a772102d2648d579273dc53a7e9a996a4a4e99c1d923acf35253b90c54b1832cc575a4763839632dcc72cce77783598a9f5790e8190393873b6ca70c74fdd72326691c1d03266ef6499e21c2ae4697bac93a0e6790e41cd6af5d859d4332e2a26d9e62c9d331ce97bac2b721b9859c9d2f4b9deaf7988184798aaf5b5e6778f343c9e8f19206779c67b9e6464c93dc5898b21246819ee83c56761a3234d5d70d19238d034cd3e41cf731d3f1929fcd49996e719d6aecbcef55973574811d72f3bd47af89393e6b2055d1d6ae982969de575c72f438af2ccef31cf738d324f55b38d333bcf7556763450346490aba40a32bb51d55679354b53b32c24d3b68a32cf3bc3787145abde713)))
(br 138
(k 0 0 0x0)
(br 32
(br 107
(k 8 16 0x1355254e4e98b1b11b2bccb9ea5a4e98b1740d1343441cef1df4f4dc6790349dce9d8af4b44095e558c29d8bcf50dd48cf53c75a4e839ee89926819034d7533d437129c8428ba5aaea7bcf44090e559269da4c849ea767793d314cf338c58d93d3155e2964c91b3351d13635650b751e2f3d4ec643bc779bca75744e9cf7126493a8eb3a963aea6a1c5e7aa4a66ce8ab224872eccf2dc934ce0e9b877a928bcf63245e1b29)
(br 117
(k 7 14 0xb152438cf49d22eb1a269cb2439d5349e66718bb3251b9ec6413a53b1cb338e422468bbdcb12264da744f62e89932c56492113a7b9131744d235d9e6484893161a22e93b4521434899c8beabeba9b6a5a273315ec52768b95f3d3bce38ce0420cef2cca7314bb2cb179ea928cb3a4e4f386849db697a7a7bc5c959e71b0ef59c64265332ddee58c36db29)
(br 137
(k 7 19 0x1470db2dc9d5d8f72ecdb38c9d41ea4f314faaa1a9aa8f392ca9aa7279a8e7793f057ae2c8a5a7ba7e6d9c93238ac4a10cf2ce729d13389b69816652f3be7ad10cfb29de8daea798872bc79acc57d9edb190995798e5b9de998a34fcef2acb7284cb7b98ac9)
(k 8 19 0x39cf73cc7b9b68ba0e819932f1933f18e94992ef0874a576cf0ef948ef23677a6d929ba7281867c0e4236ce333c9d98e73a06679c68759c7999e819c6739976d1294cc737998e64a8eef4fe324665626d3332cb740cbb4ae0f2722e62a8650d6531636484c991811aa998b1b10f179ea06c95245d99262c867616f1b48d3b949e69c86f3461a31547595291de316773d36e3241d0d4ec9e8b186b453922e2661a81b24b384cac49d2cd299da7b19b68cb31ccf39cef38d374e464c0d2125226a7a51cc92dd3a5898b194ac5da570714e4c8f74a4f337a364eaf))))
(k 8 16 0x4e53f75c5c91c1c328e26482d4997b9632945d2375c3479aaa51d551b72b3cdd71b2521d66d2d5622c4a731d3a2752f46e7a67a8f1905da8f3d4ad038b8a19769b55636838b136d478cc9c73a32839266da2e6489ca071746439e568c9e71b758c9a793d40d1b4650793a1c33e76324eea38f73bcb333cc7498c73bccf819475751b658639669d2d5431306898224cdb58a52590a4da2c46dca468a329d388c9252649c58a345194a4b125c4a5193dcc9459294662e24d13464de22c8724ce3689c4ba2648b08f6d9c44c9449ea528698a314e41cb44ca1c64e9c542af03ba0665926612529ca32514e8c125260a24ca5a8932acba464f71ee43abb291ee49a268ca06c938894c5c2e8e2599571b2d542d7))))))))
(br 148
(br 152
(br 90
(k 8 19 0x3dceb48c0b733cd3157ba665753f4ce168ca461a61e4fd0f8dcec5c5361c4a721e691750ee70d220cbb27dd61ce5d99e695c90e27cc74da4c3dd0b3b9d66b8fe1fd2e4188b1fce235c63a46834db2c4f94a43d53434eb4ad722ec9f4d8eb2949f3881e9c4a743906850db48c8720dd639ceb3dd7220d364f87ba2a85a1c9f6ba843dd8e43cf73ad1b9a95d534a6db54795858db458d74f79fc7c85a368fab25092719e939af1b4353747eda19f1ba68db27ca120c4fcacd7566bb49)
(br 153
(k 8 18 0x2ae71936db1c64dae7591b761163584e32ddee958f31cea4a76659eed74dd3f4ae1618275d2d378a8e733d5f48e362bcd72e5590af2cd376dab25cd3c6dab73b1af4b87d7436ccf87a4e91a1a3bc6599eaf3acd72e63221f717190f3dec23dc6dc3e564ddb48c895b5ca542c9b51873d9d629182ce1e4fd3c5998a65c64e34ac9b6d90f4ace761cb8936c1a5d14305237ba96588a526db636ca4dcce34acb25c8ef21557526b34d29a959def5)
(br 76
(k 7 15 0x8cbcd2343ce30a35295e4d9ae4d50d87acc1b71b4348fa770b6ba8e276932166da9c9d9593e2464eacca320c2752347906db87b1cb112b1ea8a12b4dd477589346ce751c776b9852a2692b51c9f2bc9b21e578ee45b5cca43d154e865135474551ac107a35ceb4357148c9e8f46b90671a1e45a949d34875a3f4536c33d2747e8a879ae6948d0d2695d21e8ca2b71328539def331d2b20c9f43d0aa6b14f5)
(br 69
(br 174
(k 7 15 0x33ce716ef71964ec83598e35da5628d6e28ca562c3c3dca387c8c33caf87a4e919de759c62ddee1c595acc343ddae4d89b94ed7a4a570b10e32d3726cb77b946acc54a78b7878a738e164da2adb2569e8bb0ee9b90e7794f0f4acd20b2a53ac833090f4ace212b29d0d348f58a8a93eb1)
(k 8 19 0x29e6d90f42c85bccf52b5ad951b6d6c550d6059d24675996958d22898142d2b1a4a12e90b45135348cace90b59179a2d243494242af243ed76d27e36dae4f53b564b5af25c9af353bc32a7a43942db87887de477d15592f34d8c87ba0d5f4fcdb8583deae93a16a5d3569868af2c4db3dc58d662a0db56632b9a7b6bb68d73bcf74f4b4dad6d9594f5ad2b4fc33e9b1b29eb5a7e50c35150e78da4e4ad3f85d156da49642ee368594f87a5615e6b94b0f16bb4c6e6a5e53f32d6b5a5598690b1ee85a9658c34ef236abad6db4ae9a42ca1536922c6559ae73c6d2b48c77a7e959b70f1ae95c2e8a3d29eb58a5bbccf3dd5f30ee78d93f39d2b8c93b51d7926aa2a7aa3d3c71a765d96e659ae28cd72dd3b77a576b1c64f69edb878db28aafd25154ace733ca4ad73f292afbdc6bc3e1771))
(br 48
(k 7 18 0xc7538a721e567996e29d76eb25679a3646db665843accbb10e67a8c85a0c933cc5dbdccb09d5b926db53b5c5b99e5185dd7c39d3f43a46479ee4b9b54e2da7ba7a1ea1aa750ae44d56bc8b4ad0b3ac0a8eca8a73bd2f3cd47bcac24bd2751e8a9185da4679a8ea78f89d8ca9af519e659e6a5)
(br 174
(k 7 14 0x12b32c5b9270b47c95c3c339371b48c87a36db176879de39d1f9593eb1162cf1764a90f4ac6f2ed0a5b93e1eeb912aaf469b625e6dabc46b5c5b98a871769b208872e4af36cc50f44f90e37a15420e348e168690bb89b53d1949f2849560838d0f368f49f16562a7)
(br 83
(k 8 20 0x2d6732ecdb1ec771fc9b1265d8fe3d96e95033d0d32cc7878f465498de5d96e8527c9d0acabf622bf2a4f47a9ee57e56e28d0b233c4ecf46790e62916e25c4c72d697ae345a490f4f6b24f515466c215f355252b36e9a2744d90645b68879e68590b6d9ef712ae36e2b591b69ea869dd844fcdb46d5e4ddb54dca96132b454d54d1e905790fe5d8398b64da1a9b87a5d4392e479065144d1364127c2093e3d36869328872dc654a93ac129ab6a1a8a8e33cd0b2e2b6ac3154372a42ceb48c759dd61196919d6a393f3d0b93aca34690ae33d6f26da84a688a6d8a2a764fa1a3d368b23ac9b27cba4ac9dbcd0f4a9eab1)
(k 7 15 0x1de8dd9c7799eb124e91a1edb4bc8da3e85a46a392387cf433e368fa1658a566da1e36cef236a3d252b2cd349fa5614a5cc2d234ae1f350b1256859669b0d12f28ee2a488698e779ce8596f2f32cf728ed23dd83b0ab232d6315))))))))
(br 80
(br 90
(k 6 13 0xc29b93e86bac7f35ce326c0de833cc419e65be05d614e3fa36876b9a4851d629dc64d8eb5993e27ceb6bae489)
(br 122
(k 7 17 0x12b51c9f3cc41a56225ae4f9365c96679c5c598d74ac971ec8d2ce2e79972611ae4188319cd74688da468d5995e5c87a449e64293ea722d334e48ba66358458d699c6c45c5d073090b22ef74cca322d0ac9)
(br 92
(k 7 23 0x5e40ae9054e4fbacab42cf39090e42cab7b89f3ccab3587b8ce26a9dc61c6778de870d2188b2f71ad160d68b28a343d1c4a31e42362aca337a4c6b3166671843a4e3db8c8f35cf33ac758f6359e633a34a3538a73de2e5d15643966719465b86b19c5d15cf31469e8ba7b1e673a1d4e1663595693bcc83378871ecab1bd168509309635a1c7b23d075388f4366655a2e61)
(br 77
(k 6 14 0x9f3c8e244c5c438f641926690c119d1b32caf28cb3324ba314792bcb33253a6f28a35cd28b082850835d)
(br 162
(k 7 14 0x10738c8ba8e1b691a9d1722d3395a723bd1f6493eeb196107576b6b1c3d276d8db51e3646d0b4544fa8e8a91a55c1d162accb36d2b50cb38b85193ea5a932b41e662348b166874bca308720a549ea56db53b5c1af1722ca738e7a29d3338e5e38db6af)
(k 8 15 0x29d0738c65966649179c91f79bac2e91a46d0f53a661748d2ae2e1848daeb5c41d0dca879a14539c68daeabc6052379a5e6d88d36c951ee6da5e9ea2e45cac6592ef34e5d629e90cdc85a1e45a2f2b1ee6da5b0721e55a2f3d23687a3e1964f8b93d3bd1b47d0f53e05ae1698ae55491165598262d7483a93339d85b95662b5c871b671c3d3926ea4a3ef3939a4718a70f2950c264975d61755e0f33087b3162e4fa1aaebac4594e2dd3b4be668baba2dd5d8db5c3c8792eaba53abc5a31c799c66d8f34eabc5b89d454f747d5649b5cd22dce321cab4ec4195679bad0b6d))))))
(br 96
(br 92
(k 7 15 0x17d0f3bcd72dc8593e73a0e4852f52dd6799de2acb743d2b39dee21e519ee932248b3338c4989323e66610ef3ce3e8692e1ecbb09b38cba8723cd24198d1a4ca25671a0e8726c8f27c3cc9b38d0e4f8f48936a9c3dd2bb3a0e739de5988727dae758eb35cf72f8bb3de1e5bc5c188425186b914f244a7a1aca3328bb24d1a8b)
(br 162
(k 8 19 0x292bc8724653d4acc23ca541263b975ae8f91e8906d926d738cab448d64d2f244a744d91e419a4639b673a8612d999168fa2e8926428932308da3ca0c28dce49a5445926a71464c9e6776b879a56359df1951d2f1ae979e71b48d0b45c45cbe2ba4aa9e7671c7dd63acd2126d731c9f3bd174d8951052b5244c8f2256b31936c8d5788453a6696a1e8b94f5b53d47d173886b9d685a2f3d2e696c1c8bd0c759c71fbc86bc6d0b14e4fc1d1f2367792f17a4dc41178c904da0c241469793c8a727c8d22c792e936174e2c9)
(br 172
(k 7 12 0xe320e759de719274cde7191de9fa0f232ba9694f211ae9d9491c48939cb6a9f195864e586471509e9164db24bb3cdd653d3329e53d7499a5b072ba96cf5ae08d1c5616b9e6719a4e793c2c55aa6232999dace5b9c71f09aa8ebb3ccdb57899912db2ec8fc2daf0f)
(k 8 15 0x5955d5350d1764ed5e36cf36b846b5cbb3cdd643cd793d841270b2ecf336dae1a8d72ecf375de4315e65d857a66c5879ae419c46d8db2ecf375885a8eaea6a32bdd3d10632b6dae45d0b22e93b5cf31ae93c3436d5e36daf0fb087b9b6bb0da4391a830ba49a666d9eed73cc6ba7693abb0da48eb4ed2712632b5ce253ca7cf4e314977864a9c999ec6d2324e629af071d6579af1f0c52ddd69394b47c93a96a1cf5af1714b36d17b2a8ea49659ec64939d645dae9dc345393b36d5e1b632ccc9929d176bc3c838121a8f8e747c99a7a4594e93265ae3145d1e4a7a2471438448e2e79389349d361bc790e241a2ca70ca995783598a3785da546553932af15e9d94e639c64ca6c20cf32de3691a6e8c89986bac822ec53cba328da6dabc10a1a8791e38ac32722a8fa1a1371b4351f3cef243cf3436c238b5cd36d))))
(br 144
(br 122
(k 7 17 0x32d1f59c5d9ae8b29c1c6bb51c43b5d85a78a7ab691aed2f4fc8fd1cd72c54e798a7694f3616931b08f50d1f58d0652d3747c63a6f435d8bb2dc4e956cb1375ba9dae4f93d15f5855b9eaecb358d359191f7991b27cf336c6b93ec6cf693172929a8b92ad3583a37334ad39)
(br 172
(k 7 15 0x49ca7bbd0b4b4a39232ed9d1732d998b1dcce729b572f32d25a93e75163acaf675794b44298a918ba20a5ab953c1c53e0e9dd741eeef4ed0b8a8aedcd5f8390796d244f9335da866d9d664cdc8581c69ea49748d5746516e6929438ae5161a44291a3ccd221459a35722153c345750d41d4e71c7c85a8e1af0b48c9da5ab0bcce3868f39b8e38fa92b5)
(br 82
(k 7 15 0x12347d1b4ac8f24cb33bcdb10b24c858c28ba78ef4dd2b29a95b0aaed266622c9f23d1f21c6120c715a879ac72d32d1f5262ed719e4f96646c8b45dae779e6b910727d9627b0745cefab9e642d1751cef3ce928fc9c578cb2bc8542d164f53708f5b966af5362e2dc8ba4a3eeb2c296a9285a361c5914e57136d495856a07be34b5b0a730d4d5495c6673b)
(br 92
(k 8 19 0x1dcf31cc8720cd70419e6518d6a72d526438de2728b9656e85077498bb3cce34388bcf48bcb4f3429741bc2dd173b93e418de4f17671a1c85a66939d6719acb2176691a87b9646b4ec722acb338d352688bcf50d2ea34378e32cc6b4688b1bc9f229ae2ea2e5a9e48f89fa79ae17c85759c6246168caaf29e75a152d458195ae8b38d1f4993d42d352d53358676712766b96e1df4f3acd73ccb7378f746c3d20c6749c91aed393cc49b5d2d5389cd3ceb3ccb735e2e410418f697388f25190714e8bcf50d2e87929cca23ef74fc95c6cda53cd79683d9e51661)
(k 8 17 0xb736ce3272a39e7270c97ba364e95e5b9c679bac46d3753cec2dd379989b2762e26e7ba1c9353b5c919c61c65950e36779b68fa7286a562dc8baec47ce35d9e78175829c8b4ad0e49aeca39e64994ecf31c969de45e7a86a6e9590b47ca7a931bc0addae1df3d56d374ad694b539434712176106bd763686d241af614e54986977339d899a8639d5757d698ba3ebb1565398e6d8a745d1f5bb5d393cc8b9b6719e6a3d264e1b69d96e434b747f02a4b5c6b90e8f8b2a4c9d6a69)))))
(br 164
(k 0 0 0x0)
(br 88
(br 122
(k 6 18 0x11b42c77a0e3261650e374f2cd1f1e69593e1063ba6eaf1bd1f26cb321637a3c9f225762549723c77a5626a0d1f2cc478d68f89a8927d6e1067164c5c7ba1683a3641d766496677a573329c99)
(br 82
(k 8 19 0xcf3bc16d0b1889223d0b2ccb73dcef33cb20b685a0c79a46859c67726cb33c93a43d1b42c5da5719139b0c34d23bcf33acf723d0b36d07308a338ca1a36cb24c5b44875c1d0bbc92b434434d2309d685d857921695a26ba8b0531bc612261a4dd0f8584fb2ccf2ee0e8d86499e93d863243d07b8a57331e6779b641c9715edb3bccfa28f73ccef9384e8e29f23cf746c3890647abd1f75c5c3b9263883490e38ced0632d36478f336c83a367b9b73b3ad12b5)
(k 8 18 0x64bcce328e9b917799de838ef4f9075d89d574a7648f7166628cf3bcd2a290799aba8b29c99115466b28d8d2b59da6c458c2aea2e539325a91746cb5574a7658b992ea3abae738c3693a4aadc869c6f73bc5dc1c86abacbac8ef42d27232a3a6aaea56e741d1722e83b2e8a16f3329d17274992088ba4ea72ace341cb51e63f93a47b2cb72ecd2192959765f4ece38fbac8ca3686a5618aeb2dcbb33d0f12a4fb2cdb3790f39cef3ccdb18a86a3e4796eeb16e479767988a37c9c759ce77a1e4fde66d91f458b845d23959a47912334ab24d086a2e6d91577a5671168d612c3d41c6b2ec378ee593497421cb23bd1743d074650d1ee86cacd295458cb39cef38c933ac3d8ee4bbccdb08a8319e6d9b4c9538f327532af)))
(br 56
(br 90
(k 6 11 0x21c38d233b9ce3ad0a96ae43fa1e36d76718e3679a4878f71e487868eb8b9075653d96a94349723d03fab28f99ed73acd247c8793d8dceceb528e72173f1ce96c5c9ecd47ba1671cad7371)
(br 76
(k 5 8 0x87a7ab327c6da1675b1c59a5626cca26cb33ad4aa2b2443d1f6b91f75b1432916f5)
(k 8 16 0x2cc9527d4b21e8aa16db3dccf2163be5e4aa96959b67bdc46bada11e77b24b8a56b32ed4aa2895dc47b5c9ea611ee4a90e17db6959471b659977334aece0b32ec8399b5cb98796736eba9e9073bd2b0beeb5144f99e41d1f3bd1bb38bb4f4db87d3ee26f1ea5c8f535ee22bc799972725ad7176659aef515e4b5ae41d1f4ad3da28f336c6b91e4ba8e7993ecb7adc6ce4ac7bb24cf1b63991265b5c7ba7cbe2489eabc9ea972710643b5d4587c5c24d9236c9335d76678cf5993a1aedb6286299eaf3af02176a3d64ac9144d438f736c6b0539b9de86a3295b5d27176679c64b95e8726c62bacd227aac99eaf3ad4b35e8a5c4438f24d2565d9d64186f24ee2850d74990f4b5174fa4609f46c6f6ba472b45dee655c88586b90e79d1e2e35aed3f2e4ef0ca3590ec914f8d89d1b6bb8ba0e4ad3f85dc5ea8b)))
(k 7 17 0x224ce969ee4e91ad70db3dc774f5af6d18e8696a20e5592695a16b721e83a2e8caecc72d5ae691ae41996799765a89d2093b4650d106daeb0659e65d99e719670f1e6719de75c349dc2c5dc1d162dc71a0ebb324679deb39988f25a86a727ba256a1e6a1ac6c1a56d73ae2ea51ce9694b4ae1e4ae168aa2e455177ba0e43ceb42d179eae4779234ce7e6388727496aecf78b897267731ae162eca74ce0ef5))))))))
(br 140
(br 139
(br 88
(k 8 16 0x75a4e314cf89d349d9d6b1a3eb2ce451d3b2dcc9a6889b24bb43e7a49d1396e5439cbb33d3643a3e47d391924f93a4acf4799b74d5784175db4799de6da561765792ee741d031665da5657b6cef9d887b2cb72cc7b4ac59b6cf33be4e41cdb3ccb333cef8993902e8f29d8e2cb2d53e649773d47dd6a50de4af22276afa073333c81d1ec2b49334f55351c89a972dbc8972dc61344a72644fa7267976a38cb3bcdb879bc368ba2dccf1c4ef2054a21b28409e7652ec4092ecf3bc6d9e7471d6a5c7e9a3bc21e2fb2d3b4f96e679dea521ceb1d71f4499544e7f4512da39662de3e99895204c9a2a42f5)
(br 68
(k 6 12 0x14d30e869d6b182158c9da2a9a96e844b5764e9c4294f59688b294456367a4eafaa48a2a5a412e4a5b0a045c9ea899b610e2e96eb93d4db40b0459)
(br 103
(k 6 16 0x44c89ce49b17252a7c6367693a8a8988b27502bb1453ca7a11e4695e4fd848189a5e29ea1a8eb4cf5395849d13a9fad2b0a057d5254d29e42d7176579726ba5f0f)
(k 8 16 0x714bc5ba0435cf53aefa96c84d13045c5025c4eb90a8a3bda260cf4659274fcaf6d8d1204c1181bea5aca9ea5cc86662bc90b5cb913eeb3067aa709f759ce799ae344c14e860bac57bcd4e5b89ea0521255453446ba5a57a9d971f06dabd1326cb96890f52d490c2a4ccec22f29c89da4df52d6542e5574b63f4d276939ae2bc9b29ceb49c6db5cb935aaf3d908c759c90a26f341c8791edb0e29e8a4df53d53642d7a38db1b7476092d514a2984196ea294b94588f47cb996cf45c9b6c110f359ae59899a5b713063e1a4a527e429d40aec31c97529d621dae5c8b2cf5634b54909fb32a52e69a14a4fccd0f4fcb99e9132e4f396dc408461a294a5cd850228e4b9d640d14439494b4ab97a7a89ae5825c5575853913b5cd479ea72525475869acaa9415e9fcf6e2a6a9291ae642c5))))
(br 145
(br 152
(k 7 12 0x47cc527471a764ed3373a3e6399ebb23e9d8bacf51f5869a54d3dacd8c309455b56158a7a6293b47099a9f75ac8a753cdb5e4d1a6859b6a8a8fbccbc83bd5e52ac4c52751fbece4b59a25869e5ab2b2b)
(br 156
(k 6 9 0x61c9d44cb55f457af275a265a8b551d3f52ac45a94d5e6fa7ac84b29652fa75906da35258d957da2972d1)
(br 149
(k 5 9 0xa753c71a264da6453932b12d42971fa2b4453cefa2d84caa9a779eb21)
(br 144
(k 7 17 0x3ad4e33cef9996b150a7a5e3be7e52d3fa1d662b9514b50e2ba122a29e7794e79abceb1ce77a0715ace359111355eb2a394b7918dace04f50d2bc98a8a96a276679e73350c9d9de9f99ea72767799f4f2d6b3752869fa760f599af34750ceb4ff1a51c679724ed57b3b1659ccd79346b37d0a73448b1a4b54d868a9f5914e3de555e2fab13154a759734d2ea5c9a21734dd0b021a6f33d)
(k 8 17 0xef33d7926697ac6a5aa6454a7a2a7f5916a539334d13faccf45354355dd63be8a899eba108b29ce3053999324594eaf20e6394e9bac89dbbca7a3f532773fa2857a66262b2cca9eef4fcbb40dea2065daa7595cb042f2a7a6957a7877dad4f9da8647ce333e7e53ca7a289929c64976b1204a52e67b9113f3aeda9d8eb1926dabc59c4e8a53c899d76d4ecb2d167a3bc71a066d8c920c9f77abc9fa8659c4c5d9e6ebac8539467796e4f907654545d9073d5cb444eaa65ad7f55d43b2aea28c952be1a254a344cdba283bd0268a073b2ac9933e7b8119581a7e58d3f1de9faa667ccc77953a3d3c6d93b77a1a9f99ea7ac8a2ac69da7f4f1d67a95e5ca9e9a2e4eb1de63ac69fd656b61)))))
(br 151
(br 104
(k 7 16 0x779671309f6798e9b47c4553d565432cc9d89a1e8f90f53d9e638e331d1583abca4a7a2ec5a654d21acef25cf3acbac4d9b67593d38d4743cc733c3fb6d5e46d2b256eb3ce3f311474ad1329c67bccef3aeca13e53a1ee33bceb9ea2ab9)
(br 152
(k 6 13 0x16d21ec533c899826398a6dde435e36a190f27d277197626d273d4af2ed79799b6a70b8aaeacc55e67799e3accf3cd535663ea3a7a6dd3c43cd733eae4553d9d8e33ae3eb5)
(k 8 18 0x1b6b113a679c633d627aa645d8fe6789b2ecdb4ad1f23eeb58ad420eb1b8893936db3bd3f2e55735e7a7a8b52e42bc9b6d99e9f8eb779eab1ac8a59cccc579eaa75247a93e1ea6bdc54e1729f9ae75cf51523e758d253ac56a1de2c53d8da2aa5dc69e4b4315ae75a26529721d6e747e7ab284d9733b44e5a3cceb314a52e52da4dc4f599a045cab27a82c95e369363c8cb591aea3a56a7904a4bd5325652d524f5065aca9296959209ea9918666159205e65da3695b5ce349caf1de799c6b91dea498e958b351c8f20dc6f553b0418a6523e779ceb99369dc5557099ced3756d4b7997683927719b6a71b675d3eb29c833eb3330f5539d69d3154fa494fa68acc55795256b21)))
(br 115
(br 166
(k 6 14 0xcb4ac98bccdb0e29e834a948711e38abceb3d5621e4f560947564e390895d1d3d98a2c46d4347de7790db98861654628c2b94c559908c96081dde66da548958a9c989624c68e99)
(k 8 17 0x1314e52b23e95a1f4f2c498a3695a2c5c947330cf2ecaf38d2b454b999c8458982b8a424ad3d989ea13990b5c485af271969c9af3109d90962679b64aabcac9e655bd4b99991f4ac959264ae665cd7ccf1465899695bce9e11b9094658bcccf538814c47ab04b14cd1c53e8e15c5669f5b51d8a21d3a3d5121b6af27d0f1b690d3d7635cb328c2be074f4c59e2eccf1d7150f227d3922d1b909b64ab1422d82b09ea9ca244aa747997618b6112a38dc52155d4a2cd1f7a88f3155757a72b10db6288b4e563312ca2d771595579ea8a2c6725c5753bd3d989866611551a7a6da04af0d25f5727a84ec7d37acc849ea569092ac11b6564db8aa7b312729e93e4da1e1b4db579eab15384e86db14c7529ea811b66493a40b0436d5962a7b312c5333b))
(br 121
(br 104
(k 5 10 0x11f4c54744c29b2744d1b2749367a6c8faa6eb19e14e98b8cbb11689a628db3c9a87931514c2b9)
(br 90
(k 5 9 0x4b49da5a9592d4aee27152425a8d9151f44a2a811478a9594e676a6c8432d4a8994e4d9d6b1)
(br 166
(k 6 15 0x11f4dcd73bccf19e35c973bccf4868e4c6f271a2c2bcc14385da1a98a5a812348533cc5518c14a9b6254895881864e96ab63052d8fe3498ab29d2c642a7)
(k 8 17 0xcf5251538cef1215792167d1c579274dd9e77a1e52cdb47ca3183216b837a4251b5ce32ec5cb3d0f14335db6293152c49d9087b4aece13b2137abe8e3bcf518a60a4267b5c90ae4eb30857b5c6bb3d5b15eef1ae30c7d0f9dccc0c16bd1cef99a3689833daf3321d133ae6e87a3f790ef35e8e678ef28c6d946a593ad726e51acea5b3e668f9334ad374e5711b7312ce8da5651a27473791f1b70f17289b3cef30d3c2749560840a62d743cb362840a62b32bd9e314cf58a6496a8a9ca3e4ac57a625db6d0d4b5390f5276c2bca3696a728fc868e30521a4895a37473bcb1266cf27696c7ee23047aac6ca3bc5cb3c61d3390921a3c9d37099b046092a5893b213bd4f9dc7d0dac857c361ea7))))
(k 7 14 0x21e4d9d681b5c83a4e49d07688832cc9f5a8d749e66bb16a688d12d5771509891e59a56a52be1e939474560eb10b37791e83b8c409628a8c14e4b199a56205392c56a891ae87a564f88b4fc9f9670f21d1341d1b4ae9e4fd1346c6b92e4f9670f49e66c50595ae7a9125898b4f4fc999c6ef2be3623e0ea7))))))
(br 152
(br 90
(br 88
(k 7 13 0x256348e24cbac24cee40a3e858e21c539478ef1dd2d1a4591c506a501f8c667a046d9de7f059719d673538e74b51e29cab32d2d4184eccf44d23658f725cef418d4ee9108f5d94e678b729dd6779ce4ca1c1bc717382eb9d133f8912ed1e39ca33ac994392e4f8e727c87538e728dde9b)
(br 76
(k 0 0 0x0)
(br 138
(k 7 14 0x33c8752421d134fd1f43cd24f8ab4899f3519e9f96ea4a6a6dcec46dd64d8db33d229ccbc99a76898ab57c874ecacd3c65b3cb8ab33f5261619e9fc2d2738d131c71f9a90b47c87276779b671d652b5a53997c843aeb25653f33e16a4a6a1946140a72b9)
(k 8 19 0x8343c850d25109b34a848d88785a3e67a1e7110b3bd1b55d2f43f2a21f2f48d0b5345ba46a6b47329d81aee734dd5616448d8cf85e5752b4a723bc8da4e89a9ad12af2111f39d57a6ea539d08bc94f47d5fd4955cc9a41430b46c450a4e3d48cca77555ca066a1ef2335d354fd570b4bdcc752e42284c79392196a569fc2cbf9aeaa9de9fa571b26a4eda30fc491f23ea7cec57d4f4cdae35d9e3dccf38d2253e3646cc739e7e958d72de3f0b13551d3b5ca730f1ce8fa769ccbee242d2747c9dcd48988755d2f4ee1e8fb46b33d077a44d743e7a29ceb2ecd720c5d93b43db675a1c10e6da77212ac6a2ea44d238ccf14f38d3d536f32f29e97cec23c77195ae2baa6a5b790d74bcba71cf52295c2c4bd3b5cc3ee24e4e3194bb1a4478ee509966da44a206536cef4894a229ae0e90643ea49a852c4cf49eae490da50261))))
(br 153
(k 8 16 0x4ad391770f242a7a7e77b2a26ccf2ee36938b152cdb26d498a9214b54943ca7936a4c568e1ee909b639cab25d631b49d0fa694d2e426d49a9a3f15acbcd131962ac29d2b65ac4d1304b97b85ca9cab2eca791e9e9eacb22ab32929f962609732b7393d5e549564bcab2a4d3c73942969ea29d714569295b044f54f29e79d664286a9295ae5ae36d2b12d4adaec12e4d18786ba2695a1f4d27e68aad6e4fd0d1213448d4894a5ba1e6bb2c4f54f90a7eb9b9cbe94f90ae268d259f0b1b65b9ce6ba7a87a261af4f33cd143e1642e1a434d136d0f4f62a19e599ae89a7b0b47c58a7b0f13f59d5385a7a899b687c56b24f51f43cef44cd1675729c8acae2c51b6b8c56933b16e5c9ce658b1344b948af233ce7798cf5d8cf2dc5996eef0e32cc8d5794adb878b739cf721ecf858e3172f325aef43e1b23)
(br 76
(k 8 16 0x11b2550f093276268d9562753b26b1575a1687b1cf336c87a566d9d6419e6b31564991348cab36dee46d4e226d743e164d88d1849b7190b44cdb48caf26c26dee5390f7199485a367a2168fa46879a442d1347d2b43ca7349349589a9ea043cdd66bae28f93e89a1e6522695628833ccd743c5995663c2d2318e7195659c4d3a21caf0e33bd0b4dcca9b8ab044add64d8af2ac7a936b3136cf4a91310e95bac9b268872bc691c53a36ceb2168aa6cb327ce736922b1)
(br 104
(br 138
(k 7 14 0x10f05d24cb77198e2dccf7b9de55d1f28dd65c44fda5399d8f727cef43ccf4e56209f3fabd3b6dcbc639566796e438b731ccf43c919d95da4c2c156bb4ad0f34863abceb2e4ca4f99e2aca1194b94893b35)
(br 88
(k 6 12 0xcf23c79a6c41976679e63dcef33cf389843bdd1f2dccf858f344ccf3bcdb0771ce4697906af21e1e951343bccf1568730a744ecab13b565ef0d44d0f47e5e43cef798eb24e9b918f747cb743e166d)
(br 78
(k 6 12 0x29c972acc73bd0f27c5d9566d9de639671333c43d766798e870cf36cab27e5e33cab91a6aaf10e42cda9b)
(br 158
(k 7 15 0xab2ed631ee8f99e59c4c7b99f0f16e32cb74adee8f8eb26d8e31cb736c878790f67c2c5599e3acef31ccf89a1687a3e0e336ee71b44d0fb8a72113ccdced32f2baa594b8da7e8799eb891f4fd5733d0fc48ab57c87abe97dc4cfb4cd4b891b1ee8f99f0b19e6d9df0fc4cec43e5e9d9ea9693b51c9d9eb0f9190f8f893aed0f20c4b57655a461759)
(k 8 19 0x42d0f4d423c9529d7677a445355585a1e8f9de79bd477bac878f52561696a1a870ef75853aecef4890b4350f892e49a8e3136f733c2bdc6679226dcd421c9551c7f5d936659566d96626c934b4e3679def315e799de638c72be3e2bc9b67cbe2613697956bb25e9117671c8c5d825dc642ae59e4d95659bce3616e679b7350f336dee7199f232ae579b67acbe1e16e59a268f99e65936bb1764b63e9f99ef309b32dee79a0c4b5726dc3c3dd1f5d9c66793643d1f29d9655a461779)))))
(br 83
(br 88
(k 7 18 0x79a6ceb43c8da4e32e569f9de759b669026a7a81759844553687857bcccf42c9b34974f50c69d9e63ccef47caf67a4427691a8ecb4895e4d90e9796e26d9e779667590d49d1b3d51f42de66da549d9e60e6cb1dce3488e332cdb5790b46ceb49c8da16f33bd3626c978b651a5a73a6ea3a1e93a16e34396e6d)
(br 96
(k 7 15 0x1e65d9366bc6d230c74fe171f1e70f27c9fa8e85a3e8712691850a5b2131c93cad3f858f751cef27d233ce1ec5085a1e919a485a46759360a50e8127cba0aeab33b5361687a049f32971564394acf435d2b4fcf731ce3858e38790f7993e91a7434902bcc3408b5d93679974d24e8ca3cd0b46d4926d0315)
(k 8 19 0x46c9f47d271274b51f5d9c618d1b24dae2edd64d96f0b1de4f9b6859c65bcbc9ad1c4ac9f31a73230f71230b47e2a061baabacaa46811367b27d8a46d1f3bc9f48e7b3b09392ac54b49d46c9f6b90b3bc9f4d95e314e727d229ca1a30d346b90647d4f4ed4749c8dcbc97a4e8fc2d7623e93c2c8dcbd8a8709128cc785b3c6792f49c9f4549ca6e7a93f1f5d8af3d566f31dea69ee86a7248c91564812570f08148dee8fa5a9fc2cb592691c6d8a43d4925a67c84a6a4638e6b1b0c250c7c1c8c30d26ef226a77ceccf2e2a68cf2450f9a92f53e7691c6c67ad2a6a6a4b4f74be56aca7f0b9e87193e4dcbcf70312146daca446128430a062ab9)))
(br 174
(k 8 17 0x216678e43dccf30616c54f49799e85a6a42eb265c550f19686a9a39c972de1642e1e42c9143e3642d1b6d9de43d1b3bd599199eb12f25e4a15c9823053f43d2b85a7648c49cf733e430b43d8a1ef3548c9daaf1314260c2d0f9e89aabc93204a139c49a1f5932d490cfd4a7eaca1ea4cec5b91aa494260a1f0b11485a7687b1452616858a83cd06898f348d2a196953b9363888f4351326d02f70a79df1b7ba1ecf15f21caf33cdb3be1e89cf4e309ec8cf3348e24ad02c512b73847aedee3ad6e2453b1ed9f0b455628b)
(br 69
(k 8 16 0x10f3dc8da573b29ef326b471c6799b64f4cf87a8e7bc8ca7c8454dae5b99e0db5d946e71764b9e651bdc24cb390b5c9594671ae4ba9066dadc73b3e9e14d5158b4fa4c2c16b90ea4691756564279d658a9a84ae9f470cfa7b8c5d9466796e49bdc33e9f0b58c343cd2b43d4fa3a6e4acdb43ccb1731b3de6a43ccb3ad4f9d8cf43c60972719665199e5bd3e161a4664e29c9223ccab349749d58c5421ef3a396e16e65c566aada469e8ef71a171321e8aaa6909531ae87cd6362dccf1ce6796e589eb4f29f0f8594729f0f2be87c2cf7918ef42e2779)
(k 7 18 0x12f3bc7babe599274ddd71547ccb43c1367abdc8f47d0f5d9272cd0f6b8eb5b91557d1f4dcb72aab4b0eaf8fe8f9ae4b96e9fc85970b12b49d0f85b6c2eca131cb726dee7797d6b9b62dd0f57e171b2168793a6da36639df230cb26cb328d3f85a8e91b3c24d5e77a1e479664f9462cc5793e9b23d764e9b667996f3))))))))
(br 156
(br 144
(br 122
(k 4 7 0x26681cd44d4c2aca775d4f4a7)
(br 172
(k 6 11 0x4dd1f344b52ba5aa6eb094faac4c689563c88271ac23485a964d15892f38d6162c344ce269793338cb58f82e70ab5868ef25eafad30d44e9e53ec315)
(k 8 16 0x5753b48c86a7a8ba2629d5d91d3497a5645676918eb4ed278bdf48b98e5aa9e44d3b22a58bace38fcd438ccf346fa9a96a342c91167ba7686aecbca769fad4c245d354ac45d7664bacb8d3d1330b3b5262a2f37153555628456fa9ad848996a62de5621d689dc56155523247a99ea444f4c2a74b5184c52467194f899a462962914369a22e459a230e34a1a469ba3e719a29d2c6fa0daa862f3d5f6e21d681a771f1ee589c68f96a274b52087bac4d148c4e6b8115bae99eb0a92bc90d44e6644e9e5e53b136b15a9615f462b42a4ade99a8e4d93a58d362e1b9322b0ed6e2a4c5cc4c8e7a24e9f98e7b9a4bcc7e6aa522671848e7b17434d218479454309c63ad3b8a9a6fa05b8ca71de63e699a98d2277922e81b0ac50eb2ece740e2e95cf6e2b9)))
(br 88
(k 7 16 0x3693a412269e93386a46ae94e4f53f53d358bd845162e13d4cc773cd5f173dcef2de261de3e86a1e53de43ae2e4ee2a50e268684dcb355543b2a1a2aa8bd95715f50dc09b444d3f5552d50eda95264822871312f57a6e43c3d1f55497c3444d0f47d55434da2e906b20919b68b8b4f2af2cc9b117579174d9d63c9b4891d657a568ad1)
(br 104
(br 122
(k 6 11 0x1233cd3b0a6932f79189193299bdd0336e76979e71317665a8e998bb3bd032cccb919322ecb379a5f0f)
(br 92
(k 7 15 0x10d31aaeacb133dcaf2468b9ef15246c0cf43ba5e38c7f4be3ea491f7ba5a3bce38195e48d2f4d62a40caf38e7a5111a9695e8a8842bcb73de2633c67bdcb78ba1e43ca73dc7596f179edc428659c4d1fb290f21e59a9b239ea1b59)
(k 8 17 0x45d0f1714cc4ecd70b13226939d63ae473d4343bccf0ef50c2d93cf537082eb8b95d13a44996aed9d4328438ccf2beca255439e8c733cb34e906263ad3b44d4312f48d4375a7648d43899062a24697c4c5790e79a7697c9e1e1061b6d22e22f634ec9d22c8ba6a9d93a45a1e2645d154d847d2b56d8e999c68a94e4fa7b6322dd622667c5c2762723226a4a3e9594949eca4ad378acbd3513a4ca544c99e4a9de559898ba5e43d17b8cf55f4511fb293a59a7a44d1f4f50e1de6d8952ce2681c8c9ea9e89a3e7bcbc898ca2e92b3557891a6a79c4d3b758ae912778d69e967134da1b5922a9e9ee0957ba5abb3129ea5ab51c881916eb514cf17677c4d0fb886790e7bd945d9973d436b24c85d1de5398432dee4ba1e53c54308bb3d649651749507733c9954cda9a8ba2ac9932c5448d172ecf55e91)))
(br 80
(k 7 16 0xc245e7b8122745454a79158b84bdae739b64d9a58a3ccb336d4e5d22e4d87b9af179e94e4d11747d1548d451de9b0f78ba6645c4d2734881b5c99c4cc29d18a4e8559367f315228514e42bd43de2e1d686a9c5e62e91bdce3268999568b94f7b974c248d179e835e2e5d11e869de4b93673a1e519bc9f29c9348d8a2343ad4e3ca7a719ee854ee2ab9)
(k 8 15 0x10f27a3cdee9ac5c7b9c667c4c9aa7b1513d51d4f5f62e9aa468694f4ce2643d137ab242e85d4491a16aa4e462a2bc8b3148d1ee5797486a2a89a5e15e5d1962e4691638ce74bd6a51d0935454b51758111219e7bc5e7a8a9471240cb522cc52c3154f55dac8651c66d22640d1322e2e611033ae2f3db885386b9110d45dee6463e5d94e2e984b8aaab092322f1fc8ab2c524629ac5196f72ec91a9e2f3d082a49179e88fa5630a7b1722c959b6a1a7a248c22ea46a7c8c559291)))))
(br 144
(br 172
(br 90
(k 7 14 0x2e4a771a442e522d11e46520677885a6a8f9c5ae31cdb35cef33e264d09121a7793b4fe268f9c4899c6819deb9c291f4378247c58e770dd491f35c9f9df13bc8d739c89cd6c2a4c544389da26691e53614c7726d4a1648117522b1)
(br 104
(k 7 16 0x81a3e77a6653bcc9ba865994e38e1b2318e67a3f0b055c1d0b19e9b9464192f033bd7227d473be2657c952add612a632adea3d5e63ac319562e49b44d4367c8d0b2166792f3511f899ea77bcc9b7913e77966539034bd355790342d362bd2d4d4ef8988725c86a2677a6cda1d6bb3cc834a9eab11473cc7b758aa8f7234d52f5786d439363ac9b3cc679df13208ef31d1f4bcf329dea9d)
(br 83
(k 6 15 0xa4bbd0b0cb38cc735d2d33e16978b90bb2c676eb918eb136b979c342bf1579a4e9aa16bc8eb42d793b879a4ebcc56e64cceba7c7c134b179cdc244af21e4e39ccf3bce35c9d70723e99962f5)
(k 8 19 0x8f99e8acd46dcbc9fa92a3abe97c2c85a2a67c8c2f671b3d4b839567a9ee2ecb733c38cef4899e7ac0c9d55e5e29a5599e5dc1e4638c6baa6b897267c1e6a274cf23e6794de63be760dbb99c640a7667cd62633c2adae6596e5d99f07858cf38c7799f2f42d4748cf34ec9dd262b330afde5a99a8f591a6e44d5f42cc52c4f32bea5a9291c56675d0cf35cca869723dc919e69ab3d0bbc93f3dd2714d3dc7e3195667c8ca3aba999ee89cec839c667c2d8a21ceb1ec2bd0b26ceb389755d1362ed2a69079a78ee4da0e21a679a6c240a9419e594a90216485e55792ea456227f0b3ccabae6779ce81a67231332ad5333e0ea1cd44fd5b1af4f86a933b8a84d9c54921c6494f2adae690d23d902a54e92339d3b3cdea8b))))
(br 122
(br 164
(k 6 14 0x35c9126e8193eb5aee7a206a9ab6b1a4e9daeca75768e4b5ef173cc4cd76718999c727266538a497b453a2ef3338c719232f3cef37d)
(br 151
(k 6 12 0x187421a299a2fa1d4899e0d5738c43a8e7993ea7246f228f79a7963552aa58a0e9da2e5e69f71059ea543d09c650d4f5c4e3bc9635d)
(br 157
(k 6 15 0xb09aef729d855c47b9de53abe9fdf55b4d55d13e599deaf8c4ad2bba78ef0c78ba7d5f53d2b4e92618e59e2535688a135cb31ae77c6d4f3d38c818bb27c918b9a253ac445cd157e7b1f226a7afb33)
(br 145
(k 7 14 0x12b27cbb0c271a5696871977619eea49d2a6a7a869f9c6538f73bc4f576b738c8b8c6a7348697994327e5b9c669bede416fa94b4c24e8a3ab671d556744ef25997938e86245a92c6afde67ba12c43ad3f39c2c6aaa1aa69fbdc7baaef25749e9635555d4bd49c679cd4ae966bca5a13a739ee7194f4706b59e2ea790738cf7479a253aecb34ae7a1773d274e33ce6b89)
(k 8 22 0x57d1f29c6588736e26818d739c5bbdce30d72ce7a5893aab458a3c1c27c91af91343bdc759671f6895552d3d1ce839073dcd755de4b999873abe38cb143c6d4f3510613dae32cb74f8578dea1b2d4f27c35c8fc995e35ce74588f1bece50d3e44d575bcf45792750c6f52d96a7d6d7605d9231336e8e8dacf3d189899b72727a93d4c4892d36d1b5dd3d6305555fa39be26a7cd4489724f89b23c9f5dd0c4193e48cfdee0db2ed0635cbb5993f3d13f474dd4e2cc52e7a9fa6eeb1ae4b577038f8ab0af4e94e40b2cb3166b90a5e9e6aa3af62bc8f46cd739d964faee662dc65966409b65296e831ce6d88f47d437b96ebb27ca71794dd2d5859632d2aaaa45631714b4fcb12f240d4e66718d71777b13f8ba2673b2e8e13b1f38cbccce6af3)))))
(br 82
(br 164
(k 6 11 0x2169dd3d5d4cd170a24092222f12c52167594f45a6655c595a62e9d21679de41366791e455e53b7d0a6a3e24f4d4ad1fbac2c85a3f3b45e7ab5)
(br 188
(k 8 21 0x1735854b4fe9eab93d89857f0648cf5aeb1c5c2bed73ae7a4f6269fc2c2bc3958469a79434fc6989aaf2343457aae899af2d3ccb0da52f0a7c2c39cc74fe9ea59565ac8e7a44d6335d0b47eba79e249e95f2bea5891cacf62e969e697dc441d4330962ab885baec37d069605633acd7c1881a5a79e0cc209e3b964714e8eb44d624f441c1c60e2f4f2d4771c85dae2510e496b02613288b90eb122696dc49f3ccf614c237175d99f3d1846da2675ac46bad52335)
(br 90
(k 7 12 0x89ea5895a52d176419de4b5aeb8a566e49dd852d0d2a6a5b8122696e8446d2b9da2f71d49750d26bcd495dc6d210b4fccf6b90441926590832c9268f1aeb8a7e959deb3587133d1066791e0ea5a20c8f2c889ea4e2b1)
(br 153
(k 7 13 0xd4a865cd35373525ce8441f52a197289dc4d49733514b35e9a535355c9924d5372969ba5ba9327426a4d4b24914aee33d26a9590b4dd1727cf3bb89e9de9bc5d0b4add6214b9938aba5b07a7896a9685cf6762af171b659ced3589d841e7b918ba9b0a5b0d)
(k 8 17 0x5a67ab0a569fc2c5898aa18c550e7a4e973235c4193912cf712e67a4ecd52f11b584434b347236f77382dcbb574b2b0cf55b20e81b3c4acc9aea86f79186b96681cf50d4ad430d72de9f3b4fccf4b6160b285ac49d79889a06a7aec53cf75d9670b33da120eb10d29d9a90b3ccc55ca2c5cc9b9da5e9fa5a9a87b8d63fa3e57976429815c4b3b915ddc92dd08ae9666bcd70252d2d4eee3a91ee8fa9ab8ae67abe9a950d3f15355d1350dee678af3dd5752d7696cf423cd72cf529d05d0e9664f4b3d4a5ab1035f73955c67aa3a7e96a6ec5b08968714e93756d2d58d849b91eb393b19e64aaf4f2e527a19661854d6bcf6d317)))))
(br 92
(br 184
(k 7 16 0x15538d2b5351322c64547a6abb8d58453cf7a38f741ce32dccf4fc1bf1e5ba8e81d3c5d9ae7199e9fad56b20e67a7f33858a74cc40f534f57440e9e47e76b59a8cf29c6b8f6b323e9da5abb1667593eb78bcf42671f38d13aa94f3cceb44c899366a5851396913ae86b99e5bc2c5baef171c66794f739d7359ede42073d4ad3f33d1f4b61697a768989da7f6b0852867a96a7e8125b471762ec5)
(br 154
(k 7 13 0x1a31f44d0738c7922c194b54193e23e4591e692368b98245a057610257aed9e22e5d1948b9164d1172e93f5a9a4a16b8dca065d194af285233d1e65757d1ae79d8772575a9d086928481b4c546b9d647d3d51ce341cd744d2d1ce6b99e71d3ca11c9133ac4994ed722671bccd379)
(k 8 16 0x6127e408c369117b4b0230d555d12345d02c522e08145e77b9c886b923b913734ea6c31510b38ed29dcb4204d1919ae555038ba162766bc5d0b11333e469d86985ee6c21232342f033d12d8ba465565e798719d673a0c85a06719ce75a5ebb12d85a2e97b5caa9c68abccd37910a44d1f4ac49a9e8f994d734867c2d17408c235d6b1aeb72d29fa92b0d1c2d4d2e716ea3c5c604d22ec914af73239e8851846516b2cce333e168b8cf91a058b4d2268ba168a9170e740dd689984c545752554c5c0913bcaea1a355b48af99f0b0b7205d689aaf179e9170cf47e16918eb8bcf4759168bb14611334995e8fc4e9ba1095d5752a6ad245840c61d0b028b9a3555a44ac8126d8445c8a68d255dc6850f73915a517216919e7618a90740d0b11faaad250d1fae8f324479a4baef37d)))
(br 72
(br 164
(k 5 14 0x93c5c5a9a2a6cec1955da6b1422e5a9a24595f5d56e76b5917afaa7155e57d)
(br 188
(k 7 15 0xc4c8c8719e7ba7e739de6dc5c8ba3f5d15d8b9268adc4b8abb2f2066dcd441d3d38c4aa2a9eabc53a2e42e7af75d89532d6257c58a969fc5c87575714bd8aeb2d4126bb30a2a36c93303359e8329843926b3d5a89362b5c4b5a99eaba1eebb1e6af2d496a062355ecf1a25a99e33ca130e042e9b66796ab19a8cbac6aec5cf319667a9696cd6e313)
(br 88
(k 7 13 0x65c5c6f29cc51640e43a1a87a149554bd171bd354f4b3a90de5395550e2e9697162467a2f354b4b26d32abe849d3d3ce2e9de557d4d75213b9ea2a968bf1729d4fc48db48cef28c9f29c935557d4d4b25d2c29ea5acea6a1a46793e6d8d434a3e1ac9c9b0b28d97752b5)
(br 98
(k 7 13 0x58442cebb0a8e6d2c3a922c10502648b2388522880a50295ea4ca4ad3497aaaa694e9691619e96c2c89a3f3b14b3ae7b171d6579c696cbf5371075a0e67a4e9ea5aa727b17d4e849187799e654587599f0b48d4e09f40cca42a2b3d26e779959ed862f89)
(br 138
(k 7 13 0x23752508a4af344b532228e9ba3e9aa268be87526a49da2791b891f57cd148ca595e9baa79d647135d16322caf287523538932446ee4a1ba9a9b8cf44f54b53cb528ed734afa2269e9e6699a93db88799cf2744c79a168bb5f1361)
(k 8 16 0x65a6a5abb14d32a5a2eb24a9a6e2ed2db0e24aaafa97a2e1eebb6b9d649cd75d4236ab7d648aaea543b89275aa2664553c489533cb544e9a6a4d11ae519a2679ef133ae6a33cef35e5ba122e6886b9b671a0649a2cf722e91c6d2d12645dee8da5b895d881c9cd71428fa2e8da766bd34dca36388722c8d25086932cd445d474d5036b9c649dc48994242d356b927895a85d99e81c5caecd4e30d3230db17cd75d9236794e71e24931752e88f9a50ad1578971b651a9c9f3bcaf136539ae35ceb8589b35c8da9d0b9da3e24655bdc85a46a7509741a5ee1aea1c5d07538cb3ad3b8592642e3e652165d92644c7f3bd1f42c9368a15933d))))))
(br 52
(br 164
(k 6 13 0x45c95aaac0a9aeb35d0d21aa6d3c42d2f4ee66b58eb206d749e2e2beb4d352da7a74b510bd49a257d69344c9a68d4dd62f3d5e453a168bad65a9a315)
(br 188
(k 8 13 0x36e2e97e5571206719b7351079aa5e45d0b4bd15ca995c093548c32c8f9b8af23cb79ec5d0b4bc97a16c0c7d76eb15550d3f8fbcca3a6e4f62e79a5e4dcc7a073d47cf39a8a715f33e7a96c2cc194e8ac5cf3306ab94e8acbf2a20657a3e49e0c6529c968a9c5e7b95c0b5c45e7a968c74b53f33c4199e5d9af171768aaae96c8c57a2a96bcf2a22f954b4f3b88c718e8311f3dcb55590e42e2ebb15e9fbccd48ca5a8eed74566b13)
(br 192
(k 8 20 0x23cef434cf045d1e8faec7f7b858a1ccb5ba06719b64ecdb42d1f639de2ed9f13073a6ca750d1f5d8589429b47d932729a8fa1aaa845a3e23c6f55c9b8b92d999a2bb07b5da3e499c668a0c32a9e209a250a3e49b24659a2509c667a9e7a32489a2e9dd5c7b1b67190667a9d62af0a76387ba168fcf48d916610dab16488bbdca74cc9d87b8b94eaf5dbac91855b247b2ec55d92508f69b3ae2e26ca1136c93ad16136bb1422bd07478ef4db2666047c5db6679c6af0de7799e9b246eb53a7477a665aa4e3bccf899374351f7591f4355ef312d1354dc694f35267ccc4593650ad460d763f99e8f9431713347d374b4af8b8b79d8c620d0e67926a79e88b1422c8ab33cf3d4ccc99a3ea3a9e32d4f47f0679a871726623f1733ce679a9d3ad7)
(br 222
(k 7 14 0x2bda28bda571625152e249f133d4b4beae23cd1f9aa5e4f5278b93568a5ba926a7ba2a23cef58477c5cd19e91595961616865f4d18fa1b3b14742d3b4b50db4a2a9e9a93456925a8b93b61c488ba7697ea6e223f715866b4f09b93ad420679a5761dc853a2f3d435154b71245cb5b4a5e4ec9da9cb8a5a5866b4f4bc67a168aa3e47d039ec5f52d7)
(br 196
(k 8 19 0x4ad3f614b5455375d4b3d752d19e2bd0b1a29fbad27b3cf4a39619d9619b8af9aa5a26c8322eaf2ceeb44e7ba917d5c5354b7539d27a679c64b68e95d3c8aa9a4ea6a38ccf29e689a9345d693d9e7a2cf5d2757d4b569ce9643bd074d91739cef41ce317703579061a281cf5354fd37759e6164f30b35d456268f15d4b4f7b0855f2a4dbdc7f24ca738c85cacb59e8a74d4779d7173cd3aa11a94fda14d4c253c50ad53535250c5ca79e8b08de9a94f4f08dcf52d6a4e6819e7174e98d27a9da6ba98ab5c3acaf3cd4e4f62e5754d4ada31f31a12a6b9e78d2d72a8a98d28e9dea54faead216a64ac4d7a6a5b0d)
(br 208
(k 7 17 0x29a15f554344d456d29ea5ad10eb9ba5686a3e3ae96556d2b8822d1b759849b2c5172d49da691f9aa5a40ce747d353ae7ba92aa86a2a96849d63554d55d2bb152752d1c675cf51f2d752711172d7520aeaee2e799068f96ba93895d535174f5a216a7993a713466b1313d5352f4d453a9b5d23f1716e89ad752274455a5354555d2d4e2d7)
(br 184
(k 7 14 0x89cf55d2ba5a942c6a2b6958425b1719f334d54f89889cce564cd171e6a74b63e13340d836ba270b2be89a3e81cd49984cdae7193667c2d4f3b266a7896ebd8389a07179e91f44cb49435d22e9ad849da2f3d8a875c1ca7a172b4f475c7c95a3f3b2767991f9aa57135884cd039eb5d6ba9)
(k 8 18 0x13b9994e85a74918d785a773d089aef3d4dd4f8b886d1d4b455e64cd2b2bf3d85886a26959349bc5475a273d9194f55d231635d29685abf3d09a58c367643449e0e89a1a79ccc85a46b1a972b2e6a5a1b3b1e68b94ed72168b9ae89a773d29e7b9af2da6ea43de4e9df2433d174beaaaea5a44d2b14e1c62f552694f4acb510b46d431652a50c595ad7445e4e42dd645e27552272d5891753c539378ba5f5511333e9f2d4e833e1679a5e5d8687133ad14348d284a3a868ba6f618a8e33dc539ef550cb859c6679841a872d48eb49d13aa9a9554595aac4d712f3cd3b538a3c1d4355e2e9d4369a2d70b1ae53c5e7b69226a69272bd133ac2bed2d79e8d74ed13a7aaa53d152c73a3cd3b44cd7c2a3f350af45d374d4a6a6ad7192959ae4ea6e8bcef522169d9ae5ad859d26aaea9ba91a2a6c36d37d))))))))
(k 8 18 0xa726c46abd2d1b4a6b149eaae35d4e9d13689b444f50d468ca4d9ae1ae64cf4c522e79a7693a752d4086894e4da74651ae4399e35c8340c9338d6a1153a819a9552d4759ae57cf50d10257cd74226e9d9a29d1d6869ae61576fa1139aa74c529aadabb3b4b48b93344c8dc5e9635d1330653abeaa96cf435e7ab5b8ea4aeafa9694d4b535574c544ec26896a2ecc91944526eadac275ace939bc6122f5d089b24bb8ba6f5715e939d6a7192d12d42bd2d2762eab96a24e9bc5d3b2e73551ca324d4ed79ea1b890a78f6aba4f1719246a9cd14e8325af7316a68e267a4b5e749)))))))
(br 134
(k 4 10 0x4ed27c8ac2a7a456d6048aa5e4cd64a5)
(br 138
(k 7 14 0x51435cc522c652145d9594b8f8aec5c49cda2ea9c8bc8a45371ae9da4e47cf3ac8f3b688b9749da2b04b6a8a2453d10b6d516e22466aa124e33e769aa3e19e9ec2c328f72e95e67cd5222cd4323c5c53f9da8693c5eda27a6da9644923174d68a2965996f174d572d1)
(k 8 23 0x5e442ca16b95e9d0e4a524450ac2c50b0942a7a670b9389fa9e52c2ca7a4e52cbca29225294d647033b8d86b94a75c2e3e08a93aba69302b8b23453d4349eaa2b045e7029da8aaeada42a84349422e6a5bdcef47cca468ba912962f3d1454f5596053ab28539369d2b33d6093d596c25282ecf78ba368fcf52213a9ea4f815149150cd47a9725a85ce349a685124e84ebd6e242cf33d6b22e4f51eaaca8a4d11741d727aab21175c9425d19522891ea48972679c6aca3ea2d9441e8a1444d234599e5eaaca766a0ebb8cbc9797267cd4659de5b956276439d693a8a4d93ac92dc896da8e678f75da563dd428188d175032e47933d67170d6172a38cb48aecc993a36324b75994295c2c2ed2b2449f5c848a7e96c2eb2a2c7e7ad1)))))))))
(br 92
(br 148
(br 79
(br 93
(k 7 16 0x4c5190aa7b9c48ca1a15e51a8917435352d4e238ceb8887f24d510ee73a2ef722caf909f422d172a9174847b9354acf7839c6553eac43cd1610eaf0a28b962770e3464a78fa4e45a1e8b99e73c44fa6d0889646222ce245ca214517444aa8d0fa458de1636743c8b8ba925393329d3d4bce333d0f45c8b2fe22891e69d98683917759ee458f745ca322d12c1)
(br 96
(k 6 15 0xeb2d5234545a90d4ca2ef70f741cbf1d683ad4c322cf2188721213dd075a9e4ba3dd073ac8b30ce29331436942a712e93a0e7391622d176b96e22e4f28c8b0e29ec9dd689)
(br 81
(k 8 17 0x1114851909aa4e62c44623dcb5123758fe629c67396b11908311ce9b98a3f9c7112c951455332328ab8c86bdcc5289f44550f47d0d28845a66e3889ce909217b9b44dcf738e2a1885ac54c328822dd65fa1e9ba6673a4c3e91699b8e22790ef3cceb39cf73e92b1ecf21eaef23c833dce3458ef3cceb8aac41ceb11ce99a1e5f9c7113e871c45168911918a1a23286a2a5a98a51a891215eef3ace34b4e73d56299)
(k 8 18 0x86a468bbdc3e8e24cac4718b1388ca46c8458a426d24e24ca16b986719e499962449420d72dea283a4ce319c893e92d8b847d26791fd2745d864c8b138d1641c86a3e714c4b110d38a6517285ee970778feb13891a11f759ae7b9e6791946d0f287879719ee3fa34de38c455214cd1971cad232cc4553548519719ac798f799aac2bb079095f4cd199793348deeeb10e7b3e80ac3f14e1e1c4f7484b12852383b8c86a328790ef31ee6ba7e1ee95c555d838f6eb4587bac6959aeab10747c36a0d6247dee59bac58a6af38b84f21c6526c545317b90e0d6eb232e33cd626d4cabc174720fa59189d61f4a20a2759f6223dc9090eaf39d111ee838f695936759c6a5389230c338b3c8cb8c7b9ce7f24c7ba4e6b8ff211d7113c897b8ca721cf735c7f5081aee2968fe712a33128532b5))))
(br 119
(br 100
(k 6 12 0x1c4a73144394e22c7b464fa36ac5e61428b45c995589329c9928566af166465115b8b38b9564c92345c58c45194594f46448d431fe368ca2c91a333313659c5c9957bacc3)
(br 107
(k 7 12 0x46c930994994e3d9563dd16eb16e8b93255966af11a4cbcc2bc8d7984ba9c79235667bb04a79ee508fe3acf350d0f498a13dc7f21e934589323679a24a153855c7d2d2bce743c932853224e66a314e2849929c7f24d46c3)
(br 135
(k 8 19 0x14e43a2e999ce29d1723c9757ac469966a11e659a3f5130471916544c122de69aa665b84b7065fa7b5b919573ced67b95d4452d2e260cf4f78d8e33ce9695d3c29e9fa8d572c4bf4f53352de6958af51d513dd4b306462c5514cc91a3699a8cc1738998daa35bcc44ceb6b58f32dd1615e8f9ceb1445464b9823ccb74ce975915e2675b51a96b597f2704ca4c43a9d33698b15996f3b2763c9422852b4b5462847928d82c3)
(br 121
(k 7 17 0x978b11e64690a3e9bb4d574fc3c8e7518e73314e50962908f2999312c4a4a6aa1485471b45d271629ea4243a2e1c71b4cca72669351a2c5894226486a773322ca169a2e972368ca3e918bca7a5990e990aaa122d4e39d0d4ed1f448b362b048ca6626498a3443a854e22c9729c3d9165390e4b9b44ac9923d211e6467d1756222c876285f9c439cfa53932b148526af)
(k 8 17 0x12f8a90ea5a3288a2e22b2152e469da3ed310e7396e29d86c12664b64673a3ea320e9190721d6b8aa4e8babca5a2a4b92f338b754d2347d2f4ecb8a3f452929d9ce91aa331ae8699ef3b2468ca874525f1524731b59495952f55ca19364ba6262c44a5abea1c6d19a78b739e66284af47c8f95ed32fc9b2ae2e25e5fa4243b4c33a8cc1618c314298a225894990b4c58a628894245642af1215ba5ea5a2a5756d4c622a32ccac88a2a57a4629c9938e3e48d3330e2e53cf522f454ee5612b4dda629d5f110af758a1699871716e285a661c34b339)))))
(br 89
(br 88
(k 5 11 0x1b56e53bad0f3cc4e6668baba539321067d26546e733c45d1f95a721b4712661ed30e7388fabb)
(br 103
(k 6 14 0x21b0f3cd394290ea52ac8f1e673a4c45d273590e9ca6424d394465e46d0e3c93690abc10e8ba949987b4c4850a458f5439214991e45d36bb)
(br 105
(k 6 10 0x47c7b48c8725e55c6d1720c5ba668bc2cbb14e438a72653397a2e09d965353054f3d5648bcbd6f0f)
(br 113
(k 6 9 0x25691a4e49d2f79976af13329e229f84bbce16e72665a9465d8992354e1e487272935788730c339e6a9a4d2f0f256b7)
(k 8 20 0x11f2bc24d2b18a49a2cc15b84ba7a458fe932d5ae03ea4c7fa796a999432f2651757895c844696e60cf460d649953853add1f26546eb0979bcb54cca749d1775aed23142909215b97625a3c942970fe8b0eb4b8fe45a4c49aedaf0b08da5cbb176c148c60c9d1722d4e9f84c94a5091aa71e47722d3f0794b916936b91718248d2722e42519329790ea722e4590ebb0b529e5e909ae45a469357bcc0ce93264b557942574b54b9372d51f4f4acc354e4de2e4bd174cc791fc2656a22d770b176936b8a32956e3ccb561c3c3ea2e4c94e3ac79a5d2714e4c8db0f6090a12f75a1e9310ea75a813d1a4c90ea725699a4687a4d5e10e4792e1ec8742932a7518871c41f50e970fa9326c6094e49936a8a3576e7)))))
(br 139
(k 8 18 0x759dc8884d9c4a707b26e9eb123f21444428f24b8fea12dceed305ba6eb175a4e34c6291a538831fca73ce4297932eb3dccf3babc69986739569c9d693ad47993214e97bace723caf0e64b8fe5591e93afcb730ceec10af3bb5c2e23cd074dcd3908c21847d58982739ae77b3aec29e35a9da686a3295a6e6b9870f1623c8bb2de169ca1e8894b2fd2d5254321487a8511698a72bde64b5111e4af285ae1ac29cd73ce6e839eb2115e6994e55a6e838af2de56b1758a794e2ad433d17f0d29250d0c509eaa4cadee8b)
(br 144
(k 8 15 0x48cd320e4add685a462ecaf799f43cd466791a578f348ca5235766088d2eda6a711e5b9ae7999e69b0c8594261a464acbb4e5a6b5176679a6589ae57551524f34ecd7998a88bb42d3f4294631304b1538853085ba5c30a8cb13e88d215861e4d73265a6d1d61070746d3b3ac8da7686a2a43506f749e8e2369191e698fb0727693927859073d53d91bdc61b8d7621a7aa7af79c85a69e7abdd0720eeb30ce32fe562ecab284eb30d924ad3d30c3dd4a508a72fe1a95c2c0c2a52acaf2867a9fc6c1854a2bd43071d7376b93d4352b0f74fc934cd9e6ba57373d5e68b)
(br 134
(br 69
(k 7 13 0xbf42c87b3caf0bf8594657b5c5fab2508d325d2b58c1c57a8e9585d90f699c4512dea22bcbb5890f2bc9b2dd472772b98942f729e5d8a72ee1e14af721c9329c29ca569976b16798633d5e958a3304af6bbcc12657d44a14c5470af4fca1a3cacb77b90749d62eb)
(k 8 19 0x4acf348d073ac57936498b14c485444d7518771f52f4f01b4832bcfaa324c9b25e9ec12845d8da3dce7519ae1f58253dd6679565098425c9b3bb4c3e87bd3d0a4994aae842aa2aea349b28c931ee49984a5988d32bceb88834d126d29562146558fee71ee83b4d272bceb50875974759f4595492e8f66d1ee97a8582a71594c52d49c36b9d4628c7f6b87b9c5312c4a10daa37599e0b179a464e5d66d214a1578eb48c6d60a640e33b445760e2bb4acd72861610653a5649982f72846b1e4af758bb4e50f41da62fd0791ad435de635d2b87a0e34dee52dd64cccc6996e50982519e6838c1879d6c3))
(k 6 15 0x1869dc3cb70498daa32d5864494e579762fe16d7126a78de57a16f33ac75963071363089dacb852775da88ab2dd0f42ee21465ba16759f543589ea22a8da1f5d165425c54d48d5d989514c692f7)))))))
(br 139
(br 140
(br 88
(k 7 13 0x6d969e69c8f24cacca72ac99a7a8b08920c999c89747cb720e8e47e5647de687b4c13d586428697455344f21bd0d49cd1515213e8b2a863ece4c4aca68a3f4529d21368919b53d4cabc348a23087116647a3e814e4aa51539184d30c29ca95213e88147d122048951539484dabb)
(k 8 17 0x19e8796e45a5a8134c7918b113046995e25693d1d39445763055b25ce72bd8a3bc77d2e3e870bb2bcd3888bb47d82bf19e9f88196a9262a7234c69a7e57ce4c54b6224b48fd356960cbc579365993e52902444c1628b52bd9f13176053a149f188f371266adaaea59d669a7749888b2e6549116b491352e5a9fdc469a7e759aea4c44b89e502444796644c91a5dd25833d08d538f350d0f21d074bcaf44cbf1d6879e73d5d8a72648d26d9ed129a14d4b49f5dd1c1a63cdf6c2a4ccc3cc6134e9a5f6931f33f1a34cb708b75982579a6a715e698af6bb3c5a65a5798269a92bb9e82be7a4fdc447dd667aae739a74d5258b21))
(br 136
(br 88
(k 7 17 0x5392e13cafa47394552d1069757bac8aa7a0da9122c9775aac4e46d4bacc4f523579670315e1e566e72fccf43c73a0689827c7bb195e494ec8f75aec4ad397783b97e43a44a522cb7286261233d4351f1672b759394ce1ed3)
(k 8 20 0x12eeb1d6af2dcd72fce71224b97ed309b39e7aa3a662365798293acdae61843e7a99ceda62f32113e459474e55527cd79086bbc8b525caf3048b59cf5d6a726ea19a299ac27a97e27e2696a1e5553b20669d2434e3ea3ce52d0aa36cd49a24e61a6e8dcbcbf35d0334c6b94b1314bb19a65f95f394b4a5a2eca05d4895622d4a538a5598a740b5c234b5214a52491e2ccd752676eb34c87b9e7abb26693a1e4b8b38da0629626294528f64b91e4f9233d44d764d89127a8b25ca726d5e27b3b2fc9b1231369b3c7584588b5594ed722653bacd35d89797ebb44c9b1e4d3678b19825faec5d97ed38fa24256b32ac9097ebb6b93629e9d9133d818c37793b2fda647d4f1ae3c912539773d0d729e7a34e3e5dc842ec8934e3e95a7b2f75c544ae9e2bcab27c27e7b036b99e2bc91779864eda640cb32ecc333c9b34e26c5))
(br 156
(br 104
(k 6 13 0x14e58bac234589dc854ed0333ec6878b196aec8a94e25c9923ca758a7a67a1e5f84dac4a777abcb70837591f4f54344d232c5762ec997996ef7)
(br 144
(k 7 14 0x44c8fa7a4f576c90f25d8c2508a733cf72ee7a690f2bc8f7244a725c7b9a64ba771f284c21a4c94ee2b7d17923e4da7715349933509b2cd4ba7861284b997681b16260c3732fd4f29ac58f8a716ef71ee3ad4eaf33ca5c7cbb09f6299e5dc0ce79edc40cf9a869923735569aaf4ed0326aa6a862634c912ec20679579ce5d923719e93d5553b8fa6eb1)
(br 80
(k 6 12 0x39cef10e4ce5e34e7aa70439dcef579223bd0d21d2e4593ec50c9a5a5e9ec5421aeb43cf340ce757966174a52dc876990d4d52eb10eb1ce91a869b21d5e2450d5596e11a2ca8723294872dda6f7)
(k 8 16 0x819675d26681a5b715945d92e6d4d4538da1dd135d8bb2ac6d679167b89f1bc45994872145d1b45594e4db25121926f27c8991e4d93e45a647b176619a6871e58a26ac4e444df428190b618a89b2acaeac2b8a3e9685942a076b2e2d0a92aeac3470eba48b25d48c328ba9690ac99ea4412377aaccf43ce7578559363d916af7984f94e1e5364c91eaf13e9712b4dd3d1bd5e8b294968fa1647f23c7d57addd60af23e269ba3eeb2fccf296061649695e6f23e3ecd53b15e4da07230fa48974b7295a60d33c8ee975987ba3e6d2868f9548f26ea19ce1bd3b8f87733ce740d3747cda27d0323cba9107748912419664391e4ad167d11f2a8b2309663ea9576b1))))
(br 144
(br 164
(k 6 12 0x324539928f9ee6999e5dad33d1ae69976b193eaab14408f24681cabcc13dc488f2eb4dcd7bcdf515)
(br 138
(k 6 15 0x13709ada66eaba0ea1ab6be957d0a3e53d3bc8d7414335aeaae9fde43dd926e535c087bbad4355d27d08d755ef235ed33d1aea7a6a488a19ee9fd3d2735d5e4dd3d8193dab8eb49efb61)
(br 190
(k 6 13 0x429a6458d2609023cd55715a56108b5d88b48b0e3c96a4ba7e47d3b699ee50984aaa6ea19ae34e3e2141ca44a55d88b072af34d9e47c97859434fdef79)
(br 166
(k 8 16 0x16b23f4720453b24ab8ab9ce5fb0475abd4e47d3f55cbf39e1624eaf4ece747dee23eb52bd9e14257a44f36991b304b334d1f35cb49924f9ef3b48cab9ae489a6af39d773d0e747d2d5d85dcf56a276a3c7da629ce71ecab22d2239c391a4c95098457a865d93b2ed5733caf39e7a2ed3350cc38f85dabcc333e262acc3778ab294a13bcaf699662ee462ecd730d3ec50eb4baae1e68f9547d5789747c8fa5a3b95e833cda65d8e74b522b1)
(br 154
(k 7 11 0x39cf547c2d2c12bcd3538f3244c935e164fcd32bcd76791b47cd3304af0afcba45773d1a629f471d6f327cd75389753e1626caf6789f23c8b304344d2b89168d27a91295777909f4b9223ac9ea8667a3e5097f035788727a8323e9da45a61a68dd9ca51228d9248b4ed76b1)
(br 208
(k 6 12 0x226aa9557accca1aae7acbc73a3e7aaf3371479ba167bda423c9f2cc7957a0628f5d52d558f8af304912ec5399e7b97648dc5ea2ecaf1165bdc626304bb22caf6bcf527)
(br 170
(k 8 16 0x1634fd435dc99cbc99dc42074f56e7a47e6e8994b4bd4f44d37b38f742cb8b142eac54229f714dcb145a4f6b1a67399e5d8d32ed27b59ae8127a9f8bb33cd2409ee5895b4dd3f47cf73bc9f759ae214b516a7989981575a95ad6f2e6b5da4819a677cb537a7a4f471164f9621cec53cc75a26b149d5e53875abcab29d277b8f74f5435c48b5db2433d03206bb9e98b2312eaba3e608b148c7f29e97bdd1f33cd75788369a4eb7)
(k 8 21 0x1ee799ae214a555d766915e48976b127aab8b997669a6e91cf7720d7dc9933d4bf235d0bba7a8699a8e4cd5b2ed479d8eb0b540cc334e9ea3af69fb26998b75e4c9aeab7732ec5bd032ee2639cafbb8f750d3f7aa9f5f16e488d32ec91d49934b9edc4628c5dcae2bc87bbcc7ad1cbb1d6a5b24d717f55cc93df533b11352ee65da06738a733cf72edea9ddc67ac2d84182a72c48da7ecf0555894eaf226559e6f71ee6b9ce3055e2be76bb1e6d39e897a6eb1caaf36914fa3869d1cc99b858aaf472ecd79e8176b189d8434d4ab596e2bcb329cbb52d923bcf72d55334e8f3d296b7a7ea9c7ee32d))))))))
(k 7 20 0x10a4598a4ccb4b8a9a4ccf53545461a5a9a8852f25d9e93b59d814d62a9127a86a6a8aa8421d2f2fd1b41d3b5d99e5787790a3591e9fa9cf733c8daa699a6e95aec7bcecaf40c9fa56a5a771f0971e53f75a065799eb32de7a1ee5da6a4d2250313340ccf30d1f489323ca8a5b96b3d968ef3ac8f96ef78ab44d3)))))
(br 136
(br 104
(k 8 19 0x4dcb32b19c83519365592e10ea326c8b48c1628ace4b23394741a4c24cfaab5792725caf5382ec873f8e6468f22352f1f05890e7d1e63eaf48c8b4f846a7c21d3e91abc429624491aa787b8cbf2d42254e5593e11b5b9c68793f5f06743c9f71986870857194f7113e49aad4609f58a2c9723c3ca6c7f0fa46c7d25c65454f29309743dc64da2a3d8fe8529d5e5abbc81a2633a1e4f84d93f231670344d1b16681c3d5e4dcab17e59a27031374fc3d76cf0812248d38c7958cc1af92725e760972aa248d4fcc12d5560b1ac53eab30dde1b441aae9d916478c14992e7d28e478b1778978f93b8a9e4a3a768557a161773b27cab20d4eeb)
(br 90
(br 68
(k 6 9 0x39ca73acd333c67897245ae87c0c5599e8b1d68d8a72fc874891f958871568a9ce53a8dae87bbc21d2f6b926739a67799e81)
(k 8 18 0x11648aec2cd764893d2842ee7a8b14a538f248c352b12e25d76b349daf0b033d0a3eaed6621696a468da62bb1772b49d0248927176499363c95f2b48d3ee7216d310b0811f50e91a9c9794669aec53b9cc324c24d3949e6acf598cf4fc3c27cab39c8b42d261269d91eb31198fa5697a4e4da269f5d93b2ad4eeb08728c8f2449eb9cbf2329b9a70f5d90f20c4b942d724ebf85821ce746c932ac9f599391e51e5f896a3647a94af2769f6bcf41c4691e49a40c3449d3f4f927130d72fd139ea459f03246558c321cab4989398c499af3b21c6b922ab27d4e1169395653b5c53a4e9113b81916a8a7c35e069767bbc2ccbf35d9e49c4fa6e6bc0d2334d1b1872b7785d9a6872064fcec81b3e1e06b4b94e55b5cd32fc59a6e98b3e163bca72add715))
(br 83
(k 8 18 0xc32cc4acc64d8398da45a455628e44cad0e8d8914e5479db4c5b895a735f26e46a392b1fc7b26d1561a4e46d2743a8c34e7657c9b49d3b91abc2ce3e4597e1770d176b322daf0b0fe5d91649c9724ebb4e5660872dc7b9dcacc313b6988751cbc578fe8dc8d2709749d22ab77b8c71976236a34ad3920c435463fc2ce31069c91a57acc86966bb3188da8ce32cd2b4e471aecaf43956e71ce5ba16918b750d2346c917791638e4e23d3f4cc9e962224b1869671f1128aa6658c9c48d39a88919e91248d2758bbe7646d0b0efa89229eceee21223ec84772cd0d22c8688b77966b12ed56eb166619de147719a69d986ef1de739a64d576578a160acd0f0f0245154e65e4e53b26e468dbbc8b2cd0d20d0b26b0f69b3c6b9ce246e730d0f49d3b5d8b117658916938fc2348f1ec83225239e91624562ab7599e9f)
(br 97
(k 7 15 0x27cb325cab21c6bc2c1464d9664f9228717e4baacff154ec87a068990f4bd1f44d0b6b9de3bcb343a4c2972b49c45aad2377831a3693a76d78190387a1614252956ef69b1422dd69390e99a365b92e8797ee315689893a8e061467725d2721d134f90387aec529368791314a439230327d0f5d966cf)
(br 153
(k 8 20 0x1d66ba7cd30e735d76458af22dc662acd3f0e359d2b52ceb7397e97a463dc0d0b43447cdeb3a4e45889a4e59a3e75a7c59a4251a1b2f46c436be47a2697c2dae1ae97bad6e54d271fd832dcbb42d1f4bd7e162518a31f47b47d76b31765fa570327dce39cb7718bf6998c27c9b2fc8b245c639cd722c915d8d7858d362845b5d4b53c2447b52cd34ae3e5dbac54c6b2edaeb3c0c4f9025fa0645b8d0b20671a3e5d93e5f94648b9cc771051b5cb14586bbacbf4f96617e4b9169f2dcb3719a60fa9ea7dce256599d6e781aac14f2267b032dcab4bc5dc4d1b26289c2dae8f8b34c61e699214d50314d2751dc73b0e34588b46d664d8b327d0f17e8ca7a89923030bf81a1e8b5d88b43da6cf)
(br 69
(k 8 21 0x53e8e55c0c2329bc0d633b049ab33b21c358a325e76c581b5cb31df1b11551c7757c8c51c91b155e449ae9bc4c62a2b270b1316068d96618a8dab33b6bc3c2c5152adde87adc58afc49a4e5fa2655aec5da265f9570b29e9885fa97472564ba6eab48d1b77843abb470257a7a7ab28c98b534389acc5194aebe9f42d238792342c44a623f90e8a97633aae4ee309f2c49120cab48e068792124486a329197e93c0d0f5d9decf0872ad37157230ab4dc8725d633b77a1648d3742d9e33cbf23e1e5bb4c98a7227a06558ab4ba4e2375f1fd272cc77aad3b8a8a38ee338c64ba4e49c7725d56ef718abcad272ad1b6ba16eb)
(br 167
(k 8 19 0x9e9466f5dabee712f39c7f598eeaf43c2ecafc54894f5d68795f85a36d72fc18d665fb8c5f8e331c0c1bc59ac4c538d461cea32cc8d6090f38c7b137498f63b942b13155e3f92e4dbbc73a8e9392e6b8fe1263fc551f51d1338d277597644cef314e32ecde9f13e4798a469122fd2246ce71bc7b3155e4d85197e898df5f5d94485887a16b37191b6b97e8994726c937785b9064bb8ce720685b5c9f2fc719ce3dabc858e72fcaf27dc646d0f6baecfa8717677897a424391b2450f37b8c3ec2c979c66b97e85a36878fa43aeea238d0b0fabb4feca21689acc9127cef9e8e34fd0f35d0b44c3da269fbbc9cc0d8b7123e5b91542c4852f2bea2bb13e89315ae52d352dd1b2bd037181eca157ac5df3b0fa12f0b44c46515246068fa16899f576cf)
(k 7 14 0x1772b12e87b8cbf0933ba565f93b5d9135653149d3b718e487226759a643c9f5d8ef2049590e9f71a245787f43c3fbad6e5997e16e636997613ee32fc51bbc7734cb3558af2dd0f15e69966ef9d8ab2cd0339c7f2fc5fa1e988dad32ed0eb114348d5b90a6aa3a7e9dac217f51486561d65fcad274ee9227cbf4fc52e56ef43e631510344d7640cb34355ecf))))))))
(br 140
(br 115
(k 8 21 0x166eb3bd4721a959def32432333c59576449034849f628bb1e4af5899e7d12b4e52d41d1b9d94f0c2449030d24291acd769f96b53d2313b2c63e9ba5ea1a5a4c55b536369f89dc7dd691c3429e9cc8545524b79da5e96a7e87a46b35192377859a36368fb212c55e21e77a562ec7f43a048960881224c12c53ea70b32a298c349f40c36ac54608736ac55e2cc9f4ac9340d2360a6448c47c6f23d4660976f333c9da8e91a7e421465799290cec90d1d232fe06262a333cc54f43e94e9cc84519764cac493a72a4a429fcbc33d3990a7f23598a72c48da8c538f343dc681966c177a5733)
(br 145
(k 8 21 0x5596a5995e62a3e61a265fa0e485514de066788aabdc69f34c2bcab778af27dc62bc8315ecf8193b2bd2140da747099ac260c0d31368c134cb128d1f40d0228e6797f514bca1a8e5fa9697d6531868bf3bce333da213b8ad64caafb5119e93d353d90bcc49d1354caf2fccf41da249cd32fccf41e4247cbf2bd073ae1a15eb128c9ea4ebf81aec2ecf334cb338caf8f96e5fa062c54d38ca5c7d3177cac5fa56578578ff1f49dd62fe06838af77b2428d032ed62c0ac229c9940c81ccd313685894e20dc681abccf2ecb5688ab9a2bea7658d364339)
(br 151
(br 104
(k 7 16 0xbb30c9913e4295957a6622aaf33e2610e89a7d76539472ed4933e36938af4b61ee31495d96213b21d3e53aecab8f2974cd1b8fa4e4ee1e13643a3649aed9ef31762edc66192f0713352c8545527519156092e64bbc5da961fc934e52d1e4992c52e6089ec548f127392144ad269710abb579de93849aee0eeb)
(br 134
(k 6 13 0x40cb549564c54e44b48152559c6832ab530de677d662aa698b2129e53eca224c5a6a5ac114f4cde6839deb11a66194f30de6a39df31)
(k 8 19 0xe326661c3d1f12e58bcc49a3ed71926b8eb4fcfc60861c974554ba8a05e63053e5468e25d6255d3b9884ba96a7bcc519d6d727ee20f522dc4512e24cac5319c879a8e6bd44c14b5314e4da64bbc2dcc35ad4fa89622d4e343ca75345797e53a2687aed3e25d4f2c4a7c55de2a2a6afab6a0571988ef144a7ac4b8cc4b59ccac4f565314f234d073bc519a6839c624ce31fcc575867acd075d9ea81a8859a66f334ce341d470fea3bbd83490d349de67199e57a0e4f83ad2e4fa969cc7caba7315314455e683a72cf38c839aebb6188dbbcaf49d0717649baed60a77999e839734f96677d642ec852bea2a5dc4b8992ada76accb41f551c696662d253999877d444ecd375d6571159759df4da78679c65da0e578acbcd0735cbbbaa5b5111f51ea213ef33beb29cc556b21)))
(br 104
(k 7 14 0xa34090ebb24c4bac49d91e4f87b21c9324e99a7a43a04a3a645da34b18fa9c28cb546d3325c9f24d3b29dc6ef04fc7d761465da36852354e58afc25cbf2349f5d851ced4e13ebb58c3c4f8814d92627ca75a932cf)
(br 144
(k 7 17 0x18727d3330c8b1842b299dd4c90af27ca553df4bb176d38faae9bd4449c9f22cef2bd4e49e66b10d34ccc32b2b58f845d664f152b2204bb1df33176c3be916545495661a1637d9c83bcbf49d1faca73155ad1c4cd474c4b18f93322e6e939af530654c34ccd3a8b02b3aa71f4de76a486ba6289dc68eaba4f3d0214a52354f914349f1a69ead45aa7b398fa2629ce3958af1e53d14e679864e14657a9d634d)
(k 8 16 0x18242bbc25cb18799e6b88fa9f3111b5456a69a9e58ceca3a773377a04a782c6669ba3f4729f3b4c4c915f39779b455e3e6b8565672c676a3aaf1f23e89ce49d893a3ab33314657cc5df711335896a608b2ce4b52773d5649da8f33b882fd6333273ad14799dc4c13694528f1f19e589764dccd274dd030317e35d1f0ba6493f3b17e98d1cda51d4d4c6e23bc99b5c30d33519a658c7d032b14ba38b5a6652ac54752e7608b58aa2a3a973b4ae9a5c4511339da6ea3a9ab19c93b51d510c353e1ea39de5799e5f9634d988790f2b10baa06a258cdd31acc349da8e2d58949d595f53b2b34d2b25fa7b4711a4ca4d8218a3cced3d5f49d98a4cd1f57e7b7113b8fa4e998c53cd64545152ed46436b29ed1c8da4e95d350349))))))
(br 156
(br 115
(k 7 13 0x13f1673513359cac9a8a32d646a5a569dbbc9593d4ad3b33e4626ea4a7695cccb54f643030bf53c9daecb350d4b8fa5a938628f72c69e539131f49dd616244d1cc5546063acaf29e98a76a8aed352d6570d)
(br 145
(k 8 23 0x574bf48942b09865ac4c63d594b662508af34d62a5a7612250a9a3d98aaf2dcd328f3b33cc32d626ef4dc30d3b4f54b1326196b1377c7c579de9792f4dcb74f97e5d96a618aed34a717650ac2779a73b0af69a64b530e1f2b262ac9625da5633cc389acc5f8e313b3c8e32fcef1b532b14f55e29a9d8f655abd6e67858a5abb1325891e519de5b8f6af2d61ed113b8fa869585d99f672dd2789cd415e8f9b458af29ba7a597782ed1f58aa36b30cb558656599422d661e4533226a1de4abd866a3bd57226e32bef7156eb2868fceda3150579a6ab8f79d9435d0f2d133d622acf333d35bc8ae9874d33d7962961287594ee2a9ec844dd474cc68c7d5e3144993d4ad624858aaf1325ab4cb3778d32ee1e2b3373d52b1a31f4ccb55f94759d2b55cbb43cbf618bf93a7624ea3a433d1335d95e5ac7d9f03)
(br 154
(k 8 14 0x19f134543bca78fa1a0f599c4d1f435125253f5648f9de59cd751e2675e04d0ab3618aa4453d639792b4ed4b4be1e4ad4929e59c7d3b8a88a99f0347d3321e9dcae1aacd444fc998f84cc7dd630cb32ecbf33cb71c667abe263bd2b38c992be1e38c4cbbc9794ea5bae2ad10a34ed4b4be1e47caf0b57793e57b8e26868512ac44f02b09a49907f2ab262aa112721d793ea6634c8f96eeb3be1a38cb72cceb244bf2eccf0fa999164cb4e262bcb32664cb4d2f25a89a4e97b8c97a26cf8785dc0cb30ab5796667bbc3091f2a932d323e9796eeb8aac48f88f9c65d99e61bc94e4fcd34eccf1337799e97a3f03588ef1dea9a9e67c4d3f4ed2f47e2b21)
(br 157
(k 7 19 0xa795e4f9a2f71eeac9665891268c7d334c54b1ee5b966618b333cb735cc38f9a72f3bd27068ac4f78fa963d52b34e5f0f21b2d40c3bcd18fa56284b32c4ef15ed14c4d397c4c5f5594365e28e97c363e9985661b2f98a92324f73ad6568c541de999c69fdc52f534b73093349d1f1a677a072f5898a10d4c65f595262b21)
(br 166
(k 7 16 0x2bca14bc578af2d6562cd0d4cc2c4cf5797e5bb4451bbcd397c4c779a297a1b271de7b9a69fa962a24cc97589512c5a2acbce1b1f524689a72d0f35898a3455d2c626a4c843be3ea9a4e9f93f4acf54b65f0f)
(br 163
(k 7 19 0xd33bcb515e75976d112f285512c60638ceb56cf36885a987034fa971f3dc8b0f389c9c689e7311a3330d14fe3e93a6640cd397c3c509a20daa596ac2ac299bbd3f525e7151511d65dac4a12a29f9d64bab2d18fa66284679e67bb44ab9dea4cc65f0d22a10334efa611a2539a6b120699a3ea4c55e69ec844dd4f81a4ea4a1b2d)
(k 8 21 0x11319e99c550f5250322a868af47d035895d29f0d50895a3f1555461aaf0d16a5755e5bc4d0f688689a77347e623acb14c5279090334489a488f9b4d11638fc0d0fa8cbc2ed4f89a9281a1e1eaa355ccf1a259abc679aebb34d2d26696a7a16b6352462abc58efb5134d4b2972d8fc0cf71ea6b8bb34e26346630f1ee699de0d75d92e50986ad96e69d3d4b8f8a7a971f81a9296c34a794f819eb2197dc4909ea40d0f455374349f95e86a0696ac55122a87a1b313d49ba624f4b15f5518f8aba625acf57d2c62686b4481a6253ce33ad314ce2a7ac865f591ea93a928aa1e81e243464e29351564b12d45a8cf2ecbf57b44265335895d4cee25a8b12ecb333c7197e67abcabadda3139784dea2bc8eb33cb74ad1f1925bb5258c4da250cbe2b65)))))))
(br 152
(br 138
(br 133
(k 6 14 0x1a2f735cb343ca3aa6b1a7e958bb24535679354adae35d6e1ee5acae1e998f733ce32dda33b08b204b79092287a7e35e6a86a84baa8eb596e21d4728d2b2fe6a3dd3f51d9157eb349)
(br 154
(k 8 19 0x11b4acf335ceb075a7cab33ee6264b59e90f2edc63cd5b35c51baccfa78c8b3251d7575625519597e2655168c7c2fde64f91a4d9325585f936f32accf35d764ad1b35d6a75d5c084aa564d1624c12c8d2234a2304eb2ac8d3896a194ab27c95ad48d4c89929cdaaf1518f99e4f52b3461e27c971b48d2bcb56ba9e43eb33b12b344b5439472ec2a8daf335d463ccd75fd240c2909f54e4d91e2a9565b8fe4b93e14e555786088459265466b89f1f4d75aa8444dae8da922fc9b22c3ba568d916a735c459329333caf7991f12653abccf778909471f46d3749d134bdd650a44369225f9768786d6999eb1)
(k 8 19 0x2ae57bbccf2fca7bdc62502b5afb1f52499a3ea4d6490a6695a925261a4ad1f5269e7bd1c868759637d43da25989b9aeafa9eccaf2b4c34b31e67bcacd12be5e56952d3f79c8469d1ee60f32dcf74fcacbeab6ef52c2fce32f291a8aeaa7a9721145be96e5d656d151e3e1dea7a439154479a1e5bda57951eae21e61a277310d53de6899d7573bc3ae4277c7eb32f12b63d3735c5996e9b9a30fae89fa9f9127e87d46fa5f50db68d154e7a0bb2bcd32dcab7ba272b5fd6335d0fb486b98675c8489c350fac8b5d74a7a1ea8ac699df4bea66b5db53d12653efab5a8e87da42cc9b9f94e23ea3a9cc322d339094729c9b53e1b5952495a92a39ee4ac9b86e25e73b)))
(br 164
(k 7 12 0x10b16e9ac6c535358da5aa3a1a4fad23901cc2efa96aba8dc845d5552469a2cccf35e164f86b99f0b4bd713ce1a15585d6642c517585a76a3a1a204b52fcd12340e5a26b91628a450d266fa2ccd322d4b1de45aab1b4366b51)
(br 133
(k 8 17 0x5f942f74fd3b53c97a4e8f8fe6b99e2dcd733d8629cd333ed633cc535d3d5d54d37250a773554458aa359a784acf353b9cd326cc3142d72dccf9984b6e295a4eaaa7e5373235ed33d25699a9ebad45595a849d3d2b13ba7b5cb72fd3f25acf49d172119e7383064291a6693b9c9a93693b3d7612790a9c8b33de65653b4bc55559305518f942499cf358794f4cd271ce9daa3350934094a50c85ae29cb730cbb49d333cca7a66d717658b9e56b313b6b849a7699abe93a5ed733ce72dee61432148ccf0b1dd54b90a7ee749e9e2ed2f22cb330cb733d3622cb8ab258aa32d14f26d535d96a93962e75f92d53d3b39e570d09f95628d76242bb21cc179a571f38c43a7e96c9cb15385da368793258a7f1f5f8b129c7f26421cb15dcb458cedee2ac2ad0f96a3ebb2659e38d3749d0f47cab33d6ed1)
(br 134
(k 8 19 0x10f1ce96d1d7615f2344d2d678579326894e4da9ef30e7264ab9b9aea78ef8d9365b9a72f4b5ef794ec15b9da9624e9aac94af314e2de9e4c9a32f7b87d2bc9967849184bb24473cb68eb107b99e759a69fa9c8b49cadc8c91d1cc33b8a399f235c52fa794730d713cd364bd3b5bd231ef4795b1455ca1a6a8e87a9617eaf5cd4b55e4696a77330ef33cbf919239691b51d2b1de75a572339e9a6e5476647b9ae73d3522122ab97f23ac88751c3ea56b12866b51)
(br 137
(k 8 18 0x2cd2b2ecd122cf726a50e24598b368986678a3b44b32bd762baef2a6aeb44a696ea3cad219189facc5ba4eef19e8796e9db465e3aca3a4ee315e6996ecf0d135e3e34e7657aee6b3d0af33cbba9a8e2bcc32fd0f2dccf10f7bace5b9c6a39e667bbcb319e9ec86460bb21d5e5f96e67b44abbbe5e1c6458d135d76af1c6599a2a38eb4f8688da5a9869f2cca534cd75dc7c71a866b790f720471a4e3f97e5d99e7ba7cb32569e9e69aa768bae849a44b31b53228ceb22d2d24c4f9267d0da9968ac415e3690261bcc4fa4f2f778c31eea3c8d2f958c3598bcd754730ccf90b1533)
(br 144
(k 7 16 0x554d127aa8b334d03bcf3ab9cf5552ea22c551b4aeabc8af68579b897b5bd516669b2f32aa6a5aa8ad33b0f39e955294f3a88f74bcef39e9a5d4779cf4dccaf3230cf39d2214e68c7c6195ee333de617e57916f333ce75d9af35)
(br 145
(k 7 13 0x2bcc32fccf2dc24eaf79bbcb32ba29d1f31546a589f2dd4b7b9624b4b75fa764ecb32bc991ee4ecc35da8cb16886095e489a639d773d1ce69cbc77afc8f976a319e9dac66a2bd4b29cbf34cbba96ef2dc4eeba68bdc5db9e570f)
(k 8 20 0xa7aae7395f1b2b71f1627390e5fa9ea59ef2b2a29e962d1162679767b91f68d4c35cf395aa67585799e5da1ee30af55d532dccf8dbdcf315eeb6892b4f92b7395d52c5196ae777a4e176a5cac95a7a598b32ddc6a5bbc7b9d6779c66796b33d5e5bb463f2f0af30da269a9b5909f39e56779164fc9b9666796e61cbcef68847d3379a1e5b8cf4ccf76bbbd3f21e3dccf3bde65bb46373b0f377a7e69d1c5d9a2579ce698eb38cbb17657b3cb115e15ef37199e58bbc2ddc66797658b463643ceb27ce34ece753c4ee1e739d6bb1ce75ac5479585ad76f327a58cec589a72b0ab2ccd733cb14c92b256b3539764f579544912ed6a61857aab3d28c992c5a23ccb52bd7f1b8f93d51d632c54b1cf2b5ac2bca139e7a58c6e4f35))))))))
(br 164
(br 144
(k 7 16 0x81102459823c914d115d345d61029132676204e341deb511470723cbcdd67ade43e9163ca1641d86a79a21249328c55304d11a2851e48d07190b0740ceb2075f97891346162143ba44f5344e3798e6f21c6488fa99c2d8a286bcad69996b0b8ad653d1ce839332e74f859a24bc8b434959766b94248c2d8a06be1561af8b52dc8d346d30b39e7b4d)
(k 8 19 0x77c6c266838f329cd739e9f2f2fea250c7d27061ced3551ce78d875976b385cf49ba9619e9fa9cf72fd4708b47aecc92ccb726e64a7ea597e7199e5bc7d2b859471ee6197e5796ea3d9c9bc7cb38d895c7c8f9de9797e93a0ea58bf38caf41d76679672cd1f9ec6c3cce393a0e5b97e67c2e6ad126a2ccf78591b41c75c2c47cb720e17595343ae3685a4f3568cb4207024d495a3e5fbcea2509ee17ef738cb733c83879264817192b51dde5f99f3568c549398626d8a8a91b4cd4d4b53518a8aa4702594c522c91b88af28d1530d430d))
(br 144
(br 166
(br 88
(k 7 13 0x4b422ca77ba5c9d87d1563e3bd42969ce3ca8c5750752d339588b2cc774191f79b4c22caa53889a368f954faaf1162fd3327d0739caf3eaec4fa0e96a3e739073ad272ab1f4ecaf39cfa911763f9de5b8f25195ed1)
(k 8 18 0x3ad3512667c4d2750c97a56719667796e9a8f775a4e4ccf789c7ce714f97a76a18cf2be2644ca794293cac53f2268c7e16838b327dce33cef0b72fcef53cd1327231f25e64c1ce730e346b97647ce32eccf276d789a0e08b2eca1899aeb549cc3296a74cde61ae9f96b5a4b74fe2693955a7d5c35e9eaf97f730d753d031f24e7ba8ea796353d538fcee162bc50dcc8dace93cee463bd0727dce276cca3e579a439325a33d3228da1aaa8a125e95a7f3b1eea3a5e6bcb440c7ccf2ce161ee9fdcc7bd5cc8cb53b9190d2bca13bc9127dcec51927788fc2dae0ae93f35c8c7d2d39dd64fd5739d238690b2e66894e42ce74fe5691c35851ce85aaf3d1de73ad691a5f4356d615a4c99d839d5783a7655e1b854b6b351))
(br 154
(br 88
(k 7 17 0x34c9740caf22d072f6439062e8579068739d0b4eccfa7d1c38902378e741cbf3acfa2bcb738cbf4599e53a7c206a1a3e73d74621c845a3e3794eaf23e57a06d32fc40da6cf39caa33d3b21c6a185032e8d342ce72fc39d278397eab1a655cecfa9120683a668fa3647d077594e7397e9eb24244a599916116ab21d3b3eaec4f9922e9762bca32ecfad1)
(br 138
(k 8 16 0xcf1b4b51aeab92e8595679a767d24ea7a768d1aea1089a16a32ecaf33c6d2d5222f291468f30d79ea6f0355c75abd1f10e843be8e7987d6b88d1b5766919dbaafac2957107aecf70224e97a0f5d2eb4fc88d749cb7286c22e667a7aa7c7d3741ea21470349d5719f3b16a6999e5da0e59b484f94e5d99e50dd569cca042ceef4fd5725e5fb5d3ba18d7a78d78395353d5f8fd642dd3b2add65f94224d0b6b94e2fde6c9)
(br 168
(k 7 15 0x1334f479ac6bbc7d474dcbb33c67976d723e9bcec38cbba78d739e7a5dc2fd876353e3e53e6f0329e9f8eb58d3b19ea3a774f3463f0b0a5abf7151e9e13e5ddc5d640ceb2974f6bc1c8f9762671f81a162ee0ec9035eba5290273aee6e6199e5c4c935e0e859ad0d19696b9d4de3e41deb59)
(br 188
(k 7 16 0x20685a7f6341c8399e81bd434d554dd9e41dc68597713176539c68590b67d3c245ea246066b8972447929481a2cc229c8d3d4d72690b41d1315551d0b3e90341caa2e8da9113e8399e4b95e73a34a9a9452bd473a10bb38942176a3c4cf523f632d4859165dd3cc23d4a129f851229fd567b710e7419137989329dae234a55d9a48594e468f21a6c1aecf312ecf29d0b38c7359)
(k 8 20 0xa3ea48d9a689913236f540877344f54891622cf3551d6b194750e26555437adc4d4dd5691de8fa0e16725d2728e8da6f3b44d6acf47c8fa6e77a4e83a464fa9f0e20591166a1a0ea3943690692bd27c09a92ef236120e9fa3f710cfb4b22b8d56d66442aa6bea72229d0716a2ab3f0281067a4679a0702ba840e04af6b8bb35d55dce846a5766911f41f537126e759de939ce839ae5094f69ae879a9633cabaae048f9ce9fa0f713522aa81c0d866620c912ed23045aaccc8f94f871336b9764bad732102d755435d47baaaa1c6874ecd3810e738e069fa0e53a1657d4b557537119e4891a57ccf21eea2c661c0d815bcbb5d6e399a78a108b329426123e7911f329429164969604c968cf559)))))
(br 158
(k 8 15 0x46d0349c9b92e7b9ce6b8c3344e7648f719e7aa2cef40c7b96ad1a3a4ef30e7a7a266187ba9ca16b96e29d9e1ef5f2fd3f53c5ba9e40b3d1653d5744cd71765bb3d661cf4f3ac52922b8b5d478191f3dccf2dda293c2c599424f99e79a063d50339c818e74210a73aec819a2af304b51e4a5284d22ec81d7cf3206739eacf408ef41cf339d932321679a066b8b52475d1ce5b8cf3bd4353e475160448e0653d85022477521653d84d229e4fa56e751d6251cf747d7305dad4b181b9cc796e7394f5868f0bb88ef27c79a1693a2c6b9ce4f9dea730c57b459235d671765396e7bb9d4f0d738cd3a798667c2ed33b)
(br 157
(br 138
(k 7 17 0x1a953c17d33cd122dee40daeaba4e91d0d4fdc88fbcd2340d4f64e448fa8648cb59b88fa1a9ba04b13228fa6ec9bed4432264abf950c922d917ba9e5bd754725ea8b5d27959039ba27690899aeb9c3533b3ab621691c369e718cf30d2735e863cceb29e3f59)
(k 8 22 0x6e52323e89e452b1de7b86bb0681afeab96ab1e74d16166ea1a564dcd750cc96454f52e3e85d442af4f3bf0ab595f50eea4bca79514ce1b734aca89eacea8f4344d5baedc4c896264ae29ba1b2d1de7a8cf4b56335d8d60e6e95ab689a1621695a6f95616a3691ce33e4689a16b8d84434d158b0a42d33b090bb496a4cc4d87299c34b123e9ba678d33a9fa677121699b2569a8df489a168f94e154c2a14a79f4d11e61a19e52a9c7d3443e9a30338c3461b0b1de67c4d333d468a667ac7d620d79b98667a8673c0c5da067ba170d47cf5a8845a47431167bad73747ca70852949b539870d5858b59))
(br 145
(k 8 18 0x166a1a8ef544c5755667a66c52e6a9b02c8a86a7c547a8f544f422ecd24de0779352a7a8f752c652d07d491331673d0ef244caba96739ea81de4b1aadf44fd55348f733cb71e65d99e819a433f72818a98a648a1ee4a1a7e5554b4af52b126ea591342e7ea1de6fb6114b3ceae739ea429074cd0b268bb33d0b8183ce4e538e697a669fabc79d5ce720eaa94ef520e69a9e67c0d6220663206ab33d8a0f753d473252757d0d2f52d334fc67a1a99a5ea7d5d038ad6440cb729c8139dd68395f55ccfa78819ceeb33d07be99b51cf34fc244d339e6e6797383d757d4542eccf9bc34ab9cf43acd4481a265b8d2326a2ba844d7641e06912144d0c667956c5156b1546b32d)
(br 133
(k 7 16 0x15716e679c74f544eb0e353dcf3f35ca7cccaca7f2758473a7e93a5f0706399a7e67c4c52eb23aeaa16e67ab275d569e2fa1937da5d645f9a3559f94793c7c4fcb593a261eeab96f55a78a3abf4fa8caca39925b92f47cb77593329d2b585ae5c626344b52c6aa9933f16b4720f33546b32d)
(br 121
(k 7 21 0x3535d3dcd16656975a267ad1c5568e53c9d4b5e40ee77a26689167ad75032d579a3cdc33d1b43515a3ccd3f27ea5a8e51e0651e2b6126e9fa5651deb510a72fcef2c4e33dd612d68e99a269fdc416b2b6b9624cdd62c47797f332bd037aa4f2f0af49c8b5d99e589572d6ada0737053aed5b3ad6b9bc7ca994f5125f4352d3f869c65e4b1898e325f0d44cbcc7e2b59)
(k 8 17 0x46d0349cb514e40cf746e665aaac5da0686a3e4d94e8db3c28d6322ab52ce562eccf4ccb38d8b1c7d6955c83a972d5551b40d8640ce756ca5a8f1f1a32b4dc81d54aa9de4fac6af90761a6e68cb5d650d3756d2b266a3a965893333ce381d54a3867a04a55f6a258b22bcd7441cf727d4f717a8eb0cf35d478d9ce7593351ccf81d5575454aa9551deaba0657c6cd74394b35c5896f15af91b2ecd767d4446d2bdc8813acc7ee6a251ed35d2be5ba3e7a98b6dcf5c38a5e3c4f99eb75a4c951eba2ba5da971b2a267c0cc5aadc69e555699385db8c2ac8568bac67b0c614f54095ed328e2e6c3192d12d63e1f424575bc962d1176b5a188751ccfa7877aae9f53c58b445590eab936b59bc0c1c6ab33d222698b551a67bc341f49b2d4c3819ee33dc675c56b32f))))))))
(br 138
(k 7 14 0x87afa43d2b91d1481a56be8cf38e474f24681b249ea8609bee52264d7c95a665e4f50d50d0755bac759ee41c67cdd2b55d1f97d1c58902878c35b937be8eb43c5f5768dbdcb76489596e4c99e9fbdcc33ad0338e473b1c68199e75c2c33d3b1c4721de67a1e85a0e95955624c90b1564cbad2241d3d23d9335)
(k 8 21 0x95971aaa6f2f29aa7aaa2d65b993555a65e1e681b3cf73bcc920caf2dd439dc6c5dac64ca765393b29e36276bb30d2b38c5d9c695c0e5f0f0b740e3614ebb46d5321d0f4dd574fd0333ce33acb78fa570b067cee1e858cf4de072319e5da8e648f73acef3254d8d8c3156e38386796f1f85a762ecb330ce340c7199e4cc2cef87a564ed6540c9d99e810c655a76c91ee5999e992c440e3e83a7b592574d91cb447d2ba2a767a853c6d2353c448244814ec7d60a8ea30e6bf21d771f0bb29cb38fa6e61b3cef09933e3e53a5a57a96e34ae1e29cef758176399331f5385da7e4cc7d4b4cd1b5fa56f333ceb8594729ccf38cbf43d4b46d234ae0f3524685899a973b4ac564978fa968da7667a57357984fa8cb11e5072bdd64ed594b4af7ba070d))))))))))
(br 148
(br 88
(br 122
(br 93
(k 8 17 0x10751d114651b24e7b9ce798838599e08fa7b6e0e8b26e939bd1f1235460e8fa7c1170b4652747d1ba7acc2971f46cf74de9f2b1514450b23db68d99e8390b51ca3c1d1b9a90752e5733023c83b4914593886222cdb46cfa3a822d672ded2189641f5112dc75b48a52a0fa3acf33dd129f112348ea8f0fa478d2448ea9b0ea972ccaa6652d2553509b23cb341c83b4b03632c7b14e88f20c87087a388b3587f4ae36952944a8e252a5cc24f499c1c2549d1dcb24bd3d2b4dc3a9814452a6d8bfb1d0c4ac7c4a93ab324c5c1562e95895c1c6d91259af24794358537e0c5d2aa886d9e6a1c5ee3410f346c73a374f2cc2747583de51628f4f3e8a1a3691a97350d6b38f3274af47a3ea19673d8b8839672d46e6695848cdb2de2f3d674a31f68321)
(br 81
(k 6 17 0x4ac9f33cef09f779e6679f4165353be4ea5a568b13f4c5ce719e66792e7ba369aa5677ccc6482949c453cc833e935448eaa72e3410f2508ea3094e79a56a0c8499)
(k 8 19 0xc92647316e839332710752d962cd1f678db2accf11b30b2ceb12a90a6b27a38505072db1b5fb6c99a4e1ef4b49d16cb1ce4ca3eb38083f8e6bf33de61b64cceb9a92a90c9c799d6734f8758e6a5a4245ade569d0ebb897e4c99e184792dcbf27cb3264cf9a91f2accf1e69593e9d3ad2a2dcab33cf73ad2b90a5c0e699a87170b2958f71946c9329c996d91747c7341c994f8cb38ccf2dd1632ce72fccf3cc959cd2a10e49b24b777865a8e799d71711739932db236a192a799564cbbf020cb33e2e79a6653a8295dbe421c6779648ba3e839c627d116d9de95236999c7350e336ca147e7b219384533c7927ca1274991d45f96e4f94295c846796e95a552eaf)))
(br 152
(br 82
(k 7 15 0xef4341df451e93a5aa22302a094345675192d6e21165396a3d27c7d16a85964b3ae869284551c4b52766a2228ca1677964974ada43dccf47cef574b21fc6daed2a142d32d4b328c458de5751114aee1a13a5ac3c4e96b2b2166daee6a61087a550d47d356986f1e6959374aa2d5e22297a546947d7622c8727d6a4e924a6843d1f46f3a299a96a1de950c24f8f430926ba8c8509847d86adb51)
(br 77
(k 8 20 0x169305810d224ccb39e3685a22950493a94236cef3488592511176694a8c11a49f2ecfb5d11546cef73a66579338889a515118c845a672b3bcd26d07b99e77a7733504e7b6aa224e7b9de7519e77a56714beba116999d69a305518c9421b46f0d34ac928b304d215e52d1549d8269544fb0d0d214af28d81a51669a54a1ae9012ec9f2024e976693ecd42025d24852202493480f55e609a4fa36cef434a33a93ea712b1a47daea321ce7146448d4b95a4e698689f9aa36b51155f9d6699461de869663b9f49f15e2da16498d26d135824353546d6a99)
(k 8 17 0x39cf738d4743cef27cf31710e749d7e539971b26f1116a5c53fa2a9a137ab96a69544b7ae9a70f266a0ad653a6e32ca727ebb156d9515845a4b2b8db5410b28fae3454f54d06998273c8d114f9b75d0b732c5bbdce78da468f8bb87a22959587194e1ce5bd74972ee570f45471c7c6da571b9a8605274a9464b91e5396a1b532190bb2fdee69a469585da574d1c75d879e63cd324909f2edee9fa1e48de6c110f54d374fd2baea67518688793e86a225bd7486a6e87a3e4e932972568da829b8c14de671516ba3a1e8d9e72777abc9ba4ea396e5d927659c649d2f38cf74f8e746cb75992746e6a1971546d23133579355753d52ebea39715a69e2235d9fb9c8c95d5b6232f958a3cd4ae96aa3cae3e51c9da228fcaddeeb)))
(br 147
(br 160
(k 5 10 0x3bc5dc1c3bca5b2c65014f441f024e5194054a5b5813e982a2a5415e60c5d019ea2a9bd7521)
(br 144
(k 8 15 0x79d84c68ea8093e202ab9e4b5529766482ef0ac6aaf4f29c27cbb25c69c2ad6b30d30aaf8af2ed85b0ce441ece8f9de1c7012853717650c1c4eb26c33528e649e69a94a80da46255760475a72529395ccd3611de71d9d5b868eb584e33ce6e26c55d371e5c679abca132c659a55b808f33bceb38e3f5d1233cd5f579961b64dab34f2ed4b50d174cd0b73aae2bd078fd346295e839b61670238d0b57ceb41d1f3bc8ba16db3490b3cceb47cef41d4b3d)
(br 90
(k 7 12 0xa190f51d392ca2215e759373d446badb0f3ae87594b23196f39ea32a1c5c3aec252ab22c8db4cceb9c8cb196a521e1e0ee2c9f44cd6485a96024b57636cbb182eb4fc3429c9b4e5b6302528d3610cb38f024cb52c8d661a8f8db2aca741d1f3ad3f35)
(br 139
(k 7 13 0x2cceb1d632d5e2ce7ba6c8f2cccb5d9830d1ee2bd9679c042bca76d8af798c93bdd6274af36d9719196778b34e8b35d98219e739772317625596f357cf48d9e62bc9d6d9662027ba1a359924fabd9639d8232d1139d7743)
(br 153
(k 6 14 0x43e6e8cb6d07107579ee1eeaf27d8232cbb75c3416156d5728e1aa1b6ce33cd5e509ceef0ef3accb2860e15e609ef615361b35)
(k 8 17 0x23e8c982b08da4a92e8dd3c9ea0ea184d95e6d1e68792e8da8e95286839e6a3e169edb0db1d6679e69fa78f38acfc8d9e68aaae5989728c62d4355ca16d9e671abd1b3ae9eef216758295164d976a5b8c609764ba8edb29b0b28e2947d5dbae9f0d23636e0e77a7a7596616677a8ee321a88a0edb1668fb2c6dc2c9ca8eeba7cd43cdd6434f336cef5187593f0d6090d46cef36cf357a9c3cc5951d39c2887a72ef47cb336859b052a8090b3acc1868db46ce33ae6a9923613652a8c518bf6d9c63dd96af3ac73a72879b6759ee658a557aec3493ec18686daaebb584b33ac5dc2cef4e4e33cd0f9b87ba367594aa3304bb2be3e36caf47cef0db57c3c9f9e83061ae342ca326abb32c9f46cf313665ace035d))))))
(br 162
(br 87
(k 8 21 0x2ba3dd2e2554334d769eb232b27aaf92eef1410d636cfb6948c4b92aa1316564792b23cef39cdb2b695ace4bbccc911ebb9e85dcf68667c5c6d99e0f3b498b2b56d3350c79cf4cf8bc0434db653a2e9d93e4e497778a7264739b659d1729c691c4db25762b89335d202b8b224cce49713e4e92e4992abb95895ce48b94e6d932124db4ad7497256bb9ec3c91a864ac95a471727ce62671743d2e4ad3d266a191f175dc1c53e6a95932538cf3ae2e45ddf1f1d68d8992744c905691de4c8ee712d29c9de614efb896438b141df85b8a848be46563bcb4c5d416460e4ad0733e87150f3959de6da3e8b98a2094e519153c8d24c8a3b6c5da8f17264ef504b2455173248b99277e14624ac6d9ccbb25d2b19)
(k 8 17 0x42d1b4f5191770720eef22e8d8f74bcef25e50997174fc659cf1b95a164acbb83907a18274bb65ab6959df1727f0b41e7a27cef246a38a164a6b178f8a7cad1f176a596e4592f174fcef8cbac69946c08b31dd769c9de32c9d996db2772b0c44994eb33bd1f1de274bb34d97172870a4fccf25cef13b284a725e569ec3c4accf3bd394ea86699764bc5c5dc1c8bc7ee23bd0b0775dc1c3eace59942b4ae28b917c8cac87a2e53c048bc7e6a07a9cb4d0105224c871fcc20f78bb2d1f24aec50a02388d28c8ee30a5d2a28c6d9de32c778bcf54128285cac2cc95699174ad7651c7ebaa5))
(br 117
(br 119
(k 7 17 0x11f41d151f415f5d1862e16f2356cd350e229793e20ca34bcb78aa962bc9327e3f470a3484fa539364493e1f6ba2be2aa592e2bca329d4225f1b55d1748d1552d1f4ed8a60cac86a2e9ea7688a3f390b72ac9b23d268b847adcab50e2245d330fa47d754325cb0ce55e2bc8b1f54245d6645e3ec9)
(br 89
(k 7 13 0x22a55a789edb6be52d3d9ba7e52cac7394f0b25685cbc50996888bb2748239c4fa84cb4d4aa1824e93241c08509172b4dd193e88b274bb52c5c9584bcae2ea1c6c1f49973869a229aa5ca58b9194ac95a6a499547d2954f1f)
(br 143
(k 6 11 0xa745c9912e50888d74fa20e50c352b4d56a1544491ea51f62e224a51f54e4ca7c32d5e27d824e92e5747f4657648ccb246bb3062e3053295)
(br 79
(k 7 16 0x1969ea332313665906999124c94e4a9828ccac608cb9e845b2c978c9474d5911974b4f4c195c5c2bd412651795a872f38c26ce329e56f72869da56c090d23ca150e2a196499f53d2d48f5d8a12652f07)
(k 8 19 0x13722e7bb236d1e441d175d95e7d1a67395e4b9a55926457857c5c3392e3fb9cf72569ea328690d4647d3aadd3622e79cdc8bcf51950d1e39cf7418930ce891b49925c8f1fcaf53853a7f2b23c4db242829350d1ebb83b6ca791748d333dd3626d5b6590d0f390c5d0b9b8adc5d3f03fd3cab8bce448c973ccd34d62f379ea8671a320b7a789094ec8aae9aa6f1525d39578dee71396449ccf55f1716e4553925d5ef7111aea333f95836d598a8b74bd1d3f11557a7f2b83a2c20c4446b32c832ae2e9fa5e869849e9c69791738d2f9bd754b25e8e23caf25de6037912b7aea0e2fa2d2f2dac127445d1b446baaf52c4591262a5e563dc2be6e27a44a2caf658cb95c5d1150e724bcdb4ac38c9b86a168ca0e7d107578fe47c5d7695)))))
(br 82
(k 8 18 0x4cde69a8952cd3385a36cf1764e92e679a634cf333ccb23d6a25e66166d325d4f0f0cb1f497ad4a309230996bb86a464dc6594f2b8790d4ae168dbdc5d93a27d6a2cd4f1f09d3992a0c30d4d52b4cd7638c952ed2f0708b25da63e9334ebbca7976798cb2ec978b88fa6687b8cf30bb7992e67c5c5da2e908f665a57073dd3e24c7f2848f25ca7143479a64bc5db643d3346d1950ccf3cd2b256f70878799e8db8d0725c3e9b690a1a24aed16236959353cd2b9d9b6590de35aa23e8a41e68b45d1f41867438d66d8fe389252a16e699468da2e88d3c20d4e8b9165193c9777abc43d076daba0db32ca333ca734e770f47e6a858db2ec42d074597643d0b3dc6925d6a1a44953cee1a2168fcee4236d2110757a3e494a8a75984bceddf59)
(br 172
(k 7 14 0x12148c974cde6cf25ee725e9fa670b21a1770d9ba468aa1699bdc5dc1c99a0eef20e20e7d26ccb34c83a55159a84bad4bb1c75d41c47c7b2fde68388b4edc622c951f57669d3e1a50d3747c2ee0e8f9ef4f90851cbb73d3c53e5ef30d3a7c3c86a4687a2af76d95d34d070d387a0ea195d91d3c8c98aa1a4333455deaf)
(br 87
(br 182
(k 7 12 0x39cf741d1138c799ee9f2569513b71a461f5335d907659a62569dd1c2594693325e70d46c1ccbb73a7e8aa724fde64ad4326e2d6770d256a1c8dee1764bd3e36db256839ce6994732523798649cd2b2573950c9711ebb6dc5c95a0e8ba3645d1146eba574d346e764453b9c91746cf34b8d346e2aef)
(br 192
(k 7 13 0xf717667c1cf320e88a3653c369e67d90a548f9ee79a1e32c73a0e7b964f33e9329f09569a1e7b9ce51cc948de7172869eab6889e62ed3925d438b85086926495479373e9a74f8789ea874f8d8f743e2adb26643d1faeaa220e649f68250ccf26d0745cd322ef32ec48e6e8bd7434a5e9f0d29e1b70f485174451b2228fa6ea3a1e699333bae94122290a2f4f9c91f34c6d906719a74f2652e3ccd346e2aef)
(k 8 18 0xc924c96dc431575210f34f9265929c8f11f1721e5455da7b6c3f9164852e3ce2aa10b24564247a3e23e2e791b64fa746294e6d1424da76ef1e64ecbb1ac7ba668da9f211ce79c5c9dcd516575391c669d3e1a22c9323ca74cc95ad28d91bb790f46d2e14e38c34cb284879e653a3eba4f67222e8f5dd3db64b4aeea42bb21a7ad2490de9da7479a1e88a77394a8994cd3910f46d21446ba4ba2a446734f779a45bdb68b93361c626c2b8a8f4f277412df5186886dbe9a46ca7a37a95a66a4d64214f6dd94a7cd4a7a9b0d237175d97148533505691cea89ee519962774779a374f8a90d10da7c3cb9a66a0a7e8799f014451b45c518ee8aa369789f4ee1e8b99fa91534cd237b9c64ece333e1e8bcdcd4c7eba4351f45d651e647d65446768bea67246d2b4d53b35245d1146da9a7d7539236b4c55de7d)))
(k 6 21 0x176e734d3309fc8d2f67bcc5a93267a670b047b6ca72dccb34c8b4e47325cbb28ccf8692b5045d93e67cdc67d0e2a918b785bdd1b1334b99e4352b5da37071a64b93aef)))))))))
(br 76
(br 96
(br 134
(k 8 15 0x652249314432926792842fc59abcca4490432942951b4518f725d2f38cdb41c64a1ea0ced5e4d523254a336c936181cd26a329c6d8feaf6b87b93c731e695d2dd64ed4947cd718653966c943c63c064e7d071ced5e4050b93857b6c932d586039bdc7f6da5649abcc36b8f34acd72bdd618e75d1c934d54e369a4b8b2aa88c342d51a68771a4a12bc4dcfa9348eba1f46299461b693b1ee6d8fe93a1eaf42c0c439368b32fcc2931de53a5630cc2a14a9352a299a169752d1549f5b31)
(br 74
(k 8 16 0x4add628dae28d867d1df5927c24cdb39d2334e368593f311164f90b1fc8b619d64d88b26c8da0e8b8f391a9d5e26caf7b8c3106799f4619e43e9b50f4993c1b6f73bce718673b5e3626ceb35c9f36e0e3ac5094ed726d2d858f324d014ae320f73ee05458b9cc77a1e4f8a12569aa9c87a56933dc9f6b91738d19758934dd2c23298abca147d3742ce77990b45d076b9314f8ef15e4fb6d4554d174d61e22eaf47ce70513eb0aa2a7aa180c9c29c92328da4da242cc9341c5194e47d2b59d156d6b91916683db48fa5683a334575887a8443d4e519ae5990f3cd07b6905862368f8a785b5c95a32a3bad23232a3a3e879de91b0e6261)
(br 54
(k 7 13 0x14926c578e6699d64dd64938e6538c2ac99445a4e4d86b38cf21e8a4930a7739264da2495a1ea38b3648af6d8a4a03819a8b313d26216db1238ca1eef0e6b3ac92718ea31266baccf27d07f4ac9338c73578872fc5f90f59539a49395939ae2308932bd270afa8ad2bceb48fd666a4ed4924ce71b70b47c9f566ba52d271868b31)
(br 154
(k 7 13 0x151685895c569332b8c043288d4486bad5422cc6b95e75a346da92809948241d3750c50c7c41ee69ba974923e87de46dc04499c687a02b33ee043ad7135e0e2ce1630d4b4cd4f4f5798790f8ad64208f2348c2ac9121d6c738c83a1e5fa4edb14e49accfa20ed71a4eb30d3b450d28fa7a5993eac91b48c57c3d0142d1f328691851a104694e887a4edb21eef0d65393a49accfb31)
(br 14
(k 8 16 0x3acf730ca7284af04593e57cf56d189310b477966412624593e3105a42c8283a84619231fcab2fcaf6d9de459a435d273dcd275c5eba15edb2fd2d5353d1264597e9392d49d0b6d9a442c832851f348836d2168ca3f5927c30e36a3ab28593f31a49d429c8b27c45bacea5249b26a243269296859a1e19ac8ee575499888ba1e91abca734994324825a945145988c6e216655b6c29dae8bbdcbf2d465516ba61)
(br 34
(k 8 22 0x8726ce33bd0b9ba3e8b88b9b6c9838a79ee5fdb545959ae412564d90e6b93e890b34ac9f5f9ee27db653cb527e9616669c7eb2a2c0480a3e093579a51f3c91faca8b791b6809ae48cef6b6564fcc447ceba391b648798d6eb26c972fc8f30c51b5d012bdb6216694585595e9da2adb52c8b9588da16db14ec90823ea4c8f95f59455662ba8aa5adb1ef4754d273262e4551945d3e1aedb24d0b1df1f16d5ae571523f4723ea6a7e62324ac91941db68b9f68b492baa686124c308fe44904648fe499ae629e6da51d0b3ccd747c6b9478f92c93079aeb24fa0f35d2936d1274d5a4d22cc2bf52649f4649e68a4649bc2d1f41d01ac91f2bc891dc79515174fe147ba8e1ae75d1dde1eea2d1e2e28d31515165993e1866bc3ceb42eb20ee95a2e4fb5c3bb0ceb26d4517e7d6487723c7d26c739d66b8c2b322d2771)
(k 8 18 0x3ba623793caf454a2ab298d244c542b889a8c84a52519ac883e04bf4f54d455651d661db5310af9eacaac94b98ada8adc42bd152fdb659a2f5d209d41cc5b22d153a93a4d94526a245106bcf56d20a8a759455b5159886d8ee5991e5f9d48b236ba449842fc6b3a98a45852469365a8752349b449a426eef7985797edb958a3d262e2fce73cd66638465076d8de49a8f496b86f51c93c28e731ceb47d0b45d0720eaeb5ee22168ba0e8cb6ca3a4ec71b649acf5a48d0735d1f42cc7246b3aca1e7d)))))))
(br 100
(br 80
(k 6 19 0x15661916599844921d8e5792ea4a948d1b63dcc2750af2cc9730d4a8502cad28529d395792ef50f7579f43dd8e1ee2c91a4957c3430c8d3090a7aa1aa3)
(k 8 19 0xb31263dcda468eaaf0caab03db48f24f9f4f51661267bb1cc2a531422c931e6b327cc30ee9e94f4dd2b4f53587a328db6c1e6773e92350eb24698652a4f0d5783e90e1922c49c326d1ee7392457966790a20ca923c912a52158e0645b4a5868da629e54630c6d93e63abc3c8a22c916a515e8522e9a9e7274e859a3686b5cc31276391659a1a42a9446ca759986959eef530c040f49d4aceb2cd4520a027a94642a2a35d174644e859c6d179eb3b813d47d5b5454e515b89915b51536883a2a51a364111739d8e2ccc336d011c55e5190b3dae8b6a2a1e966411b6922947d4e4146a539cc21e9061b411452ccc545692314b38c9120933691a3a9eeaf07f578498feaf368af27c7a7d12ea5388598ca4599144a3242a94c2ae28cd14c351))
(br 80
(k 6 14 0x55a1e598f25155e0fa4392f1b2cd0b1e5ae35c9b14a619887928c8793b1c458ce2ccf24386d92479579a628a4590e4b9ae7a9847951b0c52b14166618f335435495288698662b5)
(br 128
(br 90
(k 6 12 0x59e04594e4a3184794344e5ae34ce32149b2bc389a6b3186c70cd641ae43985669598e3c8b3564c718e499e66a86a92a5061b896b48c93ae8d742d1f9aa9286ab331)
(br 98
(k 6 8 0x26d391564fb5c9ca46a514a7912a868953c89b43cdb42a8c125863c966d3127214b249cb328ca51e6929d)
(k 8 17 0x1ea4f9ae8da8c7985592ef31e628e46879eecf8691f43d0795a360771e4f64d92ef333e2e3cd174fabc98a8aac89e4350a4cd2eb793348e72db0a548d392bd0f6d9165193e9d1ae1ae6d1847946d9e1ce8ba1a8522e3aa473949c4de1a8fa1e8b92f8db3d5e23693a2eaf42d2e35c8da1eaf21e93a953ab30a310f6da2eaf22c9f26d7e5589dc3d1b47d173d49b59b4c2cd4f27dae45d1b48d3b41c8b27d3943db620e719e73510f71a0f2b20e87c5c79c342369c9dd434f62e12e4b4f61edb5792b36c8b27c5393e57a3f176989f4ad0d36d46c316622cb31673152834c9d4ae3f0b1164d94e4f957074e48fc3d8645d1f2cc61893275665594f0b0a32ce928fc6dae246f713f4e64653a570f257072868fa624c51fae9666bc6d5e0f25fa5f072cc8fc2c8728d0f93895abdcec7)))
(k 8 16 0xe65f92eaf2ccab126399d64ba746dad45a4eb4ea943aeda5a90d2549d529842d67675c5430bd42cc4596691a758653d3b48cdb2555e6b9d6524952ce8a2143d528cf36cc730cbf2ac3acc3b8a744ea94e25a8c72d4b892a869d66b904b6a56c29125c61a1e92b3ad2aa50db4530d443ccd76da2e27b8da492a524a48b34aa1a41b6875a149d35d91059f036d594d720d254d0c8d96a30d29a953e8d7185514ac5a90a57c349549d49529bd5954d7a88327cf34ae8b412da28eef46c30dde6794b33e7e6dc3ceb1de6dbcc1855143e9ab698ab4cad2a5a9ad5653f2d46d8b3302a535cc73acb5276db30ab36d0a5c3f026d52fb4cf6e21572fcb530aa36d5361b31)))))
(br 96
(br 68
(br 117
(k 7 22 0x4d9c6699e64196aa0a67491564dd746d2164191ea3146999e7351424d9472b29c51a6e28e9e41947a0a6648cb72ad4eef16e4188f5592d4d94511a3ed75423dd4f1713655926508ba3ca56ac94e51a2c1f47f2dd4e2749328db64daec3dd4e2bb458b9169f1468394e26c8b29ca3418a36b95d52e5629de628cdb5d82d22d5d28d3f0d08f9ae415154e869458b91695)
(k 8 23 0x51b6c9527ca19464f94ebb13e53bcc3bcbf4069e4a8ef53a82e304650750d0f3a8ee41b6d354b91e86839a669db6d6e1fd0f31d3323c37a5c8b509e62dd263bc286f763a7e9322d4e16e9aa671b0e7438f6498ea4ad3b4053724eba1276f4ee6646d0f4d56aa0b6c21e932dd273bd116dc342851b3e9de8f94ec7236959e649a2d460879f5336da8c9d22ca71ce96a3e53c5d761e649a1aa75051722d2a20e86a5688a2d1f29d174fb5c3cdae24c3e96b3b6d88314ed763849b5cda1aeb7458d722d2a4f89527c8b1a5762666d9164fa852d1b7112ee2e20279976691de71c44324f36da0235d8e4593ea12564e9b))
(br 74
(br 152
(k 8 17 0x878d34396ea731453a66bb1768d1763691ac30da9d17662a164e9c43887a1ae998fa759a657a9c6b2da9eb14baa10bb2cd0b39d1f17711438a14451a0848d47c9ec45866112b3ccbb39e36868e716ca185a1e1e695bac5b93ed705bc34ee88a6c75a56af1d679a467553839a1ad73ac6b9d65ba4669a9cc20b736d5f4f0e67715f2b2fc8895e9b3e85994e4e9424fb5c6da8a8696e7993eaf26d2b998af47cef1de771b6a5cac9b618db48c91c3682492f2acad21e6958c2a7274bb36c93506da5e46d9deaf24c95a971f256a8b9e9a23e6191a491d65d9b69598471a2c6485a568d9e6284b77592b2ecf32165d9ee399e64fa1a49b5d4e4acef13b434a346d11aea9aa2b5e66a089749c6d9e6759bc3cc932eceaa7578d73cc9aa8a95a7b0f3bc939269dc2caea8a5666a9ec7caeada9ec458639)
(br 172
(k 7 14 0x234753ac3eb0cb6b0a71079bac9b43c87b5c43abd4e194468e23a96c838d66dabc35c827744586458af1dc8748c7314f439145b8f65d186939b63b8db57a227522230cd7186bb579368d3e924619ae4d9333ac208fec35791618c93126b71ae8d3e8328653e7907597688abe664cdae202d4af2b0a329ea5a498649690511618619d66b9054e39)
(br 162
(k 8 20 0xc72ec8f2568f94e9eb5c9b06d2e85d2894238a1c718d61f5768d0a725cc72848facd0e610fa2346f3088a368e291b0c9f10659879dec579374f3dcd329d41438d708b464bb5bbac4ace343abc57a6c4dc04ba1767992e579a73515e83b6ce69184050e5d20d5d14c611c4c63bc7b92b53b5c779068fbac9b3d80ef4f5ed0e3d8e67d48c636191728461256466922cc9b80842919f51a1aea720d3e49053b9c5b4391a4f93627c4fc7d8639ce2184714986451936598c326c734987f114935787f15c934f9427912d99a828b94e49d1914247e02611448f87129d2696865864ed2d5e51f23220e855175850a3279504a7174404de5da2e539055e39)
(br 192
(k 7 15 0x2932d6153d5b4176af26ceb24eda7d1273acd78b8839ae759a7173bcc74d54e35cc2654404f38fa0f5d53432d256d1d5861e7a71ce09c5d444ea175114396e202871d5196dabc57a6c2fd661edb679b5c5b911466966dbac6b9de79a1e465494469621c7b1d5b6c33e93e49)
(k 8 19 0x25c87a0e6f176a7099cacf32ed4eeb17699c9c53a6c18506464973aa4e25d278790749d0f29d1f5d9e6c314f3ac311e55e50a76a89268fa9224c3cb3aa133bc133a5086b9b73747c7b53c930120e3cd84314bb234823888748d0d234c21dce728420cc35b9b6af095aa2a0906752355f23248c3284f235d27a9ae91f24d1108bcad6ea38de6d8f649ea70a3cce736d2b25d0f2ec738ee1887950926d715eab9ce959268cbac1e54243d5e49b0cbcc7c86ad6b090db19ee4dd19c2d24ab9571e5428fa9327a68732ec4315c9d30c1665fa1abb43c43d77713693a511c435c7315cba388a2a110e6198443a163d8eb2849b1ee8e49cd73ad6e21eb7618eb30e4621ed739cef30ceb889248c89749c615b9193182e96e6dabce7438de1924c6192679b6a6a7d)))))
(br 78
(br 144
(k 7 17 0x404142754ec7224a233d45422e83a3e77b0cf349e7a35e2a1dec33ad27a68c314742cdb2dcbb24dae9d9d693cf5692ae80a5a8fd372a6909dad7495e752b8ac2544f33bd714ef2a2ed4b49cb0e569a585699a9f42d60232439b0af2a6a225854996a2b59)
(br 154
(k 8 16 0x47c23f716670a519ee93b82411c48b97eb8d8449ec30109bc2d1741d1b47ca30833d6b8c94051f4f64e49cf34ed1122aef46c49db64f8e30747c41ca73cd1f3bcd24fcf4a36187d105611c4a375e0434869508e249d1f41c45d33234936b9d693d24b31ae93c0483450bc9868f9f48d4f492404779f461a6641348e21cd6423469c0ab2456f242cf743d3d5657980843cd28fabf3d0db34e9447cd27b8db3dc82ace76e24f87331)
(br 54
(k 7 16 0xb09f5454b43e8aa4d91aa2a5a2913426cf6186db2dd0e4691730d92410210b435d2330cfa29d6a5a21d014b48d2ca96a2ec9208c9a29847109b4457930d493e8872fcf7b6a5a2ccdba2924619d6999766d85f9ee6dc9c6193cbb248e3591411c6daa28d724c825fab224cdb28d86390db938732eca724cf36b8bb14eb09172b75823a1cdb619a430cd24cd233dc921ca32a0a8b31)
(k 8 20 0x21d6114992411245a9ce2d6763be3e6909a2098445cef3487723cbf2ccc20c34568a5ba628d1b663a8e5fa62209f4779768b885a5a4da2adb45d1f3bcc7176936b84db6d8622cbb759a477916539594797e3b88f2edd64db246371096aca8a88ac91248250a6228ee7444931de41976598de60527405b62cc873b96d8892435cf643956619d6938c33ae8e2ccc35da020c4de294c46d96e49d142ec772088ac911f4447724993593e818d15594c51a1332671b455ae759339389b23d86db47c51d8629cf724dae75a4ec70a7b6d1129d867b9d64064ea2c5c19c97958c36bbbcd349))))
(br 90
(br 60
(k 7 21 0x1d66ba770d1c73d15e619376bd7443937270aa3a89f23c9b15493228af26c30a8475a1e5f95e9386db44b515268ee4542bd1147e9280a7e439862aabab31c47736cc72294d45642454939ad64438de4d91e30c613ad267d1064587f20ce34d841a6aeb22cc343caf2fd2669)
(k 8 16 0xd6419c6551347f0e42a8fe3da6a0a662499846b9e630cd747cd2a9aaecc66a1233b8c645a0d2b1a67bc3cf386895b0cf314e61b5d27909a42a8e2ac8921269229c931b68ba8483348ab24c8322a8ba86e220e719b6a6a855915653926126db07a7749d4269909d41fdb68896d1dc3a924511fc5fa223b9a6924c5019a96d069578eb509518f8719666dd867688c355d0db24a3236cc334a234904280ac221cf736cab1ee71a3e6928f0335d6879a3e878f343f5a6949869184148a23f8d24987f1d49318a6349071584295e6e280a63352e91f43c859866d9a519ac8e329c7989729daeac9619d8a735cf3939a6427d))
(br 80
(br 144
(k 8 17 0x99a832707349d1147cde15e59c7e2eeb2668aa9631d1585b5d3b0ef3a9013cdc641d268fb0c2bceb1ca9c32a8bb6cef619e64ce761fc734acf37591730ca76b901938af24cd722e99916eb49cba30cf72bc7f1e6eb18f27468d749c971476399549db677a46c30eb2bd27638873ba9d333a9a4799de6545394691a823cd2f47f2b5d7599547d4920e79a2e77a3f5d61851a46cad7429c75ae9cd5e2bcc71c679b0d2e55c7b4ad3729ca35048fac283a83956b873d3ca5a8291b2aeb256a5a82caac2d7a685a6028fa92a0d7479e164e2bd27de8c33dcf31ee9bb5c6a6baa0ae2a4cec799c63ac9e2a5856923f714066a7d)
(br 154
(k 7 15 0x13d2a916690d729cab7906db0cd71b6c92a9844f8c3359467b8a72acc46b8a336ef2234c2234834514e8b84bb6cf328d333dc9f18e4fa9c936b97924d174d95e5d0e31fc4d9de718ff4b4390149c61a4e57b8c939fc879ae4da4db61c6539e6af0fe9b24c4994e79b5dee26cd7519f447d173bd86b4a4eb0877b0cf72bd2727c3bd8657a4e5e599809f45da2a7a79)
(k 8 17 0x959b6988a73cc7f45e7a6908f38c9b9e8a4c910435caf20e91b0d8e24f174ec8095e939c6c36d8d730dde104512bd230e56636cef2cd11989d49f12336cd24fb148b06d9367b8baa2c5d331276d8db3bd153ab0c1ac932ea2cd218120d7592a093e3cd153bca71fc4b9e651bdc1fceb3cc8b34a4cc509b1ad169992612e83a9c933e974a39e6499928d27c1e89336c7f28cfa5993ea09d422c932eaba21c59a4cfa6193e3a9e4134904550f599de639bc19cd651b0d1722d1a24c35d66639168d174c222f3d03bb6d2647b24ea38cdb3dcd729c208ba53924933e8c43bcfa458ef31ca322e628b8e33cd172cd2321e45a2e3fb6d5e21ee33dcdb27e4e4cc6d946831ee6da9645cac5395e45bcc9f758779e6878a724d0e4fd2c99a4e87a5aa08f35050fca8ef27d0fb6a632f1c664a024f90f27d26db28d870d)))
(k 8 21 0x26c8341d2324cb738ceb34cab0a7bcd5e1270b6b849d3dce698a324c57d3dd64d50d87acc559665187ba8c7726e9eef0c91e526518eb26cd3a7b1c1e4935191e348571a4792ccef4d9b42bd2e3bcb331d07558d64d8af52d0f25c7735c7595e38a2a4ba1e6bacd264850f5d946c30c75197635ceb0fa93126c35995636984aeb0234a6230897a4ca31270b38c57b9cd315eeb59861abcb72cddf330c33ad315986b986b326a868799f6425fabd2e38c699c6579e6bb4d85797459a1cbf5581c7153ad273e9e4614c48351a2caea325955d36857926a69f5315761a22b814c4c924e925249390d042ac8f2cd5e69986176869eeab22dd66b835cd33dc8f3b8d28896e34d16bb4dc5c8fa767392629b024051f4f5191766492749a28759a66f0f25d8e2c322eb230c8b26a4391661926629f))))))
(br 100
(br 78
(br 172
(k 5 14 0x35cc30c387b6c61b1c8b30a19d53da9809f48d164795866a969858ac8551)
(br 144
(k 7 14 0x1d65927a9c88fe54eba69d42dcbf1ddae759845866aca9b51518e6d8db4126a93a72b4ac2a694230d1f534c24de8211550da551644a8e151f1aec8d346bc04939d66ba9761ca9544d4b21650ab089f31c6f1dc939b675c5cf2223611715a5079ea6aa68a732f0a59104c2a509d9d79d64483a7785b0a7240561b8ad222ea5bacd753c6b9d7810d74cd2783d85911336ba6b012669591661a3749a6a827d)
(br 80
(k 6 15 0x1864db1c53b6c8b136ef0c3638af0c23b912a724d3749d076d9165c5de5904a9e89a208a0a978118aa3490413085bb5c9b30e8a57cd43cccb21e93b6d4b3de6a7d)
(k 8 16 0x294eb53d8514a4ad0745cfb3518691a4e75a0e77a328b96d969b46d9164f98e8fa922aea2a3687b6c9f31d5e46d0726687a36a5c5cc727dae41d2346c43d076d93ecb1b6639e6af20f4947d8614eb8b6d2b5245153d87a168fcd67622e63ad29ee65612c2c6a7a3cd242fcf74f4a3c0cd64f010efb2ad29e877d3c7790a46b0c9b082eb266791d6a51652c9f6e21b68f9deaf42c77a3ec34ec95a3eeb368a7e74a1b029ba67650fac0d856926e87de53d9a83e8c33cdb5b11d685916a5a4c44448921d4891df3310a4397e8b052269b4444dab88eb36d1152e927d2673528826b0ca50eb267853ea8a6d232a294a3cdc43ad3330d1139e5614e6b956db2fe0e9ba3f3530d4436d2b2caca9b4824f49ec5d19456e22da414569341))))
(br 68
(k 8 23 0x3bc9f22dae429eaab2fc4982ab5c5f41d3b1f5b614ea08be6d1fc8b1de9da86732144b8da9c8c2429f55636e4e4fa460c2db10749cd73091f45d0aab528a55f8ab4396e21536c71964f832d4e43e2e998cb525168dc0486d04aed451152879a3eab1b69e90ea72948ba669f7a8553cd36bb1117791622e99a5c1dc7f23db67ba2d564d8ab4f855b1c8b1f542116ab528a526c9f5dbac8696e7a89f2fc9b9986b98e7a93e3faad0f39cb726cbf458f526d4ea30d75b94679)
(br 80
(br 81
(k 7 17 0x1ae619d64d879a5665a666dabcd726cc33acea550aa47c8fe05ae11655619d66113675a826192e23ed742cc33ac5d434c36d2568f8ba2ccc726d1b452568f879abceb47caa4d9868513330d412c8c32366af5)
(k 8 17 0xe727d153dc6191b8a88526c8f8586b21c3986152c84359f5262ccab42d233f87f24d1622c9b21486a4693aadb6256eb1d66b9167aa2eab7b90b46d234ed4f20c3fb6d071b72712352cce8d8754f5064791a6db0cf553b1c7a94a6d88d9167d21c711d4856195114a4f8fb215248b759ee971e665a0e45c8b4cc8b9de1fd4f235163ebad0d29cf332dee106a1bad3b46d330feb33ccc329c7d1e70d9791743d3743446d111bd5d5250a3e89a1f4eb0111148d273ea9db615d358fe8510a4ba4e9c9744d234c3314a710a75525359e893b023da9ceb0aa8d9fc79956619b63ccc33acdbca9d4538fe75a9461a2aa0a5a11673b14db3ccf71fd1f4072a404c352a1435a920ee24d75357b94f3cd2b1dd07538db26d1b3acfe092a70688082a288535d429f642af))
(br 70
(k 8 17 0x28c77a2e869b47a95d454aa9ec44779d630cb342cebac87ba2a93abc4fbac3598ea515e52a1675986a32ac84278d730ccb3dd4622d0727ca32cd76302af15e61c84db0122e8894a7aa8a45d21296028521aa8a6aaea7a14e5925c6d436820ef42c427d6040feaf46ebaa690477d64f713e4dbac4dcf4639de759ee3f90aa590859a1a45bcce741c57a5c57a0e9b27cd70af3d54e5b9ae4fbde024908230eb25284d97e578b29314a413e89b27caf45c498fe8ba94579f515888598ee4f91661abc45986a3809e44d4439ef0d5d84dc34f5164ea126af3c87b89e2c8d6a54284990e5daccda710b31dec341c8322e91a169097e30e0ea72dcf763845a9459bd4c35d8909165d92eb3176459eea57587a961505ae7594ab331d210d730caa52c354661)
(br 82
(br 83
(k 5 9 0x22d111213cc9b209ea889244598420890a822c90551248ab3d4499167ab1c8710e88aecc27d)
(k 8 14 0x1542ecb323c628b21c439165124220a2249087809d6a08822bc909de8b2892e484f514511249f43dc1f5215d92635c0477a03112c81f732a8aba888809f642bb222809d67baba909fca28508b41c976289732e16428618fb3b22d262fdee1b679a4e3fa0eaf17ef717e4d966c78083e98a51a8885b5c49a964bbbc5453322d2685a2eeb889e436d2e63857b6c6f4990e7b8839b679aed0b0faa0bdcc5248931de4fa1a970fe7b926c73c9515153d4444f6d23c91f2ccefa8a235d5043bceb2028b9e4f722dc4499ee36cc35d8c431c87498bf1ac875d87d7b9650a711174cceb5598610f499ee7d21c49afc619ee8f10f49a023ae16b3638db31cb351841db6979e71b12ef721c6da568ba4286afccb24e63acd763ac759b647b1cef3dc59aed1661))
(k 6 13 0x41d116db0c11e7d41d7e978cb39e429eab2af15e38a5c1e51b73a16799866da6c2c3956052d5653d908e2eb1b6a3))))))
(br 80
(br 144
(br 122
(k 7 16 0x8f8af83a97715a5371c6499669195b28d1b2dcaf2cd4e29673b1d1655c9f3cce347d5f3030748d873d27a889e7615444bd614dd3f75a8669a461ee63d1c61b5cf38dcb44dd432bdb613e8354d637596691863d1c9f404d7619e7174cc4e9ee9e861a4669cf59d49e0f41)
(br 82
(k 8 22 0x58cf3083916859b72b4e5271b69f35d8e419e625e6dcad3920cf335d5e2bcef31d2e20c87698d741c42964d31a6418ee695aa9c34c6129d6e27cd76393b35d275abdc418eb46cef59a1636d0726cb76b9e6020d27348f33d2cd1f4cdaf0b3ccd35a9fc7b9b68393e859ae42d1b19c4e58e793bcd71ae9ca2c4f9ae97618c74cd5631cef27cf3598a3b1c8f27d3b4e56a9329231d3b1e66bad5959e8a5dc5279a857b0cf335e9b010d32bcb218e4938849d23404978bb1cc31d6af22e9cb4cf2c5)
(br 192
(k 8 16 0x18679a14c51747598679a345b9966398a378db4e4f31bd5e1b663d1cef4e477bcd8628c3aa6a9d2bc5d6b9644f89f36cf393a7625c0aa148d619ae1a66d99679a76af2029c9e627c8b28cc73bce3468c734ca356ceac30c741cf72bca33ab5cb2552726296e61877a0e71b0c4ecdb3a91aaf2c86195e59208b41b65991e7528dae35cdb28d8649916b510135d8e4b98d4e459986719b653c04f335d5e4e9f451d3941cd753d3b49c9b638339c69cbac83126d734d6e1a677a5a33b1c41d8e699d63ae3e9ca2a779e69d1c66593b49e029c9e66ba5c8b618831ce639a66dc04f335c659a661861c053949db6799ae55196619a69c9d66b9e635cf38aa755e30d274e4f3022cb7a7c2d3b9e8c74ccaf838ee8fb5d6a69)
(br 52
(k 8 19 0x95a3691885a5e918e6a714f6b45d07b1891bae9e08f499b6859aea79da4e4db1c2749738ca78e671a6653cad397590138e4e254936badcca9de6d9071b69fa5a73202792469d0e71549cd4ce58e2723db6c7725acaa54759c6b74b916c3216558339064792e1ddb64392a4693aa76190745d1f4e49ca7e47bad6e65936d325a9ea725acf330e2a9a8f33ac4ece49749e9a24f4dc2ae21ae79cf515bc93b29cc33acf30794a9de3b9ae9722c6b9e680c9c2dcaa30d27b09e66b9613a8cb615614eaf228e9dda6e315ca87f1acc303590679b0c872aa9c538f269a5431e2e1e54940586539d6ba30cdb3ccd71b6339066b9e64912e93996619e66da74faaf1c69c9174bce347d39619e632d3330cf32dc4ad334df524f55dcab6dae46d0b38d2f47e7611661b5d393ce4eb5)
(br 32
(k 7 13 0x6da2e79abc77a169ea3e8ba0eb19e6c31b6659e72712e3f8f242cdb3dcea288bad716e61837b5d39638b73dd2e1759549cf3428e331cf33dc6562a7535d5e35385455354e8adc549d4d4d7de85bbacf72ac339ae93b1c19d8e51b0c4192eaf30a9ca9a6a66a9d04eb0d273cf52851c8af0c341a4e6b87a33a72c72749249c71b0ceb2bc35d8630cf3498e4f27d)
(br 202
(br 22
(k 7 14 0x4ad3d759aeb71ae4f9de79a2e8f9c64bd1f8089d25cd783b0cc50f33c8b1a8e4b9170747d172bb013cd8653537575613dd016bad465a0e59a3e959ae9d986799d60ae799e47116415471718b28d04f2a9d4eb35c7fae83a9549d1e44935d2eaf169a68af41c3daafa95a6ba27cf3b0a8327)
(br 147
(k 6 11 0xeb3dc7bd8c77a9eb9a8232ce353541a1a3e9ed1c9ba3e9eb5c9e9de8fa6ef315751d1f5cd4f26f895a6bb01)
(k 8 18 0x23ee33dc7ba3ecb34c919ee97a2edb0456e6aba5b63838d328d3d31d2d52e1658d014f62e8f888a82999a6a6cad2d77b0cf30c73166e718f725cc586a0e9e90750c638f30d5e53d3a95d5463e20f6322e97a3eb88f2c323e45b14cb2cd061ef234bd170afa7a87074f51f4f85b9b6af116c51634fee6a7b0cb316936e9ea5ac62dea29fa7aaea67111872f47e5630cdb79bacaea6e2d248ce75cebb2b1d6a0cde2a14f4cdd6719ee979e677ae35d868779ef0d4dec29ea164cc4dc952ad735c6bab4abd2f30e0215f5d5463f3b0394ac6da56733a93d124ba3dc7f3c9261ee51cf4c2459074b9174ae965bd614ac9752cfa1472dd4bb08c5a8cac8ba673716f078a8b72bc95ad4c518e518625a8b23c855164795790b1e4b57b9d6bad7)))
(k 8 19 0x186578b331cc38ad85415e55106badd46458d758d276390a5a92358cd728c9749ce32cc6394671b0cbcad4720ceaf2798e62a551c42d5789da4eb1b1c970dbd2abc9215e93d5ca315f2b48d153cd74579862bcc341e2a166eb2d451b0c41abd273cc53b5eba0b527d071c91aa714e799fc2d4f31ca4c7796661ad679c569251ef257672454d7b8e14719b638cf33bd8642d1741c638f257c7dd61d52b274a724ca36b8e342cf347e4f4d127a79de53ce38fac235cf39b8d749e0f352e2584b50f3715a4af4e44f96b27c2831cc34471a5ad85415462a4dd614e5690f3714066bbd)))))))
(br 128
(br 90
(k 7 12 0x2bb3d1273cc34293274d83c90e555792f28d862dca33dc9f6bdb53509d1ee4991659224ab812ba574664636d60692246af31c4fc9cc38686bd2ca31aef79a9f452cf238c6bcf48b98e95d2cb227aa59e581a490e3033d9a8c331e1a2dcc735deea507ba4649868b26069221c2c9aea33dc93ae82c9866bd767a5266b31)
(br 98
(k 6 11 0x18e519b697a965518639d5f4513a3c95e6918634c7b2747934a5427dae6995e959864dcc4154379e58ea5)
(br 97
(k 7 15 0x10b46c5294edb0a543d163391f12e93936a53c855a834549e5f0725e4be0e7983a94e4bc5ce316695a724bc3db6af1356ba5612e57c5c8b15f1b48ca7966a9ace9eaae95a970f6d849a6a91b1cdb22e0e52d2f79a7453d4b27e2e4d91e36c8712e951e4af22e0e29d0722e1e515494c54b8fb4c85a4e11e6592e95b6c8b2550d879e6a3)
(k 8 20 0x5046db5c9b11b3dd3947d417aa1e07d4f61edb6ba8d272566b90f46d416dabc4cd416da5c09d1fe9e9ca8a99b6d0757a4e275ae8592f171374ed3129db685c345794e8ba4e6ba7c3d453906af26cd754e2e87a0e8f8b750c872aca335d5d2bc9b8da4e12651a9e1646c57937314e50749e46c70f712a4f8e6b753a829993628b1729d5ed314a43d235787d1ee6b95ea75058e1236d9a634e8a83abc57b5d278b8af31d1749e1a13d1e54a4694645d0743abd161b6af34d3ecb1ae35c9b4e92b2959615ee70794be168db5d8e45da6b3))))
(br 122
(k 6 11 0xc722c4ea164f9c66bb0c4e9ae4f91644c5d330c72bd4e4592f61a2e99a7a9514f959aea393e3bd3f4dd0ba591f9ca4e8ba6735)
(br 152
(k 7 13 0x2e36909db4877a4e8f9c6c3294d730893b6ca327d6b351ad2a871b0d0a36ce722d0f58c95a1e6db4c51916d7308d743caf38c920c24f892255ad744aa1a267a5456e22ce249373baea936d2bac4ada1d65290b22da16bd74c33d)
(k 8 16 0xb55e54b13d9aa1a611352d6f286ce412489665692a83bd3752e2a5c67a1d699cad4b15f3d3beba552c8b4acaae966eb2d2af0aa5a946c386830b1cb725c792bc9d4aaa3951c64f8a74cc719b677d3d275785594ec721a9e93eb732dd6167171bc8b2753631c5792f2f0c524c8b2cb6d3d0b2a31e4a8d249ea929d0c22c8f21de9d3493e95618248ba9c8f2c72bc174b2a325c538f257a55af6d1964584aa1ab722c5b9363caccb6a6aa4a1ac351847eba869275766ae329c7557849ed2a8a72951b673a4f354e8db27d3747d4b27293a3fa91d6859866dc34a8d252f5a9f4579c6698ef18e57a6e591ae93ae69bd250d97886aba4ad17a4bad353bd2742d0fa5834ce4858c36b9c65921671d2471a2e6bcd67a1266287a3f8f2c70d7248e345cd73cabd2aa5)))))
(k 8 16 0x23c5f22e9f47dea22e8da5e9da1e99b6dae4daec5594e29ca36b93628e4e91b1c283494d51f7aa664d53621e8db6c46db68b28c9f6badc45cc73cca327d1f6bafc10d5393a49aeca327c51b1c4e8f249946b76b87bc3543126d74ed454d88b93e8faec6b88ba56c78f99ea70a7b3a3e6baddea9510f33cf735d1f5b97e434839ee8ba1edb27cc288b99e619aa5624d1186a2c436767a92688a3e955244af0a0c6924aa3f1b5d88b8dbc29179aa92bb0dbc28659eadb9a83cb6c8ba4adc79a464f8a76dafd3a4ac7ba0e87a4e39a9c47c958da9283d3c3984aa4e3ca2e871721b4148d8ea518e1dd0d14385a36c76b86b8d726d1669c3676b5))))))
(br 152
(br 140
(br 76
(br 145
(k 6 13 0x1865996a89bbcdb31d2b0cf47cb152d512fb39778a7315b630f3963873c7cb1316569523e588c749dd6679c62bcc16d9e638cb195b4451ea29999ea5a4f0d)
(k 8 20 0x46c8a96262c3cd718ac722a50d3f54d3751d277198e38d37759ae5386dc3c69c4ceb33ce327263bbcd721f3d9d94727aa3b6c5a9a71346ccf35c8daa6e349ee61d66ba725bcd7badc4a3aa25d50fbca9f4d2b33dab8d114b4e586ef17d5b4b595ae29cbac4e5ded78f97136cbcce5eb2f12b51d273bd573d65f410734e5de4f8a30f551b054114f3aea6a0accc540828caf53926a999e58bbd2a0a54e915519155f92e24d0f25d6651ca55655e58bbcc5b8857a4e9520462dc5b651d3916662a0499a8e9523e6ba6622cb12bd4fa3dc541958b32acbf2c49311f4b5865890e399269d126c13ada2565514ec932a2bf2c4c12a29999e30562af3ae1af316655a36578b892a86abd7e7598a1e6a3a5497204a0cad156090f27d4747ca333d8ee7))
(br 104
(br 121
(k 7 18 0xa736ccf2ac9313e4daec0978fa1e969bc65d1d3b25a51cb38f99681505596188faeccb2acbf4392619e599de814da744d8da4987326d274e89b43c934b9468fac42aca6a5e91a7453ac63eeb17e9d89d96891d344bd64bf8f926c1)
(k 8 18 0x24e4f99f134f4bec7c2c4c15791a678b1a56a9982af8fa364e48f29e4f2f1824f92e9da3e5189c96231d9f131469da6e8f986ab95e4ba4ee315ea3afa8fcad1b88bbc9cafa4cd595789f2c5399da562be3e47ca724e4ccb1544c157d1c47cef4e96b3915ea59172b71c8c95a9e5da665c57d2c4beaed2b4e63e9388fa969b98f631678fa2293aec8aad230dc425d5e7798f2b29abe91b399784e57db3a571f55c8faaf2f4dcc749e46eb2468893b444cb58889a365191e4ba46c0abd3b444fa1d643aa2b540881608af28cc124ebb4a8c132d1adb0af2cd621c66dabc719b62759ec38891311b4ad5ee3276db97a8b0f))
(br 88
(br 160
(k 6 14 0x4ad3f33cef1ea959df711ce77a550d1ce499967a895dbd274555e32da64b92b34d1b3cd2f11edb254cf435764e96b991b677a7e1c699adf2b27c939b6f324ea7a5eabaed471e6a3cf515cca1ac1)
(br 90
(k 5 10 0xef43c7793693a267590d5452157a3f2f1de9ca568fc8c86a7311)
(k 8 19 0x434ef33c16f2b75a1a779b72f51c39ccb5667aabaa28fa5669a8e679df231e654d394fdce29b2b5653f4e5218f99e778ef34d2b36cf5a3aa20e73cd0fb88d3755662a3cd235468a7d095a9f4714fa3c54a7cf55179895c3d1b44e76175a7ab33d545479193912b4ed135da96b6a72b1d6d472733d888f34845da9677a732351d3f43d13bca2c4b8f34bd234450f6989b1969199e79bd5461643aa546591e67a42551b6779b55e24e5792e8abbcb78af4ba9693a2b2b2dea592e8aa4f2143582a7256558959dee726cdb4dcbeadb2724e4ad9673aae969eb47115909de0fb2153cef546a75979825c9d2bcbba8aded4df5754553d2a36d0ef53cdb79a2687d64909ce6d9de87a27712daa8ce6760bb34e4260921434c2a88e747e737d4f64636d3f51c186c32b4349593a86ce62333)))
(k 8 19 0x4cca726653e5479a9aada8f412ea2eab6ced472db2f48f2a4cce31ae61aeefa4bd2336e9b511215d9c6445593ce66a0843bbd3f4854f3d2ae12b61a66a7c3d1b3cca738e7629e95bce3e23695b5c7d73c544f94ec514e3f976498799aea72ec939e89f29cf362a2a9b1765b5815d5114fe3e99a821e64d91153ccc6da1a90aec90a7e88c7ef21271f26d41061abc9b3adde9fa42a7242bb9e875a9c409f479a2d33565111ce57d058a1de879ea73a0491d66a2952428686da82951b64da052b434a8a7b215d9215153d1ce8171959535458f844eb29ec84818aa3451c93c491f534935f55351c46d3d33408d6bbcbaa9a93c86b229ebea0490d64f5978a6a769ec851f23eef1de5fcacc791887a8eef4fc4cedb2b28e55b1e223cc95a0a7427b2390897a0732a0a1a43622b5))))
(br 156
(br 76
(k 8 18 0xf3554869ea8f895aa67bdcce747d49becbc2c7132765f4d5749592aa6a1e274d34fcf789a3eaaaba5acec5a897a76ef4aceb13749d4d39d7e53b6cb32c8accbc87ced1f1f6ba0d29694275051926e336cef33d5997a5ab516a2d5333cd5eaca5a4d1f61a28ef349d1f15f2f36843d3347de645afceb34d2ab104dd276dabccf28c2bd3b285b70f2b2a5c7cc73bc2bd626397d8aa4eeb19e63bde5e4b53b22cf73ac599630f435e6d117e679667586d99f131f4b3ae8da2bceb4a95d2ba9d8955761edb087a3e73d36bb2b54e0215eef36ce30cf5897ef71eec70f5cc95519f6d51712275792c6fb0f3ada323)
(br 104
(br 138
(k 6 13 0x3bc51d76f73acdbb88922a289ee5731c81d4a324cb250abcef26ceb1f5632f153bea7a6d8779655e3bd424d9625a9d711)
(k 8 18 0xb1918e397abc2764697a449dae6a5aba96896ac491bc891a5a9dac7024bd3b5847ba3ea1a67b921e8fa4647d0f4cca39da5e3ac72b1bec4c0cf3cd51add54aaa96abdb57d514b191a7e9d860edaa2a7b231629ed342c6daa9a3ea6cee27891673bd2d55cf591a7e9da5e4b4ada5a594ce262aab6aba5944cb59e83e93a4aa7a99c4c4d4b53b58aa35910f4eca713a87b8ccf31cef3d4f7979d62fcc329cb32843e9d6b14ad337990f4bcb58fdc44b5e65e409275beac65eacc341c839308c718e7523e8798f3d508bccf56a2d50f21e0feaf779d608f2a8daaf3acb2750ef3ac923bcda30a54d68393af32b4859b6839aa96a7d589b51c6778e3246afbbcdb5c76b6d2d2a9b4b2d1de6d85925c8b26dc77d10f49dc6678e36063e9ed553b11))
(br 88
(k 8 20 0x12b86a2a8f9d72f1de7599f111154351f185e6598e74f51f43e464355543d1544c9b9d8879a643cd3aea76db4accf436233306d3bc9536ccf5788f9eebf33ceb2cd2e1b690a1a910fe2bd3f244613b90e956989126d46a7079c8602878ef49e568a96b898cf3bd0f21f1544e765ad3d5555d24e959ee77a8f131de59a570f9185f52b5b4cf2ce647799e95554739c675a26699de55a7667d7495c36228b099c4d4f778575551a58953e1e93ada89d353395a7e43ee25355d44e4229b2f5661a5c56d4862a4ac2cd1334ceb3bd0f16639ccad216434ceb2c8f42ca1a611b7224bd3348d53bcb422ecd35d2751501e8da59c8d56227d23e21edb9d8ef455711ce6d9de69c34beabaaac865e164ef4052b0cf89c86460db2a8ea558d23ed7622b5)
(k 8 17 0x25e91b0d53454a753c4aa9b2b2fa6dd753f5245f4d2d0aba4554dacc34b5029db667a74b243d3f44d1f314daaaa92ae889b6ca733d2a7585187f5f8c3579569d12ab89a6a4b155d7796a2d4e729ceb3be1b113124ad534fd2a4569225f7d5361a686ba5a97914e61db495a266d9139eafa96dc4beccc36ceb5e6dabea6680a7a955544cc9dbe92a8a8ebaad245992a459b62cc8b36da67798f5d2d428dc6a396a80a670d88a84a7a6697ad647d3b4bcbcab2e7be873c8eaa9e8f3316ba5a88093b813155d0b50e49b80a2a4bc31e032334df47b93abca464052744e9a9ee24798f797a9aae98a9edc54321))))
(br 76
(br 104
(br 88
(k 7 14 0x958398f5274ad4789a1a49c73368e333c7326727878b4cd53b1cc8b24c6d8aabc7aaa27595e26a9191eaf9383692769544e6039d45b667abceb21d0b24e2a9d0919e6509267ae653b07b5112f57a169d92646d0b24cf51ee4d4eda4fa24689a3e75abcef36a8c2bcf51bcea36a6a97)
(br 138
(k 7 16 0x43d1b53cc73acf70af29db6429427198e7bdcc51d0f3ded357256bca8f1f1132fd0f3dcab9ee6da925f9f6d23acf72ea7d206a2248622eaa4af27d6090f53cf70c44914441067da55e592053a194cf0caf7274eb48cd497a266d98926d1331ccf7b8cf16957922439ee51b6e1f3b0c72ae929d966879430b)
(k 8 16 0x3bc619df1f2cc719d699a3e77abc79a6625e3ebf0b338d4657b3c25d2336caf608f35fbdc7b99ec7236a3a869592752c379274ea8c8b17ecf91a5e33cbf21cc17b88f91ec310a91afde633cc37195b21c1cd3a6395e43b3ce35993312f578a350b8cf76dc3c5995e638b33ccbf8f887accab2bd9e19eaf305c699863a8c43d2b91abc57afdef1310f4ad2738c438e6b348c55a4eeb36d4e1464ebcc8b5f85997e91906852445391e3b913599569d678c32ac9b44ca3a264e90e59bad2b63851afdef0b25a2690a42d3b33d235652da88544bf91abc913aa4f0d)))
(br 88
(br 74
(k 6 14 0x2cd353bc9f3ddea899d66d936c133c1ee7389936d31ce8f90f47d7e1e6a3afcd3278f73051f43cf3938e64359eaf)
(br 134
(k 7 13 0x2bca325ab516a17e679e6af3acea3ed444b8799d5515790e49151579b44da76479063153b4b46912477104ea2bcda3ea442685389a51bdd0f25d261e639a5e438b26d0e68aa1e939f44d578979d8eb96b04899ce38d2b7592261)
(k 8 19 0x608c2ef126b30f5979e69f0db579c6759065194e4f89230849d1f34cf35c52243afcaf4e915605691cc2fceb93a2a39e649f3e9151d77142d275a99e1cd133ac609f48759964315012291b43c612267ab6c17e9d94eaf3ac9b3d5b6452268aa168b3a838a3e7a9143aa167ada65608a754541147a714f895a16b52c8751656614675b6c9f2cc591de498af24ce74ad0b404776db04913ed744ecab245de136af4eca16d99e47ceb164914f843a2a89a3ebf23c4557eaf33c7a95e9f4e8ef3ad661d64dad4b32689d47c9f087abc773d53ecf3acb31562bd274edb659b042bd275e5b67a8d347d7e6793e75a44fb350af2adde3bd0b538ef1df1324d0b4b5363cc87d3cf70af6d9df2342ce74b49f47d7e26d666d)))
(br 80
(k 8 22 0xc718695204b3314619ae739ee62d4479a3e699ce6b8fe7b98e629242acb329d8e6294a850f739ca79cf79638c33d4852cda661149434329a83d408b235c925750d30ad43dcdb35cc20db34cc3a7a567ac04538fe18727128f748caf1e9b73d059c6c9343d0b6b9a628cb334cef3de269187721d2b759411df797a8a743cef61a1a614a85a4f5155250d34871a3e809de8acd50d1ee639de86a2a61468639564b9bc4ddee619c6db24c31e02999c67bc4c52e5e9d93ea3c7c3dce397a7679c3c8d9ee7a8f336ef29391343d27cc91340579aec8c24d2325d6630c8f43c5b28c7f3dc976d89392eaecf52b63c2cbcc5424cf750636104e385a2b493a96912b278c293a2a592168ad24a8a2b0d268b331c1eb6ce72541b6938f52a5a4f542c627521a189345c68e9da163dc7798e7be65b918f799a8c7a0c54fac1)
(br 164
(k 8 16 0x39cf74cd5d0ea31c9b25c9135d8a4bd0b4e83dce397a76a5df50ba890b5466b1b09d8593f27036e5ea9afc5f966d72d4305b65f96af733cc78d8a531c99c2cf79393f0126a8593e4ac4f966f339c639a6f780c7c2449762a4e1830b4cc09397e6553bea9aaeaa242d4d54571bac6e0296c3493a9e4dceba38c15767624e8f91b9bb066a4ec6d9d6a1a7735576b2664915d4c74d41e6a3a864ec9cd34cd3bba975aea36c1a08c74de1715)
(br 180
(k 6 13 0x4d49aa7479a6a739ea9dbdc1eef330e6a979ce9db8c9da5ac52ae3dce39d8f757a5b1325e2be765e5519ac3c959ce9d97149e5a4ad597a87bbd66b0b0c56254154535ab9515752757a5b0d)
(br 188
(k 8 18 0x15edb3cd3d34d5d0abc065e35c49c04efa690a1230d31cef3cc85a0b0273c6c51d822bc31ccf294db579270197b031310f60953217320f743d4f639b673c06ba2bd4b778b536ca728cf321ee7122af1d6719de87a96c186c8c09f57aae779cec197886aa2b8cbd332e673a6687b06b25c50da0c5473a7e29ce760b030b1a67185fa7aa396a52c2ca59014f6ba529d7236390b51d7d9f92351ddf1f18e698d7608f738d4743c8793f1517350c9be05478995151d4f25e1e91c055e1dea7bccd751c9127c4bc3c4f98e87c54a3b8c34e2631c9553e16798bf34d4f7bc063f3515e51d0f608609a70b33ce726b0f0f333e6b235992243ceb4f9231ce91c6dde3ddb6f52169192342e1b2d)
(br 172
(k 8 15 0x858d73dcef3ce3e4f1ee99a16539cc9749c43d33b789547d0b39d2d939354b8b31a50baecf485b14b590aa590f918b9abcaed5d332963dce31a6bac189899986d73ccf738ce742e4e57459ebb352167996699a7f998f869cd48992edb48c04b7aba4aa9626b3b5ace356c9752d5d87863c7e1642a5b5123ea89224fd4131d0f18e87a66931b67b97322cb327de6af47c63a1f3b0f327d5e48b9d0b2e247f32c4cd5831510a7b9b636cf342c922d4e22466da16bf1c6559ae85ad4c348aa30d)
(br 204
(br 150
(k 0 0 0x0)
(br 122
(k 4 6 0x4092495a149126a48d358d9278793f4d616c1)
(k 8 22 0x87cf49d31551282a9a6679a462af353dce34ad3f54e4e48d53ae82be1ea3c8c38e6b274cc9abcd53c0c047b8afa8a4e2bca79e98a4bd2354cc757431d2754e478180857cf66b1b24e3be469a934404cf57a5c2ae732669715e9ac9d5d8098b0d0a79e93a62a1a6922662a6691a8e86a1e46cf335d5360487b035d808cf4ccf73cceb3bd0d4ba4c5452715f3d35cc58d927246a3c3d5380b9c9790f51d6f54d8225663b05cf0b0b331e1663c9f5ae5ea395d9191b42ce32ac9392e9d5466a1e67b93f54e27351ae5aa9e48c2c3ce4f47186a3aa689923231ee4badf2f80c7c899ee799d64d5511ee8693e3dd5d504f327e5e14e65234ba9f66ac15792f10f27e6a3be5ea3b04eb8f8a89413bd4727d82af26ceb73a171511f5465e738d726e1611f7b9ce85b1d2b9194a488a0d754f5461a85)))
(k 8 21 0xc530d152d487a267ba16a696a8ab048aa36a997585a5a4055351cf72a6a39ef0bb687ab067a42cefa6eb48aa7a8091f49d1544c46aaa6b8d33d24eaba3f01618e345455f0f015a880aaf752161e8d747e035155545b58f742d1fa7844d559eb068223e7ba826dc05eb350c73694f3de6a5a8605355153f9ea031b4b547314404f74f66b1f2569a9ee6dc2ca58e67bc4c9aa82859cf156080ee55cedae67c6d4742c8539d2d1466998e779ef1f216a0c54eb1b69aa8e7bc4c8fa94c211a3acf44fa749a8b54093f15315237112344c96c2e7a42d1327d8a55cb7a971f3d4e72bd2718e6da36939cf8180860c2ea242a542eab530cc23cd3548d0b49d410f7a3a36a9a4e9b8f738e7685a8315608859c680ceca6d5c8799ea9a46af39c85c5485a8a5b0d)))))))))
(br 164
(br 104
(k 8 15 0x1ee915c46d8d2a9956f32845a91a679c650c443cccf34859942f35c45a91a6085f99e695c52250c2cea1567599e5096651bcc186a75d98e5b942599470b1c8759b6679de289c6509d421667a5492468e623790f797a76678a796a65a6655c9cc72fca797e99bdccf858d6da4859c6679df7521477db44fa3e77df48fa175588a7447d554ad5385a76a38c17984de1679df57551d53517121ee7999f1b2171f9ad445d4c18594b2769babeb4bdcdb9a8859d74b51cbf36e223dcbfa092b51c509228599ef716a4ed22db484d315)
(br 96
(br 52
(k 7 13 0x23688a3e751b62466a9da6608bbac843e97e5d91edb2d67bb1e164bd2742d1f51cbb4ce229d0f39092f42cf339db67b8f763a3f010c785a3e53d3388b143ccf74d4aea6a8d116a11f47ba663eabb278090229cdb2baa112753a058a5ac347992b47cef3ce96a3ab249d3351d0b4ecf36d879a9c699b6b5575ee2e69bdd5536764315)
(br 168
(k 4 6 0x2aa8a9f4b5234aa85ac2d0dbe861c566a81)
(k 8 21 0x4887d4a91a5a8aea76afa54a12d48d0c72d61699b9cd316d57636db12246b8e220baaa8f342d2a4696b2105a9a6b331d6d85c444a92246c7eb239cf72d4a1b8c04b5885c851fac90b1651b0b2db38e22b88859df590bb4ccdb4a9de5a9c7112fa759de71a5b7114b4ce2279a8491bc9d446d473a923412042fa53cbbb8cbc30cb3351c696d05338d91f102b8ab290a3f4f0d72fcc72cdacb8cce161b70b47c93a3e63bac5b97e8fb8ca3bbe229d1861f4c327c77a3e59ba82ca976d13e912349d96eafa8ea989f47cd7b595f61936815e71217e592f3352d699a8e9ddd62242d1f3dc5f9ef6d0fb75b8879c7ca7abf0b2e733ac840e25794cc85dc68a0b35f4ec9da17594deba49c79a767b893bcd3b3dcb29bd7449de775a0c54bea2a42d15ac9154350b5e7125095f4ec752ac7d55622c5)))
(br 80
(k 7 16 0x27e29edb38e5e79c6c8d9ce93c2ca0a6b1515f52e5631e9f1f1b62568b1f49d30cb5b48b5175224a8579b6699c7011b6719de48a74bcb14244eb57d3b42e9715248699870110a7512771a3e85a8e99a7461c542748545586912cc4485aea0b5c2d3b4e9ee29202b54ccf3574aed444d9c64fa8e79de6fa24e99a5abeaab0b216799c67397d97c04c5a6a2b21)
(k 8 20 0x1a6799661ce9b1ce8fb5d76518b361a54979967194f4cd416ba4e8a93e7ba3e9d17d444c350485436d2a52d242cd33dce324ad44d61aa085fa83372bd3f4ecf749c6dcbcb533e3642e564f8f746cf38a92b1e6a59ee9f8f8bc8af28e02953bc33eea779b65e6faaa92b36cef34946c545430d7d555de8591f454ef49ccf34a743bccf47c86926f29590d2ac9f33e023bc694e8492fc34b62d0d762ab514a778af2fccf17e57bbd3a3be2a5988a448f88fa1b7d455353cd03510af488f330c618b230d75bc847da651c2d3baea452a2fb4d2d699a9f0b2fab4ab28aced3a5645e5237d2fa48d354a14442cf739efa816256b21))))
(br 172
(br 168
(k 0 0 0x0)
(br 104
(br 88
(k 7 12 0x552d46d0aa369265a90f349f439a4e9d25c952262ecd27a95e1caaa47caf25d553d4ea4e92b2115b51cf74f5351e64a9a6261ee9691e4a94e693d4eb1996549596c9e163d4a725e53abc3a8fa4aa26859a61f69)
(k 8 18 0x90a5ab51762bcf3939112050a469835b4c329c1cc7f22cea444fa49e645fa14a6aaacca35351887b93c7baec3de26859cc4ce229a9e62d4bf8fa5b27608a59ee9ac4d2d49c7199e43cef3ae8f111967b8e6a796a53c2ed21e7754d48f9969da5b0b90a7447d5724d7660a9a5365a578398fe9f0e66f24c5d8e6898bf32d0e379262d1966184121c351f57681065c3d768d06327c85a1cf365a3e2eccf2d4bf96a5f272bd3a42a443dcc73bdea5b462b4a4e5bcbb0f52757569408315a50a32b1342d6a5a5274693b4d4799b6aaa6a575899dc3c99a7e9393baec2d233d12389aaa879e624275234953cc850cf5355e43c9743467a1e77abcea5aa46f216ac11d487a148d091a769aabcb587893abaa724eab85a441890b48a5487da67a69))
(br 96
(br 28
(k 7 13 0x758e68115e39a542e92a9122a93a74399e62be4e274af1b691205355d8af8a8951de91ae9bc8aa27411024e93b38cc7445d65790b4f53f3ad1138cef48a9c3d54f20485a1e93cf52a0e73b22a9398cf34e94f4f4e31dd22c304688a4093a4bb6cef9998e1568d2049d61887a42ef31d4e69)
(br 52
(k 8 18 0x3cceb24f0b1224696ae71cf150b72ec9b276162aef749d1f136f316a5bb9e2a8121e9b8939ce9b9370b4ecf32f70f3dc87c8e661623e95f0f13b7bc8473c2e9e4053d314f74550bae91339cd725c73c2cf724e85a2273c549ac3d6a11e9d26caf61b6c4ba3e9eaba102b5574c389a6652d272bc978791f2bc9b5f469956aec442bde655b9e2aef27a35d2725d3a62885ad4f753cd739e2a2d49729caf8792349e02c7)
(k 8 16 0x1330e648490dbd5391c0439d2db79eb0b2171f11342ede99c44a7a7653c3c7791f3cd139faa613a80a671144ee242caaa9f013d64242d139ad2c89899c3d2f3dd0b44d4130db639c8730d2f47cd73dd0b44e422548fa74b144d419aaec77a7e858956da429a91f4cc6d9c699c453a1cf2131d3f1ce71cd603271e69a9ee859131b70fb78879ce7bb6d3529d7647ce72d473cd64f3d07d22d331ce7ba4e7ac2d11588a596b1f153739a661c8d2744459a7e43a227ac2c69c4ce33dcc78087539c919de89a5438e227ba049149cb59ed741ce57a7ce33bcdb42d221e69347c3e9c73b4e89ad5c87a6aaf4cd1f1a67b98e6d9c73b1e66da669db9c9d9cf0bdc871ced1f1de7b9f4e72bc9a2bc9136c6d9a6ef31e2315)))
(br 88
(br 180
(k 6 12 0x49ccb34cf328e4d9d693a5a7ac2cef09aa2eba4d56aa0c4c6da7a7796b2875d4f47595e65d3d353bcd3152264fd473bf325aabb1115d6d8693d66b0f)
(br 36
(k 7 17 0x85a76879e689a2ca745442ceb45a268ac8487aaa90a2aef0eb25d27538cf4050f3ce9e44c9142cebaea2b0d1b65590e369bc5b9573522a4b8974551637a7442d166d8899b68b4a885a2a89a2e6abb15e438af4e86f22d4a24e898f35793a699d68b4a86d9e6bf20c951dd2234c759b6af5396440a6a097a3a1e75294812461a21a77a6a911965f9dea5039a2a834f9c47515e8aa74b2b5)
(br 144
(k 8 18 0x4ed331ee658a7a66bb28dcf2317e9fa66f314f2f1567b869739e7271e71f24e5794ab514f2ac2c9e6a72dc5dafce32cdce102b528cd31ee5aaed962ec9fabef7136cf4be761764b9a74f3aca71a671ad63e1224dad53396c2c246e73bcf7488ef574bb579d60f4cf25e658d333e1691ad4d20d2e72bd5793c344dd1f27cef55cdb2bd275a8cf3bd1f55d3b26e93b8eba42e6713173ca93b4cefa2fa75aae779ce79a6c93a2699a3f7326b611a67599677d3cd3150d22a93a53bd4af8c63bcb36789d9e636cef3494ce3998bf15e4e9df4f33b5d454693e833ce33bd22d349ceb28caf5389529dea39)
(k 8 16 0x9e9d671a4485a2aae9e649e2616a4babaaf8781dd5e8a9ee8b1bca72d42fd3d49e1e88a26504f78a96522db2ba8aa4e7a92e48c88c9cf74cd0f47c970d31548bbc5aa828a9131df1f22622ca76d9de0f45d5a9a5233507d3696a12e6d2d4d208b29cda4ae751128289a165396b2d49d151a657a4e3acefae92e8a8750f49b14f8a8d56a6948c344e9763bc3199e559bc9a85d49e1aa71b677a2a8690b9a9f522390eb3cd3a6994eb3))))
(k 8 19 0x1248510a692266b9666394f38d3d618c73dd417a88fa5f213cc90a27351b6c314ec734a749ea1a3d4859081e8b73ccaa42c850d34a944ece3555276557d90ad235cf738ce72973a2950a9ead412a4bbbcdb32cbb9e88795e5f956db0b28fa7a4d9275f95657bbd3a3a85fb6cef8a843db71544c9d2056a868a50db4354e4355345521a7a829992139d0d719359eaec4f8fa539c6cf09536d4e4568222af3535119990b4449528caf33d16bf0bf22c7753e42a99c643db686b0c6195e45d7422c618bf45a3e9d9089d4097d1e6739a79536d2a2fb21456a69f885a1e89986db204bca3e9d2566a1a73536d3fae8a54561a69216499a67b9ce29dc65797e3dce339caf35d3e14b3b2bcbf86ad602910c7b4a1a14b0d089a76af86c4522c5)))))
(br 104
(k 8 14 0x89a772f0e66d9d646d3b5a9822d4c331d2f50c2c859d657a8e679c7111766792f4eccf7ba8e4bcbf3acef33cf7898e333d2f879272accf09b23dee6d92753d9e87aeceb85ac4445762fb0ba3867c450b8787b95e4bd1c859eebb16257c3e6b791474ad0f4fc95a1f718587b98e5dc4c95c2c57c3e6a21e89dc55797cf424cab5da1e33d0f25e889067557820dee67a1e7524d2e24c9da6c9725e858af889d4815a90a3ad373bc97bdd0b43d431508d9b6bb22c6d53956608ef50889a3687aec975890af3)
(br 88
(k 8 17 0x5ace353d2b27e93afa39cab3cccb29cd33de561d55f5c4a743db70b12b49cdb858e72bccf36e2a87a27472368a95d8585d9a70b95a2636e1f3b0f733c85a2a67d3cfa3050f53cbca3a2653d4754d3fcc8eb4ed1343cd3ae99f1122297a76879e6ef21e9390b43cbbb58659a71b445132172b1ee658f74f4e742d16bb17669c3eba51d13574bb43ef335216978a53ae8e93890ae29eabadb8a897a76db33e26454cf44d0244d2b2066a8891325e679cf15445deb5)
(k 8 17 0x4b8a744c9b5d90a951215d98e8890a86a9485a76889e69d08b25e9aa22a763879a6e8d9b7214450d2544e94ec75788721a186ba7d0ef4ea9d6e24280b1c80b4c48616979e69aa1e2ae229d1014d47a4eabcef61888a5488c355d6289a984e310b90a74899ce779c688c550d21649a26618af71a2a889d442d1bb895f9acf56aa10ef9791b4acf79da8e898978789d14f908faa12ae1642c77a854e274d728426cda4e942db11ac713aaa98aef8883dca79da4e8598f015e51125e77cf4c5ae85d0bb31d0b43e7a309ee8d1f430ca7bd8e67ba766a12f3de02879e6a14d61a1eea7090a0cc518e93a5f0b43d4f3d12d53863dd6229d409354ec9aa5f3d51c73a5a9d88b4ed0640c2c40abb114356ac1))))))))
(br 140
(br 104
(br 162
(k 8 17 0x41cef22a4c9630f20e1de6dabcc128ceb49cc74f86dabcc128cc71630347e8e137035d8eb44cdb29cb7162ef6489bc0ce33ad1f0955893aef9c8ef40d373ad5731cbb2cca750c5fc7e572306594e6dac4b30cf47d4129cdb5250ebb3064e5f8c9214a71034b51f32e8e1931f49e9a9d881c7c53c9eb2a0a746789529e1ebb1de54cef29d4b87b05863bccf8985399229e7691c7dd6f31768094e5785da266114e34b133d50479902a0c052a648c131c6da1ea73cceb4c837a46a3aec44d7e4aa7f3320679c04a59665f95f1f332d08779d7934ed0fc4cf53a0b32053a5dc4cb712a4cabc9b678952769b1de75a1e9d11f1e53975a1e5ba7e9728e4acbb9189749d334f4bb255b6648db878955babd6317)
(br 52
(k 8 20 0x16e9b0f25392624edab48919b655a3c77a6c874bc9329eb21c65524c7933e5a1f479a6abc11e49a42af5d9e6eb13d25f595355e4ad4d75a5c3cd2e5384b9267522e53a0d2b43d5e3bd03454e32ecf34d8c745c4ba464d926bb4acf375833976959e6931c69597699a7aa1a2a9b89ad49088f5946230b241853d40497a3e7194e55a46acb0c71a6d7612f5d996ab898ac8e33bd7947c79a69d443cef36ca747c9224cf33d2fa06aba9e485aca7a48d2f4ace3a6c055e27a30aed2b14e3c91649bcdd62bc973ad2d2268f9d66158a54535133acc23c861a9c9b44ceb64a3420236e1e95a2aaf978af29d2b36cb18b820279aca9aaf4ae462472b759e699)
(br 172
(br 117
(k 6 11 0x1071238f91f6392e25e5e83a4e9f12f2ce81c8e3e938956384a9632f83aec4bd3a5592f48d624cb244e98249d624a93213a4292e4a9624cc7d4ef3)
(k 8 18 0x28e718c758c5599e6dc9d5f111b671c3cef1df1f41c65849932cf31e064fca38c15dc9dc649d036d92747ddf23093a3ee3579464b97e63a1e6d9df2f20e819de29c9340d0240c41bbc2ec978393b879df2f13b838bf819df234e8404755781960916429114e956712023a9824e90a810e3979b691a063a9e52a20687a7471648839df2f47d031de42a066d90120c9f22dc7234cb0c778e333cc73be2236c9fb8ccf31c9ebbe462ecc7176a0b3c2655ea0b6cef97c4c24e4cabccf16e4199e4f977237198e29693d1c9f32497778bf246c7246ef81a6c2eca32cca72659e81895274649565a90a59a6c991e4c10f2609367d9397e1275990ea391f5195647d2149d4e9d23e81b0429d3a10a814aaed8617639a4eb3b3cbf3be26f3))
(br 62
(br 168
(k 6 13 0x3bd0331c71a368790f6da063bd0736ce3918bb305e6c3139978c948c87a06db9d86d99f234be9eaf031e2a4bade9f1155792e63cac8398e57aec8f97658b24b5ce65e15f1f3bcc7919e6eb)
(br 164
(k 5 9 0x19e33e230323e67bbc5da02db1266797ef309d325118fb02b68ab36cbb99bad15)
(br 166
(k 7 13 0x9fabcc73bccf2ae2ed395955797a06e319ef3206798f38099e2ec9771b0c52d3f8ba068399e2d5e630ccf7798f3b06dabd5740cf32ee8e2bc9751d394acf340dc62bd9f2715e6092325dc6eb1634e53f618aba9664a472f50d374e53f758f34e5719da4f1f)
(k 8 20 0xf32dcc0b328d91a6095e4a8afbaaec3ad2f1e7275a91a2cc8728d034c87528d2ae325e8389527e6641e8e25eaf718f325e79b8cc7baa7486a8e0a3c4ca321d3a4a93381b6840e4e9da7497946af23499b2b3c2349dccc0428f2fccb024c93a51d83150cac4cebb2a7e8a89d93aeab109db3d012c60633d3377815eb12149d22cbb89986a5a1f111375e4b357977237193b24de645cc7758b733c8ba8e97a1c71a062dc8d325de6798e40cc74cc4c45d0f8992b97abc978e343d433ce2628c79b191a31c9728d32c30ef91a8e5bac664cec3bd2758916ebb2875ac61a44d3b53ceb5049d9d64ee83238ace4454b11c68aa9f75a0ad321))))
(br 42
(br 192
(k 7 17 0x14926c8ba4e9ba823ccab2ce768d91749dde71a0e918ef38e224dcc74ec8f29ccf38cef4d8c741cef286bf2ce269d14e30d3a1de814da26505495451ac1043a06264dad41c44286b2fce2490779d4a330e22918de96964a4aa2c94e982af)
(k 8 20 0x18926d415c569545394442ca829092e30ad216a599c84bd5e7596a3f8c441a894726671a8f6d11125d23cca42b4cf5410959932f3cdd691d44e2b152475ada11eaf26c88a465fa8c973cceb31cb39e816622b19c86d98f3b48cf368458baea2a49867927aa0899ac51f22e459de53ad33d1e6539675122258d04c7758e3a491f3bc7729d9233d3d505513bd362cc9b31e2661a043ad133a8e24f5692af51524a8a4f1f40b0426ca2539823a97e588ee10e5f944c117eb11395259288996753586b308889ace229d024b4b1184711dc9ea5a308eb30ce26bbc9115c481504cb15f3913e40cb4b230c9b0f643abc88a4679bad1e1bc811c679a272359a7471871359025052d324812c8870526f4792320566852028f9928d))
(br 182
(br 32
(k 8 24 0x7124c791764b8fe5f94e4d9d642b1a51a7e12cb392e5f9c6779d71117e53c8cd649a7459d6a810ee5f94e4d875144a31847f35902c911124d3a3cb043d97e4d8c9184bf359412885fa0cf325c8726c93388ba062538c29fb24ea54502b10f20d6af3ac933a90215e7914d35a5ac131c9332851b0cc742a647999e5d8eb3cd623ad0fa8a54799d63253f4bcf3b394932b67968b3992a7e04b1a08eb59ea39d0872accf388f25450224e40b3ce314f40a270f3cceb4e89d609922768da2675abc7193a79c3d17127579464eafcc733d323ad62b31262fc618a7759e767206799d6b34e89d1e5821d6398bf359669d205621667998e3cd3b3913a31124eb3053259097579d64d962619821c6af28cbf2acc733cc12c5330d)
(k 8 16 0x9ea9277a02538ef49a0e7199e43d1741cef33ccaaf1668b94eeb31c25e49b0c7325eaf26cd633c419323dabc9b1e687a46b389849b0c49a5eaf26d7e0526d0de14a7e612646594e778c611c631d8f33bceb37a7e594381bc93358831bc932c88724d2f38ceb47abc71a1e67accf29d0871de9b4e84bc5cef29dd60ea24ceb504b29d17143672a0aa26d57824c93a3cf2af2eac415e75964a096e14925493a8eb3090e4d89349c8f3ac8722e14a6cf2b5))
(k 8 18 0x1b677a2ec32228babc799df1322e79bac53d438b96e13b17b2c9c33d86899d657c8c4291751ce33cccf10f0724ebf4e86797e9d468eb26caf5a89eaea79d0d2a86d041e63cd472c85931d929d2d495a0c842468b99e8092aaf4f5324689321cab25c9b5a93b1e65f9df1353c64c9c50eca8ad053b390819de75a2e9d9e76523ea1a8f714e9824452a214cf274654ccb4a1860ced27182eb58d2d8b92d3ade74909d304db2552361836d3323579d751)))))))
(br 76
(br 88
(k 8 14 0x44c308f2609d4b8a74a8a726d226758a3a026d0af609670a314b5106e216a36d4527136419d6388da599e61b590751c6b29505f9366d2555e21a9b44d6a4e8b5759a45195e899d65a64e24e9fd1cc89838525571436b214786ab2c127682276af20e4fbaea22065fabceb07ad31275f9669d9c9f448ceb81a56598bf25caf6d91f3ac9723e57e262e19eaf3ac41c9f45c6d398eb4b64ea5b043ad82679852b45040c73a687352e8a40eb21d6829560860a557133ca33092e3c9b6f5)
(br 52
(k 7 13 0x11639a749710e6dad5154349512a42a7e558da3c90322c2167259206919b4950f22b26d9252a2c87ac32465347181b3d5e11697b0ca74e8a734d8a4e5495645594e69a562bd3d6dc5c93b9c93acaac8daa7c8d8f01)
(br 122
(k 8 15 0x14d5946795648d7e6195949d45524534db4ad2a369e581206a4a7e95ce55e48d3b4acb343da6565495c4614e53b0117e61a5629cab202b34ada62730157867a8e6140c186f24ea06b2ce581b8881ab6a3a754d22565406934111748cb3c0897dc5172e2a3b024ad0451ce745c9db8cb545308f228c4964a045bd0f40d4b49d474a92f45d4740ad23bc4fcfc972669da4671c0eb229e99a972b4fc4ac5e8a10240eb2b4eb65a4ed0345c30e2e739a7012074728e81b8e9227d474ad2740d171debeaeab296540dc6a3d2682c1)
(br 162
(k 8 16 0xc70c251e72c0ab2591174e8f26d9173e95e46b0463a2e9c89231c85308f215f1760a543047931e029c92a6d13e95c8c1e461c29c47989d3ad599193b48cda0a76dcec95c8d2b5116639d034058e39d4640471604315455e60d0445d2336cf35989d4045193a7d618b31f4611e4808c23ca958a648a347c9545582810b38098257aa22d699b0461a0e8f89d306fab2c049ba3e83a7b519d82746dbec04206cabeb062f49)
(br 82
(k 8 17 0x4288b53d3a7598e452bc1ea550d0db40cbfbea9a276cabcca79de63cbee23cd3b53523868c730ceb4a9843149d9994738cc54acc208295a2697d9672a885a90a412bd59868606fab6ce4af4a981a4d045f9c661917505395a97139d8e6d9175c431ee230d3b39e9a4ae826107a428e7639174eccf2155e5952f5a93abece4b218671d345a987655f43296a1c88a79604ba8b5216cabed469245ca6ce55112739d8e6114f5798e794ac041cf0133d0d6392e23e81a5a454356a404b54b50d254f22d230dc53a7113a628e318a71a7a8f9143d3c92d4f4f335cc235d0f16cdb3cc959e7231e691c0ea20d751d6a4a98b0329cb336c5a93b1748f0238d2b29cc5a085a93a8f9841e92a7980899a1ea30a74eb1480b1dce20271acc619ae8098ea726d0a81)
(br 62
(br 156
(k 5 10 0x4bcc919263d95235345c46d276da62a2aa6acb4114b4be929192b01)
(k 8 16 0x16491a2e811c644c34952da4090b711a952c491e52a40c04595334fd75808c551cbab023cc056d2152a39cd73246d96469a266d9b495c28e218e9d18a35d4653b0501409151d46198e9d303012d281b8a1b592ea6da2a62ab225ea3a2ec0c7c6dab2d0b62c0ccc93a8e99ab2c0b149dc5582606e21b66396597aea4aa9a8bb0430ecaba907acada939e4b692a9baeb8180d24c697e429124e98e629495650d8a8566ea75a2b492550de48b6aeb3331a51edb4925523c085197e6dccc95a8ec52eb155348ab12a6b230d28e62a5583411de87a0e434db53ca59b73b4ac6bcdceb7986dab2c32bcd73ac9d9d66d90a648d73acc9b8914324ef9d8c736dae144a3305d66d166186a79c71f3ad468115e75a543bd079d8f32bd07a78c52bd6f75d265e30a4aa1ac325679a0264abc959e664bae4751))
(br 172
(k 8 18 0x16912f4fd47609648f936538c11e6026d053abc9b1b6d76084d18f013c9d74915e41ce74da2675e043ae924d91a368c43cc8c6086236c4918e6db04b239c779b65990af31c6a3a032fa48a717e75224c518648f0242c052a410db18f0148cda28e9690a75a548218d44134f21e482c0dc418e6495751368b20dac931cbfb88b5114a8a027595695209c422ac122a454624f70241a4d049b98a2a2cf3243c904e293c344aa1e4e8c734c6ba756662835d86db324c51d6c753843cf341b0d133ac6db5d6a81)
(br 64
(k 6 10 0x50431cdb254b3435864acf339dd7511666392e4e8d718f51518d75ae0463a1a43c752147f3ad2744d6a79)
(br 182
(k 8 18 0x171435511e4a889ea8e6daca8a964510de6499479a4949504da225274561a4552791b0424b02a88f245cb331c651e4dba489cd9541368b54f47960459b8c0460aa20b3b2a47513684f4db0ed46e2274c745cbfa0a5a35ceb49e1a61030cc73ae963995e8aa7497b8863992a3a475136a82869c46d981229824ece73aea25047131c24d668b98e739d6649142fce72be82a6a7275a5a590af779d71fb894d27533166639b63cc05a11b6bea2f81215713ac9d8c7a3d441889341a4810687c7cb3619ce579d75116459d04718872be3e3cd66c14a8619d657d447198e67d04c149e1a41)
(k 7 12 0x182595d49d88a1b73b51e7a32b51968459cdc4b8a721b73b47ea2950db9d8db254c7a3d244f44e9d642df571a489d4f5659cc5c6d91351c5ab6e662268bed6721c77d4f48add69231d752bd2b411899e975a8869ace82759753af0b23))))))))))
(br 88
(br 122
(br 144
(k 7 13 0x49c939615452da38ef47e773311f9da9d4f0a336caf27d4e7595933e9ea5a4f2f0cf3bd3f19e5dd66665654ea1a96a7c8cb88b3d1d3347e5ac2c5c186de818cf51e4e1c4614b875294939c4a8984db5d92740c304bf99bcc974ac9d9c64b96e8baed71176cf53c5d903b8d46eb41)
(br 184
(k 5 10 0x29aacd3d2f0db3bd46a395ea712d5da7e40d2d5793b17097bacef52e568ba265da0741)
(k 8 18 0x1171172ef634d444678ba3990e418de5b8bb21c45af2ad90e55305893e8553a8e24994a4ad3f22e4392695c0d3b414b4a69b6ac8bea2259d446d9de59d647d99844b04971a46153860d35698b81666d954611f62f4d445592ce14282ac8c488da481d455e4ad1148c18a8ea8d05175d899a83271e6a0d2c759e67313327e56bb1e70328e99a22a0c5d8218271224694b84ad4ea9a06a7a2e99a8e88903a8b046da5628f4d4ce2e88aec51c974ad7354577413083a8a281d4561625594451706f2dd3f51d2b309824ad2f33d3f25d03ccaa3414ea5424e9f8ab4121e77d15034b453edea5a07510ef53a66a78cfa09854629c6122e5b94eeb4b8cf45c973c840ea296a8acf2dd1716f414e91b48d274cd1343d4726691a364b656a3b9c59a1ee314e4f966f32665ba8f1740d8281)))
(br 162
(br 194
(k 7 16 0x779b73b26e95bcc9fa572315e958eb32c9b49c529824ad5f47798678c36120f514e6766855b544a8d66473312728eb5a672b798af6d8af2ce46a72064bac661d63665769f9a6608c925ca725693b22592555e2be3e274eb184c124e3096e539b6a3982599d6590d2952023068e648c4a3a028fa069a1e69ca1e649833d33c81d1c628b24aabcafa7a57c7f1317)
(k 8 13 0xe74acef459479994ef311f51e9e9994f231273e94a389272dd074ed041e47157903698ef4e8891f58951d7647d83171477988db9ccf13f3bcdb73c9d1341e8223eef4fd2b918c4a8f2715e75936bb2f23aecac4ce49747e2e6d1e6678db5352353a6613347cf2d309730aec9d23eb0b062e25cbb196bab22256b3d975351a0895a672733d4711653a6644e82f323e7999f2313a679a64b92d4f4968657639d828fc5f328114e60877a568b256a728f33565e63bd5340ca8cfc799572b91877a569ca9c656c2b6a73339d83d2745d9de9f984c110354ccf5d9e695a029cee4739273cccf40d39578c6825b40ed764fdd661312a0ac2c10694f55e69ce480ab69eda62e95))
(br 137
(br 139
(k 8 17 0x5c452c819a74788a822f2b3d1ee33915e34cbb12a67abcc180833d5e819b7392073f4dd2b18b2730543a39034eeb74d2069d87957a222e288a747912aaf2d4c5654d212b110d34d5053b26634a7ea5dc5695282556947a74b54fc7912aaf34c9da223cacd79b6cf44f93a2727d1c4b50fa1b6699668b21d4a7918488849cfa65e66829d2c90349c8b5a46114a479e5021848940d4b07d505435793b3936d9412b6d5944edc4d332aabacb792ce7a5954b999392725da94af6798b2d)
(k 8 22 0x24cef1d677c443bd2b53e461de75d3e223bde68b2428a89ba56a5a2a9cd3de6157a6a968aacb4f9194f4fd61889f4aba4e679de9ca7a96ab32f33230a966099540c19eaf40ceb2746193aaea5a7365304952074d3e836e72a5a0771b68bb4acc915e6592681e644ace54aac97d5353d296434127e95aae65a5a818db32d2b40d111476da56819670a24eef2ed2b32d0336d0227e9da9f5950539276a1a834d28291a773d4b642b513d49d2d24d114edb614767a6e5faaf1141e067789fd053995a4333))
(br 172
(k 8 17 0x819a677d3c3261a7792e3bccf909834120f331de83a9cb51de699b679a5e277032069529edb25cef998bb43ccb36cde4cc87a7eab9de86a434f20e869df1545843bcd114bc90a5d6a2a30d3049dc868212b5125c39e77213bcdb53abc9092a4352113a90a2c409163e9924490325cf24a92d90ccc81951868f336cef2de42b59d8b525c8692aaf5392143682a527e778db3be9e0592560677abca5998c153859182815aa82276979e6a185797e3e94b433168f3353479956839c6599b66594aa70cb79a5e6dad497a3f4f06295e52dcd435fd4fbab12c68539b6af21ccb296fb419085ac8443c9f5a9664ba9e7986c9c5d992b89274fd2320e9f9de93ced11998af956438ea9dc850da09e648d3749cf345825d274fbbd6a22a93a7ca8a9696a426dbcd4eeb)
(br 147
(br 160
(k 7 14 0x609d6afa9a666c2e71366da8e6651236c0d11071908dab0abc36d2b3cc4aa4240cefccccccf0f357b7b150625ab7b01bab5238e9a352609173bcda0f4c14088141d3b99b29f41de7d36c8913a65a0539cc92a2ed3333d2b325395f54790a9460a7aa394b6d)
(k 8 17 0x8ba9e8fa8e1c7571b6599df4f51e236d14f51eda274a72bc7952df44cca74bd1751cef3e96b6521e9fa724ed2353cab9df2f29539ad860ad31753ca72d539b2877976679cf234acf340c6da0673d0d4fa38b555d0339dc68fd34a692ab48cf38d4747caa312a3a3eb2ac2814e471a8e8fa550d528b533ce351d1fb6cb4c491736d9929e9ab49174fcdb0c13acdb8b94e99e64b229ab4954809a42ed3fc8a0209db29e71753cc5b493329f32a540861274c14cd2b3d2466d9c67994a8fb2ab4a8e057b9ca538e8e9da2f95b0a72978e34ac5192b819cf473251f11e959c653ace868a72572a8f9a43be06ab9c6ada3e7d27262a563ea3eb08bb4ad1f3ccd2a5a68ca94aa70a5b0ccefb21))
(br 117
(br 52
(k 6 10 0x45cca9c6b2a5e8fcb436d217996e184af485921024ac5c4ab6d215dcf4959e6649172d5774d1234cdce4a8d4cf62e8fa5e7796b39)
(br 62
(k 7 17 0x8fa071120e8f95f2f26e53c8cf309997681e554fcc9825c6a24dd5741ccc8c3173bc83a6e51c0ecaa591746ce7b68b1ae2ef41cf345ce7868ef4de2b410ef979e681a0e1e691c55ceb4ac28ba3f2112657a0673881bcd2b27cbb3263f4d1ce8f9de2bce797a2e1a63c94f6d2de2216a5dc5d2f3becb39)
(k 8 20 0x41d164e62e6d24688a2e791115a62e45a829d1965b984149414492ea708321c9726cea26cf244ad488a4627d23446661cf034fd2b3bc9f2bd115b6821e69eacc8f48cef41d165a85c511b6a83330b325d3e23c9b2cd773d3149ea231f8b8ef27c9eac2a0c5d1245cdb22f2b3bc438732d5028a9169f1b48953859324971e49b1de5396a89506725525497a462bcb7185073be660de30c368227aa6ac69fe653912e618b8592056a4448920495539042284514872908b741d1f3bcb245c8b1e89b3bc8f22caa32cb723d6a1bd1711e578b2b5324e22e8b72ecc226cef27c8b9164ba0c4bbccf2166720aa5a9df85434814484ba04af538af25c8b22ebb1169792e83976779852aa5)))
(br 82
(k 8 17 0x811e54d435214e42759e225764b96e6d9a677a0e8b2066d89740c59779115461a90ad439d07b88ef40d0da886d9a63ddc67a5457d5864221e81a3f7d5b51159673330d3a6976b4ac21766998b7196a1a287474cd1f596722ed3990c5cb89de5aa1a449922ecc924cef25c8f30a7217695993756557d90d0434c7343d395a93921ed34592ea7061225762ec89458d34ba54b792d818db22c3e91f039d9695d91740cdb25e34ccb1e52d4462e6dd3e724e682505de2d432e771713b51d7d38d046f22c47a9c818f29c9f4bb908594b46912d4452fa7a2e4b86dd3e72798691122c9c8de59222b49f52aaf)
(br 62
(k 7 13 0x11741cf339c4ce964ce069cbbc4e97651b3c8da7eab9de8a97545486b06762826d19e48d3f4475a4bee34f09dd95414469f0d28253a664be9e95a88db38c3bd179ddbc3255133e770328287a3e8b8db4369ebba69174cd41455654bc8baa6a0a9a88a5f4f9c845e9aa0ac2b4ceca0aa29dc0ca0a9ebb2469dc54a7ce642af)
(k 8 15 0x699ce6599e5dc5ca72d48386d2050d2551634cbb8b94e1e43c8e3714356b6d1992ca424b915484e21c4da3bc8b9173b22e4f96445a2e6d454f2055bca3e4793911f9d8c6e2750b522c8b93ea6954b2790aa2e93a5aa827111659d1fa794ea09b4104ea1c56a2d4f30db689c85317272609bca74aabc6990323d76539435a90d2765dc8423cb52c92e4ee1a27691a72b523e42750a7c84ef435364388b1dcef4794f1dc6f4bada792729089b21c933c9b42d4b2908da37a7448e2e378436db3936a555e69)))))))))
(br 100
(br 82
(br 134
(k 5 9 0x5045512d2fd7699a3e6148428cc2ac8923492ec513b5d9163ccc739d1f51ab289)
(k 8 16 0x61063e568a97ab3011e69985128c6131477a272a1c6b253d443be7ab0c444b4c24b58a8f8ef9ea02ac8309945d1f6a25446145d3d38dc44bcef30a7b4127a10682969414f6222755932b3d4444e84341c08e21ea42d35654f51113b8098a595b1605754ccc5a088b4fd759ea5b713089e94e3e93a4598b9924964ca830a76fa42853d475d94f8fa74739ae9791730c6129e770123e93b169a30a0d4a7106fa9d316720639a465104aa4e90b0128e9793a20b16b20c29d2165a45d4f1746511723e77ceee24ec69a6984308bb22c492bcd395059b8a167a0934d1951f67691ee48556442d3d2da889d5442eca32bcca4e8612bd5142cf4c5a0c842888b8859da7b01c08552140f6691f4825357d4cca29d5053d316421462227a9dc46720ca3e9444291311486a349))
(br 68
(k 8 18 0x9b25c871f475a26458eb2267d2fc874f89798f4918247a0536bb035cbf4eb2c4cd3d4e93e4bbae2e44c8745d1f6389d47ddeb71de23e6b8628098b45445394f54d8b8f31aedb41d03998f532cefa0860c5c88ccc759de6b9eb41a4aac35ccb2ad1f23d2b1ea5d9569f2fcb744c9b99835d7e87954813d516a31b651860916f324ccb28cdb6b9111b6518c481305360e6f32acc736c8728deaa71825d85054d2ab5c9b51ab30d)
(br 78
(k 8 18 0xeb26caf29c2bcbf8191f23caf2fe4229c90abddef30da89a8228d134082fcaf44ceb30cefaca82a8dd5394f54d90c8cac8fa0ab83b0d4129d8e3aca743d3e2668fadd2724ea72addf2f1133aee21ae819033ae3f2122663a069ba5701a6af2196a79d7215c69214f7d26649d4e49eae75d2429321316fb392ea35cc744caf3aee2bccf431482106ea2be7b41c087395e80d05a95244fd35393e85c67a3e8dab09034ae93012934107d27d0f32d1f5d8d753a06da06dcc8c2a6a970130ac11032c90b41296813129cd253da2c5c778ef39c93aca9d9b6723acef28c77dc49f4fe7aa8a823e88188749ca375db69311)
(br 66
(k 7 19 0xa6a82c0c852d1654919545d4190b32b8a92526ca7d05945e92a0d144552d9092124d645d8c23acd72aa0457936409a41263aa927994715534bb21d174f4ac89290c05112c91525d1115e3792f01348bb45d02092692cce221c973d46d515211a4c28d)
(k 8 20 0x9b14f590fe28d265d93e8b93621c9326cd739d4e5523e4d859bcd1753bd428d2179a5e88a3e09323cb238892af26c972be89a7623c973ab0423d5ef31ae899ea4d9e6a39985197659544810e240b044f9365d925862ec6b4f43f924499643d4da71204c128d163056129aa49eb8d2c2a6983015e5390bb2dc6b80d153d27a9c9ae7aa8b1f8b8978f54bacca08a0b5d1330cebc091e22d33505eaa2a8cc220e95a3e77a1e88a2ec326cf5088b6d0f3cd86738bf5146b4d88b98e6d525eabb1113cd2f6ba423cd861b4817a936a312f2ca0e9e9235954d4bc695653d27aa6926029cac286939302b0a738d405150833d20e3a9de8fd6642a88f588abd4e8d09359936484872ece7538a091f4e48f9d639a727522e42a2aa2409242052124c04a285d9250190a1a38902c11668087aaed4e61469f4c5)))))
(br 68
(br 134
(k 6 15 0x1472ed2b3cc25e88a7696ccc8b5196a28c935b93e3ccbb4454e8bb5c4ac9f4fe22798f391a2e31682eb04327)
(br 96
(k 8 20 0x41154889f42acde2dcab3e89b1f4f53bd1631cbb53d6440eb27aa572d45c88a7a444ab51cf53cd3b0bf81a5e35d133adb677d649d9ea95d153d9989f25699a76a2a4e75bbd3d31d4e534594456a515815a5654f5118be15410a68fa95e24c089d5352b3ed054528a9fa5ea0bd4b2504db9913e1de8f96a3cd2f4ee6663916a327c9d0f37793e63976a76b888c0cf34d8d727cbb4ac93a3695d052f3cca09f5d613e53a4ef33ac4ceb2becec4cdae75a4f41c097d4b62e266ef27cc72ed0345dea45e8b490de25c935a8c753851ccc0f71f23cdb6bad49f45c6b9c6498a375a9c9b2a8e329c4551f1e7335193a8b94ed71466dbac6b9e65da6c6da9a8ba83133e84d94e7d04544c5d36e2ea09668a4cce32dcc708f91ea321dde4f98ea745dea810c745c699de639c6a77a879a9d177587ad0c6b3153695)
(k 8 16 0x45cc7282679fc5da2c2fd0f6d8bf18d0f8b93e1ad16615515258e850d729ccf45a36a898e4f4e32cb12611e43c99e79a062a8c25597ea315147d765185a5618ba66a0aeca330a0421ca344ca58d75167a97a27172272b5d86ba7c8709f6ba56919a67ac5d6e49c9b22d132068db5d7e1eaa6a8b411eb170814be2eacb5ca763a7427c8726d76538a0a5e8ba6653aecab28c79528871ce719463ca949b5b97e3d4a58fa54a091156424663a2703ac9670a1e65295649c0ce341cb694a69c5d2f31e921035452b31d4a6b25c799a68711148d0f81a8c22cf3529471324d02b5)))
(br 52
(k 7 14 0x2dc6186b1f53689aec8b890a6d1335d7629d8e3c8e339ccb47cd75ba7453b144591e4ba7e1168d8fa8faee422a98a4a82f98a3baec97254c214d5dc84614294522f691046ba06739e63ec853a186c720cf2a5)
(br 60
(k 8 17 0xb33ccc3166a78ee61b1c34e2e26cc71ae4b98eb328d8645c8753c7726d6e9d28a3b9ea30d665296e9514a2cd8e69b1430c8735cc7106b227c932a881a0c81a46b338cf31c64393e8552ad42664054d47d8645d64809f6428886f22cda6554d8695951451cc5aca8b491f47189397a7624e8ef52b2b6a9aa2c8cac94926dea3ec44498f580a229f4a834c95246b32dc7326e6679a4c2a9371516ee33148b409013162e12f4ec9dc56b2c4a5a9ea9b2109d927156744991f85aca9a9696423e71926f31af2facd251743496a7b111262aa056ac1)
(br 56
(k 8 15 0x12439d769b25c853d46b9966391124c4b98eb3619ea9d0b2242bb428fa0e71fcc735d45694853aa5121619ae155511ac7d4f93a5a5514854ab50baa2a25cc749a8f414041f48b30d764f89727d1547cea1f6035990a1a1f43920287a8e116af5dd6428e753ea8a9ed0449a2e45e82f52029b049b0c6f506b223e4b9d5017aa7d2a075289134bd3da0ab2590d725d7531e82b4a5a1bc8b30d4dac87ad04933ec8430c975d93e954e8a093b59093599364e95425493598e725cc74e9f4f5408066b29e873211150d0774ea056ac1)
(br 96
(br 90
(k 7 16 0x6da0c9322c8f2ca2e10e539275945c8288d244552d536b20c336cab4190e498ef5920c840937998e6dd64a3a1a6dc442912f80a2a6d926922b2cec554d0a6423bcdb22c8f1e675a4cb27d117a4a422b237a82593e87d4f62230a7435d0f2dc8f49c7f8a92e719d6498b34e87338d4e2223ba748f1d6799b69338ca72a897a2e79a74e323c71a5d111d671a9c878b279a4cfa81)
(br 70
(k 8 18 0x618de8ba8249c848f9266d18426a0419502525132050d24830d456152483811111454d585412688fd35415a5792768fa9f51908124515d936920924d4092a4349521b41534e747cab30830a0526145411a135d4747d79a68bb534d7a8925112ea93b0349594ea65486a269395e1075d9e77524d4790d049090351353498a8caa2b21256027d33291a8247c934ed0145d414a8bb24c9d455024ed17a4d145d906a388f9d6421f52a2027d11f619161cebb23e75404fb211b430ceb3a93e95248c325499966a69d64a9046d35c7212aa68ca1922aa68927d22d0359)
(br 64
(br 122
(k 7 16 0x73d9c8f35d27206799a627c7f35c6b9a6a325d3a51c9527d2743d2b24e4fa9295bcd1753ccca9a7e9da8ea593f39d47aca5aa2a9a2dce791945545532755979a0632b51274acdd64252d034862f1f0fe4190e459264b9364798687a8e12f2b23d4730c9b5b895a7e909f495a66b343c8323d4ee3)
(k 8 21 0x9b3cc5193681a2228c9526d264eb0c439ae4b93a4a9366f09743c9b498bb26cc5888ca3adcea711539ceb2ecc521c979ce919e6931ae61a5d661bd130612cc833cdaf330bb47b0d464e93628c24ce744546d70f3444e751bac9b18a759365d0ee4985da56eb73a1d4e0ba43b02a725c9b2762e5516e8f94e38d1b49cbb24c9741d0f36d0313a4998e8394f230c640d27439034ec4453bcd862ec8f0879e635a8cb70ca4cc525e79a7479976498bb43d3f46d2b73a22a76b85d92a43a74a891e8f9de71a8c39d3f88a46a6a9c49d4b53bcdd624ce320ebb3cd362cac548490d1c4eccc868d72769ab2c7e2e13a771e69340d1145d4d899f4a08879dc934b51f79899cec4ad05477392b36ce73ce4609b35d764ececa709522cc79e92e6db9d2d1d66bc7e2f45))
(br 74
(br 172
(k 8 15 0x186595042de0226688a82ef40cea4e8b763461c049d2cbd40f45396f4d51602778ea444e74e857c049d2066db02a4a227a9d4927d0651755e4b8be3993612e939d449cea799649d6187f1ce8715e759ea7524d4e1b67a9d4438ba3d5273a93a593e8db3acde1916e5793e6547d2c85b9b67d27c3e8efc6964ea1d49f14e759653a07550432599e8c4739e6778b73ae663acde3d4af2ec9b3ad4e21e5dcbd112065dc8c809768193af3619044cca757a4e75a2612e5dcbc93a7aa2c8c9dc4452d2790a7af361a8239)
(k 8 17 0x1a1585475f5512ea9ea1ad0d242ec9316511619a14454e2768fc466686db40a6fa585339682c8e5a10e33aa0251093d09869a0ea28e252f686922964f92f2fa8899a76a38ea4f976a5d46221c6186bb24e66539d424e66610c344cd39989ba7ea4df50371aea9d0a73a91740d3aa58c29fd1d51a0bd429662a4f8907aaece349cea39cf58098a4e9469a13a8098b89686929994d686a23d51f13b6d6141ea75dd56d1d493518893349d0d29e899ea939d43b926889ce7aa74869eb470bb6195e7ad4438d4f546ea95a8ec5a09f44072abe995535171175d8c251dc8210c327c42a49244b46dcaa9a39d092d23ea3a7429cb2c50a2a5de411691964612894e1ccf71227e8398e8ba74af266a59768bde457936c55468345))
(k 8 17 0x246a28a418941908a7d654122a464929a809de5124c499230b6b2514438b6821bc87289643acefa4c440fb814fe8235c9f7a93d13d4cdd67ac444fcbc25697b9dae4bc7d759eb4130cc09eb17a4824e798bf91966ea6c69abea5b590a3ab7415252d5a4b2538faf51ea5653d2c9040b341546fab0946427512f48eb24bd033ac874b51327e2228921a08413a8539793ad64a4a5b11222beaca3e944beadaa2d04b220251504526d0410c3a0a5a53882f5908f529cd728b1744cda3913dc2a8261)))))
(br 90
(k 7 14 0x28288a76b8ac2b4969a4aa2551aeb6a769392fa4aa27d2a28f8faa4c8413a4faa245b5cc379a1e919c7590aa4e96da0acab0ad25a6b24f6431310e9790a3cc9ec5ed222ebaad2719e73d584c241ccb48ce34acf3a89231434dd3f5464697dd642a5)
(br 82
(k 8 15 0x19c8d8b61f4950e4cebb0bb40d2a0cebb438f69f91e611b67393623e889af1b5d9fc53d213cd1732c21d2145e9e6598576970bb3e9e66594554481a3661a0a6636cf361a8c30a5644551166538fa6d985762ccb75186190a2c5dad2a888730c8f30827d76db32c874b9494592f39c8b526421bd69166889852122cc35195420665dd68210e31b2e7a79a8a3d4cb10e2cca7798a6a244d2f25c8718679a8cc2223173ced2292453d5751f6429d14e0de53916bb2dcc7a8863a9d17b485dcf4478a4c245d231364796663d364285)
(k 8 14 0xa0d654534d13176539664d913209330d790966a722c1564288a06c331d41ac92b35d032ccc745d211269da0688c4c619ae89d34fa21d2b3cc40c854dd3b89a7b17a284bacca739c5393e5190ec7292a0a8a8baddea9d019166492758616e99c4ca31698b946538de9b20695926c3a29115250f47c79d64aca3ea4c9c274a325d874d2069da231313a5192e639cea4d14fa0d3546828ba66b30db51b0ca0a4e4ba2e61addea95))))))))))))
(br 76
(br 156
(br 100
(k 8 17 0x7ba3e8ad25794f4c50624d70a7aa1a45d0d454c5a489a9ea6521a3d146f2455139edc43e8f73a91f4e9236285798b1744d239ee4444d234e89d2fcf328c898f8a308f4ea3eaf31e7a3cd6643d0d31d4e4ad0d21e81a6e26e9fa7aa1abe26db31c8fa2e63916eb8a88ba4e86a568f9d68995b49d0d43d2f3eabcbf3cdeed118543d79555919a8da62a1a612569b84f8bf3cda2f7316262752b81889bdcc54cd0386a2b41052cbd4b2fd4f35d598fa766453d5e61e2929ea44895662b51149185553a98ab690aa29ea184852bd4a43489a1a49214faa1)
(br 88
(k 8 20 0x44c9122c9b21a8ba06af21a2c8f244d1748d2736afcc50af5f98a59a5c3aa8a488fa2ce6ad311748c81a3e95c4d272cd7e9d08726eb245eda1643d1e47543522b522626c8b24ebf57a540f4595b4495792e2da1ec7a71abc823ac9b2bc1c60ea1e2ca3e538f63bc8d2f45d5e4b9d62d3681e904515148b4a81046d164ee47abc872cd3a0f327d3b33d46498671cd56598fe5fc4c9b19e5f8cf2fd2f7b94721f351571ce2687a57237185949abc26b1309199c873dd3b1ad46aac7d0d45d5e59bacfad1)
(br 80
(k 7 16 0x1d541255351271d487619f5c6254753d54e3fabc4991253b1cf723e22eaf48c4aa7a978a3579671323ed749d8e1e48b0690f4f54a9033e91a3a8f2af21e8fb4c9707a3ea8d870112e3c83cb1d4ac505926a86a7a611e54ab5)
(br 104
(br 99
(k 6 11 0x30d132569393613695b0d2791a2e9dc0c8fa1e8a88aa5ec32ac9b53bbc08b26e468babe26f712f23e2a47d565994eeb)
(br 89
(k 7 15 0xa755eb69d917231173513d939369ba5e9d9235190e4bc0c26e5e49c8b91b8c49d2f4dd9e4b9c65390f30d134ebcc4ed4f21d2d4de1e79a4e2029ea66af49e267ab6c819364392e15e89a6647a745148f1b55e43a9db679c5c4d48d8fa4e8b916eb)
(k 8 22 0xf69bc4c8b1dc77a4e07d52d2b91a1a8f99e97a8e26bf09aa5677abd2f89a6d17051926aba3ebf4dc7b20d2b23e464da768bc0c518a389bcc9aa4645936e320244e2a4993edb028aaf8bb6cf35fa9c47e5e9192a1dd2350e068b89123ef526c778fa8fabd7eab080a7a99a4ea1c4c91a5e9dc3c9fa469da7a4ad4797c5493c34819c695a7693c7c16c7b3e8eecf11350c9d455b677a3e9599f175792b1fd153bccf2264ab8c35a26458e33e9069d5584ec3dc8d5e9f99f1738c959c70f3cd4e33d1f40ce33ccab4b94b27e86a5ea9cec8b13a4be2a87bbc55a769593626d2b91c0c29e3e978a787a1af336d46c312f8a8a72ad2f4562eeb)))
(br 90
(k 8 12 0x5909b2beaaa8cd48ba2a9ed24b2a8224e61a26b331c826bdb40825922c2cacc739aec7c288198647c8d1fae84d11663994592249b35e6a2cd2f39cf317e87b8cc386d648b91347cc70b32b08bb2c5f0a3ccbecbd4145e1a5f51723e95a8671af3656066a29e61a771725ea7a771f4ace3a4a9435c9339ce33b93b4f86b9945124d1625e89c0c619a7174acb215669c5d1fa48c313ed333c578af3cd1655936d79a8e738e1a91)
(br 99
(k 7 17 0x15e61b6cd733e26a5a1e7ba932f10329cf75265f2b226879ee40d5152d5b3de5e95c7c428b333e0634cc353d4b4ae3e4f55f170ab26d5b81a572713d136a3136cf57926ab85796649c4d1758d8644e3e1471f36c9b4ae0617e9bc0d3f22e4f2324e8fa46e7)
(br 98
(k 6 13 0x79a567ba1e30e466da8c33d1f28d0f618a389b4c8b9668fa561a445ca548d275f94e6998610485599670a4acb322ec334ca33dc8b9ef27456929d)
(br 97
(k 8 21 0x11321b1f4ad2758c8b48c4aa1a4594e95c3cdb22e9e83d91e4b9571f4ed334ad13147272274717ea491355a9e9d84321c9724e572f12f3ba7693a8f2345e0613e819571f44c8b49c53c5c488eb2b7992744d2b5250d7190325ca728a9d96689a9e53d4595a869ec5c46a7a51c3db6af17e958fa419664392e53841b6d3b50d2b2cca7878b31f54f23cf350d3b38d2b29e4e6b82ae6a97a8e47a9691c0d2b8f94f2068fafd3d4ae2e2768ac0c23cb322c838bb6ce3a4a7429e1e79887a9c35a863eabcab8b8bf25d574ac4f956a5c0c55a9e4b97e4194e95c5e3ed3)
(k 8 20 0x1ad3b53c7b818e343d373b8e34fa467d09dc4cd797a9e9ba868f9034de4679a548b2469b29c26e268194f17135576264bd5b879331ee6bc4d031ae2e938db1ad0345e465152744d239588ba6686a7e959aeab49c6b40c938f8f31e697a071f43d15207232472b51afc4552b22cdb45d7e55a5c44e5e799ee7389bc0e4693a2a8f8db49c9aaac8b8b92744e5622adb3dce3a4a744fa064f49b29e2e28a4dc5d2310347a568fc4c15e45c0e468fa92f55f91755b4c2769babd4b8fa8240cab38c9b91a2a898aea5f3b52ca587a2e26cd71264551f35a2eaf5f923435174ad1544d1623e8babcd712723cb23c8c2a544d3a45d2e15d4ce46539339dc3d3717e4fa96959569b94e9d92f1f15e8f87d89c5da6b3)))))))))
(br 164
(br 104
(k 8 19 0x1c7354b42829da4edb224c733cef38cf73ae5e33cf73ade62bd274f4b338cc333c67a7a4694e348ca919ac6c2ad034e8db3cc9b21d660e69ba86a7a4f0129d0727cef5799e639d611ea9a864dabcc733cf32fdef170eb5355949e5a80877b0c3ba4e51ab2eb1d6919ac7c8f97e679ee638691d68fe0493d64f52466a41c41b3c8916664bacc73de5b0b1ee4f99261a0ea1966478db0b32aeca9b98e4fa9e44bacf78b864a8f274eceb8583e8415d53d48c5e822569d93e41a02407027d0fa691d6618d28f8c33ac759948112469c0a466a1b6759ef170c33c922448f73ecd68b15)
(br 128
(br 138
(k 6 11 0xe32d4c928cb339ccf26a4f4f722e99b6e7645c53d6b9bae735a291facabc2fd66839c663c9c5fa9647d0731eb251850d5e53a1b1741db6c313d29e4e98ba948ab341)
(br 160
(k 6 10 0x38d4b15695a97352da9a9ea13af52d4a5cc8cf2fcf734cdb31523170a5cc85794a55c5c9797f0317e559eedb48c6c1864148841b6a6a52ab30d)
(k 8 19 0xf741d472765796a679666395334c69b033b3d5458bcdc5ce2ea78619ee69c5e9b335655f16d3ccc338d7753d3b42d03516e69babeaccbcb2864c2d07afa769791ba38aea66a7c2d87acc9c938852d4a5509634ed2759cac13a67a5653b0ce30bf99a9e67c2cc7938d740cdb2cc53c9f6197e59a744f97ea7abc79a0e9d8579564da452f6bad452c969ea4ec716a57b3c50a9e5154f4f55e9db4c69bde2e2c62b6b7d7eb285b0d4f0a8c0ed62bcbf3d95685b5d3b186679665f98f273de3f351869d96a2bd174cd3529f2f11f608c54d4d24896b3bd48cf0bea971b55dae9d9872f22f330b342dae52cc761c7eda1ee41156619a473a067b9f48b9ce85a45359389d9c65f535939e55117e5398a915293b30c819ceaea7653e167bc9eb30d)))
(k 8 19 0x10b3a94a410a23c91f3a98b7116d514898f97b1cc8926e16c125ab6ab222d0b0eab327dea1648da281ac9b3148f3a8cadb0c58da3eef22c9f48cf4226ca515594e8f59e87594685a06208bf28caf288f29d194479ae8fcf5233509b3a98a2368198a8fa5a75b8893d94895b49160c345793661ada47eb2a284693aaf13a8faac4ed4549db6a727cc5214619d6c09b52315186304e7274db26ca331cf5538aca3ea2cf51531566812369794f5553b1aea2a071b0a2cbe071f9a9455b65a18a915162b511155b482a290a86a6a2db0d214fa2150d52a847199e0919ea74c515e6397ea1bdc4e9ee628bf3ac9d3ddea3eb04cf8b82947a4131481a447d0751967a368c5488fac18d959295693227198a4892ac18684e9043a8da9121a83a6e9d9064ecbaacb274889ea8683c9d35acb062b41)))
(br 128
(br 160
(br 168
(k 6 15 0x26e7bd14aa9425f96a62d3cd797852b2676b6c6d0756431cbf819e6679ce839c640d6d13d576b2b6c1ce3619ee41cf79dc8c46d0da7a762872f41d8715)
(br 48
(k 6 13 0x4ecd749ca12048522e22895e461a408c73dcd745ce74ed2a35cf744e6a27673e24855b56593a946b986529ce29e83a272f4dc89cd515bcd14aea6a434e7bca449a992f5)
(br 72
(k 7 17 0x27eada36bd936919eed145c4fa064594e68cd481a4e4b8f73cd1368927566ba40d1525d279a9356b889a46af4549739d4f5661abf1354ac8ba36ac9c6db57a761b68da6aaf09d8997eab2952b26e062fc9b29cdb519ae14a4dc0cd7498819c6aeabe1ac326a8da2a368ea0fb3567ac481a2e8da5666559ae8e74ac932150233cf33dcabb5cd324e6a4ecc335e1ab52ba40a1ac5)
(br 216
(k 5 10 0x10739d271ae93ea469d1457a945748a4092a86a14a29ea6d24640c851b6268aa74a7a36b5)
(br 82
(k 5 15 0xb1a7ec733c9738cf72ce6a40ad449d179a9029d2150d0ca95)
(br 122
(k 6 16 0x10350cd753d378b9034fe0e40e2641ce738d0395924509073329bc5c9295a142cce34fd3541d2b344925750b271029386d1eed1204c324a7466527274e733cf78ba5c899b66b9cea3332959eed3)
(k 8 21 0x1e6aba0683a2a6993a518b1aaf2f4d52b12b57a2a495d69f991234bd0327533caaae214c345491d754b40c931311b44c92d731209258d97322ea5892a4e90a31ca3274b139eab99ca8a7e649dd4c9c40ce75192e698da34d0a4ace749d3a089a572f41ce711a67c5c839c735cc85fa6f1bbcabc38cf3578fa599ce6b90240c8161a74ccb4c93450c95793a69913a29633b2d4cc8e39aa961673cd3d554579625997f999ac9cdb05793a5a947998184a96668abc9d35cc72d64e6650a205579fcbd4b89a7673859d3753e07270af2fcb522cd3204b336c9fd76caab926a5c4c818a7aba45c0c92c31a64ecee4626641cf79a9ce93893998a84bd3f55d5d22d353de2661e64d786d64aea1a564d39d90d739436d)))))))
(br 134
(k 8 18 0xe75b4a514b355749ae2452ce74fd6f4893f4cd4a47ce74ceda44c899af9525c6130d4b2448f9cf6dba94f30c999a473a6642a453fae84896aa59ade458d576a4a5b8e64bcc552705a95f875e4518d1578f72056a639e44fcf7899ae38e4e2864922d8799079abc975f96a2bd86919a91f42ce72266b9e49115e7b90b5da6d6433ce39a88f90ba7cd51b52d6d4cd43619355b4e76b867bdd55296761033de3f3550c2d4db3167661c56b351)
(br 138
(br 168
(k 7 12 0xd133cb3324e72d49a9164d6f26487b99e839f51f3267621e8da6eafafb2f19268af3354ee8a53d2347c839c735acabc0837d57c9152c81d665e53d5b41d474ac81a1e95a771f9a8a7a8eada569da7b0336ce39191f51d434ade6c3)
(k 8 18 0x1710c326ee3451365986193781a2cd458cc730d4f1a2a7d94a1979ce8b96547ca139eda40ce72867a0a13c987454f66a44c44ee644e8650c9b22e9f35166a2ae29acf703992446a66a59d632fd7347cf340d2754d5730c23d7359c20ace7655d5b51ce793cf7038907da7833cf7a9c4c5fd3f0215edb52ccf53ca147c2bca76d99e7b98e31cf74da9ea5cbc56d1f9ab0c8da3e7ba675326a99a3ef339c61a9717a2de42e71350e5e8f98e9383c8922c8c73dce740cbc9da264898640c8d279e89eab64b98ea1c0d5727a41e86a7ab6af226b315f6720ea7ae6adace38381a19673b166638d32735241ece878b341cf79dc7e6b59))
(br 162
(k 8 16 0x46d273459945c429ae2ccc730b02608851c49d0959795d959e4c160733712a6ccd44304c72770f978b5aba40c0ca1b1cd193d642bdae7b88195f4336d372de5649181c4e5e166f341cc740d134dc698952cde6838c720e4897ec34ce067baac34cc71625fa6f0341cf7bcab35b0c7bc91335eba61a9f0b0689ee99dbc69a6e7bb5283d76b33b8f8c150c4e95e609ef8112e698d38190b25cd33cc5fc0e6e50e1ea5de487abe40c9730d0b33e9e2ad0b8fab7998b87b984c1275512caa795dc88f7a8e66562fd133dc44ee67ba9f9918e16735ee6af52e2640e6e40cc73deb63cccf3dcc78fd664f35)
(br 168
(k 7 19 0x189192a6db49da944ef1291189534c98db5c167614b381ae6c34ee4759055eb22bd032869ec31c67bcee464bd0312f24606999a25f94e839333ced685ab7591592fe0655a662549185a5ed73dc30cb5859ef4f1ae839a67bcee3e40d5747c57d3d074ee5735)
(br 188
(k 8 16 0xd73dc818913dc9f2bdea27f035be272f083e04b52954248889aaabbab6b1a9f5d4cca54fd5e59ca72b66dbdd077a89994aa5c1cc74fd3781c8c578fa0fa4ba845756b43cee4699eafc0833eba4eade9991a4ba7eaf48853a7443cee46abccf3ddea31caf52c5c5768e35d0ba78aec4cd75ac6baad0bc082fcb181a1e27cb369d7469ccc8b94e6bd8cf77a90b35cf79f85fc0d6f216799578115659d3785d76b260543564914ccf74fd4b1f)
(br 172
(k 8 18 0x20e7bcd50b51c5bc8528e839cf035aec61cea19ee60946db2d4c70cf5798e2fca3618c74dc0c9baceba41e6644ce73d5039f839d5c39cfd330a7966af899076190f41e7660449305eb5d0f77aaae9dd2c52d5b4ce0e639669faae9bc0e6b231b66394739e7e215a2156c353c68a7e40a45578192e21e48aaea79ccb1a7e99a6ea7aaf0352c979acbc5797e7b842f325928683d744bcf3579829519ea19e6d12060640c8b1570755cd710361aba9bc2ce76390742ce79f82fd0756cc733cf3aa8bf31c9b28dae4f4ccd555b4dd6671c0c19e63d54b353d3726e0625f136b9ee40cb3719e65ad6753ce34de1eaf20e48dc67bcee6b271274ccf649d3f859ee53d274dcd36675260485a0e7bd76ce1ee6b98e2d4a759c9f344c761dac619a2a79a70b8784a922d741c9fb3cf726e4b9ee48b4e771f)
(br 166
(k 6 9 0x14a7a9826bcd4e70c19ae256d236878d131d0f53e4645d535c4d16490f41cf714ed744c9da0e7bc7ca7ac66b9178994fae94f555578fe266b81)
(br 192
(br 154
(k 8 18 0x31cf33dc5793a639ef1720e7bc9c35d462757e7bc7c2098e3e8771f53b1320e8595e87ae67a93d26eb39c73baea8e42cf343ce322ef5aa8f7a99174ed3738cf7b18c33d4af1625a94a6395e28cb148c8e9e40d0f31caf6b8a7d756f52cf7081cdd554f53b3dd4fae8cf2fcf5a5c5e2652cb3b3a4ed4d7351cbbad6b3adeb9a8e61aae4ecf479a0689d54798c385d3c3049d68a9ee33de4e575035fd275cc93d546093a69d4c85a774f24ea9a9f7555cf78fe2415e67c5e9e50cdb14f43d7e67c5cf77a93d6b853cf7aec5c28e8e7ba9eafccd5389867966799ee63dac575338992a5897e7baacabc2e3e136589c685d3c2750b22c9189963551ea528d7555224ecf49ebde4f99)
(k 7 16 0x2cb5d3455345c598b333cc714e599a7179b8db1eb0331c4d9865a98e8991a9bace462d70322eb316d91a8ec7938699671755d3b1667b9ea34c8c3062e48d4763c9ca54a93715e7b98f231e6719927bc9c599231368e24b29173cce7a382cce3938b3898af40cb32d49d6190457aa66090745d0a4ebd4166066d88568a4440d17244b222a96479912349d13ccccc67966529923449f6666771))
(k 7 12 0x117608c2f558c43caf1e4cf8dced330a7a9555182f5cccbc8fa2653d4756d6352d89142879c64be6435f32a5ea4fa296398ca3ea7a45d1fc489d1145399487a2e7d1b732c11466d9ee617a8b313a61624b5079276267ae654b35))))))))))
(br 88
(k 7 17 0xa32cca721e8a92a43d0313e87c54fa454da25f155653d3aabc0ea36c555e859469b07ae643d43d1d62673d757128e4d9131746c1653a628ea919e8fa226939f52b24f450b34e91238cfaf55666a4f62a2568a9d689a767d0595e4fa6296a9da461a0759c69f4acfa248da1246d564eaaf15e438da3a8fa44d3d49e2a9d15e9d926819e64e9123bcdaa30da3aa5c22e83a0659127b49f53a3abd5a341)
(br 104
(br 172
(k 7 15 0x5bee691a97070978f91f53cdb57a5e9ba970f12352cdb42e0e4d9d65990b52ceb2067b9d6af8fa6f2d50c47c50e46aba6697a6aaf8788198ec385cf42df1f9a8eb2bd3596c3458cf351e7a49ceb4b60e33d3315e60a7679bdce351e2633ce33de1b41)
(br 168
(k 8 14 0x4f5354dd2d1072bc9ba7891a167ba6b4f8a899a9ec33de1a7d0ee4990a4b90d51a0648c23f3d41e474f434839ef35579569109ea8283c8e9e8690753e1679db44da9aa08f33dd223e88fcf51512b9aa828a9f48aa8247c8f9ea471253431cf74d62a7db4cec1f4439ee918fa46a5a562564dabd1f28497a0e8fb0cc70c997a3e53a16b38a88594e1e9ee32a465a3dd6d2f29186bac3cc97bacf78f91f4ad0743e6a4ec5e55e75cdc979d69d9ef1f25e91d0c5983acf731ed2bee765e626469acae2a1924551f325872f3133b0af7b9e681c8e7b45)
(k 8 17 0x5552b4dd3a89e248da27795a4448b34cd3a60bd430caf4ea44838a354e6645d132cd1b3cd9e23695abcbf7b84ee64368b224de43d2146548cb44e861a262bf3264e04822269d25ca715f17304f77a8af38d792065796481206719ee899d4898f460a3453a15233d0c13e8609f52dc89992092d28d2244c342bcc3304912cec92fc5198e7b8c7326cf79284b3898639ee5fc4cb3ad864cbd3548d3b2ce9e5d4412f291a18919b8a3992c4966413061a14e6dd1cb33242c8ea42a467b15)))
(k 8 18 0x311cc6d5793d4ed372053a7598a2acbf3cceb7bc5c7b9175793a629d7232cca30af14aa14b66a28cc314e49abc9d15e4ea6a38a949a98a40a467b1b09a93f3d2053a28493abca326a8ba76c7205ee27b712058b13127565235e5374ec0c3d471b0c81abc7d0a726ca12567a7b98a71c9e0e1de5fb8cc73dcaf09a8b6b23bcf77a89d3dc93315233d26a93cb6264f54511a3dd4339ca74e8ea3bc8d1b4a71d6f262a447d8d84f5332fceb539eef53149e8559a63acf5333ad4e7b98a911428195e7d8bb044b55746d3b53d5944dee1066628d8a276546da899f4911ee9698b912558267c3448ab250a8a091ba96541eb29ea8b355c6f28691315e59cf48398689a6a86af275d64a1a4e4f91ea7af29e98a408c344e1a911d6bc97989d159315))))))
(br 156
(br 88
(br 104
(br 162
(k 8 17 0x4ed033e96632d034390648d3b40cb332cab508ab48ccb0393e90e41b3cbf2cd3a2ccb7459b628c9f24c33cfa438d69d25577130cf19279a8cbb89a064b85f99667a74bb8ba6c4393b21d175087199f2f1c69399f230de67a3e95997174d53a1968195643dc677a7477a068ba0c8ba3c9317e778e332e4681a5e8b9648fa563dcbf9791f4dd2b3bd0391a2e7922e8799681a5e3cb24fa226879eebcaaa8fcbc9ba56a1aaa8fc8c40cdb32d3a4d94f173688ba1e5d9f4494aabc3bcf73ce269d92f4ee2a0a3554fa3692aaf29d3b8f836abe2eeb)
(br 172
(k 7 16 0x2244e964599e427d6a156890f6559264593e419f54628e9a8d6779f4b34e81acb29d1d4b511f51a5a4fa244e9e50e4ac4c4181c9171312643c7d0f23e33e4686a5ef727649c0c55bbcc93e8819de6da746d154c93a9132265f9df1111e49c8c9da468fc0c71a067b97f2f11edb3c86d36d2aaf21a27681c852d1df11434ab8f686a8651967133c8819965d96b1344a6c3dd0d11f1f2ccf2435034492aeb)
(br 62
(k 8 16 0x1e51145cc93bd031c6799ee87843a6ecf13371bbc9da1e67adc65bdd4616ea3458e32dd0f22cf75d85920699db56b1320613a5ab3cb771947325e62768fb3cbf778a147dee3debf2704eedb1347d0f71a2e45d234ee0632dee45dde3dd2622e91a5ef710e4ea4647916e32469dc0c91a768bbbc77a06932c9231ee3dd712fedaa6c4c9dc3d17276b8a9a8bbbc8ba469dc0cf232d2f246498fe97bdd92af26e12a43a6eaf8f89baaa8fabcb38ba4e45845aacaf15e99c5dde25eaf2edeeeb)
(k 8 16 0x112455851252d224591b50f131134493a36a6c4f5273a8da9aabc509ee49855112b528c50a5c2fd6a4b9e4248f29d0aa3b85b32c93448f26d4d8164a14e9465ac4c77911719474ed0379c9d0e22e1762245ee24bd2345caa36c931548a79050a5e312a847954b271888a2eb8a5e2d114f226ca716492750921ca1a10697ae28b9e41e5365529c22274ef1ecdb22c9329cb26d57849ceab5184888af8b92e7915e539b440ca7918af8b8ef49c9ec5e225575db49507b83fa5e939255e5aa6c7ba3e38d5e75a5c57a84593a822e832fc77b687199e6dced1343d1f48ceaaf22e878ef1de6b89a6a871963a9e66792e1de8faaa67c44c94d50e59c9c439432cd551dec93aa6d3a25a8ba82a6a6aaf26d133ac888ef3cd2345e8650db4578e52a41))))
(br 162
(k 8 13 0x311147d135575221ef813e93a41137879235062628681cd5414de2f610f33de26302aba07134de2e44e1e3bce73ccb33aca38fde49aaba44d3750e2e819038f9de890af274779ce4e9667d9aa84274416155d2248b3d0cf43cf33de5e26a97c3e563cd0f9394e2a69bccd4f5062a1ce6596735267038f8898db65254164953b99ea9e1481a264d93b47d5ea18af6791393cd62e49cdb12733e6a79c4cbcb224dcbba097944e6ab2c5c40cf79a9ce8bc7ebb01)
(br 117
(k 8 17 0x4ace32469bad253d2fae88fdcd4b4de2f8523e539ce97a2f5514d4bd2345f0aaaa84aaab69aa868f935a79373bca34353648d3f4dd2f29dc77913bbeab23e9274fca74ece79aa2f6129a143175e51f52979c097948ac33d04aa9eaf27d038ba4e27d4f7390d48c51d5b21d16a59a651c4c45a2a53a2e99cacbc90e908972252b3d5b83c936d32548b25d66558e747caa89b23d5e96c5d275dc44ae8fa244a51f48226e9ec5ec216e7bc4d3747d3dbc881cac819b7134f428d3f1f1174f5565bbbd1206127cb352d7452a83211f542c922e3be5697a3e9e88ba5e8fa24a51e48a2853eb5)
(br 147
(br 100
(k 6 13 0x11343dad575351ce81c34ef14744efa4355d3bd139a94740cb38ba82226afcd4e74eecb6107d579464ea8445cf348c9aa1b137be44739e677a071f2c28fa433d)
(br 144
(k 7 18 0x48d173ccdb314b31f51f4dc9bd0d2b2228bd544adce979b70d29411f99966a1df47d20659cd6b28b879976659a439cc5458de53a2e9aa44b51f6ba3cd17576ab01069244a5a6a033d04ea7ecb2068f9c665a26439e6b53487b9de79ea5813e8db4f4b352a82a108194286a2695ccc4ed22a994b5d0bf134cb284f234ad4a7bea7a8b859c0ce33bcdb1c6779b68196650c4e6b61)
(k 8 17 0x1352cca74ed2b45cdb1b76d2ba36d3bacc348fd54aaa742cc5951eda51d41b2a6a53eaa8f8af28c999661a1f49d5aea48196e86a565384594ecf5052b779b645d354b5554351f36d763bcdb5aa2453d2bad8a52ac8f2549b0b28b25c8914a4b9e49d718e38fe4412b6d1f4ef5793a5a94aa109db8cf332c448fa6291ecf282ae8da62afd1f818f716155c9b56d4fc59428fc0e6a538e329d0f47d133dcf3958bb266a990ea193e55b2c559123b93e50c4c21d5e4ea7e7399e5fa6b03147659235d92e52bce2e32c5fa5665a2671c44959c7350e35aceca71559accc53cbc89c5e1a0b748dc679abc7ba3e244fabb1c679a752a2ba97a66a09e6a32749729d6701)))
(br 157
(k 8 18 0x26645a46cf29c89a56aac5c575337194f1f0d322e2647d5eef14b0f2ca1164fabaf71ce599b70f4465640c879ce819675d9195d39cb38fa5e40c5da5e12a5bb4d9e819b7131b665a064d52f47d9e55622b4abc86a22b492ab096140e6ab2a962e3dce747ca9ac257c5e66122ac94b0d24699b52acd76821c66dabc97136a32cd4e246e72070f45d1f21b2f5ac0497a6644936818f7455234450f40c7b967179588b93e99bdcb340cdb89899abc99a7489778e73bcb38fb24aeab2574a59cf1f50d0d4af0a2955d28c4351fc0aba52e154245d1f3bc40ce3b3913b994d5069f0d1ce5aa3e778a1a0cac9bd48a5ea4a7a2eade2452923852b68fe04d4845c283c937855ad64a6b0a5ada419e691f51f62752614b550eb29ad7433eba53a664bd6b7d80899a9f350cf2ccef39e6695a7f7d113679dea7d7450d4f9ac5ec321)
(br 172
(k 6 14 0x1214b4799a72f1ee71a231f1e688a6e445473cd2fa787ba3f2340c91c854f445354beba0faaecbd2d4d4d4c86823bd0322cdb27c97a464595d9ac042cac3215a92f4466713)
(br 82
(k 7 15 0x45c65c7c86a7a8ba3ec913d505378ba562e7034ae3f210cf81a1e40d2b8bc4467a6633e6a91a2e799173cd165988b43db62bccf0f52a36c8f97955ee2a694d2d602b08db3dd431722e7ba6e51a3e67bcc8b99f235064222edb3ccf76485fc5c248eeb3b3c28f1733d3e5989f56d16d319e45b8e2313)
(br 182
(k 7 18 0x11751d2d4cd1547c979b66599e8b9de8fc449f9178f85da9a4e9431791a5e998a1a091f33d4740c67a0741ae8579765a607171b65b9df2f48c7b9de86d04a36488b19f030b797cac15e439064d96e509dc3e8f241a7c8b2cc9d69c5ca59566993a4585993ad32562e45d4f57bbc13abf13a5092aaf8b9dedb8891740d334bd6b13)
(br 192
(k 8 22 0x1334dd114b44d50d96ae2a6c3cf3135a19354dd2d2233d3260679c5c8b9c688c7c51cdb55e9e5354b2e2679b74f9a9e63be46116aba744053a4ab4c7b99e779b69113e779b64a9a629eaacd52d4f571595574e8d33cccb2ec5f9dedb4896450e6a96a96abaa69e99f6113e2fcb316483104614e8af2ec414a860d47699b68199e96a9ab28cf3be6b7917e55a6a5d9ee6148924778c23ea844f96ea399e96851cb788cd44543495699de7ba245d8bb7bae281b262e4d50d21a4f9b7115343cd426786dc5cb3215a9712ad5533c3bcf740caf33e9a3250db8acb1728eb2afb1199899bbc90bdc99acb174dc17353cdb8bed66ac6d1e8313)
(br 62
(k 7 13 0x11120697a9a4aa1a5954d9a9895c561909de64838ef29bd9477a9e71d562313111869619aaaa32445cf79aa836128369444c2de4678e33dcef33e6a45ccf88d544cf0a4e96638ef25086d4d60264ae36589ef49799e8b955889e7a9)
(k 8 21 0x4bd17117bcad295aab113cc559b609d2ee034d1ee8fa03355962e7991715e5d99f2191a5e22e7799eaf2ec554896162e99b4e223bd1747ccf23e67c456b1305acbe42879035553d33d538b9413be2a968f345ce38f8bea7ac2abb033bd1f33c819df17888ef4cc5f9df4125a8fbdca793a99a7e4a93677a1e44a5a88a6ecf1df233cc579761129f254358aa868894a8ea776999247d654b5ee2ecc9798d32ec7751c51cee53c5955d4750e7aaf6d82ad5d88b4d332bddf170f73be46998ef34e6a818bf3ccaf3bcf7064c0d5e7b9deb29dd538b93d9685f93edb1475757ead956d338c44946ef88a2c9a9e67b9de67ac20bb5962eae95d22cea55afc4aa66aeb3e2240cdb3bd92610b28686da1ba988880936b0c5d3f47d1190ad62691)))))))))))
(br 104
(br 90
(br 172
(k 7 18 0xcb21a879965f9deaf24e9eaca9697e41c4cdb0b78798e44dde4bd2381a4e3bccb439e60ea3db8cf332d223bcf34d89396ee36d9e409aaf8088f91e2db2a7a202af104553a865abc41428754e871c4d033bcfa79849d431ed5f5550d43dc6819e70136c49a753d48964438cf31d0f20cdb15733898ef4da242ca223c8968ce458f29fb1cdb4cca744aa2eb)
(k 8 20 0xa0c9d1152ceb1233ad51dc882167134f448d492dcfa3ad131ca7bb9b2886ee53d5469a3cd1510333e4e9da9675a271713793a962bca1899d723c4827c9d2dcb26d88336d122754299c4c8995e75c3499a5e8099f17a088babcf30f2ebb8db48984d95e7d4b44395e9e9b69d214a25084e9049e95487a068b9e67d5c43ebacb244c28a6c86942a1a829ea3e286263bd36550a288949c8aa27d2a23ea7aeb44e041ee7653535938af2ecbf27ca124e2649ca775810ea4b2d3781a6a959de798a76d9c72722e87ced153ac4d517578cf1c94313c48799c67799f131df3b3ac8997e6da5e90c9e823ac9d9e6759e6e291))
(br 72
(br 85
(k 7 17 0xe31274dc72649966da6a26a9dc7d0d75abca712724d2f21e0644de6bf23e7194e8abbc0cb93906a3aae8fc8d3b50e069ba2a2bcf54b49347d3748d434ee2677a6acf17e9d93e679767792e32d3b36c93a76ef33d5e324bb40c9e93641abdd717)
(br 95
(k 7 17 0x919930f505034bc3ea3e4fc4c5da6c971764da5e43a06779b72730c9392661a9c7a9369fa82a2a5647d3f48d3781a8e86a2a778c3879ee0fa8697d0f22e2620637a5aa4a3ecf57e4ea3045b0c87a568aa26a19014562edb3a830e0689907174bd0e45cf64988748d177786593693c5deeaf)
(br 87
(k 8 19 0x10f49c89a4e47d2b24ce349c8329c81c4d86176e34ee1e64831a7693a6f1325647a6f0f6d88f2568faedee2831544dd72f1ee939455650149ebe3bd0349e7640503a6c8c2eca3898f79191357d969fa4e6191332d334bca336e1e44ccb24ca38f897c552144c957591577cd444d3d49d964dd4f4ad1329e89cf54349db61ec8324f1326c5ce2699b2dee1ee5391f3dcea8a9dd531921ecf5d636c9b20c9eb0ddf1722653a6e4de1e4d9ee44d1f13e3b9169faa70f2a6f740e460ee4a8fa24c7791c4c2ec7732d3f4ee2629c778fa870f9a91350c9b29d1f4de2ecf)
(k 7 17 0x8190e3591ecf26c4290eef1dc9324e9788fabe7b24d4643d1f4bd0e4a8f748c9d478fe44c899b671c3c959c689bdd3e2548923c8321e9b9ee8a8834cd7140e269d21e8aa269f6791330ccf0cb7599e7ba7e2e3dd2d45d2e24c4932536bb0e336d0d47e4e21a9ea96f333d1536cef12b48d769f92f170b665c3d86187595057113d61c5c45d3d61a6e91c55d6499ea3dc933d4ef64a9c45d1543d4ea1))))
(br 80
(k 8 16 0x25c274934bacc1476d514976190f7a9d645a9c186ef4e946ab1131ec9dc3c43c9540db6515973d47cef4e8a0b0d131fc25ea1a7a86db47d3abacef8a93b1d5230723cea493a1a8a91144e1e91db581283457188b886a15b69792b6d514f553abc7a91326dc66d844d23b6b024d515a2b8d0f36d5eb728ac09ea44d5f4eceb43cb8afa8ba47038f8a8a7e4edb4b89f457a7b458a8eb53b1c3ac9b28a7ab6ce31274ce2e10e7d2566acb57891a8aaf49c57947133d56ef7)
(br 74
(k 8 17 0x57bd43e9ea3d6023d4ea969b40efb6c45353ea8a445ea9d0b6c4ceb3ea8a145117a984889113acfa7aa8a13ebb2ac40646438baaf116b743cc08e32dcefb6b0aaec4427461c0cd4eb12f5797e639863d92f3cccf31cef3ad563dcef43d6e26aaf2763ef513a4f9565b901579d69ed14a2495644e98e4d83e8be45bd49b03db3e1e809b61dde6c3519d612c8345c65a76779367b8889f5c6759b69f2024e93e7b95732c8b26d9e8b9bc67a4c8888891eda21e8091ea1af28fc8d117aa2e7557820d65175149b0c380aa27d5b9e4a2959438194da22222bb22687adca750c31cf7445765bc7dea45dd689)
(br 68
(k 7 14 0x2068791136d3abb1b6bf176559964fb1c33cef3262e3bccf38e228aa1a9b17e979363e93e77821c6f369069993ebb4e9b619e7791f3bd8e9d22d57130959930f13a998fe4fc4d03444db5d8c755bd444dee4dadc4f88b4f5563dd46eb)
(br 78
(br 60
(k 8 15 0x1033bcf336c9b1234bd1738d061ec931bccf45d363b87b24d1e20d371dc67a6c8f47eb22268fcd48fcbc49e76a699f230df17a28e333c6490e7bb2c9b3e8db48c6dcbd117aabc45d0f3de9e36e4e8990343d1f3dcf344eb244cfa324879b679e2487a3f715668a2428fd64514d589445eabf0f649861e2471dc68a2769bc0ce336eb2082a2b0c73898c738ccf4d825eb28bb0de627c5740c1c9bc933e9033cc972764992e9a98e90e251136deab3)
(br 100
(k 6 12 0x1252d4553524e616148f9ee9ba4e4f626411ee2468ba0c9ba187b93f1335911aadb48f106939363b8a21069391e513691a30c5f9df1330d1499a3e15649c7dde7991324697abc937b9f559)
(br 48
(k 6 12 0x144659c66dc445c4b2222918de49964498e6da12488926393e88fa2f71a2b0c444732c872372395c5113e87d31c6b59c4c9a935288ef8891f4aee2f5)
(br 36
(k 7 13 0x15e619d45522619e918df033dcef5786f61db422a8730c6f2ce829ad144f8818fe779165fc444b43888aec5b2ccde7d2229a8fe36d3559bd4222f53f9164186b26c29438291b6888d68f966f520cea47e8a2f8f50a50a32cc706b13c8727d5ee310ecf3cc5799eef1118193e879e6bf176639965fbdcfa51)
(k 8 17 0x59a2eaf1b65fa8ac33d48f08220dea7522633d1151e062fca379863a9a9aaacaf2fdde7185d9c6af32cf57b9f4619ee23d1136cf77aa34226bb43887a2a7647827d2324c6f5dc4cfa44c43c3d2f33c5dc0d113bc879ee88b2cdb7a91145d233bd8e1b70f49c8b2064adde799b6a31033ccdb38d1e41aed8624e8b98e7d0831fd9e619d42570347ce33be224bcbf45c9645cbf3bd139aa1c71a2e7b9de35a7c1ea8f08e771fc5b3a9174d52b4393edb0bb3e8f745cbf41a563f8d66d9bc4edde5d9ee679c66da4d5e4dcacc4d17113678d6618cf45cde469270311f22d0f49c937aa2e45d86f30553a92646917619eadb24ee359850559429961be3e88b0c36cda3f8db33cea318cf37abd4e59)))))
(k 4 8 0x49acc799b67b9d6a327c444db7aa9c9b)))))))
(br 100
(br 144
(k 8 18 0x29b554550d27a4ee442fa6bc5d3b4ed2444d5513353e27354ea1aada7b61314c6899c4d1f4e8b8e15498a875628b8a9a919867aa1142b08d2852e2a4a4686a9a4ad9147d4d44549bea6a13a8b94e86aaa9ea9b9121a62a7b610ef55a84c22e25c49f48e7aa10a7bea6aada7a86d84524349d704457229bdf53526662d554da085397675a3e7511f5052349f22aaa92b0b153daea4486911141215a17be444d8a79ae65bdd2ba0a22a1aa99123e53a850da682769b81a49351d6c2444851e5495356162aba7d14dc8b1a322911f4792ba7b8c22ea84888fb495858a9a8c0a2253e444d62673a9f615253a6441862e93a26a1525619ea945053a8a94e2b6a3a7475434a7316c359)
(br 80
(k 8 16 0xa09231522629e3e2762e0c395cbcf744e2b6d05998f1f4ad0f978cb7b9478521e799ce184758bcf4f50a33092247c892a8511548952889428a540cdb28c75628f314b173d5ee47cdb15f0f27b1718d7431d4b4bc97a965998e46c7c5398ea2cf499a3e9ea744f48b3acf332d5e5b956f78b87bc5cf351d654de2a274db4f4a5888fb4910f45c3bcb74e9664fc4e669192f15e59c4ca38f8f324f173d46396e57997137b8c34bc8b9ce7b93e6468b2b32259c4e2b3504ace7539ee7522697b155e4483a98a45abc9b44cc35198e2278115e639ee89db62b0d)
(br 160
(k 7 17 0x9114f29cc55849d48b02a3979a2a5b174443dc7b93e77cce264cca73be2260545295895e5918bcd425657bde2e4cd4745cef88d7431b6164448de62771302a3ab21ce750f72ede591585222766152858482a7b02acb22916293b44d0320677ccd130d2463dd3f9ab1abc8be94e55b02a7a448986a6f15)
(br 168
(k 6 11 0x18699a9f2f186558c397cd55923e9591f2beb8a767acae6a97c3cb08c34ee069ec8c8fa4675a6a2671f3bcdb7a93b3d48fcd5121d653cacef1d677c7e93110a48f29d226da29f2b4dd3d48ab315)
(br 176
(k 7 11 0x15d246ac92b3d5434ecf751e6b0f2667b8db184eb52c48bde563ad4f9ba7b170915c68e14b1714f458a1cd62e917b8f73bc6126a819de57967170f73bd2259cee669ec4c8babe3148d95a5a1231740ce73cd2bbe9799aab30d)
(br 184
(k 7 13 0x27453a3e7791350d358b8efae8739d4611471522ef7868878c67a913d48ba7a22e91869eb2d13d40d4a295034e98a8a8819de4fc7cf74d49d075c5d6322ebb3d455239116d4d53a6b91a758eb529ea22e4b66b130bf27cab819df1f15e9a8c588a5b0d3d53d48de423e7ba742753b36c9b3c976c50d2579d6c0a9ea2cf62e3151f22ea3cf62a1d5354561a4f4ef47ce735ceb1d6a53d62349)
(k 8 17 0x4548f94e779556162e8913b45d130d13a8aa1a47d0d6d55544cd44566a868ba8fde44ccf78b94d5f5358fa2a62d24c4cf48698a1573515e55cbd232069d9d69f39ca7159799ce9ac342fd135d9791d55f1715e53bbe3e4bc4f957172265e4af8bcd549149628c2bcc35ee53d1330cbedb579564bcc35498a9595367b9110343d132265fd1d7626a86de57d5955d52477a4430a9451a263e5f55d524bca761b50d3a8c2910c287a76a517675a266614e47ca72ed223ad4a46d742ed538bd25139e82294b8508235d1f45ce73bd12c8c353d112529234962831d136d26a47e929ea462a225c12db914ed552aa8aa8e52a66a787796f13bccd43bd1fb694b494f53b11)))))))
(br 68
(br 80
(k 6 14 0x2828fa2f354355d8094ec7039a1edb4cc9f899367a94a36c9f6b8a327d1734cf5294c72929d88adc34e06458d76391336d3d226819139aa1aa588ad45591652922c5)
(br 98
(k 4 6 0xbb35c6ba269d90ea308b8692aa5)
(br 90
(k 7 12 0x40cef22cdb2062fdde52d166dd24819132fdde459b735266a89de3bc798fc34899c6698cb2acd325e2e1549b2ac899af3f1462291e4d9e42fe6aa49416ba743c9464e964d38187922a91a56a32fc559e7134593f43c69aba4593641c4c8b95697b5d8f01)
(br 72
(k 7 14 0x2229d25450444def358ba3e45c8b86a9222e539dcd30de89a7c899ce8b8891735c611a67aa1ea722ca899e29e5a26ce344d17114a8fa22c4394e479eadb0ee379ea9f0b27d089a1cd26d034a962e8fd2495135d6a924ac453abb0de6992e2823692a6f4453a518954ccd328c9712a9d3bc6d308558d288a7493458db22251c9d4e5251f38d13564fabf)
(k 8 17 0x11f0db525ea899362fa49e6ac4a83176baec4f9566d916a31b6a7226505568f8ab8ba4653b1c45d4121c7d19735446264d9ce44d0f7aa928f90f29d4f5249da271747c9f6badc8793e8f91f8985bc5c8b505ae53afc44d033cdae1af1720679a7669c7c5d96e5198f2748f0222c69ccca73cd2347eb23cd3b1af171af0f22e69c7e8a0c78faec8f9aeb77aa5421e7ab6cd738ce74454947d6e818db29d1f445495f913267032268b01c8d253742889170a22d039ac5c9194e35c97ac6a0ced438bb6c22d036d97336d0322d0636cf399c3458c8b8ba3f4914e86a228f90347d118b91f99a557633ce339d2336ccb1493eaecbf518959ce93d051f2266da071729c89a3e53c8d8ea5)))))
(br 60
(br 80
(k 8 16 0x4541dcdb5b8719b63babc8b6198e47ce322d3d4556a690c4a6aaf535866253d4556a9115e6db14629ce9a9353edc431ce72dc938f9ee45c3962a9434bd42be1aa28149c6af31d4a488fab28af9a9ea18e71df4f518e7a9c735618b745cc74bcd74f56a24fa909d0e66a4ad14910af4f4f735c7f8ba3e4d53d89a946198e45bd4b5d0849b1c529ce296fa1dcc79aa1a6292aaf2fa226db49c7738e6a49c77868db38cd74aadcd3011134066a4aa1ab2873a745524e2a8b45b9de5998e75174274fa34a2e45c693aa5499a2f0db689d1f457b0d222bcc745c57c054a10e6bb0dea405214f4eb35d6b11)
(k 8 20 0x1873d67abcbf12e8b9d6750fa90a2e4191606b81a226d9e6679c645ceaaf25c329c688a7cd726d86136459d4a327d7f010de439965e414a6a698b86920c9b618fa1bc93c5c67a76a7a2e7d10e255271c67d5792721d46c388a74459d661a2e5e53a17e6f33c6da222bc9d6599f171968b23e88a2645a2e87a561ad436d906719ae4ea42c380a943acdb4553d29692296f28684befaaac84168bb3510f0d13b8185d9a8eb65242868321de924d852a7659b2a6a5108f1f53e391a65293b2966a39cd386c4602b521a4a86d25521d08819b4774346b9ee79a54d24850dac9b64e84e9a5594854ac5))
(br 80
(br 136
(br 122
(k 6 13 0xef47c971d62549d3e84ab8e829e8a334ceb53adc38d5e4ba7e519a6459b62bca377a1e6bb0c73a1e9d9de7589d3ae3e3bceb36d4ec7)
(br 82
(k 6 12 0x31cb508ba5691cf5d687834a4690ad4b72adcea71862ca4c22e95a76d7819ce639a6c50955796b01103435352cc7d579a6e3)
(br 62
(k 6 14 0xbca6aaaabb2152ca344d6d1011d43d57a54579ae75935899014aa428a92490a264d5131cada1865b8e52a9d2264a881a55134e9a48694655642b5)
(k 8 16 0x3acdb5391696b1c43c8b61a264db4c53916970a4c550d315014f4aa1747a3aabcbc8c2950ef38d1f43d8645a4e9d89ec5c2c92ac34cc8b89a74899b644d5590a1a9ead429c9d1d55e1ac21b1749dd6454ab779ae87a9c77a3e4ba4e87b8c9312751d5b81a1e8f91677a75861af3d0d744ef2b8a77215250d0c64f8f643a542bc7b36cd74aa1a699a43bce71a55e75628899b7352aa9ec850d5aa4411641a2ec32dcb2186592ac24887144b2559050a14e49a02c327ac52ad2220224c3571122592e84355e4b954d215f0d0d3208aa1555e591a49b244ea49c899de819165990347cef619653a2bc4e9642912438c8b275861d58a91024b14378ee9d1d55e5b98e6b9a52b6d))))
(br 184
(k 6 15 0xb2f345d354f4e71d4c526a869f40f34cdd66baaf7352d5b8fa868685acb736ee653d4db4a97179ee0444ef213352d4e7bc5d139e869c7d134ad3d62a94aea7a7b94ef5)
(br 52
(k 8 15 0x2469eabc27471a553d047a553d8ba1edb5791322d4b26d0f47da66bb0c69936528d335cf757b142744e8ea5287a9eabd0d25db635ce32bc974aadc89a066d94f52d534ac9b4f62e939ce2bd3f29cf79791329d2791b1c7996e539475ad5f54e2e91a1a4ed23294b5ae893cbc8acec9ba3f1710147e2f1318e61c8c8ba468fb6230ce347cc38122e8f9ce3bd1f45cd761a4480a949da3e4551f8b94a97ad6fa44d2b18e5a96f1f38c7396e538cb3acc730d232de2f3d08b32d5e539c66b9ce5b8d739ca763c0429e7a86a0269a969a0af2dcd74e94f7bc4ca787732d4fbcc7c2d62653a86e315fa79693ce269dc545790336d1338c9b35d8612aaf294975b84da7ea7abb1349d8f019a829d8e5bcd5eb21)
(br 208
(k 6 14 0x13559471a4e6bea45a8b1a266bb0cf7314b51c887b0cc54f77a911ae71a4e4d6261c67d4aa7b810fa71887a2f91174c79aa9244cdb4ace34aa7b4515e2e98e2150d3e96aa50a336cd76198ef5)
(br 160
(k 8 15 0x18eb2a95453d435cf73ccadaaaaf89abe15f7d595552762f352261b7918bd7425e9dd14619ae912ccaea76b49e65a69af52962614ba796695d1461a44a58ba545e57d5966ac6c544d491d48c740ce72beda44d1752c344cd17aab12aea6aa3ad21c6d4d56f26f53b8a8af27ca724d0d30c61c548aad486a2ac54887b986718c5634912cd54afa9f1551c1c77989a4e49eab351c6a3df54dc0886a2ebcb154a6d55d29deb21)
(k 8 17 0x2d4c2a928692a45d1f4352344e9a390b2528739266296a9127a1858a3ce02a51c81c91f4fcef3aaba1452f5a9ee8aa44a5bec84f5091aa96ab087ba44f51ca2a5281b6a3618616396a39606033516a638ea7a8c312e699223ec5cb51cd94c0aba7a94a0af35d0f619215aa445a954c70b59aaba868e35752b4a9f46198ef511f3598ea5808b69eac72ba7aa8ab72950d22e597b88695444cdb38d0f35d862558a165355aa444a9f46196aa518663bd453602c6af24eb7a1b65f62e49a469ab0caea9ac52029ead52229c7d13580ad54a246b730cc74ed35275eb211c91f48ea3891655f4c30ab352d47221))))))
(br 144
(br 128
(k 8 16 0x3eaf2592927aaf3896840a4d72c955634c33e94e558eb591ae979264d91e0bb299af171bd5e49d1f35d4e558a7619a48b94e458f33d4d75f96b1ae7b99f354bc67a5e8b94f235d847c9b34cd53b28e1a4cf9ac5d234bcd738d8630ca753c9b91691a6b5d1f52faca545d9864588b94e45987350c348c67c4cd2a4df6f2aca94528ead081cd3579146919175dc4a4e0a48b1f48fb0ca71d55d296b2c52f23ea6aae83293a2edf53507758d13bea6aa528840cd39d9e667a6f855f555576b20faaf34c57a7c72b5)
(k 7 14 0x38cf52fd3f0e33bcc3579d622d773d08b5d98457976759d46991640cd329ceb9ea942268fed6f2226a4de52b566fa24e61b8d5f33d1f45c8fd3eaa15661de4bcdc5499ea74bca92aca771529227691986a0abc9b29c9d8a891ac6af9136bde5499e88734d170b38d11729cb38152433e26af9af79aab14554299e9598a93a5555d4f489de472b5))
(br 90
(k 8 17 0x14b795642091347ef3355c44ed4fa593b4dcd729527978ef34d7e4acef50db653cd352d633ad1f9ed243aaf2ac916a8c3450d1fb290a22e2240c8b29eb220d4b15e6793f132cb594be6a14f47d6381aa6a39ae719e6bf4bd3da48889d451869174ec5793f131134f8f34ecbf5792358e7a9787d4e944aaa4eaeadaa5a768aa1b4112f4ed13818af2753b17e9f9a8a586d64b22bcab2ec9325c8315ed322657a7c7301)
(br 52
(br 85
(k 5 12 0x45c0422e8faee7a3a8c20f734e2e53916bb33c38d5e69b0e029545422ca73d6f21866ba56029d)
(k 8 16 0xc333cbf2566b94e1c936bb0a733c8b5d9d447d76679844399e3d83b86b81917699e67199eaf26cd76191733d593cd2f47c6da9c970239dd5e419a64599e6bb0c9b1ed77010679eed35389da5e91a54aed655e2f2898cf35cef4a8c338c874ac8bbbd499e9373bd0dacabc5d9a6a788b14d69139e9eaaaa6a4a861a6a8fd3c6789533d5f133d6f21de9aa568fd3d3b39cf549e920af65c5d330875da3c9b2661d42ef5a6d8bafc5f93647a2c57936c308723d765f88f38d868fa9cacb141c68723c9b22d863d8ea9580a742da53aed854a89bc0c5daa661a9e899d7179e8c245cbf4ad3a0af3162e772268b17453a2edb11740c5d564db5d98645cdb5fcd41e73d4bc41a7a9fb6c5d27e47afcc58ba3f490ac9e6db5e55f0d15e3d9174cc8b5d871a2247d11bca56af61a5602a5))
(br 44
(br 98
(k 7 13 0x10d1474d36cd31f4955944ee5630e462762f891658ba56ae92b4aa1a8ad0448d3b45513819b60a5415761b59067c4d2f2fc65a1c43a555e4f54936c955d86320677b3c3d926679c6b1cec61a1d465c53b5248ba929d8e53a33d1749d3b1b677a92868b54e0c69da6f030d39ec5cacaf30d5245f94e6790e71a554b11)
(k 8 16 0x38cf515e5194e5dcf46118622c6f0db618de45a1d5e0e54f011863e9ea4a86f10651a2c65a768fa9271a5641b0c951f4a25554d5b4646aac4adbb93d6821bc8b29c7d30c95ac92744d3b33d170cf8b93e478faaf3bc1bd1e418e33eb0c36ce3618e3938e39da9c368fa18c831bc729588a744a8c333c22d76699d7179e91730c8b4e88b9ac9d29c6d93e434f336d2353851505114f62e4aaec32c8f8b94ecf256436820de428f69f999b68794e1445793b414443d9eea2c3e2ebf15e2bc7328db68792758dc638d2b4588b4eb0e02a5))
(br 28
(k 8 16 0x679eb511d53d0bba797e6b867abcbb899d67ade4a88ea9e904939794f62f490de79a2e538a72ac55906af5f8699275592e7b9ae7d29c4f9af171847b5d9512f2b19635e4ea378b6af22e87b4d8701206538d0e14415762e959b629c5353f564eaaf4a8af29d275661a45d2f4ad0d36d27a487794e6da7e8be15791632bedabeaaa9e8719deafbca029534c5b5855655e53af30d12a9ed2622c51860824f8c6854d431524aa2e90d314c25350d5e4f7174c51852aa50c536d2aaaa6a1ebad314899868b9ea9507759e267acd6f21de6dd3d271dec6afb3b3d6929d)
(k 7 15 0x11749d2f47c3ec441f49b5d95e618899eb795255547c7d10623350a733d5e45c67a2e33d16755d8c261845977133d45fb0c415253a29c4f93a4d916174fa298c253aec3a9564f8f6bf2a2459a629d3a1b6511b67557b0e0295292ac9790f62bd013aa544aa7b4988b144a91348cd33ace343d16254bf309492558a9a93aa5))))))))))))
(br 164
(br 104
(br 162
(k 8 16 0x3ca74f354469564798eb0e38094295c9e0e1435d8ef99bd4b197699abd27079404aac32cc2fd3747d767bbcc324794e92a2ad12eb33e2e2444899e51a4e7923ec91ee67a6671a3e75a24b8942296796492379192c08c94bd77518dcd42762e6487b97664cbd4b4ec53d22b49825086f2dcf260593170f264c7ee20f3a5a6f17c4ab33d2e2205011025fa444ae969be24b4abe9fdc62e2742fd3a791a460a244490234b2427dee64a84779ee67a466b15)
(br 172
(k 8 16 0x35eb1ae799585912cec096f372cc4dcb785c7cb3b3a59aaa404bb32471d560e0c130cb3799de759c7271d7338fcd5410812accb5ccb341d3d85a8e0c352e072f4f55349c5da8e64966759c65b9870b3ce3f2d0d23acaf2140e4cb51a0e7196e7595e794a87b9266d9c677a8ceb2bc4b5767b9d69d83de032f3bd5e69489015e56a1d69dcbd0b4e89d0f74ee5e85a44f364c8449d215a8754692a8092f101859b72727cef47ceb3c9273bd1f133608f2eb3d51311)
(br 122
(k 8 21 0x5a54b858d6a3c9d3313bb3ae31b26ea8abb2f4ad7910351cef3ce4e9993797a3c4e992b30f713b33c495d98f632d25fa747917e2fd76c12dc67accaf8b8d2b02b0cccf32e6c0ad22fd2b5a53a274812deab0b13a67acc5d95e959b70793aa216e53a24c5a763248daaacf511865d97eb8a744ef5b3d50cb38dcd4c0ad2b089d556f264864a269a9eaa22173d2046d1544ae7a69276e32d09aa5a911479e9ee9d0fa9fa86951354b5762553b63943555825ba244f5125789da973d50d5548b262f410af28cf31453b2ccc13c891304d20d658cd23c8fabc967174ac9392695a767799e5193e59bcf1251cb713b7d4b5554f55da0c842ac892ecaf8ba4e8598e608aa93e93a9c2562ea1a4ebb42dd66793d50d2733ddf11)
(br 192
(br 68
(k 6 11 0x8dcd5414543e9173ccef41ce320264a6e6a455075568226b4122a6797e5aa9a2ae6a6922e799de81b25232722e27b1742ca350e6a969355f63e8d91f5044e92264cd62aeb)
(k 8 15 0x13a9145555057a46024ea2b354f45a93d5554d5f52d4d53a5092a5104d22e71a76429a8f34eceb4d67a13b2deeac6c5d358ad04123354e8ea1d671bdcdb30e2a2d4554b51f4d4eb0d68fa467a8108ba161e904553a91a0c90a484fa127209546d26e79a9e5f57553676859d445e82b8a3e47cf73ae6b151e67b9de8fa165f87bc5cf342cbf47cba42a6b3d4884f52d5f62e4553d9da6a9d2889d0f45511552d2d4f57651a447d40b24a794d93a6e2ecc79d9d645d5e269425aaf259d5335e9bec48da6e93ad34d216b4a8f7129aa5c7e7a1767b8c33ae3685a3f3d1278ba168fc066a4f65a19e77abe9ba44b51f51f5c436cef2bef7488fa38cc350cd62a69))
(br 182
(k 8 17 0x12f1172fcb741e4e893245bb16b394264966283332fcef53c99d9d791e6a11d69dcdcb38b8b4c2e564eceb5e5672e2959e6a10f2b38dcf427ac3186bf8192f24c2dc9357c6cc327dc626eafc9c63cee160823ea759e24edb33e2e12746caf60986e333cc94f5de15f2f49c9ec5c9e992ef75c442972b4de2e59d4b4ce762a71722ea3c9c95b0cc112b1f522608f33bc48db40ce333c51e4e9e986ef22e939deeb8888bb0c8ba16a8bac64a573bb8c5422eeb3c8d245d0724e891698bb26832d)
(br 72
(k 8 17 0x47d07256a9c5d3514d54d0352d412974f909519691f3bd0746e6a11fd4942a7c5d5342e2a4d5414bca5a3696c5e7ac310b176a5a75795464213a71af321a09122ff178aa6a23eb2c5d0b5c4894d49bc54f33b90b4554646d1542c65a064f95e61992559334b577179eaa6eb10b3cd17a6851d1e50c2c50993174bd1b5351f9e91757d4754e2a2265a38d1b2253d5950141d15a08679771746d0b2168b9de8395e8f1865fa6655c7d5515e61a8447cc94490742d3347d3a284c333d1f8a8f330e03a99ac9c8591b49c8dd2d3a4cd1f46cef33d1252e0246d4ba88db42d4b2cac4a073713ea78f79aa3e67ae3a98aa829785ad76559de60942578a16d8b53ce2480aea5096a8a9a42077d4eabaa8a2ac92e74d5064219f0b4bd1b2969bc5cef2bea5c7e7b3b)
(k 8 15 0x75a3e77c44f3505151666d9de7b96a5b92a60a044ea2aa111f49d012366a276678e4c116a609428fdc62a7904ea17215090a242af42cf246a22c917d9097514242d357d0a1304eb3ac471a049ba90a5357d90a5493b0602101609924296b272bc6dd8c97baeca284c92350146e6a10b75a429d99e939f44d99e7947c8ba4e9da167b8c930e6aa12162a691e64a881a666d9c67799f111df154d8a340cf326a818ef888db4ec9f8aa6cfa16a55cd477c44c12d297a3ecc9826975a252d)))))))
(br 144
(br 122
(k 8 14 0xd314e939ce5b97d565669d294624a2a0880bcd072deb22ecc338d27888c49455950479a76a0cf45d5a96667a93c44b25e54122ea7c4497a7693a0630d033acf78b964505a1368a53a56551445a15044eeb2d0a8288a74fa0e340f1a750a3c5d2741d4f3d22e81a74f713a9e9e6594093d08f3dd7d1f62e88a74d21c67b9453b624931e675a0f59444813cb0419e5da0665bce8e404a5aecf736ccb13aa59032d33e2e45ccb33ca59d8a3bcd5f0f75d95e1d49d20583171826999f2f11760ceefa146719d645d4f1f49f609d45dafaaaa748b99f3d88895afa9d1d5556855d256699c73d3bc9e89d2cb068291)
(br 96
(br 172
(k 7 14 0x11f3ac3ac77b0e072f12729cf780a3f3b0af164bf27c4f97e791868f97e910933cad602f350447cea939755553a5558b1117b53c3cad6028fa5a7bc2c7988fa8671e158d5d67624eef4ecc9a0a1715038d8675aacd757e5e57d532ae1707)
(k 8 20 0x9ed7cab0c32d5ae8d9c6959ee77a4e46d274f4e32d5cf3b073abc9f3bd1f9d9867587b92b472064ef329eb0afeb7ae6958c2cf6beb5c2cd5afe3ae6e17481324a5aaec3abe699e95f2ad3b2fcef4f4b393c5c4f4c58ba172d04940992234813491f488124fa811336b90b75a76939a48fb253a86840cf742ebeb49a67a0fa3ca058a0f2c9097a3f0338cf3619ee4ccf36b94f3dd1f43676690d29180d343ad27798316bf5d8593d49e2eb592d4f52f2d327a6e84b5a762d68ba6686a3e9b9927d1a4b5ba9874dd3345f1aaf8af3acd70eb35c5291216a5ad4c39e8c32d5174dd27aac442848d2471a45c99a2f270f734bac71a1699ced3a0d739d173de7642d2f45e4e692d6037d088a9e9da54652ac920b35553d2d4ed4d4e9c59e98a2aa4913baea1a3aeab8d075e36aa9da74c53e893a775d0798ba916ba778d53e2b41))
(br 80
(br 82
(k 7 18 0x5f54124e39cf30e71e6695a9a624d34639224b95e9b9ce6996b113254e16b4d444c93f93b3cc6196b11325260e7ba992a740e833d10d9da06a99858596a092a72d622574b5bed4439d2f1a75d10d759a741488490c5022e837e24f2c524e0c53cad34d24e83af37d5796b01)
(br 192
(k 8 15 0x404c52764ed8b5d071ab73baee3479cb48baa679a773d0489647d2893d4b4f31249734c4e9e6699547d4089d315014f59222e71a169d27663c0455d033cd47326e6b4cf4d224e9d9a41a6e6b4cf56b4d13aa6a7a244b2274c549c2a922aec54f72ea64cf62e27a7bc5d0d46d033bce39d8c33bc9b38de63e871a74bab1a79c5435caa799233d24d04504d31a4ea1a4912cc6ba76b51c7414e93b41c49d3b2a92a48d742e9262aad6037d)
(br 62
(k 6 12 0x15d2a24eeeac295d5ae168b93ba913a8a9755548fa16afaab8d2d499a3eaaa7424b1b15d4c4442c858e7554a399a74ba963b4b129dc07534d0326aa9da9f8d53569577528aaf341)
(k 8 16 0x30c61bcd0b137bac5ca7cb44cd6b398739d9d645d0342e9e45d3b658e347cf342e4e86d3430e7aaa8326eac6ec53b1124e819a6a5836d5e63c042ae6671a06639174ed869d22c619167914df408d40c752555f3b18f27808c39ed748ba1642d1f9da225ad3b42d5f53485a9661c467ab515e6993a2766995f855ac5479a768b8875393a14f0b54c1754f172166baa693a2f7d09d35c93348a34d4544ea7a8b9af1122abc90745d154e8eb41618a71bc25455234ef22c5d348eac3558539267ba173d10742c3d539ee2ed441cc756d9de3b91628a74a0c55920af8be248da2e93a2b412be9da2eaaa4f1122ea690ec92827514453924c4a4e459e58a27a809ef1742c9ecec80c9d5306925c859d897a2e9d93aa77d11693a7b4d5051517945485cf4d24fc456a91))))
(br 100
(br 82
(k 7 15 0x1cc3d42cdb2fca32ec511f497a7685a2e7925e85a2ea0a440fb474cd1f5a69a968691e4348f245be8c5246829d12f2e73b0fb69a689791679d3517ba8a7274bb0794e97645bec049d94ec390742eba14f5d889750ca839ae91a0a9b3d15d214a242d22574a7246229688d21479116fb51)
(br 172
(k 6 9 0xeb3bc29e9aa9891274a79da82e72764893340d3b4e9032ad8a30e032f25a2ccd73ad4faf94f3dd339d9570b20685a2af3)
(br 72
(k 8 16 0x6bac69fa6e81a4f1724ef31d66b9570b08fc553d1492745d1f3bebb3b54c5754f3a95d8a91f3be7a6293b112ba9d95d628294ea7b4d0eb42c8249ceb46f4247cbf6845229c61a16294eaa37d14ea79d65d9ee4ccf74e90d6283acab9ba0e79e0483d75758a8559de8397e750eb3bcf741d1e3ad8ab3994c09debaace5d9ed045d8838c6bb222a7cccf747d5e22d56222af2ed0b29d8a222858e75ddd4a0a2285d5430c8ba6a97854e8aac46a27d)
(k 8 17 0x6048124e61a76858c34094d0d5152898d4f4939d69ddf4d8a4f4d0eb3dccb8b9b62ed3329cc340d048207740d15399967b9d7171aea189b61a66b59d70b2ee40e4f2f1038b98630d435391f99969a6cec4f52d23f526169b4f2aa47a3ea7c44d260497a768dad25d6024cd3bc0d344aeaaa7a76bad04bac44fa9d0ef40e76798f361a169e9021360a53a3cd4f2725e88a174f1364e8af31c6d4f4a1a754f3b34881544792ecfa8d))))
(br 60
(k 7 15 0x1595b9669d31427daeb508a0ca93df5752153d5aa9457a16186af809114e89f44480a757e27c832747524c651749b23e204bf7989b97a17591598aa164553a9ec454d5a8bc84f97f7d5d56a9ea9b01528a52058a91)
(br 52
(k 7 14 0x2ec61b4cc72142dc776ba3e3e93b30eb29d03d21576639e6a5075bc857d767a24ea7ab297aec79a2e97abe025e5155545d95e5f86f53ccb22c7729edb1175da0452bcc053a2ec8f2bcbf4357908baee859d7799ea1b11528754ec354548fa773d2756a91)
(k 8 17 0x2da549d13a46d344a899b5d3b276c34ed645ad175d9462a93b45ce74e90a276faa517d165536b82bcf397b0eb227ca330c8babe9e3cd0b54d174bc85a5e8ba74c59395d3dcd33149d4f46293a9e9654d15eae8594edf6762168ddf5175297945c759c66797e7516475a1671a3e5f8b33d13b38d466994157d5557861a76bb2aa61abc92c508fa2e67aeeeabea2a276e35ccaf8ef9dcacb29e899a2f274f57e2e667a6e8fb0f75a7a7433cd340d0b3bcbf31461606859d6599e93aa588a4449e8e9da169eaea5d54a25e3cd2f22e8152c9c6b8c494e739dd734ad4b3b1d6fa4bc294af1f64e6b97ef31d440cd32bcf7ae94a1af873dcd32befb3bacad49d8921e65399e5f9c65924f3718a5396a52ced3dc485ad3bb9afa5157d552969a3cc3e9865aced0713b2c9b70bacb4381)))))))
(br 136
(br 172
(k 7 23 0x40c1aea1966a7c04c53055b81a96504b329cc3719b61c74733ddf2705054f8098b0352ca730cef36e4f3f24e9fbac61aba5d9d66b95d2ac913055593a870b0e342e4e24e71c0d4f36e033b2ba9fcf436ce3779d6afa7685c5440e023bd4f7194e85a5f371274edb649ccf4eca099ed74de0624e7aa6ec133d67330c12461612750d8e59b05d66153d17d75a25de71a671f)
(br 122
(k 8 18 0x2942c87d24aa23ca74d30e3254a35b9175d99e46d0b639a68915e13330ca36b9c6a1cad2a09757e16d739cbb5997e2569bc2d8e39d0b3acd731e4e4f8a751c9f224a3a75271f5de2ec8123cb326697bac7907349d4e112955db5ca5bbe2ec1182529a65792727d7613adb27d7e6782f3754aa969eaec759aec11b66bafccf8b8979469393ea745c7d2fccf77a441765396693b6e3636c61b1e16758cb15edb0b36daeceb8b9dec9)
(br 82
(k 8 18 0xe30aa4e90b694ec6ba76619c67925e3c92a6920616a4ea17692667938e4e40c9d38e7689071b3d5e21a4f9bc39d2a4fa9c46e7a4eac6a5a4e9d9a71710342cd338e7a8b5d8779173bd0b40c9f24cf48f40424dde33cee45a24795a90b38d1f22e81ac6959c677a3e85cf41a51e9d6189da4e6b22e38d3b504c357a5435ccf3bcd32ca1c61a16a3628c342cd70c54a93e778ef42cab4ec9d7e9104bc87a88e73acd39e92439d4b9ea765915669a454e35c913f8619de791652630c9171a4e14ec71aeb538e021ae14602b54490327a9790eaf34d8aa10c331c62b5e068fa1622e99c9dce2ac93a3ec32cd03778a89671f42c892edd6c9)
(br 182
(br 117
(k 7 13 0x45d691749522e2dcfa458ef49c9f45d867926652e5642e5e27d419e9ae4909f3bcd75b9568912f49d17619564492f45d2722e8fa75769114b30cef9e9c61f65e8593d8da662ecc321b4b4ce3e51d5f1b6ab4ee4ec11151af3d4ce567792f52d3d1e4a32ce3ec9)
(br 97
(k 7 13 0xe347c8197e36d159399e6b8cf858cf7191734e3e25e93a75de9122e9389d3149381a1628dae8f8c51e51547dde47c9f22cef71a8427ad752cc7858d7819c640e4e49dde52e3e3bca34f556c125640cd797a4e9e9692847940cd78ba3e47ddec9)
(k 8 18 0x38cef0794e89d214ef21c7964969124795092a3bce30b347e566493680a5ea3d3c9f05da1dc64f98ea728e64d0533608bb2acaf9b64389555afd1f206979b69da7c6d93ea728e8f99262a76ef33c6790333d771748c9c348fa1a45d1f485b4892a88cf45d3b1b72747cef4889d8c593a3e914a89d11f8ba663e916a13c8e331ce71ce4cd3b719b653c9c7194eef47d824f41b69b4dc8f2ce4e9eb9cef47d92af0a34889ba771b49d2f2365ba5e9dccd1f42c97a3e9f2cc7797631e1659a9d8231ca31224490e09bc1a77335196703648b35044f96640ccc2152742cef6d966a72669390a8b0a36090a3c892409f542045aee1633e06910ab33c923c86db14491e582509f52a206628db508915a52aaf099a3e9ea5522b4aee2ed7)))
(br 72
(br 95
(k 6 13 0x27eabaa267c0d1f42c4da3e4993e518af90eb8c0cef47d175785133d1761d3c33c8727e9e538db40e8261a668b93a40d3347cc35a881d3cb52ac55b0c71a074115667a3f3326681c5f5327)
(br 147
(k 7 14 0x8f92a4eaec6da5eaf09580a2a19f413bd3ac32be5d495a0b148589d3bc61c55b63be5eb514b33c6da5f876190b51c52eca97a8f8330a62d7ccf4569e39d1f25ea3a3eab30ab1ceccf9994b4bcdb1b6a599f3340e2e266b1a97656248ba2b8d33cc52557d556822174b09f4ee66afa16778c38ab6d6ba9)
(k 8 18 0x4f656ef42d1f103958db4f62e45e660c56da073751c9ba8e61cf63685881a832b2d6a0a8e679871b42c39cc351d0b33ec64fccc4aec60afb1b6e6681a7b17d493d8f8af28e5ed71334ad2f47d6a45d1f4bd764bd1f5191b33cef12f57606a9c5d1f5790b4fce352ccf47c8199e6ba5e95a7e8fc5c9599e97bbd874f06dabd4f52d3f8b89fa96aec5e5e69a564f93345cc1a7ab3b5e064dd9e8f88da6681b5e167191f33ce3315df3b0bb9586da972b2ad0b738db52c9da9eb9abe9fa962574b53d1bd4cf50d8b90322a9ecac9ec6ce3304c977855a8cc92d55f15671d2c45ebf3d13ba5a6622f4b9eea63e27abb30ce322e61ea65eeb)))
(br 100
(k 7 12 0x81c9c77cec8ba06d70bf23cef47d3a42d1547d42c33ad3d1ce6b9d69dccc18a7a850eb3bd3a274853ad420db95a6ebb42c93a77012ea9db1ac29d73347d8249d3346ceb3bcc547c85cc93523e892fea27d)
(k 8 15 0x69dd4bacd5650eb53a163f86720cbaa76c6c053a1d74b8aa84bf12747d3a4dd2726e9d9d64ad014de6693b6c3aed34b1ae759c68190335d5e999a72f4f41f4c524a55426927a63495a8e93a743db496418adb3be4e698a747cef6192747d2f4cdae4050b4551f3be761d49d758b2916aa9d4c52548fa669da4e9b97e9d2bd152c93b4dcd74ac4ee569b91593b6c75a4e5949d2ee9f2f12753d3b6da3e97ccc22ed738cab4ee6eafa9661cf42d533939aebf34b0445d331c65a9df3b33d3612f3bd3653b046da3e9ea6655a5ea16b8db27a97a66c17592a103314bf439de67c9c99a068ba162364fa76a324d5740d0e4ce5e5fb5c8f9964f95647d3360bacfa89)))))))
(br 100
(br 138
(k 8 16 0x4f8ba915b44688dd8d1411faeced2391112468f723ea722cc34093747d3d48e04938892748522e76619030113b48aa6a2d4440cc7a7abe59a7ea288ba8e85aa69ea4475a9e8ba976d1698ba169fa77459591754d478f89fa9ea2a7683dcc63cbf8ba3eaba0ea79d74b99dc42972b0912cebb274590b49d1f24ef3539072fcf347d8642cf31b63ca8b3b99d941893618693e05454e9815151224f453c82aa24652bcbc86922cc3a2a347960853d14c3a88a330d334f47bd150229e9398699af3811ee61d154229d174ccc313d235456b95122dd651587792a2a28a52335216244c150cf34064e57d4b8f847e76e742cf399d6428cf73cd023ccc35093722499986a1274829e836cbf53e2f3717f3349c29f3a93902c8a2ebacd49b9423b975195b64093e9acf52227aa1a0f272eaafcd6b341)
(br 134
(k 8 16 0x4bcdb3ed94f727ca307ba4e348b301c0af28d5b46050b938af22d869d86224f0124f6560946b6a842a90234b14304ab2dc9f40ca36b88fb1c43a66bb28e4e891664f946579e48ba3e2bcc142ca728dae21697a9f2d13f3a98b1f4d58628e859768b8ab8f9d489282c59d85d9ee8fa167517651a248595d9da2ec593a444492e46820cd462322c51768948ad235d3b49c62a1644a44f2a51224098605da0f0b35d1f3bd3561a9e9129e61c064e12f3a9129196a8359)
(br 160
(k 7 15 0x4cd431334e9474ce5a244c71648920448b0423d22bb1812094a608a148a767a05793e6548cf58a3bd2b26657db5631f53b27a3eaf2aabd5437bc5d0325e12b0c6ea20a7b6d0ab2dd12f52ea0c485cc8bb25c9db4a962f0126a9d89d3be7a628938da408cb350656da6a409df3d1df3b488912853b52969304fa25e9da96031b)
(br 150
(k 8 16 0xaca75071d64d98e6d93e5194e59987813d48f8c385a8e9eab21ef173151fa6844de66a15e7bc5c539471f06bc5d0342e561de3e9d0758a57935e2e8f8ab85cf427e2e8fb16e2910bb3dcdb29cf51ee0a67a62a44b38b8f522e55a44b385d842f2913a90b1d71f49d121871f2668fc5c8bc2d3a47ca32ccbca44bca747953c89564759eb044f49e9e71f122f78b91728ca7102c35e4a58584e98a2bcb729def1727b2f40d1f2570b41ee245d2f49d1fa683dcd2288b240a7489179c0935272966aa10c3295338591fa391b97a9e1e5ad5566b51)
(br 158
(k 8 14 0x6ba7661a6618262942529235d4d54f4ce4f0b0c314aa120551186a6b05b64bd4f4ed8e4bc97ced662a32f295de30551294a19a897a764d5339ba96db20497bbcc348c6ca2862d0b22274b30ea449664d4b34091579c0845225795853508a93ada81b48b349c2053a44914c55e4f226eb4a96c0af26905d449663abd440b223c91ac4d158249d4513b5be668da7e93dcc6a6e2d6b429aaf34b4dd22112a291ac11e479a766193e40a46bb170af2949153a666193f55d5d30e2e42d534cc911ee60c5e971f)
(k 8 14 0x53d3b0c7809ee2acbb99883ccc759e683d3e17275e451d0b276839df5120f79539862ce671b0eb998bf618c32457617eb1982c34cd59818518f25fb0d3393c7c8fb0235c9b1dc8d60ae23dd4217e81ac693c2d791825f8f3331b65fd1c95a86f71ef1f4e818942468c744b6d271274e91a5149744afc31d272ec632f17663a4eaa89d31f034b127a58b32ecaf2adb65f8c3a29eac111aa593b49d3a609125b9e493bde0317))))))
(br 160
(br 138
(k 6 16 0x13353c479233b0db51dde83a7b271372c659ccdae4cd869d9915d5351de7bbcd472c6226bb3d93e044485d99e5f94671c9d3b30cdb315224095e2cc042bd3d41d4393a6a274c52260359)
(br 96
(k 7 23 0x26671a57354ec3ccd330d0351e7abeaaa3dc55d4754d37ba9473debac6cf52dc093d0599ea549ea04b2afaaa8b29d1033ce7a2ac8fa3a66aaa86893ddea3ec5c48a9a45cef10257926c514736d4d63cb76b8579c6db31c7540c955094d63c2d59883ec547b8b1612259c68d72cd8b24af2c4b436d0eb9b91751e4e9d987819e9274ccc32bceb4f66a224fb1b0c54fe7617f334de2e276b6c6e5e9aa5b0d)
(k 8 16 0x912d44896481a7e9da9663cbc529ee698b1b5d2b2574f1e7270a515576aebd53b4896d53c40f32f51ae32d2b2fe4ea789d7aa769124c5c45eda4698a4a89552da48ba6ac68cc92ad4a7624f755e57d4ecb3174889114b93a9e9d9ae978ba5b9ee49b686da071752a8499a5e2665b9b76d1766da4458e6640e4ea51565d9e65bbd4295765b9035acecd38b893a765f9a71740e568913a428ba92b69528d730caf214a55094d594b527435cd33cce33dd436d2489799924d3c35cf78b9e7270db40edaa6aaab2b3abeaba24ced2225f6d40c40e2e79c9c93a946bd3c28667a95765a96f3b44c6c5b449488b6925424ed1222e91665694cd4a9aab30d)))
(br 138
(k 8 14 0x6197e5ba6f1724e9bd1c7bace61a973b36c27a915a94251439dc8a10729124e79d087be049ea8a9d0d749f02605828918e819869ea84792066d986913483cad4a313b4540cd4288fa1f53a4688f8c52d4b33b30c51d352c87271c9d2260493a7461a4e913489a93b4e96ad726aa3946719e727448619c6b5314a324f6d40e2451547509452d56d0c31768aa13c89b23e7ba7447d865b98ea13494540dc49d8a7a8e73d7d4b8f871cd54351c60a8662966f393883a073b51cdb15e6dbce6759)
(br 158
(k 8 18 0xa3c0cb33134b4fcd31a181d145cd0b0c3ba982bbb5c699666096bc0cecf5a5cd462459d66ba2e6afad303a78cb2fcb298250855d7e6aa3a77032e69dad2a5982c316a579825dbcc59495275354ed0260ace2e4d60f272164f94549c9d9a615ed74ecc13dcd3a6ae3732767a98f2fee34b4de2f331698593f55c5964ea7a777324e9de1c9d8f75968ab6da62e9bcbc36cf330cd32be2e20f2714b42d034fee345509332fc7a9831759cac22ea7cbd5d6b8a7cbd33575eab1b02a288bd964e53d2f574aec5e7606be14cf29676b193f53e8a53ccfc09eb710c16b8a531d436528a7ad74b8adab5b494d4ed2f1766397e799a7174ccb1891c4ad66e54c6199f3ba5927294b51455b6d2811244ed63b8a9a7a9e425f712c8f25ab05671b)
(br 134
(k 8 15 0x45d1f6bcdd43057983176bccc4cd176bcd48da661125a9836d0bb8da66a5d3daf2f0d722eaf57d4b4fccf8d857a7e4f9eea5c5e6652ccf9a94f1967b9a74b8f96f1b6859e67b9c73340c5a966609c74b4fe5f3b19e998a11965fd2ccf9a8a5d3cbf8f91b2bea5ad34f2aab9a9671a073b97b0cb2852df4c1dc8579036098f7d294d20a51556a4a946ba9227bdf5021a48930565d0865a0661a44584f2d8b32a53041474234e066a2d4a151c8bb04a520713270894fcbf53dae6995e6192f38cb329d5d2174f12271b0e4f59)
(k 8 18 0x16b2fd3339d372d54f58d3b18738d3b4ad86a7845aad3b9998e33c6ba568396e739965fccc47ab2b99ae50a96b3d3e17270c122481332bbd5d811126196e409ef637a8aba86999815bece2bcbfada077d17fa1ac6add7c79a0669cde8a30cbf2d46d97e40a5e7bacf4511abfb5757a78c72ccb52fc810818198f45176599825793e4097e5accd2f6b857b6cf753e760ee65b0ca78eed73573b0f73bbd42457669942618f25987b9678160a34bfa58b7305670d7a7d2c304bb57caf6b9ce63a072f206554d759d223c98259afcf7938449665fa5eb531c5a9e4d32bcf767c5c5457651a6629d1720659ccdae26683d154f51d5e286ad982c096eb7d656729e4bca359cbfa28792fea2c0df5556191734cc34cd519d8b320ea72565fb0c79a174f2aa4aa0659cce4f1f)))))))))
(br 160
(br 68
(br 104
(br 122
(k 7 15 0xdb1562749f33c953dc33cf7b3a772d5d8c73bd823bcdb5b85525d631718e679de4cc4e9924d93f1736cf35d942324a15b877c5cf34bd3360827c9b2aaec9328479a76a358c4c33c8f27d762ed925194e509de13624aeca728d620dabb5b983230bb3053f32e2e5b98e7799f11)
(br 72
(k 7 17 0xde07789a4e3aa1b0745d3e4daec1d4875da9c126bb32deea312d8394e5092665aac75a1aaca4e89a2eb53bc7b8a32d465a5a819e7431f47ba070d89afc43907ac8428ea49a06bb28cb525a49aae2622653d6676cf)
(br 117
(k 7 16 0x1174444ea23692229ee24c914e4f98220c8f27cf3558b4cec86cb503215115d843a748d25ca127cab29d8e1364faeca12aca3649545a98e4d51125c932349b1fd761ee8abbd46226918fe88aecf328d564f8f327d62649f444d76609561546d588bb284ef2ad92aad144bcdb3bcc72ad473ce2649d3388a1b59)
(k 8 17 0x45c77c6d1514340e2e8aa3679da4c911141ed264877cf479cdd431e671a072b1033ced30126b071de7b9e64db24aa45507404a3aca51d378a90780a6b69136c93ec9c40cef889ee36d4383a1b59236779374064eaa95583d144f96e779ee3cd4619e5b9dea30b73bd467b954495884ecf33e8cb43a8c214ef41a666da6d6a146a18652a1b6678877b93ebb0f736cab5da7e9793e51936c910e7ba0e4f8fac71366d98eb52863eafd3a055214f73256e65a8c9d1568ab1c9f508a127c50a229d90745cdb2ecbf8195431cf7b3a87595148a8b740cbf24c9b3dd76799f58313))))
(br 128
(br 134
(k 6 11 0x97adb1b40d3326a528b29ee2ea9495b487b96ebb1eea364c4c5454a5885d9849764cec4ecf797aa2332a5c4e475924691)
(k 8 17 0x17640c913d62f2f4ac2ecf32462e83c9c939037ac8c529231b45495ad42a9ae35cbb0b78ba5691e653a5389d52d037a8898a3939ea6badd4222f991765191728732552d261528a345c2d92ebb34c4b9ea49588899843e94a8ada55912b4ce27994ed6a8107d589ea24d152149598e42c9c8ba468994631d2f2053af5cc9b40aa3ea849189855a8450a0e919389bad5ae245512146d7a844d63954f56d18f2735d453d6d226cdb11736d11545766394681bd54518e8bb5d92acd7428cf529462514f52caaeea4c2a887996291922aa9c72744c45d274ad13cc8b127522a8bd4889b640e26a5c48e352c93a669fa96baabac4c4c665eb2354466626938c92c6eac4c56b3352aa6b85d96e63d9cd7545ea1854a35c58946539ae88bd4a5b491349ca7446b295))
(br 136
(k 8 20 0x26e95aaa53e7a89cd420663a1cbf35e8e9dac617e779825bc9c9f4edc6556a251ccf0b77793e67b8e2618e5fa269d9df2b31f239ed741763793e53b5cc527522244c752a543bebaa585d98e53ac6ad99f5d55e2e3acdb38cd333cef918b7a9e9a99ee335d475564ef514731cbb38dd64b537898956bc342eca331d2729e569b9ae8aa8699a7a4f5338992b45d3f44d274cdea1d72b24697bd52735d334549d9de46f133dae8ef31ce786b242da939af47276e39596d596269a8899d66496a52aecc538ccf8692a38cdb56d1334d3f33c6a6568b99f357ada481869cccb125ee38993331dd6678912958121a71a86eb1174fdd74f02d6d2b133d4a1df75489824b4e34cf02aac4e6a4347799e63c4cda0bb8b9de818e333cef89a452a4d53348deb7927e899eaaa8ef3d52a638ef3d5132673dae9133ad511ae62a461b59)
(br 88
(k 7 14 0x11721e6aae9023eaec9aa2a9729ca309722cef28dd64394e3e9b449ca724e552948f9a855104fa2ea4436c34ac922959ea154759cef5ae89139cf54aa5a3e87aa0696c4d1b28a0b2a19547d255037ac5e6a1e7134ee2a1269da0696c4cbcbae1ac1)
(br 80
(k 7 17 0x53a4e554acf5324a53125a4ea468591d59281d74575925a8fb154b444d03a29133e9ea17989ac34555410a4eaa95679855649f53d0f389a2ef56088aa4e5d1547d325226596a52cd4b492264c3445ca31556e81)
(br 74
(k 5 9 0xa726b4522e458de53a444cc9f89a0e6b94e13ebb31cb78bbd50d)
(br 134
(k 6 10 0xef17663a06999dea51565f91b39ca75187bcad1b63a065bb5c3cca7bdd7631d465bc4c75a76184b545ca73ac91a564cd9297cecaa35c7591326cba9340cc4cecfa2765d3ad22c1)
(br 82
(k 5 6 0x4ee368bd744f63622d032ee263ac2c8fabb40e2f35)
(br 90
(k 3 4 0xaecf52d0fa48ab335)
(br 72
(k 7 14 0x13f033d4a346c9329d2b4b464592564f50d729cbf3bca3328eac99ed748d9b64389335ce7559a61ee79c4d1b13d1def264c5cd75d91746d274548b1dca324c6b946c9539171ef1319243c9ca75f8bb28cab29cd7274558827d6599f35)
(k 8 17 0x1b47d10e2aa2e53a368a8dac117e439827114453a7a4b8b74ea065185ba2e81b5ceb2ec819f48ad144991e96947133d4c209f40d553d5169eaac459ea21d3ebb26ce249c819e7134f4a7a2a91a4e19303899f52d24e35d618a92d89d6449a5b450f3898799df134bd333de2ef560cd41053a5191630822cb2bb2a8bb44cfa6b8d7539270ab3d4ac6490344d895a4fa45513aca8b354b5821179ab05ea810939d6555143acab438aa7ab68bb3e8eb4cd895a450d931506be2563c0cf52b5b54560860c56b228699a7a8198267c5c4f4e360c8ca37a8c0ab245cf49ebd6275d0c93684fa564db26ba1825556441408fac5)))))))))))
(br 180
(br 172
(k 7 13 0x27a7ba6aa3c4c10758e74b3214550d12d4ef3a8aada93c44326069f8f339e4e4be2a5756d53d3f56cdb4ed3788a1b0127a968ce9664288b040b29eab72f898b2a7a7bc4c9596a6a0f353d2f49d07ceb1a594d64244cef19d2fd6242a6e46c0d0188a1ad1)
(br 122
(k 6 12 0xa38da42a6a2ec124ea528c260ac67a31cb1a972b4de02405354f5437bc5c4f65693971344851b65a14ab28bb3e8c260a7a51ac66b131a23beba9baa245d272366b11)
(br 162
(k 6 12 0x45d135e56122e81a26b2aa27790ad15c49798e5b9aea59ee15e63cad378b8799a31393881cad5b53d794dcd14ee370108d88d4be27a9bcaa33512f4ecf789ab63466ebca6b15)
(k 8 20 0x1035f64296d1c8d8e288d442c65b5b22e6da3693a26ad8f744e6f1508d909635d2569fa4e9babb012236126f7913b579866ba265964e0a18bac6ba5d561114d14ed5d889799a8164d14ea0651d63756853b634c56a55156e427d2429694f44d214d4fb0d2fa9da4e41dee49d138aa6e56eba484fa4d52d3161a4341f4d73dd15dacd6f38125aa8858a8e42cb44e90b0125a9b942f7545a228e9da02b13153741eba284d786db53d0c52744edd62296a2ea69179e8baa571725ea18f79dc6c1b72f39cef8d850b02a1c6e2f3d226cecb6e251c2c4f78bcf6ba0f789de4508f78b8a189cf66a39d271ef172c4a190831cbb28cba61125354861aa5))))
(br 188
(br 100
(br 134
(k 6 14 0x305aea7a2649184248c255564518f746d034b5ae1334b65e8baecef25af73162651d153de9eaca443e86d488c1124611b69f9e6779ee9128e26b10779ef134b4c2cc8b1488b13dc92a5)
(k 8 22 0x244b121511404f5454889453d60260852924c12767a8a964559ce79a0e3dc9998e91a8aa7aa69ea6ea3e0503266bb2bf4b3ce264b489a06a5a87472eaa2963330f5284af32e26aaa86f7145ccaea1eb4530c053d8b9753d5814f4759ce81ccd514b6221eeeb2fcc318e779e67bc4c3bd228bcf456cf79bd1636184f33dd45564714f453aea7b93ea794f838bf35cf33de269ea4448a8aa18acd4155351f53d4e85525d3d5884b954759d44b4f74bd352a9333cd233dcbf3e9134de8a9d2847a9424ea373d1454ea7b152492d4f5153d6a227a7bc5c275d71b25a429de28cab2767a3ac4d0328691a9e5f986a292f2fcf7898759ec5522d112f3d4c258a6a9e8b13153d46d459689d2347d0bb4f65e7789fd2cbb28d033dcef969459a985993329693535e7a62a46265143ce26914f62b71))
(k 8 18 0xcf90a7ea5c4ce70a590c0ceb242ef4353d096c4c3a9e6eb226798bb3defa3eaeaaabd6424853f55cf344ceb86867e755557e6ab10aa758da3a8679d7233cc871d4c324697a0679c849fa5e9bc453a4850a4451a3ad2f5a85a94730d3a57c4c8540d3d43522d10bb5bd0339cbebd54b22679ab72d909133acc33d4d7346229e879c4cf54a87bc4ca9a6691c1d3d9ab04123b944489e557d634dcacb3560a7a86c544cd2325535435114552301))
(br 100
(br 172
(k 8 16 0x24e61a77013d4ef15d97aa64f53352e6a0d155c9cf530c754ee47070f74fcef4cd03cc8c097e3ea748d245a22aaad9a24eaca79bdd0324ec0aeb33286588f735c55abf27cc9e6a591b0124f3d9ac4c9a89fa07992cb358989795399a4f99574cccd53b546020c12c6badb2bac713a559620ca899ef912058948cd67b15052d1d3b40448b16467b82bcab5953f3dd232f4d62a3dc408e22ab1457a26b12965b0d246659e673b1a5894e4bd7358d2326aa7c4dee62935ad8d1a88af18191c4c85246cb3cce7266ad9de89c0eaa2c48d294c5868b135cc0a458d2062b21)
(br 138
(br 162
(k 6 14 0x143172c5333dd1b12f4cdaea9a4e63aae7b9a248d574ed33ad9351a32f4ed33b3c4c3ce274f071244a145c8dd4b12142609239dae9a337)
(br 72
(k 8 13 0x12f4fd1b25f3b4cd270bf3dda290ae256e6b1324229e6a40cdc29ca130c7bb46762fe270d22e9aa768da669391749d3b46e9e2b6a7cd4939ee5fb46262a3211af5d9b883cdcf715e609564f94ed71aea59ef1330c7b9ce6bd3e1ba915d5c5519090224ef72fd1368a6a54453e2e97dc44586babdb64fd743293e889424ecd7533d33a4d49f34575898818bf35ebba927e6e2a289ae29aea48b2059127c42a3689b467b89)
(k 8 17 0x6053f46d3b4bd3349c5f9234d4aa97c4c4862e7ba969fa4e8da769792323cb3315954ecf34be274f2be9da064ed032a9ae97893e060f4315eafa4e46cf76b9d689aeaa78d71c46babea153c6a55f26d3a50902a7907033710793b3289a9eb89a3010e2a789086291841c09551a0f72aa5eaf30d13509630d0713ad132a9814697126e30b53814e8b4a78fe4698a5d8db4ed135895e2ce9ab1c61a9e89a768136c619b6d11853b3d)))
(br 134
(k 8 14 0x2c2d712f4f15e518936b8af28e7689ccc559962349157a26f70839ee750fb6546ada30d1327651986899d4899ce6148aec12922518bb156a79965d97e89b42f730a94444c23889daec6ba5e7b91690abc4ecf32fcaf7ba8d1348889abca350902c51de818a190a7e0f7286da90abcc12429f982309f46293691122388faa59d85da96f728edb3bd0389ac43eada162af0c67640d4b31e263091b0fa30a96819468d619ae27665a7e6b9ce7b98418e654b01)
(br 144
(br 82
(k 6 12 0x57511adb1483d441766525c46a5a610836d8ee912748228c314448d2bc8891a9d4b44e9767ba14b25886398459215433d)
(br 158
(k 6 13 0xc52bc688c29d17430cf341d4e599465d8de8119475a4e89917799ee8d3bc194751890a96a226272215e5daaa6293adb14e51a0455bbc82184af174755091744da291)
(k 8 21 0x8f41cefad907a3e043dcbb1d648ac7033520e658eb4ed27305764ad434ed2762868bad6241d177bd745d889a0e77e04917b89158df422681a74c52c7037529e81820f5d75cdc9ab1b4f4ef5253d4368d44248f741d1335d3a6a4d48c349d1340cb2412b64df02d11135dc44d48ea8d3e824e6b9ee99ea4fa9d30873b529d4084ad3a89a2257965821074ea5689ccc2269d304fa22ccb28c9730bdd420212c8223dd4268a750a184810b2852858a116592ac8124e40a269d226610b2c15883dcea2acd71d59d4e8bb4ccf72084162ea440d3a62a8489ac4368a73dcead148840d11d4bacd711b48f521f6074f0f775a9e58b46a35520e4ac56d3a54d5553f1ad0c4d077b844eaaaed6d8a4ad0341ea391)))
(br 136
(k 8 17 0x19158533544f54047a9de1d677a9595604f54cecabea5a2266be04ef9e9648986673b6555489a96b3e04c0b1375a38beaeb61998bab12a513a91267819e875cacab4dcd73d5334f6a26a42ed4b31e2e89bd4b0b12a554603354ec95a3681893ada6194f2b256baa9697b12f535e8e3d4b332cbb2fcd72856da88666569fd853b5b6661766bbacdb39cef1221d491cc9b6b19e8b1236035d09d234a18b88d2848b46d3f89a4e28e99a5e9d25d3b24c3eb0ca32148d28606638a3a6647a7b1731dd620697a96b12353d215ded1)
(br 137
(k 8 18 0x13f56d6d1f4f528aad9ae7b8f799a968d8819772f4ccc371057b2cc32ccc72ec9b2ae4e49e5618f032065db6cd7979e65d56591e64595276286d0c72ee2f711767798e817b971664a399cb43d4a524732a588b9ee639df2d53d1b58c8bccc52922779eb2fb8cf4cc94652d6d5f4852fb992fd3a142f7147339689d3bc859e91a2745f9df3d48b44a589129576332d4aab470af8b98e4f9616a4a168bdd3a14b4f9427799668981555438bbdc3acdb93a7e50e06a5d1d623dcbb08266461b0a745f517b08f5aaac666146479667aa04c7284b29272ef32aa8c44e91a4920628c812dca17aaca618085796250a44489664cd1a58bd493b22a5aeac4a967b35)
(br 141
(k 7 16 0x1993449ddc428e779ee8bd14d73ad2724f91958af3dcd73ad279b86594659936eb2c4bb1ef27aaa87351ae9d89d234a12c4fa22e56d4f275e6af29eadb0cd74ee8a14f97a777152c046d90263830a366a4d53a688b1778db3bc234b16d8b177d74509df351ae77a0422eaf7b97e2bcab77b45223bc5d90b170eb2ccc2588e250923710e2458b25092f9dd746ba4e50cd54b3d)
(br 129
(k 6 11 0x404db162b0a66545339a92730cf52953b80c8c4ce0e599ae4bca12c66a1455b49240a744bd5e4ea843eac413a31217329ba94529860317)
(k 8 21 0x31ca515e63a9f3d4d47b8ef4ae7a48d3d4ce6b2711e62a66a39ae2b67badf712c39913ad1958a3e669e284ad9af9d555074dc2ecb332d337a95e7594f51e4eb19a8a1234939ae30a742848d538c15d8164a13aabc3aa5d4b0ea2c93ebb1023aa6ac118562f51423286153cd12053a42db415e2854e36d3b5d962428c6ba25abb29ccb214f535d022ec9d688af35ca12c49d9aa44308621c461214508cef7ae858924612149d2c8579eea7aea459249128453f52ba984d72766a9ba967b1726a1753ea8a9d214f513a42a7aa10594d45d234a1204c77a943a78af39cf72fcc7938af4fc9d9d8a12758626aaf31dae4913a11a5890263bd545cc8c44e8a1635615f4650c7329ba943d51a50986639ae30d3a4d5436a537529862ea88c349cd12bcc71861646d27c8f1f4852ba9a8faa12355e1f4614e98e52c5e4701)))))))))
(br 128
(k 7 15 0x429ce9f26a429b69d254f521a43a4e53a2ab10f52d513294c391913226b1978b5234c52c62a4fcd74ce222eccb0f34e924aaa7a538924aac64e86e6457626a296640cb3938954354a4452f7a8c483a9e9b911276a5cbcf3332aea6e9dc8d15819134454b454876d92f39c8720673c9c4eb13159a87bcbd2386a4491a5e43a4e48c88c9d3a4696a2466dc1cf310336d5e5a97f1343522d1)
(br 104
(k 7 17 0x9b9de599633d1039e8f72cb354dc40d66c5cf702274752bc7d6091a274b39825fcb58d2873d48903a3c4c59d3f4eb1a58a8e2469d4cccf554b19ac1c44d07147898bec8d3583a773a19e9392f21e0679a76aa5571b2106797e63a8e9d2156d89aaa7aa6e2072f4dd335767a49dde29ce34689d60c442bceb589864891b0d)
(k 8 15 0x31ba91354cd0389a7641cf375e74a5aba598fa9a8f351d0317707cebd52724e79933899137ad5489a7a53d372fe066d9ce7a9d648d3b4f5374bd1577a4e4853b49eaa19e539de73a66939d6b1176a5869a27214fd3baaada86b14242cf55d2f8992140e6e9fa746baa6758d754f32539deaecf51548c442bb0391aae8994f49cbee444ce7b5d5553788893c1c999339ec4e6a9695d1f452c87a3b1a999ee4b6b69d9e79d2e67a9ce888e7939e681d564250d2741ca1a0f5d12750e0f3524e2d47122c35e0691ae835f7b819acf62ac1)))))))
(br 68
(br 128
(br 180
(k 7 17 0x89a4e45d036b9e6acd1440ce728507939ae4a88f0815764ea159c4ee4ed7b686ba54450a3b3aaa4793ad17a9274ed2b2554a664349627ad7424a04b5346ca3465e45dad53c44cb734e2e9da9e97a569526e95a5e89b469a34481a7eafa0f27accf43d6a31112b46d034be26a896a8aa4f0d)
(br 172
(k 8 18 0x16e7bcd54710f4ed4f4ccd129e68a669fcd6272f21e9fa065a9a20e65d956a58bb34c79306bb3519f037a98e17e5a98e50e7b5d27b3f18f4b55e272318258922898d7304bf2dc9531d3ba78d32fcf32949f31d4e27d03999033cd3b5a8972ad333cc9fa6679c4da31f0cf32c8131cb5576069f95f4ccf344cf76891f35d133ccae93b3cdae33eaa33cc13ccbf2ae3f030de4594e951c679865abf1f22cbb27e264d8bb2fc9b32c692ad22d122657606c79ac9c41e6aa38999e689a0735938539a33d9784f98ea71e7331e6d18fd1443ca531ce740e4697aa28fa4f111519d9ae97857e4e6b94a1f522a8d3c2071f6b9362054b8993b57cab38e4eb527693a9cd19aa230d122439362ddae44c4d54747d6a5f97688b5d2381899a8e53a5ed728e97a47136d82d4a32ae6aa3a5f1349d8e04d92385665895acd61b15)
(br 204
(k 7 13 0x226d494b355748522e81a7b4514347d615544593a368aa4b9f4519ef5d9a923345654d67b8111f9a9a28da2a91d44939ae9aaaa1a2f522ec3a0e53aba4a9a3270db44cfabaa7a53d612ab3dae953295575acd70247d4746d23a893d5462b89)
(br 162
(k 6 11 0x12689a063c983351e6266a1c5d1516e5d98e51c4c63a071f3066a57527594d19ee042671f1af159a9a351)
(br 168
(k 6 11 0xfaa6a6a9eb5c9aa94d122a85a1a8da226790d2d54a8f93b20679cd4a5c7daf8931297840ccb18268a078987cac6b9e63cc69bdf1281c7e6a36c1f6568fe2622f5)
(br 166
(k 6 14 0x13b574d74d53d26a9ee244d92e6096e31cb7899ae4ecd747c99a2e68c4e6a2ae34d0343e6e7ba2f1358cd729447ebae0aaab0cd7123444ed1368e267b81)
(br 170
(k 7 13 0x93a2699a7781584688f3b920424e63c4cd13d47d10393a467aa27c9c08d72c4f71e6819472748d131e6c3355b4938306bb81344d25749d27691a55270a393b452240c4524448b44817a83685a2e8fa5a93a699b7110d35ce2eb199e26c4da9cb199e65a0f5719681a464e206b19e71747dae58d270f669b06679235d2d62781067d2d2755c9134c6da9c48b455dc0bd66b89)
(k 8 17 0x574c0acad08f2d120413d51e4e284a326c9f3447d89e06ea12e68983811e6ca1ea4da7a31ca34f75381aecd424596a9a067194b31e2645d136b85593a5d9c661529571af4b47d672ce79a8e8f9aec134ca5a8e1c6819e727a7a3e53e265288fd4d57e0dd7021a2c10b160e05ea29f872d51f34d63306763d43d4d79b8cb9ae50ea626bf93b8f89535e9f81ae91b143132bb3b2daaeabed72a6ab8f52d5826994f0cf51cab8193f274555329ea9a2b13ba91b33c50a37133d5671674de07271924696a22b5eba127b39af5d4a95746d3b20679c9d1368e067b89060a6c8bb5c879264f93658981609469fc4c790a3308f2a59a92744ca535cb1a7e86847ace86e0431ccb439f447ace3ea464e40d0f4fd674362644cf32ba87a7f176b8b52aeb19b66124e6de054b35c48799ae89cd62b61))))))))
(br 136
(br 172
(k 7 19 0x13b42d3f43cd73d473a5e25eabbbd0b9da1e304bb7a98a6bcf427d2f2ad536b9c67accd371d612e4fbace3778a763c7c5a91640e67135552711399a9e5396a639df2d0ef36d3742d0331e766b94f1d6a8ad4a71d6538bf34cef5456a9196c349fa5e554bb8fa6633cef3061e3acef13e5f9771343e5ad1)
(br 180
(k 8 18 0x679d74f29cb545c3ad4e3ae9e5aa2e67c34778cf27d0f38cef938e38990b75b4451ce327e4e679de86a8638ccf898e342cc9759ae19e77a8e71c9c95bacd721671c4f520d33be8e71a171343c71a8f273acd7c093b35c44d62539ae9da4e86d1d0b38c89b3d4a3049da2caaa56a71ded133c6ba8e67c5deb3529675a76c0c546ba6e5aa2a9699e10f4fcfb4f2d4a533c2967645c2877a063e91b60b5cda3ae6a8692a29ec1cad532d6a5af267cd5eb51)
(br 188
(br 122
(k 7 13 0x133079589a64508baecef588f24e9173bd8263a545da1e6599e6db44639ae5d91b56d13af90e32cdb21ebb8b99e08b48d753d52d57350db688db3448b45e6b5525e9eaa627aaa93ea753e6a6d9164d48b36e6751)
(k 8 15 0x47c4f8bb2d503166ba228914acf4254459ed550d22e6795640d6a45ccf2acb5c091b4cd03d4cd48da2e9fa0685a86778919ecb496830485b6d74979ded1303352545a89577a467a7183bcc7ae92a68cf453d779fa675116a54555c0951d4cd63e1c65d9632d1225dcd61aeb21681a2e22d7614f3d3bc31cc935cbb9eab71713e639768ba664a8bb31e6b1f435d6a522e2296a1831746c63976819b6b522ca5abf33ae845a44c131d2a0ea4f9425532469688bf3bcd716acf1825892a5593e2aca3305922fcef16acf4891b6be044f97617e916b98e2ecc764a94a3a9e1771733e97a99a8910b5286ba47d1b2d702d4cd56daa89e99e6bc5d3f31cef1825d9aeaacd49aad4649764fb465b13))
(br 168
(k 7 16 0xdb236ef40c4aa1a63a06a510d8d857d5d87a8e8da174f2cf6395a5a81a3ed712d9e987087c5ac75d53e564ad3f86895434ef31e3eeb1472ab4b9592b56d4f33e6a9ea6e59d374f53554e3ef51ea35c95baca51d6559ae6d9def545a3e3bcd72fd1f3e88f9def535d4e21e9f17edb40e66c9)
(br 150
(k 6 13 0xd744cd13acef26a8698e689df614f46ba76759c6899651559599e33e1a77d1c89dbe9e3bc7592a52c34d7538959de86d1e2e5850d5a8eb3bc7794a53a55ad53e7b89)
(br 170
(k 7 13 0x15d2ba5a88a4293a4a869a075dc0843ccf47cea2cd749d1ae75a552218248d75eb891894bdd6b198943dea67b443d5a93ea7a23f1727a81d74d1c095d4f6c22553d1f44911f38dd687947939ae33e278119e758cf2d62633c9f9749d2d67a8fa4453a9e8b9a2aebd71335)
(br 212
(k 7 13 0x2aeb0b5a55d1520445c293757d2352d2b890ef3ad1329e4ed953dc0873a1f334f6c22ea87b0f47122c09eb572eb4b1479399e75a768ba263acd744e3f4f1d689acaa7cf448b4a4370289a7a8ad871335)
(k 8 19 0x44d43133346caaee04aeee4615d68facea789f99f4f59dae47d4f52867d3d4722f4b7aa26c8a1a21bb5c09573368bd6d1359d533454f0b26494b9143581ba93b53d8147d9144ebb890797a9822bb35114d1c09131e49d10aaea943cbd468a6a4891f35ebb81dc8c13d4a3274a1295ad184baa544894b8519e604f58bcd44d5ea52d35759aeafa7ea71139aa468f97533e374f17e216eb146f553ece51cbb478d31d67aa9d4f8f8eb44cf52148d29491508c1244796495f6b8d787d7435d222849d1950235ca19a88ab52564f992898551a5813bc2ac7dd6878bb43ccb33cdb7ab47133d2ba68861244790d287b45924aca7c4c8ba26aecf51527a6045d94699a94c226f2735ceb44cef4f5222dcc73cb266b61))))))))
(k 7 16 0x12f3251b36cc49926d9c71556467ab248c35033bc639622b335839e618e539471f858959e7354b636122ac96335868caaca509969aac5790ea9ee24c4a448f98e5090755b262aeb06796f0b8f92f8da1e18e4e9829d9564893b5dc6cf333c7b9969990e979de7999f0f5642edee77956859d69999e2b2bb79c7e6a25e79c6d1f2f295ad33543cc68f3654b75358d8fd665af5)))
(br 168
(br 172
(br 104
(k 7 14 0x791865b9d64f96a4899257c7c7b9e67589b12258c0cf33acf3230eb2449d2c461966719e6859d6798fa962bc43d5ea59e49b3cceb91cd430cf52cc40d5e305ea798786753a9ea44712c4f507b2ce06579ea75a96798fcb420f9d48a022166388fcbd2d4ee0677a0ec320e4ed1f81abc40d3557966eb1e6f53cc8426ab12155e2d5d64891b0d)
(k 8 20 0x13b2cd87230cf54cf34ed8640cb39989132eba5ac7c6b8fa1d73a2bcc33ac9f1d51a3dd0b5a93b1d5ea0c3214f54e98a4594a5ac0502146c132c9d314eb06db0e02404f745abc18a96a50d72bcf780ad523211338f9169bd1448c61cbc60cd487a4697a6ab580c5416aa1a448530646304d78acf42d5230d20e8596a62cb413b2ad87231465293a539031f9a88b514a718246b0e2a0c3574af245332063e4bd474cd4b83e145d9ee8f9ae53cdc97a3ea195b4cd4f47e766b88d6194a30d030190b249188aa1a8f94a719d94f20eb19e733759077a899902911d45d1f592b116a2064baba90a1a8f9de8aabc4e9ae52a7a8090ec324240a0286ad5224f5372d48fa5a9ba7a7ade491a3e5ac05824eceb3d50f1d67ade56311))
(br 180
(br 104
(k 7 15 0x64bd5454bc2573b3ad2f41f2ab2a9a7a8c93ac8185cb48788da1eb133c1e4718d87d58a5a23542c97a85c61f2b41e8b353126493b4d4fa41d017ac8458a0264875cbcc312f6496b3bb693b43ccf3bd6509da8f2b41d012d65e85dc5893e841cef50d3d589932fa28beacb453253d9ac550d)
(k 8 20 0xa39e6a1a769bc552d3dcb542d0f18a88a949ba366b91b41d0b3dd152954d90a6a869f422285cac9f4b4f3a7a1e5a94f4454a29e6d085a071558676a6c85353eac4554754a96286db47b962f512f4ed353e9ea38c508ea4fbd4b188b0414a589c4a1958d6a16539b66e7a8eb3d5794de6a27675cad0726a7d4dd3d10b9ea6ea530ab094e3e9ee8da0e858859768de54ef41dadc8a5e52a7b4f90b2453cc997a56286888fa64cbd860b51f53726ec9caa9f21446769e830c8540992a7c850f4450d5289dc454d4f53f436da4f5217ac04608a127b718aa9b45))
(br 100
(br 144
(br 82
(k 7 12 0x10341ca737297d3c83a6a4d69e35d3b0b13e93b99986eb1d69a95e6390accd3f0a11a61a0eeb2bcc72167aa11de4fd2b53e162ae96d3e0f6120e9e84f9665095eb1ccca76b93329cc39d9992169dee4a12169f01)
(k 8 16 0x50d5d455074b4f747c2c4a11e677a9cd157a668fcec77a0ec30e7344c73de564ccd19ba3e85a0eeb14e9d96179a1688b5c7790b838aea9c83a5697a7ec32ef336b873d750b4fcb089f3bc8b18543331dec3758f34450b1de97d756b47c77a3ec34ce7641cf73bcbf20e7ba5e9aa16d730d1f0551d45d6094e28c9d29d153dd1f4bd3557a84afa46839ee8590b9aa77612464f4ef47e761866a97e469e41c48f52ca9e685bac9aa5f4f0af7b9e6859de81ceda2912869a91b41cafaa6a5a6f3525e9ac7d0b445d64dd2b42c8fa6f352969bcbc50ac3116b87b9013dd1faf91f3dd0e85cd46a65e8595552da980dc420e9fabceb91e54999866ba6a75a168f865ac50b47d42b0c469e216a69ef2b50c53e23371eeb7abaa6c7ccaae2a68f79ac06767d))
(br 136
(k 8 15 0x31d4773c8ccb4bc5facea19b69798f0346c2c5434b606599b69ebbd1f14240d1f3bcc640d433bd1f439034cca355b0c4d479234aa29cab27d1f3bd0342d2229d4a3eb5c31d378793614f0f27dae85895936c350cd731e06304c7274a10c158d75de3be3e47e673b0bb45473ac49d9589195d95ac5de1224eb0c3be5ea59f495a7ea5cce3e29542eb1d615ee732c50bacbb5982c4a18f976eb4dd0f4f8bb4dd1f29d8e4ad334ec8da172f4ddb625eb14dc61c7ddef5)
(br 138
(k 7 11 0x52e762779530e46978a11c66a55135a788d284794f587451664788db0ceb858c73dceb918918f895a8450cec2d59450d3d75a9e4dd4347d3d9da465e11f4f4ab75a9e47d3d9d942919a86d937594a17589babdef2f1ee75c8c3adee50cd68ad1)
(k 8 19 0x25663c6c43d1bb8a9f2f48c32cc721cf73be3e99a9e7595e2bcb72ccc74ad3347e761e71ba681235543deb71978eb3ccf74ed2f53646b686dced234be8ad104ce8a9d8bfa7c3d0795810ea695651b0e06799ce6bcbc4e98e53afcf74ee3e14a3ecec81276c39188da3e63a0e77b0c23f3b53cfa4ed4f274654f522af13d234b38da16eb11b1ef1f43d0730862388f215f1b1ee77c7c57a5f0f4f5221c4812368fa1e7d588912ac7d3cc8d50bd48f9b697a56186659d71f4de36276034568cd4a39ee759455956d53e5e18ceb2acb13ce462bcb32dcc74bd0f4ad2305d27523659d89d3dcb1a68a12c4a2a766a4acc72dd071ee24493214c326d765b98ef525f3b3ae172d))))
(br 104
(k 7 17 0xc4afb2322b3525e9f92db8afa79aa665646a3a6aa6b12c310342f2a96a0e86a9a4f507437122447db8a6a42d355c62aeb09abacfab1202aaa5a58afaa392f51d2d436e2a6db411bb8cbe5abeb12a691b4b66a91a2b4525abea9a534f39a9534f50b5f54553487cd56247c8d99ea78f38fcd712f5)
(k 8 19 0x48e9e45a166196a912e2c49f535312f513721d15654fab687551cc327dea23eaf3d4eb34ccb15ecf27445a1aa50954d67a8a90e40d3d21d3ac31ae75a1ab548c44294c67a8f531cb73a90b4dc57d3788b125555db89f45a90b51d8662a44a5216978529869345622d721630cb5489d461bccc493388bd642a6842d0f61a454d3ccc11b91c8c730e22a6bd66aa126a97b2a1df6351d5547d0f889e62448190e7d3ccaf90e3ac45d63ad3db69351559aa22a38bf3a99e32de7217aac490a22242a1574fa6e4659a65f99e5ac4522528aacbd2354d7d5c48f98e6794aaea4711455862224d8a2910c348a966aa6911536da4bccf23f3526b217ac044566b45)))))
(br 172
(br 136
(br 104
(k 8 16 0xb10b53a8c43ab048517e4ba1e8d25475aaa42c9d9870338ceb91a6e40d3725ceb998ef25ce330ccb42ceb8f9e41d6815890a4a98243425e7aef49d134dc77a4e9f15e1833d61c3cf32d03ca54850bb89ad6f20eb3ad1c6da175527cbb5889f25e85a4f554ec844f8ba3684f9266dabcf53acf209f90abca72ec6d3a8f54dd7d14e81d542679918986438f2c0cf4899d67794f2d4e90d3bc2ed3b3d4086dabd552ecaaa74fa0c45f9e58122675cb4aac850a14f3d1de5397e9d1f4af609032ed814cc81afaaac851a59)
(br 128
(k 5 10 0x10336d865aa9e58d534fe469b8e74dc61a77032ad7154d3f9991318e73c8ebb3d)
(br 96
(k 8 18 0x1554ccf54e9ae8a8f535d0b47d1323f3f4cc6bcdef321179274b190ae32d0633d20413354e3e9ba7f9d6149bde4999877d075d1d1fa794e61d544ed855892f5c487bcd74bcc5642246c3095245ae57a766194f3314e154a74093322d232ed034a9235d9e8eb122d749d1396964458739a675d1d0f555624b51513f3d488e32bd861628a9866bc84fa5759943c914a91f38d0b2e32d12a5acf515bc88af04827903ca4655b0ca722cb59ea5a7a8fb91)
(br 60
(k 7 11 0x1d43792d618fa9d29438c9d21d8627d173d45419e8fa169d90a2a574819ead50d29e99afa4cd4f47eba5e44f9c56a13732e9e99d1e5a8a859a2d2d4bd1f102b54ce7a2767acf47d878eb43c8b1b6b51f6aab1)
(k 8 16 0x23eb521aaea2a969039ed1c868eb49e429ed54899ea758e749db650c7d49e06bb43c93a1e8a896a7a8aa3ebb28cbaa5a9ea2b470eb90a7a9da7ea5d550fa78b334d1f4bd21ae8207474feea2beab4f15e69d75153e8a3afca3bd52d43c81a1f3d998af36ceb5396425481899de5aae22c4c5868b51de8f92a752958d08ba791f9994eae84d8d56ab10afa7a6626cbb618ef42d4e254818f96a9d908c28af2eeea2bca7aab14579ce539de6797eb12f2be8579d74f1d6a72f23eb0eaa9d10f3bcd74eccfa790d43cef5391399cb4b25e5618a93329cef21e4b9ae758d73ac979f94e77a54b0a04254b5bcd751f2764cd0b4bdae758af6d9236194e8f89dc8d1f4b537779667a91)))))
(br 104
(br 158
(k 6 12 0x2bcf50c3304f54ee1e4fd2f19655d1c9b4dcc78196751c9b799ef23196559369b9661c62cd9f234d53b8786595c619235f4ce163049727de67bc9c40e5e9993355d27a193349d032bc393256713)
(br 150
(k 6 10 0xf230d1326aaf4896a2690b791035796a9d96619ea6c4d0b4ecb247c551e459215929d09ac1ca77587594f0d9d9ea5cd038992ab1)
(br 162
(k 5 13 0x4bc21ccf2ad5f83a969bab67b8ab324cb2ce2679c9c4bd537b99e267674ede71f)
(br 154
(k 8 19 0x7b98e5dc4ceb2bcf51342d4af4892e33cb330c7ba6e67aec55d77072ab0b2ca7444d3b4f9073acaf274955dac444d0b47d3ac915e47c8b36ccb4ec930c161a9cb50874bc9383a664bd3324dee6dabd227a8550f49315e89a429390e7d5884f55c8729c43926914e851c4cc34085194e6d986914685a9824692a2fd3b1324e9b13ac317e6096a9113f4cede47cb524507256ba4cd2e12ecf21c71cee4eaf13a4b98e5798287bd4f23dd0f47c30cdb539563dd2f36d5e9131c48a3e63a5424d5e5594e4a92eb13487d1768d204c73cc1f4b2878f240a759301)
(br 144
(br 100
(k 7 16 0xaf23c9b42d133ac13f234bd1f5790e7992e859467903c8ab234bd1f579f463946759768d21479a4683a5e85a3e2bd831eeaa53a745da269d9e677a3e539ee858412aaba9b46753b209f457a16791553a91)
(br 78
(k 7 12 0x49ceb26f031ea4ba4e75986f310731ccf52d1f27aaf2f13e6396681a3e80cec8397f0b14627d6a0cf9790e9dc0d5e910bb57996ab8f73bdea75877ccd378191330ceb49ca7798c349cf512242bae5e23f2723e81bacb9a6667c4e1640d1f18f0b29cbea0693c067659)
(k 8 15 0x1011d49f13b405564d9a4808e33ac81996758af71c8d0b03924d46459c6659d6f33ca542bc97349e651a14898ea4fa665353697aaa4bd1f5791326c498f697a3e65abd039d889de53b34ad430d465a9d614e7bb045392e659ee4dbac29c9b609167baecb5348cf21a3c99f3753483a033324e3cd0d3f08fa6e69718c353c7926d37819ee57d4d2adb641dd72f57840d5d49d1f5796a3dcd3019da4428c690e332d034be02af5a8eb40cb52bc2fd4630d4e5a8cf5353f4bcdb21c81aba93a3f3b57c0427681c8c8742e038d4893b3ad1a5916a164aa15e5a954bb12e2bc81a0e972a95547d135a9a4ea12e691c4a3368720f52f49ca310699a7681ad49190e97abc3687f4cd034fc9b2ad555a8b523d5e693e881abc974a95528cf53ac1cd2740c9f91a5eaf1e697a0eaba5cf2b1)))
(k 1 1 0x169))))))
(br 100
(br 144
(br 176
(k 7 14 0x3dc79a7f0142c44cb748d3b809134edee24e63a0675c8d3ba393b85d3c918779af0344d0baf90724513a68915590b3a9e615e4d9af0144e773306ba4e4698e69206023dcf3869de83a9c489023c90a2690b40d3b3ccef4e90d6290342c939af353cc93cee02c3)
(br 72
(k 6 11 0x86b14538ef3e8ee9d454aea6630ca71f48b4cf1a30ca71570b14e410827d4e899c1d1f42d3b0af14c35136288b4cca71f5621052329e20c362ba9)
(br 82
(k 6 15 0x29c310ee53904c520e53ac45888261c341865d8de7f23d3320c419368b3482ce551a3293331c63a2c9da4ea1b0cf2163a9274618d2793e90b01)
(br 88
(k 6 11 0xf31274590347cefa790147cf33be6636cef1f54e83abc0faaa94ee780a0e77a6c8590336cefa78a3999e71308f20e9e83936eb)
(k 8 22 0x11510dd4a268f8752669d8754ed0b3e93b61aba4594fa9c6848ca3539064ecee5f9365999681a3e83abc73a16839ee53c9d1320ec3808eb4cc86a02c31ce8b1075793630c8b43a9e2a8d31489a1660d0155d3b12f81a969da17a93e92f50cef26aa5a5e9d9e71f11f9aa8655d5b50e5e79a77016194742d2326cf315e6bace899de8fa6e535367993cab123579465b8ea858b732d36559e67b4ed5713b469463ee166610e799d6819de531ae759dc9b2aebf45857a3e6b98693c04ef41d4e30c7916e3794e41d1f61891c069e1a54345e1427e6641d8645a9fa98aa74116694ea2a628839e6c30d28b2c9a93e832a0e4dc8b4dccc91a269da174f11637a166b9e75d15e2c8f229f554e9f60285)))))
(k 8 18 0x23eb394ea1cbd2706da4c875789f124972dcb326d767b8590a4795189728d4e17e538ee4591e6916426c92348a42a936074d2148c33cd032cde4858af116ab819b61253e7d09f31c775796e519e53a08718cf3cc8f29d4087a937331367aa2c599827b9b6559f4a7588591c436d03348e2064713eaf3810fa18d274ecf3619272ce66459e54b35099c3e5e1e7330f259963358a859a7e40ccc8ab0e4693891a34b1214c7aecf429eaf44ca530cc791ad29787b924a30c4b1294812f2799aa2b0d))
(br 96
(br 158
(k 6 13 0x12af54544d08198f27a792342d2744ccabd66621f2f3cd152068ac8c819e7276194e9a830e469524685a46ba2469ba16939d4711273aa748b206915a964b8a469a8d726a8d2c6ba6394e69)
(br 150
(k 6 14 0x1031ce9ba0f3348cf34ed131de71a264ccab83a2c4e9023cb0c58a3eb518e8f9022ca9c4ce268398b6123e91a0ebcac30b)
(br 162
(k 5 8 0x34c9c30c794a8c32353e639571f08a4d4b32c8d24bd336d98f15)
(br 138
(k 8 19 0x91a3f434fd3b2775d11f40c7b9deabd3e5e55cb73dca738d2f49d4347d4f9d91f41dce4ece740e17852ce73923a79139d8698f94f47d072cea429ec3286a7b5e5e89a1640ce791de440e8e1ef5753d0391a1673d8411a691e4e22c4d72a638a74910f28d8085a887aec0479e083e96a47d8653a441f586b2a745594e30d3a5a9a48f98e8d0d273aca79bc8db1f49d127b29e7223dce749d6528630d2729cc7809a6c3351ce2686927ce239ec281)
(br 154
(br 178
(k 4 7 0x5747d2aca72bab115d9d91f34a3449cf2b5)
(br 60
(k 6 13 0x2dc8789a761cd036192e42c9b4ee4e44cc31c6a5a76799ee73c9d1fce89131cd227deb0127640e2687a3e7587d3490f7aa4eb1)
(k 8 19 0x14f3dd1f3e8dabb574b529c910a76b8715d9229d127a790336e662ac55a7586488f749d0353eba53a3e63c04ce88b4cdea488f5aa8b990eafc7d3741cf52067ad553a1ac1f48b1fa4e4f8ab4f30a2549d228fb3309f2cdaea72a651a06a5a4e2dcb320ca329c9f4e8539164e9f522c30fa4f91f49c83a4f1313f3753d2a227732fd071ae93a274f48d7440cfa388d330c7748ad6025902035329c5a7d1337a9ae759076194e594e82c9de7d0598994e6d3ad620b77a88b27dae35d232dce36186513d5f012c4a74a84ccf790a1687a468fe0c7b194e21ae61c05073bcf70c32d4f359cd74be02999de7bc4d0b2cf1f15e6192f0f4884391f4ab3b0120673a745893af51233dd3343d1f29d3a5896a692496743c71a74b1254f55345a94e639a4723bd1f31d1b79)))
(k 8 18 0x534ab06bc054338d5b4dcef999ee28e59c053793a3e9f8b99ea9ba2cc389bcc538aeabd633cceb9b863a0e7babceba1a9a24ceb999474cd3f57cab3dcf3536ae50cf3177374fdea49d3f3cd4d3adce15b9ba9ea3a9b273acf530e0723166759de3ae068f9ea69aae40c939aea5c051f3d5575369e1d74f49cf541eba3ccc716f2ae3f0729e599de2ecab52e3f0361901538a793655c056b2f14f2d66e1eb47a193731cd73dcc54ce26274c34fe3e24689d3d5b50d1f52c27cf79b8e73d58f35d5fa186194e693d69e3ce3f5d2667b94f7d25e7b9cea188fe76baa7ad60230d5b29b4f5ad333dc1ae7bccefb01314a7b0cec97a7e49dce4051331e7618e9797f01819856753f5e63f0b))))))
(br 150
(k 6 14 0x13b0cf83a1689a7733043d1ef2629668faaa4be1a48e269d955b0d3c52d2325dd69dac27aa9c2c30d9d8bb40e26b5)
(br 158
(k 8 14 0xc31a45b9e47a986b493540d3334827d35618de7a9e673accf29d0aa7b93a4294e30cb33c927b4a9424a7693ad22072f48c4e91e4fc9c20c54f2b522a6d9234dd2736e9e979272dca31b679abc9a9a47934e660aa791a4698d295ae94e22691c0d15216539656ab105aa6a79a872716a26d872f26b1529e2fe665aa6f2381893a270329c9a90342cb2b5ae92751d234bd0b2aca79f80f35d9ac9d5308397e4db0e07231872f4fd2a0c32c61e9f9ef2f29c61a6e9994e9fa867bc8c30c872ca6b15575b691)
(br 162
(k 7 12 0x1073dc122c389a6f2f0916195f4ecab3ce66539912c6ba63c9c48a0e559962cd032acf332cbf9983ba44b3618b11a54e63c7c1a5611e53a1646d9a461a0497a4ec5488b9a4e73a3e5fd7479a3ea1ccd2f29d6315)
(br 138
(k 8 18 0x242691e490935104f2b508d52c810fa40cd4909b6695d8af36d03618595f9561369f22c772041c8ba40cd49f8ada07859d8c3978a9a7d0d9a9656a9107bcec7948b1433e2629e839f4712755e438d336c53c873e89b53cbfae92e5ad94f23482914f41e027d14f80ee48f9de4d54b33d3f3be2699a8644d7e1ceaf42d133be9e839642bd3b21f0a1dd07869c42d49994f01c290744cef47ca7c37526929e9d94e86bac55e46b594e99a0685a0e73a9e75877a86699ad8642b1)
(br 154
(br 72
(k 8 16 0x5cd3b615551335551f29c521e45d5a8faaeea44dcf733e2675de45ab3a4cca73bcb534d84898cb39cf3939ae1ae79c9cb15388b29d9e6988b29d27196699e73357893a2ca71e6a9ccd7e2bc8b2f2a514e47af23ea758610e3797eaf22c5fa1673a4eb1ae82bcd74f916cf15735d37819ee738bb32cc393d7c93a3e5fbccc293e49e1a81ced6a24e4388b67ac49529445afc579464094a4d88323c9526c7d4eb0c2fcf745902868bf1dd3e4dad4f249c9512a40ccc26d7669899aed275797e55a2c14a4990f2157a3e87a1a5897e93a9c579794a85594e294eb0c5d94e44d2758d74d301)
(k 8 16 0xd3124f52667a9865994e9d29e90a941335dc8479b0c30e4263a9d3a274bb31d4a690a36196e28cc75293a7918735d551ee739ae53e764227d6529c920828727459a94f2b5226539d67aaaa2269daa693a3f4f575332d57622c3d4afa7aecb8de5630f749ccf89a3e85d7441ee2b1ccc4eccf8995e93ad4a71d64399e33deb552c881a0e86a1e8fa5eaf1214fd4ba79035a9032cc8b1c46d2fc95aea67130e329d5d2cebe5199e9d95d29d0f2714657890b327d204aa249334ebd4ab88b2bc65c9e9e30655a072754e6643d1347d27ae9274351f4b8af43d1f4cd536994e698091f13381a0e9f2964ba4f5516f52c9749e9e1672799889a1e99abca325d1f49eba4ed1313f2726c8724e4dd74815ac04f2b1))
(br 144
(br 72
(br 60
(k 7 14 0x14d25cf399afd5d33c33ccb3acdeb114d21c6d1d56252b1462cec49d5d589ae5f8809e7272469da8679aab0357a2c4ed624b9ae2c58a5f91a7d09f2fd464bc81cecdb5788b13f3b52b0c19f0342e76aaa263985936c3a9370d21abad8555939033dca3a7e9ba965fbcc4db9d2f25e4399ea1a7ea5c2c1dc9bbecec51de619eafa9e69d0e4632d1f35e7685d7602b5)
(k 8 18 0x2ec2ecf31d4d74a8c644db6409de67ccc4064e6b9d6a710d176ae90e55a1aa1c064e75a266b913435e685a2c4051335c81abcab3bd16296beabb013bd4e86cec36d5e25e79abd2a2072f3cd3b4eb0ccaaaa798a71ce85a3e9f9dc89a169b14913bca5eb51d64fcef0cf80c9c9f9ee7799f133ae4628e99c9ceb35e162ed5d33c67c9cd73ae5e1768b275e62164bd0b809e72719e79a171321697b5d6a10367c8c57a072f6191342ca71c6adae62ee9f0d0c534cbb53a66618a727c9330c6170ecaa677d5a93750d731a6e3ae88f9ef85a7c067659))
(br 60
(k 7 15 0x5196627d0720d3ac33148b26661a944384142c8b6b877618350c48552ad45b95e2cd2e519a624679abd0b28cd31e69fbac91a4e81ab699a16899d73b1e69da96f545893a5f0115e7a9d49f379273cd030639190e9da5e79a06af0f5c19e6a30af3bd039d9e6d33e881a5ead9ee9997d3dd5d80a168fcec81c4c3a8bf26e024f9e6aac9d6ab1)
(br 88
(k 8 19 0xa1c8d1f1a653aaf2f4fc38ccf36ccb55ce740e468f9474ce1655e5e50cb35551f79c9c24eb0bcd033bd0b45a662bd0b25d4e103a39e70d42d1f5a8a7839a4eb586a06af30a3dcd3869dea52ccec9f99e8f943157374fccf918ef47ccf9d8a33bcb522d3f79c4c1653b3ce664dd3f4ecf34594eeb0693ea6612a4e8d27d3be768187d25c44d3b2c9e69d0fa5513b4bcfa388d2b529d5e3cc690b279ac2bc87a7d06234ad4a75286f2ad3b27cf329dd6390a3d547b3ad3b4cd3a4cd5e4cd762bd2fae92e0af6789d3bceb55c8cf34ed1653bd4698579d65f90e40a7d0b458de1d68b1bd3a1bc7aa2d4a204830cf2ae4679a16435433be768b13a529bcd2404579654e49)
(k 6 15 0x1f5032156a59c4c51a264fa068592a629164ea0ed729e3b9c62760ec313721a85c2a9418eb32dd3a52bd45d90a1aebb3d44ed4e91b0ca6a768f9aeb74e85b98681a74f30fa1eaec854354a69))))
(k 4 7 0x91e5458dd491e04c34bd69)))))))))))
(br 136
(br 180
(br 150
(k 7 16 0x2553b27434c95a1e9b9a30b38cd2a11025d93ac10aad3d5e759795562693ac43be8e85885aaaf286b2591142428e24dc7199f3b31449cbf95a6f4717636ce71d55f4ecbf7198a67d3cd3a91a249ceb176aa9a713588750d29d215938110d45d429d85d9a49d688a70aa38d0b44cd2d15885dd1d0b1b458b450d64db46297922e5a9e4955889d21653a42b124286b1592a5)
(br 154
(k 7 16 0x13b3246894a3450f305794ec89a86a3a1e9d64aec89a761de3453f5b97e64c4c77a1f3b49c77a1e73bd68eb10f55094a5893a35ca76492b2ec83324d755965276e29dc2c93abaaaaf2689ea60d714ee16790f5ae93a6191368855daceb44cc349c93a1ed13496b5749f9db8c216b1255ea44d4acf09bac48d27579324d710f9da97a9348f315)
(k 8 20 0x26e89a1b475bc95c2cc52561d66998b2b58e8e8ba6f152ec85a269f98ad7ca92b4dd7d14b95a6f1535d0dd483acd358a16875c4d745c16313a394f4dd130aba3aa72771895c9d1385889ac59e6b9a6aa2d58d069c6a84c124e24f4742e56aa93b4bc759a685cacd2b1034e566950875cad4b34d3b58c56ba4dcaea2b3b35f0224e5d9963bd623cd1caa89f30d3b3cb8ccf7a8c6c2c34cf52ec3cd8579aeac4c55282c6066ba274742d7d434bab141ceb129cd7a38d78598b55060bbd635d4559321)))
(br 100
(br 150
(k 8 16 0x49d3b44ceb30c86a42b8a76b693f4deaa21a6b94b4f29cc35c6cac522e1de90e2581a7af21213ab9cab43d1729d3b589d7472267590f6185998e5298655c9d3b35d4f0b091214a150d2b6b93f52e2635d1b44cc3a78b0cadd69dcccc09765382c86220996c093e9d35c39d3a62976a529ca58c25293e42a8438a46e2267a91aea11e4852c46b9de91352508a1186eab0a943bd0b3ace74e96242923811224e942aad3e433d0208f36d2149a90ab09553a49d3b44c873ad62d1)
(br 144
(k 8 17 0x23ea1b2299a2b7110d52dde5f9ce30ca53ac5f9ceb122e5f96e73a76663bd4e4cd47294eb39d0d5d8c739cd78592b4dc77c358b610c3d4913509ae44caf1ce7790a6bea6e23ad3b30cef29cd7b08739426123e45ce74e98a5d94e50dc4315de859ce6b94f6152834dc43bd3744cd36111f4cd3a1851a4114ad7c08eb2fd0b23685b5d1f14e61a9eef48869215a33d0a11b4b11475d94f9ea1653a3e9d2175228ebb0e744d3f54d714eb1ad0c7c899af0b1864da6e9f95e899aec52c260ac4fa51c739af1f42c6889d344d2539af3d3148514e3eac70251d374f489a7a9adc429cdb42c8fa26c51af3dd4904539ae62a1635e7b6109d4f4c5b8a85235522a9e93d5890a434b11ae759de8ba7b61685224f50d2c2a7a442cac7026854f22e539773d2c250ac54b5d)
(br 170
(k 7 13 0x5d53a5090a47f023cdc42ecaf2c5d6779b612342d1f0c4eab1217024eb444d8f25090a46d745d9463a8629109229cc26096218420a56c109b608c2b13e86251af53c861304b15088f9df912aeb1ee4308629eea475a3685a3e898a736e4f814e84fc7d0b2ecb086dbcac44ecf52335)
(br 158
(k 8 17 0xc28d176ccb02a5136c10829d1e48b9df4b061528d23d4a50ea4e93ec109d529e6e229436d1b8b94f6f22e45a147393375aec216db15cc8a52c4c110e2762f9913a4f86152dc70252ca72c5de591ea256eb35cdbb68a51e4854cc2ed815290b79c2831cef45e3e8098a5d94ea513e29d8177a76e213f33b09146393e459de8b976538c08922c8c2750c24ec613a9c479588164c24b9d42973251916309b661a15423acdb2668b9b6a119582176578923ca94690a5cc8c51b5d0d21135da94922c2b1a66b2b02f51a428dae899d677a94c2294f2608711e46128ca7588af28c4d305420c2bca9453e2e85a3e9ba27814ecd42fcd729db629d3e1c485778d742c32b6cef035286f29d9a8106e3a91d6779c46291049184973a8f2518c71d542428759843166479468af4dd1f0c23c83c9439920db53ad1)
(k 8 15 0x31146611243d46930893650f51a4a7308693d4937910b2eca730a762f25517645a766180a942ed134ec923085d9de61529f480a3e85a7679089c0579c0b0480a166d8db4ed4e5790147c3ea6689bd58251a84b089ba1e8faed0b29ef29d8bb284c29116e778f558481a8e8fc9c77a3eeb1a2b0c4ebe2ecaf28ccb0cb51cef93c0d13344eb4385d9966dac2f528e77c9ceb27e77c4e2e176a598251c4cf542ceb558eb3bd1f9dac418652987524070242d0f4fcef47c3ea86c094a8f9cf01b88d11a2a1dc6ca39d1b3ad133bd1f5954323e77a9581c888ba1693b6c50a870324e53b9c99946eb1275797e5b98f133bec218663c0d1b43ce73bd1f1de8fbaef29d29ebca6e8f9565096247c9d3ac712c7023c9a91c53750d1f27ca15e52315)))))
(br 154
(k 6 11 0x13333d1f0b18b8b567c4c8bb0c61bac61a2e081a5ed34fc4ceb5890b3ac75ac49d488c380a946390143d4b4396352d0151cc743ebe2c4db1b70147e2e15e4592e85ac4952949134d9ef5)
(k 8 16 0x17d35d434548994a6bcdc58c63a2f4735deb5d28e4f93661a2e5a91a30ce31ae61c84b30ab6d2548ba946998e61a2ef52d542116cf3bc35cde8b916bf12a4f9de8bb048b8fe4e8af35e4238c9d4ab0c67a3e778656bad52246d1f3bd1716d4fc4c4f96a59adaeb28ef50ef459133d62e7591342d6a911ea5ac3d6233c87226759863ac9db6d1c306da9f1870f28e65a1e3bd9e85bd5a33d162c685092b1330ceb35e4245c8d19e859d4459868bcf461a74b111335e42b54891f38d0b35cfa16467aba8594260b44910c1244d32fe3e2fccb589b66b94725dc667c85eab6d5451d62608ef2dc75508ef36caac4c58bacd20cf34a0d8653e1e4f8a113e87ac2b12a9ae38d0b26c9f32c899366ba16bf33c2567ac345c579d61b5869d1ae6d9ce85a2686ad444ceb2cac5221865aa2e1653a9143475ac54b2d))))
(br 180
(br 144
(br 122
(k 8 18 0x3455b0a9cdd574fe027bafb171a25f89d304d7284d236d5d2fccb33cbe8cf58d4f29e6e5557d9f8f340e5a698b85f56250aba8b29d4f73d1c51d1756d79589a251c7bcdd2baa91796e843cc9bc5eba1434796e246084e9866bc5d2b3cd4214260c5da228e6bc5cf33d13d4b62e79840d4b4fca79eac7174b56213d809ee4f52d4e963173cd43710d2679a20f35d4b54f4aca7588609a48580879a0695a26ad9c6a11e4bb33c574fa53942b117642ac6639823cb4460abb01c483cac45096361be8c714e3ea7eb113a588fabe926c1b8cec6899e52871a7c43a2e9d99f470b38b99f55588f30f334d4e7b9c6a1037c5c73d757653ac42548d5d9e660b44d335)
(br 82
(k 8 15 0x42c1a62e29a5a9a61631caf2dc79926b553cf485a7b7910b2bd1661b1440e8e7ba1689889d1d0b34869beb121a66a4b479a168b965351a675a845a93a2ec9d2c8b7509a67a53c79c2c96a76adc5ca3a4e45d0b5d91379a5669b089aa5b134f52f53ef2b10c5caafa97a6a17661c4d2b29e95c2cc5b0b2229e898b14d6162ed718ba9a59032984799aa9a42d840f4d2428c7214c2a19e8c586b24204349e6c9ba92742ca5caefa324b12d6762e645cc3b085d9b6509af1739d0b2af03a7cec6397e204a131e9e61cac8b834bdce740d5742e9f2fa6864cec40e254d18e5c54d4ed924094d3c9849dad67b01)
(br 192
(br 64
(k 6 10 0x2bb3d1ae9d3cc9e93ab508baeccf3ce2620ebb938bb3cdd6b104d4e8b232a2a115caa745d0d43d5090d574b0cb54d4d4aa5550d5344ecd4fac9)
(br 100
(k 7 19 0x13a5090a58df449d4b46ceb2c8a3abe83a969bc9ceb5098a58d74a39eec1aa6b8d554d42c27485348c20cb0126d610af2160285a84c50551b55e4d93e75ac4efae869a6cec8b85090b955568e4ed6185ab72d0af508ca1853a42a2a274b11164e95ea1b8a9b3d1611a53a216612bd155753d50844ec2551b5633509b9ef958bae2a6a1614f80e557142c899df4d9d88daecaf29ca122685a766a7d)
(k 8 18 0x2bd3b4d49ea5a79a6a950af93b44cf38ab1a8593b80e56ba3cd1742eaab8825cc73de8f172770b968c3276b5202af3cc5b89d40c8b6195d579173cd3b5adc67a43485d86fa127aaa750d4053da690b38c7b9c685de4a1aa679a77151865bd3b5a87998681d7461a0671ad4d157cf66aa122e45d155f53d1e72d89839d43a3a274f0bb5562e79cdca3a96aead6b8a9b3d3bdd64f56354d371015ae869be557d27a83d364e14344d7124cf357abe36d0339ceba799f5d4b54d22ab8a9b3d3be7615e5d94738d0b699538ac4c5dcec5557653c9e6ab1)))
(br 62
(br 154
(k 5 6 0x192509a29d0c989ac49393b3acd79b94740c819666bcdd93a9)
(k 8 18 0x75a78ab57e4e236759d5923c9133ad7335ca758c6bc0414f4380c9c899275d4d380cfc9faaef70b0bacd79bc562e101b0aaa57d4f35e574750cafad6ab9ce75cfe179513f3ae1622747ae8975be2f7102bd426096269ca8f745d0101c669caa970151e9e62b0c819ceeb0d26554240b5c55d03404d327aa8aebad01182d70a742d4baaaaeb3c9f426a56364cbc609555898a21ba918d25e95b529d8592744dc6a113f8587597b4481a1693a26b13480e3a79a65ec34fc97a06d744e024ad2746d1712f45e8e80ea5934d2263c9c662a1610342d475898ac69826b89327e02284ef28ec68d33ae16b13045094f34583013492b15e5d8f735d830142d939520260ae6c89922034f5cd5bd4dc6ba15e4984fac5ee899ae61c04898b08d7d4c5ce74be02779a4b0b221033de9e95c075277b269b3b))
(br 154
(k 6 9 0x44c8998640d5f3d10679a269dc5452e27791d62e681d1c8baee262ee76b10a730d3a22661a76c26b95d50b2452d4d4b6269da2ad1)
(br 100
(k 8 17 0x29ec5d75014f435cef9eced2d26e5ae76142c3aedf4aa8959a33b4be02142619e8d749d1386d34a79172dccb46e762bca3899559395f41c8ba4f374fd4d4ac93a56e70db4fc9f35e2e799ce07557abf5d3464f3b808d749c45cf349e02959df3b5393b4ac83a5673d1d761a26b94ef3068abcd780a273b02860255abe769fa5a2ee2675c5dee29c5398689ced8a4ad4352ceb2ae639ce75cfc95a273b226aaa1b2d8594345d4b1438b9ee68a4f370c50aaa1578a1235ee36d4f40c8568cee2b95)
(br 104
(k 7 16 0x3acaf2035d4b49394e7b8b780a2a4fc33eba47a033b859473dd0116a80df5158b9133ad3b1d75d435e630a86e565e256a3aa72710397a02af21642baeaa256eb53d134ee5a694f49fa5a1ee60e56765791749c95a86751d693ac6aa2d61a30d3f44c4291a60cee029ed34117a1943a6c9d2d4dccaa9a42d2a4291a60bad1334a7ba10d29b9374eec28b88395f4724d014369b89)
(br 88
(k 8 16 0x80a164ad0b45a2f3b44c40543272764ede6859138bd8495a034d3acbccb44f53f50e2e45d015355b4565e46d0b29cb0a16b532a32b5d5360317256ef22e85976a6cf67622e36d0b8ae5485df453d2f45d0b0bba1c072b5d2165b94e8ba0f4d0e354e0283a5685a9b5529f3d9384553b4f4e35b9d4f30de97cac4de2ebb75850e4e49a5a9e976af23cef2fccf25b0b4ecaa942a1a6e9f8bb16f4d9da7a96c5e2669)
(br 96
(k 7 15 0x3424dae3015e50b38c8131449d3b16ec380847b0c8b3a93b5367a0af8b9ce85e553dbc8f72e2caa9a22d1a2ec045550b4b72b7922ea6cf4aea764ba4e9ea167b89ea5f5d2039538d8631d4e755091335d1729d0b4ec8ba7640c934ee9b3d0e33dd0bcade56a32b555353d1ae75b9c75a269ecb44056fca96196a9a46cef5367b3b4e85aa26a6cf41af525a8b238a750269)
(k 8 19 0x1865aa2e808a6c04f7454c54092f2168ba27434b6e2a123431d4e35d3b1771330d3a3cd3b45c4ed2bbec2c8592720e2e79c5430c79ad4af3a9134ec44d6a6995f9512fd4a2e9da342bf3ab09d457bcc97a77718aaf20b757cee035d12b45d3a06da7586a7186419ae899278badc93a26b51177b9c68192f80abf2b5513b45c9dc2d03cacb429c41adc639164090681ad6162dcaf2d5c644cf3868a7cbd3b80d3445d036193b5a8f320689c5d5e45d4f40c73a5679a76b51e671a06afa6cf54269))))))))))
(br 138
(k 7 16 0x5d93a69234b518134dc42747112b4dcb3954f461a2e8128453838942af8bac70a0818bcac64cbd3dcc86455350cdb469eec92849589babe2e93ac44ed637dae85097e58a7b1754d2fd0834ac48d326ca27679a5e61a2f2b1ae89d9c2bcc335ce397d3c64962a792b53d5faecf6e21b67bcbd270791f46d5955f1722e93ae26190264a75a345)
(k 8 16 0x1173d55d5b46b95e5761e2bd438b99e819a43d5b640966c915e8799ed112a40842b027b9a4811924096642d96ba5a91758cb344da33718b8ba16a391742e2614a4ebd54db6ac63d4c496b6d22e5aa96772b0d17a90211b5d25451ccb50b1cc9182d10c74ea04d24ecc92d54a0d2a13242bc9728d993aac4d1204852d4408d264a96cb2722629676b18694fd4e5a91b40e9e6a4c993ada68cbc34cf336cbb18268992a597681cad1b8989f214d11768b9a313979ae2da529ae40d6f52cd725d4f34cbd870d0cc99ea5142589a502609922c6ba688d328e83c3ccf13b5954b59e2e9fa8e4fe172b57d4f186b5a2657d654ae2e595a2a796b4acd181cbee345)))
(br 176
(br 138
(k 6 13 0x44e4673a168b8a1c8d5f52d0ba783496ea1759ae44d1735cebc493db8c842e280d3f5275cd42466b45)
(br 162
(k 6 10 0x87a6f1728e277172772b306e2aeaca688579870f1864cd034eefe1844db051b1717e589ef2711731d27c192745f3295c4e6ac9)
(br 150
(k 7 14 0x13d21444e16a594b58e2e6a59d636769122e9ea944ee164ee7b8909199899c4d077b98a18b55c08b13154b4d068ae255c4d1729cd70d74fe2683946a9ccd5b42d3a52cd44f6161e6aabd4a59a9174d6e379)
(br 100
(br 144
(br 158
(k 8 17 0x3a90277a6a30a743d032e2e838e785e5450aab355364e45d0b7585fc2d4d15e65c5d356b84eb2c8ba6668916af2ed4b0bb4cd97a932b57898d744d3757c4dcd750d578ba2668abcaba26ef9d8478eaa6a6aa13bc652349994e618a77797e9d1b63b98eafc0830c8b2ed360a51e5fa750a690f336c62bbc5795650bac57b5d578bac649cd73ae1617717176c34ccd155e261d65d9ee559af172bf0b9da4422cb12ecd25c5892762e9260d4d39544d2235a1443f9072a399a48d4e9171cf273ad131132ccc777cecc23151742c62a173b57463916693c9952cd0a22e6193e59bac7b90e468f739c872eb1caf21542a5)
(br 154
(k 8 14 0x1374cc4cca9ac5d66b8b9cce4f071a26045f93ecb4ee6624e5297e9d2bcc128c57a456245cd156cc35cd335dc4c778c12fcab2c53b28cb3998a3a669d5dc0c32d4f4fd3b89c2c51d534fe4e6b93f898d744d03a7a7629a9da9e4794f5353b3ea749396689946b1d48579565b9f45b916478ee5f87723d43539a4899848d03d29c553e8da51ac7020fa2091e1e9a43e87a511542a994a32342ce76610b3dc9e54b01)
(br 190
(k 7 17 0x11354d070af2fc9f32c4fa870339d578b9e69da7479a2e95a0ea709dc5ce7349134ace74352252aec09f4894a5dc4e2ef7266a1a5622673a3e7614a9d9fc2c4ce164cd379d90342eba41d37539a2b114d4ed3a5891a2bb470f7abb1aaeced4d1434de2e85a9a9dee72a01d3493320a74b1c091724e53b9ca3abc4fced4b01)
(br 166
(k 7 14 0x14352ceb40c48e66a39ef073cc6098e739ee6b9e70d0659ae50d1e4ea5a06b9a67130919ef4f44e6701296938a7405e653e46b1cac9991380cfc9198a81a2e48e26246f753ce73ccc335d038095bc8889c06973b)
(k 8 21 0x14741d433ce4f014ad135dc99c8c42d0191d3c8382862f33898a3851c090a799f6021230b3cd2395d546b9ce79901294c591c34a9ad6a3a168090b4050b3f10129e75cce4650d4f5bc44e67378b8809d689a0f334ae1648d0b2eaabd4d6b9fee43accb918919ee85a0e43d3d6345ca790323cbf4cccb739de438ef8b9013bde640647273ac93a465297642a0713a3889ccd2ba59073acf344cc6a032329e80c5e6fa913341e9e659d6a5ac635d1352ceb8591358de62ab1358e2e20253a9f559fdc45d4a790b53d1744d37baa0253d573acc72ed2b45cc13dd011ee59cdd0b5cebaa5e5752c2891a677557537407733b0d19d93b53d139f89f98f23c28f335d4b24eab9aea5caca398a8b9ee49cf780a973b22e83a4e6b88194747629273ccd7809ee52cdebb89)))))
(k 8 14 0x3c87958abc8144cc335c25d4b2fe6630a9491e04082c1c09ea3053f308f22bd3f89830e052b51889b04899849396e7908f3092742cfba9186309ae28e4e07d28e6627814e844d03308f251a750213b29e468babd5328c1e4c129cfa3046d29f032726681aa693a7e51c4c2bcf24b90251bd56208b348a2518aa3291a38e04638c78ba5693a26599466104f966735798e519164b8c32ce4e7952cd445cc23c95e332814d5813453a1e5622ba589eb351e5821174ccb330b323ccd54b3d))
(k 8 16 0xae96a4b98657563d48aea0661c8c5893a46c5dea2c54b35081c8d1725c5a9a58248d170855796a799a5a23dce71ef1731542296964fd3d16e529a6163ac52e2e81bd481c4d0b5896350d3712f3f22e4e9c6678f552e02859a4859ce4fdeab1be8294c5aecdcf515740e266b8679ef1741cd77acf7120cf4fe266baee75a9f171464899e9fc2c5de2e859ce52cf6e210748d1733d5f4f4f4809e648c4ceb1225989125d82718eb5bc970fb5d10eafc0d621ee638e4692c542f516a458f55890b50a966b21)))))
(br 162
(br 188
(k 7 18 0x4cc488c12dda25094f2849b345932f22f371ee1af1397860a849d092b1ab660a34a51ea819862e31cb34cccb1869f1465f963031e6d18f8d126c691c42a93a55a862a2dcf71035bcd189cbc56d675ad4f58d6f24467c0cd3be943878e79ba97170bf31d072dce73dc9bb4eb6294c7858c72ccd165c7c608d11a4b34e8c339cbf4891739d4267c54f335)
(k 8 16 0x4cd3723e6e72aa9ced653441b72b4ce2e1e4d1979ae36cd74d92f32d2b3ccdb61aa61872f898899872b4cc9b34677711034555d47f522ec51c4c619036ba7495a3e7ba26a10c328cb345e568993b2ce3ea5308578fa59cac8f53c8ba1631cb789a2b671ee7398e85c7cf213a3c91b916094f35d1542d7357d1f1771321695a2791cc91744c9b346860835d184d123e8ba6647d86689369d0c2689c444c92309821ef1f4e9f43de2e999333de268a87be463ec2a84344c1388da645a93eac41ef4f4cd438b8f78fa97033511b31f0aaeaca595a204eb2cbb2be2e799ceb98e79dcccc722eb9a76a3a7e85cac8b8db3cd8639e66a7cbcccb46e33d))
(br 150
(k 8 20 0xab986f3058e55eabb90348ce7a7d1d6342c45d42d708ba16392d5227a8af2dd424bd2345d8244d6355075ac4c342ccf528f52d6ab3528e59e2e12258ddd13aaa6b712e23ac6b9cf4f44c6ba9e89853cea2eea5531b6a993e45a852253d4b8913b4cd8344d6ba79996e6a6b1ab781345a1075a97173030b22f132373b58d4251c29d3badabf17d4dc67a86861044d4f22ca7cca84ccea4d29d142811e4c11d6899ceb121453cb1cc90b55c75e87529122ea98692452b7583490a48c5cf389dc406120482489a3814ecd6aa0c29d2040a73b8c3a94e88fa7461509626935250a4414e61488d258b469ac9)
(br 138
(br 188
(k 6 14 0x53d132266182d4b72cd42679016891b4fd49d7350d73486948d426551768a6b3d5b4a788d27702c9)
(br 178
(k 0 0 0x0)
(br 182
(k 3 7 0x52d2b4e9625090b71)
(br 158
(k 7 13 0x2bba90a1908c7487537113a1e879dcce732eead4b0b991869190a4ecd744e038934457542429854d442d76025744e95f212089d1c535204856893346c80dcd0f346e38131242ae2a791722f226a58920a3e35cdb5c7024093e2e2aea2c9f508c4dd51f4d5a291)
(k 8 16 0xd123e8bea450c73a451747e76a7e54137432e6c79a28fd6e761a33b9b8939ae63df68e3ae46a9891e1591a7e044ad27a392f48c8d57d5749e6e58d2fa1b02a9e8456d5f9d922276759af9524563958e78faa68393ba58539a2af2451f0b18b9a2eb49cd79be2451d43345531a23894301013fa9a79370146a0e0f3664ab01509035dc089ba8650b442911fc8d752335080d3d5b9d809f489ef4f86ea65e75848ceca7cbf222429d1214e904612c50d10744e42a11c4589e45cf3aaba0eae844d3a5091a4dabb471673dd134e913509634f80e04c8942919a9a371)))))
(br 184
(br 104
(k 5 11 0x13a5191a3dd13274c73089d3c92a5a98335097a2661468f2b693b3d)
(br 134
(k 7 23 0x35d013cca544c6b9e6859d689d5458abaa3d3463902184d73e8656c6da18453e5e99ec54a2368fced4339f0225f4d54d4309b3bd5b539869997356ebb3b15d97abe0aeae6afabcc7a39265dc0d073dd6f47dce85a974f12285982808d4a44c1a6b5d131ce2034f97d5642c90a7ab6aaa96d49f428c8b30b324ecf2a529e6b8aba94a11f4b18f830a34b189e059335)
(br 154
(br 100
(k 8 18 0x1d65394652964a106b98e859efa92668598e7ba862653ca529aaaaae40e9fa9097a7a863e2868647cef3df229d065d2d3a50962352104bf30a7465c094b297a90c2aea97912854a2743d194411179114a5793ea148cf447d863dd0f47e7623e9d235ae40cbb52e264acaaa8eb798e9fa5687acaa5c4d6320687a265d962a5d3c2be9e47e766bea4fa22e51a6687a0e79a3e47c81ade5d9432157d3c81a1e8ba3ed70e67b9163098e5193347d76a5c4c2ccbb8b9463ccbb28d1340cf790a568fced4a2762bcc76bc5c17658c5d33a7a87032766bbdc52e9e9dc1c6ba770b0bb3dcb150e9e9ec3c53e4251ace9d9627bc7c309836647b1f54b4e84f1ed3d28d4258c4f020554f44b916a52058e519766166430946469429ee047b95e3ea7b5d2c44f9ee588a13e8ca36b05eb01)
(k 5 11 0x90a2e87a974f2ba57a9713113809c6a52428ba1e29626b13acce89d50a44c1))
(br 144
(br 122
(k 0 0 0x0)
(br 188
(k 6 10 0x22f4f47d012c51329485a0644ceb2df4f42f2a14ba79d7959784bcd279a84b144f521d72f48d54508a1588858b78b9e6a12c4d21630b1423ad63174886909f244c335e2e79a854b3d)
(br 170
(k 7 12 0x1334fc8b903899d64ac819a733951e685a268b90b39e7ba911728e26105d6798a79d795073b1d427790223482612167b810bf8b83ad132f8f3179e9179fa561eeaf2c5ce9123e9fa86519ee50d8b7588f9ee85a6646947a923e859ee308af3dd536296291a7a032f)
(k 8 16 0x47c9b50d5b4ae764ed17a7a5f0130a62a844adae4ae76759178990347d0727773a7ea42771f53cd741d13d4a449da9e52d07c2a87810c5404fa226a7c0453a9f1f52853cc2a57be444ee96a194354c1efb5d4d3c24595314a58f9373b2772bc8a66081ea69e23f7dadcec9da972b50e035d2e6e4895bad4f58c8ba673b44caf50899a7657a268bd7c3be768fd2f520ca53c5c0834bd4917c8abe52e033b18e4b95ea1528af3ac52853c5c8fc2d135093b58d473cd0b30d1380dcc3be7642e9e83a26758ef44d0753ec74bc093b52c9da964122e859179d93e45e4445d132bcf741db60ba3f94aaeb5cf72bd164fa85233d))))
(k 6 10 0x53b6cb30579827bcee2e45cdb89cccc70c152e2e79a164fd0f89ac69dcac4ee36b1ada2271758e7e39d5599a9f2f)))))
(br 144
(br 100
(br 170
(br 154
(k 7 20 0xb1a2644efba940480aeed4e455d0a749cc325dc91643b94e413491a249a2ae82895713ca73acb22acb724e39a9c8268a74fa20e5fa9e3b94e68a74c21050214e22eaf2ac7729cfa68a7440dae7998689966519854381036c822c9a4d108257a34274a32ccc268a8481c08f260cf425d5749d3a3e843c9d1328c3ebaf02b1052b7942be87d0ee30a8702185a2184d1c8a7a1f56291)
(br 190
(k 7 14 0x8ba268fa1642963a91174e96246a170134439d3a5891a274821169d2c54211789d1f5268e64104eb248c208273d1d070e72c89b20ccd3a105021848b1ceae9169b1dc4eaba30905421d71754e6e3ada258861a74d142e0497a2e858758c48227542c88a14df0245e2645cab29ca13088ba16eb6896291)
(br 151
(k 4 10 0x23e95bacd710346c6128cc5baae74f5dd27)
(br 208
(k 7 17 0x1ee8fc5c4ea3f0b48d4d13a8524685a9a7d04594e3ba4e9d13a812344ef248510b41e4ea6883c9d1399a6e7dcac059104050b4e91a7dcab4485a2e8188d0a723a7479a2e73a3e859f64e2668ba75ae40c813327d28e267590414e999a457e669b9f53a4690a26713a6885a96a9c9ceb0fa20d35a24f753810f745e4e45dd68f9474cca77388fc5dae35ceb2c6166a62691)
(br 200
(k 5 8 0x85d0c45d2348cf485a3ea9cfc9e9023e89e9ce8fa7e81c5d234d)
(br 192
(k 8 17 0xeb53ea6abccc798a73dc5098a80e664f4752c53a8ea9a9eabcdc50cef619462855e7b94f899d72313a54d5713bc98090229c8d2664594e9d185433d26e9eb44a3b0699abe85913919230859b72744d3a46acf4709d59e8ea9cf7324112342cc52473d5088ba173d68a44345b129e53a664cd16d8b52694e8a13dd01105b13451a49d4f39cf7266a7c4cc1966eb3098a275621429d13a4118502073c1d1f44e66a1a74c5404b10ef47d86799ee899ce75984fa164813444e98a809f50a20447e2e73a84919ee86a3e9eb45234d)
(k 7 14 0x9d2c4a723429d3a4109d204852c68e2669d204b12169a42d63226b1d35235d67ba927a0c331e4e45ce69d14ec124e8b13a3a9829740f2aa11625090ad108d99a564292729ca3ac617f1335ceb2866658d279fc5c5893380bcc4fe9e2025dd1e4e7b9d689c8f2a7d27a45cc34cd634f48592b3a98a9ea8453a2e5591742cc54f54241ca845d6342e7b9568a2691)))))))
(br 158
(br 174
(k 8 16 0x2954eabcecd73ac910d248d4268ee4124eb46902228ca1866095ea11e4248a147d823ca3445194d2428f348c412144f916a1345221965fc8c53d5362d1fafa9691c2d0752e24246752172a1e475c5d076254a244811070391085a34b135cd215ef33148d58d0b2152330275904cae44d14894ba1041344a14896218e57922a1528652bc590b230a34810c71e88fb1cc2288b22cccb42c9b1851a40a84b124702116579423ca94c123ed49ae50a472335)
(k 8 16 0x11349cd126a918658b92753923a79a389185286be6a485919a39914f58d3552c854ec9dc8ca5a469db1241d4b2236c57a2d1f27d422771768a441426169d8dc8879b0ca7c48a1cca945cc539872350923d4a6a1646ba27011e691a7689a848998639e47a9c48c12c48d1afa9d09a2534c515f6595e91a76291574ef52c49042759649a7657b4428ca72bd276d9166892e4f8a72ea8522284976a473b0e4b9434d03fdbc9750e542c8ca2086150e241a4822c9439908280e854b751422092230d2354c91d3cc253d6354c284d220ac73b2e70b29ea9c8d9111758d4291cab4258d1354c899774f9a9891a4916890745d2710a30879a368fa84d2209237310a308a1348b32848248c8ccaac74b18e7b9de1a485246e6a5b469b81))
(br 154
(k 8 15 0x29f0129640d2344d4b80ea45ce3e2667ba47a9a789d898d4a26a9d3d4380e0447d3a89e6429f8155d3f8f9ee1ae3ea9489e048180e448594f4df5244d9dcc90342f1242f22322a7e244ce9e9b8d22074f28d4289ea4a9aaea68a9b5e9ea1953535432074f28d438132253f1253d5bcc94f44f5214f44cc23eb1caf50a960248d3b3aca549c2068595659ea64f0150c9158dd429e7bea58e1e6818a73e863a9579461eebb26e247a9a7a8683abc4da8d1a3c982246a5a070142ca301f55350d1f2aabd4251903813ad624894b5d)
(br 166
(k 8 18 0x23e99a566bea44ad23d49a2eb0af99c4d270344917b9df2b56d1f9d9d647e261ee8fcee9e47ca7aa6abac6adc062e32a45d23a7e150d9f93b4fd1f93e241f4a128d5b294915898a27f1f50d234ac91a7e97a2ead9eeaba3f4f0afc7ca34e92362b0cbeb5c8b98a91c4f0b9920e89a9e8bb1a163575d66ba9f2f12baea9e93cec79a9e8be549d92f28d8a4ed3aa58f840cbc959f442942a5ad93b35c45d1f40e769fe54979ae58d1f52e769fa960391276af98e4ccc7899ce77a0e3cce730b3b8f848f0b3ba78aba9e63ced238689de1448f8301a1a4e3154b47c56d1f9dc072381)
(k 8 18 0x48c79a47b535c62a1668a478527691a8e28f272e73b80f244ecada448d3a962a989ba869d954d4ac68d05791e8fced0b3aac55380df452e568fa0e9390341d1f45e6e4dc61294c115e608fa91ab68594ab12469bb161a52c9da3e8bcdc5795b7594a48ac70a15b93d1c939576bcdc2be6ec29868f9966b90b40ce735ece2bd1fad8e724d1f42d0335cf754e9e30d4656d4fc0cee038905de5693d1cabc8d170d7a3a46aba4f37d4a86a9858c8d331d70b689474dcd750d5380e845f501a19950af8f936adb158d4ac23450d5ea12172ac0afb019de44a3a8693aa6abb232f)))))
(br 154
(k 7 10 0x57c8fa5e8745ccf106809e62bcb148c4ca7851a86aaa5a7ac3162eb13a345222458218ec48e4405173dd8e69508aed7c48a1cae9d69ec5c57ebaaa9464b93acf58bd47ba16439e615e4ba84f5244aeb3d620d2a12c4e733e02a5)
(k 8 17 0x1ae694bc34962a5286a3a9658a5ef522e7994a6be246b85151d4b25c5a9ae6922e1d46badcb5206af34a843493f51d861a5d6d10cb75a26b1ca8d13acb126e7ba6671a5e458ef29f0351d866b8c542dd6a58eb42d63951033dcd7196a5c5d0b3172aa1488c11a250982ae8e41c8e33a9a44ba9645aba4bca599e65c5f2ab118258899b455d304b1a3e85eb5511fa78a39e6b1a84a39e685ac43cd422bc97608eb589a72a08b27cf738d0b5dd4268d1cf3206b7a96eb18615ea5c5d0b2c5d795488509ce83c8c2c4f730d8250c5c3049757a9673863e254232cf348ce758d1dea1a5891e60d37990334e8f1742f2ab1528624b7858f3a38b72cca58ba85af3d)))
(br 158
(k 6 10 0x49d33594a68abb3317ca89d22e1445c91b1d424288a3285927d1b5d0a51668d24e89a74c20af8b92e2093e8daecd4309626393ad1)
(br 192
(k 8 19 0x227370a723e2e7989babca57ba073b051a973b91a3ee72368f9ce8b94ad7053c5d33a79ea9d95e7b9463045fabca30f58ba6ef7468712761dd5e7d1b4a3588f52bd3b28d4a30c8ba173b4e89b27ca72bcc726653a75ae13abf4ec3451a4e94aa33dc7aa0651ac63e1554eafc469564e94aa30a365ac4aaa9ea3bde4e49cf722d331ecaf28c1ed5f9994f0f64fd564ea5a748795e7b976a59463dcd13da34b129a6589cd485)
(k 8 18 0x7d654852543448b36d5e659ce9111352d6242db428d22d722646b244cd65214f2a530ca78c25186128d1a5d53a1849b2be265881f58221d1336cf730946a11946d08b58cc28d7a94d5d54a057c0cc9b18b1254b5aed3d4b0b13cc8daea97130a333d6260873a3e83d756f3455e508af5a8cb4b8bf53d4b22e5ad8c579a5869125e3dce73cccf30e4615ea106593e3d9364bb3d335798259ac49d8b8910871ef4234a849d324b18fbd45be2608b89c0ec67a975999864b8c3a5a94f335)))))))))))))))))))))))

set_option maxHeartbeats 4000000 in
theorem result : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1.H2 := by
  intro c hr hb h110 h127 h112 h125 hneg h
  obtain ⟨F, hF, hc⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · have closed : ClosedState 0 238 (0x10040c001000000000000000000000000, 0x210e7210002000000000000000000000000) := part1
    refine use ([(110, true), (127, false), (112, false), (125, false), (126, false)] ++ [(111, true), (120, false), (117, false), (121, false), (122, false), (128, true), (118, true), (96, true), (97, false), (132, false), (137, false)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · have h111 : c 111 = true := hc (111, true) (by decide)
      rw [h111] at hneg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [h110, h127, h112, h125, hneg]
    · exact hc q hq
  · have closed : ClosedState 0 238 (0x40004400000000000000000000000000, 0x4b1118000000000000000000000000000) := (br 132 part2L part2R)
    refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, false), (130, false), (106, true)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · have h111 : c 111 = false := hc (111, false) (by decide)
      rw [h111] at hneg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [h110, h127, h112, h125, hneg]
    · exact hc q hq

end OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1.H2 := OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2.result
