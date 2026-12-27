import OMAReductions.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_16.R2.H3.R3.H2.R1.H2.R1.H2.R1.H3.R1.H3.R1.H1.lean
-- Credit: @wholien, @jmillertasirio, @bigdegenenergy, Michael Siebert

/-
Branching certificate for `Green14.W_3_16.R2.H3.R3.H2.R1.H2.R1.H2.R1.H3.R1.H3.R1.H3`: first agreement at index two (`c 110 = true`, `c 127 = false`, `c 112 = false`, `c 125 = false`, `c 126 = !(c 111)`), extending one of 3 partial colouring(s).

The 238-cell lane-parallel compacting checker (`step`, `advance`, `pool`, `compact`, `trail`, `rejectFast`) and its soundness proof are adapted from the merged `Green14.W_3_16` certificate in the Source link above (based on Michael Siebert's lane-parallel propagation and @wholien's compacting 7-level trail).
-/

namespace OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3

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
private theorem part1L : ClosedState 0 238 (0x3000200c000000000000000000000000000, 0x1e1210000000000000000000000000000) :=
  (br 147
(br 133
(k 8 17 0x6cadcafac451922bd2ec458fe2842f96a9926ce62d4cd1222faf4c93154657c77077af96e2f9cc575d83055596da4911f499564894f89f6bd4c5e9ae2f6c28f0b12d5354a8891dd3e689ca9d12b4d52161936a99a226296af4cd274c51bd46305512f5212756ee329a98aaa22d3f4c4c1958306eab0aaaa8a7ca39aaae6c8ba916a69834133a58aa6b0aaabccfca5aa651cd6424854b4c54d2653568828c79aaa6aab91a36b64995eae454d515554f29eaa9b268a5b4b9aa6329)
(br 143
(k 8 15 0x2cf5550420f5eb9d5c9a916a0b374f30a5bad2a0a62e1ae673b375330eb9cfc5a95d14ab733d7a30dca4dcb5689de5454f58d37598bd60d5d5345ea62a8d4c7791659d9d4f58d5f1b17312958e15168da9e1cf85344f553d6646cd1678a7a42a69ce9aae5534a5375195f6b282275512bcb72c6ae739413952966ea6484e59be2ca6aa2bb87a97268cd531304b3a9953575631225194a5e963739f8d12f4e5534b3a7aae0c15e9cb534853533c5198a589cb3f2ce6ebb)
(br 148
(k 7 15 0x53d575ac3dac6abad67aada2aa6b14a579465bb8cf533cd1b38abb94ef2365db456ba7ce4aea2ea9d2c38eaaa896d554e3a9851dec9f33ecea7ad661d7f53d7619e459774f38cf534697351a25569ab68c13666a305cb31176a78bb61cc159da22d555316b5e15677289b16aaadacbb9a8b5aae7a9c6b0ab3554d64337)
(br 118
(k 7 15 0x15317ab51365eb045eb649d1de4f8d92f499a9cb46097b3129eafa964e8b12665a464992e56a54531609b32b16a5c9b209f26d654893b512d4c136656b4cdc2f572a9a6e234a50ee969829f0ae9dca56caf576458bd8d97b2d4d928e573f27ec19c7170e3a094a9f8a0aaea5aa26cdb53f1e66f21)
(br 113
(k 8 19 0x1410c355ecb394b44e48d506ba6698254e5a92b44a08304b755f0b5359e7296af42af65bd9395d8d95bc5c2cb7b9cabea7a5a53eae48a96e5057b94952e4b2ce4cd306f646c52aec57d2db254d4b596d22dc7b2f4bb2e547350a39a97a72cdc628fe6792a2c537618b93146733d5e146953456f2b058ce4814b4c9778c32946194aafaaa40ae4cd324b78b8b1295256892d5e8c3284bb26caf72e34a0a9654d4b9aa6f2103057661c5cd12bcef1765796f534ac669b3674868217a62aecb74acae8e522e9aa9d9d6355e725ec6196f2ba78b4d9c5d9723eaf75310645976afae74f535219a93533cb70e5275765bd4d674849091667cae6f8314629eb0aceaa8a3304afafaaf2b2ba96b3a264fe60d4d7a4d9415354b48dde364a35a66a728aad05234dcb3cd64351)
(br 168
(k 8 18 0xa327cc546c6ba7e2653f3ea5aacabe27cb730c9b4d465e567797a9aae4a323d8a8d9ac4894a90aae314c346d615796a5b8b159937830bd395219b8e6478ef8d89b861cdd5540a3659cac8f2f48dbbce54d58a7f0a562a7e3bd3f2c5022d559ae9ca9aa745796e1fc8f51882a4ab2a6a9128ca526a7f23c52c6d662bca37793590936d92c27a8ce98a224f53f983535e83f982c3d4d4f5855752dde324ce9829f2cc60af67e4e5b15a4b5166529364391ad99a8c1325ca1eb37564acd4c60ae642395378caec52e6a4de422ec5dcdd7d5845326e7e1465b9664dcdc9d1324e8a6aaa42b9958b314e36cf)
(k 8 17 0x7292b26ca550923392735913a26c9172a642951b969225a97d55c8527c9d1ccaf1f49172a244e52272aec72a2e5dc643bc9b9692255c9172b249c90a66ae45996e61a56167659ba364d85ea0cb91668f1cc870d6b726f5613a3b8955897a46d374c94ab321c2b93535a6e9fa56a30fe9bcb91b5786893779204b2ac615e773154f224b526d65a9a3c59562529a2b92cb1b0d12ce6a90cdd762e56154d4f4b52b2c20bbbcace514b6a7350b95da573f25690cdc77a7e5ec6f06d914b9aa422ec9b4de7e133358d93746c44992b0a362ce6e465732b0a56c9422cc9d4ca72649733513a27448ae656265392e66a9f2c252d1953e3659d2b9bb9426e6e2649b5cb46cacf)))))))
(br 159
(br 133
(br 171
(k 6 15 0x5091d68a9a4892d6097a62992ac9770d19a6ca42a8b0e52921aaae4b4976a8a7ac3d4c90ab29eabaa090d5e53b5655530cbd2c56356e5a5dd84aaa76436c22d4b13149f306575f)
(br 179
(k 7 17 0x564c9365314d44c84da6ab54c4996899a488cd4d4912658657ca547d354c58a648a6a9698a6ab713244a7d5f60899554c94c57b0d0af97abad4555366568f94d14b5917b5590a625f66ab926a5a575a6acaaeaa24acbdaab0ea5dbc4d5593654a365354856e5c921265414c57a588bdab32b4eebf61)
(k 8 17 0x17e5197a8fc345197e6cd4c9d142b919e629623b8b51dcb9584b128d861b244af4b119a5aae49d22cc10eec34b8b5274b128d7e499778723c17f998fa7a96ac26650d54cc5596624f5613952e47d4b57d31585214f522aa84b97f554f54fc185fd4c96a6361434b95eddc51a425a931262a7e1c9739836da456535adaa6a3335510daa8b04544bf2f4d18fa6a95ad4ada96aa993218694b25c9b6c85fa8c609b444932b53653a31a556d32d3355121a4096321366c2146cd304bd2569ab64b0942a594a5893d58553565772fc9baac8572b7)))
(br 77
(k 8 16 0x2be729326b2b35b2b63584ea368b9ac8baaf5b58cf412b2b9ba2e4084fcdcb745d5126e3390e1929d21e7a21c81b7cad1b4ecd6254b346c264c98686d5ca36a9adc358b71755c87adb145c902a89655466e4785992a40cdd6195a762beb78d846cd6a9adc8f15f2c499236fa57c8330e376721d57ad93734487b7b649b821eb6a8c356f46d37629a246d379e8b355c41ac6b70b2d8c5b3055146d673721db2930ee09559531af8de62c6c1ac6f315b244a0477a7437c356e5cc9da5b5f2feae2b79b27ab7d7c479026297286afe2e16ed91233d55c90aaf519baec36573344855c93a2e4c38688316eee5d90e2c44a9b248abc48ae52e2749093ab90da8eaa2264895444cd051d51a430d2e6a792e49c6d6e091507368dd956f4f5514ae6ecf)
(br 149
(k 8 16 0xa335c9f13e45adcabafc55eb660acc5c95f9b9513bd314ecf50d09d2fd724c8bf7789b97a6b96260d645aa64b95b8b946bb44c9924b4cd1ae60d44ed15e619466b966abd6e1a1465796691067a8a744372ec1ab640b3427cb335b044f94657966b55c8b72fcaf2cc8b8d9551ad5b0d64f95e51a77671466197ed7b783052d3349d2d56935a7c0da8b35adc1ad5f4faccbf1973595fb797ea39bb14274975b94a589671df5bb084593a52adcd78d997294b2d441ae4aa2f0652d7c619226b97252946c59b8d72be68cdeded910d586ce8da6e2745c95e86a0c4761a5893aa34dd1b5b8434b95797a4fa0cb328c869625cadc5193b3746d8acf)
(br 157
(k 7 14 0x236932ed531265dab25caa64b58aed1dacf2d2364e55a6aaa78b3bbcbf53d874d6baac97735ea71f05ec6eeec391b27d5f23c936b835d7bb9c7ea635ec3512429a93a0965dadcd7a995f5ccbf5449a91a4faa2d7b0d6c345b2679762f54fa898aaf96125eee33cef2b25eb16ce28c9f24d612fdaf6f2a6315537696148553a8ab757)
(br 141
(k 8 16 0x2c44eab658926af12e4e91e378ce49a9eb32fcbb15b59672b099aae8c1274bfb48aaaa6adc7cbb23acf3b64229e5fc7d3d33cbb204d12f56a555392d5052a68ea9493275656cadc5e95b5999e2ccef5ccbbbb864c849d166b2b645ead44eb06bf5b88fac39b56c4b91e58dccbf6b99b52d73b38598b559d6f7517a999bd445796e5a93d5449127ab54e8af24cb3a969b926b314a4e926b7345b22d4872dcaf5d8bb25d372ccb767cd4a8a622f5da4d459a62b76784e96a68912b716e4795f671792ed9334567376cd7c56d5f4dc2d46d5b9ca5892373328b54e4d9544bd57d5539537449672dc59cde9e14b5b976ef2f4b34de7a4dcd72dd7ec5)
(br 69
(k 7 15 0x9eb149d53d0d1652c476df5721828922f733454f8689e93a4ba9e55d4fb9add35546a71f5844f9733454f869514f6c2930aab151f8b95f5cc9747c93585aeb3dbc9b8d913a71a88d5cde6a377371579ec5c876295723c677789d214689025e9b452c84d95baec4dea277a2e9a89ba2f734f58a21d612dc9ec5ca8cdd7618a90a6aa8cdca8c35263148b9519bace912f6df4b)
(br 93
(k 8 18 0x102b9a6eabc855d394d903651a77bb8869eb5527d4f4f57354d6157d5bab846ab32147d4b9bd444a9a272860de5392e461a75652d53d166d98b9214b4b55a4599a2d99bcd45c93d27aafaccbf9b89313a52aae5ccf4bf8b84fa253d2fd0ec513a8faae33bbc4f92155ca31465298a4f9ce6e0f2469129ca84c13261a06b55d423c9626489527d126d1624fa8cb54e8c1484892431f0f351408499463598a812bdb2b7)
(k 8 14 0xeeb319c8321ca316e4190e5191e86d6cb096e4d5519ba1a9316e28cb5224974d5519bb3ca8a6e9a98a3b53d23d174dd3526e51b14d9b78a8cdc4dd174c58a68c3561498b924d6148d37172a0cd4c5678b8ab2b93950d585531b24f9672cd9f351654b4a556531868c1364b35c97ea9b142cd3148572b0a1aabaa6efad96c45e7a76aa2364cf314b996aed4f5175c840adcef546c25e4a3535654f45c67ac50f5b2a7b355466e30cc1314d186867cd445cc1b9a7a5e946c557c43946efb784c93eb92c49d1da8f93b0d0b76793a9e8b923db33513eaba82ac93258d44499664794661962ef16192a6a98a5ab7898b3c9d86d7c3291245d579eb16b66b))))))))
(br 141
(br 167
(k 7 14 0x1cac54652b3bcd91ca7786cb3d1f2ecef772529ea8250a3e2aa49da53d2aa49b64b5779531fd7b57566574b55e8adaa25aaa7393b61a18aaada4b5364b333c9b22e56b71398faa22ce52b2abe95d9c5956f869ca5be5737)
(br 155
(k 7 16 0x29aa5aa257d514b49d2a22e5195a4cfafd956629aa8abeb35acd409b57cbf59a44b6da6a22a2b2abe915a69a2ceaa2cd6fa59512cd6b0d2821ae3fa94a126cb12d4b3a88b35bebf2126aaaa968cb94b097e2d34d2da9ad56d61c6b72ca5aacc59afebe5fd875cd6116a6cd9569a596d4e44db369aaca58d455f52edf2b2cab79212cb35aaa9aaf8af96321434bd2cea367)
(k 8 18 0x61d3b5dcd72ec2dce79aa625ecb33be824d4e7a697b3bcb3a8877284b935ea8cf4bf5cc9aa5cad8bb22c97b998525cbf284bbb4aaab726ae71665dadf7717e689769eca45cf0a2e6b723cbbcd9ce4b84c99a64973975fd04bdaca729ceaead22dcbd5fcc6a625cbf2cc544d14bae66797662ddcc792e2d6eeb72aa68e1e771f1de73a9aa881dcd15cc9b585b262cd6a626a5eaa6ad916b72cce7a594b47565534e747d539892935d535bc5a69aaeaaa62b0eb9c7e762c4c52be576732aba85c95f5baa9853352139d531dec7aba73aa74b2d34d5565a2a2c896a90ac2ad916b739c142b2aab5b33ce31fd6e33cbf73d042d25cadf2e33dcf4d95860aa26696a5ca421acc5554b36cadc6797ee79a854db24b95b71cd6ce2457b2976926aa5b666257461d6ebbde56703b97e8caf56f515be775f)))
(br 150
(br 167
(k 7 15 0x52c8b2ed534ec719db2b0ef4d4bd27dc6949870cd732fc83a985293e3fa4660aec8b16b4b868e360ced364b321a91e4c10ea330dc659a1b4b22e56b7326a5ade5a61aa9ddc3449932459b666a66d6b1774b8693b5aea657d8330f6519e6096a4f97f6f95cdc3166a33cc586aa656e56e710671b0a2b29dbbd19aea6eb58e356c4dd6b62aab6f958e35055b62462aa36b18acacae1b57)
(br 155
(br 154
(k 5 9 0xc926529256d90d1324d9b2d2c6c8a59fd832ee5227dc7530c533cbd4c9926cd44a88b5949934d)
(k 8 20 0x10d555631ca95a1b5717671d4c2f4b3a989f54d552ce422c69eb26bb5345dd2e2e344abb26aab073d32eed38ccf958a5ca61ab730a176b31b2bda9859d2c9b634b53662e18365ce3a9ab2565555d6aea5cf4ed5a4b69b327d5962c9b5fd972cce5abae6a5d945b6b2aaa976f959572535352cc186b145c4b372a7a2b264e34b55a4d98b85acc94d96f571b3559099b2ed574eea68689960565066d5e7a76e5ce360c6297e3b4d94ddbccf95d7c9d976304c18fe52adc26d6e5a98660a7cb2b06af99eb3958d92d45ad4d7a2be66ac4c92644c992abdc45d9c75318a7199f2b728589b38b6849b324b71826c99a64ab35f908c5136ab8a597ecd2958a67a64c186d445e96616a5dd35633646c93261d2e2ea886ce2c519865f936c513660acc629b2d79595752c64d45cb19))
(br 139
(k 7 13 0xb5dbc2dcbbc58e32fed62ab29586b7572b72316f4e9c72b2a664a5254cc962a3295d342e65fe2c2fd8a8cdaeae16f45936c53bc9e97ebba995317e5bb8d0d95ce4486b69593656d9f58ea61778b56eaf411764f5734651e1da5faaa9d2be8fb08ac9fcbb23c812aa5ddbea655c5aad662cf48cb2f5b5846296a4496f5594862ca61b4b29735)
(br 175
(k 8 17 0x9739c55cb79da9a73a82a5a6a1664f96a6899f2b4d53b6135c35d4b48ede5da3c544ab9673d3b72ec198335d164f6de1fcb74d8bd3145e9829f11ed72fe165bcc52ccd72de7665c4fc2d6fa59772dc27cb739966d72769a98a5b9678739ca693673dbeb61a290a7a589164f9024aadc572748f5dd4ca09626698a64976608bd2948324d5e5f9362c535304af22c9f4b94b26c9d9375d0fe4b93e4193753297352ae364a52be972b5bb8cac8e7ad926a594117f4b85957136b77199f0d)
(k 8 16 0x54d2b05ad2ca5a16b1d4d234397a49e1d3d24645887a5ddd3b256d72ecb892356cbf3b676a0aa2176a130e5fb5c73b143f9773121676966a8a9a98a06a613eb9ac2a59f47793f7926c26eeaa894ab28af7299aa116577a324dcc43bd86b293e58a164dd54728a3294b727e562949377b15c630cb72549f314bf09fb0ade2b92eef142628bb98d4c60cbba9acc85b453a294b51365aa9aaac84528a5a5bbc779363fa32e51dec5166b296a62a9a72d4e524a4948e3778cd324bd304bb859295958b4b544b2aa262d061b57)))))
(br 156
(br 155
(k 8 18 0x2aa8b53c94cac8baed4b364988b8d2d5913aba982c696b4d555638b94f614bf47ccf868a6aaab1c5d0d5e96b52cbb2ccbf7287f2de2d73d59d655bcd671a7c38d164ea1a729aea333c246ca9e99eb3166bf95b14aba562530d26250b94b1c5c556de6792b2b62a6c4f4bd3662e71a4286aa654c6cc5d0d47d214590d16a6cc5c5a942baaab215d90d66d362aaa7adab3ca4d92af3d38d8333e56b714db3a7a594719765aad34d58e2ea7a567aa0a72c64294b9304c2ac4c1adc6299ebaa7ab79ea3d582aa96a9f18a5aa82c1b0e52a9eb30792c69a60aaa7a96abd95a3e16652a449d304b55bc51aae5aca4cf16abb47e1a2ec9b59d5333f2b52c4ca32b52ceb9adec5976b8d5dcb51)
(br 143
(k 8 16 0xef2dc68aec59a2e21b5114668986ef15e61966c521ab716254586499875796f8b45848c6f5195e5f8d759decf638c5f95eaac349d2e4b35dd5c22e1a5997a729a25b863cd165d0ebbded6366cb75dad74f16e62a6aaa89ab95212dcef346521129a8fe5d9666698b8739c679865b977731ceab96f4f3461a39cd118668976ef59edf5b2a268a6a395415655b5358a21dde29aadcd5413bc729665eb16ce0bbbd92ee32e55b2db295b929255af3b)
(br 167
(k 8 16 0x13e7299eccf0d5b18f5dccf2dcbbbdab69de1c19e77ded8758ca3b3e6c2ec9b344b5438d126eae5bafc688e52cd8334536a9868a4c9f459875a6b6e70b52e61a689635bd6b59daf2a2b53666a54535aaa7b4b05fa969aa1cb7718ef2f54b23cb36caae6a5791766096aabc34c3bbce5a8a7b1d14b948fe6c8b716e4faceb5aaf51718b73647f5459e61d9f39d572eaabd2eb60b15b5552cef65a9b38767f065444d90f6755edf2b16739c8f2f6de364bb2c53d26a8eaa29eb157319)
(br 139
(k 8 17 0x2ab6f364e309d9e8c52564bb0c52afc1fc9f61a6cb771a1a1725298b5513a6698b6d94929304b52e695cf5b35706294a4f96f7b5ac5bcadc62db55534b2aaab6d5e524a52b5d5b36727a5a9b259ad613e5797f2b2cd6b1668b628949fce34d89b5bd4c5b652719b3631232fd3dab85fd553d506a6bb0b7aa68ca7462a425aaaa5296eb99ea1a242c6de4bb18b3d1de62d5652294b516dd7abcc15d5b34b2aaa6ae66c8d96650d2aa5dca69735)
(k 8 16 0x4ac2c4af32495adaadb0cbf24d0f874ec1a29f324bf30cbda5ac64d9292f6a6544bd2d4b93652954d5d56e77772a6b1a7649906d72ecad9559484f96e5197ae3364c51a2aa9eb29a589b58c7b5bcd72635ba99294347a9a36f151358c52c6b6ac90d5f52952d9e6ccac4c4a3ada975373d9c2d4a56c9762b6b797ab8cad1d6291927a98d2c2aaaf2fd5d729a323146315553bd5e5f9514f96f2b13e4997960d3d5bc849b718e52cd3b3155d2a2aa97eb88cbcf55dbe94b2fdc631555b7cac394d15656571cc4b79ca465a3234e877b326d5c42d56595d742e56d296aa5a9eb210f54e96a60ac6d118aa8aaae5948778beab2b9cf58aa8cac5c9cb1d484b2cc6a64a54154d5113a30f5156d8a71cad314761b57)))))
(br 155
(k 8 13 0x2c35752d411b355394326ea609ca9b2b2ab8d9b0a5254e7aa592b61d2952eaab70c12f4bf2dc9b2b25cdd5ea614b53949b1764da56679737586858a245896a4dae45a962a9b64c99e8b8b06a0cacbbadebb0b520a6c2ecd938ee34baad44b78bb665751aeaadbe7a2765dd5c5dda56f768295773d25755436a25456f6785db3cb372d7c13ec1dbcb357d67a88bb5ad87aa89f4a5815a5875aea65556d5a5515e4c92869735)
(k 8 16 0x5bd5cef33c86d7c5654b56ece26cb72eaa5ace72d855d23aaed46be365592a2a6d4cc9216b9175ae9ea72923a6aa2e3ab86b9734d16f592ee6bd45878f85ad74a8bd4e594ced1714242daeaa98b664679766754cbf1de6bdbc588ef5dc5d722a6a5ade499ce42daf5f2be91a971747850aab572aeaaa47177191739d5316a6b983571de85d5652534b94a485992b9aab534ee3f3d116859253d51744957ac88bdd5256c99257d6761d0baa95516e4791a4db645bc7cac953ba9166097f0b23e85aecafa3ecf5c8a9916a6c7cba93d7aaa3575552516e55d37177185eaae66a84d108fad512c15546148b3061667976b915f56cd7304b9aa92ac986d044a4b9aaa9aa08d719badac2bdd9cade1e767385f8fe719665796f6c9771fa98d92ec57b9e961765b5b34b584e38b85bcbba9a96d933ebf35)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private theorem part1R : ClosedState 0 238 (0x1000200c000000000000000000000000000, 0x201e1210000000000000000000000000000) :=
  (br 147
(br 139
(br 93
(k 6 14 0x5d5633125a9c96abac6454d1b4a4a577d2438d62998efa4e0c5354971c94525c691871cc549a9a66b5d64779a6afc843d4d192a52b68b94a5758ca934b13614ab145495485c6b339d3f)
(br 113
(k 7 15 0x6cadc9aa92ab28296a9aa38ab2ce56a49ea9549498a4a999254da568d91b364a9a8e4eabf2b5989c9ca7aa4a9116619d36c12ce9d558b98cd2316c895bac498a4a5b9251068725549558c322cb32c4a9aceab57e57591574cd292555622c9b1292e5024594a68aac252a4d94f5454a54d556b31871b9886c992a4972ab928a3aa6b3abeab95b3415351d295596ef51ce922acb32dcbdd1d4d4d64a99a7321)
(br 153
(k 6 11 0x157311624298a60c644e89d2ad2a54c9d13e8a96730d5f359aeab22ab95888aafaab3641ad564fa7455ae59a2dcaf0d92e4d660aae972b)
(br 149
(k 7 19 0x2931b2e45c99a584afc6c3f916599866b9a648a926698235d6aab0a1556ca5aa7466aaab958d1cb3b06aca96297973055629666962b31aec32dc4aa9641912aba3b64163832ad55566beab88d8c935c912d4d95593a5cac4556a7592b2b4b368e524cd55e6abeacf1529a3f95654c95cb8d930696a4a2a2937556455ada6c98aaad2e8e2dc815af06ed)
(k 8 19 0x485294d454d575662a565b25a5355557558559a38b9ac2d90d63fc54ed2c3474a5ae26cf55d4d9147bdad75977cc41564393264dccd72df1608b305ea2d5de51d3f6baaca3d8562242aca72ef4486baacb97698a948a9c552957c335536ba52f53be3749162629da6c8fea9858d4dc586caaea6b1485de22a629b38b59c945668e768b960db294c646c98a091295b24fdccc5598b0972d931632b69eaaa9da94a934b04eac2c1a6b153b4d94a44a6628aa6ac1daca4c6c6ca5276d2cd767)))))
(br 150
(br 102
(k 7 15 0x1614554729f5335d1b42c629b253d3931462b653a6b8a9a7f0b09526f16d91329fc555626515284b13448aaa2811aeab326c2136a8a8ed98dcac394d1a9957167694e4a3324d995b8d29047acc5594a9527cd126aaca7f796c89aa7e95d959e18ab296b2b1624e94a4296a67be53518a67b96a252cb31cb534fe522ad4b4ed1b1472b71cdc2ac9f6c9429d82ad3ed995af29f8d942c8516241b8da2649cb25)
(br 165
(k 8 17 0x192ef344e517a509a261992345c659d4c54dc64fafe77cc42cdc6a98e35fcef27e62f916177cfd350ed31662b0846f1eaed94aed6541778a39aa7f4f23653ac22bec7be4b297b5d7198b19162599b257986b296da89da2ab8d2d461b663621ca896657986b13b4d95598d17a62992a32dabfd5cb2b65c63647198a6cd94649b351b0cacb09868cad6a9ca4949da5daea4acbb679c6628aaaa69aa7f653b63a166a7ae73f54d3519e62cac95aa694af29ab8d8737)
(br 172
(k 7 16 0x4ecc528e85cc54f554c18aba3a762ceae556bf2b0c5cea2ab28d7596da4ee4a0e34968eb2a72b5caeaa5dc9cacb739899b175a3a2a6b9db2b594b9b0f315ae9f532569d98b194fc4ae823be9a9d92b9fd842ccc5a9a5618ab5d4c629aeaacacc1cfeca2ae60cad3f76a761aeb6acb2b3e4e5a8af3370729a3539b90e8ca1729)
(k 8 22 0xb3282e34fc3e5c66bac29fdd451ced596a630f4754d7f5ce3655d15b0987274955fcab7193907d314c93e6162c4ed314d7a39692cca18aacb530b1a39da8ac6c5a565a98a3ababe9cb8c9fa82b296b61bacac72a2a9faea33c73d1d150cf4c561b29692d4a3a3dd6574f153587168d91595a62ef12b7186ba95315ccc55dea69fac238d614fc768d75898ad4d4eeb250d78da767198ab08e35853bbac644ad534d6ca76cdd514a428f16cd9692d5610b55098a4e4a553d66b117a61992629da5b56951d5f718d953541b0956a34fe5614ae33b4a6a9e7c8eda9a569fac454d3f3bd76559663e716b59655453f95a8e6e2a6a7d34b996357575506a7474fc5e98650992689f254d633792957534f929a3169ea3cacef3963383))))
(br 172
(br 148
(k 8 18 0x16b48d4b15359d578aa76728e55298b490a5316929f8b5c555d365de654b3d9555415a229eb395571ac44db05cb312d4314b14c55518b852aaa6d9dca54d67688cda64c51cb6b48d3b52dde41462d367e1366bac26c9a266c14e5294b92c4b55564213352ecaaba9ae5484eda4cdc5299a5c9625aeaa5a9c65ad3b59882a72a6aca58a928938dde43d69535375550568c7c68a925a98a1332d6bac1274c5345cb19)
(br 155
(br 157
(k 5 11 0x1b216b2176de459dde66aa62e6b5afe6897375909f2a4c7c18266c849d3bd193960aa69f351)
(br 149
(k 7 14 0x609b24ea72b35a4c5285670c327d428e8d32e4c14758a334d3305ae6c86b9b2b4e0d5f929254e6cf332feb399d2fec52d26cb5cc0d9e4a59edb511826c9675ac62b0cef5cdca5d48b315735fd675464b65085594b5276a260a722c4c12d6425b5654949d255b2ed2caa5b0355)
(br 165
(k 6 14 0x1796caa276a66544c1254cd395c7530b0aae6b99ae6719de59aa2bcaab21055b9555b2a6676d24586ca5e565a8835a7cef22ddb3f)
(br 181
(k 7 12 0x9f9f24fd6729c53976e562866a1eb3b953f2e4f967d949face539f227eb3af4f94488b2eda290a331f18559dde9f8b1294ab26cb590bb42ae6b4f8c2a7df227d6147e422ca9898a769ae9ba991d65565416cf33)
(k 8 17 0x394f93b471bbc38cc5b196aab9db49484b2cfc7698a2ddc653d4c2855731498d4dca614bcb025caa3537c94d3b69254d5790ccca687f65c3e55f358ff6308f2dca3c18e64d8ff532a6a76c8b1afe531acb31a2475122756328c955aace9cacb734663e12aef4fd49183217686b28c67242519bca710a3b4d9544b133495a9946572dd5f71877aaae39189b302688a14c4d723d3753232609a271d9e66ab306a89ca59579395613b67ea486296e5893a5094f55ef2e30d94da42ed1a2a49ca59d945ea42689c659c7c39579ba98b51a989c96abd1b25a93a609514e60aef344a8b945a8b69cb9da899b5def214a5c92b754e5778fc8549b98a8c85490a53b9673f918aba7cc51cabbd4cbbabeabc84a69da90d2666bb)))))
(br 176
(k 8 15 0x141535471ca2a6bad2d0b53cd7a394768d4f59cd79994742d674ccd79dc94aa90b2d5651574755c50ace62ccdca494c6d359a2d6abacf332ab4738e425356d595415553f6c85eae6b2b22aad1caaad73f8acac3bce3254c57292b668bd8f25dbbd0b4cc952e699cae2a51d336351d13f959c6b3a671590d2492ada9f85ed556d4171aba90b4ad331de9997b5ce5799266b99c655a56bd8a8a3a9ab2967999e5cb3104ca75492254729f3338cbd2ec5952551ce32f522c572a9b19)
(br 140
(k 6 13 0x165535251dea6df50520a9d885315c6b3d442964ce8f5d535514ecc571b05491334ecbb4ea9225499d2d4917f4cd734aeca9298b475453b71b94b5)
(br 113
(br 149
(k 7 16 0x5d4c55a4b48a1574bab277da9aaebdacf332cea9ad26894a72cc4a7afeabd2428ca7cdced4723a509dabaaca59d317298a92d045fd4f5994d50a9253cd95b565305496295d314ed5a6634b2f69d8519b2cfaae8e4869628d69b3d54928b3334af28f8655967c098a334e524a795254a68aab5f)
(k 8 22 0x5ed2352c1fd0f55dca1764d9a243acae5ae94690a2b49175594c5b9aaa2bb5753c6149d8a98a5d58daad4e82a68aba495d2a64ed554da383793a87aed6724268aceab99921314f951d4d8596315e5be6c5e93259a2a5298aaa9a3872aaa88cf21e2b739dc7caa956334b12acbb29692314a5364a498b5348dde3645d9e462ac57a2954d555a22a65e9a2b320c8130cc521c2756699ac4c12bcb716e529629b1a2529535059a5897aab162bb7288517ae53654d7c8366f35d3b555a58f9524c545617310d92acb126645a8e9d9635d5e90e3649d4553b778c30895e9624eb65f2275a2a48910b32bd224d94e4e956b1345ca16252d245895657b94d1668bd3354b173bda16a5d1c5193657cecb4cce4325))
(br 190
(k 8 14 0x52d3f4e549167598e5a7953779ae3be761cb4f484d799c944fd49a98ab99933a7844aad7b13a7cd5d674e54fb996753c90cfcc5526165cd859dc7ca9a1691a965ed3348c7c98a60a930b52e9e4e45d94eb3d4d0b4cd3652cbd3e549b9cc458912c698aaaa3e8aaa264cc308b7698a8f94f9b2c48fa166290ed339ce63153155434e2aa8a7227caf2159a5a932d713153d838aa1699b044fe2aa8a96555821229f5abb5722ca54d738aa9b315456d0e539e9a98e745a8894abb48aa66b39db251ca60d553a304cd35cbd2cc4553965eea60aa24d1412cd4d92aa29ca96cee048aaa259d3185890dfccdd9d7b8fcfc45542989668fb9c72a72a5a4260d55572b)
(br 149
(k 7 16 0x3add48ea93653b44ea9457e9a9caca76a92c518ab3a666bc944fd49546bf150c58e93a92abaa3a769ca622a298b22b2aeab4b03472cb394ecbad26e62d2c6aa27298553eeb1d274ba9ca98d7525a0967595695aca4a8276a16a799f63569a3dd4b2aeb39aa9473156d525315569753)
(k 8 18 0x4e45d682a3a1e9cd4d4b1ae315552e6b33445396668d9d0b2eb4f35c5e956bd8bddcda377a165769e6bd1ca39674ba98314e559ea74f35e669dc943468e9da96a7b2eb39ae35cd1cc890a1f1552c912946354f59e2a2aaa7c558d2e6a7b968ea5d4d3b77d24aea4a5055f51d4f5cd338a9655e465ef6cfad2ab94eb5abb150bb29d474d9a2ef28ed74cd0b0b4a6cd153a17671554e68eb28ed3156b64d41416f299d3ea73127ea7925535a20febd3bc9d3e4d733669a1e73e1439d7685e5c5e92a9fa427caaccb9213e4559177b27e7cdad0b44a0cc293a2ec8342f2e3bd333e556532cc4585d5ed0b3b8954493a7c890aed7b42cf90abd5af6859f289a3aca5e5519da63731732629f95eb33e6f627ebd607362f5813e6d685d3c29cbb262a4aac762acbb2984e96aaad05654c53bb988b2ed3b59b46a71f))))))))
(br 194
(br 102
(br 146
(k 7 15 0xa4a66ab2851f2a628ea8a3e99d2556b142ccf4dc5599e5194a524792949b1f562e321671a92d10a0a1eb3484d127d374cd0b26d624ac9b678d171ae45c89b4ee6e5591e257374d5411364f9473f4ecaf59852d855d908ab26c9f505a2d9)
(k 8 16 0xd733c23c955595e4c86721cab154af2649b28d6246b8d1b1334fd62678b371a374f2924c9f2545b2364b1a98305066b9169f2bc22daea322a6ca8e67acc9b5c8f95349f916b92163fa8e509ca45966b1172b4a93152a28aa8e57a7e3f966d9558c533c8aaa2d98d8af28cb3169364992692aab2955f71cac509624a858a2d1e292a89b3213e495282a3a9aa4aa6d10b12d4954fcd9a9acd56116af28cd1146458fe95a1eb316668aadc65ed4d544912d4f9344a0aa268b66371f08f2cc99559632e54d54d362e49995a76525355a49fad2a49cb516293f4ad355a428539264b995a768dd459e535054d49faae51ac68dd95210a330e9a4da768d957516c83eac47291ec53666629aa9dad3b46c689664aaae3e276b326c4a96690aceafa56ab2569da8dc737))
(br 130
(k 8 22 0x14d4d5514e4d13146098a529a3292a272873608bd20cb36c9a21b252accb492252942bd224e5346363649f951204a5595631f53f5f5de4aa9a8929a4aafa59c84a9aaa9a94a999323eb4556344609a2d9484a8acae594c7ca8d84679661da99aa2a6a6aab46d82b09475f56190a7294bd48faca266a299a529f95129c95584ed5949933d3353522283791a260ca4917282457660d452933c55ccc52b9672584aaac3794a539908ab13660acc528ab4a5634f97b3f2a33514ad10a5a8983216ccdcb082eca7a8a454d30529778a8a7294b05ca6c9a262c6416944a3291a8aca485351223e94abd345b325)
(br 144
(k 8 16 0xd728eb6ae6bea7676bbca3a7e4ed33b39de5a55db9c94a3ac2679b285d5426749be9f29ca8e6c94d4e549266ccafa67d441f69aa8a930b454b5abb472fa9cb4f555c86badc8ab0c5292259b3c9fa76a399eb9554a3a669db66c32b1234ec60bd692156aad9d5751e565064ae3266b3a8eb5a9a4fd6b366fa26aaaa7255562c316e5995e55aaac1162cf345c71f16d545558f93b4fd55a4a67291b29482e6eb514e549585297a939524e35863a2bf515853b92871a77514a66a5acbecaeab37)
(br 81
(br 108
(k 7 12 0x11f464ccad337233394ad411de9a9f28596d5a6575123e95abc9ba3e85a573f2a6a7b325cd33266ab2aa94cdec6a089b4ac4a93eab578b0a6e71cac2f49fc59de43aad0ba8a7f672529a8ab31695e0d0b48ea29db0f9f0f2578e33be56494b94ae7f91)
(k 8 18 0x4cd1f2ca58b8d474a42c4d13c91247df24ca325a6fa9c8d34fcaf35c99558ed42ca75c89dc7d339b88cb44b394ad42f71638e565da761725398a5dbbc4cace9f1424caf5292cd6b5113240a6e558a75ca528523e67a8e1674ad753a962bd315c63169d94ea7a568fe1db31669a98ad71c6afa6aab4648cbb42ed354fd567698a8c8bb778bb7c862c654f35d665cd5f1e4a54fe57831c6539ae629da99a7e9a8e34d55767a8a444c9491025ba923f966a117a61a64892d4c52c567a98c32dcbb2f55634c4d58364692ef4942c49f6b9db2b5c82bd32505634cd3b4d572bd315c62aaa4bbe5315))
(br 88
(br 200
(k 6 14 0x12b5c89da66b93c955b4a53152aa8f8fe9594d555293c95e4ae7ed9052d4db54fd7dd88f2c0b3247d559c93394b947794d9589c9f27da9afa94ad41f6a63d55d1f5c6c1)
(br 179
(k 7 15 0x5a9ca47d7cd343c366568a9de729a29f869aab1f546725055f34666ab24a9fac2b1a664ed0f4ce2a4655511b2b6c8b1d45339cae459a3e304e5366821f6669cd4caa9b2689ca4ae723067699b8c2ce3e8a9ea99a332914d2c6b2d4522245ca5a50f27d294cd8226d2b4ecab6c87b30c8f1a22f91e77a3eab1b276a52479a299a6d6b37)
(br 207
(k 6 14 0x12547d2b48d192bec3a3291ad347256729692e4d9a9d0492a32b0cec13262bbea2689ca95ad2256bbaa69193351132b5344e5bacdc9da8eabaa6b2ce4b4a725cd5529)
(k 8 20 0x295655543d4775e9de59a7e959763bcb31542ad615e99e5dbd47524a65ba94a535655258a47d194acef59452d7672910f2aa98a6d0a1544c521ea898b837189143d33479759b89ba3ca14acb3558c1b8c526eb3725659aacce4cd579c87958539aab94beaa6b0a6e494f5b48f94649b3bd2ba894d53d5d9c8ef4ac3991e1a539254fb531ca68a7e2ec9934cab26dde4ce57372567ca3361baad4128ef4fd1f2cd564ad3b16662894369f53343dc62eaf5475392a695a769fad74d5966e20539266aac12d6a0ad24af069982ae3ebd4fc47a7e62a9eef4acb35542e77561d5fa4aa2aeaaa7da9afa35cef2d72b4fd55b08bd14160e92aabbd3b30687c94afb0669cad335cc544ddca7a96a8aca48fa325cd41778ef9b91f9f89cb04af167514fe56d9))))
(k 8 18 0x60922769862e58ab496529672295c658569394e367cac2bca72950f729571f1394d53fa785aaaca58fbbc5cc942d68294a7719044aac9b27cb9294c577b645cbe47aa768586096a9faae3e92a32d10c171aca14e879364fb04e54496a2bc852d59e4e579465696291f53c5ab334d575556c8e52ad392d54f585353655d998c12d6162f4cf2d5da54d3f53d41575558a868ce51955471a16c11a2aa8da7290a38d556096a891ca9c912aa8a54c89938d828cb14ed2923c912aa9324ad5d5255560c56ea95))))))
(br 51
(br 144
(k 8 19 0xa49f29c9b2b335c9994959cf9859da8a9b2a3caca6a92a38f5526fb1f02ae4aa7b39de22a6c99f51293332aaaed1e564ad254cdae27699a7eb3d454716aa3a6a52a4b4d525558fae41c33951529eceb9ced33a491f48e9aa38aebd69653533545492bb4b51e5652d7351e4a4ad3952d2325747aab8c55aaa4a9673656626a99a77257189fc95ae2ab47454d95adde42c8599f3f4cc99aaa67d2d3b0fa558ef285734728e9db8e57611ea5ad3b8fca49982ceef6d4fd3559cbaafa9ad7ea226695d456bb08f5476925ad2949535a588fdac586528ead74b4aeab37)
(br 130
(k 7 12 0x26a9fd3c729474a66a9fcc42edca68c6459992544c99a97a68c942a33f4d6362f519559a2347164fe531f0b39fa6a94b5c8aa3e5d9474e53f28f4f9489f97751456c2ef1a2999b24a44ed4d4fa9ed99a876a3e912c2aab667f37)
(br 165
(br 102
(k 6 11 0x2447f2d4a493a4c972a8b142e65698b3ca7a6f2916995a53470b4cac9555986116c1252ab0fea127495598e5494b357b8d0b)
(k 8 16 0x98a7ea8a370b187332aa45ca4ae898a52e525285b46ce9aa9c4958b59ea262a62a394f94acc2eea21225aae51b769615768e394b4b0652ef26a3d4a79f6ba0a143ded0f2cf3372931554439a369156439fc53c3d3360892a62e50ab29ca1729674916772ad2a8be4c7acaa390eef48b8c729196093a5c84ed44c10a72f535a88dabd96ab96284e94f512a2b96796d554e51f2b5574c167d7b5a68e13b61182b912a528b9285624eaae6613aaad44b5305497683ed954d59d5517b4cecab3aaac12caa3a935d1333e6cab6ac2b3aab5118360983a890ea3da5c72b182465ca59cf90c9729f3654ec58a9d352eea22565cb04e51665594e917193f4adda5253f3d5355a4d194871ad767306b3cae6737))
(br 102
(k 8 17 0xb133c67d3c4fdb25262a33e9e53e8e85cc42f747b996133e9e9da17252f6a796a3fad2244b516ab4b149d1567fa88b92747f5a551679414fd4f1568dd45b24fc2e6bf494ee2a57c7d17b364bf735a68e26cc12d451f163eafaab85cac26ca53e5624ad256c98a3fa16d72364e91e2dd0f2956657895058df69ea8a9a5cbe43facca0a6aa6ad2d1525571f11b1ec9b42d83a78d12bcb34ee3e6bca4609565784593655d2447cd51b48c91ced662ad2a262a3a6aa49ca4aa4a91aada21a2ab254cf2ccaf2d2aeb0f474ee56e326a5a4b5958494d662a44b51fd35a89353073f2c24d93e68d9d3b2a32b6c96b4ee525263e29a4aaad3b4adc737)
(br 67
(k 7 13 0x8f1ac8326c3e5622c4fa9da6ae313b27caf46cd358bbc53cab2e53b38c9caa2698ab5a982719f5632b07b22d0f2acd18f8ab0f9345724aa362d4fa6b1565f959de4acd942d3620c9d3649127647a36af1a2458faab43dc767)
(br 179
(k 8 20 0x1668d96e6998647a766b47ccf42ca7256729a27789b2449d599a42c29ba3691a89b223d4126cef4dd1b5a8a6a8299d94b5494f54ea53192564d93aed16e24566d727e4a58347d339b93ac10693b5225796e43caf4e8b32dcaf609b2e313a719164d8aaa5272ce54942c5e9cb33c7845966a71664e9acd142d33af83e97aa726c8f2cd3eab11e419664596e4d95e2cc9b2dd552bd3a1b28caf49d3448ca3ec95585ac7c64c54ed11fa6aaaa7b650b8d8479a3411226ca1f4d1366295668d245793755718959b3653b4aac7ce34ce6e95)
(br 193
(k 7 13 0x2db1f2db2b257491c71927e9aa93370fb611a27c9474ccd7929475acb35ce3e5045793a55a375f3165b55fa8ac2a7daca0a2a92a93732be8c9c6a0ad2b9d1e562f7474a56b26d1b4adde1ca5ad25252ca544ed364b3afae65854fb5cae6e2e71f26c2bf1b2ccb9a4cac5456ac6ad26ccdc5a4e59bc967eb1)
(br 207
(k 7 20 0x48cb34a6bb4f266bbb8ca7aa37309547d19bacecb0b5c9caa2a3a829da4af9058982ab33ca78fa16b0a2a2c55f586662ba6794f1f454a6abf33a7aa254515b99619d8b0ababaad2b1a39c72b1234ae9e5ad7327d61545299dbbc8dac2609c73513365ce395aef37)
(br 53
(k 7 18 0xbd344f927ca0aa29dbbd3529a99a76a895d396aa09d2e4d958d346c973554ecc59435195ac29adac1669aa6749b1ac2a8cdc586d73f2a2b09495551f546c6292aea57759da6a23f759f95147e6f7323e1f53b20d237785aac5335a65638c8f2e6e7472c6173752ce3eb9a7e4f8b1584bd2cd3f9bddc1475463699ac25cdd6564793f22daec5a6f5f)
(k 8 19 0x3b50b4cce3192ab09b459c66b892dccd7598d79f86894e9b22cb338e564ed4777ac4648ef4ad622ccb72bcbb2e647cd9599de6ba56b18d8d114e6b966b15592b35c42ca7a79ae4cd7b959df75b086d2567ca4468a7495b6572465499489129eb18772dca7b9956b14adc6331625d9b24554742c5988cacd626b9de958cd51366364acefc59552564ac66b1365c60666bdd5555c9499497415e39b3cd1324b72eca726e364ad193bec251d5526dc613a9494eb338d2b0a3c6c7b4fd3b305662bcd38f94e1eca7778f96b83facc9f29e56948c13952b718cd627909b2ad6229c58ccc98a5241c2e9e17a6c93a689f272ac5c63e5354fdae2acc115659ac63e244b54ccb9a7e42e9e5d6be11cd32d48faae8e57e6671ac6560f6958c34591b2d54e6983f34d3f4dac5de4f2762ed3bbbb0ea7ae65453338e569fa6b37))))))))))
(br 205
(br 144
(k 8 20 0x2d65c9b2ef0b4d7d674fe164e5da8a9156c892aab0b365152d6a09366babf3333d732b0b75095e52830575b9ace68d052b4cc5b52ba0a6a99d442965668d34aba6a7ad554955c7c0c1a4a72aebb51536656aaace5d88323c0c92fdad675548f346829aa9211e6bdccd19faac5092a55adc408f5524d1559722acb147aeccb9ea36656af8fd4c9c9622acaf28cb116e679724699a47962f5a484d5575355551535492c4af4e4a9ccc58cee3e55d6752d692ae3e9625ca9755958a32e6ab2c64ae31ea2acbb2bcb5524ab963394fd3b8fca4a8982949b2545494e4a8db4b94a5ea365570d9b6af2b3abf514e60a1b2b6d4d5752d498e86c972bcacebfd45814cd770b9a8b035f52e4a3654b55d6d47d291a7a9aaea596eb3b8e6a23e9fd4d5748d5f23f6b4aeab37)
(br 130
(k 7 17 0x2a26ca53371b21462a3eaba9c9252ec5e56d6ca53374fcd49ba4a54535488a895f1f53d5529f354fd8298a2a1b2a8a7f3720d4f4d672aea32bd19e58976163294ce6e2a2a0dcca6a528953e3e47cbb4de32e52aa8c89126498a6ec17684ed45623058a2ac5094ac32ec579ae44b04b13165215e2d9075327f294dc29d82ab8f93153d3f224a7ca62aef14a8f9626c8949569b6099ad1)
(br 102
(k 8 19 0x4d4f521699a6c25285cd5333e662d71af2516e4195e5898a5081e4c1275066b9169f08b4fdaea32bccf26d725f4326fa5cc2d4921692916b129315365562db31284b1266c509f59ea299b64b4acf15a98af33e372b1392e4a4a7272d458a4d4d14adb20ec9fa6ca8cad9e9495314d596929ca82afad72b99cdc4189ba64b1274a55b91e4ed5e1163f94a47be43591ea4a55560fe55d4935aada31f04e52998a9292aac8f314af2c5ca2accf2c55f2e4a32be5612b5a5496092aab23cb1295a2e3)
(br 165
(k 8 15 0xf546452b44a88536c9824c6fa8da524c54155567c5d3c59ca323e92aa8d930458b96623e4d13145395ee58c8f9524d13964ae3132948559acb128cb5a49b2505298c8ab38e4a1b272de46c9cab49eb299896d5a56b07b2acb13154e619760fc2771e3e9e5f4b2a6ab954ca7a33294fbbc1df655b55555d1da485ea927c9cb972aa94bd4d1a987ad44b5344d99a955197b2aaab59ea6b1b2aa94e7e29ccf346ce15651bbc6caa272d4c28d4e558895bd9dc7372920b76095e51b8c72aaacf5a42e4c3aa95d3eb642bd82459cac5b283596262a446794e4ea8c396caaeafeaf8cfb39f2b52ceaaaca77ada7cb6435aaa62da6a22fea6a6aa99b35d292ae97ba0a6b6d0d6605b261af7650ab71aa75f18b69998ceb1765266678d75f18bb2a6abdb656d0e5b2adac55a7072b)
(br 29
(k 8 16 0xc5aac555498fc6c998d14d54d555498fd4c55e3e8ca56aab8c5a9827cb5c9caaa4cd5555ceda48afccd5595a6a2d67f3702391e4596e87d4c6caad1b538bb93aaf29cb715e61a7e4e9925baae3e46e166783163a45abc9b33cab29cb77191f16b792f29ab666f672a2abaa6539572aeafccca733e56455ae495314ad352a292be4ef345c617a6ba6b51293339b92917a5ba6e94a9c4ad3b9ba52cf1515e9f277b8ecea3)
(br 88
(k 7 13 0x294494f5779674f88cbd4c54957a3d51f5b5f213e3ad94baa545e8dac59ca4495aaa9da7e77a52254a553d559c93f4ccf9a8a741e6928caba225193e6a23451d2f44ad555d9ca52b51374fd51b295d5a93f59eaa5464ad90e34a8a48febb35ca70fe9b2bc4096aab778f5554b5116ab5eb0454e7e99a76a891b2ac9f26d53a4a5315)
(k 8 17 0xfb2b47d55292aa94955716ab23e6b88adae56afc6c45656aa9765e5555247d8fd4c4e8b71ea6896e5aaae3eb4aba3147d7689d2acc98a91b8599f6714a4ad1955443e729aa2b673eb8c2de72aa8c54d44e9129c9571f26ae3ba83d5198fdd49b5a9da1c7532932b99cdc29672aea2ad9067d9e9e1867d0c5c1acf53098af49f768c52d632b9958688fa76915274d1359b32b558953643fa7cf96b96724695e0c629a26c9fc54cab4fe924ea4a8ca62a7aeca77792b26a929f45ea929a9f222dde275a36729a9a9a37571967949655dd5f58d6d55c5cd2b9a8f9b2adb511f29fa56b6ce433ecab1a52718f92f4ef2ac9fa8d9c2f49d4d6a24ae6671dd66ea3)))))))
(br 29
(br 130
(k 7 15 0x344c128e9fa7651d35b99555a54d594ab6889d2ae66a0c7c1f56b46d8b4cd418f8619a27d77d3c54d417297a314c159dde688649f5392a260d5541909293666a5567f3713f365219ba2b611ca9484cc54e524472b2472ce4fa334bd2656968983311b266a6e32481242629023693a8915359a425eb64fa68c9416e5997a5d9f5ca17aa6a6e7d779a319)
(br 144
(k 8 16 0x2168aa66a39b32b2cc99a8e9fb5c85a67672a29fa9a99a9250716a3c7c1eaa7b39972cc4d55d554fb73344aabd63e26cf56b8575553ec2d1f4543eabaed364b5b02aaabb4795d4c5cc8aa24d18f8b9aab1f2ce4a6b9254555595ae4a4a96aaa4a5265628e9ca66a6a771f4aca8aaaa6c94fae313b6b9665d9c64ccd928ee3456561ae4ac2cb3454bba48792dccd294811a4f9345eb611ea3d4a55a5555b63eb0ca492a6aaa9493b51f38d611f351324d90b094252acec9334d957ea3254a4b5a57552d6afcd4fb37)
(br 102
(k 8 15 0x598d1265c66bcc47c8af729534d5334ed4d68c7c5c99ea5a368a9b2629c72b1f2689ea9aa573715328566959a272c942acb798ace1eacf455514ccd942e9e6b842cabbea1f4f21ef517259957730b9b2a6aa4a9ad18f855a46a5a76b3156d1718d92bcb51724d54d649f22669d33cc538e725853fa8a937d2a66caa29fa76a4a8f7318a6c9c74b95895b3cc52369dc7d3338cd99b8598ee959ae559c6b94dc72972c93664a7d)
(br 165
(k 8 14 0x4653123255d1c4c5ca3d567671b2858e599a52394d15392959d3c465b24a9821ca519b3311f31926a72c954f3eb8c5947d6c9494c561629da2eeaaa93795453b595417187287f609b27d9486c9f325344b94a5195b531a3bbc0c13e95ee30d93eb3c1f54e52b16ca315553d57d38c314c9489827296a3e5556c9f6a2544d916a728ab2e5825edb27d998af1f3515747cad4d9a3cac769b2545312a26096a729f27d525354887925428c956c9f54a2a2609f5eb37)
(br 81
(k 8 16 0x5748caeccf3b48f98a679dab54a4e314a9a96b390bb9b9da5c9c630cc51424a91268903754e85c9c61c77551d7a9a89f62ce5229490a5ac9bcacab38c314bd4890a173354edd6a21565d94eb91728cb44f94a56a7d0ef4cd3b494bd4ad7271a52156aaa6455a5671ae4b9a46aa9ceb3d24894a4fb151193e41a29dbace4c53e829d72689f27d5aa52b4827cb338cfab93262b911c694a324e5334fd3b3e89d9f66e38d56d9)
(k 8 17 0x1f45096a528b53eb945393661bbc2d539544d93ebe4b99063ea7c6498245845b04c93eaac61a164f99e7cc3c4498a15699224c98a85263e95dd5556055d4556a60a728c955295c6325190f54ea1e9984ad7a9132499346eb392caaeadaa99679caaa8e96531567a4b9442d2b71a364eb045d692628c51a6728c9f2b513f554ab4c8c159e93153e8ba99e5251959e3e719f4ed14959cfb339b94d5555d455b295))))))
(br 144
(br 155
(k 7 13 0x125529eb5150539524afaa271986609eaa5ad695d542c4c127e926ca722a7392ce68d25617a8326dabad4539828bcd4d575b471d85493663a4ccd94fc63575b9977b38bb3b4d9afd44b3af299ac34b4ee4a57c5d63e69dad2baa9793d51f52ca5aab2938e6a7d)
(k 8 17 0xc597651ddf4926668c949f87d85ad62927d999da8a9b22ab493268f2b135534fa7aa92182a4d0716a3c7c51eaa0d93e5673e9a2b31553eb5e4a2a27d65c3256d3e535575553edcc3eb4444aaaf58f981474cd26664acea5abe1577357d6da496d5ae9aae8baabf493654baaa727d95d4ca4aaa95a4a28ea693553539aac7c9ca96aacacae95d4d52b4cea2a6aab253eb8c9ca8e719a244a9aaa9155b54b13f4e567559595515d9591315a48539b23b8a7732baaa999a89b32b23ea6abe95a241ceba448a74ad33a8aaaa6b8e4ab911559933455474fd3b6b8aad1d352cd3b719831fca6aeaaeaab4717333276e313f92abab6aaad93126cc565642c929cb474cc95a47152ee92524f97ad847aa9ab4ada26a5394a829ca7aaaa7d8fac329))
(br 130
(k 7 16 0x4894aa899b1f26c6c99b254e466cc4599de689ca9acdc48a6e7aa331b26a68abb292528c840bbd332f5354fea22caa3a52a8bbca3a52a8cfd5d2628caaaaeaf5359c8cf265474cca7a3244c7c5594e3fa324494a4c9672972858922b33959a47c892462a24a9c93953caacfe6eb3272bd465b2365a27d)
(br 102
(k 8 17 0x19e62a2a728e52e4d1265c73126a7c8b3284af7294f4cd394ed4d68c7c7c9929c97267a36595356c98a8a9c72b1a27a9ca7ca565e5759acdc5c98a508d995a6a6899272c9467a5222b73988cf07b46d3f67a8f314cc9b42e9e0a12bdca4c8e52153568cc5c629294ac5356b93915db29517a96ab10f94e4994ea365cb3c5c9654ce72c52a2aec2c5457257d3b54e9315272a8aba8ab64a8a9a9da96af9a2e39592b1922ad66324813652a4d49a96b39545f24ad3ba48af72df45d5572d66a26b4f4fcd9aea7653ce351d579c89facc993e4e5366a37343e3e2668fbe4b5a9ea5aeb3f2932b1b2d138ca8a9295a7ee519e99a3e949c6f519e55a52544b58f9c7359b89f09f2ad662675195ae428566959368f9ae3f9574913f5989d26c9f95b64c9192a4b964a7d)
(br 165
(br 114
(k 6 11 0x275665b9429916e85aac9995685a525d9a29f1225e9424ca52a714e4c525545c6305512d5de29cc5304b5546568711949531718a7a389f99a16304b5949e4999c68ea1695)
(br 96
(k 7 11 0x1415247196a7698a6ccac68cdc76a66f518a94c64555ea1b34742d294ce6257529254d142d33a48ef2baa4adabd474d18c935555492aaa4d744896a99d44aab665638ced2d5334a49aa7e5aa67513666e7d)
(k 8 19 0xbcacae3257471c653a573342c8cca41f4c995895a7cc9224f5596a64dc994ad4f3267e494f517754cef929ea7da48f5464b29ea7dae8b69ea7d295f24acc59a8ef53c44cad3f4cc5c94d87a673526a33deaf94ed4454495912b921cc92942f6c211c9f53eba3bd4fa89f4d192853ea2a0a6ebec963ab683e9564396277c952913f3be4a8c82e6a277992679f6575d0fa5dbe45351d3eb46ca1a3315454f4fc274aba9aa29fcdc51d5d544fb2baa8ef1fd194ac4657a4ea8c77a32876294d5555d4a9254c5374ae6ad95a49b9664399e629a24dd2b6c9da85a521f34f29e55accf54642ad728ca922e489a89f2274b946db32b0bb316a26c8959a353a3bbc6898a524bd4d4f9a8a66545b3374a4fab5)))
(br 88
(k 8 17 0xbd3449f1fd295947ca94648b9225193258aa494917d4657a897a937928baacf49b28f55b5f213e649f23ad940e4c94feea952927197a4a8dac59ca4454d3f256622ad2b3264a8caaa948953b43292b65294878fe369da4ad5672256929ea99d753f2047abe6a29d1de2bb49625a211e795e92a57632585f2c088127c1fd2b449678caf44decef9a88953e46d2f5555767294ad42baf5554c52d5de20499cacb54a9755746d274ab1fcd74fd29598489124cbd49521e36d54b55eb044aa3a4c4f91b4d1256ca4ad374756a236b09832b4fc95aa29fa6f67aa8f93bd2b4dc95cfcae94eb3af4b3d464ad90952f55d6668e4c51d1724a96a6caa7559f92b99955496765d56121e9da7eb966567a88abdcd5f48c2a2b0d1d534eee687a4646eab752c25ce449dd9e923be5315)
(br 81
(k 8 18 0x295350bb9b9da2f4bb719355c9f5292ca9a925594a531535a887525471a568caf4f90495ebd535292232a4bd5255e9020f4ab35ca79a9f3511c68594e6b92b5d3ea44649f22f4f93ea1435d5d29ced5c868c7cbb42d565466e9485c912bb29c2866ecf3150b4a4fab507c93e3faccb742d9e5c89f464b942da25597626c8f4dd86628d1255192baf92056a1435d17335204f9a8a74324992255613fa4a6295bbc9f15695af572544af71a522848d1434913a7195699091af5da9a9666b95671ae4a49c6894a4fb151414fd7392a3e9ba56256439124d9de68ae4e34a44fa56449a2ab27737b3a3247d192e69fcac9f96195cdc42e9e30f2b9ca66466769f92b16d3b9bd9cfad9)
(k 8 19 0x2ac60a16a8a2a7d16a5295e538579f582216c114e4db24912d556e50b5538c92d47d559a6304a52e4c94d87d61bbc5a99ea8972294b94e55143c67ad4d93ebe453a322e46b22cfa579563d50b60a7c5a9828c91f33ce3364fad1149506ca59e9a8e9411d519aeaaa3150b0c59bdd582282629daa4dd5551558f98a76e055d5a949292aaa24b3b24e38a8cf3b4b59c87295657dd40e6eb6517a91214409225e9842453f2ecaf729d472b143c8fe27e72b0d226290f4cc5d956aaa7f756490268899ce5f29d266ae87351c4ca32e3206ea324811253ac11a23c8d2b3982409391a4c12053a628bd8c9f2b51499593a989f30b17a4cbb418375a488f204e32ad33153e94d2ca85d555d455b295))))))))))))))
(br 144
(br 142
(br 134
(k 6 17 0xa4aaaa9afe16599af3f48ced33c2b2aa92ab495160c2e7e76a972b4e45c92a619db375845d92b6098659ef26b8b6d44b6d34bb5c8b3d7cd35367259cafd057554d4b9bccce3)
(br 155
(k 8 15 0x2da9ca6d232dd4b12baf869a9ccf43eaeb08b734e96a996b54c77ae49fbe6ab3d2ae55d67a0a5a5e6b2a985bcb995aa75f256ef5b6aaa5b6430c9f57cbf2d4d358896ab2a5a94b56c9672d45aacd82ed0fa5bd79aa87d52d5554d6e4d94917261d55de66b8ca9aae4b44b4c12e53759584609b25cd4eda153cdad68dde4b58f6cfaee8dd9d2b0b995956d7af96b55d6154d5f2be8f172d76984fb4cb759e97331822ab1b4ed4b54db2b49c652d67679af35)
(k 8 17 0x4ed4135d3f59d1b33c8d8ab46d3f358e7478b7a96a985aae5395fccc24d7bafced0f2ee6195ea9a7699c6d3fb392355cab4fcb3c6d66172a4c2d734fd2346daf3d14b9eb8c2ccd759c39616a8976769c7499dab2aba5a46c59e3685aaf3d9fbbc6baa6ab9c64f696a4ab227a2f5b31b42ccf9fa5b5527a61a761f49b39c36549a995660899c54852d4ab29572d7216a8a92a6a2a2e5539ed56be292a5a669e9f26caac7c9b35327a99a96b90a4d4cab589b26093d4cca55cb5c4f4d95c572a5adeb4ac355ab9153b4a59da6ca7a5a6bf531852fd6f9ea7639d6fa0a96b910b7393d52d69565413b6fa8aaad1bb3967554d73e4d929ab78faa8ab233d0b366aa156b712eb129427d6f3334daeb90d7a8a6626cd76c9da67c6e7e58453aaccf14bafaaeb946c67a36769573f5993b2ddc72b)))
(br 157
(br 155
(br 154
(k 6 14 0x284d738d6756d4b51d530c1d0b0a94da4b7ab7611726b8d95a743515e4ad8bb38ccf5c8a3aaea9ae5b2b499375206a9afb5f)
(k 8 20 0x15954458d2458976d9305290d3aca92a0989565492e4c1a896f56c4799a6bd46da1125cd4477d65672a2b5b12b3aa6acdb63e2a6b9344b194bd4abaa6af94958553166bc9af5f1768fbbc328d159976b7ba829cb7344a1b797666d7c94d6d531df5752d8252d4151e363245ddd4509ae365668fa94cd2927c99af513e599b266972b5a894b082afa9266a94bca925cdd467af24fa9294972b569cf466848d454957d1a6494913ed7324c3294cd5b8589c6c32fcd12a2c9305de3b464d454738d292a26899a94d25370516e779a6284e32ed75214951b294aa2b54d93d364853b5512d5296b85d96a9b176ef25247b4cb716e779a775528d32dce366cb41436f5a476c0cbbaf8cf2a71f30f472eda65654738cbb77a9725))
(br 146
(k 7 13 0x2ce5b9af6111eef133b0ab7472cc6b96e69cfcad95fa3cacc3c7c4cd4e9597e5b8816b97659866992b72bd3534cd78fa7f532de678a4c54d933e5634d8711669b5e161a6aea9cbf35e665d95b2cc8596a599f35f52e8e22b2b9f8a4a7b0b2bcb996ad34d63eb914761e3ee3)
(br 149
(k 7 18 0x59d5d5b4e557c5bcb447cd13067a574d930ccf428618c3b7b5c5399e4d8a330e8eabe2cacd9d1f8a89f33d6a26d0b33d1f27a6796e859376f5298b5bdea26d5f14f8b5989fabea52d6c2b92cec3ade454b3b0e6bc2d6f2ceae34e6ba176f67d678fd4c48e8eb3aae51d57644abda5498a8f5454c118277a3e5bd67525eb7d48eda9eca4a88b33d4d15ba1653485ab3671a2bdade3e4b523a391f51ddee3)
(br 143
(k 8 16 0x10b5ed5122cef2bcbb29cb99a23267a5cc9c9f26cdb53da6869d9d4d4f68e325675acc3adab5d3468d753da4860ddc5794e619665fb5cb4d1ea31b0eaa6a7a2eb735295d4f56a34cb759c8d1de5b9675b565477a88d1465794e4bab6d32fab72ce2a27a57d355115f5b51e6ab917eac9a60a57a9a29eae67721e69a9c51afcb35b96d5449e9cb0b317732d2a4a7ad3bb9351170b0a740916d36b96d2d45b91668a7a4bb4c72c2c5cb366ccd45b9a651ab3732cecf532b2a9985a88c297f051625297e5cbd6da17e68d6d535466a30cd74e4b52fc52b46ba5f67b290b328d535451a77a16b98a128cb34d50b564efb384bb0cb91725e946af5b85fab2bfda573a3949534319675142f0ee3)
(k 7 15 0xb729c59a377359c87a8e94a7eb3d6cd738c3b4bb42d6f478bb42d723954735cf54fd0b59e523d54d8d91b48dc6ef2ee6ba8eb3a5a35d67b78ab96ea3acf5b2062bece60afcbcaceef10b2debe62cd3a0ae691b5cb3a8eb0acd722fd5717eabd9cd72cea63bca162cb335d473162937352ddf678d859bbd8b2849ad6cd759e5259d47296c597e59d5dc73d)))))
(br 172
(br 134
(k 7 17 0x47ca742c7697640aa22ed4a7187692b2b12534c852dd131f33cbb25661d73a3a964ac2ce35089111f40d23515eb0d231c6a89295096ecd053cae5212529ca5699252956e77a263e554a8d052916a3aaaa52cfcafd2e16494d32dc95c2c494a5506569b6792342c9b5dae48f8cf4a4d314a948a59fc2c52c7cbb5c9c6d1)
(br 155
(br 92
(k 7 11 0xbd1d4a52672910a5297b512c42f6a258dd45b8e25a8bb38cbab64b57794b56d2947da64accf51ebf5524417658e2cb3aef330ea6690a5a9669b26666adea2546be4ad5352d330bb26d5f3c99a5ad45a725)
(br 102
(k 5 8 0x136b1254a89825b9b3052d42c4cf5292a6c96b2d1a65b8b12dea2719362d485295b325)
(br 107
(k 6 12 0x4ad231254b5634727e58922b694a54cb756e2eed05fd464a5465ab6ccc7796634d5645c7c9694a5aca4294b15b92a2da4acad7ad927e82a5ab691faaa52c1)
(k 8 21 0x12b0715b57a5f9f227d83511625a9825fbbc559464f83993ea15d95127ced4a56a5f8932ac9f60b4c1cd77baabe95a96a4adc495752d5b2394b558982214b55089f554791dcb325411e5d1446d206ea2aa5aaaa4a4aa845d5eaaaa4ab128e8faaea8a564f9dab57785da84b11464b9da4fad4769629522d6e0dab69331b64aaaa5a2a96aa112baa9ca5a97eb10b727c817aa5a5896ac169b0c344b75889f55444ac5825f8a8dd5554a56a3b505176679da71a72a13e4d92541b49544ac4b561a6c67976948f2429753e5554a56a12a55aeccf0f25aac4f92a25bb6586a514733d2b4cd4b698589665f9c652d4c719571fa8ada38c778fe599c65fd449b82a9291))))
(br 146
(k 6 13 0x5254baface71cad53172669ae969612f6aa9a2a5aac8a96ebd912b92aae395d1c51cd3b39aead8a3b5d67546be71ccc3bcb92fce356c69d4e82a5c5c6b95e34d0b336a6546b6546671f28f0f)
(br 143
(k 8 22 0x554e72ce6b8bb2d47a8cd82a2b5116aaaa562ecabbdb4d0ba98c2c546bc14bdadf55ad82ed866baacb92bb535ad0babd0430269b6b155d59d2e55bc596ea9aba5cd6995a16506aa2ab4171d1d4d2aa8295ba3ca4b79a27a869d5572948b94a656b5915414bd986cbd56a617e5094a95986a9d56173f12b4a5866c9ae688b130d7259d575cc94d6d6e5f4b94a5a7390e335cfe56ca5414ab2ed6e2ec8f1a2ab1eaa696a52ae5a733)
(k 8 18 0x56d532b6b5c8c919a7294e53f43ca09a6b5a960efa0d1d4b55e46afa1e8194785855616ef9f8d352e6749073618624912d4bf2ccbd30e7f15555ae116b72f54e51cb335c1aeef3355f34e8e4fc7da8ac4619aeaac2cb0a72a4aa235cc39f93f51eab152ce6b96e7a94aed0be8ab65564cd4752d490aa5ad844cd7dc2a935d2a23a91258bd45756f2f6be9c9952f49f42c589868599f7d48e7e614bda8923a3c54af90b5867e182bae2e8eb7a97555c859e6676a2a85aa35725aaaabb47a99573bd474fcabafeadabab7acf7d28e739af2352c2de77b0ce754e8f55948c335e4b54bc5967572d296aab4759dc72b)))))
(br 122
(br 154
(k 6 11 0xc12a246ce5bcb0252e6ead9e4999765b5424ccaf66be48fab69993e33479305c627cc3234a55d99ea8ae4b6aa7390a9a6f6d508cd5ca6729)
(br 148
(k 7 13 0x1234dd6e54da62b659ae457ac5df3d615694548da929ca562c5494dd775b8a12e491a3695a3e9ba7ab17789baa6a126ea9aae5fae5a755059d1cefaaab60e7aaad34752e56a9a7e5553f54d5b62e3e316a4cad539ba67512aea995754d61257519b8b345d1b48e92103519995746c91a364997e6894a9bd56736d)
(br 156
(k 7 14 0x4dd6fa3abe312af9733738d7ba9dd452d33b3971adaa6ab93762ebf3d1779e93d4cd3f46ef2b4a0a3bd235deeb491c6ab8895a5571d66e95977a4e145c95b3bd375d95343e2a67a3e71d54919478dabe99a56a99db5d14935ce755e464f55f8d8a138e6646d6f38e5657d57524d73b66e55d338f98d456aa47d231da4697337556836d)
(br 164
(k 8 18 0x14b5f51735d1b54d2315b57d4b54e2f4103454ec1e2ebe304cd344af9aeb1a3ab651ccf56d7251d4b56d3d8daa651d4b56d5371877b136b51d4b57cd7b7cac54569c595f5bd513b4e333ece2be67d44e352d53aa8b13b5af372a28dcfc35d5b4dda62cf5351ea3330ed554e35bccf5466e91917a096f545552ccd7959374ac54d366997f6735e676d13d918bb3b477b8e2e45cd748e6e9f82e4bfb3db5515ed5b35e6777)
(br 159
(k 7 14 0x236a9cf51f5548daa68956c2fcbd2ed9547ccf4deaaa0aa29ebe48aaa244a4ab3a666794b9b95551d538f94155459dc656ad82994754eb75549429ab7614f571c0ae42e6a9d463eada56237475c56154ccf4deab69)
(br 153
(k 6 10 0x9b9538fb4cb3ab656e7a4f66e959af5f23ea396b57d472c25fdded257d6151d377c94723d372fd1f5cd448fa9657d4b57551586d2cc8af46cd3305415855d13e5ed45736d)
(br 155
(k 7 15 0x55d6b2be5aaeaaba8e469db4152c54553aa9e41426bcf6b62bf3da3aa65b6aea595355ed211a2d4bd52c8dc4dc495d055f54d6da895b295755c54b62d6b27d175b553aaa24495415a68e71a3e2c55f52d611636da88d32965faa7519ebe48fa961635577aa647d5333da654d5734258d56da51ebe5bd5761d752c68252d5b2d6c247c7199e5ddc5472575f54ea2b9)
(k 8 17 0x57ced1c60b1c59c6b7aa6b9aaaba38d7554ed34711ba3aa2a5aa691abe16f95aaa91a3eab12b30e96a8aab1b2a269d4d121674b0ef4595e60c5ca9a8f1b1de62ebe69c8ca38efb79672b2a6a3c7d721565d9c7170f25f99a699af2316f5c9c6a9a8f2b2ae54555a9a8f1f7ccf45acd1555127c966544aaabad35c82b9ae4b96ea89a6ab2de5fae45b936adc5eae0afb6aee5fadc5fb366bd445f94653b4c56cafb6c5ea624ae33e4b95a48bd4d6fa395bafa962bea3aa6aaa25993e4cf1624897a6099ae316f2bcbd53947718a3b35555899eb99595555e4741))))))))
(br 107
(k 8 19 0x47c51d2d55d0d1513060aaa8bf9ecde462a3292a7378f88fa4aa0d459757d7b99859926ef8bd6c81af68b28e1f264d7d4951d0d4f4434b5a89a737998d34a4ef4de2e9b0d35467a13faa94eaea529ca669ea8eadae6b714e9eb4e3e2ab3f77886a5a82d6d3f1b264973515a5610b12cd6126ea277d566f1b14754e7a9294796abe2a6a6d7d5752424ebe8dcf6670b21a2aca9af2a0a7276c36bea49410ab539da6ca1431a5486a5aa51b2b3a73551392ad55afaa315155aba7b299593d525554353314995a5b57506468d8998b9ada525d6a73d8b9295c57b4d45568294a7a5cd3d2fe6b5309c9f26c90355a0d6cad9265595b52cce3e54dad2ea4aa3c506eb812ae56ebea492d436a6a52a2a0a9260c1452973290b7ab6a9cacbf9490a6ca3f552528dcd66f6d)
(k 7 16 0x1393e5292fc8d95e58b8c4b4af8baa28dacc73c8c4e535b5a161c73522f3da985cce529ad8ab99c7c8a99e9490b545152a6529a6ae90b294f4bf4b6aeb78a4a54e52951554cb94a63e524b94e4d929315afcacc29a6588d35451b528a0b64c9304b0ca523828e3365299686d57d4b9acdca0a6ebca929caa2949730d))))))
(br 150
(br 142
(k 8 20 0xbf35c4cd3b57ea74f2173f169504b3bab06a5898b35655d5515654bab85b9ae59e5d755b53557e9e1368ae2c57e6676a168aa6aa8aab573174f2aa6bdbd5653c314b33b532812ac67b46c21f2bf2dc76912aadd4d93354b22a35e66a8d3e369fcacaf98aa9a161825b98aa09ccaf4eccd146669a2388a35ba6a62d3e5687b8cc5a0691a768d8d1146d94ed574fe564792b54d3b55d3f98bbc264b1c1a96ac868adab2a8cb1256cd52db25654b4fc316df2b678a3254c53046090abf2c495d2c9ab35c62b260b126ccac5f9b2ef4fdda4ac5b85896a5f97660a6e7ea9a575f296b0a565f97a68982d30b094f2b46d32a58a7d65826cb14b88d1cc983b49b2bcdb6673713252cef4798215fa79af335586cdd4c12fc594c560e56b153433ced95a9b5906ce2cb3316565dd2e6e2769bcad0b3bc8743dc719)
(br 107
(br 134
(k 6 12 0x28d3353a54b519260b14a3956aa96b0b18a94947304b585956bf156949162ac9f304b58584f87b5056327d468d96a9962966cd09b214b56294e369f216a62d1e1759)
(br 148
(k 5 13 0x28e7f3655b2d67b172cd514653542c2950b55e7a51a6aef)
(br 141
(k 6 12 0x11577a674f1b299cdc6ca673142c598a12971a2956a2a74f4dd474ac9ba8f176c869c5d5153e673d28e8c94f546565989b2acd38ba6eb11375ea069aa2e45c973b966bf1174d5b299a16cd)
(k 8 17 0x1572db5f61d4f0bf53c98d7e569accc61e570b40c136adcf533589b245c5c314ef4d9db3f11551e7654c9b18b3f34cf9465359986293645cf5254d4ef4662e162ac97e5a93f53584ef4d6164fcef91a3c4cc4d9cc6523d2a1371740d3b2db2b58a3240d3355c8b98ab6b035b22f6b4ec6c98ac0992266b0dad81296db2b9e8b32c49329cd94cc59a8c95a068b9de6097a314ef26d2a459cc6c94e58a3c589124a9424294af9ac8952f4b33e57e24c52b642dca5629b29518a8b3e458942b3668d91b2cd2fe6b370b16c96a2b29e96e5199ad917a5992ab127a439626996aa7958f91b457df2b734d5146535998ef25677e2e4616a5fd7d5717e6691747256aba8e9acce16ab))))
(br 102
(br 149
(br 157
(k 5 11 0x216a8d5ed255db264d855351c316aea3b8c51cb55899e719b22b6a8a8f693658b37)
(br 152
(k 6 12 0x1534351b15999a8e54e2ab2a7b5f2ea72987b29532062a3668f6d38c9999ea393f8ab4c2670d27452a051b4c9b2c51330c52961b69364e3a393357d613667f0b)
(k 8 19 0x6ca676f4dc5f8ab93eafc2d152c4d955aa69be2c5892e4a9465f95e52b8cc5d8458a2a4eabe718b58593751d57a8a84a8acc1fd3328cb53673aab9719e85aa2a811c4b8a64a1604b1396c2c509fadcc3284b528f51859c616e529865f9369962c344dd4617e4db16ae3146298652a845998ab10b2509c6c10e3cc982d1ac84ea2a62a64b114aa1346d22d652a84c11cac2abab13467228416539584a12953ab2c359251cab55c2cd51c5aa73d21a59b3c6894ab17c965344954d4a512a6894ab305922c835293240b15b36d2beb6aae718e5304b53e6a29a8cf38e1a51cb74fd574d56615d51cb33fd449b4d54214260d649b2b261a8e8da645093260a373912a5a9063e8f634859a2b6130cb5409323889f2cb658b4f)))
(br 146
(k 6 10 0x16a55cdcb326d0b0e59b885b95362ad6645dc6b12d271a16d126e558791f5ca9f96e42e1a8bb248b98a85aa2d9)
(br 158
(k 6 13 0x10b48c2c559364b59b97e57cc571c5c8d8a52bcb1304a12d62e9faa2b30d92c4b5af96e698e385b44a797e13a99304b13466e59c0c263532ad364ed515f84a9a68f2fe6e54d514ed3759a16f9)
(k 8 17 0x18b3f51d514e48da736d566b69b1335a55714773b6afc85a367393340cd39fa1ea39333150f8b90f45eae274a3a1e9fc2cb0a3715132c55f85292a9fb648dc54c559cc4aba96a394785a468d86497e62db62eac89f05d672ad9935f8ba669da366ca6cc542e62e32a67198a9fa061c72326c5dcbf3b89b5b9c6a3ccd1b86d3c4d4b58b8b734c9f3e551182509024aa067c9a24fa766643cd32a613e9b2dc6baf9a6616db332db2923699aaf512d5622dcb322d3f6787f54d1709b99cfd51276a7aaf356c855d26b315759a7c9b4c445d3f5b840a6d4a4796a40d1b4ed7e9909972902264b2b108b30ca33b9294e536a10b58b946d962862aa2e522d17344a8aa6a7a97354edc737))))
(br 87
(k 8 19 0x4c54f1de9ea8f3b1766cac25ba5223d56aba1a43662262d94355771c8c274ab23d4725d362f5034d54e948a5d3cc38688f274ab4d52929e9fc357e3948cbe45fc353571ccc314b3ab8e32ccc5a3a7e868a726d5939cb74cc5f895aa942629669d1555e90e679625096613eb1294d96297e60b8c2c4e3aa942ab266564a3678a32fdc62858a60c369e171ab8ef6255fa7b0ea5a8f531b2ab18a284994ccc967c345b8c1628b18cb8e622dea9d5c18a5f9ccb328eaee30a9d6ca5545c6b7a7f8718a71d1e772b09b3bcc5364b128e99afc6ca1b4b1532c5b299cf69e17eef29ea3cf6763653317ea5d7e631b13d779625fa662ccc5436568d8c52dcd917e9ebbc58939628c56ccae6317)
(br 157
(br 82
(k 7 19 0x4a4e33654b55c266b23bd35baa3681cdc769c6a394785cc46c8d92d5de599622d4d96895338d377c93746e073d15f51e16819a69bc94556162d24c9924a98651cde8e7699e2a7556c8d916c5ba8dc638e7a54ce351e623b50b204e35087699e53cdd5338d672b09aa569f9c695204876c94258b14a9a36344f9315039e9c6a390b92a6b33)
(k 8 15 0x61d6d5753c59a0661afcb1207591ca2cd57a989b8d89b71a8f310c94a92946d7e254bf61bbc2c4a351cd32fd3725157ada16a88d96dc4ed5ca7b79a730d57a9b0e29ec3a38b351dc72b162a9aae38d86988a327c819da6c9035197ec3256b12b7534c6ea30d0328e4f9b22758a7699e51d5b38d872b2a271d4eb33710b27d5d54da2132ab9935523cb37784fcdd47818509cc9d326562c4bf2cdf23e4b326f032dc5998a5abbc55d8a4baaa509672b6195f53d5751e633d16a6c946aba674b17eab9534f48f4a51b4d8b7324bf2c2a9a52c3779c614650a9e62a6ca794f61d855338e5687))
(br 82
(k 8 18 0x4cd632b25094b40c72d66a25b9a64fc9d40cb12fd8a9acdc4f55da896e9f98a9ad3c62aae4f61e81a7e85bbc7797a81a2e999a685c94b69475ace755ea29a9de1338b1de62e1755ac858933594d5661624a957595b542564a12c58b2b1595f92a50c3421df2b48d25f840afcbd2ccc333ced4c84964887afca34cc204c33e4d342d7e6790e9913342d7ed10991650b5f946c90b234df264ac53a136bf33c32a7a86af4274bb7c9333b48b27d624cadc5da8e9fa1f0b0a3719764c90f859da9ebbcf2176679a6afd6469a36b12be51b2464d2c566beb4ada64a962c5a7337291719f2b192559769b0ab4dd465890eb716e46d374ddb42dcab25c9f5e99259976ef296ae93e99a569fc2db221a9927c8110e4ad3f45d2a4fb64a12c58b31)
(br 67
(k 7 15 0x38cef56d3f09da98f955a7e86cac86c0d0b3650f22e3e4d943e9f1b051a7aef22d35a38ab2eca3a6b5b2fd4b8b871ab6a5c5d35ab8ef45e06216ef9f898d1e1e2ed3f4369e52cbf2629ed3e362b6a5a9b1728c316a655a1a71d1ce728e73cfc739425853f62d5c5f90645956a5946ab9cf4f14f4fed238eae51cc656c3)
(br 167
(k 8 15 0x629b26095640d2b4fd63750cf9597640d2b2ad5399a1f5919e5d9ce64a8c95a7e51aaea3976879034fd5399afc8dcf40a1adb14ab1833d3b5479b9a726cb327ce333cb794bad9c6b71c651ab64d56b5b6df5726e5597e41d1ca3ab6ab99ee7958bb2f54b3652b18351e5686a5319206a5a576d2567ca1a9ed4535998a99c62dce755ce34de2d3526a4d96e73aec98a065fdae1e2dc5e967375441dcb35bafd4b4f636c3)
(br 152
(br 165
(k 5 10 0x10b4cc586666c9df371b33f153314ab5556d39e569ba7357)
(k 8 19 0x344d91b2c326438c6d4db04bd10b95a1e43dde3be6e2745d9cd0d192689394dd15609b3751924caad3695095add9e5d9a6628e36486ccdcef28ec3cad86a30adc5c9faaf3342d0f46d365393f16133d5bababe2ac9da3a7e9b191365371b958c528ead976316ae51e6687a168da6dc6464aa8751e55f4e5ca9298a9b18a254d136536ab86ca6cbd9fdd66eb111542d321e49d589921dab72ac95a06859de2c255a550dbab24d111b40d37c996e92ac454c7b554c219c7d2158a8a9da699622c4f23a8ab2c4d13f946991333be8f0f14687a6e9f932f94dafc4acf956d0b58d334da468195f33e5b977174fc6498a5d9a29fd5c7cccc95a7ed925699b0ea634487b6462b249faae77a1ec32f6c21df5742d0f51c55d538b8d13e6669b71854cb724d5d43d3338d5b4dc5e373d))
(k 8 18 0xaba6662adb3746418a7699e5ddcd619ba4a4de328590b779c74b1c6a99511a65be04a9aaaaba976d9b89496a9ba97173e50324ab331632b10a993eada33339ba9677ae6a31f22a73781a7e77cf45445a89b4c942c59b8bb13250976c538cd90e3c59769fab73d8b826f1645d77375ae1e1b25e8c5698b8b0650e7579a8903b6cde66858b5394584abab8d98b9cea396d3966e71e2c3bd0b3cad6585379fa846996e718ed38dde85a7f5516e5aaa29facc0e69926ca12166e4e873408b171b165621699a74bd2a262a16d91ca2749769aa25991e859172d4a338cbd62ac49ba2ea3a1687a66a19284cccf5353a769764acb3589833717a60962e35852917a9596271b16321469f8bd50b15292ece30bf38d63a38bf9fc2e1b59))))))))))
(br 138
(br 148
(br 130
(k 4 8 0x43cbb1634d69e9d8e538e666bcc51b)
(br 119
(k 6 13 0x169225494d5391a64ba9251f0655d3152547ac95717347519312e57f2b2b26baaf3f1319fc2c29ea8d9cbf9ca6a9fa931b135136bf28e9e166589469a97f4f6194f51e630f0a32fd9fa79ea67daf23)
(br 154
(k 6 15 0x2d2c897e599af3957553191abcec8ba8f310598ab325aecd2debd96a51d9d5d4c4bf186e795a7e99d3d4928e9d97f0f)
(k 8 19 0x9b35e627aa177d48ca3a7ea49a62637d28e559a769556b25a7066b93b29eaa9b2b92bcf50ab4395e6cb5ece13f586aea88ff7d48ca8a8f695259a66cd32acd729f23518a8956d72dd235eca4e1c2d359b68af27722b0abaa4a62aad5c9898257b9ca7a62999579d9a6a8d9c29e9d9eb67544b398a39e626bd64b0ae391be86b35d5d91cfd3f2b2fc27ec359ca74eccd588c530cb2949306b2cd19a60aaf3b958959c6a7b349591e99a46b17a8b73145f92e5b9474fda64ad53554714fd8ab121e9fa66c198b94a88c32e4d73156214246da59a1af9b25d462bcd73357e8d817e6694667add512bcabb16577d9f8959eb471caaea366cd3c7acfe46062ac5cb3187acc878ac99b2b19a4191e5d9ae5fbd434cd72fed2aacc68e2bb59314d33d443cc36da48b3ade72987592da72aab5754e72125bed6e7f17))))
(br 154
(br 149
(k 7 15 0x17e9d2e56f2faafb8ce74f4b4d1cb4d4cb995e8fad2afd24ababea3ad25955d5f569a995754e93311728d91b2d57d57e7a9ca92a8b5c54cb0b0eb3b53515c85ad4ed257d1f39d57a48c3d4db31d1874c6aeafa8e17f5f30e5fa3eafdf57259d8755ea62d7575a4b4aae6cd7dc73b06ba62cd2fd675c8a9e7cc3575316484f99e71932cde7cef30d539c8a35f5612fce3272a4d4ebe524c9365cf4f)
(br 152
(k 7 17 0x2fc2f74f1b2b39cf5b8f8d9858ae9b2b1cfe2eb4abe53e1e2e56957e777d55c9faf6ababeb494f4f61e59cbf8bd84b59763377356d6b2ecbf8b83ea2eb9ac7578fa169db8cabad2aea7a5ed572e57e81a17532762f56154cb9b39c656d3b52553584e36693b4fd7e5067b1b)
(k 8 16 0x1565fab73951caba8eadabf3d2ea828e36697238c55cc9619725ec7e7a53d8cafae687a8e56c5a4c92e573b3d4d478fcec5c97e236d92be9fa2eb99eb5c59ebe57d1b6baae0bf5bb2eb3d4c5cd5e3f1d2c61c65cd8e3e6b9532e4afcf4e39d91f46e3b490b39af7d57ce799a8e54c5dae5678786c97a59aac4593a5ad5729ce72dd565edbc39ef25d682a4d4c5997643ae63e5055d5f4d72aeb3a8e6ba825fae6162ae61ccc8b43cb317b21eae5d96f1f71d3ca39668d8a738cb343ec646e3a8bd8446d3f6b97e4fd4943c2eea671c7e3a0d985cfd5f09b28451ae4d985ad65dc3e9eef)))
(br 157
(br 113
(k 6 12 0xa354d0b53c85a9c98b9446d0b5ed9c51ace5b967246b75ec7c25c5fade3e91acc5bdb75b90b1ca60ded6fb38bf364a8b370f2b0c0d45315753d2629ed7d6b18662a175595a664ae4757)
(br 141
(k 6 12 0xb3d7d5553d512f616eb3366da50549629a654cb716abda8c7cb395e5b92e7a9a635cb729d7e2dc9b2fd6626cbf26653d3dcb310bfa7ada69c0ca39b259d473656653e073d)
(k 8 18 0xbd14781cf4f547c495392a2a3aba92a82aac7dca9ea624953929f31818244b5254bf5898629d3eaad64abadf3927292aba98aab692dec99588d2dc87a6d669d2ba26cd7bd8409aec394eaedf55f48eae30cd73352226d6f6c94634d63544a4ccd2351c25c81a8aba9e8cf29d4faaa92a3cac33ebe26e9e53c94a7aaea3cc60630c69a5c8fa56af2dc0da99a1eb13658a5baa285a9c34d2e429325794ebf23e5f94e85a7a9594781a8d7a4fc25d239ea624dc0d492daafb5653cd7859366794e29d67b7cad3e17b2449d5894666cad3d17b91e2ca4c3c46a7b1f59ae499a4a9893d133526beb6a16a71cab761e9e17aa4a075fb3a7e598b73356717e4b94eb396ebd1675bace3e4f55f16fafae7a702e54f395a6be69a16b7d9c59ebf8795857d4e85caeaf53)))
(br 153
(br 149
(k 8 19 0x6199b17a5592a4e9c73dafa3f59594172cd35edaafa7b575742b2aee5e2eab9eab6a164955d2844e73eaea7b31afd4caf956334b927cac9622e59b9b1728e8b966d7cab5b84c6b2b3d7cab538bd2e45babf675f853ae4ab3051b6b96d4757558565576af4f17217255ac2b72c36755cd7ac9923144d95eabcc44c4bd5ca36b2aaf1d3d428d7264b5ebf3f2be46c4fe7d8b53d9a2dd5e8e88d7a986e751cababead9c68d9313d56d42d5fa98334b157d6f972a6b8abf6755c55986e735d1ba7a8f690d342d4754e627ab0660edb49)
(k 8 18 0x16eab9a6336ab91e55df69e9b1b24797253d56d71ae54cd73f82c55f3127f1d30c35ae55751c5ca9c9fb5d8a1568dae44f9124aa3eaf0af5593ed75b939524c32dcb9474bf156d7698a7ae51d30cd785af42f6922bf5314f4febea0c6cafad3612ae19d366296ee334e6214757cab4dd3c55a9c3c95664912bf38e4a4748e99ac519a57a3ab734e3ee50bb2e66215673a3731b38be8c92e56157e8257d5da9adaaba6c619722e45fa1f595b44ad7d373dad9414e54705cd6efa2acd3a0abf3d6b8cd2fc4d91a4a9596199b3d7195b35ce34f69235c1e45fa653731525ea2dcc51ae66b4e3f17066d9d7ead89b57e9e29c55d3f4dafc4da8e3daf74f2ac39d69a78b491f4f25d3f504e75fc2e622e442d733d6b8858c34dd3d5b2bd3f29e9fd7c57d23a7a7e57b5e4b03))
(br 149
(br 159
(k 8 18 0x11d51cbfad659c4fb5d4742ebf5917552581574bfafcc54f061d65124c5594c8cd1374f4c6720bd5fd6e6baae3325eec595206ceaed6459eb259d87aaaa31d2ceb2abb4f17521767acae6b599733d0bafaca33ebb315c9937d0c559ccd0daaeae491556b228c9151d57988c396e5f90b73df523a7a749c9aea48c559cd71af5f1326cb075548eb2524d92fa91d645cd55678e9672aa62b5d8736523a7dbc5c9b25253116f51ebeb2afad730d55ac8cf5256f5456b48e9f610e72c4c3c097b2455f2bed998951554d98e97d33e9f1b)
(br 158
(k 8 21 0x1738fa635357549584173b7d658b5d4f54c6a6a4ababdc5cb585c9937d8bd6c2f6b9d655b574d98bd9ca8adeb09513bd0b31531a998bb585c99a579af5912af5476fb5713a8d957beb9cb7a3e5f6af91153ba96735edf471dea9a72b5aa2b88589cf17574c95c5533654755e625bd572563a0ab364e361a3a6b9736facd54b786c98aa4aaa5e8b3314bd27d55c4a16b9ac9892c4e754dea2cc62aaab3ae4b3aab5338e3a5d4a9d7471ac2a3deca9d5e6242c5ac7431ad76d4c4baaa2cc9a6ab6bd7c365624f95f51dea2c59a56469aadae8e9cf23)
(br 164
(k 7 18 0x5451b5ed5f2dcb933d6269957669478b236d706bd5569a3aa635d231c691adecd586aeafdb428eeaae9c6ab8a9dd4a3b34bfb489ce0d53af95373d3c58aa64896e5a583af95154e3e2df9160e9e73aaf1d28eababe57d7253d5f8d9c6a9cc45c85c982c6d1d6b53ce745eea15773ab82e4f3575aec255cc5117c6abab6ad75f47ede57dc655ea61566b97271dbeab59)
(br 163
(k 7 14 0x1235ad72cd5a439ed34f2d2f51a3b99ce157c2b2b8b39c9d5bebea9ad3591725b4d90d9275625197eb92db69a78b4972b17a981634d91b2bda2f755a6b355172335b22f66caac66a74b9abeaaae553ac8b97ac94ac8d9ba9995c8b9dd6c2b4aa731)
(k 8 19 0x19959472ae2b5acaa9b24afaa6d92be0bd5b9af7d2f75fbad64539673384eabe58aa6b759cd7ac8b15fda4b49b2e72d6acd5c2c4c339d651af5f989ea2aab922ce334cb71de6b8efb5dbd175f42e4ab38e2f6709134c3696b995c9c75f39eb205fb949f5c53a719652755f5c9cecd3d45c8c557dc64e9ca73d6457dc731ab8d33bc2fb9faf9deabcc45f6aeb79a759a98c31367796eab14e62ace2df7d556b39b60cbf16d4c6fb712fb872b261cb3b06acadf2e77d4ccd9672e5555d55b60ea66bd7c98aa6e7a7ce5252e6afaaa5e8abb35675d583b68e70e7bedc4cd9cf5fa796f53d6757eb351)))))
(br 133
(k 7 16 0x52636acd3c584e32eab91de5fabeaec6c5caf69e169a7abf1ba493d336a73115352662afabab7d0557103555655c975b090325692b4aa65856954d7b473945f8b09369ebbc5595b54f0e73d3c51af656cc35eafe633f17a9e9515855357498a7aa9bbccda38cd59dcb25)
(br 146
(k 7 15 0x39440d5d546b2b198b1a68face30cd977aa35958d03a0d4c669ea2ad516b9de3d5633bcd7afc8c81aa6779493be462f63e48e834f2a65ea2e778ef0acb0cd9779ae5d97f171dea89cb1f56e83470efa7a068b96953d03576a622eb92fd6154e8f3117e2dd666b9b256cada62a8d4e3e2ad4f81a473f)
(br 145
(k 8 19 0x30b599cd6ce51631de59ce5ea6ba368ed555d544e317b65cb331682aaa3a6ba06aeaa35757d611728d9c6ab91f55e834911f2fd72669397aaaa3d4d9336c2b7a374716f8ba063bce3aea92141b1ab6a3bbcad8afafc5cada3671d25ea2d6bda8e8fa2eb91de8b9664faaca3aa2b1c6dae1495d6be8d96fadc5c6b97e73c0d9a21e59bbce747c77a075f8ecf45d551778bf81a9257c73c0c71a37490b75de36ada8e6bbbe7b4f13d6b82c258b5d568dcf48dd25de2bc6b2ecd716e779a6ab8f88d97e55bbe9f3f)
(br 135
(k 6 13 0x9b5caa6ef1dea7c7cbd9765ec779665caee3f3d2935b51d1713d7196eb085deb6ef2d6add7c719865e97e59abf7b16b29cc37797a439cebb2de9e56d4f3963e1369ea9eb097e5eae68f31)
(br 129
(k 6 13 0x4f4a9dad9b0ab24cbfa796739d5b4fcb5ae2a9986a0b1e67d3e7b1b51ca98ef314cfa791b5ac5597e518d9adaaea9bbccf34e7ea3cc455d474fcaba8ea997ec534e6317)
(br 139
(k 8 15 0x3d56d55455af669dcc66dacd7036722b4c6eb62baadaab5933567a98e32e5612baafacf53ab8bbd6d6b59ca9acf5d2e77557c57d6ba9ae65ccaf5b561add5e7a2cf6957d1f23e59cbb57ed3532e65c8bf71aa757a4959524c93645a563acb3eb39b29ed4c55cd92f553b1ae4b5acb61a3cc44897e28e5c9769bbd97bafaae6c97b365572fd6e69963314d38fcfc1c7732fc17355ac9715e55f55e7a334bf4f5c63155f34ee62dcbfb3d4cb9d1cd72ae5dcfe6219a7798a5bd5c2e6e6b4d1e3f39)
(br 159
(k 7 16 0x3d531334c92bcb98d6ad9765fae42b298df5de69aac5ac7ad6d73779cb6f0a65997630ca39ce43d8ccd5594739ccdad8b7a7d4c5453957deaa48bd96ab716b5126c6bbbe9e2a2a98d9aacf63a2e499324a7aa69eac2b3ab65f93626d774999f7b57c629ceafa445e93d54ddeafb66631b)
(k 8 17 0x72d9c59ea67ad542a6b399a48b96624744d9ae43d9cb4adaaaac2b2ac45daaa1775398972b2afddf4f2cea9d74778b4cc505afaa654d6d5accd594b3d7d05a7d2453d5377d445f8a4d3d5398abb412ae5a55759d55576a617f5356e922f4c515362b969e2cccd236ad8e3abb95592b2b391b5545beb2479728dd04b7aaf73adbbe731f14e5b82ab1d5cedf1b4c5de163559738dbbece738aaa83512dc35d565b8b95057eef39e9e16f1f236539ae5bd3ce75997353d4139eb60b95ed4c38ed6b194141573a9bbd49ab93eafcf40b9b9ad2ef39458ea658d735e9df3d8f85ed4cef3966347)))))))))))))
(br 135
(br 102
(br 143
(k 6 12 0x46c6b16f3b252a6ada9b92951d354de36359374a5539d93b85b945196a5889aaa71b5b972f906b5b93a4783fadca52d49d23ca16990b519c6d10d61234756d5316f4f8da3a2dab731676b3)
(br 133
(k 5 10 0x8d89d46cb95fcc446c5c98abf98d6c4f5a32929e5fc94e513e60a4a55cc1689cae3)
(br 146
(k 6 10 0x2e459a2e7297ec51372fd4f38e973515b53d665fadc57eb671a2e1fd5ba38c5345359b8c54d5472fc974dcb799a6c56c939b97ed3)
(k 8 17 0x9ed2c9b51c4f696afc6d534a5234ec9ca52a9a36b1a765244f636a3cc4a68b79eccc46d479893eacade94aa73909cddd5751e62a9ced375b0819a25992a9acf53a2533162afc5892662982918d15265256d3351c9493a5cadc2e5375f3142de529d972a3cd66231459cf6374f15753ca6a0b474d8b9364996292354c59ab68dc5cd19e91b22e5aca3a3a968dcc66ae3059cf53a4f53358828e7926537314e44faa651a9f35718a493271cc4b967bd413ab1accb98b8f92e6366c99e45d4994847c6d2954c98a52e540c7297546c5f936509734d396dab1c5d8a55d29166e513e99a7af9344adac6a5c5d535b867a8eab89f3051751ed6a9a069b56d3b2ce8bc6da655cb7d3d4d54c4ddac2cccf27cb7b18e36187b27503a7d2ca9a8f3b1b25b99e51d4d59c6e6b37))))
(br 157
(br 155
(k 7 17 0x30ab89a27ccf4819f34d5249ea92c53d4e517e5d67b3527aaaab6a4ab25d43e58b526ee3e6e6b1cf505566a25454956d5928cbfb7859b94c11eb75566d31f27a4f4bf52cb17795141692274d9304599deb59a8b1729f31b2a2ab94982ada4154b9a9815267b2929694a0a9a91f4a5ca52cf9564b16ccc4a989a9f2a9cf54b6c982a49cb1d)
(br 171
(k 5 10 0x77ab31927aaed3d5556d232bab0cc4829665ca96ac9355655d98a329eca553)
(br 195
(k 6 12 0x34498a3a5757d8fa6a3e5035fae48f9865b966a38aec7cb358a0a1674729d0b5fc6c7a97ead8a723cbf8fdbca4aa230dca30cb927e6a8cca553)
(br 163
(k 6 9 0x1335743655191a6a98d845663e9e96d4f69e4e6b7290ef46523a78f94e55139519b9dbc8ca7a344f52c4bf414aecf63f1b)
(br 187
(k 7 19 0x8727a9b04e92a52a2c9b1ccbd5b894dbc7b4f9a63b96d2f494a7a775d93d4a526126b74bbbc98931465de9cade478e594aa75b0b75aa72988d13e53a609caa98ef39652bf2a68d8d95c89eaec872da5eadc977791934da254cb946df254d1b4a5cb1f19ead8638fa525fc459471f56ccf24d6e27a5fc7d5b24d2eb3)
(k 8 16 0x13123a5c8e53bc7ca9d6c8da520f24fcf4b15c986ef1dea9ab69b1724ea3e14f4f47cc38daa694acc1299e9ca7aa9d160f95c93aaea52a74f93181aa64c519479314644653153ac52923298d64989770512935929aa8bb30d2924d8a5752947a633d7796f42cbd24c858a897b1b9ea5252d598c93939662a75f96d2c4bd24cbf2a2aaab26b1735aebaaa82e6e6b5b168ba7ab2146acad4d339551306a6a78f851c7c931614749316e46c6e7a18b3d989598ca5254e3ea7598a15550b2f53124cb31265f966a74cd2fa7))))))
(br 142
(br 114
(k 6 11 0xa533ca7a8cbf1c74b46ca8a9aac961a7aa671a3e8dccca59365ad1b0a362d2dc652d9e59d4b99a3f3708dccd1fa7871d3d1f4dd59a4aae464b72969731)
(br 96
(k 6 10 0x2dc9ba78bb26d662ccbb8f8d15fae44d49b48d665e9a2e313559a662ccc35e94968c6c5a555565535995359d49688d92e5495a66b37)
(k 8 18 0x159534344bd55ef2c4a322cc915ccf477aa7370b924d619ea369b99e8fcd4779755ad3352e6e524ef3463617aef345c63bcb74dcd3a991f55e6a2cea5d255340d3562869e95595d46897a525ea529e5355c83aae4bd4d4da26a77a3cb31dea4a6ab91de7caa73761cc519e62a6b1b34d1f5ace47ca145e94a9a9a662da47a9615295362a362ccbd5a8629365d94aba96ab927b1b38d539c8bd2d64a47d6723ef92c3039996154d1b2ea2cd6ab938e6b5129e77a3e998bd9365dcf4a7a47394d48fa6aa6ccc2ecb7a7966315554c4b39ad2d7226767139544bb4f69e8fbbca5cd5c6176a7a973d1766198a5ba3f331df39a98b39662c57a68cf458a7aa5a6b318d8ef54c5da373d0b930e6a62aa74b0b92ecbd2d51b779f2a9ac66ed9)))
(br 152
(br 156
(k 7 16 0x13345d2352c14ec12fca32ec9f314c377848986ef464a4b14d93057a5949eb14a55562e0ea52a6d4b2f4c168b8c1765fbbcd1314bd2ceb6535555ae9e59cb2d75553d6be524c33e6971b14f5cd0356eea56cc1b3ab2a5965535ea5ad030c5b3d6d4baa94d554bd176ef2dc998f34982cdca697a274d9528265a25e986ef5750345d49aa8bd2c58ab9)
(br 108
(k 7 13 0x5c477a2e952f430cb752e36b0a6ef90bbc6d4b77961819617ca2f3d17b59da24a969b88b95e9862f537819f3551a25ea2f251364aac2595292ca77a1759176872569eaa97b4cc9b56cbb2567a16ea5232b930c95a5d7446d2a47cbb46e7a2945b92eb930e9735)
(br 174
(k 7 13 0x5897f3333d4b1924d9866889b58a32e326658d841fcd358ca45dd65adaae9aabe0b98da2e4fd6d2357cafa0685cce9a30cbf2ec53a6c4a6aecddec4894f0b1773557c5fade9e2b7295a55faa8b333c9f59c8713e3da5c9a9deafd5c8597ea714e4fade969d)
(k 8 19 0x264c95a414e4bacca1324bb26cc37793d2665db0e2e4650b29d7a68a6ae313359e9a3160aaaa6aa596b2ed054cd4b27d873729a9aaaa52ed31b1694da932904fa534b9a9369ea2eac97eb90bf28e8ea7986998ac9268bac451d4f4cd5558b0c45d3358b0536534589825fd255562a32304bf9a8596c6aba3f8b1628ca0ab3ab36b29ea6ad7330c9535deb68b169a3262d6e6e166539464f98662a6a8cb8e9651d6529aa5ccca5a3240b16c20c5284c9ba95fb3d956d11f4dd625facf4d0c3a696730ecb4f29262d553552e362c4c127c609923151b53533525629b1494cd6264a9652e5))))
(br 122
(k 8 18 0x171396a25ea9b192a2729518dd24544e55899ef93455314b5b69a296c1a4c5c464d3394c1a484fa44c14dd5926ef9394a154ea2a6ccc54cb3be4e5a8a9a688a68c354ea2ef3e4e53466f1f0ef2e6a22a271d65197285e97e61b94afb46672548cbcb122b6ef53cb72ce925c899525592e4698cf2ecd391a668fa369dae8b95770247c62636718b734d7381608ef2f5335749b98299d24f9a8cf4304bf7787b2355330d7a7c853cf4bb68851a7a43986ef0bf8d8b74f66ef92b68dad6a7b463e2f4f954d5f27e6656ca3bbc5cc7c8dd24e39182e57e4f89925586264c327d82ef06db68b9aeaf633392927c9720c4735949f53c4fd44a8da53a4643aae49b93a4fda55160867a9e99aa34b28c99a9e71afdca52d3347d555254f54e7335)
(br 172
(k 8 17 0x8fb0d6352d5b1caadd244492a59a321b271c952954c94c5d361c6ef24ab8d456d466965451f4a49546549365175d82fc8f72942b6ca51f366d62dad924aa69327cd4573371514669e2067ca2e9b2fe6e71813b258196b51534f945ca7a925bd7442cb72f64aa6a2ed9305728fccc2d5555c877ae5b251d6347c4eabeb3ac669ccd2942eba3164ccdd3347cf9a8cf43e56e5aa92699df231de5562e8f85dab73d2d4779a68b97aafa47555d4aac7d7339)
(k 8 21 0x1374d45193d1f51f4d5296898a9d16f9a8a52f452a7c2ecc54f9767a18a8f9773d16e53a965da3f354385ec955558b648f94a40d8a2f51f40eaa52d539ace43454a6281cd33478fad13153720cef2cc9b28d3e4cad4344f94e84dbbcbd40e724e4995aafc2469f22c4dade7a4a51b48d1f4389b40d7ec1166778396925d9f2b3d953d534a3a7a394f9a7c6d532a29ea36b5c7e6e52c4e98a6c9774f20a85a7a3d85ca1cbf51d5366ce71ecb72ee9e59c7c47ccf5993659dc71b9a8c54d51b47e7228c8fa9eb329e7197e28cb12ccbf8f858a97639bb944e53a2c5052cd822cdcaef9491f1478c9c69b96e73a3f4f998b3cd53726e99d8ca7abab4a6628f4f545699aa74137637793e5997ab516e4d5661674f818b125d7ad90872fd222974f58b964a4a51b135525554a697374ce2ec3)))))))
(br 159
(br 133
(br 152
(k 7 16 0x5b8ae43a8cb2a6b6929f330875f9769113d345de21d3d2c495316562e57e26b692453627aafcac4aafe66c11728d8c12e61aaea7a588608bf48df4aea9f4157ca115995a3ea997f69b2886aa7690da48947754a85fa3e95abf5d2d2afd953d474b15d54a2532b2fd1f6285fda66acd5541064b926b72acbb7792954ca557c52c74c52cf35283554d85755355ab273d3c5db463e2bb614a656d9)
(br 149
(k 8 17 0x26d755a98a5fc34b130ab0d34d9141869b294d753d15186982a4aeab0834d8acd5d551be951306be6cae4274c5be9722b77d94ac23345054db3ad4e52455151e1a5467ac35546096ac3acaae965646524a561a6a826c88708326d49438ceab2fd861cec13345f54186d44d95c8bf2e55daad3ca797d0b5b4abe489a30daca9a0c1b4a82afc357d2c6a29eaaaa48cd27ab529457e1b515255531572156afdbdb31d15131559536c2a4972b7a3a55d7d526533b)
(k 8 21 0xa8d3e1b1d2365caa2b0a96a7a6aa3aaf3b5655b2de51aa61dd632a27795156e1a3bd644aab24e962ab9464788755d3c46d6a4e956bf6185ea9e0938697a912c57e68ad4e517e58aa6acb0430d56a9b663a344e725c1634eeead125cbdaaa9e41ab69ab6551304adaaa5a982bf5c8509825a9626ce14ab0835b8b917cd9519861268355d3c24d6e439462c66b55b44254d15a972558ab4354156d46bf66c7c0e5a79a2cd2e63eb08b4d3d36a582e61b4f56d7ea49592e5de575515849b5654b525579dca412acd574c18f8b9544cd3063a94cf4334b3976bf4f4e7a7a7733)))
(br 139
(k 8 18 0xa4a3f6b495555ec9b9671b11b435733152947dca9c8b73154726e6bccc9baaebdc7eea2751f2c55f2f6abb14ad9ae9ba3e62ccd9a4d4b99a2cd2c5b218a5ea6a6cd6cadaa6aeac26caaf732b75f272aeaaf559ecc46baaa56c9b2ec8f9777b5b899a7aaad6c9ecdc26d6276b5ebe2ec9bae5299abd48fab61b2769621359bb0cb35d9379b21d7b5ac36662a4962aad6cf5ba8adac7062e6d7156b5c7c26d8a699b29acdc8faae99af64cd413666aa4894a6d8b5b66d8c4cd6e1b261cdd1f5d84f5a6335392f4e5629b33747ed632ed71a66c98b1fbd93d5547296a9ba529ea666cadc86d7c669ca6cb16b7591eaac8d93b55b0cd3658a5ccd19a9a7633d66f4b)
(br 149
(br 157
(k 6 12 0x5a93b1f57cb4aaf5b1554ed449295d494c54edbc6c83bdb272c954d5768ead9da5d6a36129259ebb29)
(br 167
(k 8 18 0x26f835bd5756cb48b121a7a8815a571aaa755d46ea239c4eadef71f11f58b121eb6955ea24954dbdca4bda6eab8b55bbb4aea3eaa8a346841aab835bd5b1471f5bb64cb8d739d67a8a6f3310d555ceab90e51a6e12a831626692ab328d375bb3c4f95e2dc27c9115b35062dccf27d0e618af30cd96b85b245332d57e2048db34bf2c5662e46b9728ee24cd2533130c3bb654621ce748c4dd466ce0c51a6ecf1076f45b14d393a518abb14bf28c87ad8cd93a55adcbed9cd72fc546b2bab07379982e5295ba0c8739c949473767a6c1b2b726cd7b78d9c1aae3b4d9316b6ef)
(br 152
(k 7 14 0x2dd574ea8f3d19a7a9ca34c9e97e72add3b3319a609ca18657adcd34ec7c276ca7a9cb2921a9ea365ca9217ea5a8f0d609925550d9c89b4cc64a730d585ca94b143d5a65998a5b89b4f6be142649870d46d29728aca7a94b4c9ed7eba13b7d46d0d9cb3c565295255fae9ae18b7d46d0d9cbb43bd47ba98a57d7b2ad5db095f8da52d9)
(br 142
(k 7 13 0x86ad48d304e52925bc5ac6ea2237671f55199a3e544f5295555cac4a8a7a998a8a658916a48d661a394a4966c14f4394a52f4c3ac947339b8872665196657b3451936b530572c5132688cd1a6b55ca369bb3c2e4b3293515a8bf2c5592cd4960bb44d8b72346bbbc51b14504ef5bd51494d662a6d555c873a6caab5e361332ad6e2e4b3304b533d375f15f2f4816b8c14db145192e4dbbe6ed9)
(br 172
(br 107
(k 6 12 0x1513045a99a5c9559bac260ac42d56329252b08b51b45292a57936cd4e61a1865297a4f99b374a67a5a6aac5055d45292cd6a57d4155672ed1722ad75b093d2bf559ba52d9)
(k 8 19 0x18a7790e33d37392eab28b1c28f99ed44629664db04678a558d7462b644dc9f5a94a59d4d435ca2d50d3956e5955d4f50d4d8e56145a94a72c353da891f4a53d395de052a46721aca32fcb326d6b0d26ea5d3458b95615249b9379ccf58a1de62ce5473948fb04a6a8f69aa8aaadc9ed444a67ac56cb0c9e8c5beac25753d949563161a5d4852d555314c136572af15e5cabe5996e2e53634c3b95e59adc9b57d334f53a29aaf96a52a6ca11f4b947cb35897b57d5147db210e5ba8e5f9462d4a32fd865993657c349b947b0d34d913761cf58acd1334e9da5889eaaa9dbe91f5554713a40aa367b7853481729dab734d513be5233476b4d511375f3be6ef5))
(k 6 14 0x9d5f6a2aa89b2cd6a47d9a60a72b92aa555725463e5ed5151ecf6f0cd8f9492cd62999db1b35c18660d4549588d35266626d9e6b9db372ce2ccd1a589d5259a2dd513bd4958a7b29))))))
(br 153
(br 155
(k 7 15 0x3949541472dacbb46c26d1dcdab68d84c561495834de6caba7ac1aed1b27aa0a1b5b5be5c26c4de6c4daad1b2ed3d8e89b7a87a97e86dd505594b3ab26c9cbb398847561415314de6cc1ace82c6d3dbb9595045e73655ad6b2afb314f6c60bf2f63a98dad5b2adaf5f0b5394bf4f4729aed61ea6bd35614c5675253d8d8c33676335d3dadb4c1f35b7a95656cbb5dc9bac882e6d1b56e9f51)
(k 8 17 0x12555d0d17a62af65596f314f498a9294af62dd3555a3657d354754155e776726aa8ad2ac96b544f53386ca7a5ccc559afa8240d594b97e57d59525419d8a0cc5594ec9dafd6e32f314ed514d53dab9cf5b0a8c752958ecead85899a5fa6c364c93e4b94a6cf3b276a897f5b9297746d3ba49eaac886a525cab2c5052c34ab4a5262e55962b34d99895b1b2aeaa2ab2d662c8d1b9eb5ca893543563ad87739cb75d8a8bd5494c6362dcd759e764d4acd44d3345571f17e6458356505cd99b16ebfad8abafe7618a5baa2830bd5bacebf8d8b74d4bf6bd7659c5f8893653682adc3656e4fb5d562ad317391b2ae474f))
(br 145
(k 8 17 0xb72ac628bb5acd916e69aae3a16e69aad9a7ac7c46eeeaf9ea558abb1dcc5a9b252d475851b4a5ea5dcb73663aef1762bea6ab2ab8b56297f3939462b042ed6bb198ad98e96b46d51668bb46deb371376c96aab859b651f2ed575b94b2fc6caed1b6291b2ac59d2ddf4f05993f37575619ea526caa28f89b93ed94a44ddb31d1b29487c9424aadcd39eac3592fd4f558c54a4294919e92a57b654f51e36d711ba3ade94aa21a76f35d474a63e3d4efa7aaf3b)
(br 129
(k 8 14 0x62951ada3656e6ab5d3c30e6e77a9e6b8c5366b676d8c5be4a76a92314edadaa2abced5919160d59a48779aed93153b3b64a2aaa5abf6739d53236d755e7a29666972ac946ab96ac586c744e59b54c66a725fb5c5fb2f6726ae72cab59729aaaa9dd5eb6634a355e7a17a69ce4c129e9e8a160b15da46d4b27aa9ab6ef05e97243a375bbaa969ecd5b33113d3655554c9ebbd3534cd798d1c4c51d4ed1b599a6cf)
(br 157
(k 7 18 0x12953c6cbbc94cc426abda83675dcd13bcb725cd30caa092269df53a56d5d2cf732a26c96a6697f7d5c95d534aaa9ac52d26696abdaaa6ccd4b3bbc5ceea82d44334bf59f76b9b4e36334b5365591a65fe9c5f9a77717e69b5ea63bc62a0baf565511a2304b9779aed394c7d57)
(br 141
(k 8 17 0x1555e4cd365295cc9b59c69ae73d5845b9663153737136619ae19a699234d1f3518f93d949292e66a2446b9da58abf7b1da58abf6919b29c0817669ad491a6aa31f57d612a24dcdc2f4b35aaf73d4a6eef504896b376295352d51554c59e859cf5764f5da19aa5a7aaacdd9e2e7535446b90f5539d4b2aaafa97376cc745f99a186e54e4cdad8aeac46293abf2baa9a44cd8f97552d762c4cd52d9e52dda9497b296919e895136b13348ed2ca9a9673cf5b3311de65d392ed4b5e56f4a53d1b2ba99a9eaf65ad44ef26eee4f49d335755dd87296828c12757f6919aa588eaaa86a8266a4cbd5f936b527a82a3e5eb656e69d6b0b7599de4dddc66cbf555875cd8a364bd5ed6f1f0b7cd91e4ddbece364b113d21db294d44214d95eb142c6deadaceef26dae11e4dad42ccf92f56e4f54b77b645a99a6cd44544efa5da66f4f)
(br 93
(k 7 16 0x13d56c519b29ba7a82a342fd724f5867a94a4f4bf8e95f3512a21eb282a7a5fb1414a556c6a9af7772743f24c619bd732bcee33bbc54d374f4ab8e94f4f586275297a90521cb157adcad8af58a0a9e97ed3)
(br 173
(k 7 14 0x4e575d9bbc6bdeca9d444ecd4bd95e5d66a6998a4a5de6c84dce7b368cc47c8a8da4d95eccdc297e1269493aef3355134dea10fb368d644de6a434d123da60899badc8f1bc8777a922dcef4d556a39ce62d8ca896668959868b7235352fd724d57ba991e5ec39cb74e9756ccd459d45574f)
(k 8 18 0x34ce72eea7aa2739a75329e6bdcc16ad12049535cbdb18cd2e4d7b98cd29e98dcd0635cb95997e334bd574c12d454e9e23cb92cec698b649896668a74bf9a95d1b31d4c4d10d1274c130ca61d9676323a6193aae983737789ba0a5fa7b5918f66e9f73a88a3a6f633377369aac4f54f598aecf4d11cf4f9a8d730caf21dde53d3da88d7334c1364a7cd46b90f511aeefb98bd2cc5a847d3d634c4b9344b36c8b34e8a7a757f352c6989a2b9bbd576b0d721d3151f5651c8eadc4ecd42e56e6b9879bb193135cd92d49bd8d1d0a4a6b374f6c627ac3ac93d5c9854f63a988b316a51b0cd7305ea68bbcb3afeb9a929ed46d66b)))))))))))
(br 129
(br 139
(k 7 15 0x2365caaa629db314d52509aa72acb65334f5863149ab6450ab33d2da62ccd9a364ed2333398cdc3666eaaa4a1daada4a6cae6b2464abb15359895e1b2afaba57936acaaf3d4c49ea933527b2566acc27662a5939628c52e4c13345894a5caae9b9378c98b314d66676afc2d67a9284896a8ca6f396293746db22bb5b0f233a6cc12bd352e666d7)
(br 155
(br 153
(k 7 15 0x365472ca4da32214b5274c162d644dab6a6aa6a392b17e4f54759e575127b1926eb216a8cd66ee2b32bb6982c304fac4ab304b92fea24945fcaebe0ba9dc9b52eb325305490c34f9372b2fd8acd12b1925fa6ea25d4799c895ac4bf2e59a3156a13e61cad5b60b5c61962769b25c93ea389d2725e992e50bfcbb058a594a3a96c1564e53663331)
(br 152
(k 7 10 0x1570a7b1aaf8b19b1b232aa8a36489ab02996698139d552e5825b565535559cd6c28d4b2e5de5c4952f58a314bd52e321565cb34a352e6ad90d9b1946364829b339ada76334d34d4d95569747060aaac534cbf9c84abbdb2ed)
(br 102
(k 7 14 0x284a89659e96ab10d24f532a48a5a7cb139d72c5296a68b52ccd79ab6414b356c8d926cb96285653b3ba9e9ea565fb14d3a58796344eae4c9172559665291e62b0a2ca6ad9a8c940fe5097269b1b5155d622b2499169dd45574acbf628a8aaeb32adb32305cb14ab1a69eac52214ab32c4b9136a7aadb22c56b1b)
(br 107
(k 7 15 0x14e8d9369aa0a604a523d355197ec520a52aca92ac44da7629c7958cbd2ccb92c6322aa2dd45574ee462ceac97a5b67a58d465623c9b08d2957aa72ccb92c636d913627aa6ad2a4c653534d4e49893284b946d8a5f92b46d62c113d2fe4614a5cb6448982c52c4bf8d95b60ca555452d654f95ce49dab62b73d2c495b192b465479c86ca7a4ba72b12fe36b5)
(k 8 18 0x6293a649a2a728cb327a76afc95ad462962509665aa7d250bf2f4c9488b12cdb25a9caa5028d3b51c8fa8a4451a75392d4c96289d564c15a4b5588b2a825aa8e9ad8d3b6c94704ed458a769515be7aa39b35927ab7a8f3b9581f5663bb64ed3144b8eeb12de47a8f4f27aa8962b7cec9dafe360c52c6c6d93b4589b2b48912c569366b2316c75192b0c494d9aca7630c31535a8a444894b391661873b564d6d92769cab27ca749d8d9a792b49519acad67a4f49a89596a9f16661aa6bd2967a26d4b554ef29eb2d9047b6557a8abeed3c8c50c592a329d9369ab64629927ca6a6ca74b5053cad47acce5461b33d04db658d276a3255886096b3d3b57eb9)))))
(br 163
(k 7 14 0xa79ae35e6b1b0a6c6d352e53d8cab73b5649d93b5469e6693d2a2abd851b6ba1b231b2ab95d5a555b7951869673150d555722c3672ccc526b0d668d98d8acae50d46dae39d6757d0d5545661a58ade315556cd44aa962aeda466c6e9e2336f5a6772b14f4ecc335e3253d0d35e57330931f499b34e54e61a364e54cd69b0aa731)
(br 153
(br 107
(k 6 13 0x5cad4852a6d94e442cbf4ae9e24b754ad0d4e6be919398c9e46719a9e892d7d72a98913361b5121a13141a7c972fcc35cb0421a9b4aebeaf)
(k 8 16 0x1056bc858a324cafd3d2c4a93a82aac56cabcbc8cc7afca5aa614e29f1685afc8ca163e565336a2ab54c33cec2ad4f4bc78ee18f8ca16a8d2d9f6705c9870b3b83147f5be969d9ec2e57e10272a0e970b53898ebc434b953afd377717e6195992a92566320d95caba5299b0b2329291e53aacdd986c59574ba791929cbf54d67ad8b0c650b2174f98885d055b172b0d454b1725894a5aa965395e5f9864c5574f95b9c4f63a0e64d97f1d336ce52d8b2fc8ea0a61a6e9e336b605ce2d67bea32a598b5929b4f15126d565c95152ece62c74a8a9aaea730d9585cc6676365612e49d2c22f61a5cc64609ca4eb16635711d3353bb3ab60ceaec2d4b54ca9cec284af1fc9f2fd3777216a997e55b9e9e31426ecf1d3345cac25597ee71ceaf0ee5f8bf73d3e575f))
(br 171
(k 8 18 0x1615f55f9ea96a4a9a86859cb3594c5accf5351566cd35496689e93d1f535859da4f5356caac3167a9aaaaa48c52cc7d56567a8ae50d8e8acd44a8a6ab3aab0b2d6a6a1b5b26aa5aab6fa785f55557e7aada6aa7a725fae50d6b94d554bf594ed2c2accf6632b54c6b94d3b466ab351159becf48cdbe569c9550d9334c1baaa29cae63a2fc6c9cb6198872a6b31a9cec95a72584bf2aced34e624ad319d8b9435af23)
(br 145
(k 7 20 0x13db197e72c754d2ef3b03ea56aca62aab647f23498a763fd754e2ba46e62d9bb9ce6688db65ae396da29ccd39cd758d8a2972b5049eaaa67cec18aa7334d79ea82554e7314cd35e5655b66a34f4e418a28db2b9435af5f)
(br 157
(k 6 14 0x6bd3d5b0a7c6d4ba6a72acaa2ada6b190d97799ead847b1659d2d5ba79db2515db3ab646ca3544b3d2e9e464d7afcf454ce55a6b69e8b4c2ccf4f55ba7cc4af8d72bf87a8a732b)
(k 8 20 0x1b2b9334c33bc8eaba6698677cf429e9f352ce33c6c99a67dd551a79ce3bc930a997ea723a939e9da4f4d73e6b65ecd9a899f4f29e73d7e7257e6b1b0ef5a45aca5535df4b8d85a5de72c6ea6678cd304d92ce9e8c542caecf54e335ae1caa75f99f1ba7cc4b4951466b28ea624f5512d61617b62d442969c93662ae53153939c1b64c1aa2ed1fcb294ba8b3c2f6b49b2aad0549a8c2cbea1aa8a7234ea71b286b9e96b4d6c53b1e66ace67c6c86a168d97ed7a78679565197e859362165ab34bf73d3ca8ad2aaa9ea6a72216b973d64364cf42dcf1d27a67abc85a3a97139574bf42d723fa1ad7af83993669e9ea757cafa9ed759edf2b))))))))
(br 153
(br 139
(br 165
(k 6 13 0x1ca4f95f2b13a699cb3708cada6c942c3142b92bcc59591e17260b14b7594ed9bd6461b16579675fa6ef5)
(br 154
(k 5 13 0xd90c5365295a6566bab65355d5055b8fa7aa4b3447d7e66a7aa4bd46b9ea56cf547d9b63)
(br 122
(k 6 13 0x26683312fb3d0b12fcb92bd9a505cb6d2ea334bf35e9a274e316271d365609b72afcaf264acb04bd35c4dd1b5897e57b36621ae95d767b5f0bf16a5cac682394d73068e1775d5d46b9725db069319)
(br 177
(k 6 15 0x5642c66262931afa1ae30e52e5415255f5b6caada1b3715b619731f1368d89555b5c6b8344955593e58972a498a9b57c8d7186155b62c366e2ace33163ecd)
(br 107
(k 6 14 0x314a12949526eafa327909ecdc4da3d292ad625c8b15785fa7ad32bc992e58a8db3427c954da36585655753d466b2b5052a568fabeda2ad1b5b98a8cb643165613151d8b0d4a5364c636c1)
(br 102
(k 7 17 0x28254ed252cc48d93a4f9ca5784dd624997ee54f51b4a49d11aa4a7a9493e5892aaf2e5376d1562e51b358ee2749330d7e262b69729d2c536b716e4fa562451b17ec1274b94d8bf57b14055a7d626098a5c96b4d4353d4d8a527c5093e578fa98ac4c5958af2e57e17257aad778fb4c869b2aea9a1927c9725898a9b9889d34c71cc67a38c8f2827ca6eb25ec9ea1b5b46eee21a6cd6c6ccad5f5f)
(k 8 15 0x17b2ec9b09d5d6bb1913d2ed1f5ab4cc50c595a32e51765584a90abf2f4e58c9a627d8a2fc5f9a7390852feca4ab0425582c512a34c326eab3cdd622ec7b272ac926b3ac4b75fb953617e852f49c89d2c5826ca5426e9b2449523d62e51ca6cb1587310d39ba9213a5d922699dabf13e6192b47da648ac4954f4c536662a51762549d3945898b2b23c2c5ca60afc34d5660aa672c7e62af0c556672565b2594c56096ab9)))))))
(br 107
(br 124
(k 6 15 0x1866996e9ace430d3624a578de4d94b532ad6ea88b125541546169a9519bb6413685234952956e4783ea3e8124d234dcab23d622ac8f4355ecd29eb2a6a2c5356694ab9)
(k 8 18 0x39d4d392fb294653d2e423ab6a72989cea6544c12bd735f2a2608b9af9874f14aa485cd7cf22e4f528cb13333d526a2102b54e497698a4ac53d608d95959b3719a6995eab05fa72f50c35897ec5294a9c95224288f294832bca125cb727c5096e41a9c9ea570b03aa7a8f225625baad6a11a629268ccf48592646ac5b21631b0fa5396e509273760af4489b262a1615f42ce75346c16e50b06da3c8c1afcdc295365ba16ab95a54364ba5f8d91fc930af366567ab34295b22e58249cf53e4ad5b42d63182b0ac6812ac8f28f1b4acd42656a11291dd55d60885a563992635936910954a5354d95e5cb044b95e4a936b52ad7e2a2912d54613e4ad1b4c94ac516e2e53e52c2c949924aaac51a1648956528ee4fa4d9b0d))
(br 155
(br 149
(k 8 15 0x17b514e4c1364c51a626d6a315b22b65aaaeb3a7cf9a89822ca9299f8b16e92d9c48932c572b0c546b23944d98250a7cb93445a92a5298a72d669a564aca54d13e67a394d192b3434682a8aca94c3486946608a9a8eb2c357e14286a6ce321abf6198b28492b144e98b0d66d3c868c5b4859cd6b1162c572846716b3d654d2e53d29ea5a7a5cb15823159a57c51db519315b31d06b2853652d47284394ab306ca7d1f27294e5e98367a889f28c50a9c67a6cced3ebe162c32e44fb04a0a929caf6321dccf26c9f29da6f5)
(br 169
(k 7 17 0x9894286a7a9b56cab1574b2eaad8b96089b2ed4b56dca5eb143d5824eaea3361a5e8acad31d1625eab2b49933172db4c58618ed76b598b55855b948115647972f925c7727cc143462b353d2fd365b53d5d6b6d3069e05935a6622629bcd85f9b29eace47c754f56ccfcc5564c5775f1867a8b93d5632ae4a1423e9228f982f55b5ca3354b869f351)
(br 179
(k 8 19 0x344e311972a92186a4cc4b54761a7ca6c60a92ba89898dacc651d1c5cb6b0acc6529495ca7ca1b5b46c3063a7ad2c52d618ea3446d369eb341ca7ca6f16ada361871da58d146d4b4f59ab70c128e622fd9a8e898a52a5d95252968dc75ca5eb142d4a72fcb12acb7495ca23777495472dda23057a29c9b4f8a097f3158e1ad30f5284b1304ab56d4b729191ea5bd954b56df22dacd52e1b51262125396628ea6d56474a0a72caafad2a7bb3b5a375f)
(k 8 18 0xcd34d2507bad9768d905334d32c536e5159415cab499aa8d241ca60b0e0a5f8bf2e59b0d186669728dbe43063a668b103ba05368dc75053348e99a48983312adca394ab5e8f532f31334aba48b95449ed6c668c71b2adf208fa7abea8dd50586e8c92a0a38d9a26c4d9ac60a52a8962f5146c30b78ea4a94b350523294cc4305874b728494b9acd7c4da4ad3465512a250cf4a8d2df226d4b04d8fb312ecc352c89729729eb1419b312d5369ea96b707ab36624b986a5a7ad31825c9eb1929751a488e9869509b60891394c127587051725b8d62e536b5956cd16d2e4b7544cda78d619a699dcab61d2e1a9f))))
(br 163
(k 8 17 0x4a523504394d15f8e53e4d171c94ac871acef530eba0bf306cef524b3b72861cecf52e66a24a9ab8df22733b68c642a694b94bdb385b94e8c936e515f1f5368cb45c638cb9335f33121671866a162e4af60afc6099a4db8c30d535fdfe6238cb948ec70d1ea98a761768599b0d564b2cc6d22ba92afcc54c45d956e54d461a625cc34d12ba6096586a6aac9a2838c9f2394d13e5ce2368699af959486aba7299b0b39ebe2ecbb94262a625c8ab3361a689ca7c9cf8f91d3c544d1536d26ca92948a0e2c9b13aa4aa2bf2bd2938ca0a32a6ad294b0ca69f25097ab91ca5e97253b16b230cb93150d10d5594e4355d59d7e73da47c9cf5fa78a7a52a12968daa671a9e94d9c5b6962e4b126e338b7a8afa827ab3459632afb941365798652afe1a5e9eb6915fa6b66632b)
(br 115
(k 8 17 0x24b1d46d313d457e6262a6b5b2bc689f20afad96c2d5f24f9a2629ec5c93e68aac9ea62a4ad2a8aba72c2d1f4f046d2264c648ec94b3a9f31729194c55b2163ea3298d3da2bf14f669ea8e88ea92a7a7b5129f35465f219a52a9e9d4c4989eb1b177537288ecd45cc65a31f0acadcbf2e49f29d1d3d4d6334b927caf2dcc35091d62a622fc7d4e51b4a45c95e628e585969a8a3252d64a5aa28dc7462a3285cc45599e4f98b5395ef5b38bf29cb6ab2a8aad675ec5cd6c989eb538f8b7364af30ca510ba993a55a54579865584e91ab92dcb52bcc32aefacd0774f9566195eb152c5596a5894e57a625cafe9e0c5cca623dae4a8d855323ab09726299298a9c5c99a98906ab2624badcbf18a3154e3d8c129d065b97e2fd574f0f646ce5255065fabebf2b)
(br 143
(br 149
(k 7 13 0x545494c5592bb6f2635317e5655134c6b2638f33d2e1429e92a5794aab2fccf671517aab23963a3d4c547531564cfb488eab351526335723a33455962b92ff16528954f4b128c4aa5cac94aa9afd8612b535bd5b55ca32ad5eb714d5a63a988d133cd37a94a57a9cb38fe334b12756e5394615cb729d5616f6755d7f4f)
(k 8 17 0xa98e372a1a68afc434e53d93d394938da0c719727c9a286c8c5e9ca86b4c10658a7a5fd3d638d92334c6b28d761dc6f24d2334cbf9d89d99aad96d1b34c832fea6b72ac4e96e2ecf95c8bf3e4958da1a34ea62635358d56a713d4d636236a9b9435ab65ca365aaa6bd434d121a8da9c8dadd7e2b252ce4b5305532dce514a66b450d6990d474f9345351f351234d30689cd4f8cb1e69a9cb755d9cb793534e762ce6bb58b1e5cae9f37759e360c38daf6a21a29a9deb6236ad97e5a96ebd3e4d1a98b6b351d8686b34c8f30caf38cb397268ab66997a53d4d569721aadad62dd5b14e6798b6bb383e4bf414bda8a6a5b9a269aac699565baeea757))
(br 171
(br 149
(k 8 25 0xb2ce5513944d4e5a9a92a8a9b691615b5515d56526c77186e529caf254bfc58d142f5eb3857af495204a762835e2cc559ed3593165a551b396566e1a09e519b28329d8a434c55fd3c72aa253d6d43561b4c7462d69698a4a7a1aed38ba8a6a5a6cef518a1cb53525955d6db312ce2c4b398abfa79677a939989670bd2fce5c5d454931531acc6469a329a898b4c5b99f6d315193d49fc584f956d35b4b891d5b6cb192cf3531586564c5435314755e2cb19314b3a1a629b3352caacdb69f4b296a6aba9ea726c94b4f63aac9ea5354b54d3d584a5dfe635f)
(k 8 15 0x2927ca7b314d49ecec2c63266949988a0cc61a9ea6c394d13e549315358ca7a52c52cb17297b5d5248cbe66252cbd30464982cd86b8ca5a762d9863d8ab156731ec5b4f92613ea72dd068594b20d0b3b93138c4161a98a7a832ad374f12e5b87a90719172304e555c750d161565294ee325b98a434f927da7315390b262c5d2d3ba7827d2e5baad4f62c4b9576b4ec18b3153cfab7d2dc76707e5590d38cab5b8a4a9ee50a54eb4535296b5c34ee0ee5bb94bd16e3bb4498983a7c36cebf02fe1a7ad9e3a18a2febee321aaca7a396dab2d9e6353))
(br 167
(br 179
(k 8 17 0xc54f51912a66cac4156e8cc6c4d91e4f97d95a368590b28d3553ebc4656995a76225512f636335513061626c729a33b1830bbb8bea3282a370d4d53b19a60a36d12569da36e52f56ebf0b95848e9f30d4d97e7190d2e4cd172b138cb70b78eacabf5ecb0e0c2fcb7bab32b4a635395931334b954e1634535394f92d29ca62c0d4c9896ee39d87ab0b5317e5bdec3b51d5966393546375f0b142d4e57ce55f85c98647ac2949cabf27c6496a6097a689ca4fa9cb75bd061ec8328c3d9cabf29cb7c583ba7cc3186a310669cb130caf57d464eadc8c96e3d946a71292c49d5971eafafd6f9589593e8313e6729dc74b25617e47c644a9f29b38c4dd453542f1e12a9b52ce32753e26c85a36a5a3cbfaf8f51268db4f1d27cb9538bf3e49509d4d926a5906cd4156eab)
(br 187
(k 8 17 0x564cd435834145c9ca94a1b4b46c7299a86a375f2a272c8c7286194a68972774192a4f8cd7ca7a2eacd16f0560e1a304c52dd05263614f4b946c5b972c1c36be9b21a8597a182d1394334f64993a859770d3bafc2549d4f4669da969189b4ed3e5f946e3236858a517e82a6ca13d5a262a924ecbb42d1b52dca2fd2356d1b4145da165b9c74b60e1a57c8360d3d7c81998a91a1aa5aed0521aa59ec8321a6090541a6d3ea70e562a1613685afd6e4c55d415834f49db06b746ebf53)
(k 8 19 0x9b2ece365c93126cba8ca997271a568d926b11369d8b99598a85d65830f95ca76aeaa671cf48587b33d4642e7a8da0c8da770518f2e5629e9313260a49aac2c4965da161353de6cb142d1dcb95662d313145ca3a6c98a98957a79591d1228596a4e982b94ed3f4b156a898a3e72f2309bc7a161ed0b3b95f4d4c542ea6bf092d4d368c9723361a82a36415c6256bdab685aa28c92b590afaca8c172c595a526ca3649ada32e57caf06cd10d4a5368dc153d419055658365c71a1aa9d6d7b162668aee9d97acb072b19a8297b1b4ec71a36bb24ebe19a5792a83102589425c95e61a8c9d0a395895414b128cbbcb93ee3172a724e9612a8324c252811d525474d92349366a7a50a6ca7415560ee31c3466b444c5194da9655a369db94bd2fa62a6286cad7e2ae46b7)))
(br 149
(k 7 13 0x54d0d28cab26286a6c3153d8e83fa84b97a94d282b0d65532bb3d98a96a72fc6156926e3a2fa71ac33d1f55352e625f47d38d1b54dea5f4e51464b98253b8d61acd9cac89729aa9a7a9b8e93d2fcaca7aa9a6e62b7262868bf2366146746cab6cc749ea82a99cb311c6f509771ac359b38396cf1d284f51ca529a6cbcc54e0facbcc5592ad6eaf)
(k 8 17 0x4de5ca9ddd3b09b988a8a6d3b6ad7b54cbf25eee5593d2849daa7311353b9acab2fd6e869255756d3d4ae97f3d434cdbf90d29aa0cc4a895ed5c954b176434cd2ac97a5d4f2ee31319ea4a9d9314edca16e729715951b63d7b9ccc4cd2ef3b7c892a7b31262f5a984674e5ca7aa899a5fcecf59a8a599aa0aa7315461b5b296a8a365463a9dab21397ab4466be5050b7315c68db95652cb539885d4a5416628e9ea66a7669b444e6628ea7666be5359e8d9574cd395510e59da6255d4e4a0b5afccda88afa5951a0c755b17e57a167c99957682272bfa9cc61b67))))))))))
(br 165
(br 133
(k 5 11 0x66aaa6ccc5295053d4d54754c122c1366622d676ef)
(br 139
(k 6 16 0xb148c6d234ac2eb399e9ca18a68ce4c939575a6a929aad33756c4e5359babad91494a4ed555619b9378c9de92d8c3bc8d5b4cd9ea529abd49590d594ed9b9295cc62ae6ab59)
(br 145
(k 6 13 0x17b71a52e53e4394cd71aae73d247aa624c67aaaa92ef0af67ebe6695936531ab9cf2b0575055953dd8a44b52ca8ea827cb669e4ed0d292aecc58faf8f53350da39cf1b)
(br 157
(k 6 10 0x1515bc76a7a59ede3e4d9a8d3c94aaa9e852da4aea6a914f44f5355396ed92d6ceef0e55256669949779a75e4b59a8b569cedb3cdc59e6aaaa7a4d66f47)
(br 155
(k 7 16 0x314e55d4cf8ed33ca7c5bd4186c5595553d76252d643161a7a9b294aab4f2ee5dccd29986315357188cbe4e531456ca52fd6562aa2a399b0d0b566830d8a5bd963a98d24149b1d963a61cd56638d631ca68a6af51db311b29aa7ab79db1d2de768bf2dcd94d5c6c3b38913643f96ab49da6cc7438cb561bd4545195b4bf4755bb8acb4f958bbbd46ccc5df1b)
(k 8 17 0xb7d5d8315e73d7d0d54459d5562d6dab9ce3bc2959e73abebef5173396aeafd642db4d5a5895c6aeacafaafcc45b5eabe8c52acb3aaee33666a56caf94ee33b53186959aa830ce72d6e26ccd4d096ab7ad35594d3c9ea1aa897e2dcaf56e564d52961c9ca536713d2aab6dbe73772b69ea526ccc5de135a496276bd51d23a7a91d574f557cac2a97d4d5755a49ab66b6aecc6be6195131f5b364ef55453b2e5c55db39693655561d67b2965ad8b733c6c94fa7b7cac59657412ba76a3a6caab3112baaa0aaea93291a26c967595415dddf3da789caa27caba5553d9abd4cd4342a38d2d55d2deaeda5eb2ba3c6d25))))))
(br 168
(br 114
(k 6 16 0x14f56cadd8cabab6cd2ae604a12c56d574a557ccda795757eb2305534a5eb2b2534729eafaae38d298fa0b3b15953d49669ea3363f372ae524abcacb6a92b1aaf3766a3b23)
(br 141
(k 8 18 0x7caab394a535216948b4d1c5aaab392aab2d052314e7c9c65d9df374a69e9a8f92d4bd2e4c13bc7ca9e5d98277cdd534d5297a92329f398e8a751d3735e76bf25659a32b28fe8e94d3e549574aea9262d951d2562f48b2ee6ef5488f54ed1d574bd608f54e8a53e430d7a7ca7755475656c840bbc7ccac9da6e959ea8eaf56ab12ba9585fcecf5a9ac62828caaabd23aad9a79d97327741465556bbbede3657b54c48c8377aa76fbb973466ce738b7ced6758cb1525354ac77a929abd66e2ab714dca0a178559d5d137d8af749a7cf48fa7617a9da52a3c7ea64ec855a529a4a6e4e9b22bf3b3d66a53d5f1af3748d355a61b0505cc7d5f48d3753c4dcd748d2529598a3ce5234d485a461a11f48ca523d6267a450b7c842df2814a53d2cd6a4ad4f23aa7be5b2cd)
(br 145
(k 6 13 0x15d594558aba3aae555492fe6e94959959f2d715757e567caaa8ca9282cec13e45adeafa92b2cdcc2acb57958b57ca0acd1f2aba931d)
(k 8 20 0x18b31ecddecbb5dcbda6a6c9f2a4adf6b58c5ad63b390dac8f95267a434f95259b57094a6af5b3aea2cd29668869eb73506b35b27ab7a52c1ace2ce6cadec2a92c55d5656695739c38ecec1a8ccd1b15bebe73cf5297a91f5bc86adeabdcd7d2ea575eb5fac861549668b5ba962ac9daaeadb7d0cd9aadaba9da2f4b539deb411eb191853e6ce5ac795eeea7389d305572d57b3e57f5515b33ce339f3ebd9b35fa7cac9e97d50575576b35330eb1ab21eb7b534d94d557b9d1cbe8f9bb8bd3e4ef5f8bea32a4dd6deafa8ea9aae9486baaf2b4a59a51d5757d7d54d29aca0b3b05c54160d6fc2b15753e5655259a17a7cad4a55bd75596b2aa8a32df3d5d549335ea17e66abebac34f52beabd569e116b1e2cbb19abaaaa7ad6e3f37))))
(br 171
(br 139
(k 6 11 0x12b17db5ae71f5253d30a5b5656163e18b2b18a4ddcd5f9ea1b5955417b4d4f4956296957d5348eca167b2b8d4747dca2ce3167ae3aa94786cc48cace55553435659891f66ab363)
(br 145
(k 6 13 0x2ad8f4ac6ba329898a729297ae447ca3a4ed5f364e3316569892b9ba92cd12935eeeb19495ee3b8311f314d76157395a624ae6f591cb05)
(br 157
(k 5 11 0x38d53062742b4ada69d9cbfaaca4ae8c5b6b0b6f19a62b4e61d695756d5c58194985466df5b)
(br 163
(k 4 10 0x2e43d4efb5af6ae99a9ab8cacc3529)
(br 155
(k 7 13 0x16f13d5bd8ab29cacd1466696f9ebd46296a3173db28b3d956d534d77ab0a869cb5906cb3589adaab4f1866b9a666ec61ca619ae8b307632ff16a48bf4f576233831f24e9ea68cf48c98b675647a9726ba1a9eaceefb589899ae53e50d35cefadc7d05)
(k 8 18 0x564d30de5b90eab2ca34d65c1af78b1727193158cac99a5897f9b2ce77e2d56474d75c4c2d653dbddcc18b73aca7a5faec7a9ca594f521ae58c9490d935ee6a4b34bf253672ee6a59cb9b34b14f4bb2fd8aac8b6d64b9cf56777dac4d5495c9caaa967b7a5226a62b34ef59d5586d6c5c9b22fd8286a520d3bea1b1f17d3e97e6294b295bd3d57c86956b7abee518b35efa6cabf656698b5bce34a471b34c595fb7a533d7a8aa99ab956cb499ae362571119719ce66ad36557d3d436625ad712d6cd96ec5af63dafc2f66bd55815c55d5b6ce26a72aba62df59ab4955574ef5b57f2913555736556d76f1c686d6e9e2db292da62dbd6534ab298ac29cb7d18539d7262d7d3b4d955a1ab79cb730d739cf99eade3b4d739dea72d7eb32b1655bcc2df43167a869cb73ac8b9cf66353))))))
(br 174
(br 141
(br 180
(k 6 12 0x14933c59e9ed9aee45d5fb6ce47ac15291657acd5412dea7a8eafa9217eb99a668c7cf557c34e3e7ad26ce2931f82cec4e97a57d3b5892945d2b56d3557ecf31)
(br 90
(k 6 14 0x2cd179eace9aa52d72fccd57d2b28e2fccd9c9239ebd43d4a52e67266a16919239ea534f05f99aa9972d34d4b38f9de76a525cd235067b3b)
(k 8 18 0x28475594bf4d43aaca4a99f31414a51daf50b3294a134e3e4acd745d62af93557d172fdc629eb32559e3e50d57e16cd19e8592936a144a99a4d97e25cab2fcb31c69b58a16136a0cf4b3414b1768f54c55f58d3b53d26c12ee6192b4a50ba792942ccf51e76e515f30e624f676a79ea82a74af94d57c77d9523a7aa653d539592b42e9248e8e4c68242ccf3b4a0c7d479d93b45d5f13b35e3e8babe67dee6a4e53b4d60a4ed4f5dcbdd05192f7239ea44669eabbac6216cd24662555494acb199b47b38f51825dd8b9cd54a5245199e93982848a7b671229ea0b1f247479d93bafe344e4a9cd4bca72a4cf5ea2b6b1cf5535dd5f988bba8e95a529edee9e2c4b72fd2917e26d6253a1694b05ae7f)))
(k 8 20 0x2325996eab2f6e70b1bddccc3ac65045ba8266e2d72aa8b1d9d4fb78cd869553be535b13d35ebe778ad9ceaac7d6f525294f5711daa4a7ab49cf5fb68c2a7a94bbd672de6ba7a73d7eb2119b5ab71f57e6216e9d38ccf3b4d92c46b97d5b7065f99b292fb592b6e757e9f2b1293b55b39d5fa7d4c7aa9e1eb19b1ab3470e3364d73b467d9edead8c3d3e520bd365c6688bf5c96a94adcbe9c62fe53350c35dcd7b9a52ef17294b4e3f3b17db195b336de94ab271829cb3779a6669c62752938d6f1f9d93b34c69d879daab6f67e564a5ae7385fcc5594ed2b3345cb5ebe17294c7cd738c779ea71d6cc59c7494668f232e66ba925d8cd4a5550d9394e3b38e5afd6471abe9e8956ccc656564bb0ef57cbb34d3db2aaa72cc6a62f25da93235ad19a397326d5359ec717))
(br 177
(br 133
(k 5 12 0x23f4d5254151d5f0e7256cf3553c2c4e757db3314a48f9aea3a1acd28e6099b3d)
(br 139
(k 7 12 0x19b373b4d91ca6c95366cc4a3a9aa4aab354a4aa8d947d1926e8fa1a8cb5caa9b331ba90d4d4d747f061b37325269da54146d3754ece2471f1726b9b33714d5a68eb2cc6b225365534a6c7cd94d59b39)
(br 145
(k 7 14 0x1f2b513d4dd3b505de7ca0ad9394599aecd19a5bd3756d470d73d70a8eaac9ba8e8b1725555f55ded3b27b1b778aacddca2754727aaacdd1b7c876d1cb747c489825a99ab946c35cf59ea0a4f59a76cde9339)
(br 157
(k 6 12 0x6f61c97564aaab2bcdf4a6a92acdbcaaadaacca49eade364e518ab526ab6da4779ae9aa7b5516282a7a66d244bd4e3e4f466a7a82ad3495066e414cd4f5870cd4166a9ecde8e51ebf1b)
(k 8 15 0x5cc6899a8cc348ce2cb3a3266dbc68ca44e4cda68cda49679894994a7a61d4927a73d9c3d4e5344cd9aa6225ce73367b1fa9c6d4116e1af0d38d29bdb165d8cd5d6b6166b7b9d8b38ed62ad872de8fd9ccd41482d05290b71268755cf6374f1ea72aca19a61b8d5bb99ce5cd873355986866ab30d34ed219aac963694f6524d55b20a58aad8733453b9d295047399aa0cf63692d1c16347a7a635f306b387799f6b5de7a6698b2ea9e99b6b2ee8e27ab2bbcf9436b24354959eaa3b4e559d0d5b555466b60ef3e523391412c6ea9aa0ab3b945bd5b415cb8d2aaa3a8251d5b1868ecf66a82ace589f2d91deb39672ccef9e962b516762a6a8fb3e9e862abf495053dc69353e5b25ab343d51d30ce52c6ea51ecf698daa737)))))
(br 180
(br 141
(br 130
(k 5 10 0x5299f0d3969f391b294a92b3a33350bf54d4d51e6a68a32396933b09d9aa72f5)
(br 193
(k 6 15 0x60a536d0b54ae9aa494757d2b54ced9c8bf9a8bf2c652f5058b14b5304d7555673b4d99ba6aa09419caa71d)
(br 95
(k 7 19 0x1394dd2942c9cabc4d54fad8bad7d371ca95d3eca5956d4d63e85a533116d53555595539c85eb8d1f988609fc912f66a94bd4554306ceb5d354154e3ebf85396f1fa7a6eaf8304d1b3d353557d4154ede5553594a161674dd0b9aa468f3b18a9492942d82d70a7959de9bab65da16948a51538fabe9bcd52926f553be7651d1f4a5eab51314e4c14d555505c62d6171d)
(k 8 17 0x3d4a9d3d1d14e579a73b4a4ada9ea9cc52b2926cc5cb39394657542d86b28b3ce5aea4a6ea0a6a2329bd34a9ac2a3abe51d5f9bcd5410c5b3d2447d0bb396b559d876dd5532ea76d3565585491ae4897b357a95b5255345ce52769aa826caaa8ba1775989678ea54bbb0eb39ae539a6af9ce474f529ea4cc48fa56adaeeafacf3705ba7a6e4dcf5a4abf3b4a4a49a3411ea9dd1cce4e529068b174d3d51db3a533b28ec4a7337506de29aaaa6f3b4c498a52f526269a6ea0c752626ef55255b4a539504a0cc62eb1))))
(k 8 17 0x17b5bc8caab6b10d1ead1aca9221b6d465495bd7ba7a635b1297a88f9a7673bd6bac96b62d652fb59b7a92a994954d4d3d565af96547d7d988ac94a6bada7a99b292ea7a97f5b2dac29eaaadbe9f2b29ebea6aa68a6cd49a9354c6fa9d5545352b5256e7c9a28c9597794d9ab8cb6a6b298fabf3b276c1ad69aa525661b4716fac8e333dea5be9e1775951c77ada8cadf5b52477ade66dae3f372da3b56b2ec719b32b54d4757eb252486afa6cd4c9bd566317))
(br 156
(br 139
(k 8 15 0x16fb5ae6cfcdd235eca9c6d1f1b22ea9118ad9668d926e86b368e4f4af47d292e6bdb365627a86b36be2cacd4d575a4aab6d0e73e4e3aaae60c52475f6f364e3b3835cc334ce555dcc3b4c538cd9b7cacbb2df6b9b92b5ad0d1c6ef2dcbb129314e3366565ddbc60e6e6ce1d7ba98629c73d554bb3b4629da5db4abaaab373950daf871adf3d1ae61adf732ed6726d53177374368f590d9b3ab211fa6dd4a6d9d659593d59559af8b92ece35ac35ef7734dd0da395fa486967ac551c76a7a57d73bdd96a659443553bdd1d1f728acd4d6b4ac32ec59c77ba997bafcf5672ce38cc527567a9e34c6aeb3747eab31)
(br 145
(k 8 16 0x5ca52ef3e4e51a36f8fd6c779f26994e6bab61def5b7d54e74f44a5ae9d94e5b955596de0cd39ed6adc7f0f2b2b7492767cab2166b729e7a63eaa414cd4f6922bd3b29e562f55552476aadaf5f2b25b49d1c6b5a7ab7d647a9ae98d6d5f778f54c5592635b57dca564d34f5f235eaa564f519a28deb9f61cd7958bbae787a4cdc9d8b51ea6ba537b1eb6f2beb7ab73b778295c63f9473116b377293746df21eb7b2ecab2f666b8c5dcdd1b4ee9347)
(br 157
(k 8 20 0x16738e6a7c9deb6c7c2fb678fd248f99e769672ce5fbbe9ab5dbc246cebdd0446e3e47dc6768e53e5352fcbb9366bdecef27edf4f1ca17e69d9cd928d4f9aadeb9d1d0528f5f1de7cd641ea5fdecb5364d728cb95645edca6c9de7ca929ab0ee38fabebcd543bede59aab5b54c3949f54cef566aa82a8f2914f26aaa96a5555953d3b7d08cdeecec3b8e3eafaa65d4bf3bd4f5c57330ee3ad857eeaf535d7d1c66ccd6de14fc3987bdd56532b)
(br 149
(br 167
(k 7 16 0x2f767336bddb4b3af7711b268597cfaf65ecd973dad591ce14a73db4b559f0e5b99f7199e0e3afadb9f769b2624ed2ce30d6eafb8cd9bde0c9bae2ac833ef767aa8a3364c2deedb2903cd7d296bb0a9b9ce5d4bf8d8d94a4e75d549c38e74a6f75b0d99aab260cd7b6aea2f65aadca735efa2dd8330c66ef7672fcd7aa9353bc48b0b6d624bab670e35cf55b4d92c632434d9554c1db66f6f)
(k 8 18 0x1c69badf6d0cbb3f6d5be6f3d1676c8769465ad9d755ad2962d374f5eb55091274b9394c128ccfa533718abaa3ec7d6c47d9ad9b68518d76cdb6cebdd341b34d2feb6b2adec6a7a554d96b94d28ccd35d3d7ad7c1db6d9baf65b6be8fab7491da71a7b532b6869569496e6c95b2de3e699dea99755ad971ea618ab4a5aeef5f567b784e98272b14b9bbc62ada365dec4b066990d556d76f9b94d3653d10d628d9316aa5293d5a9ceb917b5be7a719daf51da6c94a5c95686b5ebf59119315b26794d364acd54bd9ae6cdd4bdaeb65156739b271aa73daf96b072b14efb5d34b59ae73d65491655c636acd6e3f31))
(br 155
(k 7 14 0x1590efac9a6619aeab2b2c3adebb51c5654977955564efb38564bbbbbbccdb7dac3bcf92ccbf6195598851bbce53e5ea1cb6d34d9a3bccd2fdaf5b27a3159a828b341466a0b0d3e4a7bbd223e45f94258a929ea0a6bacc9ebbcfe27a66bd49e99ea09db1d1627c99b4f5a858bbca7be5056cc6d53)
(k 8 20 0x1675dd8735d7339d412821234d554b7cd5297a90d3e5ae344b3186436aab9bbc8697ec521a68b4eb246d8b98a931f336c58ba98272b9d871353150e67ab25b9cacdd9cd7bd873a2c2cf3535d16c7966aa8feab4a4e32ee739af7b116bddbed61874673f0d62cd911986b177b4a56fad97b2de7aa8291334b58915dcb5a6a82aac7cb794ecf0f95899ad912a58bb4434e5b79ea6cc14bba32a0a0b5b2aab899a82ca48cace5ad7756c6baef73555de5ee933d8dd3c2ab7b19ab8b666229ac7ada86a0aa4d6d55a7d7cc598b434d0b0aacae2b6d3cd7bd9192837b5cd87b598b394b9a330dada521355363268bd50535d5f43482d248ca82c2a0b4f4f637471672c5de7aa9216a48cf45abb5290ef9eb645897e5bcb356d755ba52c3aef7b51d5fa782faef2f6de3becf3d4363a0d1394f5add9ccd17b53d8abf1cebbcf66353))))))
(br 90
(k 7 17 0x3d54f9bd34a393759e9f4926ea9c745d4e52e4cd5ed5343555a78cd2cd555d5532fe3b4105e9a65c9662c5552e5dea9dd5ea16662cdd535263a26f75464bd1ae5faaab3af6ef0d12ce68c66eab3a7cf41ae4d966629de8ca6f75a6975a0868aa71f42d47554f5a48d12cc525de34d19505a2624d95edd67a2cd9a2eb495855f55541465cb3b1b25253b72ca41674de9ab0aa6a3abf755567735)
(br 108
(k 8 20 0x53e6e91d340baabf555965691ac69f4121d2906896e4d94ab294f57d174add418668a5487bab1b67a68afa46a7dd58daaa6e2568ba6f75a0aa7310b129d873452351cf94de9aa0a522556751d37aacec175a7aa7315bd2b4dc9b9274158c74314ba98b3747cbd98b2ba6b349d99a98a3a5dd23175c2b1eb398f5def74f56c5563a9da9f37778aae14a7aef7b1772553b779a36f51ce7a98d7475319584a45b967376bdb4ada82a9cc62f3d15b51d194de7ab395351cbacdd5f66aaa254875ed414f55554e6251d7354d5f556768ecd44f57551d7aaf9a2334a3cee6b05)
(br 186
(k 7 14 0x4dc3bd228ccecb2a3e2ceafb24f9a6a7618a5895661a457b2f69e31b3753e925251faacc42ee923e54998a32f52829aaa71d27aa0aa662a16af91f2834711f98a82a3a569ed3d1757ef626f494ec649727cd050d4c51d18a69cf462a7a98a7667a3b352628ea1a9ec2d22cd)
(k 8 20 0x4645e94ed730d1d256918a9c5caa9574f57d6798a3a27a82d3d1d2f3555355f51e7647d0b3166a94dec2c5ea8e894a92a7a3ebf98935476ce292aaa8ea6a53679d93b4de0ae523a6b91d4c5674eef62c4da828d12f67b8d03697e2cbbd172cc952f5199ea6286a3a634bda6a0a9a89ddbcc0a6b671378ee0d0572a447a8b1415823d5312f6c1488f5183313f93dc6a74062dee2e9a9675b9e84e962829af5313dada6b17a08629f317a6ac2a49414f4bdac323a3a762832b42d314a53da7931af9494f66e4dc82d055347491a9f494ec8fcc50b10b33f033531aa7cf522cd)))))))))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private theorem part2 : ClosedState 0 238 (0x801000c000000000000000000000000000, 0x1e7210400000000000000000000000000) :=
  (br 101
(br 97
(br 134
(k 6 13 0x41c9b4645a94a50c7c26c9f285272957c4c96a839364f94264b6412d409328da556a5e9424da1233a0acf)
(br 148
(k 7 14 0x13d1632b1125295a6c96248d314dc5f9632b3fd44a109333455568814856a35d6250cd4679ae279264f8cf45c9f1fcd722c4fa5a36999331fccf4f6569b084a7aa2d9e568fa769193d2c6ae6ba2f0b0a2ad4ad5fa7a668b55147122d6319)
(br 162
(k 7 14 0x11720b514d5192322948ea3298a9a9126495ad505a88b0c668e11696d0c66c6448ab24cd45059eac4589ae2c4bd1639527ca39886735c892c6560519328f3347344a94a114682ac67b0b0598fe9524c972444889a992256a4d92119c408e632a44b5588852d50942c914f542cf)
(k 8 17 0x1ca7399f35425210b56794a5890945e173141c5a97e58c64a39b28b9314d52d4767a4c52d45e06117b7a6b3d24e764f5179193d54535999612473d858998c69dcd54342e3e8ca3c4154d3966aa8a328f91f0d758a3e5193e67cd45899e5193f1926e76464d98b851d1cbfa9ab4a2e4fb648eac6969164ecae8bb3c90a96519665fc7e865dc9ad1d17364a3a731f8185366ad94f460d514ee6acf45d1995896d0c98a3e82d449696266a7b1999cdc8382870695cdd0745db22fca8a6ab139507a383492a9b25d351fe6612e4dcdc9acad076790528e569fca3a9e95d0c5fa563fcd63e1671f57ccf20ea399ab18c8bf51c9713c5fc5e171b))))
(br 103
(k 8 17 0x1ca96a72bd364b1162b521a98a06a927aa4a0e4b8a72d5194d50739a6e162569a299a4337545078d92b464d12548c9a2979cc4cce73714e8b93750ca745d664b8b3998ad464a149c6d3d98a4441521988e941c2c4bb484e6a192699cc6364844b521569625194799cc66e1cb31948a58739dcdd3d3a6b215295946b12eca125c244a158cc68a4cc7325c72cdc50d174ce624ce6e83c6d298e85490b312661a9b1424ad292453746d5a3e8a294248a768da230b5e8a324d1f14649a053946d0d15d5207941502aca1aa94b56709)
(br 107
(br 133
(k 7 14 0xa139af450922bb07f122999cd361cd4e4648ba66489cd26b112e4ca94364cd19a82a43455889b29d4a4c92e81050923455e9235d8912a4d91e52d58a3d1f12e5292d5d91e4f4848e3053a491a0b215e854a9c9b29296a4c8f58ca48294224d0348d335295a5e83997356d272f40c529115eccd2112d285212454e5497656c8e7a14a5e8a14991b3da1a3214a54a4c972eda71ae3ec7)
(br 139
(k 6 13 0x52cd34ac9b0ad4b4d349ccc485521163db1c812670d2432952aeca1a1a4792d54b6450d4b4ac734cd5b0e72da28a91e491cb51e24d4b0a2ab25292a9369ccd059b92d6c92352e52b1)
(k 8 17 0x2cc9b20ca18ee3196641aec539365d92e25263acc8f9da96418bb69a067b1fc9ba8a516520579b8bed913696906a2cf68631d4543529998d914e549314cd1f525074752d529434657ac7097a0aaaa92b1a88c79e9354e4b34bcd399d1431db2484cd31e3e5890222ca32b9a73709ecb4e55494f4c5491322ba933741ea241d339a9458c93669ca44cd4b61d525d94629ca363a86319a618f5161cbb34ef68f9da4c9099a849b24ca662a4910a54148d214bda8aec3d8fe2954e245773d4ce8a234a126431a9c95a8c1d29ea62b12b4bd3b966939484a56347d46a50a8a6abb0854b67a98a3ea950d4a930a8aa54349af457d2f31a9c235354b4855d97a23531539ed8e0bb3b94f3122543176c714558a6669c0d1e28c8d29c5d91e53a947f2668fa5253a0abd3261b23)))
(br 132
(k 8 17 0x23cc70c9548c73253728ce74d9a73b4ac5468631d1b9d852d46462fd67a7a964b5235461a0a926ea33b4b5218393b45e5627c9331c8f09341ce627c9b24d8e47cec47d2d2b9eaec73a2eaf937166a926d5f26ed39d94b53d078d92f4ed17958cd52c908a55f99b0722e53cad0d91ca413d31d0c7f4c8bb2b53e4bc814dd4a2eca58c753d0723e769350ca1a7c834db6464817b8fb197669ae7452fb4d978caa237358d7f34ca34a67658d7314e4fd15499196745c1475d5854aa2b1e864149f4a545a789893b5f643451214989914235a4e5e1224491ea52ca9353559a1b1d4f0d14c65e9da9f299e88bd545392eaba2e4c8735ed14a2a7b2995c2ca58b312651966a99d8c74353755e86958a8ca4c74354950e4625d2b09ea4e769184995e8647b1e171f)
(br 102
(br 88
(k 8 18 0x2af3141c0db0b4cd361dc7d4994659826e2e9d90b24cc673ac696cf49d9ce8ba8ea6c652b3289b24d034547c29ca314633a329f13f232cc93b193d4653914f2b41da62733d4651f96ca4514994653550d054f86f24d4397869a869f1a77b126b34ad1f9d89f2668ca6d438bcdc9ba8a8b975514a328b2d47d299d975a59195854526b2d9991747e062cc9f40d1791a3c295339891246a3ea1a8e73a4650c3ba9e56cc51f465261353bc2d3b45ca74dce741d194ad3624d1748d1e24d234ad671b)
(k 8 21 0x24c974d42449749c7c4b9270b112359312443b8269e536419229949aa47f14a5492e1332f45c8350d236c921444911363f9a69191246db21a691cc4814b65299499313a51104997f1b4a449c5c9751e624c49522502638c74ae2299858998fad418e52afcb58587718e39a6526a310d2548f52888a3e98b1d454152906315d1148d8e99858734cd0348c25d292554598c2c0f23ec2d23639ca993d874c8414cd3254773ccc51124418c890309e51b4452d97a8e9b6391e54a6526a72168ba46448d912118e16a745c1bc658594e90a6d4a4088da5a3faae91a7a949029949ab4548a191a889944690a8f4988d34d4eb310526d26136935a89326ca35694a2b54e46b9c328d2688b24791a395323e9129086348d034cc531ad2214b3148491548999e46b20c96946989cb294dc93225212055a69847a1a94a9cad365669f))
(br 77
(br 133
(k 7 14 0x13b45e4331049903314ecee57c9f4bd4ea392e2665fab72d3962f4508193e671dd1725e6225d179da3c294bf98a8e59d4e0934cd625294f311d253c64ee4b896abeada9a99a86a2cc62f1b0a329e629d874a7aa79deee4ba2f2909ad0ca19d8215763a94ea51ec6c9424f48f2fd052853293081538ea4c95a88a7e6226632c7)
(k 8 15 0x257371dc972ec0e73195a06ad906999a651c31d4e7318f3334e767b0e908640d0c534cd035399231c814a4d9568911fc7929a368ea82a7681267290a3aa53b244679994781a3d624cc86a529d8c6a726629b1c7741d769f20e18d4e478ce19d3346c98d0d8e4dc810ca8da7a39a9c1ca56cf6ee9b9dc5a93e0f25fcc5211954352942c718e31cfa50a33079d8b390a295292791b3193ea7276998d798c83a1b1cb9a7a999de5e930a328b4322c98a5f1b4ac5193f3b5d93111e4f4e73b2771b2b72b5894b4ed2b94b9c5a95a2669ecc496c743249199a8f450934ee671b58812c9f22e629dd6d2b4f496a369dcccd35d9334865317))
(br 142
(k 8 18 0x2245e87b39c9f5490a5aa9c9091e20e98d1d5251d6a46c8dcc6a2b11526896a58ca49c8895496a58c7c4c9921d4655896ad915134c549ca968c72b6625a9a69aa233349888a4e3e11b3890227b5198aa52d44494c8444ad576394852d54e28ea8a0e23c894c67a4c6528faa449a2eb55891f50d1b28699cdd296ca948c95a9ba9e28e9339c9f5392350d6534d174ec4997e97a8ea7a2f1b21a69a37335d9474bd1712f2fe6283a2f1b13945e8f375886324c9945c53a3c2875122d7653b1c53a7299cde7a0932ecf46b2fd1b2049da8699cdc5fc35b24cc499cec74de3e9108fa6669ced033d93312e8398ea7a369b8c76ca5299a3f3b4993347d3d4a5ce1766ca6e72cf472cccb5464d34a62e73)
(br 157
(k 8 18 0x10b2a535214b534c264d9428ea5a919484e79a9cac71266392e538d98b9ce72c6ca8a426c9cb37162b2902948e54d4859a6539b28f13522d768594e6cb1c2d4a94b52153e166ca671b26a549ca6cca6623652d24242cb324e5a6c92d225529ab1c284e9908b1344a196d143a48972a5a55d2f53da7299e8539b285a2e8f25e728e52deb0c85354bc539b249cb67ac70909a24cb1d5739d179ea6b452631ba1846a86365519a963858a32fc894cd6354b1c24265499cf1b11a9ea6a2fd3d54a17298f84d49f73a2e8592f4f5395392f4547c0fa5725ca72feaf299594514e9ab1cb1a5a2d5462d4971cd7e9eca51b088a35352a6aa93051d46528dc7ca18384c52141d5269a4c5496a948790e949a861dd2b3a546a92d4aea4a0eb10854689f265a651e86a70b0932939aa2e54899525174be86d91212d4a949c7e6ea5)
(br 167
(k 7 15 0x9ec8d2b4d543286948aba8f5129c4f9fc52b4c6ca53350d93953e3968f4391cc4539235da6a99a8617745364539b2c72ba72ca51b98d7c9e92995a6aa38915844890345024d624addcee5f94e4b94b1b28a9e9b32998c2c18e9198a52e70909b212a909dc9729d3d48cc61673)
(br 57
(k 6 14 0x29c4a67a25e5625ca731c4f65e31d594153d99a3e958c7a1a96630b2167281a72f4cd4398c2d1f41d4a9326e99a1634d2913d52c2e631723e2ec931d48929d1f52a52e7)
(k 8 15 0x73c6d0d23cc712b4a51725ea3cc5524692f29d45a19a64a51b18ea3d1616a50a92d49122d175894346c5f5d94e2425092258a533d8591739c2c52f8caaa7290b5fa7a4b05f5d9b25388b896c723d2946e1669a945894e6c8b127d227d98e2c96a429aa5686885a32294bec724c72a6b61176959b30d98a6f5926a4f51b9489ca52554d4d352c83a531b22d7627a83aa49122d628593d294af89199a9647a36bb12a4991646d22b11cb2917e569622a54ad947c5a8c72c65a2c68a516366c94517a9a932c718f1b48c2c1e48b589b242cd1394bf489f663772164d50b4a5264a54e2be9e9d2b0aa4915883647922d325e9cec70c9126afac616919cf1b28f371b25ec3418cd339d4e5496220b0b4d5430eea9498c76ca966363)))))))))))
(br 129
(br 155
(k 8 20 0x5358341496a32828b990cec9f54c29565344b19d8a29a272cee329a82bcee42444d12948894abdac62e15b58cb5214d6a73d0265366994659b34c9344bd0e52953e8bae4a88b58c94d9a9a6c358d1c2fd4918e6497e9b9d9722925cd45351a64da6b2161bb41365aced473344db0e424c48b30e2ed90aa96a9b2944d96a529a64597a93a383dd1cc60d7335273b2bb1622c6b17a2e516599a73b0cda39da6ca7a12a5696aa2ac29ecee4282a6d3e4ed5b51c9b5258ba9a9c13a72d0d7b8b8aea8a9ec652d41586a9cccac932b2ac2aa93ea2a9a3b66a8c8d1524529a23456253cf4ed186d99dcac6997e6897a5c97b4ec939e84dcecc94d4b9768a2a9a9b5654b55457a39214c4aacedb32f28e9c986d59a31f)
(br 143
(k 8 19 0x30d1942d43045afc831eca728dae216bf29d4a5a966a3842dae43aaea3cc52d4e45aca56b86323d0e4ba0e99a8e9ccd519618c32cd9a68859b0ca93359e9d10e27aa390e9caa49ca3535918cd4759e2428c9434b61854a42d7334a30b598a425668eb1b16c385b1c19b554b53d0c73ad66162666a8e93525a9ac8d0e4c51d217354ceee5984753543aeea32ce8e5ad595dd2151c909ca51e5b0b1ca5aa57190b12fd3d4c9572af2b41d4743cd5862d51d1865995245cd59eb923a6689ea9ad73351d53e5a4b507a1890b3466a425199eb94759b17267a2e6a9997751d4d0ad2fee63fcd58753)
(br 149
(br 92
(k 8 18 0x27c97a77454446194e9790e7393f350bad453b98a22a49ca5653b1a643a77211864bd51274a54c97a43cc68a4ed432b2b7acf455265a53d5955d515545f94e58952668f6d79ac2c5154f859cf5b06995259a94d155676af8a54465e152a7919ce157aa9ca52c2d864f8a52a49f30ce79acf44452d4eeaa5649893b2f4ecc9a292d2756a13b512a4cd4b4b59ab3c30cd7859ce88a6aaf99f3326a42d434d5512a65aed)
(k 8 16 0x4d55766a430b2d43366ad9167284b325d86cf26268ccc61bb4649ca5aafa4ed36535672c3394f4accd48ca66b3285312ce839676f4b58627661dbd4a1673d53d31266ab9cf4d46455e6259a66839cf35292a7cb59a3954d14da894e85a6642c87b7ac335465394b5ae9d0bf2ccd39da5e7396753473a9f836197a688a72944d962c92d45396a5899251aaa20ca352afc28521535ae536ceabb0cbd858bd3355960d234ec5eaaeacc2ce7216c39e85fa9490a0e9ca6ac3768c3344e7998b3166cd2f4839664bb0d9f45))
(br 151
(k 7 15 0x17263d14cd0a2c2d6b62c58e169caa26c8c9bdb169b2cece2a262d6ba2a9b0b36426cd385dcd7f310296c6c72f4870f6b9b3aa65f95329c9f2cf160bf5c98e2fd376757e173d4ec2b38b9e947366624f45755163ac2b797254563a2cc61614e5f9a731b59314cd17a5827d3669a16a72cc24ca342cb3c3afe7743)
(br 140
(k 8 16 0x3449da8e4dcc498a76549cf352762e65a19b6f276a7a97452e67a13a73cee6a4b55d48535262cd262b90e983a9e53d6745a396ab10d3a28b99e8b098f752f4a9594b52e4648bd27ed6a6a2ea3d166235c6497b4351e5a29ad74ec5f9724d9064f8d727d1f4f1ae669475751c6ba8e63aaf439ac2c28ab12b59a4196a688b528cad42d8e28c9b5c89f24d6626c1e4e74e9269dacc58676a2c1d8631ca320c58b0cb318641966b96b9452e449b1d7b3304dd1ef62425ed1eb628a5ecc4a2a8eab9724798f354b61629eabc2c5c69eb1d1ed61cd4f13e9b56e662cc49d0cbf4cd7f56c6497f6110a9a96a59b1cada0ebfa8f459d8bd50c63a8b3b5ad336ba9ca289da9ca2acd9a52d6710ec78e842e8653a0c8b26a9dacd724cca3a42aba9645a76b342d86cf)
(br 131
(k 7 16 0xcf39cc351ca8abea18cd344c32d6c2678a92d58e5c951a2cec1875134c5caa4e59e93ba2c8c61851ca734d1f5316ac7277458ece4a7a764da96474acb0dda31cc348e7a334c92e54552e8e1733b52d9f3514711e5cab656d4ba2cf562334c36c8b930d9f210edb589e9ceb935ccdad936a1858b0c9b56e8e30cc74d4a8986b6a6a68d15479d93b67cb46197a1864dd45432f65b33)
(br 161
(k 8 25 0xc72fcd32950b2e54728e51d726b99b2d0c72e4ed39e76af96d0ed9dadb7153ea6a394553ca28a55c99b5339c2949b336a65993eb08d7a28932cd8e739733b2ab4d51e433d56505242aca8f3918e5ccd49aa9a5e9612e49eb16b0b1e7618f0b364d3b59ce31cb9a38a28d727ede66d954d39cb796f4f4b3639cf3b13b42edf4796cc44c61673a6aa3a9f330a9aae66972b09a6a3ced459eab22c426d8eb09722e53da2c2d472c2d9989319c8cd35cb999c5c584b931e8e9988ba8ec722db21737b1a6b08c72e4cdba8ba91668dbc90aaf536cac654d612e6a272a8b3b0c78babf4b9ec744f5535ca3a4593d4b5394cd1d5389ecec5ca2d66cf)
(br 116
(k 7 18 0x11129d175f97a6397266cf491a2e9d8a794653ac2aaa969e97b5d2ee324bd6bd161653cc75168e0b14edae4394eabafcc92f4c7a8cc435e46a7ce4516160a553946bd26ccd34c52afcb331e7a76c842b6b93349b1633b9e93ba39db2d1174da9e2e4d726ea2afa1733)
(br 95
(k 7 16 0x52cb9126479775bcee24d8e4394e29cb921cc7b19452e44c97a6496258ca75bd2645c8c45c469e10f355855515b28e47452f54da5c2c85a9642ca321e46abb0c5c8bfb176f584c5b1e173b29ab0c5c9d93b48d3a63a2ed9096d6c63aae5989b34efeada4e7652d3112eabced8615b9da9ea2c852d858499870b2c29cd2d3b13b24ca5d3a9c85b1e462a4d342e2f3d)
(br 107
(k 7 15 0xada972305cc8d11a7a970b2173b45c4ed5b14e56c8d8e4ea2ed91452a4c7334a72f4832e616519235654d4eea33313b4b9235389a9a68f42c529434561845d1eb166955598568a521ca923491284ad4db6430d4a5699a54c2c85936a763852d3b42d8663c8c58942a8a732d4e9234cd4b22d3b277350974ce5b0b234a945d733d)
(k 8 19 0x4cd8b1868bd2ca3a2e96abe99a6ca38c7afaa62e6426ec4793a6894e9b13329ca973a8eabacc2cd5fbcb1d5355676a288b2be9bc58c7514b92c5234853955e961fc548feb351ca8ccc73ad68313b22cb9548fea70a79d8937384eded455868e9b162b59235ad4ed39885cc842e4d3a39a24d89ed14bd2e54f3185d3c23ac324e962a2c334e6211198a66c3858a3a2f1d09b27545a39a6aba2f3128e4993a51cd398d3c4f63aa4a2f334b56642c28ab0c2d6ba396b39e9eabcc54f672764ee469ca422a4d31452f6c663d1c69cee629998757ce755cc751c2a30b539a663cc69e4ecb9242cd276a68b954cc41bd624f9da5399ed359975445214e4a39ce31d4739e7642d478bcc498ccd375b)))))))))))
(br 133
(br 143
(br 73
(k 8 19 0x4ed43222b8851d63a899b055c55d534b598905545695266a3368635ccd0c3a7ab6a5cc4619773b213432872db7a74a70a19cd7a2dcb14d41b67a96a6aa4aec5466a96a129d0c95666a816b97356d4316291a5a812759a29c7293a5eb5e77530c92fcbb5de763245cd8f9dac6bf2ecb7988cd2ee5a61c6c35cc33365a2a6a18d6b1b5ccd2a6a1c25599e8a9a86d730c8f9a94b4d54724639cf66224266a9251a9c7123cc3b1e7714a6693a5aa42bf175296428919a47c64274a1b9af654955596fea9ac73d9db1c14ab14f4a127ae54b4a9276a5a9f216b93b546122a4a7a7b099896a29aa5a9e9ecc5212c59a25cef2d443aef6731d8729)
(br 97
(k 8 16 0x116a590f572964bd9c29f055356d4ae62544b15a575394a59ea8ea19495a4a7a8eb1d466a2d2ac95a4ed63a89674ae9250cd459e9e95cc4a6cb6de9d1314b6aa12f212755158e6a4d52d729314b56a19f35242b5296fa4c53b53c84afc44583aaadaac9839aa772b26ab8a9aa4a9767b78b5a8eaccb54f4ec51eceb4a9eabab33dc5ae42ce8cd46624ae9259d570d7286c6b4aaeb3a432ba69579e90549d67335215a49ad5d3d19a9ea425bd369e16e91aae8b3bd67a5a772914345a92a58bf4b52e25aa5a2e8e25f1e51d3560ece2fcb15bc6c359768d8894e91b509320fa4c9425f1223e902509ad46122a38bead2dc1f4993c85ba25291f64282a949d109a1a8ca11464a4874e9426b45890ae4a135cb72d52e29691a868714b29499b9aceb5d1d1ec7)
(br 93
(k 7 19 0x13a53a444ec2495a9452962d713b25b2755d771bd4f51d4a31d7a5b99e5323cb92a69684b6a6d758877678a9b5c4ea0b095b94a73096af4bf25ad7a993a5c884d4d9e83043923539389ed4d4721d2b52e125dd6f21ca751cc79d972a309d4a52d31dae4a612325732310eab89aa9296a94bd6b98e1625a94a519cc9d31d1b5b99f43)
(br 65
(k 6 13 0x5b92b0951d2723c529424a92ed72449d1215eae427511255ae5c922bf33c52881244b927498ca59a28647a5309295311cab92457a117292455350d9ea3)
(k 8 19 0x529aec7095af4b15386bdcc876397e678a72524e92ab71294149d534876ba4e5bb1cbf33ca7532e42e5315e9532756e105a9a52a71729491a82932545314eaddae2e59e0a8e9ccfb9ced6b56c35e429ed4d8e7314e0a53247d28642ac8d6a595c87638d75f882a6a9d31d1b5b9621ae4798e732fd7267d0c5b884ae57e4c50950d8f231a25e98e4d5494f49d18e4ecc4e54883c9a2b5a866388731d1e48d3b94af49498e4e92ab71224aafcc98486497f534c49d25a88a7a93a6a484d1545114d49d9da62c70b56898e5fca54a1dcbf1355b9cc29ab68cb1ca58b5908b52b5a252e6258ca44c9629d6689923cbd11eac9d44090e4c9625ea775512d50d3b4293d849da4b53a54a948ca5ae5192a190e50943525598c9db352d572a3)))))
(br 149
(br 148
(k 7 17 0x13d3a4b1a8a84a9e5d89ea42d31eca52ec976b9875728a90a12a12fc25e7496b51484a12c4c3a292f0d7a8d56623957f9994530d3148e7a35d312d4c3a6af430eaa16eab9aee930d3d4be8aa68a330d3d4bdcb4917e30d5766a1297a42d917fc38a32ecd3ab85d9625094ed36b9865fd575166b3b)
(br 162
(br 94
(k 6 15 0x9eaaeb3d454d0a52eea30960519097245aeaa9865cc842ce61a8d21122bfb5ae228d672a4bfb29655c5899e8b3922a335cbb9796b2de9b310b95548990a9aa117619ea32ee628cba4618e53a572b1)
(k 8 18 0x2b2bad84b39925d4c9669d33146498cf44d53d55509295a622d4328d276799224252adc8b325ae21d19534cf45d764853d61d5c0a521d3d4d6d2ace858158843993672d7834f55933ea232e5daaa7119a4e96a61ac6e22b2875c4b9186cf9096745ccf0bf2eccfbaa7a64d94b193a5d6cb71988b8d9cb3d0cd72cf31a6cb46496aaa9325288494a5c94e43a147749d465c5534b562133755857145d275f8b1585095c6b24253197a7a5c4c933d2774d242ecb52c4c38b8d326cc34384f96a45ae59e30cb12d5323b561265354c4b14cd65a68a32c54d21d3a74a841dd625a98654561484a13a54a5bd1729a61acb871466998757c08e929ab0a86b298697b5d575d975335592af094beab3b))
(br 169
(k 7 15 0x5cacf4d55410f8745d592eb579d96b5357559e4e2c5672fd596bcb44ed4d50e5acd1dab0aea1925f99e6cd9c969ca6ca864e2857550c729b24bab3559da9e0875dac49926c972b2b732469afdae35d43554d966cd42e2aad0e5a566930906696a67db4ce9af3b9693b49e9a1b25e99f43aac849aa86544b6b5c5caab59969ca1733b55642176732e4a117a5bd0c5b952285765cb5d558492d5c5114859b3d)
(k 8 17 0x1215b53359519243310c37299a264cf4edb3352ca6ca774d21274a334925a53e4233d3b8493b668566ab21276acaa32d534444bd285599ea9a9127a6892d53d3baab34ea4b4bd328a7c84a1a2e54a46accf4526fb4d1239eab6a8ab2a4a9b2d4293d24250ca15267b0927a28d3d42a4257d6d5be76ac9632d2622778996aa54a0c326ebe9da473d5654d524a8a425a676aca92a6cb519729212929dd34e5052e2d559da66a1a924c55750e9b2d28461bb56a2c235ccfab9dd3b19a5ac447296aa113b5b6df2d9aae4a8911335ca4469a9e9513445b56f53e2367149594ee9d986d750e6a2fab2a774d29ab7a6a9db34a95466226ae530d315086199e53cb74d90735535b25249da92489a2889433d4c61222e9da94a12d5352b288aae5c569a193159cd726ea29993557e936f5365a9d))))
(br 140
(br 107
(k 7 12 0x4b4a88c72e59a2c6422e4c75265b751592de7a2de5ae51765b97a13a6397e88a7b5d98a5b6504ca669d31d26484cd3967688a9296cd4a6a5aaba929da7a30cbd2e53d7292d9a99a58ca4b08b72ee6694a5a5952d2e662909575253b2872d5893124454976a696f212c57b45)
(br 97
(k 7 14 0x446ce4fa1c9119c972dc8b088a929aa1ece4d545a39164a6ae4ba3ca299a2c365524a3cecbd99aae5166a28b3b90899b1d3525545968b133652ef0c746d264d692909459d9995165a242aba14994eca2aaf2d2c44393e9da2e63a4d1e2365da4cb95252d418b928a8f5ed0c88a929da422cf4750e5a5e8cd4b652bf)
(k 8 15 0x56d944866b3b21452c834cd4753d6b1115d5aaca9eaf44f57a67d144e99254547b2a2250d479689eb1d170b563bbcb0d6d2909d49946bf9d8b12ecb52fc6497e67cc68a595114853ba7a6c96833e7641c849d4b5494466a2873b162a1cb432cc4bda28518ea5db24bd53d0a2fcc727ccf5a94353c8334cbd72ae451e5a27e229d9464bcadd1d3d4a496d14a3d5d3b5393b276aba4ca3778b727d3b4a54513a8da7694a4caba8e9db4e9e18ea2cb48da2e29d8e4ea4ca355c5ba0e8650c34ca34ccec5c98ea7c457ecd)))
(br 161
(br 116
(k 6 13 0xbd2fc9b57c8117ad72e4cd46c2fcb535eba9e972a695735e8b3b13ba286bd16468dc153328a8d91bb2972274b917f452d69246e762e57b31)
(br 158
(k 8 18 0x5754b4cd6353d4554d2324258d5948ec2546faa7866cbd334868a19aa2c8517a9a4c84a665d563988aaa9a51c8490aa254a9ab8cc52f4cd635c98f2bec7c8d3331f2f0b1af97f17a285d9165ca8e5145cc271f2145ea6bd08bd166299a6ab4ac765061d4756eea72b1c32453946bd2fcb133cb9ba86bedc5299ebcae2cae1ce5a8d4ca3d84af853a970f4590ac613153b1c9745cbf35e5f3b1aeb28c784aa2295512566214e47a7c27c872dd365d9866bb1f165c5215456356c173755b6425b66235ccd30ee2b4d7d671795c71ec1971b3d968a0b72c4b9baaaa5d68aa3ace142ca976d72dd6733cb9b6c84c3acea3dc4d12dab3d46a72d2a6a886b9deb0d146bb165da8a6799b530e5b08c935cbb334cfa9ced47909472c4932dd532ed3b33ccd8ba9e9aab357)
(br 152
(k 8 18 0x9321442b642ec8b5f936a79a24f94626a5fa8d9725b6725ad74799f6f17e669955657fae89d344a333d7f146bf99f2dba95d4297f184cf5aafa27cbf0b74d97e67ad69a17f2d0cf96dbd7db294d5656314ecf28d495953b9ab1ca8aca57cbf5c429cb72f57e66d94b7ceeba31c5ea9f7d2de9a59cb758d5d5966a2ca9b2d59f1b142a7ae251a7667a9a1b2a78a52c4a99094395534cd33ca34ee6a82acb6114a5a91b2748517eb5a6921334cf9aae4324b127551a48b894a64e5e5a334a328505b28b548d650649af67bc962b2e549099a58aa25eae4b3986cfb982c72a5caa267dcc8299a51d96c20b52c72a51a4c4cae2a6cb46397247962bd5f85cacebd266a8abf735969f45)
(k 6 14 0xb2942a49b33551c5ca931b55d3b4cd172464d51b509b25caae19b6126aa6b1cb95151b9dc84534b95164309185554e2a88bb35cb7324c313e5ba9ab99094233521568bb28ac34ed7e2fd3b335a32d))))
(br 167
(br 158
(k 6 10 0x444aba6a88a762a64291ae41ae4da4c5fa3cb91265f97266c46435314724353baaca50a92abd145a4e54ed49bfa9a484b1346af29)
(k 8 17 0xb951419b3b524bd61945526a72958c19a93142c39aa8e88c8c9dc6c94a37331115458691a6669848c44b8a237d10e4ccd44d56f426234d4ed054e95553488cd4d34153b596c2524ceaf6cc9676ca969dd544e96a59db266cd4bfd748499a99d36525d4a952d213349dafcb759c6057a4d8b7b999a2ddb29d8d942623551a75f99a5bac6999a62dcb561d3448cd330d7e668bf444c3326cf658d84857aac9365aa768899b552a266a4254943355c90516b51d4d57e42b8aba51eceb1af42ecb15e92146d27731755cd675772a9a8b097ea6d9d5d93d94a5ace59e360952ff2a5cc8eea93d268b31222a6a4e669a6544cd1925ea2293ac35d535050bb2d4bf2c4cd2e6469397b45988a494e5694258aae29da6127a2d257e55e765ca742854a5c936b51ae5c94a4db9498a76abb36522773154e42e9))
(br 158
(br 95
(k 7 14 0x3349199ab29134542551485291462eb21b08a330d2fc5a8a0d31e54b21a98c3514b124d3594cec9089dc85095ca8a486a653652bd25e9aa522e54d4be13490c758d295667691951a9890d145ce8eb92432319b53ba9512c4d197cb497a4690a5a52ca348d8e176d72433b566a711)
(br 119
(k 6 11 0x1312625c97a66c8ca8a631155c51d7f4ed3356d8e4eccd35d51a9a8b2d18ea2a6224cc39dc842f612a2a6230e7729)
(br 173
(k 7 12 0x25a2396e889cc94a8f5317a63c8c438d15c8d14899aa3222264cf29572262b9295535bb4c4c5236391e9316ea9a7688894a8a45aa6b76989d4a48f45d2614e4e9529363b5c9d9494ed2d535114bee649c94ced4925f2d445462e4b735d06334c923c96a42c7498baa232d4a6a69b)
(k 8 19 0x96aca9b17a9aacaa325ab2b4c5894669c446994757262668b2a955996a2333163519a74754ca28a4cbd2d4cd534858e47a529324252d33a2a46a984cd8ea2cbd5152d212c690c8c516475349831e4f5f48c639732f53429b7390d4d335ea5231d2f25ea5aa7094d53328b29a485ec9d3548d332b2a6a4699cc6ca31d59162b18b125eeb532beb1ab32754463aa6baab33317256a5263cbe5a4d52126a2e4a924e436102a6e650b1cb990869dfe5a99d4c908bab2d14b1987290635da6629da661e2e764ec731765b987274b46992e51526c5cbc508a9b4c932956261ca6ae54d0933430d674cc85529325092284861abf3b59e4266b1c48a428499a9aae622d7))))
(br 116
(k 7 16 0x2ce6b9cb271cb2f46c26c9f97a670515d5b54d2e45890250d153a5a8d7295cb2904da66934ed4d4e9525c90a5e888a769d59485554a92f6ba17e9d13b5fc6c295235fca4ad2e4499469b5a851ced9a654a3d942e5ae7796a2b72352ca8cbd275fd245faf68b310d75ea7721)
(br 152
(br 107
(k 7 16 0x30d5b34cb39a73352c6caca2b69aced3352ede9d1364d52d5348544565498e649d4b6189330e462b27933666c7133a69234cd2fa8973a5888ded5b59677610b1aa94a3366ab91524d5652fd2f6ca123653b66ca4b3a925f85893b7397a963354b53666ad861dccb1ae6adafe4612322d4d52d3349dcec248c66ccecb45)
(br 119
(k 7 12 0x18e6128cb92b65fc4451aa282906d158417b4d52526a8c6ca8961a2951584b0d16b628ccd30ebe3468f23161518a3918aea13112f5874b2bea59450c996d1d5152c96aca58a926c9734d4d8b1564cd4154b68ac3330e65e85fb777f56d4768d614a52658666584bf2f5873b)
(br 95
(k 8 16 0x2b74d2534914db3ac34506931e5a31d7a6cac218ea28e22e98561498b9584c78889358c83518c72749336511586b7470535515aaff63499a71b28ea289328cd3a4aa228a9328d7a2d5093362224db32f24ebba5e2f4d949cb94468e36eb094e87126c728d27444a2d1eb6236b1d26ff23056ca56a52863ac29348ca330d6318e5caf529aa8cadccb90c74cd244198651c45299a95b59c63dce9a4a4bd5854d16b7356d23a2d2cc7b0e5cda661973b7ac216a936394694b1634d6145eb73b)
(k 7 13 0x3b88e93acecf31c97a4eb719e5496e6c93a8da0c3bafe4fa76a384c922b5594734149f639929312d44722b296aa30e64192f5d8b0cbd465252d5152f6997354549445261276334d518d951334baa374558559446662669b17aa31925195a9334e8e5752d414b9a5b515846396193a5f4d17263926b0d1c58d9f2ea63c9ee624d36b0d16b69da9cc3))))
(k 5 9 0x28a6ccd51146d171aea2ca46bab268cb45fa8a8da0b09)))))))))
(br 105
(br 103
(br 157
(k 8 17 0x13d2629ea3317232a71458ca7a9aaa72751c485593b93d93a8e1733d464b54c4935392751ca7077bb94ea3cc5375b1165193e76a6aa388713f2751d365149b09aaaad6b954d1b24d4f4308b284b92d54e17ca70e69f27aaca427714e3ba2d66252aaa12b3225464981f4b639521889163bac49d2841dd62a928c88a9cb924d3661cdc112b9424cd538775998654d3d16b526b6b2a7b452e64e13a9b30cb98b8599729b30e6f2b)
(br 149
(k 8 13 0x1452851b2f45996a5897a4d53d2ec8697b5f1775343c9c2cc59d5cee24eb14c521969311c52d204914289cad6adade9d4dd1b88b34b190e938a14f4cd5989146d7a5dc243b93d8ba6e4bd53096b5aa76327aa9e2d4e3664bed69aaa7635b96b54d2f5d888a6a9ea52a72ed0e5acb352553545334d53d93ae44b4a14462e9ba4e445291294f62f3128a8ca7a4ac9d622d643a6b310de4faa7275d899aa29ecb5492ab1122293cd5729b1374a4d62ed111426b438951726b458fe1729ea5242a845a97299275062d4874f9111a49521436916a127d36c3)
(k 8 17 0x41c96aab3758854c1d374f52f5c89b9ed669b13630d2783aec4a4a1434b32e50729d3724d2f4da4f5b0a324e0e424931728b5397b56d275991d4353d24296a6a589733730c94a4254c1c934d893acd77531ac2e53533661cc45caa7274b4931736b4596b24c871728bad8a124c5096e8327cb35d872a7423986439764c94e5497285484b12a28ea424dc9d4e56298cb498a1a4e8fe244754d57243a845da4d37432de29e66a98a3d15092ee5396731ad89092ab73a4c5a8ea728eb324249a6e6ea194729d532f51d335098384d9270745d314dd871b)))
(br 83
(br 73
(k 6 13 0x652b68d8d6570d63e9cc8ea229ba6297a8e51d334a55b9d8ed358754a50d21d36b514a48a12668794b545244814c946bf22c35c6b206b64594284a36b7)
(br 79
(k 7 14 0x3a933234ccb12dc87109af9099793d91cac3991e4084b4ad3a948318ee948e63b4ad6a14b3720452ca5633b28650e7688a5628f452751113b524a14ae8b274352250d1121a88a463a43529444a12a6122050d4a52d2851152aec529a25492288942295112756e58a2c4ec9932a6e4c4e99483ba22bb40a1a9b)
(k 8 15 0x1a45aa3711162979165b12b35d4a96aec8497e5d9dc46c40a625dcb45dc4488ae48f2d4185239ea52205763e99a2ec7d5aa1445a7a9496aa15285b444769a4772461cb3b48e7a2765b46c9b1ae8eb94c899236958b91cc7946d29294ed9d96c40a37112568d8814a51b3b67677285628713306b59c8c16e463b246775ac9ea6e94a1b53ad84f65a3b90b5328e4b67b2344516063afaa64c54591cf4275ae52a12ed20453ebea9ccc9ea5e6b94290ca65654d434752b25a90b5d09295111ae52a85760bf84a3a669cc6697e90d3ca9a4697a8e8741636b7)))
(br 73
(br 91
(k 7 17 0x4f5aea8a8f734cd230bb6b8ec13d43646999dca99ec5b22daf5b27a17f8baf69bab69eb5cc399942a39166b089465769b91699d0d1b2fea984e97a84a2e861dd2d2554554d4322cbd336b68dafca997ea1ab68d93e83)
(br 93
(k 8 21 0x14abf23cb9ab62332f9982849b224852fce64e903534be860ff5350e9e2b6a1a9f5318e46275291bc9b9d82ba84bd17aa947b5c6194a4884a54a4091f3b5fd1c294b52757e549124189d1c4bd2a4894784f4da1c4aa324490e12ad721d0621aa1b5c6f13c8727d3650ca1a373b5fc5c10e48a4299d3dae84aae14f4d97e2425fcc6b7772524793a50936d755e764f53355d3b8b83b4ec4c50d6ba135b919dc8d9162661de8cbf56d4323e4613d48d1161a3e8f07)
(k 8 17 0x6b8ce43a6c6b13653c894f5294de7635c7d4c537466b68d8d67708f41c833da864da36459234a419e6e94cec2b90e4aa2c4f666aba6ea19ac96a53071224e9029b46d624ed0751b0c275361aceea908f51e364ec8f53c76ad8f621c8f3590645c8d9339b8e68691e6714a8693a47a1d3626e26e9b55dda99cec26d3b99c5d233b81dd3690d3c4853635cde52236c316251c755b83ad44ed3961a42769222a2a3dac3a53128b37b988ba19af3b28e43a6c4ed376bd6ca190e9d9164da74988828eca4a3a52adc6d620ae3991e4e96446d0d4a62e4da0e4f11e9518d4a56d3b51afc9ba9e3ba0e99a460b7534bd47ad8d72fcb141d2951d161211dddb375154723d33097b5eb69cca6761de98a3297ca4bf2c636bd)))
(br 118
(k 8 21 0x2a49d12a12254ba52d25b212849559a944893a991424a81fd474cd228c8ee4c9ec6f59af435cf645a86529422449d59ac4b50f65da3c549625a85d9ec572243d9fc830f68f5293abf276958ae3b9aea314a4c9175896a45c47cec772d45aac42a5179dafcf69b04aa1aa55d813ad73ba861c536bb588a522c992548f4b4692749d9dc9ec457e095a92bf5290a5a947292850d23d1b5ea1c5a976588bb4aca1a56bd28ab14de4e4ac95a4647aecb3848b38ea7c4f946888811e4912144de77115285f91ea511e959069f28d7a2529ba149126f114e92d11f3544495c852910947a533d43537508a126d37275624ad378db0c252a90ee9d1191e53ab1252a14444ac85ae13a9496250a2290b5e4e24f2b51d0e2c521444b521e3a10aaaa84992225997ea52561221aa1a949d2c4a161909474c346636b7)
(br 88
(br 94
(k 6 12 0x4ad1b07b1dc87488874a952bf043a44a95f92a3ba2c25471399528d91694942bb1de9d8eea31464a88d9ed22b32529f)
(br 80
(k 6 13 0x9d4e4793a9ca4a8e53bc9b41d4a5a9ec3d936a38ce398674592ac31023d9ca4ac4e8f2bb1edae6194ab71722de521ae8e8710e9f)
(br 136
(k 7 13 0xb3cf55b26d070acd44cd4ce5683a628ca04a389f2de664be56ad94756e773725643a0e4d9354b5379389b618b5294e54dd359892f4f5474cc5f9cb5b4de769d29aa389d96f514866a246aa5752d4c54ab92771b)
(k 8 19 0x45c5f6f0de519362fc4343d6c43947470f64d873378a94a4b926d0ebb04cafcbb439469b9165713651ccc4dd36398911cd669f0bf1f50e989ae1ed3a548328f65aa1d322a4a54588b265660bba2b0cd74bd5b102369ec4e91640a1d3613245afc66acc4ab5c35d39619292ed0e9b2d85b2ec398732da7294a6d3f2d0bb2cca36b8d79592d55c6f5c84aa629ea664f440c8c4491a9ea9290ca656a9b5d3712995a36cd045b94654ca4240912469294eae56e4ac53d535d94617f31176aac1eb6778d72e6572346d0e4e53725691cf4525536ba4e3da369b9665dcce2e16a7b21d362be8bcad1d25694c8d3e0bc26d3a35d0239972bb12b5d9325193e5746c95a9f292e659e0c58cf6565232050e4fd6c585554a53e59ab6a79af334de7677))))
(br 78
(k 8 25 0x4bc52a733d1f4e90bf21c8b5293e5db444ed472e59a5da7b311364bc9b49d3735c3fc5d6635d0715d174b4875d83e976529e4b913681618528fab3205324ac7d30c8714a43aeca94f88d26640b5c288e230902b35ba141f4d71948953d3741cf62b8fe458bb4b5364797e262792e4816190e468c32fc874c92d4ccbb5b8cd2248723d3e0b32248f21d3e4694abb2fd22690318fb2345d665f95319aa2cad1b11b4e54f6686b6bccc3c8e33d1054f5aebb5b845d3b48aeca92dd3e7712b4dd355293b4fa0e4ac9f4ed864acc35b90730cb75d8cd16e5f9373130c2cd335293e61a6f3b4d67b1109599a529e93d2550e0f694b5cc321d6ea1)
(br 93
(k 8 19 0x8f0871ed0647aa445cf6b3083a62d73da8426286a46a797f2715c24676a792915e46d741cf64194750c4adae57252bf8b8598c238a146522c911ae97a244a56551e2e8337859c5d36204b91029b10238cb418d7e6b93683c446ba6241af4205368543a9447887484b5414954d8a3a7a94937214149552891a36a9d1d290be4d9234453547cf542c30a4d1529435dea7a5624673435298b8c34a4a14348e50d3b49c94a1a5091d114d82568a88a4429a9ec326c4ed11489864ed114d91d1e1224f50561a3cae2050d4444b69e4ed5f30e86224e92a48d4f64688a3d0e45d292c2a2a533b4ac4a9d294a429e89159a57233ba7c11a4ab5c2490287548d730d420e29090274a228325425506a15293eb7)
(k 6 14 0x46e5a9d9463ca944ed4922c8552ae4335219690aa914ab52844b53b22c795296a518a34288750b0c0fe4c9068691ebf5296a35d5250af44c8e9529465090a214bd95a36b70a16196e9f))))))))
(br 141
(br 97
(br 95
(k 7 12 0x54d074dd3b12688a765ea0e51633471624e9314acfe21d364dd2b9a9374c52b5bb644d97a2f53b8c96798a2e2f657290b2c2563a3a0a9daa64ed054ad532a67fa1859d1d374452b4a5314ee3211659aa73b2a29bd8d311fe6a53cb11ed2b2cca7a6aa8ac7534c56f1f)
(br 91
(k 7 12 0x4155326666a0a45d534dd0c8ca0a4c5194169eb30a145c994a9299099a4388baed3612a7f2a73359cac6c9124c8b3a5a4282a56c1cdca192d285354c52a2574f4d531908d966a0a535292652b415671f)
(br 140
(k 7 11 0x4c52b29e95c7c5692e5a96653d31395452eece95262525654ee529a931a2d2c2f52b4a9074ad5a33d3659c849496a4a49159b34484b53363e316a1d9c73a2d1e19e5d98c932549d92233a224f22d369593551566b1)
(br 143
(k 6 13 0x21d2125659ac505111a7a6256a66426a621d4f9596682a6e7f0b14258333521a3aa64e505166a6c8677431072e5212b4b39d8feb1866acea89676395a6335)
(k 8 19 0x11f3911e8299b334b4a11428299a67a66969729b16a529425ccd45295a515625da6667849ac44a96266a0a90a8a67a6743388bb33c31e86932844a9421b46322c95589455b64266890aab4767cb467a0a5d927291623ea526694282cec4a905a8945a1ccd36295514b45c94a4caa6a2a6767414cd4847389b49ac441521a2a866b0712e66a0a5ea9eb309b1fc45d36a5b3cbfacf511658ba9b332f6862be5da6d43a7cc449a9a2995a2b5054ed4d59a0e51d3b28e9dacd07a18b114d436a2a1d2c6ca8a67a66cd16d5159e76aa26cc849dc15361b250c84cd59d0541c56a0e67e0e6b371112852a2b4a19090e668ed365295bc73a22bb1454a5cecf2531716266ccd374d84daa694d8d092a694d160e2dec1b0eb3a6f632ecb3a9666b0745107319a876a229733ca1a23174dd672b)))))
(br 89
(br 91
(k 8 17 0x99204a9255612c4bf3445fa0a4aa5e2fce70903ba32a91186e568fa429111c4791b298a12308e2a2a14932053a27473468934b91f4ab34484cd6c92f53d05484cd2054e589da132508ee97b658e3348b4e97ea5296a7a425888f8ee94a748125c8366ae44692a379627693a6c8ad099a6b31424f29d344992c4ed10a40a12a3b64c6508d93b4679627694f425454d4b1255054e8bc58a6ea397ee53d8769624a8bd212fce5a98852b4408e298a125fa75269b)
(br 103
(k 8 17 0x1268b963432433713b4093b465268892f4866a56c97a422fa1a9ab1c4750d2b1395165e90aca99cdcb6a8690c5d3731071204b12a4ad4d840a8a568ba9b1bd0a20519445474d5220f633d1d1f4a93151d1f22eb0a8e99d0d37137492771949891254932154e4a52b47d1acd145222cdb1833bb8e61ed36a992d48529464a5cd5452d676b914e364ed2c54b5152151cc729e862ca99a4cb0d1ced44490a96b2cd4d19bc74a589ccbc54c1454a7721152adb366e86a3e4de5709)
(k 8 19 0xbb1da8c9731f1ac1aebea7054a94b94663f4705ed1d4e76cdc2c4a54ccbb29d474dced31cf63b4bb19aa6212d131c58b34c65448d51d195ea772f066a5f334153b2fcbb256d9528ef365114ed4750d627688d50d3b5ec5c50e2e3b52f56d4314abb63866c368e57d471ed2f53c8c1b91f50ca1bbce91de762873b45d472629bcbd362a77714aa1d1e9e8c91751c9a8ef3329d1f26290a3e56ca48b8ad4b94e3ba32b166852a324dac48ba8e8c99b290b5466763f8eea999b1f5f84ed4f52b1d4745d761428ba5f492651d07f1c4ca50a94914657a93)))
(br 77
(br 95
(k 6 11 0x1cc9951c8328e58a76870c723e7641d3b43a6e5389aa6e9dd8d4321a83d4e8e29cc754e5e932531712f4454354d17398a3a0ad945d0654d174a526b7)
(br 103
(k 8 16 0xa74251758c4359a2b43badcbb29e62932627498e86a0a97a2f3326286a5e9692f414e6508a5a0a4bd055393a50b1c64a624a93a50adcad49a424655199cdc58d262ab3b41667070ad2c4a1434b983d4c14c5c9a25ba62458ccc739d17d984cd8f5f121344cd2c63b473185ba42509771729c8ed1d2647545a986390751d76475455cba4a3a8aa8c8414c914655a53972cd2c6774304d50db198d332cab7a3290d0d9a2c4b75152f45c45ce9b2adf4356c5b9d33398a132b)
(k 8 17 0x56c6b0ed2d58f9d8b9364cda3aa6add0c8ba5f33082a652f999121d33b4252f485da948222e94dd214be76ed4a56a25283a0a97a4298aa54a9328ea9a6e465374aca94c4d91d2b52c4c94ee5e0cd22ced589314ad925a98c5a9edce0cd4c592ad0cd31ac4b52e483439294cd4351d53434ef087549dec92e64b533adaa64dd214655b54d43a3b1d26a713b2a62a77f51d875be774373a6650e2e109a388b13cc763d532c6768bd0c83438438de3bced47286a9b9d2f45d26bb137538b1d6c9ba3a8bac6829ac66a4273a6e97a0aa720abb398d94154545d2f3b4a72ed06a386c8fa8eac5372229aa72a4911589126c895a235f4dd4753b35054be6612945cee53cc4414ed63a2e334a199cdc99bbc94973bba66a3d3d2619a7d434a152d214bc4354e5097699caea614e95d7c9326e8c973471271754e86b7)))
(k 8 20 0xef29c48a4250a0ca3afc24d2d8397e24d338f8a731cbf1bcef45e873b14eb389352d2350d294edce979438b88324d1748c9da2f434392345cef2ca58d0d6e67cc41ce5b9a246a9c8f2c68610e4991a58d0cb7a79231d33b24c16263d1abec7ace63d0ca1926cf8395320c930a52d4c749d0d175f89314b1729cb777c7422ec796eafd2d4da19de8f91f45cef52e762dd4b98a524a54d47cef4eca1cc6424e5434c6ce45ccf9589da2ea55f8a2a932b9793b1fcb782c2418e97cec833da46a1a2e3248373841a946939c8513a8f94ac94391739d622a4a5c1d2b4bd9eb9))))
(br 145
(br 97
(br 149
(k 8 13 0x9db9d1128cbd0915c8914ecefa28a51e4e73953b3d4342fd6e778e72853d4e8a12f562214d72c4bd39cff291aeab9ce13a94a8ad755ce73f90d515294f521cb89ac1cb3b7bb4a9a525bc9f45d0d4a49493f3d3f84e652a8d54ac93f3d4356e265294ecd79ab642dc8741ede9aa762dd553bd4352d3d4d6a6555591632d4f49e93258a77355c93916ebf3354b4f65286c7c519164190e4f95f5146bcec9f21d3d4a66a8b86b0f28328c9f3f90d4a54528a86a52d720d6ebb)
(br 93
(k 7 12 0x7f2dea26cb5d2909d179274b5351fd1e49c364cab71727f6bcf4479af0d043cf50d1fd1e434c76bd3c6b9064798e43a769493b4a5059a841d4c8b23cfe54cc75bc7c58a529093b9e9454844f90f3d2c68657d454ec38a1cb14a5054f5219a84f52d50c471c51e8b20a51b1c5e88e35a7e4f07)
(br 157
(k 7 12 0x5cc1c83cf4498c7afe48c1e66b7cd427b614985fcf6de31e8f4312945971414d924cd76396f35e6a59a871f2dea38bf52d21768ed2dea297ab19e8c75253153d3d2e49f9992d48539949472a2c735d638fbbc524b34f666a3a8727)
(k 8 19 0x6b50c9c887a1c7ca1abe43a2e739fc5997e254a5565051ecb18fadc94963415314a63eef09397f3d436e651c9ed4d637793d21b5357d576b8ef49d358385eac483b64eda18b71424eaa2ef41e677b13d5b8d94464e5e85b98e9ae5c2e566a9dfc9ac34515294cd6663cc5576b81b25eead664f9fce731c5ba4c1fcbd5997f6f13557d275fd615993f3324f1155e9e10a9ea7248d24b12849caf5117793d1ceed3656f55e8651d394a44a4b943566a998eb718f4326294bbe3f4b1de839354b539485da1af311494e99a9097a9cbbca2a9307949076c94b2aea597e83a868b26a96a72a1aa6b731cb1a62ef8f898aaa56bbd1f1de93c1e676b))))
(br 93
(br 92
(k 7 14 0x9d444a109d2048d3d84693a7b6397e2a49d43a2e45a944690ee70aa4593a4b51d42887a28871fc8b5289d4b5219aa2ec90a33a51e3b8d62347f2d4a9538a74a4a9959669f08f2948725288a353a2773555517515224b642b1)
(br 132
(k 7 16 0x2cca2d0d4f151529b2bf35d290a135c8fb09494ea5a28c52afd21638d1284bda29212fe53071515bd4552686968a3989434c69629e5e2a57e6ba530d2de4eaba9ca5a98a0a9da531f1529793e4ee0e252a2c1c8fe1d0e4ee2e252bd275af2b10d276869490d6b8ad29511365299589d31d294163eb7)
(br 107
(k 8 18 0x1211595b4b79ea569ad448e83cd455298854aa75190a041533da9a3c2a282a62a1a6a9113d4c543266a1ab71f3c9b339131938e29ac854a2b447a9d7a50817e9dd454b310a523c832848d3cce5214d552c71529ca4241453b6495ada98aa521a8ca42a4bda8ababac345885e942911264296e4ed525ed45292ad145093d49d6209536ac4a1294a9a291750d5347821d2f4e57aa928cb315242a94ad28535638e94853d94a1b2d11a1ed1721c3ba4c49aa52d529452852d49c3da8637a3e529267112650a3e8d126a9588af9449ea72969628714b292f70512696c5d6e9d)
(br 142
(k 6 13 0x29d072f687286a7a3e5f8bf22d1f4385f94f435294f47d66c710743a9f6127a2ef518fd4c2f4d1a88912a5b30d13d51d160c739e873b286a797f0d41ea34508763843c7d5fa9a8b2d)
(k 8 14 0x2ae9f31c8354c366629eaa653e1aa71464e93d2754e588bd2c53b4b55347d0c649525696a4c5433655358906bf0d9b0a5a94a8a2f61b07166839d2a1a1a08b5997e53b1c29d8e9590e5f9069d4345fca66212b0714263acc6493a40a9c832a29493a9095296afe8a47ca1a3e2ccbf4edbc4f507639314d53b6116690a564e97e53a5b2917e53a4250d1676a521a509164e87f45ca196a8291f9a952c7055a892b9ad145aa8a99ab6549052fea30d26a38a76620773461a74acc5d61a74a434f10d416629c9513b68a90d0c524a7a293a6ccf44d732a1a8a2f4d986c1c88a1a6cafe4e2a4a149c286bfcd66295dbc4e64ea8a7a90a6a95d167691)))))
(br 73
(k 8 15 0x716ba8f5123e66aa53550c56d7f47ec67793316e2dc992958e73d2e9e09d1d8ee33adc94a724ccd4ef18f7b6b9ec1296badc9912950dae52af4ca16ed717c994091e0a952b5d8e5b05f669454f45b9de9d29699ca5aea19ac264b750d8e5ea2ca2a3e9497e5cd5b47ca5d3c4597f431dd8e5ecec7796e539ae1cc5f15b63cee2b6b777b5cd616e3faae7794e7317ca99de63b5cf61dd0756c6b50c9fa58c73bcb72fd162f46394e8d0a763aa4a28a763cd48f91e4f9ae29cbf63d0e76a3)
(br 69
(k 7 11 0x274a720ab114e2e63e29e56c912947d7253b1c123074ad1f7688f58886a1cb953af443adc5c93a5b922bf1625387f49ca75e95b0bc77a871f29d8e49d7e212231cc4e963275b91f29cbd17a40c8446ac4d11ad72b3)
(br 65
(k 7 14 0x2fc5bc7c5c95a5094a1de6147d7a5a97eed08750d725691a7797e9d16e6b98e21c773d9dea71fc4f9ac29cd9254e55b8d93b4a33953e4f4c735c334d1ad9ae9d08d2a6b60ddaea72f69abb4ef0bfbdc7cf63b4bf0d92b4a12556e11d3e73d6cd647ca136431bb4bd1fc1a25ec9db276a2e3ba7c2848131db2b7a5acc5e97e425455b8e95c99a21cbd09643922a73b5472b)
(br 89
(br 149
(k 6 13 0x7691a8fc35290d922e3594a9d4351f272a2a12909cb296badc6b93a3649d5ba2ebf14a84b4424562768994ee3e4253d39521948a75e89d2c4b568ae44f9625253b538a52dd0d27db216e8594a3ecd)
(br 157
(k 7 14 0xed18e9495a5fbbc2f4d72fccd366ea344bf2e4cd1b253b5ec22e48f5bc5ea9ce7bf877b1e233d0b12e552584bf778a79acc4b6a6a51ebe18e6bccd4b1cdde4fd3c2f4bf589da6b8d75385b29d8e6cd0c769ce2eaa19cec7b7a531f)
(k 8 18 0x4f4d92f4b116e4695284a9d0d3b45396e3fa8e54e4eef2fc4f4bf3fb5c31e3a849725f9396bc7c6c8fe14e54b344eb1c66b64d12fc1fcef2354ebd12227572548a93bc8d6697e68ac4a7a12ed29f1f3d86c94e58972bd05b3fa6616c4b4454ea191acd3453e1a29d364b129dce12ab1264252509024acb521428f2548952359aa7040a950a868814353e4cb6445d054a59a5c92955d491dd1f6ba756f5b21a769de8f97e2fdae17e6899a7b13a4692a4a545435ae688cd47cd15cadc3648d4459a68a7ce7ad9ac2e57a549a266898d6d431333da86c7424a4aae58a22cd2fd3a142b717a868a15b9fca7a7a9f212770f640a86c76c91d2e509768525574e9b26b16e7697e274fe292b112ad9359edae58d4353c7f0849527b33529a7a869c932518eeb755c4a5395b896a1b5e3f4b)))
(k 8 16 0x3b4b147c58bbcb70ef43854ae48d254cd5b98ea716ed717e998b735dde2dd534e5573be3e31c66a129398ea724e539dc988bd9399aef47c3bd724a50d47d6e47ca763b5c3ba3ebfad9ec5e98e335de1ec3bac4a9add336b8ed2757e31e63d448d56cd72dc6bac6ef8f8ef274e727cc7a1d2c2a46f39c731ae53a128fadcee318b12d4bf04e95298a729ec7d2d445aeb77793e6b1ae8f8c92f4bf1925a94e5e97e939df1e2b6999425ec1d312a254a6a5ec7c5bd4747dda4e97f431ae8fa622f54331a9d8e274b12f42f563434fcec7790e4c94a5485cbb4a50a93ba2250ac486c7ca7649112c4a7668a76896a1726894b3d4242a686a64a518daf1f11f29c5b285af291092d54e3fa1d6e1df110fe4e94e7711f4bdaeb75f8ed2c4b717286a9d7b2b)))))))
(br 149
(br 93
(br 148
(k 6 11 0x1395255148452c5cac5216197f4f1422fcb9aaa6a61a7a90cec9997e5bd2f2fea3311313453a908a535cbf30ea3451539e97e2dcd757e96a7a5e9d93b2868b09)
(br 134
(k 7 19 0xbd6b8855854b27509285314cc814d54a4d90eb705e9b24dd654b4d54d9396b98972e70d94c4a11d450d4d3513e6c9434d4a8a1518955e82453ae74b51f2f50ec32a639d33344a14b4d94c536534875c89d22c7f27c9b28c87619454c612cf0b3a29b29ca9a98965a19864b6665fc5c6ca132f)
(br 92
(k 7 15 0x14d14fb7a5eac97f352955513aa7aaa8513a429335466a45e629ed146794a5fa2e4394d2945fcd4989d3454ead42748921dce4faa42b4893aa8a32a6a33c9f21c894e94a2fce95a88710ecf428cf2949f54cb44ed532fe9aaa8cf27e8a54850b0c43b3c9f458c327ccf96c84a993d556764f54b2fe2e4f65e4ed2d59ca153e8b09)
(br 162
(k 8 15 0x14d1433a6a2ad9673b35c10b514e96a5897ac31626895945d3d19e4fced361c4812c49ea858629ab745cc3285ae1c4b1204a152cb4489522a7494ec4d9ae6196ea13453b392c2678e735d494b4a599868d9c61b5ea3352b6679754b440d46a635e9a1865f9666bd446bcb677211512858630d33679ce5f899916a1ac4c321d3d2fe2e9acc44e8d74eea32f22ea997133e5a33e92978b32a57a20f43554b39d94309)
(k 8 16 0x1512a259ad44ecd74bcbf9ab64a6aab212ab0914e4d9ce1cd0e67a2e53436567a6ce48facf3519e2050e47d6752cb4a6c864e25b172dc8ba05ae12a5696e5194ad712a48902ef15940a0c17cf641916a12429b61893ace619af2d0d759e5a5f90f35266ad90f3925aaac869e30c50e7ab3c5c870c95550a52942b70d72de7b2f292255594452159e5aa8a06135322e8394d46561167586b25497f354f64e4e5691429dad28fa23354f51923e2690aa4a7a88a6b51619352cd4a47ca12724ec77a8cd519215ae1625f86943c9c9f29e8f93d28c87444b1a9b0c5b90e58b5c2fce24087158a22a5969511512152fbed344edb330d2fa8cd4a4a9e35ccf9da2f2d988a111f6496e52a233d2a6a4cb6129d)))))
(br 81
(k 8 22 0xad2d6b790e67a762c6a69d26a9dae498a77294345ad3952d4954d4d295074c4aca0f1f16e77a6a4da633d4e89ed34329ca5aa656212a9d295552e4b57693d47c9f9d90e275312051f5559f112628893e4467a1f4914f545435daaa8b9286a696e58dde93d4d3b4363e3b509515314ee521ac5f1fc4392e9b67a141032d24509275211e5da1024ed4cb94363e4c46ba6286a6f2d13a4cce42de9a4cd166613b271169b67935212b794a845ca1a50a0e4a5377797ebd081275294cdae68a126689d4cd094d933938b129ced4a4a149cd1af8a757d274c57a13a53cf4a4ca4142b76bbb4bd9785e9da8f94e7b9d95f49d3b4f92724ecd13a9113b93885285115ba6d9eb3)
(br 77
(br 83
(k 0 0 0x0)
(br 153
(k 7 15 0x6ba5250a74d93b55310d4e4731dcd72856e444b9589db1719a6c9da9f0bfab3a75ba2e9b89a9a25ba749f5150d2e53754e4ecf12da9a3245d5f5ad4d142a8a23354b48babe93d4cafd3d3a4f54d53d559b89d33c992c4a1a2898b64a54b4a18697233652c3)
(br 97
(k 8 15 0x39c50dce434e725a84a766bd58874eede4e5094472e90bb44e888a74ed2e49f218b9a8aa1935afa7673a74ed358b12a6e7264ff3d1ae4089927d4d0e7a9a74fe2dc9f41c37b0e5ba22b3a0e9db7b2e4ee6e205651333554d4d2861ad910a909621fd6f5ad536c96b1ad422046b53dce5be77290474dd1739d3a4c873a7421d3a9baaa7f5c5191cf4558869424cd4856126a9c8d28490a96a629d4dd5a10e9d508b125d1794a1a215352449d2c494c8572cf)
(k 8 18 0xd72fc54cf25c942b739c54d6e56e5e4b53b445438b93e509ceb1276509ce17f4939d3b2913b3d86b56c52cbcb7d4d6e4f95b73b64274975b9ce4f972ed2525c821d7d634253a4a5594b5394344293e545224eae4afa5f3b738bd93f3b9b89d12d4f54b4e552489164edb519215438b886a5a5cd8d6750ca2c5d5b57d3b4dca8a1290ab7539392928456a0545434b914b435394b51798972a2a1293a6e978ee9d13a4aa4e8b5bb3c8b93e4dc54c95b6a32a1c5d5f2bea2a6ea9c9d9e7f))))
(br 97
(br 103
(k 7 15 0xce9d214b90ce9ba4438a1242a84990b52e52943542669320d95a95a50a050d4a9193345a95a42a553a8313a434b94a4948ce9d599fc3f90a2e522949321ecb91fc854e89d2e52950a1c28a86a52b52e4d62994524eb91e4634a50d4dd660aab51e47f4193741cb90ed3a42a7c589324e93e8c8fe2c4c68b050a1c7f335214a5175a97297)
(br 153
(k 8 17 0x94a9a9aaa6e735d1713a768915899c4a5373d9bc4453a8f9fc364ce14a9d514b97388894a9d8b9452e60e9499a830791ac815d53a4ca7a4299a2de4c92aaf8892e52939c8126495139ac4e856b33f85888e9d2844e962951715353157d174a53a21529509acf62c4a1778a125506b721a8ca625c9454a49d2e5063b481444b913a5ca8a769624b59935839432bf35465ae9725a3ca224453a5850d41d376ca529f)
(br 143
(k 8 18 0x595834256b307354c450f2ab8943c1dbd3b286b3927335435b4efa4ae22fd67a8ab224f4d3bd5156555888205ca5a99ab13b45896e529325ab64a1159c893b88a749dac6b3ab3519a8a599b495461222258add3550d595c4529cf519e87341cb539d57544b729b2790d4c90a7a555514f6b22d6222d4e5a6a762c49d88753d3b5113aa8cb4b59aae4aaa9a60c5f99a90dad6e77a321b25aa72b116a9c94abf4f4cd9aca45e92d46535274972656a265662556e528b75099b0d)
(br 148
(k 6 13 0x19a9ea42854ec9aa622dced9e99a2dd7e13ab74d53b4c56a9092152b649a94ab10b14e95a4cb9c38a4298962bd0aa15c6b21d6e485dea1)
(k 8 18 0x972d49d2b5831ac992ce4b9ae4ed66529722e6ab110b9514d6a986b59b9c5c955a2af416a41972912749fa89378ca1a39d519a873a229d2ab3717a5fc36725950d14a4fd54a1849111025996250d4cb91ac2cd552854d27f06b3cde5a276872949c922b113abfa289396f5327696cdca6ade9daa74590bb43f9359ba622468a2457250898a153b4b4b1262a8a76779319ac44b386b59b9c9aa853a2845952d2849f537069da6b371424fd1452ae5db3d2be9da8654531285119a8caaca52cf4265665f90650cd4989434d306b4a4ea8a124ed5988a425947fa6a2e81b084595c5265aa694baaa6a908bf55c9d9e9fc5b84e9167f598b75fa0f6fa987f0d6acad650a92a9a2ea6adca6a42a4a7a9dc9c27f06a4a9a60e77359b84a8bf4e99a9a932b312a429324bad445c815997a9f19a205315fadc4aa861ad9)))))
(br 103
(k 7 13 0x135284bd22e9d4ec28a7b22d3b27135515224d50d5153a9693522c9d4b5525153b4b49f909214b49d2656ab926e8b89bcd5112f8409069d2449622e9aa74b94b50d5153754e4e4dc9d4a676cd04b3c9512a65e9099a88840d8d6e2a4cd9d89d2050d2e5534864f09)
(k 8 19 0x268f252a5a2233d3656f4b59a9d19b0d14b4f4e9395216b88566ca49ea669497a76ae4284733643da14810fe53a2c9ca8a99ab29d6b9a2484bd3457225ca72544a4f69d668d91329ca9c9d3b545256120b9a697a90c7c42a42d91b33393d4c2e56e52852b34d199a5204eb350ab7254bd2d450d279ea95b2295554dc5097b454a4b958945424b5244b976c5c29250a229d0d15ba9e7a2844e92e53b5d49948d77684d56ed716ecd425b23b4d9244b12e57b2f09ba92afa4f5b19aa71a26b1ae54a4f1f3d8ed3662f3b2861435966694b353a769b2274d99382233d3656f66a5a9d0d92059b0d3b4bd19a90ca494aa25e9dab9af87b0b95e99a731b24b9793d204d926b299da7c5ea52274912d4bd2a572e7))))))
(br 97
(br 153
(br 93
(k 8 18 0x13d4648689347e3288ad48891f43523391064a93e4da225e86391f1f2f49b24ce744523511365293e86a0a4aaa6324952f4a1a296a851512867a83a3e94a62d926a8fa0e14b394746ccc5114d47694a44ab4b56385a90a6ca228f41ec241cd926d0215963dd51f8c88f2948ca0ac7a893d47ea63be5279262524b726d734993d53d0d45d294c54916f73508b29438322e7b42894c1dce41d3d26a6bc654f4c6761a49535d71464b5a76b7aeeb3a9e82cc4b78f8a7c64a547ca3cc51788a744c5515368a86aa617b454c53b518a1aab45534a14ed0753f0629aef5455f12b1917331ac883a868fd9cb745d53589515650750e7a31d6f54e232d)
(br 157
(k 7 12 0x1174c4b0a8b190b128e3246662d72524d458d152d8caaa988b0c5cd749e7aef2c2a9a8a82a7a9489e97b458caaa2e4b15553d96c1c9aabe26cd727dde4d6334f0a8a93272b31953d8eb1a6a15b3549cefa98e53bedf1f)
(br 77
(k 8 19 0x1312049113146529434892e4712053a768b967922852c4394955299a1e5593349541d6a5687914a714e8b50eccd2525ee2e9d5889d2c50245cd741d22932ba5ca3aa99326795d54e2e2f7375450753e9a9a97754d179ec449b90d415352c24aa6f3d938d78e8b1414cd94b644a44f4453a5a9b24289e96241d4f829469d21479204d93d8ed13b1744522a120e86aeaa193146488d4543c58a1ab23d9435566f6731c9f54ed650e7b2d)
(k 8 18 0xa792754e7a8696757d4f51e32b323247cdc9c96e6693a50bbc23e4f072ce0ed1e419463f82d51f6728cc65b88fa6ea324c56add8e50c8341d3e524a111298a331f7789396e9aa331f26abd8b98c88f93c1c4890a49d314e99aef3ddac9397398a1a57c49a92badcc639729ac44bd8c9275448ea4f3d4c5592b2b5a6aafc64bd16e862529ca0a86a8a9a96f771b35f39c599ceaf9ec5dce75996e9e49d1924e44632a1a749ca22a9d443d91147b966e232479e4b125c7f28c498853f92e5196c49a92af9b26b6b89395943633832a2a4ae2a1dac2cc7f5ba32142a8b1cb393e3d6724f538f95147c1ad0a50a628fa75df4b))))
(br 165
(k 8 16 0x47972364d72f58f1d4d49d2730d3bca889eb64cf8ecc49aa93192922a30d6c9daa288ea9b839e93d3b5452e56b26c5e916638fe73acd5759d9f271b267939a8cdc4e4cfb28b92e273d167b171512c63a8ca42a494d9e91d9c949465394854d12ecf5466f1f25228a4d53b3d26b292329ba9eed367064dc9d4a55f0cd4e54594bbd171b294cc6de26b314649eb1650aaa98bbc6c9dac5cde8e26ea2cd4a389f54cc735e6e8ba6c909caa2a5319499314e435e7ac5a32aaa62ef27a8c9df4f5d84f9161165f25c9f4dcdd9e5953925490a7259b5c35c8f6388fa996694c9c24d216394d4866e94c64939214e5aea394d334b59bbbe3f3b)
(br 169
(k 8 19 0x4dc9ba0f211624ec5d2705898cb7a393d4dcfe4b52153c47cf5078fe2c8392d9b8c7a9e3fc7e4ea3dac41966cf2ae589b2b09722f49133cd99ca6a2a2a7bbd3d2c65a8b895414a335eef9389535cb923e424148723d69575575cc58cb535484939aeb8d3c73a8eaba9b3d8faec6c9ca42a6e10a4898e5ccf5379093715f5d99f3d968b59cecf2ed4793a2e9b2a2838b393a8677847a9e6bcf4b331c9b1ae63bbd3727b2d45c26e7b211de4dca52622e73dcc4a67aef2f69a9df4f15161d5739e7b43b78d729e48a6c96a86aba4e8bbbd7624e94c1d9e4f5654752944423dce9b98e0f6635997e364bb275ae544cd83cd45957f53db76ba0e4851d9bd0c588f6b18a623a9adcd935dd1e28c5b1ec8b5f97613a94a2cbb6b8ad23cbf59c9c849292ed3a5a99ab1bbe3f3b)
(br 177
(k 8 15 0x51d0531d371ce2e25eb1d0da3a6f7b13d8ea6e0e55d6e25ed1e5b8b11d4b7175f1377692d2f5274de8e4b59f6b09b679b31728e8282e50d96a6a9ba2cef19aa7aa24bb1ed71f24e8c9ce26e8ba4c2f66ea2d1c45e6e83e0c77a2f6f5896f515372fc50e6f2d26f1918e589425fa87277689397e8ecf48ea2e93cdc9bac3076c88bd0d4549c4f5373724f0767851d7f37142a8aab073069ab5e5231d7739cef27ad199a5a94325cb53350524cd7639195997e77cdcd198e59ca63f3b)
(br 157
(br 143
(k 7 15 0x8b294b53bc9893d9091d415214f54993a9e09d24cb3266e6d7a88cd395218c9054f490a72a4a3b4319a82bbd19c5b1d350b98d6a8b1e6a27aa499ac7a189ad0f1e50d6627aa8b1c569665c93ad777dbc50d093bed293aba2cd094f4e590977575055958b5fca68c7bfdcc8ca9aaad0ea33729eaa966a4a4e77a324157f486a329)
(br 103
(k 6 9 0x39c23b1d2745c9f18e8b9164fcdc58a6e5c94358545939458c84f91658cde5a2c55194c1c4649b2f89b23afe465271c49b22d559b92154652b3)
(br 93
(k 7 14 0x24e56a9a9a86328b8b6bcf463ac2a29456bc642754545e7a8c8a2db49139cd76bd2745e869b286b09194c52a46531589612e4c7515194c642828b9a876f2436123290963459ebbc6b890a6cd74d67a4b5358c8d727c9b13650b1ddf4f13d96a4e8c96a82a6a49d19b0885294b54d5725855151d052333da2c1c838ef26d45589612c5359e93182a4329)
(k 8 17 0x2451945d710a5a8cb42ff16b0a6b3126aa12a28ca6b1118b5554353c22d7b2cea28bcdd073bf0654545121414a326ea3374991912ab8a336115d9a9368c9de4c521a8cdc284933bd3d9b93683a7345a3835cd543514bdcdcd7147a1acca1a935f26c40a8a6ba6e4ebbc4dddf17b7ac45c98e9e93da2a6e53c5fab3372a33d9696131d450ad639434f1de166a52b4bd21535638b331ec2a2cf49aadab0961a8cde4250d379384296a9ab1c4f6a290cdc28d6aacad290d8632ed0c6a3ab25bc9d4daaa2766a63aa22df4335d3513a9b2fc2fe428bd867a25b352434323a82a429b9b826cb5969433757d618396111f3793b6490962668aaa9f83162a2d1c9a9de4da4e0e48490962ef26cc1a8e769375149e6e544e5a49273bcb1243359e89a96aa2afccd4f4b18c95d5466329))))
(br 77
(k 7 15 0xa89b33149d2d4d4bdace49ade519594d463d3505245763f858c7521105475212c4b9436f72733686cb59f8f1daa88bb242ed3669a2ecc65bd19546e24ca0a25b6527296d456f67dac1232149c589da6ccb53724eb499a72a6e9adb69a4c49d5b48ecb44372f276792118b98cb56db8d1c739b2588cf3b440b66428c883dbd0d514ed3173d96d7c9ca6e2ee8e14273a74b95167b17)
(br 93
(k 8 19 0xd918ea29733d2044e9ce434bd2c4d939e3a9ca9253505a28d92f4e75167aa3c9ca38b53663b3128a58a7a6c973350851de50a8ea54d4b563893d1ced1b242cf5514251ea29732113157d354e9352f4b15a93d57d314d68a90c644d4d751a424c4c1abe8f35d6bb79475bcb15c9212c4950b15cd1f163b4a6d468a263478696d5c4cf9ecb44e53528c9ac853d639552d44ecd4a55c8a52dc9aa5aa321e1a82aae20b6b21edf1f2628ca8a6b89d2e473d167a31cb95164317)
(k 7 18 0x12d2dc8ed7c9084dcfebd285624e9214c5376cd1d051376cc5c5d6b260d594f4acc868e82c7c41a623f94259b3c17a93a2e8e48473c9d2d2f5da31c96a428b6c882a6ab6a42a78588ff5153d394864e484b15b92748537a39372deb28b1275ca738f2425b8a15457135b1c49d4745bbe3e26e9f1fcb9284b128c8caa2a2a8e93a623fa2d9f6b121545da67927242ed28f3d0814de42d91626cc5c59b3d177b))))))))
(br 153
(br 93
(br 150
(k 6 13 0x16e6786531e2e86cc48bcec6793e9ac1ca70712848153c952c68a436624f5319da22a5162549364fa2e2cd071369ed0d1f67ae45454f4d5114bd3b4c5264662e10aa8953452948ba75294356ed7)
(br 78
(k 7 13 0x13b19ea119f1f39d1119e889079da9e41d174996e53a6c47d9e49a2e9d8428ee88a76cf22e932228b90ab729d373113698a8a94a2e97a0a29d9241a94979ce988a7c453e2c59e8bae4465294c526295494ee2e4a51729a52c7d6ed7)
(k 8 17 0x73c65312f68a9c8b1478bd5251f86a44739265ba3a5ea14730a7c74954ed074db649da0e93898b6511cc9d25389aa0b272868fa9f1d233312929d9d2a6a5f4523e9e94f53435235104749b51a625260a97d44b5638d94093141e8a948e92561aa512f6ca1aa296e28a8faa697a4c17a979555242adea2d711f35d0d1d55521545488a55a8cf35d528bae4539118e9552d51928673ae7512329ea868ba1aa9c9d224451f2868fa0f27528a1ac37523f1d464a1a3283d46b224c8ea1a94a9449a6e9e1267794a5393e5489f24d368bb1c45d5148a3c4894b0d14a82ca66247d3d5452f464a8a4e77a338b14b612be8cdbc8fd4d299d89491f246a697a4c469664d9625290294a1a54a331721a94addae79)))
(br 157
(k 7 14 0x49c56ebe73a2ebda4e9acf4a8a53311ca96aa2b2ac263d47a297544561596b65ec644d51949b5c96abe9a93d4d52d8cd3c2628cc5ca749d9a5e9ae25a76a948d1d29ea0a668d69363bbc395513d9ce24e7b39ea619a6bcd5192e4efb799f1f)
(br 77
(k 8 18 0x66973170a5444e91dcf234a8a1ed022957250adcd1111232a1abea9a6b2d66ac4949025b8a2922851dd5139535a485ca753951535395420992858f31075ae92b195453518e9aaa33d475372e62225eb3aa68ba6e88d6d434d65acf19eed28e4c4ada87276790520440a0b9914258a0a7b5b83db1d5327d0d97b642a69d3329ab64855b92263b5c4bd176392941517264a14744092f3290d14481514ad74b356e58c638ee8bcc54518f1d678b125e3bb1c4a43745d3a42addae93)
(k 8 20 0x6c8795496a72c7463c9cb91b24dd358892672a32cd1739ea9286cbc8b9ce2a272c7472d14a39cf31c585b9ce9d1194c5352853d3d93e4d553b3a6ea1b3c3fc7cd993888cf531464a2a4e8ba33375ceee12c6397aa293a9397294a6ae71ce5b97266d7e9f4b18e345720d95b93e729268fd2d2d668e66b14550c3d94b638b88bd8dce335394a50d9787baf8738fe5496e67a2e97ae42d8fea513e5bb36ee33ce745d2f2feb2ace4e52943519446be43511979ee4e0b731ce73dd7c66dde9e1ca3dc9c5baef4fa997739ca54bd5353d275b0d686a5249d438ba5eaf894a3297abeb711950d2717a592fa98c6d7))))
(br 169
(k 8 18 0x4745754d516422a29b35cb996a3b4322250e122ea9b2a4a197e538e654a94b9287090d7244bfa8aba84d16420c658aaea91aeabd44344b92f58e6b94e73aaf439688baae53d0ca2b5e3a242d756d09948a19af214a49d9acf40d739cb9baa13212872d9ed3c96942489626baaead92969c96922d750d57498bf9392d8bbbc2fca95297a3b962378b156ca9534a6afe4e29495284b92c49d53dae23ab2a6abaa124edcd5b1af43438c713ad74997750c29c9d9e20a4ac849d595554f52953452a9e5ccd5cf1f)
(br 148
(k 6 14 0x2752126a77cb5090ef515195553d6bab684e0c2e4a51ac9b8394e152a2a329aa429693a8724dae5f89ce8d214263ea313e35cef24c6bd7d1d4d67a426628ca3e2fc4ee4e92b3)
(br 162
(k 7 16 0x14735cc796b51c59e3c594bd63e874935e323b58351e729ac9ca189ea32912d6ea059a4cbda19af8f4d549a8c742f4d741686a48a1dd5498ea7317143a896a4ea732f1739e8b139cd724e322fcd7093459ae73d0c5f9ae5ecf6a3212b6779665c9ae2a2b2ba4ef35ca54be86aa9512ca52ae3755660e1637109d214d7c49d3510d7afaaeadc84d19ecb497abe31d1739e8650d497794b4b60f09)
(br 92
(k 7 12 0x1374f2fd0719f1f13e8fbbc1cd0e7391f2d52d678748e6c75252f4f9552d62f4312d4249d3a54a475214b5194d4b547d9e4852d589094852d4facc0de854d51f6496a2fd4347d4a25a909dd625993ea3)
(br 176
(k 7 14 0x484d923d392b6679ae768c79e852a6a979ae76b1e7227a98c85174bdb226d2f49d6a484d78cdd431e3a5b49792ae929d364bc813a54a09352c849aa32a94e4b11628f6bd4493a6a98a329d175596b6afaaa474d127ca129d552748f57e861ec59a7c937794f3bc9ea9ab2d0cb3989434760f09)
(br 78
(k 6 12 0xe724cb32129c89b286a535d359693154473d0e5e0b563a8e7394e9b35e328b8a539d098fdbca1952779394f4bf4464e8ba5e4f4ef41e5a22ea527cb133e6235e338b)
(k 8 19 0x11f4652f17e8fa8c25aa52d4ef5f91e8c9369309e9ed2f52a2e29526b31665f94e50cef2cd1747851ca721d3e4998e679cf431434f9de5f9663b927738ea5a0bfd0d5b6790e2a4a14993e5ab1d1729d3656d4f31c639634328cb36b896acca12e6a7ab73116649bbc9794e5f8a8c752d9e9de9cd0d4a2e68e8d659a8615a6897e47d0c6b439cec78f89323e7794eb360c2cca95fa5e53d0c21e868f84dbc1374312239a8d3e3d89f59a2e5ec872fd0747cef4652f0a53246b2fc31b5d0e508734d91e538a72b3070e68f4f84397ca556d2f47dce11d13d554bd364f97a5aa3e7367d0c44531a891f4c5055552f9c84d8ee539aeaca3e5fdd5059091f848d72865a594bf35e32a30bf26c8b29c5090a4d91696cf49690a93bbd4a2a48d2d5194251d67acd8f8b))))))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private theorem part3L : ClosedState 0 238 (0x50004000000001000000000000000000, 0x101010100a1118140010100000000000000000000) :=
  (br 168
(br 90
(br 156
(k 6 10 0x5f9c72b26679ab32f12a51d4fa5855e15353ceb251c6ad64f39da5f1f1c633d072ac67aab3799a5e26e4e9769a956adb3e3f131552cdc6bea6e6a88757ea723)
(k 8 19 0x25c9d13c33e364793b194d50d21e9a8e78692f48e32b9039afc87ab6db14d50cdb739e6a39df4b23e79d3e5a53e469f8576cf1f23e67d3e6a41d3348d4f33d3f8cb0c9ba5653c9527e9ba6b2b86a6626af752e3e9193746d0b48c355730d14aa693ec899edb21a85d2e5a978679a74b19edb16b2bd9e8fcbe333b26e19f3b043a5a391759e5fae44fe3e6d899d4e1e91b0e32858a7a6e5c93b4de171f9a82e63f35464ceb825ccb61b59276699b695a669b8bb55467dcc679ef3b10f1671b2ad37678bb22d7e7bc7c41d4a4a9866d99e3dccf55b2c6797269abe6a4ed2f1cbb92ecc29775925e998b32ed439dab3752149ba5f5d14f9dac695aba276661269d95ecf9bd94b2a5e95ad69dd3633130b2c7d0d554d328659b6d0b254f79d91f42e662a6a3bdc952fd4b95a6e5f4bedd4d53965e4cd37a6a4709))
(br 92
(br 106
(k 7 16 0x123266a59772b27642dc15e6b31f0ba9dab28f9ae48e9ea58856754917485d654b99a066193b29e5fe455921d16185332d10b959c68d92f9187bc7d1ba4c249da6eaca6a9994b4cd4f426564ed4f5665a42d075750991c344ccc35754f87851b0d4f29c992be3e38d0b40e473d)
(br 66
(k 7 19 0x35d131337b9de5791946d4e0b38ca1b33424b2a7b1f42d2d21aa76baac4253d4b51913d84b5d568715637a345d20e29cb3879ee85a2606b7ba4c798de47d56a71fd0b6ba648ca1a84b9c42cd73cc5daae662ec5d4f6124245d3eb2491887a585d5148f926858e54638d0b4351faca261ac3ce1e719de839754d9eb0c46e5aaca3e89897c4d2d47e7acf)
(br 114
(k 7 13 0x21ea725caf4c956d327c799a655afc14e5fc0cf38789e94689c0e3e2265f8f71f29dc6c307d498265271f23e9d6191247c49c4d074f88fc0d4e2061f5269927e1655b5c4ae665f90e2fd4b8fb9c559e6739367197ef7)
(br 50
(k 7 14 0xc9338e230d4634c4e9c6a33dd322e8a33dc5d3eab24cd37aec644cd3b48eea2e8fa2fbb1ac91346ca4a772b1772384d142e8a33dc498de85b5c4cafd59b2cb495a3291a0624d2d48d191869999f032ecf44f5499792f21ea3a5f033ccef41e560bb6b9de679a7334be264dd073be4626f4544d3b8d8cf3bcb30e6c3324618e22ccba30aec18645a4c8929d032edaea38f9234dd1f276a5c6dcf35)
(k 8 15 0x1a667a666f1465f99e8b10746d0e19d7e5189f2ea9c4d8a74cd3a2e98441d4f6b9a65f99e7d1075d946699073ed7497a46a48c30b523204c914f30f72b89765a4f49d1f4c946d194254d5f461966648b36794f425ce8195e5d07b175763e87d38cbf4252e81a368a166ef41d0b10343e668597647cbb43ebaa7b5c55afc3bd0735d7617e394eb0c2ed4f24d869790753d2b99b9c3e8de6188f9de9bafd164be7acf9a95499)))))
(br 86
(k 8 18 0x4cc8f11e65abc999ee65c4c2ee66d70d739d963faac44db62ad056b9371fce746caf38d968b196828bb4151655acc2ec8f528cb24d5e43cbb6ba9c8ca0a85a3636cab4591b4154ebf23e82a5aa793b29e322be3626b3346d1954e26cf195204a55663e20e65dbd530af83b8e461c79595885cf5072764997e206b31f085dbd539da9f2b1264ec4c9da26bcc6e6a1cea395683aec9333ca713b4ad76a399f1b2fa9d9235f53d82aca9d8c85e441124714a847ab23948d0a40a3272820a32aca149db2e5455aa68da9272903351c68da965a5942d4d53d27aa5246a4c15559cb0c35d138294a12346d1982a7453a16559ce71b958627a96b953967a64554f7416769b94742e66978619337d234a595852a0a4c93b57d866797e11abb5756facc7c5293252d865fcac5fcbe7a294955550551e7223499274954164709)
(br 76
(k 8 20 0x29c8994af7226ef14ad70ef44c8f69946718e746ca71ae47a94ab03eb5ca72ae3e4fa8db21b28f10f27d056ba3e479de73a36b32ac81a72465234e60a6da9c8706553a8d3ac32728192e428750928ca0a2ca744794e3ba9440d3a71956e5215866b9eeaf13a4f55e6b88da9c9d42c9b51b548fa268d88fa129ea5a651f4754e485126409b69ca7566274e33544d8fa8557a32cf0da3e91a464819c459185094e53a2f31335d0916645d14a2a0a1c57940e2611669a4d471bdae84a74ca237354e54943461a0a538819c46224a74ea4353d22c8f8fa9ca1aa7b0c40e3e879b685b5c96a7b4513a208c238c25aa0e33d90e4194e3b9647913d2c8c2279665d21638d46699948d8db869d41dc4921cc21d44918a322724651346cc38190e1d2ca754abf)
(br 106
(br 132
(k 6 14 0x55adabcc8cbf839ae9b8a38f738e764e9c45d97e899593b97d149186ba8e898f91f97ce451d372fd538d8af28cd742ca732cbf8fa5e17f1f7bd24cf)
(k 8 19 0x29d3330d4f09d5d94e4f4bf528a75789da869ccf449996779ae4e97e53d3d86276bb29c9f1f44a97e3e99653b0c9d9864994eaaa723eabe5614ebb2fd2b97c3d050bb33c934cca35397e2944aa7ca74146790e7794eb1a9285a0aa313551c49145391852a4f50538a758609d61cd5053e8aca7b0327a9ca9251ccce34152b14ed757827c9d61aeca732cf713d4be06999c695a0aafa786b91ebb33c57a9ca48715267ac31f461ce6771f041e3e71a0b4f4e55e2bce340cd323e30aee7657cab50d3b2be539569dcf5451569dcd5054e5872317e22c7d40d5e4d53750e76ae91fa7823c1ccf29f1f4d586292953248982c6c4a89994622d2ad75d8a7a555e5f8db2fca3176579465391b48ef2a4a55870d))
(br 78
(br 132
(k 6 13 0x9ec7d1b4ad232ca9e92a82ce44f5478fa5e95a469cafc17e9e92a82a1e86ce5866babc73aca579494f54a654ea205494a92f46d2382aec8da96b795e4f5769cb3cbca8a9cacac9)
(br 87
(k 7 13 0x7d33c8d89ea0b1f2cce733e06c31a65998667a9c35d1f2cca7679134acab47d0761ccc61c343586f6d97e8290e4a91e0ea8f618bf30cdb4148f53aec5392a48ca724689b0c869f57d9a8a5b282cc7d99c4cd729d235260b39)
(br 97
(k 8 19 0x19d52843d3fb797681c7d1b28e6bc4c5299f07388838fab9a9e53d7f1f52c36e772b2cf1346f2246cb997ea7a0e8dc7ef22fb1f52d1ba4cd49d89992b519a661c0882ccd3b4ae061d4a5414aca55762a6d751e97191790e281af2751472a40a922b28dc7d2b53d499aa3210291ab28ca54652fe8a14b1c7228c9d6ca40c732ec651854b2d05d9675329c1c6d683a776f53ce3146b3a9e718e247d2e3e43d1328b032ed4b958ac94ea7c7e323bc93207079181c8f22a8a240e5432a943bd4f52d165b3d26a232a4d94ca4653f4cd491338ca937509339cd9bca9239d0727ce3353a8754b46ccd52a28cbf44c9352c3452a9a44c41d4fb7c7c2c9b30d5f48fd266a23e30a9475526ca27a81c8ce75260b39)
(k 7 16 0x35c36cab22dae0db38a0ad726ca337886a3251a0ad77386f47c8b41ce74f90e35c8747d1e28c8f53aec3e8934589cc4d051bc8b5d8bb5594ecf1ae1064394ea520f135db244f869a066cc4c9b35cde43d0b36cab44c874594ebf))))
(br 74
(k 7 12 0xd729c9cc244e5b28190f35cf739d96b3139424ab65abc8995e869566b90b35cab4591b4351f21acb35cab5392f48cc2cad7923e82d253925eaccf50d84aec27caf1dc86b5d762ad0d46d4e23cab5151b44c73a3696de5b22bc55ac70739cef7190735d0f85b0c38d865d8af47cc32ad4e4bd2b415494f53943612bf)
(br 100
(k 8 17 0x8791e67cdc9fa5e96c6c77976558e72ed0729cab4d87d41c8b54c83ccc416329aa6eaec6c45aad5f3b26627a599ee55cccbca32a717673a068b529374ad230fa53c6491a5f0521e97a573d57d145f88f5791622d46538b32bca787a0682a0e19499a0a4594eab2054f8f91f4f4a785b5c8d91b1394f5191f5ae819194f59eab36c81a729eabca2a729e956bb9987b95f4515f370bb3de328fc6e9f1310b39d078fa5a28caf11ebba9853a16d741cef5592b4b53d4154914e7797719a285dc652d5148fb9e36c30be9c55541556a99554166e01c46542e150b41556aac7c779b685cbc8125e2ab1f4bef277cdc2165fa5eab4dce32b9e9932ed3b5952f26f230bb2fdee779af2ba2a3709)
(k 8 22 0x3dd1f39d071b6a742422d192ad0d6b94e739ee1b28c88742d4f0f25af721689a06d769acc81a261ee8b1c68da9c7bc24ab65abc6b91342cd336c839cecb2cc86956d710d2adae619982f2cd0b21c3db5d160db21547a2a869aa730741448d2ba2a7697c650f42c96a869da6a82a171b47cab1de879ee8fc34d75392b4bc65c8c73accacc35794149591f97d242a72b48cab39d2f5251fc2a0b3925e83956719532ac9342d2f8fcf612bb1071c50b8fa5a13d4d63e91a5696b64bb24ea61e72b46485c4c5da16bcc8c91a6b05a29073bd192eca75582ee7b1f4e52d1de73c8d2b42c77c4dc61ce79a0ccb23ce32cd0b29e1a20c8f29cb38db0c9ba1a8da1642c2ad5e85b8d8646d374344350b2bde61850d439234660b4530cab5389ca7a87293052ae12bf)))))))))
(br 192
(br 140
(br 164
(k 7 16 0xbb2fd0d2e4ad1c6869ca5ca6eb523634d3b46d3745d9e958bf30dc629e5f96a8bdd4baa6ec291b595f63e49d25514565753a8c352a8e662d5911a6729935945dee4957d615ad46e8e47cf751ce308d20ec3ac8f734cb3a7ccd3710361a8e699af3b2569d95999d160a2057d4b4baa0a752d52a9d1caae91a9da4a49559bea1b8d)
(br 162
(k 8 18 0xbf2ecca986919274cea6a39848285390ac92e4c3416663249b2fccb7b8e518705678c91045197e7ba94b91b485415760cf4087d2e8f738ccf4cae49b650bf24cba1b635c6f2d86bb2d2743946bb1ee819c653afd4a17435cbf528ba551f42e8fae5194856486999e5d5ca245794653972599326b9a65f4d79298634d4b44e662fd3330d2d24dc64b51767895933659d869204a7324c31467bccc40e4a8b94e99a34e08bc9446932d946191729cc35fa96b230c4cd9c6197e4c8c3649027d1a69d98630d766494a8f0e324cbf619645dacc7b986d78286194481154349037d5e52a9d)
(br 174
(k 5 7 0x5e64f43165679c632e3f370a5448c92d5133aa0b3319e739ae53d4b998b946ce3a19274166f25)
(br 182
(k 5 11 0x4ed6a7527671a94891ee5289dad4ea44974b2e449d2545be76addd4a392ac8aeb79)
(br 150
(k 8 15 0x13752ed661c9c5f8cb34cbb7b84795acf6dd3c12656bdcdba794b36cc393ac747296a3a667bc5c38c69a8ece275674dd4fa585ab3ce32ecad6dcec204953a972d288956dca117b3ced4752c99cdca99729bd3c59b16619c65cc9452d373aace3e972a7c36ca192a797e3293b5ad9459f82c8b4acec94954ed6436d33a7ac656d5353d4b9d93b8b8e347c51ccca7aff65acdd41ca939874bac96333b59a3a87791254e8b39b6a3a2ea5ceecb71)
(k 8 17 0x24e9b8c92fc28b0cfa9d65454e8652e7610f51cc9b3ab75350e66a78a9a8ea1a9f3314f99a9672cef1649cad2aeb1a9c579b6b553c5a95a5c99e82ccc99c5e6e53d4b51cb5ccedf6530aa783ea9f3bb29ee196f79bc3439cdb9394b58c30cd7a9de57353cc59b7439984cf625aa748696a4ed9677750a7a86529af3349d373953ac6a8eb2df44ce969b865a6f8b2fc9b9864eb5d67a38939ce9bd1d232768646d3738c56ace4eb3d639d8bf32cad2ecb51d4a51c6b196649e6e5cd9433e76a19274de8e33cd73dcd39998f5ec9be15a5a5a76b252d434eca1a6759ba9175bd1b2b34711740daf37bc93b28e9dd96e325))))))
(br 156
(br 68
(k 7 15 0xd5215769f22e458faab29c9997653a8c3ea469aa3eaa8ea42abc519569505d32822cba328da99aedaa5950a3eaa43ea8a2eca32acca1452a4cd1729daa9d23e4cca734e1a49e2e45d7e21a91a3e8baec87a3e47b2cbf30a9449d0d2fd4a2fccf4ec941694aad1ce6797ea5a6615e4eb3c9310699b56260d6a1a9aaac4d2329a43c3c99c35b61452ab5)
(br 164
(k 7 14 0x17ed538d3751d6752c9aa8e71aa69bc1c4d4d95349d8fa6e968e393c344a8d94ce9651d275f9557bc5c8ba4a2693b4509ac1e4e95a8edb28e9daaaa29ee5690d6cc3c2ab333dd478b95a71841d174edbd7d38e4b05)
(k 8 17 0x8d1c6d514a92d145aa4e2aab282992414d329b2d30e343e97644d3b5a99664a8a2d4cb2ecc926ea52c62fc7d7ba5ad5514c36513738c9ba86d5b6a6a0e389ab29dad4c9aaa9e6a61a38d37434a5929d41c655afccf15671b0caf4c95a3dd0738d372cd4353d1f43d4a5559286b64529324688f91e92a0ea551505b289ab53131aa61753173623e96aa789aad455354a52370b590b51f4a2952264cd37266464de2f050d25291a2ecb32b53782c9446c353a1264eb1a86ad5050f35f94e5d9a66d9749a1864ea0a5da94ad435556c96420e8fa1ab515525414c90db5656a52992929d71a295555b54d6ca6a4950d0bf9294f56e0a8d19d92a0ac69d430e4aa523eada5a53b5486ad48997d206d58fa1b4d1aa52abe91afb6d3253b91)))
(br 130
(k 8 16 0xb92ccc32769f332942e459309b24ed14750b98fa26173276169ea596352e6e6cabaaab4204d1d461a4e56a76769ae441c6c32b5374e964498ca46ae64a3669a234593656545e8ac6d644ccf73088f2ad376c842d4faba765f4f799c7d3aa587326d7b42d3b8d86c95a2b2b1ccd2b4ea2ec31866995a7bcec17f6f33d3aa3afa56abad70552349935d3ab9929aa55d4f15d4ce6eada56a7c6cef26635d55959339bc5c7bc3e8b49)
(br 146
(br 184
(k 7 12 0xbab9234a4a94136938d0b28682146d4c8bab92d44ec8f2d4b25fa94c36515d2fd435254a899d559059b2afaa2965065146cab914a9dd26ea2e491d9475898c32d4ad11abe94b4928aa391a1697696ae6b29d)
(br 164
(k 8 16 0x43946c32bc9aafa6bafc579964348f2bdae699861dc9f2cd7ea524e39c876190745c93c357eb50cf264a56c8af2949344ab41874b4b50e35d4633cd37b858d434ad1f858afc9e37355f9a18b88da6b75a38a7a96999a6a39c7070bf3dd4729e56b5edf0b62c696de5fc5c9d91a93b3b0dac82fe16d718669ace85d1d1728e8bd66fa9d0bf2ea6abea9e5f45d4491a2644cdf44ca353ab934219e5d4497d4c91a2b37d4e843946bb256519cecb30c85afd4b45)
(br 172
(k 8 17 0xa5234751a66795e6ba9e839434b57e56a7493a5a99a869b937a3a8a34d334689aa8e71995451f441cd9a2a1a71974679de8d548cb0eabf1c65f94351b0d4a2ac4d2750d4dd6a1ae619c70b56de4579765f95a619375a8ad2bd3730d4a468bf2d4d93ab42412ca868692055a468cf2d435cb38990e52946c30a767986ad4e9645f97633d0d24e43aac935a8bf2bd521a4ab39c93568ab3a8bb4349321cba2765791ed328c51b2d2729eb1a4e51afd4a890ab5a8ca729a60fa53b3cd32e9271ac939e6c32b5471268195f7d19e698b467cd48d4e902b9)
(k 7 17 0xd7a5aae9ba676526e17e4fa2e77c9cd74dd67b2d1d230b92976524e8eb9a47131ee91ae632cbb5949f41cef35cb930e9673a6e186aeb664e2e434d07af9cf1b4de8f3522699abe236a59731358ce79a85c9c68bc4e8e9bd542e4ba51cc316730e8f75528badad555df2b45))))
(br 154
(br 164
(k 7 14 0x28b790b9a970758e667b9530cfbccdd6385a8f271ee858ab1b70b3dce793c3486986d912d55d43ac90b1534deb303b1885de587938b1ab30342e9e49e762b4b533c9d35487aaabea8e664edef1f14f8595f8782e4ab6b996739e6bf3de3f2b19e23e59dad3321eaf9b6a5b0e761876755d5fa28b951c6d99e85a8eaba9c6ca9685aaeb39b6a3b0e4f1b)
(br 149
(k 0 0 0x0)
(br 188
(k 8 17 0x9d0f74999657b54839ee4cd14859a6b92aa7babe6dac6ab2267bc8c7b8e791c35371452e56387a169b83dcb941e9eaaccd0b86cb45ad7359e6eae8b32bcf7364c932cbb0af2cd9e6d95733899871b0cf3dd4b42c46d86d9898cf3dd0b8387ba36af364e7868d73dc579cecf13253b666ea3c9c48d0342e9ea986aa16bdaa69bd654759d4fae8aaa875951d7559ec61735958d6753e662ec6594781d8c5c9569bd74a6aaaa7cce261ae77976619567397e8590b83d4c67986739e685d34a9d1e4e28f271332559e6598677c4e361771349c79d3ce748def1f)
(k 7 17 0x5ca7489a862d66e16a514cc8d5c893a473753c7ba1f0d50c2fccb5a89d32e9f1f0af8fd7485ac6a1ccd139d05a9939d44d127559444e9e53d7f5763ea191350c99a5a1cf4f59e4e49eff1f4e91f3dd6586e4414f4ecce2683a6e8699132aa7a66898f84de3eb5b2e1499a1a838b54cd12324eb5510d44d8555512d9))))
(br 162
(k 7 14 0x117a3917a6a1eaa89945c5cd34bb070b9858b93256ba6a2f3728eef286a6a54d0aab7112759c8b9c737bcaab590d7528fa294c24e86ad66f226d24295594e8654b432a5a9d2a495214254c2a5bc8a538c4d5648217ea5177590ca52855196b2c9449a15652d2249d2149505faef422b2bb2fd124ea96921334eb2449d3a8d2045d215730d)
(br 164
(k 8 16 0x52caf53d4d575753649d9dc7c3dc9d57555214953567652c6c0f79db257daa9aa4a96a52a9e30db7332faa689d5e57dba9a12254d6a9b32711793885a8e4794e72a94f76b8719cb5914a72b5cc3a2f273a84ce95554347d24eb553c939aea7984e5c689535416a93d1eeac2eb45296a6a9cb5924e30d34adbc8a32fd4d5e5722149539435d1b615765794672a94499aab51aa429ca5aae4ad4482ee342e6b26bd54324892e4d72eb23850c935cb9acdd4ad2691729a868519b6c32b26d9932706ad73a927564d745d0d4a91752dd4a79ee9392757e3629ed73dd278bb543dcdb1a4814a99152e153b2d)
(k 8 15 0x274d9276a693b35d0db2895cecd743752614ad3556d535552c86baaa8fada86d9486a75732d2965a9b61928798671c4d4f36e662d53338e4e53d0d1ae8ba1a9b94757e97a11172b4ef6ba869b8a5c7d674de8e1b6b39ef4745e9f65147a79476bd541175f9ef1f4dd0736e9e1931f38c6d9933756e4f4d96de42d4cba595e3650b93aaebca6e41ca5a9b1f28e8fa9e87e7449e3e45d275be8eb391fa690f48d17a7de430cd71aab98f8bf192c8b0cad83d548fad683a9e99a1e53ef28b90f17317aacdc8b96a71986224b95d4d521eb3d94859ce7b9c7559d91f4ee9e554b916aaac2d1f9bc365b590a7a4e649b733bc9b35d))))))))
(br 155
(k 0 0 0x0)
(br 208
(br 154
(k 7 15 0x65a0e81aa63175d9eaaaa5aef1319b3cebaa5a5a9ec9c91a5eaba4e9e96f355655563e2168fd4d5592885a4e8fd4ca99a672ae56723eb3b556fae925554f750d1f4f4d5dea1a47e5b5910f2d4b937a7bc7cd5436b235e5a41d0b47d2b5bd8b27ab93550d4b64e8d91f4ac86c9d1b9dd2489a0e5bcf792a3e2d61a6150da49aa224d535eaabe869dbcaad4d7d356bb39)
(br 156
(br 200
(k 8 18 0xce95b6facae2c6c95b50a1dbd5b5260a226a1a476f4ce4a2ad6b5d14944ae26ce148b85ac4c5ad66df5505a94656c959e5555b6c925556667bd4c1852cd4a56d65499291f4bc52c4d23ae9498285a95a7bc4eaae3093d748fa66a59ef252547b9135656b553ab0a292969a67bc948d554956cc342d5533de2647e4e226c62256384df450e5a526baaa869d75551f4b544b5416f2a65a9af3319ef7ceb0b5992905436926a949bea74a4a4e41523ae92f48dc66151358d2321325a9aaa2475d45dab3d)
(k 8 14 0x30aac7549455cf4e320a96ab23e96a84b54529aa3a96a92a26ac89b0d21a92d14296cabe92a9687198461a76969c69d5670a4ec4152d39d0345d3a56d664a2a671a3f1358e7a0c35752544cc2a513352a74953661a0ca4a9748d13aa50cfb2a0657d4748d973d13aafa5e71a570d13a9ec968a7110d5291f38c71afa67ad4ad256869c692a74d584896c5ce34353db19654967622e7b9b32b14b8ba5eafcf50738d0d4968b49))
(br 162
(k 8 18 0x354cf51d6d59d554151313350cf742ce332ad9969c42155d0c3969c54a6cc344d0c944d2d48ce245d09b6d9452ada8699e82a7439e0a4e92b57d3bb2a1ab90d541e2e5fa06859c68da763dcd938d0b556561c65fa94d5968a586899c6cbf0b9364c93560b2bb2d244be26a4a0e71a364bd1b8690d9186c92b5514a4a93a6ad254396de47b917b28f72aa7bc5e76296afc5d9619e619971741e0652e9243d475548799677a934b40e5622f3b0a759d4736eaaafc0c87a574997867ac6a1cccc35e5470cba9ad6a3a76958cf2fd52a5c5ca3a5e71a8695c0c52e2f070c9275ae38d755ad4352d0761c2e5a2fe83a87651ef3b4b50332e473d14a6485d19e8da8e999ce779aec91c65f9eea5309494b52357452c0e7a268cf42cbf55cf72ae7ba5a529cc6146ca4a5a52aec71a7a91c0d3b25)
(br 158
(br 184
(k 8 16 0x206a4ae5538b953555998fa47591bd63585ac8d33dce3ad99938eab132aa21fb1636a671cecdbaa629e0647d2f4ce1e2e55391d8c4ed2358e677511338e660f76ab16a9c4e3e47ec69191748ce35ae774b2262b35315e54b563e44c58caf6a913b2aaaba9cb1f5c88fb0f532e6762269dab31f7191323e81ae4e34ee5e38c328aa72ae6475d10f6aaa654d99b68d548d53b189d356b27188ba0685d4ce39dcb4c5b1accaa66b871a94c910ab2ae6baba8a9cee5b25)
(k 8 20 0x12f44d2b47d0355495a76a1a5e8fa072d2774b25763266b197e58e3f5d48ca4c9c6495a52aba2670f23e72cb55548d2530eb240c2ad924a94a4c98681c7c81cbc8495e99a0669ab32548ef2425594ed6558e935308fa47534952daca4e810b1a2691aeea625b5348e962475381a4e9d0aed94e552c41caf3dd03b2aaa72d4e3e555053962e54e5e54d4950d559595991a4eb90679cab94ec99172c38f91f3de4a9689dc7cef50d5544e56978aed664614a42b0caca8697afc72ae52393b8cb1963baaba91a5e9682c75d61c7d2f0a742ebb2724f2dac91722f27a4b54b2a5fb5))
(br 150
(k 8 19 0x1174bd2312b35e9651d23a1a4aa9917aadc41de95a874b2061330d4ae9654e86d7b8db5893224ea1a6a8718b49d434d50d7a9a2f91b186a9cad7b6d2450c8248d0b4ad43c890b50eca21abcd968e28652d43b2e46a64484bd25356e3a56746ae3436c9d6adb4296a671e16930911f3bc9d3550d4940a52572ab29ae6ae463e0ea2693b956b4d95d5652261a35e4b0921a38cad8fb0e9642cb8eb4a99c692e9456d541d4898fa664eb54e5a48e314b0d3549da3d6491965bc91f41eb21a56a9cb595e585a4c9c50c35dee64966a9c946d9ef0d52c8d8b5868b5a5db471899214b52561a56d56e244820f7fc8c956d2b64294e928a559525c896b0d2e355226b33b)
(br 170
(k 6 13 0xae92b3b0e337a71dc6764a9ab3322616b2b77abbb1aafabab2cee922cab92d59532aa99c65c95ab2ced49b89a5113414d399dbd0d5c6b325)
(br 164
(k 8 20 0x8fcccd51ae839aa1ae7bae4aca94d52fe3f652ca2ce5ca96c8d96771b2be9d90532cd736cb7c3d1b05c93a529b687e474b635ec599965fd2ecb2b2368f9aa85a578d1df2f23618d59566bcb4a6accd478fa161349d1ab7195df48794b95db48d95a97d74c6a0ab28b3cbce357d6554e128b879e96b22168fa0e719ef4b9d8e34257dae8b3a0a7bcee3612f414f799c242774aced653b2771bb8c946d97e634bfac9aa30cd52fd4a5cababe8a9d2d6745c859c72f2fcf72de38ebb5992c9c45c85294b99d8db58cf73249d2e6661ef3b56428c8d9da4e84d764a1a65c9925fd94b2a74d94974a4a9aa5b4d914b3dcb98da3e5fd94d517d99aee6b97eacc96e30d)
(k 7 14 0x57415e8dc9d9f62d2355d09396babbde447e96a1a1aceb5a424af2fc8911684a6657b24b511aad396ba15e5a95a4153af312fa5b974b590779ef0940c91c4e8661d73a396754d4356c899ce679ef575ce7651d4325e5a9733bae8b91350d2a66496a81b32869d43cd0b3de6681a76b371))))))))
(br 156
(br 200
(br 158
(k 7 18 0x575492ae5beb22971391c946da461eed92b297d5d03525570525e91925b8a9f8520a47cc9c2a4a496469d24a1de799a681a6683c94cb4b6b253d634269220683c9533ae9133de475312561513aca5e9191348e0ae32a664d343262e87a3e9191faca9a71d54d8aba97a262eccb30ca78fa465755f54d4f21cc348cc95362eaa91314f1f45d232a532d5)
(br 108
(k 7 17 0x1254152f554aea92bea4695a5a15e9fa0e69a3d3340e4aaaa9b531a62662bcd34fe267ba477d1d64a44d4daa8998292a0896b9ce7b9947552aac5f60a52828df4752954992a7483a062fc7d264c389a4ee311a2fb25649324e92b0d)
(br 78
(k 8 18 0x5665a5ae944b54f52ab385234afa9ea9833d038f9c634ccf7b8cf30e679d616b32525489a86918e735cf79287ba0699e74999c785636b3052064cea644d07496de9696f6163e494c32d61b350539f50538d8d4b6b2d50f743e0a6151f3566a86d2489a4a8f91350e4628673c14952d47b9ce91a072507390ea5b0ca5b3e4a5a92b1f29ed5ac90f47e937d20e71861ad4c90c381b563e47cf716b33898955261b4d14a67a124aa9a4b461a9eaca9495c2855abe9d93297c7cef3dce314d50f731348c95c25ab6d)
(k 8 16 0x15a64c94992d62a713426fa6d91f49eb286ad50516d24a925ac87294db23d595a95547d255259255527869055351744d23325aa265272668f9c638e2684a4e33ca749db6b512547d2faa955aea9ac92baa6cd46764a29c8f38ebaa5da9d4294d332e12555438b8fa53a4a2ad4d11329cf341d2349556c934e6643d2517d1750a9aaa4478de9a94ead2559e2b636e66ab23ca55a8b514a5496aab8f8ad1d493a3e44d7ea52b252afab1ad444d494b4e747d6a82d35c623eacc24a51c6679de8faa43be3eb5325aa89))))
(br 164
(k 7 13 0x4150936c45eca82a4b6f20a5ab1ab2a7a96a4b531478fb8c24b094e9b2b6df414a81a74a79a73d8ba0a13b1f36e12d513a2949d3de4a6a9b30d0d995a0e45ccfb28878a55ae9664abf179ea1a71a4b45)
(br 32
(k 6 15 0x1b53557d4345a934daa9ab6a1a6a9d445c5994ea507d33c6d1d59242c256d2d55641509718a522f6d425ab6551416633e3f1325ad755913718aea5a7ba94cf22696ac6acf05aa294d53268b3d)
(br 90
(k 4 7 0x4ece31c74f41d0943525)
(br 106
(k 6 14 0x14a84a0b654b44cce395a5e14e84afd3b296afab69da56a7b0ce32ee3e96a7497a56294cf5ad478b89994e8baed6b4ad5f52e3e96cf50d)
(k 8 18 0x674e72c64ad1fced9452a12a788ba12a7a94389cf052553b850bb38923415594b55f4ec9445ccf47eca33cf741e0a6b5055664a11756d4db2a4a82c4e7aab2269d99ea1a0ead89d33e12aca66a793348c89a866bc0ccb4b4324cf89a67659e93348d2dce94725a819ae65cf5072ca4eb3caca7b3392d4c2745667a96a12a5c2903212aea6713b290944e0a12b5fc246199e65c4d4f4ec186752953a65d664ae3047d095670ada9c430cbf51cd733ce30519e34cbf414cf38c94954e88f8e2ac933856c829e5dc7ce3529c509b6df4999de71923a399e1a52a4ac8393252a8e99c8db238ccf366dab2897a2fb15748b9866c852ec6ca82a7430d4a991865487bc5ce348d2f4ad4a648af30cd933d32719e88b99e7140c819ae65cf64b4514a14a92aecc32fc953253a6c8eb0d))))))
(br 154
(br 164
(k 8 22 0x13352cbba7a9a9d5955f9599e9ea5f0f2664ce0654c73a176fa7c7c61cb7ccc4ed5e3e13b1f54e5aa5d6479abea1a964cc85b174b6b92b54e9f252166ba0e0bb2e4b532cf78fdbe1e81a973b05f99f0f2566dc1cf742ede20e72a176f5d467cb57219f0747c6d97f0b3dd2da9c9c96a7a9da9636cef3ccf742e4ed5081a64a5c953ab2a4ebcdf4b2a3e596b247e7642c6d9ef3393c3459d5f52d034eacaaa987495792f32d6c64f1b)
(br 172
(br 134
(k 5 8 0x15756d3f52d272b68fcb459d5b52d43d8a4b652965554b5ce5b79)
(br 150
(k 5 9 0xaac1c2d5330ab2d487b7b0c61ae53a555275bef31f)
(k 8 16 0x13f5755749491a1e14eab8f90747d0f40c9aaadbc2bb1f45a6635cd392987530af29d1e47cf714e8f5295d1f4a7116579ef2554861a3ccf5690f47d275a8a9394c32b4a7294bb34cb5409231cf2715e9f9eeabc7cb555d94819ce8f90b29713217273dd1fa99072667bc4d0b5550f27e879eeaac7edf79059c7d863e94e5a99e979673dc879ce83a5e8fdbc8fd4e663dd0b4bd0f16f61a9e5a95f1f48eae12f48ea7030c314ebf2d63f6f9f91350d07a591339d1f11fa99ef2523eb2cf48fa4b9993a742d626839a50aa43b4b951ceb58f8aac7c54cf399a8654d3f8f9cb5dbc82ae54e52f28295e72e9599093a2d3f329a6578aa72d767a49ce748cb7a0eaeaaf1fb2ae45a90734d1227e93c7d074e95d5954bbc893acbb123e919a6978bb3cca534caf53d75795567ad5)))
(k 7 16 0x27f1f494ad899c1d3d356aa41cd515383ad53dae8d9b0e9712fae94d42d5b99a7ed726685c1d7247d3f4cd4ab396f556ee40cefa593352d5b295ef1308f97775a9ab623e79d4eba9691f40ce74b69aa588fa175d5354b9ec9c8f92342d1320e739df27a990f44cb7c7d3a1e71348d0b43c679ae97c7ce75c8579764e9ef1f4bd4b6a852b5487ae65b4f)))
(br 162
(br 146
(k 7 14 0x38ce73dce5aca5a41cd72eae46b9968b9eea53242e4cb1ae42b24a52e984468bf32cba4d19646883ced035248ba072d217732065f93e61c8c264bb4288546e55721ae4797f072cd130bc9672d525765791f173dd4a1af1342d933d27a89a16ab95739cbed252db790b4cce34f523819494b469324655d86197e7b9a76f17e34a9289aec35e7a71c0d4a9d)
(br 158
(k 8 17 0x4ec3e7655a16d7277073dc28705c3865976a51df6b32696365030e2cb596be32cc9aac5c33e662fca52cd3242d032075f554649ef3b8b85fa2eaed645d932a551cbca76aeb244cb6e1f2f0cf32cc92767bae666619935fc6dcbd65bc979a38679ee41da632597332676b51c779ae69996839ef3b1866797e598a565c0c6593a779ae59bccb39de83d2e2e36cbf26547276a3a86c3192a3a9630ece65a0f1785cb4b59667ba664bcf78590b2953b54d2f8787997e6995e7b997535954731ea39934b25a9d997558bcacaea9681a1666ce55f9171525793a51a9cab5548f22f335d82acbb2bd338ba8f0336d0b38c2fcab23d4b073bd8615e7291e9913255afc3bd0a2aa0a599cac35c8f715e4e97eef30cdb42d9223cab38c5e54aaac1d9723)
(k 8 15 0x65214869854b50d38b24a925441d2b53e2ea529ea490e97a8e82847c5d4396a4659236a7a46959722e6da38d0351c592e4529736d96a0a3bd6f43d0342c38cf72ed3382cac52cb6921091851a556552d1865d8e230a9299a949586a745c9326a93a9194a9d8c19eea5a072b50e5a1c4cb2ecc9104998f22e9b538b8220a944ca14a3a46b9868849ee8b8f799c6c42f1e1ed3a4c9aa6d99252cae936502aee6af09aa7b2ca7b646d9666a93a529568bd962641d138d8ab9b3132267b9b3079782eb249936ca5274950d3524ca2e50a4a94b2f868f71ef1341c6ca66b29970d918719725d0baac8c336cd52955983d9c839b26a92b5520e779926c9c65292a4e9ab4909591d0e5b79)))
(br 158
(br 106
(k 8 17 0x55d5557d0f52c64d74a9d8c538a78b9ee81c8c2650f89a9f2f05cc8d2fa7ac72d1925296b4ed0b6b9ee42c58d76578951c53ac319e618bb648c35cccc5c9865794a54a64a3865c3e7685a9e3e4fc528f34b0af274bb30ca532626294c99dcce2e22687abc33e1eb1cec8bc0c33e6681c7e5e186b5a66d745c99ad6819971321f3b9591721e2ed4b8bdb429d338f8c387d8c186c98ba173b96dc5272aa15e3c93a7bccd632ab3f18653a66b9d763e17267ccca79788b29cbf30d1f9685d881abc438fe4195ebb275871f1b64d95e2754361c9c42d1f48c6dc9d872d4bc9795d4fd2d42e3e4fd5d9192338cdb50e4ea725a332d750e4e8bc8d64574b89ef5f4ccb8ac664d2e3e9796353d59968b1a9699c7d174ee5635caf62d1f45e4f49)
(br 92
(br 216
(k 8 21 0xaec652329687a4696dc5092baa68b1885aec7c8fae681cccb9ada41edf27ac852ca757485174976195d4f8a722d9e55c7c5ae9e4fd5d34c8bacac61171f575af0311653abee24bd3b133b8d8d5d0b1a67bd6955d8fd656da4a1305292568714eaba22e9348d5db8830cf34ed262645d576d71f2d7174ad2d49c8105d8fa5b5913b58ee2acc8cca23e934ad174b53b48c1ef1f49e9258d2dbc90241d2d45eb291e450b6520e96a4e919037508597f2d4ac79a071f45d2338c28c9d8611749d3b819c6c327685b5d3e1b4a6945565acf73cce330c216a7ae24bb5cd338cf33dcba9348d32594e33dd2d40b94565239989348e7e5cd3b47d6548eba5665b25)
(br 146
(k 6 10 0x63d2327ec951d59153526669f992a3e3491aca4ba7ea4dd434c5524664a151a206652160a1ae651ae67a14bb326cb5d19241ce354e7641ce3b18c338cc9656b32d)
(br 114
(k 7 17 0x1866f166719e64f893dad176190e5d061d4d2f45cf32e85fa5a69a328b9e65d186559ee79a149db2979a6a4c5fa4e619ef230ba479464590342cd30936baccf74c956919e67197e09342e971f22f2d48ce36190510b65aedc448d272eabb591c67b8c3aca9a811714cd5d79a0ec9)
(br 170
(k 7 14 0x61abb1f32a55c0d2d48c97a06b190338cc33de3e96a1e918c364a148fa46a5a069693bca8c2236ba4cd2b48cc3186c909989e652d21ea99c73b1935d42dc4c4864e250b0905d38e5a9fac6b7867c5c538198642ce340c3794ecf32291b2471b0d0b5910a2b26491fcce5435d0a64d76e24ca1305)
(k 8 17 0xa934c99165a49a7092b41342a9d266a5986548c21c53a1e95b7157427e2e0af19c9a9348d162c8672b54e378ba849328d0bb34d63aea76a69991a6ab89b5daca12576924cd5952499e646123f5db891f22e919a68132413ad78ca64ac91796a4664de4176d64ad17499930914b8fa2e8c893999534cd6396a7658e4648eba5753b64dc6ca6515d8c9498491f4b527bc99291899a5a5112d49a8e91a655db8dd4234c3aea9a11a8b14c6f30c5db8a9230a125514fb29654c899234c9ae8c94cca7e346791a64d746199395246994ecb1b1a87e1448d3271b2a48d0f33ec658cc9b2cb6e259497a4f5d2c6a7a1eb2a0b71a487993640976b1b3cd348cc3325851a667993650c38f8c3326469788fa4664c16e22065b95ac90f52d234b4aca5a9199247d1748d2db8d96f22565dd942e91b495e4bcb261285)))))
(br 113
(k 8 18 0x11f36d2312347d7647ca73dd9647d0b67cec2e2a5274ad8f81570551d5f2ed4a5693b1f8391f41c83a76324645e5592b6a9a76670791a5685b0c77aaa8f9ee22c8faaa82a65234acac903b8c95195f9254cc8f08b4cd4b1f554ad658ad5549967877a0ea527555266abab4bb61c4caca4a9685290e4eb0ca913b30c932ad4acb186a5afccf8fa162ed4b526570917950cb36d943166a1a3f5942d4d48d8618697a16a1d64db48d7e2bca92b59f27)
(br 169
(br 132
(k 6 13 0x92a0e95a3ea325e6dabc2cc652163e9790b41e4a95aac6999661a9436d92174e5255ae2ca651748d679651749529596a91869918665ab459857dbd4b6199235d769d)
(br 164
(k 7 14 0x11730aa6ccc99aaf255e440e3e95a0ea39ee858c32be1e4cef3630f72cd0b99a2e878b1e450f3de3e45e5e96b1b5925aac947b1db4232ef41d0b99a061ae77a0f33879ee09d3dd65b8b1b3352e2f3b0b2c650b9991f87a2e43d173de5b4f)
(br 188
(k 7 15 0x171b6971c5b2abbab2b1c7cbb93ab2ae2abb2a6990742d47b19035ceb3251966dc8c2ca81c650b43eb236eef3315e47d2548d7e69a649f9ee878af91a5e4650743d0b48e674f22e176b1a94932b4b7b229d09351e26b1d2e3e296abc4d5958e4a1034cee29d2ee46c3)
(br 172
(k 7 15 0x1a665ad645d9e6d9932d0d7274c98bcfd5710f40e5aaba2d630d5a7e65ac7918fa475d1192d6abe472a23285a1e8fe4523ae8d332f63330ab5790b9691345d0742eae17ed781859a16d7998a569c945195e5d84b523c8b64bb24d4a1235d95f9156892ac6714652d087b797681e453ac3)
(br 196
(k 6 13 0x64a46bb47cf724a91a74aea4a325555350b19252ad74b43d5d898b5d2d9963513576da29492abac936cf79d8859935d1b685cfe9e5b53b1039fd3d3b71)
(k 8 18 0x2768f93261e543cd174b64a2ea61d3c7bd8f2b651054c97653c9930f2b6d11fa798741cafb1a275d0998fd3448d2f9f88bb0eb5c4d3ba58c32aec61ca56932548b3529b73b24685d3d6399a4a2944ed92569631b73b52854c153bb6e443256b8f8db5ae5e91e56ba2d65291e52d6330d5d55c7d334ac4febeb9c947bc8f1a21664db48b9e681a1e7ba173b21687a8f639686ca3e9ddbc35e66bb23e99a774b0cf51e3e91a4a99c0c16519325ae294db42cc99dcb53b7114a61b2aae8ad196da4153aa693b2aca5a743dd761de819a71725cd758d07618a5c7d2f4b57e44d0330d25364bb65a9425ec3d8d0b4adae89a9f6b20a83a5685a26db0d32ccdb3bd0b41ccba7a267bc8ee3b115ddcacabb8c3596daa6891a5e274ad2a4d32964b3f2da52d7448e9f331868194a5593b63232b6cb6e399))))))
(br 78
(k 8 13 0xbf48d5f25684aed4b2932714f032da1ee8fced2fa486499f331ae8fa9c919494ee3ec33948f97e49d2d41d863cd9291c96b20a5ca92340dca48e4b591ae89cbef24bc83956899ee6dd64679933b84dbc25eaba4e20f334be12968d7928a730c958fdbeb2bca9b991ae91a269d976818cf1de958c98fa2e91ccc89a46a4a2e8ca3f3f11f4ad8630ca75d8a751d9e6497f0f2c645d19326760c35292b95accb6de3252336c4c9233bd4933d2d1af1f618bb33cc98bdbe9771)
(br 64
(k 6 13 0x14e5db24ad294c32643794e459666989f19e3f9bca7659051d48b554e544c3beb325215925bd033bd1961932ab19235d3b58cc5c9d5749)
(br 164
(k 7 13 0x45d0f425965fa954736cbb29a46a4e12c6f24d5a2ccf315949d2b61a7703166ef41d0b52899c652b425056daac82ab62bd8733cbb3de76a59b64cd4b4eee220a42b5d3b0db394b33dc8b3a8a23698b3dcca42e4556c9)
(br 216
(k 7 13 0x29d9f592b49917e29cf765a9454997232467ba5e84b6c8fac6b69869da1224e92b175f24685a3f6314b5d666f206296a945139475065154715295a2d0a52b60a35d4392a5a8fe66b223f5957d43b28a9a6848ebaad92342e9682acaa6c4c91db472a0a5bcd33de4a96d644b5633bcd38cceee2ab)
(br 184
(k 7 18 0x43c92a467ba3f1323f4f25e91a5a92a3f591766c99e8f9ef3b14b8ca0a959059288b2bcd32ee2e8596f34c679766996547edf3340c24cd38babe85a46b5d2cad58c2eccf36cd399a5e91d74548b3529932522c5fa662629b132669f9a647ede96a075958d861a661cb50352c8f9b75d1de8f9ee81dbe76ab)
(k 8 19 0xcf1bd2321253b6c598f7299b62ecde35cdb5392f4eca736d43848bb29d86c91b6519a6658de5f99736d86a514aad2768f963c5925b2ada49d13ae98620e8ba66d7226b340c81a0e6b9de4a9665f94f1f11f32b0cca9ca4cd1faeac63cd633dd0334ccf928db34ccf40d16538b195a6561e2eb223285a46978c5a5ec98fd744bc91dbeb325cca9aaa90752c5d9a71742c8f91f45edf2719232cbf3bcdb34cbb29955379171315aa5ac620ea52b563b7b0d4d2beb2aaaa6e66f24148d10a839054bd2b7bb249511aad2949da56a1bbcd324edb1926994a2fcd349c2e12ab19e2165f9a661de485c255699))))))))))
(br 140
(br 174
(k 7 14 0xa9ccd4b38c4fce32a60a86b0a24a7296b331a69f9cae314b1f436f3590c2d651b434b95f71b4956cda86bcbf1abcd3438d675f4af53d6f54e664cce346e4a23e87ac686cccacc9d4f46e92a6d9444e4a173255350dc6899b950d0a589b22acc954dbc9131cf43536cb71)
(br 166
(k 8 16 0x193752545b5171f60aca8ea4a8b95a8b5324d7daa246189d9a689a7f6b36cc98d9052d572be847912b525493ab275415c78d20a1ee67c14e3938755d91f4ece381a9696840b0d2a20493564f75aa744bcf75a92a172acad50529eac9d45a9871a29e8d8a753e5697c1461a549917281a7661ad53a13b3b35d5996dc44beda4b72aac9926bae37924e8b9ae5c838e4e69ae68622f2ba5aae2971f55c8bb3ce39d8a99eeb52745a97e7bae4e30c358ce35ab6e5a22687b0d172d54f16aa7a2f3b50c8b9727b9b72d5e6e365)
(br 164
(k 8 18 0x696b27ba363dc719ee5ce96e22e24cd925c6b73b0bb256668b9ef6323e7ba674f0c92d6667b9a6619c692d66ea2ea86d645d4ea27d0d2254ad753cb99684b63e7ba5e99a8ed7171baa0a4aa8f3b2b6a39ee71b1759c28a5324c2d655f93881d3da510345e4b5949efa294f725585396da9d2eaafa4a2ea4d2341c7593aa4a9d436e25c559bee34a9a2e71a8e35d4f99a862cf8728e6dccd4f10764e668f9c74b45e7692893a95432de938b550db664cec929af050d352a1b1713343d4b45e76324bf45e4fa513a869728be3487ade93a2e2de5fc9d6a24ea5ad71a92d672365)
(br 178
(k 7 14 0x73b23431053dcbb35e66c4d3d4b2961b72758d33a996f55d71a1cb458ca9cc96d2eca5d8e5b4712b45eea20e8bdd563b8a8ede871a8d472b6a1b6d1722f4b1c66793338ccf6de465a8fcec61cc9b3b0655ef28fac6b796f43d5758e764ce9629eabd4d631b6679c69388fdcd2536d33a9d2c16b536790758dc73b0e32e49d9dc365a53c47e76a7ad505c689de2d0f54e8759)
(k 8 18 0x14f4ed5356d950ea4eaf37133a1cb792e65a25ae52371a13f3cd4bb798671cb543caa0a1b155dcab794a5d92a93a7472e352f656fa4b61a6958dc2882ae57d434750998e39fa5ea5136fa30e5a4bc4dc2a1b792e6ada7626634a943aa54b511351e67055d93f51c47eeb3bb785c96ab694b1f5cd3ba582cefb3350cb54ee065e5752e65a9db8d64a59279693314a4cefbbd6949ddbcf70e32fd7950cea7bc9cd2d2cd2cb53a6952d29e4cd179da8e53d1751cf7b7a0696a76e325)))))
(br 166
(k 8 18 0x6497365254b524e9d1334be2638e4f79266b1a96b790f52d8518657ad4b93253a30c6ac5d4f4cc8514b46d0ab9b28b516599e66f2255b2352389d4c8de4d9aedc497aba6a8d55572244d6430cd72e53a6c8db45e4e31e1ef1f41ed66dd3cb59b727bca762d6a5ab68ba8eb9b525cc7d0750c959a96aaa643c9d35572d720e38e573bb88aab32bcc7caa96a72861c7dab91accb451d0f554d52677d8fa5e1924a9725a93aaec7ca5a267b93a3dd477191338ca73ddb7330d53255dbc93a6ccbe1a364e31855ce668595951cd971c7c51d638fd0e5b090b79769d3663f05)
(br 150
(br 164
(k 8 15 0x212a7ab6aacbc3649d6b9ad84a9f6b1b6528d54e90b49d97554a52b5831aa9dc4d4c49d3a40d0b4ccf352871b65332d75a5689d0d73ce3e87a2ea5d29722e5072b4d9aa9ca067e96f24ec7cef435ab5916f38cdb46d0d2e92a434e33951b5295a43472d64d714b091ae5648ba1695c25aa9294a72e34ea5e45c895bcb5c52c24c21743950d5ce34ad268b9a567185fab3756bada34b25849d46ba1271a36a50f78fa2e77a36d52e53a2ea8d9754c9c64e97675394952b4619969595a839094bdc68da95b371)
(br 184
(br 172
(k 6 15 0x38cb93545bc6ba0795275535296a5ca8e5e4719e6819869d2e5aabac7c569865c9aa6ca77551913a82d4b9ca9ab4bbc8b532452d2d752e5474e8aab25b30d172868eaceaaad293b51d3b25)
(k 8 17 0x28f43256a1d2c47d25a3a7e879478bb5d5328eabafe36ccf2174b20f3f2a6b19df43c891f52d43436f21b7935bc6497267a2e91d2d43c28b393b4713f51d4e4b09163a18a310b2ad676599e6bbde4a0f74cca35da9499324c32cc6aae61a0b386a2ea51ef23c88adc350733d436da973b28e23671ad6a3c7d2ba5a8622e85d2d474fce32a4a993a86a8eb5254a1a962a4cf3093ad58488bb5428e64d2cf74be3e87a8753095356970d6b8cf35c3296a729849d5c94738d5346c7195f3a93a2e6ca6cc341d49d365658699f4b9ddb46a8e343595254ad3561252d0f4fd170b93250a3c8b938d532acdb1e56a175ab09b28b295b091aa4a9328d8e5b296a61b686482238af3093a94719e9195664bdc9999edb52cad9d875324e32a4952b5b355))
(k 8 16 0xa9a9e9d0d74ae968394b92a9e59e77650e35a8d523e77ae6ca6cd546d883d969623f4b8b94b9186bd2e4a99887a376536d23a18b2c8e9e52d4353e5e213235acd753ca5a6717266a7cbeab792129193a5c9aa7192740d3345d4f1726aced4b1c63a9ab558394b1865d97e32c8130d4a42e543a90252d4a2fd536521e79986a5a9e4e9025fecab50c32052f5a9b3552ca2fc895a93ab9071b0ca741d4f9f8c3a5b563e594bf2a67194f40ccb23d125fa949397eb5107b2ab430ede71a4f7910b40d07a590335d079da9e9d9285a9d4b92945f9aa30c59cec61cfd4a21573650f74bca349dc6294d530cb52e697791a67998621247a4a77936bb20e87b0cb59d8bf2d67e5ca743a90e2890254b661b59)))
(br 170
(k 8 14 0x2cac696aae9133b5b563323591c65c6168da8e5645cc5cd546d4736d0b99842c2e63e6de972365364ad2b26c95a5ce355d9d98d13f5ca36a5d945c9ab7136657091b2b297d594bec26922473f40d333dd172667bb5c9fa67134bef20ab99a5ebeb24ad4345495b4b0559c6a34bd133dd5f99a1b7914f99a2f65ac899a3681b2451d2342cbf3de1297867a0e719ee3acfd3350e26acde45ca0e5aa46a3a1a434b94fd922a65ccfc869c65cd1d43133a3a868be2d950e39fa8e999ef4fccd96e325)
(br 172
(br 146
(br 184
(k 6 13 0x30e66b1d251744c45ec6abaa74351c38e86a3d750d147aea1ac2b2a4d2baca9925aa1a7529221689aed475bd3bab8a79a7051af1342cf7998899af3358cb9aae719cea7a67434ee069d)
(k 8 18 0x40d0949d53316424d3a9d9481c2c51a1679ac667a4e819ca69b8cf7176468ab5948d4155a699860f755b654a15f5313683aad9235c6b95e53a2655b24ea156bb34cc94496b33163394d3be9093bcd3a98e534dc67b8d315671a8d133de677921677a0e6b873aed03103be9c727a185d9a733a78d339c6b9ef3349e9238ce740c53dae799ef3341d27a5a74739ee29d173dcb593c341af333cd0338e924cce3a18ef34c859e669b5c86c9ce3a58bea7553a7cbc5fd0326cd753cadb78af58cd3a98cb30dc62a61a55c7ba0f4b20f0326681aaf9d49c224adb7973a996355dc65ae9486e153a52d175fd6341cbfa06e3107a5c3420563b7aa6718d761cd386d76cb3b))
(k 6 17 0x2fe6b98d33ce55bd5335d0b5f64e87a2f6511f43d2f52d74aeafa97b54061afa97a95b3753563e2fa5fa94b52762f7114b57543276a1af28590baec9d17b28979ab75296e30d17d5744edc63f05))
(br 182
(k 4 7 0x17d51ca9afaaba972b17636e972f25f0d)
(br 174
(k 7 14 0x16746d3b4bca1a36678b19933fa9a169190944caf1c73f9791348e67790d79794351d7e8985495a4fd0b51d7e2a60a712762969f91c694351c699ae67c4ca1afd05b2835c6d27cbf2b4b51c99365235721ae33e2697cfd3322673d0ef37118d366766da4e9789da9e84dbcb2a0a84c6c9db8c6ba136b4bc93a137d92849cbf529925cd957d3661b49)
(br 188
(k 6 13 0x13f173ccd1d53133a1909655279f8e32c66b95a6496b3f4ce9791085b1b094cd478f8a7a2e7bcce36c2aea213751b66aadf859784ea06a9e449792f696e309322a9d8e4a43452993255f64f49)
(br 164
(br 134
(k 7 17 0x49cc93aa74d545c4253a47ce73dd771fd0f35d5f495273559243d1736c85a2f272fd4a24e852757365053caf2fe368f89997a127505ab52e6ea6a89d94784a9e5fc6c6a972c7992a7a8e5fc7eca46d574bc7b9873392dc4b29aa134d9b89137d)
(br 147
(k 5 9 0x6341f4d52fd436d8d52fd4b6522e97df430cbf528a9acfa5595756492f45efb25)
(br 190
(k 6 13 0x14b45c8f9c699a4a22e7ba166bccd3fb285a9371a4cd5f4bdb20f7b7cacc6ccc99d2c99aed3a18b5a934d51338f8bf35cd59596f2ee4a9d25ed9b8c2435d1f95a8e54d473566645d0346e5f4f)
(k 8 16 0x15f4bd578fa3695a7495b643dd334bd3b710d5297720cb34cab38d2b4bd4aa3a0b716cdd4839aa5c482ccd474fe36858729736f1b651a1f8b21e8bd4ce31666d90e71c6d479593f4cd532962ec8bafccf82a1e9305596685ae49d82a1ea5dac812965395e59a1e73a2e859de5fa95478fd94b1b5a47cd74bc5be7ea9a379d04eacf3ba5a7fa5c48e358c85d4cb1c6eea18657b258b35c85a2e5fa945a9ae5acbb4e90b2fd4b09b2897a667bc15852e6c78b96494b6506ba870942d8b45d3b29547b2f2482899a9f054edd49d8bb84e96e32511b3dd0b4ad1fb2864d952f0bf3deca468bb0c2b945cc940c5fa953b7192838d4f52d96978d))))
(k 7 15 0x2fe95ac73b25671afea9ac66bcfc82a16b18699cf05294f735e9e152933247394a69a2eaba067bd7d7348e8614f35d09499530554d5f294719ef232a65c93ac99f82cd9669986a52e4719ef2333c8daaeb1a7e5c93ac99d9332ae99af6b7b1623686dd69eb1a7f5f189bfa9eb1b0b8709d99a7ea9dce8f71))))))))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private theorem part3R : ClosedState 0 238 (0x50004000000000000000000000000000, 0x101010100a1118140010101000000000000000000) :=
  (br 64
(br 168
(br 132
(br 158
(k 7 14 0x13b50cc6b2ab1d656b16e30c61aece531d5a2dd6f2ecc7292c34e85daa6cb31c38a92c3529921ae73a76e55c863ced6b5beaa1ee639c6b68f74cea6bb14a64d756facc7c5d9578593b365576989d295b631ca536cd33646997299d5e260bb6bc4d331ae52c2e3f2f10f1b2f741d373bd5f18664c7ca1b2ea621f4355471c7cb39d8f74ed49364ef47e5f2b)
(br 164
(k 7 15 0xa72cd0f34db6c19dea5a0a18e77c14b2aaabad2c71bde3f3b28e8295335d578fa17330cf2e4b555676a39478da8b372aac18f735d1fb2a6e2faf74dd83a9983a390760c6595af73bcdb9dabe5f57535537a5cac879aa2ecd541cf72eaae9ab8d42cd751e3e1a77d4ec6b9a66cdd46cd16572f)
(k 8 19 0x19e659eea397253c7cba8db2dd5757f0ab2afaa3ac3334fc879aea3cdc3653732cd3b689d2e4cb2b495c296d2554d25621f3750d9673a5e2263e9de14be92f36edb955a89552818f611e4ea9d224256d32ec7a6b98e4fb1ab92868fadab520e7198ea1a96ca48d2b50ce714b294a731f0a97c7dca18e659aeabcdcd32ecbfa7697c7d6d30ab6d0e0b293255517664aaaa3955325052ca294bb6c8b39d99669c4e662dd472e4c99cf1b34e6eb7883972324b77bdbc83a8eafa9ebb9189d9b273cdd431b36d1cf4f9786494a4ed9430cab32616779ef570ef5da16325ef3b186d913b48d5352992cb958619965ccad5b1734f2e691997433956d4165345)))
(br 90
(br 137
(k 8 16 0x8f3cd9e9990729576599473cd2b62a873b5745993a29687b02cf2eeda1b6aca57955cd6ba6aba4cc25d9e6d9c63997256cdd2bb2a4c679769596e638ad2ed234ad0e618f74ecbb2cd2b52b2c2ccefb2a9a4a8ad265721c76552a1447d619daae2e6669ba570d554a3a569ba0e7ba1e6388db3cc72ed2b49a5e21e8d9f48721ec319eb9172bb2945caaa52b1cf78f8cf2dcc721c8396e85b0c25c7352d9e6396e4acc7558674a9f48fa675918e87a3e5da959735)
(k 8 16 0xb2e4443cbb47deea5cd47ba5ea5adac8cb436ca7659a66ac340f5aa699961df2f51cdb63c644a9b628cc8a92db94a4696855e77755763223f2912b2d0f39dac695c672a23f3b4ac38d1f9da571948c32cad2cdb65192a8fca44a8ca5245b2db690f4ed4f0a3257021dcb328c95b6c646d92a51c34c0cd48221e870efa5a54839de79a8c8798e77b6cfa36ca3274bb52b0c3be3226b1f25b0d50c8f9b624ccb87a471961d6441d0e39d0b41d464dce731c8fa1d071a6719ce83a8c9592b868c747e52f70cf34c99ad78d394ad2163246d0b4cd6b96aaaaecbe7631cef39c83a6a85d2c779c683a6a859cf2f21a12ecf8ca16f7a783dd0f4990f5d5653de3e2b4ee968f738d0a3958b1942d35436b2b9))
(br 92
(br 137
(k 7 16 0x186a7cad374cd2f14f5da6671cec63c0ccf2d663aaa9192330c69abb334ae7630c6996e7bcceae0c752e5452dd49fb33551aea69e6e58f8d331ccf81cf40fe4bb5e3e859e65b966778d75d9c647d3b40d8e2ed9e33c679af032dda7352669194aac82e90a3da695524e6a8fb1b0d)
(br 134
(k 6 13 0x14eaea1c9594e7399e4ad2d4a576f729eae89b2dd45314a5355554b5ee41e96acb4c8393e958f739d079d93539d29294856b8a5b6855215352968a3555d29535216b2a3)
(br 148
(k 6 13 0x85d3c308d330e5aaea948fa962ec9f4acd3a78c734ec642c30a95af651ae878c38fb9453ece396973512f429cac51915298b6d09922d0a308f7133674bc5d1e90f4bd0b7298745)
(br 154
(k 6 10 0x12f40c59ce753d4b959374ae5f0f266859c641d772313d4bec62ed5b31c8ba78b798f3d9d8a322d3d2b455acc7c47e76a2a5f1b)
(br 150
(k 7 14 0xcf1ee8da0f6b32aa6acaaaccc48ca3b39473bd3ba595320f3b9eb0c3dd2f4cda67798e439ce678e73bd0733cf74bcba20e6ae253305587a33959ed144ae8ea582e9c7239e8bb34ce5978e32cd1f7bd3c83a5e7b93353ca51959ed14e58794f91a165963f59)
(k 8 18 0x176699ad47594596b243d3f9da8c69bdc6b959999c62870f9d899c66aeaa8d538d55a4869bce9e2ecd383a072f23225f19ae9ce46606838979ef19a786999f5953e673714d5567a4ccf33dd4d51d2f6b861a674b4bc5298a38dca2edaaaacf4f79d82e9ee71cf5551e66798e71aaa81cbd6551e9e4f428d039eb54c55d565acc7c2ec8b52cf78c85d9927b93e73ced6b87a0e40c9d9cf1961a661de799a72f4ee9f2b13b35d6b1174f5663e5ad3395c2c34cab9ea8e176599ca559867198e779194dda681cf67634cc5186e510a799aa628d3c29cb3dac8639a677a1c698bb394d32ecf69f2316b4ce76a79ef1b10358e6643e56a78a79335dc3d0b18f0391887a86779332154e4cd2b48d76a353c95a7e8da6e25cd339666a7bdc9b9ee9183df2a3d39569accf63345))))))
(br 137
(br 86
(k 6 10 0x95a2c9930c2de664c986a52bab795732ce561d655508fa2ccf24d331764eb0eb230c9923ec752cd44cc8b30eb2186bb2654b19)
(k 8 20 0xb7434575565b93659a2c9e93d5368a86ccc21a8da32854ad565b966c32327d0ef5d90a4dd6e5998e1973d55c7198ea7a6aabc7d1b43545277194ac59a576b45855a3e9daecb31b286b146ca3eb7998b3464b731cc5364fa47c79a3e65a76629c48fc2cb361a94639b62cc9ea3eb7a78225ae83a0672a56ab1a6aba56b30cf36d0d6b8ab47d4a4daec499b28fade6651459cac5bc7c83c8c6b8b331e064996e2ddb21ecb78fcd41f5266ca3f0d10324c852de6695a7a91c65869d13a43486d147d629354355728b3d13b19598639e6b343448e7a8ca1ac30313ccd99ea3286b154a24d3547ca28fad95ba644d8bb2ce9e35c2aa3e6592eb72ccbb15659a066d9de9b9989d6184ba4d1f32c61aacd92ccfac9))
(br 97
(br 172
(k 7 14 0x1962bb3d4fe3e4f53b31e07190cf2ae6647e7b0730a4ed3d1aa72aa7338cc3d0b1ce7790f176c9956b1e14e59ec8c41d0f3ccef1df238ca174523e8393d47d4f878bb3bcb328ca52b4c98c94f466ca7284ec668b2d038d3a64e4429ce35d89d3252f858f84ac7e7b3514528b2d4d53a4b53f515355298b0d)
(br 162
(k 7 14 0x4acef42c2929594a5aaa90f5552d40e5633cbb8c9df671674ac3523077d265281ac22ecb3326322761adb11b95a4626ab2a761a107a9967334ad4d48cc98cdd40b332e772b8789d4ce3220665c3d1953d5f4fcab3be473d)
(br 158
(k 7 14 0x28d3b1f4b44ac8d19040cbb2aea69ad8d4f2dea598f3b8f840e1f3b42e562c3634ecab9196350c8fa073b48e32a51aaa98c895679a92d732c63d4b6861e55cee3e43d495ae5a2c69dc7d3f8c93f4ae1623e779c683cec8721e992065dd4cab9184c9aa20c7cc94669b6d)
(k 8 15 0x952ac519494e8fa53acf1f4cca5296c0cac23f6399a56a784e99256e0431db65193aa5a9436cc9b29f6762966dcec71cfeda04a9d53a64db69b1929e55a76a5c8c1f53a4294b36c4e954790db1e53a3adb47d629814641551f4672b7d434274ab6d1f52a0ef35cc728d1f5b6ca4a9055a32d431e46b9dea306b4348f2cd0a3b996db10f5d92e8fa96869de95528abacaaea9b0f42c43d0ba5c7dcb290dba18fa4796610f6d92ea52561aaaa3e2538133d4351d0353555b38a1b9cef33d3ba589523272b6d4ba791f43d4f324d5556932d15a6a92a86851a74aa2cebb36447d5db1a8d4a4acef12a8dd9cfa2570f46d0342e9735))))
(br 107
(k 8 20 0x9eb14cb324875394656967033bcaea9ef714a5694e53cf357632a2cbc1565296e97b14c91e6819669d10a52a06ad1466da5e55aee333342c628a9a6e63cf55752881cf53a40c9d9e6294933255985a073d5389d22cc7a790b4c919276a56049ed666631cfb1f266978f74bd4f4ce323dd4b4cd3d8fa0e5ad3385cac2dcab2b449a66bb52c9e94664a970341e5613a4a9545d96e63a945b9f453e1679a0699d663f351a65992e639765594653a662ecc741c5b9664b9768b1667d2166da9c5997733528bb2952a14a4aadc9731d3216e4994e698a55dc3cf317679c7d8a20abb28cc7146a55b49d56ca434d8a1853a53869b14b32dc99aecd519673a3f3552894dad4f576da2dcfa18a5da66a7cae8a14ea7c7eb30d)
(br 62
(k 5 11 0x2066da9cab52b1ccf079accab52b2c13a7bc642cca55d52b14435966cadcc9)
(br 67
(k 7 14 0x598b33168a4ed8ea50852ed8a05953d1f42aecad2dccb0c24e8f23fb154aa70e51766d92b6298e3168a72d3d4a26c6b4e99231cc956a2c314e525ca32dcc72b54a9913d47d2f46d294354a14a42b14cf4c8cb31ccf569935d)
(br 172
(k 7 14 0x1a74f21eb790f394d58193f3be3323062a9633330a52b4cf3253387cbd0b1966a98e628e33bcc78cc7c8fcd413387a953559a4685cb42ccc528d4aaec342950f3967ace85d8ef5998ea58c99227aa53bd2f6282254ea52ce1b45)
(k 8 18 0x1552650d3145b58a2cd3231cbb4accb5690414e77a9eaed0d331aa77c7c51c3576116cb3bd5a4785391677aec87b4d6621e55a928da534314e8f13791a52979c68da16b30b353c7c8f8b3a7c658e176978f38fa573d10f4bc6f5d98e4ec646160a97a96aeca58aa5094a5e8db14c940d4e315034c9663bcb399933214428c24b956cb3550350cb3907a19de7b87bd0ce74590f41d43a7aec3bd1b42d33699e64e9b2738e73bc53bdd7681acca18d6a396b53d47264b272b1c40c59918bb4dc9713b5d92e5931c792763294b142c9330d52d142cd1f5285b966868596291f23c36d03339aac52ce76a5999920955d96663a94c91764e9b27298e82d169e18a5998ea5326ba55))))))))))
(br 151
(k 0 0 0x0)
(br 200
(br 92
(k 8 21 0x44d6331481a7673c9c9daca819ce62c8c99a2e729cf2b246595598b9555955999a9aaee649d93b40ccf8993b22e71b9d5d93883a2ed74ed0338ce79593391aa4b5a2eaeda4b29654fe9aaeb331916993a668cd245654f44d521ceabe6575b2a0a2ba551b493abaa99ea9249d43b4cd4a7a769ea0a52ca34ed354f552535352d4853159db4ca4b29caa68acd965a82a922a4999a8354b534ce5b29ef590a5a9e72aab65aca92a6cb47190e72a1673aca2d4e5ac8b5134d7a4cd51229683a6631dee51a56698a33ddaf6528658d4fb2cb4a1a56699af6114fb2df54924e7ba9e6bd34a1a5aa6b9451a9652e9f350b551a9b6d14f6b9a62666ab1885a4a670594833c9f175525a8aa4bb1a699933331a699933b23682d254d0d346d6d5350e829cb295558b81)
(br 137
(k 8 20 0xf720b3348ce34ec5f58b2b6b2b48bea9e8cabf635fecab7a3655d1b5d55d9d95999c9499a469db7a9f94b1677799e3ea2e7986c9937533c9d6b8d73cdef3b2ae67cfe4b610f74cce3a58f79da7ea9cac1ee67cec9d96e67ccd3fb0c343de76a183eaa4b52b6c216f58e669de06b3555b499a324cd345aad2818f213f9da4e8196e9d3e95a20693a76b227e93d66ca1ee459c672aa4d5264bb34c5b9a65d9aa2b3655aa3e2a9924ca2434d2b49eca64841569327507d49a9e93a065a63e9dc0844b42b2b2d2752cd4395655566691a2e49c9d6196355e4a1caad2a49d356da50d692a8cb30c2ecc39d996495174ccc36c8999868b9dcad42b5c659866ca3c45d6349cef37a1e57c8f43cef49d1661acc429966cd0d4b3d)
(br 158
(k 8 19 0x3149d0f3525255a62e85887a2e42d5c42d24829c6e70e54fcef3de2e83a0a62b664e35d2b2667babb0f24a87a66aec2c87c14959ef1713355d438ba56d39d84ae7682a530f4949da870b27723b1a94c910b61ad635e2e1b2c35ace71e685a069dc5c2b4a9366775d9396b45e522072730e476d166aa8c1b2b730a754d836596655a1765525032caa4aecd36ba7645cf741ce342cc522e859c683b94b7a76b5a86aba7f653548b9e70522e9fe564e40ce79a843a2ea1c9c8babe55a766c99681b0e462bea9c1d634151748e4b59)
(br 150
(k 7 12 0x44a52a92546aa744a482ad092ab49511253ad4825949d13a53a1ab5ac89b255aa256b52a8b53ec9c8792529d17639aa1a663d9499a167ba246998e9d1dea7a97299da945a5494d4b2d646d8e33eadb295a851d946d946a5ca54a43d5952d494650b4a55a2cd1f0b47d1549a2b2a4a1ca336c3e949464aa952b53ac3)
(br 182
(k 5 15 0x24e8ca9f6141461d6334d4346c9da9f276d96b2d5955196350e0aa68d749d059fca5595555d)
(br 148
(br 166
(k 5 9 0x1273527d0c316a551f64e52d274354347d0745daf81)
(k 8 18 0x16147d4ba529eb1a86998a55a61b851579d96ba1855d5341d5262a2e9fb5cad2d41f53a5a95ac31ae919de83a2e55d8d9fa96c3252969384492ad71f4a92b42ccef43e76a52d4b3b0c6049b82d3c3dcf39da9e73c9ec33504e883812969e9fa6a1ef3350d1752d3f6b9354fd4393df42d762274b549f5249c9da963dcad939cbb127693e354a2cd63435433146295b270e5548a9395056290556b5c2eca33955a62b0c24a32b5ce55492b4e98a6188bb0cf75a9f40d6d732ce334e96266d749dee43c773948520ecb6d8ef3332751a970365186938d749d5a24a4492a82b5cc349cbeb1428d867bad4aa21e83a873b55d4f58c7798e83a3e8798db1e046bc5cb2a6b275289d3148d2d48c94677a2e9fa950543447f028796a6594a8dcd49a98e629b32713a5aa4e52d94fb49))
(br 154
(k 7 13 0xc72ec2a4953e887a74952aa9e9b09d225653e8e51d49512a892ecd31542de4a9992a4150347cfa9dc0b5c3eaca3c95a2d3650fa9d08da46554ea5702c324eb293a29e82a769242ca7cac5750f9dc8c4aa0a7b9cf27b0a947b8f252d034e8ada16c39192556c40d3a53c1c71ab70d93840d336b9869d8fb4359)
(br 166
(k 5 11 0x4e9526a96a7d1866b8c5324a9274b5938b595e045264eaba7f5946505)
(br 170
(k 5 11 0x30cfa4aca1a92c31615258a568aad7c09330a1b5ce55496a4695a44e06b325)
(br 164
(k 7 15 0x11a5ac951918e83a2e27569576320f36586a948687be958359485a0f3392d64354b5beabac2aea58d873dd1b2b44cec645ade4cd1f3dd8a5a91a20e7523493a9eaba679d6153a56d64366b28babec6df64a5f55395e0492814a8db149d9295a87ced2b5f70305)
(k 8 18 0x28658d2b9dd942be6da068baba95cec35e168bd0ecb692462b41aa0ac52d43dc79629925a9544153a549465a9ee7d0d738cc328cc732e168bac628dee8ca967616a2ae042a5b6519ee5a9f41974b58cf79d907a78e741ea6a599899b1a35cb5b29f4629b279a0a8ba967f61062ccd23c0b1a29e8b8f734c9d58e6691e047929f8d5a6ca4cd8d596ba47d8320691a2f6502953a6cdf56f6bac73320e1e5071076b96a73bde9ea9ac7619295350e0a2af8116334f03651c63dede66f165bde610b41f4ac2a7485a668badf631ae62a2e5abdd65b0c94b19e75d9d92730ab78a3b28a94e8f269ceccaaca2949b13ac318ad73cf032586a7f59)))))))))))
(br 208
(br 150
(k 8 18 0x54d434cd6352cad275753dca3c24a5a2423f171876ba59b65ad1fba96b45e52a187542c9d4a433e968984db53513b49458e86a3b6cf78ca6b69095275473dd330c74493aa58c91950e52928529664ec6525325874524e22f27c289d294896a94b4ce6a92856c2d4743d17848695ab09325ee294c92768b490c34ccf747e324351f28b19ce8ad51456a264a2944251743ceab513483a1a9aa74c6b3aad32545a4d6451692ba91355)
(br 158
(br 132
(k 8 15 0x32d1334c596b29d9b752c72dcc529724ed94b9a96b3cecbbb0ec1b1a56d255714352b4e2f3308b9a671d2c93b28d330eae13a56b5e9250d679d8d71ef4365830cdb414c9b2b06596a70f27d3b59cac6d98652d66718c933cb92a5172ccc7ab88f2ce7613eb335d3723ce3738a3b9c829cf3b43e860c32ccea5297263d96932713a699575752750ccb8286745c83d0d4a34a3d549671c68f35dcb291667b9768986198f6738d132cc7ba0e9b9ce5ca6689b5cce2b48f325961768f3bd261376b96672a74a52b6b325)
(br 146
(k 7 13 0x45c348bb31d17529753dd175c9cb3b14a6497231762728c33cd033962f271869993b32d574ad4785861aec9d394f73ce2e6548d81a474529663aae658ad81c4c1a47b9ca998c2b99d8b932479274b33be2613e79b2a4699eb9274c5a2a4c3dce53cb3244f0e2e4c344c93a26819e6ae28ed2c2ce53cd1340cbb48e8a44cf340e6759)
(br 148
(k 5 14 0x8793e672a50751d4a2a4adb697239e4e91d7443ccb5298a43f2a72b0d17)
(br 145
(k 6 11 0x2971757533276819ce99c9cb5a1eaea067393b8ba66184b769ae431ca334d723c92a4ece740cb34e87956b0ca5a1eb18d3aea4f13)
(k 8 19 0x40cd53cc699e681d1469a075d1ca69b0f4b09daa70f52d86b5834e8aa521e69a76b91a53968ac317b27cbda8ed3a2b5ca2d2e2f2b0e740cbfd962e18717878cb39d03af83dcd333cc32e62f650c32e62ee75cd4955eee166798a925596a4a0625576649a6d72e44e92e69976c31925c9a66192b55ac8e52747792e47a94b93dcd39dac7332c69dcd481a8657d032dd0b39ed62167b9e671ced4939d03ae93b3ccaba9235cb39dc2c2ecf327dae5c9570350d07999495cc3de569dacc5ca76a4aae73ccc5d95663d0c73a92f3166af92e5d98e5590e5cc0e2e36cf338cef4ec6ac0ce7157afa1f590a57298e598d71e64aacd3b171aaacc1c5961ea5b0e4ed8783d0d872706bc5d0f22ec395a8622e69976a5b2d574ec9bc0e66207339aaba18e61c0e4f13)))))
(br 148
(br 162
(k 6 15 0xd4a947b8d75197643ae4ceadaa91b2b3314959a66c9b6629525d06c8f54a6293a95232366da21f6ba495b57e670557441ce745dae959b26d98a5293b2510f95aba92b944e9cac3)
(k 8 17 0x23286a977d4ec28cf7175722e60b25095cab0a6294724e869093be574b172af95b43be850e138582833cc784ab4a3ad4a5314b92968bb0c3dd054650d28d3341e7639e128bb5e4b610c324ad72e50520b27b0cd433e76a9a120db6b96a93c3ce714b0b41d1714a82c266e23667ceca39af0945e4a52d1f173052a6ad967414f78fe745298a5a9232ccf34cd72618b96ba2f25c0892e061b5d181274d22a86be058a16e9d32cc53e89528c9d1e49ad8c8f9de8798b3b5296a23687abb3b2ba9ad8d861a7053dcb398746d33829a618e95c95057bcec82a6b635c95d614c51335f6cea59ef3593d24526d6586ba8b836c955a9b36159d5d55e12236db42543ca8b1a36698b934f035d10f35cd3aed25430a9a3a866cc260b6d))
(br 140
(br 143
(k 5 9 0x5b57d61499afb053dcc2a0a998bf8a34cd05c2d8eca7b9272b453ced174ceeb59)
(br 164
(k 7 14 0xb5db50511793df456e768ba8e829ae4e8f213a56e06b32511b58cd34aeb74520a49d453cd94c093a8688d9a64ee068a45efab298d514f282ccc62a6eafa4aac92b5954749456acb336b88bb1462976b2946b92cac92d64ef7)
(br 172
(k 8 14 0x45c799a75b1278bb3c6795b4722ebb22ea3bdce321e45e0671aae4dd433cd4738cf793a9c3de2e779c62867ba6cb953c8c157586cab4c4d0d2ae81a1eb4ae66e1c73b1e74351c853de4eb51c6628c52b78193b0ca3a8a56cbfab74b3dc7b9c7432dea591356e4e9bd1c62966469462693b45c0c94ce8e5b2aea269ee4e98759cd33dd655d525175529925692a751524d0d389a8a739866b94a9dc0852a744a95a75134f333)
(k 8 16 0x5cb9d57a3c9c99c4c5c91a6296a4e94a3ccec59e8e23677a1cb34ae769b8f76b93b8115b9da6e7bb03690d756e0a6d92a8690f31ece34c22717c0d9440d139ba5693d1ca1ab6c348d8a13bada8ea71e6738e756cef9592b170f350ce78bad7232b64ab0d761b63c8b62c36556c8730d47819cf2720a89a2f376785dd6c6294a5dd1c9d1e64a0a5baa0a611925d8aa52a24898fa4d9869534c4aa745d9aa8998614f6539ccf5c9a6528f24a93b619993345c4eac2932469b923928cf99b9c2ecd795a6e92d5c95a6651c8d92b2def4521a4eace21a5993ab2c5cc335d7611730e0673c9c8bcdd9f6d))))
(br 154
(k 8 17 0x5bccd25166c30b33ddad5666621ce728d032cd865535269266565867d24e86ab232c89aee6628c65c4d8644eba1ae86aecc730c89b2d5992a940c26caeccb2dd23998a540d230216ca0e6a4d29d6185ba74fa950aac4e66638d744ebaa9113acaba0c365c4d4aad12a0d3951472763699aba7d8988da1a4fa1f3b10f65c4d4a26f13436b243d0d51d1393ad473892d1c9dccce342d655193319e71a670342c33ce538d0b4ccc33b1454dcc254a4f6589887aa525ac8929860ab92aa9385a9049d92a8a0b5416aa71b2aaea4a615c844d275a95599aba13a93c4c9b294b992a26b3811271e458cd346d05c0cccc75285da568da0b3331d3a294d531d32206739c69d3649952d2b46d1f6183ae049d5655a24e4e9a67be056a18418e5d414c25ae057230281ad2a53024eb5c4eaaec318ea58f27b93b27056a7703592e64b49)
(br 164
(br 130
(k 7 15 0x302a5256aba86d7030ced5955f0299ae4c092b35f3a2e4d710f5299ed95646ba74ad2568da4aabd870a4ac6c9aa4ad3a56e06fa4dd2550eba4acd9606dab2c2446e6e778bb32cc92e4859666cacb6195a6745)
(k 8 16 0x4accc52cad85a8e10f2b6c34b25667093dcc0afab6abaacaca5f55d614d735487a86a59af6542e1256d614cd0b3de8b2728aaea66314a535527277024ecd551d0f51451d576dccd372b6131b24e6b92a7bab2295171d485365590ea26b553b2b2b6e16131f0d5255454e8db52d171f4955297256b032b296ab8a355d475870e42db6b382b4cf51cec4ae96b3d8442e4e61b6e3618a46a6cad0c73170259a66aba56b918a4695ad77b8d74acd936c59875c0ad4a3a56a518d574ea29675d6ab61218441364db13659ac295b148d30ec942431db2a554e8a1aea52d4c532431d335298a7bd14f235cc93151740d454e94728e46c24b9266a5d9585356c3a127b9734517f51cf335d4a469722e58a568a533c752b48d4ea8b81556b325))
(br 170
(k 6 12 0xcf60573054cc86a2495b64c325499314234a39da266196a5689da266166572051a56b92e9847916f3dcba3cb14d9a293b5bd174dc6ba567190562ae545c097331e99a8a8928a5cd86b325)
(br 162
(k 8 17 0xc7294b92268bc9c9ba8689c6c2748559592598fa2dcbb1176c916b3528e75ccac5cc8c9b97264a475d2daace053306196e919766491ab2a748513b95a4e91abac510e89aa4b492aa5b08549b3271233cd1381acc34a3a162be87c4d4341d1b39e6626673c5c99a8f1b3de6e3650744c85d0ca3cde4648c91a0b6555c8baca91b646caaf470b97bcecb29b29dbbe57090825c93a03d52a248dac8891e4359ae3ea468696646a747b9b6224ba3cb1419e5d3085d62ab246ae42ed96638f22564fb2ce723683b0cef1076b93e8db1cbb6c851b0cf713ec72ed3a2ed0d4484b996795a452d5d36ccb2ede66198e2162a96c325)
(k 8 20 0x10535d4750c309b25d54a2256b65274728c7314b721291a9699aec5298a5cd1c22a745c98a4ebcc5c93aad17262b9513592769b905aea86acda4719ee93a1255d5d52cf72963bca332ede859c6569ee315ca1ef5728e56ab0acb157636c7964a567995a6920e89a570315952d5d8583cadf4bb291357cf328deed70cf3964e2276f394cfae8cfabd6e760abb5cf339d073bcf7a5ae6adced231ae40cf3a5d64bfa0e24ddeacd4e662245da744eb5cc71f4cb0fac30d95d91746ce743586638c765a946798e61996b518e425aead11b2d67616a7d93ab2c518b30ace6b8d7664935658ab9a38236c55296a35ccf5cceca5905abaa7272ce598cb6bc24294b5aba6635e125cd666f61)))))))))
(br 216
(br 176
(br 148
(k 8 22 0x35c45a0aaea4a3cb1435d765b95a0f2d7549254fc7924ba9574a9629a45b85d548a9629f4b516a51853952c52b4b5348c52d4fb271351a485314e54e90d41d0f5a89d28cf21464fd5387a3683a4f95614e54ed494d4bea6a6936c4e92746d6a729f52a2555ac30ea72875394f221465395524ed3f5353750d6a0e527d6a6cd352a4acbb50e0a1af2524a79177052554356c2459a1aa186cacd0d1dccb29cf76b9ca31ce55698a4dd073153f50caeb4acea868da7f4982861cd57d45d0919662c352aa5127426ca6b8d7928f77298a21292a36e724e6bd953b1ae87d24ba4dd073154314f34f0a42a7eaeb3ab2d260ab92d62e6a4c3d0761a8650c5295271b654939e4e5756b30d071ae61c3e765fd8749c306bfb174b4ed5361e1e9ba0e43ec69fa4f9563452da6133d)
(br 154
(k 7 16 0x12aa53248924a99ab216a6ba9e92bdce342d5b247339d848cb361ccd2b35dce4ad2546d2381a74c094f56d494fc5a974fa49cb5ac846d0d48cb3ba8f29d226a9a2861a4f1b26e2259693c4d4b6502d5491a05d31e2643aa48d414d2234b32a81908a691553a6192a4951b18f2721ec352b6431c63c4c63c9c4eb0cd226713524879caad9b273a932752861c8d252ca4ece740f2ad2c9eb33d)
(br 158
(br 145
(k 6 12 0x10745c5db9c50d77651765694358d676390f41d973b0e341d4323d76638d939d036295b270bb529634ed454e892d64a556b0c819173cdce31eca31ce33de7622e71a673b69ae430d663ce8713)
(br 146
(k 6 11 0x1094ccb9c4d4515fba909d696745d2bcacec44d3f3cd17cad4c2964e274a5848db4ae77652e64ccf344d1754f2ab2b5aafb4b59)
(k 8 16 0xb92dcda63692afb5d6715d634f3a4abeb328aacb142ff6bb289ba16b39ef6540c5fcf73cd03ca9cac5dae8a1730352461d5b9bd94216adc3eca3dd5b2e72b73ac8b7ab6b9c3e7617b81ae759166a5a8687d956b2cb4d4ee273321656a2e899c672a8636d0b3161e42cf358d75186e51b671a1667c242edcb17176f79d8c50bb31cb36b93643aa4e52b4ac8a3b598eb98186aeb4a2d657521287d94b4a134da4884d65053145ae66619e7177391716e8999f3311744ce341d4ac3186719176355f4157623dcb096cc9c314a92b4d25ad4d5c835d6f1724f6bb6aa6534e754ec630d0b45e7635cdb30c27f656b9a681a76b92ce260f734c899a67be3d435ae2e3949d32cdb82d94595873ba2834e766ce5427ed75b9c67b976598b35489fb5d674ecb35cd96132b)))
(br 162
(k 7 15 0x95a469d0f739ccf5c92b2ccbb48d3b6504fecb139996542e36326463dcd732d331054e9936595c243255252895a2ea5ced495948539ca548d594ec341233df2a52dd4ca99e65752649caccd653b2511739e567ba365294d93a46ac92342c52d664ac5)
(k 8 16 0x2753349d8d56443d4335d0b938b52e657650d95964e596670d0ef918d93162ea98b2a96a9c9ca5ac67bb5d099b87bd7d033cc67abf4b575231b27394f49c7db297281d4e6659489a072356c61a271718a38eca99d4e7e172bba122e70b5de669fa0b65a484ad05caa12348fa9d1924e9ad274fa27612a91ad59e12ad372b2ad46b9e64f95a6198e35d0d5da94186ca44ae67654c1b3836ba134b58c5d9e636ccf819728997ba5aa7332ead29eeb19e7491955d4e5549861af7552899e546ba1b754e85be96d74dd7fb2ceeb325172b296a5da369383a90b652769fa566c96e95354b5093e54aac55661b4d)))))
(br 182
(k 5 10 0x5244eb1a6cced0557482d156548cc4a8a91a76adacb2d)
(br 172
(k 7 17 0x84a24b90c9449730d59493d342249d3161b454144dcb52b52d53d0d28a3656393a6689cecd4268b19e7334dd3b2ccc740c99a9d2d5153a6286ca94b51092ca74ad3954513389a8ac54490b33d330455496a2a8b272b15732505a95a6b8db7584892a1b0924aa6ccd375148fa1a7bcb4d32fe64c5d3a4353549d5d186639ae4ec95b249c5c9ae99a8b254158a11f3bd172e50f96e94d93171b49)
(br 164
(k 8 15 0x8f96a93dd58d1f4b92943169aae94b29117635296188be14d55d64f2d0d76da9e257ad36676ba98d5d4d98b828d075c95ad730ca59493b2518652a4e6b9874950e4ae9e14b29364b52369d4a8ba23667d2d0f4b527ba8d749c992b4b57bcd49a92b2555d94d142ecd35299214eceabb292ba8198a95c95ae1ae92abb295ca2e46ccf0d783a5729a2c144cf0a4954a145a54e8295b293dd52d4958dd698d2144d274d95d46bc169b09)
(k 7 19 0x67525534a2aba9aa5aa6ea44155d5164aa692596ae416a4c98a4497365c29859aa4ace85a973654345c9b66bc95352e92a26d0d3644c952d7352c330ab9a694a2a45c953250b39ef0749f5244a568aae85cd3d531735d5a5355160b290e5416523a9b292b5211225686a26b9364d52d4c92ea0b852b7a929ea5a5624e892e6866ba0a4ec96ca594d92753730ad4ca45c93a9b992bacb4e54169b09)))))
(br 158
(br 132
(br 170
(k 6 10 0x45ee6a991757e76655ceab8abe642e5ca619a7171d6cb332969fabeab93bca845d0a9daa42ef32d29664fa76b9b2cacd9)
(br 161
(k 6 13 0x5ad5fb2aaf170c9879175acdbcab5b2b15717663ab70faca8ea68b995a719ce6398687e55699daeb2713b364e732f4a569a541f2b29)
(k 8 15 0x52cd342c9fc4d0f45c87ccc718a52549369cac6d9cf271ce664d355d752e6a4aea274b9b29a717998b49b3134cd0b4de4a2e46550b5739c696ca4aaeb493664e0935b98624d769d0933dd4e5193eb932caba92ad11757eca45f2aa99595732ce70934e9a624ce71b5736536652d70b9a765baaf955966622e9db9485c156594899c1d3726f0b9294b2cabaa9b4955cd94ece3938a530cd338cb9176cb2a7571c6d94ee57671996ba761af134dca3a6f0b92a1e29a4a94ab2cce2e44cbbabf331864a94a63cece738e4e394b9294952b65269a3c19955eb2a68a52e6cb17999595350b4ed572a5490754153a5c94b655d64e52d1354d0b3dd379286da169dc3d274dd1794863c9f8bd956b2af290a987997534ee56b3)))
(br 137
(br 161
(k 5 8 0x16f9d8c36c997234d457d275deca45db281aaf33)
(k 8 20 0x2dcc713e51b250f33d33159516662ee2e638695664a28cbb43d0b27c5d96e99a2e4f9dc49e2e891764f92e835283b8d355e668baec3badd3a4943b907332664f98e8945d92d717637ad65ba5431e4fa16d75289526d3a91992c31862d2d74e89ab5d5263865b0d5d48eda0aba16afe658d99a2e92b5eb230c5db5d4aad18e69a1e679334fc61a2eb2a4c92aba999e75722e69ced0333daeb9186ae8d72b54528c9b30c551eeb91b2a55664a4955d43e6a49e6e13554b24b72ec9530cad05492a57c8b56b5f32c6d644ecc36bd145526ca51ae7b99eb9999a691a3caeaae28aa5aba64ab2d92969bd953b40c95ab3578b8cb2e5654ed0313eb4abeacd5cdb928ac973653655740d3b998a5a4643e069d61acc52d3f55d038ba6a332c6dccd30b7d64b9cc9a7652d66dc0d3b55cd95d66645d23254ad3658648d574cebb55))
(br 92
(k 8 17 0x276a2c3c87a1727217290c72ccc338cef9d9ce819a634e67231c67996685a07250ba9f8e73cd0372a7631d274edee4eda71721e918c329b33938395ceaba0745206aba9b278baba45d0359523928829ee73c9d5d48c48d77251ef171038bb1c8ba46d318e6493a524a70e42ce7b5aba4ec7bcad274a62e4a4f738d0513749a4f0b0f74ff7294c5e4b6914549cc758ccf4fe1622ed74fca3216f799a567793387887a668bcee0e42d07919c61ca9fc5ce373917494ab22e99b3e06a9)
(br 97
(k 8 18 0x5d9a545564e528a4287b34ab243d0b4a52545c51a2e5596e77c8d3649ce748cd5494429ce6ca46929ab450315968a2d0299e50733a86429aa1fc6736d8a690d2429354e26ce20b45541892a466dd642d155669d0695161e6c8a3a6aac9b272c3c314e5acc2e4e2ecab2cd274ccb75662e13e559063aa7447aecd313ad991a5295159939961ced72cd67214d950c9dcae1e43e5212b0f91a4a2bf274949d9a7231ce47a4aab24eb7a87298381153ad91ca6998494da429d2341c9f6ca76738a7428ee779e439cf34e98eb30d94592ecb23c69a562ea5165554e52962e92885c9d2b48d2513b1708f39495b6a4b033cad2ad)
(br 82
(k 8 19 0x1cf2335c85c9c0e7a2a4f0791a176b09f33952b7a0ea3a7e4ed49364e7938d939d2705d6b70f45cee475d062c3e4e2770f919274ee173314354e1eb29439fa969993351d231a72b0c74df2a246cb3dc8f2cd0b8f26e9198ee7196559de275666b98ea38f75d9ca364891c42969d94a39e7570d3b2aeb49a28167992ad8d5497733137b2b1ea4d1557ac891aecba9ee69b14ad31c57461255a663acc8f9d8b321c9f31a47b64a925c779ee6baec296d9524bb1cc8b25ce5799eeb731e4f1722e314bb2ccc71c6839dea95bca5abb179d96f2cc85a66d7b196f41d0b38cb331c31616a917663c5e4e57c246bb35cf3cab3317149c4c2e8a22e82a479924e79e26b325)
(br 162
(k 7 14 0x599570334c69bcc42caca8f033ce2e2071742ed639547aec9c1e72716e4f992a3b5e2e45d0342ed72b08593a69d94955acca92b59325ae35d0f41cafc2e4e0b5d95af1795ccc3dcd38b8c9ae8f7998c54ce4f2309b22e8193ed75490b48d924ac79c5d23ca8d7224a948c6e61691b251b25)
(k 8 22 0xc535416e9d2364ad716e4390521c796292b271332ecc78ba1609fb2d52639771736e1e1aebb1568392538d33b78cf8bb1485a46739b65db243cce348d765bb542ae566da1643a4636c792ac8733e0671aa48b9c6c716948d765498ead17683a466798e87d0e4e5ad5d4cc82a172548ec622e87a06859c6678d765aa491a168786baa4bb99a2e0caa9bab14628f2950bb3cdae6a99e26cd764a74aea2ec71522ed3a63ab6766910b93869b5c52daf2b4a557256859e6648f3a396f278b90b40c3ce2e85c9ed6153274a6ba22e8196e73c9e476d27e2aa6984f956cb2cd032edbd3149d26fa934eca4a9872ec9534f2ac6b5e66ab96b13b6b8d72ce1662a0f3326685a06a19e7179382dcc78ba672791879a0641d054dc9c57e16b1881e660a8bb5e4b59)))))))
(br 148
(br 162
(k 8 15 0x35d0f41d0b1cf2b494cb08777996738876b8e58788785d2c8ca5669839ccbb3cac6bc952743a0e5d21e85a566590f6ba0e3bd4a61a8c698d726d2d1238ca1692b951b548bb314a932cc735ce552986db2cea192b3cd666b9ca31cd74acd32e9b21763f972639df6735c7d1966c98f430bb35f52b352bdc9d10793996464a1bbcb3c1d86878599967baec3bd764b8fed3186a320e7bb64e55290f29273a9672c5dae9510f839966b966778b942cb33be9e0fa59a9487b5c6b952b99590b4acd92546b9dea52769305)
(br 92
(br 130
(k 7 16 0xb19cea9a9e84e1435cf3314e79dc944653749d0f41d8e629ae69d74496bb351ae67a66629a7650629ae69a5747a7ac6b58e32ec9f28cd74ed2334eba4ad238495d9bdb435ce795a6e35e4a35d2729cd383a9e42cc733cfa4ec7f22c9359909a19434298b6129e9b8c73ccbb28ce535cd3aea6a2769bd76da52d5d4949d9cf09216c3a924a42aba2aeb1abad74cd4f03da7a66aeb4c4acada7a170349)
(k 8 17 0x30d5d494699af0914b368ca3e8969a683e056a1b4595a58a5954d2ba83d850a584d7728679cf8131cd741e4a2d4c53948549552214b584a1c639ca699254cd5234ce584826ca74b48b2957669a1426cd7c095a4594e6d26e4ee56929c62963e6bb94215763698e72c249a94b629ca2152d52aa50e411ae849a6264bb1a6a71a66bc5c83ad4b3a3e6ba1b0919e6b98f251765ad250e5d2ba85a129294e11e4d9234cd0f4fd4ee742c8fa7ea5bcd2b3bd863cd0f4fd4b3bda64d48fc94e5295aea317686a86958b294ad3176a3b3ce7a794d2b565294e596a3e4b55d47d0d4ad651a6a1a5687d86762869b966799964e4ed1f055aa4c728d1f2ecd3c0d94e509929e768fa95ae2778535c63a56605af2559692f7))
(br 97
(k 8 17 0x9a9ca42a8cb323284ac24e946b5264c083296a4e9cb813495d84ab431c9921ea4a16b6a12a35690451d494ef02c51ae77a945a89d2954679086d9ed299a6aa690f39cef08de066a12335d273be8781beb1a84a9b67b0834cf346d0f316cf81635a561692952aead91ba7a1a928b1c1cd73bcb0c9e8646d2743d0943525a39274ad0b46ca7a8f0f9984792b0953d3b1f56d5bd274967e1045a95b61ae8c0a4ccb55e9a2b73b50d472754d968955743bd0f52a4a7916a255adc291946c955758a39cef2764b81a4b6c5596643d6a4c9194e9192755a6a6121fd4f214b343c8fa1ea79dea51325296669b14a4ab4824b5854d5694252a4ad43a68ab27cb31e472a123ca7487a123cad4194b53492b50e12ad21e8b9de315433bd0b38cf2a5073d3e56a4a4e779b28583653abe9a7952961a849194acefa6a56c34b)
(br 132
(k 8 18 0x52d5350d474349ba866554f16ac694a6be161a3dca33949f39d0715acf1ee83a8ebb2ce9d966c735e4a15325154651ce4eb9428d47274bb31e4a72ab4b3a1a9b96647ad4a52565d95a52c16fb614b45aa1a4e8a5ad5052745a93b25437525281ea14e531c6517663a8672a7495a86b518ea5b0d94b2a0a286a3b6d05b0db428669d2cdbc2ada10753e66a1a6ea393eb5394d72743293a5a9cac6d94d9b0d34396c2828d317761528894c88926f612955b5d)
(br 107
(br 182
(k 6 11 0x2553fa7ad6db14a56c142a49d6d9465692a5294f34e0b8108c9a65da960a54851976a52a6c256d7517)
(br 174
(k 7 14 0x2161770b28d3f92a1a8ca0e52d338ba943cd1741ca31e4c552aa42dcbb52952ad0fa2a8c71e6a345c13d5752a6a32aa49915251ab48ca2ee52094b21a83a9279b6d8a29493315ad698639465997669a9469a660b81)
(k 8 18 0x16325665a1d3311950d0b49552db59ca1b94529caa30ab2b596638a55dbdcd32742ecb328e4b051052556e15576638f22dc93a0ab331c83a1ebb528451958d10dc6a9487b955213adb1e4871bd672550520aa70a9b29e67d62853a662564185e0479464a5568f739c62bcc6dac6a5c2cab8a3b1c150720f3f928870956c9ce65d2e2f6110f34d2b29f0a8695359d4f51d3b414a7d2e324dd434650792887a168398b7d4353526ea5a7e83c96c214fb0d2d274fe2f6903ed3d431ee87ccc99e77026074a2eca552f1215b812953f9284c94a4a94f8298a93e05a5be81324a95a7b4ad0f34d17a5a6662a4f81c285293b2514785c6841cf2a5b2d24ca8a59ca4aa2e9d264629ca6daa7034d)))
(k 8 15 0x41cef34d2b43ca1a9ef70c7549056288f22cb350d5b61143b5a9e9aa4a31525b0da44c9966295b491524693256d7441702aedb45b8ca5691a4a932638e52ec4c95653a2e8762821d769aaa45da2ead22ec715d525a9395368bb14d22c2a1c1475274525b682905b0b14539464ca5517b688bb14aa2cc42cd27396642b3c42d07c08f2b4b14c75a8b31cac72d26ca922a4a743b1425d0b46c5b39cb36798eb53ec9c838a310d65bdcef43ca1c7d761169990f5d9463cb2d5a698ef598f742d073bc8f43cb694f1f2cd431e58e1cc77a1ebb20a6da5c9d2543a9e4a96296a29d3314682b646d94e3ca0a8bb1c5249d2cb14f72d64ea5))))))
(br 150
(br 92
(k 7 12 0xe34cd4692a96a69ca5d29639cef42cd3519474ad55325ee72d94528da534aca1cca728656a8d52e8aa24a539de84b1cd52d4719ded3518b50cad5212a52b5ee891aa328ba9a95a7287b264ad06531e124c97575b28ad3944650a729771a21a83d96b24d)
(br 97
(k 7 13 0x952aa4aab7a935369464d48e32b5338ca96184c92b4a52543568fada4a9a396b38d1591b6839c7191856a1854a56993651494655a4d2928c91948d355254d5d4ad14ea4d650e13e3a95b4928aa195b194a8959e67d26ca72b54613ea7966999de86d25b69d)
(k 8 21 0x23230912a9274952644eab4269524e8ad29c278ca4a8892750d5a9322d54eb6a1d9e12abb27cb728d6b45c9913a44ad5aa53d1729e85a4a8ba1d8e21c6d9ef4f5ac43c5d9208967956b511743966c93ec9c16b55208aaad5b956f52b49924cb5a4a856caad35595a92a56992751871a494ab5347d194438d638d0739cef48c871f4d35195695ad49925421cea4aab5120e3adad4c94ad0d2ac1aa63a56415d5595a93289b29855252b5950d48c1d59592992525aab2d64954ec248cab299a16b6854a4e92d65127b9324aa9212b272cd3b452d245d53a4ab20c79df05a94256d212ba986caa28c734c6595638ce5638bb69a1c47d9652509639a6a326ac6bdc95448b72cc5668ad31492cc9b5d93e53b1c2c906599363e8fe63b6d3aa5)))
(br 154
(br 92
(k 6 11 0x21d4f14340e26b39ce28a39e4e6ba8c99a4e67a7e69c4ecb61152739de83845aa4e524a5496a699cb65c0d64174c2aeda505)
(br 164
(k 7 18 0xc730a94ad2d46b90e23ec1a8e9996ed72264a5a89561887494ad2d4c310d34d1bc0a5479414d249d334954f40c40d4793a3e8da4b811af053e86ba1e69a8d4b4147952893a664ccc38fe047943cd3ac8c353cc1ccca798642e4e8de068a9d16e619922a877a1e99a973b23ec323f4f29727528c0c9492c9eb24ad1ba2b64528fa2d6b22565da74d52968b65)
(br 180
(k 7 13 0xc9394d316bd482d4ea412955992abb6509b29e4aaa925528a7495555492a869923250d44cb2d916a9294512aa2c3525d4a745299283844c8734a8aa90c72ee4aa530c956c8a723686a26c3276a99139f8fb254e92744d6b61)
(br 176
(k 8 15 0xb6177134159673a94c91131054a648a51a55a4aa0a891ce1673b39cb74d842e7687b1cd339d4a414a33ccf71ee28cf799cac73a7e81c95ae10b43cef3492349cad73a55591ce95a16a32b29311b48d46acc0d863030d31cd71f492a9e60cd399a7f3b0b334d43678d7999c70389a742a666929866a91330d6a44c8908a929569d30c4eab4b534881aa49d2d4c30c92a6669fa4f133e90f49c9fa4ed730c9fa6e4ccd743cbb65a4f1352883ade87a7e69d5573267230b783a1a89c9c6ba6eaac96b230e48e9e59b32ac8b33ca74308f2a529e33cc789aa68b651564d9464f94e08b131ae44eb2a28d2651136b9742ea1d5244d5d099b5cc789aa50546899aacd30f334e2628c876badca70aaa294eb34e913166d325653a3691a1ecb31c899de87a9ebb5291b4aca7176a54a92b44ca30d72dd2331e26a532586d9)
(k 6 12 0x1134dc6ba6f1f32485a6e69a4664e7464c34e526672d5444d124dcd72a64a868b52a6aa699cb6526ea18b5206c38f8d3898d74de4a868a1a3e4ae750d14b2544a746493329c952955d14aaac9512d9)))))
(br 140
(br 166
(k 6 12 0x81b5cb9196a4a072b15b51ce381c9c314b6a7eb4b1b6b45d4fa396345d4fad8b53152713aacb0dc73b16a3dcfa666da1ee61665722e4c534c7929e8ba26a92768b65)
(br 162
(br 78
(k 7 12 0x189314629465ba4b755650519982b24952ca9293333d23898c533d2548d0e4cccf518a535dee19e7bc5c33cf793dad231479399ec306bdf5c572c94539ee64cceb22dcc739cbb33c7bb5c2cace0a164e51474acb272b0d2b81)
(k 8 18 0x4f97672e046ba565dac6729847291b3970233cbb5a505394c23eaa43e9ae2ec99a92f733d72c90cf5c8d331c8b33cf726a647b8f2a50c24f879528e4528ba4a852b6ca3aca875482eaa4a5254f2619a6372ac9756572851d3f6ba2e43aa485564f764844e775b113939a61cf17959179bd94899135d9a73324a99a568d9862caa930cb789ace26661d96966997652d1c1962ccf31fcd352c5d47958a551e4a14a9799a6ef722644d07226bb31f0e4ceea4dcf34cdee4dcb36982eaa4f730dcb591a60cecca3669ab33351cf75d9ca95c0b145c85d1e92a294aa194552345c96e65975053547ba0aa526421ac4a92bb52a546a9320854a2e92ac530b32594c5564620d73dcef5d96e3fa94cf2645d8b2b19cac5248cf126db2dcc70d64794a82b2c368fa5f4ba1748758d3fac86572b155289))
(br 174
(k 7 14 0x51d3318a42a9452b1b496556d2ae7399e7996335e665d54748e8635d279b93351cc94dce528e69881d1e6e4de3e12764aa4b52ecd358e66c526e92a668f852cdf126172a4df5b651635ad2340ca71ee81d5cd39b829e6ea7bdc6ba1ed358e678dac834d25acb1449c8d38f1b8518b752665dc169381)
(br 164
(k 8 18 0x11727676959af812243dd1b24eace97023c81d5a5616b3811e53ab4c950d2765a93a8b8c5ac84e8c1a56ada3ec51ae9595a9dd6cec35c9d9dc14c4d4c1ee5cb14ad28cc91aea79ee9d9989d13ab553e4e274b992a1f59c0dd46285d9a635deec528c4aabe92a7505c0845dee53cbb82ad2c528d72051d5f93a66bb31cd36295a4cd434dcf738cd34ea1f81acdf4b48f2868208f755f5a4ec970202a972c54968eafe06faba86b98b75695372fac2e06b38d1ad1ad2563e71a8e9d63702aca0b6d1755c97552ada828ad414635254e96a56d644e9c656a94f365)
(br 182
(k 3 4 0x21a9d0e5b293aa9)
(br 172
(br 159
(k 4 5 0xbaa1a9d14a5ab146293aa9)
(br 198
(k 6 11 0xe73bc586b67188bd868ea5a9f2747ca7b3a55ce753c5aaa4c3aaeb3967a3a9e5cd94a7df6c333117c08b5a2f8516a5ca2635cb544cb999a2f61b294f55efa3dcdb2d52748e1b37)
(br 186
(k 6 11 0x15b13bada96a7c9d2322ec7aa76f28691a262ece53cd4393b8c87bdc54e4e91aaea5a2ea7c7c4e98ab18b1a2e52b15655490363cad54cc2b162a4b534d8a35d3af32be69a76b7aa7632caa7c3f0333)
(br 180
(k 5 9 0x10d16b655179b96b6551793d954f26f7d26e4ed8a58c81ac7434decb25)
(br 60
(k 5 7 0x394ad1346b9e6b18a9254b572b143157d495ca9d16a628ea4cd3b48ca3c9ecba5)
(br 228
(k 6 9 0x2af3722ea5a9f271579ba1e45d5751e4f850f734d4fb2ccc87afe4cd0fc2e559d24eca869b1547596677d)
(br 190
(k 6 17 0x1575ed63694928d530cb9324a1d8c9a15f5cd1338d5b3de8f2758d6f47d370db1ee82b2552618a9d8d773334d8a5855b47c38d5b47e4eb1d0cd30a3619a66b94b3324eadcdd3b81)
(k 8 22 0x5bd333dc6b9869d133a195722e7bccd232af27b082e56a43e2f373462c687a3f818bcec9d94763d1f2af6750d5b1a70f58f033314345daea3afe56ec725e093714355d93b3ab73326ea5c954fe28a79179ba462df3b3dd3750ca7d2ca1d8e4a53d671af4343d6399e077b651ee2469395b4ec7b9a761998a3e1cf792e06cbad18a5c9273151f52d4f34cf72d6a7a2f37496cad6e25a90276cf3338e4b9d2cad28f74cc54d4f4dce347cf793a9650dafb18cde1cf758e6765c09635fd0f69e541525dccca734ca3a66a18db41cef47e968793743eae266c57b95362ec66988bcdd2372d9433d3b4dcf3ab937539a6415925952572a770212735cb94970305d2e143142868bc9d0fb193a7b9a658d4f918a5a1f6b45d4f9bd97030d))))))))
(k 8 18 0xc20824d215525696b8d19530c58e8f816d83ce7691eb69648dee28e30ae60ac50b52b7027517d1d58ac2a949d2fa2a49fca992568b5276a9c68e32eca5aae4de8f8726691a6e39d3733e4ef7186678ea569662cd7695c6c3e93b5c9865194750d3b208c535e0b63c09814ed948b88758e8e9d881b5cb99b87d4eea451d8ac2b5aa794aca99544d85a993a15b93ac7470cf29563a3a2e4ed3c9193b4354ecb9912758e8e49e6e2b4a53155b083659daa6cc9999f93b891654ecc55293a790aa6195a63523314f7153655c89dd954a4e8893149d5f4a5a8666d4b4ad639dd9702cc94bd4b137519535d052958a4eafa7b8b18bb3b2749dc16cb69)))))))
(br 166
(k 8 19 0x1726d9a66293a6ccdc2d4db9998f36e7613b52c9a44a86a92e4dbb29b2254c94e89d324d932e6f0910f555378fa4f5921e7bb02ae8db314f745c4eabb1399ab23144aab2d92d451d0b3dce3a5cee4f612daac89ba37a526f8d3648db1b65848c9146c32e48bb5d370f76293a6cc9d5924e3dd592571a6c9374cd172553a8dc2434b6943d5f40e4e9bb6f03491722da6db5cb549d3b24ea7a7689acb815a6c32b09b9ae9d2e703050c549c9d3661a14b6bcad1b0d94a992c309da54c94ec4c6cc9c4ed033651793a3689830d9572604b9a7abb05b090d4ceb2199b29b3334de1345)
(br 164
(br 130
(k 7 15 0x2cb2b46ca52e42faa2a74cb5949f9c6d6a36b92b6569bc255d3142ebad5f54ab29655ca125d5852e6b325027c9b5d98ea50c73bd1721d4a95b148d1366ba569d2b67613eafa8ed3494e738cc71769291f42cc74ddc6959a6a52669b9ae12557d475daaed795a76122ecc75c827e169993339cf726db32b46d0f2e68b81)
(br 146
(k 8 19 0x25685844d8696c38db1e52b628a56ccec36e760f785a0f3b4ae969fa3e4af0eaae249dee57d35adcafa29663cbb7b9b695ced4550d7dc093b5f0db59d4a3e9721b24edf612236db59cf70a5519eed90f78da3ec52fa9dc0d1c2c2c53649d47e963ca8e17d1f58b272b427d8a20ae4d97bc5c528c55ca135322e16e8728f02649ee625a5615095f421d4a51efa6797f58c61d1c53b5cb228e6b937a5674ea2877d20e168cf31e127556e053a4cd0318329cc755d0e296bfa6d577b8a1a74f76b8f333d7fa28d7aae04999e58a5cd644e96a2d4f241d0d27663c6d3f45d4a294b53dc9d3e94b28cf75c879ac9474fd4b1732b35e1365)
(k 8 17 0x4e92a6ca8f095946954a3eab22bf5b42cf7274e3c09b21465da96ca56c6d96e6b966f72b2beaa6afb8c4ec8577a87473649d9c6a1d94529ab0b8497f2950f15d43eb381a2c9caca8eba94752d0f42eca5957d175d69b38186981a2981255b928aaad64f78bccc594a51aa5c94aaee04b2c25559d9ad5557d36565a196556cb94268a4267e425659b8d912b0951442517bea8b812e4f799c6c2679738d4fc689da66bb2d58a6c93a2d4d52b2bea66a5254be875136b27be345d49552aaad930a9da76131f1832875f1858bb5b4b676ca3dcb33066aaead7be8c690a4edf7032b)))
(br 172
(br 146
(br 92
(k 6 15 0x20e799ca8187d23c5d0fa228f72e8339ee5d116aaa90e726c8f5d98e23c411756a3f926550422c8aa851b430cc79d92673a06e5c0b14294228daa9c08639566796a519cf81326ca89)
(br 176
(k 8 18 0x1c667d5cf318a53b64e7382af8c1ab7a35ed27d490348c71dbcb19ca7995a6bbdd5bca841d5b40eeac52b75a1ef4760d75394c910ba5a46afa8e9d56f0a2de8ba8f4b49d73b298122f7558eaa1af9751c84dbd0356f4b3b1135498658cf3529672ae73a76d721689acd3a20e7be6c41d9f476a485a0f55b2853b5ce730cb5818665ae619765b956599eea999f0b1865dc1ca53bd8b330a5a5aaed28629b6f3394ad2d4c99384cd3a4ccc752d576958b0b16651ac70345dae84cdc2269397552618bb31cc348d0d2cc59a353a55cc33dcd49b2bb09f6c9cec7352cb2254a4cd2330c791865d312d4a958b45)
(k 7 14 0x9b32ce54246187a32d373aa94124eaad2d48d09b51555395525296ac50ad212b53a840d5b619af330c7a79c6424e756d0c2b6df3b4346bcdc61967454e8b50ee9d29cd712e25caa5cce34ea954f629640a35db654a4694758d7f555375a8cf19e63964e54e89d5684f926514835493a5bc4c49c9e3da6c4e90e2c8ea54a958a89)))
(k 6 12 0x1767b97285c8cc5246a70a745ec245cc943c649b25298b6186c9c2ca6cc9cd33cd5543f02c321b5d4cc738a513b899669d59666868d9554c921a59a764709))
(br 180
(k 8 17 0x2756d13bceea5554341b3172133b51e5613a64a8f0540e4e9bd84b931428d724ad525293b650afa9eb79067659420ea5179b83dcdb2d5132b48365a1895d94f3276c55c852abec190452abe9db168a4e85cd945495a4e94a126c55cadf3b828b7a075f2b67ba165c9b2628c55293a18e5c98af71ee6798b6f1eea7d6f2a2a681abb83dccec113cad6c8998e67dbe76364f78b879e66a73f10356cdb35c9d9d967a9a2f3732a6259532a415d47d5290b36cf75d53a5c98b45b0c94414ad394b5d95559d8b9a193b1f)
(br 196
(k 8 17 0x18d46cd9574b91522c96a5292b5cd949d14b3bcb99594a1f4c96c8b31f53a2126d86cc254f45ce795d2d5d26e36e8f271b649d635bd5d6b55642d176b963adcec1c73b4ac9da58f26dc0c186719b34b95a069dc4c1c66b99e4ec25b6b39ee81a2e1b2ada066be66273f06c975526d9ee5c8f23dd951e58a3145986762952795291a3153b45928a92343aad4c6a94c52753f0afa46d9899ee699b66194a4a8a52553a22ef762d161b61)
(br 204
(k 7 14 0xd9173652742a4a548cc9b2a6e4e8d91349d1b3952e41cb0948d3a35cbb324e533d73658298a1ef27424bba2e3de462ab65a9cfcaaadeb995651ad6919231e6dba9a27333029f94a5c98d364c535f5a26ecf41517b2889dce4f471b24694acad164b61)
(br 176
(br 162
(k 8 15 0x9d3dcc3254a524ec50c72cdb22469d32c91966d9152c545eea30281b14ba2ea9d46c944cd5f2dca50b39d8f325425234e89d29424642c95522a94a84904167254e891b532552dd49192b48d4a956c88bd2c919ae20bdcdb22e7912a6d8db49cf2afa470d62e542dcc72ccbb325b246d3b48cbb2cd3a14335cb37ba742dcbb39e562ee0ed933f2a5cc1406b9156e919a6794e9862cc5d1e59562885548274f734d6e6558a7930d4a6954b147675954fe268bccc6961e13b17a5cac639463c8e75c9925493b2384a6e089b5d6e6492384a862570948d76425669d0bb33cc21df2b31d1b39ccf84ae60b65)
(br 92
(k 6 11 0xe34ad0b16aa79cf474cc54b1a4275abaa0a1ef3b51d374cc67cfcc36520621cf73069fc4d9e64a0a8918e7390b28e9fa56b1c1d17a588548c6b98e4299f3b39dee818c728e39d0330aee0ac5)
(br 82
(k 7 14 0x99b64a7274a313b4fe56a3ac65693e5189728daecb13ba395a5991744daec715351e562be51b5e762ccd799aec7197627f131aea36c94e14e7928c7d4eb0c4193f79aa68b96f1f5532a5179398626e8ba46f72bb4b1b94e98e5d92f050fa54b6c6b9165498e4b9e676c5)
(k 8 17 0xa30a76b91226c4530233d811a97444db28535265349664ec0d4ba192599350a1a4d74fccb650ca89848d69743248ad6e5440d176b91321d93653eaa4225528d30c618a730c9f3dcd21ced71a60aba86baecc72dcc31af052a93b414c3425662dd09324fa9d24e899866b826aa422a748934966092518624990a2ecd7ca9d4398d28920a9d84ab4a9a8e28f814cc6798e4e9f6263c8c090a7515b51d2b43b1e59d949d8490945c7d1063ea2ea98f27527586b522e56cf39da7e27e8e364e740c5d94e95ced362a49d049c2cef3cd524eb6d1727e79a1c654d92dc9d349e47995653976f727e5b94e81977056b8938fa5aa2f4b13adb1e586c5))))
(k 6 12 0x7505d309123a96b8d3645b98e598c2449b26a46794363a256a2ecc331d47528cf35d2b225736513b31f529d1ce186a52b4b99d83654a5499656a24d72e68628e6beb5052e66f5d))))))))))))))))))
(br 56
(br 168
(br 132
(br 158
(k 7 16 0x28b5936d6b0cf3dcd336cef9daae43db273cbc42d3b528c742d9219263ced0b5ad2f18e7b88d64997531934d3d8d7dd5392eb4d329534e52f42eae5352f29682dacc9b6842aed5d32b6f4e6b31f18d38f1e6356da99370b32761eaacef2a32aef64953274e36d93b38f06b596b324dbaf97e3bcdb9791f2fcc38592f42f5b2b)
(br 156
(k 8 25 0x91a5e94d756d19657a5e8f91f4c99242df44c9962e99236d072acc32ed7d274c76b432e1e639868397ebeca55948d374bc9da5f1f39d4a294ad14a892fac915eabb150a4a89da6e145291ac8ac2c2897a971f4ad61be84cc8d2f4acc9b6a9ae50c54e83a93ac54485f8ef3dc3d59956c54c85595e65976b0c1c91c4c274bb83a7e719ef2b07398f85d7aae95c7d4a23e2ae56a55b5936513791a5f050c739d376757d91a76256c5b2a1b55)
(br 162
(k 8 16 0x4ed471ae83e4cd321ea3b2664c6c3257d53d5f28e83a166b95713999eebb5bc7399242873a7ccb41c839cee543c62b26de2b2b6c1cbf39cf75dc8c314cf46eae1931346db2a7976a1a767b9ce4ece74ddde83cbcab90f55eca2de55576f73bd079d86ca9e9bb4ce3176f7918b78fef741c5d95f0f3bea61b2d335cef9796d13b3bf3b655c68e1ae719df4748d0b32cabcbefb2b16732cf72ee56a192bb28ef2766c996b99872b0e395a0e779caa548f0a33a97cad0756efa1972b2ec9561438ccb95ab77db6a0b29)
(k 8 22 0xd547c5cccd3f4dc4dcef34d261de315290f919b612e5dafc8f9cf2f23f4b0d732e5683b6c9ba3f05be9070c32ccb959d2e7b97f2b2771f1ee7798f36d6b2952f4314a7b92b39ce533d72852764ac499ce659b6d7396876f1725293abb23e3de56b0d2eca27499294f707ab9123cedc443d2bc8d2c4289348d724c93a38d4b3dd1f3bcc74dd4b852542752e29475275764ae3451db646df61a5f44dd26be9b7852fb0da68c2acb07246858a548f0acecdc9da5e6bf3b1f0997b9b6a5c36ba5f5470878eaaf4cb54890b5a8f0743d1b4badec519ea3a461dd472bdb673a746a9cea3ae4ad0af32ce7595126c95abb1325c9b256d76db29554c9))))
(br 76
(br 162
(k 8 17 0x236cf20a59b9c94a3273b1c89b5c1c6f74bd3d39d2d4d57235c5cbdd355986b98689a4c7bcb4d95f8934d4c35591346d0d43d5e29e89aaebf314ab30c83b8ce72bc3cb4cc71ce7b9a657b954a97252959291566798f1941537b2862b5ccf3dcc727ac3ab93d30e7631ca3a5ed73ccc3969237385f9cf234b52b4a507435b248d2b4b529246559e69da57194355f6f0c331cd78592b71883b0cd738e664d59e415074f5b248d132958b03)
(br 92
(k 8 15 0x18e7398691b94958938985d91b143f98e728bf1953a4ad2ea5354308a31e95a4e8739c6c331c8fb5cf7728f738c8f9c67bb94ad2754a38caf6ac6459cb3699464e8d7634591750f0594bc4a9d5295e47c9db4caf6a98a3dce75f54d575cb2918e879ce2ca26628c52353a3687a57857bddaaaac343dc7a5698e4e98d6545943c42d036ba1e9d2b54a206d731c9eb0dcaaa8d32bdab2d0bf2cc81b5d3a568569b48a09a9d328e331c44d3b4ad2f53d0755e3e40e1694b5cf3729ab35)
(k 8 16 0xa36c9aa5595ac30d99ca0a86a33130ea2e95d31c75569aaaf29a9189d1b63248d2b9ca5a25c190f4613a8ba1d48a364ca2bdaa23694b0cd7628b4678a34158635d7e89875869190628c93d3925d030a21670a8caf2cac144ad4b4ee6a83adae54e867abcc734ca596d416329d40caacd5aa2476d146729af29629f48190e6ba76738d73bce76187f1ae3da36c538c30e1e30ce39c91f252a3c2d036b9858e20640c8f899b6bf2ace730cad2363c9c656b1d2e21ad708f2c8c6c31aeab1de6bacc25e1e38e7240daec720640ce7a790b40ce7465ae24d1f40d1989afd3a18630cab8ca7a43e729327a8c9af031865998f2d6987f1acd743443e7239a066b90325c732ca755e09e398fe4e8c24bb1c35d3a63a1647e5231d2b71b0dcaa5)))
(br 174
(k 8 15 0x5645b51b4a451559aa2bcd75b5592a90e1ae4395592890fa8d13b24c7b46d5e4b929325761e5a62bcbb428af1de4a5aebb15e69b14598f32cc8335d8a7911b9d9aec9998c738cd30e31fd8e65abc9aa1694afc94b148d8d78cb24fa3bd4727a42c7c5dc651b11f9ea6a8d90747e521e6e34f6327961a948fa7a8ca524ec9b2ec7b1944f45365977331c6499ca5db0d4a33c8fa4765137ceb233513b9a94a61cf4b2c66b24dd85394d94e529556daad13b41d03919234bd03898c5354e51866390aa55663e186e50a7e75592163ea514f44e665666f6533e3210b1347d5914a4f91a67aeb195561a33d2f0c31f4ab89aee43cf34deb256e9e2d6a398f135dd4faa9554f50731ce39dc7c5d9c7230c79dc6e6a0f7a7abc83a376521b3b35f1f5b652b9)
(br 97
(br 108
(k 6 12 0x1d6da3e9234e49f35c75436b2a2a543ea8eb696d9ca1a96a7a9a862a1b392461ccf5354b6b240c394353da2a74c9)
(br 100
(k 6 12 0x1ae959de2367f8f895a9ea5cd52d4f61662976a5176478fe49877aeca7c7d1342c79a173d428fa62ae447d054e52631e16ad)
(br 92
(k 8 16 0x4fa0ec734cab0e54998aa312920ce7629c614689a5c9b20d7627d0b23d131aca317f2949a944589e8de4daed463f8551463f976e54989320d4aad08cc4cbf4f5ca23c970d65f8fc81bcc6317f295294b4650d4f5034b4a2129529ac81a56a34b49716a7472a66479565693a12687cb52951a7a14f8ca8aaca46bb47d0b38ccf2473d296a29472922847d2b51a9e59626a2c6439546a7a1f2d2164b98ea7a3e91cf43bd46aba9f29529aa85)
(k 8 15 0x498feaf35c47c8f9df29498931fe165bd391fcc73cdc6a523296a6a6a828c73654153531a10a9aaca6ad53e99d5853d4668ab68f31ce839648f9de83cb48fce46ba8e7798e35d4583a3f2941418e73d957541472214c212941ecaa29f505074b319106959e69ccf54a0e6578fe4b89b4f606a541440d1f4f54b3916a744a53d2893d5648a9c8ba47d234149ca964bca5451064bcf54ac512d4d519ac8aa38d4aad))))
(br 153
(k 8 17 0x22435c9b46d9e2b220b599c83da3e792ae06cf579769d113355454e559578fa435aec51aa4698a1ee8d3168a139579366ba24aa232af364c53eb244485191e49ce5031cc6151489a46a2a7a8289752e5279629562728d9ded35986b9cea32324ee3689a3e47cc58188f9cabc9db959247cef184e712673956d71ae9ea266f276a2a2655b2576a515e559ae899194dc854b59244c9ba5a9aaa671abc96a32d7ac865abcd739437aed4aad0ab3ccb313ec9a8dae719ce35d13579ca35d3a464e7226af2759e565136988d294ab27c5291a5d21e95a368f9ae6b1926ba8d0d22c719a65593b5951f2159f135d833eca931e6719ee69a5f3b1df2d0f695c7ce7a58e344c47d2b51a2685b5c15a59c4d1f9aa7a45b3e06b9)
(br 62
(k 7 15 0x95314a3274ab0ab5f9457ba265191ab90cf4655e27265abc9cb1cd342d4a15ec73cc5bd4b94a0696a6a9cafc5797ecf4e9b2246af354e55151b4642bc9731d3b7ba16a5365921b27290b29247456282155e930f767a5c8d18e62a947199e62a169f085a94cf5fa75734f)
(br 48
(k 6 14 0xd726c9d14633d0a4d93ab913a2ec9d34cc725ca2a5686b15075281ce875d8fe4790a34d2ea533c9b22c5f99e45a75734f)
(k 8 17 0x8b0932ad162fcd72ecc70d94993e4a50555a2eda38c5d98ea1936459af4facab46d97e6aa164d8af1d49b2b56d4e45a2a9762daac91ad726d169d085899aa4e824cbf459aaaf2cc852769e4e52f215ae53cd74dd2facb14564d557919355ae4d8552b69e4291ac90d7234856498a4e8951926bb14579769da7d14468653143d4b8aa11abf3153a12627abcad23c9d42822b14229ca6d126d513e5d95663992ad1923ddaa678c933e9e850855d99e358d740ce331ccf1ad1f34d268d13e6791a9d45ae4638fe32cc931cc58189ea6a86a52494b455129234650b5129d5d8c72ec9d34c69ae4c54b863b24b90d357dee43aed0a1925f91f1f30a9ac4d0d4f5059ca945698a40d0b21a9693abb2148da16c952891cf45d92f3546cafcb57235c8ca1a9ac4c6492a62d148691353e6a96ae51779))))))))
(br 200
(br 154
(k 7 11 0x29e13b1348e662a4c935e4a274952ed875922685854a1abb1ce47a72c999889a16796194fae8c72fcc3324d792a9430cd53953a42d4a564a524f29275523a842d1b54d956964aba7d27a4e86bccd5753d5230d03b4893a0b3d1f6bab9)
(br 150
(k 8 17 0x2be12254654e4e56ca64bb214656ca9c88531c952fe122a83ca55034e6da424556a9769d0aa8ca4a55612b2ab43e99527449a466dd948513b253555584aa47197622ea9d9492ce4b2d2d3334cbb848a5a5f1f4cc99bdcbb6b861c7cf72ece3b690738d173dd3334cbb9da942950b4c9b222ea55b4d99daab3d53424a86a94953554d4eaaa5693d548ea6cd64b594a4ea7a4ed529196dcc8e31268ba7691a0e52d94b2a14859c6d50ab5584ab2b9)
(br 92
(k 8 21 0x4fd5d132aeacb712c2b2abb5922e6655561852aca62a86799cb1710a5693ac32d672a075d9389d9cb1714a72aba64c9c5299313998c350d5522e54ace5608a852748d43d75264d52945290a195b491a5e8ca5639cf799d8c554d529462b6d755927672a9e71a166293ab1932294a7a76acd749d14a998fa576910f52d0b4fce54ae2e38c2eb3d2b998cf2152b35516a9b8cf44ce9a9dc348ba1e5964e2ce570913bb0a664256927ea5a666354b4253345d52934ec3de124cd3f8ba0ea512b41e132310735d2745e7e9992b4ed19a5aae2976bc6d86ca30c959ca879cf092131714f5ad17b4dc67a52d698689fa7a9dd946aa0a52d86da266a59b1a1d86fa52d2753cc35a69b29)
(br 166
(k 6 13 0x12f4fc8cb4a0fa4c9931f18a72c5d2b9cdb48fa6622e4eb15059ca1a8cd64274d55748d324a929e9389d314a93eca5194f72a4648b9873d53cd2ca6da49d0d466b361)
(br 148
(br 182
(k 6 12 0x4b9533f4ed3d0a1c251753d3d2758a53d3d52ce4225171f58a355432ed3a3154315ed55495a30d4a2cb099e86c976c320e8d9ee82d3e761ce6ce167361)
(br 62
(k 7 13 0x14b254354b27ea1a9e9d83aa74d52ae96274af62909314ab4292b655523bcd74fc55e770f4cd1752d94214cf396ca6a8d2cad274650d4954a6292a17e3aa4e9d235b24950d19662a9553610cf2956192a1b39)
(br 42
(k 6 13 0x31b2514445174794e44eb1a2ea24950ea57a4e6b9866dab4929ae214f2b8ad2a55e452d574249d1743ca96c37d)
(br 156
(k 7 17 0xf7214e747c54a96b093a5692a428b990a794950520a61d854b8511752a0b9d11f92b0a1ee5f9ae79a968bc9492ac38553d1f49d4b8d15721e83b2cc539e12619b220b4fb8cf49e9b3a90e5274e34169e41d0543d23b08396575752c8399671a2e95d3ca5a9e4ea571f84a4f7d12538d1fa7ac69da4f69)
(k 8 16 0x6c45491ba50ad2764a8292a2a4e552e1456ae2a78991749536f0ace879a3e8bac65ddc482976b090b8552da492a1a14b253549f9b261c36c2a5e357905fa76de1564da752e19e9d354cb3169633cef3150a5d891c7c4f9766bc945d97f2b5494f12b84a2e83cfc396125d9aeb1d0c87a3e839ee5dcec618f73be129dd2d4a56872a149fa565fa965da755714b55e129d9ae53d3b50c8552cf2a527e959ca52895c253bd2aae12b9fc271aa92b6c36508f2ccb1d0c8bb161243e7630d3bb8cf436d07364e73264aca554cfc434e71afbd84d2d43b0df486a9e9fa865696b9eafa29e9f986af2154b27)))))
(br 140
(k 6 9 0x5945954b611c66c58d25666a1a7e1529d1d6e35913a4a9aa276a934c4e9aa429e43c93a97e654a2a999576db3d)
(br 158
(k 8 17 0xd90c96199527eabd962e59513998c92a461b164b59091a1679c5d5d41ce3939238993a364c9618c395db4217278b93b1c72744e664ecd521654e56562172711723cb33ccd33df17130a95a55661cee4aa504a98a6caaf5934d658b814ac9caced5f1439da176b18b5921e64d964e24f8b2fc9daa6b3276c542e4a2fc6c9974321e8bace5709165849a661a2656646156b2c26566ad5447c89ccd2b0f789a0e81a3e73c942fcc73552f4cd2b34e269910f2ad072ed0391a4a82a564e5698fb0c2fcc52ecd540cc7264d389987171c631d25628c74e93358ce327499193254ad524ad2545ed33b5285cd039189d8fc145291a4a90a6c98b85152aee5487b32b4d544e95a62992314191b642a955325356b225f4f265174acc34ecb29b34b0f23559554a0a6cd7448d177289958f0ab0ce6db71)
(br 170
(k 6 12 0x18a5f55b091f48d212a90892b48d2a667590b791b25436b256613390fab28f24c9090f263a158a12341cf799a869da57095496968579acdc56d)
(br 156
(k 8 19 0x29e95aa4d95845c61244b5210545d4a67a07a11ee8b95f48ce784dc71a294cf4242953b71c29b32517192da44ed71234b8ccd8309d366c38592b5aadadec6d643dd3389a2e8299e48e1264e7441ce79194f55d4a675ad616b31f0ada968fa2e89ac2c52268fa2f25b880c4992158a2653b712370a6cad218a659926c9538563495acc344cd1748d4a8486495a899d4a9089a07230e39daaf1f45d2f58497a274f52b150518a5691ac6d64d9b8d7453c92a3f096290f25e91a5709414554e892a46a92949521292a0a9d636b26c9274ad231176754f84881c96b289ccec37d0acaba9da2ec75f54f246e34358a12b25cc353d32a5254754e9b22950913a7babb2345dca2fb85396c36d)
(k 8 15 0xb79091e52e81a74852ec27d2b2ecd784aa41af0965552c92c6aba5639d1741ce33dd1f3252b9f9133de66a52b42467b95b3f42c35d525d9924695b4315b3b8494f4ed332eca1a669daa54b5d1434ed522a54a30d0b4ccad2a53a3aaf3591ee364893244e992558f74ac9d5491a7d09d2a47d234ad32556b8c24c296f34f625bf4ab2d6431dc67b8ab85a967615e3aa74ab33cbb32464a248d1ee425036bab43bd073dcd7848d73dcfaa91de79a168390b2edae7b9cea59981d57d6ca74893248d1ee4e92b2fcd784aa4ad1a6719ee99a967f61))))))))))
(br 208
(br 76
(k 8 16 0xca8fa28e72b5eda9dcb486d749dd551327661a52ca889d2d5db6cf43eb2a30c9539167838d93dc9d314d55b656aa92f33d3351e2620699c4cc313aaf9e8618d23ea752d92a1b452764b68ab28c79e838d7e59a8cd31398fa3236d0392a36a291b949c6c73093d4a5457292d1c6999864b8e681c9492ca45f98e81cf495a7a4f62687ce50d4e913514e328abf54895cf4c298630e7b1f145274c30d23e86ca451a0669929514f24ec958aa518a99862d555d394315cb45309454e8e5294d51de87a5e41ce33be7638d6331cbf818e58f96373984ae94a6ae64959632be3e25e52d752b92da67a18a4ed14af3561a21b5d4f443e7673aaf455b6521ca529ab3d55c9ec9632b9)
(br 92
(br 154
(k 6 8 0x33c7d24e2069d8da4649d5d48e52c31ae9e857b3d0b2ad3b89ccc6a4e59391b40d551867631d5589ab325)
(br 148
(k 6 12 0x266e755d1f4355d14bb0abad709eb0c4f95f254cca9b08c54f4838c254d86ba2e28da9725576d33b26630d339d88b45d33579cf271175ad5db0db4b4a4a43e764f48d4956d73aaf45)
(br 134
(k 4 7 0xc246d756956413a619d9ce2672bb2d1519)
(br 140
(k 6 15 0x4ec4ee664cd4747d868bb32b4a4b3d1699ea4b5922e5191a24f177b99e7186b9de69a4ce339ccf3dc8d998bb40c8533d864e89999e6aaa6b228e91a8b9928e38ccf9da8a615a64b61)
(k 8 17 0x4cd2b2747b9ce7199e31cf739ce333cc22492bb4d8485a968199e9384299e2a55e9d92373a074525681da46997f5715e639e65293a72c9e2e49c57a7681c8eba11a81d7446c7cd54ac34cf7a28699664fced03ae8d32764617654d154b95889d2e3f17b889db4cf338d0339c2ea26cf057c5d1347d9e64a4652da639cc3719984e9a6728c3171ca4293b271557797e4f89d59cac558bf1a5274e95b230e525cd54294b1f61cf4574d79da4e52d334f48daca8a51c93cdcaca2691cf45293b45cc87b9c65290a4ecec62a2e4ecdd4524e898f79dcf6d24f4f7414a1aee9dd751b12b81a76739ee8dabb452b29ea362768b9906d216ca4e8397173b56d439e88ba1695a751ba2da6e22ac931567d09331ccf325055a6764f57da2a4e850f76b9c65f8d76397538c99bdd1bb89a6a51ae5f905b892667a74c325)))))
(br 97
(k 8 16 0x47cd521e8f8d777ca52631c93b95c624c7f85a949e9ca42894a36af28d4ac51192e282a8b254a489a8683cd4b2a6b391ca5a12e399de9322e26e1e83a368cb9cb7a4e0d47d9c92eaf1664f9de6ba1487a372d27b035286aada52c0c4b9713e871a06639b6a59c91eaf24b2d16a744f946585395542eafa94d152a5656d1079ca52b69055164a86893a5761434656b3254a4ea969f44d4ea2d226579294d57e44ee2694eb649e8e524a8ca7b1f106bb23e92ac28db1492c2d4ac914a1277142d924e976ad)
(br 146
(k 8 16 0x156d711b64abc2fdb23c8d91b2551e485ac8af214d2a284eeb2192679768aaf62a24b09ae57a3e208e5348af3ea342fce733c7b314ab3e9765647d3a91a2fcc518ad934a8ab8a74308bb27d39639a6478e328d3b564930c3456292742d135f8939b6599ae85a52bf27642e8aac90b6bb14f24cc24893594c242aec8db1c6bc2d9231c4f62635d29a2afc47e264a676ac89740e8ac51334986121576aca8a5167a5153d62b26e2a511335ec2063ace260e4752345d8b5af61ac838d5e8997e365af61348d7324892ed4aad)
(br 153
(k 8 17 0x8ba3682a529ba3286a7a598555da742accfa28b8d65296a833cd5b0d14ba1ab610d5b0d145a15e3793e4d9296baec578ab899296bb2cd216167abc67accfaa9054a4c7506bdc55269aac3c9b6799c623d123aabd964e53d4a439e8a44e6a45d139c8e72a67a36d4b94d8576a514a1f4a9294f7b08ac9cb6111339d1748cf74aec3450a9a2c34b28ea44ec2a59c93947e0a165548d739caf0e749a947d23485564f72268b618c95325691a174514a6dc4c39e8a194d23a91a4289dc5d0b097659b677c4d4b619e886a3ea596b248ca3e4b5294d5ae584ac9cab8ce5054d519899612ed4aad)
(br 174
(k 6 13 0x52a1aa2ce448e1a296736124e4d92754a264dd4a468779c6979aa8faa48fa948db8cf434ada3eae235c7d4346adb4e54155221a8bd853d5291aa2ca53527ab0a3694a6aad)
(br 62
(k 6 18 0x19246d850d22686a3e17e83a564da74b0aa4ab324938a9cacc77ba950d47e2eaace4679c6b8c6445e8b2909d8bcb535)
(k 8 18 0x9f49d1f25aaaab289929a2a7249cad46495a7329b0b5c9e93da2a722573946d194a6c2af1524f8d946d1342d2d6495a9b05288952d932b57ca1a272748d711614e90e49992529530528e294c748dee49d9e4ec668aaa852859a06a5314f248c778ef91dc52b5497b31c4acc752bdc8964d1489a6e91a3e9dd2c9da275717e679ca6398a2bce72cc85648c7528c979c9e7a11e86abd1315e5db5c2255e6ba26ab26cb30cfa2b3a113b2aaa86d649e8cf44d4bb2d14e5b0aa4b093d3dd52950b0d957d348ea9d2b2ad02fd65a2cac8f31d0d7ba8e9b8a2abf2b0d33165689d855949e7aa517d435594f54b1f9c90d274d934c364d3a595934e8e9cb5c5293a869b3459685b656838af9ed1452c9e5317))))))))
(br 216
(br 154
(k 8 15 0x276a7a86899866bab49527431c6554b2a468549acd750cc75685faa4d54a8bf354c74e9866910d2ca8591a4a9b34f938afc4d0b48e66274c92a5379289d2b4bb3258759099d9461225524692a4cd3a27587450739aac34e84f19e659cb6518465ca4d71972b275524684952342eca30a56a9415923a9f4618c313f899de83a6e87a3765578b4aedaf216c310bb2b2676247334f4c3658c341cbb43d334f5cea5)
(br 150
(k 8 17 0x7ba7a274ca7293d1a50b650b4b288f9c6c34cc7ba3e43c244a2758d426ea43c41e8b1747e7aa509e9546b985095297452b542ed349e89ea1aa55149ec94d518d6423f651093bcf335d078fa1a8cca461a3f3d5288dabc9713d2371f38d4aa692ac3186d51454254aa692a6aafd3a2955a7913335d4a2752b42cfa42cd7b69294cd0b3de7613a56a950b394d55c8a51d43294a859aa9d8487ba16a5cf52b4368a990b2a32255650a2b26ba87332b28dc7cf74654a5955ac92ca13d41ed74b25d3932d2a7297656975ac992d9)
(br 148
(br 162
(k 7 12 0xa1a969dbbc30d0b48ee6658a946d2373a772b1a695a9e919ef071ee978b2a9673d3dde594e732e0f7911741d2bb292b45d5e48dce65a762e69d97665c8d6b6189dc3d2f1770712350d4bb2c5d4b3d19e52a3641cf346d0bb98a530d239d9cf25)
(br 147
(k 6 11 0x212c5123849866da32ad12a31495394d584aa48495a6a9542158a558e55491a7d35e234ba30ce791ae4639864ed3f4f4c3578b93dcbb428caa5)
(br 157
(k 7 16 0x30a5d986a514a56953250a5a468ca970a6191b58d3952e0a2969348cc318edb18e5da964b612b6a196fa7a4a5d94f4cd255495a36d673dcbb528bb12b848fa6baa483a1e61a6ea52b6c24cd635ad7224a86a6f61a58a5ae4ad82d94779ce63a328398f36ca514b71928db52ecb692968794b5ad25b8cf4929233647986a9641d0b9e8639665da7a61a94ad23683ae6c35d)
(br 92
(k 7 12 0xd342efb3f073a3293c2d2c9fa1a58e864fd33a78779af434ad1f2870da5d94929ee2977d48dce29e6bcfd331e6569ae39e569bd2eca1a68bcfd3357d84595072bd6339e120e7a5a1f4fb8cf471a364bd5348d6b46e7e29f059991fa5887a3e91a974f9eac35d212a58ba9eafb4d)
(br 82
(k 7 15 0x139214bb584bea1ab4b2c3dd0f45e72a59a6659ca42d9443d074fd96b2cf48da96779771f07bd3e662c25f9968fd3e7220a6dd3e7e22f4f58e6e32cbb36d099eabc57a368fa0e216879de930f66da36af32c9ea9677c7cf2c312e54976b08a7d86ca43d072ed0b30d176590723292ccd3757a3ed7)
(br 97
(k 6 16 0xa5a9e9ca9a9ea469d0af4f6121af2b3bd1f2bc2d41cd55353d4e9e42d73d4e50d1d54d0d37d6ca54ad12a9c836ce5b2e150d2561299125534a1a969ca9a794e86cd85394a8d539539255327d)
(br 107
(k 7 16 0x2550539525086e14729ce82df61292d8413b092ed26265b633b2b4955221642cbb4ec2495a86a9b095b652166d9aa3a90d1d57d39532469964a95a5dda48497d415251534fb085493fb0c26cb95266a58d5594e53650b34e134d5744e53a3c9aa27512ae95a6d95425685a9a931bc599e6d94e91aae932558db4ad527d)
(k 8 21 0x13f494a78d932ce7a58cb354cf31e7ea1d84274ad214952670ac6865d3c86d2c0f2c52b5172fd053959673d86fb390ab549122ad3a19e4b97e63aa489274d21cd336519e638e6b29ce39d656dcf45869e424db5850d9fa5e4fed23dc95414e543cdb9b892b0a13267d3efab2c26724267ab1abc849b66a862c2461448a1a9639ec26aa7b095490932d1a4252a10d629aa579ca4a95b094ca1c1caa9354d984d355d067976639aaa918e5d8ea6aa74d91ca9919ea1a4663996ad8485a9b0256c309628d9354db4e8b08f24aa7b0936d5a55095a0f3fb2855cfec258686256b0d950d4969618a67997099c88d33d09a6aba7d))))))))
(br 140
(k 8 18 0x2666bade55c155b35434e666b94a4a9aa61dd50d267255b53a1254eaa4c3bc8eb5916d22c7d2e4c32653a3aaf34d1c6999ce5d8c32ec998f38fa9a97ad639cef3ccd391ae69e5cd4b50c99a9b0332e262a6adabf332876314a69d2e762c689c0cbb4ed4b576da23e99987051524ec9445b56b33d1c67b97699a966349d9d8e33dc324a5256ea3ab2b332f325ac9596d49da2893a6f5b2752b38c73a5693bde9b61)
(br 156
(br 176
(k 8 19 0x29eaf35d4519657c24349591a6ca3aa147d05d9df594acc5065314ef2ad87231865d8ca629cb17212d4a2eacc96ca4950f2132b48c619ae5f95667d160a2b2b6a1365212aca86a7a2733be8ea9d24a6b9ca578f282a7a6ca34be8ea5d9054248ba0b594354562a54566ca3a8acdb57d24b654491ac9145348fa8496d4353b636b2257330899c7734ee4ea5abe95a470918e5997e728694258a4dd9f170faaca2f25b28851942d5b4e52575a246692cb09beaa422c328ea61c5d0553c6bc96b2254e548eda2677d4f612ad0f732e12276f792a4e8b98641d252771343436c975d9e6619ee9d99907296aea867bc5d0553d274347b9ce79a2e82c958a20e829872343461a4aa7a67132772771899c5d2530c8bc24a1a67131c661c9e7aa5)
(br 158
(k 6 14 0x1ee87996a5ad68ba669792f8fc4c8b99687a3f4f12f45d4d59626a7db45291353e0a92d6461d4b5655f8b97340ce74cc83b0ccb2ee462fccf20e87b14bb978a9264c395a4b45)
(k 8 18 0x1333dce348cafaa611747cf25da7475105ceb154b2524692a2e53d5f8f8e339d9d494a7abe9fa4b1f84b1b7d23e314bb1d64b5d14b6288fa94852370a14ac5beaba928a5324753ec3423e86a770b4d20aa788ba3ea523499a2e8fadf7d13a46a77a56b64a10a52c96ba3ab1aa6a1b5922ebea1a19297a12acc7ca6cac31e3f1722661c8d8a25ea1b14ad324a514a4a95b1714b4254353e3f7d296adc8f0a0ea64c7c8fabea1df52345dcb6d13389a863de56839c6918993261a314f7928f7b6d144ec9b4e9326495256c918e395a3e8be14a9a0f258495a143c2c8d1720e8bc945feded3ab71f52856d07294af7195b234ed2b45eda4accfa2d944aca932507b2a5ec6a3e868b5b14ad324e512f2bd138fdf565b690556d8d23eaea9f6d436b2d9)))
(br 166
(k 7 13 0x564c9b0ccc8d9ca64cdd2f11352cdb5f666ac8c5325454ecd5192618fb659382758a6a90a551f545958b942c5caba64c7c4e8ea6498a6ccbc69996a2afa5d9925cccc6ccaee30d0c920f33bc85cc9c85cacc9b0c14564c536e66b1887b14db2a509234ac91a61ae64e2d7274ed1336e562d64cc4d3b132c311f4ad2f89a76a792b4fd4fb5ae48ba9697db4db0c6adb1f82d66e33d)
(br 158
(br 184
(br 149
(k 5 8 0x1072d6316466590b45d874516b40d8a43d2f40d67130f73be8aafa1e8fcecdb)
(br 146
(k 7 12 0x1865f98ea5394ad3143de669f88d2168a236ba4ed8f2bb59176d21548540c639a6828c54a24d45234bb1748f98e45d76a50c841c9739d335da94c2b90c7175729db2aac85da2881a66bb1c69f4ed4aa920e6394adb)
(k 8 17 0xcb26cc3336af2ceadae669cec819b29dabeb9d64176cf32cd38b9173be7ea793b7ba0e33cc5879b71315e30ce341cf731cbf2bd4a569136289913a5d95e58d0b65177732ce71a0f3b22e6390e83c0c7b9c65da6662b9c214efb2907819073be7628cbb739857230cbf2bc619ee38d7e63996a51ee85a064eab432ce331d4ac53c85da2655a7665c5c5c9568b18a5cccc9954889a76619a5596cc8c8b98f2276b36d5948e061b733264a7c5d5e207234150f36dce15db4ae71743e761a56d565b32f1aa4e98657a7648c955acd524c99ca8e741cc78c3918f7b5c4c63d262ed0b9194b3ded74f35472acaa99ab3b5c9631734b15256d76da41d430f7aea7e30e96b1a6713296799963cc87214a95dd3c52e9e52cbb61db45c9326394b2ed873b528c68b9aeadb052de5daba528a533c8b5ce5461b56b31f)))
(k 8 15 0x2cb594ec879ca79889a776b165879e75999c5c4ed4a2ecad4cd4321681d8c6a94a85c3cf3ac883cccc340d133cd0bb593339d0930db72727e938c51d4f3234adae8e740cf334c54ab289aba56aeccb36493b162e5152724ec52b4739c66995ab999873a74ad13a569e4d961c8ca9a66574f39d98a36e4eb19535961227795a29331e7452069dd8eb272c9449cad44d5f2b6a19de7bced53c793b1e72740c81c2d13b58b359d433145c95ac39190930db72b))
(br 172
(k 7 15 0x22691ccd3f4bd0d04eaca6199262ccc9bc8e1230e1a4353393d84a98d939d0941d1740e96b18b3a074f54c85bcd63998b9aff4b56c4ed8d331ae93dd4bae96765cce70d74cca35299ed2ced03234c9a2838cd32e69f3358c4ce3e81d0ce72067b9ce52d149daa633cef39cafb5cf734e66b49173dc819870ba2a7458d5da190339cf7a2de475b8c956d)
(br 162
(k 8 12 0x99acb174ec326ca6291a4e9872312b48d3a6498a4aaea4ed1763c3257587a972b27e649ce7bc8ecb092be9d8e732448d3a6498a79cac9442d2340d3abc87bae485a4655a76ca48d5d186659cf2b7199f05276b0ada91a562bc91b2d8a0654694a4aa761a4ece741d1720f235b43265642e470db292346d0b17473a172f254b298a739922e92b0dbc87191399a0e91de448d0799d947b92a64ada5499699cae0a40d733dce72945c92345d0bbe85a1e54a9d24671a2e859ee5ccf72ede64b71)
(k 8 15 0x58c7394a6d9ae7bd3c46d2ba78d32b4d759d1b4acc933ebeadcfc3e8c95c91f3dce78494a91d0c918f25499e6d86542c12aeab9435933b0f707bb15732fa78c5172cf226a7a46e32b68da471f226a79b6f79f8f738c629c6919eeb9a189194a679b664d94759dd7483a06918e7a7a267b96334c82ac70921291965829b67bd3e6e364e34ccf71ee44ea644cf791e645c94ad30c5b295f6c9ee99ab72b9f85ca2691a2e5292b44d0949d94e732a848fa424c739cc391b64192b9a7a2703a592336d09234692ecad0d2468ad41565848fac917620e7d4259263aa4274895953349a462b48d22592b918e42c756197664a967761))))))))))
(br 224
(br 176
(br 92
(k 7 16 0x18491ae30956420e8dced0354ad282a1242891c4cbf28cf74153a0e740d8bb914a85274c263491dd4a3a4634f1aba93f5293a6111b9ba4689aab99b2c948498aacd3457a4e7394bbe8c539eda9d94b39ca5a473b92907b28c6c24695095dd7d92da60b2913a248a5274c227492ca6d335)
(br 82
(k 8 17 0x26e5c6570959421e82ad34544d4b8b85d9a74552d3f1653cb0e463150b3ccc70f2c393a6e226859c661c9c2fce332f2a61cac1679595a4e8584cf48bae261c34314f28686998e65bdd074dc86a6ec50d355cc5a2a2693cf62e24695d153d84ce4a5a4e2ec5490b3d6149fa977d8486bcacef4f4629af0761ca45d885a753d4a4f3351454e559628ea9493f515374d49bab29acf4751ae5dca6ae214c51375a58a63aa485b26764ecef4fd1b24e94a76aca734b2773724e89ab294df6ca30c63b14d71095db25cf25)
(br 86
(k 7 14 0x2a5aeaac94c3057c5e7a9aa0a44c4ea0ad7929861b23cc942ae87c4d276c8f261cf5292ae5414b3bd5789ccd17b2aaa30e71c9d1348c95555059e9139a8abb329ec4c9d986cca7b0b4164b5909fa8ed920a859ef3b928649274ad3fb5e55599e8a3cf495df4c394c244f4af8b98682a126ba3630e536d)
(br 97
(k 6 13 0xbf2a8fa4ad074353d628ca428acd950d2d291c95292b3353a8c53944a4fa853ca749a8a2c1c79a1f3d2fa9a9353aa75b29513d565354eb549ea9ac9)
(br 100
(k 7 16 0x147252126acf54d0b6ab31722632ab33311399a4e95c267a3e85d215659c8c5194ac98a44d1b428ca6924e9d90b899f442d23ab82158a439cc9f4352331c5d9dc264aa94d42172553495cf4d9848af3645798e8da14d22bcd93ea344d53d2caaab5ac2ce6664e62e89)
(br 98
(k 7 14 0x12525249d1b4172a86a72b688bc9d0dac8919e681c5d0f2670d4e68a514fa1031e4e791a6e82ad33b5164aaf08b976728290b4cd175a6521e4349465da74db14785a1a8b91781aa54592b5c216fa4dcbb43547b687521672aa836eae17676a92fa5da14759288ba6685a4ccaa1f5311749d0b27f2ad6dad4724e82b6c9c976aad667a2550f2ecb899e8d9768a515ab09)
(k 8 16 0x4f55e791123e909272849b69aa528d87586a7a92b3d5e5142d1f50909348e4a9ca6ad95989ea7294c5c46857a4675515b3250d26ac257e12a691ab095da7491a5624e95a67458684ad473964eacc5ca291349eb291ccc3950f36e6693a57099e8196ca4aaaa72c5c0cb65556b272965a28fb33426722146152a1749f7294d48dab0922e356136d1ca639f6521745f914252d75d97e691554dd5e5f98e7d123228acb653d2ed146397631cb35549d9dc264aa9)))))))
(br 158
(k 8 15 0x2747535492a52ca8b1b6586234b4a74d5656269c9a4a5b1a30e5a2d68bc4e736d18334e6697952b4a4a30e5a61673590958caa915e67a74c58b8af44e660d391a5699c4c91a56af4c8a93164a1476ca4a9d2549490391a4a992ed3961d14a9ab697a56699aa52cd39da522ccc520677aa68aac82cc9b20d3a58d65629c679618a9bc869a3f3b2d269a771316662953459288f95e81a566a9a687a5f1329697a4b3b0b32a4c734caf8b8e583a5e87d1532a5)
(br 156
(k 8 17 0xa19cf0914b55c69a975b52845db93c93a30a94853670b0d19d9d95351c47cbf3ca1b8d13b8589891e76c6d68ad86495f9d616aeb1aa7232ae73c161325083a1a8bca54a23e86a953a30b0945d526482fcf29d929ca6ccb4a189d95992549132c7a32c69d9ee274bb89c5c4a676b183ca76272552d954d06197e6295a54a764a86925d2b5a2668ba1e86a1385a68a5968ea6cd644e88fb1c97b8d2b1330d2128bca49d6295a18e869c6c318a52f6ac6a8f1722f295291f4bd0323e979cf0941d174b5ca157c3a5b1f48d0f4a462d8e94c5ecb6d11399a5291a864a4c32ece33653395923365674a4a3d96da18a6c986999772b5b61a2069d3164b45)
(br 166
(k 6 14 0x227091848d25499275654acc509d5c992b681749ab938c752649d256123cad25a47995c34bca8a4aab23a93b2d)
(br 148
(k 7 12 0x97ad658e86a3e159d5dd3b2a6a195756e77252b652ec64953352e77651764251751d1f355525c94a59ca93dd2f9d93bb2db4c9ade5d9335493b5295734ccb2367ba2e919978520f6da188498682e957d10f39ece7ba5e39cd9a5e16565a57d1ee51c8e4b45)
(k 8 16 0x2129db151b434696137909d987759187d1e60a44cbf30e8658c7ba7eadb173b11752d0ed26a6ab650a91e4a52fd8a4ec54a13334e8ea10b4eeae9d55475b4d6430ada39495556f2184792a45694b3b5b6ca2949dd956d254d54e852a4a4a9aa9d41eb2394ad1f4d50f4853a81d6b284a7555324a96ccb4257554bd3225e7b94b2b48c2fd473dcd995a47556292b4e86c9cf476d505296da50cef226a1aaa71cbc9938a69a4733bcaca48d2b0615d523b2ae45c90ac50bb30e5699a464aa755916595a46aca5ebca961a06152ab24ade428ea5c2af286a74d99681757299294852344d15951dc667a16998a57ba741755261932308f24e90a19eb3a1757bea06b49ce1e50352b164b45))))))
(br 76
(br 92
(k 8 19 0x13d1f4176522b4e33de7a329292523162da44958a7395e94a9a4bc245a44f2b6ca5a5092e8b4a125d1f48a27a7ba5369425ca6a93d4b40bf2ae3e599aa9333e7a94da43965309328b4a126526847d2b9ea4a94da44952b89a5e7bc258a3d0e74364625891d9414659a4d23b29cb295154d18e535ca879cf3d083b29aa598d747cb37b9ca91cb440ce743e7ac5328d739c24cc521c7b6ba8c879ae71b1ce502543d254cd3d23d2681b4d2d05a7f52889b5cb31aed331cc55549a28c6bc94a531462aaa92c7c9ea8b0314b2d0fe8fa0696b94ba610623086126cba1ccbf18503918918945d4653d5548a1367f23e57a06e33ddca23e96d1ca35f431cd371c8cca206af25d7d6a9b4308b2a4b695b5ad949094950d1868a28a8794a971cc95d2c5fa1e52985999e8653950943519a68b2994699aea59685f8a5cccf5194b6069d)
(br 82
(k 8 17 0xe33dc24ce5948e7308fe3a9194e9235e525466262cd139ea0635d032ae3e1d5c638c7f1d55ac72ba81a7a9c90f41c559e6f747d036b96516536d254ece51920695a3f3d8991343c95a5a92a3646d2ef7236969ae87a0f2923673a06e3a285192e57a2655bdce712e8d9cf1f12934d062c95ae30db39e7296a8a92a7612bf09ec7d2510631c97309cb294985fa1b1f495190c78fcb5450ca3951912ca45f8db1951e41cf53a12e3f98e9d395c6c323e87a468491f8988b9e48be16ca1569dc7eba5f4c738eda31cc3126a32761a31c9734d0339c8698e7913b228baa917516a764a0f789a2f85425790623c93b0d1ee73c968a45d0f40ca9206a322e87a5e9731c25e0631c9527526d39e83992e5493a9312b4f61e2a60f3b1ae4b9864ec7e52c5)
(br 98
(k 8 17 0x29e5f9855e69654d9484df486af35d27625f1f4ed0daedb42563cd94a7df49191fbee161212633d4b4bcf78fc253b0f38fb5c519665593accafb13b689d86ce41eeb31266bafaa9126a3126ab2fa9d8483ed972a1565f9aea9349ce81c947ba8eaba4673a2e81887a172b48eda2facab653b4cd6540e26bc8b99e66ba4c3ccc32ccba8b9ef3b40ce792a1b451ae678c721230aac24eae9da0673d164b5508fc4eda2761aaab534d05a21e73b0c41a285593a7330cd33d)
(k 8 16 0x424954ac48eaab6a5e30e5627d234ae1b4502ec24693292a72861cad072bb6da2ca447d076191f41caf638ab48d2b46d455fcb4396da868c298f1348d0da2ce425465348a32ac8baccafa2cf41a57da28fa187391ce124a53d65492a26a6a327d5b492ce4612da1646125e4b093a855a1a51b0c2ccab28d862f8e7091a4ca0d7a293944cfa494e384acc9ea32af72a74186ab13a69acc3dcdbaead2af948a6da4618caaa5b45993b09968aeca52d25281e15795568a11743d5da2abc9b9eb543ea1213b2553555514d52544ecf55e0453e93b2509f20d366b94d5152d27612652269ea8ad5639095143653da29146ba129512540cdb6b9369e9957ea90d744d7e638b4a749561a7218659a7ae54651b4b5291d495556da0e535ebb2952c951d56d12a3ace52d55612ad))))
(br 92
(br 172
(k 8 12 0x4927459555314d38b92361cf4c59661e992569ae62aab25133b293a45d339e9334f5552b66a6657522481b144f92ea395b3d0bf34a746b9e69da964aa907bd164aa6a7e968a53554510396c9481a3f5d9e90dc69455544ea9e62955275ad8fcf45f50a529ee42d574eab666507276ccd747be167b254b6d215d5162eb191620a2e95acf99cf4174a53dcd24285d295039e86797e9e98f052953b2513d2ae4a6acb55371)
(br 154
(k 7 15 0x59c85a66286bf53c559871348e0628d334955e73de5572265f94f0ca24c4b252273339d5248d0b1cf3333cc3652164cd652669fcec5fabc6191b038988b30d469d15e49d4f42d7e51ca442e4e59543186a1c0e2644d0b43e773d25224e9eb0cabc953a274c305)
(br 148
(br 212
(k 7 13 0x20a91cfd3b13a9da134b0d74cd4b4ed4a4294752daa46d2f4ed4b84d7484a4659d234160e958f72fe4b45232b6a8b2d25a6a92d5293b3d14b4decaceada39525354929aa4694b09c68f727693d2f4a4950727709ae8af4ed6539e0a2ae9daca73c267b61)
(br 176
(k 7 15 0x286aedf523295471571cf4f51d5d928ab4ad0a4250f42d171f49ba56a1c8daa72855976a1a16d749c3ea873b4254af7156618f7498c34295e73a8c87aca576ae18db2a1e9e50e4eb1923738d74650f9dd2c39565498e5495ce57afcb29ce51d27c694351d6d5f485276a590b25b48e5426ba0eea5274959ca8539cc3050a3d5caf594e78490742d0f9d96b39d4793a473d)
(k 8 17 0xa1a179d4369eb1a977d21a425ce57e14739e655e868d9956d4a7df59d58da59fc947b9864f8d32eace52cec55e125a56fa7ac653e6648ca7e75799f9194347ba7e99a12a521323a5891bdd6752e776530a8690d20f854653bb2cb43dccf799c68d87b9372335cd3465632367bd3e7e19e829de979e6a79af1f55e8e53ca9999655e4abaca8fc369629e91bdc86abeb5a1eadb5b2f52e775d27e9da5a35d231ae6a9f4ad23ea50d754b150d4eebb6d1a6beb2a59e0e96b4a20f6555ce74b68623691a2f4316351e7673cac57a96b79cf4fc292b1cf4f576da27673abbb508d29483956964b4511f48ebaa5a1e7396539e8a576762d6a39aa852946aacaa294b6961a5b3d)))
(br 150
(k 7 15 0x5350910a929848fa16718bb5150b3de2e4ed63555459986a992852fc7d0f72fce331ca9c2a9612214a51465f8a546dee612a64b6527e50d4b8486a95b09aa943b1a5e294d52a6da3bca1ccd0b14af738e8a42545a6de46a83116681a1e615a43dcc33b38d4a51552b695a48d0b43ec68fcf424b650b53e4351f18e5f9ae8fc5d3317e99c254a4f4a30c6bf61a9a9d)
(br 140
(k 7 14 0x51c7d0cf38d33a18b3e64615768e5d4e35a6776523e699767193a495334bc5dc8c9795e5999ed3a7838ccfaea66b4d949fa6687a8f032ba47dce2653eda153755a6773d13a9e842ced3db2abb4d06ba66b3d1c30d2d3bb2905234a54e8d32667bd9c64a3d1217505234618f79999e33d52394c933f33652768a29e61d949d5769b61)
(br 134
(k 7 13 0x99984f7274aba67c950ca1e65755a451eca1854a3e91b5d2ae4955e7388562842a34a330ca54e8b4a972b48d7544ecb4509b928cca16ca9dd54429aa30b5a73a3e04199a568527ca33245db298a4bca34cd3b4d)
(br 166
(k 6 11 0x9dc9c8b9872b18d236d62148d64cccb5a76b68c344ec6a7a5e1538d32464e648d99dc48d9ee859c64e8b2a2e73de6669da562f261266615959b93b09b098b45)
(br 162
(k 8 15 0x1ee69cece718a449748d152619572ea99ced4a6a5755e5aa2759946cf46291a13b3b48eea0f79db1f1755c79993250c339e772b0c25493a69c8e7b9524e958cf274c21ee71a172b48f2b0512b1e669d1ce58b96b394d348c45999233943d619922268bccd2b2564ec8e124260b652e673aae39e4655ce740ca51573dcba612be4a2bc95d5c979ef3b1ee64987231263ba943250a6944f99ea92eb2a739ee3dd4b25629234cd3b28e9d94a46cac3490948ce72fd034697552c953a0e32bd0797a67798291345c41e13234ec20b09b0caeca48c8517e9d103576462470322ea3d7463991c6738ef91aa56906134e665aca53262f2f13b39caf8b90b34e66274b361cac39c622345d314a5b48dc90aa53245d308cf54c967b71)
(br 170
(k 7 14 0xb5a132b13b34e2687ccc899ce81a7682c8c1a646c4e66919ce52d4f2d6859466f22c616563e6191fbba565748d5a52b9ddc412691b14c923505ca889ccefa213a92163dcad99a6fbd27e9be66ca62d9503942851a4d2354e6464b1e7bda447d0bb48c2848775852b548f742b1444d1f999959fa5e56aef79236e325)
(br 174
(k 8 17 0xf74cd47372b4cec89a4eb597565d839d94724b3b40c56c8f5a0f39dc8d09cacf46baca628d727ea18f7a79aec55486ba94a1aaccf324c23156550ed2123b28a562c4c296ca62bdd754bc8d9d91f1ee47cec310f73ce3f6503bd0f1fda6bb47d4a559926aa1448d2f5cd0343d1f18e64a198a4fd9951d432974f8f97b53e5e19ea3a0f1f1a71743d2f50cd59dda46a8a56397e494d54cdc64cd0543d9ea99e91b48cf71ef2f1ef431a6678ad7ba5e46cee1371)
(br 176
(k 8 17 0xe33dc679c67bcfd0b2a68b95728e16919ee3dd0521682c9d77b2cdc35f1e91992294d70c284ae38f2976b10530b271a1aef756cc9d283dc856290533d3b95176d33b14a2949db290a24d5739ccf14a67a74c233cbf27cbb97ea554845e7e5da4f7339cd74df33470e33cd0342d466793b34d03899237bccc5a523425034e9128d0932bd0f4cc87a6f5740c81a6e61a4646a1e99a3cb2937aba06b350e26b68b2c5d0321ea1a0673d1c54dacb29aabac8d05939334950f26693e3499a4b75266929254cf1abaaa6760e793b0c93a6f172aeb5c96d255caf39d3b0c9ab95e4ad0f9d9cf950a1a7747939473264a1eec550cb395d96133d)
(k 7 13 0x28cbf4149d14a82dd451d4399aae9f8a53dc9d4171abac246397e7989351d9e6baa49fa06998a7cfd634cee64ff0f992de8babe52aa6648c929517a19b332677691334992e4cd1e43a4a8b89dac77b53c4ce2697a9fbd4289327e9da9699a1e8ba953a25691ccc99c5c52a8e33d47bac955224685a674f51d6d266739876314a97a2f0fcc88b96f635656648b1f4bc53e7e9dc96d33d))))))))))))
(br 97
(br 108
(k 8 14 0x9f2529eac2a310d21b619caaa2e30da285d8499951487d867a28f6d5f54d516529510d41503a2891ab71328aa69472b5b4be85a3ac7d0d9c96d47d0d9488f9e74b1cd3925e5a2b291c154d22e91a722d9e85594624a7d5fd94aca7a495238491756523a2c157d0dea3afa918b535159b28aa868a397e9cd664aa696b48d47496522262ad666a7526a91a4e35d172fd2331d5621e6b44c8f2fd5e69b0a7455a36c9)
(br 100
(k 6 10 0x27a89abd1b0d6ab24a8da8aa6a7aa31ce779ae4e5255653d8f8835d9254f4bb8591346d1f4f4af23c4995e4f91ea362a945848385926ad)
(br 86
(k 5 9 0x5b5591349d084a152d40d3a4a8e53503fabce571a16a5)
(br 78
(br 40
(k 6 14 0x94a3365494585854b5194a4fa92d1435ec294b32a2a5aa69719ee544a5394b4fb6d125b0ada4ad254a507a2a9a4ad0747caf2156d2554d9c92596a7a497730928a9ea325c64a214c5b2a5b59)
(k 8 18 0xfb3547d2d4f439d03465255997112d0b36d2dac841d19b0d9446507b0d15592e282a8b250e341d1fb2ce4579ce83cd52d3e8d54b6da3d8ef51d1735d1f50d075b42beca27cd76a57d4292a38e0b3956495a0f4517f252cb3d4b61239256a7a667197d8f8c726d3b38eda45c5fc7d1b25d03928e342481a2f254168a1e68dc7ce39688babd3b31cd73bd2d47e522cb295b5592964b9ae6393f2d8c8ef38d0339c9731c9b9e85998ee70c79c9de308e64ba4c318db415293e83a8c92eaf13e39cc7599ae85b0a947382120c7b1fc974e48f4655e26a9e9368ba466ba32d5818e5414af0e347cc79c8e31ece63091f1ed2e81936a509b25ce352a8e25cde6db56e22d))
(k 7 14 0x9eabc610d547c6b90f41db635ca331ddf294983b92e7389325e0e8d8fe939e6af23e2c89b4f53ec7718c71fcd785a9438d1f9ca8a515294e509dc84267aaca7292abc39872a3428ef23eb0a4a82a2e25d2794a3679abc948ef399e68da8d4ac5)))))
(br 86
(br 82
(k 6 16 0x4e496ab2854653d05fa5a6f718c749612791965f93e419666d9c6358bf858fe22ec72fd1213b3ccdb48e6e5598e9aa368cbdd0b6492942daf610d66ba32bb)
(br 132
(k 7 14 0x1791d49d2ec2cd9e39caf5f9476386b39d9227ed951c9d31caf2ece76bd84448cf2ac934e9923aaab3924a55872a0b7d18e6bc9543b082476182e14751234952bb0df672296e52ac92d86bab6ca42eac92ece3999753964e44d0b92877b25472ee5621687a4d6b51e533d0ab194c74948a3a9932d)
(k 8 15 0x15d4a53d274498939ae22c952922f3d6c8f25a55d1ae99a1725465936115d193255552d57955415256b88b8c999cf44e99255c962624e89c5c50cd799cd46155d8ba7b29415191c61acd75d9135f857b64228caa964c96c26926691a7a8b8d72764a82ce44ce7aae90557672928d7968e3067c4d23998458bd9505247552662be2e45d2aaaa0b3d12338e67350cf2aeb335e262a6d75546397e28f574edafbd6661682c942548b4955319b0d64b0aba52d5d0af4de2eaed867a1d472d854f576720d74e52a82d855d94aaa35e5b6d)))
(br 82
(br 184
(br 100
(k 7 14 0x13f1d52b1ce18fb557d478fa66aed940c30d5b6ca5651bbccb5190af8f877a0e8fc251310a55ced595dc944ccc24247d4cecb4504b5774544d3b8b8af12e3faac6aa0e4b956bb99889a0ebb9285d8fed531e3f3d1095851755961478bb2bca386913226919970912f0d28d03a28e75144b9470d0c2a2aac579ce8f928cb39cdb11e4b8fe611e67ac5)
(br 84
(k 8 16 0x8fa068ba0e8c857a868fa069d92873a5e77a1e8ba765a38e8a43d171dea1a0e6da5b0951652bf1ee22e43ca4ab2144a506428c29d5db5c96ab2a293ed50e340c6ba764a494b293a57c7d079ca8a45e5a41ce327cdb35e52c72ca23ce346e5aa2a3220f3323e83c25171f652cb1c623f5d23e6d9c684df48fa4647e138522e51db450e2f619c87799687c24339766bc1d1f1de8fa0f17948db24c2913a6391e81c5c610db188d2209f438c734990e4792e5d11e4b98e339ee8b9e66ba0e819164ac5246839ee9ca528fa7629677d1427dee97a0e77c4c5158b3b2272b8b84fa1e959b6c51ce779b6bb9984fb1c24c6a4b90622b164b3d)
(k 8 16 0xe33dc13e918b68db8d293ea7a4b4f71cb3d4a4e359b1c1069d8f9c638cd72371f92a322864ba96e328cd746e5a3dd65a2850e12929ae8ca0e9310943d1795a4a8c9ae83abc849af1f4b65222e83a0671d151f44e7abf27a3dc9f5986b0ae79b8d5ecb2c2a787bc4e6641cbf31c3df3b2f1971f8489752c4ba74c78b83de470918e81c5c8ba46819cf3322e81cbe8a47d0d45eb20e63ba4c81a8c49b1c278c2399b6516064e473185031aa7471a06738ee6da5e4a28c7f38c71abc9d13c5797e8390f639cc639de43d2c8b917b2a5e5225224d3a63c5c7392f332524e98e4bc967ac5)))
(br 148
(k 8 18 0x434c52a56922e83ce45f96663976728b7a574753d3d46d3f4cd5e41d0d27f3d50ca1e75961ca63cfd391df431df4b1ca87a173db295d6347531cc6a0a41517cece463d1ce5abc2446f1eab8cb2147f21c9f55e13631b76d21642c79a175d3e8c52ed4b998af2a64a2fd4b8bb5c829767b8c515262a375d3e90f46c5dbdc5498eef34acaa7b07848ef3dd074666631cc592cec99a2e395394dc5dc1d3d578639aa72a167b89b2cd435dc24729ef339d90b27)
(br 154
(k 6 10 0x246859774f4f455dae779ce3bd0735ce75d8799565dd95791d53d65ccc5491342d7e1d58e2ed0b648a939daf25)
(br 140
(k 5 11 0xe313330b2b79057ccd1734d767b9c7652745495e448852bd923a93b250bbb29923a93b59)
(br 158
(k 8 17 0xc538d0b1921ed773b18a3bd925f9964ed672b0d35593a9b9ce3dc799ee77d94959e6af24663a6e9fb9ca3d5e8a2aeb350e264dd57ac8af314b31ee69c8d379d89da4689aed0b3ccc793c5c2ccab5962e8582568793ea9394af659de6997717849231764dc5d0b9392357d0b1a70f9d8cb2ec77a1eb34ee27332268b8f336cd331cc92ed5e226a2d7cd6d1d5321682a2f59ab859c4ca390b31ebf09b29097383090b45d523cb14d3195a2956c72268b8f2859e67398ec95a67725)
(k 8 15 0xc2c531c1263ce552328d8a1ef33b2b25590792558abc9ce4e93313ed4a7e7bc8c6397f471a6719ee77cac73b24e5b29234ccc9acc25051456b4a3df61255e9e9586998a63996f78b87bc5d3b56483c8d13999134ac2765598f2383a262ad5f38cbf95c249998e4acf352d4349d8a7bc5ecb39034cec6ba2e931a641517799aeaf39d8a106339b679abc3ca4cd709d3c9466bb9d0b5f8ea51c9da7c85b5c75638bf10e49b145fa748506359c73d2e564367241ce7998ab1a55b9d93ba2a257617e4cd5e51b14c728e3493b184a9b290abb1ae5fc2d9325))))))
(br 78
(br 62
(k 7 14 0xc712b47d5e898afb0b145850949d3e89afc5c57e6387987592a528dd855ecf04fabce5638828e42d4d59e12949e969f36c95051566cb254d57e20a89ae28ca4c99cd5aa20aa6a72933558a7919e4152d6da6a63aa45f90925a466da0a4aa6aab)
(br 87
(k 8 16 0x94ccd0d4d519232b0a1a9ad64628b0d6453394b4b89763145fdc48d348eb2524a94a3223d719ea5a23e7217693276799769f2e2ab1ec67a5a2d0f26c9768d1d6b26ac5c558bb2fcc5b088f153713482d92d1433cc72fc93a72750e7716c9541e462a7cd536cab1493d5c52d3972a27aa2a5aa9bc8eb6d04f5c689b14d71b6c74f8bb38d1b24a8db6d9e5f8519b68db3c549cac72fcbb49877a36c52566db5d0d24a86dc55641497394852ed1a5157147d2d6a8eb09)
(k 8 26 0xa2a3294a5a929269a8ea46accd531cdb17ea928c5848d6caacc52ec5d8a6731842b2bf6b9b6559526a9255d98a51525b88ea2d0419766f36cab6b8c21af71168eb6d0bf26761898b3224a92ae162ce5624c7b1d48d4957629a8539db69682b907593548d46cdb1ce8da466d926bf13e559266ab146a912bb39c242fd3d26a81a5a756c9546b93e27224c6b5db5c975484e52562b5d56116969394b62e2aca92364ad75146bc9d7e2a58e33c24db68dd8435b5c6bb1c950b8b8cdb24d3ebf2363dd1733cef35d7146d8a638eaab1ca42ab2a6a8a4aa7a929aa9689f354932685a1aa67cece744aee12690c219e933548d1134259e755986bb1cf34ad56206ab3552d24c755f86aa4c8d1d5769b)))
(br 70
(k 7 15 0x26d76519ae5988940d5e4f4d9b8961ac85ddc487224d71251b4bb5867a448eb5920849a3e5f89b21d1f5d8bb4ad5f2508fc971a7bce45d9ee85aae57d141364fa568b90ebb256b09caafa2b6495a166ccf6124950d4653d27abf1765789f6c847a6caf42d84d223e99acc790819254567a3e3cabcf70cb3dc75395393cd5ed93eb24ab)
(br 74
(k 8 14 0x1cd26af08a1165d8e6ab27c85348af44cfad922e45939564175b2a6d147d28a79579395148bca5af611a594a72175055551f1d6e24f50d4e5455c5566dc241264fabcf2d51ae3788724c499b6434deaf25a94b5cab3542bd2611556439ae6ac5ccaa6ab8961acccc8211f4359eaf08baad5e4d90ebb2fc9ea529c894a7237abec2c52720de6dd843cd17b0db65296a6ad73490d4d47b18a8716194a6a30aacfa1b6bb2bc871b68fafc9e90a8db1421b9553652ac939629122ed399ea0aab09db1b61948d738e8a96b5612a9)
(br 68
(k 8 14 0x21c2148f5d9569b0b6c348f4e4ea4e48f36847d650aaf15e4d90ea31164e5072be668ba32d708523d5e79087495564d90a22e42aadae6107190ebb18e5da4e4290e39aae124a48b90994aadae3bc8524d0f21d0322cd7519254f5290d992a1a94a726920a9edb48b90392a1b59079b64cf272878f3b9594baa6d149186f56499a4d2346d5646cf767c255ec51090d7ac843907565ae9312548d1b55abe12c52284517662c2426cd755d149f42872a8a92914ca33ce7314e536c629ca6590d6b9ce328e51950d26c24ba21c1758d94a26acaaa48e8b096a843a12c5134629b26799462b545aa9)
(br 84
(br 62
(k 8 19 0xcf3240af4e571b28959e1ed1b2fcba5983d9758e09b23c8a113b097f6512b3d1f64c948c873514e32736126b94cca8a38ec22c2c926a568528b052265b672968e55550d0873cd922bcf34fc954db0b64439ae6d843b264a32ce336ce7829566112b46cba978679b64fa3ce317e519b697ab2ab31ccad142adae2161361929996143499292d949f2127197428c9f958c9928b331ca338d092ed86721c651db69a42517574899b681ab2abc954d82b1436d0e24a83c24f32bcd72dadb0f6b6d859e31cbf35c62a324da4a8295e5d057b14e50d4bb614f891c253b36cd70a3628d792d8557290f738c1aeacc4d0d99a9ecf31c6a59e85c96ca39cf75e4c224a55ef65335)
(br 66
(k 8 21 0x16151487494579bc1931748cf338cdb47906299564593e6298e227611e67193cdb18a64a0a659b72b5786f13c378a6c54386b32d0d256450d68b4d9614ac316c325535194352d6b9a4458af499ae24d8a6d8498fec531cd235d052cccf0c5365ae9328cde1a428b14cf43837a4daa4114d39d568da8a869aa71947514e34351f4e59e65823c8acf3549f13ecb2ca6ba72a6a5a6ab249a10ee34ecbe923b2a77610af3dc9fb0cacbe9aab2959b0d145646d90e8fa5f7d34ce58a2cc9f2564fb2c584ca95aec4395e3ca5e20e9390f7d595b66ab165249d2b32ce745c67a1671867ccd965d8cb95914b2ca45d993ad5367b09)
(br 50
(k 8 16 0x9ea3c613652918e929b6b34344954d4d50d4e45c6f34526849a3c45cdb1bc8b47a6cb31271f9e8ab24c45a6c26e7a9cdc5b2193450b4d53093362c4c1ce6aaecab36cf733d3619f4530a526c98b2714512545eb2a2d86ca055b3325aca8b616c8b0ce58a3247924cc29493946579116a2a2f294b461b6b5c28d26678e347c6bc954d514cfb88679af655645997f61534e52f3452f26ab3b2d30ace893b0ce49a12b48ec2bcd1435cbf3dd71b2a0b25354b2cb435d17415268fce4c21364792e82aac5f8fe5da7c5d966930bf929968fa0ecf17659b542ccbf33eca729ab61949232975d10750d27395b65197f6112347d9db291f676faae8e34a6da4ec93b0ce467956b2a76b0d158a4953b24e2fe4a95d95295367b09)
(br 54
(k 7 12 0x27c9328cd70d686a6c49a524e53d4a58a829ab1713649a666118a9e91e1748f21c5f916c21168a4fc94ce85db0a0a41ce34ac99a3695a4761a28596e26db150519e5f8d72fccfb89145953e5d928619691f674418bf3dca341d3e6bc952b1652e8beadbbd674bf229ab619484a58a92d967b09)
(br 38
(k 7 13 0x6bc943264a6ad844393e9288727c4fc96e3451796aa4a6c835114c93558db0d6427c979292917f6172925649454a5ab0925691855afa719a47198f0913e55d9e8186955d164a2fa2ea77256142d2cabea570951672a6848ecaaec2433e12bca4b459492510392d654d125439ab4524d292ca86a5636c93928bfa289f174d594c26c2c5)
(br 46
(br 132
(k 7 14 0x6d977554ac8dd953b12613ec59dd8438ca320e95ceccbb8871a1b3348cb0caeca73d145f9ce8f8a2e14719b76d1b69da1e95a468bd858b395344d9ae4386daed267398450da5a2b1a4cd5b50d631cb395170a314d747d655164a4e545416da2ecd727c594cb4ef7a276db2bcbfd2b149590e73b94c68dbd2a96d5b0ca52d0db579a96b6764ad264ad29659cf3d)
(k 8 16 0x1c695a773d27a9d9af254b4554d79293d6a9255353d62d84b2a728698a1aa6291e59a7e85c5c91a2695a17339e8499366992a9a4ce6a27c9321c4f99e71926478bf46ccf31cb392abc24ccf38e7ab2a5295a6c92b5ee345092d144593ed54b67a514d74b5b20693244a9e98f25125465924527ad51073cc5d9e7174355e4951732daec5b0d6422e6bb1452585594b49ea534535d5510e22d1746cd2c52288735c9b30896ab2d5252a6ab26bb1555bc93d46d454a60b6d))
(k 7 14 0x6156d0419c695abd3b3488b9a6b243cf42673d49d5946d5ea7d8463a1e95ac2d70cf2acd74ec499b62ac8f6bd84d3252e253eda6ba4f2915667a762bc85a469ba96aca4ec25b52548c55cac52d0567b8ca38cfb2d86722fce348d0733cd509332db61c69332cefa5ace5797f61948931c6af32d594a67b09)))))))
(k 6 11 0x438d25c5570908bd8556d71f44b8eb1325e95a46b094515ea2d864a15f7d584759ca9a15f0915f719e8b0c25252fab2ac3455353d51b24129494d6959168dabd2619292abd2e21c64abd4679))))))))))))))))
(br 48
(br 226
(k 0 0 0x0)
(br 184
(br 168
(br 92
(br 62
(k 6 12 0x42d465fa26648e43cd134cd266994e3cdc662a9433c5990ee35955d53632868d751cd53965258d2f4ee5bad17e719664192d555096993b53d295a90d4652963929729925d)
(br 78
(k 6 12 0x12fbea9a4eecb1925691c3448cb5b2a12429ca86ca4caacb2d10f4bd4b9d97e898a5cbe9e86dd54525e91895a3f7b48e7648d2f4cce3a7891a9f0fa28639af3b2dc3dc7c97c0e266561644e9b3d)
(br 54
(k 6 12 0x5152333b2943412c6422b5b3d4b496b2486a323791e4348ad50b731ccf5397433cba9b13d4652d4350a16e37a4663d95754f4ca465294b5ca4b519435aa99)
(br 66
(k 8 19 0x5f4cea92beabb2912f4fdae3dc31cd3aea968d9926a8bb2fa7a7719535552166b8f759d578f855a3e8c9aef752e6639cd795a46aac34a58aabdd4b4be763dd2f6bcb49790f4ae5a91a526392b31d2386d1499a5e9da9a59557a28c748c99a574d86a3f1309931cbb2468c9ce5ba3e4508ac9ca92f30d4f276a7c65234ac38e768196f130f653a571f528819925bc8d134649dcad2d2571f2e87bced4553daa44e9b3d)
(k 8 19 0x18e3fa4c97226a79ee8b12f4fe9eae946870638fe931e68b18985a4cf5452764590f2d0fe4b90e45ca4a4c2489a76a6a7a91a1a848771ee8b11399a5e29e76251ee2d17e3d16d29e3e89a5634e473d247452927bc24959e687966639ca6b84396671a12a331ce58fca440daf2d0c722c354a1aea34246a86ba8ecabeca494a4689d14a7a2685a8a91cf4466cb2d40c3b8d749a0696b4c48d3b47e32594d594a8a9ea5a81a2c45b9443ce535e32a2a7ac73284652d69a2765514c71a663b149a314c333c62b4c1bd29878c541a16c712d4eda67b91f63b94ba9929e439ee96a525f50f5b55d0a6a0f3b9790e5197e7bc6491a530d21e728f79dcb532b5)))))
(br 100
(k 6 16 0x23482a744f53f25ed725f131766394e8fa7b3b8c92f13389cf6f229f755957d26697a573da4a945254a6a86527a9d8cdb45353b4e9f482ce44ed4b2d25a236934538309)
(br 93
(k 0 0 0x0)
(br 90
(k 5 8 0xb6a72c313a29ce79d9eea525a2329ca5a94b0eda2fcb323c639a73b3dd4a99)
(k 8 20 0x2e686afaaaa7aa2a647d084ce50d4f532428fac52da2cb3b35ce594879214cba2a1a8292f9ea5aa51294152d4368a848aa3e93314f3ca56a9a678538c5b6cac290a4e9073cca505273090f282a2681b0a99d152d1134ee464ee3e95a6696cf50d5286153b5754ab69e54f14a4a93a42cf5092134513291c358a5910da2a3e17f6525545416124142d3e94528a72c253247d2f4a52d18e97d150528a69a771b1c62fd2f414e58fc24a2c354a14f4ea8b2b31c4ed2f2fd47848fa9ec7d054358b490c3276d325c5398691b1d4a469134a867d950d1036b8c79da265953da7a94b2a267199e30daa4adb53a276a7b54a597e81a7e95a7a31ec62ccd339481b1dae314c79d93b216261953d3945910e3c8b53aa512b2949d39586898a56babb6d4cc6435d0d5252d3954a435574b68b79)))))
(br 92
(k 8 15 0x8b9ee529ce71a8e55ce34ec8293a528fb4955612a6cac53d3b9596527e7ba9f2ba6abb192caa7afa10a3ed94a94ece71eebad249d84ccc429ce4ea0a8cc8c40d9e5b926276a79aeb2bdc55c4c649cea3428a2afc49c4c499cea33e8a318a6bbdc999c7131c6bf5287ba1667ced4939c91c0d454e8b7aca73a073f82c944fd0f58dae4fd4752d4384925354aba0e9fa6691d94e72ca7394ac6c169e55d49416da35d4752d33ae8a19ae4ebdd6752e772924a48e6645d2322683a47334a525b286ba570f44d0b4cd1749676256c6c5c8bccd25a488ba0f234a50520b254adce24a9351c4e95255c8e073d)
(br 90
(k 5 8 0x10edb2ac4a4e328cf73ca94cf17d5756d94a72a6aaac3)
(br 84
(k 8 21 0x22673a9e83ccd231969dcac60d57898366cab69ef1738d535f65642565267453bcb5abb1391ce555175b298a4e8d7ca91a2469332c3249325d1b34956368ca5991a4ecee122ca46c251740c9de54fa2066b9749d0872eb168a1eecb24c8b9ee6bced4b255343e8baced4752a9b1904999646a7709929ca595196a90745d09364a18fa479673b5292a1aaa1a8f092bb3bb6ca4928b72ac21f454ee2f2b4a5256b92b13fa2ccd2589929396da1ef1758c4ee2f2322eb1a7691ccd294954b3d)
(br 108
(k 7 13 0x518fa8b9ae5396f455253911729e8a87cf49593348d2b4168a21f1357c9dabe87a7e71cac89a5683ac6afa8a99c8e723bcd73dd071af05948c3a7e69c5d0f58c9fa76b1a1e71cac50cb3a288ba1e5d986b38990f9dc8d299ea944a94a3e8ab1569521e4d9c6a59584a95681cf5054354f42646c5)
(br 74
(k 6 9 0x7d424751a489a126badc6ba12a2b148d16e4a4b751a32d51ae7796e738cb4ed3d24da67289da328d9cf8f30d2ea5)
(br 98
(k 7 13 0x4f47d1366484e5933d435051c62fe8aa4c253a2729d32555534fb2b0ef4e89da2aaa2767b2319235d095153b254643c89dce4cb4f54509d3cc5c9d897a2c36564ec8f13a64d149dcf64631ca327497146c992a32a5)
(k 8 16 0x1254cd194acb32dca735ca2a128ca8c89cf492913193254a72a48c43acea1a1a59cac67a1a44d0364ccc1ceb72fcb32ee56d74968a46482c95392a8a2c1482ca54d4650d494a2a9a86a3292a76c93e8792473d4a6da0e73bd6651b0cc71ae72adc329ca6aa9abf494516568da46869ce9da4aa6b26129d18e6ba1a1870f45d073bce53cc87a4a79a868ba0ed71de83cee521672b48c59c95194a4d74edee17e599d4f3395c61869d38ca73dcd3354cb4347b9de73ace6612344d3ac31aeb7226bf2524ee2e92a26b39e8a2aec8ba0e739de5997653ccc29d332ce568da468cbdc4cd174fe561974522e83cee469292b4953389cf592a5))))))))
(br 192
(br 168
(br 92
(k 8 17 0x10f41ce7073ca61e47b5caaa6a87a5a73a46ef26e99a1aaa8d753e5aa48a3394c74368a53cd79a90935d034ed9c9da66a1a56a78e39194335d3b53d4d96a123bd0f39d2b47d499482ca94799ce9348c9d5561a4352b9a89bcec85a6b4f424bb4b1092e85d324c73e881a16739e74f30d0952963424d72aa6bb4cc74c871a1673d3d6a4d529435192d509212a6b953abf14f4ee5653d3b2ae3e48d5f4ec51a9f338ca1286dd495aaa9da926ba3ea783291e2ea64891f4b50b54c8771cc8747cb72148f528fa593965235ccf53ca7b4cbb2d46bb94c948e32848a586bdc679562aa6b9ca991f4d6a752681872993af2ad558f9374cca3ad61f485648bb3b48e3286a1313)
(br 100
(k 7 14 0x54d234d50b28d33266a4c14275b614719ba8a78faaaa9333a5a3e47d33315ee23ea582cec8597e469664cca75193342d1f4e98ed718e2c8a3414bf328a32fd052065fc8d1b42c9da0a9cc7d3a18e77a0e829b69d3e9194e50542b0c4dc3e967338c8899c82caf28fa7499a9e8faaa3ea266b1320b09)
(k 8 16 0x1090ef5d9ca4a58e25255aecf32dcbf0ef51e5281a3ec76b83944a4aca5498486b8de8f9debb2468da3e8cb1e76a514f29d3336d296b8db9d92a256129d17e5bc4c095529566790f3b8c94f21e8a2dd1f89a1247d139ca9ac518e959195758a166415e48292a5f946a5052cee32c510528cbf2154a9d618bf314c739472a56c3a28c72fc4ee329cb15360d340d7e5ba9482a769cb148fb1c9d0b32dcc72154b0b2669593a63a6a94a1682d15ae16f194e51f2753589894e1494db5552fa8da56aad26129915622894bdca31de87b6d4a6783e88b391268fcd5198981567198f1920b0c948f79da9420899906329ac4d32b5)))
(br 92
(br 154
(k 6 14 0x1c67799f1b0939499e73a770f2925fc2cb2dd42c71b4ed23baa753340c9d90f35d267389d81a8c67a66859c6959a619e5bdd53b132524acef44d4721689d3d2548d3b05)
(k 8 17 0x48ccf3cd0324e6e55cf324d5d39e8e11e22ed328d632cdaea51e69311e91aac35caba5a2635dee4eb3e764ed4f44caea06cf99c942373333eca718a36283e90a6bd95ee51d3b72923ba8cf625951e66ba964a353254e84291944d074e94b272bf3721f230fa59cd74ecad5582d1451e4a84aa6bea660baaeafa52c958a4e97dbaa8a1ce71a1e77a945165692a760b4912ba2a674d0650d647a24639f64a0ba51a246d1f5aa38d072ad2b30cd35a8f72862ccc345d0f9993331d0fa5a4ca58d72ac8f7bcecc1acf495293a10e7b946bb1ee51a0c9ba770f4ad0a39c639ae73a1f4b50c93a1ebf24e85a766bbddca26e19c8f1e9a4e50e75198e729f439e769ba9291a743eb1a72a160b29))
(br 90
(k 6 14 0xef3dd7539421db655a245598e679aa5b85f91e63a1cab2dc81b3cd54490b27072a927745d12799ce7b90a21e479467ba52899da9433cd2728fa267392665b9ef3513a34c951944c4cc3)
(br 97
(k 6 11 0x82a2ea3a129510b28e56415755160ea544c84a1a4260e8c9de5251910d48cbf42e6a8cdd485c153a4150ac9)
(br 137
(k 7 16 0x2cca315651a2492a9a9a9aa2128726d12394d721d091a4d946892c6d09368413542d26d4d424ca19e63c9535534653eaa444a9a82a12851194d5522ab394d5b2950c940c9536d766b9352559e519a62ed8e28d095fa4a35c9ab3d091f4c72fd2554882a9f3946525535355b9669d)
(br 100
(k 7 15 0x52cdb28c9d14e5b89aa1d52434d92a51a3150b4cd4b4649aa76a3a67754e8a74cd462a4b37bc9c8c93a8513b0509d4652327699d1c86c5d0b1272eef26c94705a289da4ea7bdca4a770b365339a907435179ca9441c51a0f2b9aa724ae0a4ec40e8e9dd16324162ed716548e7309)
(br 108
(k 7 15 0x254e53dc2e8da928d2468b7234f73eb5c9b26ea1a568388bb5c639ef27928b3afabac96922ee8a3dd0743e7246d0f2566a1aeb72ac6ba1ebb8294317505255491772584a9428a84a0a6f55a8e28e11ef728c9721e761e65dac695cee0a8bc954325692ce492d154a28e82a2e6bc955524f39514855356ec5)
(br 84
(k 8 16 0x9ab3d2324cdb2ac3168a209031dca291ee72ccba18adb10ecf3485d3e8bf2ccef39d1a21c7d43d8e6a96f272ca94a1a2566a32a3236a4a634e546821d8a5d1b49d23486a547b93b3534ada22d75395352768a16e5d11672a34fad71ee4e9ca93877aec8f2ccc79d8c551c629765996f3338ce52670d2768a45d3b38d0731a6293aa2c367221e8daecc72fe6a18f3b276b190b45dae5fb2c21c895d88f65a4e4aa5276a1a8e614ef596729b9ca24ccb4ee5662aaa29463a469321691b2c679666598f3b929654369b09)
(k 8 15 0x5141b6a728635a1af739c24d2b50db6ef21e859758bb5d761768790745dae3dd1743dcb2913b8cd149390ea7cd493a9e8bce45dc958e1095d9ac7d28c8f34c69946d75b89aa729394984aecd71c679b94d3212939ce799aea35fa94294e584a16a6a922fe6a2fe1a81a32154a550ce5354d743519ba8b721b094aa7426d76212929bc92b6d5624a9cc254513a51b5d6e4250d6248c93b451ce8b9a69dc94beacb3952a9ac5)))))))))
(br 168
(br 92
(br 78
(k 8 15 0x29e6ba76a52d5652569190b38d038fa369dcd4b696a10a1d0b532c691f2fdcb292764b58d5f52fa7c6421cf35298a4c8969e6a5c6c34a4a52729c691c2435d3b4bd03103d7c7e6a8690a84c4c839ae4cd4f4ee561af731ae95ced03898873943975e5dc4d774ad3b8f8873243153364a9491df495a67651934d8c81c9661b751e699a0611299c3e564acbb30d332673b5cd0389829ea5ca8a5ba9cad714a629ca5b99299cbc4bd4a49c0e3e5b51f53dad5a58d8c853e1e53e3e8ca9545968a597f0f1861691ebb2272b3cc314e752eb49d9e699b2452b9646277232c695a771f27697a068fc4e6a44d1f4669b3d)
(br 62
(k 8 17 0xb531ca718ef70f335ce5949130f772d94c50ce879cb85216322168a81881b943df0ac4d965aa51265598e2d444f3ab0af2e55282b350b2639ca5a90621c974b5032254a2d33c3dccfb2a5a9aa12c912f4ecd5534b2abb8d8c949868f7918a31c65198655ad4c72165229e9da95652d65a2966a47d2b58497a77192148f97e7bcb529425ca226c72ad192152d42593ad21e8ca528698e81a268489dcd52d426aa34cf312eb717ec3728c7425925d)
(br 66
(k 8 17 0xd72573b23e91a1f4f14b6552f6b88fa1f4b4be767b8be9772f25e69bde9f19085a4673a3f4b3de762334b1ca8cbdcc2a172fa7ca46b86ba1e9626496d55ee4ec9db5d46a6c34b294aa4a9a0ba52d25caaa9930921a6b8f338d1b48cbb7b98e8c92d4ad1931ece9492997d142065dcbd2b3244ccccc33cd4f878819de83d1450e1e71a0e77cec2ed3e4615679aeed73127bb2a63adeb5ad33b2469db2b4f8f864abb850c95ae778d5a63225f0f47e122d73b4269b3d2caab83be473b25e99d5caa9caa6c7d039e8be9753d18e5db2ac90bb8d8c99e594ab33d4d47e1b13)
(br 54
(k 6 11 0x5198e6499e425455b9152d19284b54e510e4d9465b97435e6a84a1a1e9654f445a5b3511940d2db28f4ca35ce71cec744cf77290d21286d55aa99)
(br 76
(k 8 17 0x18531a414254d16e91cf50d12b9e8878965296a1a31ce740cd312b3df733d0bf519036990f35d8e252c86b9c6739ac699ce63a1c8fc4c16d571bd8e73bddca34c899eee5168ab38cb739ce530cbf04689859dacc395a8c35c3b23cbf1fd2681b4c7aa512e1d97e1dd4622891bdc91cf51328cbf4b51f40d1642d1b4b4818ef618f76b98aa30a543e529aa269ea065965ad32c93d638438d6899ee971136ba0e919e65b9c67ba2c47e267b9cec7729945951343da662a6a4d081b154669a6a28a62a175563884a269db4cf72528f9cec77297443d47b6b0a3cd5d0f4e53de32aa93b9a8a33dd2b869ce20d0f554593dce596838cabb98c79da3f3546626b5)
(k 8 15 0x1ec79a4c7996e53a2c872668fb243dd1622cc764c64799564b8930c5490ce2496f1f40d164d8fe48d2b5250f3d256a49b939d1f9ec244590e2d5332ccb44588b2cca424d472dc8a64a9e324971caa2914d532864a46ab2dc9b40ce76284508ac90f484a8c25681b5d0b424e351a2c11576e507b23d2681b4c1bc877299273a06c7528bb40c8f0a53243bb5576a733c9b24cb725c296128199253b1c7394e63a12a32e852a6a51cec9aaae8cc4d6a89))))))
(br 90
(k 7 14 0xdb2ace726463a5e8c88c9de639f5434e49ca3c73a6a7bc7c31ca339db67bc3512232c71eed34ca9442f2a4a55521f2db6a721667996f2938d1f1fc5b98e9dc2d4a256aec65234e52d4a41dd7e5991ea54cb0c99aba1f495ca8875289daca42a95128696529ab2a244bd1f43512a59c8b098e44cec44d951f9a9392765f927192f2698858ca1a9ca953313)
(br 76
(br 132
(k 7 13 0x8527a42afad6b14e71866399e8697e2153b3dd654f53962849a76b29ce42d153d43539529646393a4d8a334c3d14e729568db1d4a428a524d555b852cec9ec7c8562a2417ec342ce38f975515855563615f87a36c51865fa765749)
(k 8 16 0x39c5fa7477b4ce52529cb1c28ce525cc78f90f47d2d2aea3ac7334bcf78c90b4ce5624d1f2ae57533a4a736394873a8d0b2149731e1ad717e428d35b98a638c50e63d8f242a74a39c69cb1c20b9435cb7699ce3ba55874f14f9ea529c94f3965a25694a5e9c9dc698fe47d196390542d8659a4c25cf734d4b2d6bdb4174932ad864d894a468fa3629ce38cb1c638594e88f699464ab0c8fa4686a3627632c552cec8ca724496e47d79629262748ca7244b1c8dacaab8972763e81afc8fa06c520685b4c8f9a68cadc59a0a4da7244a1a8552c4c2f28d9c673a06a35f90a45842a06a3628d73ddaa3ccd733ce7618a51cc96a92c318a08a18a957e1cc8321586594e830cb30f0b34725281b5d556384a5134e8fec33dc529cec733c4ea7a97b15cb45))
(br 100
(k 8 19 0x112a4a321966ac7cb346c9e9468fc652db58bb31cb3a791f46eba1ef1f99a941e677c7d2b4bd394652d5290b4651f4edb43dccf559667d2168d966998ef31c978bb24d6b87a3685a06a72469aa7a97a1682d3c4adce979de829ee55ccd4b4511942d565f91a598ab4e895a8b3329d4647d8ed71de8797e65a068f8bf13652aecab9968fadc9cace9e1de7b9af450b74e9f46d9de5da9667131194b455b68a7ccd234ac5d98eb694e8fa0acacec174d52accb8fa564eccb1fce791cf495a368f91f2ee2735226a4ce52d52848d1b499ce9692b4b6069d18a969e68a11f9a9058ca7296a748fa72c73e84193d62d144e9f4b31053e93d2c976a542b0c28cbf39ccb2ee3691a5e4ee562948fa8a47e5f794ad619e85955d528db4e9ceb691aaac8e7309)
(br 68
(k 8 18 0xaaaeabcb3a42c241a665a1e8fa9c4367648d2f47e1289bdc4a9b68290b6a93332a2644e1a55b5c43d966bb9c86a5a6ba26bca3eef5d89ea8a6ba26bb13d44cd765a5ad35b9133cc7f40cd74b44354e47ce74bd3d84a266baec34ccb39e1279a8d7e42cab44d3b2268b514afa529dd3c4bd034f4db9d92f42cdb40daea714591a1a2ad134ee3e8d93951ce52ee530963a94a28bf31d4a156d726c47d6e63a95161764bcdb63a94bf5394506750d296b9aa69a966611f6ba26b714a28afcfa2eca72ac95276d517e73a94268672ecab35c953b9ceb716e5394a8584a746ba9e5b8abb6a8a438bb33c8fa46ab32c9b256458a331d2355c9d3b93665adc28a1612424559ca513e83b9ce871454656e799ca9d9f4ba35cbb31c84909aba76639ae772269d9ae63c7c48c87518d75d91f46cab63b2c6b98f031339db9d4ac5)
(br 78
(k 8 17 0x25a41b0cb335431ce73ccc52dd2d2fd4e24c2ca152d464c5618c32dc7731666a526a82a928c824e6a1653935c67949e696b0c799af052c2c513338c87c2a0b1952919314a230c94a06d7415196a9f440ccf9aa7a999ae62a1a35d2b3150da485265282a3291a7ac3187331664990a6394621586628c599a948d2cd14a299e9c98a82aca9e90a8699d2150d4f54a468ea6353d13791a27390936da7677cac9491a73a0ad71d6c247cdb43497a8e3ac6ca2aca3a9669dcae9309)
(k 7 15 0xd73dcd3424226799aeb71fd0324da632c9b39d2e2066bb4ca35f90b34cb338d864a51f129499ee42cc34bd0353c3c43d4e425665f9d4415374f51343509e08e3b0a933921e83a868590b21cbf8fa2697b5c878f71fd136bc658ea514e3a9ce5b861c7c6bceccb40c65a5e81b4ce723e81a3689a8a6b8a78cb1c818b730d9635c6f30cee738cb39d0e975285198e51174a7212869d50ac5)))))))
(br 92
(br 129
(k 7 15 0xcf38d474cc5390e8b85d5968e5fa464e8a3c9cab24d0b38d3728f2b48e0b4555438d374cd0b499562147d19e5f8cf82a759291c944e8e3ba8cf38d7e4ccbf38c4eb3cab898519f46798691a4a47a760b3515663847b0cd52ad0a54891b0c91a4d3b3d)
(br 66
(k 8 19 0x25765294e54145965638e464e8a3c9d230d71fd76a39ce71cac95d560b4514fbe977b2a768291305d64956f71870538c9da285d4151338cf7a6c6418e82a5ca722693a8a73a8c9d5b9266b9769d85993a53a0c4eaecd7678cf114d72ed23558bb4ac899469fa664ed19415eed7528b724d3b2ad13728e764c94699ce2d69db5cb31af0b1a66bc5c34e2e5ed870f39e5619284a8a9d9ef17277130d32de2f0f998594c98bad651a8e9db5c8b90e559aaef25699b9c9d9cef7216e393885a2ed72268ba7641b4c6b906c706f1fd4a47aece339c2cd134ecbae51cec99285daaa69d947b9c669cece791cf4559463bd0723d4f50d76354cf39cc3a38f74ed054f61e34cc338cef39e5622ea1b4ce33ddcb29)
(br 115
(k 7 17 0xa72acb705392e4d90e499dd767291ea50e352b1c7ba6a99acc2cd767b93335ca744a8c5194ab514a3296a62aa4449065f8ee358936b90514e6b12679b5cf63dcbf24cd75b85fa46c326d1e24d193dd662249321c8f20cb335d469d12e639524253a46d0f4ce6a31e0a35d467d)
(br 164
(k 8 25 0x7731452821cf35da364797e7198ea50d75191eb714aab33c9734ca73b851b5c8f1ae5d286654989a890e30d719d124b92645aec82b4d4a692cc52ad42e8ca9a93531c65649ca6d1ae71a1652a129a90f26685c9d2920e7bc94619667b9a7179e93d19e7bc9519ba88b906c32dc9aa3692b2461a9e84b960a9d1924a509529094a44994a64c975a2d43b9ee49986a32e879cdc7998662a8f2b156649e667c9433f0aceb4aaeca60a49d0f4ce6a7d)
(br 73
(k 8 17 0x42492a6a1ee92aa4b2a8ce5449744d55549512b508e34cd611451324e531dae651c6828a91c6799a7234ce7a3266a8c92b29d473cd33949ca2fce543cd610b3965299c3d1325319267170ce2e8f651c95ae31d471fd333cca928cb53951ea510e94a365a94e639eeb319e6997e518bb1069dbccef33c27a1691a967297ec34cca327691b4d1e5d53320cd33591753d1923272a2f291ee679e68ba7651c95374d495a7a94ccdae1acf759a744ad232768a34d574ed0526e9fd949d9292ba686b98e5720d0f41e5229e9dc15139a90738cf35193528c51976667d)
(k 8 17 0xa71f4c716e5599ea914e35ce33dd161aebb4398e47a94b51e6699666195667a5c3391e3bce35b8f3649352cd3367a747b8fa719a6919465985dbdcf31e699a1653a2ed722eb33bce31eed318a639a625dae3e8d3479a54a08d9ed7643bbd0b22692bcc20e77a954f5dbdca31f47b98e51b5cb36488b23c5188f1acd29d20a51a96899c67d6188bb5c47bdc7bb8c5496aef5584d92e6b966559925393b255349f916ba9924ec647b93b294d59f3b))))))
(br 90
(k 8 15 0x39d191192a4c740d0edb112ab0629768b9e74939d6e31d353bd560f3448c79d9a4394796d9de7b9dc6797695b9c8513567a8f0343c9c83a1e77a66156778ee894ce9242a2e799ee3dd337385da668792edb10f4b28c8f1b679a1ea59464b91f2921eada1a8ba4af79da944e8fa2ecb34ed3352844d1c9db8ccf4ce72276a58c89da7eb1a56a393b19a69834ad651a64b8d36399f3b32a34c0e6b131c6628a59ca9a33e6a4ace341e52c3)
(br 97
(br 78
(k 8 18 0x5154d276a6cf46793d20e0e71c9c83cccf324ea7c2c31cb33bcbf5293349cf35bc5c83885958b734883d95053e93bb683ea7a229a4930fa852ccef3cd4b292729ea9b131134ae1220b073ce531b10738d333be7289a8a58d274ece79ec8c48c7d4f5ce498ea16693528673cc7534cd452adaa6a8b1912ba292b3ea324d52336d4e247451f567030794168a4169248d1345d0d9c881aee6a1ae81c4c525234351b52a9adb29c4794ea39994548d0727649a473540e16276a497e73c9cf342c95ccc499ce4296d9cc5d1324e89cd44997e73c8e7ac9)
(k 8 13 0x679de8ca8c9e94643d1721a82c6d234a8e3414fa1dea30ef519665ba54f2c50b33bc97948c725d4e31cd328c8da14cb8589397ee5718cb3bcd339d8a10b82929a59472b10559c8f94a7217705a2aeb0721e7987343d2931cb323e2e91cf448e0a23cb343cc748e7a4fd0f23cb39c90f4fe6b136ca94559468da327786394665c2c63a66a731418f1748e7a31d1b89a0ed912e45926bb2720d67a77a325da154ac9))
(br 137
(br 78
(k 7 15 0x324478a36b9a6b71ae6993652992bb2cc23c8b28c975f84cd927d23c99a4a9a92ad75b9334ad175d96635484994e549535254b3166a554a4c9ca3217e8691e9caed452ce4a0b76bc952b2cd379e94799d5c49535354db638f64cd56718c92ac956794669886c943b9373319f0914344a1a4ba9499a4ad75d87959cec224c926d765f9335596703)
(br 74
(k 6 12 0xd723c859269aa066cafc52a0651a1a4ec9332d034d5524286ba95b2bb0bf54a064289aa94bf6cacc435394d552cf0874647d548cb52a6ab7)
(br 82
(k 8 16 0xf712643a2ed726692a2e2bef71af1741d963faacef36ce31b64d4ef559c6c70c68398e77b4c6c8871df6727aa7a6b794cc931de99d0c43c34d74493348d5f43d4f658ef34d36bb2be498fe5da1e1a74f43c7f7b91749d1e2467f1ee69a768f53d0f63849e7a9a91e99b648577acc34cef465354f4ce598a7a7ed341cdb38e72478d98790f798559de8792747b65ae1de879acd729ecb26d76b70972ed2642cbb41d968b9a6bf)
(k 8 21 0x12b2dcb328c4283290a95adabb4d9174948522f6d1f55651a2432d0f4ed0331d1a31d2623cbf2ccf695aae2066ca34b724c8bcad576b8abb5d3b6a820a349598eaba24ba3688312665174419265fa34928ba3291a67b5e12224bf2cc6d2348bc0cd94385d194c94d8ca96532f5b2511e63cd4d51454254d4d51e5f93531d365d08f6a9b28d348e3354b34354d1ee67994d9396da4ed0355d656548d139495195b59e42db655b94b28d9469954d087946cf51d2b31e065bcd4faa9))))
(br 82
(br 108
(k 8 16 0x14b28d754ac952570526e7ba463be561772b49d2382d14a3a8a216c92dc43aec659a6f34ac0fe2e83b5e9620f4549d3b35d461e695b1442e8a5491e93adcb331c2ce16d77b92b324f327e95b5d272ee0b251c6799665153b4262ea18a2a766bc5e5651509495634ee6617717424c738d079392b51cf349e1e0c72ed3f8ba0b4543d2791cf422e87946d759a0e41d473bc8baae77a1e85a0e99946d75ba4e43d0721693a0ed76390735c93c3cc7966ef53d772914b58c9e966f3514f74ee2e14f6bc5ca33dce74fe569985dc5cc7939c65151749e0e4ecd34fe464ed2787ce431d3f859de13394a86d749e1e49e3735)
(br 84
(k 8 16 0xef45d0f3ccf71e6d71b6599e6719761debb38cb329e599c6c73b862b5ce31c6c71163d98e46aecd33b10f394bb23c95949174ae7a92883ca447cf463c967624b3b4e69e8c85f96e8398f0b2ec63b8e8a4350f2ec92c2c5dc5daecb10b45dae3dc8759887b5d1b25c6ba3d9671887a2ed73bd764a5234954f24a879ded745d8e9314728c93274e386899cae7256d474cca324c9d38e32123a29ee93a77174267a4ce6ae7)
(br 100
(k 7 16 0xdb35c971ae478feab055a568bd249339d3a3fafce527a49d3b4261646dee73b1c93a0e3bd073dcee45d3349d0773a1239c6f23453a5c870de5b0ce8b90e771de9b9d85f9370d4cd26bb09ba4d4f7b9ce43d33424db42c93bbd1b3dd7642dcab31e64cc7f43cb36b9ee5f8d7499cea3095a368cbdd2e91a4a3dd3d42d234950735ce72fd4643d632fc92c254f5db2c7b9de59893a9e8926c352cd7685)
(br 68
(k 8 18 0x2926b9dec539c33a1e939ce799aebf1ae73adc559c645ca73bd4f3dc7194e83c24ee43c6f45cef9d9434cd3d4ec8da6691a2f097390f45cef4cce749873a1ec521e6b6590745d0f19649a2c8ca4e51bddaebb0ab1bcef156d75da142ed196a90f3dd0b435173cd196b93d4ec779c74922ed716e559aee74658a067ab9dce75fa74659264288791ecb24c5da1612117465aebb1f48f31676d322e26b1b1ee73a7b2342c779ce43a172724f175d88baee725150b4dd354e53d45d194a485a2f2787883a8685ca485c9c4dd279eaea5fc5daec712743d3d45cab639432328bb5c6b5d873c24d749d7ee5)
(k 7 14 0x1ae439aa8521aa38ce3dd3d24d0b45dca879ae42d1739d66c70ea87a9e45d0b6b887b4cc728cf759b2c7190b38d8e659e66989d28daeb70db38e7292a7aa49ce7284ebcc8757ce545e8a39e4e43d3d42d1739daebf0e36392a3d94e598c72fc952dc9d348871ae9da8c33aae6bb1cee36c6f38d174b82368cc3cd74590ec725495a726ba1e9725691a1e6ba8d9621ec73cc9d35dcec5)))))
(br 84
(br 132
(k 7 13 0xab2cce348c8ba9a1935721765928cf38dca33d4d328bb5952b6a92a91a4c778bb35446d0f34b15b63bcbb24dc6598db63899a4e949574b28cf729eafa1ea6b6d9f3b13d9988ba974512a3295671cf6561265ba7a95949454ad298d90727b0b4a47d217651933b9289526c7d91b2c1928da47653293d729294f52ae7)
(k 8 16 0x4a5a94d433e7681c949da0633ce328dce6c9472dcd9314b392d142fe2e6da0e2865953b99a7e81c5e7a4ad278689993a8b90f3b11a7297e9f93b478c93d3149d3664a21e4ecae6a41c8b93b5954740e4f3d434368bb2e93a46c94869ee4e956798bf95a4b3513a658b74a8154951b29464d2d7081b5d234ec9d928c59ea9a0f3250f73d1b64d1232ec9392a7a6d9b42ec9333e4a9d4a72a31cc99a8932ad2a33c9336cc93943493d228ca649179c9cb650696489da2f194e59e499749d9268c9cb4d15664cd4229b22ec968a9b28a6a94d3de32ae8a29aab2c9e7249e7a3565227b17434a3c6421a79a2e9534ca5af6d19255839d7e7bc9c679b27b956c924a6ca72c531cb74388b9ee83a1b3913a4b90e5b95646c944e96ea29ef1932a4aada63ca481cd5ae7d))
(br 74
(k 6 13 0x13a918ca849a6274cb6badc7521293051add3b1d612d523410eb728d8a6a8bb28d0316e9d1465bb15ae2ac659055351b34e92b739c9323612890849bd23558fad9)
(br 78
(k 8 22 0x1e6a690ec51d48535442d179ea1a94a6a92b5c2076b2de4eb189b35e4a91a1a948d79aa9b9517e5b8d324c972edae82d3c192878193da49ce29cb73c82ae16a3cad0d465174cd2521b356bd1410ebb42cf7649ae26db635daa7199e6998e31cf2498d721c9351864b5c64a6d573b1aeb310e21cb76b8a342d3b4ccf71335594681a72d764966551928c881b25290a740d27649c7458284d9ae719a6b728c933c8c91e4939d9667d25649a468c9ad436720f25b9671724d239ea536d0cf4f5664397e1a58a1dc34a149310e8b9364990ae539c51db624e16d75b89dcace741d371cf234345186bcacef82d1482c942acb755d0a49a2e1ee8baecab42cc79d9cf3d21aa2a369bd359219ebb29c8d354ab2772312753d494cce541d174351b4957663a46e706926d7685069a486935d0a73add1309)
(k 8 19 0xa32dca2ada5b82d1548b2dcca42a6c6390a8bb5c137091dce74644da14d75b89b22cd70b736d2322c244388285558871235596f091ae84a1546156bb1746da14225366bb1cd33494ec506ba4684aaca329d8ad512350d4d4e55628d196494e750a35356e1464badc72aad122ad09649f40ef0935d6e538849aeb73250a498519a649addaa79127a2843957273e8ab33cef35612b316e2cc7396e429b327a28b7348fa1354ad3d3668aa36b8268d295926bb42c42d2b43d17555455dcf48510a85a8c2dd0b35e8a9eb66128d)))))))))))))
(br 92
(br 70
(k 6 10 0x73575091ee918fed51ab030d71ecad24d1615612bb0992b66a84a528cb1c9a8923e926d327a94a062644539d092cb1a9d)
(br 78
(k 8 22 0x97a368ca4c649866bc7c42dae5f9234ad334f5596199e38ccf256aca329199e859c6c322c5f91661c6c6bb4d33499079d9cc3e97e3953235cf39996f48e1217e735aabc8d8e34cc9b46d2b39b9c5a9165bd4697a7b2d1454ee5284a368c93542d3b39c84abc8b26b1b1ae4ee273334ce659d5996e0471a6a6b92b48c87a8e67a37292933d2caa3a6e99c652f499291de839c6c51476b9c689b94b58f90d4f5357388da1b352d65b4b0a32fcd71ed264189493e96b0cb54250e24d1610e8693e5f8d66f4248b2d51230c4b5868722cdabb29e97833c7d32964e54c889a1e79a16d733ce339e6625765186a7b15454dc898af39ccfb2cce3211256e543953267a6673cd67a29e67ab3654bd354f65b03)
(br 62
(k 7 14 0x992ac799a6718932246a8ba9923cbf39abc2cc9930ce6c71331c6779af0920ec339a8c518932bd3e17e9f30ca339956b515634d268b094b5cef38d354b5466790d4d58e1ca86a4da622679a7ca31e6ab5ad2c11f728cb658c96a868b2a32a4eb65244d0f41cd39ad742fd5e6998e518439aa5fabc43a8cc78c92f28e5b03)
(k 8 19 0x72924212c55d9a6518f5033544d9464516e678932e9aa5522c4d1aa67955395562aca31ead4638b22694714b1cd5d49ad6bea8f291130d48d1309b354b56a1263f93b3dd03518f4699ee7395e63b949587394a2613e6a13e5ab52ea641169f2acb57293635c9f2dce73dcc72064fa2c7388722d132249e38ccf3cd13224e6b5116494c9944d52d5a84c98ee51ae6498e5b9544594638cbb31c8b28e6a9684f55ad51209439a26b532ab44fa6638cbb459654f52961822c4d40eca9a994d51fc0e6772bd0339cfe52d03719eee54c98a6d))))
(br 100
(k 8 19 0x969553a6a9666395642b5c4497642abc89a6d5915a154af4e88b21536465074bd0b47cd51b685a74c76bd3c9d89d1e48b8989b90a36d0f4653a6aa2c796b889cdcab26d3b54c628f23a90ad7acccc9cab2b6d74564aa64d6f42c428ea9ec65394b56d25aca9553a4f50b4b539232550b55ac31364e89b2bcc535cb3a78f70551151214c8f4eabc5da069b2263ca1687a0659b5e664f440c47a14bf8ca7a96a747961d142dd5d0e626e3636d8e0f4db3948547abd1225ac32726ca3f131ae819e64e52d61abcdb15e61a72bf4e8db0895793b335744b4e54ea16c3559667d23691ac29ea3e5152f2723ec7d2313bb08b32b46d3b09)
(br 76
(br 132
(k 7 18 0x890af43d2b2d4e535722394f741512314af28eb535495414579b6e5b79050c5275052c9cb91534a6a1a82a250a16a72a24d912bb2e44c2afab8c3696aeca47297e614bee456a15695ad6ca8288fe45ab395544e85b95e82a1e7316e57a1513450c32fe3e43d1fb792b36e96ae8bf9ccf44ed2f51c9ec2e3e354c32fc9b97ea2c3c6197f0b51e564dd2f10a5ab1b474ae3749)
(k 8 17 0x4b43d1656188b31ca36ba264487a2bc7f0f4ba4154d4a50ad90b335c8942b5442c646b89da143d8cb146793b8f9aa23f134ec653549b9aa5ab516a0b536483394f505466262d4d5194a3314d912d434c55a87a729b28c9058614d9c9eeaead4d9174d513a36a5a2bb294e5135a9aa2d578d51e489194c56bdb44350331dae1e50561a265f9294151b579132fd0336539181b2979a6a146b8f289e549da9e3c9134eccb3535aa4a52ca9b69ab94839125f8e52fe329c9335e66a4d72aa6c153a4a8d719eaf1b691b0daa1466ca0e72b0cd71ae7b9338998e9d9856059582a9aaec658a7d0afbc92b6183649343e26b735426ad939daeb31aec707d4153a6aa1eaf20a9eb0ce61815bc4c6298ed71196baac35ce751a7a6796655b0c4eabd0a2fc31d66c3186ab2be0745))
(br 108
(k 7 16 0x186a331ce72126ba7a9f136479e4ab26628c8f26c95a36ab27d23848fa8916d1d6921865fd148b29ab696541672a294586a5a7d27a87a269ca6aaf2c8aaac81f4b2adb3989adcab2bd1247d2f4a5234ad1b43cc892f44d3d4acb2449576f2569196e3c9124acbf9e9574b0d739d6e7185926d864f58a55a16129d0af2acc7849162aa34b691aac9334a5ae1568b27a9b9573389936ad)
(br 86
(k 7 10 0x44cd7464c321696a3eb50cf38d86ae93944d6b6d274b2a0a44d0747d379a8c39ea5a2549d8cd642091e4e8aa4ed6aac84122c2accc1ce6ab589823f3589ad50e1464793a5598e8b1374b48f27519acccdae89)
(br 90
(k 8 19 0x36d0b354ab27c979ce8fa464a495d269643c77cac9f39897d24955350a4bcef4acb0c8c43a466592b1f9c85ba466d9de731ce6d9a68d9de871763dcef959caab1565b89a6d9ce9d2546d9de4996e559ce9b44c242249d4e61e2155d4d6363228792b3954744ca4919b638e5677a3f3984ab2af1334ad125647d5347993f65156869769999e8faaa33d33b2a267232a7d56420ce457879aac956590d554c79d867e0559b2839ab64ab3cf72dcc72ae3e15576899ac4c9592a23ea1a8ea692b094ed4f1f56d575493ce52898cf53c4a9e71f44c7d9c9959692d42eb2c3)
(br 97
(k 6 14 0xaf34c2563d91ea326d0a26cd7255a6c531c8ca5a5252d46561a28732154b27691ab2a6adaa2c65054b4fa3550516945257492573d849091f4951d4d5416729d)
(k 8 18 0x1366b95645c24851034e475579ae2ccaf849e4a288f4e45a19e9cadc57afcfa05acf514679f46aa0acaab2464e7a2ade6646caf04da14954a5056b9aab71aabf272c78485b9f4272d72a8b73e9368b0d733c8a6a8aa15747cef36d0a28cab1acdb6b95eb73eccc33cef48cc72dc4aaae3e13ebb2acb731dce23e87b9491a37052555e11342c9b4adaeb7156478de4faed0b0944a755d13a2bc9b275120deaf10a4ea06a59e666112411556dae84aa14c70e6a590a9d08726d3b51832c93439544926d76091ab2452aa8cd326cb7398f21cc791e8ab05e9ba7aabadd0a5747313ebb0ab3bd1b34e6e855791f2dc5dabcdb2153a89848b2a9eaec654d10a4bc872fd5f2909f40d5f0529e84a7424c8f57842907095196652d4f29642c25034e9e4a6a9681a54fac5)))))))))))

set_option maxHeartbeats 4000000 in
theorem result : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H3 := by
  intro c hr hb h110 h127 h112 h125 hneg h
  obtain ⟨F, hF, hc⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · have closed : ClosedState 0 238 (0x1000200c000000000000000000000000000, 0x1e1210000000000000000000000000000) := (br 137 part1L part1R)
    refine use ([(110, true), (127, false), (112, false), (125, false), (126, false)] ++ [(111, true), (120, false), (117, false), (121, true), (128, false), (136, true)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · have h111 : c 111 = true := hc (111, true) (by decide)
      rw [h111] at hneg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [h110, h127, h112, h125, hneg]
    · exact hc q hq
  · have closed : ClosedState 0 238 (0x801000c000000000000000000000000000, 0x1e7210400000000000000000000000000) := part2
    refine use ([(110, true), (127, false), (112, false), (125, false), (126, false)] ++ [(111, true), (120, false), (117, false), (121, false), (122, false), (128, false), (124, true), (106, false), (135, true)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · have h111 : c 111 = true := hc (111, true) (by decide)
      rw [h111] at hneg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [h110, h127, h112, h125, hneg]
    · exact hc q hq
  · have closed : ClosedState 0 238 (0x50004000000000000000000000000000, 0x101010100a1118140010100000000000000000000) := (br 72 part3L part3R)
    refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, false), (144, false), (88, false), (80, false), (160, false)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · have h111 : c 111 = false := hc (111, false) (by decide)
      rw [h111] at hneg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [h110, h127, h112, h125, hneg]
    · exact hc q hq

end OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H3 := OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3.result
