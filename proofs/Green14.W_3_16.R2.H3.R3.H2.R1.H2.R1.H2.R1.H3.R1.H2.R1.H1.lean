import OMAReductions.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_16.R2.H3.R3.H2.R1.H2.R1.H2.R1.H3.R1.H3.R1.H1.lean
-- Credit: @wholien, @jmillertasirio, @bigdegenenergy, Michael Siebert

/-
Branching certificate for `Green14.W_3_16.R2.H3.R3.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H1`: first agreement at index two (`c 110 = true`, `c 127 = false`, `c 112 = false`, `c 125 = false`, `c 126 = !(c 111)`), extending one of 3 partial colouring(s).

The 238-cell lane-parallel compacting checker (`step`, `advance`, `pool`, `compact`, `trail`, `rejectFast`) and its soundness proof are adapted from the merged `Green14.W_3_16` certificate in the Source link above (based on Michael Siebert's lane-parallel propagation and @wholien's compacting 7-level trail).
-/

namespace OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1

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
private theorem part1 : ClosedState 0 238 (0x100000050004000000001000000000000000000, 0x100a1119140151510000000000000000000) :=
  (br 86
(br 78
(k 7 15 0x53c7c45a4d2d40d56bf43c579ee539c653c49a2d2d29d0f5f966db26c8297e5d94f3dd2143e6a9c869525051952d929022fa93c153b155254b612188ab1cc9b2054ecf1238fa06a488d9b7952bd2340c2aa3881ab39551dca32a7240caf1c6819271f48c9ec3d2782881aae18d232fcd265394814b64a27e90c2c9e95e939e6acc3d1346c40e9e89c7c8190290c8e6ac3)
(k 8 14 0x19e429872512347cf78d95696aa6e50ab1257dcaa542831b37a1e33d4e5988f9e71b61cd42accf4d4aa389ca32a0a2eccb4b48492636b94329c6169cac3408bb2ea72a0b330ab4a9c6428e3829caa70bf48e0a4a9cb0917d51eaaba91b2ae6a7985a38e0a72b0c735115687a8e4152d6da121c6e736cab2bd962f255902478ca39a16a7678e520b8d1b6428a3791b671a3687abd864d0f76d88b3dca74252d5f8a751ce32ed965bce31ee85a5b0929d9e40ca994ef336d0b38d8638cd757a1f3d))
(br 115
(k 0 0 0x0)
(br 174
(k 0 0 0x0)
(br 78
(br 89
(k 7 15 0x13e5388b29eb24684d9f47ba2d3d29d0f9a8a329c7925502cf15e5384a984939f4a767b6c678c24594e29d1a40b4c4587d4253e6d8db4695ebf17e69845afca734e06ab07d184791167129e829163c99d9e116715fa4c4ecb612d3548ce346e3e2468d896752ac7b8182898c8fa1e679d4879ed035782897e3bcead749902c3)
(br 87
(k 8 19 0x48d03434d33ccbb0d54ed3534d0f40cd736c875dd3c4accc2fd5725156439263dcdb35d45414954957709043de621e93bcd093b93641aed0518c36cd75d8c6756a80b28d1a4755db54a34389aa7156699f49f0354ee71a0d1b24e5da1e8da6c4da54de1c72723e92ce5033e91b40d4ecf23e8d99e14edb14e47bcd1b33c8da466db8e4e21e84b550520b259c8a720d1f38c3a8f641a4a49bbccf5d8518f66b19c8753c8fa3c348eaa70878f926bf33e06c3)
(br 97
(k 8 19 0x42d0f46c91a16678a787a3651cec85a36678d73bccf38d1bba893a8e91c2c20ec70f46daa212d553479a28693281d64f0b46d2392cb48787d33c8f53d4720ca72fde62ec8b1eca36b93b52d2b465de35672919c71f0ef33d1b43e761fc8f1f48dade3ea56a73963e9693443a4620b0f12a43b3c92b5d1e23e9f33cd7518a294c19e8f3499443d472b4651b36d4e29d3624f0b47ccf29c1455337a1e35ceaa35f8bf24e9b29c7b55c0c03aa8daf1f48d0b3bd4733d1b5f906439764d9c63f8ce93)
(br 85
(k 6 12 0xef21d2538d0319e81a54a711b42cef49d5936c77a7b239690927291c94f329e3e24a84bdc8713cdb1ee2890e8b4989ed0445a472529e06bf)
(k 8 18 0xdb27d1f33e6a5252d2473da288f2168fb5ce333c9f26daa4ad3c6da4e55d2767a3e6a83add51f354956bccc6d9aa4d92646d13679134650d6bd040ee47936f7136d733c9f6a90546d2338c9f23cef4b68a23c9f47cd73bd2b0903da0a830ee45a3ca326d9e4f9c72504193689b3cde4686aa47414391b5050f07536cde71415260a29335541298934b50314d462ed2740c93d3d3e10351d76cf48cdb23e89923819aa9f0ea28d9e2ee0a28a4c6a976874588f9ee9f3e9491ee91c7d2d19e91a0a2890e938488b20c7128c3ce3e96a923cd2381a7ca587d7990e67906a4a4e4abf11e8f86d8ce9f21d7e519ae1cd23414699de33c3d091ee4fa1e6b86d93e75236875fcb42fe3677d248d8f73ce1e6bcec7d1235da660de772544692a3e8fe418e643a564fa72bf799ae77c7daa42d1f3cd0328c9b36d9ea7)))))
(k 8 15 0x17e9e996a744c43cef5397e3d93e093cf46142b0c8b17ecb67a8ca78d2f710947ccb7b9ae6797e3d91346c7761893c2c5727a8dbccd736c7b9ae6d9d416e1ec30bf799967b9ae6da1d4e1870f33d1f44cf723e65c253e44c8b30d33226cf35d36bb047bdd1f27ccf48d963dd0b424ef22d6b5f8692147bc7ccf5daac5399e1966d9aea71166d9aebb342f721ecf3a88f9aea72acf718643aeccfa892322c4ccd75d92e36d2b93a730f50433ccb3bd87134867aaf)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private theorem part2 : ClosedState 0 238 (0x10040204010000000000000000000000000, 0x214b1118400000000000000000000000000) :=
  (br 119
(br 143
(k 7 16 0x11755c9930c9727cbb1824b9ae4495d2471730c99579772915ea59174bd76265275988b2ed8691ae468a2e4b8d145d23449764989a9eaa5aab47116871554598668c9caac5c5992297588c12ecd125e5e4caac21d4b27e4e15a8c8ee449a32729485265564b89726551579769d2465090e5795a5589d2844eaec9790e50a4d862729fac73d18721458529a32f2e532c7242b1abe57543346764cb1695a5f1b)
(br 93
(k 7 13 0x13eab95c61a7a771a297504c716290a7ab70b931e9e688b350e82295864f543558c74f676126a5aa659a874f30e532f15647966a9861a96a9d3cf52972b526524854ba3979554a5182a9a76b39ec5c97a76559864783dd4d7350d3b30e5250e8ea0c9c30e4254cc351e5e5f95703)
(k 8 18 0x1234d52f4ac429212ac91aac5c104ea30d4942b4453e5e9193b55d2f4d6362e51b5065652d530d2489727a94b1b4642dcea2fcc352c8c4bcbc5ca872b4e67a9388b2bca529697a4e8195e9d504485354be8649a7aaba3ac4d72646da5693845afd2136d3d9184e55e5b95660cf54b36e2e20c9f50e5e53d2b4d45c93647a76559666ba573d2648bb6c3d4a52ad2e2adcb2f4985f957950c39594f36e4653e5e93d949591e36e2e9fa4f35156909234ad7d5fa5ee52853a0b950c9795a4f3517e5090e4d93e4b95e59a944ba96f516647b956329)))
(br 143
(br 99
(k 8 17 0x23c6b2742fc53b5abe17ea4d76169dd0c13a9f55a0c859ceb3242b59564399a930bf24ca5ae99b2313e73a465995746d274f043a5e91ab49727cab1668d8a63d91ea53f8a125ca580847a94c12bc8728526214e5294875d8872ca2393e6b53c5695e729e4a54eb0caa8b3b591e91a7622b71574e55269620c9323c532ccc390847a769ca954915b354559a58c306f6932ac4e926c32c66092eb397c5c5c8978f24be42b94e94222c8725d2356847a4d235789d25c9350d562ac2ac8d7e2162eae4bf59b442ab6521c8d48d0b39d7e4987508315396da4281e4ee6b9669acbc3d90a4ea4659afd4a4f8bf5c84fc55291e4a521493126469d59a99)
(br 141
(k 7 16 0x30c9eabcd708555d86bf27a9da66979562fe166192f49962b30af528ada5ccd9a8bbac75d5ad4f4fd49aa8932c56721099a8ea7a4e4b98643a94a35f996509669db94519663a9624ba4e2752f5593d4ecbf59c59a772f30cab4655ed1)
(br 148
(k 7 15 0x9eabea8abc9d39cbf2a2b8a8e9ea96296c395845a7ea5aea92187911873d9aa7c29586ae93b30c52d74af9f8a555e92574c3305492bc995466ab309f15e55a2c938f6a4b0d4a0bb2253e5995f4f13ec35766b210bb9a93a52adaa484fae65995661a95359e85d956a56684f96735589ea294b93d65e3d4c1a5c5c5f8852949d618bf4585fa5f653e8bf27d4b4bcb1ae8af4c8aeac4994be2ee5)
(br 85
(k 7 13 0x2c50b30cb2a76aa96213a8b4bc669f49930e6a0fe8b4ccc390a7c90a7a91aaaa598658cc152c9d97962224bb106b12753f17099225165d8894d4aea8e751947d1555e28c991fd3e5689aaaaa4afcaf4553d4e92f50ca34bb449f891264854fd7e4f92e52982b3)
(k 8 15 0x2bc449625091725d5e5d946e522e4ca7c25d5e11249abc9f348fad106723cc69d857a7735295553e89149cbb25d864c811e9fb1aec359064bceeaf35e2e0f647ac4aac8490946d730c85a46bf458bf45c972ec91a764ba2e10a339ac8f49abda20e2479323e89742a4c4f94697a16479864b9fc429223eaec2e9223e916b129566b915e3ea8e25d19618bb2c5512be664c8630852ed0e20e4ea392ec317e97a765890e7d10a994f8bb0854bcae52a7ce58b87d26a9fa7697a968ad554d5253d51c24ca348d5e465494f5214d5155fae5a212e4fa16bf45c48d7eb9295169d)))))
(br 139
(br 140
(k 6 13 0x2ac23cbb4adb6525794e59a5cccd670ab2e539998da68ac455a74c70bb2359a6da96659624e98272ca494ace24cbb122b159d4a4e982294ab1949d31eeb3d)
(k 8 19 0x59d5515e7392f6d896abd3f688af45cf49792f9485d1e4b13052f244b90913a94aa159cdb4a44e99a58a5e31caf2dcfe4a4ad3049d2c4db2bd262bcdbad89730d768f9ed3cb993e9c933172639568dcf62a3d5159483f92d3055daf92d97a7e9c922528792aca11c4914fcf446e7a94ac34f5888f1cc9ed3d76b328e9fa5299830562499768f1a31b2da4893e52a75299eb2c2e4ab9ea8e4bd3323627d7227d5663cf62a25a449833d94b5c99a2a041a7e8eb116158cccaac554915e4893e4294b3d36c9ecbd3a27a459b6af2de362c49e99a58a5eb71394556297abc4e99abb5c9355b45b9366d976528bb2752f3053e4f52f57e2c5d95e5c93a60a865211b4b9cf150fe9798252ca457ca53fa9673ccc9f0deaf172bb598852945697257c5441aed632c6a593a60ca45d982b36385cc54a525f296bcad03))
(br 107
(k 8 18 0x4a52d59c2c405155795a5195615585a32a0a5b4f599579ac6c46cab50d7e519196dc9c2ce36156b38597227aaeb6e528a9272f0599571b0ff27809273f51c4a4b92ae169f12f5760225f01938a7c6e2a49c58e5e9dd049985926c714753e1657ade2174f2bd6f8da7f210853cc995c99614abf13e51b6d3d484284a5669b69ea42932bb2f94aaa17e17eb931d1ba7a2cdb1165999a5f9b64f5495ca37338aa832b04597e6390e73cae2a8599703)
(br 99
(k 8 19 0x1a32328e97a76619a32b0a194243932ad25e9aaacaf41823d0ca14d8529644cd557e48c91cbca1a97274d51e18668cad3f46c61cbcd70109ed3d3b4e44f539a3d0e46818cd3d64e2e45fa2c4fa465f9391a4f52e53b97a4ed11ce508de4f96e9dd3c3b8874ecb935b0e571524e9793d9198618261a86572925e939724c92b0fe42c9ca09a24ccfc619a24ccbe02b31014544c9a272a855595923479562533f0c33448a99a60d3d4195cbd0359a4c5090e2421a2554b49d39656a12ad0628f2b0d195cbcd625ed14d9274f42749fa09a32b1a3235f91e08595cbc8f49d66bb13239c994793f4ed271a226c9723e872f26493599211bc55966d128e59a7e93a2d292657f0b)
(br 147
(k 7 15 0xa1ab694accb92ec599b62ccd12e62a949ca4f88f2aaab2e529588ab29549244b930576bf1864a5662645253a47a3655b442755d2c899aac0d290852955694a36b35fc042ecbf59855972bf818bb6d9a217ebb0b2ca57e9d72c65211361ca9d4cd154057e5989d5d8e75c94615f2ce6680a2abf4fa772b26a8c875455292c4a4a669ac0519598b11e5ca4051516650cccbb95a42b7)
(br 91
(k 7 13 0x4e91b243290fe4babe9fa75cf2b13a17ea5a76665897685b9472a4213a5c8a14f6524cb9e562fe169f2ac58956097216525ccac9f9730b73acd3b1329d92b4ce52276a0a9f1b29ea0cad66216b32fd192ec94cadcb2f)
(br 151
(k 7 14 0x14f11559a431b2ce59a52a192ea38bbb6d4f07d4eb45213964636c6da4272d3e36bf0ab5f96703042a1d4725d4f1dc9b1a2bf4e8992ccc35c8b326cbf8d95d30d470e561ababf94cac2fc7726d3a5997230cb33955d948e52e52147a36e7)
(br 157
(k 0 0 0x0)
(br 163
(k 6 15 0x9599a51c6c4a656bf12995a5c17f2b73a750b50c94a162c54f284a38db94b92561334e91594a824ccadce85a7d03344ab)
(k 8 22 0x19b1b2e44e95a52a5250881a528d9cabf519264ace56588b4a49946cad4d8bf1fd035d89b5c84fe1695ca4b940d66e71299594685a0626ca34fd3ab79728d9bc2e6462b4b92ce5642c5f9369d9f822ce5344db5f9964da76ce77083a195a4d9724a5535989d24456b6c99072a75434a5625ca2cd12cd7e3bd5c12da7c8d3309d2657f1b6d9ca42d664e47755ccd9fa3c5bd3a58a528592b42c8f19647a16809f4216bf32d3a47a2c8592b574fa3051729172668fe9973a7c6da42729a25d827c994553a30e52e79589fa760636ce52ce36871294b52185a0665858a7529166b995a369705c90e45ac501aeade9c8484b13ea86599425449b4e9732b28626d3a53d433951e5cc8c4565650c9311599a825fcadb71b73895936e72e51581abcab)))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private theorem part3L : ClosedState 0 238 (0x10040004000010000000000000000000000, 0x4b1118410000000000000000000000000) :=
  (br 92
(br 98
(br 64
(k 5 7 0x206cf39c738feb743d170fe3992e20c99bcd0f3699a29c534fcef43d22d3)
(br 144
(k 6 12 0x21d86599128d956ef13e4ba6645a06e311653a2e5588b7199e73abc89a3e4193330c7d29e722bd3395b4c45c9b7399e5bb3445ce719a45ce7ca9b44d1ce899f45a9ca9a91)
(k 8 18 0xa321e539cf2b30cd30e25792e6994661c0c69acc67a06599a6739864bc5c538ab96e8b49c6b1dc6745c8f34ca757838a2c8f21c5ba5e439a6892654643ca74bbbc538d325ce339d6638ce730cd395857bcce78b8459e63dabc8995e8bb4ca330e061c6a7ce52b0d24ccf54d7796426661a8d6e4b9c65799e73847d2d43d2f95b8ce733ca74f8aa8f69ca8c910f65b89f3cc632acb751a2c971bca734c52c5b4f546062a34588734d22c377822ca72ad5eef4cc87b8ce715ecf34c8799e73b0e0639c4f5374ed1b55bbc79a1ed33347990e378d33d986918b9b446d392bdce5ba1633d172dcaf29de6599de3bd46618ef29da6528595de8b9ce6d535230d)))
(br 82
(br 78
(k 7 17 0x2cc3e90e459a661c0c5f9a6459872b25e91a4eef1a675a57170ef379a63bc832cd861a49f33d1622669a569896439d2b2c981109c4693e9811f56140d798b91355d2b9ccd47993677a0675946206711a5765998620d161d689afcfa3d9a65b581584d4dd4f595a732116e95a7230c81afd394acd32563ba34b2248f62dcb334c7b28cf22087727d193884b8f2f34ac9a9ce95ab33927cd30d)
(br 81
(k 5 12 0x5ba26479ce8195d779f481a2c0f47977b0d0d22487a6e86912718874ddde3892ed3)
(br 108
(k 8 16 0x5da1667a9e71a2c71a7c35c0cef2cc3c976459de7d08b959274ed1334e2e33c43a76898d246cf5394c6062ec9749dde591fc45d2b40d1622da622dde1e6b31666999e73c5c9f0fe4ac9e1e8454ba4eef1234c52b49d19538cf45a2e61c0cf22264393e47d6e3bca68c9c68b1fc7b23cfa0427947c4911697a062edde5946d744fcbb598e79584f9764bbcce78b85d9669399cb77788b25c30d13a88a730c8b1567a678182d1a4311547d3d91e8113e479ce22dde585895e44ae9e9da269395d98a2e27ef2592b4f21764d96eef468819ce671ec819548f40a7335)
(k 7 19 0x5691eef20c8f8871fe2e2571742d3143c90a6b1f21ea733d1622e1a2569cadd1733c53a2f0f5982cc871761e3fa9e0645d7e28433a6e38a4c7b14e8726cb303d1253740cce3d95a8b08b204a72ccce8795a7f77b4c75867b4d168787995ad377847cef79a8ed343d02971dc9f133679a6154eb13e419664943ca18b849434ef618971dc7f22487044bbcb320c7733b3c9f4584f97e9899cfabb))))
(br 122
(k 8 18 0x13e5389973aac2049975adcaf15e878995bbcc1a4794f91653b8c15685bad234bd4e27e2e5ba1e45de6b329e264a74f848907214d50b45a2e59b3c6793e244cf224ad43d1659aecef053abaaf2edde3accf45a164fafc45cb322d2e1de73ab4995188b0f4ef5db0c7793ea8a56938ef13e679d71719e8b2cc6792b3ccbb235de59b0e428c88baaa712aa791a467987791814a4b2388d2999aa745799e092895d8554cf2668fa4ea3bce429eaca7127aaaac2bea4e1e73db29e4486fa552aab28b2bcb123ccd53a1e659a748790e4ed352aaecb746aba10679accbb2dd0f2bd9ad1)
(br 140
(k 0 0 0x0)
(br 138
(br 155
(k 5 11 0x26250d3cb345c4ed314a5514e61e77b4d3342c8793d34cbb4d616cf)
(br 152
(k 7 18 0x23e4faa6be933595b45993e6783ed656d81887d656d0b2b5df5df995843e8da5692281554699765797e75855a36949337b0912fca3799d661a5e8dd3dde5f4bb1864c9a70f2bcbf8193e1159e40c9f56d741b2ccdac77a8ec30cfccd3c99ba8cf30c91b0999364cf08491ae95b3503ccd5553e855bbcb736822db4210f3554e89d1b555568494cb44759325b57d1b732aa9a339)
(br 158
(k 7 19 0x99545591a29d0da9091747d0f225a240954619125fa2e8fa56779a253c899082c93e2aa04b3124819de8b9b45695e69284369c466a64b0932d10d136a743693b210ae549094e688879de67d9c4f99e759de53a73431a6679d677acc79c7cacd54da206959d799484d1585554e91479a1630e0622ea72dcaf7597e22e55bac91a5f592ce59d3dde8d077a3f4f45f3243d17d4b12b09996a5d735)
(k 8 15 0x12f2ce4ea5e93d1ca1185ac8ad46c9db0d0c123c295ebed6456a0761a1a7f210a3d0d5b91a1e8dac697d4481a8693a37352469aa2e8790f4d69f3913f918bf3464e978aca43435453f4e52fa7a375505bbae5e2723449f4eeaaeb2fe2e1179db4cbf87887265572ad1714f4316e30e8650aaa9c9358bbacc8a7254561a18c328cf3366aa2749950d3dde2fc559329aa42ef3cd0f42e4f2b0efb69171d667a2e77d76aa12b2fd4fcc91a67c5c2373244bbd559c8b6ce55d2b48d17e5699ea7d56422369dd543aecb39688a3abaafa728bbad0f6466b1f))))
(br 42
(br 186
(k 7 14 0x8b959df852d649ccf56586bca9f211766993b1d693a9ef32ac98a4ebb46959486fad11514852746a635d2067789da9eef40cc342c81b3ce75d8e349ce740cef1569dbad3e58d3742c779ce81d7c6672298aa34d1deaecec2ff5298aae565353b1a6999868fa76cf878d333d2335)
(br 170
(k 8 18 0x17e69cac97a4693bbc75a4e67a163bc9f538e339d0b3653b33e9f352167999e9389f5395f33ca3a7c8453d356ca4269a0431956879ce1f53e7989cbbc979e72169869bbd2167d744589ea72d31e6a6a7aa314d95a5e93aec90a75dec30af2969f7191f4ad274b51b48d7638d6e3bd865f84593a4da764bbbcaf2fcb76994755d3f49ca70a751e3e8da4eab14e93cedd68582dda73b8784eb8d0b6792354d0b2ceaeaa71f079576631b1d72b1d7214fc8d92f2779b445d9e65396e3cd7e176ef618b74ec9dd6489a6a95a771f27689d1da61dea79a25d93f3d272b1cad1347dd673873a1ebb2bcd31a71347d9f17)
(k 8 17 0x16354d4b53d3345cb1aa72166477a2e8190390d7c205a96c90f13f2723693a62ef266e728ea7a8717c09173c93d4dc9f43d2b1f444e8647a62adcc92b284ad9689b9134fea4679a666ab6421d71742cbf27c81b3c53a9e8b986ef39c67c3d23612563accf3bce34fa1e1a673c5ca7bbc73a26779c653a7f0239d22645799689f246434d071afa2ea699ea388bd0c8f47d3133d5a57d7d534d348845dd6ad1865599e8baec4f99e9112753ebf4719f0fbc97d43d2bc48ef34d313132b3ae535d13b9e8244facf17e459dec32de261ce53a7cef8f877d3e6e39ca159d1f95a1f512768b9420af67956a6a767b19e75a9a9125ed329e5da9aaec5e261864495725da25797eeb33cbea9aabb4d0f39c55a5eabb8e3e47d2158d132068ba1f79a18759deadd34a8ab6a1e165739)))
(br 18
(k 8 14 0x30ce23f8f28d11730ef25d0b733d1634ce72ac8733d4e34d2b8b88b285866d139668f25f9f45f9ce719a60e3d49c4d3084311e4739c669ce4fa9d08d21ccd388ba34838a74fa42ccf1742eaba594e4f2d114e99a06859ce8b8e339d0343c4ebbc73a8d862424ca7643e72e33ada2133719ce4ad3181a7481abc958f257bad7e21e4fb8c8bb9d9a0393e883368f29d33481abc896788fa2e81a0caecac29e3e25c872649d28c89778972748967ce50f4c5a60af469c45d1a49f1f4890891a52e6d0d21a48d47a74a334d7645)
(br 34
(k 8 19 0x117087265395454d4a61e4be3e9d8539168742e4e6196ee30b7458a32bd4e2ecb38b89d28c24aeda22568793981a74bb61bbc22ecd599de25d862569c95ac35b9175d89d25d5eeb14e11e4d94e874a54d6693a2b48dca54d40d862ecd92bccd8bb9c188e2256eb39cef40d0f4a5172b471a6275a653a39c87a2f0325681bacf2bf1364f8ba5684c91f0322d9a40d0f0fb0b46cab97e3e89e8b26d3a44d03578711244f9166d15a1891e891f49d5db3c85a1e818b745d0f669552074715d58d2f5554b8b9df2b14b2bd558b8b326d9f3908746a16448fa4eaec8bab62626f1329d0b3bc299df1743d039d9174bc4b93a56bbc97abaaf10d2262eb72fdd6555030da4cd74ad43662d3)
(br 104
(k 6 13 0x313349f2bc5d2b4691f442ce3388710c4fa69a1e56a748113e87a5643f22176aa34d5f4cd5a790f26999a34924719a6668d356956334bb3649d3bd0f468792e87134ccd1e4fb39)
(k 8 18 0x272b09e4911c42ec92488d933495b4c48afc81b8cb214e7196e8b18c8f2ccf222c792cccd3889140a3467a6638cb742ce7538cf2dd1640c739de48aed8621c8fa1e672dda62dcaf27dd65756756d432ec57a074f47d0f4dd5526f612cb2b8b9b438d0b3ac9f334a8c0c819664fde54e2450d1a77999961554eb334779a7798b8911e4d91de71967796184f9e48114974244b24384eca72ca1655a4487458c6668619c685a2c6321c833c8c312243bbc759c68590e6196e8b368cd24c8f348593ac8b1d6791a53e206d32ec9f40ab4879d60eb2ed0fbcbbc9caccbcc0d8616e759b47119e6996e75de51643471a0673a1e94de6661776140c73a06699d7798ba74669036795e13a4595e3cb3c5bb0ca64dd0fb09a6272e716e53a16c30ce5bb4e56334bb16e4fa75c613e710c44593e790eb4f9a645a457e7d))))))))))
(br 122
(br 140
(br 64
(k 7 14 0x3cd1345d0f256518ab5995925e2ee72b25bd4ba8a8eef08fa66b322d0f95893a9c93aa24ba974177b8c2dd3329e9493ae743e569f89fb9d0f8b94638d53584a34a5dec336ca393f5451b4adce898db38d6e878eb36d298bb2c3bde680a1e3cd3f44c52d59545e6c2bbd0f5193acf)
(br 174
(k 8 18 0x11725ea8b6cef12b5fe66ada5ea892b23e3e89a8e4acb379a1e6d9df532a6ad86da7ea3a3e82a8a6277d8422dce4c54b5bde6659666d8c12eddea3b131b13e5b84bb0ca732c49d5e53a1e65b128b18253a1e66acc1e4996696e9f9584ae8298a5ea3b049f2569893ebb10f2ee5691a5ec37799e3bccf282a197f274bdb6e313e97845bcccb4bceb33e2e50ca0c9ce72972b46d314bd516d851cb593d055146c61cad2f4c5de4b86925c8929a5532c71544754a86691675264972b4950e566ab)
(k 8 18 0x29f2b4bccf29edb29eef29abacfc77b0c6da562eea2baa63332566d99eaba7e1c7275bddf411434deca4de9a53683172c2a9a6e2d29fa6f175f561ac8eb58d3f94aa27193f197514a65610f23dce939e75325ce3177295993b4fc4ba4f4d56473d45b6565514a5df852ad4b0cf30cb49863d57aa2a58b4c9d1b2dd3130ca0a62ef2cca1966a0a632b2d2a0c5d7630d1728f514fd2e15146db64a53146dde4a5314cd4195a2ebb308af33c39db6959de3eaed174888fa56a3d34bad055925751332a891f295a8f343c50563565514ed2f71a3651d3747bbc9ba373f0e352e9aa0a632b45d82166958c377df4a8a96a0ab36d45cb51f53a95)))
(br 148
(br 102
(k 8 16 0xeb32c2847da78f346cad4c986db0af1fc974593f2b2cc6d9d636d6667a6e65c5c39c9996acf6d867a5e9396e8f9969f2cca8ac3159f875adc6192ea7a629eadae74ce561d7654f56d5349e9659fa6ea6e662e8129c49caf46db61eca749d334fa8e26657b9d37958bb27c36f0252d63b4cad478bcd4b0ab2a89595443ce6f61be8595e5612c28ba0440a2e3095e56a86da47ccf45e6a053c5ef2b09d4b52848d4ae7b21)
(br 101
(k 7 16 0x45d3f26e939d6408db4f52aa393e4dd4f51d3d46e429a93d4d50133d4727ceb8b8e745d3195a744dd3d544db17f1779a36a3a02262e745e56b512357d275451b909669589f25473a2d1b8baec56a025d8e738ceb4f94e95a8c51c99c5d2b79a6e719d6af)
(br 103
(k 8 16 0x1473725cbb2bd851e656977274bc99a8e91a4e97a3e47d4fb28af4cd4e47d2f53d474ed615656926751c2b9412f0b2bd4e276972ceae53d61595514dd478acfc4f64697a3e28f3348c5b54799cdcb5a6e9d94eb6c7d3d799b614eaf71c84286e5274bb8585dc2caf38e3f352461329ac9d3a24ef33954649d2f53d2e08b6da6a9dc9d76ef1374f5012b49702764e8b58cada1aecaf6d9ce2ec972bd8659a6717)
(br 95
(k 8 22 0x4fe8e80a2cf31c6399b69baa275a663bce312a53ab6db938c34dcef29d5f157255b6939deafc5d2ee528693a5e8da3e859d67993ea89de3cceb909325855147ceb42d019a8f33ac8b49c61a2e45a669bb9493a368f9d735b28951e675c867a3ad2728e8ba5479c86da4dc79c84958aa748b89e8fb217991749d3580877a5f6f25c71c9dcaaf26e24edbc2a3ea38f349d1f46dca53d331f64247d0b9a8a7c9d373cdde0e6578fadb286499668d936ef26e4ea2a46ce52bceaf38baec45d2a1ce9f8f7231d7274bc75c6d1728698b6ca1a6e8da3ef3545ca0711347979df44e94a3ccf642b5)
(k 8 16 0x15b4d64e9ebbca18ef3795146d213e96647d3c4acb37391f33256a190603ea2e4e57d0ca124dde3bd5715ea5ac74347967171373b906b50bb79890a7e8a967234d44fe8671c6ca7921454979fcac52dca2ed4b9096625cbb95adb1f7388fa8d4e13d908faf31d6e524272b8d2309529c99959cae75788f3ad335bca1a5659d3ca196675cfc52d3f4b96f1f29c47a568f94eaf8b84cecabcada57c5d1f2ca98adaaca2eeb23f0b4f4e3979470ad20cdb264a1b96968b2568a916eb256729e64ca8c919318aabca394750c67a5a7a989434f54b8ba766454b8faeddec3)))))
(br 76
(br 172
(k 7 15 0xdb13e599b677d4d851dea999ae330aa5cdc146751f4b52b462ab08f4dce3608ab36d6a9526e4b99ad11173bd2e42cdb3ae2a3bd3b43c98aa74b21e759cc268b29768a74304af36e6e779c659a86a5b024baaaae93725e9ae5)
(br 204
(k 8 19 0x77adf4f19ab7abf3f55d530db1df4f2d5438d8cd47caf2fc912d4efa9953718688fa4a96a4bd0d575d095d94efb7ad22576542cef39702344e542d2e5947292ae314f36dca4ab3cbf3450b938679cc38d7e60c9c72a5eea274ab4dd012b62a6684acea8095a5a92a72aacb199e799ce6d9de8b9ca80a268f12b9392e66b8ebb415b4558ab25d1b59a262acd12d61647d1744cd15ba6e6d872c7d1342d865fa1e4dcb730dde2ad3f4dd0f678e51cc77b3cc32fc9f1ca9771845a2f2b1c69f43cd166d3449d1f4dc8b43c97719de38d133bd863bdb61d67193b013bd1b43d7e15656b94af12e93a169d43d9e22ecf43d9b3514648982274911c69ba6ac1398c133cc32f335114d14b9751156d8a9351e6d16686d99e779666897e3bce3609d41a2cd304ea2d19e0ea38b35b66197e59916ba5a8399c6c122aaead52b3d)
(br 78
(k 7 14 0x19e879d44aed34100ae557d2349f19e579d4790b23a9244db4cc48d9563aaa639cf44ba4e3890f46db5688cf30cd143d2bd48db3acef9888bb3d0f398752b52b43f2236ce34f8bf2dcaf36cc323e56a8e4fbbd0f38c71a1ecfbccd46d99e33ef20cf93a669aa2f794be82e5)
(k 8 20 0x12b4dc6794666b442371f73a2e77a8e479569b9b67199ee5256634e5c8d747191b45ccf43d4b2a66d8e5335c727a186ddbd7d43d1b1ca6697ee354e6646d532365fb9cdb3bccf9fde40b44968abb15182568cd68aba72927202ad99b531277292aab4cc28667c9d337299ae34bef3410ada9a1e4b99e2b47d245b633dde38d3e5a8b32bc60a7ccf236db3bcb5b495654d2b1ccdb2bcb533cab4dd2a2bccd057da6363999e9b9e5a3310c327d2e5195e879de15e539de85925569b9c642d791c6779d48d93e3997971a6e9509e39a027d60880969beb04af2ad7e2fd0f488e343d9a1ca57aad0f15eb4a1e3e92ae32ab376796949c3118667924612fc71a6e87a7e8db348da4753350b79c68593ec1334ea5a8af335a29a839aba1cc92c12d52b3d))))
(br 68
(br 64
(k 7 12 0x26e8dbccaf906216abacb9c47d431f55623d6eeb137538fa87aaa458e543eb2e31465aa1e8b84ce42e743c75c5eb2cb36c21e9a9f48b29d27518e54b89208faca3e22b94674050f20d6acf04546d6a728eb396b2d1)
(br 113
(k 7 12 0x90c7d4d2573543c558ab48d16378959f49723d4eef0af45a664bcef23d3b53b943794e950ce48dceac93e22d597791edb12a1f4956dadc26ea0c9d0f48d1627c8f48d4e484a3242acb9535998913eb3c5793e5b8af67a1ecb)
(br 103
(k 6 10 0x14e68a8cb51de72aa2bb23e87a2e578a31468b9ca9711747aecafac92145d3543d512bf13371355d9464baa22ec911fc39aae9728dca42d1645ca339d5eab)
(k 8 22 0x518a350d170fabb77a163947d798af2dd2775c6c0faa728dce5b8b7759cc28d76538af75a1673a3c729164f8a1cad134ed59256489f472c8dde858538fe938e68b14e8fa7dd612748d2b1dca77791c3b93f1f1ac7d79aac8ba662483ebbd3339c3f8a19747157c5d5626e45adcaf3989ba9ea1c5cef47b6c4055e22eaf5d9065196e5388ba764baeca34793e05d1ec9320d5ea58fe24ebb4596a4b94672aac8f1355d54d8f9062ed2b9ea2b1b77a1e858398b58d92e2491eb711e4f636bb0ef4ccb1a7c875d94eab7984babc7297d458971071757aad530ef5591f2ad1757c6dd6d11ce5791742cdb1b6e743d1e11ea1c9d331771743caf9b91742c9ab6c57a1e53a54d111773c863625479abd56cb))))
(br 172
(br 60
(k 8 16 0x6599f172bc6795ed148489b6c98a76ef262e53328a889a04409664bc5caf9ea7628caf778db344ef9893172851a9e73c54eb44ca7ccc899d74756d3b90d8426c9f335ce5f917658eb4bc9f4c4d1578a3344af2fdde6dd4c6d9963952f8795e43d1747ce739933394b336d5723ea3c8551a5872b0c679b677a1ed14b8814862a9d045a5d4b45de6859826688b334a326dce246d144d4b45ca31e64f947216595e52ca8b3485a2e976d9df370ef54d9939451a3e6598257d76624ed551966095f374be429e99ae3)
(br 44
(k 8 18 0x27c73a5edb3944ed4b44e3e97c842ed86ef23e77a5e87b44a7aaa48e7a98a76266abb6d55344e58593b32d338ba1e979574be26485171e65bb463e25d3d12f3b5046dcc5de1de89b0d4114624a3cd13046db3487b2d036f2620cb3362ee791a1689899bce3e879179789d344a32bcbb779b636cef9dd4c3349728d13678f35f872bcd7627ea5afe2e5788b22e98aec97a2e9722eaf28c58e2e85b35b62ed1736dce13a609cccd2ec99a7f172bd9645cbb2bc8baa2cb878bb24ca329eb2aae9faa24fb6caf48ddf372166d8eb52e461cedb26e5db96663bd338f8e72ea4eafa99c7c47e66baa9737246a5a6e8fd5642182a311aa98fa4f9b6af3365ee3)
(k 8 14 0x5751522aa98cf3bccb5594b9b93754d5d87ad4558b72fdd69712a45d0f3ada24ddb67791f4dc8aa3f992768fa6f6323f7590aecb4880a062e4f5b64bd3343da21d71f90b34485315d92166a1ee32829da1e9f94b43e6e4ba5e28e71de43ab4642aa8458fe5d925535a662e51ca5f49f909c6658fa3bccb40b04659824b897b6cef45d2a584b512e5d8f32ecb516e548fdf4a50bb5562e51d1f459d4aa9f4b0c5642267212aa99cc5ca9d)))
(br 64
(k 0 0 0x0)
(br 60
(br 196
(k 7 13 0x15d0af43c9faea435110f52d5bca94b43d0b32f066d8af47c9d43d9e8bcd4979531df1b584e3ae8a3a3f4b33d5f9095352e6b3d1539ea4e72a6b312c2584cf21737576aa2fccb334d1306c336c779b73b45c89a3ecf9a895a8ea9b44689869d9b652d4767cd443dc6678e32d553a394736edee59892b4d6a369)
(br 204
(k 7 15 0xf34ada2ab97da99cb6914f3be36b09c6b492342ce347d2f3bea75d1614e9c68d95f21d0f3bcc3a98afa6e8bd0c87cfd53b4cd49aa6e9598247d0f15d99a629a8c128caf9392e66a1e8f1ce6695e879968b9df1bbcd344fe569b94eb09614de6a5a887cbd334d6f3512aea99355b6c22de79de6a28ac84a9a423aede679de4b8f358d2f39c6896aef8d935485c625d3b3d)
(br 78
(k 7 13 0xcb33cdb38eaab693f51d150e3caa2a3ad56d3210ca9b6c327cb5075236aaba89f4aefad1b4cc56516a4f8b328ccb33cf327d0f2caa99fd2f68cf46793e658e333ccbc18cf49ccb3d8cb33d22878cf1de7399ec319e8fc5ed3351476196a9a8b532d0f27ef351)
(k 8 20 0x5bd0f55c5868e59a1675c9cb0ccd3b2de759b6738b4dbdca77cc498c7d2f216879d67786d9de9129ede47ed335454998f339e8e8aa3f212ba6689f3bedf3d25eb0d443cd7e61a1e858eb27cb511e8aa8c9b2bd2b1352bd1e8aa56c3335ce1ce8f45d9639d134bcf349d3b6d8db77d4c66a463cd4b61a5e8b8b35461e4d55148499a7aa8a62f35f8f349ccd5790b658a745d2722f2f6d890a2cdb24e30e6a5368695ac24cc9b98a42e57389acf44bd434d6f3511359ea4ebf344db455df1b0579df4d4c5a2608a32bcc19091342e6a2fd0b26cdb72cdc6d93e3bcdbbc89d9df2b4dca75e6a29e8b336c9f19e3049730ccf779276d93f799a86599e4fa5eaf08b27d9ea30754cc93a66f3bca76c19089db0ccf2ba908c321ecf9ade5cae3))))
(br 78
(k 6 11 0x93a5799394b0afabaa8e8aa572147c47c8fa8e7590d543bf325aaaa33cb528e8fd5475505cb3114143d175f89f6093f42d9632cef36d8735)
(k 8 24 0x559c66714f23d65534ab7797e659ce43c6c23ce32fcab3b8de3d9264d90e3a95414f4eddebb1d5b63acc30bb2e8fa95aac876896e5399642d1f10ee3202eb5fa2c2ac8f2ea555d9c69f16e61a3e6888b5f94e1b671aed3e732367193ebac3c9ba3e9891f44e42cf11e55a2e3448b33c2abbcdb27d767f4fc37a2e5f91743cdb618879d5a244d9e9fa5c5f847a1671956976189727cb73bd0b68931678e38788da8247aecab1e673cdccf3f88d91e779c655b0cbf36c98b3d16e523e47c85a2a8fa62739b8ef32c68a568b9df4d36d1510e9d9cb318d91f46c45a3eaac8419d1b68a427d0d63ea868fa544acc4e555ad4688cf4fe428f9374ae9a4dc8f26f1f9aa1e4d50f71b3416516728a74f9352ab5d0eac6b52aac8501164fac1)))))))))
(br 102
(br 140
(k 8 17 0x1c68da069ea2e6d23d4d11733259a69f444e5633e068ba64ab16e6793e8baa25f672ac89892ea38dae74e51f45c3d48c342364bd35394f4e345cb24794158503565518694145c4ae9a53e7a8b96433cdb38e4e4cd31738b3979534fd6146e1e8f8ab39e5623c56462ab4ae2f5d11f43dc643db681a2e45dd6d111f38eb239ea30dba9d4478659d698a3e38aad1b1332911747d567d0bb43ceb8183aaa241a66312449933d0f4fa3eba27b3747ceb20675a3eab23e8792f1b1d68796e8f6891b27c1e5398baa229c832ec9f8fbad4719f0386ad4187032cd0fa6903b6aea5b5315d6561d74d34d3d8ba7234c71c0c479c648a7c8799eb323e47a53174e6ba40c699ce67cdc739d6459334f966b0a3c4ce56679335747181b8f0a15dd2cc4aeaf34158559314229229b8bb850b739ccfc2d444ef0a3ad174dedaa0ce61aa5)
(br 98
(br 76
(k 7 13 0x4dc45db64ba3c81b8c33ce74f9b64a62e8da064bd0f4ad0371965414c45656d91a76979c699a5647c8fa07594cd79a884def295e34c128e38c9bbcdb43aaea4891759988799c645e6495d956d304166cabea8e3ad465239ca30c32ac9f8fbcc6dc4c93b8e730d)
(k 8 21 0x20657414552f614a6a5e2067a8f9c686890cdc1dd4f90a2f0d1e651e6f3d1865792ee32cd65310cf4c53bab9468595673996539a68aa7a27cf34044053140c3c5916a619433d29db63cc61a7a69c3ca7598751f43ead250a0298ac29e9b48f93325dce979a62d53d3061e819592f534b195e99cdcd329ea3d0ca7a8f594556d47d2b157799b695a1ea5cf62e52d3349d3f4c41d732a5965c0a8f59584c10b2a3d461a13f6d5344fcf51751c9eac32b90ca414e739973f4acdb1a69fa1ea5c5e6e1d4a1142679b47d948e72cccf116db5591e0c2c9d314587d99a832b21edb71845b9cd344c9eb8e42136af9c7795652b12e51a8234a664dd5e458a7505a76d0a5db6f3b51e6564a18fb6b7d5441e6cf1e695b9c2ea8f173883ccd3b9a6e692854a48e161b39))
(br 82
(br 144
(k 6 14 0x19e53d85370ad9b8710eba79649b869372b6c3594f41cf0dc2a6b3946ca399ecaada798ee578f31e71733caf9e94f26e1ab0a569b95b29)
(br 134
(k 6 12 0xa39e680e9471ac24dcd49ad443ace34beca33caf38eba9a87195f274aec23aea32930a595372bd5f94a635950434b023a8e2a88f333d2f38c8b90e38b9d37c28a5abf799aa8339)
(k 8 16 0xe6409e4d938c1ce93a1ee315f1b4dc813c8e71c68da6ea733db3030e3404f3bc90f23d0354cf338ca76cacc87aa6539c653459cd66ea088fa7697a4e59b8d3726a87c6c73a05b32b26e9a93746cc89ce810b3a9d7535505b2575854d6d3171339ea4e8fa6223e59cf52750459cc6a61e673cfc79a7657a1e4dac6a5c5c34cb240c0e6e25e1e4d998c0dc60eb59a06c35907732d134c48f2cea60d38ba5659e166e30a56946389851d471aea832b718b34ad179ace43accf50e2e3ac699d653acc2bd3779abe7599f1738c43f2a5acaf3213eb0a633f08b2d78250969b6ac298cac46cf39e9a65b5639599f17ae93338c9991ea7986659c70f45c27e3e93bae6b29)))
(br 90
(k 8 19 0x2f341614d4937bccd54d13793a7e8999f6114f10287b463e2067a4861b59103479a28b9b611f4ceb250a9a98b466e1e6d136e36a893736cd147c47a7e6a33d3751c3ad64bcd4451caf3a99f358688340a5645c95a8e79cdc79a3c418ee6791e3aa0501b49e422a5e3ea6268879b466e1d657b451e1e62e9247d558a6a7a699084da56ab23e6a0923cd75816b48f8a767df4be8eb5117d38aa233ceb39cf2488fb851ce8bcd61b391b647a2e308d2508fa0a48b13e790a7149a44f9f46d93ea123d179a839c774aec29ca6aa89e4610ea692844d4d23c9367d8682921a7d0f35754d4f4d230a85179080e8ee87a3c831211743d73a2e1e61ea113750ccf434d27d40ca446e56bca264d66ea7929a18679d73598a3e13f355090327d1e27c5b95e4fa6c4fa3c73a06772861a99)
(br 138
(k 8 15 0x10f4c4546564cd2f40e62e721e689671f22e599b6159364ab3dc293147ceb54d399a8eb47da290a3c34a428ba82484db0e79ea3e98d4eb26ca044f6b2485354c4d19c898cd481345b23ad0315b311c48fcd48fa16d14caac40ce742d279a868a4e98cd5513c91f42d0f1b6b733ce74c898b9ccf6c88ba3ea7b9d3143e733721e43d4f95a0254467cd4f224f35345b24c47d5059961521acd8498a6a689994d4d14cc6cb0a6a90a2e26661a7e1f567a7b9d2f2c30f1b659569368db705029ac5e561b77d2b4c6da495db49593e568fb612568790fb4cd66329)
(br 178
(br 154
(k 7 19 0x67a2e9f19e8bd1c8dac30f23693a264362e759d444d1b4f4af2dec6a398646da62f29bb3d27718e38f88fa87477590d50d1f2865636ccf34d1b237a987a64a1a264dce756d1749ceb1d71f2a671c4ef2c8a576919e65a2658d2744dc632d1338cead91638ba661b650a3e599c699d3e1e8d91b45e4e58d612dcc8ac32b49dd72916e57e3e73a2e94a8687a5739)
(br 134
(k 6 11 0x4fd37cca65594cc2ed2b738bb25caf4cde64add63cc834bc9b69ac24bd3371ca47592f4acd138ceb565794ca6741)
(br 104
(k 6 12 0x3c9c6a1b23694cc99a4e71de561206d908f2ace34cac215e458c4719e6759e6b33d10f56cdb0f239bce6e23ef33ad1e4bc5991e4bc7dc634c8b092af365573912f579e65bc69cdc818b88f2056f41)
(k 8 17 0x4a4d96254d11f3ace343d279cad28d94f1a63138ceb49e530123e71a0223e75d4ca7a971b38e7a2ace39c8719673d16671c7d3394de44f5414ad326ce4471a367114f38d2bcc895a2f9912f47d2b45f3249184ae9e58927eb1abb599e86d9769b9674f1a6772868dab445ca722c7f6d9d73d38c538fa3ad3245cac97a669e9c64bcaf39e575d948db22675c5c9ed4c3ecace32269e9c695d767247d531cf2b2528dd76a259081a64792ccd9544623082ad379cab2a091f94a07790d30126853ca539544992535d1b681b8cb232aaeca4491a4d940c82b09b422e4590345cf33dac8fa1ce87d3cd313625db67591f50da7174cc674b280a675d949b21068281))))
(br 194
(k 7 15 0xb0aa6a39c69f24ea3a0cad24eb0c3c910d339ceb29e3eb091f42d0343e6e156c329c7d95a265bc739b695cde2e47d614dd131872b45cf36921673a1e818e72ae56899134362e48b64116e38f93b33cd3246262b6e395873c7d134ad568b8cf21d175461b3912f07d4f91660c7d27718db47a2e22f6351d2b9b95140e1a99)
(br 186
(br 42
(k 7 15 0xd15344ac8fb0cd423ce33ac2bcb768cc54d546f258517087b8d61988e330e4e8fa3611e6d99e3b3aa2e75de66a7913158541cc94140da28baa223e9db8d03262e733d179ab6468aba13fccaba593640a43d3c9b2d198a3f59)
(k 8 15 0xd13aca7c5c5854f8695fae8f33ada3312ba4d91f49d3168d355114b54ca5a369fd7d37b188f33d1f46d37a38a3c353d4de2e53c938d198a9e7545e1f352064354f7399e8b96f26aa89673316e33cce8b14f66662a89f49aa6295d0438e1e79a06d10d14accfa0a6a86c5cead911f6883ada2799884dda269a0aa247ceb0afa76e333cf33126295d859123ec8c5e6b6913dbc93d5747595f3118569544b213e67c0c8b2dc9da4ea78fa95b6d1734ceb9a9795454f16f3147c71964da27a93e656913d87a3ee312e95a7698a82f32768f8fad33ada21c779644aba569ddb4bca775d5461a992628f9565049fa079923ebca1e98b466e0b33156c80a9ad14dd1f71838cf267cc501b0aa61c6759e679075a9cf2798eb4c924d92461a0ee4dc36a359))
(br 156
(k 6 15 0x34d271b659b3cb709f758ccb069399e999a77971c7c4fab6e71675587599e65aace78fa9e94c5d0f0eb33ce339e3e8ba1f4315b949c639d572b053a82a996eeb39d4b1a657b5b17bc8e7286a30d)
(br 76
(k 7 18 0x679c657cc4911d65bd1c899c69f4a471afad4b0289a534f24e5b99f3714f38d2946d4767d0c38ceb4fc7c9ba3f170d17190345cd138ca123e6e4c69e38d3b23d4f30d1754d1ba188f46c938fc3c66529aeafa4a5272aed32b11b38d9e8ba3e1c68dcc51f879694a65791051d0f67a3e8bd7537cca52d49993669a21e99a96e321edb34487a6f0345ef223e9594399a8cf45f52b45cebcc83ade6a30d)
(k 8 19 0x30d5f54dc71f093b8ec7372feb1a8e479c71321e51c8f93a7e89d842be9ddac859cf8711e9d95ac311f56f6accb4b5d186a3b3e6258447dc72bc8a2e33d1f19e73a3e75a4e9f06da3c73b1a4497abe99a368fa4e75ab447dc65ba369b99f4709f2cdc647a6e8d9a26dc3c39d6336e6e75a37172a268a2f0dbc9e49994f27e4ba9656976e74cc86c9d37858cf25ce314ee78f93f49e3623e99d8dd61c6539a675aa286c7d374cd1ba38eb2ba618eb25d4ba79619995ee74de564f54729eb1cad0d8b81f5b659d3cd313d6db0c71966a74cd1787ca44f95627ca725f0f7193743461c3cbb81898abe9ba87032632b14ea8c35ce26289c0c29ec30d43d9e44d2b4362ed9)))))))))))
(br 82
(br 98
(k 8 15 0xef25d1b2724e51647ce64bcec8b97e6785fce489869c68dc4c3bcd24ba521849186cc407d4a92745922e3133464e69c8a793bccd3958bf23244a3d2b4dca791e44d163ea62e30958c9131b8184652a8f4a51b8b90328298c9c9707b4de4e4bca5de3bc950747504f98a5aa08e332d41566726925e34a523bcd345d124dd171c48917f799c9261a39cd32fc659a689137819cf394a47d90abc4ad1b2ccc31868dc0cef2c8c2185291c61a0ea9118642a3)
(br 108
(br 97
(k 7 13 0xcf14ee339c3cd0f38e6214f4f38c8d9de3e33e26e512e4e91669a26859277988d9364e8d74d73cac658cb4e4bb2374f9e8e725e5639e3e9da2629d1b69c5c8588f29de67188f19dceb31133cd1e958cf4ace745e36a992f03)
(k 8 18 0xb727cb323e97a4e8992f20c8b4dd3b2de36ef1312cd2777c3d0b13720c932771b77c0c5987d22dc61ca9a9d66e19c49439318d8a09d48747d3540b9c22dde72a6681bcc49d1377a0673c5c79a1613199bcd234bd0f42d1f72a3642d0f9a92724f232eca794f1b7788da724ea6f411f533898bb23d1b44e2e2168f2ec458fa53a2f1b81b3c3cd0b46d2744d4129e7e38d4144d0b9a92744d0f42e564ec4ea4e2bd4b89a6ef38b93754d2745d1381b2c4bd194ad37599414bd17a193345e3e5d4ef47d3345d854e55d3e84b9ca9aa9c77d0472ccc94a062ddc75d1755b55d54cb27d9884eb3c9726e71a36b72be26d3))
(br 105
(br 97
(k 6 14 0x10d45d7e24c9145c87a0e56b0a265690d53881c3d36e522626d9e8189b40ca14b93140d0d4654e81146508a12bca39483f9c47b4d4a34e9192ee1aef10d7792e47d5b44d6e8b)
(br 152
(k 7 17 0x26d6323e5bb95473ccad077e649593e56cd48fb954ea98ef33e8213634cd52d5a8859e71b54c8fa1ee3aeda438d3f4dcf3819de5047d4096a99aa62d4a74cdca23e5bb8eba2ecf342e1b590b7ae88da1f353950d0e63499677a1a4fa475d2bd4e26b0f5a90f99ca40aa308faa72d5414cd024ad533cd033beba27e612461b1913747d3f4bdcaaea1b39)
(k 8 18 0x99a169f2cc27d5e3f89f24685a6b0d46d4e5992f1f0a5ca53995859d7f5bcff399e89d4f5298c95e13f291fc9d2be3e4bc5c4f9ca59a2f2f23e8d92697a2e4bbbc9ba7a4be1a8f890a2f374cc59abb3d2ba71c7c97a3e8bc36b246d3f2376b2c28dad5415751726e8d93a71c7ed21d677d7487886d754b3c88fd74e65792ea713d8fa5e87936b54ce5247d0320697c34e39c8e34cd2958440d6a8b917a0a6681091acac2a0a66a8a730d8ccecb1a8e8d9c64cce372881cdd1b0fe4b93672a74e31c68b1024862e45a06aea36719e6d209752e2e59a42579ca81cdc42d47909cb615745f9365dc3472a66e3ac8e32bc7d3945b95eb52f2958c7330819ba1b1710d5b9de71a2d121174ccb54f8b54cdca59917375745749772973574974f96e599170d1ca45b8e720b25738ca3c6cb2a746792f5b92e77a063313)))
(br 97
(br 148
(k 7 15 0x4192f170832756e51c7c8fb2c759434accb48e2e93abc75a7e57a9c0f2eb8fa468ba4ebf17e59cbc72a1a59b3c2fca78b9ca59a570f16e32d3f93a3e20d2e8797e9594f0b087b9506998e54352b1dc7d5792f43d7643cf20fa3cabccf2b51659b8c2563bd2ceb49dca3952b3cc8343c41c9d3a52d734ed1f4bd271bc339164ea0d0f5d946256832fd191ca95c8c5dc3d5eef)
(br 140
(k 7 16 0x7395a9f9d64ba2c9540cb323e87a5e9f9ce5399e7796681a049d838ac68f96aaf8b8af778ef546c259a3c2fd3b819671b1e6459de5999ee3206679173bd0325d029d17614b3bea297ab296d953a5a8a69e677a5e8b9855467659184598ef2c9744ec6a3183a4e9a5230d)
(br 156
(k 7 12 0x79a26e51dd0f1ce989e68193d404594ec491669dcc51e87d4c9ea62b7a742cca767a965f8cf29caf4cde62fdd64ac9b29c8b1dcb373c340cf4ee3e972edca3953326a95a1a24abc912ed2a39c23dca86b3d1687966e3)
(k 8 18 0x4050313179a7667a2e80c6c40637613bc679163f94e3aca747d2e3bd615aa0422dcab09de57a3c4a99e2ec8b729dee31311fc5925d028082ca3d3b26dca9d0a343e067796a3bd2d4c5ca9088b966b1cf5513cd2d4c5211df3ba98ef26c98d4c924049110259964208bf2ccb2e523ea1c853a1033d44c4793aef1de96aeb21b0898c9c98aa291a5b0f4bc2466291a5eef13ab37188325a98a42e53cd011651a8524aa5a912a249d179d9239f923a092197891989661b590cf458eb43c47d17bca271b7289597e569371b8196639521ac9de25cb50ae4b8eea31663bcb3b0d65024849ea6a878b2ef40c9716717d0f2dd7e405034d89795b9426eb2814e89d22c47d4343dca972bdc679))))
(br 95
(br 139
(k 4 8 0xaebcd2139ccb40c81c9c5da06679df13)
(k 8 18 0x79a03031224e89144c7b24cb2e5484b309372966791232bdc6799ce75ce4276069fa1b1921675ca41d4877591b4345738c4f9cc3995443a45763acef126790ee4f976499a486c6477ca473a57394e840d0da7b8c8190eeb1cae7579bc202aec0d531d6e54850dac92744c244deeb9c8aec0cb32550d4e632448bb77d0438d0d5d8f21a5194e8e521e798d29d1e498ca486a7e4ec66661513ad53435764ec653939682610e61a519308ef578ef3c931133544f30d2b279c85355a52b10b4bcef86a424ce6b291139a9e690a6339131aca7275d0477a7e86c653a7d0f293a5610677c34e3758f33ad2e40c673cc7b32ceb57a9c47a1a3cc5b9ce8fa5eeb4dd0f20687c9d310c7137283e9cc9d041bacf34c4cf34a5e81c348f21b1912f75a1e79927294f843e06cb1ec9339cee2748946ca3926a8c35deb5))
(br 93
(k 7 14 0x484e717d272cd0d24259a1a4d52b4356f1f1d69da3693c5c8fa668ca52718ae4ea1a434572762e9f40c91a1a79a42758f381824a1a4ebad034dd1b8babc59ab28ba070f232599132d54145d214c4ef4d66e45ce523303485354e90345d2107d45d039da4e89a24b31314edde99c663620c951f44d8f32ca2f3913345c8b249275aa249c912a8ab319868546170d46d214d441bbd1743e52cf)
(br 101
(k 8 19 0x2528dc7c6f1c645d1f38d169f0f338d4e4191f4349138d6322ea745a3c59906479264f893a051f22e93c351b21a8fa368f45b9c9f8de4f84558d1b4787923d4786adc86a3647d6156d2b4cd194351b23e2e22d3349d311cc22c778ba3c9f435e630622e5686a671f21aa09e695c9dc69b93346c834347993e9194f274dc44d1e28e39d3c919ba3717819174d4e34ac9bc0e1eaf08da3f338696645a2e4adce758eb1e53e27d3757861878811850d8c83eb3c8c91b1743e069d1ce879372751b4a51908f20dd69da26811de2e1ce4799e8fa2c771d68dc661a3cc4d91ee72be4226eaf11b4655f172369ca1acf43e06b526e9984fa6f0b1c651e364ea7286c0d9e1378fa7c4359f033ad5e40d2b8789aa7287acc9c96b0d485cea3)
(k 8 17 0x93a8687a3e9cb8c1ac8350dc68bc0d13252f312786871a6e4948569348c20e3aba43272668fceca72ce5239d171c7039c89740c7196640d0d4e53b3b90d4d9748da16b73c829cba338a747c9d128b14e0ef93a168f50d374ed168bac23c88344a443cd394650f5989aa3c9f43dc64b8779f46f43c9745d064e47d20cf343d361848f13641a7b390a68188f71964103379e61d478fa6921b1945a7440d0d3bcde458fa1c62b6364ec0ca3bbd0d8c871a6e1ae1a599c9034e50d0e393a1a8b1f51220481a37472b501244f224277db652a3112479214fcef1de8cc9de61e70d46e06898831ca77a26894a47951ad422d413948fa8253cd50f71a4223e4eb9453c352179a361ca48b8e2605d458d68ca9d1307d9d916e3274519e71b81a2eaf))))))))
(br 117
(br 140
(br 178
(k 7 16 0x117504a0a44a8a827d29a9c8823485b8b2c14e4fa11754d96812fd239925e93a2e40897b04611a438d2fccaa2c4a472a0ef609765faad4f54ce34a569546b35d1de2671f565413bd7e45d27658ef69c3425f595352b5b4f20d33d30a72d105457918a455932a7dae93a2dc913bc9747c8f50ca732d025bd534e5a2b5)
(br 90
(k 7 17 0xef21cb72fc4364e96832ca72bf2a6893b415662e97ccc4fe4e27d2b8ba5f2913e4ba4e798cac353b276565d92225eaedbc5dc36b25355d4ee524acbb98c7c53a525b96f2c7534a53e11e8fc5de645cb75dcf495a7a4adde978aeaaf2b9fd4440d2b3464e97a3f0112a22951869a23e822c370b39)
(k 8 21 0xe3206af0aa971a28baec5f96e579172dd763126294a6671a7a2b52e58d2d5d98445e528d9c686b04aea96b6a7638d61436b2968ccaf298c7e9a9e9618ba4440ec65d8bb32cb795d4447e6647e7658d534067e8689fc7ce3988236ef45d2b9d96346d274ae7e98c7ce34069a2acaca63334fd0138e5a0e399a5f5917d1d52271cc6ba27e9da2e77976915a49db091b24e97b8c97c04d1a083112ac125e7195679a3668cc468a2ea99e4778958ba467a54c95d744ae3e779cf0d133575959597695a8838ac64eccc98ab31f11b3d256e329b0113b95d442028f38ca760917658a717680a3e8da5679d757e4c53d57541689d4ab754e45797640ac2ac8af2eed21c655143949f5824b92b25abb308b7cac9f25c8fa0677aeea24ad274fd3b4f51f4bcef2c31748893a5eaeb8c57aba4b976ab0fb5345e7385)))
(br 148
(br 138
(k 6 14 0x2ccbf46c4848b6197e65a760af53d0653b0cd312abfc584095e7792a46b0ccb508bf4ed2f59cac8f095a5e93b0cbb77997431472be5685a3636e4e29f5d978a9a9eaecad2746ddf31)
(br 182
(k 6 10 0xef47d3325e9ccad17266a8ab30d11736c97a3f2b3bd862ec7d4b53d5f8af15e41abe96a6717659822ecaf304b4abaa8a5a592642bb2b3bd8665982551de9ea56aecc72a95)
(br 152
(k 7 16 0x15779a033f51c4e95f0d3bc6654baeac25754352d47276d32b16912fcad765649cbb6d85756395ab285b9c80a8e5dc9e1ab52ba52cafd75ce5763e9fa164ad3f3be361c665d1d0193cd4b791f46cadc9f02c69273bd3f52d330f38db098d58d3b4fd33acad214f91ab653a36af96695b9c27d7e27d66ad94e779c7270ef4acd35bcfd3b1865d93e6993f5fc7eba3074f38e5ee5)
(br 62
(k 7 15 0x2d280a5690d344ad4351d0130480de69a22ea5cad79b4cd44366b5120295860a6b9d4072b5d0bb14a020f32b45d3f49d019ad845da7236caa4e6565452d1966d97e8b1965fabc992f2d4a56c14ae1445d912a2c8d2d5d9591f544e32dec693a728092b13e5b9323093abf1023093acb102c13ad949597e47ca74bc83408978a5014a8bf29d276d897afd3eb5)
(br 42
(k 6 13 0x95d34c2af33d5842567193d4adde9529c95a029ea84959b6b5618bcb5271c7c6dc053d609171124bc7ca16993f45d2b22f332bd979528630cef304bb8fa0205de163eb0c5cdb5a90134cef45dcb59)
(br 172
(k 6 13 0x9cc9d1f4bc9ea73174cc32cbb249334e917176ef20a5430cc150e4e266539e74f50d5b5f9c629e53b0cbf48cd377a5e8bb946156572aba4a82557e539972745e1a36d179e85f9764f92b0d45e3eb5)
(k 8 18 0x18d12b4cdca4fc974ae1b6511f53d1751c69a69694e527be92729d179692b36c4ae96a1a670d3bc96a67910ef29e8779b289da8ebcb96bb8158432c69c0cf447d1751d3b1a55dc0e14aea1a52d4323e61a2e95d3495a2e61da55d72ac39514f2bcd332e02869762fccb2ee3e2ee869595f32d172ee7a305392ece52e9431864c94f1f3692b2969faf3014f5614e9611172ce56a7a1a39e862fd85197918fe0447cef2bf033d20cd44b94e13351dca8b5f92b4f4bf57839cac3949faba56bf4e877a16c345d762bc9d65853591545638fa8611fc8d355129b0d5851728e8bd752d7291fc2a7b8120a54508cb256b0afe1a2c29cc3686979794bd432867a29c972ec4aafc9f4bc409424acf63eb5)))))))
(br 156
(br 113
(k 7 17 0x1234ed511a25f8d1aea4261c7c54d2d68cbd2725691855afcb79399d1a63e1de8fb44c349cb72fd3197b940ab6d54d59136fa2ea9a4888a3ee149589594eaf2de4617e61abcbb186978f8971f4cb18665a2e4e17e6196eaf1ce5e55493a5ec332d22950ef4cd2f27cb747c8912f27da275b68d23c8ef47eb2ae8fa57523652422ad3b29eaed1cc38f8559868b28c7993840cb757946699f65f35)
(br 134
(k 7 13 0x5b4792a3594c4a38da692fc5f9a24c9561248926482546b23be622fcd20a727c7968c7d2d23e93c0551aa9d44488fa8fa9348f20691e70b1f4b6b249d2d4ac4145c894888fa5a694cc793e9475f53398ad422f4f4ad864d9012ecef186acc7d474cd7e65a544a8924495615e69ea42547a3696489264793e94f4acab2663cafc57b2c30e3e77ab6d334861c7c95b9cef17e65977272f2c2c5d2335)
(k 8 17 0x2bf015353393a7e79afc2457e65b9ca796665a271713f49d2a2fdca47d2f49da26d8bf36e2649d1377889cbc80a67272629e996e73bea64f5130d132e3e9ea276f8ba3c2629ab45552ec8f89850d31a3a7ad12cc9eb0c4baedde0b3abcb33390e112af2cd2e15515112b54d54e4c515a3b445392e5ab0c68aee3e1464baa6d12ed2d938bb23d5507d565a31f2cd53115689865996b3d8b9ce23e5da54d14844cc99aa6a38fa8b2eca3abd2b855951508b2ecd12bcb38fa067794789cd477a264cca798b957eab)))
(br 76
(br 138
(k 6 14 0x14f39e36479695585f95e7796f694e96a29ea3da753310f351cad98a03412622631b1ccab2756568b0b5509d95a3eaad449111e5593b59)
(br 74
(k 7 14 0x10b545992bc4595ee317e53aac732d50d1c65aaa2968bf86d647791e4fa1a399562fc9f2dcab5a88f2ad5f31077a0643a2caa90e9598486ad57e690bf1e85749ccca4e95c348f12740cce36b8c73609f45644793d03578e6d1)
(br 90
(k 6 18 0x5b90e8ba6ce723c86a2447b0c8092224426aa1a6327a3a5699a3e6912d4d6f2c881d4ce6279544612261a07522c3d25d22988c30d47848a2cef8dafc4e956d3)
(k 8 17 0x27cab224e34acb2a5671e6493a06719514b9795d50147d2b4c555ae8b2a6651e9aaede4b2a5b5150496d642cc8b488a6a7eac8a4f33125aa1a82aea575586afc39a2e8fa9a2ac732dd17aeb4c18ad28684b95e269a457aaa41248da1de579053a3c8af0f4fa12ebf3bca72bc2bed35598b4413e39cc53a1ccfa42d5151c4f9671f3a91f4347d40471a3ea891b43503a3ac6568c134c9d2b47d58d1f80e540d2758fe044bcd347e0227d0da3cc6f247d2f30c2749b38d3e869de81d1c504c334d5d988fb0158c1e57e61ab732166ab46d0d8b807a4ec0547bcafcd348cd4a893a568c13452dbcad21512eb0471da4b4db4ab28239ed25b95e9d434825a41e5a25ba1a752b44d6f28f9b447a74d24bd5112722523a1bbd1744c68a2e539123cc352dac8ac9748d1d48f0fe439c60b214c34ef2ace35392e5791ec334d22e5))))
(br 68
(br 172
(k 7 15 0x4bd3b45c8ba7e93abab09ca4f4e549da2909de8f27a80a86810bf978a7939ce8b8a8a2b434f5deab1a216aaab04bf25490aca5ab45571f24e5b927778aac863ee303ac852d5f97668a2ea08bf3bd5b4ed1749d1f5a8558c6439e65aafd2b0d)
(br 180
(k 8 18 0x4bd2b54eaa0d33ad5515aec843448b34d178996351d5512a93916e38f8a3abea1ac71b12f52ca749da25bb8d5395cd4609765aa5f5115d5956abaa428a97950d2b9ad0449dc72d2c2bca5aa8a3e9092138eaa2d1ca410ef39d1747e6a908e396979456838115d55642a891796a836d034e268fa7ca8a86aba768faec46d0e9da2f2b9a91b2ae2a22d1f1569f204578e645b44ea1a31b126812ac8f2ed6a47e027d)
(br 212
(k 6 16 0x25f5530248a421228bc4c7d47c5dc36f33523e868fa5aa5e4fc8fcd52fbcd448686d57dbcaaa8bc4d2b4050d5866a43561345795aacb412a2aaa83150b55e5565e6364d565285552d5415e6c33d)
(br 220
(k 6 11 0x27aae9b1a09825e6a2552aa68e043a82eafccb2ed174a8956256a0ea96de51772a44204d13a8d15e56a7d09142e7aa8a8315)
(br 182
(k 6 12 0x27abcdd4d14352d14f95a1a8fc85511a2a5a3e23f213450dbcd5438ece8faaa8697d16455bca542fd3b434d32ed1796a3eae86d45cd3156f2e508f47e7a47eab15)
(k 8 18 0x1a2458b72acbb32cda751751525468a2e99916aeb9462702b511e71af25e55d72a7a27c8f47ce53a9554ad1f4f4815ab04aea26a891f485518d91347d564bdc6b08b53955122e5f94e7795122e3ebeaac93a2e779cb1b58477a3ee3bc9542fce33bece2ace3aaa1a53ce32acef45d0d8f904578af1fce34bd174f97680af213557627793bd1f205012a845afccb20490b44a89546d9474adde5552b90902c13a8813bcd123e77de56a2772b555015062a7d14e3e97e7192e11681a56af27c3bd568da56a71de45afce31e70d3a8751b45f95a36de56172843abca727c2e8f65590e79afd2a2562a156ef46c6336c8da550d216479e64a90ebf5a85fa2e7392e75254872d5760fa71a1a7296a3fd2c7325da61174ac6d0327c4396a8f38d9691))))))
(br 60
(br 172
(k 7 15 0x27a8f38c6d1c65fa9ec8a4ebca1a809a20e398a5aa9e6447cf35f9a70d2f32125e77aa6d145eea45c93b4490a5b0daa9d428ea99b6bf17eb7202c3938bf97931435ce44d2f15b4777a2ee50e547857b453a1df3d47d0228e80c9d3b3bd1747d5186ad46d8bf4ed4750ccb819de8f9558ba4315)
(br 138
(k 5 12 0x5b56145c8ba9e9da3f55081cc94b53d5554d474eda3310b739d1b545534ee56a3b0ab0a2f35)
(br 90
(k 7 14 0x8f2052d10da68b08aa8ddd66a51ce528f35b4cc429b0d2849dbc877d344eda6624cec269179585019aa5a5a56153663992629d88146d0da3e2498cf440d444591e4fa0245d1f405a22ab4d2ab355461a7d21aa1a629aa268d898a6a8d93abf30ccb9388b21c632bc9f8fa5e77a7a91)
(k 8 22 0x6a4e9a256de4196d18d979719428093a17334d6352e6b75595554852d869d422f355944ed352dbcb944daf2658ef938752b52d22f55625515853d4792f2a299c7caaad327719025529a40cd1b48739de69a3f4d1c68da5b69728a3a032752d1b58c93a3e858e354c68a768f699a9534ecaf3bc5be3ea3b9485a3e2768e9dcd6ab31113a3aa6a1931435ce2bee546dde97a3e46d2fa783454798b96d28ba42075346ea8fcc472a96551cb69a6ac29eaa2c2896a9b79545894c50daa93d2b6cb6d11e4e877a2ead2746d38dca4d4cb10e6593ee323caa29ce304f378e35396649d0345afcd313a2fe1a369c6cb3aa444fa02bc8af27cb70e36894eb09cf2b40d6351d1713e5b91f435530b29d46e8eaa94d13b9534e024891f8bde66a7d))))
(br 172
(br 90
(k 5 12 0x8b9ce53aac20c9525dde5b94e73996811554a9ca9d1a24e97f1f093afccb3468e3463f0d)
(br 138
(k 5 10 0x22e77a3e4e95ac326cd324298b2c5f9966992f3bd3b45ea659)
(br 178
(k 5 9 0x5452d202aaa1a8f877a755554c8fb8d0d2c9a275)
(br 170
(k 6 13 0x2029792f44d0b98a3e4c5a29edbcbc9cac292745da290d4c8fa6268df44b52a68a436105f96e53b95854864e16e5995ec397927688af8fb8c68a2ea1ac630d4f345179f94f9d88b9a4d196a830d)
(k 8 17 0x989a34d45c98a2e90d74b7ac268cf49eb8ca6aba808bf32c9d98a2f0d21b2d0a6569965faa230c6f45d3a25abf8693d4b50d7196424e97b8d1a4a90215a53a046d256da38e9a96871b0d2d34c93a5abf3461a8b84ce9b79675312624a9df5d0e398cb42757e699a30d45cd2e5262718ef575174852d344d2234950e75ce62c8d35174bd215b57d2632d585cba52028fa7a71aa61cae32cac249d3b45c6986e1448c5f996a7a7668dbd7d38e62a9871d3d5377a2e49d3f2fc9fa4232e4e9d9a52d3451786886a5e71a62598f9314ed2d34517406c375029c8b2ec924ea5ebf32cd13493322c69a16a725e98b44698a3afcef34d164c5a26945dca4845f4e3346623461b274bc98aa6a8a1aef21a599de14f34c853168c7c8fc5eea75)))))
(k 8 15 0x49ce745c4e8e6aacac4c575b094f4c5532aa9aa2f614e845da26097f134b47797e53cc556117aa942a1a4f2b8dd1c3cd034ee62204af46c98a428baaa9d95895a36aabbd2732e871515d28e9dcd4d198c2c73a761568b2ecc12764e30cd154c7d97c045785f8cb4acacad15ed112a40c845f9a650b94ef8d845d475792e51d011fc9753b445395e7792ed330469a7e60ab460916bf5592b53cad1865a8fa4f95645afd3b1f12a688a0a6b2b46d274c5de3954f30c1f55e30a96939a6d1978a6d5425da2938972ad87352aaa7cc63ee3))))))))
(br 137
(br 98
(br 140
(k 5 7 0xf334c6da06cf1b67196a51adc719a69fa06af11e4a9655650317)
(br 76
(k 7 13 0x8f9a667a067323cef38c398d238d1b48964988c218a564892d27248a5b595456a535415452d60c3426c8749c3aa5d9e30c878b92b1ec46c8f22a1c75778ef48b942aa6db8d1b1ccb27d0c333c7f21c8f1cd6a3e88723c7d1cd8295)
(br 156
(k 8 20 0x67a2e5591ec3038b8d863a9e62b96639942249128b0a08aa6f22dc640d3f6793733e2e798ab2dd0d23c55a9e95a1b177788722c4ac34ab2848f61abc379362dd1630986a313e5090622d0e13e43c35474dce322ca11853639986d30951d4aa394be955121c47512a90a1a89acad421d475f9de434aba8295b8c8bc0c47a1aef57845d2aab12a33d1238c34a15a89f112719169b285a66923e12a36abcd3618db34cef4ad3d5a9464ace547e6731146778aa1a6519b6599d4c38684ec7571abcda1d64229a3ab8d3723d2a23caf45cef0db3a9970d4856a910e33bcb32c95640cef24599368591a52a2be4223e97b8cab6996a7d)
(k 8 17 0x1032965acacaac9caacc461a5e679a69fcb4ccd0486a061de911de8b16a459cdca40c7357848b946d205821cda61466995e81997371274ce42819b61474f24d2f4cdca61b8c3cccb579a65194d45d230d2cd6440d5e698bf196b734d1f3bc938e691458534aa96ab2e52b321156579de952b30d0b7399a681257031b677a06679a49092a86a456a20747091679b669b952b998d321b2725c55902a9c0e2e164ab1b67793f2108745cab959e64893e6d204fa89))))
(br 140
(k 8 16 0x40cc3575474bd2b2dc61bbd172825353dcc8a3db5014aed23bd2ba8abc799de71b6416f3749db6619e671902a3a7e38cc377a2ec115d48a8628f4d4f55d988d10cf689df1b13e43a624b86119e7d1c5a25a4615452aab12d4f4795459e4c56e535de8109f4dd63819de8fca8c4ab33d13398868aac7954eb35dd2ad417655afd1749db62ecb3659e62ed3f26e79abd9e5b88f778bb3ccef4096723d593049c9f467a45c61f4d154c33ccb5652a68aac4fd516796e77a044e5de8f5ae1436cfa45c8b2bc4113a6d8da6911ea19665fa445059e5b89d36cb27dcc9890c27d166408fa8ba4424551558db7192fa9d66ba25c992bc8b5cc411a44cb2a7d0af3cccf2049d3c9df5968849cbf2dc8f3e922acd749d19e6591e49d6723d3d77a041f5595587d4093a9cb456b65)
(br 90
(br 76
(k 6 15 0xef0e649d5e8b9dedb0ab4ac9d77a166da06c311f565315461a4e91ebf095ac90d2ac9d34a36254af98b3c6d84c5596da0680a1679c349d47c8f5f99e9116e678e58d95620c731c53ad3)
(br 156
(k 8 19 0x15539565303352b2349a94052298df4a3875254891a7023c857a249d32c791c4951a438b0eb25e489564fa2fd030ced32f23ea02c332d224cd4798c347999e4ba2e5b833cd3814bc3c8d23892b591f465a4531869cc8ba4e81891435de6dd4c2bd33698bf4bcb727d316d8448f248b6d9e36de737077a55864f99e4d9a633cfa33c69cc5a2254d30e24ab4468a6a959f47234cf336d1233c2555e49c5d1f65aac2fd864f99e799de8f)
(br 60
(k 7 14 0x40ce53446dc6c4fa3c811a61469d1cc8f4189d3bd0d40e566648f5955d79a024f9f415e4fa074756ec2274e536d0327cef33ef2690af69a4e819de6d99e23c9f51d011b667b96f33115734ce63bcc333ccb28e4e40469a7e07590cf20317818db3ccef27ccf6264e1b679afccf3990291)
(br 68
(k 8 16 0x4d4679df0d254679de8125aa0da46797e8d8f334e3ea99de3bccf47d561a685adccf36cef4cd025517e678cb2ecd32fc69a7b1f33ce63bc8b47d562dccf3bd0236cab40cef34ccf869a4554bb2fdb6819968f99e698af2eccf47cef558b725cef408bf3bd0336c4a92ecf34d2d30a96d461b591de4d95eaba3c6d9e634cf336d6e5f8ab1a70d7799e478db23c5b91eef07b519b6cf409f421d1f22d5619e459ad1f1f6362edde1e64aa06bf34cbb868ef2bd1e91)
(k 7 13 0xef1e6bf0af699e62c2ab2752f54dde5f93598d1c27d552bc83699e71f16e5fc2c419315752d5552a25aaaa548334c7d2fd3e485414b5311f53acf06795e959b8db244c130c4d9ca48b4c4b922cf32d5633c9f2dcd310ed109740d9e689865ba54cb1264a9f5021f49135296922aaa541c6ab213953a12a4bb3c9392e67a0747186a599669922aac7e1b59)))))
(br 114
(br 76
(k 8 18 0x1864eabc4e9568dbbcb30ea5692a4eb3c0eaaea664a912e357a5a5989d0da3aa5ca32549b2bd9e16636b3c8726caf6988323c4591e711e46115e6d2728da5aad2558660db49f1166992e9695e27eaede5692749512e3c93a9f84bb8cab2748769ce48da1b2d6785a4ea4ad3456cd5a21746d609a425eaab8d5e1c64eabd865989b90e719864d8f6af0da2e8ea9728c1d506568d2479669d6791725d2f09b2b59f37274e32cda650ca1d2d3f0cf51c8934673270e361cbddf590cf2bcb2808821de9b2cc33c3a8f2e82bca33bd354d9c620a5acf304ea46877a6c973682c8c35149d014b48d45d5a91)
(br 72
(k 7 14 0x4cd9e779bcd30831b5332bcdb93a061652ec32de9baa686a02b0c5c49d1751d7e699de8b030ccc4793a8db0d9e579de2bd164d4f38bb644cc4f92643a2c6d9df173cd7e5984bafcef6184d8ef3312e71abac32c29bc5d9e791173bcf35f9a64dc2372740cba3a95a369bd9e89)
(br 139
(k 7 13 0x2f9869fa5e8f88691a9b2849d5787347c9d2ed3e137374357ed315e4f91f5fbcc272af272d3a3a3e6cbbc186569365fce535808bf99b6c20c6da06559cd2e2bd2a2ecab1ecaf4e89d255862ce4ee8686b4c1fda69392e579ed3626d1ecf)
(br 153
(k 6 16 0x304d13654723cc34bc2b5312b298cdd3f6d92649d8697a8ebf34c39a8e4c55e9f4ec59ce32cd2a408f2418e31ed1e4f94634ca36193751d3f49d363655e23d0d1a512cf19e9d9a71f)
(k 8 17 0x6dafcb33bca31662bd464d91ecf043a8cab13f418ee9727c6ca541d53521caa8913f2ed2e4f956691463da7e9b679a613a40a8cab24c50a4eac92398a6dde47cef40cd35f8a989526d9e4e5354c65e2bb2f519268fb8c9aa628fb4cbf13a5593991a4eef57b4449d03578af15ebb7796615f4390624d5ee340d7e4d5431ecbf6d8ef47da68b1274bdc68192f4fdb6559e626291a4e41a5ea8d643fa968193b13aab5d8e34348f2ad1669ce4a309d23e8e719e5de12a4daec2ce4e8da069d1034e9e48fa4e8da5e1dcbf23e06974fc4d8ad4eb4c56a7e3592e4d91ea36789728c34a625fac2958a3c9d2f7185d48ccf4bd0355a5455a3419c7b4192740ce24a8d29d0f655a3d5ec3)))))
(br 178
(br 154
(k 7 12 0x1d456a82aab64c2ce45fa246c9129f93f4ad55b4989a59554cd4752d3f45e721c6bf344c332cdb22e9ba3ed31966883d1153969a2702690d3404756f512cc828c81a74eb814c8c20d171e7501614890e349d53bcaaac2e06720d501584f27d06a156d332cc326ecf11e6599e756c8db2fccb30ecf4487515a51927be8fa22d7d44aad6f54e7233c5f93a3eb4d3291)
(k 8 16 0x9727c990cb8b8de459325cc81d1cef3ea743be828ba5ad9116ac9e49c8f245c8b349b27792212e77b4cd94c9b40792465b794498152ca0aaea9916a5a6e9fcb551ac9b225a6caa2cf4cc34606f21a65b9c723ac8c0de4bcda69a25e99a4e9fd6569a09b2566a25ccb98e3ced66735d04b91651d6569448c23c8ef45db25a45918477a2ed93e83e8c2aeb6522812f2c4a826c844abcbf26f43286720b36d2641c739b6a1ad92085943441204264cb2ec835790e4da7471a4e9bac2408399c79d9ca1ad933a9e9e6b25a4ccad2248e36cd043c94230cf4d21973919e5fa06799de27cbf2ce72990e39cb6461224fad1))
(br 154
(br 156
(k 7 12 0xa6895b8eab273bca1acf471de81c5c3d9df1f16f1562ea89518f8e3a3b4c719de8f91747da634cdb23f7d17e4bd3b51d1f579a6e31554e95e69ac70dd49a4646aa45d5561547b492733c95bbd0322ea8a3e5b9c6a3b4f027d1b640445d475fde4b7a66aeafa8955836ef36f17947f5280df53a2a2db32c8ba5ed386aa691)
(br 76
(k 7 15 0x274399d457a544f903a3a0256a5638d1b699862c661e669a18769aa875ae8c12bd2b3105d27c9d2b57e6884d9de5f9d49d699862bd2a691915544faaa80de53a4c47b21a3d13ac10d32fd3a50da4ea27d2b4045f98257473699d7320f4730da3f8e6c14a9f436d7e1dc9b678bf1f5a691)
(br 68
(k 8 15 0x3bc22a3ed3304a3283691a62ded336c554cf2de8f696a51f8b9690eb616153d2c2a5ea50168a661462bc875d8e6d109f579a639a2d550d336e6eb7ac317bc9546d9de174719de55578b74351f3bcda2ec6d4b88b25cc08f48ba1a559de6d15e5d2b5a61d4ad5a582691a677897a3e77aed4ba8a42574ef608f22fe8f8db4eccfaaac35d0aad12b68fc5c8ba3e38d035791622d1f69946609d4cad06d21a671aec6057623d534fac25515e6d855698e634cdb45946117b5609d6f27d0db5792e24edb4357e8f91f4dd1b435a6126bb2fdde12a6f6797917e679d4c2bbd0d47cfa91)
(k 8 17 0xdb34cef0bf699532748f779874726e1df4193a5eaa986e315d699871f1a66dc2c6192b52da216e5fb8d3733c9f1cd1723c8b9a29d3e861d84d1348699d4a393e809549d0d352e8e4f8aa809f6f25a45e4fb5d28e56a56d10cb51cad33ed2c39893117e67966989d455489e45ba8e45cef9594130eaa33cef569275450352c5796e8b9de4d9a6bb1a25ba2e77ab55522e77a072b2a84a90268916e315ad345d033bcd22dce33bcaf28e56a56d127e8b19e77d7495b0e6222ebf28240cde618d38bb3caf282a7a2eaebbd22d9))))
(br 194
(k 8 21 0x1a795245535745872a939171f6f2891819b9c6468fa51d3bb0aa769117d48ab4ed53c08fb3924e5daa634cc354cef1f67359364718450f7793442bc8d68af23915e5b8aaaa94347d5524966411846d90e6599e6184597e3dd64cf71966720b78b92d3bc39a02af6895468a5c3455e5ba2d120aa33a3e79906718b255c5b20c6747abc19f171bcd1579cc559c6399b423d5e7796e8b116968ef30ce3164251b6799de8f578da971799c984d20b29f85d22f3339584693e89757445852bb15e5922e778ab38cbe8ba8f1f55f3917689488cf2bce324e91a56ef6c83ecdc9ea669da5e5bb8c77b649996e719de40a258207d7183d9ba06478e6af0824fb053295)
(br 170
(br 76
(k 5 10 0xbf33cd345c5455e6c8af25d1b575514fd4167c3460927304b724e95b0d5e2bce607a6cabd9e95)
(k 8 17 0x50436c838b986a0d6434cdb8ba82a79414b5c615f176798b36d8634c4893f790db34e2e509d4f25043ad3ccf19e5e5a7174487799f4f45c959b656b0ed25054f1c66d9a6c327b1722ea0afa61b3e732119e8b9270eb31b495146ce34f52f4fd7dbc898aad531b6e39cd74c4aa25f89248867aba41116309a42ff021de9d2c9127d17e6d996919c848a8f1753d41ac86922e71946a7d648ba44f30d0c332ccf90885a028fab654d0da3a2f275bd6922f63122a0cfc859c667d2eb25f4af2dcbb545371175d89d61a4edb08b1bc7d5757e16e93abc9761b8c49d4b71976cb21a989215757653c7d30d1757b3e7232cb70bf49db665c5c6f22ecf44a54a098613fa7bbc77cad2a09571956ef204b3ae89cb2b5d32a8599f4f30e1ad9))
(k 8 17 0xef53d2115e27ac332d3b6f27eb3a4232e073720677aba9eb8c98c345645b5798623cf32d23d98699a2ebb2a861c0c55a3671aecda0dacf23cbf32cf32568baece636ccb2dcf317e7796ebb4590127cef3cd2b1de8ba569093e96a36bb43446ce35d9b52e243473cc8b9de98aecc32b5012429588b30db68b93177da53a2568fa5e98aba96aecc2690a3ac70367a7e8f9e67195e4bd274c5de3be5628e95cf62e869175465ad908b2a8cf32cef3cece36c6d9e6af3bd1ba185d956f28f8698690d60a24459312027993f272564fc0c679cd5e40c7191eef27d8299)))))))))
(br 152
(br 154
(br 148
(k 7 15 0xcb3bc3ea02e30cf2fcbb858db29ce7146cb2ccbb38e1e43e5633e364ad3f46dde43d1b69a6c43d9e6992b7385f8bf4b8b32fccb5bc3c87aa65dc9ce76d90f2fd1f33dc653d0d77b0c2bb2b779690d3aead32b38e1e93a8617e5dc3cd33be36af)
(br 76
(k 7 12 0x46c9f15a5a9464b93a86c2c2447d50caf67887b0d7e9bc0c5f99e43cb54363668a5643586ef24e95a36859378790126f0fbc885b0cadb4b6c26e6e2bd3a454ad8da165587327d372369b2ad6a2fd22d31a2237795555713f69574379d55e34d0330536304d92bd86e3)
(br 108
(k 7 14 0x1035fd049f344cb29c8794e5597e2ad0d46dde6991b2eca72adce42cef49d0f2fd4334d9e9b196156cf15647b9c87d7516206cf23695b9c26d3d81a9695a36a7bbe8220693aaccb46c739cc8f4354e9124e9fa5e3be368799629da66792b2accf49dceaf12747c87719a68692a21e06738b9b8d0b34d03a690334ce342d5612b819970f9d89543c87a069d4359ec3)
(k 8 16 0x2d70338d6358443b070f0679877581a174746c87b07432c2859c68dcf41966997e8721b8313acfbad2d530e354e4f5f24ea9a3643d1f1a31bbad342fa8f85a5ea5abe77a1e8f9a619eafc3cad3963633d5f71d7473a06879c67787332c81a76879ce5fc54819cf470fa4e897d554727d3b3cb8c71c7d5e36ce30ef719ce6591569a1c6d9c6a3a5e699df831ce5fa16ab21f3b4d9154fd1f17e8fc2c4e90339d0bb0aa74728ebd996e31b671a0677cec779c685aad860ef4e9c656b0c739de4f9ca8da6c81abd9f69))))
(br 170
(br 174
(k 6 11 0xdb8d9dead89971ac33b2976b23eb7ab69fa024fcd385d4c799a62a70b3cce73bd1e3cc85b9d562bc8b345c62ad4f655cad90ef39d2f5f53b558d33cea6879872bc8fa4f63114d3395c739)
(br 64
(k 6 10 0x22a629c6c32cea9dac3cad48ad0449dde739e630cb553e1ee513749dca8f8ea5ab444d93a2c8fa8a92a3a96a1a2692364ae1e2edde5be3ec32d5cb69)
(k 8 18 0x1e72b33c5dbbc504ea61afb3f62479a1f3926e1b677a44d213f3f3bdb2364b54cf0438d5e6996a3cd533bd3f10f46d9e48dde4ad3f49c93799a61d55371a6cc30399f4abcaafa8a897aa655b8cea4a99eaf6c895e84b3a7a97ee4c327eb5a8e2bd159d927a998679da4f21c6af34c3a9e485ad7123725d2b49d5f4579d4678af6ca55321a44d95e791b25d96943d3f579d44fd2354cbb2bcef6c9329510b33d1f49cf2b5ac96f2ad37156db3cc4fdde93d4c568fa4e9274bd2b54ceae39cb4434d3f54cef619e65bd9e6d96a28e2eb0c2eb44b7a8f4f2d5533484997e9fb0cd129d87186538c32bd614a8c34e9a34d2eac8d3c4bd2d49dc63bcab33ce7b7ac24eccf5ed4f8d94f9fe544be3693a7ebad05b249d3b1c72336ce70e348ef669a769bace9fc3c8797693aa6f3ac8ef3cd1f0ba97b8e72e5)))
(br 98
(k 8 17 0x256068f9de7184f9e7995049186abc245026649186ad429a912dc7d26d02c10cf819e66992740d2f718e353ddee51365f982284755790320697a1f2b3bd2a254755a88195e77a3e8b12ac32d5cb691861023e8d2369a671a6d823bd1525677a555e518c312b24ad2955a8af28c69ad53f3061a605593024a999ac9a493a9669a665bcd3bcac24972ca423d221849f23c911b639609565a8911842dd361d522c1206b4ad5022450339c3ea5aaf3690338ccf3cce786c643bd0f1de95a9a9ea5ab54a9a629e45244819e7794cc534bf819deb534ca386838cd32bcc3bc8e2a9669de559348734d5a453869a6e6661db5cb390c24f9225b939244ef5a98239c1861e80a5ac321cc14a9a699)
(br 114
(br 148
(k 7 14 0x1e636c95d3c9ba1ea72d48794e95ccd3623699a56e734ca7ace95c3c879465da3e95bbc8f8e64bb8cdb619332d4c329d2b234d35bd5f4d5a4798999e6bf30477aecd31ce5dad5362f2cca46791ce719a6879de2ecd34190f99a34799de6da5473ad5864cc79d3469a347794e752d55f5d)
(br 156
(k 7 13 0x5e75b274ed234ac4dd27ada8e80a3eb78579b6619cf2319e619ceb7cccaf9e671adf2747ef226671e66b34d14e47ce75666657c48dde9b1c669abda223e9d2b4954bd876d095c35ce97ade77a3e11e5094eaf28c9b2b5c75d)
(br 180
(k 6 13 0x3bce336ce733c68a9e101ba9e54e4eebb0f1ce559b6b514f5053b8dac2a3ab246d2f1ccbb7189d9e4692ac8d0d26da54b5ae8ef47eda33cacc3ce396b0c1c6679a606798e32755d87a3eaf)
(br 172
(k 8 18 0x61976bf10e45abc244b750caf939a6a5aba56b3d2f4dc0b59ba7e55afcbb6d9a649d86a390151e5e9d8e313a2e96a910f24eb0caf67c0c71a1aa3826d9e539825dabe5595ee354e4e9f8919bbcc51cbb2accf819b649de63cccf30cbb17eb0abe669785aa8e5d9867999f0d4dd5391b9c504a9d2e4eaf857c0e6e9d8b6aeb272a74b9195b4ee5e25f759f96f2bee34bebaef0d130dc61c6ccc0c52d4f719a69ddec6ca6f3fba94f23ca758537186e3a68689a661a5ee34eebb0f)
(br 196
(k 2 3 0x54e976d)
(br 212
(k 5 11 0x1379ddd440d0dab91f30d5b6364e186bfa590399ac643d3329e71a6f033bede3bd274d)
(br 52
(k 7 15 0x13357d4fc1aceb79575bd2743d6352f023cce79696352d7357f4a504c33471b4d103998e347d865be9e688f338e837511b2bd2b4be8239e6620677a6caf6889d1b4e34bd1f61db43be9a23c5dc0d1f3ccea56a1f5d09b4ee66689794ed864cd1f21d2b53cef304b5344b71365bb4cbc96a7793ac3a6836cea56de6ba79)
(br 44
(k 6 12 0x17679b6454d4fa6aba7184cdce79a1e71d3446d756d6cb0c1b36d5745a1b35d468ba0a6459749d21a7193a39d7e1dd3b67b669a9115d4b5c68799e739e6af)
(br 108
(k 8 20 0xcf2bc871d53b16f52d33ca9634cccadbc4a91a4e93338881d9d8626cc357cf21e52379cc822e36bf4ad4723e9130caf16f57f06adc9c30d2bc1c3d6307528c9d4dabe50522389874bc092743d031e4959c693abe57a3e87e07220819d48d688719d49da0a1e53a6c4eb0c585ce910ef3cca793a1eafc6d345d96e799ce5bd9e40d3334d7e4992b4fd472dd2334ccf4ecf343ce34bd1f618c33bcd32decf0e32acba4693a4fd3343c8b25ceabf13a46a4d224cd3b4bd3f0e70f57dd40d3b3de69a46cf334ce32770fb0cb4799ce3bce74da3e1debf34c3a93e4e94e56b3d2229cd157830a54ca9b5876d21e6984d619534fd1f34c9379a5e9d956af96f43922578e21e671a1e9b1ce67a1e79abc22d7e67a44ea19e911c55a3cc81a4667a768f9de4ed1f799847143d2b5d)
(k 6 11 0xe33cc8794e799de719a651dce43d2339c56d759e9b05f9d6da1bca7ae8879e6a3afd1fa68ef47d6a26ce31749d2d4ad6789769a4447d4fa684e9a28dd357791a7e5868ea99c6c3))))))))))
(br 90
(br 104
(k 6 11 0x43d475349f26e5d99ea38db4bc9f33cd385a3f69102868ef47c3ac0cf3591472edde2fcbb81a1f1919e4f57d455de8fa1f39)
(k 8 19 0x3bcdb8d89f479e4308e25b8f232cdb3ac64a9ce44f99e18269a6caf24cbb6dca48a830d1fb4a332b43d018d826caf878e79594edb1a69f948ef27d2947a724517d7144ea4483818ab6da3e77aa68aaba4552d576d22a655a6f034ad1f13d5593a47bbe7219f1b19e8f9cc77aac8f2763215d4561e4f94e5db6c42c69ae95d3067aa6cae52175694e4c1139ae9853295049a39b669ac634d222c2aca9b6319e698cf34eb301207473c9769590b1851b30cc136ccf4c8bb4fd2f4ac4ce02b197695c2cd3949038c8bec0c819a7a55667217e5dd1ddf0d065a2b03489866dabaa9a3e455de86865aa66da3e77a1a69a44c33c833cef34b0ed214781b3cb72066da570f122608f243a8e9ead2ef2d31f8c84ae1e8f91e67b0e5281))
(br 138
(br 104
(k 6 13 0x176cf40cef25cdb21e6c936d328c6793eaf90e4b95a26cea790ef33e6e8d91e6c956af0ef2295a3aa7495a6e42e8e4f95a4de1e236a09f4236efb4a06592b4791d53a99153bea7a40edb39)
(k 8 16 0x12b0cb33e06778a0afd3d6d89d95abc46e06a990f6d89d77b0c73aa6518e7659766995e32cd34f8cb2ec9ca76c36d84c96d54e52b08991f4a355b0dde30cbb32e066d0779555e4e848987032c29ecfcaf2362bd572b2365591eef6c90b2a6579b677a3c1a48a3ea74148faabac8a997eac9237d2ed6d9c8ef4acbb30c6130477db6522b294adac12ac6ca564fa72558daaf4ca542be066d9de2ccaf1cf2b4bd0b36cd315e5d9a665c0cefa981de952bdb28f43ec25a45f9766599e69a0677b6499558ad53c579a65dda4918d8bf2eccb27caf166cf34c5d8a732d5edb13eef94d746d887b0da64e81ab0cf2156c32dcbb0db73d4cd347c1e50f4d93a45a7ab0a9eefac869a6c6d99e11d4f77b0e5281))
(br 186
(br 42
(k 7 16 0x36cef06797eaf818d9958a125cbf2748f4fd2b29d3d6d8af7796426c618c922304613ca043e9031cdb23c85647d8197f6960481ade95a365f9e47199e9fb655ed10f3578a736cbea0369348beaec9d186324658246c7399e734ac9d2ac6899e9fabdb2232db4acef48a54b08a6a44c112b2bd965f97624582689d63238cab4fd1f3bcd1256b35d)
(br 74
(k 7 13 0xb7cfc5bd375cf32b4c0cef57448c3440516618cb30d5e18697c0d5d5d9228f9a24051f1474ecab81a3e95aec9db49a467a1a3bd76b49733bcc223f374ad0d609033bcd14ec6457aba26e57956f339d1b9f82fdce65c6d6f9585da968591e8db9e1a09d4ae1e5fb0e064349d2ac5da44af77b64679de3bcc36a5a25f8bfacad2116c32bdb21b7374ac77c358299)
(k 8 15 0x57c64579829912257b65011c655d6432cc1959b62edde4c91915ed940499566ba6d15d81a562fdde4f5591c68da5e9b92f3cd7f031b679cfc6dcac5f976ef1c69fa375d57964458f338d3351d5e6c89b136564994654e9b9b2af67959464d939d962aea6a444895e99b64a38b3595dc346649d1964e99e91122c18c848a565ba8c48b04f23047d506d2810611a45f90f679ded90736c96917e678d41d3ca753621ee32fc87b6c41ab29fbbc6da761f4bfb4ab28c8cf2fcdb3cc0d5ed1)))
(k 8 22 0xc34b4db3bc80a56a3a3e779e636abc77a74879e68f8db1e64f8ee298aa25ac324c0d3a1163e9870347d76ae9de5bd3704395e73a5ea394f6f12257cdf3303199becfc73a3f3d3bd5d2c8af12259869a3591de46d2d48ad24b51b619470f347d7e6599e4f58697a455e10f8dcf4aeccd1f51c79c3583191e68d85fa2d6f17e9d2ad1b8195e43ca595ef32dea5cf52d9f96f2bc79aaeba3cc5fb9e562ec4d93eab1226895e8f275de33caf23695b9cef86b6445a56778c39f9b636cc0cac9f434ef4e89b27c61b6d0d0c31493eef60853b6c61cad0d1824e986ef57ca46191626c47a1ac31cd824ac5fbcc95bbc8798268ad267c0d5e99))))))))
(br 157
(br 72
(br 140
(k 7 12 0x32ca749d1f4344fd33be97d436b2c4ac24ad3fa891f33d3f186ef45c59a3f0fba843d3749efb592ea77d8477d4539c2a5447d17ac8e343561a68af436a29e917a0a72c52068f9dea0985618db2ad1b40cef2752a53533505395461ab5)
(k 8 19 0x2d515314e54344aaaa629c6869cb011214cd414f5554b5754352a19695434ea4356a62d842a671b0c9f33cbeabc9d32c619970d4a98a3bd3722e699470d7289d8a96434cf347ccf1ce6e1ac7d314e547e364acd332d1f5584b94edb47ccf3ccb53151e0faab46c8f315de12a7298a6f19647a9c81a3e7d71a1a890ea8a96a72886ac2aa9d4b0a02b51de80a1ae5456b27905d1b4cea02752b49d4b5ca8a96a628c54b61a991864352b4fd0b43d0333d17176ef4a8af27cd345c7190f57b0ccf7297547da92bb55434e53a9032baa7bbe6a3ce2ad911e3bd1f559014e90347c4498aef32cf386847d2a3aaba44a035523e77b15c739))
(br 140
(k 8 16 0x10d45d363bd2b2dd86bb0696ca5c77a069fa2e14ea393e94db61ac129a43517acac24cd01586829e94743d2ba8abc32d174d82beda6ccb5595461a2d23cd65414f5a222f0d59d1f14db6ace8f954b6a1e47d0f5a56fa6a8243ea2b09f4b4ace86a3e691333cce3c5a3e86ac3594add41dec328659a6d760ef94da477b6477d4539578db4fcef40d1760e14a0a52176cf32c8da52c312a9b2bcbaa82d1caa1a10294b0c9b2bc779966d8d2953450dac8c325aaca52a093ea8a730d2d2a89829ca545a479a6a72a0b44fab509baca7226cd3348539a65196a9b4e4fa34ca3619174355ec5)
(br 97
(k 8 18 0x25d3d4552b29e3ef30bb2b4f350e4e2b4bb3ce3e9191f32d438db3c59a7e9ecbc0ee1dde699adc79a9e3e4ad3d97b4c27e8ad3cb7a7e45cad3d8fa4eaf2566290d24653b94c554d2b4d55e25cbb4acc5121344949332b4a8d12ad332ee6a629275b5234cdcaaf8f91b47cbb4e52b2bcc59781dd2a3e8f24cabc72a6a9d2cd9ee310d97a569fb6c5667a95a1a4cd159cc5ca793659a5e3649aa9cb326e1a564d94d67a4be570309aaaa7298adb2b303a78d92a6b0a5f593146594e5998b299e8accf6862cce554e3e585530d35b94e4392f2995c3c97a568fa9e7182bce34f4b2951c697aa2b0b94c52d6b2395354f4e33c89d38d0d4c89d15baa92b5466a5a98a72aad5315e4e96a69c3457a5ea591f4bd2b5db8e7221eaf274c12b2d4aae938a59a75953ca786abab0b949594f4f4c187a9693a1b3531652ef)
(br 87
(br 108
(k 6 15 0x20da32b23c938c191a664cc99b063ee312b4d48f8f88fb447d53ddebb4bc2edde9fc6c5dc5c4d9061d4fa53a2ed31334de3e53a4ecb176699970f454cf08b9591b275de7291ef3)
(br 148
(k 5 12 0x24eaeb952b47c9e8a72d4d3314e54f63e93bcd1b25672c3c3949ecd523609a653ce334d8aef)
(br 156
(k 6 16 0x21b2d4cd155f69e9fc0d23554394cba198a4ae0679c9d2f1551a2a79a6a8a66aecd4e5315c71f286a7a0662a66a3aa68fc5c26aaab8c5555671aba5b91e53c7d47688e362bbd0f)
(br 76
(k 6 9 0x15151d1f21e8d9de8fb4ccf12a49d039a9cae33cc79a1e47eea38eaa38cf33bc9d7296a136e54f4b569a2b59)
(br 60
(k 6 13 0x10346d1f3bcf323cb4a66e316a1de879824fa07352d6d28a9f48f9c680a2a691693bcea40d3d8adb44351268ac251d514cd1f4f5015a8e3aaa2b59)
(br 172
(k 7 15 0x71d0c8ba8e87cdcc2cf50121e53a2f1f23e8b9df0d27a96a4277983a5077a1ec2e766e798d145e3e53d3734cef575173461b750f334ccba3aa299a3e9ea02b51de5b99e7199679a02c5147545de679b6879e613ad129dc699a0245d0f40533b0b9477a3e9e91f71d54555474fd2747d564ea4315)
(k 8 19 0x699769599f0314e50936629071b32c5a66e8dc3c4056943db68f47c23eab23d1b50551316d2ef23647bcc3bc9aaaa80a8296b44aa62a66e318a5ac349a9de8698a7296a6093545479ad4e59094329d4f0d33166e95c0ccb1154d54d51d4f32e6f0f20680c6c4050f6da3d1f3cc47d415591f3051e62a36ef12d4d5a253975a098ae3b49a48fb0a4b4a7d06eaaa98a72a2a0bb27ce59ba56db0cf81a36ad98ad332c62b8cf347c4a98aaabbed36d0cf47e2e5aa74718c13461e798c5778bb27c68a9ea9c3c4f94e5a95b69c0c4a9130121e81a8f2b47c81a3ee31352d512ef276d27d)))))))
(br 62
(k 7 14 0x95bcd0316679a1e81b3c519b24e94e6798ae33bc1bd6e4f8f387a0697a2e13a51adca727db613e6ca47372acf346c9d435a625e62adc9f34dc64dd3938d0d21aa3274bb3659e2aaaeb0a86b6539224991e4b493a9c933354a455a366dad5de9b)
(k 8 21 0x8d92ef352c485014ad5f79c9c5b9e73f4bc59a6e79855d7651a96b190d4064e25aa0c367f0b2b3331469fc8c80a871b4db3c4d53f6799695c3d1719e62a2f032029ea569b93f49de6818e52d45666f5726f152524c9264fcae1edb1e621acf4fc50cb34f92e9fa73038b85acdd5346d434e49d4a48ba669cb14a12cc2ce6e4ea535987b4ca7a5e4acbb50d5f23d2f3164e2744bd464ea6cd36793ee31c6599391326c8d19c9d435891b3cbb264c18694259b9529139aa9321a61a45c9359a545091e9c96686a9e4e4b38bcd4a8a7ab54dbbc32e16a18b54acd1799de344c52edc71f))))))
(br 97
(br 140
(k 8 18 0x10312299c9c656ba43d0151e4e81903436a250d539c90311e86c9d22af14d50551574fa4b53d5452252d1b36cef40edac11ce799b68ba064f5de3bd0d4ad1f1b74393aec96a82a6a7248a5c1b71b54d29176a8a730dd18959df295850d5d539c4d3c4b57d4bd1f435222c31748cdb544a0a5ea7bbd03435765f52960d64a8893db5594b69a9d0db40d5e123394f5de3ccef23d6e3bcdb4cd1f4e5294364e22e86bcc86a9a3ec0c8ba9adb3be9e13b5336cbaa5b6115e5f99e699b729436b2b52ba408ee5748181953585de204ef4e5b76519e4ba7e6d94f58e068684ac0d0d579466991f39d1738eb2c5)
(br 172
(br 134
(k 8 19 0x12915f2140d2f2073f50448cb4a1a5ea0a7e9691f9c92d48d326cd5490a5aa8dd44797628e4794e48c9d5b77a2ea892722caf28c57b3cbb9192f245a645d276d893c8c4b53993a2cbb25dc64fc9cc9c5faa32d4be0617e4d94e9692317485e649d4313aa6a86cf85b9412539938bf546069092e2a290a5a95579a6519213cd2d4e49948b1442cd33bd1f40c819de8fbccd4ce4d25f5221226940881a72690e551244fab5)
(br 143
(k 7 17 0x99dbc8b1dcab29f532965aca4d32b4c52669199e65976a59a71718aa3c2d0f2464e5294bcee4e52956a7aef0ef4853a3ccef43ea625d399498ab312954d2f53d4752c97d55394a849d5e5da55de59aca62b8c2bc972049d4aacad1)
(br 158
(k 7 15 0x96a5e77e556511f1524679d54c512279899b6d033ce2a48d2f36d6a968ef32cdb3ceaa204db276ca2458b530f334cbb8b915594c52d6069196f4bcbb77a16ab22ab298a1b65f96715594c53466696d8448c97c292f42eaab298ae31b658cb34fcc121f952d50b4a98b29)
(k 8 18 0x24ea7abcbf1274aa72b298ae70af314db939ce49d39a59772324f2f42c729a30f2829fa7252ce30ab29c8f2b49d1e6c2a98db25457b956511657b15c727a1848ec2a9d0e2e29aa8d0d3f4e61e24f4355d5d143728c8ac3438aa74a1b043953945686af28c8bb4c45e86bb43e521762ee5271d0e5e27606ef21e85aba79a0653c79c9d3343d2fa98a9967414cd02a197d3cd175d4b5455395553a153a1acf274bcd142d2340d56345151e50fb08e52ed5336d5d4cd2f1cb39719334e69a19ea3a5e939a671a1687b94ab94352d393cefaa9a54be8fab55765301))))
(br 182
(br 148
(k 6 17 0x23ebb2869ea5a5fab6f32b53954d1736c73a46998e745ec72b2ba96c3430523938c124e9eabd514af2aef22e4b55186a42778ef519a6c5146699036502b4bf1e4c1a1a8f2734ddf15)
(k 8 18 0x155979cabec8462a0685857a0685a54e5316574d256779ca62d0453dca62cb4779b63bd1f24e979de67a3f7d4e85192ec55548ac84b33455d1de81a54e5558519a6c5284349569d554911de81922951f61a4bcb1a4f1f48d5d12d57a4648e1495a4277a46c559493a3e23d5ea58ef5d84a9264e95b1f48d164bb95c7391a68b92b38cef1c6a8a5cd328c3bd06478cf38caf23ce24e4c2488d29d116969a648ab4b489d1a4ab9caa22ce5a25a4bde5226d7296929f3949e2a272969a46d9de93a3691a56af2d2968fac14aa64779b68ba9ac4a7213b398a92d5343bd4747d3a23e9d25dc739729e426697c35394f4a69964ccacd133d17256f342c93a2e9cc0d7d4aaca25a97a2f0d1e669a0685cac4ad3334e9aaea731f72a2ad9))
(br 72
(k 8 18 0x13554c8baab4d0d33cdca59a2f1f13aef16b3d07990e4bcb55d72b8c4bdca10baad34ab1a665c5cf3958bca96b1aa34d5745e69b554d5178f94f20685c9d2d06b354bd17868e3207639e93d555418ab649a834de61a21a779c69a96479077d3caf38ef2166534ace32c9853bce34349b554825d1014fef2a8a6a3ca5aad15e95882b519e578791650147a741def25e55a545554d4b26d728fa3958a8aa6436cef20277d4d1e4d4aac549aa7ab51b679a2ea6a7a954e83ea02b5254c58691f4350312a869053d4051555896a022474daaa54c5595c739)
(br 62
(k 8 21 0x858c12764f2b18ae329a9f8b52764f1f0c24b53a5a98a8ad3c4e983010b5479a64ad0147d3a1b495077779ce53966254c52d4b3938e50355893aa299a0735155d4872b58682accf9aabc8b11f2ae6a9d594c571ce42de9096429a68b1966baa898247d0f21e8fa174f3bc8fa1a80ac3279a8ef42d0f4ac968695798295c289d0a45928eca43458dce859e636cbf2bcf314cad015a8b528d8a26aaed3c50ec2c896f2cd21a7cae2b2905fb8ccf3bd034e95e40d466988f2ac9d46d554e5298a8732029ca56558d6af4a98a991b6739de81821d1793a524ccac68a2f1f3bd014e5034e9164052b609615192b40457946c4d55392a851ca51b2748f47d014e5558a9a64ad0311ea9abaef405395a9e41668bc7c4a55d265ce79a162ee4f2b10ba6a5a28f4d4beaaa8a730d40d2ab2894a732b40e2ad9)
(br 192
(br 76
(k 7 14 0x2069d1a68f9de691561c7014ac9cc7c8d9565551f71904ba5688312e579c4b327281984694e8dae510134a522aa451a53a568db1513a5597e4da5247ad40d329504ef23cab38dcac51c65587f6c91b38cef4a5822ac3b5796a0b655b94a7a46819de93a56af2d4d295)
(br 108
(k 7 13 0x1a219e69c3d4f9aa064e62f3d22e3cc73c5e9f2b0b34a52b4a9397287332d390bb5cdc673a6667d3e6a8aa2f1f0c19cf354563e38d0b43e568ba07270e734ccf40cbb9a9039c91a49d3933d034a9354e62f0d)
(k 8 21 0x2fa52d6353e572118a85901586574d24ea7a2f2d2f28ad0493a3e36e87351e69ea8e0c580a5665c5d474ccf31e68ac6e9e5f8f34cd9e71a1612a6296b4f2cca798aa69672b256538c5a79673d878694d472954a6aba9ea6aa8a54248d269ad4c2a8e9e9668ba42c58f8e74d4a7c5d0b47e1a48d0f4acc528dde4d4c52ccef25a29cc128ce3a68e528ecb432d4a1c7c2cab0d0d0b729651ee02ae97653c34a1a6b1593ca4248629549b2353d94836cb28d3151e869c65595a1de71a3e55a07355943455b3ceaa8f95715146e54e8551756a1c64ba971f12d535e72729a96a1a9ec5d2327a71b6c53d275d96a0b25557bbd032a29695e5ac3d2a1ce799a71f48cdb0d38fa56ef2571740c274975cd4b4362e52c9d8fa6681d3ca1a568f88fc85674053545eaa6d8aad34a786c9c2bd2a5696a69c3cd339)))
(br 147
(k 7 17 0x11530a8da5a536aab398b2b23caa96a6dab6b298a8ad0cd4a6b1f13a22b95594c5a0982a9aab010ef47d1e8d8af3956571901285152b53a79135bca5a316024ac8f47d01d49353152b4555d4b732990b3a2a629665a56159687957793552d4354cb380969575658fca45554395966534679cf354a553574b38fb642d66aa6aba254e55752d6c8aeb950194a430d2fa5aa069591e2fe3e596025561b39)
(br 156
(k 6 14 0x4acf31de79c7c77a073d1e6808c58fb8c94afa2ab2b3953d51d334852f47cc571a074f30a95a9a47eab0d)
(br 76
(k 6 12 0x9aa7a968819df4d4d52da7de49aa9a4ad03a092e96e655d454a690d5a8d34b53d6292a8aabb2923e8ba5696a064a5035052f4b69f69)
(br 60
(k 6 12 0xdae51e6204e3728f31464ba06e5369542aacb291a6b09421b673a0677a8cc134caaad0aa47a3e9ea03150811ca6dca4aab51ca5aa2a569429d)
(k 8 17 0x32a77a2a67a2e9fd3d53aaabb2114f95d348098a9fac229a90d3d5d95d04a7cb452e56216bb455538fa07351ca2ed4230447b94d35695e53cef14d4369ee54e9170e78bd3c8ba7e5390ba7b6c2c26dca91ee51caef2a9513bd61256a79df4d4f4699a58a1b6711b6492c26a47999f639e8a18f8f358e1a695a88b859aecac38a2e2bd0f2ef0abcb231f15d4b493012c33d3bc22ca7c3ce517e959ca734e9614f50f5756a4ac8f9de99ac29ed750f578e326d434ac95a2f1f3bd76184e54852e694a8a196648462bbc8f2ce9f958a91b292568f86d1ca9d1354fd5d33cf39e872a7a9ad3e3e8b91758e56950bb4aa7e798a597f1f72a2e39d1753e565540d15ca8e758d1740e1ad9)))))))))))
(br 105
(k 0 0 0x0)
(br 72
(br 172
(br 114
(k 6 13 0x103574cf25c2655567a1e5797e3cd8a264a72ccb523c53aaa71b045995e71b1471a1e81afe6e38cf318aa1a9eaaac341778bf868aaa6eb0b3cb53160327)
(k 8 20 0x1270bec653f4e438e328fdd64f5d09f9b775576326ca045da72202bf3648bb2d3993c3447d0d93c84b0a4277a6e38d2147cefbaa1a1de90877a1ea6de4b3bacdc9993aa3c6436d5b71aba45d3f8cd0c3cd4742e429ca7e77c7c8ca73011768ba029cc364e47c6da3c304ba183434fefa8c84ccb336dc7434fd1f4dd17a69b29cc9f0a950cb86893bbd1747d0b90a1e10d7194e85a1e2edde6da2f274ad5445d214793a15e60c855336c90b0b3717daea5a4ec65172faef2428caa6779771f4064e47ce3484ef232808ef2ee3f27ba98512771a3f2142eaa5511e90aba868db40c8f405193bd1f0db8c9de8fa048c9de85a3f5d13356d559ba1642c44bccef8fc8447cef5f8db65c364eb511942d02908f32fcdb3bd82518cb28e1a2fc9b32ca3435c63bd1f33cf31de93b8d5ec50f343d612868fbbcdb42e4f15))
(br 140
(k 8 17 0x9cac2a0c9c29b79635a5283956242cf6da09b77593d745d732304cb5d68232ca73065a81176519754b4ef93a730d176679963cce74793a206a396671db422d1f2a8de9f95d4fef2a3a2e654cae652d696c34d4cc28e8bb04bb1c695d372b412668baa6aece64e9523e4793a8694147d39274ef2f259e829caa68fd7423d9e6099677a3e814364eb5161264e312a868b547d0271d346da7e8baa7410e786ce64ec5)
(br 76
(k 7 14 0x2ba20a6b270f6718a69de9cc353593afc9ab05151641de9b47ce310471974ad15a2ca3e6d2869a9068fa2e77a745e459104ba4691e104eac193b9410d3bef280a3e47afccf93ad43ea1a505014b5cac5)
(br 108
(k 6 13 0x28d1f43d1b4cc9d23c4fb8cf332ccf1615e4cf4a895a56822565a9c895a7e8bd352dc28cf0e3a1a2e2fe57414b5ca19e77a174f2cf4119667a9eaa4cd1729ccf32e6a4d5413ce2b27)
(k 8 18 0xcf0cf46d3b2719647829b2c4e8e659afcc138e4e7512745eaa8188f46e6a551b6539de799c614f37274e367b946788b3bcdb3cc6da3e79a42cb33e4eb50db43cef47cf34563623e95314e5718db21cf33951e33ca732c593bcb39215acdd4f242779f42c9e6909ca77a3c8b99e729b75512a3a96a556429a8cf2fdca4d5df791797399e729de79c7c90acaa6a5aaa853aba90a06969df7947d2a4851f1213bd4f794cd5d72b8c38c7d40e9aa0a4277a2ec593840d5ebf28cc11275fb94b523e5dbcc79a2e3be4ec586a246599e15d5f996e32423eabacf47d174064e25ea9a2e80c9c8b8e345cab1b677a3d5e954370a32c32dce6dc9d1f3bccf9a8ae9d6ca32ccf25677a3eaaa029a95553642aea1b275aa2a24277b8d1723d0d26e479214bc97abdc63bd1786c9d8b39)))))
(br 172
(br 87
(br 138
(k 5 12 0x3cce74840bb27652f3a7a7aef21e5da7297a864eac277a4267c0cdb)
(br 98
(k 5 9 0xcb33e9f031ca86a4ef30b550556819e640e9eef23e4b9de81a5e22d5b39503464ef4364ee3)
(k 8 18 0xa7cdd1f38cb2a3eef1b677cf447eca36d0333ce33bc77dd69f5d1e66d9de819b40db27e4e793bd758ca9a9ea72d11374fd434bd414e6068fa2e7793f4e5e70d1de8f9e7210f343c359e690e15c64a561276322724fa1f859ba0236cd140d2f45d3726eef48471ac2949179b9de4de4385a7893aa6e33cd173be3e61426e77d3d1f249292ad0147cda4e9a74a4dd0151c9b9414be0277d3d1fba88caa296b8cdb3cc4b541718bf819e79532e1a95086a6e23c7d4dccf4869ecb2fe0643db67388f49d0d485e68f92747ddeb51b61b7232edde65a3e49d3d7986893248cef53891b452140683277192787d544cd7626f1749db63048329cbf344cf81a1e14d868d9576869bc9c50e4e96a6f0343dc6435e61c679c9cbb40ddee5)))
(br 62
(k 7 15 0x344a739d213bd1736c2a8419de594653a4c9b62649d21d215190d555b2485827521a34a7236869165194e53a1551153ac29a5364c84dc351f27e53d55856c871996592644ca6d8295206659217990f50dce77921434ef4dad41de59b8cab1b50e819215550126d825ab143bea694a166dac315)
(br 143
(k 4 9 0x27f0b51d0f4e54314e265a2f33bc4c98ae3)
(br 138
(k 4 7 0x1615546297ea1976ef42cdb)
(br 98
(k 6 14 0x166e750d1740cf32068090151e1a90ad44dde659a1d190b723cbf4db0433d369712e5f98281b8c71bbc38d0ea3)
(k 8 22 0x395c74327e908cf29d0b38c3bce74d9c681a64a6cccbf57c5b54360b6dcb3716d4e4c1729970108b4dcb350c9b45d9e77822c9d4db94d9718e539d175b8cf29c9740cbf45da2344ef45d766d99651c3415582b0a1b1912e479c6398875d8416084cabe999b7371c673d0d0105d50d2f29cbf57dc66dc35cb8513312a2e66792e779c69b72de44d92ab39b9995a6025e57d10eb3586323449916ea32ed011c629e426db961b7528640d532676113f54dcb79273859b8879cee5808c13bcdb8c881a2e73cb51986d946d97e1c679d9ce71ce65d4c32cc1a094f3f36c71ab6afc866e286ad956cf146e3304b32fcdb2edde8ba0226d731469cb8cbb32ce745cef36e1b5508f585555ba86559ce5f9961ad43555b642d0f50d9e33ccb8096733cdb8c94332d1717e65b9cdb868bb36ddeb5))))))
(br 182
(br 98
(k 7 17 0x9ca428b1391b67193e9945a6c1f5322fd36c11de86a82909014ad393cd3681a8c819ca8ba1a799de9e89727b03c48ef3cce3097b8d6f9599679a2e77d3e722a296a5e4da6ead8e749d534bc7b8199e65a367991b77d3c909cb41b4893bcc86aa693b8c8b8e393bbe52af)
(br 114
(k 7 13 0xe745d4d48453887a08e796a2ed912d57521bca2448dc695a3e8b94745d2350dde2ccb773a6647de739182db1e67193a15b2559e8b30536991e68f871a3e47d37a7b3c1bcea3893abf081a57277197e8b9ded19c893afcaea66c125e99a3e8ba6e55b3c77b4512176e73bccf3cdb225471956cf27477a2e96b4532af)
(br 138
(k 5 9 0x46ccf23d1f4cc5f98267bcccb40cb48d15f5b25a6424de5327)
(br 74
(k 8 18 0x2751f21a890d14ec64aa9b739117154ef5d9b72923294a727d26413a5dbbc96c351f4af2a434a7344ef4aeaad91474ae9a96a66aeaaa21caa2fc993646ca524ca1cfac1093cadc65593e24f2b5d8bf909236899646cbb67a2e46c86a869593f2719e99a7b176d8aea37174cd0d4ac8fa8e95c9de64dd474ad230bcd345fca55da19754668e51d75a0c9dde38cf345d4733c33d33a18e3a7a1a8927aa8c660647d294dcabdf48b9a290a0677a6f4f9c8d1574659b667a2e79a3ea8a2493a64778f34bd1793ce44ae4e659a27799e79b66aaaf)
(k 8 21 0x10d0896d9b2bb21a8ba06cf32c38d4b8c9124c9b228f99a68ef9486d9ca832709eabcb2c11b26d919224dba6a5260a82810899388cc9e8297967287834bc57b6e729eb4496891a4f2154d5d42d1747d0dbc890a9aa8a02a9a8e86aba77a3e8ba17793c88bc9c4e8e3579ded1576d22bab4abd324bcad9c68b9014ace3688db8691f43497b8ebb279c8e73cc15e7568aba32cef86c9db35504cd4b32e1a909832d21b4d3455d5448bcf4ea6252b5542bca386a4268cb56114f554c13a849e6e75bca0341242689de8f9e73d5443c9822ad351228e858d32d12b2fd1755d2f56cdb578f24eb44a6a168bc851f54555b493352cc10d145e6f4d5055d11e68a3f3d5463221a2c9e645d9e608ef68abd321e6756cdd585)))))
(br 62
(br 98
(k 6 9 0x9911e7197e90a6c53895b8cab4850ea3136b50e349e5633d278b838e53277788946438e334d544a7ce60640cef23f290e345d79a799636ce642af)
(br 138
(k 6 14 0x1374051f3bcf308f15647abcaaa742bd4150c816d9de891e64f69236aa8aada4f393a6410327aab6421e77cde4f2930a79aab39)
(br 90
(k 7 13 0x4090b3bccf4ec9c909473cd0f2eef240535b48bb408f3a8a2439a0653535575210ef36c9f5372b0d24389939e49aa1a9093e21a5db6cf393ca426a86a2415e396892a9aa5286ea64e3cce4819de9c8cf304bf36cef4e64f19)
(br 154
(k 7 12 0x2bc9d304679de47c53cdcbcb050193ca48b9de818af40c94a8c5784fabef2312aa2bca395a3f6948426d0294a0286b064e8921eaea0626c71a068d90347abc86a6eaaa024fa56a32aa45e5680a764e790cf3bc9f818bf34457a029d1414adc66d956aa93ac193a64719ce819deae88fab6e34ac95bbc95c0e4f39)
(br 74
(k 8 16 0x87a7e8b9b667a168f9de80aaa9d1c6679e6778f342d3759c71ac295a1a606ab4d32b5d32b2d0e3a6e164ed924e9f92713b41366ea33395b494d6f6c22d3959686cabcc1506ba0abccac34dc2aa31932a2ed6f48436d3354d17c2b02b4a4327a686564f4d4b6c2031305215a55f95aeaa32908f1b473609560e677a4ee324edb1dea897e6793f0327ef320279aaaab57a644ad6346581a6aa23bd2f1b2072d14ea1b27aaabb39)
(k 8 21 0x2568baba9098280a3f270ef33cf36255d579827927479b0a38e42aece46548d5364ed908f3bc819b677a755e504d92a919225415858960529312baa5b5136433d6338d474b5618c93251d2b38d2d6c9964cce3404a794c9d398690d36561545295048c912b48d9a08af18652b0aa395ae826d9f194a49d136d9408af11950561578f48ca16799b2551b28ca746123280ce5a223234e6489575294b4a6aa24a494e56baaf6081e94660a26420af2cabb392041b6d1434f34855e51a2468aba38ca332ce733cf357b6433c719b6d157a64112799df2157b06aa75))))))
(br 192
(br 77
(k 8 18 0x46cf31ca2a94d505211c6a9cd66f2745cef23677cf4999e70d1b687a36719de7999e4052d1b6679c7555050d93e2425659aaa62c9e9a1375793a8bc9e4233d17256599b6b3a2f2796896de682554cf4acb39ada46798a659e6999c687a367793318a53ce329dca59a429acdd5d45caea6659a6b011ce719770d3be4f290e78bab671a6639d17818f338cd1879de2ed4d2d4b315e51a42c5395654d4719de95ab7554347296a4dd8a38eaa8b9de9aa5632e1a809a64f391ce7999e4dd2b434434ab4a93a46afc719cf4393b64479de1de6797e468daaf0cf1b48d3cd5ed91de3491ec128cb51665f9b6679c651b164e99)
(br 76
(k 7 15 0x6794e47bcd031ca62b8c60acc71a8c51a0647a023bc9d23e9e8f895aaf1f0da4693a4392b2727dc653dce36ce33bd6e252957996a38d1f12346d5d71d3d9e36d1f3cc40c8f4a93ae315687a068091e8f89571c9d7eaf)
(br 87
(br 108
(k 6 15 0x23da2ef29c77a3e47d3ca308328d169993e5b9a25391e436362549d2dc8f28c8d29e4ee332ccf22ea0a669591f4ce7af3)
(k 8 18 0xaeaa69a98b1b40ce72370f3cd17242a0a6aa8bbc49dc6799ca77a2f1f0c53ce373d1ca79c344dce5a89552428fa2e67d3e6a4dd475465a5552756e8233d1b3bcc547cf39ee240d2a3c9e9a5354f29f1f46d179092124f4d9b87191e67a6e6da3690d3cd12d49bc5c9d96979a0941454cf23d4747e6b692aaa389994ee3a18adaad0127468b8e5638ce72b6ef9b868b8cbf8f9173be1a39ccf3cc9ba42e34f51f1037396ea19378799e8ba3f9f2dea8a3e9eab7891176d99e8f8cf2dd1f315c6971c68fd1c315c686bbe9f390b7799565d845d334347b79d3d7e49d634850d6599e0a1a54972747b5f99e6591b4794f4f6d8b1aaf1f48d3743d3346c4de67271ca86a9dc645ce317e6094645d8b4f18a6da9dde055a7bcce736d6b29))
(k 7 15 0x4d5414b4c117e77ad49d31453a2e868d145d0d5d8d1434c5518f339cbf33d03434ef5a8555e5ca891de32cc5455434594e8b8cb2fd4345d0d5aca4719067991e59956448e745cf35d8819068b9debf3453a3ccab5a85a94e5522596154b5518f332c55912e362ce453535455a250e821fca353a2ed9))))
(br 87
(br 202
(br 76
(k 5 8 0x24eef09593b8c93bcc2d53d6093a43cf35a57e67c0d15)
(k 8 19 0x40cf347c9aa8296a7ac127a79c848fd44485354fce78d93781a2e79903305173ce1a485de8fa7a47ea3790c58199e938db24c8339d0f8d8879cf1bb1a3e7795548489798f33bcdb4792b28eadaaaef4051f23ef35592b2ab37207214bd1f57425aa6a3e694aacaae9474bd5daa98b272568fcd5c62fd1533ccb3bd3538d3b690c5799565d97e67895a4286bcd9611f0f46d276d89ba1e8da574f5742aa9dc60aa8bd3ca777ca429edb32cf35a52938cea8a91b435295a90324c9ba2a80b6d1f39cef0e74be066d9de49a3cf326a96aa29ea66e326a8aa5677ca4aa1bca14e9e44bce757453abaa0a57277188bc9dde46cef49d2b79b64a794e688869968fa7a6d4a94111e77d3ca388ba088f3be9e95344aa224691c49495647aa29511ed14356a40d1723c9f94781c9d0d38d8b19))
(k 7 16 0x3be9ee529ec52d453efaad95751ecb3929f15484a7da5750c52c9173bd2b4a91f45c99d3d2b728f34ad3932e1a689675d569b1a434d11590d842d6ca4050d635337293949d8a8ad0447d5b505c6739de38e3628f374acef436073529e8f99e6594f24db647d2f43d354e4b49b29c93253a8297c9dc62374f435e75522e4cd1b6d9c6314e34e6067797547e428aa6b3d))
(br 156
(k 5 9 0xcf48d331765593653b8c26d9e55a56f31b25391f4356acb36cc5)
(br 32
(k 7 13 0xc2a2a9aaaa80a3f69133c2a02b0abb291466296a1c6871b583192868faaad9071a6caab0a9aa5ab53049aa5a80a3eaaa76d2202aada4c147d0d6a712099276aba947d0d6c9353bd5d47d012746d98b612cab0abb0d9488faec9d23e6da1ab53163269)
(k 8 21 0xc14856147c4b66e8b9de8fde421cbcad4e59089b6a55d505826908797e96956d11bc9f2868b45cd20cb54e5623dde719a5360ea8bb52694058231546176e754c739e7372fc5fa2ea9b6ccf17e4dbbc9a9de5faa71f4056a1b72b3bce347d014eda426d3345d9e60a0628cc16589b7397e779b62fdc626a3a8f33bd032fce336dcb791423bd36b50cb47ef25a94280a74d2791c6b49de99a2e3be8655d4752d4338e3e8090145cefb09a926a77a2f791c70d13f54d353be6ea1a3e80a1b6514e5aa2e80da477a025da1a5396a62d84d23bcb347d0daeca426dde2de568f88aa6a96b451729d4125686b529b34b643528ba6c89679b65588aa6c7560860a6c956c8e73bc872fccf5a92e4ea64254b53169aa08950954daec7790d4dad4c50d15d91760a666d8bb28d614cd1fba8cf3bcdb5a85199e439cf4d38d41629572b19)))))))))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private theorem part3R : ClosedState 0 238 (0x10040004000000000000000000000000000, 0x4b1118410010000000000000000000000) :=
  (br 109
(br 104
(br 103
(k 8 18 0x53ab6519764b9124acdd0d38c9910d5a9325f9769d24e989431dd3348c9c8e356977271c72f4fcab8184ea9ccb132b38b92f1ec1d4691ecf2a4a7a1ed328cab4254ad32e9f0113a59a4ebb8d93126651a5e59cdc27662e346e1eaf26e9393580a724dd0a8d92715d536829ac05394a898a7b3746d5a2323cab4f32329e8af9b92e93a7c98ce56a21c7327c8cab244a72952b57615a5995e3e9e4892ca9aa633913946d5e56a653b132624a95a48cab4dc89a62952268bab50f5797e4e48b075578fa792253a9b089ce4f32657e5982aa979b93af313a9f4e56a2d4b323cab5184a91644aac8f2cc4de72a49129d5d8b512a3e9322652f9b8b258d3b134c55ef522645d332cd2344d56858b32ed0f44e360a3314bc7d0f64fa16919575521699a269ea5e9cbd49e9de5550f2ed03654eabb09)
(br 133
(k 7 17 0x2d4bb30c9ba56ad15a7aa6489aaa535555052d4fe5628d3e56976254c1224e3554a314669cad012b48f11ebb9bae223d5526ce3136899c7712263a9ea429a666a665eb708aa7d134045391289a124ccbd3a405098da1a959760ea45931436aa95a74bb16a4497660c6e4e2cc5dbd4939771326e6ebf13a4c9494c53738e4e274d328cbb6192d0b54ecc498a3697cf4e3848e346d374059b0f)
(br 138
(br 156
(k 6 12 0x2acb350eda71ced37097afe06878ad61cc4254992d53b52d3f54e1e0eaad25455a8261a662ecd22eeb0ab4dd2b4bdde9da66f5)
(k 8 21 0x15a274e34de1f31484a1a7e7aa6f5502e8ea9aa62a0abcf53accd3484c52777a5e4ae6e6927d6a09dd0cd335203410eb3ad547591e43a0687cc498a055a19a692c87a9d47d4eda53d166779564d9464993e24ca74dc3e87b9892b669d453a04779465faec9ba7e99a769f26251c3d6a14f272fceb40c579825dc5c9f26e71c3d2a1e48d902b51d50a04aa56696695eb0c5c9f2669dc3c4fc9cef30ceb1443493e66a0475cc55a3532730d3b4c4f51ea3e9e53b4902b5413d50157a571b40e5e18695a831b5f93e2fdd648ceb246c32b5de0c13ad548d9d677ab4b2cac9ba7e4e4ed3d15ef549ceb256cd8b8e30e35997e5ba6f312569889d9bc9ca4cec718e39bb361e99095abe2e9faa69793e27caf87859d5b87a37370c5a367da4a432b1c65fa5e91a368bd54a0a924fd0e4e0fab5265017585a6565dad5ea89))
(br 113
(k 8 15 0x5da56cd26c66ab4992cc91932c3061a64a12545088d5692abb9393649d46b72265dd418da622ec2ed564ca256526a4ca7445ab45553534aa62b5494ad35b29d64eaf13157a9651a7c8f12b48d1b5791324e91a26ab2b484a8c2b55593a469b13d9595aaf608954ac5195653c9c9da829ea72225399aa63134dc9886729e569ba3693abd761772b0ad4e97657c9cb29164e64f2361bbc9b937224bb8da06112994c64625535555312755630c2ad7656abe4e1394f5354de2623c898da62af28d6e2ed1b28ddf2f1494d5314649a977392659a10e4a936c132cbb2cd2f93843a4ebb2ce1253c8925d3726e47a728ca5a9ea6a9893a870d24f8fa97939668892753d4066a1d53598a655e12d4e5314ba4e63256969555967298a1ca4a73350ca9e90a4aa65870f)
(br 128
(k 8 19 0xcd26489256f544c595750fe95669867a8c34ec5c7a8c12b4994ce26049cdd3b4ba36cd3d62f3f04cc5dea274d361855a3686c5d9aa71ea4ca66958ad8991b0ea2d3414f5554d4d23ca544e5334d51e8dab49c9563aa74869564e95a8da644eb0e2eaf2665d94e9f0a72b49f66861a7e56a5d3a45d76176429129d1330d4dcab578af9194630c9ec4ca0b3426eafa4aaaf58d8af29cc315ecd81cbc4be0691a56999338d8aea3699274958991746c57cbdea0954ec5c8b61afc8daa62751b2ac8da7255abe5e66bac5993710328d339ba569193a8dd3d5e09c93299a3c9ba7a5695595352cd86293655d4a4a7a952daa7ce59b0f)
(br 153
(k 8 16 0x3cc4ac55aee268d9e644d1b7acdc7aa12538f326c5999a4d8bb61a9cfe9f93b32cb31195da7e49b0c9b2b4c1479094644e95686a6e61ce44e90a4a92661aec9ba6a8d93aad578f5424c35fc5c44ca7526faa9a1a29d1b28686956af21abf5d8af29d5a15759d5f1329d3f2f1095392b50d4f44d3a45cafb09398684e95a4c94eaf9baa62728ba569d25e4ad568baed7f270ab53d0d46e26435319b937225354ecc34251e19a5aa131726cf353adc49d3545d665f931959392be6e22e4f933494b4bacf53704cabeea46987314d53b0f)
(br 83
(k 7 14 0x15647a868cc5d031235595f2722f0d22e799033721277a472f0f52bd492651956446e5646d7709256cd4e62e2b549186579329d2468f25691932ab2325693257c6dde1867a92b66a131b978af242a4ab24ca725fbd495a724fb366f3d)
(br 73
(k 6 12 0x5790e4d9d53b22ca1106598ab2747323d372869891e4ea6f3d30dde2b4952129d5793e2273d4c4f54257ebb)
(k 8 19 0xc0a2e9bd54f510f989867ace54915e7aa2427651cadde8d85fcad398b93b5bd5346e1e46e5f090af3a90a4ddea9912b5593d225024ad3a479198d881dbc23d3d3d91a61a5a9ca7491a043f92d4f5dea195e4794b4f57eab292849871b4362e166af3348dab295a263d52b44e2e599132cd7e77cf66e16e5f95eab15e9d54d0d4dc8d91b2af0a224b3276ea9c96aaaa6a3366f3d9789b96a5994298a573d4e4afab24aea69788745eb70912a44a364e93eaf4d477a6ac387851a5ea99869bbbd0f15661a5e59abc89a1e9badc4ea5e54d2f55afe4e25696a7b172fc3abbc8498666c3c22e59a573d2859a89cdca99569ba1b2705567a814b9464253e45c9f5593ab53526693a9ea733509d23d378b8ab2fc972753793bd6cabb)))))))))
(br 80
(br 119
(br 98
(k 8 17 0xa308914e8bca539266da2529ca5abb2d4d2d7094db52d25a695d9165a9322652923da623d46c3139266da4e4d3132728989d95ac230dc635cd3274c394cc4a1a72a0830d577184ba1e3621d572b1c7311769d94e4f8c128c8755c9c21c9749cc34e6ca47c5d2f0d29da489f34ca34e49d25c7536898a525d1d49d4a85d56ce34a52d25e7590c2430c932d49f849122ecb54352d254d29c92e5390945cb529cea91)
(br 113
(k 7 13 0x50d654a52d849323e9d4a09333522c84a549892922ca75785a54d95a6e894e5297a81d5127d22e264092913b2bd6e4eeee4ed2f2b146408a32551a254f72726293c4c98a530f84aec4e5094a52f44ca6a5e9da53275d92748d1649d134ec93c8d5e4e5494d48f4c61ec3)
(k 8 15 0x1848f204968b59aa747ad944e9165591e2be6e86ce4bca7211653aac458a29ca75ea1750a5350d4e4ea5a902891539593b5364e87a5e98d245252d484954e897a86752250214f274ad174bd5647c242e8ea2d50226ad73acc3a492f4dcf59c88d9864fcecaf9533a9569dcad39256c2a86a7cbe135107d22ca72da4ad51caa6ab2b5c53a4e97a2eeb26b311213e9165394b4dd4d24e2ef5095a570ab2a6252d214edeb095d9a62ec5352d5d92643d2b4ea5424efaa68a68fb2b5dbd45d90b6521e9fa4e4ccd58632a98cd410927cf65d1d5764ca558329)))
(br 135
(br 132
(k 8 20 0x2049d2de939769ca9a2ed024f6ba750bb40e1440a762eccb24cba1024e98f3dca91a9513d0b323d0275535777527a349324e855d5b4bd634ce7aa5d944f6c32d17644dd4b293a1d67b512529daa24fd3502b5095a55850bb32e575d9ed544293d4a4ba4e85b98669174da3a9321864f99647974754ab1428c8758cc72bd299e8a9ab6abd3e5a91a4e4f66618659cae72a6b8c31c57d8f0b27656ad84eabb2b5d8afa9ea5cf55b4fe2e9c8c593895c5e661965993b3d9d88dcccc7a682bebf2b71d24859c657ab699a7642ce32bd33a8b944ea7a18ebb292e3ba949256aa42d574a44e932aaa55495a896a55552b69d93b49629cb31)
(br 152
(k 7 19 0x3ca9a38e925266a4a93a5d9355a616aad3c25582ae95e5249d5da2c9d93a25659c052ac30ea2e9a6669861d42769ab8a76e5a4cccaa88b30d332447534b145c55f6354d5748da6f3356e92b54f431cea5a94d5556d1d4952058a71a64aea7a1ae57d3c5d98e6995a8b264254d2c39a81e6e25e692b0cd4816354d0fa6997649d756a29ac15a58b2916b39)
(br 147
(k 6 10 0xa4c2c9cb14276929cccc3d8fa99939315864cb8c4e966304c732e166695b27d292ccf35d88b2658a30665abcc718a3da65c60d73369b491ae6698b294e66737)
(br 102
(k 6 13 0x1c7494a471a533926420297a768da48f24c94d94a7295081a484aa9ac130e5230d329cb1426ec52ee920f2815255d4ee524a4992467a9cad4948b1ca66e53cb1ca4999ea7735)
(k 8 15 0x2cc7b40c7f25271b2c9b9e64688dcdcee47966bb11ac727a9ba5a97a6a99a72255354e6522169ba5f29163949374f66669ca88bcad2d4bca4ccc5698e6292a42a64a89026292aaeca539b69014ac93112bb0755d9965a9664ca049595e80aca58d5d9a889254bb5756b293e95d5353326e8d91f49202999e449aa65996a62ce522d70d26b95e9ca52999324a49957533a98994ccb5979332bd3e4cc99468c132c6baec9793f294ccfa11e4fd253948cec4f5359489da724ccf50b2cb2940494a5ab2aaa9e95d5a56555603951495852b5d9a6c53482ca92274d340932c50d23c9329516994a7a308ba6ba723c93285b690b137011024aa024ae6a42ca4993e88d91e21d2f4ed25394883ca524c91a951329791a852929c93335315c6c3)))))
(br 139
(br 148
(k 8 19 0x16a2a94e4a9cf6f57497214bb4e4315394869e9f8808559586957d3d3fca935264af4fcfac312f9595a26abb2b4f3405651e6c5a7b342ee6e63a56a1aba9c8c5668c746e7ad718620475b28c31763c95ed73352a19a6193b3962db49c899abaa690a66a72b6d949cabb85656561ae59a57953356d9ebac609769c9972716e4e9374ac97d0d8e4acaf29cd7618a6a7a6f236459fca1aae2aa3c23e869ba9a5596e9eabcc35dbd4a1a9650d7616aaece4aea72a1b5e7a157b2d0d394f54b5765709)
(br 98
(k 7 13 0x1651416ba4f7912f6ba4e35cd330eda35cc349c974889ba4e959a53d2059b491ae4899a61936a78b59e8669864da2d3f34cba244eb3916a699862148b25cc3b69393cd9a990126a79fd2f30e936525697cf6362ecc122cd35591326ca722c974e83fa9e97cac9c97690cf58f09)
(br 128
(k 7 14 0x751fc47a46bb31c8db2c5553d4dd6e4e5764f54d5a5824cd9627b952836d63c4c72a92506d24c8bb4be733b16e4596629f492253d4e5762673727aaec6d826556d63b5c0f29d1f50d31e6a0af3075248d24791854f54dd4ce52a4cb0c9c8f25253d4e52acd2f266ad2cc932f5)
(k 8 15 0x554895349dc245061244a9b2b50c4ebd457957494347a87ac854d52d133716a2ecea1d4b54889099697dd6da2ecb52750a2ecb57a8eb4d49a93748d3c48ae2a5a56aecec1d6eab2db42ca8d20576cda491b23cab31ccd2428d94f2ce5aa5aec52e565e565626aa9d84853b1cab14f52d77372cab8ada9d9c8d33d4cd4ccf459692297652ca57d052d84840d25129c90930d3a524990afaec936b8d72ccaf274c395c25392133b9e872a242ec915a92a959cb0913a9ece499899393349c912b1ae7498685da72d7163a4a72cd9b84ae12bb4ddeb33))))
(br 147
(br 148
(k 7 14 0x14f3ccaf4bc8598a4e94e35c9f3e976669355785d92f4f2bdc73719627ec6578e34dc89304af5d8eb9cc346b9e61616ba1a4fa9c9d2364ea12bb2b56a7190b15e8daeca73cce39a9615b5491834d62cc42bd6e4e90b38ca76389aa434f0f64e91657cdd4327d76f5)
(br 98
(k 7 16 0x4b4c3435854ed550b21164f94e873cd3b30cd248931244a216a539a4eb490ba408826188b1ad1b30ca7349494359a28c8b2dcab25ca731d1b2050d9892f30dc69906f1849922c9fb683a93a5ad24d248a246391629c974c5ca4ea7e968ea5b491334a730c9db2ce41472b6393a486260b753e932b42e36262b74edc709)
(br 113
(k 8 16 0x2aca092a4ca26998994da12b70813f8a0bd53352489a9e9692b091f56e4baec3f87f5bb2c5593256b343f81a4851ecfef52457666932a72ca3499a4d4f5254e54e68213a468ea9692a9dadc50d2d3a92a4db0612458752b4853349b4c94ec711a56941575332928d11aa71f47222c5dbd446b948544865a123e9a4a72353a2349b4cc4da5a95c2444a127d29cea2b53121498b04cd4cabc44d76668994ed8f2f10a4e4bb5353b9a92a5955e97932c3)
(k 8 15 0x44caf4ec97a269d29a9da048995f0d16e53aac73957370a73d4ea16a7a9d481176aa96e4e89fa9e90ad4c13a9a6d216a6391653cd5412da7ad349bde51216e4fb2cbb14f504bb9bb5c8b16a459d6c710ea7a48a0a7eafa5ea7c4c7aaaa5acc4aad24a993a57ca728d8f2b848a7a9cd727d2f61826c899ba3686b046ba565694ec718256b34c34cc2c57e567a97629b49292449e6bb29c999b92b15e5b93f134bca755884932752250252539868af39c14eb2ce5494255e97aecc12569c93656a7697b0d3b33))))
(br 155
(br 148
(k 5 11 0x19a7aa62e70bb7a93f988a7d5d6f4c4255765aa627a99b334b5af0b04bccdaef3)
(k 8 18 0x1cb313cca79265996a99c4c299369092656b5ccd2028593a7a94e669165a8fa2ca3a94e7a99ae314e7aa8266c04b53146b8bb53e267a99b0b34da414b3e9d4853d422ea290da69e31cd32bccb2dd4e2d3353d485a095b3d53d11b40c8b6bc2caf5a86f22cb52458a99842cc55b48d8da5ed70b56b98e2429aa9abb5bc4ef2890e363a6624dae5794e69a7662862b5c952bc8552eda304d34ed4b3e8baad28da1735434952b4d32d5551c6c5988a74cc62cac9318a4d926d73ccad669337aa64a0aaa334910b72cc59aee7a4ed432ce0262b5e3629eab96aaf3144cb34d797855e033525481b95552367196ec52d6620c55aedad74fd3153c2a6d798c0e6626662aa29fa9ed795825cad29e62d738cbb798a7c6c8dccd032673185d242ca62d048b1c69915eb516ea7cce2635caacc60635de739))
(br 107
(br 148
(k 7 17 0x1765b9825798f4f5bc2557649d5d3f0b55d9272f202334a78fa9998673aedea5354917731075b9cf55d5a9095745dbd4a4abab5b284852b5d8e66692e61d3c9dcfce72a290a672f6293f9a87d96c6c31e86999335753580ab6304aba5c42569a7aecc795a92149be8b5aea6b4f9888dd3d5d4ae7a968b54c499a5ac53d4c7af93d50c9896b49545333d65f0b29e62a7e314a78d84ed392d4a74fdf666f3)
(k 8 21 0x2664495e0c5608fe5395e56977312252147c0c293334b52147c2c5d9864b531a986292e4495e59d4cc32b67f13186a98bb8594f2f29e75a269795e79cac85a7689a9295d8418b133d64244d614f50942e6242cc51ce89a12bb9590b29e5e810b515f012b4bb8992d4d4f5524b7abf2b212a4a821cc9b30c93214a74c96350ebf2f85898d0d1342e06c7186978b2986a0d3caf39c4ccfd2f4b67a15510ee5a7cc4a7cec30e9f334f4f5266b2a833f1866399b2f226024049fa9f2b29b2129b2d27f3b16f33256e714e9da432f629572fa908c5556634f0cd31d332f8585353ba7d24a6a7689424e727684cbd771b049b1c8b2bc4265ebb8984ee7e4c4a731e5ec50c72465f012bc4cc8344a92a18e652490c253197aee364fcaf29de6ab))
(br 115
(k 8 19 0xc121abb4f42eccd3069e5a8419664cd3c852bd3f61ca45aa8253cde9f95e3fa742dd3f30e524ea9c304af94894a974f59d5f4fc7f4eccc7590138cb56394e65986628752b56138c5d2d45a98a99989ea5d99a2eca1a669fb0c609765abac99b345dbd47a98b319482edea95a869fb0cc7286cd3ac6296a72cc67323252908b35d98e12240ad535554c52ee62274c7265ea18263cac912b494aed9b0b11e4e9c62bc5792ae35d96a4d8992d58e6284c96b2f4853348d9a132a726d87030c31868f112a7a18ae98657ca457d7629caf59d494fd776698733316561764895a95aeecd176f51ea4a53d9aaaa62cc5c6334c3225971b27a2ee5298a663d53317672cc53f919554cc912ece58da5f09)
(br 151
(k 8 19 0x1c681a65291012b62691a3694b35092d49d2061dd4f23eae84aecd3099b8c8f899d68197694a36c3186449329712984a9e4ca027a9864044ea7228d4b57c9794aedd662861c6cf547ab646d664d88f26c5254f94cad0d858afae29c90955a7686aec86b150b898af2464c95e9cb0c4e577133d5c6b727230c3aa6a4aa869895e4d98642a66021328499b1346d8a16aeb334c323647a8689c25760ea9b0c326ccd2b53284a83130619dc9b4ccac3b91f5f85849ad49910a4cb0c1dc9b526570b0eb334af30e571b9493b4a4932774126c1a48546e265787546e6266a649493291b0dc6c706998ec32525bbd45da02cd0ea5dabc918d8c52ec66986c72461630c891d44cabe06a7)
(k 7 11 0xcd405090c329e5280a832b061ca5419595a7298a3d6031b1363d54e14f0914ef514e51937313365609328e567293e53c24cd65c2c283091a4cd4c58a4f561282a6cad313d4cd2b61626a49d3d412660313)))))))))
(br 68
(br 98
(br 72
(k 5 10 0x13a349964d9264b872a1a9722ceab50fa45a124b92738d0923c875da7c439824d99ea3)
(br 132
(k 8 17 0x31e7e97a524fc254975b98e2fdaf2f49e36718a4a729492ab52ecb2a6685a52b710e4da7e1e0d3394bb25d566b53b6556ca5ca62f2b25e27d539f83493a4faa697aacbb0d23aad4b70d23a96e4e9b4959ca82114aa9d45d90c4c9798b25f5389899cacd72ee2e0996393b2b2a64ecbcc2ca61e12ab513267a7487a7e97a8c97aae373d09925c7b156a327c4fa769d958bb1eca327e4e28cab27c9d978a327c5193e45c284e9269c9a4753689d4a85d4ba5bd04754bc7b1c69f27642ef)
(k 8 23 0x77a1e434d29d25ca327c0554ba047b5a875519264f8d28bb5c25d6e5193e7284b9df5946cac8fe1053f505394590ab712f31eb2a31173ceb2ab27c86a7a4a98e4348f194852556e4f88b31d56696ba64779324f851a06428d24fa65ae39cec08f3aa8c696b8195464293e72956d74c9f44ad3d4356e35d02518ba498f35587f4f8878ce4a98eb71fcab21687a0612a3a9ad0d93a76b510f18f274ed6ae51f48799e85a8cd3205329b07d2dcef4b9764e926479365052f558ab254ea116ab2e93d3493e5050b0851edae1ed0b43937592b29c90a4e92eb712a6b936ab27c0d72dd5b24d3321ccf2292a86ad4ef274d39ca36a09829e9a4729f53313)))
(br 86
(br 72
(k 7 16 0x2ac28a748b38c274e3579562ace36792e49d7e459ac3787a3d51525485289645f451398690d37d22d56d70f5215155d8ab1bc875f9828f10a269ea3956b650e33485322cd61cca72fa51069beaadae210b093a699a8e45590e29c6133cd28c8d72ac6ba2635ccf44f5aaca42694656a2d)
(k 8 22 0x2d4e507322dc6539351d59e5b96a359de2757e6991eaf050c9f20d8e4e9568d91ee51d4954d59e11e3aa6ac72fdc699a171318e85bac2fd5e408af21c8b25cab2056a15e559cc8f205ca24e95a270b29d8ed712942d6a8b8c715c9f4cc8b155172d4aaa2a3a93e5a9a45a92a812b28d6b84f9bc8b155172d4266454acc78b93e718de5a9a48ba355e4cd0b7588b39485ad44f5375dc5d331ca5ac6626c113a14ed335d6e34d155abd4a191a478cf50c729328fa788bb1ccf2865391ebb0ab2049d28c8ba1b2dea2734f15eada767ac5d414cd354bc1ea8f55e2e4c9178b06b63a668b94f4d5176799660d9c9ba6697a6b438989d14191a56c74d43064699a6a95b9c60cbdd701))
(br 90
(br 72
(k 7 15 0x2bc4b9a657a1c214af4b8978db3c2a67b4a9063485a39aec35e364290643a9c2b8ca39a4c1bc9729c871fd76578389a4516783aaa6d725c8729c7f659ce60aac3485d9164d944bf35a74558ab3a9f43bea29989b1d49729c934be170d)
(br 132
(k 8 17 0xbb4e44bd414e5216bd3c9da73550d799893b1d5335e162caa5d9c9fa72d71aea5a0521256532b0b3cacd61ae725d8bb29d414ac5592aa9cbc9990717146af8a3c292b294e5ae12b1b52ef24aeaa29e5dc6d5f56d4b4cd3b45d2b90cf485af2127a0b3c5fc2eaa33ece33d0b6bc4c1ae73ca4bb2525d94ee552481b2aaa2ec1d53b5da731739d2f9e8ab98ed70d752ecb2f85d0c2423592aab12f49dae8124c9d5d897b5d392759eef2162a29799e77a1e81b2949555213a86ba047543e9a10242cac51486527d)
(k 8 21 0x394e74acef43d5545428eb24ab5c0a673a2aa36b9de7d12b94a7aaa92b4a5375653d8aa161299bc9c934ed593bd554f4818790f25286adc87216899134f502976b9a40eed794a1625285a1d2e4a4c7579d689926559d450426ed7978f643d643951b43d0e12f53c959ca828d9e71343d5e1cc8daac656b9a59e27295c4c9ba6a8db5e7a4d86397f1350c4dcc793a56979a98db5c4dd0d54e4e89a6c6ba1aeb8594f4ecd4cacaeb2a9d92b1943457a5686a77491814e4976ba773d085e154929b1915d87a2ea19e69ccf5ae759694e55186d66522b3273ae2a08b1dd132bce59b91355cef5593acf454678ee57936205ded37aa64bb)))
(br 76
(k 8 20 0x11343c27c879de8d956af93935435d64d626184872155584afc813947290e57a1240b1c4ad0f3cc9f9392942d017583690286ca49ec2c348da9f6b8ab38e1220271a569ea12406eb5d099aaf595b5ae42e4e9d93349d0b75901205292ad3b49d0b3ea13493a8a4a26e34f6aa1d49e8a7a164fb5d3b3ad27948e3556d38125280e566a2920d6a1a26ae92e9dabcabacc05270975794635d3f291274bd5e87b8d0b72881abcb7434949c6aac252a21eaf1de27d419ba57278ab041c6a194e9746d5ecf0af20c81679cef5)
(br 96
(br 132
(k 6 10 0x12b4f41b4ab49d5d948a371871d24ae9173d4a4eb65236639c614b9ee56524ea5449d2357d2b44d3b71a7e2767b55)
(br 72
(k 6 12 0x1566b93e6539471956126af2acbb379168b8653e9741947338d1b24cab1be6624cd311e779769f2ad162ae2e24c6334c652acfa75)
(br 137
(k 6 15 0x13555495202a0a7a0ba3ad4453d414b926e3404fa404e345871a7686a369aa352f5048b99abc3cd1a3ccf6459335ba6c5da7e80a2e45a665548b4ce82ab0694066a4aa742ed169f)
(br 85
(k 5 9 0x1173bc4ae2e4f89bc549fa08e51d49f458e532c9f3cd2b99c9c7993e809ca9b17eada4e8b9deeb)
(k 8 22 0x20c43d033ccfa8b87545d6e459353946bc54958d69d88b639d443cf3a7b8d261b4499f40d25325e2e718949c699a2a3b9de3d48447194973e9d41d4f671a2d1e23d1b4f44ba36b5abb0107d48cf3a7abae326a72a2e909d69dccc5d997271e69da4f15202a0aaa9ea2a77d651a1d4aca34564738b9552aaf0aa1ce86a2aae91aef1dccb21e8d935576528a9354552f80b5c94a2a468e31dc77a563ba5f5d3aabc94a0285bacfa1ec4088d94d2f3a91ad79981d4f640926d7126eb45a8c879de639160ca6906932d95550d2204fa35d1b152556e16e65394931546d1264b974950ef9d88aa6737434c73ae2e79a348b57a6c4ad6e26a94a2a32a1e4e2ec8d205d64aa743a93a1955515e5da16e54543bcbb459d4d235c9d2a90e9f)))))
(k 8 16 0x11743c4bcd21551b469ce2dd1b11b177a89ca6b178990220d2f75a1ebb0b78b9d6204bb2ae2645ca757b1c15646c5d5e2bc8b2061ecb13f4bc8d7593589afc33cab4292b33c6786942c86aa2fa959445da3416e9eaeccb34aaa27d494bd2b556fa1debb46c85ea27d2143c8d2bc653685f99eaf2ad4d0e35d8cf4a55e559a45f95e55a35ca20d4309b63d550f114bb395021762ecbfaa9152b090cf579a67786f10e37945762268492a9f21cab26a3292a729a57e91))))))
(br 96
(br 132
(br 148
(k 5 9 0x751752b3d4acb296a6294b4f483a9012461574eb3d4a96b792dab4ae2ae9764f58a5c56b31)
(br 113
(k 7 15 0x163276a098a4aacb1b12e5d9225594f5195e4acacaaaca0ee4192aa330c9b2cc62aadde156aa916a6aba992557e5949b57c9c5797ec7056541266aab2d0d3193a668583a9773191b9c2be5615eafcae7aac8acabf3d5365a91891955525465793a75316630f)
(k 8 19 0x46cab1494b6ca4ac5a903652624a92b5051753643559ea7428cb777a669191e24e5ba7645bbd2325698a7b0f2df1725d3a16e5a8974ecf412b5b966992448b28c8f24e922dc6d9e83992234d253b658d84a93a90cf58e27412f2b49d314cd2fa4a6489859d2532750999ea6291a669f55b14489ae1024aad55d5d431d7ea7b166243c52d5721e1e73a866b97f1b21ec79e849abed743c5a94625c81234a34d97ec721e9e98e5f92a9d95c2c9e9532ac45d2b43e7b552561af492055d9ed94ea07791f494b53d4c4d29d6288f0759e91b1b15345d1b9ea0443c819ea565fa752abb)))
(br 140
(br 90
(k 6 13 0x45c75ab2988fb2908725626265494344fa05ae2653625493204fa292a8a629e9d54d1371f5ae49a2e8112e5fa4f1b2550d48b14ef)
(br 98
(k 6 13 0x19a39acca326c9f035a5e41c9d361f55950472a82a4a8d0d6ba264f895a8286adca0a1aab66a62991564f87d8990f3cc9f4d89b27cbb6ba0445ce75985f9bc8b2653e43d4691)
(k 8 18 0x15659a968bb94568fa1362d4b51b1569b92e8da927d4c9515a4ba5bd3746cc72645d4a88db9472d754d46c04174c7266033d07d49a4e308973344fa4d2a4084aa4d5b2919a174992355e4ed465b894c9c579472f43dcae307d575594c51a2b49f40893c6c3d92661ca4e316e8f4349f22e3ea043090245061bcaa280a7a8d4aaec2e9320d6992345d728b715e47a5e48a1ee5719944f917124af0e49f5da024892915152559be89952eda39d1b44cd7aea2f0111a4fa2ebb728ab053186664cd5d3e9168b91755aeca98cd15e912666e45ce755c06ea2b33313d4beeb5d5242664e97a1ee5719d48b95694894b5ceb2acea1f55907d519568127cac8ab27d02568811b522755d897a2eaeb5c48d3d2b5ce97bacc38090f4bd174dcd7328a1a56a4d7448937331234108d1e55e5db0dc765)))
(br 148
(br 90
(k 7 15 0x13d434af3ad274dc1f485a2ad72bc939baba35caf3ae7b794ec9d98d4ee6e868eb49d0d29a9da6e869f7534929290b0a4089512a40b15ae4995e9d8b2abb499ed644c9023a85d09b4ad3d35a644ca5435a047d2b427c8725cad6b946758fa758590f4dd2609528dae4ddf47d15340d353d6293d1d49b26a408fa86a2a692653b31)
(br 78
(k 6 9 0x2ca9ad3d172649a9024aa2ac31022668ba4f3522ec515a79c54d29b11749e6a4f43eb02b6a1b2b206caeb)
(br 86
(k 7 14 0x9b2f2a4a0235ab29527c72a2a9a9e49aa4c216909aec33bd1e4b90e4fa2e26a8f20c5d936872ac989ca9327cda691152569272915396628113e408d73c84a90315103654d66626a4acc5013351629e8aac645b34d749e2e75)
(br 64
(k 7 12 0x1465596ee345c4da7ac510d3ea544ad37b2a9ae50fa3292a2773349d593bc2ed9a4aab293c5d5d30e2a45c4f92a8a976d74ec8bc9d8b4906b9373316e5193e5db0c6bd762a099be893d669a3ed3cb6b2aa6ccd8a535cb31)
(k 8 15 0x1359ba1a7d2e2cd45486a7a413022ed4bac8aee559b010c557515b6a1a9ad246199a9f13199a2e22eb322c97abc9245cf20af3c9bc874f9d45793645c8b3d9264f9743e87a2be024f875a4e6b24ee309b92e93c2cd62632771cd4ca13e759df491c7714046d2ca66a4e16649b5cc728ccd8593f353a885a4f313346b95e4c61e7993e26e732169798603950fa4fe152a2029ba86939ac2cca327dae57a4e75146a193e4d95657a4e7f21a9321ee30faa6b0255cadca434e50731950d4f4955b8228cb531ed2f27d46d70e6a5886e7c7f50d3193a2e9b0955b9564ba1acd6284d53b879e62fd3f3150c5b55150d2f4fd9a5f535576629dcac2bd3e95a76a8cde2a99)))))
(br 60
(br 138
(k 7 15 0xd71a498a866ba42938d7aea2c54e6290a6e35d274de933304996f1b26cc6a67375549520662b5286aa91b49e92c31791df490e3a492a5aa7f0f29337556622f331525559388f2dd9a9914966a4f1713738e933b11e9897e6ba4e77a8615da5cc498ccd2148d5150d3b71a2f59)
(br 113
(k 6 14 0x9559475265494d42448b26c61a78fa394954d47d4ca672711e4d8af458fa4d5554c8e599cc477a6693cec265335795b1321e73b345b95e73a4e4ad31879dec3)
(k 8 18 0x1ae73a2e878952d5659bde44c5639bd249bacb590ad6382447d336f34d0ea5ad4493926a7cd41d64f499b9492fca4cdcc795897a92d73ac3f9214d54948a57273361a256990ca5d5352d69e13e5b9d7352547d126308fa8692ab55f93656de44dc814356b8d98c2c3945523c752546548895594e532b35194faae840d4ba68e731ebae50991750da6a5f752eaa6a96a9abb3598875266da2ba1d6ea43d579a97daacc41d5336d45e920754369298a5565668619d7355245266ac683598e268fe9926675ba87523535aecc56d3373222d1710d5f66266a36d24cd2f45d3b263531323e8a696e4d99a95ca9cac2aaab2a468bcdc3292ac7ac8e55952d21d171d4bccd55b01)))
(br 76
(br 180
(k 7 16 0x2565f9364f9ac6924c4a984cd16ac6cc449854daebf53c7d98a269599a752568793e79aaa256b724c9726e32a1aa327dae49d3627d4189a764deb240ce743c4f9ae87a56a7c2e6223d0d28cab66b1443e6a5a8f344d8a9d09acad0f3cc6926caf1d64e619279d9355454142e26ac9792bc7563444c9d49ceb5526caaa5679a1e3ab166243d9ae3)
(br 78
(k 7 13 0x33a2a43afc71a2aef1c628cb5959067990b4f8b30b346e92868b2bf2668a859afe169f48c9c11e4badce63e9223a97149d0daa877a167d2466a205595ac4c4788f1029727d6651832a1a40a0d6ac308dafd2b9798e73a4e39c8f8b9deeb)
(br 113
(k 7 15 0x25c25edaa9946558ab2dd36206aa9d487cd49baaaaea831557cc41cc7f5b92b1fd0f3cd4628c971d4bf1fce52ad2228cab31cb750d360e53125448a57152929aa5e989d55f271de49d23accec25e1e77895cbc9749cef5b8ef43c9749d5ec312e939373bcf3244e549c755789725ea0c9d57131ce4c44acacf357956cd)
(br 138
(k 6 16 0x5253716da4cac3bcbf488a4a7aa0aab1b2ac8f57843bbd36878af6396d6a4c6d25415566f312824fab33b25677b0c43e6ea194945e56cd)
(br 133
(k 7 16 0x4ac95a5ad744d3f2572743c49a064aca393a62668b3256b724e2613f274fd4b4bd0f40ca324d373714d1853dc2a6249e920c2a0cc66a4aafc3a92a2a662937314f49744d375b93759a3c6ba4e0e6d730ccd49d375b85cd2d6ba1f314dd6a51c6c4dc9b4b52f4ac936b8d744ceb5f896b5ce558d2b93c3444ceb30c9521e498fe9b5a89b5b946c7)
(k 8 15 0x479665fa6a7510d3cd5e5997e952d4e521a31d3631c41ab2972364c61e81a8c28ede26e3ec6ce6b7099cc606959de97a7dae4c533566762ac35c9b53e933716da4cad0d26e8697e55d6c9897e2dca32ccbf25d0f9b9172cd6d4acb78695733938bf24cc726c39a4e4badc93accab0fe4aaa225cab99a4e9f8990f0e64792b8d9514ad3186adc7391e4faad9ac526e86ada3950d1f56da68e5a889ba2ee51d6aaae89baa7819a8b74a89bc347511b435534de9a9557481a5e87cd662314a79f4728eb3aa766292ba934a2ad0d4deea55e6aaacc55d25699abb6da4891266e52548ba7e87cd55d04decaba9f495d4abb491233d2929edb49b9372dd2aa99374ad0f9acc4c5cc8358fe62a2e49a3c8ba26b992e2555598a973731c63a2e73a6262aaeb301))))))
(br 164
(br 44
(k 8 17 0x16d1853131455334454aa256b27591538d9a13f1598a0438e6675a2e31472a6a62ccc71a2d174a9d43991e1d49286812647d957685aaa75254651de32c54c5409f46912721d1762a2a9a8619c649acc38c7d2ec938aa1a3dabc498fe61a1a9f2e83e92662acc49a8d022bcd2910aab8d172ec934888a1598ad957d114954c5554096521e77c543aeca9accd5545ceaad26a53d17439652cb154d5861773545533206621a4817591727c46e9e99aaa8bbacea9d)
(br 20
(k 7 12 0x40455c56628d14457a164d8af4a98a7d18a4fad4135154f49b46a4427acd554911ae4d9f58a4c4cd244a0aad658a8c51dd6a8107f579172bd228593e1ca8aa35762455556856c550242c8aaec813e83ec2cad5a84da044f99a8ba458a69)
(br 102
(k 6 12 0x409864aacc62a0246a6c379869f18a4faace306f3a89526d853e8baaf095c546a3e8ca80922195021d501569c627d8a69)
(br 182
(k 5 10 0xc513330d5d8a9ca62a4413e8b2ac97489d47d23673a4e7793b2b48fa79869d)
(br 152
(k 8 23 0x5e49d43cbc8c34eb8c2069da56afa5ed6afaa58fb355d54d46e9e2ce97aaea6cd57561aaa46d3b5d555aec049a84e95aa0cd4d2afc2c236ab26b5f17f57caf27ccb50c952b64e5fa7e6bbcd3ba08b32ac9b27d2b4ec69ae93f3bd0f5c53b61c54274911d47d34b142047d2549d26c568fa9a8eaafaba698589d6345c4d2abcd43ad762ab51e6ac895aacf3baa1e9d93bae8e5254812d4a9b149da6ae21a4a69569d9e6b8dd6fb33)
(k 8 15 0x5aa3657976568972bcbb24b5cb8a2ec3266868924e98a719df3b1de8bbac8a9ca3150d5a91524e619d66b1de9ba768aa3c4798e8d95a5a902d743471d542464e6bb14d3a9095244812ac692a299a6e9d5d9374984dcdd1b0d24d941d4c9c95b0c54d419bcee2a26ea6a6cab09b9391e499ae696285349128e4f3730ceb8593b0934f1863493a759569dea6022bd016a469869f41c7274ed0f1c6aecbdde85838d866b9d6a7cce0221699c9c62a02d707555e668096aaf9b83a96a4ac5cc54567b59))))))
(k 8 19 0x1354c4ad2049ba1e9d04352f61a769d9a9ca30ccdb28eae32d427d6a4d8b54ec2c4d926558b25a90d27c5921b41595554e99ac52aa4e95a236ba8bc045e49a1169145c2637935eea7d2b4eac2871a7e96de6aa42d552056a5553ab2a7a0b5729c6b8cb53d33426c452d5024893a3ecc58a15d48c624ecf47398e779ae4ccc31f4b54088aaecc62a4f51522a908dab2a74c52095d2caaaa34ad1f49d808650ca126af28c832ddc64798e95095a8b1a968ca9ea2aaaab44a98a8aa74195154e9f42b46527cc54896e3153a3e9a442d5129b3d4a9cab28ca44ccd35d8a10f31dc656cc5170e335c9f45cc73172a4ecf62a8124e9698a4588b25493409655692744d3a8a84552f47a868982de033149ccd3166e71a549e95aa19c6899d6812766644ccd35caf3e880a2a9d8b9d4b359)))))))
(br 72
(br 98
(br 81
(k 6 17 0x35ce33bccf0c3879c667c644f92677a4e679af09099aa29e99e8d8c23d8ae43acd0d22ca78c87792e8f46c21c9387a4e67b8e127511b678e54b92777a1a21e4fb5cef26d864354e99)
(br 93
(k 7 12 0x1315f4d713a6b9644fa2e619af1922e6bc24127a4a7c9243ce745cd729e3238e127506196a774dc8749ce74f83ba92ef23cbf21ce74e88f539a40b28513e7b2769245d1e29c9327c9d34853c9d1335e3281)
(br 83
(k 7 13 0x24e959de69a7c49d3e979cf194e48d90d1ce8f083a4c6d9a45d373cd1b23cef4c5a613e799fc8b46c874e9a425f274c4e75a8fe6992735cb2079d264e98ad4d3349633cc818de4ba5f3746c871414bd1b93a62b534e32810e5478cd34d238d95146c2490249cca45ce73ab961a34d0b4350346d311de85a6e91a3681a6240a1b274ea641a4998d893a3691a1698a653b09)
(k 8 18 0x26289ccd4152d2743c46471484ea7d30c91a2643a1e93a2d09212d325c9912a12f190671ed3e4bd2409b124e77d3492e954866e3bce505fc9d2f24cd34c4973289b4bc970514f90e4b995cb370c5321314557e61d244c8754c5ca41a5c1a6fa4ba9a95486364bc4ca5d1934c46cc36ba4e979268b92f3308dd35414c92f49e930b12eef1328cd461a1de9f27a77a5c8b0f34f9a432c851ed2e43d3f1909f1dcea25c6b8a28aa7cca41a6502b521223c7133cf33488739c40e928ac9ca6c353209b4b4554aa1a69022d3d0e9943086283a4a2672a1a995a820a646940a748ba4e3bc47c5ce74084e9a6ac9ce812c8d333d0f49d1716a8139e3212e8da7ab534ccd19e879cf1945cea4345fa26679df1b19e47a26e510d98a262fc7727e4e9d262d34c90d38c86a667213293c6d5338ca5a4e49d314ca7612b3))))
(br 102
(br 76
(k 5 9 0xa719e538e342d157aab47519e4592e418ab22c7f6b93e4d84bd2b6bc2e1ab5)
(br 140
(k 6 13 0x45c93829ceac2a4f1b6793353e1e4dd0d8bacc39d0f34c8b45ca7ba91b48c8dc9c8f44ccf45dea33d0f45c8b4aaec4aa2ec305139d2abe9263285aad11b54c7b43d37434ea0c4bab5)
(k 8 18 0xfe9791e8793ea791b679c6b3075202699c68d27d66a70b329e3669aecc30d35d87720d9e18c8727c73a36869d54eb512a8aaba2b4c32d67a908e740c7f49ce30d347a56419ce7188f2554e4faec7a893d94ca26e93a564ba1f658a92a34d4f9aab4c30a7998958a99e134754d67ab5a4949869a4564c327d768b9172668b9c661d256649c27ccfa4c5438e9267a14868fb352554e4f527485154c43d6cabe8f54549540a6b49569642cca70d2ad9b86ba4e999764d5a71739c8b55856986539a4754791343dc6544e34061b3912a0ca4a9f48d91a47a9c33d4f8da1b1730d6619ea8a6a4acdc1d46953a1e4ac6c811795452b85c356a16a4aa6a692055a79)))
(br 86
(br 76
(k 7 13 0x40469c2ccf38ca799e698e69c841166ca9d2a61953129caf71a3627475a46655f8af67c542bd0b25d9e739ae24f494e4a492ecc9ae17c8b454e335cf22c9357e46bd449caf6780a6028f49cd742ca738d86e50bf39c979983d5314eafe2a46c831669d2ac3d90e816784d4cabf25ce7858196363990255b3daeb5)
(br 140
(k 7 13 0xc3102932b24aaec269022044d56539be85a1ca40abaa4a7261b2b3c5d99f5118640881328aa205ea42834df52d4a967011373488119433d6729d02b522eca186694acf443c852548bb0e022542d5d8504af21ea2e53d59e9e9447a95929caf405ca8d)
(br 64
(k 6 12 0x9d40549165a488daa349428a74552abb34c30b3c679a661acc2ca92cb16530a621af494c67a525318a93ab51a667a2a33ca722d6a79)
(br 70
(k 6 14 0x28698aaa8aab2bb30ccb39472b8c15d215557661a7a8a99632ab22ecb332c72a76c3719648b966328b332c8b558e661ce418645c6d4e32ce54ecb330dc679)
(k 8 20 0xb54d48a8f5254e52167799e47a744d1ea98c06fa42c61997014566a3d51527430e6667a028a8ca23c654eeb6ca0316bd949529e9dcd67a165729340e68ba54efca90baa9cab2a74b096148c654b6ca1693b3d15dca9174ddca42acb0132ab2c56b221ea096b1514e67a4e30a027aa1e8a8ca4e96b652544eaca80df4999174ed0f80a2b359c89995e6591e5d9bcbe9845f996a72faca887b29ca9db0dc66906f30d1b5d8e5214654991505a4acf5c621cbeb0d3a0f6859bd9e0ee3d87a8ca4aa6a9d4f50b5f89cbd576699966f09a2ed1b3ae7a8a865a1e9321d3b170bf15ecb43926a7065594e54553aa9a3606543d94e54edc6c33496421d3a1ca2d718b567899a751509d46d8701115256363291e4eb3c61b8cd279)))))
(br 76
(k 8 16 0x65394f54e497a171549cab59b3c1de8dc9caf34ceba4ae24c5274e66a52c6122c9f04f8fa9ad26ab27149b2a6b397a9313d49ac4ceb0859acb31f47fa4c9c613a9314ac5948b27e4e75a7298d25358a87d404498fe4590449cefb2a0298a6a9c9961abf17e5c49ca4e81d246d4345793e87a4e8594677cd4236929ac54ca4352744d2b38dcac312e1deab6783b9279b92755a36cf30c67aa661c2ce725d662628ad2439d3749c7f85927679318ac6c3289ea2b494d4d620d6610b20e921d21d3d53420cd66226a6b38a757e24cd31ccab4d83a8ff1b039a4e9bace3655906cf30dae17e9d35c159574d649b1a4d1d6899555252b939d461275515fc2e1ab5)
(br 78
(br 132
(k 7 15 0x22e739274e47507f7aa059eb31ce8783989e38acc8329d274e59eb519eaf1c6779172bca79eb0c5f5397a9491f56a2633338dca13f4d4a8f5149b2a6238994b53949534afc1c57e8d19e578cf2be2e7390e5f94e1d52f4794d10e5794e479d52abb)
(br 64
(k 5 8 0xc333cd312a4fa9a67aec598a35d9645a9a47aa2a739863bc3b9ea1ab3d6a79)
(br 70
(k 7 15 0xb34c4c3434554b39aa1a988458c2cb166c334cbba49243cca7338739e68ba76a7659a638838afc93a1e8b8e2cb578ef20d4628d663d5495d9641ad31164715f8389655e19c9b1c5865d9a419c715f873a76a745d964558679)
(k 8 16 0x5599a2e39d4e5a9d4aab5a86a9b3122a7a96ab28939eb792aab51466a1d5318688f45ccf1ce85a1e2bd3b4fb2cd30533aaec1d576659363bc7f34d662d4cf1bd5e7ba492414d4ed3387a4e73a5e77a2e8ad2492c315e5987d1ce95395861ec3da7ccf21d6a13e578aea745cd314ecf1bc4f9a63d99eb53a9e40ef458fabf33cd34f915254378fae5618cf20d4624d6610e8f39ca35d9644a956778c334cb52989a5d8f62ecd33b8bf24e8b9ce87b2c7b35845ce743cd6cb328bb1bcd330c4a895ac9ace21bccf22cc329c6790e8ba1e7794e61aec12a510cc791947161abd1e2668593342c6145ceab2afcd326ac32d61a144873cccf17e8a8ca066c316d1e698ee45d9667abc65866678ca8a92aa711e389ea4aaecb269))))
(br 134
(k 5 8 0x29c9c8adaa2758caec268ea2052f26a3a9a551a4881afc8b34c81544f30b)
(br 64
(k 7 14 0x35d6527e7a1ae851ee32bb32c939ea9896146c97aa25d32c309067b8cb3c6790f1ca4c25e2eaecea25e4fa1e438b38baec4fa5e4bd7665a9e7a0cb8dcf49ecc59f0929233cc32ec4aa32a49767a0531aa9c831dc65b29a43a9e43aa7a54e120e53d19495348f30b11b4c4939ea98b3c8db0e9315)
(k 8 15 0xd28c92a6baed0b24c7292ab2a7a34ca893e4baeca707334a5e6995ecf2161a5314bd9e6526293a489a92b0b127bcaca578ea4ab3d5124e49a627aa77153c8f51d5274c43aafaacc842aacf29d31194babea2a959c8595515059ee519e5da56333710b1ed2f2bccf2e869a9c7b2bccf3a98633d154f433e7a174a78aa54d20698aabd0b1869505d4ee2aa8a9c8a8a7858ca753c90b484679af5119e859d43a8a758d3b59cb352e933d11749ce73bd7653a56121d4c31a497165575411a59ee50ae9a59e5d986958cc6c32d4e4e5091392ea8265c64539064f4614a9a59e33c95aa29727c8b21c458fe3acd73aa62a7075849f49399e46e2e43a0c1892b195d83faa68195e1a49f40d9e254835dd2498ce62aab))))))))
(br 132
(br 90
(k 7 21 0x1264ad3d87a468985b986a19265f92e4396632d25312a299a54e58d8458e2d7226b725c9f558a8c4c95a763aa92879494bcf493c6d3163b149890250cbf8d87724698a4e9b2fd8f0b22e91a2627a89aaa98b5d0f3963663b3c12765272a8a76c520495958719ea63290bf1dc3cacc32a0c75a48c5728e219e73acd029d)
(br 102
(k 7 14 0x5754945d3127aa48e298abc8125689a9298adc71aac67a2638ccf29d5e61bd42dc93858ab7192735c8f27d3938cab53a5433d495ba865794e21eaf71956850d729e93a8263aa28dcad312a299a37135b91b539c65248ba549f38d56c5)
(k 8 21 0x4ed2d4f5393950f11b554f5394e6b314eaf0814b93e4ac9f538a743d0643d2b27c7144cca9891739c7120dea4ace344dcac313d53a2647a62c70e34f455d26564f8a1a67499c81879142a9296aa32b27d39b8aaa38a624e49f7aafc5991b23d4e2931725d5610b38ee698a364badc4baaca7638a492b1b31ce32ac4be362ddc655a15461de94a5a5b656157b2aa696cad69878ef45d0f9e8a8ada9ccad1350d2d556e25909712cce288c6359064991e519163f8f61dc30a9cd218497438b32dcab3986b6ca9dcad55145313ed253a2ca859c631d5b87a46a8855d94a7616529c93313a63a52a72ae2f2b1568dc4dcac5)))
(br 60
(br 90
(k 8 16 0x9f2624191320d2b4359ab730cb334c989eabf136418d73ad1346d7e6981846598a2695a6d8e21a9b20d9a750952be5a94aba21a81b5cc744c86abeb210386a3642c9f94b5c872be621a67720d9a1e68ba629cca5eacf0518b44d97e6bb1d1b859ea409fc59a16418c33d57e1365fc2d8e679de9310e619de1132ccc761c2c87a6e9395b294ce622b4ef3489ba4e7797e9cd2473a05ea9d077b0c3a90e498fe4ea72aaafcaacdccf988679ce4f9de9ba569dd255d17e5693b312f3554e5ea26256ca49d206b20ff2b2633750d9b15)
(br 78
(k 8 16 0x31c9492a39d4345e2a45c9f7ab0c104652b2caa143bb2b154d55e0ca4fa6abf20c8f2b50e15ecf3985253980a2695a52e50cb1508339482854d58621653b1ccf24e75a269aafc56889ab5cac3349554acd330c95d259540480cd46526a80c544ace36199e89b94fa0c730d0153eaa4fc40cef61a27712e2b4a16ad49ccb350bf9aa7222c5477899a529cafd155799e399d66215ecf1de257494e5ce8bb0c9390e5789e8a92e4dd31aaa024693e9c8ad3ccb4a9ebca2f55405399aafdea99)
(k 8 19 0x27cd726e6ba469f88295c2d311514a52a7a8934287ab5d4e12a95b8c2ea9c8f3a9311ac359dc9745d1b29c8f8aabc4e4832549f53b0c1d66e41a268ca622f3374ad318588d9248f539374ae2ab716e1594a56f3345cc34ac04394d34566222ec72ccd37aa26262e53d49545586758c3061a3c959490f1713f3322e8b4c59a17e1948f538ea5b9ae194954d4f567abce50ef61a6e89a6a19e8f1cc817a88594e4f99f35655553d662d319e468eb538e3464a74b4cf42cca1048d4a8a4a768f3a8e5aaa6a6b8859d467a525c6173555662c719e1164d1b5c64c535858f52bb2909f23c977194e94d255144d194c50b21698cd4ea26329545495f438c6240872209d43d4a84decf491c41d66f795654329287a3c39d352bca73a85b318ab3532ad)))
(br 76
(br 102
(br 83
(k 7 17 0x4d65e93a7ec713f4bd4f4a63645c93c2d8e46ce748d567187599d1b5461a46d2738c8bb1ca8c355f2b0498d8fe8691e46c8f6284fd071b3ad0342d8e2343dc6c8f25d5e25d56d709711e9aabcd38b88f2adce869c7390c363a1a5590a3f8eb23cab40cce10a468de41b1dc669a7c23c47926698de6d2bcea184859ce81a2e99a36478b6379b4af3d8ee43906164699b52ead)
(br 113
(k 7 15 0x8f11e43906c71311d58e7306f4c475639631ae1e41a6643d3339a7c4fa1e9713e47a2c4f8b221c511d44f9bcd68692f141c6cacf326e98a330f3e873a7c5262a42c3cf34d87a8f538a62870d649a2c4aa6a755690f47abc2629aa2b0f3e936a3314206af2b4a3979164b8af9389595e56c9dceab)
(br 133
(k 7 15 0x53c4c53d94aa2d70d394a4f2b50d131ae819a64b94f878b7959273713e35d2b4b9265452b5bc340739dc753d47d39906d75b9271b0ee43d365bb1c63a1e8db0c4365663a8c368d74589b4ad1324c87b5ce68d846d3f48e6ea1a56899d58ead)
(br 138
(k 6 16 0x49d0f09323d030931ae92a0a7a9aa771749d23568a992eaf5cc98ab4b5314b1a76adcf61e43d319ccdc2b4f327d1e41d0c5b93e2ad5e638af2acc73f87d2bcc7498c7544ab3cd1b45d8b2b)
(br 98
(k 7 17 0x256a9a1a63a6e8986ba567720d138d91345adc899068796e9710679a1e73a4c7390e638c78787318442b1d6e31ccf18516409a69b0ea3e8fe409164ba3c8da2647a1ec3226959a64ba4e87a6e5446734c8b949038685bc4d0f40d8e47a7c93a528da463b886a6e8cc6c8ca4f130d68dc5dae44ce748e722365b92ead9a72f1fe561fde61dd1340cf34faac0fa428ee978f6d720e3630e1ea3)
(k 8 15 0xd722c8739c9746c950abcdd1b1af2939a1a35c98a327aca51eaf30c8ba6281a36949e635ce756aaca309b7392e87906b521e6b91ec7087c6d295790f5b9264f91324d5621a94abc9f31ca3116b71ae236938d2d7a093e81aad2a3cd5146d310f339aa28d88127c9355a06d70d74c54353e365590263c4d5a26ea1a327ab5d132046baacfa1275a96e568f669c4cf34a50f418f320d294bcc744d0f0c787abc39a4e63ab48baad3612e2da331b1351d4e6698ce2d9ea4bab49f15a3faad1ecf))))))
(br 98
(br 62
(k 7 14 0x1c6a1b0d132acd729c22e959c6c32ac55b5d13b2a1422ea0aacbf89986d30215ae77b0cb33993607aa49649b064451ae42b9531329c639556a31ca4c4ef1668d90653a2e73a4e29d2f2b262bf21e72b8d8620469a6681a6218a2f71396269d)
(br 152
(k 7 18 0x9b1fc89984bf226459ae8daac1169b35d136392f2566e55881916d721d1530d025a50b4f4b1d365226677d8c9c9de8b8697155495968b497da4a9a81a7ad71af2b43d558dad433a9c03bb5d2b43f32aaae230a0408aa0cb5ae95a730d1ae43d256a9716e638fe538ef25e9ec6d0343dae0c24fd250d438ef43d86a31492053643d86d316e0831ecc3491c50d14e8161830a734943453a050e9d)
(br 52
(k 8 18 0x8b0656b9867190f4d92714f5554923daf1b4dd16b71133bd490e23ba1e4a92677a93373990f35d3b49e5255844c9fd4ccd0327295c9cef868a48cad72fcab4ec932aa95a86c327b138dad424c8f1fc8322cb98835a9567389885a069b38e4e2d48b23c832ac936b90e8db1c42d3f4edae93a468da9c618b513635a364591e77aad4189b4c4f94e0d647adc72ad4404fe4790e3da9d86558938ce63a36b72d4e52ae269d)
(k 8 15 0x22655a5c5594ec712743c7b6b9361af1b43cef61a8cd30399165917e611c4a36185143a7497a062fd0b2cca31e651a16b529c5aa7e2dae54fcd640a6e4e45d032fce342d274ec71c3c93a1e71bbc24cef2fc7b5994e43d4329dca698ef4050f51db58616e599cc3947669a7e874bc9ec2c7b11b40d3f4e9a672b0e261199b98eb518e99a9c4dc7b39a369498ea31ceab6b9044f966479de5b90b1ecb32fcef27c4f81929dca3949529c9f9cc9d0e10d4a52e4f90b63ad4399164b98eab1133cce63f8e5459deb710b63a9c77a8dae1ca851fc4fa2ca334c289a66b1a659a0536144814047116a38cbf3bd034e89d5390477b4c77a8d8759))))
(br 90
(k 8 17 0x262acafc778b31dc8326d133bd863d4989eaa8c6d135f956931065f93655a267f16e3f90e3bc4b93eb31fd8630d061fc46d1741b0d133ac30a1cf55fa7494aa30d21e274711847f4ac9892794a3686b0c429273a9263fa6c4e8c286bad133d57e25ebf1dd134dd0f69c2c7590d4e86190e833ad0d2fd26898116751fe6293a6ceb44c9395a899d6bf85b1c5f96613e8c8f6254e75946c399a421d5a93aaa9ccc62644d3315a5fcdc9d2168bca5312524eacdea34d1313a86a36b357b3c3990a8193744d5f45a364b887a2c45adcc72144192e599cc8126259c6cea4352946ea2236bf25c6396e4290275544c22144a916732044295b42d333a87230aa30d24ea89194ee1e799438bca4938af25e2622e2eab25e28d6e3d8971cc612149534aa31b679290d2a8c6ca9936869313d55150e361dd0263c2cfed7)
(br 78
(br 99
(k 6 9 0x80aa2a742c80a5694a2a6908f43e3649d394566223d5aaf09f3292e16477204e5569061ca8a9446147a1c22dc6194e54551e5187f1ec81538a741886a9d0ac3)
(br 103
(k 6 12 0x3aa6a8f20485236b316e7d39429e16779e693a2e8992345d1349c7d5f893a2e7359bd489a1e4e48b43c9f5fa1c3cc9f43dc6a4827dc6871ed5a25cad3b91749c8546d662b4971ed4eaf)
(br 95
(k 8 16 0x4f5712569c9794e6e29e8b6ae29c90461328b8a9e93abc95baceb6512e42a4e10f3d5b67253d435b53d2af3122739b8bd498d54b8859618f543d0e3ea6e958c3267719897175a4f150939d6a8db559b29273acea5a5515d4753e901566aa169186ca468eb273ad398a8aa8c2754566225d274548725e93a2f552f64c69f012169390e9f4e5eb490f343c829e9318a927564eb5553126315a49149387d21f313ac85bd52724f810c8af42d4b3acc324ef518861c9c43a56256c387c2d29b484052722dea6943c7a8d2c321cc215f318a8899f6a230265266f545673350eb49e5679a0242d01546aa9c86540539129939f66a203354e6630d)
(k 8 21 0x79a369795e899d6b714e59c5d0f3bc45646818e32cd2b4e5135b8af4e503538b329d2e419495551515e4094653966569069f8f555485a79ca95a1b2325686c6d03738a74b4ad20c80acc4e53b538e259a5aa795a5b9072b26641a7b138b90b0831c4e73f8ad57b8c98ca5159388f28ca725e89a4e9f32a89cac38d4e45a0c22d3532aa2525274ae2aad779312564c4a39a9944c527719de6565715256e5097208fa41a161ec3))))
(k 8 18 0x13716f133ac9b43d173bcc324c0e689a4d276196e6b93150c8b88ba863d1b52332cdc348db1b6781e8da2630f3bd1346d868723dc65391a3a97eaf0835ba2e4994e7787aa36e504fa1c7571abd9e6b846dd6949c6615fa5c186023a9262bc6171a2c899154e513988732bc26a2c971b51323c2bc8d8aa72aacc4455869ba4e2ca264d49744e62617184c4e713262478694d4da9b10ea18f6af678809a48b217311314d9d6613a836b0d274dc1ec7736a6c1ecda46abc97539274ac8b5446122e95a5285a9daec7)))))
(k 8 16 0x35d134a4ccad2458c2a8a82cd0d75d9366390a0fa30a5f332acc745cc326661a2e591868babb291a59a9512e4d9564f8b72ccc345cb21163f93eab34a342349321c9f3988d42976988e519472a2a95214cdb4931ac84c5ca4ab0c850479371730c8bb2b345192a28cd329d331cf3242916f594aa218645d643290a6910a9511b4fd8e6990a45bd632ad1174f586759ea0a69258aaaa2ac33ac53c92f5a48c332ce716eaf95b0f45c8d18e6199673865b0e1e8bda4a5a7e8aa1e43d17456d299d64d221e8b90f39cb6c5d8a535cac31caeb0b72cefab6bd6529d)))))))))
(br 103
(br 104
(br 92
(br 76
(k 7 13 0x1c645a3685a1442d0343c55351368da6b1321638d2320c71a470f24e8cbcc429655262b031069895b0b4387996d0b46c61a168b24d7e19485a14f589a746b1c6919568da2e1ad1b1ec8b2ae06899eaaf)
(br 46
(k 7 12 0x3cd6b0338c85a2624cf35a8554ec8926a26aca815d9b29f1654c50a9a90346d0b63842c3c6724cf346c2050687c0d6aa70ce4091271aac46c20cf68dc0d26559764f9b2af21e43e1689a367788da128510a895d95e9b)
(k 8 18 0x24c24d7e8987349d3909479a4ef52d50320685a37153ca747a8aa8196a890874e8f23f9165989f5a91e2d5265796e559f44396a21c8f4542520661954b53cab44e89b2ae2a898439169d2bcab7a9b443cf34e83da74894f9561b241a74b524c6b569940e55a4497e10687cf489206a691f7992f8da164c626d9136bb2368ba265da1eaf42aea15a79d94ca08b2bd0b2ac927d27a85a14a710e3388b44d3e499e479a1e895a85569697aeb315241150a38a9e3c93e5acf44295b218a827de685ad4bb2adea690559ea2a05544d6b3d33315224324f4895961212e99a152d1945544d356c86ca1565194f54d49f2b44fc5449845154ad9ead4f281)))
(br 132
(k 8 17 0x98db50b5855911f46efa989eb491eaa3c858d65457cf52d2468d8c74fd375f557858af2adc68b9df5527a71a268b91377d9425e43946c3539565d889bd5668108da2e7326d214bc7d44d664389b43c875d8e34855e559d4274a36596663a464c451a4eab0a3879ca5dcdd6f31e164bd374c53d27b0f8d9238b89d31e264984f9471323d5729d1b77ad46c931728cacf6aa5a89d10e42e7ab51944eaaaaeb95029c89ec2cef24c71a424f54924d2126e369192185d54eaad)
(br 122
(k 8 19 0x691312d51543ed2137458fe63c2c98bcd17a4a5427ca72b263ad4d2289663aa14125173ccef5aab272a04a314614e899464f927370f6859de8ba3cc75a9e43cd0f4bd139b98e55ce424ca34e56a5d93e479136390b22d568912a9798e91abc591215da5e5995e21ebb2d4a72bcb30e29baae722d4c326cc72ccaf17e31d134e566579d4f22cd2f30c5996a5d98655c2c61c5cefa4843aecab2bd1251877a7a4b9e4ab127455665195677d248940a744e827c855191649a748f26d7e45c9755889956a35b855a729d5995e99)
(br 90
(k 7 16 0x232ada3c9d4c4ef43d2f42c6947c5692e34879254891a61629cb32fe1e77cdc59b1c1a6170d1591ca6625eab31d1b4de328581ed0ea324c9f2547d3c8811d4288eb592662896942c7b3aa727d44846de641a66972b415b69464c21cd129ea545da6663a7cd3131969198e8d8931ec3aa7412e753d99651c348b22698c6c1a62698aae06af)
(br 87
(k 8 18 0x99ced3745432c6b22d0e555594a8ad90c9c26cab93cbc4488b4cd3d310691e52f24e99a5e9571a1a2cd4725e7529c46479438951e4eacb166bb0a27b2253a2cc4b1c66b1ec8b4c8891dc49dc69f99661a5493a2a98a655703276459564ec61c9d594a8ab4e897ceccb56c7ca799659a8690a5e0ea5d53d48d2f5253780a549d4c428cf2a4932ad71c6c4d90a8d89b2151b3a89ca7a988eaa0cec9c92e93aac6b26c8546d32236808ea4e9f51f4a86b4dc8dc7d315683aa029ea334130d2f4e4792248c8f244a7459d434f5563da3698a649c932ad81c4c4ea36265571701c67645a5499a191f9193b818a4a729aa64954bc2651665b0c9a9354ccc5c613e44b2d2f56c852ec9b1ec8707b3c90e752b671a653a4cc98a8cb31ecbb4f52f1464ccee6e08561cf49d9132f28e370f)
(br 68
(k 6 11 0x26ce50ef4d94e0d69b5b97e8fa544da744e9f44eaac5b93e55a6a7285d97e5b9a52a31c40aed3b13)
(br 78
(br 77
(k 6 10 0x44d3d4c4510fa254854e4e598d241d53528902d908172acaacc64538954d51556a1a59820d94954d51528886b1cbf2cd133a8fa79)
(k 8 20 0x43b94812928c8e555575215152564e2b4bb2ce7655a6aca919435812cd0241061b2ab0a92bab94f21b2a4b0d0a329954aa6a0850b57512a42d25867946503311b221a8fb0d028c95440859194aaa668539519be845d23728e24a9c68cb0cb3a684096659364bf1c4728a279196ca16d6443cf3289de9a823d1f28b0cef5d97e20566559f429d5b46d1f3bc7785a45453a4e8acd4ad98847a16e54c485ac9e487a065391687079164812154ea36184285f3c8ca38b0d7e15643946c33ea6491a065fa5e6390b4dd1f43cf35d9d426a9f90a8da4e7d254beafd46204552542fd327d1cd56272a0a5a9e91f20eca9a93540d314cb0c3c9cd5a45c3da167326a8b9f566214551cb1907d4decb394d57713))
(br 86
(k 8 19 0xfe77a06d92068593ec725ccb1028ca8c81a1ebb12d348a290a7a3953da48951c475ac90251a7213e9a9069db1ce525ca33ca322b2a490251a723cd541e61671947153943ccd6620f21e48745662c71fd329b06d18479348697289e93e6942941185314f5024c8793a8a327c972649b1374fe829e9a51fb28d9204994e66b1312d47d3b4c585525394849c9853d215552329c8c2525194e5033ca7a5253942d951513144d394ccd58e1de8fa36899a4594650f5d83ca04ab46546c3)
(br 76
(k 8 18 0x11349d4326c6b3bc970978f63c92ac346c9887961c2d0363831d1f3c8d64aa0642b0dca2168d9e686b0d462152e43a9c799c6819ca38d0d4c50a35915458428ea41127428ea8bd65314d8c722c6d56426296c3c8363a3679a14b690d1b53340eb242b958631d3746e2628c751c68ba14fab3116518971aca322cca28e2a1a52a988ea3e8989dec738d36ab0c728d3120c7f85a1e7992a4589ea14872543a92ac712a8b2468790f93a8c4592a51cc5361365995685a36c710a4aa8c9789adc87a063f95623687b0c9b518a34592ebf)
(k 7 17 0x6191931e263bc73262c714945cea8992677a7a8c9b31b06b20db28c93da4a0536bb1414e49f6392e658638e26d1cce32069fa8e779c68b25d86226bb22cfa4c4974daac42ce36397e13e9cb1c639e4e51ca90a72976190ea71023c8610f2511b281618c31e4e33e881174e34da8c21ec723663902bb28d3625c7f4e47928e26b7))))))))))
(br 92
(br 82
(br 93
(k 8 22 0x21cbf44c1663bd5d2d429261dcd24e9574488f9ac3ba3e8740906898f339d0b13a96c0c9e3bd032cda6b5042c85024f8852056635d274c53b102b328ea7a4f1381ccc1c52735cfe4b90d44cd3428d92a23bc4c91a5a6b4093a41b0c2fd13778ef44d3e465662fc4f1ac8744d3b3b84f99c71409f4779662629dbbd0b278ef21d0b2cda7091124e936419664f84b67a4eb0c9ba96a4abb2f27e771709d5994335cb38b8b38191f63c3c48d2746cb342a1a20669246c327c42c2e422068527d0e8b)
(br 78
(k 7 14 0x8b2fc42cee4ed6645a0c52d3581a2631dc69d9164dce48991b39cc326dde4c5434ed0b30d27819035990b458e744d0b30e42f3136296426932f49c9ccd5662ce2e4c53b50d198190e5f9170f166739de50d3b3bca7819e62991e3cd3731d2723d998990e7183c97e3ea12715248f859169f)
(br 108
(k 7 17 0x5754b49d3914e9f14347d3787a3685b1c569166b88b25d277993eef09dab255a9c4f9a6b329f2f46cd79ea72938205439eced3949e3253d4742d1b27a5652faee54664b223ebb751164792e55a173398c0c4f51f619a65589dcf6064f52d8d90f465394de5f171de8198e4e62f130b32b4ef27c98a27033c89f638c727c814b91742cc33f8811e48745a7335)
(k 8 18 0x40cab42d1b0f28b0419275b52c6b9664bcecab819032cde627cd752c973ce163cc47c0c79a929aa6f0b45859b5c59bce373d0ef3f90d3bd2e242f342d1635e37510ce798f342d16891ae2cd1b79a2f2914e9a95d4ed4b4e52927a93a534927293cd5664f446e7ab38b9122b261a766b9173d81c3ca39c68b83ca4289c0c43d139ea5262a3f17435024ec498fe3c92e47ab49b18643bcdde40d0b4348190685c848745889a3e9b93671a533913681c3ca4aa29aa070b59b4c819867391652d3b18649c4ce738c8b9c9368586b2dc7f24690a1684a2e89a6c972248f26487568c325ce740c8494e81b8c8b4f91b4b5354dd23272a5a067192f19d4bb389b22d1b42e869bcf430d099ec7c272a5cf51959a6e8fca4a1a3e8910e40b161ec7))))
(br 76
(br 134
(k 7 13 0x9b129b2b344593685b1c9d04ec4ea25fd548104dd44494e59a08244c4d2f4e97f355d446c8b4fd3306240d25291e655a2681d45194e59a1e71322c874eb1481a168d8d727d355548c913399794f1dc812262644d0b4d52910a91d45394659a22cef24cf327d7eb5)
(br 99
(k 8 17 0x13b45ce70f69dc0d1b12e4fa3f0b0938f8ee419365990f3bc98a930346c879670b8a90342e6a47c87a9eb320d6a1de97b8d3f1ecd346c9b42d492058a24673a073942d0f26c87a050a8708ca86674d5c669a4e1c72f30d3527e764d4ef4da362cc9b27e165d12743c7b46c4d8f68da1e8524693a1e8dc55357192f45d2349d314651b8189b47c8b85b34419264784f2d947194ad4d6762b4b38d93626c8f4fa1713)
(br 102
(k 6 12 0x1228b26cab23e98c2d1308b52de697936558af22dc689cd46982d4eed389a464f9171726a2caaca9e9dcbd2325f359e897b15752fd154f48acd6624d5274c6262a2a3ab2488fac51b63303)
(br 87
(k 6 13 0x87a36d326d15133879ce91a2e6b9e64be36236d73ce26b309da36b335e7a4ed1b71a321ad3b1ec93899570307b1ad135986b718e34552340d564da7c5993e40cd68b)
(br 78
(k 7 18 0x98a32bf16b130ee1e64b926246065934d0e34c778989e1c72f1a647b0d274d6764d4f32463613cf6ef0d33da3644e066d0899c68c9230325d0e44c7b40c9e0e2835fa7c919a68d9224f87781891bbd1b24696a6a8da4f035fa2c23293c0d1b34d7e1b6271721e939a68f9ce819de8d9172dd2742cf34dd1b89916b3)
(br 69
(k 7 14 0x13d7990685a063cd0b40d3e40daeb504d0b56a9120624ef346d2334d0f27c4fc2c4fa9e6bc0d6a870c324e9bbbd1b1ae98a4e44a370342d6abf18679a3685a06699034b481a04d3438d35fa144890e6d)
(k 8 17 0xce3f95a48b4d270872fd133b889a6697a36969dd6b0325c44da619cad0ee8dad5270ad699c69735dde45262898438ca4914e4b97e8990e852b4329ea9177964214c53d5225684895a79b4c79c9d1b25d6a1de71a26850ad779ae89ad606811de878651f52210698a1e6b9dc559e69d92761bbd6b352268c8f32b47aa45de879b477a1e4b6068d8ab2b51b4ec9b26e3bc3d0315a244c5559064d96f132fda7171394d4833ccd70ce96a6f1342e4e52c91a6b2f39c998e67b26b0b8783ba768b9ae93a9e43a268ccfd2d818878f693a2e7319c87a072f16d138d83d8de43936852d44387326c8f21e5e21cf69120c46c9b4d65f0f14940d3587a265253540d230b69acc4c4ba8985fa263d95667938c33cd2e0a63b9ea8cacd372fe1e20d0f1ecfe4c52344d170921ce1e9dcfc9acb6069f)))))))
(br 46
(br 72
(k 8 17 0x10b0a730d3ebf1049b09f9ea6e8f9de4f62ea4859526f23e8de848d92bc890c359de49f1bc7d9a9942246f424da9090213ea714e4093641b0c6f15e4494e699027d9a954156419cea7a9cc33684d8be6d1644f7784ccd997a16a71f49ea3e98b0d661a659b0d0921681a9cd940a149f8ef42c9f53a2e37bd42168da62b3a48b348d1b34e2e8984fcf5192c6a1a62beaab4944e0646c4c6068dd25de1668ba06779948f90444d3e98afc40d4b42cbb5990343d3742d133cd1f4f91b77cf477d466a194a4a72f55444fa173d908671cc9315c6ba7c39a9c8d93e879771f20c418f62f9764f10647a5d02b5)
(br 90
(k 8 19 0xe7176395990f2ec8344d03638c6930c69723c338b63f93d24d5653549565215547b2c6968ce3f86787a7f3d4f84f9267318e8513c5599d4e085cf6433b43ccd4b93d15944d319e881a273d33732311a696e071a4ed6743e124652f564424bf3db28859de9f166f320c4f92ebb13e5da6a4bc3ea209359c3c87a2e27aec909668da7e8cbccd394a044a47b4fc6397677d45094f92142441a26799df514b9a67109f778bcaa2b2a9aaa8c45f9448725e9229c9724c3913e778ef51273299a818aa2c522f29409f44082ceb70f4850344cef2fcf34986ba9c774795729c6ba0689cec3fa261af3d4655544e067b0e63fa0663c2d3e79)
(br 62
(k 6 15 0x9f25c81089a969f4a4aa59845d2e338fe3ca7cab29d9a2cda629e53a6e87d45292255f3501ca2e44aec79112af2ad541569f2247721d5e3f9a6409034b9dec51560ca71a4c8f2ad6685)
(k 8 19 0x5d9a645334339291e91743d9a2cda6f521234cab22e84aee7a4d652550fe5953135d2e9a9941869f2ac659ab64206836395634cd74b89721db232a9c35d264b8af4f93610b41a1e79a9c970774babc879e693a6c618d931d4e3295e9f0f353a664fa2eb2987399a91314ebca268bb4caf0a79e9a657956aa0b387a4e8ba2627e16c7166d32bdea790a7638f343d1766b14435a6a4a426684356677b64538de8ba068da1e89b1c7790299a1ad349818902a74786f5d8ef434814b881334d30772051e49aed5640d0d1171e53346d6644d8e93206499c6972ad5e1868baec3b98e98a0c0f2c36389dcf4f58bc3d361ae40c5c4dbbe128520644d031ecbb3653e15f030f54faed1b1763d8f289a6c29aac55b4e2e1dcef31cde3bc63976779b29f1a66b9566c97681848d32bc40cf68fa364da1e85b1c9f18e6c95632a054e89))))
(br 64
(br 102
(k 8 17 0x2cc62a5e859ce43d132ac8f20cd7598f3869354353f4f89f1e48524e0648ccc5983b9ed1f2b4598ee89956674f8388fe3c8aa1e53f4f8af0339d1e27c3d23d2244cf312679a0c8f4bad40aa9fa6a62a1a9f2cc9b7985da6cab0f68fa7c918587b23c8719ce32ccab81a2c2acb324c9f6b8b335cbb879a613eb335e061a73d4d54d89c5c2265323c674f90d45cd34b9175589f25cee48845a2a9f25c913285592f35719f490a2ea48e748d3f42d4945d0f7a885cf56aba917526cb09)
(br 60
(k 7 14 0x4f4d9134878ce1350f4b93e48cd49ea529a9a71518ef50d349cc7538d74b883595361196ca42a739d224f9947990343485a1ad331d6535d4e4b8f35953685165545093290a3bd094c481a3da648ab4819228a90b0f335d164198e7b10d799ae8523c672454e40d130aa8f1e677a26674f89f34c8523d5ab5)
(br 67
(k 7 12 0xb51fc7d22cbb1ae419de5ba5c2144d59a169123c4598a116714b46723d6a5d9b29f0b723cda6290f424ef42a6c23d860e63f8ce9f1068f224935a92140d762ee12ad08520d223e95a2b481a148f5a840d0a3ead49f24516a7)
(k 8 17 0xa745c4bb4c81ad44b93e4daec42d6a7a9c69118e4f93698c245991e4d86d23de65692225c8b20d0b1ce85cf4c54545395689126ad09722d4b14f27799a681853c7e164f5a8ad42c9f6389b47d150834b95a59ad408a1aa5c915a95a4f9364f5dc844d94ed90419511dd763dad4e32dc484ef49d6af34b8bb5995a3ccbb4d84d8ae3789e853d4c50f6b51f4ad4891e2d4910a6bb4fc4c4d9262151e419163d48ba14c548855a14ad1ec53a3c8924c81aa23fa7c2cd03498fe1fd034f9130f10b1a54e3cd0b40d3e8b5a84991245ad427c8f6189f46d1623d4e849b426d0387a269091e56a158e2d44d1b44b50944d6a268da44a7c9122c9b1225993645a15761f44d913350fe55922650c740d0d539164da15b26b))))
(br 52
(br 134
(k 6 11 0x32a9d139bca52668f229d1325cab448f34ead56514e29d6a2255e1debf5594d5953a4da1426e26459134399ac5)
(br 144
(k 8 18 0x2b2b0a75754b44ead42469babf85525615750a32b4a225292473d5a88193671a16855862a5b55f51d614e891a2685a375f30c44cf549ef2a4d1c699865acbc44cf59edc6aa4526eafac2ac84fd64854f5ea3bca7a2e9da8f3d35d1f4de2a1de5fa9e9ba2610679dc63e6bcf5595a84e8f2f527ab5baa5aae87aa749e9124eab28513e4ea9e7aa262749fd4ab2b5aae5489869ac71f4dd132756a2747913a44a1444ad6aaba85592e9393e5dbbce322e9993f137a8e335d0342e2b7d06bcf513186ef27c9d5a93909d7798e851139ead6ab4d)
(k 8 16 0x2765f936a5bccab1b266c2d130bb879ae35e366989f3d48589c5c73826ca7a18ad8fc3d8643d4f8d94348d1f46da623ec32d44f95b492ee1622c4f92ec311697885455874924685a3644a9dc613a4b93eaeb0d172d4932ee26c715aa693a27420abe451364bd74aa96435cf334ecaaad24439b50a12ea495a6b93f6532897a26d31659c8f2aa917a4a749f2edea1a6874bd3d2acbb46d4b27b5d177498a8799168da749f2ad8a5744e89f3c914798972ae37495abbc164d79ea5aa4889a5e8d8af2ec9d2ae473d2cb2d14b57ecabed250a1c6ea9886c8f255a143650abedc442d7477aba98a2f49aa84ccab428f24ecf4aecc5493362a1ac63c4c1267a8cb358a233655f55d13b9e84fcf626315618c93a106428ee4397e7927662452329eafa98d256b03)))
(br 134
(k 6 11 0x9f6686f21c8b2fd3a5589f34c439162797e9d2acfa08a9d44cd41e53e5591253c8922cbf4ead4c5)
(br 68
(k 6 12 0x9d09f4e914559548b4244f84e95e3c96f352a9f44e9560aa8493645abc45a753e6b89f489947798e5791622d3a3bc7b40d0b22d56b506b21e92c5)
(k 8 19 0x24c9f0ef4d91e18ec3334af439b4b513e2a89b22e8a87b3351661a7cda10331d1e23c6b3d5163f8ee9f0ee47a4d6a23c9f0c344d3e5789e31ad55a7922e3993e85a06778fe4996e8496a2aa6d2062299440cb734e2e858df352d626524236453d62e3793f350de4dc550909f47926b53c85da7d7e18684b1c3d936799a68da12ef40d3518e77976b543827e6a710f326cca8745a744f86d5585f8aa9f458f531422cdaae9ea553d87b378631e645a7cab0d63b97e7b5a8cd194bf0f64da2c4f95617e4d274f6b51be6a2d48a99426cf69d314923d46f21c45a7427cab22c6b9e88b7a89f5f8eeb53151e34cf508f24c775ac0c3791e439865abbd5a9107b364712ec40cf65dabc791fd3e0e23da7d16334e3464bf4882fc8b9a8b28c9c427916439ed494e88b24d561dc7921c4f956bf4651e13ab33bd6e7d))))))))
(br 108
(br 134
(k 8 19 0x85a7273a6d172668bc4c4092aaa8b24190b45d3e9ca6ac32bc4a9362b29ca06d70a79052ac326e96a729ac4c49e1691a669c9de8da269b11381a4e4ea6a9c90b315984a946c3146d722489a3699a6d561868dd3cab1dcc726c89538c326c75206d72a24ba069cc4c4f9472ac9f22d2a4b93a9c90b31237355f898a6c3c97e9a8fed73bc9ac6d3345c46d33a8a8e9ca629ac4d6e44d4f26c919568db9d5e992ec9893e2dcaf29e6a9c92329d434ed294e5314284c6163da8e46dce4fa5e4ca32aca2e752046910b94e549993e8b9024c94f354e52acd)
(br 78
(br 154
(k 6 13 0x2ac4c9b14e167134c916912bc81a1e59a268f932c318677a6e136419152f5050b272c38991f93a762267325d27b0a94a0893a1eb33bcbf27d3226d165381cd664593e992558731)
(br 74
(k 6 16 0x10b3bc818ce3d9e6459de4d98ea712233aad1314e8bab4af22eaa8de20c972bcfa4c516751163c8c32bc8b3491431d030dea361906558c326c672446f1f56681)
(br 64
(k 6 12 0x3cb963289a7a639131c62e1c47d44e06c308589946ab11947dca77a2eb7093a06a53c87331d03519414beaa1367928d0ab3)
(k 8 19 0x10331c8b4253d3bc9e9dea525aa682ccf56126f2a15e85d3cef2a296a7263c4d09b2dc426ebca669da07232269bcbc9dc644bd192fefb1fa88f339d173bd0314b6a5514fd5b89ab36508730c824d91334ab37d9c959644b2c6561949171468b97e97c6682156568d22d0a3618d24fa5ea511399a12979d541988c347c892649898644d649895e61a3ea323e47a1c34afe9ae52269e98e8b9de0b2a51d4990a798a26e5a58a097eac90f98a26e51665fbbce6226e54b93121c529329eb0d1381dd44c8d284ac21a4b24e456cc54125e899865595e6907d20af2389123ca65ca1a4aa3bcc740ceb550992b4af29cc34393958434c66263c8911033e9ca84944ca21d131e465228aa1e48f26c9121d0922c99554ea6d))))
(br 86
(br 132
(k 6 11 0x2b2a08f298a263232950532e515d4f54f639418b93e44d1b77931505caa555477a5aac93147d1b52a6e75)
(k 8 23 0x22685b949b91eb346c89bbd0331c46cab819de42ccd2bd374d58e1b56642d0346cbf728b1a7e7793f6391569d74137313a8d340d1b5288dcc56166cd45f52a49cd75fb94c34106d59a0631c4bd2d53d8e93a6ea0a3681a6a989ce2626e77c9c4a8ff134d431d2a8da6b314d8254e643b1c638d67f2168da26779e669a06419e497529ae44cf346d5e093a76a7accef9a9955511b4ed0f4e54f0c55d59a944dd1b59b952242c9f22647b1c48cd79ea630366a648a93e4dc34c4d1f0911a45b310d244922308f2a511489a3e99728599cb1347c9f4a66a19aa8a7689aae07330f3528d24fa465586694665c6c3494aab819de3bccd40ca363a9c2964e11e48ac69daeccb1fc599971b40dae4dcd346cc747d5e0b6b192a388a54b566ab2bc96a7e69cdc4ba065db1e2648d132b69aa7a8ca9e9fa663cc0ca0a6a94c6d9b17))
(br 102
(k 8 15 0x11b2ac8f2823fa7a87a6661a042b91e5590f404ab85a8253a944091e55a7c295372ed1b8793713f1f8593f89b1c4f53753e363a8b325cab408b325ce72ad1f11b459263f93ed72548f5289589c5c53976459068994344d5618e99acc9f0c2379164faacea1339eaccbb167132ad021418dacc3bb5ca723d3320c40aad4b0329e9c93e4c53753e828b88f1d44d94f4a94e6109b53906792c3415285923d410836129e6ba2e2ce269b94f8fa550335030e368fa6ef32ac9bc2d0f29d662945994e4f5414c54b1b053966958ca6289aac5993e52956818183b94a4dc6c5f93689a3e9eaac8fa05370baa79a89ea468ca26b1aad3728222ab329ca59ea6b1b8ba445f9352048f3cd3e14347d863bc3d0b23d13639138b8c72fe0699)
(br 72
(k 8 16 0x40515408655052f729274566a4053129f1322aaa8814c50b3d8dacc27a3bb0d318da6e4da9c989161ceb34d859515599944c56641a167a51aac116ab4dc93c6cea10f53d66459df35328fa42afc8d956af2168486bcf497c64e742c69a2e99a1e9f90a93a733722e4f6824f51997a171b10b49d1342517328822e84a99477104c21748342d85661dc898ce4294645d1347d84729464a865a8f3d44d1981916ab03990ab39ea5e3b91e22c8f1dc7f4a94689c6d862068bc6c8120c2e90aab5d8bb22f1b2ad5ea5)
(br 74
(k 8 19 0x39cd71ac4c6264dd0346dae20689a16c746c40d0b53d1363a5a8dcc5864cd2f43c9c9314de1ec726a98ca51b4dacc338fe8191e63a7c30c87989361870f40d8ea7131619ae44936ab1de87a063390e4d52345cef40cab458fe47afc619de338459ca89a06c35588b5f9a453d664794e2cc574d8ee3f8a35f9f473a768fa1e8da2679abc44d965187f22d1e39451cd51794a063950345d138d851a04395395191645d0f3fcdc1cd865193e97a17291ca9fa6a87a2e6ba4f1b276a1a6aafa2e93a2697a7b03598264978791ec346c8d9df0344c808ca8791f44d870b63853a2e98b94674e4639ae61a8c6b9128b25d5608f335055d4d50331c408ee39b0c658cf172528198e9722c949868322e6190319d16ab5d88ca6e63c3ce729e9394663c6d133cd5ea5)
(br 68
(k 7 15 0x9a9ce2684823a65174f48b4251f5294e43b1c8d9dea09164fa2e22e6a81aba2048b5590945d1f63aec85a1ea791b1062ecf340abaa5778898f297a947b8b889a4e8791699a7679a16a59aadc8786985d1947b55556e54d472a962621e3d94ad339d8e31e3679abcaea6abf)
(br 95
(k 5 8 0x11681aad2911b3a8c4989ae45cef8d915371de40cef27e6335)
(br 66
(k 8 16 0x30cd71ca9b226394ef4d8e545d036195940dae2cce531d17229042dcc34d93e539a444d3d166ef45c83092ca8aa9aaa8c354515535558da527d15522cc429dca8b8ae5354154451a5eef40d1713659cf63611fa6a5ee5176ef45e5229e51a5e77a17314f561ae94f44d3d2643ca264ca6c619167724e97a367791b81a9d8e10120d666396e3b9646147841a2697946e555848d374ccabab9a64f8c8a7ed727e82b092780acc599e68192e61956a722677a029b23d02a5)
(br 62
(k 7 16 0x51a5e6992f3747cef44d17127728ea8ba2a5054d4c5158d91f4c51594acc4ba263f881b951527d3151b0c45e6e8dabc8da5ea59a69c89b15e5d9cc2ed4f98a831b4a5ca4791b28d3f23d1621d2f28d132cd0223329ae83c9165792e5dca47328c8123d3e46cd323d138b8a325d130d73ce3694abab322641aedde262a8a5e9dc6e06a5)
(br 82
(k 8 21 0x9321c9f40c20465a08658483118475564812ba819e481a8d39458871bc8b072a9e79299cc2073d3c90e6b1847518e40d1339a82308ea771291ce6aae98e652ac208e649c6180a053231c6ba2679994ab4987924c814facc4392e458a5a2c97505138b8ab8188121d4142cb31dd034fb2c31cf2558e6578691853931d032ad164f9033bd2e137599ca639e4774c839a648b18e55a5d0222c9f32d032bd0ea72965d90e51a264d472c6c97ca49fa05665581e4874cc3c98c2d1353d8e35cbb7793e9b09f3ce7a9a9de599768990e5188f90ee527ca345cef2630b94a0655a0c2068b4d52725c7f1852f264d631cb32667a1fcc720697899021d459903465868118546132b329d0e8f)
(k 7 16 0x4d916a790e2d1e4690b389a9e3c8a5091c435cc3ac8d28495e5d1138b8a72cd0f6392f202b6cb497a168fb232920341728505ca6b9e6b32ddde2ac69819944d8b34a4ab40ca36189b57c544dc59c4d3d53caf32a82aacd44d48a3bd031664b9de43d4763916578afa7cd4caaacc435d131dc5c55db6a629ca7e9aa6d6635c98c24770f251a269b5b89b1dd5e75))))))))))))
(br 72
(br 113
(br 144
(k 6 13 0x24e85a268da12bf212b32363b94e849664fabc5786926c8129dca3892a8ab0c8490930c5a15e4bc24ea40b14a4a7234b34184a709d93a3657b0c77c244ea06faad1865d)
(br 119
(k 7 15 0x1ec9f1323e9e44f4249524e8991349d3246d7144ce527e12bf0a32554349e363595626e9e95c932152f28c9d39c9f59a9489a124c89942566ad0e549d09599493941ed332744d09518a32554ac508aa724aa74c52964ec3)
(br 129
(k 7 14 0xa493916455aa90f2ad472bd2f728e75051b53d474bd4a56949394814bd8b3114a8c88dd3d2f27c7d578af62cec5997e264808c24eacccb2fd4a2655a0daa32bd8b2713d14e4c98b49979169984592aa7d254d3164e116a0accad116a5316628cb342655e5595b13)
(k 8 18 0x11c4c91684b149c94ad329c4298aaf30d1506530d15294f246c81455465f92a9d085156752bd4e4587725aa692e5d23c7161a12a88694bd41186858d2a0a5f4918634a16a0c24c22bd1222c61916a529c7b28cab17e3c92a51acc44d2f93abd3a0f251accaf1864395e9d4c88525c84919424ea4cacc59a8c44d2f939164babd8ae52123d532528ac94347d31a494ac329c610c653a249894950489565133494b0914a30a12b30f230a264ba65ca0d23c94e9694a30912e54aab4204997292a28cd313211361a16a0c2519264c244b954b5d10f54487c6d862ca8ac6cab53916cd))))
(br 85
(br 132
(k 6 11 0x9c94da8a2ef5113b09d47792189a173d1ca45a2446ca725c9e2fd31729024590b59a9442d1f9091b27c5dc2e263957e395469d262779514c49d4f5023d4bf4c8b33954aad)
(br 68
(k 7 19 0xe641aae4f2b4976ba367391eb529c2d52e1ae3a92f175d95e51a542ed2327827a14e5358f64792a2e9465fbbc0e55a8ba4745c5725e2649c9742d962946b5f9de5391f031f46d07540c835a8f6528ba479465fa2c5f8d24a94e9f)
(br 76
(k 7 19 0x22619e162d91329da6b339c698feef14a2cd6b0325c408fe7792e8193c418ca7a86b35c30aab131a465569363eb9444dca4ba2a6d27a8c9ea1746b47a7c77a169ba3e8d9318189b9268dacc7d20e269d0e28b2bca30a727c8b4647d81b3411d314e8f62753e45966bf)
(k 8 20 0xbf17e329853d11b3bc52cbc9547cca9e87292e5dc2cef34deab52165da069ea3e5f9de9d0bf819a6cd14a3aa024790b14e47c0c5abbd499e90b3bcd37a97e4d877a1698ad4e534c255315a965729a7495684ab2ca7095569ea98bbd1326c1ccbb4a93e77916bf17e45936714e91b48cd342c50d1b9e97f0344d9a6911b778af49e0620c8f3bc9793e566ea4b6caa8a9a9e974751a62640d2a075174613594e3f91e41b9451a041fc8372a2e409a69eacc8b1c4a8a922bc8b1bca73aa7a80a554a0ce65c4ca70671c60677afc40efa96a7aa6a54819ce8f9de45a8d3a44cbf28c554f440a0298ab296a7aa506b40ad4f50e25993a7a96a955685291b544b34a8db0366c643353b167136b8b50d24aa6aad778ef738a5404aaaca9a94aad46453cf60739))))
(br 141
(br 132
(k 7 16 0x2eca335caf26d5d73a2c17e90b0ca35ce7e9da66979219b89b274753166289b9493855616a0acb49a592f9faba217499ea4289acc2fda63d91625e3db1546112a523c9d5d89d264a54ec931ecbf599362653d28ca556bbca4a829d9495554d52d2f9b8629670f35e7b17)
(br 140
(k 7 14 0x10f53d27524ae9022ccaf4a84f4635d4b4952056aa4873a949ead70a4c5494f58a44ce755c8994ea497f27b2c0c4c498d3d7e5054953d3bba95d4b56549e96978b8cb55d51e26e50a0aca6ba4ea559976568d749cbf27aaecc5132556aef)
(br 68
(k 6 12 0xbb3954a2fc7b2552f5a8cb28ca556b5c5298a40c873bce54bc955a95b3b176539366295a5797e51a0697c9c2ecaf5298a3e8ef394955a95b13)
(br 76
(k 7 19 0xf329ebaaa851d749d4dd4b455559aa933153c97cec7995f2715e51b5c9fc4ca7862d3d435394f4ed27598aa9473d335ae5755555d2f1494592f4f49d7e35c6ba4eb318a811b6270314353d6aa6a7a9b9366999b1729224d2f0bf2bacd135a93b699464dbbc5265e5189b2b626e5)
(k 8 22 0x2e97e3798673a6c3aa9c4f4bf3354e4d48aaa25d5346bcf52ab51214f4d32fccd30d4ec512a43a425fa7a9d27a908baaf0ef3290b9e8b32557ea515e394954d55a1f58a0cdb2996ad274c54085fcdd3134cef1668b9ca4ac04a7a76b1a1661cf46592a77946c51de5fa6293a754a25c9ea94ba590a71bd133a90206723ccb2fcea899863d926b345c2cc93979ceef07524d4e57a2c7725493a62815a8b32d5132fc5a98632d168b9de30e933d0c3a4c04729de3b8cb28e929d5289326c971664597e2ea9c525664092e4a8b324cc325ce78b916a56685aacc6d3bd21254e522a1a6cd4c4ef4856a8122e9ea955a7915a529ca77916394ef2556a6693b58d2753cd315a659152966257a7b0327a53eeaaac840ca955a8a556936e51765f95a4dbbe9269)))))
(br 155
(br 119
(k 6 11 0x109a5cbd4145c2cc7b2b49b2ec9aa9f4b9397ef30b1cbd4355d766296679a4f3b0a32b49b93a7723)
(k 8 16 0x1965dccd3b0da26ccd2ec97409335449722f4b4ed2f728cd29457ad64252e7e09f65c85174fd3b2edaf131274c48ba433352d6609d5994656c9c90c8c35e6656c5d96246a1c85175db9c45caf334f61024aad45f94a53b94af2cc9f28d96978cd50d3b69933276979a6a199b175dc3c5054f93a1e296b51164cab687ace7e0cb52e4e9dad453b14a32cc8ca62bf44dca0d29c89544ad453afcb32fa96a7a52ab642f304fa24a5d25e68fa86578d73361e97a2e6988ba9f499d8898991356d3b13ea0ab6f34ccd44253b53d65a5a2a99aae2764e6984aafcb526c3e95a335152b4f255527a493284ace7e196699164ba9297ad465ab44d92fb98731fca356acdca3349726ca528c6d2b48929e9da4eab9a74912f34c975a95a66a666b0b))
(br 176
(br 132
(k 6 12 0x1335550b4ecbb45d234845693b1321687cf413b0f35c8f34d1372a473113d4fd3b50531899414ee4eef)
(br 68
(k 4 6 0xbb29c3dad4578fa4d6262bcb2c4cd23954a9d)
(br 140
(k 7 17 0x1495447520224cd32eccb3a92335eca99aa227e264aa0469176518e528cd347a947296a262e5254bb2d50252a5a29496a06caad10e528bf21c692951e51b141760673b34205ca50477a2ea4a8273dd52d3a8b3cccef56499d05794c4919df51be85faa2a5c0ca4aa30f45ca0aa2b8c4d233bd2db29a52e3655269a262a891651a82e55254a9d)
(k 8 19 0x13a57c0c5793f4b45f8ca9d12ac5454af81cc50144c80a264793b17056ad4d34092d29527595154e98a36bbc29686276272109f255354ec22d3b4f9742cd3e899969d9a6755a8d21b4ac9ce751a59a12ac311e4aad44d9bc2bd4e3787b5a9d46195e5a9a472a6a77a947d4e84e91e4c62ab2a0240cf335d173bd134567ab5166459a64b946a527a80a2aad1665293656b35027904054d314a5595e687a16b32cac295f033964e32d332ed03314af34e2e2165dc9c659769dc5ca34e8b526c9d2eca32fdde21e6b95e69c5e7a4f4939e4cd9a9173bd3d42e4349))))
(br 64
(k 7 14 0x8f9ea9521d3d292b78ee56a7a7a9645a8ad137492ec594a9a44a9ca8a8ea7a94a3788fa262cd1398ab4774f45992a77bd56a79166438f25195a5d8ad28cbbb7c645a93e09a795994e458c35189f29c7d28ede99242899367788ba42f530cefa4976226b32ecef988bbb7c2415b03425060d6858f7031fd864b8a525c9f1ecad42da60d6d325d4e232b529c9f6593630c83465462d519425768f)
(br 78
(br 82
(k 5 11 0x19651a7c40d091a51922596e52430b15e89a16772ec5d946ef)
(br 76
(k 7 16 0x12726303093a928ba134f47dde4d527899359894934deb4b0b23b8da5793f6f0e53148f454b56188c8e23eb0cc544d3e57872a2a7aa6a79296a8a6b135988749d4730d473b0775a88c9ea7934d135987d21d5e30d467b0e7599033bc8acc5355f90e8b2070b)
(k 8 20 0x3d444a42aaa724aaf3131868b96aef26a9ccc5092ca4ac648f9de5f8de43898a425692ac315e8b9766f17e43a2cf52c921545355243bd2b3116a37bd49b3c979525319c8aba5e9da4ec522ce55943951381a5f41545493bd314e6322ed1728ce53bc8b27d1244d173bd3184df455481a174950531728aa7aa2a5f52a12a478e6c34253e2fc773bc9f1c4891de955a90b11961a43033bcf334c9b538cb34c7b24c9b5787790ef5242a4ad41848f30e068b9de954557620677a62bf29c8721681c85166923e98a06778d3b78b296b1326d494c477a636f9c9032fc81aec53acc8b2d6320c245aeca72bcb534857936a71bc658f647ad4f2485133bd315be1275)))
(k 7 17 0x1ca93bcc799de7b1134be06a1a4e06b81ad5099d92e3bc973db0c12ec31ec6320c95485093d4895ac2c30cad2fe0679a16292c32b47b77b4c0ba955a94e4fb2c9b18a8ca067293e77a8c8193e84a2e2b47b28ddebb))))))))
(br 68
(br 132
(br 119
(k 7 14 0x8f1ec9f2749d9375753b9785a8f263cee3ed31414ecb74bd3f5f5562ecd3b793b53c52aec9b6396735ec3130a35a97e62a5227a94aca69a82a51eca4a75762fd135453d2d48728c751ce9ea954156825f275a95aaea8c5056abb26daf1b24e8fa36e3)
(br 113
(k 6 11 0xfe8728e93c4ca728c4ee3eb294b9988fa969a47d4d5965244c2955a51c7e72e50ea4a54aa0d748d851c9d1b63d247a96e27d8a5554151d2d20449d3b638da409d55b21)
(k 8 21 0xe509ba52a37293657c8c3a95a62828e6eb53145a95b1f72c2c85a5ea4aba42d49574ab22e3ebb2165698a15790cdca4a8eab936a7ccd3b4a52f7288fb948b51d414be7eaec6c8da173d26e8f862aab1f9097ed315a4c8e585b5c4a63e14669ad4c526cbf2be6e97c3c11e41ad4b72b4af658a5554ad2049d23d7632c835598a2ee3e29a9ec6dae69c5c2ad3a4b92324c9b2ace7579a6275769f17d204997284fb4d4a0d342c9390a0429b0b2a32f9b92642d395952f55ac2e55a88f26e5452142d56e562a3618ae54ec4c27a97a7f1f26c2b49f25da65d9469fcde168b8499a69395f1f23ca726e3642c5d95657a771f91897cec97aac9b46c9794613f3f575564d9770b89a9ec7)))
(br 144
(k 0 0 0x0)
(br 76
(k 8 19 0x38ca316e31d0e2e916358c74a8e3505462ace32dc8b29c950ef395169791e43b1c77a8e4e5fa94a0a163d86392b0b1ec42c7b5a93aab1de3692ab72b6b22dd5d45cadb687993a859a63dad48692ab709e3b8da4aaacd25f8c7216a31e69d15a9cb4c238ee86a7213cd35a95ae55293f1308116c7b2acc589877529ca7d039626d322677b1c6d5594e5b97e9b1ce819031dcc727c3590a8b7188195ae32750d31c4a92f728daab075a395a80c6cf303baac5b4e9e69f26e8d9ee2621c5b28c7b53936af1464f91e1cab78ae4fa8c3b93eaf1b497558f6286ab44c872fc778428f6ef43c97628da7296aa38d88d8f645ad49f2bde6116b58582556a4993e5797e53c345fc6e06d706b27c7b1ceab22c9b57851a26ae91445a74951ae6509fa9737275e65592f69a26ef5aa2ef5)
(k 8 16 0xc72548ba063cd03256b240c8f2ad0b15675c0b5c1029510297465392a881a8cc710297256b3130f6738ee639161548a4aabc29cc63b91635caf8f713409f44a55531d4945cf340bd446d5e5da1a63a1622665a068dabc4593e81aecc72fe9e31c65abcbf2dd4e42d6143d1b44c859e68da270d1494d5238693d8dc0c8190b24c8f89b1d6a2cea1a068d976c727c63a065da544f86390a5dc9e069dd253905dc4d37b4a92aca730d206ada967aac293996a4a7335a08cb1771318f0346e2ea50d647a3e2d49f29d0e0815a9c653b9434c832ad4ec727d177a8e331d1f27d5e06b71b1cbb28d4aad))))
(br 144
(k 0 0 0x0)
(br 132
(k 8 17 0x5f94ea793651a6f0b23ea79564da6f2344c4dd274e50f35d132af1b5a8ab4bd3d4dd1b44d3aae91b44d5e0bf99c3d550ad85897aa29cad5af372ac21caf8fa4ee308555d4b5761e569af1ba4acc8fa529ba469d830d556b94b575673d8d937698c54dcd727627171295bd37698ab24e51a762647c51c9dc635c9b294bf2b636ef13942c46d664dc3ca7a92988799ea5aad5284ec4c5d28eaa24eef48d1b16666c2c40a73135a89fa168de153122685dc485d258ac71173be9e4ec536528d90b71d2c63a3614dc66ba8caea8ea8a732f8f8e334c56a8f2310a4ba72a352d170592b61673a96879de8bd643bd4ba8a529ccbe6e21d3352cab0d751ab656a971f23e77a1e42e6f2f0b2a1eb334d3330e5e575471ba48aca7f7d5555d14b4bd3fd4d949d9569b8c728d4f97a7e4dd3f99d445995e6b9374d46e26e5)
(br 60
(br 78
(k 8 23 0x8ca7a8dacc9aab4971a4b70ca38856513599463f92e166aad647f28c3ae51665197e8545410ab325eb25199424d665f914824e54d28d152fc5a039a3c6572ab4b52fcd29a881a2677ad4852e256c544296a8c95a812ce8d92e8aaaa56cd662c308f1a56a5b94e3b889a06e5455351955a5fa1c2cd1b27ce3465862cc770e29f5f96e7d0ee2cc7731c812d887cbc693cc639c6c39d8f343ca4a3294b96364353531c711c63b8e2e585a94638f344ce330c79a2e87c6d663886d4d55a3e898acc7d4f84b27cad3babc59ca73bc6d20477a724ba7d865f93944d0b4f5554c48121e93a1749217355995e3bc99a46b344e2ef5)
(br 86
(k 8 16 0x952958e81a6a42d35728e545503519a6c310b46d03639e66590320d4646c9b40da6a70c723d5b4ed868da06899a665c5c72a268b9862b265b0d139889f28c95215ea27c9566ad42cd3540e62348b343dea26c8da6ac31c659bd459a95a60f338d0b44e6a9f1a71714a6ba628ca6b036690f39cf344d1b24e8da5e32a2a9ab8d03579594b4411a50310bac96742d194f4af9890b66ad46195e4d99a9508da27274c53647d31669d421689d9d0398cd4719a615cc339d0b5991339caea929ac2d034651b9887729c878fa958e13f351b52e29ec34b55527669db45951961d649d9a69b25cd727296c4c698da879c64bbd53522644da64ba95ca99)
(br 76
(br 102
(k 7 15 0x69c5cf327c3ab8c4a84da547b3ac350311e459c68189b8692abf0e34f92a57a9c71a164193669916a522e4788f44ce34fa06c322e6b9354647748d1734d1323d3e27c9546e0622c9f4647786ad4082832556a811263cd2f1e70b86a2e69adc8791e21ea71edc68da2627c5392a8346e0629d131c4772d48b2de16c7)
(k 8 18 0x13123cbf46c858f64648c9ce63131ca0eea791f52d134ed399ea32c70bf879cf299888ccc4828db0c85a063d877a5e5bc6c81a3697a2685c35372372998b5c4a89ea6e8caccd744e623babc435061ae3d9e6899270d5f929185154a9a43bc9345e6e5993b10ba49a6b34e442d4da5a7293b951794bd4399c64a5136190246cef254e706b35e528db0d0d4591322d2e38c49e1a8da2c975b85f85b599954623685accbf1de45a365fa26818fac3698278ca6989e8e28c9270f45c6534e522145b464931dc71194d38dacc46d66819debf071205ca8ba0c46e5e8996e499465fc356a10f8da6e73acc34d3559b8d0d40c8da6e43dc679986771e634a06719ce61a2d5e2ae5311685a54d31666510b5985e7111340d0f195667721a9491342d17808ea4c61e9b0d38d90f3bce530d3650c7726c61c04e585a9d8ea5))
(k 7 13 0xb31173cd6e29d66618c365946a52522169793e4ab5d131464ab0eb21663b93ed7146c34f513988e51e669d2479c644f61679a2f297a81951e4190344cee9f081d248a9ea559a1966696e8b27c5851b3d51f18d663ba268528d4ab5))))
(br 76
(br 102
(br 129
(k 7 16 0x2932f4d53321e45c9c55853abdc65fa36295474553556cc45aa7e8d916106c722d1b2be862629da66ad2bdc6106a8b1c8f2ad1b2629dab49f1b54e46c8b5fcf42773d8db5c14c775a986579565390b314af545c64c5234bd275fc342aca32d44aabe8e31d274f97e4f5334c55a6bc4c6196a24ec5254af2d4874f90d46dae8795b19)
(br 139
(k 5 9 0x46d1f25d3927d0f0e6949374f52955b5c2acad578ff132468da86408559dc9e98a8189916d3)
(k 8 19 0xab1ed3b46c8fa36e30b58d916578af61bcc61c3c51aa255a6e718a38d9170b21699a969d9164d9a653a2a34caf26c8b9b93726d02899371468c95e4b8fe698cf1339d5622d1e26e2ad3b22dc71f29e8f9ae9bc2d270d749d562bdc649d4b9bc4c28cbf25caf718af9bc3e6a15a4d97e57bcce72ac8fb8e929f2469c857c7d23719ae16aafa6e5fa833327e98a664f95e5fc8de64cd3f49c6b936af898a8ac653ccc2d4bf7994eb1cfc4c535b1c9e165e5434ecaeb225b565546f34115f38ef2a1cd453de7310b52fde671d25198dc3415ae38f84f8ce5390647d374c55ae39195618ae326c50d3725d3147dc6ad8d87b314579374352d1f4fd3b48c538ee4dc6e1e2b6261c6a727e9b0ee1ed370f2768d91b4d6869fa4e9b93f25e628fa26ad22e16c7)))
(br 122
(k 8 16 0x699366195689b9447d0f26cc3728c2a31c68b146952fc4ce525592942a2643d13698e351acc21e6b27d134dc972fda64aab442c937286992a45946e524cef9b877a26e5559664ec85a7a97893a2e7e69acc9390b536969992a518e74e65ee594ad45191e7791629c8338c51bbc8b23c51c4d8644d311de8322c8f5a90f24c7d1e6859ce9390227ddea32fb135990b2ac9aacc45bbd7e9d1468996638cd64dcf64dce3458e52151549d5d2554935ce755936af13b619362ac9b45a4e5b9668792e5797e21e4bafd3a9ba2717)
(br 107
(k 8 16 0x11b26c9321d0f1fd03294b72cc42cf393a669d93787843a325fc360610e98a2e52b0cb70e652ace361ca9aa1b134c485a6642913254cf2712a8c8b33be6252c6d56b51b42944a66234ad52a4a53146d3940e7a21b0b40c29ea1c0e62a8c6d7e8b0ee4592d4f9de46e0610ec324c89926ab2b48b72a5c4cd27798f37783690a9b9ca654f5192ccbf898c31de459cac52d4bf2ce362ce1e1ce3d8c2b530c52b14a71f4bf1ce5fc6e06a326687889a961a948428fab31b48b28e3611b1ecee528db1355936af)
(br 87
(k 8 16 0xe31acab1ca79a3687a2e819dc1ca8dc66262ac5b46dc61564f9e63da371321cee9d21e81a2e8fa2694a6e86a363ccc316c6b23e8ba1e9da06329e68b21e79c6d4a4c4c346d3ab311f188e31dcf330c8b21f1b4a4ab1e8e344cf330cab2493744cf346d311a56a950779792a438d60fa3da8c7721d3aa70c72cce71ec3dc0c36c6d0e40cb34dce331d1b89871a06e51b4d61c6378b539ca78d8d634a1c771fc6d1d52aad09e898ea9b)
(br 77
(k 7 18 0x9521d132169d90687a9e719ca899014ed0f3954a394872168ba36a79c642e26c542b1c2958e4f9e6879fc599865b90610e32ab2b310eb77293e8b2fc31d178994e31c8709e9890e419e6c5528a55991622d7ed30f343d665f98643d391c4756390f4fc45c34254ea978e6439063db1d8a7790f4e52344cc3186a539dcaa31b423d172ce260c28b9cd2a3590e113639a53536843b1dcaad)
(br 62
(k 7 13 0x156acb0d132dc5b92689986a510a5598646d032ace3226e562a8c519fc6d1ca6290209ee545d6e248da970ab2cce38988728d1330d3152b4c528ca2cd3127e323b96e395033bce71de1de79d3d1953b0d4608db94ef61a94ab1dca7a32b323655a16b7898a7294772dd0e9d1c655a1a2265b2ac93a1eb3226771135590e9f4e80e294a748785a6e358f69f1dd2e13e3da2f1330da6bf)
(br 137
(br 82
(k 6 14 0xa3408ee186939c64ba3d8f470ee359673942c5a88f2158e59a2f010c3778ee59bcc28d56718559c6d34791934d66e508f21d8e4bab43f9864048330cf342d4628dca95)
(k 8 18 0x2b671a3655d9481a6aaaa2f411ec1fd3340c592cd3a639c68d946c318e99c2c204956286660669cbc699569f21a9e98f0b1ec955a885b1cd327566274b534c955b97e0871ed0218ad44e8b2328dae52555a2146b1fd4f1dd3d28cbf156869462c97e3b98e31d66412543292aad38d875918e4b9a67293e28cb327d868b8b323cb71265197e4b91e4fb0c874e81fc5a8d8824990e4bb94752555b6d10d2558a1dc8713e80a36a3aaa9ccf5195a97e4d4854e4a3a029ca1a8dad42d50259b14956181cc5f21ebab54d4308ea9556cc41cd565f8bf1dc753953a1940ab9cb0d3a308d6e52555a18e798f68d93a451063b95ae51063b97f0d27a30a556a69))
(br 82
(k 8 19 0x16a42b0d3107f6392e988835a8779cb3b4c5a63bd0342d0f46ca3a1e8da029c95b312720ee49a069e9de85598e22ad034350656cec778ad59c9c9f2f1c6419163f92e5684dd670f0ee4792e869170346d275a8ad116c3699ac43cf31014a4719db94d35990634c9d538d36295a871e6879ca7796e73873c3cf3505014e4879e619616a0cec87a0327598328d64190eb331d033bd8a61a8c819e6778773bd3a4b8b3519a6bf0776196e42c772ac40cc32595639501859cc7187746d8685a2c7f638ef40d0f3cd0b24ee730c8198694b954695)
(br 152
(k 7 12 0x27485a36b523647c55bbd46719662cd0d31c91a3e53d3d9dbbce70bf31d3f031662cd1f63c3c87c6d6a40d1f3bd1946c3da368194e45a1c1c566778711fe6a46e1abf28d3ac30ca30e6a30873a1e81a5a43d358db0d6a22a9ab0d3a6992ead)
(k 8 18 0xe52553540c31d6a21d5a29d034e8ad1234cd03559e6b54a8ef31d46c309d2d58669afc2163dd3d195a96e5397e38c9556917156ef255031565390ae525287acc599063f896aa2415a92e1dec52fd4653c345a8fe2692e8f1ca27681a16b324e97a3285d0d0d47c82c738c6d0a72c886904ca1ed667191e214b51957e28c8f38cbf164e236a741951577a1e3da3e394411fd0e3597e555154aab587591464b93a5697e1564ab949f1de8793ea30a321c9f4354e21d4f418e2599c6478ef1948f21c7f27c715fa748d9a63fa2a2747f4397e3592a36ab5876d05391e9d618ef27ca70e520d8e3f92e872546b1d55a0c561bbc6b0d643a0c779dc1ca8bc7d8679a368191b77a5420c9561c35375a885926798eb0d46d3707121a47a2cef61a74d35f8e322d6e69))))))))))
(k 8 17 0x13e5b90a38cc324d246932b2912e14e8b9a5494a50ac527a38ed22eea22ecc52a99a428c71465d9848bb348b9c653a16921ca71a3663d3d2f1466692ac329c6bc5e52334954b53f39513226359164a88b45c8566da42558e869ca66984d245d2d30c2cd87695444a9034b546611766295632a525e49cd3ac87727e8fa365391665d3e622549766a7a34dea2caae9f434cf343cb3619af592ba9acc53d18e2ba51ab30b86a2e9eb349aa5a9ea9485a3e939e632cd78bbd6528992729cd71ae4dd514b52f89a767d27aaead2a8d64879134bed23cca330aa2a51e6f58cad45a9ea30a2e9e917669315b4f53347256479bd430a94958c8cd11f46cab40d1363976698d34fd9b692268b8a54a92966984d2ad))))))))))
(br 91
(br 104
(br 119
(br 138
(k 6 13 0x22d3109ba6e622aca37a97256c6c46ca37a95ebb14620c7b52d1b4fcb927d0f28deb2315e46d2f98b8c71976c3)
(br 108
(k 6 11 0x46d2b4bc3c8854ccc422c97799568d9465556528d0ab92568d9465dabc2b487216aaa68ea97aca72c24264752b4bbb28b92b51f14b39a8f319a90b13)
(k 8 17 0x31c7b46c224ea56aac558898d91b89a8c5c843a72f544d3b44bcc57b0c44c956088fa56c325635a364dc4c4ccc4509368dc244cae58e14b486570918f1326c89a125cc6d2e2b64d957132ca9ecac9ca5a2b25cdbe4255c8ca0c6d5e07d2252a42acb130aa42ae48993e8dabc3d9569ca370951b8c16b3d8d972618b923f1b519c6a712a97a7a254a39893d2568da629513b8faaaa7a3695c8495a36a327aa3cbc95d961256d4f4bd794c53926297a769cad444a733525e9ca629ad1c5095b6526256cf49da729ac7e264f44e5424293e27d6b2123498ad2aca7244a545598e8fa371328dea1426b4851328c4e4a330a7a40a558615b2123695912951c647e361d56555c4d5ebb)))
(br 113
(br 151
(k 7 14 0x10d4c52323613e41a733b6398248d5327d7651a6d1f29e9989ed8d334de762574f2ab31919492652d2bb3b49d354c636af0bb569423f92a31a4e256c71fcbb4390152d15365399d8b8c8d5e2969da56c74cd1b2bd32c30b2d750da09335667a96a625749929ea9a63279a9654d5319cc4c2787a938af2249928d0a4d52149d318a89aa6672132a32bd3eb9)
(br 143
(k 8 17 0x131555391822b5154e49f5c8a127cbb25d874b4d43c8ad304ab848932ad392649f5c8569d48557cf44c942424e5214935694b3f92b4ec7298633d2d2e25cad1fd564ed574acab57855902ad5da1c1424b9564f9d4ad39485848a993e42a84ad2ad5e61ab245573211769caaa42a2a2ca6515515215723949f8493d4dd19304a13943390b2b46cab57a8c2669bd35311333d3a93d4e6ca5751b4cca394256c9cbb4e66b130c1a6aba9c9195250944ca34e4c229aa4a669cc25132bceaac8c310a9d97695abca39e884932af1ec6944a2a95)
(k 8 19 0x9cd653d2ec9552d212c6a5c4c2e69e57a96afc6c48d2b61a628497289c2c464b34ad2155682a5a9284a665ca7225cab1fc8ca92baa1a99d643fa55212165ca364d92aa3b792331d5918250932a08fe63d2cbb48497132569431326a5951b3290a8aa8c28d153e94295a7887182254a15d89551c4ca590e89946b9af84d942849e4639565da1c954851e28489a42ad20244a2a9524646d2326cab89a64255367557c9c42cbb48edea990b48e9eaf95f14f4392a51c2d2384893a12c125cbb28c8598e8da469092b4f4d8c728c5192f4f57c7f5c84ca374f4cd5f0fe4dd9cad13d536ea9690ab2a6a9ca85318985092a639461f49725533131769b146b94f84aa13674f4a0aa69e93e9d957214c49d90a5d9394a95a2552d215654d53950a631312a484a34c6ee48531a0c6d5f37)))
(br 121
(br 92
(k 7 14 0x47d2723e98a4e99a6b0f11f1e50b669654f66a7a834b4ca342a4c27ca38fa6612e45a731f24c793290a8923e87a2e242f5195821129aa0546a714609b3c92e43a268d19a81224ad28e6a25698a73353289b9673d4ad194e53144d1f28d0ad9)
(br 108
(k 6 10 0x13747cc126e47a641e6b28da569e9469b23647ac2c30b326f319a899b290a0ca51cd63f130ab23eca56a7a0c241aaca0a3cad9a9022ca8d4c50a2045e66a9caca7521532cd)
(br 68
(k 7 15 0x242b3cdd2b4fc28c9723cbb4392a146ab8fc9c13e9cc7c55a729dab695cf54b32cd654cbb2ac8f4388da64812ad4627a40ab29cc7d2af54348da4e26ec5ac3272fe161424ad7d4f4349f5d89fa774d0ca5dcd48d9473d4e63f13)
(br 93
(k 7 16 0x4053b52c5e5355954b9bb34a32373d484a599aad9473116353d3b66a6251c7c409424dd4f4b44faa696cc51319a89c7c96d950134da44a90280a7a60d649090a66a0240890ab6b23e96451a961ad3143536619374c6271923e254a19ba2647d1355a1b39)
(k 8 19 0x1ac47a1a8b12a5696a509a6cb4ac34a325188d2d6723d532ab0952b4b361c6c7a99a5a87926a9917f495649a4fd35565490992b66e47c9c2fed2a4cac89cb6ca15647b329952559293379e88b26e7343d1b08b4848326e7e2ac9b2664e4c61e282998db34e514247a92b512b20d9a5f91e5090e90b4cea2548123c329027926e87a969e97e989a67a9474930c2c3366e4accb15686b363f3305a4d29c8f2cd468458fe9cb34a34a8f50a3390cd1f53e5190e4d9e5195a85959b49505194b5351495059a9aa32d3568254d63ab04d34cc040d28cad5614b946a5a364dc812150d23c9546c4696a4a9e44692a3cce415695d963e47e16996688da42a59a48da96994e5ea0f28cc6d369316a46932608ab23516518811d4952848d10a99236a34e5ea236a33050d6188b28d36a7)))))
(br 105
(br 137
(k 7 14 0xcb25e3aa244ca76558b2cdd0d3a96b391129f1724cab49b8992e53755e5e5f84cb1d2f25f372fcb9a39064bc9b9d49931c894f89956c2c2365191a96a7a86a25825a95a2169dcdcab1ad1b4cc049c8b90ca9ca644cab66a4d5194e4ea5950ad921a1175090e4b95a7f9b89a96aab2150d46e3e0d2a121d5e4dc872d65e14244a63374353ebb)
(k 8 21 0x2666e8727ca326f2f2fc4f4a38f93d4ac8728e6e524874c52d4f52b1cb379797f09051e9a8aa6a98a773720d2f4353e2d48d539462771f4bd09559094d55a46d2f20cbf28e5690e95cdd32cd0c746d0d8f97ec30992c906558994bccd4548556ae45c839bd479132b927c4fabc35a3ec39e92b2ecc32bd37979371154d55a4fa3ca72e453a3446e3e9593b46d2b9ba659a3d4cd096ada6e9d94eb90d641abcc3518a711e5990b53977371325191280a6e539772b438454895ca6e8da64755fc3c46d9a619725794317))
(k 7 14 0x12139a4689c9d3346c4ac3c509264a936478ab4dd238f8f54553e87b1c31d0e4aa42e50fe27d232b479638e699a1e236362c88da1e952b612cd0874ee4e1d53b22513334879b9238f8952261ebb26a32889a6c9327d5a47912d9)))))
(br 92
(br 113
(k 8 17 0x1554d533454c3182f32b4853145289c9e6a314675abc9726e9e5689d3ad39139214b236902a31d6972bcad4c8304672252e5788519d4655cad392b6121e695a6ad9304eb4e4a353986ef0c6164973d94628c89418551e446a7242a8493127958515687b1fd279ca744bcef569069b1069715aa56193942c629132b26cad0fe830c595a36259368589b568971cd06870a7cacb2738e73388541a16a34c88d274ad4e49913290b142347f9591256a9612c713a3e8f234d3252819d4ba7abe9d9572739ca590e9086751c7c4c90ba794e13243a72a7d2ce742d2361cbe560873153253a8c61a729779acc3bd095192e40a42296ae9f533425b27588fa2691c258e2968ac7d2344d3312f455474ea66eb25d8631c629d6a32bd3225ea3bac7b21275a664ca8c26656898f6859d6975f94e9f)
(br 98
(k 8 21 0x29516127959063da76a330d3e908ab30d031343c48487295168da1f0b11f66a26518a7986a32969f841ccc6ba4ca74f8de8fa2e5608b4e5325293a3699a429034f29cc35989d4cc428daa30d29890242b361a10f43a4e9d2b293b0493c4c1a4358de42902994584ad4b49d4f44d1f409328b4fa1ecd8b84da2c9f4355ef32269094a226f31ecaba593e166c11e69d8d8938788dc4c7b2aca54b9094855e44c24d3925c854bd211bd4795a268d9163dd3c216370929d4652d211133e94244c22cb286c8d3222c7b52a8c9da962732b2574b51c3c8161bbc44d1ba7a12c703590a991fc97bca665798ea790d31d9a909213bd86e7)
(br 138
(k 8 18 0x2fc4cacd170ab8f92b27b1f08149b362e4ac66c7ca34f8ae94e61c7e42364cd28d6627d7ef31661670f2fde70b13b6993b49d4f5993e6188730c9395f171872113d4595e5f9469f2cde645c4994251ace1e5563627d2185b5c8ba4e6684fc5d4e479362644fcbd2759815b5f66a429795f51cac95a6a97cc5ae27d7eeb0c123e60a2c972564cabc9d484a32fde629d232b5563656628c9d1b24e97ef32b63646d0f6b92322e97a36d77584d54987a752f25e91a8c2765e275398ba46eb61bbc91a36565a622e4c99b2b3bcb375a16c7)
(br 122
(k 8 17 0x8b2649f53d1711e5988ba048d8f859906853053250a4c48d1b6197e1df2b17e91a7e9b98e9f257399e8639464fb0e3e4ad1f87887a365fb0d0928c997386b284b347c9749d5148495a768da26878978fb0c8b91e8f93ebf799a69d0938f98e4a49969a240fe75a36c34e9023cc5fa4697c3ceb49d8223e39a4e42906815190f3ada6166eb39d9aa71a6a48d324cc33ac66bcd6628d134bcc3212cd4f97e43c9f2de43a4e66c258f0b)
(br 170
(k 8 15 0x5e4696191334e2e4ccd4a8a1539069c4e2e4e69f21424578d353d2e5f8553e95a4c8c72fd0a186ef2fc5fa428bbccd34e82fe2687916d339cfe34cc739c69a9e45de673954639328544c7c1f4aa2ccf349d3a16697a144f4aa42a054622ef312f9ea8e61c3da63bca327c2fd1b3d75a9c5f897afdd6849ce22c814249926ab369859a5e86a6a90aded36b8879d6c34258f0b13e147711b4817798e93a7229cef8690d1563e946ef31d092cc3ce9e3cd8643ce74bd27aea12814292b47cbf1e74f14b79a4e51a9c4e86d20d1a40b0e6ad9)
(br 66
(br 99
(k 5 8 0xa7a2c44a1e99126c308bb64b2c7e26d309d1fd32e709322652eb0993ad870b)
(k 8 19 0x21e49d0f53d4985b5c37a3e57bcc6b8de57a6249bac699ce759e66190b3ccc33ace7538d71f4eb30cfe3ad26092211332290452e1e73a16978fa591fc42dae739e6816c92b19cf343d494eacc3b9121dcb36c93a34cbf275132bccd08f4e912a492653a2cb37982ccbf52b4e1e24c79a2697b64cd5950208b69a9c2fd2d53d0f4596693059ccc7f43d4f1671b29f3f9e899cf5594accd2acbfa6861a2cb32ae72d90d346ca722a9236a5e892bdae22cb313d698f64659a61a9c8944c56a75d71714b28d2f44e663cce78f9659485fa62f34acd78590b1a6a75286ba5e3da8cd306969a2c6d44875a62a89cf2b2caf34e53a35d3939db30d13d43529225d642d1729d9a5793b210a75f9864ca26132a74dd134bd1f43c89295461e687b0c75a367995b654e92e2cd4b2629ec6c9730a5fc3c97a72a36c95eef))
(br 82
(k 8 16 0x34c9f2fc9731ce70b3699ae21d3b2658f0b0759e68da6687b5d091de84c7d0b5198e42c47d0f4598e3169a24879ae43cd742cc349ce73cd660f24b946f31fcd74bd3e11e95a8e99a3e8b25c1ac8752d471fd168f966d304f46d163fb5e2e47d2f46d3b23d0b57d0f39d8e46cc71e659a2cab07daea12a325dded909b565e66b9de3cc811e67921cd7458fe75887a16419e473216b321e8fa2da65fa9c47e564f92e5992f4ac4fafcc725d4718f2775a164ac5992e3da7dce2cc9f23659a464bbbe1e1d630d464391690d2c99a2e45db2619327313e9726a8fa428cc9de643426d378b966869139aa42f39c863a3e8bcad0f3cda69d)
(br 42
(k 8 18 0xc322c5f964639052630d4f24cc78584f9cf332f26393f1725e89b0db222ccd3bd4e8d0ef1dcbf45986334d328d4e39cfe27cc7858a7a887344ca352ccd49db2791a67798e5792e51a848988b5fa42116f334cebbc9469d14e11a3da5e539dc973bc9f8b98e52d492f2aece53d45a24a8a52779127d0639df3d4994e3487928db221af31a659124586269991f4de429ea72694e86b9a6639d71729c9caba609a5123e9142524493a9f3e8f32745f93aeb34d167798e14fb8a9a4fa6ed929e9d98f1f4a4899129db02a5cf43eb362e24c89ae94421e50cf5134351f1ae77a6e90ca5261867d1fe162baa322cd349d4e33489946456c8451f51281)
(br 34
(k 8 16 0x51cd4458d730ceb4f966639de0f33d435131a66095a27af343d1339d9b1f9aa4c9598e1d651a7a4bb0c89a568794b9eccc3c9834f9a83695b3531d1284c2c85966638978b9177784d8f32fd0b4bcef4fa346928c4b9364f9de27e2e811e66b93e51a2445a668bab66ad909d9d698a1a9ccd5a61164494b1cd1f3ca5e5fa4f356c8ef2969797e90cd5821953d20c3666a815193539cb295a418f29e9b2329a49966a9c4ba4e9c9512b49749c77ce4da4cc6c8f33d27e998f35122739b88d345d393be9247d174bc61a97134cd0b31c79b4c85a9642d2ea3bac61b9c34d17b792e45d33a5a5f0f1e6639cf2710f3bd2f6198e739a7399a8d293255f3257d311f70371352b1d344cd456123ea7a6eb0c872a9d)
(br 50
(br 76
(k 7 11 0x734dca34592e9f2048fa166988b25cd34d50263a728910613d029306b21cbf60875a1e91bbd469ca9c739a65f98e0eb49c4aa49658203249c971ccb2c19a8a7bbd2739ceb42cb331c978b37798e75cd4829d)
(k 8 17 0xd907597e9f53ccd484c78584d62e8b30c9b1a64db1c8bbbdb231cef10b4dd16cd485260ef45b64458fea4b354e8d049879a2d4e8592e4f9df653492924cef28851bbcb325c6d6c9f453c3127d4e9398e8f92e4988fa275d6c83e98f0b15d42dae3ea4c8b98ea792e73a1677936d909e93a9eca8109f3acc71888b3bca727c7d9a8c134c116a744d826998e4f25d1f49cd9093a37176b98e4b9ce29dd685d95027912e8f935525164fa4227ca734d1a1b28b27ca235ce73bcae92f354098e892261674f4cca2a4a3e3acf3bc8b327cef3e87798e69a16759649cd24d22265fa9e4da62ad966f339c34bac2fc877998e739d6511164f9de289f66a9d))
(k 7 15 0x21611669134594984f9a449165b21d68b2ccef53a342bcc73bc693cab429c4d9ded94695a6d2840ef1ccbf499564da2c6cc5d1a1b2759e55a509446998e4b9296090d585b281057a2c7595e9f3bcd219a24a7cab284af34ca230497409f42fcd33e8f334d0f27d1a9d)))))))))))
(br 80
(br 137
(br 132
(k 7 15 0x5749d13f2753c974ccbb2d409fa3b1d2f5d89fa42c785bacc30ab8fa160eab51248516340c5c8ba56955db5caea42a5899aba9dc85178f84854d9ba7c58d03175db4c32cc34aaca3d43ad95552728fa4f5d0f240a9493a3e956389ba3e5793ac7186919969529a9f21642e314d4ed174868e4b53925498a5a4ab04c37193f8fbbc0dac74fcd745cefcc86b9d477a2ea54a86b9de4d9d42d29642c5)
(br 76
(k 6 13 0x2d50d254eb38c7193e5abbc5592a4b9664992f27cad8588525439936a57184a94ae377b1cc326e083349d4b51c68fa958e59a2ed32023f9d685a5649b5c868a54a902c5)
(k 8 17 0x55d274bd3b53cd325ea793f475945aa2e619ea6595aa7c7c594f5a092127cf55a8c761a9f0b0ef5950da089727caf61b8c7a92b0109f254cb26d0d4fcde6196ac50c75298a4b89a1a4eb3d4d73690a4e820369a0b1cc51b4c2182752742acd5653d48523e80a94c58b885294ef1173bcea529ea81117215a66ba7c6d3e88ba3647a8ed335cf52948fa1647da66b98a7aa046990d75b1c6b98a8fbbd6a34c2edae62bbc37a9aae8eb5aa2ec70fa9fbca2533101639e6858eb3ccd72169f254ef5a8b5294fa254b5204a56186bc7d018b8e3999e447d3f4f52a4f966758e3234eb294b2a6a52d051f639a626ab2a7a52b4ceb3be2e176ef18e57a624d47d4c5653d4d2e31c69fa94d3618d33ccef2556a27d2f2cce33ae6612a59aad376b9310c74aa1a5a9a463a958b39)))
(br 81
(k 8 21 0x1c6879ce77abc2569fa364e9d5234a5de8692a235ca5abac3c9ca9b0ef254892d47d1b5324ebd442cea4aa1e09725656e343c95a7f1f4a5df090898d92b5d8729124cc6cb3738814a44257694a2b1b778571cc448f24da05e611595a4e8146dd6254a0a623ad1b84932ef39556d71d621f093ac87a72d7728d73ad6686b4c84a1e6b821c7524d298d92a1264acad395593271c2471abd2377b147a8992344c8f284a049d4a82c9369d23495c247914e62a643ccd743e528f898ca4b55da12817788fca5392649b3be1ac3077a56994d877912995786f7a92b23693a728fb8d0f11f8db9d0b48cd38488490e4ccad1b34d3b42d86c7)
(br 60
(k 8 17 0x10940421673a1ee5256129d45c8b8954553aeb29423c9e3ad024aad438d2a4fa2e75a1eaf13e7792e38d175794e2549885a3496a84a053ac3196598e326c718fe4ac2c9312a49a16eb4c84e91249a16eb20cef5a84a94b1f46c8fb9d0f0732d67a90c2d2f3bc949c685bae122624ecd54d59485ad49512a992144ac9727dc685a3e879dea561852ca62ec7027ccea7224e31127d216799c63ecc51752897a7a86c5dd64dc909cb2f26e2ce7b0f45ceb11f1f5299090ae38489f10aa714ea556d86d31313bcd21ca693e93539499368c317caf0f47d4a84c94e5a9de8bbacaf3ab044bc751fc9316b21408b6a12989323e85752b4d3e21515599de4a875a9c9b26f0b404937283bc893985320cd3479d5150ea9560839a7cef2555ed7)
(br 74
(br 76
(k 5 11 0xd73bc8f30ceb18675b8c61c3485069848931fdd66194ac71d6b51c663986559aeaf)
(br 82
(k 7 17 0x52908b216c670f33bd2333a128120c33986849de8d2527d248671a50920c6b1dcaa25ce32ac8d1ac2b9c67730aec5da1e6bb9447dc60ef095d8ce599868bb1c272e3404778ee9baecaa1647a0f61238cd71f48724abc2ec71a02b345d8e08324aedae7f)
(br 132
(k 7 13 0x7596b292acc71d69eb8c72a745d8da5792e5a93a69196618e34f58e31e1687a2e7595147ca738dde186bb24ca76bd3438c6b9d671d367a2d4779af4d94872d353a8109d25cd243a2e7595e21c7192e419a4af638691fcaf628ef1de57b8c579d65960899906bb2bdae75106176ae90e93b8d8e6195e4f49342c7560a528d)
(k 8 22 0x30c6f19ceb3941d66be56525513a8a849154d794cc427586106bb394936b9f415e428933693a9eb0c9393a6f1ae4e984b5455359483acd7caa2b293e8618a4d73ac823149d45435cc3299894430475cc65238d3d5798e8d0c13e9d42bc613ae524a494a7a81146621cad73acaa4a4eb469c659098df53d5345d95e8d20497619ae29a515abd46396a87811a49955ce879e68ba1677902bb4fc879e65da7477ad43ea02969c68ba5d8632cbb25cef22ec714e77ad5d6097418ee9e8bb15cc53693ac313a3ad0f659f445497718c31dcab4e98a6f18ab55791716aa689d4d49f2d6d2c37a9214f44f636479034f24296ca447b2c43c834dc7b5d94e799d6b50de5aabdae691866b98e1de87abd273acd73493d988697a8eb1864e954718bb2bdae759a479cc6fa21e6bea4f59a8af3bceb1f4f53a8d73d4c3186af31d1b39))))
(br 67
(k 8 26 0x93b953d2cc4f612c72128a90d6284cb94b34258242885a467ad053947c428ce992369e8909fd3d23e1642d4748e3e9cc258e2347d3148518e9d618691ec7298e59c2c31e16348f71f30d2e08d8490a61932c725e91b955ee30af9b91b978f5095ace5f0930e16d345c0c3264af17ace3bcacb38feafc8c5f42d8e12f71b1c7196ac156d0b72a1a1323eb8cc3938c349e7e20509478c725d3649d965381ad8e1bd032b32ca73950d8b861a129ccbca71872745d66eb0d3304c52c8af34cee22f274c4e53acc530cd340966f30c72568aacd5b395a70f0997aa124b95e8784cb8cb54a5d611530d049d47c5992b295654e55371a3f0911249a64b56388495e97b8cf3628e34ad2347c9309333a725696aeb31462abc4e9828f98f0f61bbc23cea1d68121e8fb94ef5a8eb34cb36084091ed3428759268143c84a7240accfed7)
(br 144
(br 107
(k 7 13 0x7998669cf51f18aa8a168f926e504f30c8f5d96324cc395a7e2ed1f4a49b20e36799d6ef126b32169f0e68a949224753140f4c3338fea53943aa522495b095d88ba7a9b8fe2daed27454c52167793d6a10b3ace63198659c25153150a81)
(k 8 19 0xe30fae73cd173bc629968d98e6996a79a2e1f4b53cddeaf08123495af28fa7b958a93d9a829b294e49d209448d4290b27d173ccef5a849eda4fca53962b0c1f4ea8a9ca429151129ca5275b68c2aab2b4350b2248aca72aeb0e54b46146d375d96a578eb4dcb347d0b6390b45ceb4dda67788f9debb176a7618ef62a94779e6759c68a9a60eaef27c37a7a8d96a8fa2ec734d1227a8ba974f2d46392e5a9d657b0cd3948a534c75b1d279cbd4699d68b9de274ad2047d1a631d171f52327d7693a35ea38cef09b49dc64f9ce8b8e37591b45d3b2ad5f5452b4a646c742c71a168bb4cea47d0b23eafa2ed326e8f8fa8bb2d4d23eef7291f13d65986e734d17186ef5a88bcf45d96699a169f94e65a4f2b47d371865992eef5290a38c7193e57bbd1730c9b2958b09))
(br 158
(k 7 15 0xc3204eb274d31a68f996629ac3ad395a81ae169db4ce73ac8db8e122568f9ad8609332cd6eb47e2e39e9e4cb1c759ae718cb30caf45c65bace3264d69f1ea659864e5d62349720425d0f4e43d3593675216126b871a2e759acc71fd4ab3)
(br 151
(k 8 22 0x394c7558958d70912956c9f3b5da46ef27c2531b77a4eb31294fc5da3e62a7f3b77a464c92e57a4e8db0d3318659c5c93936294af3d6823ea665389d93f4914b3911b4b58e9995e60ca586304af27d32e343c6393272c2c4a49d2d5de598992d53372a2e2cc3795698861a4d044da9285a52b512b4c4b594a17092169945d8e25c47aed3342c94a5a60aaa9c95e91932a4b8c24d8e4692e59c0471aaaa4a7586eb2169995e988a74f8c346caf23c836384ee17094cd668f8c72725793d3371872cac9f17cb323d3375a2ed318618684aecd34ccc5408eb43c75c2c2153b859769ca2ed34cdca34d3326caf3ad3e2369daed3f214eb30dde34d3359b5c939669991b4cd2361a7694a728fa2e30dde859a70d)
(k 7 15 0x2d48945cc52cd0b31c6396ad316a3e93299a2e9b06745d2d5da161de694e8b5609274b50b45d8e69b0c9390b6389b2252b8b8c348d1777bac2c82cb0cb534ce54d5379c91242d1f4dcb534d1530d3240a528bbd45a8753d4b5608a4bbd8a409ca3ad17659a709)))))))))
(br 108
(br 102
(k 8 18 0x23640956e74dcbf07f4fcab4dde6d7296cb44c2ac7f739866ba3e5fc2c214c51ae53a951594899a12a094e87cae6e4c853a67294dcad2666a1e6739aea5235351f499408f339cbb47a7c4791a6288b44c7f06545a36f31e68f5294e4b88525c45a5e4b90e42a94052d7194ee8d29cbf32d5607947bcd3e2ac9344c6291e8b2fc9f30d320bb99a2679a942ca349312b79a7c7d25c20a6503171022c8a9a6a42d16518fed730c4598630c9f8bbcd4a3e83f926428b23cb5c52d168ba82f356acc4c54aa092609b61cad0b23dce8bb1c40895b9d3b4a41d6eb314e5354c9970d)
(br 134
(k 8 19 0xc353cd335d173bd134d4a6aa2aaa26404819a8999aee598a3429d176566aaea9aaaa247195e63897a3e5f965564a24f9594692740b8d86459a646d4e8b8af778c373a741391b5864fa66e331c8b186e729d173bcd20e344ef269428ea22d3345d12266e322ca739d1735cef44d02c522644cc321ce68d9395651630c933f8ab1e47d26d5e54d2f30c8d5189ca1c44d2b2fe4e99a36c326d3127caf718872729b4acaf10689a56c3639271468db0c4be4e45a3651b5c95abdce273131138db5dde99)
(br 154
(br 152
(k 7 13 0x43d0b44c97d3c859a659a9e6593f4122697a96c310e97a9c4d8ef35cd342cf3a090ba78a36193ec117e1caa797e61a088997ea7984794587921cbf53ab44588f26cbf2cd863ccef53a7414a5fb4c9fa4ed7598a3a5ee343d4f6391318e6ba1e732fd4f7785fb0d2728caf35d3e99)
(k 8 18 0x2bd132fca327d010ca4f91a4cc6f22cd727ca33aa24791951147544a043a90445d3389a4e5789ea3e899a429cd289964411e4812cd869d22e45cd74f50ea58cab5d279797e504a7a3eaea2d3313a9b98f172ce2644cf2ad226999362269ba4e51acd4f1fcef395ae57a2ea086b9947f618c74bcd32fc8b98e71c4c89b525fbbc11bc0a2e2e43d4f7793e72a5ed727bbd3490b504c32969e97e779ae3be2669caa6447d0b4bca3618639de8bcf54b28e7611753d5d4595e21d4f5dcf539236a329e85cbdae28d1752d2f93835cd3b0a6f171a66bacce324e5da8e8fa9e8bb1ca0a9e8bbbe26a5))
(br 137
(k 8 18 0x14f799a65fcdcaf5749f9564fe6e85b5c264c3294a795a4c94b3726f1f79a5e5f852cfda62ba938e69ca6493a72a5305aeb306286720d1f46d3d4ca04849864ce644ce14a7a5a84dc4979872b0af529835d7184bd314cd74579474dd3952d04a3c24c369b1c98a8ea592f28e9795eafa7e4b976a5cf52d2aaa3cc6124ed2f18aa9ac2aacac97a7656aed47a794f9c82ecb325d4a4c982811779955539a090956495ac298a46a517e7192e4c52b63a6425c99224eac1aebbc5d92e6098a409660e657b5d5608b9fb5e6e14ad7b097e6188f9766ba945592ec56593f10a9749caf4e9394f4872949fa969ccdc2ccaf30d4b6115a9ca75a652c4e53b4f556b0aedde2cd4b51c9947d8f17)
(br 95
(k 7 19 0x15651b5c9d30d091ae71a7c30d0946c8743cd335d320f24cb5d095697143cd326c754eacc24645a3694b0ccb06354c779392e874e9363a9a6879ae39cd343d1a1a48739cd756982e50c156cc530c9923c4c8e647c6c44aadae65c5c4e859c6c8db8e12ef)
(br 81
(k 8 18 0x41a8ea5119314b322531564c78f831ca63f98255c7e124d92b2ad1b5788fa5e8cb1e4ee330c30caf4c5ca294c34fab29b92b9389b29566f3136618a72bc9b7293e38d0b30566e70998da4e4f8ab4dc9f13246c9f52acde6d71825d81f4b2bb3154a22c45a633747d1b579020c555cac44a9e539374a53f53d1f235314bd331b6b85598e4e8c738cabb192e2ecab26e969fcaca0a529ea7e97a96304c55dc6e12ef)
(br 67
(k 8 22 0x2cc13a5694e4c92e3fb953f93a3e57bcc4650147de6c343d3d4bc619764bd31859e6d725e1330f59b4c1321873153d1991a9727137b3c6c9bc2c8da169b95f2f15e8d9325694a1f69697c7dcae309946c9dabaa591e98c2d1f10b26d639b976545475663e8da7b091324eb0dc669a1ec713d4051f61a4e9b89bc6dae6386b9964e5673d52c9eac301465a71726231d4a2ad5e136559269795b1b8483995697c6daeef)
(br 158
(k 8 18 0x6baec9348d3b30c9d186d33cc39cbb38cd69f0959ae1e8d9960d6a5698c325de6132852047f2361ad0a3fa94c1455aeb30c335b1c599c6918529326093b3b1418d9565db5c8d9c6294c55dc24d62655eef09f03fa369fa04204594e50ab327d4a36a2a629094ed75294c54c9adae1764e9acb348dde47c8da7ed7235e6a7c5c4c9125693a348adac8e346ce71c6a7a7e799ceb3236c71e7173bc4f9064d9de2c281aeb5d4a27c8f14ab30a56b9e647c5ce33bc8bb1c9f98e448eeb293677a129d2b50a216aa264892b62a79)
(k 8 20 0x2744fe6254d554563eb30d33cce759cdce30d79b92956cd34dd2738ce735cc198b9442e629b88530e3ec726e94a5a93a2b171c6ef22e8fa9e9b88fd752b5054f4cc5da370f42d379882b4e772c7d0f21f374fc3cbbd1707977a7e87cad4f848cb0f2a531d179383ccc53753d0938c3066284976ef32d361ca9d264c526c738d687cac958e31a72b3cc7c8f98aa7a1e9fc644ad5979c5d874b23673861a131b53a3e9b84cb8cbb2ad3b47c4db0d096393130d3b426569f91f4cc974fd274ec4e98a4c94a4dc6d09599234fa1e574e54ae1614ea9a6e63a825d533312bc4ae170930da6294c11ccad2bc992ac9315d49d394c93952926b327dae13b8ca3e9ba9e1564f98659d06568db5e2e4c43caba98a942ee562b6363c9670917659a7e49b5ddf2f)))))))))
(br 68
(br 132
(br 98
(k 7 12 0x43c9f25c3a90b9092a23ebb4ac9946d138b93ed715e4ea164b8a3c4d0b46d1f14689cac95a73496389ba968f97f2b5253e12a7527e42e306d5193a5792e50428e922752a5049f2be432b5d8afa5e9dd2529254959aeb1a83218d98552c9d2551b486262925fa972b47d291413ac8494c6dc6ef)
(br 107
(k 6 11 0x10b4a4ab2aa7aa5299982226815ac5c94885a2c51a056a2168b2055b210c1234ae2b4755581ec832295675ad4a340a54559372424acad760bb8dad546499297585a91a60a36bb89bbc9495a9f)
(k 8 17 0xd64dca548e3e47a1ec7041ad46d254a58fc844e92e41a7c1064a95f1b48d0b0952957641b2e42216978f25194a39c7d4f48d8ee709d4a89d909210fe4f95447e9a952644091a4c8ea1d4994aab459e6e8f91ba4851d9d4947e56a56387523c264a33ab1cbb15e5d88d4a6564da5582e3097a7e9c957135252b32d2925685a26e3639ceeb0eb39d2a38d3e87afc3d52912e51a1ec126442e5671a3e89a94b563840a9499304529824cb1d3e3d43aeaa7ab052f23e89ac29ba9447d2f2fe16b590b4c4dd2f27cc78f84a8ab2048f5d94e69cf495ccd297597e32cbf87c5c8989db8c932ac8b55d138f8ad22694a3ea7aee368785d9c651c7e564f54d17671a564ad498f9d471a5b654a471a568fa548fad58216a6092e4acad1746d1343d7eef)))
(br 128
(k 8 19 0xcb294eb39d1f2fc3ada65fa5e6baba23d291ea8aa269d60a7c758b28f94a56455609761765a9833546dae950734e96a4b8eb458bb133899ce799274b541544bb4bd338595d8dad5ae0fa6557455254b56082aca38995eb5305a70d24e89821de689ad49310246d4abb27c89b05ae5f8af2ed3310e4fb5d9635cad13a56c4da71716723d4a7a8ea8aaaa2a91b32d2ba4939265139a830932e34aa1a0eb42cd686caccb0ab2650d759a7135a92b38c959599fa7a9ca6aa6c4eba48c579eb1b2aa9491e86bac265d713a7a1e53d2f8fa2ec7)
(br 96
(br 70
(k 6 10 0x455330922b98e71a544ac3449cd734d298ba66552aa13e409338132a2a13e4b97f17264ea691653a92a8aaaa6bd646b9d689a1a2ac933b865455027d)
(br 74
(k 6 11 0xd73ad0d11442d174563620dc6f51367390b46dae655597584393e2f9ac8343d1f35dea810e320d5e7585742dae22f1b204c72ec4194ee325dea75)
(br 134
(k 7 14 0x4d8627d20c9f3cd130d7aa954454846bad4c5181bcad294a92226a5bccc734ceb49cd75a8939ae65b291f38eaa44cd749d8a690f331d2f3bd6a44d8a36975328695046ba82c51b555b68ba97e9a994fa99)
(k 8 17 0x79a1e6babaa32fc7944ceb22629ca36b9363cc8f34cd77a9297588fbccd71e671a6c1f5c6799af131c6738e329d1f799aef51eaeb40c842368fbcc62dc68fa7b2b51d0f146bb7a84cc8d1b1469ecad0f242bb578519368ac6c51aedae09d9f5c69496a9ecac8f35cbb7589a92e95b8cb522c5792ec523cd72964bc7c3aa7a4d682a793abb89bbc559762ed1f4f6261768f9154f51f90bd5271e4bf18a9ea3f137985fbcc9325699aed136b840aec4ecf533243291e5d635cbf44da7170ab7a932132559272b8995e8b9d64d89925c9b38cd339d1741a1ec70af3aa2a628759132789a3ad7e8b1fc6725cd236875c5ca72a93a4dc8f31c4ca75ea9f))))
(k 7 16 0x3bd0f52a8c9f1de8793e8ba749722c5797e0e645ad4bf55886a949f5188692ab52bc21e97a54ef4354aa327e524994e08b8692ab527e16d71164388b21c7f4a9028da1e739de43d0b1cc87434e31f44294b1f46721626ef27d461de99a4e40c4c9f4e9134bb147597e898eb2fc4ec4e2e1d6579029d4fb4c2949b71a1626c276568d936e342e260854ae268ba7aa543caf21da611ee32270b455d6c7))))
(br 96
(br 70
(br 132
(k 6 11 0x38d3d1555991e4f9062691f4cd0b1dee33e9d4479d69598e246bb31c933aeaa267792aa95cf5c640a552914995a7b65)
(br 140
(k 7 17 0x39585544bf4f4146bb24c77902e3b29494ef0aae8a8b8eeaa6875abb65536027d20224cbb3bc9da6e99b8dcb5944c9e8eb38d13ac8576cb2925e9dd45495654d5d5133e9d49eab286824a1a40dd5853ea543693e9b92a1768f897abf4b2bc99d05c75d1c68fdd5ca4ecc4cd)
(br 102
(k 6 12 0x559024d976f313ed739c369020a4939a845cc62b2921694aca27d178a8954a60223cea790bf22c6d1ac8f5592e20d3e40a026909546cab8589527e2a99)
(br 60
(k 7 11 0x869df4926a526ca8aca44a53d38c93abb0112a759a83e986e31d671ccdca4f6aa0ea6bacc951369f3bc1d566e313e599c677916818acc438d2ab2875c050b2629ba92e33bdca3acc734cef38cea38e2b59)
(k 8 23 0x12121a952fc1fcb3435012750e9997e1d52b314f445cbb149654f7521542a926028a915bc872ea579049b2ad30d5355d165575cb492052129257a43350e3518ee97c04931ae75202d4a544aaba40c54fa0e5a593a57a1c40a8cbf4bc2495f3d1d4249014bd3d61926952e333176408931598ca4595154cd3d525c6739a642cd36b93175d6472a2a30c872bc4ccbfae933a6b953d988e51309561a6e4d95e758bf20295a55ae2567aaaa260579ae65b8a02104af3acd44f49b85a02955544392a578eb1598838c758aaaa899146d25445c97809dee5ac83a88771accef43413c97358fe3ab943f8ea35a54fa990e3479363e89b25eeb35c4ca9240cf4d63bc8b31c4db944e9b43f93b0d4389b3ac8a902869f4719a6859d75990845bac71c9d17216498fed75f8909d48109f436d2c4cd62669)))))
(br 74
(br 58
(k 8 22 0x3cc53bbc40bacc70fa9994ee31ce8b8d785937204af7993a274bb29c4ea373345dd6638f571d2451859a92aeaa31b20c8124c8f6b98e104c738dd69184919c8f38d153e8a33acf338d5e20c491e68139c8f3ad9a990cd38d4e8b83ebaccd14f59976d725e8babc9225691bad1525eaf1d695a2ecd4cca45790e3d4af799ce4cd294f4ef2ed177593b4ccc54b45da57237199b1916642d2b44dae63841aecb344dde31d0b4a5d6236a9cdd294b459c9d331071342c85cad2371c2424e62899d671a46578e73ad9a791d63ccbb44d093bc84bacc72f8a34ddae31d5e9f)
(br 76
(k 8 19 0x4a4931ae7f1949390e3f8eea70c32be3e4d966e3434c532a31cef308869df9510b27ee335948d726caf9e96f21a95c9cc715d46d1349cd61c98e651649326a9598e73986021858b311d689a3e7790b47d3d29a9ec06369b90128ceb2bc9aa5680c9dc640bd438d2b9e98a948db090e33ace543e96ae94d4ac98a933539652574aea9296aaaacc9c3d8098a7d2368590d4a5e6619ce29d0b75b34282f38d91e77a6e639c631cef38efa4c4ef23d3731d0138e6b15)
(k 8 17 0x2744ebd47d4f4cd1ea21ce33d53a62a7a8126a2c915b689ba4eaec04bb24c9d455ea31cc52753d456b21649acf49ea3e66d443fc54e7274c713aeb40837a6ef529d0d71d246293625630aece3275ea314612750d3e99a2748f9c63f92e639cec54f503192963fa4e718e3208fa30a2a4359a57595565274c51522acd46502790c31f4a74f4b5989c621c9b18a719f4cd148339d630d2672a9b313c94d29a729f6325c53d5743c9055146420e040f69a8aabb6d1013e882106fa8ad644dc6543515bca0295a32cd28901104cd2d418e779d77d536628c9c6811cca47193ab8aba948c7274e35269a1c638e9b3d4a5029599912b2c93e9d2048b09)))
(br 78
(k 8 17 0x21a63b8d0f2fc5aa422eca097659486b2216d33bce3a48739e687acc25c8b79a8e87a56ef17e9f4c859bccc78b949205178cbd44ac9973a5e77838e9f2b42c5acbd33a5a2e51d554648698e59c04f314f71a028ba672b9383e902b331cef45cc23bc9f23d76eb045c3c590f53d9468caedde3bdc60eb4cbbc9aa2a7aa328127d4e27c779c65d9ad1721d214788a9ad2159b0c5f92b434fa5a98a8085fcc4411d44c66a652d4c5256808ea5e6aa629f46650b4ad275a49f9a8e3a0902f54c871a6e99d2c40a5d272665a98b211de34e2ebbac8f5314b58cc4c38cf32fd0f21e5dbbcd217ef331c34bbe523ad2342d1343cf34a5028ca6c8f92b43c9f2ee7abe84ae3e5fbbceb06930ce754d23b8a82a497e90b8c73a433daa94127cbb48c718ce4f50275b28751f498a056a21e5d93e90bbd8b09)
(br 90
(k 8 15 0x7a906e53bd291268a8f344d8a6909aa7ce5434ef35885b5cab2b2f331ce76299422cef1dc698fe9f28dae3cd5e27ca32649331c4398e8ba3cef758690c723d3335484ef8987293f594c4ef8c863d25131464fc8497156899d6ef849d427c4131cef3a89b29d15104d28c84ca7cc71330d394ef0eb2bd134f9063adca7798e759893711e75c5c5192653a1679a6ee52264da2a72aab213bc4d90677b1eb2790f224a127789b21aa724c899de9734a320a74391e5f924973bd13464a312e77c24ea7d07f25cab1d51e0ea4b8c30b41a32498aca32d713d988efac90d34bac45c9f486928c946f54254e09e39946a725c93147153e8d725d1324d8a81)
(br 60
(k 8 19 0x3941d64b917299aa2b311cab2d64539a51721a4f8e331d2d206b24051f5355d4b425e4fa17294dd4e71d65ca2062a89a6a43d373bc811132bee22bce343e022ae9fc056975cd4d798a642aab2d245e4a798cd4478d2e57589f3bc34906e56b847a2ed714e47bac2da1d02579d43a849ca5751153339555988d22ca71b94451d5351ca3a9a471a6a3288aaacc5326d26a3a8209d50d4cb3498a2a72aaa3a954809de4d4ca1c64dab3010eb4aeca9aca5ca3be2a7d)
(br 62
(k 8 16 0x5456529cc510e3599a62a1a1d49a92e65334f5314b3490c5438d68999a90a1a691151d4eb4d692136779155352324d59619d6874be623147524d9a1944d39547291c64b8872caa3728871ae719d697a8c973a8ac92e49d46e37aa2638ce762c64229311eb49262a4d54ea2ace73acef3d4e35552db2a53090817997e699d613c9ba524bd357199c61a26971c6949b438cd662a267359836a6a3aca4276677590e5195e1d4e644d3b21c6b4bb8c46d2b4dd497a98657c547189751e266ba2ac5778c50eb4dce69392e1c6a494e99a16eb25e966b06b9d7294dd4e35d261ccfe629563d4eb7192ea312e408d74994e628fe87728a34bc9752d274d414f6594a0298a6a89994cd1361a99)
(br 58
(k 7 18 0x23c9325c4bb14e329c11497438aa2ca62aaa45d64974c471a2ef52c85924d9b49093290ab3592e1d6539ccd7518a3216a725d0e39d9b092265192e22645d6462cc50e38d137ac643bd1738ce6093398ce4ba1e699164f9ac39a8dea1ac1fd018da8dae28c6b758eb236d73bce3102c58984f97c458fe77bac458fe8b9264788b4fb5d7e5783b97e899a65391e75a7c75c5d9a99)
(br 42
(k 4 8 0x1134cc314d2314629a59b491265928c98ca509)
(k 8 16 0x8143449c616b86122eaca16596690926c348c2d709f4c5e685a1e8b91e73b348a26cd7484999af132b2899a41a6264d08ba837d798b326c972288f2adcecd40b1535062ca54945662ac8acc6531315151ca2638dea27ca7314b24a59a1369e90e55b1443a9c4f9567f25cd231ce51355991e4f8eb7284192e9f396024c4af44c978690b2be2a779ac4d986758b31dc3b9850e57825dca869ad1e898695fb8c5f88d9c6ef2cce54350e4f8734786119d02a70d24da2626c9f2fd13799de739271844da5e7328daec54c9947a88a4f98a26a6545d5908b45d9ac524ce5948e524cc55753144ca30e3b2a26f58c848692f5114c509ed247f7a9ca22cc73bd8a8744ccd349950a5c2ce333693658480939ea8f1b4dcab53855acc9f859c6f5545291353d54e7199452ea2a486466ab2d25eaaca5234b95326d)))))))))
(br 132
(k 8 25 0x14643c2c1f6169f69885a8e52ca5864d97e8992655a364acac295a6b30d725cb549c5c4a51f4ae1649a2e216b528dae23cd761b94c71868d90b2cd1f53d8ee711331e16eb3bc0f24397e9ea62d35292a7399a77946a704da4e950c2e5639ea6997e1664d91e98b1c63b4cbf52b8c739c638d66898e54793124f551e4b54b5134f55a38c45a3cb328d8e3e873a4e9f43c294b595a26879568dbbd175fa743e92e12aa32ac698d855b1d1b8988b4bd1328d8627c778fe4fa8c43a6647d331fd1b51b94951464ab1dc622e77c6cab2368b9571342daec5)
(br 60
(br 76
(br 102
(k 7 15 0x52ce72532b116418fa3ad2a9317e4593694a461f49595a369b9ce75c5427dd6a726e53929205134dd3e6b931544bf1f5331163e94a4aca53795a370b099bccd73ad2623f79594799ae95ca45a94b314d6160e63bbad4f0d1d6c7)
(k 8 20 0xef5196a4ba9487069338961e825ca7348963ea2a6b38d3e13e9d2d4ad29dde4a91e24e42a2a9d25d66eb16a53a6c0d2eb3bc871fd6a49a2c4f9ca5994e4988f8b6b339495a36e74e8a72752b46e2e8989d8589f39480acc53a73170bf4e9672b75835a569d1154e96aeb07d4e92a4d8eb53a8caf22dde11f7293e77a7473a5c952bdc6c3159718fe4a8e3328af3acea9a8659890b15980a16eb3bc831fd6a0eb61a3c61a2eb328d3a3ad131663b92a4db8c599367527471916869d67f52b1c3ea2e9888fc2d0f2fd1b45cc7618b329c95c5dd657847906c711e9f1f4b313a3ec5e26d3236137173950d2553146c2cd021ac7f28e1a434ca57a96021164d8e70d056d651642b94938c242a62598e697a26eb34e1614ad3254a353926d7))
(k 7 16 0x10d55497ac8c243a269d57489ad4255155553512ae54e946154a55656ac312346d0b44d0f47d4d6191630d13ae91320d6ac71871722675b4c979461553e4a8aca2c852cca352b5c5a8f33ad0f34e562533325e87b0d663ad1b4cd4934e1a3acb34dd1f5750f63859c6c5264ef344cc734e2ecd))
(br 76
(br 102
(k 8 19 0xfe9b926f326e8f9336bc2d1330ca726299a26eb08ac6d234ccc32bc7f73a2618a8fc6c9b9573f1fcaf7995128e16205274dd1b2ac3fa0c9b136bf26e55a36d718a61c4c9fa6e5fc2d164a4a74548b75cac569d6899065fb4c95a26205ae35e521024a91695926f330c568fa5fb4e3e4acbf47c5fb4d378a895538408b28b19d1b43d2f226c325d8b170e7959162a2aca0434d519a8d795ca44d9166b9a73785898cacbf47d378a91e0a31fe7e45bcd0f1164db9c8f08b79c5d8a34ce73ac8f53a7c2ac5191f4cd164c636c50d2b2a82937986c56952d33a0a725e481a8b151f8988fb15864ad2f2a32313162c6dce131505e6a39314ee573f4bc89936a0a5f574cd271e71b1169988b8db5e1608b27d7e27d3653c7f6b9270b758a89ae4fbac20e36e753c349598a8d87726e1642dd6c7)
(br 98
(k 8 18 0x27c24e8fbcd662961a618c34fa8c6193e2cc8f4353a8b43c93a271711f526568691e1a53e4a95940ad49728e1fdc647c8fb8d869794638c7328d3626e1ee504ec9d0e27c8f4d94ac71169d92e0e652b1c8da747d0fa52a5c46c8b2290aa327e262965fa74b51294ea1a8b4bc4c6520673e90e3092f42cad3a45a2686a8d86ef18e419e617e47a2d1b29e1f52ae509595a36b525d862568b27c9539471b1d36e7061a150b2264aa57272051644c87398fe77a1e524951df318d8ac8fe3ea552f7288da729b8fa55a54730858dbbc77a3693c3446e1eacb9445a7d46d7)
(br 107
(k 7 14 0x14657cacd316a5697e69c6d1314672a2e3fa1a395174295e46c3a8fe8b204438fe1fcc321cee40c344393651b94308fe951023a8fe9f5ac040bf21d1640c34428fe9f254615a89521e95cbc857283fb951308552acc9f69c2c087699d6855292a51a9c6995e93)
(br 99
(k 6 13 0x8f4dcd342cb326c3495e274ee479664189b2cc8f759de2348f26c932148371c4c0da26ab5c64990b3ac45ab53a3fa1c718fe26234a4c7f5a8eb3bce31fd4a9504a936e32754aa3)
(br 105
(k 7 14 0x85acc42d0f9790f4dd66459ac2cc8338d4aa32fc4bd0f7a91638d668725e25f2b23e1e13a9f5fa36c311e879e64fa36af2568d89f2ccbf1672b97bac16695a7501be859cad359ba3671c4c7589dcdc59aae2717)
(k 8 18 0x7f45ca722e47a1623d0e9d4f49728c439464bc7c479672f217130b345d3330c9f21d3a5a89d266418d69f21ca54b84aad49711b3d60256a2c7f1334a4f3405665c54912f354f83b93e5988554e02aaa572786a7495c5427c614553aa775afc1ad3a4b9461664f90e9d5fc3c538e51274e9d6b311fa5c34d610d564feb5214a74a8a75189d4dcab1f4a513a45c343ac8b4e946b316a3ad3a51a7d7ee7043a8e55a75ea5294e2369ca5691c54a775a260d69591621a8b5fa5e455d61e643d6d47d1595915759f54689a742570f4e92a9789691b2b16ceb51a9d86ef0ef10e30ca515aeb59856bad3925ddebf097bad7e9f4e84bdd6938fe0b72f3bd1f1fd0e9d25dca4a89f4cc4a9dea551b8c10ead434851f43e91a47a75de10ee54f4ef27c77254e725dc646e26af))))))
(br 140
(k 6 15 0x1c6e527c8f2cd1f43d171d687ad423d4a5691361a9eaea1e8f96a8bb1c599ce87a3ecb16a7595ad322e4f89f5ab5c799966ba264b98ec5)
(br 52
(k 7 17 0x35e932f087309af3d1768792e6398a6ba5434ceb31e92292a54ac4d1dc8324cad1f495308c524a1acd44c13ec3314d745e5e13a5da1ec331d1735d2a31cd734cc345e26ae90b2ed2b30ccb31d0f3acad34d9b6912a7a90a72a2a6688522cc762872a2a9d574ad33472b16d359)
(k 8 16 0x4ad2f31cc325c9f27a8ba7461a3e87a2e30cc75aa544ab148d0a7a54b527c8d79986658b532e1e639a62669575b3431ccb308c732caa42855216b229cd332d171ca4292a3954d45ed2a8a7a45deb594e9174cc176a5434957998e75a1e69d259a1e663a1e4bb3472a2e63d658a592b461a5697a7a5189aa7b954c5594a89525c8549dea18ea322e8722f3d2554a30cd332c6199669a6a9e9253a34c9d5690b4ed2b2cc2cdd6c713f4dd2f57d495a90a52acb0d13f4dd6979abe69c5c5296a69ccd9a13a5d96af343c5d8e6d74bcc739d8b29))))))))))))
(br 115
(br 92
(br 98
(br 144
(k 7 16 0x1425dad4cd0618b67abaa1a16ba9aa8e326eb395216598af3e8ab2cc8f0b355a9a2ed3e7d1be664d87f46cbb334af5383892940a7c4093e9ea72932849b5a91f8b93d5452b47c43a468ba36bb619745d906578fa5a89f46c9323c8329d0271936205864527421d3a63902a5)
(br 102
(k 7 14 0x9726d0d07d545570311729cb5434d24ad03207494fc6723cfa9f13e41936910f3868a735e062c9c63cc9b0fe478f63eaac6725ce34fa64133031fc974f895a7c6f435760739992e338fe93cad0316b0d559360ee6baec8f11f4ae929eaac9b8ba045a92b2569b21e8fc6d3f2370b4c92b47e2ec7)
(k 8 20 0x4dd3338c17d563bd0f2945f599c64d89b5d987311768b95b43d4795a6623d0f619c72731c136b5274c1878b32acc345d2e8d95e6392b2573109b1ed665da174f13255b8c599363b9b25d93a77b0e960e64e97657acea8bccc71772318ea4b8c4b93a6b94e5d98f0baca1c6c9764e8c312d5d9829f95f1742d0315685a7dae6385798e5dc8d0b27f1f27f3309d306065792e639771711f42c9349ac84fde7294b4a5a7f1f31c96b8d3717723247034cc8193b0ba782294a812846d98cf477a7e8daa29ea1e5992b81848a72a8c0d2338eb22d4c32944ad8299245399892b4b53f46d0f2bdae4b55518f1b48d0338e4e2a2ab8a4aeaa1a62aaaa2bb2ce9645cb32658e4dcace348caf2928bc9c52aa26194e8b9324dc0e9e24e57a7eb340e672f)))
(br 82
(br 108
(k 7 17 0x9d0ce569e426d2b0c4f228b4ab28c72ed094dd3927a59ccd1b49d2bc291429b2b26cf20fab33bc7327c972bec72ec4f51f544f25d90e6565e3e99d0922824d664d9e4635d13345d1b31c63b0c8dc267a22ea6a5a7921ca8a675da5909187514b5394c65e5912b18695cbe9e6ba4e1de4f966a730e6335084a14d614ef313e418fe4bc5cf214e37a128523d0e810de3e98e2cc93bbcab84986a3)
(k 8 15 0x2046b23e778b36bad47f1269f06b1fd6b0b09319d274f9debf13e5994243ca110a46acc9f9e8ef4349f11ab3a8aec204bf27e3e598852cc9f1f57685a8c7793e4bd865992ee305121c854982d54f4267b4d11ab29444267a875d86197e51d348757d097193d17656c261643c671fcad4c91f8bb1c1ae84a2e775d9d61aeef4254629d171fd3e2eca340821d235da1675ad4a338c719d691c249945d8e891325a8fa4789986a128b9c62ec9b7787d11eb549c87424a745d3e2ec47964398de3ac87ccd27434ce47acd8611e43ad45d946718a2c329291ae290c2487a3f172658e9d))
(br 76
(br 122
(k 6 11 0xa719a4ecac25ea37194e4f95613b0f28d8648d1b12971c9d7eef15e9993d8fa524493a5fc5c4e90e12e93b8c93c2c26648a5caf2ea4c4ba7582b3)
(br 90
(k 6 13 0x4acb32050d17e8184ba047b244c35988f26d2f1ec672fd8e1e72942cbf2461a77a4c7798e4f89f51936818d7859fc28d0f3b9024d9de63a246198e518a359a1a9d)
(k 8 21 0x1de9d28c27af359893a36f3245de4f6568b89d29d3ec10959d6c15392648a16d71468b8b8c0ceb45d3a0f6ef5784fa7522bf0f617ee34f6568d93675912212e33ac3d9d69d4992b85b1c519de10f0307d46ca14c60620d394a4f3869dc35d0f51bbc81538ef1468799a814987b3aca321cc34a566565273ad2d25c914c425295a62a79dd7e6bc34b3858cd28d5949d394c4ef2049730cb371859a628fa4c2be729394f49e5619d1b49d0698b8d0b43d8e1deb1a5a84a3e35e1a87a8caf1b4c74492b2ccc742ceb2a29ca13711e6948cea8c353a8517e40cb3519d64f5196692b1c6834b48942d0f63884dc53a98e5427af327c911228160875a9c9342dae5f88fa0c9f42d8f752624490d40cb342d46718bf3ac9b38d5e29e93a62acb8d0b6392b42ceb4b559424a8c353b55)))
(br 90
(br 64
(k 7 16 0x8fa063b91e933bc11e2fbad0325d26b315c42c8f43c9f3bd26c72528f95a489dec335c9591e8da067798e1231f619ae7f0314248fa5656d447247c5459a43a3697a432b2b65222e77c7d3135cb31ac2e8aa42a867a48aec3cc4fb5d2f46c9143ce60ca35a7c8f35cad245d63f9461aeab3aca34b90a15a6bcf6065da9c28c47946ab6b98e89)
(k 8 17 0x4d946599570b0f31469f3bea240cef8799a2ccef3e8ca5095a930872ccfabb0b347d2613e4d2cd76206878fe499769f1dcb385a4431e96819763bcc72cc8197659a7e9210e655548a13eeb49c879a85f90e3fa7e1a9d093638ee519ae4ad568903ba4e064d84baec508ce93639de1debb47d294cc4b9dd863bc9b558278b62990e5595a4d8faa71fcbb2753e690ee3d90e3891e11e4924d093044991e314e42cf32c0982594af9ccd43066b29253213e89f15e639de59a0690a4c7f30cf230c8594e4f5af21428d726cc310343c9b538fe499765449b2ee429f17643a3eef26a8fa165dacd225d))
(br 66
(br 64
(k 7 13 0x3ca7e8db652d3d45d9c63c91f28c53aed0e2ece349d56798bb2ccc725e524ad2747db2c30a331cd9334da6f14eaa93d4b5765951b6cc5c2edde66a424f5554b62f090a3598d93362e40d2b4a4cd19b17b29eb33)
(k 8 15 0x26c86a424dbbc4f52f4354b6c9eab30d947e2ec70ef2cc86b654e21ad91fcbb26ca18b8a1364fa84a1c5396663884a849128c9b21d76498c7718b328db2c306323c8763966778c72cd29176498fe1153a411665fa0c6c8fe6d618772bc989ae7a98649bbcb30da5995e989214dd3179c0d4e176273714853b3d18e879765099b2912e6397666c7c539864ea1a36b662e2746194eaca2e4ea63031aeb39989d3646b986ef2ce128d176539b230d312be0677830caf77a066d2e95547c6c976c324d0b050974daa71f61a36566ab1b271aaa3e956449364e89d618bb26cab30dde13694912bb3644d9c65da1caf334da7a85da3e6cc5c4eb0d8e69))
(br 122
(k 8 15 0xcd28c8f2fc5d912959bd091224788d22491758fe878911ec895da9c334911d679a1e9f5384393648853a34914fb35765789f2bd7f17176518a747c8f25ca32ac9f1465093ebb60bbc53a56859264f84ba9d09558a78b8ab66a04539c612297498915dacc47d2746c9b2ccbb2525da9293c2c2b63e8dbad2f848eb2cc5f966bb8bb1c5392607f43a9c409669724c36a84ad6088f4a46d1c68da2e46a5236a849b1fcad63894bbcc74cd4648477a34ad28d76c30bf8b9362ec5da72c76194e9993e0b38ba72c712b43d1763966c329d1a14bb8ac2aaa7aa4c251713963966c34cc8bcd4a29d)
(br 170
(k 8 17 0x2749128c9ea42af1b24e8bf3043491e9d28c8a52cd91153140a9c5f9b24e8691b45d1c4ad28cb29266ca048ac3146859c65f9822bc9f2fd121453a7d0c74fcbf8fa7b1711a3ad5640c8fa6eb1a1691aed3f43d3e518d928d024bd3d4848125e9090251a9c578816c93a7da788f8e22357649d4481a74e315924e0641cf451b64a686b288ba5195ac70bb48ce3a8a7a499b2816186192127d4e8d1a4868d690a84a324451a04891f6ba17e93bbc9eb1ca8a6e3055f9e93b21848bf0816091a57909574bf5d959425394ecf44ad8e5fc7e2e55)
(br 42
(k 7 17 0x2430b4dd2f4ac779ae5095a488cd468cd35c79a06eb4f99540a9c2348153d7417e6bcace31c66694f1f4fa073308d2bd7e60902334c14855d9493a7d2c64e8f3a793d4ce064d929274aecf5d7170bb3cd4d45e7a2eca3948a36c835e54a31f53ac3086a9c7d66921434a3618819868bcf50d75aac99986525614862eaec9c4adb21433d4a48153894946a7246ba304fb31)
(br 34
(k 8 20 0x719b2334b34994e8d03d4989329d3e7d0f64f9032bd17424c727d0e1ec671651a9d0c64193e4e8da63a245998e304a74f98679146568934f9368b89727d4e8108f2b4a35382cd76adc7d37434ef484afa730313981a3e99cbc979b2669035fcacc723e598bb7993d81c5e9e2069d0834eb1c4eb0495a5c4d9264eaecad1024ea8d8618266a9cb312e9fa7c5993eaf1266193ea36b857a24b30b34f93656aec3053ea728c2b50d28c7d1e4a7669829317e51a745393a56a5e5197ec3758799669789d3ed3d3325699c5c8f9b286a56c39392b42ceb0212e8974695aa718e6095a51b0c30e96b0a7a66a04609f66335)
(br 50
(k 8 17 0x3349a91126489f4711668ba664fa06bc8b327e123ea74891666b94e30cd72cca71650e304c7359033bc9f31d7e27d0329cc766a344ad1f538fe618c325d264fa1227c933e91a488539c69f2f23ec0c2448960bbc489c6c3182b331e925d13e35cc3518d74b8c342517489033bd174adb230c9f4255f45d0b6391766a04489b26393a5190330d4d43d293cc4dab7174cc4898e6c93a44cac5f98e9fc7c5fc2e9e4f52f484bf27caf2aca36b92f0a745d3e4894655b044fafc9330cc7275d64ad1f4de4e09326cba7592e3691a4893e40a9c4d98e5694640922c31f66335)
(k 7 17 0x304af1b4ad1e481244d91664d9d6335212fcb34685d508d921cc13349f3acf25689ba06609b25da7cd2292c136502a70a4cad1f4f96640ccc5f942668eb94a6631d3f484bf8f9032cc81585b3170e3bc92f6c89fd2e52908914e55a5fb0c1e46725c7f2bd3e619de369c6598bfb29820f2a4b346d30652245027d09f2ccde2fc7b2ccfa29d1a9d)))))))))))
(br 76
(br 98
(br 102
(k 8 16 0x10d25486a6653e568b21a95a1eb540c262938f68dc0d2b4e56ad718671a5c71a5626c8f2d61e9c906c710d81a366387f31d4abf24e81a1663845c0c81b8cf35fa7c8d8fe63a06998c740d334192f4cd29b8a2e1c68b7983f9cc9b0e64ddb447ce3338fe3ad8ca4a1b2795842c0cc74cc7f23e7325c39a2d3e2147315f2fd279593e8b25dae0c50d31e72ab081a2e1cc974fd240ea7349e563ea2e9ea0556c113723c41aae0685a1e1dd0f0b2958d92ea7)
(br 107
(k 6 12 0x21c9724c8d9534dd2946e7a22c8da1e9b23c9f4aad43950a21d0f1fd824892ea712e539832f1163d9318d845c0d3ebf1029c916939229792ea512746d6a6c97e11e954e4bf49ce54592eab)
(k 8 19 0x43c738592e959c623272d64954c516b31c63fa36bf019e62c710f6ca2c7d59a363f8b5a7293b1d17559421a52f56440e7e91a5a42c7f40c95458ce87a37315a8ab285ca53a6c2b6879de71c9c93a6f2f35871a57274388b1fc21a8b20e06718ff275f83fafd368d8c153a444a8fe938719cc9590e8599c8b46c255594e517276394e4b9224bc87156bf4ea942068b2290a4ad034090346c8b86886ab238e4ea7cbc53c8f8188f938338c2318fe38905492446945a36bf21d3a11e5fbcc95a66670ee4793621d1623e65275029125e4dc3d1b5a88dcbc874b869116d94a8938feaca1c59a3e4ba56a7cbc5991e3ea551b0fab69224b897aca9c9792a45aadcac3)))
(br 102
(br 134
(k 7 13 0x27e52a085952537a88a752551ba8a1ca575caafc3cd2b71a523e94e4fabd391c65e6726ca163092b4dd39a88e357857cad594fd371865395f29506ca850a70c298d25513a85392f4dd5f295072a950ea616a293965a4ab298a72a5048a4e3e2ba755d5591ae95d452950616b5)
(br 99
(k 7 18 0x47ca319556936e342c9f09f1e48b5695e509fc9304592e3f87f30ab50f7192643d390d23ba628fab48f6ca94295c68591f295b249a628509ba9ed917e3b906e31314fd275697f0b23895a62e320ceb2c91e2b63e751275653d505491fcd91c661a0675906254c49891e8f9d495569265191f5591b18649cad5f1510b47cea43d031d44e66250a6c8f2fd26b5)
(k 8 19 0x11511555c2cd929c71a6e1152955ae3364d724c755790b35c853ac9b2d57e2d4751fcaf2fd56364d72fcaf236a742d371163a97e93927454b55794eab1474bd3753d27455515797e8594e55b8d2a30c3faac973050226c3f8faab3acbf2bcd929c2b5632555e8594e5fb8d3f2b29aaeab2187635667a6c8e342c999ae95cf4d9c2a6214e5593e752924aafc1d5c643d4eaf30eea5253db288f1cce315e951868b15e53986592054a2acd746c7193653abcc34c4814288f38c812ad1b09f479022b481719562b6373110f51f1a9ed24579568dcaca7a63378a81569ba1f7d256621d67aacc54d717e4f902519570b5ac0c5f9ae4ad023d4852bc9529250ad6522569c92e6baaceb1eaa1a6f29538a753c55a373d0a72ac9fa4a729ecac5265694a73378a8455d6ab12ba9a5255b0cbf29e3e2ad292372b15679cdd1f205b317)))
(br 99
(br 132
(k 6 9 0x2ac9b08b8fa624dc8c9891faea4e4bc6c498775594628d364c5574dd3d5997f0b10f2fc9eab54a3aaaa27b1f504566869bc8d292aa94c9d2ae312950c2255a5993b2f2fe3eeb)
(br 117
(k 7 17 0x2aacacc495a4e8f916a50af27c9b4a90a47d4a7f13e10d296462ce4e95a3ebf15a4d94a9529e95a3f2f809d44797e958952fc39916a58fa2452d2f958ab1ca528eab320c8f8fa4c958872fe3e9d0d24796d2d65e2cd1fac97e126b598ca4939398fa522ce5622caf46e631511e4b51b4a4ad2be9fcc498d0d7e4c56616693aab3f4a456cc63f0b)
(br 133
(k 6 12 0x21eb31663f956a4cace32fcad0ad30473718ad3950f4ac5fa949d5995621ea527d47270b32866e719465fa5627c43c3aa7d2b5a8a5569e4ab21e4fa54aaa865251550d3fa3a563393ebf28e629b)
(br 152
(k 7 14 0x24e069b13677b0c49a1eb30fe49a7aa3d2c1e54aaa98257b8d2929693a7f15296a4a2a9394aa9a7f1f14b9397e20c9f21c59a54bf28e468b15a4f8288ea42acc3f95ec380856b0c9f8a9152fe5229ec32fe8e14a56b0c9f8f8871e42cc712b47f3c97ea571cac819154a6568faac71aaa28caf38e7a9496a8fa2b1b)
(k 8 15 0x4dc8d2f45c4bdc69f9372b137031155690a559425a94f29e8722e81a568fa363fa5a95c084eb9450a1434a5447ee6a5a574fb687f11e4acc23fa3f011014e6c6e31363f8ee71a368f91ed92754a27546c31392757ebaa968f8e315ea31665197e9b2aca592a51b0eda2ad1f30d0317e42b8cd22ccbf4ad4b2968da56a6a829cb8c9ba56d91ca2ce929cc7d4b2714323ea1dac7f16b23e3e51a2c2b6874b6195e14656a2ac30af4dd26b34d82b4af91a522be5e20e3ec315a578ad4d8ada5c9dc62cc9f20ce34dc9b52e06286c324d5759)))))
(br 95
(br 134
(k 8 16 0x40cd746c858aaa568528c919f8f2968a38dc9c8d93e1ae3ea8ca72ac9f21c8b4a90b312568d9169cabc938b2bacaf42b2a42c93a0642a52eb2bcea9d1278592624ea59d661c046bc7c6bc2d51ac91b3cc9f3ac75a064e926578fe24c9d1fd170112d75a365264e49c2d222566b9d426e06499465792751dd622d2d2bd2791986a9a569cc044ae1649ca662b51371e50124f0b518935a875539c647d2b49c934e893c051f38d66579de184af5452aa5)
(br 78
(k 7 13 0x4ac8b1168542d3d1d493a16a5424eb24e859d71522e4f916859d6f50b347c8b40d2b61a168d842acc8b4548ca57037593d2468caae8dbbc8dc5c9f23f397a8ef84dc47588b28c8abacaf598aa94a94c9d1546d2b77859ccd554ad1b8b88abace34f8939d66190b46d435aaaa8aa448aa367d16a41a2b592960749)
(k 8 18 0x2549f40666b309b366626b9163664f031663f8bf8cea194a51996070b1aea5a4f2b146f3166618fe2d4c1458429e6b32549b22a42cac8b579461669592a44ad5d72906cc9c81a8e56bac6cb5c9b3a8524ef93a44c33aca38a8c17a90a528d9214a5578a31f4af27c4da152aab0912bc7d294ea499b2262aa8aacc469228b24a94b011221a49545c2c5a9829b8fb1526ed98188b112af2acc13662e8f10a5aa4e5292735cd98b9464549b50d2916b312950949dde0b585a2a6ccc6071b15553d5393a123e9e62d9b25290a518f357845a960fa4ab06aa9c95b274bc98a4f1b77893a44c30b393abc852544a8fea59582b55e4288548c9c2ad392b4af8aaeb3115ea58193ee3)))
(br 90
(k 8 17 0x1d69e89d7a8859d4932752284acc2551e77966af25281a1a558ab0ed1e4a9365192b26ca31571f43c26dca86a068f2bcd612f1f11f25d0f94acc94946239dd0312f28ca18fc351b3bc75a1a81a3677a3c9b4986b1dd033bc959de86a548fa36729de86a068f1ca7792a9b3f91f3bc4552797a7a77a1a57a3e4bacc53dca9e903599de45a1a8f28d3ac31d647a0281966137358eab32548f2251b8591b434999e68ba1a54d0d81c0586d7)
(br 86
(k 7 14 0x759570124d150ab46dcaaa94a8aa453d38c3591624d1529d2b948a78d92b3bdc6af0e538d4b4e4ef49e5e24e9cb94e343a0652c6149d194e5035452d3c903079566fae532a7a5652f102368d2151962a9d)
(br 107
(k 7 15 0xa31038da528692e435035988f46d4a4ac9b4f49522d5640d46d928439a0657a1e45a5eada5675893a3e87ace1649c9353c93bcd43166989b24994f0324f2b2de93c2d2f9b90b47897a62eb27b0b27a4fa632b94825d8675a9caf1b2aa8ca4a845a5f1f525ea23245c7d29365caa314f0342e36c1)
(br 108
(k 7 15 0x12b1ec8f0aaa45664f95e55a57270624388a36875aa92b3115e53a5e559664fa2f0921e579312ae7e29ea1cf51f8ba3610f4cd3f4a5673153d2715e93a565626c8dc7c3fa7ea995e9ca9e93cadca2ad1b2364ea4e87a9f2b81897acd1b2068d906a72bd312561a46c72c7d3d22c72a6d46c3)
(br 87
(k 7 18 0x1dea706b4592a97b8c38cc34c4eb49d2a5589e9d47194e959131525675a56064ae2e1d4ab0ea4ab8d2b4f44dd2b71a248aa572925295a9dde26e8f3bca329dca4fb0442c348694e778ef245c6a51ea9592b77a7a388eb46d1e71a7461875a4e8ab065248d274bd030de93cadc69ba1a20275a06aaa2a869c695cbd3d4eacc9b)
(br 89
(k 8 15 0x87a0295b8c15940a563e91b313291555425c9f4b55551a5f273a9ca91095c050b3991e498a58c243c3ca31cc51a9697a572726697718a59aca4a8c4bcf53a49c8b55bd451a5e94a7a438e34a88fa4e91b8eab0908f24e028594b4bd2b4c6524bca34e956eb252408c1204912963e8791e4b8c12949121465498eb10f60ca54e869270ce2d94f0f25d2b719034ac758f53bc9ca1aa8c64e34f4ce6b1194ad5b4f4e3339d64792e819e53ac3)
(k 8 19 0x87bd4799cc41a5e45a1c9789d1d4fa43a45031151b6062368792ef323646ddea31235052f51d2b77b8dea46d2b45c9d40dd638d1742e12a71ea75a129f116939ca24e4bbbce522c9f09127ddea37a894a36ef27e1275aac2750225623d230f7789d46e0629e75a569d25629b2b4eca44265299a871b7289d3bd030a74ae5e7791ee5558a78681e46b425593d5ca40a1aa7429160fa84c6d2938d2a0ff01434811848da9c6b1e453a5686a0647a748fbbc8b1de45cf49538d4a4d84691b23d0938d2a3bdeac125d0d2948550819cfa50bbc72a0694a36275312561aa726d46c3)))))))))))
(br 108
(br 132
(k 7 12 0x2ac9372a7a4aafc72b0c4084f9744c6ea752352a4a53d27eca24ee327e63c8c205df1baab0438d5d2ad8e395766091a59931297553aab448a824dd2d49d2f7791f728a795a97cdd1f4f62e49c9bc8d1747d2f46c8da2f3d638599c73147d3d45d86a50c2aea9b88d46e7a98a549ba7a8fa9565638102b2ccd5d9ea9ebb30e2ecd)
(br 78
(k 7 16 0xbf31c97040a9cab22cb3294e61e4a54290d4652b81a722148f10e7b2cc8b2bca5a794f518a35f9334e410651a048f5298a1a52aaacf4e324681c346394686c7eb2c315e63966528b34acbf8b8fa21a9ab8d1947d2b12b55966bf25ea528d8727)
(br 86
(k 7 19 0x1034a49749ab2799465393e28d561264395c43a7aa894e45aad7659b5c2adae0b5359897615671afc559c6bb348bb38d1a911de959ca8b91b38d7610e755993eaf12643a6c22d3622d1757b1c35d1f4c4898d9c640cef45c8b5594123691956ac95e8b45d8ea524e8fa6246c8f29e0622ca714ea59591b23e2e50c8745d8e1319aaca9998481a37172629ca3e47a2ca75583ca2ca745c8f2ad3ecd)
(br 96
(k 8 15 0x2cc1754e4b946872345391e9f1769790324d664a48923d3e46898c0d2f5188ba7f3d4bca3234bf8db5c438f64791231ce31c6479d42ee9e874a883224ef3cca338d1b31c8f468952448931d3eaf1c67983ea2e40a5479245662448d51847a44872bd3f2715e8b9463081d44d1b4654585d53a446198aac8d9c62568b95f1b38cc74a843a7e8cc6d4f38d295649eab29aacd0223d1a29c8122d0323cc7518b320c8b28c8d20556c3)
(br 82
(k 8 16 0x559ae5792e951c655dc45925e8129697c9c4ad2f2e8ce3d92f20485aac40d3345e7a97c6daea5843a6ae320671a6b3712a9ea5e43a471b11643b229ca6aab9883ea2e9ba674b1c655a372f938409d4ab1354ce4e81b8c99a7b1b54546bb14e4b9c614e952568da3e8b1369f26a8fa5681237175d8c526c8f06728d3f23cc248a548ba6a815581ed172b45c9f57b34aea7e8d9ca938bb3148f6690b46d2b53cde47c8f2569baa6918671ee165191e8dcc491a574f45a2ec710647c47458ee59a0621499a4693a7e3390a66d85021ed4b40cb32068fa2c9b4789540ce54bc9ea4f178d862a963e92b2b4bc79a4e57a5eb37184792b4d16647a37176387722cc72cc458e6488c29511e359668fa7e815583ec7c8198e8f26d46c3)
(br 98
(br 68
(k 5 8 0x9f1c679a369390eaf029b5d038b8c21742d1d48145936ab)
(k 8 22 0xaf0b4cd19a989ae24e63a063fc5c50486a56d74aa628b0969cd3f22d034a91e3fb0d564d8bb26c8b4fc81a1a40d568da627990e2550d4d90d61a154e0e68322c871564fa4e439746710e9ba3d5e6906190e4fabc1cc5d25d8635c5d45aac98acc5355686b352a7104399a9553861a7b3111f273349b11e47e621754f55350cbabecc52d6b8618e6bf4bd2d9393666a547155861cc53d1869559984308d24d8da11e33936af1eca727c578ce4f9c626272abcb325ce22974d504b2309752a7d13e21d661c48f1255e116951c49b086a2ed726ccd4a98556751564f9365109692e9fb0c932ec855398e21a9f92eacb5c47d2d4fc8f25d863aa549b5585653f20a156621d0b25d3e26696aac9f93861a2e30916ab27d9a8108b21d3f49d172ed3e21c4392686a2e75205662fc45a1c9527d5e23c61a054e91))
(k 8 13 0xe240a349110d4e57e435862358ea3081544914a93619c8528c8f45c9526a86a2e47a4e9fa457e9f09b3688323d164f90231c9f2628bab28b2051a0ea4091e999850d23e9f97e47c5c46d3f34902c321a3aa6246a2d2aab09a8d4652e8774289b9570345c55a7c8f468932ac9f43435e365592e45a1a7b2348f28d2aa71359598e26d3e22e5599c958fa869ae35c7d45d1a3a9c48d90e358ea55a6e45a3c2c9864fa8d2aaf)))))))
(br 68
(br 98
(k 7 15 0x9327c0d29d31c8f2acb54393f2716a5db5c2ac379025aa1e4e055b6c842ac6f5d95e479824b9372f2d4876ba844b95e2fcbb2bce34f92f21cd749a442ed1790a5e6b9274bd5e2bc9f25412b275d9844aa2d22a5)
(br 99
(k 8 19 0x50576872acaf10ead21aa694f32c8f37a3e2ad16a514a7a95f171ea5288f93aeb242f55d917558ab1bd5e518a524c2eaaca345a842850e4f9265594628d162b49311a94a84ab7594f22d1757b040eb0123c75a854f438cb2148f4983aa1c9323ca14d897a3e559592fd2f93c054a2ac4a8932ac8b4094359c8f47d4b01285ea126eb26cab57ad4284752963e9695993ace8784f66e97aed27052d8c87534bf5d843aee7a97a7e4ba4f1f14351d5d9097e97aceb0936578b52be7b298d8a3a7e2ce5acf5475253f4e4a5b193d4e53f4a6871f13f8fa531b75854d764b8e69fc7c2a71f4fe7aab9362ee87294b52724e398a35dcdc93afe164a46d2bca515a5a94b1f918af043a55766095e9d15e5d902a112a4095e468eaad0a0aecbf2b64e91a7296a95c709)
(br 95
(k 8 16 0xeb3bc9122c7292a45abca70754591a438ee3187d47dd6ab0458ce959a495155d623c95488a36ba7c23c8b5793e759ae11653aad22ad26c4d95e095456821462f273aca71f50e0d2eb069458724a8de53a447d4f8c146a744894e4aa9e6b9367795e49ad428d178f94e1bd1729cee4346589328d6a9994e55b9517809c622e53a452a2ec7d38ca34f9dea511a2ed2321d4a48d1b14a439271f7293d47e2e2acad4590b2eca1c9d17267234f89d7193d12a8db8ddf09)
(br 101
(k 8 14 0x109244f50d742447bad0e4a48f4fa9c1f43961287235769d029dca8710e4ea7d8246a8c9b1ca4590293a12a11092850245d0f49e364847d4e9c6a50ae4594a28c8b4093e7192221250a1d3aad2421e5ea45d2b759361dcf54f47aa4f211e49b28d4a48c93246a324e8f2c29694f1b18c5da0293885b5cbb9093549d2d728bb95a047743822c2411612934aad40d65f47ce620484b952e10ee53f94625ca34f85ac252aab)
(br 90
(k 6 13 0xe651a8681a56870ee458514a90e51aac758d6205275195e425032bd2621c3953342c8f47cad40bd4af3ac77c2556c1)
(br 96
(k 8 18 0x9491eeb40c3ea6e478d61f5c675abcd725c35cf53ad4e4b95abb22a9b92e1d4e63acaf8d881a2a9ba36af1dd1e71a4c2b8e67191e14f48d4b38cf553bbc4a45d53b946143a8c9d1d63e8eb5191e71823dd6a738cbb4992a4b8955693a11e1cd3f3ad0ea70eb42d0ea3275ea12abb93a0413aa98d6eb244f55d94628c51a3dae57a7c45a2e1f49f45d0e1027d1dea717699a3e47c5c9994e51a7c3bd1f4cc9f9091e51a2dea23ce31f49085053325e429e926aca2e5d7aa2d5e0f590a9c4593f52d552448b8b93f1f75aac509c64dcef3ad1b23ce3578eb559461c6a32ac72956af3ea3429c932349d0875393a5da048b2169f1338fa4e71a16ab908a72bc4a9024593ebb13325d538fa86ab8b853b8cbb22c9ba5a948ad4a636ab27ddf09)
(k 6 12 0x2ac0f721459463ba4408b1dc812eaac1dd5640a9455a0685908ef294e52165e40d46a122e7791640a06ad)))))))
(br 80
(br 132
(br 102
(k 6 15 0xb58fa9e9b93e9c898936a4a8297a6f1b5d8fe49d29252a0a4e9571a461369baecad2d616c70bb29c9f48dea1a48124c8d4a93d5a91f4dd4b2126e559ae9c89b48d4f32d764f54e13c5da9e3f17)
(k 8 18 0x11b3ac9bcbc59a8c50cb38bcf44a428c858f95f3d5596b212424f4934a8e55d89e936bb5293e294932050f27d29275662949f5695671b2c5b63e87a62a0a4e47c47e4247d379e94697aee364f51b59d4351d31059d8d4327c7dd62ec5d9171f9188fa86a39669faae9bcf4a349c2db1f23c9b59d4755cb34fe7b21858872343aa52438af4fa549324693a95c6c713355a4643a5245885bac730cb3acea87a1656a1d29216ab63843956754a5662432746c4c52171a1d29778859d4ad3d4874a53e2ccef27d6a35c2c9d4949740e675174b2930931fd5d948ea9f4a85549d3ac849e9263aa550b4a56546b041964da86aeaa70f35cbb4e5559e89715a9eaee3e1769493b1f0af5dcf64212a9d29ca55989d09193e3ebb63891a4ec71478fa4657c85c62ed2929c90b8ddec3))
(br 60
(k 8 18 0x66a4e3dcd4f53bce527c4c4eb27527659ae4d93eb52b44f9367593a6b92aaf032d9a7aa4caf27d6ac711b1b4cd2b4c79a93a31c8b7a8af24d2a2756ac31ea3d5ae939d640445b8d861d63da9cc326d9a305964f8f51d6c35990a29ccb28cb33bcc327d215a87a9d666a9c5994ec327d5e2028ba5285bd48527cb5334af63a1a5d15a428c34e9ca24cc32756a16a42cc58e0a3154ad406fa9a89d0f4a3b296ac335dea0478bacb1dd263593e6ba2a61ad59a8110e9e89392e8b92287275664d95a4a93e35cf52452938cb30733d4e33ad6672a1c7a8b329c912bcf539a7d8223f1709ecc5d64d95eb5639d411693936cb5a90f5995e21617503498feb50fe8b45d8e24ca738d86a5)
(br 148
(br 122
(k 7 15 0x458934f54325d1b8b9335453e13f3345ca75795acd204b31766692a42a9a15e6b9468b4bc51a5eef2cc5195e954684ea7e95176ef3489d334a340b0c4592b1471f46d862bceb4ad1b4de2e85b1c348a8df64230cc71fcd729d02b5)
(br 152
(k 6 11 0xaf3046192b31d9a255831513e3e84398466b04afa78cd2bd4e61cd44f9863495e1a4c2454696086b0ba91a1a40a9c48d3326c6922d769f30c92b527a9785a9877d5b6d229d332d582c5)
(br 182
(k 7 15 0x810552747d4088b19c9731caf274d395304758936ba4e5d15e4e62e3349d25eaf998cd21c97204af2754e1b46925c27b954e89521d1b43d9a8161b14619d64e9215450da6a7213d619d666e550249ca33aca70b240a1acd2ccba3ea144e54757656a48cd21651b5d279bc546198a8aa66334eb19a75e56a21749d1f67260d94629ae608fa75)
(br 102
(k 8 19 0xf63395e6912681266256c325686a9d372568dc5d33b181ecc29ca42a8aed3f2b4c121e47a2e4da6e3dabc6098657a9e9e5753345e4f35214498658d63b94e9330c9f2b4d2545494f44940935544b19369a916a8d24812e95eb50c29e902124468a25927a95d74815446194e57c350b650dab2a1a1b4932e9494f50d348b52acc34cd174f52140b1485a468b91710e9ba169092140d3c4a9028bd8c97bae5715)
(k 8 14 0x6b9d6872ac7530c42a2a2ed022bcc12d4ba491d61869aa7abb31d273ad025918e5aa5e0afcaa54a4a5e99933b195eb52d29ca7ac5455860ea5ac844ba368717657a54b1a668dcbdae6545aa668b90d47d5dcac845aabb2f9385d95f9512f21f2b152d257a5e9cad4c1759a424e425196a24297946b505a93a309a48128f2a9512125657152158628cd722aeb49ce326c9f658951d490ab6a5aaedea9295cd4a4c549aa5e3a8db65575827d)))))
(br 156
(k 8 17 0x3d5173ac75a468ba3e7188fa46e326a7ad2d8630ce3275966b93135ca562a1d2715638c9a9ea9d43586728e56596d10657a6eafbd58e3d56a3a8752bd4a26cd71d4a562c843ad1f4394a469568b8bb18e9991e9329c63a6657b8cb195e9fc343490ab696a7aa75860af25c87276da48b0d274c4a5628ab23d376bcbc4c4f5a9890a9e59b0ccb718d732cf59b855a2c7a95a4294ac345d8e0c734c85315a8c33d53b3d09d2ad0d6198ea327e53a6e0eb53aac8f14ee34f9374d4528a734b8c8f22a7a94a9398a75aad162a245aec34a4c91c54af12652b8c3494a55b158e1165396aa09498bb15514d61acd)
(br 44
(k 8 18 0x1666397697a1aeb314628aad72bcc3095454ba30cd73951a62a4422ec730ceba58c33ae5e15ec590a94439764a915254c561871cbc4ec855e13a53aecc1759214bdae13a729055a4854a6912a528ea146a598630922248bb1529735394a515d434c75f69e95a5461cbe933118a2949ad458d5948da6e4f88b27d03485c663a1a40b14348a745d1a2482aa6ebb2b4c540c5692cd115594c530eda9a8eb31ce30c2c35293514e479c6a50c7b188fa7aca8d26ab298a8166cf46094a4a9762754d6199af5)
(br 81
(k 0 0 0x0)
(br 158
(k 7 14 0x2829532c812a98a5d0b5650b512a90b0ec642cc32bd2fa7860b5cc3b6875759a42d64262875d84c20ab5db5cc7314e324a9455d4b4ccbab42bcb0aafae3635dcd245c6147cc2c845a94e309254a484493042d0e41a521b1a9e1c9869ab28b793e9094f6353c99a2e539251acd)
(br 52
(br 102
(k 7 12 0x952d4f512a5848f94f799a96a868ad15a63a1abccd4bca54b5a49845e66a409349b93745d4b9a937a08afcd53f0e329d0e2ac8146ce3b18af9758d90cac5596aa78d74396353d6d8b95b37a4c5445cc718e5b62e4ad0e5d22ea50d743ae37d1e69ba830da497108da9f3351d5b95a6e1568b1fd1731c9f8fd269ac5)
(k 8 17 0xcb1568bb1cc130c61982eb3d4638fa1cb273d4eb27d8256885bac9b27cf55a8eb3d4815384e92e4595423535a4c54b53d5866b95e52455a2e539874b62a1c202a4902d7275760e245a3677aec4788fa4a75860c28b8616b887cad1717cef61922bb2758a1bd1721c9d3d4eb11ec3638cb31c9f24c3b9dec313ed71ae53bd56a20cef127b4b14d71d6a78ea4eb1cb49224eaec435676198e91b8d5e950e321e6aaa8c12ecb5988e3938c3a791b6b872cc49d505d6574bb2d471c9c99b5c71a66aed3ca793aeba4cbc15640a2ad75d9272949f24d6a236d73ad82256eb26cb52958e31c9d57852d7d54d498acaca6a6a4ec7c95ccd0d6194f0af5253a95293154d475718c131cb530ce3455eb21))
(k 7 15 0x10e7d314954848a92b6d1867198a8acc47597632cfa2ec9b93ec138d2a1c6c12ecaa5788f2bc9b30c9f5a98e4c58a5d0c732d2a1f53a4c56a18f311558a811ca4e95e97848c54e5908d730caf38d2a63a3429a6190a5e4a90e40a162ec81638fe7182e8a233a544a984c72058aa522a5a85598e6162845d7957d215d8fe57d4ec6c55654684a8f6611554a455652d4a531502cd)))))))))
(br 72
(br 132
(k 8 23 0x5d24c4f9ca690c34a93e598e4811d45f916779662fd762a71f3bca32ed8642cbb47ceaa51514091a52ab4174812691a16a5d936ca45cef26685c844fa54eac10f599a3e13728d4a4990e93956e545c758e69f2557e126bf5a8bf4b55a2fd669c95e4841a4ab28d2f909664aafd762428b2cc9f2044fa548d6085190e45a5e5592a8ba7259afcad619de9d11f4c5de5255926296bbc95608ef5f93e082a492a7513429cabaa92a2e2f52557e286a4a55869d9087aa7596e3)
(br 156
(k 8 15 0xab086c04a75f92655bacaf13eac91690956bb10186ade71b0c2aa9a94abf9394e594a4967152424d8f24847934cd459a42a561845afdea9d059466ca3c9ea9a9353d4cb3491a52ab41279b91e3d53abf29f4b4be9224ebf52c52cbe6aac8bf30d312568fa8ea1c9d594bcbb8687a94b79275151d642b509b29c8b5595147852c8499977179b8c3485c6614a894735294e386b34be94dac8a766857afc874bd4913e4dc8f38d0d45b35215284121acd484eac5)
(br 140
(br 102
(k 6 10 0x1b4e328d0d0da4fe148b946f50bb308a21c69f2acea952b4a88eaa508f46c499d54e254594354ac5)
(k 8 19 0xa35642566624c8f38cc213e7553a2e24e8ba3c4aaace380afc8b0eb2ed2727d0145d7e38eb2cb12651976719175352f12aab38e02c30559ae022ad260ab2690e8153840bd5c65d8539163ea8c46c3a29dca23d1b38e92bf0e53e94e8bcbcea174bb2045d9c64f9d44f987014ab04938309568d94eeb51d27728aa27cef1851729d4a4a82fc811e6668f94e40c9b51b945521a2c94640916a5255861334fd2b619cd6f17e45eb327658af1964098653916a5255762ea752558227ea4a3e46ea2bf292a8b0477a56bb7aa74538a9a04ab46ca521586093599de45aac8f5f9964052a254f55d88f9ea40df4c12ec5fa3e439763cd952d4eab44ba362ece3ac861abc9b2ec7b27c27c9da694430d31bea044f9d4339595da952a24c9f1164f94e5d9a44f926752951b5f8c353c5d9c68d937274c65ec5))
(br 60
(k 8 24 0x216bf1a56a08aad5d640d16bf3a926658fe9f1269b10e3b91e4a83ba567a90e49cdd1b608799973146d593ad0d5fa9c97075174734f92a3ea8c08f4550b5f9d56a5390e49acc538fe869264a93eaf0754392ae30875392a939310b5254ea46e2a71d2582810e35993e57a344a92e519365791547ca38d94e255c6c326a30ce334829cacc569271b0d0246ab45193e4994e718a745d2738d7e4b84fa3eb338c2cc9f9987332d1b5aa2e32d4e71afcea38d86a5126479c61748f17e75434952354e1dc9b1ec8f11e9f254815a9861c6c329d5a52b3424c9b378cb5384f90eeb32c9326cf55a95a578fa0a5a4a46a68819aa5b0117e56a2a43e6a2fe4e8dc7c8da4e81a2a3ecac4ab8d869d)
(br 44
(k 8 20 0x1863e8de3d946e31862aa3616aec7f23675a9c4d1ea718aa930652547f29ce647a7c2e8aa3908b8fac2975218a865396b24552a810ac927154d54e23d3e69059d94ca5252a72a6a1549aa54e54088a9cb2722a2a9cb5946935194388ce45a54e534861926692352b2ec9f579651a4a3234817aa74454f5d692a5dab2194e53d5352553a22a7aeb4951d6989cb59408779cb59348811ea8beb55946ab41c6939bca745d2d5f9962fd2f4ace36184994e8bafcb322ec338c868aabb3088b94ebf06f29d7f59242a09c648692c34ea9453aca4aa62329318a95a27cc313738e2a4aa9cada494acd159579ae869272bce34f897aec9d045c34735d88b4e9c759528458de3ea429f166c335d0210d22c7bacabc579c69f29c97a5aa534845937434e3a4a948694a42a9d9ac5)
(br 52
(br 102
(k 6 12 0x4d294a6a3ec54544f8c6ab72b2673753a1a294951d63e27c9522c815d89595af529575435c632c47a9c9f12ab52b62a22d0d2d48f91e86a2a71a7c86a9d8b49)
(k 8 15 0x2ecbf2927197e5249f4b57665c045f91627ccb5d9d4498a72ec5d95653d249a2548130967564af8a8cb3aad411ea72958632d6a1164f92b491366199c4f90e4aa3d7e1868f1bc9b2d47b5782fd2153c95a4b2d760de95194b5234a54351538a74394ef06687cbd6738c4b5de72d658621c4ea54e3658e513a3da54729df5938d7ead15a538555d9c623ce325caf1dc658eea788f4fa9cb53a85395b4b1565795a53afd2f38e0216a65a2ea7a4e4f9ea2ed2d218a88f8e32b6631512f72a2a71c06b206f2d57e5395a4793561d2430e93014eb046193ebe8ea71853b0c931c69f5f9332bd03456ce1374354f311313cd635a97647b0e962674f49e5e0f35fa7c2fd3e9b274cb30c6093a61a9c1cc8b4a97e43aec3685f93b5b4a9169b93e4d976af38eb222c9f292bb18645a5a40a754ac5))
(k 8 27 0x5dad49708f3a9763581fceaacafceb3d4b34d52f395011acfa32d1f3bcd72548b2ed6aab196818ea978ee3d55946d4323c8312121d2f7aab275aad821dd0d22c832ad7e37a9c9b1012ad82af10b2eca75f82feea908bf3ad2a750bb1fca7398b555975829f14e0ea8b206ac906a755b8c21c9565a2a4f81ad56269d4b522a71a547d60a0438d4f2ccba2895e0d65d434812ed6ac307d1cabf5595e1d4af35c7f4fa3449ceb5593e0ea870671fe4eab6586732ca190687166254ea71a7d7e57832936632cc9526a90a2a4a96a81618b314ec32bcf546a74538fe5d9c61664f92abf1767197ecb3a8bf4ea94598ee4a84ea55214085fa4271d344a95e909c67512a909c6814f9173cd4d2fc8b8674ad5e9552b141c6ab4a8ee45481a1ea72ece34f98614e71a7cf5468b54083a9c69f628bc98a71a545da7d4acd)))))))
(br 56
(k 5 11 0x1f52a7291a9ab0cf509ea5b194e90a188d2a512a9493a34ab452b144f7324c6d2b5)
(br 96
(br 70
(k 8 18 0x13780b0a9ea2a41204519d63ad56579f49aa2a5793f3112a9ab345253d0eb314a897a42c34f4819029ea62cd27aeb5590138d514f49ea43293355e176cd4f92427cab5d9152555571d6426a8a92ac322b33989154c59a391298a8937288738c4aacc72ab49f12a4f95a47abe6238ca3202af3e8af669e432ce5404bb116e36181f46b23ccba4c5559668bf23dd622a809ca7d23d5e22c8323c47bac32852cd35caf4f89342d7d4d4bb4555538c75569a425482ba8952067a0a3729026a47519693652555d534fa1265db94c2a557538eb2254c30bbaea8ee59886d22c956159b192b234a747190b242e327a99a62eb48cea2ed57092daa62e32049d1024ea433daa979565911c74922e6b97e5993e5dcf555206cb09)
(br 78
(k 8 17 0x24cf5115ac9eac327c2d4f53ad0e2cc956193e491869e8ab2cdea7593e564b2a6ac3292f52b2eb2ca043eab3691d63acfa21c4393e597a9d43d502391175d88baec9f4057e4795a5a9551f45947c8f06b5d94e5591e8b156ef31c5f91e9f0b2817a85fa2d172d44596a8724cab205d616a7d4f452502a71de16502498d681ab45691690a3d866905266a5a9a58613e752043913d5266a6975ca41d76d149205d67d27cea4a98a2058652551254a392a812924fe82757ac645a8e62cd7620cbb2d5561ccbb4f92128cc718e2eca331cb590853b8c972d5de87155a495525c732d642ab0b224a7cea12fbed254147c4fcf47d147a4a5a9093e9ed5422a423ead4d25553d5945f5717aa7a5da3e1d4bb1665acf6ca2cae3aad250309)
(br 85
(k 7 16 0x8b1449323ca34249591e85a52579469e9d61c9213be12750c5ac99a1165a92f4cc6b3e98d4f4d2f518a3e9ea9aa7a18492cd1c653976c313d1f4bb34bae925188bb34a71ca5ab0c59bae52166eb30cf53163220d5506553a7c3aaee12810bda3c66a7c97348753363219a75204614a612ad)
(br 79
(k 8 17 0x23c7f098a567524c7f3cad46908b3a8d2ad21662a2a31566810751a5d687996a712b45d3349c7f32c8b28dae2548128d9a0e64595a47ccd1532d271164396a8aa8deb3712b32c8b28dae22d17314a766898ab25f99aa745c8b1a44089ecc4ea498d2b575ca422c6917e4ac2c7f45dd64994642ca37ab1c4a96675abc5697e1d52a1af0b3f8b5254bf2b5264a5372cd4f0921222e53a1249948378629de2e45b34b33aca714e77c2502bb)
(br 64
(k 8 17 0xd7116f53ad0ea7186b5314cd05d1d5269b91e4c5594a81f6923fa1c5db0d46526d22553d3344a99b59568976287d4d5315648d9c6acb0c98ab2eb539643aa2a28cad2d41ae367191e59a9dea08f53bd5272d4aa4566216b655451515a4ab8eb2154b5524c6cc6d2669e4594fa574b545cd73ac9a96ac324e92187150a71fd8630e962beb7d767b352bae53145198649ad6621ca918f331568a33159b2908343d032ec93252c33ac12645aba4b91f3d45692f553843a3c93569a485a6666a6219a90ab2f51465995b55c68ef31cbb45c21cea3694632accad9e8755a8b32eca7292b5b28a5977654c65309075a0671a1c9730d4e5d9311f5274a87525566565311d49556871a8d4712693ab48da7e9ba2ea77a98b19)
(br 52
(k 5 9 0x9345a0677a9c9730c81a52779961ca35aaa8ab0d1e20c632ed2e40cb539526ad)
(br 97
(k 6 10 0x1467919449424518ef5796649c95a2aaf7197695039455011852a3cab415ee329c3d5c629cb52bc93491268195e5194f19236309de639c7094a8f25d)
(k 8 17 0x5dabc5f5ea8bd25593ac3a91ed70c2cd1768b8ea30ca453aa6a4a56638e323d5e759ae669e44591e5d9d66b879669197a9441771b57a5263a2e1d52945d4e59c24ac98a1d53163a6e478fa1f5c60521cc9ceb4c65222a5d98a3e9d659292479d41948f2c944391498092429e8d9f4921ca2e75ca55e075525c694ace123d42e98a669eb1b0bb8dc655938c8f1311f56d454e33349235d4b3ace32eca4778eb0953a1c29cba1245194872262a72bc5131c8f3c875a62794985392e490c2289e48f3148791e9ba4cfa077a4a9d2725c3908f9898e499e4ea2547524e12b522e5a895498cd2d44591e53a2e45d265912d7194e859765aa5249c25193a88b8ef5396a75394f2ad))))))))
(k 8 17 0x4a8833c996558ce51b0c1e5192558642936b30b328d86a7b1c658690d66728c9b61aec32c87308aa4e8c730eb227acb27a47a2ea7b1c51b0c958c84e916c3214c732cd22cc0fe4da74c78bb0cf2a51168b88b93b491cb596187ab0e32095639464eb0e52254e540c254876194a4dd1f5593e11e8fb0d038bb1cd21468b98e794646911696a7a9d6589ad0d1f2cc34a5a45cc576ad25e597524f9274beb232cc3989ea9e849d0ecb4cc23f16a4a56999664eb0c43e7a4fb5c184a36c6969fa4e99bd652528eb3d4a51274394acb35c1ac572551e4394623d26207594e94ac33cad42acb34396a14e8ca523da3ebb2ac8f4b4b306b26ca79790e4aa74274954b652b5618694a6622552f465ae18e610c443a754ac5)))))))))
(br 121
(br 95
(br 104
(k 8 16 0xa64da34c12546b21e44d319b91747a1abb26f0b29c8907d4c53f75898a66909d5391e5ea9d1753051a2ec43c97608a65da328d4e91221e759e48d2754e85ae40873a8f21d6729d7a9124348ca74a328f1b899313045d27e8d93a3051a8597d7211b5a8974f9e53928c3c91a42ae59a9309d23c4e92f1b7aa1a13b1f54dd646c7f28e2612e9c91a34d1b42a9c44d1b3ad31428ca1d7814e66a9d0be8da4c98a6b0b5c8931fc8f27c7566a64272899d6bb4a88cc4c51bd4eb4e89d28c9fbad12146f540c5763e9c92aeb26d32236bb28ca4a628da34c12659a2ed0b29c892647aa8d72ab0d328c34d0a8da1a9a8f299254ab5393310f1f11f44d7223e414cd133ca328d11f44d1746dea3293347d0a81a653a2546125a5a4999fa3e9d8599a13b1f4b602c3)
(br 92
(br 119
(k 7 15 0x4c51310e15d1b1dc8749887a26bb4f889aed4737d3c28caf718852452629f2b2068aa6a959ad1b4353a9915e398d3484f5429224b9461ec9b2ee3d94731564f54c90f40c972ec7b529564fa9c32a2a528bb2bdea43d1b52cbba7a27170571a5264c93eb510f44d174e9c6c3)
(k 8 18 0x499542249d4ca141cd394e92e54576a530c43d1b1ecbb498af5585da3e95a269d52987171174e94e4dc9b29d0f85898cdca717666a2b172665da2a35e1677499150c70b2ed0e1f4a71a675936994689aa633735c8594f0f0c65dc5d4a55899a751735d5743d870310e9b9ae55c7752d0b13261a2685a7e9721c85c0d372170f25689c5d3a40c2d47b9ba8cd716a9743c4e92e81a1f17498455464ed3c86a646f45d1240c48a426093a274ab244e71f45c42cf55a93b0f538a314653c3dc610e7d2d4908d2a721a7aa6a90cdc3053325cf59ac3c242f553d134ec5d769f))
(br 68
(k 7 13 0x2448f254ef12a7191e1c6479a47b48a9446c7127a724a8ee8193a990ee77a2e245171f54a12a7298b17558528eb0d3bc57a55324fc4c28c8f2b50b4c90e488a3124d3528954847b5a8ad264a325d3e55b5c3d91a4b982122a53049f21cde3e89f53a8227d03454954c96aeb)
(br 96
(k 8 19 0x1313ca268cc6c2566e73434a0b8d291a49d0cd1f52b4a90352d1347c9743d667785aa2b3513780a8285a2a62acd1713755ca798c0c8a98a89bbe36255312ccef948af52ceb18b1312b310951f546cd8684aa8caf15e9bacdc63d5133ad3a99166778cd4c52a4c4cd8a93a4c4cd35d131a49d49a342d46b8098a5d90b0e69319aa5a6289b1489aec98a9c89a34858d6958f64d94e999b8b516a931328b90e89b14a72ee1a22e62932cd2d4999324b946d729c8594e5dbae520d248a324cbd45dc4c9fbad294ea7c8b94e0ca899ea75a64872064c89294a329d234ee7287aa2f49464ad2748d44c4da268f9ea75a2e994f89947d1744cf53ad66ab)
(br 128
(k 8 15 0x2b4a735c4cca78689d4d48d2ec7b8ba94c313737a5640cab2ee2e6186f45cc329d1923ce352895d25351ae61a270d295195a89894e6194b49165196290d4543caaf354653a9f1c61a52d38d86558ea2e8a71766938d191e54a950972ecaf46e2e24ca55a91f61acc29c9d30c619aea32bd5d8687735d174de0646c86a36b3a5255cfc46d6a55b5d171af3759844d227aad4972ace327e8ba6e489ea9d1ae619c6a34f861294af214e31247aad52a99)
(br 60
(k 7 15 0x3acde538fa9f11a348cac30a72749344d3e61ad44993e3a96acd0d246ab43aa54619de4fa2e399265387329cea718b330c3ae3281a7c6942d3aa512a26e56a3647c0cb309735cea9f0cd554ea47a56164a4eb46e2a2ccef255311de3ba36479a47b12a479670b4987b42ceb4353727ca353859abca3718b5294818c3465137793e45227171ea75a2627d0398cd4899334e48598c353a99)
(br 76
(k 8 18 0x34d1329c53abc9d0973ad1b2ad9a24d0b4dce329d463ad3a2755557c34262639b95e28c972d4af29e1a2be3629515554af45c8bb0d3a2bca7559d70309b8eab510d5292ea3858af498c354d3923655cfd35435031133d67e972a69aa070f207174dd3a274a36291b43d3771acc528a316c9fa5a98a831b4347b564ab57810e6b2ac5e4979ec6ee29aa75ea21e8ba569d2ad0d38d864d96a46c8db8cc589bbc25c5a9d696a264b9d4d734e164dcb526e91434ab1862ac7b6ba8d13628872ae8690e8b92ec321655bd51327eeb4e8eb538a371a7c3f84fd2d2b903558cd26ca530c7d8db142b8cb0b1ea6b8fa93454e3518854b5d65385bcc31459b1510e33a2ae324d5529c855791319b1b4b48d9fc57a4d6a95)
(br 140
(k 7 11 0x3b91e719664a8e51c70d11e71d2453a92953a8ab23ce39ea94729de5992aad22e45d4a5a8ea294b586830eb275ccd47266a3cc51f7297d13e754aa7422e59b0c9327e9e9b895a55473950d98a2627daec5)
(k 8 16 0x38d8a2547d4ea7c72a4c5d29c718c36288fa42a73951730d3aa513e4a9ea2c92627cb330c24e1a3991e718a723ce39e9654a35d3722ea501f66653a2b3130cd74f8d72bd4a4962823ce39ea9498a355a25653a7cc35ad244e84ea555d8b84e98b31819314ddde42ce347e1a16a7194e751869baea9d90830d3a49ccd172d4c5728e5254539ae8ba7a30a944f92acd10d4f9ca4aa36b523e779ca958c324cef3963627e62c5a49a4539c61874f26a4ac4c29d3e4a966f51ea86cc53a454e34ccbb13130d3ed36688a93a899ae9f13ab3186955a89519a89a7c9315e4da92a096a53d94999865989d8b94ea55f452531868af4a9d58b39)))))))))
(br 135
(br 102
(k 8 16 0x266c332d372e41c647a7cd9619723644fb051b5d8c14dcb56593369894976608fec32d49926c9317271a7d5f350b94f84091e5c9c642d3b9b871a44a12e4fa9f2969e308911265dae56a38caf23c71a5d1b61acc29ea1aec5caa630e36b334ccb9e827d828daec6c98ab334c999bc5c9aa662e4a59886297669c5cb54cc999bc0c6c92e2630b4e48f1a6205829caecd9176b91765c8b1a97351948598a46e34f932d1)
(br 101
(k 7 17 0x9d4554eae8fa8ba554b4c53d38c2ece34a8f256a6c5995a71bd48b92e3641e4f54091a9d11a912528193ac11229ca524ea92c55384692e47a75421023992246a9ca1568975ab0c7a91e4da4c4dd316c8e6698735d9c60b33c912a74e96a30cb52cc2163bb64e3525229547841b65492b4bb2d52e25542a506c943614a5864f448a753e1ea95395c6af)
(br 105
(k 7 14 0xa77785ca9da28bcf45398262d9c4f68e3384dbbd031de81cf54e8bb0c24ca742d175c9a26098a3bc53d0d865da1c529868b853a2ec3304f229d0b22ebb43a7c5c8ef1dc9f45e7a3bca745ce51dc9f2ed0eaf1864c4a7234c530dde14e77b0da24dd3ea3)
(br 87
(k 7 17 0x11525c9f4f493098a6e4e4b926e346d0303050e4b8ae3fa4ee311e41b651653847eb250a7a59a74b0a52a79d9178d946c314e4f92610e2ea669f6cae412b3d28dde598e34cd3e5293b46ca361b142948f8b94e6189d1b260b0c44922a524d2a2cd1740d0ebb)
(br 93
(k 8 16 0x122225154a4c150ce34da627aa549ba6a949331172ed3d595c89d305ea5dd2998cf41ac875c8b921e4f4b2669e982ae92e439a25aa8c29f3d52d3e3f83652a8f12a359fc47d2e8e08d4793626d3e95938c793e77cf44fd2d5940d4e23c7f26ca746d3311e6094e4fd0e2e47d2e2751b20640a9c9ea6262a6c47a5b4326a48b8c275a31f4389f1a31f08e51d4b53bbd46c313e4b8aeb64c345c979e8a70e396a7c974a8c55250e51a944592e5a92a5190e8b9ea93)
(br 97
(br 81
(k 6 12 0x2327291a5298a3fa3c4f9ac3fa6c9713a47d1946d2d689674b53b47dca2c2509733146606a71274ea3e26d3d52d4e4f58aef)
(br 75
(k 6 14 0x4547f42c3fa36b314a7289393aa9cd5294e4954b51b5993ee311b689294b5ca9da2e1bd3b46d6681a9c50d3d858f69da371f)
(k 8 15 0x4b53345d271b2358fe9b04f9ca79142689ca872553a2d4a5628fe27c9b295b28f0b954d296c9272353a8586b54c9b42cfe24f0b1fd1eb3166529424d5294b5334f982e30954ee4e4381aecf6b27e98a869ec2d3b2b3274fc7c98aa29aa729689aade8ba729d9e89d13a4fb065226294a6a4aa7a9d8a93b4f63e3049ea96ad294fe4d51547d6a2d4b9284a562bbc9da729693b2cd4b9a931466068b852cd61434b3d936ef296b3a32d1296b3115314a54d6624c52d9ea330307a9e49ea726b12e97171224086940d42954e9334d51f26671cc52d23f3b2628f8d94cca5ca4a44ec9f6f2d6a3a163da772725299c5498a4e8c89594d2d17173036084c533728ce9e9a3670fea58ceb314f9ec5e36a7)))
(k 7 12 0x9f2a649a164b93eb3127779652550b4c4b95392610e3d49d4ba64b287ac2d654ca9c2e49b4c8914f4b93d54e9f45d66c10b93d49b4f89b49ad427d7221cd926c7a972719369f59b447289b13145d2253cb529d175c9369f22e4aa4c4e9468ba9566c5)))))))
(br 107
(br 97
(k 8 15 0x81a2693a7c8f47cd304ca544c92f0322d6a40d425296628d3f012363bd171569f4345c95a529232169921254b323d034b886c7c8f3bd46a74fc8688c916811a56a255325388d44c34a44995694a236868e64bb0439a65467f0b546d292ad325092216795a16d346d0e0d24191ea1564911fc994a91b898a522c5c8fa40c8e428b946da627d56991735ca324a84734c8546c734c94a911de47a06a151b145288ca3696a945393eb92c6ab2368192eb39e84bacd03438b311e8da944fd164baad2a26295a548f2565664e9f27e4f8be3f91e4bc0d462569523eb345e26d9)
(br 96
(br 73
(k 7 15 0x33496cf5592cc39a2b17267210999a673335139589f9f9334fd138b89f22ccd9086f2053f12a51a7e0627c814b85759cdc29e6a26c774ad292252a2648162c34102a892256a62cd4851322f3d9a87d2629ea362a19a51a7d1345d8ab9)
(br 70
(k 5 11 0x4343e99a9512e66abca142cb32169ba32408698688ccf6524a4816c9129f1126cae515)
(k 8 18 0x22d0d254ef10e3bc953293720ce61ed41408ae4dc17e6ec521ca7c05338189899b530caaaa6b655061aa305740d46a116a50a5c40c574358a4bae428d27505de1bc87818a31e61a2067b5052aa712b4347b3799a4babc57abe8695d25c816c92725d4e3650da0acc5382569ea72853647c93d3d670b20225cd3858831bcd3629b22669f9cc8b8c5226b30325c5aa666cc9c4cd3f398914c4998192e9512b4c916a31424a9329ab34a0a2f1313353c866e26e93c2c8931481a4ea7365028a93f0695aa628a98b592b29528c9f973aea5b3d16a9aa2b212022058a8ab365226515040a2c6f265176692b4f4d68990e10e41a6546c526a99a422aa2e8aa2443946d90eb40899cf5214191211cc51a5164c90ea75c8b520295464b916a3f95e265464aa26c50aa8ba2490a9e1a9f)))
(br 98
(k 8 20 0x9f5250a3f9223a9294c9428da9c40d164f91eb8972508c2a490248a9477a2e28516a4aac13294a726b4f956b504c936d94585c95686ce4812b33f45496a82b3cad0b698a7434b52ae368704f9a53222c4fd16ab6c94a2654248a544592a8d89ca4440a843592b40a653e11e45d3323c671ed028b4344ad1619c7f34d1e49a449946d4a13f3984cd3f45d272991e8147c9945a7d724cd2713f4cd168da4f170d34c5274fcac4cc3556cd0ab4ad1627e4e8dc4c2e449d1b228f6a0bbc1ed395c94f0d236a98a72b8f70311b4b5295aa553213236bbc3bd330d558458c24a95647b6454c8745a1a38ae477a064aa1a55a649129e7b5294f1275ca2c3d9164355699117412d53ea3172488d91948943491116b94fa36214d922445a2677946a1504954355613ed9244a13354aaf)
(br 92
(br 73
(k 8 18 0x45d331034fc9f1e516a790327e6627e8b1e4a18b84491e8d12e6527d5e4c9174cc994eca12ecf45b54f95a069b845cad0345cbeccc919a881a2c6f4cc95a7b178a88b2cc814c50a21532cd26e8184de568b2568ac0cefb29034dcf64cd3722a52a2d3ea308b47ca32b8d287059a06a74dd3f4cd17146a5bb9355553728ca54fc8445a6e8b8aea2c9a99a990a175aaa57a6f178fc4c48513af8a74f8d34863e47895a1a4c90acd21e9f0b)
(k 8 17 0x47d6f1275a93799881a4e2ead491195329f13eab236b30458ee77c846b21cd22e8b54cd17408ef45d0d2048716b2942d324688b1dc8724e42a66a340d4a1465792e48c7d0b454a54fa24908ef1661428f90a7923d164bcf485c854a0f23ebac731023494246a2c40c892e91a914f8ef4dc8142d3246c8ba6e85aaed34395e0ae8524546a712b4588b2062e5396627a43c548b88b2b4812459a43cd4a34f840d355388b5993e4cc9f2052f3d26e8744c4f89f45a8d4ad9))
(k 8 16 0x2524f99473142810a14865239a1aaf14a4f94257aac13f0142c93489b250823d175288da55175583c9cc8f2ad3ed9126a11365584a8f30b3653e27ca546c8f4ba655a2523da4d1b1534ca822ad2946e560a53b9261c52aab8b8ab2953ed9132a157b3413e8a956455269cb35228ca525689ba52cd2bc244ad66a7c40a951b1276692e4faadb2156cd09366ca51b25c752bca35094e4cacc29c974894229c9728d020f28124449464a7599de0ff591f4f5252cd0f243847cf29cc051542c6966a440e7294547d1a4ea3f88166a853e1eb2946427c953bc8b1a6929ca3291225563bc9f42c40a1a4b8a14ac9546d0d40e1647b3532b5)))))
(br 119
(br 97
(br 113
(k 7 13 0x4b52b15a5298a29c9b1565095a8b156539324d9fca59cc956097b4ad3b29e53d2cab4ec9c0ef534eeaea3a9e1424d93a5295b1329c8aa26ba9ca4ea6b210ee8ca564e2264ac9c485135094a7727e3ebb2b6459274af0e4ac8b41893a5689a84c126556af)
(br 93
(k 7 16 0xc54552923268c9d3b286142ac96a5c923394a63e9da065254b4551f2964dae72993c8447cd22750d564c552e7247d398c893a3e98b0652952aab7a2e81cf42acc52748f244d2346724d5315c9318c94747e4f1317761d6f8fa060cc5ca5a46a7294a864ea3)
(k 8 14 0x2bc9dc0d2b45c264d128d5647a1a55c4367e578e641a1c2bca355a569dc9d174ec7c6095751c43c7c579a71726a909ca4a943274eca455a522aca34c8b52bd220af2670ea3aaf2b10f1f12a9e9a657c5c50a565c8ad4cc9d3b1509caae4298a7a9d94b4f6564b52947d3d4ae2e27b3b8187351c2653b151213f85090f4b4ece7299396f4f47b28e98a7a8fcaca5c9d464ac4b1ed5ea70b5a592a52a2651843a748191eb523ed314e95a262547f4acab19ca72764ea34c84ccb52747d2b14a51d24be92b394892b47d0313b27256b1a3e4ad4b93a8c49c8f51c4d72c5)))
(br 104
(k 7 13 0xa312e1124b91651c9d0e4daac1ec9327d4611360a5ca355ae47a88f946a724251a4c499b2ab5c95ad327626d3eb514347d314d4c5ce4fa24256e82aca7a894e5497a88b2048d5c84ee429e9471f24251ae48f9729ca4f134f93625c9d45d1b28c55a364f93b1322e8993a9b242a7a628ba2651ae526bb)
(br 105
(k 7 15 0x4f45695d9ea1b234644fc7b919762ad4b8bcdc518f31f2ee55c841129aa93794caba27a50c8d1f27a51cad4e13255a5715256a746d372a71f27d6a27aa0cad1b4dc55c7c8fa6e9f6091f50576f51425393e57499147a59368fa7a43946a75c95e4ad3d2bd4162977310a5bb93e0b64d9164994b770995ca349f2eed62e4c11824cb64bbaea833b)
(br 93
(k 7 12 0x6b44ca30974dcab4c52a2bd179e87d53d178994f24546a522651ab4528a114244a945a94a914a8af2ad319e91b2d54129d462aca523e9ec5e26c50f5a095e08b4f5ea8698b418984f4977aa4f2125a8ca3e9ec4e2e3d53149d4e14ea0a2f2152c53a548ba4f1328d3ec1)
(k 8 21 0xa31a41ed5359a949f23445aad1714e8b93e55abc25c8b26d0e49c93a6c6626e21e8f273d91a38d173d4b940c7aa269710228c674ec9771a1d6644c8cbd4b9037d04990ea21e824ca2e4e49c9b117134b889d048d51b8d562e49112a1cc958d8a5c9d2b2454628d2ee324e4b8f5264b925d66ab53849dc657093915414ac7b235464b54189a7a26c8d4aa24948a3719d428e2a39a1a7f13648cf6a708b4494e970750ea34a1a8945851c55291b4fa44ca34caad5e3d51321d1747c7f26c22d0d40d414491722db22ad0d3fabca74fb048a9725383a9671f0feab27ca757ad49391b50453d5352cab25532a0c9d46146992ad6109f93a4443aa64f946b927b130fe48946a5598b545c8b1161124aa57134f62e5aaac4a8ae2e491438ce2e62e9329c45a2e53a955ec5)))))
(br 87
(br 147
(k 8 23 0x2b24a89d38e2690b2c819462447159b1423d425ab345a8528de9544d8a8a946908e52552128d034e9554048328d132d4236c51e5154acad3f45c45a7238ca750d6b4fd532d4ad8fa2695c8438c8f34a74254a571a264eacd03508728834ab8c8ac6c719765194f29608e546cb32361bd3f5049d95a544d5417191e8d967130a54edca8bd644ed2b5052a5994acd28db2c31365a84e8ea4ad8a5da550339490a2c90a2e4dca5421fc8b304bb488bb28d03254cb2d5120464d246b952b61a54a1c5db2ab048b0cbb11a6692251b64b5558c32ec1e567575426cb34a34865232c6cb0cbb2d53a9f1c65a9b223289aed3e53ae48d88d93691acce52ad130de91a55c622d131fd2b28c5b25c4a8fe509c64eaad865c84ed4f4ad2a98ab291936e340d9a99)
(br 159
(k 6 13 0x1632c75b1864f5436599a6ca034f1b248d8a4997275c4c4347f6099a5298a5747f758b551d176984ba1a4ea7cab658910ab4c89948a741dca54c49155a364ea569eb6445d3144ca54f54248b15871f)
(br 163
(k 7 12 0x262a9da55f11961d867599669cac659322e4b5668cd44d594655561c3413ac3454cd304d3b4abf211c690a5269aa6e51ea8f8c334ece182eb264f59e891186d9264c1ac9722e642156cb304c52e4992dec389861c4c8f48c5f32c9b2e59b1719655a8703)
(br 167
(k 7 13 0x1354352b3951310e338cb337376719aaca26b3895a76c35950e4ec8b1eceb2eccb4fe1cb39ca196cd60d59c3a7b772524ca1a9e8cd95c8d5f26a32d7557c9d2e4b39584cb0cbb868c132cbb72a9c435821229d6289d1cdb21b291ca55f4359a2ed722ecb93352611e4ea06cb2068da92c523650a6acd529322f6459d68da0d8717)
(br 139
(k 7 18 0x509825ccf45cd9c65972f523eaaa4696a82314d3b397363143ab9b2aea462bf5756e7a34cc527ac3364b9998c5364b3436822e67296d64698ad3d53d619732109ca6aa497286a52a9a7a770c32b4935da3d5b8f9394d53d5050d40d1b599360ad6ca1b593d59628493264b93d656cd0ab23d762ec894e52b5c93a2ed8658c9adbcb96c939505634b58b13)
(k 8 17 0xc156491464b9364a51825c98a7596612660b8d0d2e5530d971aad1b4383064286a56ab3b8b32ed1b3ac6094a932252e8b02e6facd28d3e33656ac8489977d908cd8693154dcb330b334d265593eb5089ab298b8ca991a8aacc976084f92a91cac9ca6a8dc359a69a6427c915647371a2672966364c527a9596672ab22848d2ec791fd592464289d5c86b0ea99a7773b811c5b2edc6314bb8693a47e1c4ea3675a0c5bd433149d509226caad0e4cd572ae8d95c4ca7472966acb645091e4eaed2ec31a6468cb34cc5528c134d322b4914652b26460b94b325699a928ca86acc3586a7))))))
(br 83
(br 139
(k 8 18 0x2753e52aec559324d90ea5b4c21d774f23e8691f6989ea42a5b4c9f5ca9e4c9662b72957d5959d331673d28eaec7c8fc84a08fe8fd3c95608b3435293059653c43c7c4e4b93063eab29576eb15b47d82948c14a56647c8fb049f2957612290a949f2ad2965bd4ad8eb95a864a44cdd767296cb14b4f56775cacb1a43432ed3e097b3cccb3d2d1b58d7350d1e51d2b2b35b12bb9b4cbb2327aa7b3350c5f66614b2169b36b9d8e3e14995a7aa0a5a7591b466064f52d28576acd2c4f519505394a52d285d64ddce9ec32324c8eb2e4c3b39194ac8f13e4c97361d3c8cd7e96273732e567554a3a034f13e529a24c97d6197343aca4327)
(br 155
(k 7 12 0x1733b4c451a429a9ca13f214d4a35dbd42ec48acd3e4694a4c82553ecb38ece27ca52646c98262976e509f609722ad8a4cc0c42d0e4f932d1ac8599a29f16668d3c47a9e32d694fcd4659c7674ae961a2bb32c13f412d5965cccc6091b29294b7972e3908a7a3e4aacd4727)
(br 143
(k 8 16 0x18761a724296a688b34653955996eb15665a2d231965998a2ce559cc4e98227636a3a5286a5c7f619494357695176172459e4872df27688d1254c51764a9324192ec334e1b5905a9a7735553e30c8713e5593261dbc46533619264c956b916f53d4961c6da22aeb7b4c5ca52eb46d33958bb48d291764baef1b59cf450d49555824a84ba2ac159a661ea5cb45331ea998b968a7d763ac4ac69236ee85aae55ae5a62ecb9528ad294ab09129556a3a53274cd9634c8daec86a744b90a5da1a4e9664fae4a4a1a5cab24eb448693aacad2b9a52c109d2b6fa9161c84b2a4686a16468b9395a64ac9d0995c93a34c978db446449d1cd0246c84609224c92ee50a123499c3881235a65652f0d6191610a489167298a5742d0d23526a3)
(k 8 17 0x4eb0c3cb44b5314c1224990876593221d821c685a86559cceb4a4970e6a19d694a1d8630d0362973672aa50d014651bb396753d5f27dca23c94a7c94a834f57e921668f57c619734f156304bb364b5949729f9a8b3314b557d4f0c521d726c9169f95d2c818e52255640d49346c2455195c94f0c312e9da648f8cb965259ede264ab2948b2ecb9176b371d64305191a28c98b4f598b9d3d4b2628f1fd190d9465392e4c5378ff2b61a8c2ee925c93e9494aa1947294c338e5721))))
(br 147
(k 8 17 0x50c629b2669372b16f80c4d3ec313f4a51525556618a54782953a60c04558f247c548094329182c50f260a568cb653ecb099358c33f9031fcc118227e7a91a9aa44a54e91f0118a608ab3fc5495b648cca53eb311e23c9d29686599962ff432974f04ed05393053580c4d3ebb1556096a3e9a25c8b92a69499a2d4cd9bb04d90813956ac52a642d3b9bb456625c9d0874e98a45d9c5f5155567e555a35913a47a56b99564ba8c608d93048b5591e52652cd0fe3453b2115713618304b93649166a27350ee7a91321464e52b24e9721732156440972cd44eaed15d89d23c61a323eca5371863eaac194ad9b939204a12549d3648955a6aaaa56d165c7ce3)
(br 163
(k 6 10 0xf547c9fc4c658feeb2e41fd398992954d378f93647aec99226a191b47a7e3ad3f8fb0c8f91f59c9b32dd6d3)
(br 155
(k 8 20 0x27a9aaa6aab4642a8b0ebb0c589eaca90b44b5b1adacd1a2f54c468a6236a7262c4d77571568594a1634f6928993ad1659eb3f0d15da1698a766594ad310d364e54c5762eda665ccc2b55689a9e4d8cd4060616b60d4b5055b66a273f26d034ba3626ca79425d48b3044e4c14d5212053352cee94d8ca5a7245d3c9b669337a99323f6325c9e9a34b89a7d7627c4fd2c47d5b5249b4a52e7aa9f3f13e26eda7accc6c8f256c0d9613652a6a314a1344ad2642656a2655a52d648f977634fb35a717)
(br 159
(k 8 16 0xee8590e44d6310e8998a6caacfe344c12e49d7593b44cab4bacc55a26758a31fceb3b8a1aa648a2695aac8343845a2655a747f4bb0c6098625d561dd8a5296ad308343956699332ad134bb2c7aa264d856dea86a74d944d1f6189b44d1f05ba5936b34f89f2e4a55044f63ec323f630b94b98a25d87135593d21a4da7c4bb0c3650127b1f4bc4c94bd54f6585598665c7c4e94a5a936b0972aba924991265ca5337591f3ac8f90ea5d8da717)
(br 167
(k 6 12 0x30c55d672747f75acc1dd13abaeccb04748d3d5d9068704ea2ab330dd627b9b2275f22b4b0c15259a9e90ea5ca49ea86b1c8c9ea526ccb5764d5394b60717)
(br 171
(k 8 17 0x30d4b63d5f1865c9ea30d1575cac3f90358ceb4facc5fd36bb56c30d2e27a9f5d9d7131135d8993d4ab2351354d663d513272a4a67593acbb61855a568c8ab42d2ec313390a329eab2464912249d4a4e37a9355c94921aa8ce533173b1cd45597271929314b9b990f3d668d139662bb0ab42d0e2ac4364c5b6193121d76b304aac65595acd3056612a4392e9d6183d57286a52cd2aa8c9673d5dbac2ecc59c8bb38c9930cc52cd559ea63134f9593ac4a4799e8c518a499767720d9a30c9d90a7da71f)
(br 139
(k 8 18 0x50c2ad0d66899ace86b35365c90659a564cd3d2a77f55567454bfacc8aa5299cadd6197332edea9f061bae5610d4ad9a759ea9f65862d3ecb5ddbc12eacb2cbb2cd1b6684bb2cb346dea32cbb75d7c27da65d97234cbb2e4998ee5dab6c3ac96627a2cccb394bb9cd7c9ea6a2acb930e9aa4ccd5b758c312e94aecb37a94343c7c22ce5274875d9968f8a1aedea0ab99af6b9c7dd6598a19d68fa36c332c47d86bb1b28f976b34ba3c4da965984a59abb1d6b9b0cb30eed38fd8c9ca82a189cd4d232c3434f8bb1776f11657c96a6b6f5da7e9623ebbb1819a9f5dcf53927a4cab29cc7dd713)
(k 7 14 0xb3224cb5bce33153318ad317675a56628bb2b66654d8630cbb698c32cceb186d3b39dc9d931a998619a7aa62bb2624eb2c732ac51a32c3998bb2ac50b0da630cbb224b91329d133291663baadd62b25ca7244aee26970c389e4b8fec32cd23224ab7589ea3244a5da70b522c8934676a1e1d7687))))))))))))))
(br 97
(br 119
(br 98
(br 72
(k 8 16 0x10d38c51d645993a43d3b2eca1479c7092269097e4a9243589e19c7b34d0e2462857d3bdc48749d46b912347d0f52ce34ad0e978b5898a4abca72d67a45c7b5f89cdf52a6917222e6b21d21a4a049596622cd343d2b4393b40cd3978d311681a7298a56b52ce2623f95525134bc8ba928fa5f6743d3b22e7a2cdc61064990e3f9169d4357e12f4ad1549cb24ad0f22e92b9394338e63890e458f69d2a245a730d51a644a8e32c921849212fe925188797e9d22ca338d32a5)
(br 80
(k 8 19 0x2428ba53091a576830775da3c52529484aa25e90aecda89a044bd139ca423da5298a5a1c65d4a612952925ca624861269847a1eb94a5022eca28521c4854916471a27095d90e3492144c8740a2c10390a4e98a2697ae44940a1a47ad42ca0633a1e252a4a05095387b4391e9d0e353c9540ece0592edb44ecbb09908a3916e31ed2b89abc338c244c954591e57a943b840ae48f4356a71a641b48b5c8b221cab4e48f849094c6520852cae4ab43532a3)
(br 87
(k 0 0 0x0)
(br 64
(k 6 11 0x27d5955b4c8b2cc4f50f9887f22c67acad45393e43a747d29444d2f21d325284cb5c6724c81a2aa8a7c4f9270f5a88f0ba33a2e94a7c47a9ca524d76b9)
(br 76
(k 8 23 0x95a92b50339150e3e82065d5ad251321cfe3dae42d4e630a263d8fe8f11e419ae3ea928997eab4a49ea5e899665fa524bcb321cbf4a692851854f48aa49565fa5230a2c22c458f4a75c83e90ab949ca7188652148ba4845216523094955a8c2d9661fc611c5169d87f1cca321c714f93d22c91a5655a4e45afd2f44c874185118529082a48a2348c24533a741ed4616c8744c8327cbf16317c7f35d134bc87425275ca52a32cd0a03fa4eb91ea8d165249230903123546728bd6c48d2f45d0f9e9ac518fa498fe2950643cac5f92b49cbf1850e8b10f3b4e9641464192f53cad3a3b92f44c8b28d561fc77478a3156a6a932b94b944ad6a5591e45a525287729c4faad469512740d6a29c7748c42a7d464bd734e89f40d7f0d043c9c9391e43c3d3ae3)
(k 6 11 0x5d1a4539665aa4c8f06d175469096a8738c8b0875183943c87478ce4996634a143e8f64391e13e47a1a6b11e4fc4c338f647a1cd290a742ed211f5264591e0f5461f47f22c7b23d3aa5))))))
(br 93
(br 148
(k 7 13 0x2b8daa4d2c8fa9e93884d2e2e96c8452a2b2f25693a1ea3262849ea5452d4252a51d575254b2aea7a972b12a8aa6b2729e75a92a5c5d2d908a5274a89a698c5452a5a9891a9597898cbd1f49d2d4250f3d546a11215692f4c50f8aa6a51a7a275091ec9f2b29aa629ea128d2052ac1)
(br 81
(k 6 12 0x35cc7143272330f12fa1a3229cd731e564be062862631cd729e1f7110f84a3229ea5cad1349c95c3d734d2263b8a123d1944ca5234916b8a1638b9305154e5192349d2545ca2aa12964eab)
(br 74
(k 7 13 0x27429d3aa89028cdf535174a52329ca629a8a6c25314e498c64c240895a1e8ba5f094667a2053529d3a4e5318ab443092fa88ab45caf4c62a4e931468459c622d1e6111657c5447a74d24aca54bc1dd2f2e90a479849d84a8414e812363227612c1)
(br 158
(k 6 14 0x29447ad447a75354642442ad0a469364893a411134bd569da1e8b9b742454f52d446a9428a76ea47d194be92b90554bd1a8a8a724d1342a6a0a2b9205094653a56b444d4aa8aa127aa32c1)
(br 151
(k 8 20 0x19c50936c70de419a6a735cab8a8a1272afb4920cee0c647a858e18dae14aa138d4e2a7398adc450a2a4e93e0fa553951520c6d1ca8aa128d1c42aaca8aa12a114238a14ad2d4a53b939435274c559295194254e2a29694a912564191e3ba4e89a5a84a85ae212a163aacb1a9689a86a98568e284972429225a94a5093aabad9594e4b98ac5cab8e521ac5a12a99848ba76b611e4fc5ca735cc78f8e52d44e6aa5a9ca5d296a33b)
(k 8 14 0x14308f19dc64fa869dc9cbb9194268f2b12ba3a771f12d4d49ac55726883395543171722e4ab5367229d4735cc752e762d4a5245511aebb85aaae8ea5c24379a654556a5a9eb94e455c565614a579cb8d2d452a6a9d5e45793655c564e4ad3b545354554f81828572b0a9f4314b8fa9f3b8bc849c94aaaa6296835e12a110a23c9f4eae4c12be9a26b275bc71a3f53182508be56d1c4fa74a3b1d5628f274ad2d2d3354e51f8b96f212a7a728cd1c8baaea795f5b1aea3a9663c7e7629eaaa3eab94b95a8653e5ab9283091355092339466a313))))))
(br 113
(br 87
(k 7 17 0x30e55d0d534ec264a14a479ae8e6546de968a12453d9c9394a642505392ad298ac8c0ce5bada762449d2949955c9c20cab48d299093248cab9ecacada5645956214832aeae2ad2b22e4f130874e8ba529563ad5b2ac8b49d134ad32bf091456469392322ed62fcd13053d286570f)
(br 135
(k 7 16 0x49d2d4e529166508b3a6b43458a7c8d3622a9cd66d68728696a729aa52950b929ca127d4d394a5989319aa7226a4ab06534b08763d535dc9f55e972b04dae48f27c952b4a52455730529bd86755d2950e96264ad27ca555ca795cf421c9111695a653abf)
(br 99
(k 7 16 0x4bd352a9ea834a523254994549490e4ccac15c83ac88d3c91f4ae929ca12948814d44adea8a9a48d4254210e4bd2b89b9535454308d284a56954cab4a59435567613294d2c7b4ee5e4e64625f3b4a49995a9c235095689d424854c5322b542b314b918a127432a65354567224c9d29c999584ea1ca72649b56ae491a962655a1e49d44dcaa5)
(br 69
(k 6 11 0x571dc871b72fe8eab947a5caca3aef13143a584ca5275d9cce3b8991e539067bfb274ba3c8c5c899569424a94d2fc9915a3da1c43aac954e89d5292b20cbf2ad238a8e54e65327)
(br 63
(k 7 16 0x4c93e9c8ad919438f89f95a1ca51dc95a9c2cc9b2fc205824e90a4caadca17e89a465ca12ab4a499568eb41855a75299c8a5264ab95c9c97a9e4194e9595b20ca1aad2b93d8cbba529ca3e50cb92947747d4f19e561dca54a65e2aa4a90a52a44ad5352b4a64f4b1562aeb6a5a5757)
(k 8 17 0x12b52d0e4ca762548d1494e5654397e5391aad2e429d729925e9193229e7aa575a44394654d5154394e359663d91e4d87b20ca74e6569d8a59264acad2f47c872468fa1455a929aaae53c54558a12650e47c9dd69d1ca568a72b6462b44a577438eea7d2e5e12a94aaea12e4a7958a713283245152542554ee525243a264aab52b13a4caae4ec113bb3a9e2145390ee512a43ab448ce49da9e832fe4e08793ced438f93d2fe561739dc9e5e0a7294bf729294ed5a95c9d1f1294ee4e8fd9e9652d7b11f3b4aec61072747d2b2feae73))))))
(br 148
(br 96
(k 6 11 0xd72b4569ae87a56954d4e521e9586ba56652b6ca256992b5ca50887a56992b52aa724e868ad4ad3d4866a4aa74a1a1e2634b486564ae4715)
(br 80
(k 7 14 0x214952569923c97a4247b4c95a1eaf21e56e567aa8ca6a5a9a92f53d2726e720a34e6fb1523451d954d255359592b4ec9b878f54b5154d55a9d1156992a4e98e1f65e0de9c9a72b4bc7aab72351a1e93)
(k 8 18 0xd70f2518a335e5e5fa4c1ac6543c87a46796998e7595e5fa9cb8a1e9c9095254f9584099c9dc3c43cab5fa5ea598e519172b5292b27c91a5e9da57397a90f2a29ccae6a2b295a327914e95a1c93a1b2f28dca9d07a9e4875383cb945795645bd5354e92f4989aa757ead127569ae4fa1e9a92b2641b55a9590e6b8999cb4d0f49ceb26a429ea4ca8d4e2566ba72569324e4ad42b4c42a8c2665691b1c28d4a9ac3d2626b3916d5454d2ca429ca62545399acac526ca9aab47594693a7c4c5279ac3d3ab921e4183d184734994e29c8b24d5a42a544bd3e9ca46878bf4bcab959234fd2f52c45cab4d54fa1a5f394c5490a329caba18fa98cad271469f2570f35d7234ca324c9d25e995692b15)))
(br 138
(br 73
(k 6 16 0x56b444391e3ca848fa562049d247023c8fab90f22e51669936419d61065697e45a74b9a3947338ee3aeae5391e1f65e4c4eb5652f63a643c899285a62fd168795f17)
(br 83
(k 7 15 0xa33ac5648ba87494089ea5e91284d243d2b49d172f268c8c4c5575472aaa922aca737d4ca7428f4e21f3d4bcbf25650a1ea349c5fbac98a574b4c84db4c9ebae2eb91723ad2bd389aa7a9d34caf8b9494aee36114b4ac9b3ad32c714248ab256890a7b496086998f2f4f4bf255320d643b4ceb2fd72ab)
(k 8 19 0x55ad49c965a491a408ad34a744e8c7274b222e93d2c6393b214f4a3a48f2c1139524494e90227556568d2d114693902248b51ecaf3ad1e4597e5653d23caf34443ab47d2cc93a2ebf2a32f1ea35a566892b5fdf48b08719d273ea8d3a24e4893a569fcaf22c22d3abf28c95558b52b4ab0ad23d0e45a74b328d8e990ad2cc9b9398e6b89b2cc9f1f4908da4fa928790fc1b2a4f55511f3924549288c1c3c9127d1a9d256a1a3ea48812149b3fa8d0e182698fa4d891a068b4ad3a8710f4398e21c9b1dc6749cfea31164ad2748cfebf14b4ad3a5f95c22cee338674e4b527c9143aae48e4e47d2f4ac6892323247274e9ad322756109da193695a6b271354e9830f13aeb13a4db4e2e4bc6b21cbf24e9ca8d56b9292484478fb2f254d226b214bca346902a1)))
(br 158
(br 83
(k 7 16 0x15d526c690aae81cec87caceb2ac14b4cab7672ab512a2ab91a6a55c7b50d4b8f94b56caf8ba5648d2b50c91b4cc72929ac0c9aabe7627284a928bd2c989aea4a3ea1cec5ca129ca928bcae1f6f09ca8f5b2ae469aa3e56e5e8ba5687e6443d6584903aca6aa492b1099da9aa4c3c96c5d722b4954d5a361)
(k 8 21 0x12b1d695e6463906b99aeaba2eb3dbd4b2a2aab26a5a5753172a5ab247a8f0f0f59c8878184ca2e672b50a1a65797cc9c8d034ad1f2455143c5ad435268f3b0b92653b91a1e9aa3f6721e43e8e296acaf657ab72340d834d6ce9d99c4ad327595623d212bd679dd5c4ae1e2e5d6ad93b3ad2b57c5ede25e9ad9d5147d2b4ecc3acf0f21e9da6b572967595b5ad0947d4b4d6ce95a1f470d39692b8792b47e969cc5ea652c9d8f645a970f2124c95ea492b2b2ac4d532ad1329790a830832153268aaa5a9ea4ace58e9d0ad84a6a12b094d5225d4855ca936110f3aca4dbd72276993458e21eb1aaea69a2a4cad1715f3ba99034e45c9224090f1cd0322d325710fa39499da329799c4a91e568ce4890687a3287172409060e2b92cc8f1ec834cb1cb7a1e9cc5d3a93))
(br 73
(k 7 16 0x9d90b232425fcad1743c8691f2f08b2bd326893a18eb7aa6a8a8f2b28eeb50d2351a722df3f4c4b2a2f3913b3bac94d30e8745c7596a6998e57cee4216395b1d572a6ada1ad318eeb17363cee5e18e5b18763a7e9da2c9fa8e271f)
(br 83
(br 168
(k 6 10 0x485431569dab2a5a329cc8c518ab40d4d576425fa972b256c5a972f2125193b51d0da5923b392b51d5d52e42295653d539ac8c74ed4b55e5f1f)
(k 8 18 0x21a266aa8514663a8ef521ae50f552519418a4a3299729221cd5a52e5e146734be6a256a1c9c8552d2f4fa46396728682564e42a329797281a7c75a068793695a774f1723d5328cc8ca493648d4b5fac28cc343492a7aa12a114b6066a7aa4739a3a7434e3e519355353948c95a9ea5a469cd1d3a48d2f1a697c7cc1465561ad47464a3a324ea54a328e52a4640c84a3cbd8e304a186898a57a753d0d46523b09842d6adae6eb28d4b938c9bae2e28c1ef26499198b9793945d354be864e44a94a7ac8d3545d2fb392f52ca53d54227e4fa629aa72eb273230ad346fa50d0e3e52d4347e1f792d648d0943e3e4656743d3f4d5392729fa4e86a331f5ce9652d392331fac94b31ca5a0693d1e5e25687d253548d395343948519a1e50a5747518b92ad274d5174bd2b43d7f65))
(k 8 19 0xab43c55a6485132559664fae4428b92ad0d21e8f4c88f4e4f2b51322650e898f2394854d4b590946ad13e559665955a5aa0444d215593544d394848d5695e4ad4b45a1e9121a95294568b525e89ab4a34c8ad2652121d562ac87488ab689842667e9a8ad28cb99ca5e4bd2195852b1e962329ca56992e69a31c7a98eb94384ac8f472ae7721cc755d4454ceb4349fa595e428b9436722acaf0e6959573f2569d9576f20c3990aa3a1aeb183b795650916245953957556d2fc5a1a3456b4eecea990da3d2caca76a3a72a5acf0f439472ac9944d4b4beae15a5189e95dbd2f12b28d325ca32a4a1b4b11991a4286a1448d16a587b9da5655ce58e4ec652929ca6aad27655a96d114955539518b990a972b276a4a73199392b43497a6aeb13ed327295abe2e9d)))))))))
(br 113
(br 95
(k 8 16 0x9f49cab46c599564f866abc8529c9f34a54791354fa3449c9721dca8d94e558952ae6a869160ce53a5e63144872ad3e59a744a88b2cc97628952cd3a0cea392a43c3c8b19aeb25d3e53859a1c2350e8b2555a425390ee939454a25421e4e8facc8b27d569115a55a166283894aaf12795b6493a74a4a56aea5c4b95f35598ab2bc4e92eb322e1a214b322c95abd2a13b2f08aa76569ac3c4d61e8b048c3e568984566a48a570f4361675a5d3e99042a2b0f4e9d63ba8e2929aa764e5588743d474bc4c90e10e9d87a2697957354f893a2e42b9)
(br 135
(br 104
(k 8 23 0x1caaa99a9e97642a2a9a9a5094e50ead10ab912e3e8aa212ad19c7d43a74524669163ea1cd284a72a10a1439354bd2708abe9429aa1cd29517221c714e55a4e95e4d539508b42bc634a89f18d5a255425c8fc5391615e8729d2a4244c535a4a7284a1d425c974565095394229f2b2b32f2932748cba9caa1cc53543931173352cb2fc1a342850e21ccd10ead2850a274b9328b9285498a8ad729392e3494f5154a944939665693a3e9729c95e29c9731c9c8af5d692cd045b8a86a9aae9acf4aaa86aeaa65798e93cbe2aac8791746b15f6513d4e65f154289aa734b11e4f95f2f2cb59328b6d2497a66a7a475972895a4eaf29ca11f52a99)
(br 114
(k 7 13 0xa527cc71314d52d29783319195653210b2cd4a4795a29d834b949e4af147938a79989995a5a47d2b526529513246847b0509264852455a49d2b5392b57a1c598ad6384c902c755c83528fe21c8c955575eaaca6495a632953898a534b4f95e52c7b2be4f2f)
(br 154
(k 7 15 0xd287536d22753114aa8dc69252ccd9c94b33457cc43ccf652a112a4096618d3152963255274e54f21d3ad911a57966b492a4c5b24c56333692a694b4f4cd25652c113d21c6b598794c4a5638a52bd9a14ac71fca72bd2a2bc7d254f510b5392e57b353e99039a2a93a72a7a1d292658e538fe52c609b2875989ea1d292653eb932a5c9322e42bd3e99b18b1b1d471b25293a579769f98a4f2f)
(br 149
(k 8 14 0x13e9d1424cb1cc124eaeafa36672364c1a6a664ca5218c87266ea950c54ce86ab94f536622554d3644f92a5298a99246722e2b2a1c59542489834d18e4a94a62a6529a4b3419d434399614db399d3e252a6d9d2e54d492cabba92a9a645ca929cd34b1aa69898329638a6e0d234a54e133531764a98329176c2a724a8f5a4d34a7abcf45dd164a8c19264c90e955388492b5732d4f0ce65ddd3e49d4346c2b4ce8d9837748d8e55ea74b122a9a724a8abaa2aace52950d4952c5793a5ca96872ed3e524a4a96f51495754352ca52ed3f3109552d33632969caa329538a4a728726252a648aa72a8ca58f2f)
(k 8 17 0x1163da1c970a3c6cbb42ebab78aed64cd554b785caaa99aecf515919432aab5d1d159888da3e5dad7474c5159494f50e5a2d65951923347aed0e725d50b2bc50ef685d9e4e47c52cc5274e52915951e46a6a6294a4f5da588dad294d1d555ad43545274e4264d910d4785a325d547a597624e3657a735d9794b2ceaa8bb9ea9aa5c8d19212a5a9a8c942a7ce527272a5a2b2927aaccb4b5b0694a4e565275da972fa9b1c49d3621d29a58f6a1a36286c18594e52d0b46caf97866a8e52cc4a59762e6e32f4e4a7c9c216ca4c52f2754a4aaaa8aa6498a7a9cd344bf0aa5aa2b29828aca58f49)))))
(br 83
(k 8 18 0x48d29394a5890a824c99b4f2bd4b8d88da72ab93e57cec47a369952d214a64653d2d17672ceca4aca5790729296992968da5723978949874ca924c529253431ca56d26964ae472f85b1c0c78f2aa4292b6768842a5e668914a94a94a724f19a294cd8d9769c98e1a132952ee31a8ec7a1d3b52ca4a6a3190d4a616a1cbdca0e65dcbc919fcee0cd75936a3a5eb1a364c616992169ca47295353b6384a90e66a3c72a3691a8699cbd6353d39599294e49196697d0e4260d4d2653b2ae562cd4f2524ca552f21c5998e90c8d5f27)
(br 79
(br 151
(k 7 14 0x19a489724ebac73364274b943aec2b4a55244563e96ced29a58bac2ee62930b3788aae52d41a2629646274e52e4854cb1c2c626493958c724c2b9da667591c831a23f93a6c9224caae3e132ab31e264ac286e2eb2ec45656991424caae46af)
(br 143
(br 101
(k 4 12 0xd7871e483b19d6af22d4b1d6a5d1c55a5d33)
(br 71
(k 5 8 0x48bac9d365470ee43aec2ba2c5093245884a849d5d94ac7)
(k 8 19 0x52cbb4ac174c6558e54ca5cb6a2a5be56c712a66a2690a929e8954855a42d354f472a6a3f9ac35a329a8fe3b95aa598acd255134c885364b919a9929272a6aad9481ac2b579d65705d265132f922428fe2ba5c2155e84972409323f92e77558af48d5342c972464b95aab2ec9ed64a59569abad0f5717624272d5caeb79230a121491579d6b793a56aad0e484a54f4cd2644c99b6f13255d5d2e1324721c4ca5cac9772363884aee979982536b24f0e95a5c95b1d57a5d0c5ddd64cceb2b8ee2e4a5132ab4b8d111a4eae4a15d8569325092b4b0875093297262a895752e729e959a1a7723638fc52a269d8915595758c4f21d47286a395751e46379ac2449d51ec6ab0e630e87b1a8f3b578aca7a8989da5a529751c284852749155a53575d92314b4b20c972ed8e53)))
(k 5 10 0x14b1426c9722e4534388f9d8b99493323132a494a5c8b92552f0b13bab92ba597713)))
(br 151
(k 8 18 0x10f671a3471dc9da43274a48aa524c858d0ea3cad433ac5b159546c6759663bced332ee3e1a33b0872b2ee2693e1c3b862b9499c344cb452b899d6ab06b4395649932232a7a1cd91b252ce527122ab0d639a4e99728ab868792853990a564ad67231329c8b9254a5285264389d44ca15d91e12ab33954725272a94b9147b497294ab254ce54d532a4ab44ece44e8ee529424daec2b4a19490e4ccae964ec7b2ec5994a23d5a5cc2c5dc4ee628539204b92ec4e4b936ab49ca74a514252dd42ee369cd257337821cf28f2344c485a4915436527aa723ca841ac8750ae4932323c9720c69590e8aae53b469029d10d25286ebe369b0951cca15690a5ca650616d133ac235825093a835789d2bcbb272ad2840da852731543ae4a50af4299a4e5415662a2bd2a4052b2b54a2ccaf11ea572a6646c7)
(br 143
(k 8 22 0xab92ea1a569aa7aaaab22e8f246a549d232a509525cb3226e54551a56b04214c590a6a2ec5dcd437a7b2b4a894a6a3e9a48d2961a59a844ad2a599ca86921434e52cc7725efa5653d8ca441bd2a215264786f16d3a4bb44728b6244e54ba64938ee2b90e6c98222d224c9a2ab09553eaeb7957455a259d1350dca869662ad0d32e6723123578994557257549434951ed4a10ea7a8e9713153d43abadf2313aa18992949dc197fa9a8f4b95849a129a93a990994aa26a52bdca254f54c5294d4994544e932b910a4eabd0642d534e53b44c22c7b23a9e5ae729de1c8f11647dcc6551345a765255347d2c2572a89a72830994195e47a974716553d39526964e48d1cd06870999ea6244d4721e72545394554b9d94355d4b94c8d5a1029d12e408bab92942e4854e4a55269a2e539424a59d935214812965222cc6a136576c7)
(k 8 17 0x61499b3a548c98acd0852551568aea4c5195d44a54d5d70a95728cd2561b231239c95ba3a6651e56a089ca9b85506a628e45aa78328eab534999ac4c2ec8b315294e686274c589c8491a2615a5094a4ca8266c6d595cc4c55a5c926509295293323141266369cc4e9e2ec5694a4cc6c265295697652c8d1e64c8b23ceb1331b2864591e8dc8d5e46d131b2608994ed295689546d234ed3959899274d952a3c52543a694744d634ca569ddbc52d835250e2e4d9a68ad214a12e4a5948b921c8f46d2b4cd3c20d238da7695abe4ec710e4ca1aa4a6294a9a9da5615a52a3e8f0b)))))))
(br 117
(br 95
(k 8 15 0x2ac4389527d570114a45a36869570b1571527e8a8cea385194b4946429632ab938338734550347a7c34a2a9522d0e9d0b52961a948b328d0d1313d5515aa54d322c2965249ca52361a6b8090d2ad033f88fa4e49e7e49c97454f59aa7c339164b93593acc49e0285a2b03103404ca1a56a529655550b0d4ea646692a1a45d4389527d5614642956952744d53a55a1a9f1274ea2b034ca9c156a7455014c8a727d2a23f4923f592ad0946455a33272128c8f28d24e3d51f42a0647e2a994eb44938d140d154a44c8ce8b3f893cac4b91993a7c4fc342892719d154cb4497a4f034e84e91f4e5154cb45034a4ab0ab4549948a7d4eb9)
(br 87
(k 8 21 0x91a9c6b2528a9332b246498c1234a52849ca76a193e9aa5669a658e4b8a3486362728710a9ca8d21868608f3594f52128652264a120d1525c914e89d55c7c394835389910e86a7650956489331f428a8a7a55c7d29ae8c7435534a4ab9ccfd0318223663cf54e47d262649112e5593259c0d3a264c1948a14a4998a93d4a657170992ad29304fe4b8992ac4c9671525d034e89d4a4c723d272f08ca3e9e95890a8eab4a50d0a18ba3e3e23c0ee9f50e3eab4a65ebb)
(br 139
(br 93
(k 7 14 0x1633967297a6a9ea46274ab296a79992f4f4539d9354eeb625309274e54bc7c3b8d3c84aba463da54cd539214f53b2845d3351f4f066a9c978f8a7294b94f4fe48cabd2c974f8a12949f1223ba5e5f2b)
(br 138
(k 6 9 0x15528297d3d5b0aca72a7a79592e53959cf427d399ea52cb0b3284b932d3e554b3264b9a789d97cac5396a284975f53a1fc8b27556272a1564996394b2aa55cf5354844ecbd731f)
(br 148
(k 6 10 0xb52ac9d1f44099aa714b8fab652c95a7a569795b4acb566a6447ca74fa8e9c84f94a4bd2c4e94b2f95ae42952e4f91e2564fa948da5a46982953d54e4ad2f23d3aa1)
(k 8 16 0x27c97196ad8953354b53c6466c342544aa829d4fcac9791e18e4bacc8732d5b0cb4fa5e50cad3a564b946453d674b51e65973bfa7c5feca4a94a9aab459d3f2853b56d724aa12acd54b3996a7ce45c967334ff2b53cf4236a7b3ab613b574fa7e11b56d399ea9e9e14e9ca7d97470e55392e5a866a9cac92f4d4fead12a4599a35ad4a524253a858e19a4a91aa7294b52861a56c8f4fc608fe4647f4888756906908f6a7559553d4a54e4b5155269e5354841fd3e4ba732f5c8aa906a725cb50ad6096a524a75094ac709122c7f4f92e2bac14fca12954eb913925d55478f63faae7a52d3d4d49aa1d212428cb9439485285029512f484c24bd2142b1c5a84ad5d214bce642a7c3ca424390a4aa3c55a5d3b1f))))
(br 151
(k 8 20 0x4192e52a75470bb3b93a4b93213b7d9dae48c897244873f93aab09751e5651e9290ca42656a2655a529562c71f5988f03cc7d47255154d53243ab4a5099454f533471214d141aac8aaccfe29691ace8f25d29264599727f27e16294a592e42a2a8307f294f24aacd3a2944c9724f897235428312b94aaa8a8978089ca938d69d4f5653b8fa16b30a18fa3d262329ca2a20c9f3189cd2d0f1f2028a850d2c6f2349d454d343cac8fa168acec958b55948d45549a18b53056652ca4d61a24e509509294d5731f272a491ec1a7694d3c20e5215aaba0e7643cad76c7059aab0145529a1a9f27)
(br 99
(br 159
(k 7 13 0x4c90ead2cca52ac35a7c264950834cb3521236a8cecab8f84ad2d21095295354cb3652284c1204954a4ab9ea9c10e833944190a9f8f89499c5327b5795899336369309921cc22ad0aaba8e28f4b9584ca154b91a36256aac7d4793a749d9325586b156c5a46ad3963e598992e49eaab5d5bd4b336870b)
(br 167
(k 7 14 0x50d2b19a9093a4aca52e4a1335214e4a21e48b394c12751b9dc7d2729a0ac7b1dcb314c8f8f8cd8da066311e49d4929542485724ad2160ca48fa06a384994b20c853f93f1f1295354e59c9d034552a8da561632154f1f46c934ad9a99)
(k 8 19 0x50a9e028ad0c21d1eb34ac948b5d5cb3aba94d2ce5526623956352c14e43d5ece90949a59736b9c8669735750e6a15643ab4aaad69f4e4d390ebb9e963083538834991535a7c234a52654e525214d53aad10953ce44c92aa8a525293aa1b942047720d4e8a8f643aee761a25d9cb4b33466a973929666acf3b2b266d0cb3cf64655c66a7aa6d0c3d90621c9da1a37830a722c8727499a18f73b95c7c9183f9768aa0d8b0ec41a9cb9a7aaaa4662e9757055a4293a529da9ee61d90e24cbb29d0620cd3359ec4a696436b25267a2b4819094c93a7a9499ac5c6e3eb7890a7aacb3f2342d1b1399099a9e8d1396471fa184cace4a4cd5955734ed24f52159ee6919895a529a5c7d6f2de6f252848f25c9824c92159ccd2668633a7e5747)))
(br 159
(k 8 15 0x21d4755c17255a8cee439967f2aea58b9a3996931a24092a2eb2356d0e4ca763348cb04a13461a20d214f4cd8d891214a30b4a8cec9929572344ad334a115a5ca14992942b522955581ea50a869f4cb34a3304e594a9c428992045721c9f254528874d4a34c98421d3528d327309f4c92a50906852ad4eaba8e9d11b9589da9a439569d284334a34c9af52d0e26aaaae69d9d947172ad55a9e3e5ac51aaa56a9eb09952e4ab60e62a7858a3a7272a9e5327)
(br 163
(k 7 13 0x19a55a367f11b4ad3290d3d2910ea79325ca5255a7c4fa9226a4b99a99565395244ca929ca7e1a4344ca9652d235551551a7d7248ca5ae72b27aac9cab5a42a59594853d294b9519969f5265227b67336371f)
(br 167
(k 6 11 0x1728da56991669c9ca51a4329256998a3336ce274cd4a499aba4e21a9f2cce50b4b79ca5449d86a373b12a9aa566691b51a649aa569094672ca54e4a48b32c992748d9ca4e9322cce594a9d2f1f)
(br 171
(k 6 11 0xb3a0659a528f10b526cea1a529f4ac8da52528b92ac4f53e9d404bb46da2272b327a5ca529f9a89f10e9a9169d46d297285cc8e571f)
(br 143
(k 8 19 0x23d6b4aca32647f09c906a4932b94c5354ccab3fd9c859168a915214ab4e88aa57875d89e2ac993fa1c2b2aa9069d2ee768589d2eed6a1ae6435154ae962755694c9c2b4bb27da2909ca2552708721523408d24a94b2b10e9f14b20d5195a46ac91550d273952b4d53e992cd3a4e5595244ed229989528ccd4ca731926a9cb461a13ad127c8113990a6a59a1a95a7b3b28c4f946995c9350d320ece59ced514cd3d50c2569a4caee9eaa32b8d9271a3670f68d9dc80a724cacc2642bb592323290a4485478ad4653da1a4e9f5589d8ee9193d526ef2b2029cacc90a56a59969f49c3069690b9652a711b599a252a1a7292a4e93227aa8a972b3965255849a524c93b6b50c2fa86a332d3e97)
(k 6 13 0x13b534a199650c050b1324a9569d90e37dfc5fd431fc6f80976addbd154ac4e5565c932a48aa94a9a919a599b019da9a173675ae168aa569f13f29)))))))))))
(br 129
(br 139
(br 140
(k 7 16 0x2829da7e9cb956517ec52b6133013457e578bfafc9f9989d2bd96404cb6b89d2bc81628bf6c825d1f4f44cd75dd4c304b332d3e5794e364c529d7eab16a568b52ca96a75225d891629b3610d14e9b244d7662ae45789d9768fa78af599aec7)
(br 137
(k 6 12 0x1365f89f5cac21729f51cad2ab392867a9d0b0d354199a6a97ad2296a3aad5331e73010d1aca725caec4792e13e4baacd74c94212280d65214089f35d72c51725998e6b97ed9)
(k 8 23 0x35ca7ada2cd6735cbf93d0446e9ead9af3b29a32d6754d5b2bcd713a55afe92167aca766bd254db0ccc17f735a56f59d2746cbb4ee9226d7b292aad2caaafc63aa6bddce9f2f29eb0ab6559732cccb2ad5ba58b35be5e274ab294d75fcd4b185fd545f65ea6d3c9dcd4a54e85fd555652caf2ccd763ce4ad9493655b6689d2e46c8d9314935ca2c15e912b50114ed92ccc59192e96aaa6bc6c629ae6ca365f95f7b24696d6ca4a02629b2cb2ec5e53f55523486de69d8e96a374b3165d996a5ce69e3356735c53d1e33aae8b0bf35cc54ddec5997eab3165798a2de9faa78b2cc364bf91b0b67314d799a7296b2cbb266aaa5a9fd6eb20d95371662901b3aaa31557556b259d3c4792ea495f5b13e47a364b55da7b5e773d)))
(br 135
(br 169
(k 5 10 0x1274ccc510ebb4ed8b59d6b25a1769dc6549536669a8995353b93b5caca9e998d96ba4ebf)
(br 92
(k 8 14 0xaba3cb34acc718a31d2759853a8e9e8c885a9c9731c63d8d4f49e56990b7a33474792e63862a173d4654e4f4c5598c725ca7155575495398e4bcbc5398e4bcf6573b1462ae3dadea7cf49ea8e7614e5a916628fe85cf532d70c2a9293a154e0ecd952c7b2ec3da962ed6752e7aa722a55d359ea6c3f8f653a4e96ace9e53c98a7296ace9fcf5ae8c853c5497a975135d672aeb1acf3d95a1c29d1524d324f493b646bc550ebf)
(br 99
(k 7 12 0x1ed332f1323dad72349d1952c3d83b9db166c8d95d83dd2c9ea333b5383ccc52d464666f651d1d2327a8cced374f14da489ea86728c8a5555b2365674c8a792a51cec164aeb187b25c939793e9953cac97a464989921e569392f1eca79d86ca2a9329e9eb32d62933d4667622a954f4a395a4ed7)
(k 8 17 0x26293aaea890ebf093af7595ad6398d3c53a4ecb15998a7297aca99d9c43899cc5274ca76b2aa34913ba49154cd514ccac62ac69daea988e5acacb19296938a3aae28d368593b21d571fcf66c9761466cc2c7b2ee4e8f1764da8e4c4a53145266291a5a9d9dad6a7a782654d4ecc5354b462a9b2725aa6cccb5a9ea6a6a9988793d253d5f8534633651f4702f2a7ad663a3a766296a6691a9d276585d9473149d334b53d2b251cedae53d635444394e93897a9d279dd242654f53a4e29e76d995dbc4e89d335154049dcf6b2b4a564ad27a49332ed478c82fd2d47c64815a4716289da3c40b14ab89398d3b0d24890287539669d6c847a54b32b29da566ca74ad525a22d6a3d254361))))
(br 107
(k 8 26 0x13326665a374728e999494ed6921d13564d9379476f28e9693551e360995367a9090f47859195fc9e8c51ad5156c934e62690a33575be7606f26d3ba3dbe668f2768589528d194f487a3a42484cb24357958abb149389a7c9e9b280a2a6289daa73d59e368583f19ccb99975958a7909262365296a4898e3897250a5a36aec31a9cd926496b14909973311665a7d2e46d33264fe4ec3f0fe632651e404d918a9c9b29525a9ccf44652d9da675918b2137856d7286cccc754ee74f09728602859763f9b2242c5304a13669a2177325d3223c9f9dc9c28c8734d59a391b9e898c351b5649954c8da56a513e4b8a59d90eb96c98725cd323d2628c8da7a409725096c4c91b89a7a4aa5c2849f89b4d8a564d32e73d8acfc26d2b46c8b21a8da658a438f2099a7c6d27808d385a2a27d1b12b5567e938a38daae47a65b245572bf)
(br 99
(k 8 16 0x2722660258d3156a772f2bc3f8cd4845328d3e5783bace8725c545b24c672a4aac2a3636c9429ca92a71153f8a36c8406cf635393a4b926991b25ca9221c7b558932754921da64bcee5f2b13ba3a3c9c9594e68e4ad394648f46c9c93255cbe0217252cbc8f6c88f1572f5dc4c266021595256d9e9a301b38a4aaca71269995855a924bcae76365018989956acc26d134acb33f9264545693e994ad4e4f67612e8729c1dd2d50a2a4d98d3b5d847c6cc3ced130ee5390121d2f2b26c539764567695c8c5daf773a3d3c25c9921d2b25653966ab8084cc054d27d2b6c866b44a5284b9365762cd4d2ed4727d2b8592b4667727)
(br 95
(br 147
(k 7 14 0x4bd0d54d4d15aaca64d113e66895559a2528aaa743fa570d46cab254a54cc04669a24c8ab80ab6a72564049f2b4cd4ad3268c2c3493e5294955d3925b0146d5521b2b4cb144e89d336664ad1b12a95aad8a438a0c0462a6aa792aadce486a7d2b4cb644ad5955616559b2b9)
(k 8 19 0x2ce512929ca3286a1cab15653a1a2755746d5522a9eaaf3195a72569534350e29d3e990a2a993e4c90e60d571cb6b5053554e62d91152ae564a9cad110b29c8acc5321b36729cc64f89f4ad0e55ae44e421d574cd226890b55d33314653a27243923555b26714cd132e1a4548acc573772469685cd3c55e62a6a5b7f4f93d3450daa915554d15756b2ad3d43672262a6b65cb5912b6c9772ae6625d8b130870a5a9c8755d6742e62a7a646ccad3d4e8d92569ca0299a64d18688753ea61b28704b93b4f8094953e5656a663613195c2c98a5715365335c901364c54ce262748d157ac9159895e9113ad1262ab8ad2454e991b2b9087abc4d572f))
(k 8 16 0x13b46c5da7a3d8a721d2e91d3cb31a63f98a5dc4cb2932a4ade8d9395761b2b13a3fa2a5d9674392e3b98a47aac659569d89d1fc8f1669cc8c972373b14995aae0221c8b4bca144d3b4ad762268d92e9da5e91628be99a90d6d2b2ca52d9c4aa728094aa12b64d90d85a365095a4fa564348f66a64ad8c1a36bb32d6b1423951bc1d6c4fa36379732bc394f2b53f464a12655b4e646871613450dac946909314e6ce668bb27e32142a321c9f484cd95d3499a72586028c821ccd9fc35612b56fad93e13e90c35575bd61334b995cec6684895a52b35964393946497c04adb3a420d99f8f68db352195aad4f27))))))
(br 101
(k 8 16 0x1470b1aad4f51943271569ea5c518cd8d92e1ca9593e66d353b0cd25cd284aad2993a9c2ae7e4f63e9388dd3d1f0a14aa4289c9e16d752c097349462e94a951464ba7d2225493a2a9d68afc49d1e274b0a8cc146ccd538b32549f4b8d15f866946a8a92aca7a9713e72a9cac94666c9cbf949394a429e3628d3d526532b5644a6b251b944f6528dacdaf0f13f45a4e8d80f245a92815296a56943614a51b87c5caf)
(br 139
(br 107
(br 95
(k 5 9 0x16b0123652b14ab2b49345449a4e529568d93eb908b629a63c8559a68b4ca1e3f966d9)
(br 137
(k 6 11 0x1275a9426098e69c046994a43982295724bd2759b6427c954ad6a22d565294222cb7a8eab435a6c518e9327a99828491b7a8693aacd3978fe15a8caad1ebb)
(br 144
(k 5 8 0x6098e11e3fa0cab5d9a73d13f9dab65d95369a671f)
(br 141
(k 7 13 0x101454d90bead9163d47aaad1e2926ccecb34ac6c96626cad2ceff532bb4387a7e2d4c5176aeaaaa0cec6ccb69f3d087b05275398a21e93a9cb9295b215a3ba5b3d4eda655d9c55a1e69a024f49ea1a4f656ab34c95c3d76244205770f142d3629b32f)
(k 8 17 0x10f5fd1f2ac9f4fd2f0f54543dc7eb2524a4aa71f53e5e4054f51ece176b3a6a8fdbd611772d9ecec4064e116c7314d34ed3f54e3e9488c9a71f54d39585291594555d58555c5af6539573f9e90f51c7fb38c5a52a747cbb97d0c6c8459366729a6c9828f2ac47956bb9e88085aaecab9ea3c9b4aa1a8f8b947c5ccf56712aab2ee86136a1c3c5a94273276a18d655b4ca9ac6a1aee5f3324e27a8f4fc2d4e65dcbd1f9992f4fd27a1d6c2769495329d4d5ecf6a1c3d1f2acd327e7a2870f34cabb388fa526c98a8ab4c3651954d2950c9121ec6bd9a6bb29294aa66c98a5dc3e5f2b)))))
(k 7 12 0x5dcbd3f0912e5571f0c5558c53061a2acad304912eca54ea7c62899244bb2853a3652b86abc52cab4bd3b8f8ad2bca1809b2c7256979366cac2868d95cafc5650946d3558d674bccda1853a76a6cf4a1a76b1cbc40b365627a80a53594252b46d7f0f))
(br 137
(br 107
(k 8 21 0x11b2e49fa7299c348db1c435a663a4e257572af1f133273fc2c4b89549d462fc429ca42c2ba2d2aab12e12b3954d1b4d5315553d8fa5e5facd3221d3508da161aab12eb35c9273944a93247b1c93a3e72a6b0b1172b25e8facd4ad90954f5565faae5988db94b312e4591ec724e63c354a4f8698b3254c730a64811e431d0d205327f5a92721ab52cd830111ea109f5c92f4fe1a4788facc8f28c9f13b6ca3e808854ca94a163a4c116a8932e51b47d1c5565a92b4a8955452d156998686b20d0d23c7f4f94a264b509986a7c4fa32a5488954f52b23234ad4a54084be570d5c8abab293aaa96ae64227a93c852b50b145be429ca628ca56998e5139b7c852bab88caae4e4ac6095ae52e450b1c959830d978c70ab244879aa5e9c8b931e76999dc9098f3d2b63ebb)
(k 7 13 0x689429d23d1b43468a1a434812ac7755d474fc7cb9306919395668e4ed1b9789f15a529724ccfc35cbe1642c98a729ea874b46c56aac9c9a33b8f84ccfc19d3647cbcaf47c836c92b4d5314e51b2729ac7e02c70d19f8d19784c9229d4f93f4be1abf))
(br 107
(br 135
(br 114
(k 6 12 0xa7286306669790e4be369dc04525432465e95c2c29d3b5197f1f10154ece4c6b29797f291322656613247a5495cbd4a5fb644aa769792f4a54e5f84ce568da5245a6546c5)
(k 8 18 0x2a6265722ec7b94a373d12945526215274558aa30fe4998a4b9b2bf27651ac2366a6264d98d9314ed3d9491b2165385729c8724d42b8c25693045a9824998a53a16994e48da7239b65150a529cc52d5326c95a60ca65695094a5e2e62a85a849b142a5498a12b44f50b49d39455724555160cec469425290b4d14b292554e15a52cf48b24c8710aa314697a857627a9ca52a1142b52960209de2e7a5c5354a65e47a94c1254876c90b0ca5290a85a4c2b9279792f9d93bc788525616a70794a91e4b8aea6b3b25f2b46d4e43b6532c712b25e4bd354b68693c2c29ed94b5199e8a749e168fa2b3b6391f27a5acec9aa4f0b287332172f08d9dc55724ac9eced012771f4cea62b4973056527699cd49ea5e4ad0b63a94808feb545652244a51354c97252b64609b25f9fc97a9e36b3))
(br 95
(k 4 9 0x24f0d424794a4b91325cc6c45a4e8db64d3)
(k 8 16 0x2574753c7a96f63c8b2ee5659ca4cc4aac34ad4ae4e4c4f54ac63aba8dd9e8e46c99266938d98dd9e9e9526a98a9e9da371f13e50cbb2826cc6c80a1256aad2972972202429b31b4cd1549d660c13d693010f54d692aaa8f31276a4c7c8ad0d8e12abb2a25d951555b28ab1caba92a7ca463ac669976b995848972609a7492c68dad34f51d550d3a4ac64cd061a1769daaaa0c35432b65b2f080a9f2f1434be0329728aecc46094798a772763a5a292c78f847936a8ad6a7a3e9514993976a7cbcd386d644a4b9244ee46d27a79352955a122ab24ec73048fa4ea7a5eb92ae50d4997a9f299591e524a7a56b93061b21096a528f6390990a6659a562151518a55a769728e95a52d34cd3e2ae9d8b9e66ba5da2aa8b1cb94a51b2b3554b65e2429ad5d65544a195648d75595551b5263e13297cccbb4ed5546d5d4a69f3d)))
(k 8 16 0x13d486573f10e4c50d4b49721a8acad4b53cbc8f0bb405a246d2972a1a10db1ace47a7ea5a9c5bd2f52cf24a59b572ae51a5d474f8a35fd2f5bc264a5538d9479469f394a5a5e90a6a9eab24cab49ac058f1f21a95a8e8d84891e94a7d214352b9f89d16f4ea1a94a7e5ebf13f4cd574bd29336164da4621ccd8d84bccd4c9474be764fd0e8f1355da7c59da29fa3652a9c9c8af27ca56c89b564ad8093d28c6b4be2a232a4a5f3b46c6b53b1c51a5ee5a18caa5a21d72b0a36a7053b352f21e52a992f2ec874e9469f14ee522c364831ae7ab38933665e21e1628c9da532f53b1e5651c4fa9c5767695a36858d6c70931ad8e4c8c7244e553a8c4ed0b63853ceda25dd6453a36cd8f84a5539a89d54e569f11b48b94132a75c88d9374729c73234874eb457f0f)))))))))
(br 107
(br 95
(k 6 10 0x24e8b21aa4a4259c6ceb09129656909722e61abb1416c8aea628da5a93a2c4b56fa1a26674c88926612c7)
(br 92
(k 7 12 0x11f11f23cd22de8dad4456be47a37334bc94c2503211d693a6644c874783bad4a74ae3e1dd2b97c344565e9392e2128da6693cbd1f539166c88b49acc5691a48a4e4391626509234c54b91222a89759b29f)
(br 76
(k 8 17 0x25e45b951f27c8993525d374a65eb304f082851cc39a5cb6ac675ab35d21b27236a1cc43a9ca5ac24939786122c17ebe1a4eb24e75a5a50c24b1a13319793e49d6f8f9ccaea4e42acc1cceb4c65e8f90a934a8bca8298aba574e584cbd2717c8b12eaba4f1f15a9f89b1c4b5ca8f8c747e1a958e552458ef29da8299c3425e132b9784c498c251f398c28db1c63a368523e47a2d2a4254925d1b4ce7ac516a2b53e27b2f117310a5215312d6ba9ac7c4da1298cdc9ba272726f1b638459a69f2aea1c7c505354c58e69cbe564d5414cd5146e1acd)
(k 8 17 0x31499aba694a4429168f91e65863cbd3d22c955a93e890c722d3349e921d48b0ba972153346d2a25c9b23c9f1b4851292ea368b909274cc8b4a497cad13728953d4e5214cb56897a26c722c97b94955ac2422dca21223d172110989889c25335ee5ee523e4253329e5e3d51e955d80ba56984d24493e45d043991f4bcce42a9c314e5978e58983ab14e59089ea4e4b53d979cc9344c9f4ac258e4a463c256623ea3b1d274cd964d521256a8aba99ca45992a4fa4262c259aa11164293e4dd2721b1f27d964f4f52252d1f49e93d4d63e97c848fa5f2b4357612f27e124bb4d6666a4424f2f54d2d18e6f4aa3618f2f2055720e6a46d6655cbb21d1b50d2f7291e4f935434cd2cc9f4be668f95d4a53323c9f15b1f458e52cc4c49f1a54d4a895ca90ac2acacd1294be5672b1612d9))))
(br 95
(k 8 19 0x334d1524a5264c12244c9a253c9c90ab28d9694a9596093a23ebb28c1858234a3e51a76924295a5288b13e45967494889d14a2764e8fa5f0109d6892a4591f44d535254363d1c51916428f51a4851f51f4ea7c3f93aad04342940cea8a90a38a7cce912aa809065693e4893f81a9d32434a3a373f11e45906b98d128d3386ab689c9c47932a18fb2f14e68c7d1226a3eb06524844eb44b30615693e5d966c7848ad2449f2ec45a06a75cbaca3a629aa56166eb9794e1172b1823b9732112295aaa6cc344c9b284ace4e26b279b8a72829aaa7274de06e32264ccf51a53a44d2a6695a9494613689aaad14ccad146951a29d6c912274cd254ad8494a49ccd21d133d4538fa9542522cb)
(br 99
(br 129
(k 7 12 0x2b55927c284ad9793e3449f6c88d95a3acbd333116a1019794656a64ae90ed998a9432d2b2cd0e4d94e4fa5f272b28d846b449f6caa24c53b49c19d51978be9ba4f2b2b44dd3693a7d32cd04fa9d5757e8693966eb)
(br 117
(k 7 15 0xcd37cfc849124ca6b1f1332f2124caae9683fa664e112a4b452912a4e92e5dc246692a998f97c0fc6755e7e265319784695ad1224a5285494a4a38e64b93b5d95b091314d626978e6668d348d4956a663e7710913294a1343979439f89993a6c299a64985094a42c8427ce6919269510a993363e28691926954844cb367e93a9c256027294a9492f4c95a4bd534fe12b3)
(k 8 16 0x14f2f2525696a459471f2cc9790e629ea5ac4c1ce7a8994658c72c4d494ee5e44c774392f59c242270922ca7508c551d1f4c5b2a52de8da268a99a21d13334fe21c6926d15334a74f85ac4cb78ad30495ae93e27d2f092125396a4ba02a515a95a0294b35159f85ac4ca53d46cb368e28c66931335a24ae125a94f3f1a25aa1266942539fc315312861253a7e4e0e71333424e669d656254a13353e56c2456a946694ab513e939015288d2859aa78fb2c344a12b531298ee4c47744cb38492b394ad5294699)))
(k 8 20 0x3fa768191e59d032ce5e90b04afa5ecd19a9092eb90b33f96727e0625644a123fabf6340ce623c4ea7d292252a13f2b9086930529284972459acb0b340c9f60a424a9325c99aeb2ec21244a9d6a51845946569123fd754b2cc7349c4353543a424ca9d825c8aba86d129d76244b9264436b28da525c932a76692e2d4c5424970e62f92e4f18aa30ad68a5262982509224cb347597252a1218b093acb99089aa3686a8446b44912e4996693b1a286a8f63978d1434b335a9da612b939a64bc2493b44698a52b4916692a8d92e1ccb325e4ea7658c52e4cb1164eb45c71f))))))))))

set_option maxHeartbeats 4000000 in
theorem result : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro c hr hb h110 h127 h112 h125 hneg h
  obtain ⟨F, hF, hc⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · have closed : ClosedState 0 238 (0x100000050004000000001000000000000000000, 0x100a1119140151510000000000000000000) := part1
    refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, true), (108, false), (92, false), (88, false), (84, false), (80, false), (76, false), (72, true), (90, false), (82, false)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · have h111 : c 111 = false := hc (111, false) (by decide)
      rw [h111] at hneg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [h110, h127, h112, h125, hneg]
    · exact hc q hq
  · have closed : ClosedState 0 238 (0x10040204010000000000000000000000000, 0x214b1118400000000000000000000000000) := part2
    refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, true), (100, true), (132, false), (137, false), (117, true)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · have h111 : c 111 = false := hc (111, false) (by decide)
      rw [h111] at hneg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [h110, h127, h112, h125, hneg]
    · exact hc q hq
  · have closed : ClosedState 0 238 (0x10040004000000000000000000000000000, 0x4b1118410000000000000000000000000) := (br 88 part3L part3R)
    refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, true), (100, false)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · have h111 : c 111 = false := hc (111, false) (by decide)
      rw [h111] at hneg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [h110, h127, h112, h125, hneg]
    · exact hc q hq

end OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1.result
