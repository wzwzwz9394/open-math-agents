import OMAReductions.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_16.R2.H3.R3.H2.R1.H2.R1.H2.R1.H3.R1.H3.R1.H1.lean
-- Credit: @wholien, @jmillertasirio, @bigdegenenergy, Michael Siebert

/-
Branching certificate for `Green14.W_3_16.R2.H3.R3.H2.R1.H2.R1.H2.R1.H3.R1.H4.R1.H1`: first agreement at index two (`c 110 = true`, `c 127 = false`, `c 112 = false`, `c 125 = false`, `c 126 = !(c 111)`), extending one of 2 partial colouring(s).

The 238-cell lane-parallel compacting checker (`step`, `advance`, `pool`, `compact`, `trail`, `rejectFast`) and its soundness proof are adapted from the merged `Green14.W_3_16` certificate in the Source link above (based on Michael Siebert's lane-parallel propagation and @wholien's compacting 7-level trail).
-/

namespace OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1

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
private theorem part1 : ClosedState 0 238 (0x10040c003000000000000000000000000, 0xe7210000000000000000000000000000) :=
  (br 89
(k 8 18 0x4d50d5250948488a67294b4aca5aa49635165284cac4b9364891f3b0d53a5299a92f4461a9bad2ab9352d50d09ea354dabb56422b49b2526a8ff2b4361e968755550d11a57a1ad584c4c732ac82a5a3a89b235d2415214ee7212ea3a349098e96a6d4394a1228455274b14156f1b10d1d256c4d314766a8489d2c47d4d90923d1355565227354751b032764e5294ad0f4ee6a268a22e28ea5282ab52ba196f1f)
(br 99
(k 7 14 0x42c8b10ea4ad4909d221c948c6439e4915aa6c85a3a7488720c8f5aa7c47d0e224831d48f38d6a83a750506b8fa0e8291141844c0d2949d1141536ab21e83a52908ee559168e8ea8d8911dc8f8f90918c9122c8f16dce23d0922606ad)
(br 129
(k 7 14 0x8f4851f1aa9b1a69793a469214bd1f4cdaa98a84af15432a664893aad21e8fac49ba5686a268fa3a3a51d236792249d4dad423c96cdc47b562622698a3d37356423552b8e8d54de3e5593986cd4559424f9164b92627c9722d5743d364cd314d52d47a3f0b)
(k 8 17 0x11d1d2a49cf29534ab1c65b8fe4d8a132d1f44d314ea5255cd49113a4b9566513a4b8891e5295254255b54751425696d474ad0e238c9b42d4215e5bc9c774495a1253946d148a488974b4912bcab46cea2769b93721e865bc7d0f46d0b26e0a2beba906a4a36a12dc752acaf6ac85550a132c9d1fc6aa53334b62650c50c4d2d8790f4b6164446593a88a5b1342c96a230f95855e8a9b8eb2923cb5142d512747a964b9570b0935252d47c3e429f023c91b3c7d563488d2d47d2255e514b544498c14915086aa0aa11944191e71aacb7112af45850c9d1d32d2b4445cd425799688c4d3910950a524ea92958cb0f4f846912af25c9aa5246daa4c5294860aa12d5491354a5095095e3fc7cef0d))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private theorem part2L : ClosedState 0 238 (0x440004100000000000000000000000000, 0xb1118000000000000000000000000000) :=
  (br 132
(br 109
(br 103
(k 5 11 0xe348d2549c9305594f338ba3749153572dc4f5451f53154b2c464539673d549274852298abd11)
(k 8 19 0x5797e64c5c28f452aca3a66a2a1f318990f4ee4a54cab8c8b759d4795a424ae464ae364cc9dc6491a7713292284afa2caca59862b2aaa7745998bf8dcf62e4652522257cc43bcbf28d573d17e88c6e4ebb236267179584fd4f8d90255c5e7a9285fa7ea7a8f1b93aa24fa6220499a3d272ad5177a9c4f53195a4e2864a91898a7e92c8d1e99865a569fc649ec3d4348c65a869dc9ea64645d996538a132d6e649661955f2b4c4224af95a8723a29212a54915e54a4e65cc5aaf71764c4cb5b94ea4a2e27f314f5174791343daa29244cad3d256ab9830f49d13a9927486370b12215eafa8eb3aeccb4fc57adcc32ce5624a9daed3f30cab2dc8789850aecb32de4685a364ad1b23d234c52524698a4a8dabd3f15e4da4ac314548a2250a628da46aca4a54ace1ee3))
(br 105
(k 8 18 0x43d2f48c8794e21ea72fd731f21ec709b2fc8748d726c98f1746c9718f13051ab2b795ac727e3e99a1e5fa2f0b043a048960843d0a448854089dcad2148d0b2169dc3d1aa711f85840aba857ba96a31774bd2195a768fa5d7211e8d92ba29cc87b0c859064794e24c972289ea151ab956887b0c872252a5785da5c9f2bc85ab463a56261eea32ca3da3646a5caf48ca70aca771f514e657ab44acfa44a7a27651c7d5e9571adc244b725eaba56a38b95b93f0b2629e9125bc4e3e47d5e15aa3a5f0b6393d21d614ac36457aee8a15ebb9ea17138b825d59246ee49a86c3aae4ed4e6393b31cafa3c7d6b23ea495e499472b23ebc91f9ea43170978f89358c955dcbddeab)
(br 119
(br 103
(k 6 14 0x51c815696f498b93754c978f91f4bd4793aec5c9334952617651ab69fd14c32ac24d7693ae4c78f8ab28e6288c4c31e3e9bab69994ee3)
(br 97
(k 7 18 0x13149d454aca9853a4ebb2bca355856926bb28d7212a5c95b3b44d8e3254b143655e68b1f0938b23aab49f2bc95214c92e4915d8a295e4c58f3b4ad4e31d273d063c7d2f9d856ab2a1922bb21627511929e8fe498393256b24ca32de8a2ec9328ea6234b70c94291a5da4d73330ab2dcbb31e3e31caf2ad3f52e564c525878a72de66e3)
(k 8 22 0x97a4d0f20d6329c5150251d3d6393d58e6f2b165a28acc5d1f4ae6e97ccc17673a288faed8e25656a4d731307b2be3e2be261423ae8454e3492a253d9592b51d6b2ae53a8b3b2be6647c548eb1911aaa95250cad11496cae318ea59112045763ea38ee88943a1286898e67520c3ad257927616f1f49d4720e5692d9488a3ea4cf495a269eabd762269e92f12e5bcae924192b44d5ebb4487544d43244ad23e978732be5689aed2613189aeea214320e76bb538a30a92eabc8fa562b92e15f1f9b94ebb12e5d95eb771aac8fa961512de8a9e94f1f4644fc852520c4fc9cb4a8a41a7aa8cbc16f65a2a4a9ecaca289d9eea65165e5cccd7631c92a8aa8a7abb032aee8a3acce26c9)))
(br 123
(k 8 21 0x48e3e4ed1f9091f4ed7198a922ab214c48faa74995aec5153191afd33093cc52b5d97f0b04fc7d235d8b957b8c5195e24d52cb1454c5474848795a4e2629ed3c92a6231d6f2a69231e7b2b0852a5724a9aabf858568a4a42989f4a94f48524298a928d5c9314f58e2e4c1234ada2cac4667e8fa62495214c6564c51f2b68b230851f573335983e90a5092657cacc594e14257d154b95a471f5d93b52c4f58ea5cad454cc4ab55964644f9771f15250921255459d8a1a3cac508a16c8875497657c8dc6b71522a57e47d515b8489431f23f2115e3ac648b90693cf4a2a7b2b5da6617254c653312f91cdd3d12f9ea3290cad6624e90a84a94dcd5658a9a5e5c98f3d85b2415e93a44b9234a91b3235993756d76ab897d253755cd9858a310b1f66e879aaa922596cf)
(br 113
(br 135
(k 6 11 0xa29171f152b9262b3444cb26291a36af047f1f6554cde4cc97b59332a263cc495516462a68dcf5334c5238889fa9699c7ca748c5698f25acb0c9ba562a4cb98a22d5)
(br 103
(k 6 12 0x4ccad28e9fcc52508b25d525182accb2b6af534cd5e5ac8b63c7c9ba669f875a6a2218e34aa4ad244afa3c6c5484fa62a954475087216aea38ce8da448dab55e22d8f231462b55d2a58f0b)
(k 8 19 0x2eccb2a4b355c51c6748d7624546ab176c311b3fa3e47d1320d5f14b4ad3b2ae3e91ccc23dca9ea7e9591241c6d4721d520a18d9fdb257d3f14b7295f224a92ad4b9592b1f1524aa7c835183fa84952b4875249b0fa4a95a618439867718c9f3d87d21cc395c7d76b70a910237a22ab30c95aae4ed132acc39fa662b576b78f91f51d3f26cc38da5c4f95243926256952a4cd2e49110e21cba3391ebb5584f9ab231569d9765145b21d2195c7d6e27ca2cacbb0ee2553323d2e911225da84aba7e5baa2ad6183a91e56976544836aadc932446930e36af09b8da16a713e9f9475165612a7b4ae764ac579365dd1c43936a795f372564dcfe464dd1f4fe262349f9f49b2be3651c4f8fa4a937374fe1644d1b25c4a9421169f2ed721cd3f27d2356c7d86c7)))
(k 8 17 0xc70c72990f20d333f91e8da849b98e8d87f9eaa45d98e54a5427c5f93f3763a2e9993d4853148e4e49d46ab1468d956c30835192b20d0f54b545d9465695315d57e6e8daa73d548fa90b244466e2de3e172c94bcb74c51159857a8c9b2a692ace366191f444a8a8aabcc64647caf15e4dd538fd1430e3f3d13f57cc4d98989f46c9728c9ba4692a9298a7aa926e91a366aa25964f45466ea78b330ca322cab54e7a908a35ad219f8a331cb72b49faaa9e93ea998c7c47e7e47e5e496664bd534cd4f4fe62296bb4fcc746d3147d2f28e6f4913d4dce691a66619075717690a4a989374c5464489bd25214c423e6e98ac654d4958d4d2de361b4b755cf552cb0919b828e6e97a929192b6616cf))))))
(br 152
(br 164
(br 168
(k 7 14 0x2b4bea8a2ac579caa9977122acaf1c8bb2bdaa56a4481a166da1e7b96e579aa72a842ecd336cad2ad228111a2292a244952b4baa347233491409e419af338d3352d0354d478f9b647d0f40e2a31e1628f554cca3dd55350e4a99)
(br 138
(k 7 22 0x52cb5aaeafcac176ef2ce575312b77b1cbf53cd332cbad0d334fc4993e5b98f3b2574715371cdc28c914fdc65db3c54b6c6595351d2b6d93b5056e67bdc51537122e36d93350d9e2bf45122e32e4c74ed870f2829b8cfa3aa69d9b6504db4ed5347d86a2c0c7198ea99564d45493242adcd52ad722ecb919ed52ace3488c732d870b)
(k 8 15 0x10313b7ba44ad25ea3a670f0af3dce54895b1f4951108d33ce5719022bd033966e30d8e791033ccf752d7d8fa4a88a646390b249522ad9a2aca12b4a948877a1e7990f4bd3785adc87a0685a5e7bb3c85aad7226b1f42c5cc3c8fa1f7d61861abf1f4bcf740cdb4ce8a6110328caf679865b94b0f2549aa97a8f752a7451e6579c687cd42ece55c6674d8f85bdd4d30a5ae6eabea9b1f4ce166d82bcc32e5c65ba8f0f0b987a9e77b3c678c32e467dd57d87ccc5accf51eea9aafaa5c7cd52072f888ef57cf74bd0b0db579a65a5ef7d10342e8e30e5ec4842d035c93475acdd64379)))
(br 92
(br 88
(k 8 20 0xa327c126b76997667ab43dd234cd359da228fa061864591e79c7c7744461c0d5a679e4819c68f9eeaf2768f91f48ccea1a22818f323cf2550f24f9a438e3e9d91688b54bf19a1151fd275b9ee559c71f23e8723c8311e77c4503518f72fc5b91e77a065fbcc8308f3bc7328dee69aed261024d1dc931fc0c9446911551966679e53e032515a4691a6818ce679e48f579f4b484956832578af3350307310aaa34ce340cb21eda4fa991692ec19444b22887ba5cbb12e479565dcec67a4703444aa5683bd03a7a4639b4c4991e4d92e59a4ef733cf28d)
(br 138
(k 7 19 0x1de53aad471de42926bb2cc47d2f71adcbf0bb7797e4bb0c3bd86a3b1d27186638e35ba8f130e34f986a396f0f0b78fcec71a8e38d33878af89b3c5b956d30d39d9765f99f0b147204bb2459e3bccf47ca7a7eaacbd3b54cbb24587030af97aa69da8e5f89daee1615e4da7f2f0d527dc73b51ca7acf0b5b99ef7)
(br 48
(k 7 15 0x3bc3eafc77a267193634d0f3d8e334d1343e5e1a671c7e16b708f2449326c8b5490f5d9794cc977b8912ee16cf1264b91f24c6923e49946679750a1771f25cfa24d22c323e61a1610a7ba7f1f5193f30d574b982244a32dc6554b54204a95b8a75f99e2049148d3d77aac1ec429523ea670b4bd6e214911f5863bd56244ab2a5ab3b09ebbcbf5598e0ba328faa925c9122d3f678cf0ba851f451a458703)
(br 158
(k 8 21 0x12342d334bd3f44c95a4e5152f2ed2b54d475ad2753716d0a964acbc902b8ad34b0bb2a56f52ee2206d34521651a5727af95f2acbcabf4d54d590bb71dae671f1632dcf334d4b8f91f99a8638cf395867bccbf50cc7938d331cb7898b733e1e2ed537bd5c77aae4ad35878ef43d0b3dd5399cec498a7798ab778ab34dc61dec3638bf3bcc75d8bb4cd3f67c4429685aa6a3aa4bb58c8b28f3f6785397e639165d99e4be2c4897e4b91a5699f33618699828d2a4ad55c0c699ee56888cfc8b2168796e71b4c5bb1cc0862f7428d331c920a742c9338cba5691a26b4c5f91a6abdd22135030f7a5a1639a4e2fcef81975829906913439498f64c93e174554883d9770f40cf7678995b82e89a9126556af)
(k 8 22 0x1669f21c3f9ee859c6b7266ab33c7192624c7f12ee349cf724f0b5b89342ce331d2725d86679e45b8f22ed0b3dd8231c7bb069a8d0f351d3e47c9761a16939ee67a06911595b85d61889a4e85adc93b0ccfa6a143d9ee38d0f3dd2733cf2428d2af1ee51d5327cf7b490b1e6939ee85a0759ba871c7d0b49cf7a6a640f38fa1ea1aed472ccaf31d3e5b8f349893678d37b90385879a4d0342cf733caf3c95a42ccf13685a42f7394af0c4534f26795e5d084493550a1a4311a64d9e434862c10f29303c977710c421a2a15114689a95ea718e9342cf74c8478f3499745596e6a897679ee858cd2dce5499f4ad0f338d0f3dd0b54982668bb304cd49a228d01ed82f340caf5392671a167ba647379)))))
(br 84
(br 88
(k 7 13 0x354ab23c7799e7babc4988a730b72fcab3399639895a3e5da1ee332d5e9f89b2bc4d95e697b9b471a167921e81a7e32d3f3bd1f1373b19f032bd1e27cf711eaf15f232ddc642cb73dc7b95f81398cf1cc9f4eccb123719deaf559f4658b748dee77a069393b40ccb89956334ab165268d)
(br 48
(k 6 14 0x2acc712663893a1e9fa6e859cc7d5b88d16e9724c8767c4c4dd6e31cdb38d56cd12638d9e639569b17121e26d50db33d762357e2068aafc97559aa91)
(k 8 19 0x11f0ef42ca5a6693c7ccb5ba066397e0cebb3cd9e878cf24dcb133dc3dd6e55b342b4f738d9e5b9322ecad6d8cf264b787abc4850f57b544dd5e658af32d3b8797e21e9ba7eaf28dde32e4e1c663c4d5721e7b9c663abc3dd4765926aba6c1c6a18f6af42cd2916793b3dc9da7e4ad5ee342d6e176ef20649a76db1224db3c5ed7641b8d0b106cb1c6999b69da16659429f55867997133dc47c8343dc633d377b9de6dabc899de8586db8a6c19f895da16916ac546d9ee6a9561c6b742cb32fd03126db32c3953f39b3e2625ea0b8cdb10a38cba4a98ecf087b8cc73dcef428ef4a932d512633d2a5093220cbb36aad5e25455dc6a292a63b3c3bd0a27cb32e942d51de7199eab4d857b3c1cd9e85a4c8d11a9f2642bd1336d3b284e33bcba4c8a1468daab08faaef736d7677b55233d)))
(br 172
(br 168
(k 7 15 0x1865f99e7b81cdf5a92fa67dd4ea46a44b6afa2690a1ee8fdf56da9a0426cc3568fa12ec31f49b4a922244ad31c8d66846ab495428ad43d5e3ce067931aba8c31b6cd568ad40ca744cc730d823e856b3c538bb29ce3679a66097e9f36c67a3454c9338cbac3489649daae34ce33dc6694ef38f8e355e1e09171c7d133dd0f5793754cf34294731d5342ce381a643dcc72bd3265a42d5)
(br 158
(k 7 12 0x11f2168fd1c1ef3bb7c3c54d038f8d5779ef3306196e4cbce3e47e268784caae075721e539ee2ad6b8fa1654cab38d0b81cfc3cd3b5ac818f956859ab6923e2651f5596e7b881a7f0b638c12bcf72167b9e6c23dd3f1ef1f32dab27)
(k 8 21 0x2bd2240cdb3cd2a4291336cf330ccd569e4d50e35798e7ba641a51960834b04cd19a5946857aa693a268f98e678c761a167518e69936134c74b91e690e41355a31d9a8d3c83349a790643349ac115a8d4082890230caf1ee799a48118659464eaad4297d2041911f3dd76728a7608cf3dd5e3bcf7156af269a40e55595e75348e48f9de679863a95e79165220c42bd22659a4579e52a49d0f54cc70a3aae06799a71f14b8fa4687a06e323e93bdc18e7581a767bc2d338d0f255a421e4591a4ab0c73c90f4655e750cd2bcf239569aa43cdb2bcf709b34a3503608484d2393046195e206af3a9e4d54a8579d5531eeb3aa6652a6a39827bdf4d54d53379)))
(br 76
(br 88
(k 7 18 0xf73cd5301de1ecd5393e3991f2cdee45897a9e4dbbc7327cf75196e3346930d2e21e6d0734fa1e819f445a067557b8cbf1c65b9de0ea87b8d035797f370b76695e85a3c0754ae3ee340d27578286493a93e49abca325dde5faac38d5ed5)
(k 8 19 0x2bc9731d2b55a66618ab23e6ab0d333fa4611ec32dcab4986a98ec32dc699224baad4eef0a71fd864da6e31d3b699670f14747d8e5997e9185458ecd2454e99855a8a639fd231454ac9b2acbf91a22a712b63a4d87030a3a6e879d48f57a229da06498ef53b6c879164d9b655a0643c8d29c24695cbd5e4694eab6689195a9fa26af13b2ad3f4ad5f1f1115395722c8729d5f0f25d8628a95af32344c88c3d8e12b5152f2ae3eaf1566d92f95a8f1326c69a6657c8d6ee316e5697e6a8ef2dd262fc93b04d3539c6f304fd335b97f373548f54de66d9c623ec338ca72ad532fda61155bb8c5590e519c70329cbf24cd563c2c24d196d982598669374538d6e42d2b5f89b638bf31ce36a88aa563364693a1e92b6c71add5ef7))
(br 180
(br 60
(k 7 14 0x5b9d545205511865b83991f155447557a544998624d115b9b657b046dae231e224451a38d2747c89a3ecf34cf73cc4548f5798269b6cd226ccd40ab42cc9f2dccb22e261969f25c71a9cef1deb76698633cf71cc71a8aa9d0c50dc6674d8ef27cf72dccb42d1e3346926cc31cc8f4987b96e67b8c51a3cfa13e539361f5264b96ee316e49a3d5eb1)
(k 8 22 0x81102850c511102ad1866a8db454754f8c35396322c974fc6393e6da8ed3395563953f34c89a4e4db1cf7569a41b51f3dd0207330935111b51a6189f3dcfa4a8a327c9534c520f754ccf3cce34450343cef4d89727e2661aec7b97e4fb4c8f97e39a1e479eee534ac48f99e7b9b610a6da9c4560687b3cf7354754a8659263d875255aa1f495479a41e8719ee693a96e2958abc6a8694f85da3f6322c974fd51394d336d565b8f7578699b636d5e7b9a55a12a3695abb25c8f97ed30e325cbf4dbdc4ecf75db54479ee4aabd62491367b8f75686acf502102bb29cf724e32c113e14892cd0c7349ee19669c4cc33dc408fa6a9a5620d281545822c59a59))
(br 140
(k 8 16 0x10347d5111515ea72edde6799617669c4d2b29a3c94e88997276d857b3cdb176c381a5449a062ec9331ccb40d5146902c119e889769d92631c9318631d5ecf819a697a3ead0bb4f94e2fd565b8f2519a62a23c946cf568bf24d1f60bcc55c6391ecb4d8cb36d9a32c4f55aa8b6cb73048557bdc55b8c819969da3e618cf19f274bc9f2dd1f30ce313eef5d8ab28cb72fd1f6985d9469b25dee38d132dc48dc65b91eef23e65bdcab668819ee7d485450393e8ea4fd44699de19aa9a7645aa27d1d5c6479e55eb119e799c65c63e7b8bf5352715ecf47cf715e61b8c5f9871a2ad3719e54c9361c0cdb23ee33de2a2068a13e5195a5995f5320657a768f91fa6966ab17647d86e331240989c0d167a186799b67b9d48d1ee206bb67a06a291)
(k 7 18 0xb729c32d0324cc3519274459a4451f24d033dd2e48d0b4bc9340d1f25cb721e7369ac48505549d9a3691e2dcba728d23aa8428cd342d034d8d338d8649cf736c47add9aad0228a2a3395864da546d96e3a84fa1e91b8c731d487a3d624289f4a8e327cd336c6da5ef72dd5aaf10b6d8a747c87a3f0b6196e4989346b048588fb8d0b6184dab59ec7))))))))
(br 92
(br 144
(br 172
(k 7 17 0x17442d567b96e38d866a9f471091ac65fa4eab33cc35d9068d1865986190a5d95648a9e56c7dc624e5d90a9f99a45c7de6236068591f8386a9e479a167b9f4851ee8dbc935251071a671a0679ddc79a4f5317f0b5588fa46e342cbf022c7cf75d97ef34f85fbcc99a3e7bbbd923cd2338c54c0d0b67888bcce334d071ec2ea7d0b5b84ba7cbb3351a89)
(br 88
(k 7 13 0x2bcb33cc7913e7991f4acf32692b554f323c832cce2cd1c641a763dce30c33b5d85dbbd9a20cf31ecbb276a32ada62fd1781871a2e7ba7cbb3255e7d3941fdde47dee4fa0e34d033c99e5dab425656ceda64188341d9a679768d)
(k 8 15 0x9da228d10a3c8d2c903953d22349193c90a1e59288d342bccf3c95a64a23610ba8399e4990a568f216e679742e8f733d0a3c95a3eb24d5d082eada4d4fa54e842e88a32d25611c8cd2aca92b561349843e95a53d9e1a4ad0d285619115b911277490bb34d85aa1eeaaac29a8ab348bb2bdaa7d1c83951d2230cc7575554d593152760a7718bb3949177ced5638cbf42d0714934bcd3e2349da4e395b99ea789f20cb73cd2753e223dcb728c9b3cd0b40c2931f2ddee4cd2f77a073b53d92892669aa4633d0334c83a0c42cd2525865bab49f3969e1267793e88bccb741d4f6694f4455db690b26ea5a86a3c7caf1e71140e4f79)))
(br 136
(br 164
(k 6 9 0xe333cbb1e6cd22440d0f7199e778cd33de74f36224879e48791267a6688fa06e38acec47d1799a7e9ea7627b1f45cf24f73359)
(br 154
(k 7 13 0x995545d9a6894f4b10719a646ac44699f3d454aa38d4f2fcc73cd9b810af43dc6679866399a2c313699e6b89e447d0f71a2e47cd389a4e0cd8fa974f44d277999ed90999e90211af36c8a1a4eaabccef44a2ac1)
(k 8 19 0x38c60d94879e6819de2c4f338d3222c13ee32dcc997a669bde42edc64fde66997156c7d4319eb38990f3ccefb688fa6e9791fa3b8c81b3cc9286ef27e4fd462b582f3a78719df8130259e24608c9c083c93e6c9828d2bc6a95e85327135d21eaba6e8da2f619d82bd4e2bd9e71977231a62ed5b87ccc7998b458ad55ad69d8d333cef2bc895dc7c8f96e6793e77c5eb33d03c982624d93250a624af1c4ab5d3134b207639d8cf38c67c6c71a971f45cb1cbe9e50c7792354d2f71d3c71cee2a58c5be468fab73fac85dbbd3b46e4f550b32248f87d15699a34856ca7a4487d224d358adcbb15953e3e2ee4ea718266afde622c972ed9e6381ca765e5131f14f3d1166991a24ac4124fa4690abb33dde2c69d8b15790a5653b2ad6f1f186c72769ba46ef33dc74d)))
(br 164
(br 172
(k 8 19 0xab5ed5b0b338c97679ee24cf734cab29cbf799863ccb35b9928bccc1e65d993652a581156d98fa073b06cd8d434fde6719ee81a96686768bcdc2463ea9917bcc3c43e66ab8177575fd6b2dec66f6a6e30ad5dbccd30e35d9e6a3a1f030d3aba7f0b322d0b02a6cee3f3d1b29e85d512a92458109f33cb730de6638c371a1669b64859929d9e656cf63f35116578f22bd57488ccccd4b55d5dd0869a16aaadd0322eab0673dcaf2eb3c1e4ba28aaac319e61aba856c83ce66a5c7cc73dd0b1338fac69d98f0341d17b2833cb7879ef3357c5ad653257199abe85ac71f4ed4745ca78de9ef8154e3f5719240d1b5d9ec943966669a769287ba2ea3ac664a6e9d9352548855bccad39552ba879ccd3f51d031472edc6819e669c7d174ee7b19)
(br 102
(k 6 12 0x24a8ca5e8d883455664fbdd371a7073bc1329320495aaeb728a34a5f358f8b78d85bd95a116ed992bcc8389d95f1f41dc65f82de3f45495e6ab)
(br 162
(br 154
(k 6 14 0x33ce330c0b7799df1f33ce34cf428b9928916354ca999e6498f5b8f8a9c7d074bd378d8d38bde4309c6548f2569024c922679931502a49746c7de68aa2ed9)
(br 100
(k 6 11 0x11f4cccf0b7978faf71335da362dde68199e8907bcbe3e45e6f79063c0cf325656bde3f65206256bb2ccad7bc543ccc32cd0b3d)
(br 64
(k 6 12 0x7b4bcf712f5b9562ecab33d1741cc74fb643bcd38ba1e43cef958d0d758154d718fcf4b4aa65a57d685374f4aa45db2126a9994c2892ee4f9aaa9c54559de81841adda765)
(k 8 19 0x244f31bc95a5e8792b33d2f47cde8bb0c596328aa3e9db541bcfa4895a46aac9793687a5631cf79da7c7998e3cd0f30cc7b5a64839ee7999e1c69b97eadbcccf1ee8396663a6f3b8f8c74fe3650c34cb32bcc79da6f1f4fc3548d3666e9fc6ebe41d0346cf733c4c96733a98e34ccae98f52d37b2aaabaad238ef31f9789ecbd4357c5956955d4f97aa6af96357d539ea7f1fb885f4ecf78ba4c1446110a6ae86ca0df1f5ad17bc8991a485155126cdf433ce33ccf24d91e42a7a209125682b5a6618d3365e6851947d1083dd2f43d464795e4f9f4ad288451ee8799e779e6559527d2b4721e5892caafa5f1f46d0f45d1a0fa59a0f2b555aa34acd9e4a90e4ab1854b4bd5f46c959664fc5d0fb88249947b9e67d117554c341e568782b986abc7d0f46de68523532b7))))
(br 167
(k 8 21 0x12f42d1720667a173d136d938c79a0685a2e9b8f730d033cc49b4e7a2a4e528caf34d121865d235b28f034ccfadac645ccd475ad3b1e6859a6b8a8f25b289f16e6193f256c8f716e67aaef3157799ca87a8ed32b4ab9ca699e68795756b8e7b1f24a9b8175223796e40b3cd530c699c681922e527c51bcd0f3267a2dd031e641b3c41922c345d0b43c9f6cacc3cd032ccad28e79b8e3e9b864c6d0b55e5e87a2f790f751e66b5a769b8f327db27d20e5ad5b4ed0b8fa5e8bcd44d6c64f899ade1ea38f742d93150f327db23ccd94d42ddc669c563e0852a47d26d6e6193ed913464a2e7bc55672b)
(k 8 15 0x22f334fc99a2e5b9931515731cb78f85b97f1f2ce568da1f3d22e5b91f2cd679e9b3250995e5158f9de8bcd45b986649e6819deaea1e7b96915681a0e8b96e3cd03d0993254496951c8fa167ba2e81a0e64c96ca23e8db8d1741cf340c4fbdd0f6c892a368f1ee77a2f671e687a2eb303dca956eb7023cca951cd52dcab326bb1f9e8c7354ab2dc2bd1b2de3e6394383a7ee321ed3256a384291ebb6496e69bde2b3b)))))
(br 176
(k 6 12 0x81c8d2715f515432bd3f91aae15647bce4f3d42c799a671aeb3508ba068f24e7bacc9da0655a8f672e9374d547328b742aab25)
(br 140
(br 172
(k 8 16 0x29f3323f3b49c678e34fd1740e3ea7cdc8393b40ccf71d0c9fbdc3dcef33e8e38cf733de61f5762655a1c6548f25d2b5ca6488519e7b8bb22de626e91aac8d33dc6618af9da456923e93a2e819225699e799ee79081538fe5d9eec126865134712ec8d20438cf748a77911cd9429c81c7c5492240992bb77a866982cdcaa198269a9cbb798b31225d9e71f50dc627c9120caf324bb2b4f36788faaef356cbb34def3d)
(br 146
(k 6 14 0x3649f264393248d276a78cf276a3a6f672069da3c6793e5d922b3c0937cc8f738e87652c41eeabadf4fb2dc42068399f4b1ee71d0c83ceecb69085326ba27cf73ced240d173dee33d)
(br 158
(k 7 16 0x7ba06e3206bf1655cf424ed4f45d8d58ca7d1cc9c08f35cd031ef4f1a68acece3c491740cf7b4ae36709379a2e24caf77867c8c9329eb8d1e06176ef3ccd39da3c6397e8191b6c4b3a2eb7b42b2e04799ca5b9928de249fa8e8dda68a29af352cf728f03939473ccf7a796953d4d6455345e771f0e527cc9206f32e83daa66abccbb3250a1eebb46acc49d6779a0671a7743)
(br 166
(k 8 14 0xc15c4e3244a7a269b879c7d579391f50cf33dca2aeccf44c2465697a6ee3b2883c7d4736248b8e764d24ea194549e3e49d37c68bb45d0744d4334c5bbdccf4deca1e683c7d4738e76610b346dee46a76719a641d8653c9330c9da6eb8adde647cf334cbf45d56237274fd9ed904fb6471956cd34c7ba4e898f7afa0e41a8c24ca31e9b23c91eaf09f719167791e649e73b0c3336d2993e84b8fe5db64839de669e51ab1)
(br 88
(k 6 14 0xaf2ec28d76276932ad17958a333cbf24de61c69da8cab2bcbb4f8b4e868e4c9927d07d9593e5ad235da8ecd079264716999e0f576ad07bcac8f29ef320db2669174ed473dc8f48d655d95a8d)
(br 108
(k 7 13 0xa32eab2a7ca27d2a4212d29bb028d2141ec9b234f35b89b679561e67d2ad3e81175397325a575e2b2abe87b9a671a56619f4cd1541efc5d4a3485c09a419e511a43cccf288d29f3e90a16e3cc7c8f4692389)
(k 8 18 0xb727c4292240aec71a06779ef2b58c33cb727cd5c0d1c2b5ee9db24429aa1e4b3469222571f49d171e7810f71ff22492b45694e28b94c10e33dc9a914c9a93946a9324d08b3e95a2b50a549cb81348b7354cf409632b4712ec468e2c10c4911c85d93e4c95a8a9ee6792431072910f7d394653a2b8164d94a5a86af903a3a766487b8f724982990bb28932ad132469761a6459f4ad2149238952b3982212047b976a388d60b32408e43e9523c902e50ad194921250a40b26cba1256b1a8e4899216ef719e33c3ebdd939110a838fa3c87d2dd177b99f8904369b28c331cb741c49bcc42b8c8db3c3cc7db2bdf4261)))))))
(k 8 18 0x2469fc1d032669d9e7131e67b8c327cf72dc7b96ef39984f9e65baad5b9fa8e3ce771f11f799ee83c9c46ace81a2f37053bcd033de3e40e6e93d541024391aab214b78f9ee67842c7de631d471871f38d3b818b72ccaf50c679865796e9dc7d334de1e47d33898cf4dc61a6f0f2dc9f3de2e19e61c0c4f95651a7e6796e3c90af32bcf793cf49b9134cc838590f69834ef31f55493cf5137982aeab1ed3e639865bc7dc73505d4f92e6988142c910673dd52408673dc932cc831fd3e538bb579759e206a3b3cd314e69bcd562baf343c9f2a56e13e5d245862ac7140eaa136539661eea920ca72eb3c45126519222e916c32ceaeadd0b25))))))
(br 137
(br 136
(k 8 18 0x1c657de4b12f2790e3bc871da47d4ad3758a64584a5de72a1a4a1d4a244cb025195a58b24719e667b6451d6538d1923562428b14652a56895609422c4c725e6199a63b8d32167a39c6b2da533176c1448c718ed318ee333c4fe6e67bcdb341186469325a495589426084dd634724e9ba82cf4cc50b8eda26671e65693e88f9662cca313459234cc9f562990fa4f9325198e42b27021328d97679c7cc723ee366d3449d37594ef31d762b59e4c9c65e63e6cd6450992a199e778ef204b31126cac4c9192ad2845a1793c9b2608679e77936512429ac8c9b34347c8d112a12a84c9164cd17bc9ac6aa37432851f348304b379132569931f0cf2093eb3c094753c34cf38fd5d3f40c71cceb33d)
(br 143
(k 8 18 0xbb3cc91199619e73d19e619e7251f479d14799caa393d6c8b71424292ad928e4f95e72a24aa5a43cd034c9b391246a99e63cd337951e8a13e28f25569e69916e79a249ab659a4558528a9aac48117e6396e85afe5168e879e672a64455624c9e679364fa2bcb320669afc679c657b64c4a252254cb34cd6f31c5f9566795e5b98e61cf44f95a2ecaf3d8c36993748cd43ccc3ca8f3c8947bcd16b22ac9f264ef30d1b2061424caac8577abc46d4781a16618ab798ab205de9117648885284912645d8f2b1a29f45699e4fa16c764d44d5)
(br 80
(k 8 15 0x12317958a24c71c6639b6992045d9265b98ec916e55a0661922d9173bcb024c83bd7685a5e589f4ad64887de5b248cd45149164c5436e1e4dd2f5b8d93258f3d0cd2bdb264923252a26aa7a8585d93e4bb6d033bd2f2369a9034d65e4999ae3354f3bc8ad31ca336c63b3477b04f34c8ef13741d1b5d9c685b6c2bc874568a1125d3eadc8a922d53cd521375b8b72bc8797b8c1f4af21d6e61c1d032449bbcdb341)
(br 168
(br 89
(k 5 9 0xf32b4c94bcbf1b30f1766cabc429968188da6e87a45b246cd957b3c64932c7)
(br 161
(k 6 11 0x33cef2828ca166c8c926e069dcbca2ccc6da0e2c365216a5956d967cdc21753ac99b2521ea9a771b)
(k 8 18 0x43ea6a3a7f254ec77a8e9fc8d1b1df331e65daae18ea0db6ca6c8af30cc781cbc0675895aaf40c858c925624ab448b12acaf255b22bd0346d534dd0f31d454c85698e67265922bcad4dd220ce9727c99244b24bc8ccdd451b335b793348d3526725acd9c8798e4bd2331d922c5b2b492f36d594cd23c887996ee325e9190a57992bb15e81b3c5bb6459e5ea2a7e81a769b93b79992b18c9034fd672daa2cbc8cab2b8b333327ea3c6c6ca8fb525ea7e468225e9dc644ce2497da62ab0967276c0e144ed124ab0264d866a7d19e779473259b53e8a87881ac4b3a0741206c4af74519287c566e515379e858a2a6ca7aa2cde4625433596b13249919233532a3abc1caaf4c993810d62cb666a2ed0f3ccb8a8e879e664d5c13263d168e64c0e5f79)))
(br 176
(k 7 19 0x24e7996f4509193cd4a3c9442d151c68a95b670659a66697eb133d12249f53d26b43b4817e894a8f358d6260c9c2c4c1336d335bc93d59d222cf274ed35496b23cc93a767d4dc938fa48897245378bab3670fa6696279de4679e7436c869a44af59d04c9)
(br 172
(k 8 15 0x179a3a7a54e172724e9fab6a2cd53b27e4fdaa27b1759d034fe6e2b68ba7eb3d95372c779a2cccadadac6a6ebca7ae318e71aa72520e5b9de2ca2549157a76db15e5f903033ccd327aef31d76146cb15263a4b0312a569375153d48abd3f678b72a4cf48d255e53d12a48cdd3f71c649fa6622eafcd5414cef24cc7996f350cf4fe669bd1525b389ba8acf34c9930cf3a187995e9933c57aa46798669a4545598e32662de4e9da6e79d14fad9)
(br 154
(k 6 12 0x1ac7d312b4a6e16267aa4a3982c7a2499bca7a59a86af1150fa6691ab14953d3cd52152609e7792f36950d5d4f512cb14546da631dc66793733de62bd3748a86d9)
(br 146
(k 6 12 0x59ca3a7671aa6a798f654f49e97154d3f5d68ead9b28595b5a50b54cc7b3d04a0acc4899a5c55346e8343)
(br 158
(k 7 13 0x33c79cbc8b99e97d043255eb799f8123371302a29936943c1ca8daa49f304d22a82ee4e8d98e31d1754e826922eaf9aaa988d354b121632553596b51d5322eabaa66ba2de40f2ad2a4b18c9b22a4d91e66791b19208d91e4af214aa45d3f54d3ba28af40cd94ed2287acc2455355e326cad2a28db42cd93ccd3459de9da1f43)
(br 166
(k 7 16 0x4cd0b24e9face59b028d9622cf652c732a962459b02c4db543216a1a4f6917f998cf40d5393a5e8db1ab892f79de4b9a069d86127c95234c13353b50c91196a1ac68e4ad3f28e3f9a6b795e63aba42acb2f4dc9b91b97de491718af46c579e665c9c2455ea5c8d2f4fd9f19)
(br 180
(k 7 17 0x17f5acf32f3471b27194fa3ace9fcac8aa36a1cec97a4e56d0b28eb6a9ead9aa2c50b1c6a9b66569d93b8d8d9939f73a56f520bba3ab642edb2f33b27b38d946d15599274ed1b42e862c6b5d150355c66606b3d1d1b3cc3ce8a6397b3ccb78dc9ef341)
(br 160
(br 188
(k 7 14 0x6399f2f46d2754cdb25e4992f32d3752d2745cef5b93746d5328aa9a37276daec34c67d9d033be668daa62c50b2ae4e2caaba9f0310b99d9e5f471b2a28a2aae6a95e8daa4c197dc48b86595e609a677d1c9bb6c9355e661458aa16db2c4a29628badccf51cc79389399ebdabcc124d5797a7c779265fa5ef3)
(k 8 20 0xd340cdb32c9fa9663a5ee354c62d3fb2a0665d1cc4a242dcc33ccfad90fb0b14736ec685893e7451cc78a8912deca58c64466ca36d3b8aaa4891635b99e619e6d96246cc2cfb730e333d2fb2962d4b12448a2a3631c9125dc6a9a8e7990e7d6c95352d3385db41b32b2cb2fccb129d89dacaabcbf175b12b49db2c4d3c5949f51d338ccdc5b95a5957666c4c9f4d5244cb8a8596329b9979958856abd9e8591556d0bc493f42ccf16e9395d58d7542e669da6f1527e3556eb15496d152a9e64b6e251238cc754ca9a7ecf15e4b98e5599ea9d1cf30f333d3fb6cddb3671628aa164c869aa72b244bb2bccf19ef36cacca3a6697a6e9d8c33cdb23553734eca4ccd53655746d53b89533cedb43))
(k 7 21 0x13b324bb55c684fa58d1cd945d5f41c1f62a65962819b32711741ecabeaba1f68e9dabf331b33f0fa99a7ecf2769987db29656057d32e8f730d993a469dd6cc0b134f19f3726e2a71519279a6f655d9474fd53718af6791759457e45623ccc32ddb36719e698d38a9626cacc2349fa399e6c9624ca2a5756740d172cab9a07479b8b1ad672993650bf34eca65a9e4fd1e67791656da0e699b25959e79a7743)))))))))))))
(br 147
(br 136
(k 7 15 0x51d334dc4dd435062a99a9edb14d167354ce6ea3bcc25ca322c9b79a1ecf186679b651cdb27ccfa689bb3d531834d798f333eb31902ad4f28d62acabcc715e63aecf3a3a6e30cc76785795aab36ccf132c331c44aee2aef0accdcab4ad53236c3242ac932cd799aa6382bd572b3cccf286a59aaacb0ddf1f)
(br 144
(k 8 19 0x48cf33bccf1870323f0b41c92a3e4ad2547d52a18b79e76b4d4b736d47b494728e8fd553553592286a5c1d1fbc88ad04679634d8c9474fd1f192b499a2c6334d22aaad07322829fa8e85aaa8fe348fa24a95e6b2ab12365a168b8ab23d2351e0642db6798af2453b47dee1e67bacf1f20e8f98779496b353296afaa69199681a16678cb54dee11e3eb268e636b241ef28ad84455964cdb63bc9b67a765986da56a1abd7319ecb1b665cedee55ccb27665bdc65b3de60a9af2bb33ccb2dccdacaaaf3176ef8f858ccd1f81cdc589826350b4547d075aaac26069a8aa445da16aa946b164a82454b15483e9834d8c85543dcdb57e347927d222ecb74a98275acb542be0e8b9237791f4dcbb8199ec7)
(br 140
(br 172
(k 7 13 0x3bc3bcb39b9863ccc9a29aa5e4b3a9ccc819e6a7a87470bb778609866aa9cb779cf499a8e5f96e65a86598ab30e062eccb2a4b779c7c549862a65dc0d224d883d14549b659d4cc73553757b3c2dd5e8f99609fa191eaf47ccb9b8cbb78af47ccb336a6f7)
(br 146
(k 5 9 0x19930ecab488f30f52690695495a4c98659e043cd43b5867d953d64a8e7ba44cd)
(br 158
(k 7 11 0x2acc718e2b55ecf264a298e6ab0c26d1b30d4e6788f26cc35bbcc61a7648d334ecbb57a3eef14e30c9f46cef28659abd7667b6c65a366c8b723d5e8fbdca39ee9d87baeccf7996728d1f778993251b6186b2cc9dd0db691)
(br 166
(k 7 14 0x81d1ccf47cd941cf7162f330c3cd622bd1f205ee3cd2b51db27d0db59c7bdfd7636e563dd1f16ec3798b129ca32648564879a0779a3d14678af32dee3dd076c881de68f6d13e95a8e779ee6db348fa8e2bd1f7b8f751db291)
(k 8 18 0x19241cef8a8a9acecf2acc32ddb22af232af411928391f3dcc9265ca36de666d4c324b1266067b96e799b747bcd158d0c92dcf33dd6223f53bc85b99e58ccd1516247a8665bde83751473dc392649fbc8c91df898a8695896b204b751db22c4d933cf72074736e836d6143bcf341d5636cb79b986305aa638af41cf71e67b99f6b1ca79c8c67a044ade691a2e83adc5d9e67b99edb1de6da768188f57a3f4713242903579ca7bb245ad2351cdb34872598f74c8bb2cd020e4654547d27c856659291a2d94b59027b99e3dd6e3dd0333db61b65bd953b57de619ea7c0c992dcf736cf3a3da4a985bc7ccf3deca192f741cef8a879966a1c8d6b204b754db24ad033bcb2abef3589653644c993792c4cda38f727c813cc7b9e6b751c4dd43b2b6e835d)))))
(br 100
(k 0 0 0x0)
(br 160
(br 108
(k 7 13 0x33c394a34fd9f374ac4952b6182a4a728d2258c959f0313f5b94e8d866add2546d3f9b91b9e866986a2ade56a1bccaf24a8da8a6595e5f8b32bd9e46d2b4f56ef711b678876598e4fd5346c8dcac9150d8707)
(k 8 17 0x4f53341c349464899b0b2c5151665897e5bbdc928f33dca753d3736e164954550d9e2ba594f3cc9f5452452516ecd448b751d35495624dc9bea62a28e6d9a46a99e59a44b79eaa4c69524eccb2bcbf24ab716f0b448cb3ccc340cef58881a259e5550b3cc69244554ad208db348cf35522a92da54922899e9552a6c0aaf375853d3be2b890449330b1b6f73ccef40e6e2d640cf73be8e9a9b67998669206b69567a32c8d932af30e0f791632ecad83a8e819e6166f751e56335795856da18b31666698f0b2caf79298f216db2dca1d1c5986d9865d9e65bc6cef5bef236cf3c5ace6ae067b6916131e7a2bcc720679cf4f751d4354e4a31d6154cb2aaab6a6aa9b1aaea7e81cdc1976740d8d5766eb0cf61650cab2446598e6a932af30e0f59))
(k 6 15 0x13b54cc72bcf70cf2ccb72b932af95e7bcdca18b0bccc740ccb50ec630cb732cc73c982579377bc942ac9918ec38196e2ecb3264ab2dcc3799ef3d09fc7de68b95e7bd1430e8b07))))))
(br 97
(br 172
(br 144
(k 6 11 0x729e4c91c68581d6678132e0e2449f933a9a96a7a7654e86758fe3450cab356669aa837913f325358f9335053f4d60e92a9f51)
(br 146
(k 7 12 0x2a6a18bb71ac222e83a455663d94b2c64b2d048b8ab31d1756d41ccac33d15e41ea623ec229cb741dc6638f3245175589160b6485a1e779e671aa6a5867b8c43d07c2ab7539995348d5b16671907234cf55ccf32a095359e8751)
(k 8 16 0x54cab3260e54d4550cab5567b330ad2ec2ec7291326ca176799964f96f334fdb21e677a1e5d99391a88f32dc71ced6b0b74ab2d0b08d1b5b23cd554caac5bea2ad14e244512ddb22caec2ec8b2b5de63996c99e84896ed9324ad0d9558972ed8ea98bb71994c8a92196f345db3454f66b1f30aada965d943a2ada1931f4eccb40cbb9e850d5531e0e819cb4523e5dabea798e8793f53cb771cf5b3230679c65dc8c32cbbcc9ab1f9e899a7a9dc7e92a0c448b98e5d8c927a63aec5d98f038f8a72ee0e27aa2a44ad50d0767829e665ba771f33de62ec9f977231222447b2dd771f3cdc719)))
(br 162
(br 160
(k 5 11 0x2aad959e66a7ad29a94f97c1c16f073ce66a7c643cdb32b)
(k 8 20 0x47cdb4d44294279a6a5691a47d2358de4b393f57d2f2d2bccd52340c938f8db3ce8618f0343cf336e7a9923e8d89729cc7819b6176adc7d2377b2448d2f83a7a3949133cd38fa6a47e0647de6d907214e4996e2466b1f2a29ec6d174685193e539e6953948a27ce52b4a24cd3b33d17126bec7c53cef1f4a145cc7958db99a3e2b4bb245699ac548f9179a90f97de48f926b59b73d3484a94248aec97a768da3e5ba6ae322ecf2493516e81c7c81c5c1e52a4523e8ba06516c90f20e799c6b71c64ad2f83a2e932e695a2a6ca2f3521e8bb6d3215aa58a5cbd5f819e71f23f1b45c6d97650cf481c5593490a78f98e9da2e4ed3f16eb5ccc53963230a7b2a2a58cadde177036789ec5d1b6d85b9565d96248c7c4a92258bbccf7186496f1f33de62c63bd773b2c65ad77332c66dcfe0f19))
(br 182
(k 8 22 0x50d3b097d953b7199e18ea997e6a95631e2f2b19255a5707266b1d0d1b0ab95a368bcfc87a073b8ad254d1dea5a2e215b24c99222f3327679a1f2f4ae920d299326d33d02c68da2e85a85432ce2a9e9172dd3d6cd265683d845fa66859b69ea866791b53d2f838cf40cdb8b9de38cf33bd4988d041e72f43cc94fe7a7789da0664cbe2b510d5162e346e5e679b62a664a92a0cccc5b3a506cf3b8393b25cb779a0627b3331e2e28258a9aadbbd1795c6458ef264976aaa9a2f29d9933da8a0e276639669fa5e67d445899e5d9c73d8cac32310b33c34b8d15546d220ee342ccf5e49fc5551a495131d152765452258b8ccf8c8ef31d9321)
(br 157
(k 8 19 0x13d8ba5e27ac74fe570332d432325db6c97b8cf30a78daa66a84cd3f24d3e4cdca5dabc8ca92b717650aa2c729255ab424d2357a45c654da64d4a6c854985a2f1f28645c4acc96395ea78f9192928cc7c64cf48cd4576544d599923465332ac8cabca492a3ea32bb718bb29c325768f38d62ef13258976649692ec8db266a6c89a8bb2ae363258e6aaa7152369aa5f5122ad9a48a1d444f9765692264d245d92264d3632575332aa569225da871b494db4ae83071b264a2a3267a97a862c26acf62210758cb3444ef8fa2ec71b3535851b4bc4bd1b48cf6930f)
(br 192
(k 8 21 0xc95e471a9e38d4f9583669e64caccf3cc132e3b1c7d0b52d172171b41e6a22f155e64226a99145a192d241b2bca9264c7c63a9699d3e6a162d94cc9ad257192d441b2568fa4cb5264a2a8baf31f1e6a5992779b667a2f4f9a91743c67d3e6711077d448da22a9d3d4b99a2e4cccf45d5f5757d49551a4c64cc891a8881d3c91816c8e9f516c94f4551164831cb7b19931f3bca9c3c8f9df2ba4ad243ec21aa71a366396f1f1de6dd3e32324db355493951942e2f3d0db8b8959629ea2b3377855637212d73318e4fad285acb2b4d60f41)
(br 102
(k 7 18 0x1e72f9287196e63d8e3e8da0f354cc83a366da1677cfd4d50c53e5e91a869fc5446cab2dd4f95855d8e66142569224c9471f46d1723e8bd3e6a1769996f63545a114f4cb664a97d2453e6a47c1e63ea1b8d2fa4c449794f46e168aa66a1a2e77d045598e42e9e2f26162aa6aa363a4c8445d07b19414be3641d8e558c741dc719)
(br 72
(k 7 16 0x1334f54341c92a6a8ad3c9293548d0f9ea8646c8f5f535a7a0ed91b2217334ad1b8a97755cd546d679e9172ac95d4d1b9a897a9b1b25e99b8cd523c77a0ec95f4db2a735a7d2422b2b4d5434f693610d5a7a2a5953d26a81a7aa7c552fa4879c95154cd2b4d5176cd0422e7561515546c653d93211664791741ec627b0341cdb58e365591f41dc719)
(k 8 21 0xaad3cf33953558458e7a9a858cd643955340cad3e5f55584979828ad0d3f90a9a9288a9a66a50c63d3d15a0a7b6926ab4a4a58d4428642a9f3d495070694690a45d2b41097a46e35753f3cd1740d414a98242c472ad915aa0834a42a0ad2a8a54852b72b190d4a85192b48534b249ea7eccb5246d1524ba9a09418ca64508c74aca1b192b46d1f4d49ad3e2b4922a125516a441d763aa9e49946a1236925e49f4554d544718d2a13c8b211746cf340d4341445235454d6c91553d4d8c88a89728e9f3526b4936485a0672a3679a57411266c94d4d49771c44729e671c65321c67915e51a64bb12ba0aa2d91562bdc7195889342c5792ea12c5927d))))))))
(br 102
(br 88
(k 8 19 0x50c97a7e9daa65e68f1f2e283aa677c8c2d35710255a36d329ca7c2e3e5e5698392377cd44cc54b1823f4f97b8d534d5614fcabb4a8e3cd1b23e83d8d036c9631cc8f2ac8d51d33250f32b479cad438d857b64992a64a81a2a1537bcad378b9692a5474553345ddf4120e85a068b9de7990b41c535765bc7cf310724d1f71a0640d1f24d172ddde555415b553585e7791c685996819e638d268b8cb3cd1e5bda51216f0745d033cc57bbd53212c627c836591e22e47b2ca1a5692a821f48da2aecd37b83799627d26f728b234ec97a469da4aa2c1c9fa6651e8a9d89f25e571f718a745e062761bd3e27d264ed1f91b8cb710324d765ba3ddf1909f2b52b535218f9e6506068bc450f)
(br 85
(k 8 17 0x4dd1747c41856a37374952b4ec5494995a4b2f2bcacc7d8f034fc5395922e95a5e9985b4c2448723692a8a324c95e23e51d2523544994658e5f949545196595307122569424c95224a9dd2551464992a60e27c8341c232919d541a391f48c9b22d3e95a64a893288a82a15794ee309595ebb15295c562e4f9c638c50aee0edb142a89b24c9521228d9a449a169921691a36a95f85da173707f48cd9205254453542d329095295c7d6ef3)
(br 121
(k 8 16 0x5f966569792b68a2fce34cc7d0b16e5fc6c5992e5b8995fc9413e56aecbf2ccb71022fd264c9354ed6f458fa56595512ec9d92eb32fcb0ade4a36c992fcb78dd242a4c14f96e4c860a7cb71575b97e71a668a54c8116e5db645691f54d035997e5bd464a26e71c9545366475917e16654932f72fcb792a66a289927e959667badcbf8dd049d9a6ac982569665482853e46aeca9305de24d7e2ec8dc7d0b5bc84565766c9665261e4dc9ba371f5b97f11)
(br 109
(k 8 19 0x2669b8a751d372de2a90a3215ee345646ef2c69d8a1d453b929534dcb34fc71a829bc965699854d4c2a55e5469265cdd3f494a9a832b8c93750d550faa1c64a991bdc5046595f1926e929664c96e5795b4954d2b4edee9fc6d031335554116ea0cac95a7e4891a9dc6523a2a4a0b7244b3a4a22a0c544aca157a9c509665395ebb9b8a0c55474ad258dc5c29d412dd159ba568ba430b11a8ca7625692a36a993e51d25214655a4ed6e608a7658e342d5217653c85430704ee6a9f8a2b033799967151554cd3728d5a4cd5e50966284b328d762ecb371cad1b17725a4a170f)
(k 7 15 0x8fa5e92d2447e7643e66554d928a6c95f19918990d9454892668b495065629aa2c65490bb2665659d0636b0bdc63a6610f4ad1b4511b1b205964c946133a4a33454ad215851b69c1c4cd23659473724a31c8953e568f854b2e6f0b1594666695a46ef)))))
(br 162
(br 72
(k 7 17 0x14e55b24b3047d2f8da7699bdd0322a9eb6c91bbd921e438d264ad1b6da6a69176999464ad176da066786d9e9dec9a48db41cd338d3227669c7c9ed46b21439e87250e2a691b69da565452b455ee77a2e45cdb4ecef9eb263223315264d5a09b2af)
(br 160
(k 7 19 0x4652b0b3a6f3354e0e26ea9c1e766d81aacb2649334e669dc1d612ccf753e2e396062775553c719b220671a24d95d95b378d91740dde067aeccb839b6819ee59ccc7ba6f1b1626ccee321eeb11ef172cc599631916255b6656af)
(br 172
(k 6 11 0x22e9fc64b29ee9e871b3d171924cadcab3033b8f89e93ea930472a64ad3263208964c7d791933d1326497656c66a233c8faadb2af)
(br 168
(k 7 15 0x4bd4343d3f3bd1912a9a9b660885284878cf81ac6f221e8a8bb43c9f3e92ab1448439263c914a1a495a2362a71f9d91f4dd4391a66f7029d1256b3cc78fc0c9eb6c40c935d90391bbd9240c8d92e9d9aa5bc3c58956e518e5596669a7c49ab47bb2491a0687b6d320e655c8c58aec5d9564cc6db213e992ec1f532c9143418f74cd3e1b57664ac632af)
(br 176
(k 4 6 0x1174fd1b38cd9050cd62a8d9b2af)
(br 184
(k 5 10 0x19e5b9b6796046d9deb29334ad358a8e33bcdb9eaa47d06d548f2a10db8a8ab36e7a6aa54d9)
(k 8 18 0x22ef746ce327f153642c4a777c642559e6d91f395561a71f45ccf2acdb4f9323491b4bd92a983bc9f54e2f334d4e32a71f23664a1f2fbc8b4ddc5fd73c4b221a7025191f46cd5b4cec40e3f5f1816265667a6753236a98795ad73c48d2a64c9b4b03358a86a96ea91ee59a06992b4e543c3495244b3c43d172ae56db1ee6d9dec9b283d10f27ca21c8d29513e99071a36b7289326d8d2ad284e51de6d90ac99e8348733d4ac5a5891e48f34c542549323e696796ead0cf348a27295a13e511f46da8e698a8559ca699eaa46ab04818f7958f736d3e568ab29cb340dca99092428368934fc833290b033bd174f5523e8db3dc854cb24719a665ad21f49523cf750d0628ea9a7653c7cbf20c919565ba6eef45cf795838eba8a9a6559f4952a53e1a43eaa5760c592b18c87b847ac4ab4a98254c65b2af)))))))
(br 172
(k 7 17 0x1c6c742c9fc5c92a468ba7ef743c9ea8654a4a24a6498ecf81871c8dde6c8d383a1e4cc5bc852543dee8b865b8c63c0cd38f8e34ccbb09f4ccb75d8a92ec912b5c6539a71f1376d9a66598f171257198f070c9354b7304a990aaa83a3e8ba4af714e63a2f0329288c3c4c98255b6676af)
(br 72
(k 7 16 0x13e3ddaabb17655b24b3041cbae32a28cbbd764c88b9de8caecb343c2cdee539c74f6d88da468ba1edb07b47a5627a694ac9f6da333b41d030a8a3d039dbbc2ec9377a5eab64840d41599368fa0f1b282a1b8d9e20691a1edb47c485334ad237ba2e8fa1e83a0677cece333daaaf)
(br 62
(k 8 19 0x31cab1e66d9ef3718ea1b8c2acb190a1e91a22ef18e8bc64464ea8aaa2455513c89f52475509b229ee33dca33bcdb1a4ab4490f0f53504da2a4799e8e95a1e4993e484839df6943d039da2420d3b4547340e4279282a8b6438cef9dc6562277155046daa75128f190db9dc44d90466764db8d6e639ee599b69f1237199d0f08ca6ea4cec9b2ad6ee54c89dc542ec9f36cef3952b9dd0523277191626d854d3e892c677215488fa9e97d452b2a29593347d4f449523dcab29eaabbd6283c849dc649da3699a3f1133d92af)
(br 182
(br 67
(k 7 14 0x2768ba7e83c8441e772f1c66397e9f93d77921535414f5197ba2e83cac4ee56679b297aa30f0db31d6b43e7a95a9aaba42a8a32484995450746677232069f9a66da2e7992148dee3dcd37789ea4677d461e9b)
(k 8 19 0x83a1ee340ccf36d1b0b1909b2889aa486835512f5a622b0a8254897de642649b3430792a4895b9324f8f7648bc932e3255626ca8438cdb43d52609424f8db34d32b31234fd1743d0734d375b99246521505b68f0b12bd176c992aaabaa19deb4a9a21e51d0f57c6cef45d2b10334cab21e9fa06af958a9abd3f8da6683c5422aaf2edb669a8e719e677a5e99c469229311b09174fc7ba860d95dcdd4f2b55e9fc6d0742e8246d0f3253341cef48ea24ac579522ce59abd173cd923dcf3a4857b2541a8cdc2c4c957d0e42162ef41cf31b677a2e79a0f671622ed1b32cc732507348af214aa79a3c592ce333b))
(br 42
(k 7 19 0x1374953d5450f14345e42a0a4a59aa29eda434d242069798e3ba8a8292a9255a86d9464c90b1ca92130472a566d93f954484bd3f23d626a96e6dc85515053db4883907a89b7950b11d66a13e47ac4e51d48590a4aa0aa29eda67629f210a731ccb25c853dccf90d842066dc55559da6b516481a6955899e55e55b227a77a76b13248530632456921565ba546ca848aa6ac92829e93b6c93b64ac702af)
(br 168
(k 4 10 0x10f3bd19071c8d1f524e52933b4c93b6ca32af)
(k 8 18 0xc7324c1464649828c9a6ef19288c3c11ec74fe066d9e6718bb4f53377941524d97b949879a4b350c2d35520e4f9a75d36e429a94d48507596760f79b9379da7f214d507456c251d552a64a6c9251b68ad3e320db38c8fa3671ab499254a19dc54455924c94289a488f36c2a56571a2a99cee8226681d551f678690cf36d354aca4a2a506333b34a54c106b23d1f40cd2c92228ca82559aa34a644c9925254134a84508b4a0a1e8f91b45d2522e87a5692cecaba77190f735677419ea42a919e50b6447d2541e76a0a7a29f116c8d33553b4cd114c9216492154ac702af071ac66dcf4d21b2639a6821828a98e649a6421a53f8c81326d91379324d9348699dcf44ecd3351b21b4cf36c9ea2a6ccecd34112a27a8fd3cd2b4abb190cf48d073bc9f1624f89a8a91242b8cd336c6495242a2a8fa333b34c855f95)))))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private theorem part2R : ClosedState 0 238 (0x440004000000000000000000000000000, 0xb1118100000000000000000000000000) :=
  (br 152
(br 88
(br 76
(br 84
(k 7 14 0x2548d2747b8de44c6f57a163de3e1bdce1be06256af47d0391afc2ccda4eb544da2639d3f3ddd619cf74fd230e4fa3c90348b147392623c49b8d4e558918de7d2355ecd0eb49cf75f8c0a7e49b8d9b3511e599d63695e4a8793dcaf3e93a5f9c6b7)
(br 74
(k 6 18 0xbf2dc24dd6819363987340c8f61b047d03d558ef3dd2f39d1f43cf340c872491e43cf3619aa5b93e3acf71ee75a066d60abc578a754cf72bce62bdaa5596ed3)
(br 98
(k 0 0 0x0)
(br 154
(k 7 16 0x246c68792e48d4f95afcaf1264d95eab8912bcb34eaa617e57c0cb35c81a53f1f5590f94b4c4f8ab27d295f8bf334b72e6564ad8626e5f99b514a54b49e464a69eef1574ac95abca711f4ed2b4fa46a7bbc47ca12bd2b4f9df0f669665b8b36190325c3d2bd7ee324e4fd035f89f57bac1a65ba1675a7d2b669825f966f7)
(k 8 20 0x1ee91afca318266adc4451f28cb730d3a39c8d25d226087a47ca139d9aef16e4d9aa3dd3948d7e5085b92ee3124c12ad37274d52fc92a4e88d3c9d96ef713a559aa3ece491a2a5ba7e16f133deae1f63e73a2399199718926196e55a85de6d1473bd2b6698238c9d4de224dce32856e2fcd3048bad3743d7e669a6718db1119a3e9424dce336add231114cdd6142739bca336bbf329f1ce48926252c134d37889421a6489867bc7d23141a99de9fa1e4fe7a9ca9b111829328732b309117e4f48f1d5de4bb0d3a539461e95347d2351da60e69d2458223d2330d9a1825faac2bc9f38a8e3ea74a09669c97ee34df5b03)))))
(br 84
(br 146
(k 8 21 0xcf4fd033bcaba965b99e97a3e9d9765a54b4ed579a92f42cb7908cf2dcbf19e699f89f4ecbb4e606e313540d966093f3bd032bd7e4da744e8b732d0329cbb71a047190b44d674fcef48e8e2464eb8cbf32d3e2fde638d7640d279caac23f6355cbb51e6a879414fd57aa9039ccdc32d81368cf43c8705238abd3a1c4812754b7d31a0ef33d2f48eaf79b8aaa2eccb49d0b33af3b490349c276aeef4ee735310f4cd237799642cbb56d435a5379a89db8cf3504c19fca471a72408af15eaba06bf2ecda2fd1a1ef1f4e5572bd03204fa91)
(br 83
(k 7 15 0x196d54dd0323c9f8ce811e46a9965b9021d72b3bd2140d821a5ee242f34dd0338ccb578f29f9b49f8671ecf732caf398a333caf32d232ddc632c43abe522dccb408e30d257c651e7d2523dcaf3053f19ce6256859e6eb26d0f2bdaa488af47a54605212ddc6117813dcaf948cd3cccf2bd1e40a34e5)
(br 160
(k 7 15 0xb732cf71379aa569f8cf51ccd818a533597274a42bdde5154d95a76156a7a4e59b34cb274bf33e063dc699fc64304aaad33fab8f35799e13e93976a3b3e063bd379d857a07274dd5765c4c2fcb744caf1a67e1e75739dde659715a66a304952fccb4de0646c54e5)
(br 167
(k 8 16 0x2cc8f3dcef28cb733c5b1cea1a46aba068b0f7658b328dce778e75f9c63959e9b07bcad3526f2140d961ec611966f5f86f22ce31c75767a94455661cae73cc7b5f82eaa29366f4d656e76593e23c955bbac2286f3c8e321c8f1dccf2cd1a604dacd0ef39c8f4dce34a71ab9a7e4fc679969aa4649a54b733467a94790f28d4585bbacdeaf02ae8f3ba2caf6797e3785fa3c73136cf2cd2a2fcaf468da6aa447ba16799237190b3cd0343c95aaf271ef1f2bca99c69bc8c9ac559628a71a6ecb5b8b72ccf33acef3dc91b8c3b9c627ed222a059a47d23465392a6baa6e9ac5471a0657a459e22a9fd4c87a56859469fa46e34dca9a7e9ba058a3accf1872bf03450ef33e8aabde46599f6933b154ee527d)
(br 188
(k 7 15 0x99a1e73a3e9185291a8b57bbc7397e878ef47c4f9e685afc57b3ce7334739765fa3ee343e6703040ce73be72719a59d47e66ba826ea6a59c6a1ccedb2117e2bc934e8b324d2a12b3339c935d96e6091ae517e579ce87a162bce72ecbf10fa396743e4685c0c4d97e85d4e665ba427d216879cf35)
(br 62
(k 7 14 0x1664d946e72bd0f246a3b3cbb15ecb2e69fafc44e6eb723e1ed372dd5e3cd37659d69dca50b23e47e8a2bd6b47eaa91a7648428dc72ba68bf1ce55cac2fe9b0354ca9a3f3fcc82dd9e668cf34db491dd5454ee324852b21ea2dc515674a9ad7559c87b99693a476d4ed8119673d165333)
(br 153
(k 8 18 0x11fccdf4408e22c89d34d353d14b6d0a2d9e8eafab69ea7639d6b0af44d0fa3abf9d4eeaa1ee859ce659a58140d5b54d57cce5437841408e224652a2ba90735fa569e964b74a871144592bd3a0de408a52451fcc95f81468cd27c9b3c8a41cf2b24672e65d61c74748d3b4f54d0e738ccf3488d3c8db99578e332cef40d5724d3b4d94d1e53f6691427f532074750efac6a96ab9951b495114d54ed9d336da5c6ea6748d114afe5575a2a7b1917d17e4d9de6797753274d5b8a7aa298443ee29db527394a184454af028a971295819eb3a6068a4852b43cef0da52b9ca6a6ea9c0d3bbe9372cccf26d1338d9d1de73b3a5ba269d9ca61aace4ca8cb39d234ed9db6b024fd3bbe8e7a29cb29)
(k 6 14 0x272919966921e65a04790691455e59a165d91f43d0b5f9032bd9e6596e950af679765b8cf2dcaf65a94679969d15e8792a5d99e42caf5f9964aceb4f4e31ce65afc71abf028d))))))))
(br 156
(br 146
(k 5 10 0x2f2ef4fccb0e7165df71554af97e779ee9f8f33be4e9dc84ad97199a7691c0d51)
(br 114
(k 6 18 0x33ce715e55d3b7796e67a429fa4e73b0c3bd134852b579265094781b3a9eaa29d9ceaacccaad3ca718653ade26c53afcc334ef219e6138d3753eab11)
(br 144
(k 8 25 0x612564cdee9789195693bbccb4eceb18b5ccad0354d6f1dee339d732b6b9a76959c6a9adef7c09a55bc95a0781a798b54ce35bca9ade61c68c32df4fc4d3569584a39c65f85fa76b5d1d6f4554e7b87794e5f9cecbae6bfad681d1cb9d7c73d4cbf9ceb9d36664553338d877d25ea9a4e7ba6e9196f5cc30df58339c779cf5f1ce79d4e664bcef166e755ed657d2f5ae9f550bfb1eb79a75357d4b9995f52ccd53a5e5858779)
(k 8 15 0x3bd032c299cac71ac2a9cf4999c6919a67b8579b4c3222a6ccc73a5f6b9595729a8aafa48c44e70c329d5eab9ce889b5de17e659d73329c2a733939ce87a5ec381e64739ee54d3345545246af284a1b9dde08b2b4bd1348c9594248a9d3e4acef39d6651ce728f0f2272f25ea3aaf23065ccd13a9a5e91a8e59818739ee9ecac879cf0336dc430c5d9a6931165598653abca14eca794e6197711778a9afc97a1e93b0cb0a8b4f2a655947a2ccc55a9c5f9965dcde0613a55b0ca753c6aaa655ccc3569e99a46f795a5471a7630e95664afaaf7161887a569ba4e88df488a4f3db58a8a5571a78d33dd0f4dcbf33d99aa961664fb3f))))
(br 140
(br 144
(k 8 17 0x5ec93b2ceb40d231a69793b7792f719ce2beef9fa4e49dd62344692a2957a9c738e747cf354547539f48f9ce939d68191f40d5113e71d1d4f952aef7286a5a8e40d4752d4f7928ead97dafa3e1ce9f9ef7da9a9627f6b58c9f9df7f50cf7a8aae3cd1f48c3dc9b51ba869d4d3f52d3b0bf48c933ac65b9d3f3dea69de7551b6ccc399a6799d64cceb9393b819de3bd0338ef638d9691b0cb8a6ec6b72656c2a88ef33ce747d033deea40cef3acf72de6ad1e9b4f)
(br 74
(k 8 14 0x585825793a58523450a3df6065da97510a3c0cf74bea2b7e34608c2636a33d27ea5aaf711e630c61a4c89abd1f39c61ced237789998627d76ef18699976e733caba9ab19635bca7b5a9f1f19e65d1e06276a3c0d434bd133acf79f8d325cbb2bc912c251502c13546ad3657b909d998fa5398622c6d2ec9d30ed225cbb2754d51433d3b03176ef30857b3ceb314d32ec4eb0d22690c214e6196330d2399b68bce669ab09334ed4d53d61bead24f67f11)
(br 184
(k 7 12 0x256679414cca0a969fb0d4f77d5c54cef4fe6653a9e61c7c598bb3365677b9c22c9f176e795a26cb19a6194f29f4728f3f678cf34cbb32cc38f9991c6911b53f5f8b1d4d4d51dce51ed3032565a54129e06af)
(k 8 14 0x3cc498c38f86ac9e2273bbca0cfc51c9f3ded2ab873356dabaa9aa0cac4ccc350656cb16b38d4e28b2354d4799891a084adde8fa7e4ba758703282a796b3dd4f4cd410d3b596d5d6661ee97dd683999597b2ad232ea39f33331754453dccd046a956a753dde6653d13329d6150733b924e99a7e9ec443de5689b2d6628245aaca094ba3cdca09163ea74a3b8e066d1472edde7399e6588fa6f032464fa4e75bbcb31c673cac69b2c65bdd4e39ccb40d3d0d51dec134ccbccb436d0e77799632c9b819675199893a3e818fb694f4819967ba3e9fd454da7945635ad0f79591553cf777a07751de81aa74d5b68281))))
(br 148
(br 114
(k 6 13 0x11f4dd273ac5c9a667d3c73a761ce934ec9d99f3524f6b5463e888d33bce32eceb49e46c31ce9d8c38fa22939d657a9ca8ccd41)
(br 154
(k 7 21 0x3bd0b3ac1cf2b52ccf49d2338ceb42f0258c67d5d3f49ec29e90f33d0b48d1fb88bf1ded333cc2274af2168f99f7117e67d84fa47c699c70f51d7fa8d3c698cf3bce738ceb21ea59ded3a7de473a7e859563349b69923679965f98275a4e18766a7d7257a9c739d632ce352ceb39e563049739ceb598aba972b49cbb77b0c52d374fce3879ce5f8a5a86a3a76f739d0f2a2a9ad2a5a76a1c2d3e48ddf25)
(k 8 16 0x1273ac4971e88b9cf71ee5fa4e679ce5b4a78fa76699d64f6223ac719a675d3c88ccc8595e52a8f41079274c140879306e3254fcfc3ea3e43c936197699a829296d4f527918998faf33dc9ea8b2319a7bb8ceb23ed31a70f24a999eebb40857c8cd347cc318669c3c99a824f9eebb4a90f3dc9f4cd234f541cc95b52c2555eab9cf3350d2f48d1fb8bbc4b946609715859a578bf2bc4ed45bda96ef2cc8fa1e738e657a54cb1de5f967236188abbd2347d6342ca2a770fb5857dc5610cd30cb93acafb4ade63d9d5bd1f15eb5ac781b8df49d9965f8eb73aae57a478d30216697c7c69d5ccb39cc133466abee345a790f3cceb3dd473bc85ae6b3abea1ac6e732b571ce65ac65993f2de176d4466628ab0a76f757d3f39e832b)))
(br 92
(br 114
(k 6 15 0x23f4f4cc3dd031551616f1f2269340e66739330d4e715522bf15721d2747c777789d2957e43d2e1165192e3fc7d275b9ce266351347739c9748b0c4cd22529a65fa9c48abca1)
(br 64
(k 7 15 0x8e91976ef33cad2dc9591f2168f91c73699d634ca3919212ccef7ba9c9f1de9f91f444e79588fd553b1de7199e8fa86b9d36422e36d51606354cf246d32ec8f93649a2273a44738f503cc8779ce81e667a56ccc3bd53a6a7a8a8abc8d3f47ee21ee97a4e67a3f4d2b4e7556421f4c547c458fab8a42cd33c1de66c8676ab90f818b38fb4ed29ad3c81a7e1ce5b9ee9ab349aa8c679eebbb492325)
(br 154
(k 7 15 0x42d3b49c29caf698a722d9e274af1a657a449b2ad7e5d90f2ed8703206a3903a7a4f2b3ac5db9c27681c3da661a6e9389167976759ceb314b26e1e95a9e48d4f48976ef19a67a56bc96939d57124a11a4911e64a0859c64d935253c942cd294911a54e9f)
(br 144
(k 8 19 0x15355d03073a6eb7ccd25a3ac616781a997139d63656d61878191d5458e8e47ce73dea65acc3494adaadf48f891d4ca9e1d775cca730ca3dac33ca74f9de7bdbf023356f17f4ed735ed6f99986b5e074223f71d296f4bd273dca5c684e94a66ccca730efb4d2aeb8ad63dd275be9a5ad3bcaa0628f6bbe9156190b40e4b612f67b93e17e39af68bb593b25693bbcb30d24e96e3ca7c28eeb032b4a5a788b3bce740d8647cf71770b49c57c0e4b6913e81a46216699d68b3bce740d23b587197eceabc7bd5cb3217731c71f17651b9cad40e663bce748d0361e64a1947b8ac29b8f351c9f0ef3dd3a50aeccdbe9614ceea38c9b2feda11a3ca8675a2ca3c0d5a5ad5f49cafd869f79)
(k 8 16 0x7351d233dc3acf348e56a99ee73acc445c65fa7a959ee919ceef2f27584ea4469284a52b47999a7c53a6654d870317e7b9d65d99a5095e1653d4bc999566194f1f4acf753c52e3e6695f237791f4bd3354d47176a544c6195629cab6797622cbb2457e57c8e0647d3f059334fa3cccc39cfa37a441e4912859a8fa9d3e2ec4fcef6992e7b94e619771f28429cc391c0c61b9c91a7e7b8a67398649a45660e72c923033dc69a064f9233f51e4b71)))))
(br 180
(k 8 16 0xcb21eaba3e731a667996e3276858bf398cf40d966909b24ceb3150247897c3d2119711718bca3ed325c55a8a47b04af34a9c879ca8189db8d03bd92b1ce87acd0321e81b94e63950b40c8aa1687a4e81dec3ad0b23ccf4a8af54e067190324ceb43ce7729ccd2254a31570365b0c4450bb089dc0d3f42dc68a90b1a65799e779865fc56a69e8e35bd5728a47d5771c0d3f206456569fd4cefb899d1a4b0e348f9deab96b51cd355103a386956cf732cad30e765b88196eaf30dc775908cf40d6f3ad11186679a66972d3c88a262274713b0b93885c0d9e7b9038a96d4f54549d4f454f7779cb412a658cf3554ad9096f32d0b40cada1753b8881b2cb0936a995ad330e6a1ef714873a15e52c0cef0de4995a2754b2115e719a64e9ee77cd46594e39d8262a04d3250af2ee4225667a2e2a2bcbb93a228792777a26d5)
(k 7 16 0x15aa6a7a71c0c15e71c7c4793a71c3ce749607710c31c771819b481aae73a3e92b32664daef085b2ceb3dce73bcc133c8fb4e9e15f23444779ee69c7c779d7275395149e4a3aca740cef61cd43b9367995a2bd9628caf6798a618c3719a633cc34ec848fa2626d136792343d1347c75b8d8647da6e5))))))))
(br 84
(br 146
(br 148
(k 8 24 0x6954733e6a759476da5f6329e77ab73323e999de97d5c6d9de97d0c979de8f9e7531d679a3f3f19d59dee58d4b3ce3e06dd8d5bd2b3ab3ade79d1c6db235f5ac2ccb73cf3b778784e94e7bd2d3385a5e9f879d2d634ff12266a9a3e97a17a5b89574ed5a10f3ccbb295993beceadccc799d73f14a4d9d74bbed2421e859d67bd24ef54e662fb495ed356548fd4e962924edb6a9e96c64dccec3d1f3bc759df535deaf5911f3bcbb719e6659d6859b605bacf4f6595edb3bd3555d2f1e66d9833f87da49799685aa741)
(br 160
(k 4 8 0x5f96f0b3bcf729c7794e5fb14af)
(br 98
(k 7 17 0x1470c13494240a0c499424098ebb09938a922424eb8d2732cc73bd0250a7c3bd2131d0332cf7b8ab242e922e61e5f672a51ee89a0693a1e779031ed7edb29c123849a43493a2894aac9c436c5d189367d136859ee3de424ea04a74f865b129f566725244596685936b987b3ca49669ba423e97236a4440d9e5d93e5594f2953b7b95e53922f3)
(br 72
(k 3 4 0xcd102b94eca1)
(br 48
(k 7 16 0xb90c7498ab81997711494e55754ee22fcbbc69745c4bf2b4a184a34a489340c5dc7cf732ee2a51d64d99a27465848cf5c91f32d0b3cce343c9d529442ad233ccdb40d7e5392617709678eb425964248d568879ee85a262b60691b3ceb1064b9eeab5c9a436ccbb882eae6d24ea04990eb2856e6d95ac1)
(k 8 18 0x5254336d532a69b9a419d093dd9e424f7529495bae452939524eb36ccb8488d5c95a512aca10da3295a53b04990b742d965f99e1d7714687216e91dc4db236122fc57936cf0ad48d7e65c24d210b5952539528c733c8726ca490aa51232bceb36d7e5b95365c240f6e32bc57936656797e29291a06cf3acd2b928827cca2485392693c0d3f348e32fc652b48a28b3c5f9ee638f6a510b6797eb7189215c4848cf3dd725f944206cf3ad7269389092e5420a76399e45106a493ea50a1879064f859b3ceb31d5a5d94f09409322fcb332ca126c3990e4089354c834db6ca70bb43cca3690250add829d))))))
(br 160
(k 8 22 0x4bcb73bcf7099afd4f33cc781a7628f0350d3b31ca9a8f378a8cf31d479e9034e854ee2aca8f152767e628af51d532b2b6a7f377b827ae3aba76ef3ce5f191ce65875b94db31ce71e675bbd3f29a51d3ab18b39b673dbcc79ec0e332725e73aea7ba9a38f1a4cce33dd474e98b2b0cb4dcc754d4517e63a0677996c18a8ef2feb636d3b40d3f24cef9992757d2f3bd539e8c73bcbf628bf31cb732dc62bd3f67c4c738a72fcad4ad9a32d3b28536285d689c2c29699a8aef13a62cfd3733ccb89a5e4ad3f7b92b4fccf859534dd3f44c54d969fc2d572ae5399eef9393f5c5cf09342a7a5f492deb4a7e42ee21e6509de73a7f2724e79a5697a7f0ba283dea6b4a8eb8b6c4deae57bbd3b29f3fc68a5a570b2bcef4bd571de73c9e7a3bce759d6318d26cb358e66f74fd374bd3b1d72726e95a7697bcd69b6a9329)
(br 76
(br 96
(k 7 12 0x36d2340c3cce713166779b673c247394eaa9034fd137993b40ce7959294fbac47875aacdb23c811e58a53906cd0f73bca79d85fa8e63b14ef29e06166f740c87b1ca749a6c49a468f9ee8194e75893194a77993eaf)
(br 106
(k 5 11 0x40a6c42e124ac9f4dd0b75a264a536c718ab31d64fabc91)
(k 8 20 0xab3cd234d429cf72748b94d2442d562453f79a271f36c7b9c653b9c71a3e4f9e695a465393b0313d7ba768fa7e9598d0e749db685cf61238ceb21e91a4edb42e528a8db4e91f14984bdd0b5589d15d3e53b1c26d2347cf394a1249ab44a4ad3cce771a2a14994bcdee53879aad3a256e33ad1347cab40c4d91e9329d8eaf1ee73a064e90b44d031c687926e72ad8e6d94eb31d6879167b9b6a49138f9ce212e33dc9d1d655abc578ca41a4d8eb7256419223dd1f56969564912b62a1ee4598e5ba167715685c7c47936418fae729c23ca7639e641a4c0c48f27cba368fa5391aaf0a724db685ab6521ce4995b2984b34a9a5e39e8e1ce679c8a993a559c769536560c5134f95954de627a655347d4889ecec77a1e53a4c7ba1652c7c6da1675d261212a690a25d27c7d2468fa129590f48ceb426da3d20652c5)))
(br 132
(br 148
(k 7 15 0x1c71f50d334bd0b43cef15787a5e758cf2ed3377a1643d0b54ceb6590b4bdce13f5ceaec9b8ca9a8ee73be3f71029656cb36d2f3bce72c875d14ef4fd474bca3976b1a5ee7b88a2cfd234ad5b7d63451ceb39cf750d276d9333ad1f4bd43778e336d433ae7e38d73a98f73bccdac69fb12a9b6c659c68fa1ed5123ababea3ade564fcb74ad5b6d1433ad2f42c97d4ef239cb733c58e56a9b6cebb6cf53b)
(br 158
(k 7 14 0x12f25e54d2fcae648fad685a5e44cf74cd0b47ea7790a9e64e7cad54a9ad644ceb08b89d4f5b814ec4eddeb3aa685d349d8cf2dd3f89a164ee1e6d92f4eca59592b36e4f891de6da8a2ce9dada568e58e25f6d95e8451d3b5ad5339f2a36d2f23e97bbc5bd9cc0d4e9aa29475356b1977739c679cf534beda81)
(br 98
(k 7 14 0x8590ef738c49b2c8fa5eb6d2448dc69f0aaa92699da4e6582ea7d4243d26db13b2cccb7ba2647cbf1a53f24dc6759b64bd3b7786d9d68592b779a5424bc285c685c7d21a4aac97a1638c9b44d0b36ccb5253e5261e1f522cf11f3bd0f4bee250cef4beea9da1628e4f8f648c7d2f4e57548692a5)
(br 78
(k 8 19 0xb733c77c7c47ea6af0eba9b2cbe85599eaf27c6ab335732d3b19e4f9de29db655df4d24ec67c7ca98ad29cd23dd36cb0efc0d5c7d4087b9d74733d0f44d1f32d0b29ea5c8c9fd4ee249d3f24e85adc85996ab33c91a4e85b6c49dee8fb0713552969cde4b1a16939064ed5732ccf19e85b8c65bae4233d2f49d1342ceba9a1e0b78fa1ee33adca2fccf7787294e4fb2caf4ec89a4f816dd349ba5e2ec95c3d2f33c713bd5e18e6ab8cc14bccfaba1644d2b3ac87a6f0b54d962a66a95695a7ee33be3f450e52ecd2469021c685a5e513056e1966955a8438d3b42e3e90a721023c88a4f8ca528692c95b211ee77c7c67a8e979b70f4e6fa4bceba284ad4b4fcef4de4233cbf8fa1f7d14b42e3e87dc6ab49)
(k 8 16 0x39d1f32c54d0255c75b9c87906cb36ee220c67b6f134d11f32c73d5ee3750e73bd025d712c8d54a9a5f6d1ca67a6e484e54aca6bbcf78f863a56879aae31ab133aeae6d8ab62491ddcd529b0b6592f0a3e069b2173887922729b74d9d8513948d2acad5084ce3e95a5e9cdf54525f6da4e8475a16284e749db647dde1424d996bb23e85a0ea66756d90893b2c5d9971f39d532e5ca0d2cf234b7568679a455d4b87a9e7b9ce93b6c71a3eef2e6a799a71d4c3accb63ab4678c25b996759b6739565caa6e528ea9adaa7c847214d51ca171975536171f3acdb15a4fc869379)))))
(br 83
(br 72
(k 6 13 0x46a32e34dd452e4610c25da04690b98aa46d50e43bc5793685916cf5ccf4484ca1c8da1d66d926739946d408d2c5)
(br 102
(k 6 11 0x419967915e4995adb21e91a1656b3c47a52b721c188c239ccf636528d07d18e8d32e5262a7c3cb04469b6a1)
(br 87
(k 7 14 0x79ab263895a4687bccf611a87bccde97a7e3cc8ab8d263ace343b545990a4d9769b92b4fceb4dd03438eb40c9b4dce349890afd1ae70939ca7b4ec9394a4250b6c2672946521799c6918879eccb38c8b819b6cf)
(k 8 20 0x19f1f2fd5736d03081a5690a325d1769fb14851032ea329089fc2d3940cf36290a937397321d190c579976e74f97e7191a2348b1022e93ac15b9153144a4f773cac7196673bbc7b9174910b51d3927dce7790f27dc73f6a98e0b399c853d8d6439268796ef326681a6e87a46e321eb31c659a753f1197992371861206068b13e4ea7e43c9f45c2d9eb90bb24cc72fdb626691b2cef2e495a42a4afcc14fd0b5b885b1d2724693bbd3f6a89f98b21455291455363290cadce2fccb31c4eb54c1484a10c794a428a93a814fbac4998e31cef2fdb62669391651bcc4a69263a7f0f3959e33c774ed0339cbb32c65b153e31cbb3bccf13f62a2a4ea05aa1b47924c9d355829b))))
(br 62
(br 167
(k 7 19 0x121394b88d2639966114a5b8b7638b34e519678a5659b69d0b731ccb276b233ccb348cf40c5485a46659b64848ca4375b8b12ac8639977140a1e489194872a2062a564a3486aac512306d9cb0f47d2fb99469fd1569565c632e1623e859d6cb31d3a565ee15f451e6779ee7b15b52e3e919ce779ee6da67576796b2dc67dc56932b598a98b29)
(k 8 16 0x19e87885b3d725b997152b25c5599097239d2333ccb40a1687b146d9969d272a4a16069b6a72ba8bb54eb2a2c64236b2408d2b932e2a2ad0b27cb71c651632cf204db32d3a605494e559102ac92223ee73aee6244e74e559718b32ad0b95ae45d6e29cb031962ccc6691a23ef350d23679965f8f32eccb4652b2fc7b3bc815b9b6758a185857dc4779ce2bc9dc0d1428ee7165197989f39e1e54e4e465ee142db3be476d99ca4679b65296e859ce2dccb43c8fa1729308872ace250814b2925319188c250db473a3e77a9247ea685d14d0abe0e75c8c6b3750e7285dea4d366779))
(br 153
(br 148
(k 7 15 0x36c73cfcab96e879ceef196508cb43cef578ef4d8ef75dc41d6e74ee7e77850d5e509969f42c4fd727595ee7b8df4bb93e739994ae174905b9b74959d2b3561e43e1642e7e7589fabd4933dde5ce4e3053f27e72ae4af3ad6373d144fde639caba7ea3bcd3b2cdde9b9471b64999ebfd4d3f7b95b32d7b4ad49294adabf932ee9d9ab6b5fe1e1aa7399e7bbbe4e276db3be4633c9f9ef535dcb7354c36d)
(br 48
(k 7 13 0x15f4aeeabeada9ee84bb947469ce47ce755ea771172d5073df53d3bd15356e2a28f7b69a45c5821771f39dde2e4c1818bf39cb71ce5bb045fae5ca3dd1f455575b57590de41730344d9e242a53ac792e5ce355de5ba1e4850f5e45364295aa69ddf53d555ee3bcb75153b674b9555cb391a14ecc52763e85a2a5f4738d34d1df3b1ee9fa9f0b13a7bd4e4349)
(br 158
(k 7 13 0x5db54ab33c91aa70342d3b2dc8fb9c7b9711aaabde6be1164db2b790df6d4fc811ee73dc6a65dce73bcdb2dcd2b2b53356b29dc646d96e6a9ce24e7bb6c5db54e7348f739cb74085c95645b9cdb2468fd4cd52deb2c1)
(br 98
(k 7 14 0x7bd35952de719aa22dc4244a540d25395e55913e49902859665297344ce326d0b2459e1c685966f733d564ad1f73ae42a65c9c49b1b48a2e4ba3c87baace7354db24cd21c91332cdb3ac9b0ee73ea50236cef2feb2c10a7e555747c7b9aa54d3f73a3f7d24291dd6e226e5faae48c0d3f54eb319)
(k 8 16 0x524ad40ca13946a99a50c846d8e736d13498f742c935b9566ab044dc90b3d5e33d666a8cf13744d9e93abd0f658cf20466c856e22c1bea63beb2af0d557c857654d4711a42d64b713f2bea69b9c65596f215f871b550b1369f8acaa6a399471a351637a16cf2ac7790a679c650adc819365593e5bafd7228a6591e559aaaf42ccd26c559ab591b6859de739a4811deb960c545f84fb2cbb1c6cf2fd5e33cef2ecbf4d8cf19ebb1bcaba56bf52827e71abd9e2957e5b9ab7d246485033bd3f356b29ddd43acd240b43458c85bbac5fa6d822dc1bcf6a58bf38cb3458ad525764da1690b3c2946f42d9e712845bb05729d)))))
(br 188
(k 8 20 0xdb93a6e91bbc65c7c8f9b6bf0f38f947818ef91b3c799b65f9d689adcd523ee71035fc2c2069a91ab9679de6d8db32d6e6a9cf0f0f332cc79383dc9d315e6a19be1e978499df29314cf38d579186797e7ba1e73a2d5b35479b2d2352cc78f867cd487d24cb0b745b6e16272cf2960648ce53bcc719f0336c36ca2c58c8a132c94aa68ca5e93314f74544d97e65c2c799cea59eea99aa63c7c49a3e4ec0d8221671dd5152b539908c531c1269b6098a6597e63b6c3cd3923516cf216919b6659d671adcd527245a94759c65cb94c34f)
(br 48
(k 7 16 0x5dbbd0b19a5694660a1ee732c49d233550b5c93665b3c9ea3e67996b724685a1e659b647d5647d0b7396ebf0a32ace3679965f9b62861675ca40934db04c56d8e748d2709b48cde9393a46b6ca5355965c88736c65a957e42cef48d0336c719b685a46949ca8b32d9e3dc22de673c7ccb33c9338d6e16eeb40cdb33d8f4f)
(br 167
(br 148
(k 7 17 0x1bd0b48c659ee5298e73c7c8fa5f3d1c675a165b99e97c5422f4a21f9dc090b4bc67a1781ca92342ce333c6798e33f0245c4d1487a57b11b6639de759ce7199e50d7f4bee37d2168f99e718cb3ace738d2733d2f42d1fbe8679171a1167aab85f9ce71cacef31e2b6911f3164e19e45b9d3b47e7ea585f96e3799ebb9cf35ab8cb43d0b8ad641fc9d22e1e859d6624eb1168a2e2456c62a2fe67916fb49)
(k 8 16 0x22c5f9970b10b45b3c3ccb32bd9e7b99663c7c93a969f86adc48b908db27ca533c9129a9bc87121a490a5eaba969fdc63213f4eefb1919e63c7d0f48557b4897a7f714855543e7248d1f55d39246b20a2ac8488a6eb2143d7da4b1447d2331248ab32162b8c31cbf15920549a998e9bb15ce2cccb1d6ac94643a1ec76a8799fc9d196935b851e064da4e7ba6e8b42ccb679352e5c71522aa398e4558993a767ba5e87a3e3151f33d5991a1648dc73d))
(k 8 18 0xbb1df0332d134dc5689b4dd76658af62c9d23136354a55cc3c16651bbc9762996122c5334a332dcf1f24e2e55339d3752ce3314cb8f8c587a46cf1ce2e59f0b1d65697667996b72fc779960e243ae4952cccb26d9e3ac8136cad32d6e21e65b3d2b2acb75fa749f99693a7695a2691a1633cbf32cc139cb78fcf449d4943c56c7cbbadde69597e0e5678f71f0af6798a519766ac3d23156bf7185dcac4d97f0f49d237790f6d9d62c74947d272861729)))))))))))
(br 76
(br 154
(br 92
(k 8 16 0x144711e62fdae5796e4f52b524a5454b256aaa3cd3d0e36196e52965152b7323109f34825454b2554d7164ad26871c7d3b55caf454e36908598e4d455291888129c9fb4b34718c79e83fb1e2a1c6c32dcaf27aaa95a8a945114e924206639155a49c539c7031ae55bbc3ad86c7328ef10b81afce312720d2313d6ba27034588324ceb638a4a1c7b24c8f35ddec3075b0d2f7798eb74e8590777786726d8e4082131d16499954a343552e9841092740d1f51ceb42c4ae3e8a9d685914b2114c21034e9571f2f2accf4bcab288ca49ea9ebcab31516663a06456770b2bcca11f3ad3b40cca88a747f4699a20679a9d0b13d2cde5292eb0409f8f994eb1755663eadbccef51d3a2b222f32c33ce7a6057517e57d253d5662a91)
(br 96
(k 8 15 0x14114f8fa97555f42cca78f9ee85da415703286165794753c5995e5598e6993f458f9ef79173194bf53e3e40c934ec4da861643d4b42d3b47def510919e77353cbf3bc24d86a2ad32b8f86195695c0c3ad6663a4d3b859ee9d199ba863dccf7a897e13658cf3c4e0682a794f18f732fc9bbc9732fcaf54c87b1cabacc54555632a78150d86a091f44d4b48d0f156a1504c3a9f4d55712296c750ca5d4c3ddb655dbef230caf282abe65790ab3cd0bdea7eaab32d2b2abc9a6b214e4e9267bb1d6fb4cf4938ac9264ebccd315e50926c3878ef3acf391866bccd3126c38f91f2a33b1ae639ee46aa29e936a18583ac43455a65729)
(k 6 12 0x6698e5f96e5cd1361b8cb596e1de9d618c334dc6a7af31f16b5049398e49cc7b9946c3b4a9e694638c78fa6f75a48a5c3d2747d3731ef315089a3e6bd8d4bbcaab3d14787a3e9397d3ad57a4a7b29)))
(br 164
(br 132
(k 7 12 0x7798e6ddb59111f639b77d21e5f54d8f9aa929d4baaaa57d3b4be1e4be4a18ee330cb1a5ed342c7b92eb32463e34cc721ee336d3388b141870f1c635d871fbe86397e6bc7d0b43d39aaa8aa6a7454d471af7d2fb75555458f9d66d96f54e4b51)
(br 168
(k 0 0 0x0)
(br 148
(k 6 13 0x61a14e32945d16b95967454957d1888a9de312b53b811ee7590f3ac92c2cf739d8e7798433275a2b6babac699869586b5a9e30cfd4b1ce75ccefb11)
(br 136
(k 7 15 0x505336448fa677d2e458c5c98669c3d2f7190f34e6652d338fde49c8e33092240d1f4cc8b1729bcfd9a40d2f36cb343cbf27ce34cd1f698459a6e347d8ec51de87861cad794bd371b6bcab70f71a8e16e9da8f0f3ae66296e33be3e9d11f4ac69b8c95a8e9daaca3a56bf122b9256c74deea0d3719730f47d473bcc74dedb15)
(k 8 16 0x539a71f4ccf71a6999ef0b2072518e42d3334cc328ead9ef2f8796b25681cccc309a9107a4899422c91b5986e328eac8f340d2f564d75a547bea9b4f8f88b25c81184c72464ac50d35997e8190b2b3032cc71bbc9f8f8eb35cc34e473a5eacc0caf2cc9f92de443d8e599ae47dde4f8c327e067b9d60c74dcb3b593ea3ab3755554d4ce16272c71ee6bacc4e54b03929229d1792b4bf53d374ed53498c7b58f731d02216c72cc9f3bd6e2f69ca9e4ebbd0b27d033dcc7a3856aeaaa8c4baaaa81a46b315)))))
(br 74
(br 136
(k 6 14 0xc31562aea5a7f3d3acdb63a9c294c1779ce79c7c6090ab4893215270c242a9eda58d5952d3f9eca431d5a5b5595055560c54558c21475596e4fc4d0f48c9b36ce740d8e20663b5c8726d82c5)
(br 132
(k 8 17 0x15a2852922673cf551186de43d1f48d13c089ec2ca793a72c709348d396395e75b0c8508fa7293aac7f256a7639ce47d1330d5e31d66d51ce6d9de75afc4f545556566d8c3a993d52dded32de50d47464c0d354152d69227553aa4ea2953297459e869986c0da4666dea0b1224d1f39f029383ae65436d51652c10249423c94a73184124e630e052713baace58e47cbf0c2a71e449a72a52cda60c4a114261518eb2845d18582c5)
(k 8 18 0x18e6112479053b0d5e2cda629d8ead0f339d4e8fb545996e6992b5049f639033dd46c513f53897a1e79a6ea74550b3dcd79d92b35c53a1d1530dce35d1521c9faa695b0e3e119a5a2a39cfcb7a96216a7398e73de2b2b0d7599375349879a3e6ba267343c959b727039aa2aaa7a479d4936d9ee638a7994c795c555e126629151dc9f53b1d534de06c110b43d8e9f87349d4b6d913778cca96beb1ccc93e6667ad5514b6b1abea96a0ca65628253b1d7d4ad378183a8bac32569d91e45abe2aa11ce75a2679a5685)))
(br 64
(br 129
(k 6 13 0x8ca16c70d739cc78cb14a13344652b4f4d73cd1f598913349b5593734c4daacc7538c736d3ac10acb149342d1f4f515608c55153d6b94f6998e3154ab9)
(br 92
(k 7 15 0x35c9b1fcab21675adc2853b314d76a94a245564bd6e425ceef127cc8c1142889ce93e667a948c12462a174651349162acc7b8d5718fe0cac1538c15a4266a79750b35d82269163f9c6312458a9f16643c833149b3acad1f65e8593e42d2b3adce1ce42984c51f54ac7)
(k 8 18 0x275110879af1159b4ca094ea792614a6d9564fcec5294e6b8ce288fb1f444e724e12c703694a3cc258ea1069c555a5ba9a4ac95adce30e39598e49ab61277b3429c9f639c6d50b753ca56691331ca55553a30922c504f9b6b724da623e73c25595043eeb493639aa36cb327c52a4495aa69d282c762c64275461d4ab24c49add061ae48c7ca7a564f5eee74451521c3dc9121d2e8aa4d663cc930e695bac959de69a9ecd1a61dc8a4f93a30a1c9113a9b926d7628d721cc716e59bdc4f92e244eb59956c51231532855a4487334d74790b1ae499ce75cac559d673bbc6bb1d4e1d66a9dc539d71142ca9a4d36c1)))
(br 98
(k 0 0 0x0)
(br 204
(br 129
(k 7 15 0x759c69ea2abf35c43d3a5692f9ea2ac327a8ab1c61b342fcd74ea2a4cd599e9663bd0f2b52b12b4eaf31f42cacc5422d1f1470bacaa697ad250cf58610b4e916311ae63a16512854a4f52573ae55109e88a8aae48f1354e638c730cea2e51522c7318e9b97e7523d262e4913acd716f24d2f9ea56c34e9b6c1)
(br 92
(k 7 16 0xeb3dd0b38cad1ae85a4e8fa8e4292e49c971ee93a1f3963891c7d6647d3e2151f77875d36229d24634ce348d533dcf318251b9d663dd0b284e74f861c7c53a7f1139dde0c4c1284f739d0b63cf49e9c63ad0b638f72fce34f5df790f33ac50b0cbf7796651d3e4458f15)
(k 8 17 0x1f4636d2dcb34957d1d410b6d294971b6a9ad2cd948cd3a96431ca318cf436ab427ca52ccef31cdb2ca742ccdb4e8930f4e75699a4113a911277b91f4ea161e675c9d4e958a722d0b4acdb1e93f31cdb2466dcf52b399364990b24c7ba16db4ad9a18e778d595c7c859ee8aa5653b9c4b8e68aa4cb2c11a10ad5bd2725edaa0ca5390f742d2763cf4da428a0ca54d668518e68a92e750e65d0ef31cdb5564e85a7a9593617d263ccef27b2b26ce63bd2b669b582a10ef304e331eb2bca6e5a4c1c6b021633ae52a9cfd3911f6186d99d66fa18e599b661a4ca3a6ea728e9bc5469a1ea3ccca3922e3b6a825055b51c99a2b3fba95758d154cc48d1f6195399d6541283812a69990f6dde67a18666b8c95a2691cf51f256759cea9cce9b11)))
(k 8 20 0x779b6a9d44d092b3ad0b50c61d4c712ccad9493f54cdb3bea36d6546053b3d494a096ed0aa3750ef2cce747c9f1512b55edb5f91338cdb638a0a72b4af2b5aac7ba2693b6c71dd59a36cc713a71a732b5bc6431d474e94166c0c31cdb4aedacaa4abaa7231e7aa10f729d8e47d25a991f4ad276a97914e3494251cdbc0db551496524a5535e551be866cfc48d4c94a7b2b4993b47c935f53a14e49a8ec754d7d81b0423e43d1f4ea2b69be9821c6beda6ea2f248a8e77c56da56d43654c1276a1a8e30d33a9db6522066da9689a668fa1e6bde463a2a77db67b11)))))))
(br 96
(br 132
(br 144
(k 7 14 0x9994f85b9d5728f1f065234cd285ce42ca131db61eec730c7bb6cd72770b3bc53e16e71ce6ba1661c7ceb8d2c29baea5095a4ade42ed4b4dcc7498b0df477d35339da4e24af7ab8eb658ef8fa744a97248942c5)
(br 64
(k 7 16 0x2cc9b7b92ec74fd4349d133ac75a86ef2164ac95a16b37ba266b8afa672b4ddd63ad0b25d276393b44489c7ddeb71eecb11348cc743e764ccbb88851956f76590f55d2624e51936cb2dc6985b6c7ba4e0ad85a4eb39f8a321e9d922b32ed192ad276d8eb49d8e2eca753ddee71ee85a3e4ed574451f4e9a6d5)
(br 74
(k 8 17 0x16e499b77927c6d9869d093b6ca4c5039f72395c4a1445b6216db18e47a4d236189d31d6e07b33aae50b6cb730d6b1b65ad8648d0b5bdb4618eb5b90b53db699a478d16e9f93f71948ef2de6e7518a859ee4da8a5b824d5e50b6c3bc9249ade529b974508826e472308b8a8275aa971a29415167a54cc74de222dcc35ad11516528d222605114fd8aa08b3a567526c38dc65247d1130af22bd114ed1f39eaa0c2a59772923e9da2839605715069ad5)
(k 8 15 0x1b6778c7959d4cd1860d2a1445b65b9de9d1d673ab46d9aa7395a59a445e5755f5613499a15542d8a949a44191e49869399d4cdcc84fe52a99271cc9bccac33d2f3755155546893d5d1f1564fa82cb0eb3bcd2a0e05112d287a4e88a6623e99e0465c9e7bad4e893d5caf1ab1f444e70d52cd8a9e93bad488c74fceb27ea99d6c339d5a6d2f21c4413a8b7a9745948ab308ab4acef27c7f1d46122830d14755d555368c71ee879df571df1f4441a5576d956cb4e83b9aa369d4444da9d2166d966c525d2231cc316663b9d5b71))))
(br 146
(k 8 15 0x17d40cc31867513b6dab4e714142d03545b67399a32a04911ee47d5a3bd1f4e89d4084da9e812bd8a4853526c3a95eb8a3e90ab503242819de55c87916cb4ec99937036d8ef61a744095e48b16b26928442f1a6e6a262856e542dd0251b16b20c3b09d48d19454d865c4f76dab6f2790cb6d9de9da3e32d865b847e7f712c25b8af10ae33546839181334bb36ee2a09b5512a3355082d2db3493fbe9b40924510b6d9a4611e72abecd55a2970b4cd2f48c39db69aa7f0f3bd1f40ca442d1f4ccb74e8f23085593e45628c71d735949221ee5698f2909f49966759765b9564db1502b9)
(br 160
(k 8 18 0x81a7673c2c62c44aa8c740cef4084e95a63dd53d39d0b3dc6ac54b2654594f57932cb739c42d0334c5485a7e5ba6f139a9cb5918e619819ea7eb08e7244c34fcafa2a56a68f71ce7bb6d571eec74bc739ee57a22ef0ab3bcf799b02ada8ea2b1b2b2eb3f27aa6aeb03cc88129a0eabb3deda9fd4cc75875a127333dc6194e4998d5e5337bdd449d142aedea998e97cf5cb192844f561634939269fa5e46986c6ac3151870b4a877a57815a50249d3f1a4a1b6832dee4adce63a5e9fc2ee260561635cb29)
(br 97
(br 148
(k 8 17 0xa296e8a99a5d8c28d0613bcbb46a8485a3e1dc8b309d45151a3bd1f4e95a452faa29263330f3cce756835d3f879d68f9e6739de695090f48d0b2ed2711f39ee345469b420895a9d0b3c8e20eea711ead21cc218e794989fa9693df4a1a66bc90f47d3b606d76d181b5cf4ea5ad8113e91a9650b033d2e3456a8b7565231ae73a4d114694524650b0265db58d0eb2867e65df6a224ccb4da54445de498e71514f559a7af73b14e5dbcc4eace53b2c39e9e6594e5daf72b878f336cef56ce7939d643cef9189d9d74f50d3f49c93b2e1627a9db62afaf2332de77dac73a4c4ff3aabd6456adecaab3518fcd43ad2349a4e235235d8ea539594a972e5)
(br 140
(k 6 10 0x25e57c553328b1f23e8a9814fd5f5e54d2767b890b2a8b2a3c856c551f2748f9ce91aee4229cc772d6431d2b4fc9d4a9cb11)
(k 8 18 0x13aa7ad73d15b1f42c2669d545154a8ee3888194e650934e98ebeaa672d3d3d2f2ad1dcea2e9224f515244776a8d8a2a269946b94e499b49a9d45790b31d564da342e3033bc8fcd52131d4e122a72ed369d1a67595e8790f6d9ce3ad2142ce763ab4e534d64bc9260d22299690a9c8d44d5314e499971514e3f92665c7c49ec30b4785392685de68a0e749ab31f23e9fa7650a570b639e427c959de9d857818ef999653a508f2153143712ec73a6638c0cef9e8efbc964ba6a8ef2750b2ed034689d15a4d94e3bc8d4eccc4ae3e99a069dc2c8a1a4831e4a18a85e44a8a979329369d18e738ee4993ead0654e86552c8357c719e8f22b493244798aa3415a95a763e3ca2a4509f40cef9e8c25d9a826c8d2b71a4d216418b7998ad20e3e48a742564da74d26a9223bd1a5bc56421271f13d3c95aa72edcab9)))
(br 153
(br 148
(k 6 11 0x2da4eb3254c49abceb4a89b3ad021370f2fee2db09f79a167593b55def3f08d2dca757aae40a7673bbc17255b9cf727f0b51efa1dfc1664779ce75dc68a172e73dc50bbd0fb6cac879deb8aa2e5)
(k 8 19 0x27c8d19a4da4cb8a22b71de819ca499968593754c9f9ded57589f2744f72ad54899a35436aac93a3e879ee539de9d1365588fc0d21354ef53a04196af2ac9b908da40a345c5b645642ad08d54ef23aa7ae5348b742c73a1662cdc569369ed4cf35916e2bc9311340a2a9f2de6e0ea911ce7ba3e81558bc9028ad651a1caab9e91133b592a262a2a4da048d09b40ab33da991f3dcef2dd3a27477a3e81a28e747c4aabdab192263ac79a7a176812858a8aa7e560a9ad6bb53d4b95a1693af2e734c91bdd662bd232fcd54ec46adc234615db9dde27c4513e24c6173a042aae754d1f40942ab27a22a2a8d818535594654f739a614659b9d4f779eebc9340bb739ee4d9a7555356d408f250b1477c564213e2c8c2b74e85db9c538fe409165da7cab06549d02b7285cab9))
(br 83
(br 106
(k 6 11 0x1215e4751114ea7abc847d3b215e4c734d6426d4b24de6759ce57c64a112b31c751852a254695093f29256309ee16675b15de5c52355642484ef8a9420e732a6e811651542d2117522b9)
(k 8 16 0x15a62ae5450af4a96672ca537095bacaf252874a8d21272950922135394ba62a42792ec819ca932b4915c90b4ad431729bc0d6f32c95a6eeb206858772b51f4652b488c52b5035c92b75a4d02e7159466c2a294f43e521e47f1cd032ed729b8ebbc848eb29daa21ee814ee329ed8545232a7cdc7ba228aa7a29e9e9ee812858a4eae49da3e3ad2723e93d3c4193ab99a9ca95943291425c86920d3b7979a7c7590e4d8bb478f342c73a16eb21c9b4091126d3a1350b18a8a915111e6699d68590b485ce81275724a4908c2b950adc348814a5d62065f9de694d99a508ad4f51520d224bd798c87ba1623e75dad15ba8bb3acf319d3f27d8a41a04a15e572ab))
(br 48
(k 6 14 0x2b44695b790eb4bd0b284935b84996e7ba174f6d877916a12b5cf2905c4752ee6b293954236ce731cbf569a44d9ca22d5a5d93b191719497634942d5171204933945d2856e739aab9172ab)
(br 188
(k 7 15 0x129578af26e1e77b6c3995e508d2e72e52313a569425caac75a163c93a2c972b721e91a6e90b5477aa62176747d1522b5311669bbd594a8ef3ad2342c91b6ee21ce499970b24663c7d1534c8fbdc94a74799ceb99a849c2cc52751f2e60642d35454ad908f740dcb4f)
(k 8 16 0x6d9ce5b9156a85faaccb2bc9b42cd3592162dd038f9538a9e48a8812ad8a4e8e78fc645b95665aa66d9aa75a17291ae57956274594a4815b9aab9075c6aa2a2a7a1a58a4e9aa39cc747c8aaa29ec2d373dc5b9e6c52748aa7ad515e4095a69396b249c50a2c9310f35d3a5788b3ad53499ee1d5732fc8132e16db08b286169e8db31d2b15e5f92a56a2d267b84fa548162b9c2bc97284fe204a1628814e8793a926b708a4d92a36b5449b96525451f2a28ad153d53436d3f40ea2b08f7456eaa6eb47baea8ac847bb963234c50c2cf724c4e85796e9ba2cbf499eef310b47ee27ba2a90b54e712703395734f)))))))))
(br 80
(br 92
(br 114
(k 4 7 0x6ba94bc9024f9f49d3cd33)
(br 64
(k 6 12 0x2145da7e355295198ea70bb62ccc3ad292eca32a98e8b18a45a6679266cd19a8a94e6a9f4605534fd99484aa3c863aae4d9d699e06532527a1e48594a9309)
(br 144
(k 6 11 0x5e58d5349d08d1e48bbc8c25e533529aa184cd14a6395e459e491628c32bcf74edc461833916c32bd762947d4558e1de8f9e66bb0cf72bd3a69)
(k 8 18 0x8b4cc0e58f3d0a3794549d13a69494538fa999aa89a465298647c9d4cc7593ac324652a5f4f778d5295163353e1aec339ca5818c31464597681cf440d0a3cde5291766a984cd0976196e9d2c852c0c9b92853a3466ce5291e4719ee5d916610b7468bb22c7d528c58f710f742d092e94a929110c24fa9e71c7c5993e4dc96f218643a12a7bbc34a129f0eb34a2ca51cec74958a2aabaa228d10a46b543e98e309a62a1a4a2afa928c42e94a790ef4cd253cd4a2e9865214f033ac1e4d728c911f48d0c48595bbc6392e8fa16e326c46add3b4907940d8e489ae3f8c239cd72dcc7538cd31d1618e9fca64a0ce3c9669f974488d6539269fa7a94a3586021094d248b0cb74e8899c77117130aed4b35))))
(br 132
(br 114
(k 6 12 0x1b6294932dd4171a7a538b74bca78f9cec716e539b655a4e75a8273b2c65aa29e8ab27e264bce787a3ed7)
(br 144
(k 7 20 0x32cc3334634c2268fa3ab1c5d94a4f95e6399ac5274a6ab6e313a62aeb2b0a9a7eab9b6c753ccb7ba166290b32d4f8f891aedc62acb736dae56a562dd2b4ee24174e3334cbbe8e3a698a56a57b91569392e56847b1c9f38c4798edb5d90b39d1f1cee348d86185961b68faeccb2b437936659b649a4656b0d3a690398f24ba4ec72ecea16ed71764b91a93b1ccb4e99a81)
(br 164
(k 6 10 0x2168798ea9c954138c18f79315552761f11066bbcb331d47718c756a9f1f2faa2863a836d294859d77d0d228a8375628859ee75df53b2b)
(br 74
(k 7 14 0xe730c35e1e7b9ce274c74a5432ae4e49d23a7b6c9386b9067724eaba736123f3d6387bcf561598c5a7d4c4e58e3ad8a42ceb61cfc73a522769793e94aeca72dd33314c33ba9eef14727c61c3d0b3dcebb0961157990b730ca234a229d0ea81aa85dca4511a49498e55e6442d5552d275856e558ea81b693d186349029d4a68b2b)
(k 8 17 0x2522dc8f3a94a658d25521456a7a52a44759de28cb332db636cef5ba74cd1b68593e47d0b2faa0a7471a52858eb3bd3b996183495a878fa7325cbea4b392829eaa656945505554f4692b4e6939119c92f99638692448b2bc9f31c9716e55ade31e4e4b9794f51158673996287bd4c4e9572b0ab638e748d0f6d85143d67996588d0ab24cef4dd8a5d669b4b792e44d234ed764e94e9384ea1e51893aeecf996d84e98ebb14bb6afaba88f9ae87d55572af45ccadc4bd3b51d5749d8eab0b0cf4752152fcca96561ce65b6ca8aae4f52955c975152727732c7a985ba86499ce275b6bb15673b1dde2de4baa24ea4ec79f82b6daa8a83292959a81)))))
(br 148
(k 6 10 0xb6a7b9929e538a724d6e2dcfa2748b295867918e669763ad1630ceb4e9a54558db1a4e6357d5267e61061b692b48efa93a7f33)
(br 156
(k 8 13 0x99de4952f24e9644bd861e681a7f718a8e72552799df443d864bed640d2fa792f664a7bc8d539e6635c95a6cf431d4e38d869f8c32dd3a99e348aa7a25e9f9ab5b45693552f26baaae5061a744bd86a7e35c629d4fa398d334779a47399b719997d2edee634639869d40e4a3dd0318697961538c371df6f21869da6ea394e999ef7d186999967b8d25bd562a31c9d38c93a2a4e9aa719333549da698d58525aa8e58b21)
(k 8 16 0xc509738d8642c9b6398a750f730d0b63a946195a7298e69053abc9d6585d29586668c322ca763c4447d3abea2a528c33549d2b4e5cc8c5454d54897d45461e64912c8a39c68fde53f0e361a82a7a7f1516e65a1e186e38fa744bd3f2bc9d355796188b3569ec524871a3f7927461c54f221ebb47cb730c5e492c521e8f9d69d1ce8fdf4d59986698e61df4c5187794954f4ac31579274d5ba8b99c6394aefa124f72167bde6daa6e251514f49492179beadac353d4d3dd2531712510eb294a333666538a6a5e5694b753369e5f64a3ea046194f639aa728d51ae77b0d3a18e61dd56d8a9a64349)))))
(br 92
(br 114
(br 64
(k 5 10 0x2067b93e4bda663a9c7196e5593e919cf091e652a7b4f0a7699ae4bd6e7995673ca533)
(br 72
(k 5 9 0x47d3a47d331f52671b0cf739c8f9ee2cc99ec447d3b61c267a0c6a3a9cf72ac539367bb9cc25d)
(br 85
(k 6 10 0x12f7192f4992149d4e4ccd77b91694a142ec934293e949a661861459a41c9ee25c8b1a4f730a527d)
(br 79
(k 6 15 0x38d3315469174a51f425d8675a4699a4f291fc47d0349d86798d79d92751d1375851103619c51649cbf998f6296129d3dc23ec34247b4eaeca7)
(br 91
(k 7 14 0x4ed1f2f27b95e5688f9ee794e8c53d23e26dc6999ee38cf31c7232ae699c7333acf7b89ce25c75936919ef712e984246312b6f29e8438fe853dc7331cc29392e10a93986310f6614e8e5290a325dde699e63f84290e4b93661719ee73a9424cf33ea72938c25295a4f5494cc4cdde699e71f49caf4e89d2b483294a34ccaf719ee51)
(k 8 19 0x1aea9854e46e33dcf34be9e12689b4cbb48c44d8e9ba7e5fa1e5d646e3848bf3dd3b2ce661e67b21e7b9e671a072f53a9443ceb49a462c2acc3ceb48e7662e0618e45a4c1ce56a5a9e3be464d5234be069d14b87ab645a8c4be06971df3b3ce3e40d3b09d95ab6a58f39dc7d4e25f1340d2714653a7656c7d235d8c718e3fa9287a3e43a74ad2fc7716b63a969f957879164197ea523e87ab29726c97a1eaca9dc613a45afc9b13a5da3c8f9d691a4ca321e4ed038fa4ea799849c3c52ed71f4ecaba7638d3b2ee3f3549d591de9d97675a4f234cc6053b5ee1e43c79d2ab242d2652c308f26d2921d4e7b92b40c5f18f0f4991f26d3b27abb3dc2ec9b30a9d4ae7))))))
(br 154
(br 146
(k 7 15 0x28cab25c712b48faae75a06578d21e4ad1aeb891a569642b58e3915b51ce37989f38d86579a4621243930265276aba06a515e693887322d811e66059f031c667a8f4b2064d95eab9d72728838b3c22c6f1ed9ea394439524c348a74812e23494f4fc6ba94288ba5d94acf39c2948bd0922ab818711f4bb2269da462b61649a9485adce7639026110b39cf33ad3b2754bc08c2b4a7f29)
(br 97
(k 8 16 0x33a7e9f2ac9b062ad29479a568faaa554819648f91e569a702164adcc84908f24d4a5915a4f9a4348f63e91b03188e32ec8d0ad189a6429d07798e89a3e9d38ccf108eb49d0320cad10656b1c41b4c8b14a56a8c6223e56a7471ac24d95aa7c54e7909e43c9665d0b4cf463936518fe56ca4f21af3b444399164bc7d272f29591b034e9c463877a429320c8fb1c1e4aea4c0d3a3889d5683d91e5248a9d2b4d20d25691e5fc7c718b2194e345a1656a4c7739c2ecaf0323ea5a1e94d254a17671bbcba6104fe2d5f1dcb320c8b2b67a8a93a91)
(k 8 18 0x17e59a9d2f13a4d95e0f645c0cf338d2314381a930b53b3c5862a42e529e95e0c28b2cd112054eb722a94915184ad33485a454eab1ae678ad94a7a42cc3cf4c3a1693a7f29484479033090b35e4288a754ea530e90922e70cf2453a5d8f26399a9f10348d0b26d476791f2bd6e3495647d4a39c8fa4e33ca52ae06579ce3124ea594bc0c442aca5818a5639ce6153de434d9e2bcad29c7f1ce5295a53b1c7995ed333d279485290656b1c81a16cf4e98949da59e8bfa8e5693685b3e2a1c467a0494a94888651bc699662dd9e639f4a2294e235c6b9365f9c6f334a743894e28cad29c62cdc085ba22444ad67a7467a1645cf438d6e3ccd342c9b2b59f15248bf0f697a16b71e681a16a50ad81a16cf39cc25c4812b285902cf20685a94e79089f1032353a9e95ecf39d234f)))
(br 64
(br 146
(k 7 15 0xcf244a525ca735ceb0cf294bbb4c0c89a06859d6c70cf3acd72166b9d6c7a4a07a11493327ba929fda47396e42d8e7b9ae75c84aa334322ec524774fb34622ed0313675b1cc23cca53c922c52a65c5619f9812b55918e9fdf69329)
(br 132
(k 7 13 0xe342c4fe169da86999d6e74ac2e95a66adc758d333cd73ae42638bb9ed454bdde0cf2de9a75c85aa3bdce1de71adccf294639d6e7c69843bceb35cab2965635ccf9f8ad294eb63895d1d0b54c75a173f50c639d6e7b6877c7ce755e8b290eb57dde294ab9596da9a7e54d3f3ace71ce85a4e75b1f333d)
(br 153
(k 7 16 0xb8b34a716ed31d6699032cc59b9cef5d981485495659a294e73c8cf35522c52a68582d65db9d1faaa76a6ee6423555339dde81921245a1a49848592619e87b8cef2dd9a4acef5d93b54dd64ad533bda71516b55ce74edde39d0b9f8f35ad5342cf739e5681cf449cd312f0f39cbb598e7959494ecb739ddf29)
(k 8 21 0x18aa52ac4d922498f655b3c3f99e699d685adc51b542ee1e7b9c6759271d69399e5bd5c5d90f1f4ece77791149d4b2ace33ccf724ceb39c73a76499d6ef598d3216eb3de7e0a58fb4cd72eccf39c759ce5db16423ad0b1d68599e7bc54699d67bb1475a167bca6922429e96643a16d339ceb28e062ed3e5650b216cf27c933ad8ea718e8796e51922484f739c739ef19524524f76a9565b93e6798f15116398e733cf743d2e63922c54a54e7d13f58cd394883354819df151ee8f9de73d7c4993e52b16d23e83be2a628fb69ba9039e953585195d69a4649799f111e71f1df232570b27a628c53ad163ec0ee21ce75984679ce35d6e5293ec516e7799eabaaaacac281c5642565715bc488cd5c491294fa26cc3752237d0ad5b99e1c6799a73b51daaaca8b1510bc08dc9e46791461beca6934f))))
(br 144
(br 52
(k 7 14 0xaf234c753c2f2a69251a3e9347909b295167798e31d5a1a64e58ea52b71a610ef4bcc72b2a3a5e53c0c5dc8d0b6792349cf742cbb246f34f881936a4a9c859df4f1a733216818bb4fc954a1ae8b26671a3eef23e85b1c529269f2772361a741ae9d2bc9b42cbb2b59e558af26cef6a93e6396b3ad0b4ed0310a0856349d554e53a56937590c2935f58715)
(br 48
(k 7 12 0x56b0c6b95a4eadc42aace70f7156ef3ceae30cf32ae3e15acf25e62b0cab818853dcc573dc41ddde51cf7639033dd0b458c723e91bbca3a670339ee2a51ee9193353cc339d23779534ed3351d2353e0640c8331c42d9e5b9869d1c48a488e41ca3eb89a66b99e0fa388f252937a123f711cea4ac291779748f9ce48a762e3574ed16d5)
(br 138
(k 6 12 0x1c73329cc3234274f73e90a4d8313c8b2388939ee85b3c859d693b0c93a16b746d642bc9123e85e557dacb547796e2b26badccf40e9e274932cc8d2458639)
(k 8 17 0x1468531c7798e328852e8c42e9c453a127b8aa4b98e698498c4ca38ac2a5159baa354f2e64dac25cd6126cf213e7129cf75681251a3c9ae56d66ea0c3caa129115eac9e4aa884d3503b88c3aca34186714291f39caf564f24519e6398630d1a30d09234cd488e71a4d00f669d64c32dcc74b916529f4420c64398e5289331ca5189f47230ce70e31255e519869f31c24a94e215eb739c519c49b0d75b98673884a4a7218a94f20f4491ec55246ac9943948b1448dc68588b4960624b710e5e640c3948c936180c4ebb8964395b8acadd0310a6bb0ccf18630d3e29a21679e430ccf34e3e9da065f54da49643ccd342d6e40c31678830c58639229495d40c6ea30ca7be8491c72a5d54f29e6be554d2c903c6a73591e677a9229e6b8c3466fb5981a563923e4948b81dc54a9d))))
(br 164
(br 148
(k 7 13 0x186b5a668a9e4deb4a43f3ad890b4acc31576b2949dc08c42894a568c75aca518e7592ec33cdb41864f9144f9d6859465d1884f98e56b0c8b2894a30d3351d79d2b037d3021e94a277a50f735f02b8b4ab34fcc097f7d18c945596e5286916349616a5638ba43c99db5de61)
(br 138
(k 7 14 0x1e446d643c8621e6da46c4461a66a784f98e5da16cf1164eb0cab189a41de4e95b3313ac3188e42ccbaa349f18b545547f1149218e6bab2c351c32add3a27ca330c5ba74fa0c52b53ac353cf25129e7b94e599863ad2b29f032ccfa911032fcef54c916199ea38779ee852b491558a3a66ef42cc71f56e61)
(br 48
(k 7 13 0x30ceb3cc3dc9b3ad6e79944ab1a4a516e34c9d3dc517424ecac618cf4eb8c918fbbc51e564bca7d4d478fc0c42d094e8bf3e94753c2b53f619cf1f3148f8beaeaa68c6570b528a539cc334b1c42d4a122cf26d3b39c4e8b2a52ae0725)
(k 8 16 0xa795a28c7c1a46526c8dba95a1e6fb111c614616889d6174799ce8d2acc3145111e6a55991f4cca57787d2acc32b449462a5818e40c539d8a5684a4a2568194a639863916b8fa16499a45296e63c945ccc4cac92124a734a9f1123e95a124398631c8727e9e27e4a513e877966931de67a3c8b31c212e2a514a6905299e7326d4b63a06513c84f9ee679f46795f0909f51cfb25216d521d22c518684885a8e51e067bd3ce32fc4bc67819ae7ba8e2ddc65f94428ab63e14a4e4a275b1c87a727b9d66b8af28936b32b24983ca4d3e3026b8c53952c0e4a31cd73148fa169ca665117e459d64694728adc3ea941e6faaac265625e9b8c357d5b87b8c71c7cbb2eaaad1cd3286cf16695ccc2ec8b678cf25ec3baaab033ae2230d229d))))
(br 184
(br 72
(k 6 14 0xa720659b0d0920677a2c15ecf2ac9f538de40cb361838a34ad45cf52508d678cf4253e0626561a746118692a12c51de2ecf742d1627cef628c2d5)
(br 48
(k 8 16 0x274c528dae4ba464db0c1ef1f22adcab1ae7ba94abb545d8b733d3a4b94a4d956146c335cd333c69916a71aa971464badeab18667956bb8fbbc52ca52ac9b518ab2149726d76e715a4d97689a162275742c215263e95b1f61889d5d0b1868595b1f1f56e0592b4bb71c7cd708f8494e92936f70c351e3f0f23e62c4d4a25c9b4aceb42dcec71ae42c1ec8a2ca74ad678a9a5e930ae9998b231758624d1951dce1069998a4555975314ab4cca32ec47a748b0bb51cae276ea999654b03)
(br 129
(k 8 15 0x9ca146923452a9e1147393e5594a578c54e093639464592e5de2d8633cbb99cf40c430d339ece50a0315395caf1cf3318699cf4f24cd1f0e54b792165d94e1c9f52516b14567ce516272cf92851c7925cf6a597645a16cf99888b3d4e29c189113c8e20c7024f5579c95c18dd4ab92e1891153ccd8624a8894f3919e5fa5e3e8f66188f1ed4e639ae3152a7427ca32acc318a720d2314e86723c5d28c7152861e64a230ce71ce45a94f2c5)
(br 99
(k 7 15 0x2b6e326ca993723136ef3dcbb44d0b27a4bcef9193f4f62614b9ea526797711878691f4ad2349d25cbb2469f9c687a26858f9237585691e51c7e16c30b9c248b30d2542d260f246a7a569cc978f884cad1326c8b3ad5e2346552cc38883918694a163142adc4961e8f9d64961651cf72b49b1764db0d0b95b9ca3a5e7784f976e38f9ae223294f61e495ee2753d8989f2ed8a30d25425cea5)
(br 119
(k 7 16 0x53d2316f812ad0929c4a6328793389d5c718a730e7a52caf4fd579499e15e314e44bc629d25d8a4ad2f43d771114e4cca722c6aa15462969193ec31e67ba9616e3b9ee734f8cf33062a74253a29d5e4b9094f49d30ca74cd771f0d527e665296b2ad09578f366893234855db9c4ce2638cb6ca4af9873d33c61aed75888bb1865db8ca715f61a666acacafa673d8f8bb335ce59)
(k 8 18 0xd748c34c973156f0f42c354c554eaef7099b4cc55b9c65f986558f751a964b9771f1aa55a1e5babc47d570f342c8b5f9866bcac3ce5711222eb4e8e32dcc31e4eb35cf7519ce5bceb2742dceb3ea7a7b95a4e8f32b5789d4444e9d6579ae859ee7398b2b4952e1453e91a92ca5793159a3acf742c99b9d769f2663367ea99d65d895a46999c6699e67ba74799aaa325cbb8f8eb3ccd71e675cfd538884db3d114fc4fcac38b555e256af28ca52edceb3))))))
(k 8 16 0x19e9d4553f14dc58d341a7ec313e599a7334245654d4452b51488a3430d0a1dcef4795a694e84294a5193a290c348eb2a2b02aae54aca4688879a1673d655381cce7a0d2c327c618e44fb562a22273b1c7393d54e22ef0c34e93d5293d2e85293a6928c7303bca12310fa2e95a0a52b4e36199f3d454f22dc5d6228592b5ad3f20e3ec30ad4f58641c0c9596677856b0ccf51e07334e9110f6126694418e6ba8e7ba94392dcad4fc819a42b4d7819453b2529a2be41966c3207334267a9286724a849453a91)))))))
(br 132
(k 8 15 0x951ca4092b8d1569b89752c8572872d352a5f575a48bb39503510c372a9290a167b9024a89524d76751114a94d585ca40cf4524d749e3e6d9134bd274e6224995e3bc93216cf2bd1f35d276188fa224995f6f0da4a90f3dd2fa4ce46b99e909ee8fa17275f91f4ed112543b93e3e94a3487348c9f295024a9ec445b68f5da745d872afd4a0e52ce1e53976e33ad86274919514f5111a49d87a4e40b952167951395cead095a42a4aecea36ea25251127693a3ea4a22bb176af1c675b0ccf4eb5488a3eab8bb5784f9ef2b3ad0b36daa3bcb3276db12b4ed3e6db54da36c2cc8771a5ea9a166da953727475b569230cdb2ead5296421496da3c524d29d4dc959b688a76a4a42d52952ac5)
(k 8 19 0x1773d34c9d454ad354664618bb2ae55414e89d53d8a8aa544e8af39d4f6295a6d176810a707d124d52353ebf26ea9a3e77aecb34e89d529152755a6696428cb329d8a5693a4f46199e5993e3e95a9d2c86daec73a9ec5408c5334da0cf30efa9e902c529a9d4ac6415a694e8ea19e71a3e9d5b632e519e0cf38d1fac95993a75156199a794d452aaa3c95a54cab0f2a7ab62a6a843d86e31865fc554721ecf47c19e61c3eea75cccbab5440cc24fdf53a2ecaf29d415d481d35555f4d509d355865d5531676d0c24edf4d599a9e4962d24a99aeb79534a8b2a4853edee32b2a9a56d686ac3d5319a56b9ee2684a993e9d35693332e315be899e6430f0e3bcc5356d64be9e40cab54e6659dc54d9e8d51aabed254faa829452274cd2c8a3aa6b7b9e67715571b39))))))))
(br 88
(br 144
(br 157
(br 143
(k 7 16 0x2a4c11227199a25789448cb53c89648891e6c0b5261b8d4f4ad735d30a7192b3cd47aeda430f0a176b930c718a530da67be16bb2912b39e9e15f894a4a99c72b352f30f7305335d966a799661a1679b26bb6d064e075253ed230f122a4c33270b4d2baa7ad632d4f61922998ab3dd0b32d4f30d1b64d44619de4f9a68b9c6a78ef38cc353ea319)
(br 140
(k 6 13 0xeb34c77aec3368261a46e30d332c779a7251971753ec2d4b4239cef53d17b4d1ca0adb152da66a73331e6a794f30e0691861e2d4f2cddf51)
(br 155
(k 8 18 0x31292b24b93043275238d251dead94e8a9ee79a4ac95c9152cc5f572af997a91de53a36659e651a2aad9eec9c08a7bdce3457135d0c532cbb337123dd927997271db44958a8b8c545c29d5e599768bea572196539e7472baa794ef764d84b08eb19653bdcef15e53b8c60ac6f3ae8719e75dc38959caeb3bcf7a7ca4d487bab692a2b894487b9e64fd74779e67bdb65272d041e6539967bb243e98a5299b295b6ba1eec9a7a8351)
(br 146
(k 7 13 0x68415b5cd7703a93bc2bcef53ebb890efaeb24718b954e567999238cd357caf4fcef3de6b69073a9e8bda616305ee34ce33ceb6a38d338cb340d5b5c8ef64d842e4ab7ba66a99c681ab7390692b55bb48712255256e7341)
(k 8 20 0xf79c8d338e8f5d2ba94da49cb134d5043e92266d44599474e6068b9ef610f734e5271db45a51229c44a47473dec2a89612e75d9c9274be52584d556cb38b986252b19eebaaa2b6dacad99a61c5d5aa0894d1cf7a7829cf3aee843969eae9765b68261da4a919a629865da8329206a0ce5c7432d61c69fad36ba687bab74d676723dcb357ca3adeef40ce339ec23dd271ee8aaa6948b0adaf734eae0d528cfa52972f734e8e81a4eaf05b5a9579f4a52e5ef6f1a63dcb756d723dca9244b48fa54d1daa14e79ab74755cd3948699767d71bbc73929579a63dcaf53aa72f252a9b535fae8af1c665852da4b0adab94a5392dda6f7103a3b9c28ed339cb7b48d391abeefa78e32bd0349c2bcd32ed57948bb71a4eef25252b9d861ce66986e31cf53274d51de4f8af3ccb7bbcf739edb294e6832b)))))
(br 117
(br 136
(k 7 14 0x129535335042a65bd3ed25cd1dce51d3950533939472734f2529cb0c7193a6ad065f2b28ea89295d56d5355552ca3a734391ab616e4bd3e5e2fca7574bb30d4153e4e5545ca529cd744bcb756d7e60d3c97a72a6a7e93b0d4195bbd17)
(br 129
(k 7 13 0x141a3a66afa5e4bd2330e9eef39c649169c8ad39d3956c5792e65d1e9e54539999792a539a094f372b6999c653d3349ca732e8ea0cac29ea0afca79b853cdd434ad4d73943505695854d93c645045694ea5ccd5b51e6f17)
(br 101
(k 8 19 0x8723c2ee6ea1a362675f294bf0998fa6f50cbf29f1f4f95b9caf0a7b9caf9584ae675f5ae6eb710e5b94f7397e5794e8d8b72be66a19291297396e5395ea932434d6e6693754dce57d3e574716b999662668acadcea3c9c57d6d9588b29c8f1825393aa0aa2bf9b84594e7f23e4ef320e23d2993b0c274a7355394a656129a0d1c94ada52cbfa9ccca78393351d2993a7c1522b516bf24eb3a56b716eaf9bc8c54d5b52e669c9392bcad9b93356e3317)
(br 115
(k 8 17 0x2722e55e5b93e5d9470720c9ba6c394f39bacea72669ca525cac253853916a94a44894b392e66ebf30cb31613956e57946a9986395512a73314f479bd3c94a724a44fa9c94d043954f4f4e60e61d0c29c8b5f9825d96e5753953e66244f35b4cd27cbba89374cd278ac64a094e16d8cd0454d346a96f399994f50d3329e99aa6a1db415f4f52d615bd7461a66aedf65253d4b297395562a53cd52824ea9f69169a79763ceba99a832913e72ae68f2b)
(k 8 17 0xb73dcb345c4fc62aab3969956a991e618ad23d6e4f977072a679a468bc642b4f35b977371475b96641cb354d872b0ef4798aa18b72aee648c872dcab2ec5b87b2dd9269a7c48a32948d29513e7996e44aa4fa19cd52dcc11724bb943060e9f2a4de3bd3f41c46aa420cab6292321d2b5f93e649e65bc544796e79a5d1648cf35392b2ec95c1d1b4fc9c9cb2f618a3a66a9c1cb9cdd198b91750464a72948915cc1c549ca6487139573372529c9526488d315732bc0abc83a56a79668b9862e4c3256cd2254e30c9d2ed6e2acb34acbb2dd3e154b727475254c522ac922e97b0cbb5794145c998c3157179ca52a0c1caaa9ec4af2b6aba3ce5245cb72bce59ca8253cdc2bce522cb328d9241d9a41d2761caf02a1)))))
(br 147
(br 131
(k 6 10 0x2fc5199a5d95ec342c61d5c9194e61b3c85a5261a7f1f16b13f53998a6a53335061614a66a33334a454d5b536673991986cb)
(br 133
(k 6 13 0x32ce7286aaa9cd52f52c79d1c30cb3b7aa650d0432cbfa3a7ea0cad2929ea6aaaa3a96554a73ccab30e7f1f)
(br 129
(k 7 15 0x14f4d4a7aa655cb329cef50d4f1536a55f5d9c95d4e6829a92b53d53a6ccc29cd59ca9a7786495ab1a72cfa1a6e95d6c504ef29c9ba18a750596ada9e1175d4cd4f32ca7506574715353c559aa4eaa652cccc3a6a6e53d4d9a95d534d553e8f1f)
(k 8 19 0x8b495414e4a3a668fb9c55a6e9ca829988aa3f2b73aec22252ad6a6d0dce1aaa78ab99a2ae795a3ebf29c4cd297394eb32dc4aca6ade9aa9ea0bbe662725fd0d334d6b62c2a0a7343949293be3ec30a7c451f6195ecf1129995a1ce5bccc5794e5ba83479585d9866796eaf39cb38c83bcb7204a96499f472a7339285399e88cce6e30c7d4cd412baa0cde5254d692a7432a66a8a733cd52debb474fd290a744d363ef30a6abaa7a6f110a72fcc3a193699a9eaf465df2311f10294b34c3999252ccc3a193347c559ab479586aaa73351cb696e52c6499a8653ac2a3a83250cd99cdca1a8ea6c7d2979a46cb055abca194254ca155b9ca72dcb347e5628253cdc9996e9fc7d25799374951f23292ccc6aa9ab0aa6314a52868f2b1732fd163ea4a53d0d962be46f70a1a33234cdde738f72dccd65a4b17))))
(br 97
(k 8 17 0x11777d8c27f694cc4fd17292e4c92c239e86adce45794323b1c1c2f691947297796615e73972b7c1c8aa9a9995b4cce75c956a0bbc8db8d0bb1cac83a2e79a5e50917779672522e73a8222cef3cd4b4aca1ab697a9659c6d2345ec719073a3657caec7030348e734ca341d72bc9355e55d94a3279a076339c7c45899c1d3a608b1c1d5e51a068bb2c26b1f94ac2172aac7d2367942659922b49125d554e4c98392b738ad325614ac8bce60622e95dbc81903244e7519a672ae422e5683a669789d519a641d2357ca5de2729d236cd1229ca5c95a5e9c9ca48abdc74f)
(br 92
(k 8 19 0x33cb741c4663e919a64ad394bd231bdde6796e4adcf5d2564d54d8fa325f54d47e0f331de73a1683c5c57ac267a728b96e2860f2523e85a0e94a062249139c9f40d4e112aaa6fa9465299989b9ce77d56f22674b50cbccdd29ae869d75558b95b6d1ee5f9de0b755e0e7ba56d32fc9f16e4f99a6292fabb8cabbbcb34985b93583b4cbf12fc7ad628e6aa38a33949d5bb8c8bbde3e12e4f9ca4eb8d420cf48d1672b8d1734d1b5791f4bd3914657bbd1788826d5e4ebbd1f12f77a4a8fa16d32fd171a6b08b0ea466de66a2b6d39c95ecf8189d3341c64da8e53c2d036694a4ea8c29c9b95a2eb5946af395cf4f)
(br 82
(k 6 16 0x10326e7ba0ecb34c5da4622d174e52b27c4e5162bd524fc1d962365db3e065985196e5496664c6d2b859a61519ba569ccccb0a7e9cc95e615e8f779021971f41c57a3eef3ce52cd)
(br 102
(br 167
(k 7 14 0x54d4d99a36cb1538f9970b4ac8d9969ba5703252d315e23e37a7c9323e83da58948d1247e5213ecb4ad3f48c9313eaf54a72e31168f91f65a2e38c8151d332dc4cd3583a3f2985899aa70b9595e4dd194ae06e705a68e95a25391665392eaba7ea912e9fa4c49abd23718d32ce52ef)
(k 8 19 0xf32bca1b9cb734cef27ea38576db292a555325039b963576868b05b5574aebb372bb472c73f50d17194e48fada9ba065763277a1697a73791434fec7072faae871a2eaaa3a6a3e9470fb794d5523bd9213741ea36d4d6521c669c1cb34ac95bbe7234c9cb8cef5b633332da94a724b8abadf692a5294e5de1529ca5ef32bc5b4814495b1b11259997039b84a5ce778892cd6e88db5554e5479596d8cd041e669a8e9f3263e47caf40d396789ba7e41aae9995ea3a329cb8d6f5852b778a3b2cd38391b34d6f250cb23e0e7189f738c981891b8c8f77a82a726e2ed194e5ce698a95a519659df17))
(k 7 14 0xcf1aa4e88b28dce8f99e47c0cf709348e5628f2b5ac9b0a92853995cbd23628d52a56e24654a2d9ee323e2a73348e0e7b93733c8350d2547cf741e2ecb256355de44897605034e5c632d1f94b4c958ea418fa33d168b8cf818e324cb733d5264c6c33c8f81a3669823e72892a5c691))))))))
(br 148
(br 114
(k 8 19 0x16488a4669acd4104cae44a926c38799e97a4655e16779ce3cc8db9cbf3bd23939d63acd338cef43e760eb3591f235055f3d236859634ec9ca82bec9d4a3be8a38cef2bd73431ce8591148dd63cce72ed419dac61ce7b9734f504879ce57d153bb3873b0cd33acf717e7ba94b959869504a52e49d95e979df45a1cac264a74cd43294af938bb3dcaf39ce39d8c92869dc8dd629d333acaf264e75ca8337034cf7a7a2c699ee5fa9c17f5d4594eafa28a72bce39d9327390f1a65195e45a86f31434b95ee339c14a9a99291e053d389655753dd48a9a4d6f2fd43bcaa213242d5bc08a334cef39edf951dcbbc8d1442cee3cd6eab92b73d8c2555e1675d4d5654f4935156e4b94e73ced861767195a5fa2c799c62edde73b0c34d5a5fa9caf13a27586aea657216e539325cbcc5cc2cbf17e73a86bb30a5397ea1b0e4f1f)
(br 84
(br 146
(k 6 13 0x9a992ae9f4a50adde5572254f9a87ba86a3b2cf341e565c5639f92b42d53a09decd2ec9f96611b812247d3255e1de79993694e5814d4e091259d7541669694f5395054b3b)
(br 154
(k 6 11 0x3af023ad0bb8b0a7122527334a794f958b8d153b5a6865c63f9114f49e0e2bc64a8ecd19ea58f9819bde43488b529333d)
(br 188
(k 5 10 0x47d4132ce70a1a3ef32acbb578af47d4a38cb366857a972349dd6ef)
(br 102
(k 7 15 0xb2b896bb6a6627675cacef47c8f8b36dae92b49cefa0f0421e75a474f778b739c9b0faaf2accb2cca5958e72bccb8384cd9438ce733e7e658f732ce795d3ca78fa83910de8f996458c8d94a0a8f6d57465964fa53a244aed2aeadac6a8e1ee659675db896d5758da099319)
(k 8 17 0xc932c464cb23e9e20e778cbc8d3d41b693a46867bcce332ca39933b3e895a367164541c0855bbc38d333bd07918debf2dcbb23ea1b2ca0b3c4651b3e8f267996c9a2abc3cd079f879976af7799727082648f25c541574993692a2fc47abcc932e8a166a7a472b3bf021076496eaf16e9d976e711b48e56cb3e85f93f2b2ecef0e22ce14659773d2765d93e65c64d2eb0ef3228c8f244a2f2a27e8bd8a7232cbf3083accf41cef4669f45615393e8778b22e32b3ef04779814e5713ea7a712e319226ba2db91605712e2c09129dd7539998f733d0b3be82a5)))))
(br 89
(k 8 19 0x176ef39c7b97e4f61e2fcd32ee3e7794e34d373cce32ecef9da94798fe679ce77853cfad97b92e468539370f3dcef699455d8c0964739de929a65ddc5354e932b90a29265d9972b4d44595aa7a4b1f24685a3f3f7b9a60ad49a3ef77191f4459e1162574f92bdccf0959f6baa7af292c7de64dc65a772b1e66599e69c94a7a6e97a7667a9e1e3cc9743cbb12591a5e87a6653a848cced1f77b349c8978795a2a70f2fca77990f6589d6791f25d351164a93a4ba5e60a8a4f6770f4cdce4544ed1f878fe9d335dec3061bcd3f2fca78f91f8591954d3973a1e39ca79e84e92e609771128450de64b97637a7640a66a0b9c61c7dde39cf7264ef4cd399ac9c13a60d3d3f95a162768acacf32ed399b861a832b256e797888cae3629d354e64e27ea139d3532dee4d49f8fa93c457e24e5dc45deeb)
(br 74
(br 149
(k 8 16 0x32cd33146aa864c94ea0837b14a0a6a73a73432842aadac0a6b1fa78c54e49d264d921e83a82cb4d4bf2ecfa2ec6b1766596e7d50caeade4ba0e659825b9771f1965d9dea1a2abc38cef39c833ccb75790721ca72dda65d91f50d82176a5e55811ce839e67d50438942b5b529ea465ba33454e8bb8593544473add2ec31073dc933ccef14ed32fc4597e699255e3092e6c9335d96342cef61a94528e729d07618bf1aa658aaaf2ec5158699a74fa1cf4f1ce65b0cbb4ce8632c9925c4bb0cbb5085b9de5fa2c8ca2a9ea469c892af232973058aeb)
(k 8 15 0x799a6af49ceb0c12fc9b2acd32ed5e15e67bccbb93848e9e9ea3f0f1fc4561eaf29e88a86c134c88926bb618bb528af274d33049f30c5792e5f9a688ce4bb75bbc50c7d659a60fa5d93a99b2cd33bcc19d82bcc134e9f0f216bb20ea1ce45d8bb294b72bcd355e3ea1d8d862b656ca753f23071766c95e1c70f2b4bb61c7cb4ae260ac6bcd0e8a32cc139cef27a839debb20e9cb0d339390715e7399688d0d63186939773d4ddd735))
(br 119
(br 117
(k 7 16 0x20d19246a39ac30d1630d07518fe4e9567d15691b148f26695a8ebb13750e468ccec28cb9aea7e99a7626ea8d74fa4dd2b6291ea19339c89b9f430c7d20e56a9b148f0da9ad0e2a1f48f4ee32af093b0e2a53c578fe4ecad3791a842a2699835d4fd4ba3a7228cc329c354b9aeada7d18743286564f54f2065e2051953e4f11)
(br 147
(k 7 17 0x13e14f50e468899252a2c274da7b26de69aabc79a66cf08b265355055e67aacbf2229ea466488397f4347d194f7322769ea964ebcd0f1615793b39c294a272a7abca3306ba53d3d47e6ac308a9835d505e628799614a52735d4d58654d3b304af6155d4d666bb)
(br 167
(k 7 15 0x13aaf33c22d0f6693a6794e6097e1171526ca19426d13944519545793e89328ca5629435d2564d91a50a8652a464edc55ef31aa5198a5b99e8897e48c5096e21d8b2b4ec9b57b8c50e5691a0e1432b4ee1e3f871a2c7f668e720e73a754614262a864e9472b1924e9428cced5e60b0c2e4874984bae6764ec492758624d4a4d829cc362cac7b26d5ed3)
(k 8 16 0x5e49fa6ebce656123e9993f56d3391d749fa877120541272a594a29d0250e6a27aaf29cabab697b8c55d3d2655eab30427a55ae4c13363e4db4c498c93eaeeba1768ca5ecd3144db4ca1b064a2ae2a72b41e728cabd4b23ed30d38fa0ebb1a68fa96a89829ec3d86192aec955b5456d46666a0cec38cd326caf2954e4550f48d396184ad864b965439982e6caabe456752d3d50c2ed871fb88abcad1f50d5b10f47c69cad8699e45799a8bb34c45b8cc31124cc7130ca5164a1cecac8f8af91cf44ace7d894b19ae864982a7232a1ccd02103192852f4ee8345))))
(br 154
(k 8 17 0x26e8fa8642ef273a669f19628caf7396354467abdc65f8af2fda634d370cd34e1e5ba3ee33dc6697e57b9e574f10f56cc158c9f6595627d335d92b58d434cca3739724fd6347cced754f29d33545c647c9b50da73b29e5e4659ce69d3c994eca78f979a1845a94e72bc38cf739e9eadad39195d147199632cb746d1f7394583b0c5e60e9e89f4cc30c812ec4f94f8b3ea86e72664fc1d3795bac65a767b9ce75a6727)
(br 64
(k 7 16 0x18a69cac43d0719669d165662a94cf10f3de6ea195d4963e839a650ca338d111e67b942a1c951f1e6659ee7d34c32cbb57d1b73a86699ee5763e83a2e56cd10f699e65d9c63dc5192e62b8c5194ee724a53b3cbb4fae47b9a683895a16e723ce33dd0729d3eeb14e839d727)
(br 149
(br 117
(k 6 11 0x5cabc9b32c6592e5b94e57b9d4327ef715e9fc1c5ba463e92ea198abf05f9967d286ba17ee73de66539993053b32d43a0a0e9f)
(br 54
(k 6 11 0x62b8cd3176699ce71cecbf0bf324d32855f450a3a7cc97b8f746d6e574a78fa1e8389351d1173b3428d43699e63360e29e8fa4d112ddcec3)
(k 8 20 0x334e727ca18712958a39cfa50a3f4f13dc08cd64d81454636d13e1f6da39d1f27f2247d430cdc7a46be993911869fa8eb593f3d22d147386b1e645b14a1176649e65f9ce7d2355e2ec5d9a6312fd4a26645b8d6346d0f3dcab2fcbb34ce75c8a747c992228596e649f4445ce6987d285ee6c63e8b66844b348d1967396e5d97e5ca32649f4a51ce5b992a1a28e332cf310ee761d74ae88950d912748a14558d175d669392855d61e64739a643cf71164eb9cd3578bb38ce70e738d8a468e342ce73ed747ba5ea59d8f339c9ca3e9d92e5da870761e147191f699ce13ecb25cd3324bf0bb4596daeae68a43cf741cbb32ce3504e79d8a2c1ccb38cf314f2651f315268896ee76191f1f543071996b19a781ae8751927db8a7d9a59)))
(k 6 13 0x2e5ce67c2caf15d8fa6ea1a6692a825597ef30936690b116a3926cd295462dca54b90f48c9b2ad5e354c555d4129e76e30cd2be3e5fa86d320ea1a7aeb)))))))))
(br 160
(br 140
(br 102
(k 7 15 0x49a237554547585391173beeaa8e65455b43dcd316e52a7e56665454de2e4dc56dce52cae063dcb759903316b394ae32067395e8f2cddf5d13e59a0624d47294b78b87d2cca50d28f53ddeb6dc42da77cad393691a488fa6793e46d45378739975d40c8ba37794958d1ce65db68e28a691c4615296ea9)
(br 97
(k 6 13 0x2cd0713fa2c5c8da57033bc45c59818e745cb725d6677dc44ad9952a4e9ea2ac6ac2caada3bcb74fd174ae8a9513950d134ad27a996e2ce36b0857bbcb371869ccd1b4ad3f49e8b5d)
(br 157
(k 6 10 0x4fcef4ad391ce5ba7e839a62c2c12ddde34cc532f828110332d8da8860d14c5636c2b6a5451582629965147d5b93f40d393bd4aa9)
(br 162
(k 7 14 0xcf4cd4b4dcb39d72719e3bc679374732e668da6e0cb54e668b59cbcadaaed1e4f031eea99e689a3632cf393acca5adc5fccb99a4e3ac932bab0a96722b6b1c0ca7b4e8e24e59b2cd92bd6f170baccec656a068da4ea3cfc4095e548e740c79b64779cf4727ea99cee3c58759e6af1d6e740ece17671b9d03599972b)
(br 82
(k 6 12 0x8dc0d9e40d2b65966699df130ef40cb240d022fca32eccb2dd52574a926f9d58672eb19e6595a39cb733cef9ba8e478b38d8953aec2314eb152cb40961495474f53b27)
(k 8 16 0x40d172072b3bc659aa5baa4b2838cd577a2e8da57653e8bf33d0712659982ef26f173575226f0322e9f9831125679b64a3a22499de959e6afca8779c68dd94719e677953955b9174ad971312b7391a8195e8882dd7651b9d571765fa72a6abb1113e45a2aaf40ca93e888afc95b2c1ecbf2665679a72b5b14d23148134c629a677976935ac5355d60ac25fc4522eb2ea1ce539b25799667e3c9f9deb39d66c983112c2aeaf3471e6b72b72a18a146e72bd0346cfb6562451e0677de53f11b73a0665d74c1d4862dac8120747199b2c446098a678f33bceb888ef40e8f9548c9c54db1544579b2a9b1ad8aa37125e8b9df5d0faa932e264fd1722281a2e65d7457a0665dc4b28faa97586f23c811b35d102a9317472dd79103673564f6d))))))
(br 136
(k 8 18 0x4f5134dccd49c5f9a6628d33e93566de42f313574e553e5e51d654564e0d267c4e6a28ec58e5575c76d354a3ab662d86576906096e61c9ccd53dce65a76698cd4ede62669599aa7b9ccb4ec6699e9fbce6e53d374ee7a4bc51d3367aa65fa57034dcf3899032fd1371b6425f5b8991b4bd4f9e8959ba2a93955a882b72bb68a3cad8b595154ef3b5d28735b4937544e326e528d2950a592ecf22cbf304ef45d5589a7a9ba9e93cd6f28926a4aaba95899caea6b792f5bd2b53dde15d3365f1354ce50c57799a73cad43719912555d6a979554e53366f39)
(br 156
(k 6 9 0x26e9395350e0654d614dd9e83c4cb0aa66456195a0e9bc5c9ac5438cb0a94cd2466a1c666de55325)
(br 108
(k 8 21 0x26a72a768197f371ce0f740a5e9badccb38c73c6d9a32cd35797e2beb0a7ea1b9d0b618b739cc39dcac9d95e95a8f3d25661a5f0710b599465dac6a9a769999679a06186e7176659862ad6d5fc2e569e95330e864ad3f30e0f2713b818699ee73a9432dee69abc529a665b0e5615f454ec9d88f2754a5bb0e0e4ecaf9b873cad9b1717e5192b8392f545334dd3f41d9e28e99b3d374ac95926bf8191740d914d5792576146ca39366595eab69881afcb741dc616ea3cfd2b79c4c9a8bf8191b45d3b44ccb40e6e24e57a2f812467a5848144d2783c542cb0250a6ebcac26693f40caaa7e95a4e89f050210354ef3272bd135849390289ac2a5244cd9a8690de5ba8e7d20667976a51269aa44cd2055325)
(k 8 14 0x42d172b23689c0ca3af3173bd2519533545bc8715e4ef9ecd4e5145334de15e8b40ccd498cd3bd6e4a99d9a893a26692263bebb6d514cd27b35b4a4a0cd8ba079906966b3a32caf3be8b35256f2890bcc0caf9a847164da6293a2355d254b35e53511ae5a2851d032c9b48d1d4e549535488779b53566a64368eb2fc45dd685936cb3bc75b9c36a2a38abe8a9289b49449d3540d133bc8992725bc9026d0bf32cb238a74d22f2449b444a359aa9)))))
(br 136
(br 114
(k 8 18 0x302c8d7569153898eb29e86a7de424ea7a96f2c88d92648911347ce3ccaeaa5de569b6a7623e59db48f4d5915e7022648f4d5234d29e899329a8899334dbccdc22ea9986a7c4ce39aa7e9d95b51c38db264d365645d3b9bd8436499327025a4ebb69223244494246954a79ce758c3719a4c4aba4c9d6ada466b5525e9fa769a89d54e66267132df4f1c64e94e64cee3e4ee6eb0d4456c994cd79559422b67b4793371a9e9b867a2ea79c7131b2779c68bcac8b93337c0a864ac93cdd4b39)
(br 64
(k 7 14 0xcd95d1d6538d1f22650d1f8b991ae94f3524e7193589d555122e819364ad3f40ccf5453545d9a4d5179389eb3cd33cce389b648b9173be264bcb71f5175854d3bd2b758ef3acc593c6495a1e43d275da7e6999e758d33ae2e34d4f315de0aa234cf39db256e443be7675e04aed846c9de75d3cc59e8cd2b4d49b361333919a9174d55d1e54f366aab9)
(br 74
(k 8 17 0x4ad3f555151de6193b71a2a8fcd48b9172ed2b48ccb2c6e340cf36190345e760ab30dce87caccf4fd0326f3545e4e17e95c0cf389b64cca7e3bd1f51eba4ad3b2eceb0aa8bada312764b95e8baba9fb649fafa61274c10c3cca469a276a7a6eef28f3fa8c6430861314af2f2552488b9df1329c4e91e71b0cb275867d3c8999e9dccc87a4e4ba86c3206779871708f3555ea722ec0bad3f34889a566aa6ebb0550f4711cabc4d543bca2aceaaa9d0a8b570b1936a4eb64faae8d5274a6aaabeea4c497d45ebb1948887d4ccf38c93cdd4b39312a6ac28bad2a88af3ad0f17675a1f174cca7304aa9c86d354579d66a8c539348a8a7253abc45aed4a1d6799c653e2462ce5228917e5b87d22449092a8b0d5e0d23eb0db26287595f1b5b4ef4dd8299)
(br 154
(k 8 17 0x29e5da7613d998a1d862e61a9ecf19e8bb2c1c9224fafe2630d4795a6f032765bc1f4ad26d3e45966ab0b722cad8ba0697966b915d4fe2f6146e26d3093d6ca724f1f19193ccd4795a869ba7a4accb4e69ee726e95ac22cd396188196f2b13e59c7e9e1334ad4b69a7cc322e2647e76e31475f96e2ecb356d6153e2e1728da87151728193aa7d1c9ccce5625e5bb24b0a3659de445caf45966b99e8cd71bac679322b49115a48c5c8d1f4a7122995584fc5c994e92b4fca5a7f1325659a3e51c9cba94e69ced7227ac9062b94558616954d5d2468ea8c4d154ae721a72b47ccf30dc69b9474555113acf3053738e9eef)
(br 54
(k 8 17 0x25e918bb3cccb9ba76879870322687a9e6aac27393b47e329bcfc9fa7630d4f3549d978999bbbc67af2648e377a0640cef099325564ea6f17899532cce72a664b0cef38e9e24489324992a31927464d867619244a331739c97a56ef75cf41f5a9266ca2ac2ecaf3eb02d519a59a1ee3199558af6a9c648947d494756cebc09133ace366d9461a9f51c28e3c8877a07131d71722661ea438e278122f4f5f444e2ecdbc89f8ef8bc4c606f34f3ae7a33cc31c6cd356bb39039d16c349d133ae5614eaece499272e335537275de1134eceb48d86ab35537272b4d767e1de659ce75aad1b4dcd52762f55)
(br 174
(br 119
(k 7 15 0x1432473d4ed2f0d343c792be4630e5e9db8cc09133ad275353b32462ab1465e51fa6a322764b9123c932d3464af112bb4688ca7e9d8f34d3e93d48ae4122388f2af90fbc9567a4bd0f2451fa8a4ed527a2c91a6aaaa4ed4f285915e444d634ed4f719132ed274ed5f53d19a399e7d27a5da357339)
(k 8 19 0x3cc5fa4eeb39c87a2634d134f8b71e6bf30cbb34d0f39d7243ce7334a722dc638ce743e3649c3ea7a4394e45b9d2f5585cce5ab2b04592e4d88b5c9395a5aab0c4da647d4f555394f5ce22a6aa72adcac528cb1a4c13253f3d13eb0c65d7171632453b5442bca34fcd35c846ae45948ce6262862ae8f27544b915b53d3f51d72bece4e38c8ab38d0f1c6be9562e5ab399585097261d3c4adcea3a2e97bac5f9478b8c346d9f134ee7b03272b08311642cb65695e4c927f1958428cd34ed727955487d441ceaaa7f2b08b1938d73393e8759c6411f5194fd3915671b34ea0b27d2329daaab09d5229e89cb34bf30491468a89653903d18a728cae53d2844923427a8cb64d35ca36719e42c892911c54ab3))
(br 170
(k 6 12 0x898f338e9e759872b17238d133acd32ecfa4e55148acc2de97b4ccf39d724e5272eceb6a956b0a6f171c66a89394e4d91aaf2269d95a97b4c46a5c38932a312e8aa4e792ed72ef)
(br 168
(k 5 9 0x4bd4743d370bf33e061870373a1f8547c58537354abc2cfc8994ab69d69b8d54df0aef)
(br 176
(k 4 7 0x3323eb026cc9c95d8d3f)
(br 156
(k 8 18 0x464669d61f63365069a6626539d652cf41a717176ef8988cc5dd64dd4d9399b790b9336f37d21e1d6b3d369e55867ae4e335537186899d69dac6699660644d6958d3b53c4f54d44d0f99a5ea7cad3e3ad3d4dd1353c9f9f89fa9aa9c4ca732d4322665cf475996b4cad4f27aa7a576f2f22eca72c94248b55372ae2e1c451976a99169f8e343da67d28434cfa569e4699568d0a32ecd33e91a9fa94b2afa71a45661a65195e5dae57d2765d986a7b8c3eb02d54dddf85)
(k 7 15 0x1b2469664ce051934b8922e75de430b22c48468d2b9267026c914c8cfc40d3f2369fac699c4c97a8e2ce2e77a7eeb2ce6430d3f3acfa4684667e8b9deb9c887d4f4cd2e54fbc8d90c5959664dddeb9c08e35f43e87d22db24885fcad175c9824ce0475a2660de4739e69ea26759c64653d38d3781927334cb3cd0338d133ae564667e4f53f38d3777e64b34d11f93a26669d6959c769)))))))))))
(br 140
(br 168
(k 8 16 0x8fa7e73a6f033bc2954f24c9ea66af7799e599b2659394cc99933474de0713048e664c94eaf779667399614f2764655cdc91bbc2ee6e9cb9e06eb0932669fabce753d1f52dde27f1358d1f53d6146e06c3266899d692a9e32d1f53d6629e75cfd3339c53dcf37818abce471ccce71ce59cbc51ca524d7748d3f71c7d6108fb19d73753ddecd192919661c66acccc353dde11f39d397798a59ccea653cc3266a7a8e9bbbe073b09532481334e751d3753d3b81841d7639e06a3ccc9999261ced373354f7794753e7f45)
(br 146
(k 8 20 0x40c69932b35ca74172bce85919c939b48a33dec27d16332d033bcb33dec2cd09f96ea3b0b95b096132cc59ca7ab48819dea3d859a6d185c8964ad9033cce73bd47a98cd19a73a4547559b19b8f339ca53dd478d89fa5f1351dc6362c4ab656f529129547be9470e732d1ba3b349c9de3c9b2a5b08af45d0339ca98f339e8f615cd742af654fc39d6338d2252d772222f271f5630913649b54d176147d93ad2b1e555d15a4698ab9276a39dea513f55f1a3eabb13b0852a27615a53dd0a04479de1de8dabc2bd9e5d9a68bc0ccb55e2645ce714f679028b9cf03126719ee73acd722c717133a7ac70329eef12eb3618839969f1ee65c5cb339cab9cea7bbc9fa670366dc489a4e59557574fa33cef4dc22e83a7672aec4d2752845cb320557aeacb1307dc8c9d224e67632d696d53b40d9aa9)
(br 162
(br 84
(k 8 17 0x91996a9a57334554d0fa658af9994f1f23f172db3d19e8b8a58fa7b69332ce86d274a51539994ea7c0efb391039188db9c99a372747d07a98bb58cc98bde44f53939e0695a7e4f5de8387395eef2a673a469dc0cb19933f1cf2b1c62bd6324dde7396f659990341cef20677a465ba0f33bc8e748c73cac57bbc95cfeba4ad3f0fa65b243d8faaf538b724cd54c97f325394aceb58c325565b9aa47abd3f8be448988ba0e9fa7677ccd3d758cb4d8539326d57832772779b54766b044e52377a8647ce723e71ace7399a9da8f03998eb13e64c0d4e4c877dac3bce751d1fb2cce5640d3b58c59926ef1965db9d2b11e5299a3ebac75b262fa1)
(br 64
(k 7 14 0x4fd173bd1f0aa8fda4648649ceef4fccb1970316fa9cae662d2b2dfcad96665a3e5a6df2b11f5da064ad8cc98ba9e1a65597665bdceb40ccf16381a565bbcc6596e95b9ebb910e734e2e9fa0629d173be56a786591e93d1d23064bdd133af32c8a074dae9c19dd8453a6673a3e29d33664c977875a9c51f33338185daca4e95aa3f046995b993262fa1)
(br 74
(k 8 19 0x37b9ca792b37c0ccb45d1f27e9584fd762e2be3e931994890341e722462ea50624493faf9968badc1ee77caea6569079c99e3aebe8b8c3256af20683b2ceb1965d96683b8e463bd1f41c57937174984895fb936495a7291a0e9fb8c579d65f9968f5293f46d274ad175be4410399aaf91bea2f3b2a68ba76b49032dcb4c5cef5d97f5690354de7c122f4726e9fa4e4fd67a391556d9533240ece65b6b479595b60d479da736118232ce747cb3bcb12be961624cb2cd1f95a06117bcb12b0b04619a656da7824e52b03d144ad188ad1c91303cc8c349c5dac69c93e38c5cb4ada99cadb3a1)
(br 44
(k 6 12 0x1133acc33343bcdb5d0ef61d0761877a0ec33ad1329666246a9bbc39ccd3ec0ef21a67d2446d234d58b873cac75c5cd32573f1a70319a64982ef2565ba7e4fcef32e46e32071baea7791)
(k 8 19 0x54d479991338cf339d4332ed72b0afb3a3eef1968f94eb315348ddf792ae34cebb296650cb3659ce3363f1709cec5613c8c238912a3976488699e43dd1547d4dccad22def23107a24cb74fd1727d5f22db21634599a3cdb271c8c9593e79a4c7994d38e568dadc639113e7191630d465d9a65784248a73612568ba069cd1cc93e87951cc9061abd1f2cd0391926b5847abe8e312a8e73ccaf50cbb32d1f2465ba2675a8f1719e2cf91d4a725da8f030f2608cd30462ef2725dacc3b9c6598de28cb3304aa91468779663ed4c75a375f196226914e6a6b2a4c65af23363e32d79a19273cc775951332d672331e2cd4391c5c8b8cb59a86b3dac779668badc18539dcaca47ccd448eb2bcfa334a348b243bcf34fd374999e19b1f50cb35e646594bb5bad7c151c8ba8f613694b5d)))))
(br 158
(k 8 19 0x11729d4f49d471de8b97923cb3266261aa4aa3f1729ce312a8f2a4995782aa7cbb3ccc97595b6d17e739e67788f315431df7189862c5cef4fcc919395758cb0ef2a6da6cc8e4e691173bcb3898930c52ee4649a2f0375a3e40d073bceb93a4434cb732cb344e6693869d4d1b1529d2044acdcefa784790353274d0cdd278b8eb34cef38d4ea516739c4cd4b9194a64c5c3aa3eb3a9e9cbbc75acea624e73c0e365b85dbbdc6c312673947819b21138b9d673a74b331429e067795a22caa59a343096645cef27d6d3c83bd16ad2cc79364e25389d364bb46916e21223c954a38552dc7922a34a5ae8b88c2a52349123e738f2ad315a140ae49b9de354c951d378b8b1e46a73b)
(br 156
(br 92
(k 8 16 0x7399eb30a749a7673bbc51dde4799f0327c365ee586ca34e8f1709d8b91a819df3326662e2e9fad612b56dde59a87335ad3f266a1a8e3ad47b2c5d03b1877a4d67116af3653f4acc550c22c0c40e2e9f206b38996f51c7796651d033648b7da7dc450d263dce31c499579ce6c92215e4f9ceb2cac759cf1714f49a8e51d5e73acaef1c657a8eb2993033e83bc5ce339c51c0c44932349229f6287396e22acaef08a3cc0d1a40ce7093188e248b65655985d9a54b5d)
(k 8 17 0x117067bbe666ca569f971127652de2f1313acc96e71871dc6cac349d3b53c44cc34ee9a33cc3a5a9e4fcc353c8f40d33ae8adadea3b334d29f79674cca9ea3d74619aa9b9d7653eea56132253cd344d431d673dbc819cee31cf5b1d6ada67a951eba22f1322eeb17d6194e3ae2fbd13b4fb8a760e375992519f55d29c91b1e64b0eca29f7d51c7d28f5d45d3b596c2910eb39ebab5a9e618e749cb7958cb4ed660a947a4c7191eaf256e753d3b77933196738cb39ea69da3c939b2659d673a76ab1d7378bb343ae2e7996f30c95a9e83ccd5b10745a7e32dee57a3d3ba98b340d3b7193f40c4ac5da19b869c5cb31e454ce6478c33650771a76bea56c26157d045c4cf7b89653aa5))
(k 8 16 0xef47ca783551647cab53932a7c0c58569575163bcab2fd4e4ca9f2b0cb53d6381c5e4f4708140c9d3551ba79d614a4c8ab66c0c73cacc345e4e91d0c1be9e719864ca265cce73651f30ca70d9ae95266d3e5624ce747dde1535bec647b354f49c57bad138bcbc93875a57b1586ba49d4e4c92b2576b266da89a2e40d1b4acaea2e77d8557a7cdc739de7594f365570b32ae56e77b8eb58d137198640d4b41c4acb596e8bd8f22cd206a5aa68d99e3bcc941d87271ee73a5641e374f8f913a3cfc5d9e64fa8ec3871e44b223eada8f6d362a52b68fa8e914a88fa0f6b1b265982c8a3eb4c5d4f4091753c4fed652a9e8be45533b))))))
(br 156
(br 92
(br 114
(k 6 14 0x3dd2751caf15734e469da56a19472ad3b89ccd5d2274f0f71ed76819d624cd940d3b6995e5b9571724e55c871dd27778ef8b96e73b0c8ba9c4e8a72dc5996e83a75a699)
(br 154
(k 8 23 0x29eef2ccd34eccf40e26ab9ce2aeb8a96afa9ea2aa6ef2acb33ace740e56a195355e0e40d3b39d0754e4b332569193b4fd03898e74ed0792b8c77a7eab8bf3ae4e9296667893a772548e0641dcf5b2766999e81857943134eceb40d4f207438b91329e5e44ceb4ece7938e71a7172864b4710350cbf38e4a39d17958cf2dcaf38d3f899a62069d48844e2ed340ce746b6453d5745d074af0259cb322791b4850bbc2cd4361c4c8bbac50c1ec315)
(br 44
(k 8 14 0x13d5ac73d55151de8b96373d3439cef40d328adf487a268aad6166c339d6b958cd24d373aca139e2e4f52b5f607811429d8e75993e50d5527b4d8ba0627683a9e9bc5ca9aaa5ad5ba689f22cbfb2cac73b8b03c0e148ba9abe8699ef1713ea7caf0222e95e0733ad2064de2ea3a9f25091bdd279592b554cf4f5438b8310aaa14f5de45dce48e063bd2bbed743229e99f3334c99c0cb34fe261d650bbd3f55d03918818933aee7131ce2862634dd73d2674353e2e55c83b64e740c87a0e3dceb8b9ce81e1489ac6285d6819cf3d958b345ccf39ca7ac691c0e4b71)
(br 184
(k 8 18 0x1265797e8396e0a39995eef30cd33b8a399e81ccd3e186ef2acd3459669fc4c9ea9ea59ee244d314b5160f6710389a8b430c9228d3245d689cf667170e32868a758d3284ef27cb3899572af451deabbae8634ca1142ef83c8c718eb53dee53d03ad8314a1c29671743d4f50d5f9982a71349903b596e50e15612971a4cefa1f4610fa455868a22675ac6a196673b0c584ad2296f1722ea19e673aa733b28b9aae819cf91ae96741ceb58d1320673a1e4f922c528473ace7b2b0d33dca18b9ce284e73dd3e22f4f58d23818a139d6725)
(br 204
(k 7 18 0x7598697cac75c5ce72cc91a7a48ecac4afa95c0c38ccf3de468b93f2cd038991348ce3a18e35f4452cce7aa96539d0355656117b9954e72dca59e93738d2f2aeb98c529607130c2d9d7389a6f171ce8798b3deaea1cac63d0345c8bb14e72ccaa4c9425289a43d1b3d0759ef1739c6355d092b0ef54d17abae659a06ce943134f72226eb5aa67b9df2720659c4d2b20639d038b90345ce7a3e86c35d)
(br 34
(k 8 20 0x2ecd33acc338c5d98671c3d070839dda62ad2b7b83e9064694e83abcad75c5ce72468a94ea2a1e4ae2659702a781e662e16caa1aa6afcac99c5cd09a72faba4e48c29e46a2cac7599287c5d272ec4c91aab57895abce32ac9d30c89a2e4ce46a3b4ca1a56bb9d92b48d27256a7cef5a45dceef1d6ab8cf39cf78b90f49dde0fa4bb5438cfa3cb34bb27438ca32ecfa38956d916e44d4f4ec991a5c673b165653e2a132cd3ccd92254e9f15e679ce39c87cbc89c5d265851734e8e3bccf29d924dc5dcae47031c67783acf2cd25cbb2752624cc9818bb28dce1265d8ce458a2389f5b2b3)
(k 8 19 0x2ceef40c69a2e4994a5bcfcb310339cf7939d6898eb8bcdc4be275b1ceab9174dcb34fe275522e34e2634e465993f71d0c8bd3cd096645ca54fce724e8b94a738c3a1284b32a8d0954794689b3d342b199291afa3149193745ce749f427d2ae56e7673966819542aa34c9294b29b29da06d8965be94ba95a70a24655134c92967b2b12377a5e43d1740cb3326562faef40c7199e9f2ce262948d6b44d9ee4422e649e46962a7a27d2b2cce34f4a12253b1173249f2853d3c92b354c544e84d09c4aa4ac4d0f46f284992cc71c88a31e4a11c4693654a1d09bc0c81aa66191aef4ee463bcb340e263bce73ad3f34cf78b8abe858324f3b39c9ec5d53959132952bbed84649378b89da4d23294c9818e32fccf2ed3e144739556620634954b32643b25)))))))
(br 108
(k 8 19 0x10350cf32570738c30ccb34e1e2447d4fd0334d7e4bd471568acfd376796e4ace5838cb4fd03156d38bc4c4d4ad99673a0f5351d37928b5ade5bb0cc93cd033dd3744e564ae5e8a95323d378bd3c5847bd4ca72ae56899c63960f3b20e599ca7b892a5683e0481ac27d2f23ea94c29329aa453a45d032a479997134f507478cb40ce79b91729c9290439d17c094e958a7b09a5431e6739ee9155c9c879274bd1544d079f8b34dcab22691b8e564ace344e6a44c8f2ad378bb3441c9930c7999f13729134dd4339e06b08719e681cbc7297ef741ce79590740ce7938b0a86a7b4ce73dc34c9d395ee548ab73cac1c4a132ee27291e4e953074de2e45c9eac371206a98a816561699c71339c38c9db0cae6b45)
(br 146
(k 5 10 0x11e584f34ea94584cf2cca340e6a9109d916ef56ccf479179b956cd09d4dd4a66922a9)
(br 102
(k 5 8 0x27683baccf30c95a66f315ea897924471225612851eef)
(br 82
(k 5 8 0x225353943eaa48bac2799ca4f48bde553371662bca1728f31f47154a3c2a4fa9d)
(k 8 18 0xaf629a4b348d155c527103284ad34cd43bc975095a5388b966ab29c826a9b4a31423884ba56509d4d2e506938893354a71a4daa91162b6f25088249d1545d0761a74838ef3dd07559279b9aa58426de47ba853a55045a2e711034ed17a188b99e47aa855a0689c5c8735a247b9de53a84c3369911869ea853a116eb28c9d56d149594244d4f4acccd5429f0a36a57812e3453332719679a66a399f5d12b50d57351de3ba3d5e28b372568baac4ce568993630b548f5d84ae2691ccd4f266959ef1722f3b1de81a7e8bb0cd69915866b274e88be059d6149ba8621e459deaba6f3345cb78998183de489a564ea7e15e75cad437be45527d1034ed1735461a9e9da2f61368ab1868ba74a30c33aec28f9a93d4dd45ae85591e7d4f55228d3511775d751291))))))
(k 7 15 0x4ed37205ca81c7ca794e9ba77234fc30c994cdca9f96e81c4c8195f1b22644d1b9f85393261c7c89afce78193314a4c95e9d93b619771f13330ce65da072372d1481a1e8d85baae699ce48b0c1dd86669234f29c71cec2ed865799b458f85d9ce48c7d1b52d231cf3b1234f9e881966bf2bccd1869bb3cb714aa2b4c30d9e9189cd4669a65d8b72fe262c6cd0976787d5fc4e0629e83b353f25)))))))
(br 144
(br 84
(br 132
(br 148
(k 7 21 0x2b71f5e43dceb9b9de73a16286e733cf73bc67b8e3f8514732e3e4ecb8d1d7352e5651c9327d573246596675cae6e3bcdb52d4f09f3266f59c2823655aa6a5b8cef56e8e59a167b9971f48c93a4697aaf37bcd744ada13266e8d92726e64c8d1facdb5b564449db65b99e738e327d470f742c934bcef51cdbcecaca533ebb41)
(br 188
(k 8 15 0x246759df2f38c5ca36919aa71d0c54d4352ca75d9264faaf371193551f998a9cce4a3555349e8638c75a46658e33dd23d7b0653aec7199691a7d579bd649b9b6a185d98b43acdb41c64497f1f3be6649cd5a1a4629cbf1c64d97e44aec5f98a44a7d579bd542365dc954f54ca9c7d173be6617eb9aa6a39367791f3bdc6758cf7baec65a7e6e3bcf71d6a7d1c9f97d243491a44ab28596e9790b234ac91a348869250a86ad)
(br 68
(k 8 19 0xef49d2fa18328a24096e6599e49aec9f2466e36ccb95e85550cb2296e32ceb739b6678e336ceb2b51a50e17590eb39e6e4accf71a1655d4b57495d1d4f42d5b8dd04235562aceb4ad415b8bb42d1f5291756cbf54db62b6ef26d1b3dd0b216e336caf54d9e11f739ee859c6bb22e75a7c22ab52b54d9638cad6685d20ccb1066124c48b3cdb141566ea1b7a15670aa562d245f56d108cb23c4fafeb2a08db23e47adc5da8eaaa82cf288d0df4ba685595054d5284533d728518a6685da0902a1)
(br 98
(k 8 20 0x13751d3b0e346e76b8a96a3b22a9a324bd53a1a6e650b2a7a8638ae247f52c8b540e2ab33c8a16c9352ae4ceaa65d44f9229be14e226f85e08eb356322749192d64acb036d1de3551fa3a9632c91a4e869fa6e0e2cbacd5433c918ca8ece93733ca5466ba11b57996ab33cdb24eaa36ccfb6d04308ca4987913e51244936a8e34bd173dd0b32d9e22ecb6d8a0dd5812eb594944fab285e154b490ba5055660592ae92aa1)
(br 78
(k 8 16 0x2c9673723e7124675c649fab6a7a96a19de3bcdb9387bced4f55d3f50c5699ee38fa178526e4ed0b54efab8b12a19434df0acac9448d7757d539b8c92e52332d5f54e564952b1965f99e919c422ae6e2304a71966091f3ad3736d4348c83c113e5697e71ac96b48c8fa4e779cf43c8d5471885996719eebb1c69f32438e675551e3e614a1a18ef3aca1b8e334d15942d2f12fb7a677f11e50a3f470b2329729f19ead2ae6593eaf972a9caefa6a45914f51e3f8150e9a54cd54dd0b4ac2a669206faacef4999ce679aa8b90bac9595ad774aefb9d0c3b9257b107326c8d1f503a9aa89ba6697aecaf90b97cac57c963ba7cad10b5d90b4fa5ecf2e70a6755533aa9afaaa9445693fa1c8d24a48639825f99693cac739ee27dc73733eab41)
(k 7 13 0x4dd4351cc0b134d13748d2bc0d547399e71a1650d04a1a8eafada23f9d0ca52ae48f9ce2e4e3a1a8391ae84a8fa50d41dcc65815b69a42c8d29a47d0b4bf0ab6aed7d2444bd0b3debabed1c529b665cac42d9e46ab693a1))))))
(br 102
(br 148
(k 8 20 0x3bd0b41d2736cf308d324692c9265c902509128b2566d99279abc44992c146cb89431511250df40b35d567820d29f33cf32b572449436d33a0ba3e95b6d5084091b9d29513410c12b4e336e0e305de41cef4dc937586791660cdde6266a1a5f073ce168d88dada7995a8b1f4a78fde42aeadac7791f672b4a3e4fcf358d79b68ef49d15a0e441965fccd1f2bde68d91f3ccb7568b769457a0f81686565057923fad686c63ad9233c9f1a4f32362dca54aec65913e75b26ba4acf38a8af46c678bf3d93e738d28b1d644a9efb49)
(br 68
(k 7 14 0x15546d4113e4996e9c9943d27e5b8655791e5ca3647c933cc4160a3430a92d657d3535d46cca56a0446d7d29cb92dc4249882488b95651a46c6523c615054a33c8f99e6d9d6b719ec5455552b5034902da08a256902a1)
(br 98
(k 7 21 0x10e3791e41b6c38cdb1bc599c69728c8723c611c48b284ce31caf41aac389069333c1728199c8b4fc38ce74ac92af3e9416094232a7c4fa565120e939dea78e741cef958608de45b9cef4190345c6d99d3f30432a2d3e0ce9f9169f67a040cacf40a44378c22acc74dcce2051620c9f22d4957a7e244834ae36a5)
(k 8 20 0x3ebcd3907f24ccf4dd4938c9b9727191eaf2b2c8942aaa933f999355a5591969ddb41495a9fd55371c6c4ab29dd246496f4f14379459271b67397f632166d9ce65a2c6d996af4fe2e1564798e5ca6e5b9fd4f04fabe66a7b8cfa50d3f54cbccdcc68fb19526822dc8b1ce8fcfca13244194264abd4e2b29a9729ba2ea7a827f24ca760c5445e3e498c72055353cb985863b9cf32fc5fa4675a0eab71840d4f33a4ca32acdb42cf34dd231b72726d9e1de6da4d072fccf0eee3998b75384994e79a3e67cdcab38c4094234ae51633d0b1966394eb6c7ca0a9e36d4f2dd062dde61554d59e75996932dd5b798d869284b4d5589504a4c567e61))))
(br 157
(br 72
(k 5 8 0x2eda108b22ef75dc54b32722eae47b9de295ce4dc49b555346db671b142e94a6297289)
(br 82
(k 8 18 0x23ec7324b90b95de34ad9252e5ee18e59a5725858f332d194ad4f8f91947cb999a829d0bb51c9f53dce579ee50cb7d254f31dde4d95d4bd6d45c73a3f499b87793e57a5ea9d74a9a6f4995989257492164f95ea9b124dd664a3dc9fd6d33a092539e72185852eb4d4e56956595495418cb141571f42c5b95657d25962a6a0a66e72bcef6289f4948f28d72890b3164712e4c524d5b42c2e5171f22477d26ba3bd2f3dd1f46d0b4e69e1ef6d46d0ba0a6729)
(br 92
(k 7 16 0x2bc9348d0b71a2e81966759dec508c937174cd76a388931d4922e53b149d4f89fa7a7210b5d2ae56e713a49a4a85a2e5b4892851527582b72b453aba99bcc56539095a72f746ebab4983293154e4a4c545a2e15d40a52559945d4e4c2d5)
(br 52
(k 7 15 0xfa5694247a7436c7b2ad5e8fb2c29c8322d175795d23d3345d1f5db5453a2e8f95924a47ea4a14ad4d1df4922b1915ea4c7d3ac922a456568c9c6859de8fb1c564a15052b5351f4eb0450a4a8f94d8cada0db7595a9da498457a4e49d1f659aa2832b2374f2168d9c656ac74947d8e266712858329)
(br 62
(k 8 18 0x81a32eb1c695a06539668c91eaf2841c68dadc9f7583de5691a66a7a2e8da6eb754c9f2ad5e8fb2c19e2a2829aa6eaca9a8c9153a156eb29ca149e528f8e3274a757b1c4eab2233394acaea328ba6692d1c5da569c8e25d48d56156bb29c6732d0232c719965d15e7148c39d3677a04a34f89b40ccb0214d9de9f6db1413f4729ef74cd0b47d3a1de6596681a32af36c65bad0b26d8a49c9b27ca7a67532db2f42e52c9)
(k 8 15 0x4ebac9b2cc5096664abca7a66a0ca44a55f1f1363555e9c91f46592c50cea254f2cc53a9f2913e64b14e39b917129cebbce3a19374fd3345c449d646bbc71a5279a2a99abe922829d1d6a0b14a9956479ce63a9e9fc54e38c8778a77998e71abe3e15e8fa7464b149f92d6445ca77591e99a36458e329c8f57846d6eeb36cab27caf47d9653d1715a6138d1f29d8e4cd1f28299ca515285821495d9c64da5699aad2324c95b6c579c69f6285da6662bac524da50abc9498a9b215936d))))))
(br 147
(br 148
(k 6 11 0x48ceb1ee55de67588b2bd3353dce3ad392b4f3a0cdc1766493ea53ad963254232cbb57c1c3cd5e509d61df59285415a54f73997430a3d75e6a5a171f)
(br 68
(k 7 18 0x33cf321c8a4a95aaadac56b6cb72057d1de39d0e32ce74d877ccc5599e53c0cdb11ef357d645f996519e62096e1ccab1948f54d1a409f481a6a7595a7999e4696e3bccf19cb73cc7240ce71f47740ae49108a196ab2dccf174820429d174fa2dca215b1fd2f5da3e6796e859cc3ea7467aac8f52922114176b256b3c915ca143ea72488cb21c914e4c52893a46902a1)
(br 98
(k 7 16 0x1de92a562ae6f031925599e4f891d3cab23ccf5050b4ac45a7d4a75b2c32c912fcbb99a4615648a9f23495de4de063dcc73bcb340e56af2ba9ca9aa9916778a0a679322e56257932b24ce72bca2d039bb9c54d37458cb354c7a794e2e4af295593266651d0b92c7c9c82d256da48972a1)
(br 138
(k 7 19 0x7d58e8e91a6e8ba5fa9352b93536d23f91464693521a47daa8b75cde454d4b9ba5f89286a3943aaa976923e9bcd4b9a0ea790765877d0d4745d3542d4fab9ce286a396e9aa7e3ebcd4f32e3f591575cc9159e3255eaaa78b33accb286866a4b73acad2466f41)
(br 188
(k 7 15 0xcb1b679abc8726ea397ea7add1f42cc729ccf1565b94e7999eb90bf14d075d9726399e28a944685db6cf339cc715ecf3493351d4f29c8739e3e5b8bf32cb323ec718e71284b73e838b3cb33ac8bb9cb75c8a5a87635fcf323f4722f8d53c2ccd56911941efa0726992a6b3916e26d9e63d054a9d19e5698e8f91f31cfa47eda19632c95a0a6abb16e5d98f393cd4a2acf32dce72857261)
(k 8 18 0xcf29d0b14acb216e7172a116e63972529971f19e659ce32dee85899d350b51d358fe84578c99593345dde5066e8c94114481928878f81048ba945d254648c8716a55baace589125d4a3238a876921667a8e20e60d557599a868cd04d218e55441c0b12b49a72a42d472b6a3b2ce72068caae33cf7a18d64796673a6c4de067b9ce870cba18b7358b78b91e5986d966799054eaf0cb2dcef0823893f2553ca757c7eb217640956cb1ce4dd2b464695593ebf2ccaaaa692b12b4a7264543a6ab24ce6e8cb2495a3273a6eb7216c716e43c7cfa29e8ba674d4e49bafa083c11c64a8cd6451e4a19f758cd054a08f5d9e64d966cf27cb726645a2e5653992a95729d))))))
(br 117
(br 148
(k 8 19 0x172c094ab58a5e1535296f2bece428ee742cdb27ce32dca53269f690d794f814e41439d2e4c5c0b1660caca5a3a961732b27d39324a5a790b46d2f306b60c583d3d4b0a752d7679cdef35d32a6058b1e660cdd5b4beba52d041e664cdeba1deafa5f2b116609e737a085b94a91cac9f3269e13e79d04c99f86594b41a1db43260e176b1b9cc932e862ed4f324a79bab629f374fd23b6d64356564cd2f5d94f29d3e7992b0bf3ea7d0b3ccc518ab9ae83150b28ebb81455921175d52937324f32175dac8529b65bcacab27c9594ab1a66bb3cc99a7e62a8650916c9b6845afc5b666c931cbb29efb49)
(br 113
(k 5 9 0x32cb32ed234bd0b27ca49426595e32d2f4fcaf3eadc285764893eab)
(br 133
(k 5 14 0x1430718a60ace59a9f412fc62a96a7b1641e674929f354bd3f1826296e5db9ca48bb73d0d03)
(br 138
(k 7 14 0xc732d4f22c9ba92c917663993951b615e5091ebb558c732d3e7996e409f46a8815558a5f88baaa8b64a445749f6a9025b8f3a4ae4554812866e4de9ea5881a1953a4db44e5471a5b983854e0ec5b0b33a4a0691853dce77cce325250332e8759)
(br 98
(k 7 12 0x176959222450243b54778de20c9153a2e39c9145a4a9312246d2b41d3722dce1054920c9150a06db25e9f89d46c73bdf260c2e721d2345ece27e4ea4cdb40d2f928cb20d16a522e81a4699ab67b94250ce741aac8b87d1bd1721c3ca2d2557926819965b49149542c9)
(k 8 17 0xcb39dee833cc28942999071955e234a125582bb17679a72a70e724ccb17e6596e6a97256de5ee9f8bf31d4e24aa4d1c65a4649a2e1966a97252926b6cdd2f45d23bcbdd335d984959174948b7b8772366641d191553dab73714999cacaaa324ad4f5554d34d05352662fccb34c970260d692fd2b0a127dee99d072a0422fcd24099265bdca4a0665d6c6587732c9ae059564cccfa41d3756c99a2f4d0b75dd04a389f2ed5399d254a1ee8bcdd4b51c7bd0d3f40c3b91a494bfa994946543a0ccca7a8723ac8a52569b8f6b727d72234871e681176569e66916e7d2e4409aa9f53a7473a668188f5787b9764594ee714a46abd035f89b91e8da46b711e932949f6589f29cb72948d5c85691b59126b908f3295a4ea0582234cb3049d2054289))))))
(br 82
(k 6 11 0x19f0319e839eecb36c40d0b2cc62ace4eaee6613a85a6a7baee2e21681b3d169c8819e69d292893164a19f0339d073dd1b42e9eb9)
(br 92
(br 167
(k 7 16 0x5389f57b8d1747cb30931168d9229f98a92d24af1171f718e32bc9ca8e9aa468b46e0613571c0d4947e1659b3c5251f24c6393aa12bdc659a16b72964d9ee314932cc9b95a2e4dd4b26d2b8189740ca33de16e7)
(k 8 19 0x29caf2ac932dde7330af3049d5d96e53c1cabc8c678e7234cf53c0c0cfa1ccd6783c2c40d675ade68596f1f1767b86a8bb20c8f73cccb7798ef91a0e47cc7859bc126e362966819de858894e4b33dd2318a44c0d0b67829d0b5e49f3293a91902cf798aac8d0742c9ca6e42c0daa42d6e8b1c67784b9063f91e40aac877381c53999aac9f23491adc915f98e7d1ce77862926428816a99e8b071215564f91a489025b9f4a74d5c659a7225337464539c645c7c349f5e650cc72529aa6e9c9e757606475d24659a066382aa53966af204c12757733738c747e165bc5c2acb7234cf204c14483ccf745d0b40cd21cb3cb74e87ba16e333d8b25))
(k 7 14 0xa12cd1f32450a3f290ce64b145b99e6d8db4f9936d083b2c93999de739394948b4de0691845a4a63a7cb7718ad325b7591ce569b64fa3e1b64747c8b6791f45592690c54d5334f8cb2756e6d91f14e97ca4c5649f471a3633cbf449b691))))))))
(br 96
(br 132
(br 148
(k 7 15 0xd3222739273dd6f9d992b09421b661c9d2fb6d0c51ccb52ec253ccb50cbb0f79d9976152f0a3155f2cc6bace50b52a9d1d2f32d4bae83ded3432173f4ceda0a13dd53b99976da0cac5daae4cdde639ae658bb32cd77386bbdc5b9972b325d63accb91cdc5b9922ecd32b4c930eb25092f32cb19933b54d3751eba2b27b993434fca14dedb1f)
(br 98
(k 6 13 0x3dcb32e4c748cd746ceb42c4f89f42c9332d4118a225055d585424eaac912224453a489413bd2550b6c42d264de762455e88a3ed5)
(br 133
(k 6 10 0x7bab3431ce7b98f3b286a7aa7334bc508a1aba762acc765cad4d175635859da86b6a7e5e4cb226ba1138551e9b1f)
(k 8 19 0x45c2acc3779b73b48d1b32c2edd6444af55c50d773b34dde4edb646d2f3ad4f73d1c918db224ab2dc559126d96e92a4caea5e4de82a1b995d494b0cdd4f50ca9ab6a7dd4a1da450d124ae8413e8f59e6ea7a86a9d64b393b415367625692b6cd3ab8a3cdd1736c9b91e6da9f3b738db324ab65865cdd2fbcbdc73aa653d43939537ba4639c97324b78b9de05dcdd4750d4f93b9d233acd33dc5553aa1a9e9bbbeb23dc9d05fd5547739ef374acefa0a9b3308d285ce698b931d2b46d86565aa50d3752d4753d19284d09023bcf78cd34ad1a6a5a6e8dd55593a8aaab2a3a9ee732cad34ca3bbcf7bc8c354c4ecf75d98e659ae61e145d98665a56a3a37550e73de66639866ba9e8d9974d4e8564a79bd55532e54d1ce4996f3b286aaa9b1b4ac5b93e99a56ef35c50d1b5353313e45cedcecb16e8db4d131f))))
(br 97
(br 148
(k 7 14 0x2e471569ce50ac2a0c9d334bc2549b5393b4f12355d26544aeaf299d5d4150875a3697a46bb578a72e5ce65c1cae9ca888abd855d5c8a12cd9a091ced33aea843a976952e6da0755092b6d276832b15d545695e72a568c295a716a579ac89ade5516695d5c8a8942ad0ea952e6db1f)
(k 8 15 0x42c9b2b48fa7413b07999434ee2a85899a764a196bc9e638a74479264e98ead2463e13b1f31c104694e92272d3c8f9ce65c1c770914eaa663ab4b35911f48847e0e92a4559a887723e92a56a13a8aaaba459a48f91e83a45598a87554515568d4ac26923e77a064dac3590833bc8f41e3e4fa453ac91512b2349222e9d63e999420778fa16b0e55595b6f2161ac99664a3c50b552b8a9e43555924e3e15aab354c72562a46cc7584d5538479d49b2b4d515a4d93e47a3447a557632441282a6a3e914ec642e91a07722cad41d594ee3e930ad3c922a717941d1a48aed0b26895a0f3320e59a564ae070b15a83a32959231f4e84e8f23fd3c56adb1f2aa34ac2b6cad1917695c1e2ab9))
(br 92
(br 146
(k 7 13 0x9320d3e8198e519669d083aed034f926579468913ac50a727c6f176759158a810758fe9f34d2b1a68188b40e3e652b5122ec9312b739d6812858aab0859ae75a058a114d344869a24c722cb3468594e942b7)
(br 69
(k 7 14 0x935383291a8ca5249c7d769f95e9f0bf3ad0323e17f1f34995123cc9f3acef40922508f32ccbf3ac93468ef3ac832858aab53c24d120b6654089d46adc35d2320c8192685a0e81244a16291a5853b5662a28652d5)
(br 139
(k 6 15 0x20e2eceb2ce6e93a7657632a6cccf727685c7c55666699deada2a39cd3859ee3dcef2ba9a95a8aced038f9665087590733906812858aab1ae26c911e4a14658a2eef24ee2ad5232839a68fa16b7)
(k 8 22 0xf734d0b354758b385b9c225565088fa76a7b9c9b112bf48d0b0df073dceb4f8a1a6eaaa569d8dea7b9ceb26cf740857b9cbf81824d0b37a32e7599a60aba32a3a5620491234a69daed3e5091e59946e777877a3e59d6446de529284a797e93d5462d353b6a862a051542c9322a77a34892856e0bb28dce9da7cd32cc4f9662cadd034eccc8598aa79664ea064ec2760e8cbaca3a17031024eacc94a2a4495a4893a50bcd3e2b241dd6a798a5099ae74989ba16979de4713f1f23c73a1639cef9d8b3939d681115328ba91285561751124e83a3e328eb62a2a8119a2ea24a12756e2b2b0aaa217855854d23f5d5558a5650b5862a81102456b2b0a9a1caaa2ea45aaa7))))
(br 72
(br 140
(k 7 14 0x75c68651ecb391e75448eb4eea26baec40d2755992a705593e5db9c53a66af75aae6ba4ef728236ce793a9e20683a2ca74ad2f3cdae9dc5435cb329dce5599249a744f91e4b95e539668d875204b345db6c529eb68999a66ba9e53e56b20a493a68d749caf29cabaea2f1f)
(k 8 21 0x21c2ea2e9f24c45e6e95aaca7c7c18a579ef3747d0735449c933acf72be6e8fa0f95998d518aa88594ea2b95a788a98a499aa59ae8b6a2aaa966826162e126858d342c9d455aa595388b5596d23f5d1b44fb34ad1568a8aa6753ba0a74558aba09d44990747d565d4489d3146a98a41e2a85e56c2104715848d1a48904e9a512a890259aae4b5921681a2a8f9de17e509ef3741cef47d3b998bb2751535cf742d1f8b85fc9caf334575e68da2e8193e85b5d4e1de799d6891d69d544d71032cdaeacaa6939e71542c6b9df1f458859598fb5c5d8af998b38fbbe4ac9))
(br 102
(k 8 19 0x252a799255a8275041495929325245d613a9a4712a23aaa68aa1624d611275122c754559234883a7d4f54d8a2da4dd74ad5457d586528108fd64ea8a859a82bb1474aebab4a82459d561116a0c55518c849a9e45a83791041a5176194a3436cc932d1e499e617695a0664a466d9337999436d4132d035d9a68f20e8b9928125e699e675a164cd2336d4f83a568fca53e36d362bcc51ce64ccc42d1f1fd024983164a2d4620e8bb6c8b85292b24811a55a12e51b9d171dc9b1e645abc9306e75906698ce4594624ca348cdb3cd5e315ba2423682c49253bc8b45d156495d1b66491b4f107326baa8ccc3be5646d0652a11927789327c3b8bab71de838ee5fb251213e5d873292ac77a0e55b2542a7)
(br 182
(br 52
(k 7 16 0x23e47879a36839271f23d1653abc41cef3794e45a6c46d5e5d88f46d4ed7093d06526492942d1f24ca735cc936a84284a7579166b9d46d9e46d94e566661b649ca682ad0db31d1539e4e29cbb455ae81)
(k 8 22 0x14e20a827504d8b45d4f95a15e18a222da08ad1262aca7a76659e6959d7294453e1bcef23d922eabc88a6e661031dd115592685a525b93e2ebac47a36d72229b2bd4e0ae7516e659266d95a798b4819e6c917416a16eb079ca55142d1f4f8ba42d925b926d713e9b45a2418836d5e479d4e52b48f9d69f12637b5c8726c5d449c44396e5382d1553e47c656493347e22569e424c8f53a4e1d66b93647a9d6e4f9e656511a08eb4ec9b91e9f2dc5ba769b9989b458eb8ca544590b3bd4e0ab54eb264ccc4594f291cf0b544c5445d644442c7f24c5a62d3c6296e8cd045521623e4bac329325192aa9dae4a4c5454931123cc4536810db27c932ba752b6521d5122a3294ee660932e95a3a83a9266f2aca682216bcbac94b5caf53820a2479458a79165385529dae6d26635d0b539d592a1))
(br 52
(br 146
(k 7 14 0x42d1f276a79ae85a3f95097badce8f95e10355865a254253bac5393a5da6cafca9af791de739ee2fce724c819deab75873bad4e5689329cad9da3e2acad2049d2ed36274e76b9792f33340ca747d5f590eb5d8ea49a7653a3e42d1f6b95e47d42c9)
(k 8 17 0x8b73a22659264fbacad04999656a4f071ab3775a9c3dceb9ba0e9b0eb4d54d99875ab677de6825065211685a52b0abaeba183bd1294a9aeb53a84859ce18e94a84ad29dd74f0f750422e9e8d9e6a0ca542126a13549b5d917568979774334ceb1d68da4f3753b5c4593741e2a504ad948779aa739933741c2b576eb24e6622ef724d034569e3ccd553abcaca524ce9ea095d4bd473dc53a9f292ea56d05159bcec49d3b3ad4b538f742e9e636ba8aa825555d998a79af5d506532b0ef538bb204a746cf329eaea2ec9355ae15d79a0695a666a94f270f3454a731cd5aca9b3b53d5f1f))
(br 172
(br 87
(k 7 17 0xbb4548b0ea7916647a3f2913741cf347cef998a39ce8f27cc535d554dd1f8b8e7137465b641d197399d17592798b516890e747ccb2dcf399a2e45a547591545db679ab45da8e8a9164a98a1d48b51c9ade5a91b681e75553cd1256d045da3e50d535453340d1f448a9a259262c94649cea091e639aaa7)
(k 8 17 0x859e6cb4ecef28ea79aa5f96ea191629d537998e77c7c94916455295da16729e6e72828594f0323f1126694a8e9194129e6e1bc5991e2fcbb2cc5dc1d3f2545c20a2c4093a9494323c5d448f2a773853a833718b1916653a8e3bd4f62c95439d8a727c4fbcc4fb2596192bf3bc49a16a3a7c47a9e4f9dea781a22eb10b454bb25d122089b9eeb3216759a6ad1926aa8c85a6eb7a78e7324b78b8e731d0b35473a166a9054e675a94655d3548a9124aaaa19a08a327ca72dcc91e447d92ad92b5c3dc8942e762165693e5fb6cab1125693ac96593741d3f35c79a7f3b49864afcc717ea73be0625299cde229b))
(k 7 13 0xc511a6ade447c5d42d4ea0a4a1d6799af41446f247f12890f7a8a4e3acd7628d78fa2a4495e3dd3b47d155851a4ac6450a4e29d0b1ed129288ba4ad726d3322eeb4e9515762ac928234e9e5e475a9c79aa6abaa2bcccd419b8a0bac659b72735e0e34c6ba0e57a9e3f29)))))))))
(br 80
(br 132
(br 146
(k 7 14 0x14f54d4351c24972c528f792248110b46d1f18e5cb9e8e61899b9ea617266d1cc530f02c88a3a6e69bcd544e9532758a30ccb334d21977d615034928e93a16739de4ec9156cd71965ca05891a4b37bd84c298eca8bb19666e3585655024bd9236f1351)
(br 143
(k 7 16 0x959c6c315546e56b712295a94598c71d49f2754f32c89738b72569db0c2e8eaab719af110a795b3b55c71cdd3fa8adaa6e2431ce332ccd558f7528c0d556d2ba6592e4f95e639c77914a752aaa69969d619a45689a33512294ea5542dce7be8e72df0b495353a810ef3df0a3bcf7aaada3bd2baea9ac90e30b35d95e6398671ebc6ba9f0a38eda276a5a6e71e157951ebb29)
(br 149
(k 8 17 0x11b31c71b0c0e6552c27925d276392224576619d477a468d85d9b6ef3ae8e85863adccb2acc34fdc65ca666109f2eb495756d27e7795ea4ada5da08db1b67588897a16b730ca22236152541528eb42d2f46d92c515b52d3351d5f49d5342d1b1565ba16d75d8f742d9636d9a236b70baab2824fa958a8927ea5855d277ba36c9a3853d92409ec6918e5ca34a3a9e9fc2c57a9f53246c3446aa38d331af0b1a4c3c2a5e604639965c92f57d6e61df4408d385a48c52166badc62aacc3a0a74779ae9b9ee5d97724c9fa3a964fcc350cbb52f0a29eabaa73757c77a362ed57675ee584b728dae38cdb27cd7d4d1c77abf4b4bc4bd0b36e9ea5e16ba312d4cdcc336c9faa63dcd72ed5357ceb9bd86da2dcc530cdb27e5b93f6d8cb61db68329)
(k 7 16 0x176c7314c94a413ebb648ab324a32ec9f639664ecab50596f71d68ba4e8d96e4fb5c9795e2eccb2cd4f99a8e948cb2bc9127d434cdeee72a2a0a922b686234b3276a68c527e932f45dd62dcb328ce799844a82a7c9cb7946a1a9e649364f9669496f336d856d0d86ef06595662cddee5b846adcf750ccd9198677b8d0b))))
(br 92
(br 78
(k 7 17 0x39c9b2bca711663a460ceef25ce738d039c88f5d89fa3e8b6b9e6c3037a0e2ba3c855d946798a33cdae28d4e5b8b729cd71768b3d8c785823d2721652ef10e9194d63c1d1f6188f8eed72bd072dcc74e64ac903790e49bbce731d1723d2514e47c7cb71299cc1d868d)
(br 98
(k 6 13 0x5557466974a51ee3bd461de73974a55d8c91ee85a9487134e34599a6398429dd64d9c64595645c6f22d9a810c3296e22bd29525aa458c722d027909339c9f2a90e91)
(br 148
(k 7 15 0x4ad2342cf349d1f1662c9e6ef15e83ac693a2c2345d579264b94e9f01f566f722c6129d2e5195ec91e629dcecd1925b93e1068393e9c9f5c646dce85b1c458a32cdee0b71ec6f22d26eba795e8d84f96eeb46ce73fa1625c79a8c9f31ccd2bd4ed70fa648ba4090a30aec11f4994ea511693a3464a1441d4a9391b39639463bc8d27d76c3)
(k 8 14 0x18f473dd0b47ce341cdca72639934f2aa3348dae8c9236733319a63a9e468f742cd741daa8b322c0ae2ae8e3b0b0c1aa85ee72223fb9aeada606aa71ac238cbb9c98451d8e3dd1f4cd4a31c31c4a1aa946395430ca563974cd348696a94f29e639864d9a46195e8d186b8b549a28c61aecaf166779c683a9ecd14a6196ec73947219a638e623790fa268e230cc73351a3c861a6ac73dc5e5334df721c711b089daa67d23692d51c879b34c7083aed1f1551ac31d64685557b54d22bab0b54ab234c72eccd1f5020eb4098648d25391d6859e683b344da9e838bb3cd3330d0b41e929ca159315))))
(br 148
(br 160
(k 7 16 0xa7c1ccd4dd432878d5241d655a16d72ec2ecaf7594e559c72f3cc5797646ea6e7958b736cf39b85798e5dcac5dcbdde14a4fb1c36c9b6baec95addee3acf32b4ef93db44ecd759dee36cf393a362eca9b5cf30eb5cce73ce5e7b9df2bb6ab63bd1b0fa27d8e38d766598aeb1e639e7697a36af25697a168db5cc32568da16a5336921ae51e040d3772144fe059575ace93e760f5d)
(br 182
(k 8 16 0x3bcdb3dd0b3ad271de246739c73b49d1f46eae0fa649e737a988f8db54cfb37a891b47c6399666946184ea1e72f47d0b649f6935d09f75a4e24eeb979968d8bbb252f7ba3e859c67392f39cf746d0b47c7ba368fabd2723e85b5d6f4f0c750cf328caeaedae36d3739c9f3259a36ce339d5e39c9f42dd693a9c6598a5197625eef39d9a9da4f330eb59d2f35ce7958444ab579d64fd5b57d8e5d9472b1772f266a1c8dde938f335cc73bc5db9c578ad6392e5db8e3ec3)
(br 164
(k 8 20 0xe7a7a66569e65d94e6d9921d4f329cbb36cd5326baaf2baa9b5c6a90baeaa6eb11b53c9527d8e5d95e5191a1549535479a370ac315d57846e1586758b41668fa16671d48327c5595e8fb2c75a164fac6c7075aeaec14657adcc7a797636c9f32c892dcbbaeb5c57563959ae7993e2bc8b1251a3ab0f5215e61954bb061b1caf2a90a30e044b91653877578538f6774e8af369865d95d888c34bcc385649f4638d4b2d5e2baeb2bad75d95a1e76b27cdb4446da235d619a4bf91ae08eb2bcbb20f633cf1253d07d2963bc827d4753986c718a64abc6b98658cc2bbc2a943da3e5ae566186928c8d538f330cb227d9d64b346186bddc4aeba61b0e99ced4a112eb2b45398699ced9a23675d756b1d651aceabccc9d9ce79ace6ba3eabb0f037d)
(br 168
(k 7 14 0x619e66bbbc759af0712f759ae79a67370c3c2c7c14f8fe466ab882ddae4f89f36d5e2bd934f1ae649e6c32ec8895e9dccf0a32b3723e1e73741d1fd4e16ba7d0d725e0e1167998e53d75339b853e163e2ba4bbad1f1ee8da3eabb1c30f0a4bd1b47eba4babc85a7a9435cf39a94347cd7beb1a2175d2374f30ec2cd)
(br 174
(k 8 20 0x18e51c8d2f3dc22d6f29c7d61d2f9db0a55caf5c52f3de9ea5a660c7314bb29ca357e766bd1c57a6635dee34a374f1d74bd48918c99da66af28e28e9ea9abeeb52cc315357abed7c08ef42ca3aae9da9e99bdd2f5292fb18b357d874bc79a6697abd1b58d9b2b064ccd2346e9e4bd2b4cea63ad6712357d3c66976b3ab763a3c1c6496e6398a58d574cc8b29d761164fa4ec732c89314bb29ea9a66c94bd57192a757853a4eeb3bc5d966a9bdcf36b8c72bcf32665395ebb348af25cb71de83aecc555ca72f3333cd4a55d2b61c71abcbcd8d9b371e67b8f76b8f39395e39d0b38e9e52d4f2bd8642d4b38d4f30ef31f)
(k 8 23 0x133314c32969ea5a878512342e9e6184fabc7395685a4ec72dcbb29ecd14f35cbbca92741d9aafb02c3c687d314c9184a72ecc306b9546924c7d294d531457946c9a794e61e0442e9e5398795c2d84ada86a59e691ac6276a1a4685d3c85976739c69da868d9e6b1b0ec3352966b986a192b41d0b32a52b02224af3259a9da9c2aea5cadde9393f83b0ec37d14f29ea525683e070a66afa055ccd779ce6b9672b54d4732e9e75ac67ba1683e545bd15a7a8ea59112ed4b52e1430d47b1df6c21de2be0e859ef4f58e6b7129f1f))))))
(br 156
(br 82
(k 6 10 0x1764958f4720e958a73accd53d419bccc5d96e4ad924bd1748d3b4ad8ef724ac6b12585923dc638b23ce155db895b88a824ae9ac5)
(k 8 17 0xd74ecc4ae34f38c9993b8aa9e41dc6c311761b546e6aab8b1464986ad91538c8a91385aab124458920ea79c755496f22869593b85b89f4c2aaaa6aba18f556b53b6754d576825255dc48d588883abc8a9c693b1cad0e34adca93a7636daebb3489d282aeb5d221075253b4eaf23bce741d11a7ccc75ac2a7a768ba9283a8315256919493ba22e36188ba46a6b1288a82d562ea4a7a7661ab692899cac5bc9492ad6a098f3741c7ba674f22e559e67396e6a992d710799b0c61b8d3a13b99a7419669324d599abc9db8c93a76a79aa91a665b992f7c686a96e4ad92eb22e91b0c9ba0e61a5679b5d3b8a935494551d671a9e156a9aedae41d2349d8e6a90748ce34958669bc85d124a99aab0a6ec962e0499a7e7181caec97a9ce3bc8af4ec83b0c9daacf3504c98a88f2bcad12f5795a49b8d122258acd))
(br 188
(k 8 18 0xbb98e690bbd06aac353c2a85d2b47d2ece5248d36d05d3548d3eada494cb35d4f354c334e0497a36b6a1653a3e9996361a9e62a945688a927720ad349e64ddb6fac482b4e334a5f555b4a553e82cd0aea92695b5d67184fa4683abcbb3ad960fab68695b55649aedaea783490f6d2355a2ac35d568daed4a2751b38ccb2368fa164e93ed75b96d0ab46d764f95ea52758a3bc7f234931c69f2364fa9527046aed2738db64190e79a5e8f8db3cd4a206aba0e97a3ee34fabcaea2ea4ac2a0b1485a4e9793e83a3e528d2ad66a244458927d715255d454fa1867d3cc2bcb73ea92d749cba3a927186629d6da1357ba16c718e57b0cc4ae2c552838d5e4e9aec339461a4aad11f9ba6a93b1cd279)
(br 60
(k 6 10 0xa79ae910cb1ca22a55b445a0428d114896e40a741a56d445865b9031501c9d525488638e54a18ea527502c518a89)
(br 68
(k 8 18 0x45e92af0f740d179ba1683a562049da4bac5690e5593a5192e579d6cb15e529cf4f10b27d1f65c9c4089d204a35592b52445cb6d0692ab24c811568b902a55db5c3bdd68f9ae518ef246999de4ad4945a5e8bbdcbb8f697a9c2ad1777a5f1f08545c544552555a7d5e27449cd222cdb41cf69793eaf1029b10b558ab9393ea51de7b9533dd4742e2e4fbad762755ac913a518b6bad763255e3264e47cbb2bc3ea75ae1ae9393e40aed4ab709f42d920c9579b42371757954a31928b19261b684fabd2209293902bb2449f1164fabd4ac50a52353b57a2a5688d28d0231515a08e345ca726e77a0e8f91e4f9c6a4aec52b1452a2e34ab71211741d1ebb29cd745481c7d0b25f1b20592cd)
(br 52
(k 8 19 0xbb161368faaf31c48c94e51224098e2a99ac08f7b0ae231ca753caf206baa691f4ccaa90750d47b0aecc22bd612ecf71eec7394ea56e340eb4be668fabca72b4d723ec329e49c6591655a16eb9993361e06aa4ad1fb888f9ae85a8e97d55894ed4f5c64a28ebb18f0b29e8bbdec229ea1cccd729f1fa6a7483a3e4cca9cdf0233581cca6a4dd43b686ae06bb151ae22d9613b718ea64abd8642ce330d3f2068598671abb3b5b58e23e63a76c335d766645691b8154d615554166836dd6bb21cab47ca72bce339cd51d6cb14e57b1c32e2e324cb9286da5ebb2acaf31d4da0b5c958779cec61cdae29c97758ef4bef665b0c1c699b6ce7578c931d5a54c8d445874f4e94b49)
(br 100
(br 102
(k 6 11 0x494c34cd71584a72668594f2b5078f98453cc346e3e75a0e3bd1f41d768591f1dcef41d4f5136230907a89e69a8d73ce9315)
(br 138
(k 6 11 0x5757154d994dc9bd444cd372aaa64cd37aa8d7574eb1d7370ab3b4ce9254e6b81063aa72b1d7372adb4a7966116a99e69d356563acf79ba0e91)
(br 78
(k 7 14 0xeb4ccb729cb08da53abc41e66439078fb0c2ed3629d5e29d176b830ccd0b45dd64cd3526693a769ac7d878107ba5f4f578f729dae45d33494bb1ae459ed2f42dd64ccd742c77c7d86187954bc51d3754d2baae0450d2faae44c8c958921761266a1a3f4d939f44cd5635c81b0d4e28d1b14e61c0c8f9ef27578ef45cf729d7691)
(k 8 14 0x614887ba44fb55146839ee5d98685d8453e3f4d0afb0c942a90a268c8a95816a4eab685b4aa757b9020a71d522b6e649998781aa8a9a8ebb42cf7b08bb20e4f996a7c7e9b8d0d722cc75b53b8593b8f95e35caf5bc22f2a52adb5d7b883abcc30a529b5d4e41c92986eb0ee4dced775115e6a861956eb2dc619d68393647aec2aa0ea33093e1865d8e653c0cf708f53b6c538aa6abbc2a97647a2c9f4893710724ceb5588b36c933ae6e8d9541eeab575164ba364116127d5d47a36913687590e972ed02c5))))
(k 7 16 0xf7664294f79ddf488db46694a8103eaed0b3deba99a4a276bb61891a78c371871c4481b6924b69762c82ca04615059a6a9a949422cbb3350230964af52849092a514e719ee4f892d548b14b68c3294e32ed8a75186b6922154c3144d49f56d18662a44921259a57c5416ed70b4eb408a235c8735455234234aac32c8c32ec8d354619665d95a59488b7111d4922d5204fa9d))))))))))
(br 100
(br 68
(br 107
(k 7 18 0x32c6dabcb92dc2a6adaae6593b55e9f377b84f96eeb2ae564adde8f89d1cc812e427e9f152bb1f33e064ed4f2de3679a168b1031cc4291e934bcf35794a122af5591f2bcf35b8b92fc732dd3a7d1e651a068d84dc0cdb2dcf32aeee4fa5e47e16a719e3acdb46e8e5dc9f4bd078aa1626f034fe3f17)
(br 102
(k 7 14 0xb98f94e8dc0c5385ca524091e9f0e64091e99aa2579ed2f5dbbc2e51b8fc2c266af204a72b48f77a368389b9028dddc9b8ba16db15a518fa23d2f5793328c8f46d7e2bd1b42d6ef30db2ed17456929da06eb)
(br 117
(k 8 18 0x9f2dccb7b89f33881d2553446a2bb13e97a06af1768da442bccb40e6e5cccb7ba4e83881445039787d4f92f77a76555115bccc23cdb5793e3bd5523c9f5b9474f047926af20ccb2adee1a47b4ad7e286ab23c5fccdde1de7b5b929454f74fa2c41d564ccef3dd4757857cdcf73bd075d8af6596e32d155548ac1d4f4fc5c2dcaf4e897d1d030cb4eaa73328eaf10397d45761ed2f62c942a7035fa76a182acb753cbf99a7e94946a1d260f0b)
(k 8 26 0x4dd074ac8f2fcf71298da4681a2edb3bc839337795a3b9e65b84ad56ef24af30fa94b6d5e22cf34cd2529d1762499a2a8ba7d962baa7bbd17888f733c157595a54d555164096ef315955d47535e699bbe3e1779b9675b537a9ccc679df5b51c5654d4e902a3a6f1f81823d4acb256a3c0c52c7e172712f20453a468fa864793e979035d23e97c9494ccc2bddf1754d762ed234da3656853a4aaf4ce06859461de4bd5ebb28cf7798f745d0b27d96256a1a92f751c9b455331ee81a7d536d90b3cd6f3b1534bc9f42c5fa7293c5d765b91b24e8fc2d9e13b1f2fca78192f2bcf715e23e4d91e8b206b2cf116b72fde608b8f695a7c8fcbd765bcec4fa5f3348cbba5ef30afaea5e53a670353ddeb9))))
(br 86
(br 132
(k 5 10 0x4ad2f31dae9d8a365c2c9195ea19664ed9655616f70af31d8659bbc13b61555517ba16eb)
(br 146
(k 6 12 0x2933b5d4296069d9968f8cd1e49b8d1615254a755648192733cbf859d661927998c38f879ccc6798e9390b0b15e61c7eb22064f98f0b4cccf20679c7d729d15e7588195ecf2c30b47ca766ab351)
(br 78
(k 7 17 0xde53a17754ccc344461df53549c75986a4a22a7d548fa33715a56110b29dae5781ad5e4da166ba9cd27587793eaf4ed1f998d73bd07464a78d31f61e04a7a2e45ca73cca36b936998a33cd5e4cd0b7591f58477ad2b09a58759085a3f171bca73cc77a3ec3348b252561175a4a7281a3eaaec4f230c6f428314547b13e3da168f995161dc77d2445a4c799d67ba6685ced03083aaa669da32a4c7cc2b9)
(k 8 22 0x2aacd0b98b9594ee6661a14d892e7923e858f742d1f8b90b459554e5355266619a4393669292519e4815391f619d4679d67ba6661a3e4cd0b47f1aa48eb58cb1a5f6d1aef710b7598647d9b5519f39d09842ac9323d0b27c6928dd66b95e618a330a79214c35c9991b49f2059a184692048508b2bd0ab91e6aab8949b48cd1e4b99c9715a66a1b65387961c1c5398719acc54a9a162a65caeef741d2f48d0b46e9e2946d1decd2bd4e47d0746ca323ec72bd864ec83a169aa36cd2925ca5eaf99ca49995e618851fc9b9e64cdde83a165ed4f42e3e22d0b42984679379994447e668166845d3c30a173330c22cf725cc23c95ea7529a914e61c65851e6b351))))
(br 82
(br 148
(k 8 13 0x6650b6d23e95a0e18685a5f5d208c341d2b574aca7e41b6f041de7bcad379da2227ca71e48f0c285061106bb81446dab907941c9d2c8ae966da124b91e53556483a912fa7865a9c42996c3286b8aaea9c254f8f865a6653d460e25ec33dd4f29ea1a7f859597d27d079ce443bcf73cd1b0b37ba3679ddcf63dcf30f3aecaea60d795bbd863dd3e4fe161f427eae57996c329e0f610f2459760a2852e4793e99a53d33605a1308839e465082289f44599e63a3e30ca76b9870a1e667ddc4ad5147dde75a0ec342cc3a16c2cbc289ae3ca7eba1d66bd746b986fb49)
(br 98
(k 7 16 0x1032bd113dd1f23e35c3bb3c9b2fe065988d91ed72fdb623295b2d5747d3b7ba0f5314723d036ba3e5997e1673b2ad23779232acef2cdee839036d9eca89ae2749123dde838ef23d1b41e3ec30af7599e7ba0e6b8b32453777cbcae8bf33d3fb08d7a4c2c0fa51a747b0654e92442478a48fa92a74a20b253a12651888f1ed229f)
(br 168
(k 7 15 0x10720e4ee14c2a0f2509da129d2acc78f92f31d3f9293631e9e14eaf47ccb83e446156d4d5338f96d27c9d9b97332e4a83ea47594e84b2a27d4d656764887d1ae75a9e9d986610ca61a477223e55a4c84aecf72449d42c644ddd6a7a764dd3358ca3d3cc4cec91c2897cdc27ccb42ccb3bae8c353d335ac99ced53b693b1d66b9866110b9dd76fb492da29cc35794fab9374d596a490b9da2361)
(br 78
(k 8 14 0x10341d2f27ccb12f32d4e4593e27d2f8b98648d1b36ccb84aec41d176b91e5dd4e9793e84b3c83a860fa9da4ab924ba9286216fac2c66b29c92b19743a68ef33c83a3d43206679de3bccfbed9e93332ae29d5e4dc53cae7645c8b65bdc35c93216ae65865da4a18d79d90a63d64a3a9e42a969dd864a50e562870732d2b4eccf256d71aeb3d3e930b29e5d859424a7c646ba76a7e469a58cbb49d4d4254fb48f332d4f41ca790330cb38509142485beb0b19ac981625692ee9b9763bd3328e76ace1432ede8dc949ddf6931f)
(k 8 16 0x47e9ab4e451942547495372329bce50b0f7a79768ba129298685d8441e66a3a3e7ba36092bb31c8f29c2ed337798e47984d714e3ea12309971f0c2f73d99151c8d9ca3ed25191e6819468d98e759ae612069b9af3923e6b966a1bde5e29c45cc28da0ea1aec6b8ef63a3681a0eac9971f6194b51c72d26164fe84093a950c59ae95d4e7226453992853abcc342c85ced11b08c296492ac641f0a84ae49da679111f56f234d4e45398685d84c38d)))))
(br 72
(br 138
(k 7 15 0x2173341cd71765f96685aa642c5c59d3c798d22065e85a9c4eb0c41d7556692d51393290a55502b911f29e5398719aca6e30d0ba8a579513b45cc32cc8b29d5622daa49ceb9b861c6517556a641c5d99ec51d67999e6515e855cd7430d0b3554e3acdb40cc311e41a2d560f6a998749575354e57261)
(br 98
(k 7 15 0x42c619aa47a9c931ec618c377ae429c8fb0ccf819b683a8cb30849864b9eddebb049a4a4f94f031aab0b0cbb23dde8399e1168fa561f52522cf68dc0daeaf1ae5197e8383b8c68b9870321c3ea4a43a128b986ef2cc45e068b57baca4a12938bb53cd79d8b327ca357a3ef7)
(br 168
(k 6 16 0x5f9168493e619b64bd3377aec5da7479a9c57c1cd710346d869d8a727cc36b93350e12a7a0f1f0d783a7635d078fc2c85ac66b919216b226e4590ab3a795e84b3c9d90929c8b4cd5e23e85c2576f7)
(br 78
(k 7 19 0xbf2ac42527779368b97ebb23c2bdd693a9f0729ca322e47a0edb15e5fbcc13d5e42576f7206424f37bb5c238a745dae8491ecf05c94e5d91e57bbca191e8cc9d1741e666bb0c4991735d614ae0635d4fa49259dc2c28cab30dae5d90346cbb23d9e0c33daedde2edee3dde71f)
(k 8 17 0x124cd4ed0b1766b99e7ba168fc5c85a3e67c945d95e3485d9793e8591b66a9c9da2285a3e47cbb0921646e3ec30eb3dd0b8b91999867abe9e6183df53558f888d55c129b914e445def613e93719e61a176153612555894e51915f6192841d4f4723277a0f3333d0b2f6c8a9e83c7c8b986a79d66b99e14eaf7ba162f75d5355530d4f8fa0e291ee8da6e4bd33779ae67a228590b8fc24b3ab6b8b226a591aaa72b0c971a49cd73acf746c7599e939af2f24e75a369dc94a6c244d8fa28d1615ebb26d0735c9346ccf28e4a849ecaab228b9ae28dd684b548391b35d078fb0f42751333554e1df6322c51d2f4cddf095d91140d4967907293a1858cf35cc33bc5f9866aa9c106aaa49754f8f84ed56539ae84e85ee61)))))
(br 66
(br 78
(k 8 19 0x8fb0ca8ac3952665375218621b0a32491368f8ca5117e35d6e5918631c8b3587598645aec61b2ab0a4aaf478c34cd4f4948b4d88ca931753d3309bacc94ca186a6aecb2691033ad5f42c85a934f20d1622a5bbacd740d1f42e2e23e85a929db948b33d0313b2de5eef999334a5153cd0335d0b41d1f618c753ca7a0e63d6463a9f490436120e6bce64ab925e45d43565ee53e3ea89079988fb0c93c5c6a5d626cab6a52f2be4f33322d490b5cd3c26cf65f8a359aa9915845118441cf326cbf144dbacb22ccb12b8ad2b0aa395929f44dec23dcd73bccf1df1f0f7b0b3337aaaa2ac959584b99297d8c830a3719a6c2435cbb3b92f424b72ed3681)
(k 7 16 0x1de59ccc4b9271726d0b30c61877a0ebb47cd742ccf27685bdd562ed0b3dd462eccf42d36611de6397e5d897cdd2b53d432cdee8d8ef4ade66790953e3e8587d8390761ca424d6619e8b4fd561ee61a1699a068b519074d89ba0f1726c34a2d5f15))
(br 78
(br 132
(k 7 15 0x6054b95a3e40e147ba366195e9faae56c69466768586b996a5cad37bed84a3a6e77c9424eaf32d11958f78f92b4fcc347d1718733778f73bd1b3ae6f551ee758c37790b3ad3792820f063e3dd7d49633591b6859de186ef8fa235112fa193b8ca3646e3f4d)
(br 92
(k 8 16 0x3ac9b3bccf42d1f0f69391f2fe06859f41ec93758a3819e647e168b2068390e7b9ae679874bde65b8b785a9c3ad5e8fa7642d1633d0b4bd3b8193b48d4f2dc9d96f2f77ccc40d1b978ef35ceb4796f17095a4f292ec6924f33779ae79877a5e8bcce0685a0e11c7953e3ec30d733cc38190b0cf3d9365f9465d987033cceb4592b51ceb42d8f250c341cf73acb71d67b20c422ecc33ac7b188819255d9d67b2dcca51892a2e8abad0328ca730cf29f)
(br 52
(k 8 15 0xc33dceb35c938bf455d647d3945dae47d334549b3bd86ab13322b1775899c9d3b4da3e47c9f23c9b61aec8199e798999f5434ed3647888ccc3e8fe47c2d1520679c7d8623677a3ec36ba9c67a0e8ba6661a3e51ccf5a51f9291f41d2b0933ea3f4f13f8fa2ac309f8f99eb4c9461a368fd48a7a773335c53a865da2ef733d1f14ea79ae47ab2a1a3f15a489f11e4d8fe49c5c6f29cc31f4acc95391863dc9f33f534d8c8a7494cf30ec2af)
(br 172
(k 7 13 0x3ccef4ed1f14f0308f65a069da6c1de79a05170c55640cf35396e51b5c8a9765597eeb1033e820ea5490a23ec666616e8a8f275a7e2e40cef36cc70f29f9294eaf0368f2b9a971fe08779e71f17f2526d07d48ef396924a6c223ea89f632c3)
(br 202
(k 7 17 0x1ec9326653c9ba89f416e7998692a965da067d10865926d73acc30ab65a7653d2549a22819f4c216e57976819f52528d844a5613e863a909bb089b35cfa2567d455d68121627d4e7916e5d877afc4ceab2b41d864ad157582acd453d45ae5923e5da06286cb444ef40d3622eab29d036b8a5a86a7cd453e06a1a7e8fa2355585861f440cfa4924e819e55e353691ae7998681a1692d867641)
(k 8 15 0x53a2e465173ccef4dc9c8f04fc0cf35395649d0346e2ed71565fbac146668b91e53abc535ae4cc8f778af23e0e17f9132d4b53d0723c9f8f820d25618cb0c9ca529a93940dae1764ba4ccb2bc8ca5703445d630d5326aa8aab93133a4d2d034e4af4669e2b681e15694d49ba8e99a069add48cd467612baaa7791625694a519939074dd2b2aaa6c9ca7a1699cec5b906559e68194ed712977a6a83b0c53ca730ec24af2239692af14d557222bd55a4c7c61ae2baa3f19c095553483a4b610c32bd334948e7b8c321d292de9e6590435d275b9761d6b729c65b0c5bb5c425923e7b92e659e6578b75387ba16939e6b729c82791d66b9e6559968f91f93a063ad2732cf745d1f5d8d753a07527d))))))
(k 8 22 0x3cd071264d92e888f6eb30d0b584458d73accf3284fa9d33424ba61ca50313631d46819843084f93653abca3184cb150934bd1b33d2545c6f21c8f41cf75796e8589720c22a4dd63ad3661885a2d0341d46c51339d99e85a3e8193342ccf29f1f1de7999e6b9d60bb2f7ba1635cef3ad036ae84c213435d465d9948494ea197453a12aea0ea7c7e52525590d74cd466788b639766505561692cd5562a09340d2eeb2ed8a810c223e2a2bc8b454f26917625c8b27c2cc8729cf2af2ecab1082dcc735c7b4b916931aca709f22c7a53aed0210330cb327c594b80fd0b2dcc34f924a74590e3c88413dd68162883926bb4cc839ae63c7c9d98ef72930b08f31c973b8bb49a3f291d681b14c27d)))))))
(br 92
(br 106
(br 148
(k 7 17 0x13918a8fcac575465915ef30f33e986d70a31ec6243a0e46aae5d90a1f4af33a4daba85348d728c35ccf38cf32355e313c86b9e6af34c9b3886735cf32ed5726f3b308692bc8d236418b295a14959ae79a4a2c778ef458f320cd757a3e2154647da619e45d7576b3083a468fa4e679274ee663cd231feba849e55e41d1f23475966799e4c34b92b1ec77986718d730cb70c3c2d24b395a3e79519769f)
(br 48
(k 6 11 0x8b40c3adde55d162ae07710a33acd34ed61778a334e06342b0ee54d488e4bc89da2d03428f26912b644759a65da136134262d3453d09aec7d55539a1213552774d465612d2b0c554681)
(br 188
(k 6 12 0x8fa6e6bc54aa91a3dcfa4e48d2162a0928d214d22c94615e9f3c88429645a7c92438f241b140774cd4f3e9065ba5c5da34423909f7587b9c697a2a75a7d5535cf3579a671)
(br 98
(k 8 19 0x4b88431035d46699665d9ce83a4c9f174621090e59042458f615e5d986458845dc453e490e715e35d46619553e38d590b5262b2a6aba291dcf61a89f0bb35cc34f9f4922090e2e2acaba9321c839ee7399e6b97653a2e84a7cca1de6b9eea32aaa72c8ef40c591ca442e224abcc34f84f90e32a12af489c423d0922d59579664d946a4830c7795a8e6ba729726d03109227914e16e9da4f2b5552e3f9ae1a6a74893e1957681)
(k 8 16 0x425611fc8b444595649f0bb654c3ac9242aa39d0a22b888b3dd07acac2850f747cd75182abcc9f33cd74b9a65daaa555595850a812aa9dac21bc8b30eb2889e42cc822c849468d21ae8b45cf33912b2fa7bad7631a68195e45a2f3ba189de469ea9893d1db91a7522bc61a2f035f48135311245571633ce869f9afb9b081a59195a2f3b28e93a2f61b496b12b1f51fa7a7f472c253e569fd7d530f36b9a671a1627cb77ba7e61a668fa2f3ba48579ae88aae71a1681d0c35d5eadc1d3b2966b91f40cd79da8e9fa9f1927e81d8451c91999ae9da864fcb33dcd74ef0a1f74aaed26b21f5176843e923495f5610abbbd3f35cf7216869dd667315)))))
(br 64
(br 98
(k 7 15 0xe333cd710b4f94e52936c716e16e975293655bac4ad3348c835587f0e63f91f3f19d3e1bd174db34779ee71859b3e0675a2c35d174cc7f19d5640d4ad3071a7d8e11633a7d9a2aca5698c446dcebb047aec81b4ccd22d56678e71a6459127b26c8f5286723ca726c8335d6e61126679164d9a647d031af490c54a790a74959e91)
(br 138
(k 6 12 0x16b2eccd4cc77a0e9595d42d176b99aab19aa7a7c51a164451f698ef3cd0b41d9a42adc45d3e85b1c45a668ba0683a163cc46ab5a67b90a40d0b639074654948d374cd76cf)
(br 148
(k 8 16 0x2dc8fb3c41d1f4bda66b99e4f9cea7166a4a22525115b99e7385bb5cc725ea1bbcd338ccf0fa7196663936678f25390ae7b690b33cd347e6b4f0973e916839364f9765294e3dce7256eb46c8dc1cc71cebb6b85d89f48cbb449c67d1c663a2d9a22ca7678a4ac6b6ab2a9c7da75d0bb23dce5b9667785bc1cef6988b42d1b2ccf734cbb67ccc4aec21cf61c28a9abf3f50ca1d86da4acb69a66b9ee95c7ebb09)
(k 8 18 0x27c849378b94e99b9c9daaa6690b3dd756baac538acab63e4ce2281b3cc29c6418cf4cd81bd8e639ccfa79855291953f221cf0927eb5a86a3a9f6937391aa831d4f38f231f33c6399e42c669a33ce32868bc2ec235c08f7ba072f42d55698bb29c84ac6939d68da76f72130b6baacc723e47d3541da6aa99a2930b6badc849ae939198194385b3c34c578f86bd253550e169999e7ba9483936c2a567bb2231ccf212d714b63a495d5a66aaab9f426116e88a0679a3e3cca713754d0955a9e539e6f751868656478ca84ab253bdd0b40cf34b822d1184a2eab22ea55d85392f8491f8ba66aea06ab11f07a2ad24d288a06a504f2348f49a224badda6106569e6d327cd714a4948b1eaed9e42c2dd07458fe759c65da7c2bab09ae657391f42d6ea31265b8aa9b2b59a89))))
(br 72
(k 7 14 0x33d0930c2129351eba4fec29cdc44989661a7759166392668ba6e8fc4403999a2271b0cce5986795e88954793d88fc950938a74a48aaa3ea4b3caaa923eb0eb21c8c33ce231513e2c9ca4451941d755c483d872a586120fa34e12ef159a4a229f1a6e54496334c555394256d30ab6d2742b0ae2ef1494d49bd0ae2e530974c5)
(br 48
(br 52
(k 8 16 0x1eebb34c69a7458d1b5d8ab26ca56983ba94c34ec0c3ccbb126d71dd4a439c66788ba5c7f214219ee42aed561f427a469d2ed861ae9d2adceef156cd042dae9d1e59e23e3e9363591e91a74831e58620d2323c919267d558f323e7b93585b5c85a3ec333c7b99e1fc6b8faed4a2acf366a2c4793948d3a569361de83916bb2772947cf72570b528851f4bb22c9d27633a3e47a95262748347d0e48d0b49d0324f1f6788f20dcec71794656d5254a439331de79ca50b12ee310a2ec7d86232a4a949b738bede5554d56d5353b1af494a556e5)
(br 28
(k 8 14 0x930834eb0cf308524c479ed3acf09d25dde4198eb714e214491ec2cadd3ae52066b94677a5272aaccd206c519e3cd3b4996e651c42ace72dd1e2aca74a5264b90663897525ca40c5d9eeef4a4c7292a6a52e5428e25d0bb48cd33ac9591e6bc2c95b0c85986a7a5647b9d8e2aca348cd305f3ad3b48e5e9310a47b0c4ed7655946e7779e651d3329e9da5623669ac7855b57dd0d24dca9f358197537224e5242d856d5345f54d5b74261652a7d25caa5)
(br 46
(k 6 10 0xb7146c31de72aac77a6ccf0c3729a62158ea5186529e65d9ae1567d21462a96ae2ecf33955529f358f8ab296077123ea49ce34c85729092dccf39d8f29)
(k 8 17 0xe513656b3c40d3a56b0c6289b28cd74295a34d12554c51a6d74eadc51a0673851986d7428ca6688b5555a72aac429ee33c8b9eed730cee30cd734dca214874e5473dd8e40d1f3ccf74cccf19ec319f0b45a944954341cd73bc4e95b1f15b036790b38c4ed5d0313a9ac7d8610e3da569d29ca3334651c46199e6b9e5ce35c9b2669fa72959ae4fe3e85216959ae8fa756e16f1f39d031c58a40c45a567792b3be068fa14c5558d73cc852a6978eb61a4c77a569298ee728692a8e99a9e18672e456da6a6b1f2329c94f9aadb0352dc44dcee31c619e685a2d2631c61a5e99bbd379d86197e84a9f691e75d8f8d753c95877839df855f461a5e79d769209347d3a1ca638c54f4e52342b0c9ba868fa92cf1ca63b9c0e261ab4cd27649a5630cf78fa151672aac8b29))))
(br 98
(br 60
(k 7 12 0x24cb8ab24db3ca30de45862388bac31ae2bc9d4a462b709720c9b22cb342d6e8189b29ceb2cd03738a3275862118eb6a4aae919a6a7226ed720d1f10b6bd2539ac90347c49a068f9ce31b889da1641a3e3152652a5)
(br 68
(k 7 15 0x16e3b9461dc71188846ba66679a673c444593e5d93b290459241c4922ad64779cf295590e0ef42d1738d652935c3891ee74fa226784e88335cebac885115b9144a46222e41a06ab274cf2dc8a3913e5299e5b959578b73ad9a5186ba069f3bc1c6ab84aecd328e225d)
(k 8 21 0x5d0aa210c41561ea5ca331cb730c4211e41966ab0ceb717659906c3188e42cc426b838d5e7b871aacef33966175095d98e9188473c453e1d659a5cab1fd6e2dc832cd864451e16e2123d1616639906ab30c72491462e89e2a86224ca32dc8b1162103924c627d21cb20c734d0330c834b9361946f458847f44492a509254d0b459042cd562cd861c66babd0344438d071255ee730c85b1d3e28ceb2ccd30e64793ec713e49529c442445108fe30c75adc16d072075910a22a53e81956e67884206699f6b21f54d34d3988a52a52c86badc7792e41b0ccf10320cfa23c62a51c9b1115092093718684a672b20d1f2b295c9488ce4acc0ce29d)))
(br 138
(br 28
(k 6 11 0x1deab2cca32754f0cd35dde59adcc713a564f349d4f4698e59b3c176ef4ec83256c74e8ee2355659946c3)
(k 8 17 0xfa936b8bf9994e9f2cc22e2ee0e8fa9e939ae694e9171bcbb568719a46f42a162169790b34d3c599c67ba4681a17592172746b3c084490d720c924f9a4af3e8578fe7d38946116498fe691c59a1af591ae69428cd5684b9a69d924cd0cf4ec928b117669c453a151a59aac3e89d13e539261ac8f3cd3a691889731cb329c35e5683a3e1250747c8a9d1087b3cd1f2094605977a764f9669d22ca33c89ca2291a069d93e49a755a155ac8de88a74ad2ccab11788a6ca31ae0c4ad45946639669325659c8d0a2872b3cd0b21679cfca1a332f1d7172ae4e6930729eaca6a79c7d272068bced1ac309723c9d444fa4d95913b114695a2749b2350a1546b99e69914f20f388ab26ba146b99447d3788ab256a348234d5942c69a351210652b7))
(br 68
(br 69
(k 7 16 0x6b9c679a066987727d03134af1a485258bf918779ae853787d21622ab040d3e419ae79a164b1e6719064d95e339bd233487b0691fc834ea7e22cf17e81a16214e5349de7989f67a4c6995e67a22b7216a991e5b8819e71f2a6bb3dc559265b9e72927c5d90a81c2dae0ce479a45727c698855dc2d9ea5)
(k 8 17 0x17685a36a7b3ccd3ac49b5c559ae5ba22d31a667869aac931a6a533d7624643b4ce721269aacb7958ab2dc5d8f63c946a55689328c539294454d84a2eab39cb733dae4ec66a4eacccde6ef0bf35dce1ae9d0cd35cc63ba9caf678a35591b2748f9ded328d4b0319e35ccf4e8f340c84b3d5e49c974450329525424d75184eccc528d29a8de229ee49c943da9d17424174a622a12cf4ed760ca24a121e89abb28c579174a43dccd76538b7849462166a7c5248f48d555345d4d4539ce85d642ea9242ca469558f31aee729e691c45d498bb28c9735d3e15924ca34d6667d45ca74252947c45d2924d7651b5c9daae8fb4d4ae5))
(br 148
(br 174
(k 7 12 0x72210c431caa166d331c4b8fecd2c879954828d09b3391e3cc931fc108f4fa6918e3491a7113e30cfa19c8fcac9f3cd1a34cd27919a679862accf2dcc3458c333cb76392b525662accf30ce731cd28503390642966bb0f72ca8c7912b47d1659b4c6241c3cd268d976d73dc53e931f208b33dd1f33ce2a5)
(br 164
(k 7 13 0x4ed592b37958c59d3c5650b53b5c2acd24688d35d768b14e3ad1b42e9e2dc8b999f42dce75ae5671a0e4b89d5db0c33d4f30d165998e5b84fb34d753cc730cb73e81f47a2ed0a311054a114c72955a4accf58cd72b4f36d0453c99a4297935d4a214d7274b72951611e9d2b4229e48399ebca15877d)
(k 8 17 0x3e9666995a6be1439caf93a5e30efaaba6a565359993346d0b4ece73dd2f71d0ca9a8ea19566b90a5d87d35ca757857d3d2735c99ad64e4bb619af7dab85da7dcf070932dce73acb329666b5a768494f27673d670a2fb2341cf3b094f9acdc5ac73a0e6b966c3426c253c75ac68593ea7a12618c32edcea5d8435e7657a9673da70b2b15952c9f61ae28494b4def2c88a758caca4e5dac6c3163b899b4f9ac7c30cc71c9163cd3308499a9e638fecd348559665bcac9bd855915667a5e9d98699aec45966f34281a53e3f98e3d214e22dd3330c95a14f222cc72dc429c4795689da6ec7186a30828b302d3186bb4cd4b6d)))
(br 78
(br 56
(k 7 14 0x23e99a4671a7c6b98e4db9c2991e4d85353e79c7d16939ae49cd737b3c465074ae664ac9b48d07858e74bd077193b3cd2b6549da569f8fb0c11629a0c9f1659e7984fa7269a5679895868d1e6678e5618c31651a392e288a570910b4acc3738c33dd0b3ccd3ab8d331d2b3dd339d9333bd43465474e5374ae060fa8cd654d4ae3e5e56188a12a5)
(br 136
(k 6 11 0x4bca39c667a924e4b327c34a76adab69eef19e798acdd4b399cdc25e5992ec33cce771a8e34e672b09faca7693955534a5848a5b8e9f1f)
(br 32
(k 8 16 0x4529cf70f66ba4e18e259ecd291966cf2b26b88b798853bdce59a4c524e740eb28f88f9a66a214a19769d9aeef31d1f4989340d3b9187b1fc63a4a851c966c311624cbb678c72cc5db3c4b17677a46c3429e68d0d2499ce1a4bb61885a2d3330cc8a9e61c7cf635cb32996908b31cbbac8d71aec3255248fd350aa51ce8f83bcd685154652e2592b31f1a661b5c8a30cb308a42966651c879a73715651ab711a48cc310ab72565ba36e309)
(br 28
(k 7 19 0xa33e906c30cacf0b210e3d9ae3bd552552d2731cd325caf3e8cab71265b98618e419cac318eb73e8b7328c4524832b2a6a145b8beb1a5fd654d428b6314acb20c4aa2cc51f72a4c0c3d96e3132a941871f2dd2b638c314cb73cd66214b72c8bb4acc32dcf30a6529e65b9945b8fe379865918a3449d9e6b8ef798d74acf3619ca21c6bb3c698f6a50ce8f90a3db0c4269)
(br 52
(k 7 18 0x35c9307b23d3e4387b23d26e706f18a462fcad13f074ac95a0e5693e918866617e9f22c9b4acc748d078594925c9339c9aa4649c1dc61ecad24c9f23e3ec307330c9b338f330d3334c9b3d9254282edae61a66699ec6ba06798ee5fa3c92a1462a523e919361075d937333dcd318ee33cc9fc2d232bca3a47030bb2b49f99a8e9fa6f1fac83793649ab43da7c67a788b42c7b26e4e3cc4fa06c324daecf)
(k 8 16 0x2dc338d75656e211036188fb0c9f109e4cf04f9662134cf33c9068d091b0c6196e468f35933c8a03cb0cb7ac99e451889a8510347c42564fa564d74295421ca37388f9af595b99e1ce9c93e5bd651a650c32299e9310a39c855b88534c428c4b746964ac88517f030f32fe3e738a61f60647cbb14c3ec0c625f4216354d42d649224c3de4a77cece724b0326aa594f30d0792c7c30e06859074df0abea9b49021beb1aa6a14b2a51432072516e61c7d2b0b76b8e36199e3122839ceb3cd1a6199ca32b4850eb35ce34291a9cadc429395b8c4b20fa4d6f284b0a29f3592a72959654b71))))))
(br 38
(k 8 15 0xcd1ca619143cc724e4b2208690de61d65090e45d9a71124a34115560e471164c7498f346933236a76784db3e9e11aab53c46a22cf45971072a7d755558483d648fa671161a14575614e51a47cba0e25d236b24cccf888d279034a2d5642cf729d3e19a638c4711645d1a526a791f41d8630c93334455687d26c6ba72aca225d2b4693c849b9c4db3c38aac67926559741763e83b0d0a1d688926ad39c75a7d392ce45899d64ef3ac8b34c91b0d0944492bb24e5997e4994e7b95e75bcd1b79)
(k 8 21 0xf72bc6714661a144799e0578c59a42a4a7d49aec8331c10a9399a6a9ba4ee516430c72aac621dce353d0758525429749721c30cb74b8424e561a5d0a0d75b95661a15461462ea14b2214c712ec32a99e210ba0e62a8fe59a4c6253d495850a650a71ae9720d564392631d25429ca6915630d46598a34ddca2e8ca710f707a249f52e519372fc61907075854f33d0a0e5499f41ee772cd765854947dca63a14621543132885394e2a510748c75cdcef5d906799662ed8e8d)))))))))))
(br 72
(br 102
(k 5 10 0x4cd237194a3166e59584678c28b8b32fcbb4fe2a628c511acec54b234d2539)
(br 140
(k 6 13 0x11f19e39d575251f5f96161d44428d28908745c9327d2748c75976a55f9413dd1b38d236796347cd752caf2ecbea46a0ac32761a744699e5454a61ab4678f75294749db6c5)
(br 156
(k 5 8 0x2aaa4a74719566791aad1496ab14a524e6b94b37)
(br 68
(k 6 10 0xbb144cf0bb34c240f345aac6bc6c9d5d892a3ebf286b3a3ebb84a946d95667959528cf07a42a9612ad1ae9da4e40d412ecd3528db2822be9288a9612c5)
(br 132
(k 8 15 0x3948d111847f26e95a3ea4aec23e755dabcc323e93a4626d234aca0a9b27618f727c959d68da2e919b6732166da47275f8cf246a6c9d5e4dca4cac4fc7c578ee4f9666d9c6679ec4be369da1638c4727e3e9193b47dee585415364ea319e779866da3d769d12342d7e2cd232bd9e2fd611dd766d9616188fa4abf0772acbf8fa56c3308cf30cea2ccdb0e65364ebf30cbb4ea941a4c25993a2743dd7691aae810c28d678b08c24a871c7d234953a696188523e679ee6152ab447d1b4449348d665395e3ac919d4e36189bab34933caf45d3b0f74ac7d1124c5da462bd1f7ba2e6ba7daa3dccf45cef49d3b6d8591c5712e285b129dd85595044deea92b0b494454ac5)
(k 6 13 0x1ae6ac7ce30ad4eaa2528d7629c7370eb4cd5953ce33a857a9e496295d184593154a25677a2eeb1df3b0afbad3d3a5b5152755b490bb30d3347d3a8a861a76a7a7692691955247d4e95a275aa79))))))
(br 98
(k 8 15 0x8f5596f3b156cb2b2564cb5a65228c7ccf0e2679063c97628a4c5b93a5187f22ce2498a29f0ba5b93a2aca326c5d94666a7cc2925d0a829d108a316e5fa74d354ccf27ca249d2447d6e67996176931de69a573b55c97a16a9aab1f32d5634cd73353e31097a6671a82b71752a2dd16282ab7792632d234bd1749cd722e77a465d8baab4f8d767abca889f5a74217675a166599e6995f8594a8242c7799e4fa6fa12175916fbaa165793b41a4a942aea39753e5f89f5056e67a2e13ea0a5e5b52f3aaaccf779b61b655b8d3a34c9d52d4b11)
(br 102
(k 6 11 0x1c68d902e736c6da5267a3eaf236bf1b6b72768d8bb659a6919b647e1646e56a535c3a891a167546c816799642d4aad)
(br 86
(k 7 14 0x42d1f24d111ee719de75a2246afc6ba2e4bdeed313349cd73dd1b42d235db3c9f1ee42d41679d6cb2bc4f8ea6b89f42eb24bc9f888e349d0ba0a521aebb34c9d408af46adc32c931a51b4a5115d9165195e1df7d42a82a5)
(k 8 22 0x255af1f1b691a2e9f095534d78fa5e3791f214a35591e4fa4627c8f35cef45db6bb1de8ba342671f21d5332ca320c9b106d742cf7136ef36d235d94e71b3c93a2e36c956b8db2ed9667abc0ce729ae47b9d0e518aaa82394d236dae8528c71558e33ad5732d2b24edb445234f8671c475a5e41a7cab28d1abf0db2552f5d8bb32d2f3bd1f95810a9a289027d2bd3e42d2915e93a8daeb7034926ef21cf746c12a5187253c7c9f739eecb1de7ba46858653bd2942d2734c858fb3c4a5de9599edb5d94d11b4ddce49a5227d0b4a5968890b27d2b4a4f78faec4290b4ae922ae3e88a7439dde4f9caa311ed35f92b0ee8d9b64aa3ebf1ee8fb2cd333d5e32cf74a50b59c8f4ac65a571f15e88b4d6ea5))))))))))
(br 160
(br 136
(br 164
(k 8 21 0x12b4fc0918d9de81933633ce6e1776395a5ed70a571a2a38d474bd3f1632b4ab8baaea3a7e979c66accd15508bb1aab18bf4bd67baccc97b8d1548bac718e356d4795a5e9aa7a8aad34f2aaae95d4feb65855d52e7a8aa673b1c6778a130cb358d224c867966b1a44c518a63a6762ba92b4bccfa591738cbf4bd4733d3799838cd597cf54733d33aead36d332568c24dce32848bb15152ca8a925224cc95b8c40ad248b32c5455326855b51d5d8cb344fe0699d6473a5e2cac52973d4bd3f51ca394b58e7aeb4ce56718acb3a97aaaba99ae72ea66b8e6e342aaaca4fd4b62a7b2b4bddf09)
(br 80
(k 7 18 0xd7304cd31471a2a62a7b990a5cf56351d4f95a7e1ae59aeca7979ce44e6e2a2bb77a4e45d274dce799899a4edb11e9bbbd8a16353cc552ddf2b4dd3339dc7090d24ca2a1796baeccb3066a236a69b6bb2bce31c693e26ba6a98a1546d2b49d40a248a8daaa95124f554a951595ca5e5554ae6a64555356bb39)
(br 96
(k 8 16 0x302c4aa2bccf426556a9a3663db4466f3751b22a922779124c8d22a26cdb6d266a128116559f02c4aa28ab3a2caa6ace77c25590b29ba2b9dd48ba97709234ad5654d337220ba35d1349d025957536a44cd8c853976369a48d2b4cdbce6430e3244a9aceada8aaaa29b1945555224d5489320efc0cf477db55584ab29523263859225199e895a5f095a5195dab29384bdd68999a93c646924e9fd648999848c65133cdb28ad74564695d88dc65379988123499093b9cc33ce32aaa45596cb9435ef26055d29eca8d3796cad2155bc9026cad25544b224899b35)
(br 68
(k 7 15 0x18a69234992b2b08e733d3f315b2315325b8e729aef36e1240cef4bccf718912dd094e939425aa9509f36d17254ef5b889aa671a5684a955519e97a748f5d8d6c255a2568bb64ef62a0427e5be56ab0d75d97f5346c39db29e99f6138c9591e97bbd4a4e5096ad742757e6b88196138e26a7a4ea56c961454d94e52335)
(br 108
(k 8 15 0x46b0d1329e938f39da266907d89a0449d0359186719a657871b0d5944d275fa446398671c2445c73c6d7645d1b61847b5d8e46d4b4cd9e2bd964f5a631d2b1375dc9c53d394ad5d63cec99a7a95b0e0631c40a4e4a9279aaba9cb5c63b4e2644dc6a50f338eba2359550c46d84419a9661f4c8ac2a54082cd02ae97e44e6b611c636c6522cd02acc393cac9598f1b7399625626699c616f2b4fde6c512f31eba9a92aaa8f3b695d255359e8ad8cd53cc7739a631cbf27ccd819c679cac8d98ea99e671c4c9593e35d5940e2e79cf72218e8ba545299b35396f299)
(k 8 25 0x2b41a58b194e4314cd8c9199e82cd673bd178ca6e679c64ed957529445ce38cb14d52eb092caadd6484ab26acf4b39922ea8aaab6a9a6054d49d6d8cab29ca2a95232aca720eaa8c646d5859a545394f5aa8ad747184e94b275750967838d27619a667abb1999933acb953516e9b89126e998ef39e7aa5538692fd09245590e54ad8e255355f91325d86a5718b71559ea8f171cae749d3724e9e9279aafc8482ccaf327293d9aa4ec74e8699a49155475a762a66449092ccaba9ab8d156691731d1b2572745430915322bc9ce614658e953358a991762daac88daa719a8aaa84a6abb568cf34d3a8a9aa177196299a16ed349c529b6759c64e9268ab1c16f1338d2f34cc739ca54e922c512b38d3346d2f53d8a8ab353281))))))
(br 132
(br 164
(br 151
(k 7 15 0x1af3d73a9f1b4ccd352c31636a3bac8dad299aaf0b50c575b2ad96f57cc730e7a51d3d7595d18e56b4d3f85cac5ae569da9e048acd564ecad5bb7a866abdc27ccf85a76a191b739d67baaf3726e69a66ef)
(k 8 19 0x2671757d4351d4f35d3f1474f46ca86a38d79eb9e369d9a133c9d4f4c519ec74fce519e6a976b371aa651c2c3474ed1739e373d758b09615b555b78e531ccf35eba314adbac6d574fe161752bd529e9cb1b19667c2ceb38e673718659aa62ab335753b9bbbcf70e32ccd78d9d677a2e2b69bbacdb46d474fca9bbca9a6ea3bde664dcef4fe771915f13a53b1c5498ebf2be2e07f27ede5f95ea989f5768f171a663aa75f6b83555399a8e2ce7a1fcaf62c5c4f5538bb5cbf75854d55315a65bd636397f1715da3b5d5f859c65fcbf4ecaf5ac559224093aa1dbc2175d52caf5099a4ed84a3adae354c5797ed57b857adcb1b5c57e7aa9a66eb2de99c2c4cd53859aaf79b9692364ed1d5b3646aa6ef738d0ba786396643986558c76d9af1b3dc29462d74a96397e61c2e7e2b4a9a669bc5ddf2b))
(br 148
(br 155
(k 7 19 0x1274ac35d8e3dc97bae56728e37786b9464c93e9fc2d5b3bd3951c7b9d616f7327ddf2b12b85b8c38cb37793e73cef3a4ed0b33ceb39ce53bce31d677ab66599e73a163bce79d93e1972b42dc79dd4d743bd4727cd9147b5aa67399e9dbdd2713f959af0bae9cb6154442ceb638eb9f93f05fed6a9d75474cd6355bdc5ba5eeb958b750d274cccf39ddf6d)
(k 8 18 0x759b2858c71b71b0b763bac284af759866cb5e7e2e69daee2fcb7356cf5d52ca5a8b4f6455313b9fad6bba72364af16f7727d5313f50acf3baed84264ab608db2de5d93e57add4f5095354db5ee2c6d72a41ab73aea96a7b2216e6ad756553edaf746c1426298269adcc3b294a9dbae5e043a86bb815ccd9a38b9d746298261d945ceba2054f52ecaa16445de76a3acb611824fd42ae90e61db5df2b24ea39ae29f2746cbb51cadb5db635cc331cbf1572bd3b6dc9d2f51ece2a4d938ceb728a7c6ce34ecf7a985d9965bece27d665797e36cbf6bbdd5f2162ca5d95eb335d477bcbe564ec264a962cad4b49ddf3d0bdaa6db9e86d94a5fbdd474be5619930f3ac8ac2b8d95510a1d6902285824cd52b8db5de585cb43))
(br 149
(br 108
(k 8 17 0x29e669369997eb7196b5a365acbb334c552e5e51d275bd7e45d5e9f9631424c926b311659c4d0b5bb5c6b9465da7c45cb746d3f6bb0c4f906af94699ac6a7a4ea50a3c2d56a7855a9e63a656e57d2f53d47528979aeaf95eb72fcc32ae268db4c59926978b328d3d6399657850aaac7102d70835555e3fb2c5156b9793eb311666afd561025793b610c1556ba57ae34509b859664eb1d6ef70af334c327cbf52e7e21644adcab27e6e2ddeee3)
(br 101
(k 7 14 0x1564f8b757b146d8515b8ab3dd4f40a74cd0d72bd6ead09f22c59ae9454a8a32753d2ad02a515e4f85b9b6559bc639569f274af8b90ba786dcf4bb13ea7abe529870b4ce4e53caf7ba842bae34f56e4f9568585b93eeb18e39adea7c2e2e2ac71adcd57b85f96ef746d1327c529570b93aa44f97e5791718f272ac9f2fcaf4cd1b6d986c1)
(br 157
(k 6 13 0xef5bd610dbae855a6e63bbe4e89cf43153f77d6cae8c559ec2a7aaa34e8aa9a862ec306c2a9b6cd52de4ef738c56d69585532dd6f4fd675558e4bd5f53da631dc70b)
(br 87
(k 7 14 0xef31ca12a4549423bceb34d8a3bcc7538db4ed1c5b96628ea9c6db66992f4ddd6314a777cf427567355456da7ea9a4e9b9a677ccc6698e35cc52857f1eca34bd562a4936a94a284a95bbdc4fd437794757d3f274b36385b957819b9eee3)
(k 8 20 0x414e90272a64911563dcbb5b9023ddaaa9097a6eafa9e4f98f0b4fdae31c9751d4b4fe2654a3651d3f1472653f4cd4f3156e61d95d653c9f1525f335b64bcbf4fc35d5550d82669526ad95ee31543595de31c66a86ef3ddc69313a8c8f73bd5257cf71eebf3bc7b91b608c52cd536549e045baa69b92a2268593e9faddae13eb72a58a6682de16f76387bb1c334c58ba8e2de166387b2dd437bdbc8daa663d7c63d3c7b853b1e1699cfc316ca63a7db6266b731453aec53b1cf718b2f27dd616eaf9b6bb156c133455b14c77785956ec72acef3ddc62babaa8ac717663922c5334ce89f9ee054a49d1725e4fa7ed73acef38d86a1)))))
(br 141
(k 8 19 0xb335d471ce9794b8b8e515edb52c979b7176b8d745e8ea9cf42335d45d474fd5393d849faba65aa65998a1ca35e2f2f9ed6c93a668bab6a9a8f550cf31cbf24edb16f314af34dae6d99e52a8f179eaa69fae34f28eaea9ee317b6da7e6c8d39793f99aa69dc4c8b9179d9ae18a5db6c72d1ce754cd993d0c6b9526599e2ed552deaa98f633ad470b350f1e58caf5ba8ed78b93350ca3946639965497e38d5767dec38d42549335d72867d54e535e7f37)
(br 147
(k 8 19 0x1334ecaba76aea96b1ad6a39766b9b617357d4b55e169da8f170a14fabe6795edb2fec2266e758cf735ede1ae619665197f0b63cf54f16f4ccd573a8e4f5174ccd56d86d97f61355eea9d0c1b257adc57aacc76b9612a54f31caf678c74cece42e7e4fc4f97e9f95e5da9e67b1cbda165d99f616d857ccd3f33daa35cdb55c6d99f47a9c4c3941fc8f32ccf53dcab385946b19555756d5656b296a6a186595e39d9e5fb96660d733d8f0b899437b8585cf0b9fcdc50d56286f79d8c528586678cf586269993b30d33a98c339ccf63867aae62cce6eef)
(k 8 23 0x15753c546bb3f19e50e8f17029e8e9ec5dd67399e4fdc677cdc355590a7b2aeab19664e9b345b3aa659d632cd53366da2feafb2d6754cbf9e97f55c6d97f3dad856e9abfdbd532feaaa18d32fd5b36d7b5dc5799ed522f5f1ab5706999f4558cd98baaf6719e5699b3f89869d9350d766685f9cd963049cb149caaa7298256b2dd7179b93d284b6ab2ad9662ca9daeccf89aab4554d4317675cddde0bf6d96e6199eef1b33f4ddc7332862a6a2c655550cd5998b3314bb2bc73bad3332ccf50e6e9dbdc1535dd76f6a19665cd4fb78b7abf5d53dd69f8cf28eb9d1432ccf3ae2f370cf2fd378b9b73d54e6671c2c52c639ee6a99e5f9af5b8ba9e354cd5a55d52cd734cf7a19de15b75a871728ccf3de6e31d37858ae95a4eace5db1c528af4e4bb63bacd318e54b3c679b26bae73f0bb33d8e142a7d95514ed57a2bbe272f))))))
(br 96
(br 102
(k 8 17 0xb2a04c51253bd134af325542dcf349e6e55636a2de5699a8a8a2789ae917494ad40a243bcf344d2b5573232277a2697e6569aea2a332a2de591554a8aaa92a568aa866a1468ae65029926e2255140e4a8a8bcc2c44c95514566a99abb5908aa2e9f2169794e44ab51b3ce6e3bcb78990b29c89184389129b82d50b16563dc9f22440b14a72b64aa917992ac2b6a8a2d292a8ab6a2493d850228481b892b14256c956d54842d125089dc2ec32b3bebb292ea265255d75a0628dadc2ecf7c6aa235e528d092a28939498a9906262a46ba29c46ca42ea244cc54c52b55319)
(br 72
(k 8 22 0x49cc8a86a9b52aac55134941c94e2acdb24d024f4c5274b3234a70e42c327515ce29e0649a073224c9d1b4739b649e64b2156409ce6b8b2bb1d49315ec5156a2a9eba1262caa297d758639c7b98adb0ea2eb0d2a1669e9aea3a9c579266bbddcb19102929252c9614f5151666a166ba729a4a1125465272bc5193735ca11bca32fc9d23e4e57a7dce2ec4e95e8db9d26469a68984f92a729bd1713a9311349caf39ec3352ba72d65863cc9b34cf72bcbf44d56d90f34f8ac9d45646f3a9b440ce7ac9b2a2cd5562ac9f4986f07a49a2caea2a9ad65b649d135151b164b0a7aaa955ac9b3352e8db4aa248a915acb5412662967196a4d53a91a6c84d40c36c9a65065ae93b1918a4e8a45d40893aba4d6a428aa7aec64da18a4d22a81986539034e994ae94e49a066d174b20ba591947f2347524cd97284e9666a99)
(br 172
(br 146
(k 7 14 0x5691a409a49924eada86a9a6e4c9649395e24cd92bd5589a245ba266194e579ceef5442c95f032263dcef50d37b185596e73a24d91ce812cc595d85952c8d5e55b1c4f7584d96b8e74f55b5455a40cf72b6ab350ca2bd1a4c96e15b79164d2a9)
(k 8 21 0x28e6ca7b5d2b68595e6cd153f1614ed439ea8a6644fdce14ed7819b265cde1632caf3660f271ee16b59e4eb0af33750e16206579e6b1c9e7a45caf4f5556caa33515554c65cdc72aab3d75937554ef41e4ea189e966224eb9ba8717579aa22f0750cd561ccc9f86593b3d3150b3664e24f3d42c61a2ed95466a9d8af2cd272fccb40d3f34c5f9a6b72e62bd3f9bb6cd530cef99c4c6195e32ce73bcaf938579969d9ce9ec9d5224f3d50eba35cc730c89aeaa1a8b792269fab6a7a8791286ab91320e69366eaa2d866b151ae2acea26e5b9e6eb26d1335d0222e2bcf741db659936bb51c9331cd722cb74692a4c9863cd15a284991a4a90ebb3cd471269b1264498aaf29c7b98a4e94e1949d314595d95aa3953575e62d0cb2bd124e8af8ad155226cd715257a9c1bc8b2a4ad29d5e4dccc549aef7136a1a4cc3265cb19))
(br 52
(br 97
(k 6 11 0x4ea6b3d5744ec2c42d454566a23c9aaba36a84af4993a9914f5166ab08b2d907395e93b6cef368dbaeca4e5)
(br 137
(k 6 13 0x42d454553511b1b64f9de6dcc9332ad459ade481057a76db5d8ab4ee162bd8b6909dc1db665a065798e5f9dea92765095e6ba644eddef31e6d9)
(k 8 20 0x36cef3cce52ec40d076598e779761425da7694d8c72a8e5da5692d4c8b9de5f977434cc5dc0db610e5493a5fa06db4c8ef799372fd4f3bd2527b2b1b695ad694d0dcf2728a9f93740d3d51cf393979585554f4ef9a9171b693cdc54cf4ef999174de5ea197926a72d54f336d6153c6dcf5438d854ad2514895a5b7171525094e4dc6c50a665639cccb6d033bd3526b6918a990831c5564f97e6594ea99286d94f3d4dca5a7f2524a99bbc539364ca4b2b1de6594f4339652eb13e20675a2d17494549126f20675a8735558ab3ad3253d3b49895a9e4cc6c2a577254a4a1c55b62571b79abc4e89d204ad6d8ef27e7ba16ababb3754d274ed2f46c81237a95b5120ef5da04a72bd5d284e5236522bdb2574e54d53246d153bde6d7)))
(br 42
(br 68
(k 7 18 0x45c9abbd030ef5d9064fb6c9535cf312a611de5389f5789f498d329cef53e06739559d89f4eca72dc932c9e6464e76ba522ddb2450a13666a4aa525d24a28ca72ae32949b2aaa04bc942b09694a6bad51354a6ae2ab5d4667645cf329d5e575351654245c956cd1440caf5389340c5d308ef509b36d)
(k 8 16 0xb89df3d12a24d1b5d02891a77cf452bce04508e2b4af3451863094e4989526c6d50d274dcef508eb6d039b8c94e509524a041875d14524b95763a872abdee498c211ea32ac9b1767b9263facc515ae35d43354ca26936a713bc0b15020510e4de8b98a53abce705150d2f5da2e5992653b0d2a12bd6a0495514c34ec642286b9d6b6b9d13354db4092a590c215e2d4a56d3a96d21cbaa283cc44cea59cc8d726d1330e6ab8e05454e89593e79d1445604639e68193f35119ca9b46b986e54689f24caf26c8d44c8391350c50892a1c1d195b4bac34a85d9468db5cf311b42cf36badcab16e9b44d02d9))
(br 162
(br 148
(k 6 13 0x892873a51ef30739439e4e2cc8f7584494e4c8e2569ac8f236b3578991c49d618e52255d275af190f359cf751cef35e325c4e24490b2b4ef675432b)
(br 108
(k 6 16 0x11b1949d206569ba32d73dc465aee73ccab102284952ee568da2a8ca0e9b0b331c9b5b9e64ac4c4c94224d2a44abc12a4ea845995846932938c45927449a2e9583a32c3)
(k 8 15 0x4dc9d21657a664e9ef1713a2bd339ba8f27266aed541ca40927915a6caaa9354ecac284bf4ed5d8595f1313b39d3eaaa8e579e7150a19395e8a8578ca77a179d115aa9decee647ba162be2b5dc48b2d752fb48939b4ef1de97a56f233b890eb659de44d4f2b4f357de43bd15bcd85699aa242571753dd61caeb4ed2b32e162671b4bd2b1432732e0e29cbb3cd3677850a76799965fc2cb9a766597e77cce2632cf33bce78a832cef3cd1245cf3b2aeca7112146aa508e31557aa46bab63ddd679a2632cf71cf479382ed3f274f373996eb44cc33bc254891c4ad3591e2a566af9982edd661a8e6bb9ccb1524492aaf9582cd5272a7f335451535e7719)))
(k 7 15 0x2c2499de26c73a9c6b936938c8933bed281252585694a50236ccb4ed4324c9b1aa49b5c4f9b6afaea2421ca751dce4d88929d5e6591b29e0629cc5408568ba62bacaf49aa43a8ba5685d2b552779caa10c250857926a95458a36c81284ef99a171320e50912d90ba6d9de569cac3)))))))
(br 80
(br 108
(br 137
(k 7 15 0xe31ae8399671aec6b996b318e439c6af22e09363a2e59cbc629133f6b99622d5e71aac206ab6395e7192e838d738ca362a644ad8e8588dcbc49a573f6b85197641b1c8f27487839c657b0c26e47a96aba7e455392ee5ee345c3a8b25d907076391b274af22e85a7e4193a7d21d52598bb4fcaf146b36badc5796ef3)
(br 131
(k 7 15 0xc538c4e54a579aec7063d14e3528e323d5e4a51b23cc76baec29f1746c57c954acb18e9f8af3dccb1aea2cad1b4cca928d3f5bc9c13b4fe172920d3954d2528a9fa4a9ccac959771b49d8e27e43a7aa7ca53954d2549d3324e99cad434f82ee36a52748d93a99ade2ec3)
(br 113
(k 5 6 0x16e61cac7395e2bca95b94f4fd871b0af9ba8715)
(br 158
(k 7 11 0xfed726d4f30caf25631e4e99915ca94f8ba064952b4a493e05176195416f1b6b9365793261db431e36a7895a36d753cc38b94b6591b2ac9f31ccb30e0624ecb2cdeea506b92f176195e629354dd4724cc5799ee91)
(br 146
(k 7 13 0x4e53f6bc5cb0a9e49d3b73c6c586c69584fb5e4e2dca3a792b61c2c9c89f54616cb1634eca353d8e579666596ef712f5999920656a993f51d2fa49279abcc39d664ac9f4fd174bc5e66b276184da94f327c8f1364fb0d7613e97a7f274ed57030f3669223e96ea9)
(k 8 20 0xa3b163de8b6f2df6328f5f53d3f2564fc8927f2b6b93f4ae8a3ce9e9dc6c46d7646d97032c69f94616ef78d95e5d92b739e6256a7b1e072f23697a77330c72de5e9fa668db0c4dd4f30e3697d0c9aa7e818f39584f9464b91ebb32c9931cc518e54add3f0c73dede31d3e31ca3276be9fcae1661862c2cc331e9ea1c9ca7a7e334c3295450e76694a619af0b95ca40eebb31caf2ccab7389cd85aea796e4ed333354f2bd9630c9d1375992646c9118ea1cbc8b27ca3abd561576327c93acc935b88b2ed86d70d74bd76a79666395e59586e70af33596f795c5c99a1665a0715))))))
(k 7 12 0x23692bac92abcef49c31cbb234cb7595e4f64e690cb758ebb2a728a9654ad3945676606ba575474e64e7d06598b2b2add69da865da4f6d0af2ee0eb68658db57c6cef95d1485855cae36939de36c57902ab92863a4eab468c749cef4955acd))
(br 108
(br 72
(br 98
(k 6 13 0x599a671a9473a4c25649acc8b2edce719ae69a7c4953349d154653ef325644d6623e2ec30a5a49022fd5299)
(k 8 20 0x8124cfa4594ecf13559919234e3538e727d2649ce729d4683b0c8d9c67ba0e858d74e64aaca2e89889cd54723ca393afc495359c883b0e4eaf05fdae43a92a9a169e95e99c5cf723699a4e85b3d135986b9a71723292a5703206579cf1b2570b166958ee4a92e57c4c45a364ea564fc1ce36192b0ee1ed0267c5c8b0d737abe9799f0327c85a4e8da26b338d76a521689a2e29d1722e8aa7cb3296e219e92c0cf745c8b9ee9f1e64398667acca5a4823ccf5594f0324e7ba7c559ef170412eaccda256a1a368aa276114a8923699a2b499a90327d170ab6b9e63e93e22d9e71acd02cd1ce2cc8b2bd9e41dc60facf29d9a0b32e9277b9c689aac4591a34b3c9f5faa42bc8f52849ab252d246d27c959c6e50afa4cd5865486526a4112b4d52f619ee30cab46daf495f8a949d1723ca4a2620952ab26ac32059a99))
(br 64
(br 102
(k 7 13 0xc6a9eaac94e30995b976529672b156738775b99e428f738ccb256739c791528ab0a94d9063eb1c639eec8add324127e52976aba0635d2538d2b1ae67db53b14b4f8da2a4ae2f490fa719274ad135292546d8b6109f5288aa5e7ba7d175b9c608b5b9c65da2a9f1ef176295289)
(br 137
(k 7 15 0xcb22c28a37b5c7d26d9eb30fa4ad664d88b1f5aeb7071cac8322e8db5d6e40d2b41cb713b215ae4bda665c5cc722d7624e8db5c6b91e7d22d66a518e14a41a5c55a762e4984e91e41b1d175b966c50cb5b88daed3f67aa454a5e5d99ef316e698b74f5ae5990740c4f55359a06d738f227991299)
(br 162
(k 7 19 0x12b46d3f4651749dae4dadcab2564d99e8cacc8ba662164ba36d340ce723685a2ec71aebb29e4fb2e5629e5911746d765591e5996e6b99667c6481a24f7167619b81166bc2e568dab28bae2b71124faee0ea525679a6ea796631ccf3cccb2ce32aa895a9512a916e7393e5486b8fa529524195a6e22ed74481bcf33dc832b5548753d6699)
(br 147
(k 7 15 0x4cd96ab08cb3cc76baccc0936ac917534fa99adc559065d8cb51cc7818bb2dcb373a6658459c946396e4194665a7f2b53e162ddee4ac53a36c74fd5383a945d98e838bb20e4eb1ccb8c9072dd12a91ae2ace72de5646d8e39d1b3dd669f9e6c513a3f99162a0e51a0640d0b4dd076391299)
(k 8 21 0x2d69fb9cd332cf741cb713f95a8692a364accb34e2e12546dcebb31d3f81883292a8a36bb2c29eb952b839eea5081a16cf34d6620e4d8838111755ce67d5b8d263858d765b91b27d66418b7cad1b50d4758d194bda69fc5c5ba4a4be570b17663c1cf71375d88f27d1b63c0d4a2dac091eab25622c8346c8f1fc9d8ba7ea527c9fadc95a2af3628b74dd03314c718e5196e2156681a945b9f46454b6d0fa5192e81a2532d70679ce4bb5c991174bcf739d0b4a5aea559822f8112555ce67d4eada20ca352b5d155b8b708325daea52cd8a54d3c4fe6e83903554f318e5ba0e5d93262b5e4a99a2b59)))))
(br 48
(br 98
(k 6 11 0xb8843b1c8b2ca9457516891b48993645d0b44ce3528ab45c8742d322edce798e345c8f61a5426d13335564c8fa39c73aed4aa9)
(br 76
(k 7 14 0x82bcb5d2539c53b0c116d75590ebf28c105ca9a91ebc8dab72a42fcb73cd036b986b69534922671a0e09b5594e43b5c8f6384a92ec329c6b23da65b952a507535cf351ca5819ee8b8d723d8e29cda4ac8f3cc8354b34558da4386691e8b38d6e89)
(k 8 17 0x206a1af2451e7490ca539b4b0af253cd495a6a3ec5c8917999a569488b4a6ba25647a3289b1d2750c9f9ee69c5c339166999e9fc0ca691b38d0350e5e998c75365694dc4b2495290896ba872b12f2dd374a5ae31d039d966921767b9a717177031368b94e47b1e6a33c35c6b63aac8391b4a5ae35ca332e56c31133392f9d86594e2fe4d3b8d8cf459c669aed2a196ab0e6999ce6b8d769adc83a569790346dae949194ad3d237079389b9daec5b9569d976e327a95a52859c6c30e361d0dcaa51e6a1a0e7b8b733cf31e669079a7e45a356e7d8984512a691f536216519ee71adce70679c89724e567bb1c33cc78389b8189b4ed27738b72ac8b39dc6bb5285b8fb2b16e8333c44d2b5bbcd9aa9)))
(br 84
(k 8 17 0x53ca716ebf50d071264c93e1056e5599e4953f4ade6af02bc9731c9320c1d965992742d9e22f2b53d0724f0b2771b7392731c6593e63cedee082c732ccf818959067290445ab292aedc6a51274ed0338ce731d566789f32cc733ca239cf34c8cf3e8c72eccf52a6c14a46b1e0e4389f91eb724c8d22dc681841b1d3221c8f2cd7e5593926c9ba36bb2bc2ed395296e7d678cf79c4c1948d45ef21a4871b48d8c8b7554c54485594e678b37996eaa9066d1ce5f94eaa99e799a4c8a92a39e6aa93641a645b99e7d22482cd)
(br 44
(k 8 16 0x21679adcc712b49ad64656e71a0ec31873b16f130e528d6ea3a9b2710349cfa30dca1e713b8d15351a44f8ee518699ce7ba6f4545a267182751642b5d451af2744ce3598a344ce35242148b95a4e89acd8e31c8da56e726692a7a95c0c20c8b95c2c459395758e95a4e31d3f072571338d861cc852343ea1c8310e6f2248b27c89b8d76a524e3491b2cc8720d1724e39a754a44b144484f53561a4c89a4e44d4924ec311772a4ed7c0b2a3ccd749ce54d68ab729c694e8cf1ec39d074586b254a763a5229c834e9c6c31ca898cf459c6226719f46b63adc438ee13d0345a4e27a67a9ea4b1d2942927395355253d44d3a71acc40d0b39d27224e344cde272c75152946c8938e5e35d2744d9ebb0c745d2e53d164eb154a41)
(br 68
(k 7 13 0x45ca71763355d4d5163e9c6a509cc5e6a9d1372ace345b144e9b4859a67193a7984c93b2b62976678af314559c6bb52a541aebb2753552c0c529326993e22671a95161331727c49d3e9d9a8a52769214a47aee0651)
(k 8 18 0xe51b579579369d071b0cbb728c74d6f2a53145652a30cf39a9ca32cf750c3125663a0658492952daa2945655755756d8cb94237614f58e72cd54a2c3356696d186799b479a729d12a4ea958a4107d334da529ae1af2b4f4a52bd07728c715ea1a2cf32cc315b5031032ce8b5515e32cf431d5395a8671a0e9e8cb9128aacada49d07aa8f35567a1872b4f5075648ba529398aa5c8a5449d4a4953dacaaa66a8b350a5c8a7a4f54f8ba6ea195e2dcaf38e0ee520925455070c76b95e35d335f9075553d3958634d033cc72b0cfa62e048b91720db48ba2b59095b5e16296d78b93d698c3839c622ec338d371ae47b1d478198aa50f753e2ecda485ba066399a5fcd453cfa52d26f299)))))))
(br 154
(k 0 0 0x0)
(br 72
(k 7 17 0x36cf713ab68a5a4abaa2afc9e9c627cef4f4e372a2aaeb0ca4a8acd06527431a49272cca540b147b95e4f91e3e91259475a2693a8a71ab3151b73d07b39c9f2148f2ea257e0f79eafd4a49839cf73cd2f40e2abf5989eab2a3c0d132bc892959e14abf2cd9a27c3499edb0f69312667a047b95e44caf478cea528c39c7ba369eacca32369ea9c9f328fa5fa658aa9)
(br 64
(k 8 19 0x35c539aec72cc29c9d638f759a94d52b4c094a19475274d330b144a4cb09b41e3277b164eaa8cb0c7314cb93ca6da4640cf3ccbb41d36c58cc9cd21078c9e67b9c677b1427d36c720683aaacf32cfa0db3cccf6298e65c9eb25b88f2cd154cc7b9cab6ca49d27a8a9c623cb394b1c94b2c20b5479996b88bb19697926f38cb15d64cc8751c89274cf2cc56c5441d0b6399667ca555a28cb23ccf3dc1acb35d99f3d0cfc0a9a72ae29d05b46c7f33d766591e8905b32d764199e4fb52b8a8ec51c6a1a764196627d2b65a927298b2952871a7e8aa7a4eb1cb30ad4fe0679b3c479e6a1a5659b2c6599e79b16264956d25677a4f912244ad9958ecab6aba9bd259aa9)
(br 68
(k 8 18 0x5645ba727d16e499966791438d7e1c7436599e9ca9465974cd15d5299a2eb1432ecaa4aba36cab32c932deda11a8596ebf32c93a299e32c3eafccf5287d2b59a2958b290cf948bb33ccb194e31748dabb291698a256cb2fc51d2538f3ac533d3913d676f29c93baeb1a636db2952856a7f3719ece98b5331a9d24a67b8eb211f19252bf0af8cb3d55a285b99e51994ad0f471e74c52dab288ca166bae98b296694436ccf2ac5a464772dc9325295b2c8993694b3d55a2865ca465a34fa16e659ce9da92bb1972b4e465a93295290320c358fa47adc5fab555668aea94cd20cf362984aca8a43926528452959e2945d23d9aaa98a71033e8b195d84653f51c9f7590f4523d555b98a1c48bacb545293a6a86d94a35c8f5b93f5d0c3496694925d5927ccd2758a99)
(br 56
(k 8 17 0x2542b58e308529ae9d38d86e51675d2ba5694a8aa8acd18e31ceb719ee2fd1326cab4e8799ceeb18f275b4799c63cc9f57d153b94895a2e81a26718e32acf763a7457a169dca54a1fcdb1c69da7a94a16a55993b4a52b22ab35552624c559849d13a7b9c6a513e7588b4991b49d0b52ca59623283a1c598fa49d4541e52af27a4e8c2228fb130a2abb393389d28d2f24caf4f55d7293e94a959e31ccf1276399f296a93b24a9eaba9cbac79a8e9cc9d6d196b8a72a56282e94ae33dccf2b4a3a722e95a4cc559aa9)
(br 84
(br 48
(k 8 20 0x1195541fcbf23d3f2f2b391e9fbae32aad142085a47a536d33c466ceaa838d8e5d99e47c6555a293b40ccf2feda8718e5f976679329b071c649d5f86a4a91a5698e65926466762fe26679a49d873b6c67a353b2dc5d8c9f47b99e27545116bb33ce3738e333c9caee064986713a49b9435a86bb4ad964f533394cb50c8f9d875b2c931674e4936391f3b94a946a99e274cf44c46db69fcecd2174fa4aceb44d3b52b145754d75aaab682ebacc751d4f32c8d3e96e6299e4f49d53cc533d474a54b4915da49499591b22d5a38d1322ecb40c7b94e499134ec7d5ba0ca18cb94b1a1949962cac4996e1a59ead8caaacd)
(br 148
(k 8 15 0x1b6eb10431cc510b46cef5998a4175e0418a41c0cec6da72728cb2de7618e65b0365455d646595ae9f44fc9fcee3663666b4aba27e2dcc53ce364127dd76d2daa3a7a3bcb759d534fc45acea396f5d2ba7d153574b7209a1b3a7f6d8c93d54d0718d3acf32dc836d2328a9f7220af6d9de692def3272328d820a16bf31c9311e20a72c522c4fb2dd6575915256d4667636ceb3bcc71194f4eb50e8f6d0cb8cd764ea512f929de50cb3314ad8c8495ee779cf2b2866296667c6cf349c95ae2c8c2c498d25b93245ab482cd16d59d716460e62cb364465b230b958f333da1342510ef59e4e8d96795a0f8134e46d5749ccfbd93e65d7493a36b1a57658c9073bef345)
(br 102
(k 4 7 0xd6a19445592619d4a678cf28932c5)
(k 8 16 0x8d214991a4cf1164c92667867abcf7396ce33d4fa19049393e6597e4c91338d9e5b9aa11b4bd66a1936bb51ccf19e4cb94833d19e9d867aeb6750c825589333cc72dd5d4fd3b14f49d665ba8e3cccf51ece2ec994fd473ceba41a2863a872728e31d4793906b31511a6790e4aa8a16446d14ad16867d9c7599e57acc67d0c8224cac95a514d8cf19e65926636864134a748995e36dd6605659d867a376522b7112632d743cdd689a763cd5e67e048995e9d9aa4ce54820ca4ab6ccf3cce3265250db5d9e6aea7e41acb143dce32dd7e29d8e2dd9e3cd3b1b6bb176b72cabaae29cb3e2a17e5d95e67add3a2ac9936ccf629f413ebb38d965f8209672744d9e4c98e194acc95755353d2ec2bd1667b2d3b2768d9c692947195325162a8a194459a4c5264850e520ccb53cf733eea2fccb53ccfa2a9a2ec99394839e9053aa5))))
(k 7 13 0x2b4c29cb34b320651ca230a569c95e5445791eab8af39daf291c69f66a2a4a5574e4c09946162d746048212b51f02414e95a1a58a529815b525535754559a274c52ba8aaeaa698acd28e62a94c34913931ca5208c728cc28a9ee62a5440ea224a7228885103c0aa21afa1646cac4aea7d1a42cd5138c83639655d4e3619053a56871b1c2953a71b0cc2e5))))))))))))
(br 96
(br 132
(br 184
(k 8 23 0x11f23e659ce9d1ce759ee99a465d92b4e95239cb359cc943d3348cf725cbb488596d9df6509f2ed1a4e92ad9081246ca255b36d0e72a63e39e8645e666d9df7902eecaa3a4c85976cb2bc9f9ee4ab665761051d0b515ae0e2a29525cd9566254b92a58a17ef746e8693186a291a56871235525cabc8792ad9143515b661956cb95873a173f50cad51c1c52ad49025c9536d15931d3f38b538518f790b9959a6ef8fca45caf2d4c4447e669191f959b3552667b9b66187b9572b31c7bcfc46d139fa66a197edb49856bdc5495a5caeca7314915793f2a499bbe3e153599df333ad0b31d1b0bf99b6dce4ad6131d9725099a971f3bef2b089f98f1f3be234d)
(br 84
(br 148
(k 7 14 0x58e7e639930b27ea5aa6a1c8d1b32c4fd924fbacbb28eaea7e17495104c699271224448ba4aa867adb0a3c9db636cb75d9661c4a1648b3878c98fbbc509124096ec48a1d094747cefc08f742ccb1ee5997edb1b65b992efae83691a1b4ef3149d3897381b2847f42ccdb68b2b27e77992ad)
(br 146
(k 6 12 0x1928d977650d250d3d51db77916e236499a499234816d8c743d1f0a32cd1f55bbeca316ba3bcb70d228902db9ee0432d8e2cc873ac64aacb77795331db759)
(k 8 18 0x2ca7477a2464de53b14e5d8ab36cd5448bb48ceb44ccb4e91f62d652b09f2ec5da1e5693e4091f4dd43acb9cb7a6e8d98e4bdd6c92de2e32c75a7cbb326ba3ac8fa164c8998cbdc99aae8ca5e8da8ee743ea61cf0b46d132b28cbae7e09da35ce5596ebb1925bc4c9ba8e97badde43c1436f55a1663c9d53192579475d9031b6d85cd7413a49b24b77b90f2fcaf205b6758c536caf77d94638ca4ea361965fbdcbb3bd5632caf1a44ea85b62848d2549d5b89d2b4c5195738995cf4648a72bc95ccc4f62e97a46ad97ebb51c9ba865fc2dd629d1f2cc2bd7651966b723e5daadde22e63a765ba8e9f9031f46d2f09f53d3d8ba7e85a8f3708d2dc815d956ef0cb46ec62051b5da8f197388991327cef54ef33348d2b465b745)))
(br 162
(br 174
(k 8 18 0x7788d2563e89e256123e77a5e89069b488fa326d1948d2ec46a3e69c498958f420da4692b36d43892beb1e87223bcf74aec22ff1fac8311a47b9b6b0a85933d0a1c5e6e31e5e9188d28566779926dde464b1248942ac9a9325895667ab3af20e6591b66521610a3471224184da77912a11de919b644a442348a50aec2565936ca1369de3892222976c9c8d94488912ed926191323c5bb5cf7469594a9ced928ed0a3e2d7a96257d1ee75e84d0b6e564adde64a9f29)
(k 8 16 0xdb5da521656728de52b3124c9035505b9aa4bc5d3f3de6e919de624d995d844e9aa4f4d9ac943948accf489365294c89d9966ccace7276a3a9aa9c7d2f34abbb4297cf447d9d2fb194e9b247d0f36d699ed649b9ee43e46778d9356576115ad4ca503c1196579de999ce224ef4ad232b63e47caf3bce7949b20ca99625332b5193242263f594dc64e5697a368cab22cb2b3bce7b0a05291aa9ba5e8c912bca7a949426ca552e31cdb4fce73bd1f4a4af1329b93d4093d365374aa5297d286d9a49ed645091256e4447d2f8ba5232cd7959de6da04579ce94a7a509966ca557799))
(br 148
(br 174
(k 8 20 0x42d4b51cab06d21c9595a3eb3a9ec72fcbb0bf4dd4f52caf95a46a9976b31124ab2cc30a152e166a9865ba7ea3b5c4f5532fd4f58459bde565d9aea3b4d1b10b48d8e659664bd3b2cc62a7650966b71425d97ec930e56324a7314d716e64cac9d95e5dacccb9bbac63a5e9da8e5da36e705d99249cf53f51d4f8d9ee2ae49abe5fa9e9fcf616918a9acaf752d5f53d3b21642ec288cfcc0a77472fe56db083285762fd47958bb2cd6e7392761889254a130d276d8759d4650b37b94e619764da8592ef)
(br 74
(k 7 14 0x13d27a9bb1c739866b9d73f0eb4cd8669bbca18d724d4717e47966bb17650c3cf70b3739965794327062ab9430b9eb6c5ba969e8d538b3a17e77a7eab95e50eb42bf025096685adcc336458e769fa6e5ba9656e16c25a450b5299e8455f5ace9426cd84a3a6e99e06db2b)
(br 64
(k 7 11 0x4953d2e561059c2dce8d9d66bcfc699969b9ae75b1c65976759655b46bd856e55cac599d62cdce998bb2cda6ef1476b849d3fb0cf5665a55935d471673da79474fd3b4cdde35c2ed265ba229dace56276abbdce72af273be86db)
(k 8 17 0x3dc9313e6d972348b09732b47cc29d069a7e95aad11779251ee6bcadb6891124953747d3e6bab264a6412b36d4238e04c0a7f6962446db677aa7799e885aa651f027790b93cf6c224f3d28ed09b288a9f69724b4d84a9899a3a4699e06da14bb0caefa12bc0a7f651dea99b644d864a5e4606cba91c4959df611eeb1a4ea594e95a7e4f52529d334acef44543b2981b0a84b2a6424e87cf5b62adde2d2d0ac250dbd4b95a246195e73a2239cd2498ef64ab70a50c859de759b68d88d966a12648935259d9579b78eb34c9b9de73c08db3be4f3d12ba188dab76f49e7a36d2b5f68f6913334c935691a3bcd324adb44d67326d))))
(br 146
(k 8 16 0x186d72b28cad2b0b9ceb34c8da9e75a262ab5d326765753b53e5e1af5d9b85599273d768e1d687cdcb7abb3d31475a4669ac347a9b1c6b94b87a7697a46639d657947224d33dc9f11ab911ac730a9d5b86396650bdd1b44cd3558595555d648d73ac6b93375adcab40cac5d8bb0da6f176aa9cf590a747cda47cad2748b475596f31cb7a973d2df33619131432b26f335b9995849ea3f5d648999673b1135b9571f39d02ef236a985fb1caf2ac584efb2abf2b2c34b53c52ecaa795f1b21eaca9e57d4e7a264478b2890da2ca849d12681a38e72fcef2bcf7a1847aec7798ead93ac524c31e56ad996a7a8647bde763329597ea7a7473a76adaae65a575346e66db06ce46ba39c30c898fbbceb314f718a57b6ed229c73bdc73b6436cd248b16c33f)
(br 140
(k 8 19 0xea6d91248e646388db24e76255a469126d981b69472b563b49b45e4a24ca5445cef46d3f36ed281132388d0d8c6dad2bb244d0d1cd94a8b26488ff04659b799365034d2764089d1c491664892a663a366d1333acdb46f02819ed9436ce75a589c6af2123892269920547236c936e7b5d0e7a38e746db2b28d99dd849e98a99b2a2ea99e8435efa8fa753d4087bc9ca9a6e6a98e9fc7c9f9b66aaa733c29431d6739df37aed652b)
(br 158
(br 64
(k 8 15 0xef2dc979d69dace77b9cdb11f39d1b9d91f3bed6a38e73be5e264dbd688fc5d3f3bcdba6f04448b2e653b57573a12ca39d1faeaaaa688bb5cbb4cceb3bc7591377adc8b9dee715742e5693b6cb21ee759deab126db22ee738855a3e9597473994ad5ce044ccdb49f822de99a6f173bd2736d12267c1574db49ce3592be28689c5c59a26a1b6d3f1576da26ef93873acb1736d3f54e3624c779d73b2becb3643bc9ba10ea4695f4fcefccd965761)
(br 74
(k 7 14 0x13a8f904591249f15e619b64893ea118e9b974509b28d23663a6e266e7266db3a8bb364932251b11062c48b711aaeaaa4eb0cdb888e473a8e5b9b69392b4bd3330248b1295a236f4e857b6c6d9d669adc6db9e3632d0b16b51cb77397e65c9c8f1b6b5a8f1bb08eb3bc8da8ee79b94499a4e42d274cd8631d6149d0b5b9b7591b630ce736d0b63849936b5b0cf736d0b566a639cdb8da6e99)
(br 174
(k 7 14 0x7b9d65d8ef738bb61dac9f116489665d8c72e58647d2f46dce30d1b0eae74ca4c47cd24c9cf470a275839584d94691226e4d9568d913992e48d4cadc176c36b9d62ec897791b73c44197534dc6b91a658e2c78fa4f590d785a363dceb0eb598eb639d5423acef48b2431d1146e563dc57a771b31e4edb)
(br 54
(k 8 21 0x2668ddbc9991743cefb7d955527e8d8abcad3f3bd4f27e87d4cdb46ede4fd1b236ccdbecaaae25a12c68d9b62671751cc73bcdbb7de44cedf590ad5658e8d85956babab6afa8f2b28659a8f2f46edf690b2a76b5a8f6f9589ba76b5dbcc78dd84275473be5639d1b8fa6e4cc8ba6e77cacb193a999de95c7c8baa66d9cf1b2b4e78116f4dcad27622999ade48ef43d55e08779b76f58ef222665a2e8d9b76fb4b4231ca9cecdb4cca9a1f2b3bcad0ef64b42289328792b36d421a49339d5b85c085691246caec2611166d8ef39cf732c275ceab9965095edbb78ef39cb71ce57b6ccb638db32d1342c6c96665a17adb0897a8ed736cb1b9e369bc9c22eb3a7f1f28f2bb793f2caa3cae361ce879df815e6a654d3b9b8ef4fc54d473dd3a559df2b46ec34b)
(k 7 15 0xe735cd33ad0b44d4b46c5d9168d96f46dae7b91b759a639ceb9bc5c39d664fa96859ee52dd73f216899a675873a5e3635d3b93b1c4e95f5ad535955552f121d7652b5112a6bba8f99c082bebba646963a8f9946c4cae4ad226d32b0afc7d116196e449ceef05d9231b54e663329d13a49aa6a3c6c4e97ec72249dda65614273a771b31e4edb)))))
(k 4 7 0x1b6acd0cb49b33b4fc77cdc4de2e6da7f33))))))))
(br 136
(br 102
(k 6 13 0x324790e762ae5690599ba3f7914746cf344ca7c7cadbc979206d33523f59189664a74d4815666e39e3f510a7db569958db5e6ba9aca4576b225ebb20659a9ea239cd35463e6286dd765319)
(br 92
(br 174
(k 7 13 0x891e481143291a67988b1e6938f86252f9ececa15d8c4d553d5e4bcd3d598a8932ed339484fbcc8cc0db24c89f15694a05128d1154692240a66949ce75841e349ea9a590f339c975990ea6a0427c8a409e46aa454e1a473a048d245b21568b27ce71ae89bbd032451265)
(br 154
(k 7 14 0x264890428d30a3c9126534a52cbb2c9565d13a2c8f244ab444d3fc295f52d8159d4f58e7a53d33948552dd9129ec89153a696f37104e9773dcc89d6c927606f244d34c2ae2c4912c88a3a9f1fbcdd423e9d204d9c091355)
(k 8 17 0x1652ca3ce67852746c899628f3999762669d314bb3656d5e4629b25de14b21e6c52256528ebb364799d73340d35151992e8aa4583bd865d154c5355225095a5e48b348692dd3a40d79565152b23289a45d2f4ad135e53a8ae6532302a72644ca6626533c0a2b851d6b1a2799079a0733ccd65033d22ea69ce27a5d454ad154d904c8f32b4de2a569148a8d9c0ab281c293b5527e52e563ad13998619265d31445a2ed523e6c88b5da343bd8673a74274bb20d333bd860d29d1e5ce116912cc796a96e5922e4be9e5654e3cd0399a067b711379fa863ccad2ec8d30d0f4ceb2353652d6c2d6493a1f33408a72964bd3c4e88ac34cee329)))
(br 72
(k 8 17 0x27a652b4c51348d14e545b2beaaa6a98a6d2a28db94812541afa914e6d395356489214e8b9266997e73c6c73cdc9d18645a26579365faadb24d5a9274c54c9043bcb32fe7a6b8d55363e93aaa544d59ba26236d70a728e364793ac344db2194acb149d45532590af24e3e57495ccd1730d7627d2f39cc35386b95e739a655a2661d454d6c8db39c204ca3aa658a2553b1913e538b22567a72a6a3ace736c9f22a8faac9eb56ba156739d68b4cca7356a26148f9b66b9ce6ad74e5aca244f55536a6a4d4eb4ea2a27a4598a4ee24d54492aa1)
(br 172
(k 8 17 0x151286a89131514793aa29fa7661c64899d63cd4e8b89f58cad6197614e65b0c892ed3b2061f3d1ce8c8af34cd729c5393a5db0c8b778879a6a5d4d6634ccb35ce7638ef32cd739e2f1f1869d9d68b8af354c3276322fc9b2bcab2dcc33562630caf49e3f3324e9fabaa79cea3a96bc85384ec9939cabc29ca8912b7977c9e869e84ec89b7ac659a7f3d878799766598ed718e65abc9da864649f9fa96aeb0e3e1e72751d3f99ca42ecd947c4ee530f48d13b5985a79032bce752d3f53840d5f2744e664fd4b4ce2e1b6919cf6b4f5134cd171ae939673337)
(br 52
(k 8 19 0x2041d46394e6d5085f942eb2e2bc9431326d3b4eaba3c91a6a489a769d1e5b21af791ae9d964c0d75325e429ef24e9326d1b6c4b2b5d449033d175c49321324ea2b3d11f9bdd555bc875ab693de557617321d430cebbca748d06529c9d456f22ca6481c0cd4367524dcc34f4a7a3e72ccc1949b30dcab8db6f29aaba2f26c98a99324d4a4e22675a9f35bca770240d34b6ababc82b63f791b5448892b6f247db54ee566b690a179a366d9816a6762374f1a6991aa9fa3663a9c50af35d6b87994f3747d434cc2f24ea96f326d3b77da5355764e13246de42b65da966d9eea436c9f3ccef4acda9a91aa123e4da7a9594f4cd3b49f529d6192b50dd729)
(br 182
(k 8 18 0xb71546a96663a364f9a679a06a705598f4d3552953c9c6d9de2acd553a6c819ce6d8f346c9539cd553abc4ad272572953bad131266da267593655894aa2a6957852048fa4e73d751239d3d0f329569293555d508b72ace72532744c9b3ac828b1968d9b64a64e69a764a5d647d2f89ccc5e4a8a7a6ac6450c8329082d94a8611e54d25424cda568f32950b0c2555e1de954bd36698c7556264a4955558675955364891d6899d465ae8eb19556365ca99)
(k 8 18 0x99ca4bc97926da94dd3d57533948b26ca544d5511b5929ea529d0d947d4f4566aa8a66ae9374ce529e9176aa24449b294a0453a9699986baa2e5467a256bb191b23262620d4f1aaa72cc8f6193675a528c8295e5334ac51ea2b4855aec654d5544ad134648caa251975860c32e93a41185261653d4f8ead94a8208a5790415d9264ec641b529534954d49230b651a31d174dcaf252931943cce75997e4d9a64f4755bb649aaa294c5451dae699d6738ef4f5359489aa52c33ad8e39e6ea7186469d6ab13655b143acc39aa75322a24db253d4a51913d26d92a8a528c9048ca5220a345a0759eaaac9568592a293c649e9b699ca50381)))))))
(br 148
(br 146
(br 92
(k 6 12 0xb72aca1a1e6294235d6348c83bad0f9a850bad2330e7e9f09d42d1f739a63ad5f2574f50d5935dee29eacb9cf734ccd8789d28576b31365095e4c92e39ca16288d1853a56b1c5b95aa9)
(br 84
(k 6 9 0x3ac32dd657a3e8793f590db9daf22eccb27d2b29dd669083b6cefbc8c98c82bcdadb29cc950912cd)
(br 102
(k 7 15 0x2569aa7cef2cc104611ec510e4a724c24db64f9a4daad3245c4ad3bc29e552aee256cd4d23bd1a64a842684d348c25091a36ca39aeef43c50a86b4cacda12650aa26d9aa6436eba3bca147d92234ad9aa249589348d374ed351af2b4fcef27677acc9f9deb8a6e9db16c2194c547ccb2b51281)
(k 8 15 0x1b4610c2451d6c91e43092e52c974f9765a5de8d135229928909f2ecc9759ae81186b88755087392477986a1184934690223431cbb24d1a3aa8455926ad0c528465aea6a99186559ceef142498c528532db20e045f53be08629b452db677ad2ad636c225cbb18655bbcdbb886b8992852375a7c6193653d3b56aba4c8619ce99a1e579b542db276759aeefc092b3bc616cab0ae22bcd730ebadbd485d99653bacb08e2a1b5d02691de296b19766998f0b41c9dbdcef1b6659a70f6b9231ae5f976db31cb33bdd635c77baccb2cc65b1c2ed7191a1edb578b1c7d0743c83ccc38976bcac335266a1e64a8a66a1dc46d936a791e6b93e598da3bcbb46d758759))))
(br 153
(k 8 16 0xaf34c739eeb322a674f7b8aa2a13152f55cada5e47ace6187bd9d4f23d724ec79abc6191ee7779471ce61d9c8f6d945335515646cdb67e15e6c996f71457295a4ba4ee73bd6662c64979ee8d9727588aabcc33accd6da7e28eafabd4f77d0c2fcc98589f51dd6619a62ed231769d8e26493ac334dde2a2a134c73986ab9a76717664d6c64a8f439ac1c759ce878a7aae91abcaeb3479a8eeb6d8b933448e4eaf53c5fa865da8e59badde565b19f843ca757c9c50dceab9961a6caeb1ceabaa6b29b248ebab972855dcaeb336a3370a124cc52cc77b0d432e272abab9a790714e649675d16662a7eb6a8719758d494244a86a3b436d1df19669632e4cd9a953595630db32d5e61973675c42bdee73acc779d62a4cd3af3aa150e8b2b)
(br 97
(br 140
(k 6 11 0x598ef3cc8a3ac6ba7691a4d5972a347291a394db3a9262359a992b4aca4e9d13e29d2324cdb7295a36cef5d85ba96ef4bde647d43959b295)
(br 143
(k 8 15 0x1655a56b12648d42b58e36d5e42ee7b59159544bcd156d25ce7639875ac976754f5b6560c5df7118e9ead2778ef54499c0877dac9f348349b449ab499b68a5aa2ef12e939333face14234c9639e6778639de599d4651968d208e222d2306d325855e545839cec73bd423bcc75cd7459a466589ed65455a55d389815c4a79664fcf55d2ba4f8fe49a6572508c73bca9a9e53a869fbcaa249d3b53d512a3812f2a197759c2cd4919965d8aea861070a9ed656d5142893a49a7a55388498eb811762adb545509814d55d29eabab6a1a97595b43bccbcfd16f29505b927794f4a7324995468a1324a95b81208d226572e5)
(br 149
(k 7 19 0x4ecb5a773d3941d677d767643cef9ea9621e4eaba8a9b69aa968db5c919e68da1675acc99296184b1d855d614999aa869f8150c1d6919df5d3aa862ecda2ed155683894450966a1905813652a0eaa192a414cdb44a84c992b69b4954d54212a56a4cd9274e3450694e8e73bd072ed1a39ca1a4c995b54548c8a3bce7ae8eb5155d53c999a9cab928621d3550966cd)
(k 8 17 0x1354fcd336ceb56c29d4272c8c2845c9665799a50a9e1eaeced2f0ab9a74f85a7e799d65786da847721653b2cd92be4e36d3f2bcc773836d1e605434f0db31e964ba4eb31b28daae9d94ba9a7e9ab5c9daec5655f9a9cacb878c753c799ceb33965e2bceb918af1773b48d2f77cf48593a6b85395e49c6ceb27f0b153509ae3249d53ecf3b1679ea77236385692e4ca4c9da7ea2a7491a4e9faa29d89da299aa10e79eaa29daedb62bca711a6053a64d84710d20d29e9169d1d49526702a1335452e446d4249d1b3ad5b6595e73de66a4eceb1ce9d454bb77c1c73a5e14273b6e0e2853b39ddf43))))
(br 76
(br 92
(k 7 16 0xb324d2b31c15673cacd73cdde3cceb4f98e1ce4583a6524d675d0a798e26873594f5691458a5958d54c29f6556753852e84d1e91f39cca09a28b143ad3e599943daea041e66511444a34692bca110cd46b89359a8627b654d5698f8b335d5b2471f50cefbc8f74bd0f46d231a46ba250b0f75991685c7ccae5)
(br 102
(k 6 14 0x1a675aa28cd754f09bde7328c8a32ac9b284932bc73a4657c66badb33228d1f34cf3aebbc53eda104348924fa2444e746d9ce5591b1909a46a86bb2b03bd467544a04465792e8da46aa48f94335)
(br 52
(k 7 15 0xd73acdb31c9f4ac228db15e8909f36f521ce3d449157932879abc4fa56eb3a91b5d1ae7586da56af3ad1243d1fbc9b4a289eb0b59515122bd1fbccd423d0f579ae8fb941955e3cce5758af3ac82a90ea35cf324d813ad45368751766aa1)
(br 188
(k 6 10 0xa19ae559d6e724d351e6a19ae839d6af47c739269195e35e32574a92bd4383a6a4d51550d422a6d72be3f45)
(k 8 18 0xd734d0b3acc292adb0af24d0fce9b69ecd49eb941e65f98e4aacdb2a18b32fd437384ab64ef4ed434d8d321683d7477a0e9511283cd4e5034d66539d48d196ba4a8db51d537289341e6b816b8d747c3a8ba6b08d9ea6eb3544aeaa33508caccd71571f50de653d436da0f5957849d74d73144999249e328da5eb34d4a5a768da469acad43758e750cd90b350e766ca6c750f343d1b4ad661deb32ae3e35a8644abc4aca9628ef4ad66a1baeda410a9328ba2693a29ca92544247cd750d9d3adca49c4f482d724c43e566babceb23c408da47c1c85a56639262bd2354493728da40c7f521dc932bd353951f448f71ee639d72739d0723c5798e83956699cf1f35c810936b8e724d66478a5b5cab48caf8fd76334506d8c5073acd73a91a1d75d544579d76d4a830a568a4d9859a8daa1)))))
(br 83
(k 8 21 0x8fab6bb2cccb41c79a1665b953f2fcd550cef0ef4ad4327e9373859cd51928b2b394ef5b8b32364e906c73bd922ba4aa84896a8cb31cd34fd2b4f847de669a569f3bcc74fcd2d71ca5f851b94ef0f250accae9ca1756693738bb0bb2baba4198a95bcd3e1e693b94ef1ce79a3643a0e859a677a043ccef205072eaa4892849d5b8e51ca77a04a15585daa4b36aae43cd2f2dd3f2fcc741cd335996a198a1a4c727ce56b9de9b20e55a3227d474de7e46ccb48c6babe65cdd4741ca2973439a859a9f1b27f0b50c39e169399737729de4fd5f2cd4353c6b98aa1c652395bac4a94346c8da4dce1764597446482bc9b465254a16a877a7e95a0e8da243caa4a13552f64abc4d53e549467789aa24a95b8ef64956cd)
(br 48
(k 7 18 0x6b9269d08b6491a5d92a499caad1aea19de508c0cd5510efbca57713969e28c64976a1aed1405ad75082d2855b6d0cb509466995435cef3ccbb514cb5095a692a4ab1274ecbf34c8b6d91a5b92655a6c41d4277a56a18a32a46d99663a5677a869eeb040a25465d877d3d5a11249a2d523bc47a2d4255b343944e9128b5b9ce6a8bf3ac8f28556b9)
(br 174
(k 8 17 0xaf35cd527cf71fc93082753643f936499b234a3426d6651a043151f57a249e893354ebc08eb25caf2248726eda32489a28499b4d534a842851f3f838bacaf47d261058a44aa46598a2a4d2508892ec498835651a448b441284696b8ef48ccb11a2ec935489550bcca7a6e49b6d5e276ef1b65b91a5d9a70746c6d97f0b4d846d2b5155e548b4412ac6928434b146ba4c4d97e83c2dd68b0a326ccb24cab284af6d94f9a952599232edde2a4ef8f8812a455a8464a265613e4991f64a2c9726c8d2aca98cb34918933dde669a36176729665091aef25641a6e599024f8d749bcc41ceb469de44adc629764991250b5516b9)
(br 188
(k 7 15 0xeb3cc5fc2c9ac1c91bbc2e66f0f0d25597266c7c0eb4bd92919a6799ee73acea609327702a9116950af34a86ace1483dc5b620e8b3ad2334dde197274556320f4550cd352c56516b596385ab6a1a46639a71f9a8e72bc9347c24f0291ae3572e5cb4f)
(br 167
(k 8 22 0x23435d6e9d126ad2162ccb727ca387ade8aa9691a3f59069acdae551de3bca88da6ca2daeb8db4569a4c0a7ab6a33450f350dce6c93531e3e2cd972713f4acb0cd449b95e663a0e7b92b41dce779b646cdb24e3992e8d8736d96e49a0e73a2d12af09328ce639ccb93a96eb2de8aa963a86924cc09373bea2735154b49cda1cc97455271263ca2cb8aa3454a8a5e5411a64e0515cad853d11f48cab515166aa10fe2bccb3ac8f499716293a1ee62e06320d28aa8ab6e55423ace551512a90de579665f9265152f1de49a0445aa44e926b0913353956e56c72c2ceb4adce30aa29145b912a96aae43bca34ac9b449424691f4ac9340846d84b90da959dea1b8919548893dc934ae6acd)
(k 6 15 0x6dc1c91bac5fa7e93c2c49d5ef32328396e9595152e46ef16e12651ab2db42ccb3ccb99ba570f079c9c932fcc735d0b6491a2bd6e34879c9d532fcc74ad07558b72ad723bccb4d59b1f))))))))))
(br 168
(br 140
(br 102
(k 6 12 0x47caf39c17656cdd3b4cdce39d3b559870307ba2a9953e6ea2a462ecb7516669db6c4ed25a9ac22ecad4ee6ea2bbcb3)
(k 8 19 0x15f331ce5799325454324d56b859a05d63c95ea730c951ae9daa61ca513258781332c28979b2c9ae8a7364aa11b3554ed70aaeb0ef99c4d022668fa04e52bd5a36d2a61db49902caba57a64a3a544cb9702684396ca99b690424ad728ea6a669db9d1f818f71eeab276a7b9e7e4ed1f2bcab574e77795d3dd6b2269dccdb6103739de4f8934cb5d1336cb222c9923e979aea77285d36cad39586116db30d2a912d68993f51d1347e664dd434cd4744e4a27ea70ef41d3f58dd63be27330b2c322681c970a3dd433cc4ddee9194e39e06839de63a7eeb47c9ba0e8fa7ed716e639de9fa671330eba26461d74bf937c2abaa3e052a29c932ecd74ed1313775aa69da273330dcb590a7c7e7a3be6e54e7615eef166779b6898eb51caf44d1f30d76e5998779b67ba5d6f4567f45))
(k 7 15 0xca99785618c7a7af31f0c34dd4f187798fd6454d3731c839073251e2cd032553a5598ec312a63abe3e2065796e83b0e462cd3f53cc71ae5fc0e373d16e1052f2453216e9ac7d2f48d0761a671313b54ca7cfe3e999534fe468d861c7d1b12b135866b451354f532224c920428a9e16e8998ed740e04aa2168d976d73dcd30b264a6a83b0cab44d2226b6f50c73a0f530c92dccb6bcdc9aa6ec751eb325))
(br 184
(k 6 11 0x1232669f98f1f18645c5ccfcc7187038f8b74ce26b08bb40e473d2671527a17eae976aac7c30ce7ca86553ebb3d5c89d50cb9bca8a654f722f1355ec335)
(br 176
(k 8 16 0x117116b1a2f1310f41d8655d5b4fd1328689c9d378b927254c354c8b58d3f91cf445e4e9aa47450c389a0f1511754c87a7b0344d9940864ced47c29571ae5bc9cf739d559ac941ee639dea7a055d5c99230ea753cc3b6845234c36688ba9e8125436c934554f4092a912ca6cb24192a753eca8b8cb46c93a39653dd4756e569fb9448cc96ca2b5d2cac328e394c96ccee8a49d2354c9face73a76595534fe2f47102c2b148ba46f74554f22ac3ac8ca9542ac9f0f74fb1502289864e91ab92b429e9f9eea3b9d0261a44cd324a38f7c2d664b19)
(br 180
(k 8 18 0x27f1f44d43554e518e81a1e898c951c89c9e2e72cf4082992e782224712e67a44eab3522e7ba06576769e89d1c4a9a24b99ac94a393228e49a65133642ae3e9d94f4eeca6ca044093aa95c81cb1b2ad32c493a4110350c6544d323895a5ac9fd3d17408811ca9951eba0ca4695a8154ae44cb42a3947c09b36d9e92741c29ee72bcb759e56f7257470d726c9544caf30e56d94fc739966ccf459e8e9e881395b33b034d0272c5d4f5747293a995c8f322e9daddae5784e92a9350d871fa299a28eadb15172ec65bdc40cf32cd565b9aaa730c69a7e8193d4ede612a9ee1475575871fac85949ee0572caa04332b940e84cd0c75be7a7bd664b19)
(br 140
(br 146
(k 8 15 0x192a393d10264b648931547488c5235b15c8a72ecb90b9409471d53248b157930cd91333dc0d74574af4c9525755727781665471273ad02ab30cc89024eb2522574712b44f8b32ecab27d033295a46a043ac9340d02b1e64a95caf365296ada86779eea3889a87279ea665c8b1cf54b24e779ce6dd1c779b681ccc63bdf0a09130cb95d94f3d3dd4b27a53a6e7bd0c5d98ec91de83ac641d93331722e4e7c0d1eba13b471b65b93ebb2b4a73255359)
(br 166
(k 8 19 0x16b44cc355ce711340ae4cd15d40d1464a7bb10c536513ae92a11f8ba9e810b5c7d13c6943b28f3629b35d0c54093aa95c835c91b29931753cc32548f9ef5d2bad9a2965366da1ce819dea9c7cf7315456698d665b19ee442cb0ea7844976469b2b91b345246ba364c54f52b8914e6393d47d278ba96132a9365996256ba2999b688966987a1051c934c9b35d23e4ca8e6ca5464932a9a286db24991e48d2a54766de49bade93b2245f82ba96ba288fa7a62aa76213a62a7aa9616f2a7985619233cc739e661a8b1f23e73d1ebb59)
(br 172
(br 97
(k 6 14 0x779b745654c70cdd5d0799a877d45d3f1e60b24accd1535d1f9d933a5a86244952e67a9fe1473a3e498ea19a99244951d54e0db479ae4dd4d45254b95dd744cd4e23cd72e576e5)
(br 114
(k 7 13 0x39cb72e4b30759e6af15e47922e724d3212665bac56aae54932af15393aaea59269116e59ae66636d4310ecb8bbdc7796e83a264d89bbad134ed432bc9b8b844abc8121c9b459ae102655caec798af2de4e81a969fa7615f2ccef4fe8a9bbac9b20639c8b24d3da191e9d966b92be66a7)
(br 174
(k 8 16 0x4cd1f3bc2daa7d1e4e9ea9647cf399d4ca7055c9cd744e7aa7a8f6f26641ce754e877d16e39d531e673d1c8b9cf3d13375d94d75d8e735c912bd57628cd35e3e15e659cedb3bd577b87595e73c0d4f371ee599de20657b14937996e50ca796f2747d477386450218952659e845bbcb350c8fb9cb746ae447ca73ccbb269922eca73267a132388f248c5c488f2db3bca935248a36ca4cd4747d1247cc939d33264a78ad144dd2747e8e6b99253b1c4ce06aba8e7b8d734e3e4cd4747dcf3f)
(k 8 20 0x56d1f3dd4b1378bacf47297431eea3a3f4528aa3cfcca9329fcf473c54779966d91f81a2e9f96750d3fa3ccc8fa8e1ce79a3ebdbbc37a3e5593679a8e669930317367115b19e6a3d4e662fcb728e66b9d0722a5dbbc73c7d1613a46904cd4c88f9ee6dd8c43849b9d7257936bb196599b6ad0f7559b7471764eb262e39c73932a3993171ce64c0cc70eb77b554e275153dd1f15a64cf4c551e7ea90e7a384dccd1729d765689d54de623e9d18179a8e8ba7f3d0c5274b350e664cd27316f24cdf42ce66bcc5782950a9c9c8f996a5aaf37b59474f51f11fa5a7b378b88b9ce7bcdc93df54e3cd473251f0f7c597651cf3324eb9bbbca39931713d9bb6c6f7837d036ddf81b18ef47cf779981a3d4e664f515655336467f85))))
(br 174
(k 8 15 0x18931c6294e49a64a9324648724c853a04a9365816c4c36245b6d126409b624cd947d5649c8bb5ceb64883c6cab61a446071232b916050255035dadc09942a855c0b15021948d24d32c4ae44692a5c88925435a3e8d109221722546d92ac7ee51b911ca8e2448aa543653d4551a4892b892a4a229d4724c1946d7b92b31d473954e49d9435dee5392779126bcc54579268fa2532595151b659c699971f35cb3b28938a8e7234956ce046ca2a352b93ac75cace5244d736ecb914086d4549b0ca9913eafb626451f32a2436a049e912224ca9130c8b965205d64d98645112d92f25564d14a9a8ecd)
(br 178
(k 8 17 0x54cc345c409de206579ca912e5321b70328f6754e9e40cef132e5538411b6912e66651ce535e2e3244c95ae561e041234c9223cae4ad72e2440cb9396668b987995e46391f167818b92b51e66b5846ae4add085cccd6b3675230c9945c61a2fc153c6d8d94f51f8b8af99843a04b353986649224cc839ae8b9131f3dc8d4ce44a78918b94e6199222f1f3dc8d4ce041c99247caf2353379728bb3bd152045c9d657ccc6491f5acbf2be56639dea70b9244af5d8eb2bd7935f02354b736e4e4bc5c489922cb0f322345d93a8f926a798e3acc726e2e511262cc9d455ce6d9968fa0475b2475a655345)
(k 8 20 0x2549d1d459394a7ab64ed03ab9a56c6a6cc855266f220448b24a39225ca649d96ba3e844c99272aa6cce27022e4c0a05b36d2667b93330d3a8a899a4661b94956c93313a9ec5d6b0b34f5153651f40917354c3d0a562cd2b30d3295324618a7324c36ca7ae523e51d1f2e53a9eaa7022d6d48739e64dccd1f2e55261a74999172263e7b986b5e8439502397024e992d9ba93d34381454d9b68d913faf91f326a6a3ccc35d1f4e8e72ec8d6ca7b1709fd7d4748c9fdad023bd3f45cd527d92a712a4ea2a9e992c3cc98113a9e9b44f4d95991e5b63e9511f3df429fa9e23cb922495245b29eb97122c7172664cd4d1f51cd93121c91f6491f24d32e50e5d0877a24d51de8fa74c364e642255e49996739538faa6f345))))))
(br 146
(k 7 15 0x45c559326493e274d23c8e248913850ee818da4f9664dcab489135d2ba48ae41726ba9f0345dce6596e7ba04144c9c2a7a4c8ea3c8e21c50230c9d5cb1c55aaa39c4eb0ce20ca389ee73a7479bc8f72bce7448c331cb71864489728c9b2256e559957335)
(br 154
(k 8 15 0x59c47ea68bdcd4b11f35e8a26661c7ea6afa97791868faf35b26c5ca76899864dd0c8f95e878891e7794c9ce1ae9f5dce74ed4e39e2f371e66996e3cc8918eaede4b98f92748e6f4f1538f89d3891254d5f45d4bbc9533dca745e86a78f32ac915c9792e54f45e6f8506ba1e654c91f48d333251743d3a7392a45ce543c625569baa673ec5121929d31cab50d5314e8b9cf37bc8c339ce21239539465575733d1ee9984fa071f48d134493330ce24dca76c6f239cb720673a357355)
(k 7 14 0x2049531d0723e99a4e9f91731f3218ea71035ca4f3353cc2a4e659926bc5d132650235c8bc9d1330c2dc9130ccab913e6b992c70d78ba0663a36ba15e63b9c35d5528c9f6393ac34a881a87274ccf344c489324a9872372cf4638d7645274f4c98b861b1d372d73f45d2a3249132cbb2044c8e24097648acc4f5434de2e8d13e6b992c71867992295ae9374ed3d30cf355483c4c8997e83a2e61c8dcb45)))))))))))
(br 84
(br 80
(br 132
(br 64
(k 6 15 0x217029291b4906dd155b2ac7f4bc9b21cad1ab0a214691ca214834e95acb1b67b9d6c92e4558fe53b1f033d27a676bac29255b41a90a3693e215935d1923f90a4ecf4adc0ca489)
(br 100
(k 8 17 0x12b44c3093a56a3f4511f49cef36c9f1b485aeca436cc72ac9f4bcaf244eb3695a22c87244ba13a511750b3d2869ea3f4d23ebc857922759b4ad2145d1ee979d7799e93d9282145d9fcac9fc9493d0c9f9de85c7c16f2b77a3f450857b9d73d949290eb44cda2e95b3d3147ba4a77a2697a76739118a7ba72d0ec42269d22e89b16aaa3aca18e3893e3698a4294b5b6ca9ccac4996e4f956ef2171f9492b5ad2954c2161e8bb6cc713a5690a59bdc3dcd2858f65b93eeb9e93d47e9b81)
(k 8 22 0x5ba2e559ee7394693b2ccd4482ad969798f452e67a11b448ceab2e58a5d274638c26688fd15391647924c085965ccf46112a3c90e87b14bb89077a6e8fa56b72acad638b6cf495d146d96e3bd3e14ec732e5626d3d5da73911ce09b55e1e958f65b9566595e4f9773d2b655c95b7812eca491a569388f24d3a94861217292745d93aa79d6e726c94b6c3690e46a7d8e24c1d67f4288f20caf368ba4aadc9f658db66877c953d4a49f6294432dee7591f719de2ca46cac27d8a5791a27c8d23d8e49c7f3dd773d0639164d8f63f92e579770f274a73dd279eca44e91a9ed2487c9446936ef6d95a32c4de528ba4e77a3ec7335ce69)))
(br 148
(br 146
(k 6 12 0x595714e55d09f758515798b81196629a40af4f9125d1f4816d84fbdcaf47d075599256b345b98eb9)
(br 62
(k 7 15 0x2ba5e68a5155db688421cb93486224e8fb2cc72e485b3431cb771d3c63a9c9d10e04334db14f3f31ca2a3e5c99b4928b3510e442e4206daceb34eb958ef42e92a18b72ee0e18e55ae63f711d695a6ea1a9ec8ce443cf346d2f578a7a5ef742ca766a8a42dd6a19234bdde135c0cde4e24ea2abccd42e3e3aca4a5e9cceca7335352baa1a7e97c9e0ec9)
(k 8 18 0x314e731c2047b21c8b20cab3ccbb3244ae665391677e048231c9f2accb22cc92ee8aeb089b6a8a6d8c53bc48cc94be9e55a76939df6d1966d99277d16662b4c92148d458c953abc839ee1b49d2ed5d379455e4ad2748545855b24bb31cc29b15e56855abca73ad966a90e2bcc0a72eb1df27628a72ac9b639a445819d4eb1b8cb322cbb2c8c0a9cab48cd24098e314bca6a77ccc93b2abca9c4cdc6779e67598e5d9564d984ba1792e9023ca9cc71e6419bcbb2ac6aa2d0a4eae4369026491a36caf2ccc92ac59a366611b33308ab2ccc91023cab457a35162f2a4ccc8dae84f91233974c92354ecd)))
(k 8 21 0x12544ce312340d1338daa38d0a92cf4614549d2ec2ecc78b94e9293ac51b6799de2b447cef34a74851df451f55e1375b62e4591795a5f3d14595a8641e669bc547d75a4a29cf714e9bc559a1a4ad15e6d1361a62645d5e45cc736a7457a9c176db2acc732cb71deaf4e8e22bceb368ba2bd4f4522a29cba910fe850c741c9f5d94e45d5d53dee7d49449513b28a74de2acd9cb2432c7d4f89d99b1749dce898b944d6e2e45d558899f49133545648915f5819284a93a468faaf0ba4293a3e87d92956b905d204b89f49d738e7578b931dc66593664d141b742b8879974591c8fa9290264b3692d9)))
(br 72
(br 132
(k 8 15 0x1497ba16ab0af71a4e11f173dd275da16db24c24a97d2539448db2af0b14eaac6c5395ae39e8c2cf13d25f494e51967ae48c842e92e3529b6c510a3dc8bbacdb42d1e2eccf47c9ebdd0b55a36216db14e67a5eefa2b2433e7247ccfa4b544cd3b8f89dc7e3697a32938e39c966e72929c8d2738bf6d99223e3bafca517ee736c930931dce7194ad67ae4d50f78faaac9308db2bc931395254ae32e4a4b558b71)
(br 140
(br 184
(k 7 13 0x20f1b0652cc8b3147d2359e73ae44f5155f9261ee49cf5151f5925c8819ce3ea3c93204e32e58aeb0cf38e7a8a8af629b31328671a3e5ca4a2eea9ccd6349457d751f9e9334f51f8ad6433d0344d5d38ce76cab24e5598aa4a38c1a85a2ccca36a4618a3cb91f58acd)
(k 8 19 0x47d7e069a2a4b27678cf24e72a48815cd94538c0b8c75a9ef747ca75f8604b329e8aaf11b51d4d81a3e97c9c578df1367845a36bb12753c932cf02f7302cf28a9dc7cc0a9d920b332b3d733d33445d3b604ca13b40cdb4fcde8ba4b592884f9948d9b59246ce312b5255d45c6aa52ba653481a99f810cf3dd1b19d2bc099433a369f9ee6d40838d3f28d64529b66794e694a86d9ec9f073a2d633dd3faca9227e9a813e8f74f53964429dce14e8db9c9fc09943cd135f9c6519b67d4cb14379765f8a2a2c9b1bd9e2ec89afccd314d228aaeb9c89966cf29429d4d8d916bb3150214f2744c6794e29f02f341c9399af764b64719725594f2e8bb33cc5408db33c870ca2e92a8b184a220e7bddd6527d5d29d2f64c5419485aea4a2b49514a65215252ac6d29c7d19e66976b289))
(br 156
(k 7 15 0x73b1449dee73afcbb28a9b95e55b3c4ecbb24dee45a7e1f48519e6cafa7122b49479133bc75cf47bc1d49323251f55619a89ccd4f29d175266e2ca612bcd94546d9df3da2853905496ab249e9b20de7194ecf27c38f6238cf392b647d0fa4fa2449984ba0c23791646b3ca2166819d71749dce1165393721d0350e2f3d185156a98ab9)
(k 8 14 0x2169ba76b2985350ca6a8ba42875a9f2b47ee29bc5446d076da167b99e7594542ceb2cee33d1719ea6e3eb145c59a7590a5790b47ca733d719e8cf62c9423695a0e85b6ca7bbcf723695bae7a3ad8b8127a92892b3cf339ce338889a0e8bd1467a7671cf4719ef25c891b38c5664a39d25c0b34bb18a5597664cec4f49b6797e57a0e645e671d16920e2aad147bcf53515e66d26e2d9083d153d23e9ed2429cba428813e91b8167846936cf4f840ce3ace048b26a798ba8d5587d24f594d5ce27a71d3d452147d2aaa48cf38e7a3cce79ad66e2b9))))
(br 68
(k 0 0 0x0)
(br 64
(br 132
(br 148
(k 6 12 0x615255b4497035d23e59cf5435141747d274a51cea2dc4ad638f750c33e7aceadb811f51f6487295b3d5b53327ab6cac6399f71659c5a118e4299e739d64ac85d089f2ed2b21543396ca9ea8ab9)
(br 184
(k 7 11 0x7d2ed6ec7214cb0cd4fcc749692db39c595432e4ad92a8a73aaa42d2b1ce75cbc8f8db95d9525a4984a1933be9192ccc90fa65914a51c64a32e9a47c5b8a75d9ab3311f658b36acad4319ea1cbe926a4710cb8fd268a9d)
(k 8 16 0xb297256c9439d53aa96665ad651ce5556b2d68cba68b3d94cb39d1f12b598cfb38738f90446ecb5522e639de4690a38c834d2975238d1b4ec739c78b19f671c71f0a55d8f729d1f6495ab38c847cca1ad4ac72ccad0b37ba3ec916747d927198e5988756b3ce20cae729477a4a89a1e4fa8e56b3d733d26e419478fa324695a0fb0b2365645cb3aa71b18e65b5b251725390627d0f65c7c4951b5d9774ed5339e1eb323e92a36ad4ae7aaad2431e3238871598c92b4e523e59cf6b25651f1658dea471aa88fb2ccf92864904712ce9a07b1dd66464cb3e93653aec63a0c28a7c63ab46395a65cae929d)))
(br 148
(br 102
(k 7 15 0x12511bb6a6a21e63cae4ab91deb6a1ea9a364ad6d41e669a88dd3e8b9126abea8a46e66326ba34a8d8f4b32b48d92d248f9de83a1e8db142669acad4341d6bc8877d9559ce9074acb31f543316922dcef3dc8f14f62e7e99a86c0a6aa3ab29332c1f4c541f4ab2d264a33a0ca9392ae6bb71)
(k 8 20 0xb71e66d9debb2cca7b1c99192274ef43d8e598c9628839eecb36cef13e47b1ac72ccc552cec27ca78f8b7859768785193e5d9f53329d1b73846dce4fa46a710e85adcab29eb18fab37b90b4acbb8390f51c85935c08b3a2ccc3cd234cd71acd744ba7e59a168da9c4592e7b8ad50e3659d3d9e1c659ae246ccf3de9e7d42ca763845174998f34ceba33cc7a7dc58a3143ce9259a7e7bb3c5693e95b1c38e92599497998a21ecfb89ee42d8f5918a63cee4ab905b3bcfa3dd1e5987b8de9fa5e9d9deb327d2541c8f0ee929f543648b739c9f41d23658c92751b5c49293252a3cb8acca76397241cef32c739de83dc4c962bac8f9de839855b445c6507172629673dae8db3bcb32e4c73169e294c54c8ef395914d4b9538db3bd074d66727))
(br 140
(br 184
(k 7 15 0x40cef39c62bcc52a7e1965c966f738cbb29e7a2dca532cb350c7d4e873a7f2b2ecc93cd8a8abac33ca745cb341cbb99a4614e5dccdd62baa795d3ae8652ccc71c7e7a3dd1731d074f64a18b334953a8ad6423c8b314b350d26ab8c74ad4d8184798a59cf54d50d2b659b313)
(k 8 15 0x71b643e9726791340ccf6cd948f9aa394c91f4cf47eca33cb745c5b966e731c63c1db345172679ee4693b494a798e679f49d9c692a1c9b3dcc96cd25591ee719324599e1d66929c874945d9164195a72ae44fa36419caa5478bb192a7364e31c6cfb388da06719cab932c6599e63932a58f88d94e92aec7b94ec90de4391692a3e4cab5673d0c732cd68f8f326ca55991f39ce316e7598f452cd493e8cf2cca51f64a9d2c64f9322e4eb1099251cbb18e679ee6de347ba3ec9276f317275a9eb231b3d54ed24cc899d664cf6ba22e7ba7ccf3ce4a596560bb592368f9e695cecc904264bae92c5))
(k 8 15 0x9d3143031b9e87d50d3ab298a92a2aeb12b8ab02cd22e839cac8aaa5150747d2713a7ba66659931744c91a2671b967a274cd1caaaae66a10a5988a2eae471206879c67b9e69a8f4719ee9ad549d928cb2cc8f31481a2e8da5619e459a8cf3dc52a7e4ab90f340d2b46d3b9293a9b0f340e767d08227d2b46e4acd20e53e5619a8da9f2b3262e9ed169247c47c67c8d7238d3389cf43899b1511f39d175ca8a66cd453d1b8f88dd3e7a958fa47d431cf2b41c8b3cc41cfaa520e8726e8a8a9153dd3566d26e2d9))))
(br 108
(k 6 14 0x2bcb32fccb31c5cb3c41ce75cd6443a168d997171ce67a324d9f4659e7451595c9368caac3ea8ac908dc1d0f67a164392655916719e71312b9c8839c65d4e632cd)
(br 132
(k 8 17 0x28a8ca72cf1de859eec93543245d3dcc792a726ab6c8ca7266aaa6db9c6a8db38c91a36879c656a8aaa9aacf498f738cd58f91919f39659194e55573984499ee3dc9f4bd0b5f9721c655abc933bd0b639aa13e5f98ee33be3e1ee55cad1f65859c3d1b3dd2f42c4fd4b719665599625c8722e171f3bd9e12637a8f1f73ca4498b92bccb26c579966967a564ad5518f25535b632cc755889a864bd1795ce48fa8695d15294954a4adaa9d19d32c97d9656163a3b8cef32e3ea18cf294c93acdb928ef28ceb12655b8c89b3c95a2edb1ee67b2e72c5)
(k 8 19 0x22692b1462a5f3d33cc73dc1ec8b48d9e2ac89a1e91b3c8b9d67ba958a40c933091773ae473b3419f1339d73650499ceb2ae4c212367ae67a95d1444c9b1459e33d173dd4a73a745959a4f68a62c5489839ccb75972f70d589972cf11663a4ae329f1f9e96d1ce67a94679ce6aae47d47cc24953d27c8b2ac92b1c2b49f5ca26cf32cd54e86947c2ce668fd647d4ad398a94d0faacc559b1910739cdb379c61fc9341ce71ce83b14cf45883b3cdb324fa166c52ba998fa2e91f41cf746d0ba7b3c85a564da36e708b59b54459aa999ce85aad7214f42d4b8fb3ca323e4ea16ab2cca7b9c2cce745a66930855ca3ed531c55b2cc9a286798e659bc0af4fce527dc67993a67d3e3e659f48fa66499b6659854a15e85afcc92ccc531c579f4cb09fa7b9dd633cdb19e31d1b4ad4a55ae4638f342cdb41d8a64bae4b29)))))))
(br 80
(br 132
(br 114
(br 100
(k 5 8 0x47c5b9573d10b8ba1edb4bc45d762de664f89f4bd5148d4385bac5457699a3eef)
(k 8 18 0x28e27a9b9ccb385cac9ea9aa5841c2e932f5451110b29d2f57d4f27e7b272171f4e48d8b74eca78f93d53cef5255129d1197852e45611b6558d349042294d736d2f4c8eb4bd0234cf4559b711958e31b24eaa2bcd164614e59cf4ef938e339e72c714ea4a564dd531031f45caf26d2723ec773927779274e453551888ea34902ab12b55a4c8f91146e564452f93a72b76b8b71ec9f3bc692adc627b1727ce713e4f4f65bc9db6bb0fa2a93d545492732b47d233a824e6112479528a510cf539c48ab2929caa2a588808785caceb46e928ba4e42d1b3ace39ea72b711749d3e85a948fa2e938b721cb39ea72e72896527ce7041c2ce73ace35b88354c93d854a6d87f27ca355cf52344533099ade3e51647514093d524739b655c44d2cb0a4a4e9c9f53d5b93e14471184ef5286390b3d4083e9ae2521532b9))
(br 164
(br 109
(k 7 19 0x3bd4304eaedde998a33dcaf2dc8116e54cb6bb2ca9d96eb308130c69316caaab0a9d8781ec932dc8d1a53abb15e49b2cc3334c52ac61b1e2ea385b9669f9869d28c5b94e51b1c8793eafa8ebb85cac8ba9eaba7ea3a866b887afe5798ea7a7f6557c99d4d4795c6c18a4e98ef7959ce51cbb4ce365953354d47878b754cb328695aecc316395b1e1725)
(br 119
(k 7 13 0xc7244852e4a2a5e928a52de56bb0c555a8cb30c597a564fa6eeb09d9591731eb6a885d99aab98e5793b2b13a4c93ead8fb0c0ee92a56516199a4c8a7274d240ccc31c1ee3eababec3336562ac914acf79ba7e256a6b0ce756e1e9c873aaec34acb751e66e3)
(br 113
(k 6 13 0x2acb716ec3958cd2ed6630d532bea9a8f2b4ed3f63c7c27ea6b586394f2b619cea3c3c4fd474ed8e2fab1a8aae996c718e53b0c63a9e9fac6b728cab95c2c9ba7627ec3959671b)
(k 8 18 0x2a6bb23c8b94546d66b730c5d8fe9f2ac0de8fac72b4950f2b49b23d4a4f89f55b1ca302758e5da972f2be566592b32d5725e9eb1cb38588fc2d534e49788b31e1f2b2cd3f45c59c458623665987174948d91f87946b307f4ad664a9770b5b8b34fc63a965996f0b4fb5c2ecaf2645da72d73346ba72a1b0ccb8b8bb264d74448fb0ccb599251254fe3e659579bc6d3b4e58ee715b55cc319640ccd6151e2e8d8a9ac7172cd51167334be6ea192f9284fb1c4fa66b725ec395bac6583ea8e49946c72e4852ec4bd3b63c9415ec74ce571716354ca324e5699c7c8ba4acb12f1ec9f33502b355820c9353ceb6394e4a93f2b59c42d8eb316595a969da668babecb1965993e5dc7d6ef7))))
(br 64
(br 168
(k 7 13 0x5b4f71ee7b15d94a5e4be7a44ccb92a3e0eb48e6f2951497cf6da19a56d4c97ab885a7b5d3ace353b1c3ac9d649c63dd1f55d2529c976399b3f21e638c79f9c69ea26db1ae4bd1347d92494a74bd8e4959aef)
(br 136
(k 6 9 0x38c35d5f4fe569b9cf3d334d48a5a8f2b50d37b08851b642db473a6e9fd867a10b3d32c6b9ce93d86bb29)
(br 192
(k 8 15 0x586baa9b1cd69474dc639af9dae95d5bd3b2a6b0d2f0b2b30aef47c21f5359e6e959b677db53313b9593b4ccbb2e70ab6d94a5a8e739b652cb358d3b49d13778bfcaca3d854f66585b28bb52d4735ceb39c9db6ebb251ae739b64cccd77abe2e6cb5513b51c85a4d6b44eba75ade9386bd9456ecb0b1c73b5ad473ae560bb3ae56f743ce7126529d6c7a99474ecf72530f21e9dc94b79468da8e2eccb21cc72dd5787cad134cc8793e27d7663c9db61565994ac710a6d96653b2427d8e6c9aeb71d6b9153878fe47a3e4fa66bb8bcf4176d73ae2e22e51c9db74d)
(k 8 18 0x9f5954b4ed5339cb3276db28eef1ee449b33f24a4ad5338ca3a76abb6e1e4acb331e266855f9b91342e7e4fdce54d3b4dd3f39cc78d90f5fc73a7d5f55c95e55658b8d739d3f176db1138bb1e4f3d13e143b293e9db6ca331d3f3664f4d0365cf179ba1e89a7e6d9ee77aca27a4ea7e77ced473649da8f0b27e43cef64d96562747bb656591d140d743ce39bd5c65a366b9c675cf497d2c71d1cabb9c31ceb9eb6eba27ab6cad1f50e8a7789d9d72b31c63aa62ddb631cad2ac85335c675cfcaf91aa995a5589f54e7e85b5c146a9cadee71a1f4739c6d893639d6af8e746ede31e7f3d49c2b8da6b9d673aa69f9272eebf3727e19a5dbde574327e2cb2b43c66e36ae93bbec329))))
(br 74
(br 149
(k 8 20 0xef25ce348cdb0cb3acd72366f5752c75087ced1c146baa5843d966d97375d743ad0fae92e42d5d4b94cf4778972156e559b66194b16ebbd3f0ab68c52ee8e5acb745d4b51c7b9d66b9266da2e36ea6b5a8f5d9ee044a45111727d8e992dd5d9ee45b12bea396eaba961c65d99630964912dacc922750b391aec449d13f2bcea4f91a2e8af27cc32881ed5642d6e4f9d45d0c725caf2ecd916e75986baa518e5d9de8d1d677a86a5b0e520c32eebb8d274638db46d761d4eb659ef3d3483acf45d9235d8893fc2d842ad9d5dab6718ea615a92be97a2f3dd0999c895d4f45b986499531ecc35295d3a85de14ba46ca42ee5217729c2a7a629a6c3390c4cf4a2604b0ce4d24c81c79162492b0cf49d889b3552ba11f639865d9975dd0b62aa9b24e8511a49d366c345)
(k 8 20 0x30d232ac8d294991d66188793eab9af37516161aea392e5dcf6364ecd73ae222a73d2deaba9eadaa3292a6aea6ea6b434551d3b8f91b444eb53e5e222aba9aaaa8b3753e4623e75cf44f5af2f8994d53d2344c44ebb3d9387ba1f374bcc344d3b49e72c70899cc9749d8e2ddae2529f629234ed2f49d139c8c588cfc31c274af6b90a5d93e48aac88b0c28adcd4922a51ef4718a5b9ee999e852e849d5868a4f533274f79cc5c9e829d0b6ba765da8e4fcf4f743e529c91b998a2cccd78b857b5cb332cc729e4e918c745cd72172789b6c9ba2647d1336cee47d2971a9eef))
(br 44
(br 168
(k 7 11 0x3ace73dce30eb27d867b99a3ac9d6498b3f24a46d3b9ea7227ea7ca53914f251c68da773dc291338cc34f471a7aa760c4dcc594a269edb6bac70f7224bbc29c69ea26a2b6c5ba76739b6619c630ce3aea8aef)
(br 192
(k 8 17 0x14b9584ea4edb31e4b85665470ef94a367b9c6bea46a98b32969f39c529cf533be6e3dce7256739df9d1df259d92b3bd1333ae3a3d7451c69aed55170aea943fa1eb730c8fb9d27638e335ce73ad3e24ec730d6b4ece714a73d4d6613eeb16e5db5c5da66e730e2e0e326e644ad1749cda309764e8aa52e156b6dcf44ae7a22e2b4d24cd54a9a8e8bcf7322cb2b4dd2345ca5c2ce4099ccc5cc2b6e7a77abb4d)
(k 8 15 0xaeb24ad0c98b927639c66dad73d4949f93f4aebaaa95a37a52e15a50b76b9d646dce71d767a25659a349932c428aac927abca94efa2e24c29135ce7a6293d315333916d43d3958e7a66aca166ada4f3f1c743085234bb29656a1d15390c95984f9764e90ac938e565b84d6d94b3dcc875ac66d174db154b792e54d8a2dd432e5532ea4e5dd94a54e70b2930a27e71a8650d2b9ce654f266a18c2939769ce16cab6aea1992970ab6af329ae8c72ecb727c539ae5b98699bac599464f8eb2cd8ee715d1fd8ee306396eabaf24dcc88b9b45d244bb1570adb9e97962471ce43267b5d276aa27a66a73995769b11)))
(br 24
(br 194
(k 6 10 0x511e4611c4911342889164954559327d0ab2de5227a9cb0c9caaab72889eaaa9cb1c9ea72c33353245d2b31c7595e309815458e77ca48799691a2f39335926d)
(k 8 19 0x6dd45814ad612dea5af2b2839b1f02b0cf4b7a1ed0a96b28a3b5ce736f0226e92b1cdba8ca44c899b28cb9e9134ad6564ce40c9b28c7a9a8f819e9651973d224c538e7227e92a4e4ac8938e86c0d94135a11b78139a4e324e729d0b3d94ac3990d729c89949919cac34527a2a93d28ccd224d9468b3364ea06ba7ec33f08d4f9163dceb52cac6191a3354aef176256a8aecaf3ab6e524fc7596e61cac8f0948fabb314a648b6c8b45cef1965c98a7f1de8be745c98a61d6c3bf42a8cbc3658745288d942c579ae859b251b0c55a5e8ba9a61b349e94ab90ea4fb15323ad3f0d73ae52c88933af032b2722ef031716d94aaac8a8a46d2745e7aa1aa292b6c60656a7bbd935d))
(br 54
(br 162
(k 7 15 0xc7041649124ca5cbcce4224324c338c9244a5e524a673910c931e85966289961971f64cf712144cb246c9bc828b1cc332c4e57946cc2a1b524acdb46d1f9eb27424491f3bd2b23e77b26535d2d6afa8e1a52e61a46256a3d9672276b5cad1b51d235e489aed8551)
(br 168
(k 7 14 0xd73ac35d1342ceb619ee1eed73ad9266acccb0859c69d9d6abcde5247caec6e7a4f6722b4c330b57928cb3ace353b1c46d0b4cc4e98eadc3e4a6491b9ea26db23e8991347e6653d134de5e314ad2cccd30c9d31e4aef)
(br 148
(k 8 16 0x6da4a61a87850b7b1ea643d0b49db62af932366ddbd632de6dc4457f27a11ce7592b51db78149edb3d0e73ae7e99a72a595758d6f1c73952e7a6668664d872bf6f49c54e5692842e4c75dbd279e877b268799c88b3a4f3d1b60af9ea975753daf2b1cf1f14b95a3e93a9eefc0d94256ab42d8e2ad4728cb76b89f758cd7198652d6651dce4acc977857cf49dc95b621ee3186eb18ee727a91a76a39ce93b6c9da4eefc0895a3ec71de8fb0c75b24cd88d744ad4b257397b90f46d0b6b9535990b3ac9596e2e72b1ed66f716e7b956e3ae864b535d5b464d969e42ceb3de4a2965bc2caf28d3f3dce33ae6e36c8d2ac9dadc95b0d2777939a18559265b974ad1d68d9b6a19dec92728795a6927ea590f42dae77a8693b0f0b61)
(br 146
(k 7 13 0xb336d5e4893a752342ac91599de6d98e224ba334894693a210d739c9f23cef31d862ccaf23c49e56aba72c73bd6e30a9d31db6512bad0a7a56aaa47d33364c32b53dc0866bdc899ca646d95a7783bd56c532cad30ec269)
(k 8 16 0x3ac1a50f1269d324eb95a26aed942964ee84595924f8b756ca234d86569bbdc5f6aa4ad5b1567bd4ecb332caaed1c2ccab4dcf72de562de46e3326ad8abcad1bb7a4e6db920eb648b47ba26859b26292495b8eba2aeade645bd17cce44cc8c936cb3c4db4b7b12b1d554b25e39e3e71d762219399192939b75d18e6dc46f245c559d6719ef2b4dc7bcbd279c89927eb1a7258d39aaa9711d886dc6caea2e73cdce31895e6ae0c2cc8e67526424b26ba1924fd75474ba4e4ace39cb1f4224cc935c71a9f6b216879c75310b2ddaf473ac49d3963a66e7196156538fe59926d73ad923ad6e2b693b5ceb2bd8673c5c45d0f95917998c72bc9d93b6f0227e87a745bb1ce32ac859c675cdc95bdc2bba10f7b2aba6995ce44593b599c64edb64ed8f1b0db31eca36ebe31e8e5ad47aec9ec33d)))))
(k 8 19 0x94aaa62984711e4355153d0496199a309721565996e5c9462a8c2f742c268aa30aec7bb6592850494bcc39e9de23e779c649949b21b677ca49944512638af3644c94ec71969f19cf23649922ccd32ca2132f730c63b8c27c7919c996392e7f334e2a508726ce6279926194e41976479464b91212b4a5b6bb252c332cc94285598673b1c2ecab95a26a1b6c9498aef3086395f295341aec727e7ba15449ea8c36c9b63947113c8c32564fd85b2750551e477ca489528248ab3d628c70cb30aecaf534ea0db27ce75d8f2579d4cd888a539cef36cc314a738a76da266192e7595f3d5370269))))))))
(br 136
(br 114
(k 6 10 0xc715b9a95b9c8b1a7347a4aa2bb137939d69d95189ccc3cc9da4a262049d4493232cc764c7c658528d24693e994e4a763b8c91)
(br 72
(k 8 17 0x2bceb4542adae75aece31764988571b0c34a2a4fb34d50bab90ea24b143aa741d69eb8d864dca88c252a7a75a2b495d85528d8a144ad2cd3a29c9f6a84d4f5153149d5c8bb449649ea2a4eaaaae88a93ac3a49711864fd258a669495451f2929cb146b9d73d4548f9de93a75921a44dce39ccf461454c5274b2174753c8db17679a7ce738c9d2b4c5449b4558ef64a662ed336d8db2cd3a35ca74cdce19293aec931931522b390ef34992598b23c87d49e729d619494e59a4f49d39d73351565293e29ce327a53a9e43dc693ce434a72938f29d6189d35c819af4949daa2ec9d28c61a6e6d9aa3a8bb52ce58a95)
(br 92
(k 8 19 0x2ca149399a8d1f44f4af4a4ef1c4a32a90a17657a2a669a4719768aa16920e73bc7f3391ebb25cb71c4a31c68a88b2957685334b3390bb2e8bb3e866b8d150d2bb1743a18e66b8c22c7f46aecb233420d8e77916991c58a49030cd24696f799caaa1cf392148d1f6929d19a898b24c94a9e826aece30f33257671c553d2488d4e8b1a4f292f2bec5513276733502aa2e4f965aa14e8bb5cc7266899de8f8c771b0cd52e847d868b8eb27d4e45b1d4a30cf34e9e463a2a519e65da66314aa3e99a45cc7454d5334f281)
(br 102
(k 8 24 0x23691c3c8b29e99a5229ce353d3f9c8e3a68719e6999cf1b0db87ca52fa4853e2a999b662d25894e62e14fa4ac31517679d45299acdc28e5598e798491e48b71d94125ce7993b2bc8b55933150c24cb1692455922364595e3c9924cc566a1e655c54595712c97136b1672575334d44d54a4c9e42ace74d58e610da9ace6532b0f21fcbb2ace7071a5ea5b0ce722c7d574992ae92949932b4fca735d3e29294a4f2b53c4d5869db8cd729d8e1569b986f318652956e329d662ecd78bc7c4e5764ca3eb091f7198b1309f924794549354445a9ec5a48491e65281)
(br 82
(k 8 14 0x3153330cc9135166526485d9d68b44d442251623d3738f322bb2b4d653390759df2945c3ad339ca5264cf57613287976c709794b0dc6179a498518f799ca54592644ca058a1de8baec6598aaf44924248bb64864d2451164eb4c85d94f3d1d4c99c863d449ece6523251217699d252940a14125761a4e32dd2f23ec339d8e1debb0c5a492b9cb1c38d8e7985dd75df292c93944c9cb5cc923673a06718e353b1e6a1248b164619e658d5146d772918e5dce40547563a652a61071abc93658459d6e324d171c67593ea76382b49f718eb3bd274ad1f53b1c43cae53abd861963babd1279)
(br 156
(k 7 13 0x5da547f4d4aa8e344eca24b325554938d3344efa44ef29492744e6e6d0d744d764f52961913252af629aa550aab0cc5a7a76939554d6269d12b559a9576520ef34b0c9aacac94e9aa53d2340ceb4ec59657a9719279b871cd6267d)
(br 62
(k 7 16 0x9d18416e6daa2aeb5d330d755a364db0ceb5d93b13321e56eb53d3a492cac4abab09a9cc89ab0c5db5ceb276a21c6c31de45aeccb30ca447d0232ea2309aa892923a8bb3aea21d6bb3089aaec922a28f9de5ba5f351d68fd253ac91291258664a6438d3735d5e4e9262e895225aa13aa4a55135b871d553279)
(k 8 15 0xb8ac2998d5204bbae857a5f4f354c34cceb0d53ae9ea1d86a32916eae9aa2c902892ba47ceb44ea2aa88906161a766ac90c33aea23085925e9ba6751184921332ad444cceba487549c8bae8da6113d554daae924a48b2856484bdde30c7795ad78fa669bd4436cf36b9d6938c377986520ef579034bdae75a27511851215ecb12a4595ed51c693a3e8b94ec7171524592eb0cf36d15e75a4e89853a146125c5924c49974ad6199262a649e995455339aaba09d61d8c99bac56db6924c8d4d241d66bcf4c336a6ac918a992485e561649333d2ea89af244933350c936d749513a659655757656ca4176d721cc34ce9230c8794db4c230cd736c9331c12a33a748b6192663ca499354578c356db4f269))))))))
(br 148
(br 92
(br 48
(k 7 15 0x21655b5cbb0d9294bb42c996ba0ec33ac2b8a59790e38d324bd6e494872dc9a936668ba42a6616348459365d8fa428691c48b144794ec1c9a9af0b17695bac43cbb528fae30a52147d839c71f6192530c2ea65cec70b22ea6a6b9d6648e72464ccfc8b6399a2adee22cf75d8619465dcd5491653aef)
(br 60
(k 7 20 0xc75b8f74921c5919a9395ef34d4499d64dbbcb8a6626e4a53a7c29d0726c8b1f4c3215333ac9710a4592522cb2c73bee2364ef1362c9163eb1eba27c6cacc8da16c73be9223685a4ec79aa9431cc32969230c9d9a9a42eaba188a31fc9f2cb5435c8742cc753a669399a62916428d93ac8531d4a81)
(br 156
(k 7 13 0x61a661c679a7b4f2565d936b5d161e27c95a1e91accc792dc44dc6214664932388c4859590f495661a4712e2a7a56b08c5de6392548d4558cb35d1e6739c61555e9fa4eb198e6c895a4b0f48d27069619cf073253b35)
(k 8 19 0x4d3247d20473882268b264892afb495c46b98e8dcd4ba3122a3dcaf39e9239c33a66a2992bb1fc972dc18abca39584f976d72ccb741ce738e6a27ce342cc92dc92a16e7638348e2939cec725ca3618e72dcab354a314eaf146c3779541926a95eeb49ce730d6630c9929c7d16e739863163833e1cc92ec7f1565dbdc4cabdde8507b14ee25c477cd5494699248caf31cd29d05295661a6673acc30cbb468fa9f09fa3485618fa53b1ee229c7b91653e543cee27d4cd0230a9ea349d05b9e64394a8aace9e4594f4f8b39981893a51295867da48606922a78db0aca812a6852747d4fe4a134e7334c70511665663a34289f4710bb408673dd8e23cab458fa85ae8619162055d1458e8d1c44ba8a5d2766ad9))))
(br 108
(br 147
(k 5 8 0x11f18673a9e538afaeb1c83ac33f137b0a6666a8b35)
(br 162
(k 6 14 0x9794628c8b7ba66a7a7e73c2c7b9cf1b149ae8e7a79861f5c71f1c647def231ee73d0c618e74fe363de473d09c906c329d8e4092b53d3927d6e30c4ad2346d8653b1d7707)
(br 102
(k 7 13 0x35c57976558d7649862eca340cac2ac9f48dee719ce618c924658676c38383ed752530d7185b1cc0aa229e99987815457da494f29cc3b0ae2a1cd48791b2bd0f31c3ebdd922bcf75287d1ef254fa665388b29d3355986b3)
(br 182
(k 6 14 0x38cf71ee638cb878c558cb72ae168d95d5db5c6498e659ee8d9769b1c6878f38a9768dabc9dccc63a7e58cbb22ca32bcf346c6bcfe56998f346e7a46e860e32b2dd7d50dcec3)
(br 62
(k 7 17 0x1d4c91867391a4f893852e36515e24d7463892a505d94a4fa66d0ea561c28c3a8861ea6ca0c727c5152f0acaa868fb0c4f98ed718ea5b88cb3dcbb18649acc5d9668bae8c431c8b2bc772ecf327d866b8c70d75baa691926c34c879a36d71af072bcbb649b431dae5d84952a04599ae858c2799ce35d335d8551844915e8fa645998ea51d58695)
(k 8 16 0x14f9edc432481c6d84928a74966b510aa05564a4ab3234e715d8f91eab2ecb727dae2541b4954d69e4ee665389f929555e1b42bd8e75274850c73aa540c38518e99df692b0a721467a4953d11a30a4a3ac7e6a48d2a5561853f2a39d07b7abaaf0daa4ae29a93d46abac316e044f8f69792e4ad3f2dc71865d74e354616c72ce7609922e16a193d3918479a5c9294ebb6b885b5caf12b27f1b4ee0e7191f4ad3f4d616c710a3c8ea979ae9f2c64b92b85a54639396bacd86a5))))))
(br 48
(k 7 16 0x236d72acbb30ceb1864f52b4953717473859064fd2f4e42a8fa56d1b2ad4a97cecd714ecd11b619369799a3fd3d278390b0ab85b5c858ae97a954f7b8994f52522d4f1274fe0e95b0dd6c728a99a76939454ed275694e24a57558b1a7f0735c8397643c3caea8727618a72ac7d6ab6c43d1f22c8521ea2a75863351f41d255d9257595d4be4eef)
(br 156
(k 6 12 0x93a0e6d4d49920e95a6e550a8a6ea78c489ae95d369794966acd21e93aba3ccf741d279a9f431c938c6ba3366aa519d5955d95a7b45)
(br 168
(k 7 15 0x519e6d72eca548caf216919e6a4b342da3dc2d15aebac87ccc4fd234ed4f19aa7a9d8e3349d1f47f2acbb29db70709d54ccd91a5eef0c34b93a35e9642885529762ecc33cd9a30ddf1f29e428d72ecebca88b124855290b2bcef2ec3e95a93224a766c94a499a75a8697a3f45)
(k 8 16 0x8b13e77916eb0ea62b5ca32bc186c74ccbb186a34990e1b5161773526cfa28d332ed02550eb24cda2645d3e8991645540b3447d3d3bd863acd5459321b471154fa850ef49cfa0a4ea428b240a7435c9913d524da4cb0c85b6875a4e855293a2ca8a94ebed256d16da4a4fa14dd3528653dc59a12f3bd67ae88129485b893aceb232b1871f4f68a1865790457987450ef2068a9d08322d5e2747793a9322d86551de2754561a1430cbb42a944593261a9e1ae779b52620e6d53b37023107d3373230c7d23ea5a76cdc091fa283dc9d35cef6a6568fe066a3accd0854d47d7babcc313630cef95a3e83aec57b16ba2bb813034f2667a9282bcc53b8ce98a7746e565b5858f87d83a4b5d2747593a92cf7420af3ad274590b81294cd2ba4e8579ae93d749d53ca7c1f027d27ea793a9aa86c3496c249))))))
(br 168
(br 156
(k 6 11 0x1ca9aa94cd3265f1310761a061ca59b64ef8994e50c89a7e819cac93567644cc34f5d72310f51d076ba9e898cd2dca753d371b2c72743e94a31d9b3564c9497a9e9aa9315)
(br 138
(k 4 8 0x12266c7c4e9664f9024894f66a8b35)
(br 146
(k 7 14 0x35ceb29d4f06127dd6a7a9442dae40d0b2cd1b7588fa7a448f94ecd12f63a0e4cd0f4bd0750d866153f4bc4f98e4fe069b26ea4a8ecaa969fd8446d4a488bb266073d2c29ba7b8141dae26aa3d8457cdd1b09f51d4eab9cec7a78cb1ae4da0e3ea9e9faaec70c761a5e55c0e26d9)
(k 8 17 0x35dca63a7e48a071f0c740e3ec327e81a6f3329e9da071b14f619e640e767bc8c3258e998bb4cdca81c4c9fa369999a39e0618ebb1ee73acc61a7c7b94e44b24b72c92344d0213ec70995563e49a3691a06c318683aed2a0a55d9227b9933340c5da072317664a071372d14918a78d9574cc30b57b1b0ca730b3b0a322c412947731ce36199b4f186a7a447398e5b97639d8653d163e0c3b1a9e30cc79dc7c619ef232065d9926ba771b29e6b9ee919e8c72ec6bb0d332dc9189cd49ea8a7189da5e9acf54341c4cd3ba2a0e3ad2f166915167ac98d881b5cc32bc29d4b892db712e29114ac90a5618c3a78a7a16c34893b2b44794a4098e79d3d933510b56d3b41c7d50d3f61b0e30ccb1f4f740e66a788942cad4f47bd3d93452663e902a79792654f9a8c353c61a9f4564b363f49))))
(br 108
(br 176
(k 8 18 0x64b0d5d23683abaa59ee81aae9fae3172ca61a9e256bb16eb350d0b32c4f97657b0cc93dd3f40e2e4ed0b4fd5f5c54f8dd1443d86a78a193ed732cc340caf4f4b93de2f3528a5c99a1af6d58ccd216819c673d16e22e4cd40a7a27b71204b99ac54d28ab34b6348a7e34abea6a4fe04ea4d54a35cb935abea94cd1ae52aca75408aecef424d44ee6aa520ecd64c94a2a264a92b31d032551a3a92b4d4f3494e344d4a728c33147d1259a925d0a94a4aca9ad142ed038b8a53ce26a7b94723dc36997073cd1340d453959214a66ac64d5174fe268aa8b2b2267b903a2c8ee339)
(br 184
(k 8 14 0x13395a8e0a3959c6c38f9ee19a5c9ef2b8bd8c5c8c32bca5244b98fd3c40c99c2e564be0e26a81b0c9ad3d3f25ea9cce3e53cb1a861fcb7a5a3619dce859ef2b23699997078bd14a588da971f4be9ebb8a5a8f1f4af0252e6613f18f0361c7c61cac5d9ef33b1895c5c5296e40c7cc96068b3d2da488fa668599765793e558b35bcad1f13353e3e57cd485a6ac9a2883b347d40c541724e9925bd3e560b7d8d456ba9e32def2b25699996a7c1d038b883a0671cae2a197073dcf310395a0ea1d16460c371956c7256d7186a7c1cb720ea7a07174ce2739)
(br 164
(br 162
(k 8 19 0x15d06194e3ea9712146fa4eca75bc7c16f2b42d03c4c5c49afa558e55b99b1b4cc8fa2e8d99a99454b59ce6597261a664dd334bc97ab6abcae364ad1b40d5f8a81c73b4bd4a2cce35bd7495a06c325f335e63e14a4f932639868596f2b1766196e30d8f0732cf740c65a262fa12368ab8aaaafa2172b2d71b2bb1f1765b98e59a0641d967bc5c65ccf428112b8b8d785a7a2dd0b7bb2425f2b6193633532719174e6fa8aaf33529e4ccbcd4d5f29f358f9535ad5f53e3615f4d7425115e99204c98a8ad91b6ba167bcac4d6569bd3c57d87074f62f81)
(br 167
(k 7 17 0x20683b1ce342c9aab664953266abcd63e85963274f72be2e5ace53254754e36256b1aaea3afac72faa3c6c28a8e9d92a2b8111795a0e979393264a8a9f48ba2a64afb6d08d91e718b49d5f5356187ba0e72c6c8f4dc9d64a4446f029793264b348a8c23e91715b40e7a9bc6d0b13a46cd712728514e50b4557dc8872b905b98a63b5f020976be054a10aa6afa9ae047d5c8b9234e76459a81)
(br 182
(k 5 10 0x264c911b9593b71a669b8815ce853f11740917c4932648995acc961cf52f)
(br 177
(k 7 14 0x64b0d3314a9913227ac1a163244f946998fe0586bc8e751d0f3dd0b99cd5390a2649024c8816685bc6d53204fa488510e4b3205731526e638c515e4faecc73248795e4fb0c4fadd0b9585d91ad72bccd54d1226f39839ef1710242d334ed4a43d1741cf748aca41cf7668f340c9dc2c63a8e839969f20e87a3e99a6a9e932abb0f0325)
(k 8 16 0x24a8fa2a8db5da16a479a36af18ea9a36c32729f9394cc85dbd535d492df67613baea1f252569b9cb3955d33d09c68da9442d1b40dae4ed766289ea668195e4daac9d12b1b619c69113b288722572543d174551f41c4e51b4cd0326e4a719ca2748d9a9352ce2b3bd0935116819c68d9ef3b22b9140ae440e7e4acf340f429b94d3257d1e6819ee83afa719034be37a19db344ad1f4f5479294b40e2e42e2a23681a6687ab6aecf47199283c5421f1b274af244c93de7a83c5c8aaaa15e64c550baecac5bce3959cb3927a4da0e63a5681c967781)))))
(k 8 16 0xb90c8a1492a505a75028e8499458288e3a12653e9f8bea8a71e853f266060a24c9f4ab1c566092a5648a51f4ea3124a9fb52bca9ebe895a066191ba134251206c90929f8e335cf34ad9a99c284cb42598f364a6ecdae9b4516ba4e8514f7ae93a22d1345d2528e47125914595861b1c8b45e262e49d9291728b2b099aac970335095a6ecb12b6ba76bb50d038b8c732ce340d274ee462f2c8a94c93ce26113d094572e50aea9545277424ad452746193ba11c871a0e89a949f0faa2b0c6193e51b153295))))
(br 176
(k 8 16 0xe527c8ba76172b46c9da86619df650a78da1e8388d9e675cad862e75d275531d6a2cac7bcec7ba7e618bcf4a7a2e618619ecd49a89f2ccef1df35488b2ae73266c942889ea07175954728677ac6a2c8ee227a81c5d470a258d4f276e281c9692574d251e6a5c5ca4f4b29869e8b3171a2cf62f2b145334c536c8c62a8e9e93d3de2e3dd474f6bb2722e959873522ee54959232427a77dc4629a9ca117a3cd4e564aec958982cc9d91ac681dc46927f35524e57182891aa3e854f04eb0cc734cd62b39)
(br 184
(br 156
(k 8 18 0x4f68a6687bd3c4ed153d5ccac6d95aa189998ab931e0e0b931d5d62bad45674cd35c4996f6595897a7eeb50c759aec0d142ecc32ace540e8a22d4752ce54fdd6b99ea9f1710710738e8a798e3759cab99e945a1ab723246579ca45d9256d5d5da9e4ad4f4bc95ae58a2ac9d515654f4d50b2b248d355de61ae6664cd3d2952b14ac740d35395c71305da9e53b34624e848d476399a57a9d631ae59a1e799ce57aec5296e55bdc6393e2e99234b142dcb2388a245d4748ca73dce7349929d1474ecd5732525691a6ac09036449993e59cf68a6693389a0f15)
(k 7 16 0x46c29ebec7d865ca369d08bcad3a2753f4be661869d85865d3d3325697a86999de9fb0da18f92b19699c7eca061a78612155b1fbcd141490a47d1730897a3e61a294f45d33256a3bad45c0cf43ae56a7a3e97b1410b54d869ea74d5c090327cbb2cd2254eda0d742dee81cac27e57354f68a3cd07999173ccb71ec9f22c6113e83b0c27e2e45a9f33758a290230cad9b1513a53cc518e9d5c94a66a7b25))
(br 156
(br 100
(k 8 16 0xc0e144555b48f02979333dd154bf335512b66955614c2caf03651271aeaac5f033d2f24555fc88eb45e7b452be9e8eb334b1a76a2ccd4713f7599157e8aa7cf62e3cc7b94a9e9ae81c5d4f978cdb28428f74e9ab810f3308d22689dc2aaab9334afaa7451073ce57658a899e464b4924645e0e958c52145c98ea51f4cd1b43dd3359656a393745d08b90b94bcc758d4ba11b458f7235ca729743459e8b96464b5d12313b251172ad86bb93e5bc4d2f2a697997079992341d2b7ba8e28abca27818acd49daa699a8628683bdd474f49d20e9dcce4615395a864fbdd471d6a786d2768a97cf62e25e77cce26e5)
(k 8 15 0x1328514e7b8a24997661314790a39e98a3e89a1c461314a54c848a7ec33344d288c44be8aa6a76a7a8e314f7274619aa639ee511ee62a662e18e81a8e8d1aa5119a998a83098a4ee864a4ad17c4d243dccd2762e79a2a69042cf4cd274c5c889d28871a2e7b949c0a14638f64596642a945d234cd4c8339063f91ebb334c707123d8679a74d25913338d3f308bb2dd3338c694e84eb0cc7107bc8a255e84996462b350e3529ce898993ddaee5))
(br 192
(k 8 16 0x1332671f46c8fa369d23e7ba664ccef29e99c7d3a47ef3452167993b18ea9d3e3647d0f3cd869996b5751b4ce561b67bcec4eb5e2e46d4f47cbbaaeb5e868a2771b30c9f0af8bccd2b75cf43de2e6d93ec5042ae4ab1869d46c9dd148b996859e661a0e87d4e5632d1b3cd035163e1965da0e7596e63ddc45e064c94e8fa0e7bb5475a9f0b1969f1d665d4e6e30d632cc9f2c65993fad9e84fbacf309f7599bad99845946d726c4eb0c993347b984910c266ae446dae22d967bd166b15)
(k 8 15 0x8fd3d3b46d790a7976aec2d33958c325644a16a7d963e29f1fbca2f453143ad8e5d9ca25ec745ce55c87b97675b1ce536c8dc5e8a2745d514a5cc8729848d9565c9aaa2d75233d04f9173d0aac5275222acc75299b2516518abe9a84cf32854d572256b1a7f9966a7a5142aa8a36d75224ad1741cf720eeb32cb720675a16c730c5421e4fc2c8598675d9656286f730e5e5953b4be661ee99a6f1777897a06b29032b15e6694672a2430902ad8f842d14a51d68b86db7b3b58e366aa8a911ca41cf73ad8e46db61d68b46c9d3de2e619e8cc954759869ed1441c4d4f50ab908195a66cd1ae759e645d3d7ba0e910c345a0642cc347d8e618a90b2749ea86aea66a5bad1b15e4e8c736d038dcee4ba1))))))))))
(br 168
(br 108
(br 154
(k 8 21 0x13b335034cc324e227d2348b0c4885b9e71f55ce73dcc91ee919d96b61d5d4bdae0e273b0c63b5eb33d07131c71ea4913363e97a534f514274952663e14b1f2894f88947664a766de430e3e23e9d2a8d729c8fd3d3b2bcf739cbb488b3244a766d55610c735cc9514294e68197651276a7a4453d22cd0e64f945a7b0e3f4924697945334a7bc89148d0b43d2f4a6ba15f2343e9f3723ea5a1e69abe296ba31c6399244ade9e14ac738ccd2fc5e5396b912c93ccb74c84c99a649c44392eb39ae91618ab46d4538cb799c4c294b22f2a4a9eb32dc9f6497e1aea527d321e47b2fc6d669121548197689a94639669932559224529121c67b96566cd408b32fcaf264c918e579c679912cd38899334c96189faaea99765fc0c9f0b32fcbb6b95e4bd8763082578d73dccd39ce244d6457ac22be6f4f0d74bccf59c4d2325)
(br 114
(k 8 19 0x1456548cc251313750d3f4be32a4a7a4f712a521238cc725f3752c445595d1a67339c7b4bc439ce888f65384fc7d0729dc66baecab52a2455884c7d0744d0b4bc739c683a2685ccc99a13235d81f67684a16a526cd75ba041468a9e90b39e12409c40ea53b3c4251367a956625e71c6488885a3ce31049d52c7d23618e727cab5fa4423d5e5593a28a4e98e859454a5753b4894e84897bccc748d0361b242766bc7d2f40c89ab33d5158655845936af3ccab3de4683a6e30cab42cf741d9248d790e738ab33d1cf116388f9cc974f4291af115e56e2131f4f692991132769bc8ca6c454a274a548f0226f2335d11acce40e25d94e40d14408c34c992204a752e163e14e7994a4c9046b9e673964719b8a19ee79cdec225e9bbccf735ce78c8a7df452d75455969329)
(br 129
(k 8 17 0x2764ee9e2765fa8aa71ce5fd3e6e29e46a8acd44c9b4ee66156b0cfc9f9cf3361c650b43c61a8a156c72fccf89a172f28e9fabe559ce22663cf65e2165fd3e6f1b26ea7a6661ac61872f4dca79c66599a5fa2661cce8a17e63976d744c4bc51528a72eed61c545ac98ec39ec7cbc94558cc78ca7218ea2b0e7a9ba7723286a49862fca730e9e26e63a4d77684c92049ea876b29cbb2bea51774e4c35297e5dd4dae18e53cdd332863153d54cbf2ee6ed718ea7adeccb0eb21766394acf18e9ca7e99b0d2f2ae2725)
(br 99
(k 8 18 0x1465f9643c87d1e48d1a644f069dada32d7599514b225e94a7259b89855f545465372335d27f0910b254e692a51295c5374ecb2aaa87a4b49429255269624aa5324e75667284a7427ce719c9d1e54ac515d2964a6150f574a59ca8a52d2546c854e692990cd14a669f4c9ae8d727ce73269e2329e92fa4a944ba74c984847d079490f236d79e9048fa0e9ed25322949d4fcc946c5d9565990664b348db5c33e7e97a17139293b424e3192d753a042c91a3a92a35c7d4091f41c9fc944fcf420a5f391f5454c98a28a3aa64b33159a103254e53d515927111f4bd3746dc625e9da729930dae1869dc8cd74bca5a7e9d9af1f4de1e47d1b4dd394fdcf11)
(br 164
(k 8 22 0xe330cf33242fcab94a130b084a5e9dc3cbb39ca590a5db5d39528d7514a54e5294c8e32970f4e53a236679ee930bb2acc329cf333cd335d0b53e3e8d94f54d09684d792a32a528a30d328c975221571f19e6bc3ccb12543d3748c6d330d74ccb725cbb92c2cf7648d32124d92e489a70f38ce70d753e1e2ed25799c616f1f43d0b495cea512969a646bb24c5408495ee9166acc232a523285975662767b9ae39cf784acd0295)
(br 74
(k 6 17 0xd730d0b030cd732ea71f46d239e86b9ee659a66790252c7d614de5248cbf35d1b32d3f88a2627e8dc247b9968dd8d138c8f79cacc35d4abb)
(k 8 17 0x14e5bb8c45a5e67b0cd734c4dbcc69a1e6799261a0f4b2126b99aa290264aac445458f9238ccec334a594c2c33c45aac9f29cc32a6465534cc53bdcda85a4a58533464f33dca7409194cd0baeb24c539d221ee87a763250f3c8fa4294487a8a6b9ce7b945465394467e590ea288e342c619ce6b9ef53514b2910d38fa1e7b9ce0e78ca8a519f88d90944ea65948dc41f5ae4ccc57387d7b90b514d734cc5212cd9fa054a2b33f037b5ce734cb7a969ccfcb2510da3d9a63a9c439ca7a58c329d3753d254ce7239a44879ce4b88525e7e814e8e73cd134e434ce288a733f0e248a229c93339cf734c94a4a88cfd39c29a944732bc9b447cd79e884d4e4a3de46858b789899a7291a2753888929a6716a6535d0d346d0b6ba268151532b3)))))))
(br 72
(br 132
(k 8 17 0x11142ce74945691142d92b31ee889ae759ce264ab1d69db24a539d67852ec6b9ee759ce858919928ccfd454e5110f7a99d685b9d67710af3ad665d9a61a675acd8a46d0b2acc32ed193ad926ad741764eb3c973acc934d666aa0462861c7c61abd1139c8559a54858bb4dc4be1e8da16cf35c529aed33ac8f8bb4ee1e75b14f759d24166a5699ce2969fa771f2264f63e9fc9455e3e89ccc5f53aa2cbd864dc47d77332cb13679114bce75f89d93b61a8e67c7c5658667a6f250a533ea69bcbd8a5148cd7487a3e6d232b0a0592ef28a50d5739d3b35e367b864a92629cf334ee3219f130a55798a9dc6646db09ba8b1f2bd9e13a56c7c2ae9733619331cf1f5f8eb42d1f648c936cbf33c75cde46e5)
(br 136
(k 8 20 0xb336ce72669aa369793357626bf07d47d672cc9f99b3c4e52f4dcbf52b5c274a522d5e2bceb2344f99e9d2369b966a55f9af4f1392ca3646d6da4ac28c91b2ace346855c6539167494d4b0a36a6a929c9854a11a52d244ad64595ca3e92b194eb0c29c8c92f71bbc97a370f0ad7795e8d946559665393f1f25c8fb9d866b89d52535574d75fa641b4958c8d7524b2c48594dd4f126b244835d4f8c9644ace4893bc311715869e99adabad254a53d3325ea73a9026649d39c3be766bd24814cb144dca750ce540e1e979374d5de53e3e678bb4cc99b3e261659bc6cab4ecef54c77c7c9f44cc34bdae454d775b249789f94f3d39e926485fcbdde4ce6e3bc892ee3ed509f992a3c0cb358d4f8ca5e6ba769ca4635e2640c36cfd5366499d266e40a6a464a495664a3253ace3ecd)
(br 156
(k 7 18 0xdb3343accd3dcd7bed2461aa65299a7795657d745f9b4b5a0697881a77231df139987793a81a773329e324fd3d43d85a7861c650729d4f15e53a9e979673d356e219a75a7681c8d4f1ae53986a7a5eb294a66c66ba1335755f4fdd666a0e97986a79659dc6515a48d726e67c0d7127483d264a44d4f55561524759ae89a07259ab2495)
(k 8 20 0x40cb3186db0b2599b64f89f2cd8a35d9a26765b18c5a3d2439c623154a5f4a56695657d744eaba36d9a6d18a810a7514d747ce3619ee9bb940f799d156b4ecd742ca2a7ac341c7993d4e90ba29ab4f1ab5d8f9d6315432ba61acc9ba869dabb038d9372071f29ea2cd62a42d0726aa1a66a3a1683d8cabac66ba7ea3ac285a0e8dbacb0a374f92846d9eab9e6759ee11eaf294b377a0f3313f3949f3bd0775d743dd073bd5e52881cdd23598ef41ceb4fd3c214efaeb5c27dae2cb492068a27e9e72c7c6d9de7991f3bdae838bb4fa9c839ca4faa73b1de5d8d75994e29d032504993eeb44d3b59889aeca52cd1f4eca77793b29dcb2f1668195653a366b93a19493a291f72b0e32c9))))
(br 100
(br 64
(k 8 16 0x36d1b40d2f31c47aaaef13a4b9664588cc0d4eae9594c881a168798ea72dcb33e8caa74b3214ad5664ad70932dd2e6383ba76b74553a3bd8a65a0651840cdb8ca4733454aba9281996a1c95765995aeb13f4be4a2dcef4be664cc4c2b48992a86778ef5d9663bcb38f84f97659c7c1859e449635dc9440cb333cf3a7c5692cd0ef3dc9b5b8855994e3acd731cef36c50c8577a3e659b6bb29d3a276eb2768da3ec732d5b09)
(br 56
(k 8 20 0x94a7a8cbdc9347d1542c18479b8db4458c2cdd1b99a4a85986cd514758a3334974ed6642d3b638cf77c2436d26232a1bad1f167234ed3d36dee4ed1f8591f18e799b71530a9faba9abdd0b66a8a9915488a061666da06931b6f75790b44d8e0c749a063f8d683936af3c99a7d2165c4ef84a2a8525284a72888af1fd0330d0b25c9240d113c91142d9a30d8312439252859ef6d428eb3dc992524c8f661a16db0f757a5eef40c7b91e9f23ec7188859ee67b1ccb10ab33023c93db8b6c63bbd03186cd2c830c9f2ce528fa7a9313ecf11f27e529ea5ef718f0b9aa9424d0327cdb3bd5720659528dac506f4955e568adb68ab184578d755a3639936859aa8b494aa1bc9952836a5e56c659aa2a2424cf742c9b41cfa25ecf12f8c996a790a9da1ef747c8ca8697a3f2942c85b0d4a2bc9721c1bd5e30a9512e5)
(br 48
(br 114
(k 7 18 0x8fa5e87b0d332168fa5f4f1454bd86a725e8ca3f092069da1e83a9e9aa667ba166193b5390943d4f30d0b9493b44503978c33dcbb17ec741e3ea510953cc352a1426d564e90e2748b52a9e53a245589b5396e99)
(br 154
(k 7 15 0x88913c0a747912e44d7648d1b4451f4ed136392548d1b44d3b6d8c34eca753cd747e06a523691a0e999de89a3e9291f44d4a23ead3c88fc45253bd294c89d9de8fca512cd1864a5815253b40d1f44d11528ef36cf723d564ed2f35ccd538c75b881aac88a768fa26bb29cb7335127d0de9df1f4569289ac345)
(br 129
(k 6 11 0x4ed954953a29c9d44954990a75598e4d853aad0b4c97644b3447d13559366b89d5399a7d1568dac65c5495762230c4cea663a763d986598c8319ca9414f8fa1f2f5ad3b0c38fcce9345)
(k 8 18 0x6693a84b3c4f49d55d378da72d7176a78cd5694af743c187294e5195289d3ea464ed2366c1c758bb848a766c942ad0b1ed152b53a66977130fa36e1252a8aa49ee24d432748b44d234ed117583ad133ea8a616129d1368f94e890852c8a718a95762b499294c32ecb7ac2a2a46a71771f66bbc42d9a92986a293b84a26445d64b93602ce152653a76465238fa22b8c254511947e8a92d253a4e5555145923e92a73493e9492b50a23f1913b47e1288e157951447d9b494c91147d0b0b28ca2309ae9294bd1f14f2525e8f99f4f4e449a8a9790a8f95d2167636cef13b238e692c2c9dbae9244ceb8896423e83a8b79b892946d1f1d725a48c54ac7))))
(br 68
(k 8 16 0x40ca514922d4a5696e9d0dbb7a5e4f9355267219e9f36d1b22c7781a2aaf1ae4c85f9aa8b26487496066da8c0db5551b579f4ad2068da9525a4a1446d5e155d75d075a26ef40c89b6e663aebabb2ba9aa362bd3b6d95d81b344e48fca49d4bd5e4bd2947d0b529491f4aa40e8a2748729576e523e97a66538eb2dc47eda28a2ca72a93247d2f11f4bd5f4f1334bd5e5596e5dc4c4fa5ed7176eb3e865cec5dc4c77916eb35d4b11)
(br 24
(k 8 13 0x4f9e430c8f4999e928ea510a731c752c8b34d5033bceb20675b1cf230d0918e568b28b0c7516f22ca92479942c95a629e4a2a50cd31e32a491e88a12124a49ca30c8b495092c87f2ec52569454a8508a9b485a2842966126694a31d5a628164ad52a3266a069319a79a9d1531622990b2614e58ca4a4c8ad2de8a6285a0cabf24a83654c52a8378e68f20c7931477916639954a1159529d3b3ad490ef394ebbc975a4a96229d)
(br 40
(br 86
(k 6 10 0x3c8da4cd24cb1322659a5290af702cd17453688f9b59a0dacd2950a930851254a16535669d46da06778af1de4fa06cd9998e92b3c2ca324c8831e430d132ca168a169169d)
(br 82
(k 7 14 0x20e8f9df814450331c6591e31c92652647920688861a12bb27a4f52542cd7cca750a0c342aec7a214991959a4f507314f25926687877c3ceb3ce522ee0e858b340cc78d86555cbb2749db1e3e1034e70abab5c9798f4f18e94bae4b491164f6126188b30d094284931cc8b328591942eda853e8751f53a36cb331d0b3dd074cb9445aae27449328f22bc9d2ecc73e89d3dc79164654ca4b35)
(k 8 17 0x103368f3494d4e52168a27cf708cbbd1b40cc736d263b8eb3ccdb7babc20eaf498d63fb94fa0daae90b191650b396121fc26d5e5ba4cf76698a990bf14af29b8db99a6acaa4a35ceb13675a06678cb3ad3e33ceb639b64652f3ad3372abc33d137798e655cab710336ce5998ef47cdb50d0761aecfa0e5c8a4a5929a9ea4a4cd25c287d72c6579ac9195549b4f56136d7127a94a32778ef8fd24a4a26b0cd48ca26b0b968a11f27d3b579d65dbbcc732c9ca965d90adb2c28cb96129d)))
(k 7 15 0x226819de7598e10a94a48ca8494a9d04208540d8e668c75d8cd538454a6287d31c6198e53a9489a76a49d656a7a52884d4a7b094e964088a41f4ad4253d1e5194e8e41355d844c5528898e5a794a75de5614f45852f6a5cb094653a491ca7598a4653a314a7274e55291f66a1299)))))))
(br 64
(k 7 19 0x1a6539b6bb073aed0f72b2c1de6bb6d7665a7439c4d5d86796e529ce9daedde9fab4d50bb34ccb528ef56b348da2644a326990b1a6b752884a748483bc251127566d345503568a50d75295b191565383f9c66b9d6888ee53ab4e623d1f2ad5535cc22952e49abb09639aa31c612743c93a598fa144491e49d52c658a09346d5a44c95491133ad8e81c459a99)
(br 132
(br 114
(k 7 12 0x679b6bb1ce759b6bf2accb11f43d2f3ace7579de26f234a54914f2f47ce75f8cf3bc69c7ca74bd0b39d76a50ab39d7e5d87152996ad12f42c4ea16a289771c7c6163f2921f236184ec9729d4a73c7c4e53771a1655c8c8fa6f29638699af1f4a51948d6e99)
(br 76
(k 8 18 0x3550f275394653d1861651924d8e6d9846ba8e4f9b69ea72712da9fc44578e288888a7c73a469da3e4ece288ab4d75548992f53d5b7ba7673ce58e2aa9c9ae53cfc6998b531ce6bc4566266acafa94a32c339c30adca523e9794e7598a52c45de48d1118eb1c4ce742d1b554d76de146d87d6389f272aadf5296685594a5b94f1f0eb36cb338a4d8a4a4db6a8cd556235d11342ca724d8e5989ea32aab1e760a561966ef48d472fcb70d7308a2c78f88f966aab1dce1de6d9849d9df39518879aeaaa7271578a9abca3314c2a9a46e7aaaa72c736d5d8890a950c518e9d879254cd37b1863a74c536dae314c7a397daaa7234c38e3e979d6c333447e8eb19374952f878c36b925aaa72c726677a7287b6cc234cd70ab2de769fa5e9bbbceb36e2349)
(k 7 14 0x2fcaf35c28a226b9eec53348da32515193dd43918529566297653d75852764a1469214a62aaf2535e5288b6c4a461445565b93e28888aad5e18a5fa8cd32bc2892939e22bb5285b9b667944ab2953a33cbf569374bd295259aef)))
(br 136
(k 8 14 0xb34dcc736e14e5272948d30c2c724644b96da25479396b24126a5fb3250d790c32ce64bfaca929d12f23e81a37555251961935465495657e7d10f1a6819d6a7236e725cd76185994e4eb0cd35b90f4dc89c0d1f35cb30e35194e955f856c6461a773d4dc71c4cd71ca5694e879af1f18675b9d8ea51461b677a8c971848b2970a14b856386114a30b1d2a4f53a1249d1a66393a9ca9692c526e71a5e25ee72fcd781871cdceb4a53948d8e9a8639e66db8cb7314d78993f0c328ca5719aec729e3ecd)
(k 8 16 0xc32ccc735c890fa7129c0b3495995e1a6b3225ca16e5f90a591865bb94fa0f3354da12ec3729f4e29d18e61ab41ae97b0c8f93a73a5ec77292a3c81ae9c8f52671b0cbf092c71e444aba739ee31ce71fcf735c8972a14524b230cb731dca9d28a9428cb331cfa1e4c739d4a6353ac50b24aabaa49cab68c3274a48c3819de591390cad7214b2c72b49c95a9509d6191f39d132758ee5528c725463a0647d1348d86e53568a611b68193e9c91f34d574953f29d3b1de6da0c97a76d74e45b95e9fc2863a2681d1c38b5d391ce89a0661a3e62a7eba51c94a6e92a66db2fb033be92cd)))))))
(br 76
(br 72
(br 136
(br 98
(k 7 13 0x51a13371e6b946ce339c4dd2b50eca38ce7c2a9a2064fa1eb19ae8d9967b990b951a122e51b1468a99a738c49a34c9b36cb34247a2cd093a8d339cca124c322e739954a28c46ca361d3d590e361ceca54253b491665c94a81)
(k 8 17 0xb9184752fcc917e2cc9a534c92cd0f103194dd4e9a8ea29cc333166559de409ca1495c97e4f966d33349a324cd292bf204ea9a8c92fcc31f0f30fe4bb0cc92fc9f2ce3e1de59b0cbf36c51b249f53cf452a1e4f97e3bcaf619b611fa4a9b6518475669cae3053e9279c7c46e929cb8c134b29aa933d17d40e92a6a729eb031961884d953d3ac38d1b84ab275a3f494d57e09b3d3ac4f53940d874906561cd57226b814646d524eb64a742bd353290214f619d69dd2559205274e8af274c0a73352057218653d25395659a36ceb64c540714e4cacc93ac3324cd3682ac9f6b9e669e066a72902d9))
(br 140
(k 8 17 0x24ca73ad15514bea8ac0a2b49077e45393ea7a4f4b34284d1814291b3da4a2ab92bacd2b42aceb5f9a66187564a7427cdb3ea7a45c9f3a851967494f7021f48b4eb1419586525815f8d33dc35d863ba754a1ee9ca2f811dc2cc9f45f026511736f027d1344f9594f549c0a758a14ec52959a6049d3348d569642ac8f5f89cab2a29653ad591ae75eb54951702bf4e91f3dc4fa9c5393f1506214ed73ccebc0a759228b15669b451a2a5393a6995a34cf73acb327ce3455727384eb02a7181759a64eacca562a043ccd75c9b62b29d246458eb3d11f3be7b81302e3618931871f40ca2a7475966618c38fe0592e5)
(br 132
(k 7 17 0x590c523c9d2cce327cdb2b4b2529933d15d8fa4e34cc931464956ef92d649e8c936b5a38ce7aece49c93d13461ae9b34511627ab9275de24cd35993e45eb2529aa2949f3551b6291b6dd249e8ea6c93dac8ef39d1f2e692e5)
(br 108
(k 8 20 0x5fcd4e514a2365591ed738caf39c479c70f1ae87a5657c5d0727d8607346d665595e4fb5d073dd921c683b0ce72acf71ae9f5f88793ec36698b491453e916528a23a859b24e339cc5335024f4da11f81846e7ab3878774ae2e839164fb0c619aeaf0ab28dae35d0f798b322d3327d5e839eec92c655a7aac8f734e2e0c68a185164fafc1ea7ac50a52064acda4835e7a73a0e4128b4972e445f49d3249e99515368c3194cd5166a710fa458a25591a3a94a4acab41d2f515170cd92e0471c56922b2be992669c5551c6aa9e6be99b4920627de6839cebe9ee6690371e44da43d2544e6b39)
(k 8 15 0x24c6513702c509a61093619ce9d038d8781329813dd1a2e89a42cf49eeb515055a7b1728f25126b5a8f15c0d242154935c8d9e8fa195494f58b5d0c351d3a30cb38acd41dec0a0e7ba8e9d4566aae98a1d43090b92d941b6a757a1635d397b8ef47dcb3d1de8d9b6758e63acd74ed1b0d7619b7451d66bc96069ca7492a3ec511718685c7d1b3967a15e75a07172071b09f6b9ee77c7d3a3dd675545798679a3c7bacc7bc7e2a62e0692c9)))))
(br 136
(br 92
(br 64
(k 5 11 0x1294cc39ca522d8ee31fc63c54890b25b956739e629c7f3acc76ba1494a9a9aa2acd29294ab2c5)
(br 154
(k 6 13 0x454e322429eabc7d2b2f34d1c755206699e664cf70244ceb29b27cca525e549556729d1498aa52cd)
(br 78
(k 6 12 0x45937add95154ac84af33d2b679a669ba4e8fad7595d44adc74d1c6bc98e9fa2eeb0a209f20eeba9554ad3276226f594bc45d7d95a5eacbaf3253d3b9c92b0ee639669ba8e8fb8d1b3ae1349)
(br 102
(k 5 9 0x62a2a759c643d4e9f23e62a2b171194e5c653b1c26697b153b4569303)
(br 66
(k 7 18 0x2bc97779ce6383254d7796663af35d56555465271f11f3b93d598d33ad032c8c363a9c9ea9aac8ef22cb330c51d595567abca329cb1ebae32f2acb329cc54146ef2cd599ea32bc8c3cf5794647f20cc94e58f29057cf4c7538619929dbbd0f3ce3e2cd0f3ccc3272aab1dc64dd2f3ad334e6f24cd3f4dd3b4e62a94d243ccd7325de34cc935e0632489a3679b5d1689)
(k 8 19 0x164d32e95a164af328592b44334ce2418c34dcc7146a545b8c4ad5922c32d767a174651a6931f1f451a068c9c62e95a388ca390ca3e8624d2ba0ca478fb5d7784bcb35d6393ea4ca41c4ca3ec5434ceb2c855a92ef40c9f3e9492e94a7f1de63a123ccc7698b2ce52939cb21657945428cc71fd092ccf7321a673ce6b253d3b5646393f09a4b140e277228229ceaf04539ddea31889726d3e1155d195163bc8b27e128903f92eef0c326c6525d8a4491a8b38c25d8a71c0cb3698268fe4594ae34545b9cec56384f91679b8d5e49))))))
(br 102
(k 8 19 0x6ce45790b1b8f32590f39b98e7191538cb3390e39cadb191854e66e8f8c58ca2b5906c9c7851c779466728f9b4324e34cf22ac86391e71e45b2bc8e39c895a073346c29c9f73c7ce38cd748ca6ea7a769ca1e759375e449999032dc53ab6a9956db0f34bd569b92b465171891e9f22c8da768cb1d8a46d2f4e4f34adc6236879c6a798f2b1636d9165193e8798e5f9c645e069da9f378a853a7e9f4dd1731e3f490739e6a3a7e56639376d88f9c6a1d95594e463db57936a322676323e71d3ceb0c5d2b337d5e55926f1509bb6f3230db69226ca4a329f3828ca92c75e495b6ebb290c77192b30d0f38cf30ea9f8f9794dca79d6619c638ca33acc7cc97f498a93794879de5b335038e92ab6288a9b23f98b2b2466dcdd135b8a798e8fb32b4ab2c2c5463a93294d55a81)
(br 98
(k 8 15 0x38ca714a53b1ca35346187d1a626958a71dc699e9295286dcf56984a74718fe448a231cab208b7166122acd20e6719a655a36aaa8cd93e8d345c819c69ca5e94b1ce752e14538b328c125299db1c975293b11b40daea33e853d3b3eea4e3184185399da7aa54e999ac88fa5e99aad1b38c5593e5b9c66da36c71de6da8c4ad3b22d8643d3346dc6061b2a669eaaa63a2f2b2ab1b6da7613490ab2cd164f92744c1cd5653b5c9f0db4e527aa8dbacad246e9309638718f4a5a7eacad28ca929c9b2a54249ea9228a126151a542958e21c7d44c738ca28a95b244d4929273a953a5247b274c281)
(br 100
(k 8 17 0x8fb1c3a95a248d62e88aaf29c57503328bad939447d86579d69d092639d6729b36d2d20ef4dd194bd5e55857966ef23cab465d62bdaf294987f2263e041579e4ab1b54e2728ca93332caa493950d372fd35524db28ca5551e65fc7d3a35d5d4a54d2fdb27d18629d6630e2e8985393ac32cd13778d72fc53acc4d5b25393ac379933366061672975a946055d1b45929e7a9ca5214ea59554eb0cb344dde13a8b94f3d4cdb60b328e569191f295345f6529d555d709)
(br 99
(k 8 15 0x11353c7591f3ac5453d5e4ed554d5494e58675a2644eb2e30f2308d751d1f209195253747eb2a7113ae90272859aaac32bc57a4f2b4dd131ce53c7c53861c4d3755a5ed72080ee418e3136b9ce81aac6995e71a9cd2d91356190e409d6292c321cebac91e08f61ab465586a72acbf0ef6197e819b72744ceb34a744f5234e49caab4971a4e5392b4dd3951d55534cca9a40aab3d1d63acdbb79479cd253a1c68dcf54d39db3090ef43d4b44d1b39d264e461d255946461692cca468ca72466b33d27256537569cb79718e323ec30e38fcac84ac72346d391270f49cd72566ba4eeb948e330cb39664791b6bcf4b38eb5991e6ba6f2921e8ba371f5384ae9a9ab8ca4a6b1f26b3d4a53a1d49e90352d27396b289a7235d1fd49042baabcac81b5e7a9ca9b912729ede5b2a5)
(br 95
(k 7 16 0x7f2091e34a12af1c6eb1841d6719869540c7b3bcb31255e3cceb38ce73bd032cd463bd2947cb34292ea522630c974ae7a5294d849d61f4a522c4575252bac6194aad956aaa8e75d64779b64ad2f75c269230c9cc4caaa3f2722aa78c2c0bac93a72a59aa7439e5699a3691a26879a67191335e061a66ad9)
(k 8 25 0x53a94519e689b646b8fa23ce3274a7529b612f4e91e94ab2eb44d0f35c2cd5a3ec24599168ba956ed313d4a54e24ce545d3527e3e8a9164551311e8fa2693252a7578a4c7c53cf44996653ca54a213294d4a52529ad3d495340e273a96e0b529cb036594a2a52aea9a88aa527d29509a4a9b2b554bca9e9da9a8baaa4acad53e6aac94fa4c7c97a3f132120d252a1259cc9794ed59a4979555499acf4b2933ac903a4a72a6a7b194e8a6b9445a969f45c46d66918d78bcf44254bb2adaae8aee45a91c67a57672aa869c6caba694d4f53b2b29eaa93a14ef345cd73497952cd46b90f95c0c116ab23dae5796f136c8294a74be1e8da748d8ee4adce8b23e55a364544aa93394cd5d4d4a78791b43e5e46d2f73abc728a72dd8d958a753d739ab6497bacaca1e73a5dc6c3)))))))
(br 108
(k 7 18 0xcd54cb34ccc50d75b956649276292713ad7598c74d59a4126a4d5333970a47e7aaaa1e314f39293b1ce7998a5ba2e4f9933d535292aa64d14e5c899b590ab2cd25045aae3fc2ce72093e51addae628d326cfa2dc7b2ad5338cf303d145ae79acc308ca28b154a13671aacb766d24b6965d48b73267aa6855b1ca79292b38c95b4d33336930908f93ed738ce726c7f23d567987d26c9f1fc6d28d926299a71)
(br 132
(k 8 18 0x11f10baecad330c935e3e77a4e73a67851ce99db433ac735ce7336bab6cdc6985198ed74e85393ac7528e220ca726cad2cc5995a591c59229f1714e43d3749a2ed72ccef1666bbdce30859fd6e52b1c9f1ae99b9d733d1ca34d1339d1b38cdb9e8649b73daea571913a4ed6527d1f39d5d24d8e27aaab1d724acdb3bd9b251ae649c6529a635cf73bcc738c9f5cd344f58e166d311f4ad1946e7ac7568c735c639a6518d742cf572669aa14a59b1cd54cd3b49)
(k 8 18 0x59b1d033ccef22e46d179eb5c639de9b08f8abac7d31445d1b28dae9d0db8ab3431c8da748b6b847aacb37593647c935190a24c79c7cef2159a1261894ad738ceb1165b83d528e32b47f73b1c3e99a73bbc9f07f69a4e9b98e7392b38d371a671c7cbaae8613294a0f4e33eb9447d8e77877d9c9339d1f72a14b33157329166649366a8d331cd50ea2688faaca74eb24fa1a67d1664954f1af493ea74616295a1a6719747d574538f323d26718fe35dce3d1ca1a71f35c6b38ce7328e334cba6118e599ce3ddae850c2d518ec55c87b9c634d4e59cf431cb71e89242967291d4164e539d8e9d1a6798a234c920fa594eb154b19)))))
(br 72
(br 132
(br 136
(k 8 18 0x13338c4fee31f1c6a99765c9ae64cdc29a6154d585123ae854a177a130daa5c9661d699cace3b291b51d3f45cdb35ccf3bd2f62830d5546dce5d9c71f3acdb3bd3b21e7788753ca52aca755cd571a8e8f90f4fcdb3ad5745d47aacac77a1f2f4e8ab2e4cf354e735e6f49095966ca53eba4aa6e2b6a792a6d9666994a77b14cf1659599e779cee34df0a1b55d2b495276aa3153351ce70c387b8ccf1c6a3cde933904fb5ceb102ef38d724e95d2cd7e2cceb27659d6b4ecab22e3e97bbc5994e77b8d8634c625478f966e323e9ba5eef2054a4cd1b44ce33bd9e095d85396b93a779d66d6491b149556568d9029d325b73d)
(br 184
(br 146
(k 6 10 0xb93145254a5caca5bc8125e91aed394e8cf2949325d8a20592b31ee43d2f35d865590264cac23d8a568569653a5599232502ef)
(br 156
(k 7 13 0xf756d4712b50deea399eaf38c7793a6d986464b9719ae17271e155d58471c658a67d5c899eeafa46978e3326579d09d33c2cae70a0e336cacefb087529c6d314b938c9d166336519eada5e879c61c66da7455ae4d5b290f15399caefa4acd338e8aa6d24998a52e54736e32879c6e7)
(k 8 20 0x95294e71cab6839649ab6511f5fae64da9ea1a4671881958e55292ad92b4779b6958db12a64caede5da7452cbb8faae2ed5e4cdce44c954adb35528615e9d1c65dd9452992d9959cf6117d4e8db628759ce4acbd1b38d471c6759ce5792b3f36e9a95c642fd3a25cbf628e315a629ab0b0e353cbf5295a176558ef852b4e32fd4f3dd3ab298a6acce3e1655c95a629173dd3b338c8b7a16559b659ccd178d96f594f746c4cd1b739ef1f0eb2f8ea62bbd0f9788b2cc9f30c5d86752cbb619729d0c34e972d51c66d88b3ace32bdaac518659ab44e9b21d6a345c6762a965749)))
(br 208
(k 8 18 0x256e52542e49d294ad7292b3d24f59073a1e9dc5e6e7b9de4ec45c956b9c67bb6565958f74dccf918aeac6314c3ababea5cac36cf733d5e314f742e772728e9dc6c55d0249d1bcc92772d967b6113d8b9c60ba469eeb92b4a59586ca34be9744bebabea94c58f89d314ad8d92b6a8b798b1f274d5ac8eb0b1adf778b8eb38cef4dcf79d94bb294b354eb55d0b2fd37afa8f2b28e39cab51e6e9dc6ec34912344ceb2ccc333d3b38cc2b16c27395a4f4e328e9dd84e7ae8619aa97abc851c689ced2a4acd538c16b9ec5e56a399e73d8693391179b9ee9193b93d348da72b08b357449d3b619ee55d8656594a4a7436a929d9cf61779923bd0325)
(br 176
(k 8 21 0x27a6aa8aaf42d3b39d4d27a6c89f2ecdb629aaa69a45193e919274dd4548d3b7b9233bd9e4ee1618659a4c91a3292a3633cc346e4eaf4ed454e9574ec61abc4ed4e498f6579a58a13ed73dcd338d25465b24ad4738d1333d456a95a6d06493e51accbb6b9d62ecb328dde719a62cd173bd9e4648f48d4524ca74ed576d9ce324bb4e9aa2ed4a56a04618ef21671b0cc51c6b39d8a52ac9f314c33555e428a530db2465ce950175725694b89204c995867d5c5399eaf3653b9393756632e50d52954795a328da4a2ca14e9f95ed562cac6295a52c64b298a67c6d253486caed6513e719de73ae438d473bcf79b9b6cf3550245cd5496b349)
(k 8 18 0xf733db3450c2c7d27ac95949d0bc4cf412b6ce2489ae862ac97e55c94624b23dd2b390d938ca217667c7d253948fa2e72cf6b3491458caaa4653b47eb2565559293b1865f9cd1b36d2ba48c34a8cf308accf525938a5255499c8db4aca5164955da74095395279ed65895293aad0da2894a0db594e5de4e52f48d192752a0e433cd78f9ef59a48a535ccf8b893525b60a293b6e36c501767a73939316bb892c8498babe9469228aaea9273945cab912b274e79c86d94559a4b545d98a6b9469199e6da3675a166c836cef5595d42cdba993a8da573d15e4994e5593a6ace420abb45368779d73d13a6cd15cac9)))))
(br 136
(br 154
(k 8 18 0x14b4dd4d1933d5554f0c34e8a3ab659caca7c4db2226a52fc6193e53b267a8ad844e97e668c49cc8fa668aa7ba928e9ed8592410b8a2ed92949f1d73d353151664fa7a678fb616493a7114aaa93a592c24e8e26689ed8471649e4ad09f1c51a1ecaa33cc347cca56d336551f2e92f30c6c97653a34b8ac22c6b3dc4619e667a3761ca97467a9e61926ad9e8fa4dd9d6255d18932cf44f88d5599e61d862a1f48fa2a9ea66c92353ab914a27d534f5928a93d454a79e71f2aa9d2babaa9712569893245d4cd72892aea98669924f97257c553d2748fa7ac3b192b27aa3c5d1b4bdd656cb19733d22e61c554b9d92f59d634ee6626f1533d3316f4bf12b89733d19a4e99f1fa7d24448c2b65724ea2ad482e62abea672ba48cf56eab39)
(br 114
(k 6 13 0x1a64cf629da74e313a529c6c3352b093a5faaa30d331e71f3ad9244ab34d11f4dcd733ca7b2912529921335351f619b74f09f4bcd352e66a3992eb565371926dced3b49)
(br 64
(k 7 14 0x13333c9eac2aca92bb1769d0cf2675925e9da664e9d7495da9ead13ad50d94f85262e4fb5ceb38cef5587b27d2f6788b94f3d293156a949365ceb90e32cac2a78d71cea753e321c6a524d5539db239d724ecd72754fa4b14605616cab233d1f116e30b399a9e6162f15176598b31ecbb52b1692cd)
(br 74
(k 8 16 0xb319e9991b14e2e53aec8b94ebf0bb38d619e8591051946d6138db2c3146364bb2bd1e4fce622ce715e4bb0dc6364cf36d190a76ba9e9dd2636c502bd86e31b655a6e6ba9c46d5ecf0a52c95646cd2bb9e857976309a62a144a544ab4a4ac28c87d3c9121234cd1f454bbac9133d2ab3917db897169527acac3193028f8b25db6230d3423f4f5652f6191f9d8bf75d24d2525191e4d93aa741772335c77c7eb2185aaafba9574315465d9649d2267238d1f36c46d5e6d9565d94e8fb5d5923e999c73b23e7193ac33ae92d5)
(br 54
(k 8 18 0x11936436ce746ce38c9b244ac2750c35793e6d94e6902c9124fe167229e92d523ec08d7b89170a757a26db166f3226cf2ecef9e9193548cd955d2e259abb3d556720af819663991e61956d73cccf3bcbba485998693c54ef2edd6c91591c5192c2c92267a29eaccf6720e33daa899a7a3be9eacb0c5f5de71cec6197659bae929d30a19e5d9c7652c25dc54c5a494946672cd115274b23cac23363247c8ba66bb103a4a72c3334d2ad)
(br 44
(br 174
(k 5 10 0x9f0ca8aa7a0b361a9c79a925da7ce746853cf4a4c55aab922433cbb9e8e36c912a5)
(k 8 18 0x9d51c38d8ab2e14ca9aa6d93735d1f45cb3acb120b36ca9461a269d314329664ed6443c8b38cc53bd861759e2c65d9748d4fae427ca75cb56e24cd1736c8b93e59a7e6dab2d71de8b9666b976eb13799c4c629066da6763cc88ca94ef36c89354c33d08b59a2e2354e45493234612255a6154f09f50c8999f71c2b65155c85d967712e47d4e98a19e439b645d3b53cd74f94ec56a88d1842148d14ae428ca76ab143099e9d2ce7a1c65993b7152ce43329c9f5b230869628629c6d923261529123153d226b214a611f53a0f3959162a91a71a86d90e56d0d72ed3e8b9673d33c8ba7ac5275734d0d533ce75c95a21ea5b026dcf515566e3550db5691a3349a4f853d725d234393e8328725c9f62a22a7d6a8bb33c469aab99e86a9f4973358a449594eceb2ecd51aa7d4e88da2e53b154a117628bb4ea94c349))
(br 174
(k 8 16 0xeb4551f2ed1b19213e89454fa4553d3287b24cc942ae45d986a52ca5cb3467867b6489454fa2ca4d4f4a4c545593ed9469a15654f5542885a2ad256121495a3e9991a4294e8bcf499a7a392b23bd1fa4c549e9c5aa47ccf2ec55302b8c54679de8f97651a245189a4f976a71498aa3e7799e5d94659877b54ab539d4d96485c93ec2ce41ce97aace346cea6cc656d58453ecb4966829f1b38e7b491c5610bf27ce32ee9238e72b0a24b0b654a31)
(br 164
(br 48
(k 4 6 0x13ac3192d7192274d75d9c6eb1166d95acd)
(k 8 17 0x8d324d509a9ca74778a36b8af2ccef9d9864ed767584fabcbb28ca71c632b0cb32762ecd36b8a728cb36189a31628ab11f35d153487226b0c8b2cc872355a1ae8f9773d17e58576baa248ba36c52cd4a0c9b29d51531414ea7947653aa2a13e75294a3628c59a2916d44986187632248fb5ceb23f5911b355178fd3eca30cbb33c5691733cba46ae48f8f244976a52c68fab2d59e87993f7730c57e374f1b6619c73b564eb172cd8a91f43c9f294db2cca314e6194ad72363bcdb38d474f0ea52972cd62859d2f47d1bb2a9aceaeb4f27a9bd655526697bac77ced3bb10db2acea46a32134f21c8599de391564585129c5d4fa243acf3958b1cadde1aad733e6e59c557226cb328d3b36c2495e6ba7675206699de6db558a23f6511e5d9b6c56491f206779b74f26f591de81cec99a368abad3a7d))
(k 8 22 0x2568fea41c5b36d14b95a7f1911738d1f33cd73bd474fd0f58cb7d3d728a8d52748b9de819175998a6bae469d48a726687ac6b9cc88ba8f131b677d3d6335e3216671d3ca7206d7295b33d27eb79aa75a2a719dea38e358e863bd0f4feb619f1338cf336cef39cb19cecd3aca70a76c98ad78c86d9d71729c30ca78ca5ed743e7a4cd3f43f3a08bcadb28a9d7854f46b9de6d9d653a9a3a99ad2b3abec669f3930ad4ada59ca751c1d669ccd3f5c9b6b7aa717354d79ea2a22f3d52e3e2b47517d99a9a7791f9fa8e9d23ea994eb79c6b19af3d8cd6429f2ba6a2a2c799455599ed841d64eb24799ea2a6cab355)))))))))
(br 140
(br 92
(br 114
(k 6 15 0x24f458f89d276939e89d28d2327c8f6c9c6c31869988f9ee919c65993e44e268a6067a1873d586e21c6c3ac974499de7b9494f55d7596647d3d61b24559597399281)
(k 8 19 0x2749ea2a5996335f2273d74ac949b28ef27cb39e837a3e714e88ba2d03116719769f6c99b711de5f86b9ee934f8275267b23cad6782b51b2f946669c692a8a930b349d6427cfa92d1dce27c9d20e739dea327a4ea2a31ab5860d747e5647a7c73bbd1733cde511ce0f67d6789d2cd86378ad29cab10a38acd1a3913e3acbb33d073cc67a4b493bc3be7b713285328ca730c9a3d9b14943ce56479de81dc5174e8c328cb342b245654d5249a16630e064fdc67a0c3598c338d3f71495b25d1ee83a2e1ee9f24a8baadae14599a9eae8bb8b89fa8f6192ae2d9739652cc42cf44f90b156489288f45b64bb2b4e3678e706f4ad25196c633a7e45a0e7ba26719ae9f33d8a1173be5eab10e97b3da681))
(br 86
(k 0 0 0x0)
(br 100
(br 64
(k 6 11 0x1ee3eaac9ea2a6ca7c5da2e9d47c7bb5cc528c45d25298d93e8ef45acc599de4d9266da4e3489d4fa5ea7)
(br 114
(k 6 13 0xc33ac3aebb3d2ca1f53a9ed643ccdb3bcf799aba53a2e4f587450db8ba56364fa9da3e3653d5992b27d4e2071f61e0461a86758b330ca747e7a1869d4f6b37129eaea2e27d4e514ef45e569d98761)
(k 8 18 0x55ea68f2ac478db1d4ef2cc8b5594f5d07553eca8a91729cc322e4f917539ea5619432b5b3d5f475a7661b1693811b681b0229d3b4bd81a4c6c1df914548911285364cdaed145191e2fd458ba7423d3e40d1f518bb22cdb5794e35c839aec31ae8fa2ca75587bacc61a5ea78d87b23cc329d174edc4293038d88720cca478338e23d8fa47a2d33559033dcdb3ae2e9798a4cc8b23d2f11f175d847ac2892773d45447b654f3153e206839ee9591e2bcbf77ccc5791f4f0bb47c5d3a0ab275ae5fa66679ee479b68b5189f40cef27a628ea97c5c21cab24cae1c4f68b1268da8a559f56645cef1de6dc9d071b655a2e49b5ccd0db478ba690ba9f1e677cbd4e6d)))
(k 8 18 0x5854a8ba54e50719eea53149d2c956b08c5368839eeb0a2ea52752a728e4ae89f2cc67a5e799ce20e8ba9a8f46ce361976a51814fa2ec51868b8935997e9d2c8b3314cd368a4a8b8918630caf22712a572944574e3515395293a334da30d372eca2a74c55752a0c34e98a9518a6db08579574524ca5729a446c29c9b4ad1ba7c0cf341ce361827ac3574b2a52ec52b15ae2cca5316264acab25e52d24599ef3966dc429d2f528fa6794533d2744cd75d89b176d71cf2744d8a81))))
(br 156
(br 92
(br 44
(k 7 13 0x115a4a6b8113a56b0a73b228aa6aaed6424d035267a1865f9ce671c53a48d136cdc44f8ca4687d23ca3268650f4cf1367a8a95a20659b0c79a7ce74e94413f259e9ce0cfc4e058534d355c5b25d2b245ee2d5)
(k 8 20 0x1126bc0d6539caf23427db244a7a0b3d0cf6c25127a4f51a6ad6444966629432ccd7214c59eb245153d95ab213d77ccc6b8c962cac45ace2632444e66a79eed927464b154728f65045a1ea7a4c6f46a8e2cc9f43cc32e9aa0baaf30c9d64cf462d862e4cc47a8659cf461a744f91359b6459e7b033164633c59b0c81a7cc90714688f45d929d0aac592dc43156b6199230c8707b2149d135555953d498de8d0b340d7d6c91230a7a5d27a62b554718a30a7a4e98681b262e2cc649453ad4f5f6e317978c33dce733d4727c3ad26b321c5c53e5990e5d29ea38cf4ea34879d6a3a2e83a76c99282893340d4724daba12cc83aca30b25898ad241ce1e72541d1a50d2b28cf341d2564ccc93a4a599cf5b22e4f91a929cf474e82ab3d25322c91751216651d3f50d3e5d235b22b361624c49f44f99e513262b35))
(br 100
(k 8 17 0xd5061aaf0a9ea8a7118a4e9ab9113a539aa0fa6ba9e8b9878538afa4f4819b26aab29ee15adc893b3ad0744c5acb39eb0ca39ee618b39ec5d4fb08618b38bd8591a2838e156551495d8499a9e979818b9673d1b707b89b438b3a267073646ccac93aae6c8d958e8b3d357229b94f41d174acd9117a2cf6c35d13b47a0623ca7276e29bc9451451a765628a9d9d73315e75bdd470c513e55a5eb335dd636cf735e8aa7cf62e22e79abeb2aa6759ab2b41c759ef378a883a2e75a3c99a0eab206559769da764b49302b8ac20db50d0720ccd473dc51e4b494e8559e6759268189f5de8aa9a5ea4cccf72935b117a3ab627d177bd851222e99c4c4fafa81c94f76c89d2ac61c4d0754e2b35)
(k 7 14 0x256c349c27c9561a8c234a361a9c40cf338ce752517619aeab0c34d4d74fabc29a2e14a929a8b230ce745d25524eab30b1a9a8f20673aac1651e41a74e36192f44c89a1e579ce71b0c20b3d661e6539a6732ace35da943dd3e3dd2743d2f44d6629d3f44cb32acf78bb342cd2740d4961a2e73847abcbb29cd21c689a549ba4a595254ac5)))
(br 92
(br 176
(k 7 11 0x4acef574cf45c8dcf5352ca9e8d733cbb45c81629672504098b2349e7a8a9039291332b1739c5d4b32e8caaa93b259a8a7a6a73c9d077291b1172e91753d02aecac8dab33d45430cd458d66ab9634fa7e10ee71ce9f20671a7eab216838facf40c9692d9)
(br 184
(k 7 12 0x1031f5544f8d741d8640d5d2ec55a062e45d0735dcb3d04fa2c6f30e3e1873d8b9ce66cd43092b4e88bc1cac90255c7c45ca77398655cadb21aea7e3c99a8a97dad1751c1871fd8d64268e530b267a4f52b46ccd0ba6112b1de759853a66b266a3149d4f64b49)
(k 8 16 0x2fe9ea9a8d27e4f60644cab8b9ce81322838aee467ae513d4dd1744c6f29d9e799ce618bb352368ba3eae88ba4c8ba068a27cb319e818a91fbe89dc5c39cc32aed640cac7999e61c54c4926b5902a3cf7023022cc81a2c7c30d3b8fcf507099d15478fa7b174dce5ac86797e5d30e6a5746104594e89184e58fa17652367b9764ad1bc0a744e8ca1e66799485ae8e5314c21468f995173d0eb2165683a2e99881aa7373cd074ad33c09861d683a1eaca67911346799485ae8c3150cf35d073ad1b25647d3333c8f41cef45cc3814e88f99ea1c0d178acd5934913a328659a8619562ac61d666ab3206be828a6679d8c672be6a9f594ba1464e89d4f944b22ac59a068db9d650fa9a88194ce341d2b2ea7d0325)))
(br 176
(k 7 13 0x12310391aae45ce593cf54f0f391aae55d038b9179b857c5e27354542271740d0230a7bc9c8bd8d7520691d5d559ac9442e568b89ba771b26f176c91746d592a645e565155d8db267a1d681c5c61c6d3d21e4ad3d8b99a45cc38db666a5653b2bcacb145d135c4ab2a518a8127e859572cd0f4feee4f53f23747b193533d0b57547a7ab223681b5d073be76c99282acb3206569bb353d2be2b49)
(br 184
(k 8 22 0x89a0e72aab4522e45ce5c88c938cf4389ce7b917b799aa2cd467a56558a32569e944959d586578ef1de6da071720e7793a47d3c4597614e3b92f1f14f1b81a2e6d93d77a0ec310b45e561568da2f2b8a90f52d1541c8f45d1b9a91b45e7a45d1b97b5d921458fa1e39e36a1a56839c6c321e8da8683b3c959c6ab236af117a29aebb13a8d89d256d9a2a0e36d171af1b2ce7ac952877c7c95a67154f5aa256c923e959ee8b92b42d926acf52f62852cb34fe2e8d9ab3d25699c55d612b6cd14e3193153159a54d8b0afa9b15a11865d90b45dd69d29e75c6d3d92d24ad)
(br 192
(br 36
(k 0 0 0x0)
(br 86
(k 0 0 0x0)
(br 44
(k 5 11 0x4793e9293ac32cc30ccf2ecc5529448d174cd14a6698a81)
(br 56
(k 4 8 0xaf1752b3d515251254f5865999266a8b35)
(k 8 19 0x5149522e45c6294e61c0e7a8aa4a41322e517e618bb3515653a76144756195e4087988b1f517a9915274f61f49d4fabd0b08b59a165590bae94e4f8af27e2ed709f8b917958ab2bcb38dbac759e68193d6b8a32ac652748f8fa0e26655a571713b1f77b0d922cca29aebb057712accf4c2ab3358fb0d0715e479871711f42d86a7a2e289ae599032b06bc7d1b2ce7a33cd741db229d172968da3e8f4eb254a2a63d94e6193f15342c4907ac9074ac95a068a15673a771f4ad0f266a5a571746e6a2cce37bb659a26e8fc541de40906bb3d6a83ccb338d027bcf49ba56204615751b3567ac9628b329cab2bc5d8cf35ce738d6638cbb4fa944ad1b2eb34c519a4e98a8192d240f747c5e6a8fa563acaf3dcd71b672c6d2b1e6619cb1f9e8af3354f3acd730c6baba9f8a9374ac5793f3d629b269)))))
(k 8 17 0x799ee45ede2771f48ea671cf46491f4551345ccd41d0230c9d4ad143688b3dd022acf75bd3d8bc94274bf3267ae51534ee3e95a2e1168192ec333cbb35cab2064a4ed3d4bd2ba2840c7d1527699a7e7bc951b4ad9a21eb19ee296069f9032545d1546d8a46cac8cf0d74aca76199e55a960640c943ed153a0f3ae93a2fe6661a9f1f10b6191f2ccd942d2fa791f42cd9ae90b3de672b19e6da164cc8197abe9dc6c30a363dd2b6cc5c87a9e1849dac6839ae409ab5d8f8ab53d53355458b9632ec36ebb3b516373d0bb8fa36236619e99b3523e8590755861dbd3a29eaea2f2b4cc99cd68a2bf2b4cd3b41d1742d3d4d6362bb2b1e71f6ac5485877a7e99a0f3b26683a175958d564cc5799b57a98ef22ccf1863d8eb51c0c75a1e8399ebb4e881a16afa2f4f22f3b41ceb8dc959349)))))))))
(br 68
(br 64
(br 132
(k 8 14 0x8ba7c7f47c87a26778e76b99e658db2accf88aec33d2fa4873aec9f3bc6c9ce94b5ec2b719e9fabad4a9a5667a1773d27692196479de73adc32cd939cd64452b525254a4fabbb0a945251949d3a27622d530ad4ada9eaaa2ed7d5541de3d5dab33d27692292bb13ecb33c5b91e679ded3b0ab45548b4f43da49b225c91a262acad27dae759a7171766a9d6698bb355af2b25689a4eef1cee5b0ae46d8ad92aaaa4a9acd)
(k 8 29 0x14a51b1a5698469a4a3d3942ec8326ca724aa3739a66780f6919fe2e45a1e9293e79aeca738cf714e4fb4c2eccecf28c8f52820e2e5191623ce35564ab955825c7f5c9a66ba7c4f89f52c5d555b829c878b93ebb22c8f28cab6584f94ebb28d2a09b1f4e349497a4aaa8cadd3a4ad0749d171f5030a58ca2b495644ee92acc958a10392d259ad91a1596569ea6a40d2b5955353e362e55933e4a668bb172cf314f713a51a4b998c89b22e81b5d13335b2c92da668c22acb714f29d25b4a7c18b4f49d1634d4e73bbc4594e49aca73b957224ca426e9aa7a99ab2bb12f5662eb75293329a5bc5d8a1598baec559265391ed328c5d9a622ce32ed034cd463d073cacd74fa061a64bd362e9a917acb657311))
(br 56
(k 8 19 0xcf28d2519e8acd42355652d74e525689a4a28cbf40c51a069299eb9296ba25683bdcb99a9453699a72b2426c91a36af214e545877a568b4d4d30c9354cf1c69f4d5175d39572294c5214b992ca433ca5ae9ca3943699a30bdd2964c646a9291b49e99e8ca3e81d74e5b6939348e5184a3528451175755e9f28c2a8f224a66ae97e719a6679566aa2c9d09f3bd5e4e94633c9d2b517355cc449511122c0d2ab38d163b8a24693f5d2b288917353957222d96445194a89f28cab09f274d2951b5255758a2ac9b2bc6d2229f146e56499ad91117292a33d5625285b941695fd353972c44ab0d634a22955289d394af34ca50d24dd294f4ab88ab277b3d5a6a888b4cd93ac55a8c9d25693a2e7ba364acd346ceb9ea4a8899eaf12a30a224ea958a257293651108a888a26a8d352d74e55c99b09)
(br 136
(br 92
(br 154
(k 6 12 0x10f35cd309f1094a55a2c6994a2951622e93bbd551ae8aa532b267132a92b08bbcafb134ece4758af22d9e699e46993a8186ba9d174f85da94e325caf2fcb727cab33d16d9)
(br 164
(k 8 16 0xeb34c35e2e28cd33249d25caf2accf3e8d32acbb1dceb53c0c67ab29da5e9484ececeb5392f40c9b3cccf38cc5a786a99ed33ae2eef0f333cab266eb274bb3e8af2ec9d378bb8b8bb35d3f53a7c8ba0640dde4e99e699c64cce3758856a84fa9699bcd032948ba7e81a66eb34ce333c69aaa7199ed53c84e9aeb740c5da7ca526ed52ac9243d5b1c74f27ea3bac99cee728b1a625e56a94452dce733dde54cab3551611f4dd0f95b8ceb35d3f09)
(k 8 18 0xd526cad25cd33cd271a6b71a6378d23d9764d94a57a36648a5125d6559c75d0e34253343ce79594e5d90f38c4add6899b2d733eba9f05295a6aaec23669324d545aac9f6b93a09733d175d699ce2c2acabb1529cbb275d7170af28cd30f6722bd1328d4d38cd333cf224a1222c45a1253a8caf07d6a92921d4ad333c9493d49d4d8489233e72bb0bb9c8f2c9aebbc8b8c933cad458cf3249f539599989f0af9ca2a7d0a3318ee4fa9c529568b4cc9cb26bb03)))
(br 100
(k 8 18 0x2f27291343cd73aecaaace497a729d9ae75d241869218539b2ad3292928fa6694cd449ed299965584fa0ef58cfab39af2b49d194cd1fae85b9f43e9ec5e5b5b4aba576c26911e559b29f9a89f4dd895e51f3aeaa35cd99ee549aa522d299cd565135396f34d584579d647ed3491e73d3491f364fba90b72ecab2b5d644c95a06eb5188fa6697d254d07599e939b75d4be5289da55e1176d9de81abd131de5794656aaaeb3c955535b22f29dac2b4d35493adcb6d0e579aba8b8cf4be0645c8b75875a2d036b8eb1e453abc8b96153aedde40ceb2ed3ea5)
(br 132
(k 8 16 0x1b697aecbf1495d94e57b3c4bd7e4bc595da5653a7c2edb66c9d68d07b32ca493e3d996e534aac7793e55a5eb70d2469b436d3e5b956950e72dcd33ae2e575499592f19d2929a93a52bf33dde1c6779a7796a5695845753f8fa569793b4912733ec297ad21df2baeca4a69cf39728e31d6939cecb364ef4aa94659c61de6b9a64f996691d46d22d5627ce738cef4a48d5b9294f54a34c71a3e91a26e51569f3bd9ead0dba48b72fc4ee9289a6eaaa72b4ab24e50a188c2bb2752ad5055cad1714349d46db06955bbca5c28d34fd0f23687b8c1766badc5baae562ae7669a2e34e5eef0d745e5654cd733e36dba491727c51b6c4a5554e656e324e9faaea58a39e93a9cbbd2ac5)
(k 6 15 0xbf0a734916ab2dc0ee4a9164fb2c67a7ad357825e9bc5dae739e681aac9da329ea2699c6ce327d7645d6ea50e722eb71618ba06ab2970a14aaca2d331568dac24ec5d2ac5))))
(br 132
(k 7 15 0xad3643bce79c9b2a6e842958a6a92e234cf3bf435d19e4e4bf4e91a4999a528ef42c8d2955a3147799e274a36d91477a948dd0d244e9aa5391a668d2569b45694a62a54468db4acef5286dd24a54e85ba94c54a9445c95a36eba36895b54a52b52b290bf39d4a39d721148d39d5a2b45d2548d17e7799ea5948a52e4a2e5)
(k 8 19 0x13b85a372b14e77cf4a799b351a1a298a9eaa71719b250ef40d1733d25a4851ae9aa528b2a8e9d94a9299b491b4228daa4d759229d4f33d5d19345235cb192928b9ca899aab28eb2ec9d38ccf28d6519f0339c519574eca3648a24ec7d5f4d2819cf5d2fa83a9eaea1e34e2e92a2b4919e71a2a2acc9274d273cd4288f764b957245ce739444d1772b254b3915d216da3ea926694a29293a76db9a8cd2749aa95de14b49114d50b76bd749a86b35ca339eba22aaeb5c8f1ad43a4bbd724ed4f43c24d7e699ae73ae5cb292540d2b9196ba9a8fa206851748ba6a92b269221c696299a42cc908bd0993175291a3685da9452ae5ca2952ad9)))))
(br 64
(br 100
(br 132
(k 8 15 0x7b9de6bcac216c33750d1f12f4fee3192c3455544a5332edd725061394a31ca5dc08b31de679af8142cf49294f085b294e8f99725d48bea4b598ca9aa28d750c6b1f4679176b9ee77adca31ae6d94677a86a71b6679debbb086bcad3747c20c6b559761063e2c85f31ca353cf4998a79eac295c67029d252a2a3222e8db5ca733cef13aeb2ccc728d3b1198b94675b2ec2147b0adb2b31cef18e779d73d46702ad)
(br 108
(k 4 8 0x20651a9dae31d034d86ba3279adcfa2de269d)
(br 140
(k 8 18 0x35ceb30976b93147d3529d13f9ea2b1356414e729562a936308eb40d335199440d4e8b9741de89a4cbb45a6635e2e8509f156522acc27d315722ec9b33c77a3f331d6959ae5bc5c3ed3ca30cf4d90345daea74e85ca2c4ea3f3309b639594cd3aa756e042eccf3151740d722b72a4e93b53ca78d753ca44ed3a94d27024ec3e8825cb968a25262ae6ba2e4c52764a2754549733610b0c5d3353d254e95a72aba49)
(br 176
(k 7 13 0x2568da7477d948ba3735030ae49d8bcf49ed745cab2c51764b8faac879a7e67cf4c55cc94cd0ef4992b42996166931f4cb0fa56a869d3169e09f3e98a42ae6ba2d2cd0d749966629767999e42ae55992831d26b935d4f29)
(k 8 18 0x66a0e9320e9e8eb5964a495433bce5abae449a742c907495724ea146b9cacb18e729de25d5d2cdaf1f18a4e84f9de931ae6693f1f32d162e4fa0eb26cca42a2c95a0e7d316ba1ae9d1ee8d9cab9538a2a6aaca6e49b3477ae4cb3149d99e046045a20ab234a2e998c0a2ca3759654d44591b2ed4e3be672914e5a51fa78eb2acbb33e673d0eb2ee7b17081a2f3747c4b97675a2f2b0c3354ce2a28c9757459a2e77a14c71de8b9867a19e759ae8b29d333bc9f94e05720bb2a91630ca5653e89e9847962881903538b7a798140e2ed71338a8b72acad8bbad3a1f494a7a6299e5dae43ca7b59928610fa92ca47545d1511b9488b4ce2a4551b8be059b49)))))
(br 132
(br 92
(br 136
(k 6 10 0x9bd855d26e77a3f4d55495a7e47cae31d06af93f3bd852563accfc0abf5d94a5e4aceb99cf45d98e738e78fa66679c610b992c6666ae99a976d0ebccd7495a7761166478aa6be167b49)
(br 106
(k 4 9 0x24e0f735e928ccaee2c0d9461)
(br 184
(k 7 12 0x5993e6ccbc719de8d9ae899d73f0c26c852a1f2b3bccf39ec24aeab450e32dca59588ba17334bc718c726caabdce35b94b2b6c93338d3f46d0b47c7ba7e779c63acef35ccd5bcaecb49042daeb7296564bcaed1c739c677a7e56db63e39ca5a1ca44fd663092f5549494f3f42d8e1aeb72965619f6527e9325)
(br 148
(k 6 14 0x9ba3f5d35ce52ccae9566ba8e8fcad533bc958ab39dcac28c727d2b3aebb3d18e959df6d24ab6871b952b3be7b654cc35d8e4dd6635ce34ddca3968659ceb2cd5b2ad4335e5649ddf61)
(k 8 19 0x1654ec33cf74ecc73be4e35cb34ec831064faac6ca965649d2b16e3ace37399e5593e598d739d0f27e2ea9a578b18e779ae569565296723cd77392758cd74f8ef67e848fa4e95a0c34ceb8b95a77a5733c0cf44fd3b5953d35d8e5953b5990a2dc6ca7cbb2aceb35e5613f5d594b39af3d059a7db2b2a7a5d9566b9d72bc0c948fa2e779ae928a59586ba328dacc99a9e8da169b9af171c66b9361749f558e352cadb2256d92691722f470e724d8f3b27699a7c8fa328d89f95eb434e6642cd78f91756d532aceb35e374d9e91746c5b55d6b5b32b1b267c944ed5323d478d9ee928b33bcd795cf6c218e8b9dea1a172bb2d244f4d0a26d93de6e3654753cf727c4fc2c778f73bd6f65958d95964745)))))
(k 8 17 0x42ca721c7f3949f1494bd3f5c4a759b3c2564f936cb858cb2ac9b21e97a4eb34fc2161e97a7e9344ca36b8cb27deeb744467b9ce314e2cca74b8d7444e793b1cae8c757d4fc2851d8f5d92a668ba7aa690f4dd1b23e85aae9ba36c728e69a7b17216a39c72ba488bd2499cf6321ca1f53e8791eb72ac27ea2c2d53958d338d3eb30b333e166990f71aec5d9569fa4f431c68db9ec211799a5e95d2529b88b0b8ccf44ce788a942c9c632956389250cb2b50caea6673aa6b8a86c2a22595351725697d254acd))
(br 136
(br 92
(br 60
(k 7 17 0x2ba5dd1327eb7a374f3ac20ccf45d8c75ac733b89231167794f1f45ceb20733ac9172268b9aa7399f5db0cf429ccf53d339e853bcccf31cd34cd176c8ebb2d3408546c836cdc5599ed5445c45e9e89dc5556c95a1d666dc527cccd4959ae699d61d6a5a76a723f4f45d3319e699e75d9ed249aa7a6a8819de75a2e6bcf6b238cf3354cfa4c54678f319ee33bceb458b33bc9f31d273ad4e4ae6729)
(k 8 17 0x31c31ccf4cc634d15d2b875d74621168daeceb8b8eb34ccf9998135ccfa795731d034fc39e56918aaeb133354efc0cec45c6273d64c0d3c9f53cf4538fa938d72b4ab34cbb33cc70c733e9239cc72dce34cccfcca14622155d4cd19075c5ca7c59064ae673dc0d949a93e638c74d5d69389993f3d4d7024592719e4faec5596653b4cc718c541b15749a157b18a8c692a6b3433e9e53a66ae8798cf719de75a2c5999e779f4a74cf0329116718de538a74cc73ab3175d8a74bd33698638c5994fd1709bec4629dd24c0a7f295659ac512e739ae678aca4e8cc0cc70ce9fa7d4e4acb333d594fd1b44c9ac0cd39988724cab1ae9f11a598f6b288cbcd3eb716e49b1c81b3d1616e49acce733c39cd795a7e9f40cfa0bb4bd4a5593ed725c89a36cf226ac88725c939ab4c8db9e2ed9))
(k 7 19 0x11740e7a9fa6e166a79aa5e948c8a5297a7a9aa7eb0a9cb4b2238ec35d11b2148f27d3f6ba3281a5f179d90345c62a5ed7a79032a73bac881e45594a5199983ea2e99d352939d3593852d578ba9e99ac33d5647d89a9445d0331d4a39cc745e4e2dc7d89a7445d6e55838f22d4d3529565615298acd))
(br 140
(br 92
(br 60
(k 7 16 0x5c44aee2e741d1740d1338c39cb72949f6c893949ee3ce2a3cd1b3ad1340d25b89613ae2ed71b24acd72cdee8f8b359d1f7194ec70b3584ad5b81ee9e89b65030b394d854ad30d75b971528d379b144fb1a3cc9f44cd7b895acf19e28ee2d5)
(br 184
(k 7 15 0x143aea2c8d95dbba86a740c8194995c5caead681a469793f5253d8bbac5b9aa8da56779ce4f4c5758a598b2b4bde63bceb9188f9aa73cf6074f1de73a06598b3354c527dd73318a3ccef33ce335d039ec4c529ce8186145cc740cbb6b8c735cbb678bb176610c58b2527a4a525396d359)
(br 114
(k 7 15 0xb2b641f4ab4ec55c5cb2a9c5292655a2db3810abc0aca611b2596569fa479109348cf747cd38b8f7b5e84538e73ccd3a78759cf8138ebb2904fd3d6b4584fa0d07538ab24ce72de2f3d0d39ea52b4d6533)
(br 86
(k 5 9 0x19e639a6a7302a490a67d3d3319f2516e2dda6678cf639846999f17)
(br 48
(k 7 13 0x28cd539cab07a4dace8fa862dc9b629ab2b2ca979ce6a99e55a0c778a534e06638a72accf23c938bb5c3bd56739269799e479aabb1565b9aa498cf818a758d3353d4d77bcc58eca94a7a6a8e720765356c38d)
(br 66
(k 6 13 0x156739aa77cacbb0a53dcab6ca2ad70d928d6534cbb38e3e54ce7598d76394954ce74cd4f77869aacb739c52b5e2e3bd5953d4945dab81)
(br 30
(k 7 15 0xe71fccf4bc9da5e73976ef40cc727c38ceb40d3e73aa6c6a521c6949f7035d0a7c09ee698f339c9f6c99e3fd3c39cbb77a5681ccc52936499a6679aa3556e1a65bb66c31713b58cad8e3a3b1b3f6c8f39491740d492c75d13eb1cf427db25d99f6518f29c0c946789327d6e07d41e928be05aa23ea4ca54a8b)
(k 8 14 0x79d847395667a2e5daa628c94e36c2650651cc429793e28a9440c7f4bcc753a6625e2e4f974b0a3433d2e529465d8bb38d3e7d252a2a0692a2ea494f4951724ea7a2681a2f8d1f5b2cc87b8e76b87d26d9e6aaec679cec714e5299e6ab4c5d9666989f45d164db6453a8c53d254cd17a488da6669d24679c669d76524955d45e7a22f492535d4f58a4f44d6aea492a9e99aba58e2e6995dac9ab8dc0954174730c753a35b2519294950345d9914e559034fb64329de6aa8f1a19e73aa66aaecd314e6aa8f0231))))))))
(k 8 17 0x2ac5588bb5d3344c9b5b8a2a9ea491754c9f9ea4ad726d67811c64ad491c6c745d6e32cc7558e74cd2b54d3b45d2558c53a4a8bc9cd75d89491b54e77490e7959763dd3e54de7452a64fcf56613eb72ad1732d431ce3cd3ebb08b9edae7b9e6719ce4fa52b3b0a9429d175d98ea79662ccbbb093a89a5439c9f24e2152b1a2068ba0ea50f79593d81a2e40d1754d3ad727a31eba94acaa9c9f0289b1425697897d747da68c72dd1b4be7a94a945596e31cfa40e2e89a75af71))
(br 108
(br 184
(k 8 20 0x11f50d9120e73cf44ae2e838615292b41cfa43d2495d8447d1b45ca2cac95a0e738e741d3e67ca57209f24c8f5c94f29638516563cd0f20c7d1ce5243ce74b9294fae56665d3c2e543a78fa8aa6cb085998e4f6071f2530b0e33cce742e3f350a753e7aa1a0f230e72de7a83c5d73591175ad4f4fe562571753e7a25c5d22e8da966a45c9b53e5e47cfa8a8a71575d1565d966a59481728b43cb79ea6b1f42d29456b2d71175d9662cdae9512fa7a2e99ab218e6992f4f27ed794a2ac508b4bc87a9c31e52a69f48fd648188da7eb7a298e5298a3eab3176ba744a473a928b18a659668da1f33958c72532b8392b8a85298b2b8bb349ea6645d339aa2b13)
(br 164
(br 78
(k 6 11 0x19e4fb0a1ae81ea64a7d24a3ea9420e8b1672523681c5c8ba36a76b9293e94f33d3699e0483a661f4e72dcab95936aa84edaf1b4d439d3f31dae52caec345)
(br 74
(k 5 10 0x55b5c8d8c8cf53f8b8d358c7d23f33515071a6b1c5ca991a73c6f02a5)
(br 98
(k 6 12 0x81a7e8794b2550d3721e4fcd385ca45390b4dd03a7c6caca7ab1c5cacc545393645d56116638fe6b9ee8b9548b9ee194f91b45d591ae1ac879d99b251ae66ca54b81)
(k 8 19 0x2dd17584ab09bbb90e16e99accc7858c746a06a990312e539eeb373885acd03678b78b8b340c959af17558abc94399463fd8c8794e8b98e679c68399c53a2ef70fa839c62ecc741ce32aa2d3e2ac41e2a8da9c46e6e3cce795d3c95a06a1a2aa6d7453d5958d534ed6685976718b37988db9e064fd476795640ca7a7640ec66667e5d21687a067d4fc9473a8e7b966959a65b8d33dd2b558ab50d0b2ed2b3dd3f17b0ae45152ba7859a071f42d079984fa0e73c7d4e53cfa216559668b19e799667d29d339487361ccb4cc63a574f8d869aaea993f2b53d351a68dcf5638b84adae9da9f0b2066b9c679917599ec599768db9c4ad172aa76669ae9f9290750c53e172b29f1b1c68d9e62c6d79590b4ed1b59a7f2526a4ae8a9f9a69ec5ec2a5))))
(br 148
(k 8 17 0x2cc34ebab95152735cab1666597655a675311b4cd733510b5b89b1fca746dce5587d22d3e42cab54cb3166d753d3329e99d154b2b13e51ce34dd2b2baace15914f54a27ca553956e511e6390f27d6643d1546d0b6b925ac8b331c7393e4d8c752cad37a792b4fe0e19f4fa193741e4f611454f4c72c8c741ec222c69a36a71f44594e47a863ed857299a34598a75d95699a54558c741d4e16e83b5ca549ec230aaca6eb2add532cc59b0b613e86396ed716e6396667e064a99a741259da5ea549cd72aca76392735cab29d259f89d055ea6c2b927a4e95d2bba9b0a9656c524a1564dae4c5296565750f52cf746d33515669a8c526a9fc943dcbb38d0f31ce75c8615291a234fb2b27f0750ec2cd)
(k 8 17 0x1031724ec8d134cd271a67ba1eaba4e4ea6717226a380f722a52e6ba26e9d9ae67a7aa7ae6062ea7bac73b2c7371ee6598b3d8b8e0c0d174ec954d0b99ec542063d5c93a48d1744d07ce9333cc9533722aad14389766681dd3e6994e4d946336aa555ccd448dc19eb0aaaa264692a4eb22e512341ce753a262069fac73749c5957739e4e9faaf3d1729ea27358ba9e4d4cd41e2a44d4716355e6e9da7b53276b1a27172ae93a1e9e99e4f4cfccc0cd2b5249d4a2dcb34e953aacd64b61))))
(br 60
(k 7 13 0xd747cc553adcb8a9453b3ce727c2ccc73bd6e31571528c747c9742d9e738a74f96172d3c8393e959ca3cccf39c9f396c35d166519cb3316e8f9ce27c3f94ab36b895906b347ca735d8e22cf32958b25)
(br 48
(k 6 11 0xa510b6b9d64b9064dadc2dd6342e3e419c6ab10e4961642d6e4990b34d9e26dcec7057594b71ed2f539ce3cce726e9e2dd2f39d4399bbca2ae2b08e326d6e799ce55a66e5)
(k 8 17 0x4fb8cd71665193e4d9fccf062c50a32290e7389728cbb59885b3d8e4f8e724ca527c8fb4cc772a9c29467638c746cb33cd2e236931aca75181ce6b99e559543dc0ae2b4d75762ec9ba9e53b1cab729f46993e639c65d99e499461572b3bc7a26ca316677a4cad66863976a71d65da7c47ce395a7e77aac6b99a63a8c31c7a35d7651a946216685a4c5ad5d9eb22b6c7c8598e678f49aac2b8b36d24acef2ed4353d0b29c5b9e71f16ea1956937289190ea49e685a940c5ee4994eb71de72aac43d4f599decf42a2ca4a764291b57543b88c79f93d54d4329e75ac73f19b3527a4acc746cb331676b1a6a42d86d24eceb39c5b90b6793e73b1c35d6e559e67390b2b236b18e331ccf39c7f66cd70325256778b30e71fd9b2b3bcd3c09cb33))))))))
(br 100
(br 56
(br 108
(k 0 0 0x0)
(br 98
(k 5 14 0x594f330e562bee33949507124578cf4ba0661881a0e47abc62519e49c89f9491ea51643ec446d)
(br 82
(k 7 15 0x1092cc9f444424614f4cb27e231f18e8382cd37578d747d8e3125c41cdb4458e36d46590c73bcb36191f4fa233523e3bccb3ce22e549ca44fe325dcb99ca8a9a8af94a7a888af47d5744503978754f5113492940d3ecf10a186619aa123bcf3728cb2bd111a49f67d841663493f353ea7a27d358b8b332e121bc61256658cb8fc26e2f7067ca54572a6b0b)
(k 8 18 0x1844d4f42bceb328ba9a9ca63ca46b98e66895abd65395574edee818cd22d9f394541d68198e65335263359e4f62b110af2fcd746cc728cb37b99e818498d667a2d0b30c9b12667a3e22dee43acc43a8c4a5267b99e85b1d03b88116eb28cf394a6681a4ccf25281c562228c692c9613dd0b72a144acef36cc718e611265228a4fa57095a440d9e7bce44f9de2158e59ca6e222ca3334679ee8ace485a8a8f9466393f091893330c45a67293349f2e25c4ef948cf24e7b093683bcc75ca13292c9150f230292d847920972a2ca66a27266a3f1713e8fa2c9e8b99ccccc30499b49b31c823c9355cca50988ab49ca322acb31d6599e667abc8513e558ef2fd0733d5f7194885a0f6172929334b220e72a3e3cca66a26a4d4ef465d729888c27d))))
(br 136
(br 86
(k 7 14 0x45d331723493e3690a29e8b4bd3345c8b9a4eb1510a5ca3e21f99605391851f998f332cc34ccdb4bc9f3be529320677891a36cd1968dabe2e2729ab35272e51340e66cf1866da062da529727957946236db26e8cc0d9aa718699a3e584cf0d4c5dd689a773d0c0b6c9f4ee7b33465391d749348b8cf55558503062328f33508b3bdd667d25395ca741ad4eec26d555859e8ef32e5309)
(br 92
(k 8 17 0xcf314a709253849629a412b48c8f75a3679ca5334985792eef05d57bcd3353a063ccc73bd0367881b5c8194666bccc32aa9e91eeb8a9e4252c32edde14eef79a0675879a73790c33ce7a8aa3e99a726919e79a06999e66a0ef9a9a479946639e44fdd693a9b9940cb230d0333c99a2e45bae925c55584a749cada84a52aa91713aef266f335ccf555031891743c49b5cc70690e5295dbbc63b3d03ae8933cc519e6bb4cccf454cca2a9d0efaeca55540cb21d71533c9d18e4e94a69133454cf27463991e68fa6681a2a678cf4e9e44e89d454d339a4a146293a144a71e49d94aaa144cd4a47593a790e6922569d916bb274cd0f245d244ad3f1e6baa4ca4b20e48b1d66192b99a3e9d3029cca66a7d)
(br 78
(k 8 17 0x27abf26cc51868f27a8cccc9ea76a70a7a3f799aae24d49eaaa47e6a47dcb7927a9dac319349551acb8a76c512777a671f2085b94699c4c77a06c32c9154cd2975e0414f89a6e30d4f8fde4679866cd84790bb29cd25915e899868fa66419a826b915e6d2b0956521338994e5e69e9d9d62ecd929d3b2c9a67b952269da9e759868fa6653c8fa87273acb1cd4c8af29ada53b5865233c9f3be324ad3f6050f4d53b29ebca2f559c88fcd571083a9a69f431d3b0c78fcd72239571206639df355a4ebbc8eb316c28c9615e5374ce5231d0f4dd199c9351e66798e539667aa528687a761de2dcaf75d94cb31e568fa6e5e5659caaa1b6a99de75de5a910561a68eb36c9c8eb32ef2606c22c29c907326d9ec2447e9e4a5339d8779b7694cd0318631d494f40ccf529294cd3d455d749)
(k 8 19 0x6cb0a3097754cd947cc323f33bc8c7c893e267916a46794f7927c1870abcb666a6456f46d792f335ae89ba468d98ebb1356ba46d933c9fb086c8c2598c8d933d330832b0a731dcb194de722f269104790bb248423a862288a7194972087331cf35d184364d231ceb2ec923acf230cd429dae799de759667a23e679d699984779d7790d74294e3acf29c8bb30cf69225e61b5c619574bd43425275da46ef18e6b9275dbac29eee998e525c57956d93bcbb4cea629cbb61bce5223d2914d9bad219f4d5a63694965612d251a964b9769da7230d258aa5))))
(br 82
(k 7 14 0x61a1692b6c3d85da8b0f46d866792585b1ca193d61c5c92a2eef226679860a753d6330cee77a4b571074ad433bd8685cee5245d1b2aeb1a37292c73da48c745db33513b364cb23ea643d0944cd93d877ca4bb3658626ea7a56a1ca50785877b0c859de67d3e92e5)
(br 86
(k 7 15 0x1133ad17494c302dca74ed3e1642d867599a30ccf53e365155330d3d5b62e31d0333cf33364b4928a49d9e19b494e5234fd1749dee61c6461a923de7622c9d26d252e4c33bd2642997292369398e51a52baa728c842a2cef31ee2c2a7622d9709)
(k 8 16 0x3355d12f494d4e540cc528c1dc9340dca7d07bc248bae6721ef398c9811ee6b9b73b32e5216548e1222e89c270b3930b191260fa84cef0b2936a8a4a54524a8b91753e72aaa7aa2a4c8bb2c9ca7a94a326db88c28c345d73395354542e064dc2ad973d4e424d3b4fd17a298719143848931dd724dd193eca4aaa9a61a1703728f745d2530c53d5342cc39d94f1dec360527299a851e5662d3c55e1662a7a839dec31aea2a767598719186ada7a4e52b40d723dd3da2c5c729de3bf4ac0ca44e62e6397581c96929d09a31d17246ef40d722323de2f4549467a168d86bc5e7a948c740e4ab9a4845a3651aecd73dccf40eba4e5191f5491195250746d7646d0f94a162ad0b7ba06b9728da85)))))
(br 60
(br 136
(br 92
(br 106
(k 6 14 0x5251f166899862cd13758c377a0611595a3289b5c9998671459a693028c9746e535d554fa998b3849861466992e61c3d16e312e4d93e77b3c24c45b8d466999e59)
(br 154
(k 8 18 0x8fa2621f3b30f4f2be7b89665435f57553422cc341822d865bd3e1e3bd034cde645cc33ccef47d271de79c4d3e75de4959e623ec34cc75a062ec5ec64cd1f0fac2aeb2b18667c569e695853bd7d5d4c79dd2450c9f6ca525767a30c9f8a90f27d9f610d9ae946a5a0645cf347c8fcae9e2dccf30cf327e263333d38c99ca5d666dc46667a33e2a9493aad1b2a4a96b1a4e1f6bb550cf4ece350d334ad3a4ae5253c77de62b39)
(br 164
(k 8 15 0x15b1f3ac2bcd32568db1c9f5384994e4fb1caf3ccd38f8958acb0d098fb1d3316e97b4dc640c81b1c97b4cd767cf43cc9f9e8d39998e3ce3e4dd2f40dc63cc9740c9f31d9f651de5198e256c73cd8631c6199eef2cda6186b331ce78d8a79872b4bdd699ca42ccef499c643c9f3cceb3bce35b828a8ceb2cce361861acc9f3bd9f1516e3ac94a5e8fbbc77c0c71a3e97a7d86207592074f26d1b67895a3ec345c4fa9d8e3bc9f33c75b1e129d)
(br 174
(k 8 19 0x1654cc43d4e29c8f47d296389b22ca37785392e8fb1dc6c312728caf44d1b23dae799c6639deb70439363da563eaccacc0db26689323d8ee714e4b89740d13578ef4db3c2a8a33e9446794e21f2b38d0328e97a66919c681c65b222acf31ca7328f344d0366a7c2bdae898b33bc975b936719867399a40db20aacac9b79a0671b64cd4f8c335ca7638799cf3d38c61a672945453a26d916671a2a9f2ca343bc8f6798e739864d93e4b9a44ad1722e67c0cd711f458d754d6677b4c6b9dea323e4ad1f4bcb253d034e5ae8db1e7aa686c98f3d8c8d734ccf0d769bbc4d8d74ad1b2cb1e52a5)
(br 44
(k 8 18 0x12b4dc45cb1c0ef229f3f2da75a5694d2c45d8cb1ccca5a3687ac699e36e33d099e558d9e9234a70b592ca13529c29339588bde453c9dde9c54ad174cf0a44d594cf1a5656353f9adadc67b3927a679b2b8d55750c2b1b719e93a27b716cd34296b195bc6dc67a22eadde491a2e95dc6725c579a6aebad12b38d8667c544e9de8aa564ad1b3acabab2ad8a527506c31797591faca9c898e775cce7a2673d33ccd36467a769b99)
(k 8 22 0x619ce4596e4fcf469ccc639a7291e6618b72cda666c5422ca763a666999a81b8c39d6635d4763a2e35ce34f919818c31f6aad911334e2e44d8e4f5395860677b3c5d5474e899a7ea58d752ce7b0cac95a3ec7075e167ea3adaa5a5eef9489f99b2323eb6cad33a688ca9ecf38c8baa7331092693aa79af2b14f58e57299c8759ae6790f3ad1b2b52b44d1f23cd7638eb35d3e4ac936860677b0c6194a5b903214a567a2c91a72b79ae75a568da3f1712340d1b758a5adf234bd1f46e9eb692347eb2a70e75bd1b8baa6799c6958c32cce333caf81cce7a4ac53c319fa363adbd0c6973daadc426a2a19f391d7795b67a19f3d3669ab091538eb25b5794cc5b4eb8b94e3ad639992f3d0faad916719d65391343e664cca71f4d795ce4206679e6719cf3335d1f9eadaced66e399))))))
(k 7 14 0x57cf4e518e4fa2e4f60672a275929aaaa267d1ce95a2671c2457cd42ccc38c89d6863e9ba6615f37bc95d5349529c1651935ebb8911335cb37113e819e66bde444cb3424b795a469bd867a26e20ac33dac833d27b0a335d119aead2b6964952c299919aeab26bb94b0a32c7949694ddc1276a7a2693d8431e9e93de66aa50f3578c744d6e23299af2b0a6f4d2c28ca869bca429ef2b0cd54acd))
(br 56
(br 108
(k 7 17 0xc32e84508a51dc53516759498931bd365789b4d45d679093947f4d571049a8e3d3948a4a55553519176e2ac9f53e15d5b54594a9a57aaaac9f4cd26ca21dc5c50f619ce256c3719e681a2a9f26cb889faccd45946ae4a2aaa9eab29a95e4d46d424593951a9d254b89094a93ac5)
(br 132
(k 6 13 0x1cf290d527cd794d748f9c66293a44c4fa9a56c7d554649d6784fca5196a818ca4c52748ca4a85528528f6b346c92a329cb1d173bdcf710a5949394648ca948cb9ee2e5)
(k 8 19 0x454cf0a35d1ae4f89d38cc561881aaf2f48d9e13e4f62f2b1aeacc95ce24a8b8f64da569eb1c9ea7c7bacc38d8e4f9ae67c0c4e9d65198ee752dc43bd274edaa7398e6793e618c730e4a43d1f30c1edce9199e6194ab324a61a7c4ac9b52e9e75a168d93d594e72471f6184f95b1f41d9e2e8c520e4dd5d1f52b1cab95e91a3eefb884dacaabb0ccf0ef57936d518ea515e5198663a7c1663fabcd36a99e639466194a35cc34ed3f61aeca430dc65c5235659e8a8ad15a4f8fec32bccf12659895b0ccf8f9ce57dc653351c63bd1741cf739cd7b881948ac31748fa7aa508a850ef61d84e74ce52e52528a859a4c9f28cad166518d747cf733d3e45276e24a50308a30d1a31d034f53f71ae94a30d1705d6193d528f773dc5cb19)))
(k 8 17 0x63a2e2e27d1dc6226f494f435d6e61a872972a6a146c34aa9445e92292a523d2a43b146184a6e2146baa4b0c1890f20c8f22adc9bb3c34ab58e1d6b724ce333cf31a4512b5165746196f572ba56cec4a5867999f4939dde2dcc342c316ae6c9ce4a692c70ee6293b173bd4a33d150ad4ad496392777ca4a4aaa79b666a39c45672a4a6a85b0c48c8b9c9b2cf8183ba9c9b1f5711372912750e128c9ee9cae21ac7d50c498f69cb5e52a504d9067b1748f619e635d715b91438c833cc94a1671b0cd340d3a39d4a5172881a8daab9)))
(br 56
(br 92
(br 114
(k 7 13 0x8b5850b13949b9c2b63e4da8643cef3ace79e9231b11853a56cf63210a568a329b088ba462749b25dc7714a6722eb0c4988cdc5861391276161a74a22ec24848b0a8e7d196526c9391fd6147d0b4a509364a213b3942d29348ba9f04fa169318685a16524cc89a66719ae7bce42d6c31f63e99ca45154d8f9ce8cc26e2a5)
(br 154
(k 7 13 0x23461892dc48b679254ae669d0d74e9166129e8bc542e8a218e9333cc097451b88cf528ad454679878129495a4ea1a0e739df3911f4f7029cdc53a08fdc50b5295ac7274ab22cc329156528926a463916555292959e1a58646e04b8aaabcce53a66c44bca4a18ec33ccaf2c288a7cd213a9f11f619565799e8b097618cf45b1c4f88b46d5657c5d1ad9)
(br 44
(k 8 19 0x9f4aca518eb28a54ed1425d4a6a8ad3545d1e91a28cd518e7ba950a494ef1693491b65212c0d14c0cf53a23675a5683b1c56914d530ca49293d55d5d496d35940c0ada569ebbcc749b0c8d4e94620e958c59eb1d4a157958f6934f96615a4952b3148d4e8c29322e95a16ca246cf24a91b15334ace38192545d070c745cf7a797e6b9d6b199b2b73ce491a0e4693e14691b0ce79587d33c6199e99a748d11a9e93a9f94945554e733d4d84b646a99e35cbf454cf38d133ad594fa52468e731c8733c7f3348d5694a4cc235b26294a4e99b2b1df295644ce267797d0fa6391a52e16573955408a851549d314a59c89d2349f6ccf6e211a931fcd51b2898d946a7c22a8c6798e4f50a24a96bb11)
(br 174
(k 8 18 0xc33644f1ee579d69f2128ca2a0f6526c98e4a58619f2529e315c6838e341eca4cd9195ce51915e2bcc733c7b291194253ed9b896527c22ca334db271b0ccf8891488827cbf30ccf23c7f2cec32944462248c2d5038ccfb88d219e456ca2d11558ab4452e08aab4d9460e322a6c9728d860d733d0319d568b19eb3222acb1c26d0925677acc8ac31de9b9ee45966f349929424d9584c71c6c333c67c44691c83cd6729223096aa144250a669290e50345c2bd3e316c92919f392ca94c245595e5650913d3e1033cd3e8b13eaf18b649ca06aca32212ab3cdb2cdb889f092c31262acf338c8f40d0f6c87195ed93ad3e3188a344e4855c652166479af8188872444975c4858489240c832cc4f9de81a8c51c4462a5)
(br 82
(k 6 9 0x40c6b9eeb30c5958f6c70f7958f675a7c778339ae9304b35d871f6389347d3f2911735c7d9cc443090b09)
(br 78
(k 6 8 0x8b0d74598ec308e3284f45ceb37a7c4f9aea684b3cc9f8c89f3bcc718663a2e5213ec319e8b9c979556228d)
(br 136
(k 7 17 0x1566a9668b1b29f28c2ccd3499aa6187b22c79a128ba3e999ce8199e40dc6af3ad3e1c687a3e9997e9f39c819ce77b0d464513931cd21c946126439a651936d9136cf3548a8504595e4da7db27193935ce342422caf4253e5593642b6471b36e28d0e33346390a66b3c8aad)
(k 8 17 0x8d11f5ae7e41d5544e662167b710d922c7a46a2a3088508ad9247650fa6106131d47b293f250f34293e27cc71fccf56cf49e8fb59b8c6439cd931ccf30cfa4682bd9e6b9144f86c9d69f2acd230a839ce39e561ce55a683d586cac52568c9344652b4fb648a7d27a16677aad0335cd939cc71b271b0c89a9e9790392a46cf22a142ace731dee0455667b256799a116ab083a2caf18a7db28db8ce42fd26618c35594f30c6c95e75dc53e114cf0454fb0d8e4e412e456cdc56631caf1546177834cab494c333c8ab319e5598675bbc6784561b1d0a3bcc71714f8c35ac9b63b651a18e42a726bdc4187714598e6156ca42b6528ca9a0ef46556335ce6ca5645354b289b296aaa9a8ca7c976ca34469aa465398b8d730cb2a32aab565633d5577a143bc6195e8b31c8a4fab6e309))))))))
(k 8 18 0x24a9499695a1683b0cac9a71149c65a4e85a570915941d861d4fa92a12a304f6199e49823e7293a0ec333d8e3948d368ee30c771ecd733c83a2e3ea12cb4fabc5554d425caac89ca3eaaa9a7d51513444a2a22a6a330927b59b8a6a4e5114a5095655549430c9facae288cd4eab31ae30cb31ae59dc48b4466a36a12ab0af26d86679e642461b1d56818565ae8188f40d4322ee2ab8bb344d49ca5371aca32888fa848c335c4447523c73619364999eaf22c7b0752bd8645875848af425aeab34a54b8a9a9289c8b2aca13713489e94d4e53d22c449985f587612c33d574ab22ca461a2e35e23590af34cc73eab26b9464e956392528bab2a6a22750c35788b9c681c45566922e0d23a92f2921e91ce55945d862ad176bdc44f623131c68d90f49d869ec252ac5))
(br 92
(br 136
(br 66
(br 164
(k 7 19 0x45e3e97a6f3d1e73315661b8cb725ecf23e97de434af29bc5430d6677ca42b4a3535865bb1c1a67aa51635954d6196e52a749e8b6d757b55d3f4545ba2e52d8c9d958819e6d79b95d4fc9d97859bae66ace6453d2e455364791a5293a2942ca77324922a2ed157593745cf333d33b193a3cd2b4569e9dce469979879d627661acdc60ca2eaacb712b2ca94cf778cf2953b09)
(br 44
(k 8 16 0x22e566e48b5662e999df3d27e6058d58c8ba66119e93d94b644a53345cd95346194e8ba9e33c8f99cf48a3e9635f54d334d756c99c4d4fbcce4a694b0908b9df3dc0a135518e1c88b6c8469e6b324c679e671a2c691a693976ef2728dc0c4e586c7538cf21c38c42b7212391a52e2dc9321d466e52f62445de4639df812f30917744d5953d3358d099eb8240d1731d27bcce4bca134d30284a72bca672952d744dd15bc94a1d71728c4e9465989d41b0c1663175a9c22cb375ac7330e7294872dccf599df099e879a66739d67199eb31d71727aef1636191653abac7a683acb78b9ce9b9ae22cf38fcf49edb6b399)
(k 8 18 0x13320cf4999135b4d743c61a67630d5a5d3c9fac699e667a4fd57b085348d31d3b1923e40cb399cf6b2aa93d56533948c458d4f21e3121e699eab21d6a79df3d56652565291a6678113d1169d18a5253d194acd7638294c3598af33d1658d8e58d59286b3ccd4f22cf430ccf9e96e53c8a52a741153b7d08a99d949ea1ea7a672920ce458e7a2673daca9a12e51cf422aa8d245b649f9de596529cc2419e46b6509554ef3545394684884a68af35d552ef020c7539c65dcf5652cf299ca12089976b34ccce459a684a4c45a6db24116e33cef455365791e49228598829329c2bcb777849458c634caf39cbb598c381a344991e94916d50c377966a3189390c54d0c6189247d5293d365150bb3ae7a8a9b267a528b13652a7a29ebe4b9294555eef186738d733d2926d1347c8f52b1cd35d)))
(br 78
(br 132
(k 5 9 0x7599e5129a536737108b6198e4f91b67d24a50824e555b8847966928d29a75a5295ac2aaa927d)
(br 164
(k 6 12 0x1591868bcec87a5e75a36a3a574f17641aaa9593e27d0f2ed55479465b9651863d9a53b56ec499a2e8192b4fd334bdd647d37ace649591eb396e8b99e99899a6e9aafb0338d2ba791751d332967739)
(br 154
(k 7 11 0x4922e45944391615c73240d3347d9d5c7024530e666e266571366c218781aa853a9ec71d689a7ef28d1a627d1f23d861ec61a3d992b46239cf324e9f6c8e74ccf334cc3249a444d2b58537baa9aaa9374ad610224cc924511640d13679a6510ef619a669c08a9c4d434dd2b587327d1865793659a763bce356cf31765fa9ecf899134ee865365638ccf45eab39)
(k 8 17 0x2f2ad8e3a191b655f52b2668b94eca845656b2266ebbccf5752724fccf9988b98e459eaf34d21e6ca9e4fe323bcc7bc840cc720ec6c34cd1729c23462eb12e11b818e33bcf339e9631d8933c0d3e7a43d1955cd953ec217d2de669fa8f19051c0e669fcf41668f8c67ad9ac93f031d8b033daa8959d6ef31cbb2b263b6581949171068ba672b50c4bd3f61a8e2dccf8ba67132668796f1662ea6a574f39a99a9e1a77a4a71ad2afa4a73b5927ebca3222e9fc4d2bb29f67371))))
(br 86
(k 2 3 0x411a4cd)
(br 82
(k 8 17 0x116d90d734cb731c8f6c8c45d98ea492e0c497605390c7aeb33099e88198e43a2c976c9642ee7a639041165920c9b5d9c604315d1659565b2490c51880c732666133d213494e427a8b188f4b2314a21463131c9718f819a8e333cc52493d08b28c635d25c5191a4592e28c972c68b4de725946453a4e2ca665192e1cd1618f134ae73356c8eb4249f3bd352cc0c566d925d49949943b9367193e30ce326d8e7583b8be931354e4ba2c8ce8d26c835d88cb1cef20da627a33cc727db21658a6718a35cc727db27b18e7786275a3d1618e5d9a694abbb121e69a7739a485923cd31552e1fc8325c8f0ee4193647a2c7a2eceb38c45a8647a7222ebad931492692329c92e12b4657749248189c71316328c4fa66c2b435d6a4632b4dc34e564adc69bd35196c879cad3f25ceb3bd4994a6a7d)
(br 70
(k 8 20 0x1de99abc779fc9b9ce29c18aac9b77aec97062229c7031865b82acce359aa618c4d228a2c47cbf5d95e116bb28a7c14e316196ec71de5b9166393e1043922c24176739265b9e69392ea7a46ef4dc8b40cc753845aea84aec832528ab1d3e591e618e3133284d2463ce459b295d4d54994810a869ccd5591b131c629cd24598ab34212acd24975d84508b5593e6388abb9e85588a63aec721164f966bb34cc72689f4f66a31c7793647c8b4dd3e599aabb8a86399a459069f2dcb22ac4796e6b95f5d15620aaa9ccd4593f9241aeab5792e81840c62ab2dd1614ec32dd8e43d3f14f25c7f9594e84b9cc745cd70a7338bb0326e5389b338d747d435e4ba47cd7248a3351768f4f8819ae9f3cc8b22e6391669a129744cb2d9)
(br 154
(k 5 10 0x1242dccf272cd2889f1fc925584f924d315115188923919a9ca9329)
(br 108
(k 6 14 0x2bcb745c7f59a4d0321c5b90e61a2c59a06a325c1881fdce6ba132b10f9599e8ccfd1740d3728867116512c833abc971fcd20924513fa6a064fd3b9c964ba9f)
(k 8 17 0x9f22c31672b740c9ca126796e551462dcbf2a9036684417667a7d5d9ca524989ca8cbb0b34545a311e90ed50e31fd294fa064397449873a6e9321d0912671a2c73c0d4602acad33b1a7e84a8c5d9fc6ba92739e6679763d9d6af0f333d3f35ceb526521c6318aa2d3e34cc5598426564ce7e3fa7c8b33ca6c5d03669441d7494a4a33bcab8482cd26af29c47966ab1fc671194bd294dd092ed2681966a320c6239023cbf458c5564f92e07f4fcac2ac931fdae699d673c5d03669a42cca486b97e75d24d271a2d562288b2eceb0fe4598639cbf5d9d749574a493426f495da7e66c553e43915314b72cc598441c8cf8a8e733cb7629152e09f2dd2e43916451fc1fd3e439a65d23cb249))))))))
(br 114
(k 7 12 0x16e971567d072934d48f0ab3eca4b8a1647a529b2864254fa484e9f4a3d26329aae23cd131138ca7b719c95321e7b30c4d4fa42a6e9ea870b94a948495d8c91e2cb719c885a1ec3948a1a329c91e9a92742d0f94b0cf311e9cadd3a45021f294e58679a4c5bb9d034e8858c3949f54a51)
(k 8 16 0x8ba9f2b495030d2b8b1a8ad7492a565e64631d2bbe8c333cd5d08929039196353e564513f58cf722974d5b8ce42329c9c66aa4b7133d165c5df0913d176a7a575d778e74ad5d2dd8f291ae35936a191e9ca5218649c5d0322a67bbd29228c333cd34914d8ca2aaa8e71ce30c43a19c93b39ccf9494539c95a4a4ad0958cf373ce45b99e619cea1c64639de5bca6e21714997118d8739818931379ca52cf23240d0f45e723be52c312b495194e4e322ade929d1866a8d255824d16ab27273a762e19e73a1693117a4b0cd5272ab818cf292c32dd8e7d03e98a73cae7239e4aa689cc5d4dae9394946ba8662cac8ba769212b35ee2c7949dea51dea3903718a99ce9d67827586559a4ad8a8a52dcf32ac5296e6795a73b1c24ec339ccf2dca54ebbe521713ce7294995b335)))
(br 48
(k 8 17 0xab4a5352ba22a8a3ce923ccdaaa94981a6b61095a76e5559c644d4f4ad8e9b99126e9cde49fc669a18e59395379497910431d4e479667a24ea7de66a14e5c4fa8b23c4a4e7534fa47b1c929ce4f53739e368587d18e2ae16d795a8622c8f1dc95dc62f4914f639361c6c71dcf349d4e47a8629c8f42e2f3514e35cee5250b4a48d358cba18cb44cc347861a16a4a77a1625714445b976276afa7f0b50d193cccf49d87293eb96c2a515639cd74257638c8cd34998ff3d4d52961838d07236d72e99644d0b41d1e51b0c6791eab10b44d0748cd338cf33f91734d3544d9e44d274261ebbb0a5453443cf4b22e25c5254f62f4921ec20c352ce4618ea465271d54d4e53f5594d30a9ea5f3952c4430ec28cc24b694a1872b4f51b84d252ac5)
(br 40
(k 7 13 0x948c7189ca9aa9438d3e33319645790c3478d75983132cf4479c69bce495a7e72ca424d665dcd4a6a52c7529645793652a6a272aab2a9daeaa69f46913b49d79a6a6a949959ea95092ca74424b227a595654ac5)
(br 98
(k 7 12 0x55509113426e22c9a435c5d38d867393e3aa1238cab44d0931c79cfd1740c739e69d34a5435ef2b088baed4b49d3918f030628fa32734a829275794244dce33e8e3bcd3463a7e9b93b392d29ba7ab6ca4b2a5)
(br 102
(k 6 13 0x22c8319463794a5611619a90519116479064a5353a8ca59226ae9790fe299a86bde5193689ab8cf30c3a6c0cb28d2ba40cb2109a6a52595654a8510325cb27d)
(k 8 15 0x30d132284f50ac344cb7ca954082c322a267d27a89a570904f98e4667640d393ceb2c349d0953a2612a65b0cf333c9f57863a3ec345c8b24ea74ed09559a4395171dca721f031c69f25586254a722c9f14e7993ed725ee3116e7578af6986993a8da6f17395036784265646e069512b1f4e39ca32e511348d393cd0355d7529127bc91349c9fb0cd57626e8caf2899ac9ba2e4660689b5c105194a8ee3f94e42c7c18a3d8e2de5ba3c95881aecb79e8d744d3b49e6b1b1094ee9a9a9134ed099ea748fa7a91a5e8d89f43d39b1a7684a26e3084aec9fade9a9a9799ccdc2ccbb7990f698bb6b9c72926e0aeb32969fabaa723c14f8bae93a411aea5a7691d7e7a62c9d2f2314dc4157e7235d194de52bab1cb2a5)))))))))))))))))))))

set_option maxHeartbeats 4000000 in
theorem result : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1.H1 := by
  intro c hr hb h110 h127 h112 h125 hneg h
  obtain ⟨F, hF, hc⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · have closed : ClosedState 0 238 (0x10040c003000000000000000000000000, 0xe7210000000000000000000000000000) := part1
    refine use ([(110, true), (127, false), (112, false), (125, false), (126, false)] ++ [(111, true), (120, false), (117, false), (121, false), (122, false), (128, true), (118, true), (96, true), (97, true)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · have h111 : c 111 = true := hc (111, true) (by decide)
      rw [h111] at hneg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [h110, h127, h112, h125, hneg]
    · exact hc q hq
  · have closed : ClosedState 0 238 (0x440004000000000000000000000000000, 0xb1118000000000000000000000000000) := (br 104 part2L part2R)
    refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, false), (130, true)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · have h111 : c 111 = false := hc (111, false) (by decide)
      rw [h111] at hneg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [h110, h127, h112, h125, hneg]
    · exact hc q hq

end OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1.H1 := OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1.result
