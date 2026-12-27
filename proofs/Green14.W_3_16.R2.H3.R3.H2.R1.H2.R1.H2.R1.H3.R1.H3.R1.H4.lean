import OMAReductions.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_16.R2.H3.R3.H2.R1.H2.R1.H2.R1.H3.R1.H3.R1.H1.lean
-- Credit: @wholien, @jmillertasirio, @bigdegenenergy, Michael Siebert

/-
Branching certificate for `Green14.W_3_16.R2.H3.R3.H2.R1.H2.R1.H2.R1.H3.R1.H3.R1.H4`: first agreement at index two (`c 110 = true`, `c 127 = false`, `c 112 = false`, `c 125 = false`, `c 126 = !(c 111)`), extending one of 5 partial colouring(s).

The 238-cell lane-parallel compacting checker (`step`, `advance`, `pool`, `compact`, `trail`, `rejectFast`) and its soundness proof are adapted from the merged `Green14.W_3_16` certificate in the Source link above (based on Michael Siebert's lane-parallel propagation and @wholien's compacting 7-level trail).
-/

namespace OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4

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
private theorem part1L : ClosedState 0 238 (0x4010200c000000000000000000000000000, 0xe1210000000000000000000000000000) :=
  (br 134
(k 8 21 0x139618e298a84d704eda4912aca134912a49491e66a81594282539663494162ce47921549489124a8a0ce48550aca90a34544a74f9020a09b4775448b578af4f9464c4d753a458a13eaf2cc4e626b52ac89a2ec3508b52347727d12d5055cb5516e73511a98df6724c54530d2147d33a4912aaa5ac126a5b8af28d33166519565799e5b97f3515e4e92341988bf28ca0a5a73cbd8617e5796a48cd55d262a89225ad0626aa93347d5123e81aaea4cd565a28b32acbf2dc5a96e5fc4c67a8a5f96e8b93aaf116a895e5b93ac3aca643c9825593a4c5590ab5dcbc5bafc9991b2123e95a5ea36189aa8a90adc4d9424eaec968c6c18985f8e25ba8c97a9cab6b8a0a92aaa8a8d2249d28a9908b4c547a2a5ac14855ec905d44a929881c52a4e982ab224af18ca3071525754a9824eadd923ea72cd)
(br 144
(br 100
(k 7 16 0xa3254c129cb72ec45aac516568f9aa3557e718b1478c125556c31c6ada2e4ec9340e864fd51304a4a0745354e3988e3aa8589c65b9b24295a815095622ce747a6ca2a7e9ea862848f4d943284b726d519d8ad284a32ec9b9ac4c11e9eac4a129daa35485a296e55b5c2c549ce881544970ea82a2c552555a468e32ad82cd105568ad2145393689a3445a85aa47956af)
(br 154
(k 7 14 0x11d1a5391f48da289f235aa5988d7188d55b04608a195e8fd64f244d2f8c8b733db2ad11d244e33ca323691d515b24a8ac9e589464d940ad46a8b9d4c304c32bee65696ad52868ba765da0ae3ac91a155312d5b244d6d38d7d9ca7aa1)
(br 106
(k 8 19 0xbb30cd3234852844ace39385995661cae865f8a1698850d74da8669ac41547d459021fc7d2bd66a11664b95ead34d65511225691ab0aa28e96135d2709b959aeada3eb3a4e69cec95cfc8fccc40d2f4ed734d8832ccc3958b5719b5568b52b6c343ac8a89a68eced334fef29e9e451c2ccb5286a69d8b329e8f2740d17b99170a7a3a76a9c9caca3a98caebe284d7214b52351db4a0b4909b27b435897d4f5455a850d33ac9625aa269b508a1698a129d1b3907d5149344d6a2a8b4a729ececd715e6b96b4544d624687d0b547d279da66a4a8f5924e8f9af4544d8319)
(k 8 17 0x13d5a5195149fa921a6ad4e5752ea9c9a77d2b6b3e1d4923e7ad544da2653dccbfa991f2fd2b257395848fc64812b68a286c335ccd2ecbf478af13656b34d32ecc12fd1955d643495e4485fa046908d409e45f91e895682b5027910242a256a2625f945b095b591675cd69568b5cac93b0aab49589532b29da9234b8c4f966ab6093f4f49b2bca99c62cd56c111acd2b2ab945afab5b31d0b7516620d9ac942588d9a9d0d314fc8fa866bd1e4e163450b1a2aa71f9da7251d314e53b5165e204b79992f22ccf3ddc705))))
(br 154
(br 100
(k 7 13 0x4f56728cf744c2668a3aabcab09d24ee323d311825dd14ab6186199e6cab4bb2dca3898a19cd452869d38cab4d8ab6ba544bd1f2fcab619ee4ed312ac55ccd4325ea1d155e355456bc0c5592aa2959515864ad67939ee51573579af17)
(br 107
(k 6 13 0xb515e5a94e45cbf2d4a748b543547548a748f1664a96e6917e5b9194456a8105abdc8744ca36a96ebea845b9132d58259a7a50b64146c32dcaf5097eab)
(br 137
(k 7 14 0xd53044aad45b91628d3b6192b2858a2bca14b5825f922991aa691824b56b89276959731826197ed51ef6f584e3bd83c9329f254b0a056a2565fa644cb068b5916a25cc32dce74f8c32ecb74584ca74d559ce46aa56182b7a5b5f9d8c52d4a2b04d5a792d38e5f190c131481102b52ed2a16a8130566d9)
(br 140
(k 6 10 0xab23cd52063548f27cb7a791fac92f71b0c55e3ea1abe99a8e17e9925699b05053655f450815bd3a4149f5649993f67a288fa675959d3d6a8c34cdc73b)
(br 156
(k 6 12 0x47c82d0c62a868fd6438d3e45a0647d4361d3c9797e82847ab659a44469a495364b591e97a650557d146456dafa3eb988f38ece40d7e17e51976d52bf4554ce37ba0b3b)
(br 108
(k 7 15 0x9b33cad1369396e959863141764db0ca74ecaaa12d50249d1f5311a4d89b22c4dacd825daac4ad4f6196753d2b93d849589528cb32052bb3881ac89b4ae5e3048182d1461ace56982978bb18655a9e959391630e2e0a1ac92a97b0d2d28e56e3)
(br 60
(k 7 14 0xa7a7aa1c74b0aa29ec9c619334fd1747d5350e3a4cce39d85dad6bd91671d3d1f5453b93de450e3aa78f757d3d59e4e4f4e328e7699a0b490994e99e608a1c753b23ec3256a791eb3a3f274cdaa286b3d7ca1dcec211f53ce7618d53064e9ddcea6292adb0d3b4bc93474af0b393a86ada2e9ddcdc6584e382d645ed9f2e759304acacb57a9897b0cbf15a45b05c731)
(k 8 16 0x3549d414910ea6aa846ab128ea046091e3695a49c8f5a97ead85f9845f942b520688a5a499423fb05362ccab1b4fa4e8a19433d24eaba9f2f5150513abf23c569425a9824ed644ea8d8617f8128aaba666117e5ba744391eb508b2cc9fa29c655b055e13a57946c314ec511682966c12765991d8ba56bf48a6450ab2b38c15855959c923dd674acbf276b1a4ea7acf3daf9462bd3b51453ce3acaeab38a19ec9ca2a86a7c0c38d6b17b9a6647d4f1424c923272b2a3a4f33a0899284c196857c7e0b492b213ac3354c54c94927559508af5144f92759264ac932c3176d5489734cca9a66a29c75962457dee2cd679ea67494b459c158269))))))))
(br 139
(br 156
(k 6 12 0x16155d4550d534acb717e8f953958b77195f6bc445596e6293aa99c626d6f2fc77585532cb455882ad2a2c93ac32bc911b533592b26ba8b41149989ae61962a3a82d5)
(br 100
(k 7 19 0x6ccc54595a3eb7314ab23f4313d55c1d49d2ace74a902bf22ca4d0ce3988a1cc65e29331958a4cc68a9b08f5892a5697e50c9b5589b50c8b4ad1f5bb341024aa7ee323d565b9763b895293434d89ea92a2adcab95c9c25e9b24d6212a45c6c9d5b89d22d56d708f26d1626ceeaf)
(br 106
(k 5 9 0x28a8906d37a8e1f49140a64791323cde463cbf59cf75d50247d33b593347e8f49)
(br 136
(k 7 12 0x132a4953a3a7eab9b271cc434eb2469ae7a99a26c4cafce3988cd5a4e35b69333236b0986b397655455a66acd25ae14936556cd71c9c5cd69a3975334bf57d59a4cac6ba925f55f95aaa2ae9fd64d9989a73d)
(br 88
(k 7 14 0xd350d27315450b76199a5d91f4ada6629595971226cd7609a4336d22ecc54888b46ccd34cbf2b28eacb610b7c6aaea396b892485d34c4947545234b251c932dc8d60d2423eb22fe8e46c8b4985523e95b34b52ecbf408d747cbf5ba24ac96e5fabe5656140893abf535849347893a67498d9592353a790b32fc8f3149dac8c3314d32fcaf49e8e4992b2fd1f504b32756e99)
(k 8 15 0x1672fe92524f250d12ad14940ad45593e619765797e911494f56a24cbb2dd5ad902ddea49b8c599225697eabac9436c9431a692c104fa04c1a49b2c51275993e4396e579594d855a56a2a662ae4f590c1274afac91b2756f3d24e275452be868fcbd864ad1f698d31868eadd7e274276a73149c5996e5fc758a9931248902bcad26c8934f6928d15a5a922628c56c8d319a691362ee868f96e69a4e8915a5a943493146296ed940850a2549314d946943234a195f2f47c4696e57936bf34c6193648b153341))))))
(br 149
(br 100
(k 7 13 0x13b23651d434be8aaf2b2988ee9da8ac328a55b34558a12ac55a8d864f45b1fcd951462942a34d9453651146cab5794538c9d28cab66a268b0731468ca4e9d38d1b514ab618a19cc73a753f46c9fd14ab4d93d5162613ab7284a31363aaad9a95)
(br 106
(k 8 15 0x9b13f272d4bf2cc9ea3eaf97ec3273130c547d432ceb250f12b4aa25acbf566931d1665186298256a2cb3ac862ce51d0db594f5315448cdc4ba207591c959a4cec4e4de30c62a7ca1aceb28ccbc50d2734c89a77731225aa675fac8c3314b350ca10d25fcc6d21865fcc5615745a91351c491d49d3b57cb7abaafd669213a5a9a6a8a8aa4cee328104898ab1304ab2b462982a2a324cabcc34597e28ca4a7ab4ced31514a2ad251abc9ea629797ea2b0d6747)
(br 142
(k 7 14 0x2daa9a8731147512a73d2d65b902b0d146296116140d453d3c8cd27d1369161a8ad2abe24b9abe938b5cb5654ecb598aabac3693044098255ad7737b9115ace7c19572ce7b492a2a28939eeab96753516faa4ae6af84d91659b04cd2fcb734d3f559432cd4971d64a7a86abab2a2959a494951502d9)
(k 8 16 0x514a2d1d2f079334c598a7aa2da49ea62b0e248d9313d6a6b0a8a9dd251929259a7e13e4a9cd1b2fcb3a9a5e5a51b4c68e17e66d1d2f55d944ca5e1329f132952fcbada6a6af88b2cc9527c1a52ab72fc618c34e5664593e5ba653a1824fb9d6b4fc22c956197e99559532ad3f51489a7f6115f5f73254cf2214b5516a2314a32b4bf2ac3a96ac3489b2994089557d1922dc7591674f4cd30d3e5195f4a8c5162a896ecd364b54097e4b4d9598c33145f586544d3b49e4692348915faca641b7324ace53a27cb3272a88b7a4b344d93e4aa4ec334cbf4fd564c4b6ce431583b4abf495453d8d8bad24bf53d675653db08bf2dcabb0ca4c9dc711))))
(br 129
(k 8 19 0xd35955198a82a2a7a9cd3c7b92f531668cd9d5f1396bab2ab9ee46cc93148d90264ab3194c4d3b38a9bdcb5a2264ab36f17e69a9c5194e57b3e9e54d574656f35545adcec514f553cb3a9f3b506361ae7a99b1b54cab28e5a98d1c5054f5667653cf59cab6283535166254d612ae5b3f051cecaf6b8444816bd7d572bf4f51d3615e55e324bcec8d12d5153f9d9ac1035f4fdae4fc6f30553aba6d7e14f51541bba8e4fa6d4e55ccc0b1a995e55d654598a5a9991a33533a095314eab649aa5ad7b27a9b4ec53aae3b43192ac9aa56d33544cd2729fb4d434c68234d51314c950cd5a99453547b5ec69aae3b1f2f69889b6287ba6cc54fd475984c545bda6c5fc6c4d94eab14f3ba795f5448d9aa64b16ce2aaaba8b51254c58f8cd354c5324cf4ee872f)
(br 100
(k 0 0 0x0)
(br 89
(br 164
(k 7 14 0x277050b7314b5464d52bebf675d53d3dc5a4b53667696a834704c9ce812ac55ade3a3353b1ae55d9c8dade821754fcf75591e8dd053ba3953304e31328e962ab2ec71ceeb254cb3c6c2f94e6baceab23c2ad9a51b8e224ec5ce8eb4a833d0a3dcd366bac46ba8dab2713b4b531505278d8ad2fea646556415192af594e68a505ab1f)
(k 8 18 0x11d55d1158488cfcd528ac497918657e64b2514af2d55728d2a28ec32fcd5444da1169693e7ba6c4ab0c7d22282a450299262444e74ecb9a8a5162628557a194355ce75b677539395b50c50d6156efa2ed5b4eee6aad4e5e16e2ecab93a77538fd647a9aa222abcec8dac2add1d43354f247c8fa4f3b51d45584a0a5e82a8aacd0cd534da48fa268d8a9c9ce34bd1f82853d4cb755e3a50454ce3accfd4505dc9cb79fd852d408adcfd3d47e22d91593d65e2ace328e82a831b9f9512dd411ab3f89a868fce48fa261ab6b2dd2f4ee4e888d54bd478d92f44c5bced431769da366a95727a9d9c9fa5a51cf71b2a3cfe365f4a8d65472b33f978c536461d4e3f7114747cafa29469696a1554eea72747d2dc49054b6f209d9ef4344ea7271413dea71fac844f0f2747d1b4b4f7b489d913a9c9d1f6cd7519))
(k 6 13 0x29e6991e559aa9b38d43282b09566ab5c476862b2b596f4fa9a772727635545988815ce4e9ca5b131365d95633dc72f1672acaf2ed4fb0aa69393b11)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private theorem part1R : ClosedState 0 238 (0x10200c000000000000000000000000000, 0x400e1210000000000000000000000000000) :=
  (br 144
(br 100
(br 134
(k 7 15 0x1051d444952126a929cab4ab5c15260a6cc33352a0934daa4c130ca694ea12be0b311435853f4aa96aa95e262a1a3ea5a54af5569a94c4cb092aa6d64a68a72ad496095e73857d35534519a578f2548fe15255184c3153455669a508baa514ad50aa9546d9fa6e15260a36afab74da2a668d)
(br 84
(k 8 17 0x2aca74ac4292a22c9baec973ec4c1b0ab4ac9546e622567639e8a8988f28a479c655a568dcc4aa9424a8a7a1a57271423ea3647c4ef69b057238a7136478d84993645cd4854147b4789b22cca2147d19556af1453292a3b47f24d0a1367d2ac95116409948da6e8523b5ca6a5a2b4bea6e9695a47a28e326c8da4e9b91e0a15505095bda5f4daab34478aa8d8f29682399423a3c6a113bda3cab4b69a17e8f2ec4d8fa9baad0aa51c653a5614ea8d0d2b57d371c655a369bcc4a2a369bced2d4d9453234d4a5558988f21c9b1c647937054b4608a11ecb71f4ab5566842a5a9ba6c949dd19085a2a523c995ae194771363da268f5297441a56286954a5554d44d5767d8997e4a52b46d312ad5e0ca9697e3ba55554a455cd5ae0f68f2ad4af7)
(br 104
(k 6 13 0x7d4dd4323c518fa449064a96e5d94e50c5d9627d23d3655c9c5b97615b674b51f518ad28cb14d97f1323e4291f10a4dced135f8fa23e439fd2755962a5)
(br 82
(k 7 12 0xbb26c23c478d6c2c488f46d5a2aaa2985aa35d3742be48988329c67a6ce644d1f2b4af35cca35c5387f3b9ae6120c856a8858c6613347f09e738ca9b2151e8b15e4ace69b89b57d3b2fe364ed456ac0c12b29c8f0b45a0624e61334fe5f936ab06549d765595a15a7335d1b2363f926d53c8652c4aa1574d2b59a95)
(br 87
(k 7 16 0x52cbb1aeb9a6c5691261962284ad47c32d0ca714ba29432b26cd794895a325d9dc8328a989422b4a193a9cd726daa227192dcd74c49b8d91e8b10a25e93aaa8d6a83991e8d2268a25745285318dbe450d359d88d2b5552249ba288caa2afaaa8ba5f454ed318dc0c8ca6a5b936ab)
(br 102
(k 7 15 0x2049b91260a6c22d05515123d91e958774b5034d926b108122d6e619554fc8b4692d58a8c4788b4a51b114819b422a1489a285b92f3f26c8b3051b82ab41fcb749d5a47936ab0c1216aa0f68b82a8425a3f8ce814dd1b5b91e2faa6a5b455694226c8f49d5695)
(br 137
(k 7 11 0x22c954d4216aaa1a624a8891266ca549ba15769b0c326d2a22d1aa32ea4f48d555595352a16e9522c819a9aaa112a4084a9cd46459aa14247a2cc16186acc4a123d36ad12d4a91623e6ad54f215b451d555146d5284dab1)
(k 8 17 0x41956e31568f0c16c8733b942a71763048555535559071f0795388555cac4dd2b2acfa364c122e8639d1e3048b5084a902458fb8b1625daa260947354bb49d169ba07431aaa11023b9168f9d905555350c11cd2a5696240d142158256942d518245b8c8f12d42982ab2be97a2f1b4de629b11630536236955d840a2496a3e8d87346ce360a549b23d6238d2946c5bcdd1f23c9b4acd5508791b48f0774a656a19c68f91e50a2c50936c156841516894d4ad2848126c955593b1ed194d45b8d53bcac51535569131f0794a91246afc409aa9b11646ada8f51b0c3a8ca429274a8891dc9512aa35b840d1f24d2a94b054e0ee4db048d92ab723d4224c60a6c40936a29124fc9b2052a972848f28d622149b20449d0b1f50a5191e9511250a2d56d7))))))))
(br 106
(br 140
(k 7 17 0x14d4f49da6aa6a7aad06949cf53c90a06d185277aa27754d54d06930d155a814e456b44d7272baa265d4b39aa9a1377f1dcb3a2a4e9e89da168ba8e28d14b4a274d4f50a13655a9257a3e49d147d46b04a38faa4949baa72aca2644e9a24e89e54959e89553455976579267da289d868df68eb0a2e2bcd7acd15713b4dab12766ba260e22cb44b118489926813e68a76a7ab5)
(br 124
(k 8 19 0x17e59976a506924d665d93524d5e3e92727a9a966a1a3e939fc93136bb5287d469e45d956852eabea0aaa9b447d7640c6946cab47d8634c9b2ed1f4d55e216498fe53afc5fa868faed4a9157449c8fa6e5fa6a55eba95bd45991e8fa569eabca53c85d6f3355a445e628fa869bd750523f4d4f522ad2164d92757c8d34cd726d5e5295a5594e3f84d9e44db0d6642a84578a11571f2bd619389347c9128493a04ac959bcaa2b0cd6762beaa95852a8f2b2068ab5)
(br 148
(k 7 17 0x1848ead48d27645a94f509ec75694ed13a1a1627e4e21aaf49cab28a9f4687924d6a6bb043b90e56676899ce8f9ae57845a7b4342cd349a8e7a8459e54ab1093a6ea49a68b4349f618528c2c35694e559621e43cb0d6624eb343426d3b4acfa8b2b29f609273050b2ad0a24f5d5544fa6f35434d342d6aa1)
(br 156
(k 8 16 0x67abcab29c7f13b76ab247e6abb0fe9aafc5794e5593e3a8fa29caf09353966578af938e52a2768fd1489a4e559a51ac115e539765597e3f9849a841b3d5e3f8ed3d5355d97e2bc9f1d49a9269513e8d609e449cf55143c90e48d6576559135f966d107f6188dab2a75d97e68936a505792673cc4a5256adced4544d364c505295555153da194951caca7668a3ea3d14a54f5554164e0ed4a8ca2ea447d1d47969ac449d354f89f4d8692551a22d46538c135d56528958f727234d326d5e1164dabca76784a91a3eb04a326a790931d5363f94b5959852b3d62a11ae89943a2a76344b393879305031a281a466a6984ed3e9b13b4fc9cd31064fcd542b5)
(br 60
(br 154
(k 6 11 0x2aaa9a7f1313f50d5dafa673b2a2aac74a19134ed5b2a743b994349ebe3dd4324c89a3e7aaec619ea8fdacbccec9d9eb5b9b8bc9433756d43a58af3d4a5286ab59)
(br 188
(k 7 11 0x12f159a8a1620b5919686d72a68ba8e5454b286a591b555665e655595dc8d9fbd45650b9fac235ce39989b2ec8b42e8616a9b35cc334d439bc74a890269afa0f54091b7d56571ae94a55d430d7af9c6859a6a1d25518ecec5cced46e7e42d5f4767713)
(br 172
(k 8 18 0x50d5f25e95d44d313b525475fe4e2273b5cd67af8a3a772b276499eb372771f698b49c6c3abec5a6f4752c5ef1a8fae73ba18619eb3735d1f59cb9ace9ba9743a893b4cd4b16b4385d74aface23d6735e4e859334fda6116b3e74bba177d15f8d4ce86a8c740eec147d76578293455a15b2759c1426e5699aa23f89160d2b2ee8669895a669b1fcd34f8afa866ba6c7f34def4d17657cbb59e669fa268f84f8591f13e4e9b93347d4b42f0649cf647caf3d5a75517659943899ae579430d)
(br 204
(k 6 13 0x414812aa9f8855555139e7a5451b2153f4bd43166a1cae931d0ad2bca5a48529a2a3d26aa76a7a82a3f2734258893a04c128693ac692f527b1313d8e91b71)
(k 8 19 0x42d8f50d73162245037d1665095e61c14a1bb485aa33d181a1a174d0ad5889b4094214d4f6869b2bca12ccd36929228749a6a3ea50bf4cd2b38d362d549556164bd674acb3aaa4796769a892b6984d9874908fa4aaad39b97d535616353f60551a1c744fd472bf3b4d891526a22c4b58589ea969dda686d713d4ad375544fce755d2f4aef7494d91a2f69f91b955dd814ec5f62e95a8e9da0b69a18c1554a147da6102ad344c15a6a2f50c323cb5344b3204952b4a55449797b2b4d3a3dd6922045263a3ea956b51ec255d615d5470d2a394268da67a0e4ed234b52c4a115e50966569a4812762877d5a4d757e8f49ae91d16a5794230d4a34e8f4947eaa102569674382c9c5853f27e6bcf54daf9535349ea9b3ba192b4fe164f53f5564f13)))))
(br 52
(br 164
(k 7 20 0x2cd36578fa6bac48d09b4a916368ba11e37a6ca7235764991b1744f54d7ba369f926bb56956579ae11d3d5028192a4795ed31024aa6c254abbd9266b9370b2357e20a2eab586911ea46849a3ebb48b445d906619ae42c935f9a2a509b1fc8d5d9ae52956294d75995e8514e22d56619ae5796617562214fa49d455351ac105d60a842d71d24582469430d)
(k 8 20 0x99ab64ecf5a1a2651e569b9ee15e49a7685e545890a609437198d74a520a51d0598dd498a270d24e2d71708f4715e8d9833b2baf7c48ad2950b51f4210a5091ac1186e33d2a6a5a165294b306c22b67b1d085cfd438994342d339d8c18e9a74d12a4595e13f9da629b44caf474d75884da3a552ec5d13b4dd1d49da67b8baad2945f8ab698ce2ace320c9b57a5457a8703176619266ba2c5db4522508368ea2ea443b8772e90e239ee7d1167ba85822fcab3044092ab32bd0a294a186d64509ee6893715a579873526f1d2be99a96a3a8639a6f5d435222169babec1429614ec76d75a115398c76d379))
(br 48
(k 0 0 0x0)
(br 44
(k 8 16 0x4f9265d97e1fcbb61a44b50b548a94850b128ccf2ecc32952249ca2a3b3b38c935aa041bc5d4890a174934ab042d52252a8481a5e9995626645b8c6096252902f51cea39ee53cac4894e52b46864ec5da76770b5579429db8c619665a9432b0ab4894ad19384a9563b8b529d42c129471a043b97e9114a7ab466a30c489aeb12849fad4509ae6190ec1858a724c770eeaf256a13d5a759186459ae89a6638cf5194529629fb4686236baa7eac9429127e50ad4acb06160952bca35f8ee91304a13d5a60ee6889552d7e9117e6894271ad66b790d10da57bd68647555414d1938b1284c12d6160da5aac442d2748a94a114a8e98649d6a81a48912b2b12842ea045263a9ead5a7691228692a508da8d)
(k 7 19 0xbb27cd72cc3dc47d02d346d3d5748b3d576a397e578a71fd47255590bba2a7ea6a0a8e9ea811755a911b45593e2e8ac83a5d2bd2a5154d4ed1ac11452e95e12a1a9ae81154651752226d1f35caf36ac46090a40962a11224296656962d1)))))))))
(br 154
(br 96
(k 8 19 0x1191274bdb23ea325fa3e8d0d74f96e6191b5312f39d1d35c5095a44ca77a9ae9f2dc4fb0c9b2d6b23d4d723a9eb0c9b1a5b21d632464d9474a1468d754cdc1d52a3e9223495a5485fd1519364a946994159474ea956191d499524ecb349d454751ae31425696a136ad2bd05285b249e728c8af3b51d465524751aab32a267959d95358579554b09f64e5686bc15132b6a6df5554b6da26ce32b4b5ac8af39d1f4b4d72d68b29)
(br 104
(k 7 14 0x474b72acbf17534a3a9c91d4688d2eaa44da3e465374b51f27ca926cb389ab45d9662ea329c9374e4732ad1a2ccea9124e898d92a4ab625595863aa2ad429c8326cab2ccc4ad5b223cab5488f2ae72a511326d3311af5548ea266a92b54aac96b29)
(br 95
(k 7 15 0x61a26439ee812bc24cc3ac9f23ca44164babe44791a599567cce52296a524dd5516632d8559535394a4f2a50d72068c9c4ad409229ead406a389ea810a342cc28f4dd2911f39529da4ecf72bd1d44d37469c621d6e5348d4e556a9)
(br 105
(k 6 11 0x245868593f1911f6196e79137292bc3d53d26cada991f35e5209f6196f59235293e66ea10a12ad374a5ae4392721cb9a6d7657aa49b8ad488d749d1f5485d2b4934085795248ab542b5)
(br 107
(k 6 12 0x20471245291569ba7294a846c9228ca529cad49b9564f88b1fcab40a52388439262ea05394a53710e49aad522bd422056ab7)
(k 8 18 0x54b8c9122697a4e8f894a851d2a450a3e94a966e4dce32045d102a12b447e8a26c9f9b89b40a95b2bb02768124d5a5093e9ca446c975509528e92a9b08d27d02a52bce367acc5295eab1452a44dcdce32ad5a5084096694a7238a945295ea12a59eb714a152509229cc4cb0c74a54f51938caf67ad44e49b4dc9f1651e20ce6364b32ec6c8d54d40a5238859a6f61534733c81e46d408e7531164bd1357aa249eea96b8c459464daac85a4e89a3e9ea9a96ca4a8abe26d3dbacdd421d4a507db0a729494a7912a710e23cac28c89f71a043e5c6529369ea5247d139ca856a49d1f4dca51573caa2baa06b6a5a8f8a323d6a8111a25a9bca48daba855a2844dac240ad53d46454cab4ddf246a3234ab447abd22c3))))))
(br 82
(br 104
(k 8 16 0x169514435235923f4929a436b28513685ca494ce4a29ea8988726e762263aa923a53539a295b26d2b4e66e22c9720e525551f8d88fb3556106652ad52868145b238912948d27325a9990f0d42adca6a528e90345d1f23e53ceca3a3f27479394a52d868a922caca446cc9d56b3112b0a92c48d927693a3a85a3cab2730dac8f54ed49362b0a8f2d47e52b51368d96623a93a3c5fa56a1a269399552524a4a3f294756ab12b229248c750511e55d64d294aa2ad)
(br 95
(br 84
(k 8 15 0x204bd9ee44a3c46caf98a3a269ae44aac89a8f2911d2ac34225025596d47a1a1128106144aacb6a3d0da6884969ee4a52d42d33aaa1aa2847906f75ed4543529a6883106811953713721efa89a3eea350fe5d955516f623a8f2056a15648b5d1f15e3d90e48a3d05449612a2a9c7555415ee710651fc8d1847aaaaf9277058d8b735d135566e5155594a1a76945334f544d3b47821d1a51aa7451f3313d4cd55ce41dc9b4090e5591e10e4da04ab5d8870e3512dd293f88f2ad1285)
(k 8 15 0x771ae7f2ecaf23647a5286a7256b349487319d122b4fe525333d52d21a9890d4b69294a8b4d1f2948d444ab4c2810b28da1a1c52952502b5236969ee17651c2cb72762fa267ba34b20be6b96e6691a7f184bb348398f657a76479ae772ad12852521cc46a3a9dc6d0b4a5f25984b6ea7a91a350bb5263aaca52852b46ba92aca534d40889a62854b494a2539869e4af96e858815a95eb111d2d489c4a8ab08691e489334f935c7c912a490b513f93f46c592c2a8c34b5224793e6161a539544793e51a91))
(br 93
(k 7 18 0x408caaba52b7235512a53b0e69d8f66cc9d0d1b29ca9a23ad9399428d8ad214a140a5286c4c458bf431b2a68fa22645b64e69493745e364087310a38a054246d375cd1355d334b61a9b2e6225732b68a0774cd6e6f3de36565399b8c394a1b1f09da5a314dcf727cb50ee4f936d94094547d134761ab313722ce62352726d024de36a7093a9db248952ab)
(br 97
(k 8 17 0x1292b41a859a695a6108f2ad16ab8e64083b9ae811ccab23d462355e4ad434345ba8e8ba6e9ca4f1f26c81a3e57a3d9a890892b52b55c7b4592e0ba9ca259aa108b4b51e8d8e657ac41fc8d42d2726d1e0ee93c7ca2a36b0a4eaccac95cdce649c7f2cc9b5588b46cb34b445a3696a3a351164b94639d3502d90b2ac942388f958841942351c5023e4ab20512b520a9e89c984b1204b211e4194c858e2774f4d208b3b9ccd70e28f2ad12625397c822caf47a24f956a4449d2b4752d13b4b4ee4194235129bd93f4d0ee9b93e8fa4e4194246ab50242c49d0b9590b8f9dc448e267a0ce679)
(br 103
(k 7 18 0x23c814a51b26c4d89b22ca320d024a92d8694254adc538a72768d93645a5a690694d916539068d4dcf720a96b9c1e5369f4087f1c4a922c9129d1e40d1b47d134ae1ab30974d9165196626cb322d9a1dcf54f4ad225394888f194328e29b54ac44088329c8f4f8814351b598b354ad494929399664ae1a29e36af)
(k 8 19 0x2c49b4a5371363d48545a04214a74193b29d164da8e9bc6c8da3e57a5b0d085b6516518f9434894286123ea3a4e858a6459464190e89548814f49b5aaac57a1a989f29e9424487323d5903bec5661853647a04691c4a1244af05f5256e4995e4f91e8942881284912bc5793e47a245660a8e91d96a7a71c4855a36692bc2d49f8e957aaa1aa907349c8f57a254920a9e9662d5591ab642263a6ccb529b089b1849517b0fe9f4091e8da52b32bc24c7fbd8ba4f936a92844fa442851f9fa5a57a3639ac49f8e68d95e1cc815ba269a15f4547d5511f46eab2916b59058aaf85517634d26626ca1bcc16720c4b6a5a81244af10b3e65a8d95e690af46cd250b6447d6e4995e5093e47a255acd))))))
(br 90
(br 124
(k 8 20 0x9fbd54528aaf0becad5f4668b2712ba1c74334fa13f7aafccf4ec7a9cf272ec73a06c3166cd4085b86a811f49b6c8cd14e95a1c7d0fb1d0fa9b5494351d3f13e3e90e579264d96f1d0d350c9b7a9378ed5493a775d3c8cd1631d554ea11e3ec755544d845463a3d56d5465ac2848a0cb323ce32a49b2b319a28d32850b137515869b2a44db36aa15326d5f95a668da2e9fa5ef5102589224d953452571d15126dea8f94327ba97438cba55ada9b8afced6d15f593d6ba23e66d642ebd6aa33ca72fd5b22575256d346cbeabeafa2ce4205192aeb2b0891b683a90e3193e5396e792a46533466a04146fa91ae859cac61a53432dd378e8204baaebd444b345b6869bc765aad13624e5bbd45bc74af67847a049b2448966a3285)
(br 148
(k 7 14 0x750ea30cd71f4ed335422dc9358a7c2245ba3e710d5391756224c8eb9d1f3a90ad11822ac933a9dab31472dc93175624284db4cbf142d776aa47aa5a24ef5aaabac4849a7f3b0d346eaab6a7ef5524e71863e99b2db08ba28acd25a3cbd4c31eaa15687ab3c5bb350a81)
(br 142
(k 8 15 0xd3409a2f539c2ea4caf15f89093559c6c107349d8267a1486893255031c4af216aa1a66ba06c2434912c4951554b54bb08ba5690a81b4893214af39d032548190a73a3c7a927b095a42a050dac9e4429a61c7592c4ed4358210361304851ea96a7aad3cd24565494aa062b2d12b4ea20759525621ce7a9c54911e53ab502892bea5aae968712b68aa488f156b30fa38b46a2304ad214479e6b2257514dc52e6e95d6438983553a8b329c8f12e4994ee32252b40b6449956a48e71b25f9ce7a9c5492149119a7a92242ab50254537515495549b35cba1ea819c5751749352562a9)
(k 8 21 0x28e5b9262eaa49ec649e9e42acaf4a94271895344a33e92621671478e323cbf4895338c69abe93d1471d567208a2ea547aa66579c46d8c8739ea49a55034486898657d548fa269b9c647d74f3591125093d165390e23d51f24cb14ed7d9cac2aca1a891ea8f95e428f2aca1a910afaca7a4890ea14a89b50d0b5b49bcec2bd1248d16063048f20657a441595e6a73752ce3aeada9ea5aa4a1aa14f88ca44a15988d89347d474795686b4c58afccf54bb4a2a5a0f535c4892659bad65192a46a0ab4cdea66942455f4e228b59127192a4ba23e49a06550855d5178c9525255d3c912f50c34bd534ec897aa272d10ab0a445f8b2619134576a0440aaa434d723244c4d3b49c81769b275))))
(br 118
(br 80
(k 7 13 0x9f1b4b32042e8da5691a5a4f26248d2c4812b5121747d2ea790abba9b6b25495994bd48592f2048d2a5297a8b32dca9206761365399e4fd649bd44819383696686d6549989af050af4a5823e9564389f21d6e469026ba14414f5348b2125751c4da1a522428bb214af21ab73c95295)
(br 84
(k 7 14 0x137216a726c7a90e57adc47549ba91d47d131668f94e58956af26e8a1f49ca4cb127c5daadea156af56d3726cf582b040aa8d2dc874e5372adea252f54de2623a8991e71a1a8d2ad5e4dafc4d91f434599c64da155e2931d4e5274aa0acf04dd0a2168b1b2170d4a494aad6e2ad7ed7)
(k 8 16 0x33c7a9e4852fc4d95e4b9662cc9b498a70d294a1a9b2cd3e15e5f966595585ba6d0316ea70f542cc34fcaf45aac4d8d626d5686a7d120699b892a291294a7cab2cd5a1a47910d2cc7d34a3e5f51f94a7244d149d8f293c151ac114e10a44a6c7aa9d3e30c9f2356640cf5215562ad19206c333c8c956b356a44899668e97e4f85255d2351d3cbd54d4a5452458644a043d4f28e90a20ac3204872ad221ea79244852fd12950c12be764de62938acd84711272ed865fce429245235164f966c11398d9c6479023297682a468a102c32fc9f206a18389747d459562ce79224ab4f966c11692247d51582917a86923a8cdd5054c41167198caf23d13618d35d9ea912dd2ab1)))
(br 148
(br 162
(k 8 17 0x5fa568534c495348915e3d59a5d8f526d2b69885adcaf6b8d751ce72dd3934d7ea929a9f8855f54d4e552d108124c5d3682bcd346d47bea3a469b4f51ae5b8fa669ea5d4173a50d3d39d4b56d5528e5babd059c8a5a3acd4b69ab128654d47564b78f91bad98608b4098420489b6b34d111697a364391a2a9ea4daa6fa30cd346e9613e5faa55e5ac2259a23ecd26da65d4754d51e5aad2fea1ab249a8e27cd72fcb30a929ece3e9666b9dca1a8e3e9ae59abc5f9aea38aa54a4efa42d4349cc373a3e55c9311a8d88aaf39d1f11a85aa873d0c6695e61c7d5b35e0a29a935acb751e5ac1)
(br 170
(k 8 16 0x654bf0da49a9aa495e96c75595b45fbd44f88996eaf5252d47c5b8baa4bd56225b611491d52d44d1f58ac25fd3502cd0f55254d47d2d66b445f9a257a1438a7215e8da5a8fb34d319a46d6ed7344aa5ec9f1c48908daa6b74688b397a8cf3447d42aa42ecfa468ea2e96d1865bbd5599c8969625d668af524aba5a57a7a85b350a35d854f47544d59a6a845b96b0ea429f42848b214e3aba928fb364e286bdd5c93d24e74b63a2c34349e2635c61cbd1b44c89aa6b5c9c5fa871fb68e734d1f526b2c1)
(k 8 16 0x33c59a3e86b040bf579369bd767693a3aa915d93b44a123eb0aba5092f46d332de921675b51cd350d371828f87b51d665f96e9bb367650c69aaea1ced5e045db55a609665bb34afac8ac961b6d0cacabb1f4de4e50d3739c8da5e9bd25691372cd83598e8abdaca4adc47d424dd5b59618b72c249a72a38af5bac45ba85af050d349cb723449cda5b8bedb59a428a72dd4796a045da5a5f9e55a9e82de5b6d5f50552cb69a65bd653d508b72ccab225a229299a7e57db4a196f2d147b09273d1594f686939ae4997e79588ad214abaa69ba97691a65fadb6151c56c93b6a96a495ab093f2d548509a3690b7509a2b0ad76d4147d0b75aeda9baa6a5aa672f5)))
(br 172
(br 134
(k 2 3 0x952bca1)
(br 88
(k 8 19 0x98e54c115360d746d1372bd474e4eaa6dd44c4e324d37bac74cd23e4995e5f8baa9a9ca85612bcd13a8552c25f94e6b97645344da4dcaf38cab60860a4f4934573584af47c7566d541128ce54719177527e8fd35394a926154cf3dd3f34cd72ecba1a6555686b95e4382ca4e5d24ce6951c41772a891a44d1f4ad2ad82204492ac61ab66b8c13995a24a8e559037d1566b9025d368a4a54ad0ee93a24692bc7d2ac54d274495a3e96129d026d228e326cad2048f66d1445a6622e7e27cb75789992a97b8d451173728a890e69f2ad824cd2f4ed2b0d122eeaababa95903431035f143bac64f2f5)
(k 8 16 0x4742cc898ea055d11d415665fa44334958e8853360a30c82a8a7a90569aa245b34474f99f9ee45a32854087a96e4292b1d15e719662dd3722587055345bd74f221449956619130520a474c340d154d1755d4885b956f55d54d255456cab45fa3a20a5d214754894524e8e99b0556b442cc7f2ecb77a90a4a86d186459a6552f24add485aa85995ecd0f567aec297372ae4e2acb355d3671a16c304db0d3f33cf535e6e55ade0a414d3a6a842863aa4cc30e6b79b8349ce8a15eb726e937185ba8a892cc910d2851223ea7e75559272fd5b47c4d97f5315a4d84dab63b9cd3e26d262ed5b26d6f3712726d2256883214a74dd164f842c9d3959aae0ac1)))
(br 142
(br 88
(k 7 14 0x14f5f49d57149399365d513373dc54a92614f95a575be8773e50344d6ba28ea5ad4d55cabcb6aa1f268af2555d52d7a974155f2bca921a95a526aa0d3b0a9b3b17669d260a4b53b40cea5d52a2fc9f225277aa045f9822fe8a2a4ca1c72f46d334de0a30446aa52a2a4d135cbf7aa4cbc982a495ea28d232937334c1828ea0b3491f52a7a8931a4951950511af52bd52b7)
(br 96
(k 7 15 0x17113d1f5eaa69a505554751664f956850eaad143a28ea8293744eaa3ea345454d25485585054348d44e2421a852b486956892e839342893a955254ad41489468b75350d23505214d36902a966952b47916655a344694742c487d0b72ab0a3ed1485434d34919a3e9ae2bc9b91a938d9a1234698688d17556a9)
(k 8 17 0x2ad0324c691264f90aa48d29515e10ab72fcaf4aa245f89559a444146690af940a8a1a43dd7e4d93e2dc695459a61a06920956191a5dbe461a04852fc40adcf227cbb44d3729cbf2acb724c8128a409574317e9b92253a3d12ad13744d555b95e292a89eaa2966bb0772cc8528c9b23c9f2268a3ab355ad907d26e6e2de264dc9590d9badda659886a6e8d9567aaddae12644ab4b326f051615b9575507f24ef644a1a956692b2565995f7d2369ba4c89a6e5994eb7678872d62ec8921cd73d502ab1eeb75faa417f491e52a13e869a555234aa9755206d5d966692547527a5d488baa5551152a8c143493e6c952a8d155ad1)))
(br 124
(br 86
(k 7 13 0x1275b4a197d1d6a226ea3a768b545332771b2beba5b45b6a69fa5e49a8e752a2c2ada5d96bd44fd9a579432dcf25b6a25b66215eabb369a429230508fb3cbf7a95e256969e531619614c53d2bcc32ae4f75)
(br 80
(k 6 14 0x1ea2e2f52ecb438cf47aaa6bece55d1954c5272ae7ab693196aba3add49d8f2baa6257673050aa3990e3e898dd5395b50b6195e30cb76bd541271b2ac814a8ea829ae9dd34578fa559ae85)
(k 8 20 0x1362769b1ce8fc9cba9611752d5d4f2f5588a91cd5ecf15e8f9ea29da6bb26e2729bbd5561264dcc424e8aaf13fbd8e649bd562bf05f9768bbd54d33caf54adc10249ac57e26e19556a95bb5c5f4771768a3a82eac3454c5554a82befb45488754ecf226e0a175ea5bb0c7a8fa2adaed915e24c479544da8e959ea7d16647a34aa9ea5d11a3e93e6511a82a3e2eaaa6d28e7558893a66b72cc7aa62968aba8f61a2aaa674ba40d2d4ad1fa6ac5024dd2751555235614ad3b2c224ebaa28714fd4582aab7b644556f74d0b724c65a2aab391064d91e9f0b72ce8aaa9755225a82a3e47eaa515334f55546deab126e8da568fadcbf11eaf448b32a49f2ac59a165fa4ca2a3eaaa5a3d52744adc47a7e4c69a96aaa814a9392735d4f424e734515782d349548b34136b32dcaf679376b8ab24c4491ab72bd9a85)))
(br 166
(k 8 16 0x17b46d1f5ad391d48594955d1f9789355cb799c142048f4a99a46c49ce53d2ad691d561aa8b6cbd3982b5c57c8151d2254d529c8ea46cab38c38cfb39aa91f6245eccd55d5397a668fd2454ce397ce60a6ccc416bc6a5a8c974b724ca1b122ca3281ca8a89ee9fb8d6128e4996e61c6c30efa589035382cec5492240aab1311f4bc5bcce0a27f495a6aa9ea569c82edc647936619039530a4096ecd0cd2cd3f7185bd25198d947b0aa705236a9a167629686aa53d50d694653923266a149cabe40d56268d15e22e4fabd13469ae35d132bcba99a57a0aafa25622bd472051f30cb1344548a1a3e8d609a240827d83a158ced2d8c8a911747c8f5799a61a346694e6ba05b217e5babc89afab5abeb6b04b6abecd344d098b2be3245d1f35da6c09b1606da51eeaa992fafac497c167345)
(br 130
(br 64
(k 7 14 0x2ad3b5f9624a89b5696f31034e32ad15aa95f93e2c4892dd3f67bd439cad3d51f67c9c2933146d367aa84d91526c8a93648916e5dce86caccb7428d9b08a993ea91a44f91e50a255acd09d8f25b9ea49d8471589b22dd42d7)
(br 91
(k 6 12 0x49c4dd45524c38da66117372ce4e579af5f272a1a6e989ce85a662ae4f4723e6b9661865094f1f2fcb326cd78d8c37196156d5130c9f55e6f3b)
(k 8 17 0x16755e5f4525e8fa66abcc4d70d74cea7271394c712a2897c9d454c4a37d28abedc4938ad24e9f1eacfbed7c2929ca844f99a989eec4ab4a9becec609665695255e848da6698861cdd73939374c54508326c955599e619665391f58c9ea64c4c349e161c69b9a6b108b2cd86719be776b18249d426895230cd19d8d135ccd30c86956c1262add0898a737d23456e84a246d0d2acd738c336929c8aba2dacd2464a9b89743d4af5b6369983993e9ba72f52a2afac2aba974597a1619a5fcbca28c13356b22e6f5f9888fd255d5448fa5e9f9ef455855738caeaa3379d9ae930c12cccf182b0ac5ea4dd3926eafd159a858b126ec133457ad6a5abecf34e622c5ae5850b15a60a72b139e762ea5692aab2c43455743050aa2aa9537347cd955accd733e4f47)))
(k 6 13 0x3d46d17b27c8d225ea23ec1234a39136111b79a28a2ea6ea2f2bad14ba25a553d6aaa932a1b53d3489e95a890ca44aa48d7aaab6946479)))))))))))))
(br 150
(br 134
(br 162
(k 7 18 0x161264c52566ba669f9574fe162b6d0e75c55d68e35d7352d5f42d4397be44cad2265757c8af314cd12a52aa5936515262ac22dcc3344c55445d4c8553349531593410bcae29d12b29d3350d2f4ed8471649a25296aa482f90e459f261125510cf2f96e249f2a8ad44d9b5322e84c8ba4fa5e7cb5c4cabc50d81ceac2a554cd454c772752a25f7955d2b12ac99a90ac1)
(br 152
(k 7 16 0x11354983955b57952575334d69472d35fba857ed24ca572b110bf3368ea5aa61825fe54c564dc4c49534e56d5a622a55444ce8eaf8999d6eacaaa6f91f2bc86d4c8d32ecb755ccd2bc5d96e54e26719f25f99aa55485297e7912a1447952b340e251e252a0cd38e254aa96485fb255160d946253334caf3e552274a96299a2a6cb41)
(br 137
(k 8 15 0x1895e451aa49915359555afaa2629325e45a94b5f314999f8992269655d3754e73112ae2dcc59c85dadcc59ba162b659e5cd15854f1826297757a1943a5ca42dca9314a59b95b0a52ee17652dab0aaf53176adcbe7ea595734686c90812dcd1334a94456a508992a58a6492a2a4c9b28649524ca54b5cad045b9866084dd3f5052f64a75514e4a1264a915261976a55193910268a6f292a4d73046b94a4aa656b35)
(k 8 19 0x9aa52f730494a6a99afd4b18a609932f089284b70f2509552f29592a334cb49462aebf2ccab2bd3313952aea5aacb6d28e97a66abd3df2116ad9571f52cb1ab630686a598b2f10a62ac260ccca1a66a5c2e5238c5aaae544c555e6651a534f1f2a8a969cdb622444853149558d65a085553a7511454956608ab28e9e95362b0871c4a22a564b34152bf22d4a9a8a32bc29d33504a34a8a34a54b0ff611753352aa45288b54cd5920a91d4d2a891b55d3328d4abf4c93e302b68ea52b25112143c8a352a658a2a499598adaa655b343cdd46697e55ccd0b17e66c6d6e31555444c94d5825ab5c369325a88735d4353d2ba594a1f29491288a724c94a9d13240ad57e2ea5fc7c99a5269ac73742ca3a963bcad4618a8594b295953514652b265e2d49f0a338aea2ea0565285414a494943111335295e5196ec9669352d582c3))))
(br 137
(br 149
(k 8 20 0x30cc1334a2b24d92d5391624a95a648a293a20dc75718335cdd5f5b937222cd294c14f8b7a164fd5cb7cdd8657e2c608fe216c328caf19251add2a334c3304b74f857aa2a6acaa7936c954a84bf26a49d8b56c49d5f4f99e5be5d7f30e5b9ee51d3cbfa98b728c2953e4e9465b99e9b14654afe6e49d5f2dd37536361924c9828cec49fa2b145449daba4ecaaca55d27718a0a975f536369fa8b31186669460f7a9d5ca9a6b274fc4653f536d24ca9654abab0aa29aabe30d6b372b69fd1476a6b6f4085ac4545534a5a7eafd049cab7355bced4e93756d5f5be36b3)
(br 154
(k 8 14 0x15260a7ccf30cd12dc5bafc9bacc94a324c9a250852a556d648bb11ebf35c52942c5325522a682a309f504ad5089f28532528948fa8ca7d0221ce31f467a94d754881294bb285664e4a9294814652968ad4598bb478bad05392b751a98529eaa0a7695344b3b08c37185da76a5474f59bb643156135f222cc9f0f673a824fa5e93aa6f2204a52b45f98a99cc8a905dbaa9e4cde442d4b4c95b71544599aea1d844cb05b217e6196662a04c12663213aa6aecb730450c8ba7aa2b2902a9152b2aa6d16491f27d4f4eca9c9e5345)
(br 159
(k 7 15 0x264d73442ccd1b49522d5326c992324ed5054db0a04a0a9a88a4ea1a163b456b24d7a9a3c32561a0961889da5869a9d09d5493e628a9666eec1992b6966534c97b9af6f16e49cbbcd85f91ea98590b2cb6d9d8bfaae629db41add142949f13f573dc85a82b7548a0a3b79688b73464ee311d54a22537562a44db44b3cd911475435369737)
(k 8 15 0x15a5296a62a045b936a10da0db69409426916a4ab048892731652790f55888123c9d5291b5baa493aae5a92e6b9ee31546990818e93a5acb73168226d5b2ee22d9222b5a833914152d4d594a5516f25454b535453e8a8a8b799b9453d4a5595662ae979832914b2c6af4516737a195150d0b8f9294e4858d95d9938b165af9654de4ea8acc504b393ab63d94d32616a8c7c2dcc915a83459412753655d4d505663257743a9b443787bd058f136adca54d4093b56c9b1fd1b3656e4a5da888cad05114a488a534d0652cd43255622fcb34cd95a35d))))
(br 136
(br 154
(k 6 13 0x71a5228d73555874f16138e569b9566154f5b4e34dd61ba86c982e34a452cde972716655cc552d559b9c660c749bcec6c90e85982d70b555d339d937304ab8e9aebf)
(br 104
(k 6 10 0xb5255555b47d16a6ca954b29e1f6569baaa598e34ae96156a32c49552c9caa8da6c9195a9825994b1d0b72fd2a4e96226c939ad6a5292734d1e24ea52d566cd)
(k 8 19 0x4c4586eb3753d3d176a5a772742c464b160ccd4f54b4ed3f55c8caa333a79331870b2628cc9dc62c44a94a5889b5ab345ad2d3d5566e0fe6696b1b4fd3755d7e16f5324eab4dcbf6bbe49baa64dcaa8bab366e335c66bd4e4e5567eb319a9e9ce6b849afd5f52c2fca56299aa8abf1b296a895733a794f2369d9475b5ce8e35cab53cb39f94b54ca89a76317e9eaa2d74ec3faa26998acd14b294cd62cc66f0323a9da4e535575453f317275b4a5aa251d3c5964eb6b353b3e95119a9f8b552c9ca7db452ced4221427e95214b566986274ab52c9c1832725ce7a5a9a9baae9fc745296b3b5985bd3d5f16e85a4ee32be93c6c9eabf53988c3162529b251a97271b31d2a7314ec4facaa3a9e13e59a94b514a956c985274959cb358b2b)))
(br 140
(br 104
(k 6 9 0x2d5454ac3e68e979925754994c9d4d4d43068a304814a97151549162a5abf2b40d6a4dd572af4538e6b1d)
(br 149
(k 7 15 0x9aa96c318a59a8634cc1364c3558bab3f572d65bd354f52e6e71c744dd9f53d7555e3a286ab98b1d52eca6493747d5739e6a30d4f47d5752e9a2c47c98ac3a3d149b8b152e9a2c68e52e6af51f2649da26f6b38d4b57e3b2728a2cca2b157f3b)
(k 8 17 0x2532735cf51eb4d25e9b9565bc74a5aeb450b49265dbd4f21aeb72fcbb5486d2a48b568f54f5755447d5154d4e8bb2b50a0fa85292baa9a9529aa4d14c36493342cbf47d2f25fa35abe45b9c6136b52bc57b3cb716a4eb0cd77ca7c31545948812af8f47d6b2de3a58e9a768cf2bd451ea57a6e4d956b52ec9d16ac335c857cacca6885162b529af57cd746ba86ad9753dc2aed6bf5143b9667bd6e3e474f531e51b0cd71ea6ba7e663d4559c71d53cd79789f35d1d85a773509bcec619ae214afa2d1df22ac5168eb1b28cf13ac3304c5a689998aaf3d452d3b9bb0c2fd32d73066a35cc34ed924cd3b2cd4347cab3063b03)))
(br 141
(br 149
(k 8 15 0xf754565187529db4b151b5a92a5ae34516b98d3ccfa968f898ac4cd14b4b93855c9d6f7b88fa8ab2a62f94769e49d45649db530c92d4ed5ae4e17f694ccd9988d93163a07f58a966cc9d8612ad94cd9a52c2ce4f6ba28cd53cc968d045ad4b8e9427a96b594f55163e47531af899a8a6ca6f7526ebf334c4bde9f4d18ab290a608a4ad4d95a64e19b1f3169e296f9534ed7a8535513ee2d1f5a4a68deb33168b4728ea0a633d)
(br 104
(k 7 17 0x932c4b77aa9ea293793a765b55af90f57ca649da3e568a8d156d53cb749d0b4edf2a524ead8b12ddea2d5456695b53cb747d2742d4b290b1668b1545ea5450b52d342c59b4117e294cd2fcb7a78b72ce6f1d14ac9)
(br 129
(k 7 13 0x23e59ddc97a3e9da5c2fccf314a5a78a58fa9c9d99a6798af71363363e9d8c32a4a734c83334c13169f470935f98a34d51314bf618c55299b370a0a9a7a99a62966a2d1d628e89d2a4cd2d54ad70694c49235cc357d2f3f885952d73690b57e8ac9)
(k 8 15 0x63d637114552cc729474c7d348e933a6a52775042ddb24ed374be8a4be6619b4f34d374bc9ba4e979df4625f5b156619766996f4f28ebf0c32de9e7192f5f9dc97a66a6a8f1fc7be47ba82474996ca52a28619634f1eea8c7c61cdca3a6eaad2c8fb35f29ea2c5a9373dd6926eb552df35d14a7a8a54756a324a5534f5475b23dd4f5466656d4f5d68a3dd7306c99b6d57c66b4eaa644f74ce634f10ea39ee97d6c2a2bf7a99e669862c4cd93c7df3530b78f8a0ad26cacb6d31551a38a7af8d77b97347e4e28aa9bdc971c6ada3f474dd2726e516dab72634129df249c29df23363ab528e579aef716a62d054d4e6924f44093276ad6bab3))))
(br 143
(br 149
(k 8 16 0x2a2a4a9b6b14d594c966d0caed3c5a9b3470ab3464e99a3a6192ea68b4a8260c9c689b2609523cbd460c76ea28c9734c64a6654aacb35885596727474d37b843c74d3266c35f96951d494cd31544a8aeb1d2da4cd51b5947bad04ab9ea98a9f4d157652cac966d4c187538e96919a61b135355e9e5045b94e6999b53545357adbc51aea2b74147458d95353b4cdcc9470c3a0ae281474b2ae254a96d23dccd6c9833dccd5959256cf726b753369345)
(br 89
(k 6 14 0x1ee53ca537191594f7a9a529ba2c50d03669eab18770ae4ea5e3b9067f25c8f6195350dae287292755f5b0d9525392d47f2859a9787f589ee30d7eab14a7a95ebb)
(br 104
(k 6 11 0x43dd4c110eb12fd514bc69a6aa1aa297962f50b75591685a944d51d3e6ea2b5454e5626494a2eca57bc9c1aeb62dc9734d160d74334d511164a93b27295562ac934a616cd)
(br 129
(k 6 14 0x42d2f23c4b98b458f635ccd85d4c28d525aa16a1a6aa992e2a5352d4d37b94e3352f58e8eab0a94d55619b7735e16334a3a394d4d543546b74515ba9a8e9aa5f37)
(k 8 18 0x10b7cca4a899a6b9430ad2159a29592618a91b57eab1ec29eea7b97e97aec669af0b7cd4c0f72fea697aeca3a5f0b4ddf26315b42df23343dd2f5dab635e16f9a9a6e771129c9ee5d69e568274954dd6e5895e1fd56cd0cd284b1a1a4ea892755b0c669ae9395e52b24cf24e98c2cbb7ca2c97aeb452869386c98a4799e57aa516266505475152954b34c930428d3354a8abf34d5622cbf17ef95d873ca4b6d05532def950eb63353149c93a62f985cfc42d3a3dcd79f86497e60aac4aa5e7b97e7aaed0b2a35ba98f517e9faacbb56e6e2ae5d96a2bd52bf3de52325651926b94b0b16e52d6cab0a32fd6e4bea2a9a28a7d145cd75b5a8a85a8c55976a2bdd1735)))))
(br 129
(k 6 14 0x4c429cb53168ea1d14135b0aa73ba794f9f90bb989da168f1cca2cfdae598afa7eab29f45958b32bccf35cc52c4c154c515aecda18a99569ad3c67aa74397c7537)
(br 142
(br 149
(k 7 14 0x161b5a96a4c9d4d57d572aeafa973709b5d4b76899e2658652562609f4669462fcafb34c3408f74fd2771858c9d6f57d3f55acc7c9523e562c4982a48c3304cf38e966c94f49ca4aa35766d0c6254d19a60d25692de6e2c242a9a9baa54910ab52c3891524296b69408992a4c1a285295ef752ccd6cb14a793357d569f8b1305c731)
(br 133
(k 4 7 0x24eb7957a197ed14d4718cd52c8f38e873f)
(br 153
(k 6 11 0x14329ea8d4c2dc9f3466e2a49f4ed6d5d69e7192fa1cfc555ae2a6d357d51a7861b4cb752e6e334b15452f2ed5752e86f90e3b08bcd857527d4ba795f53d2f52d6155e8735)
(k 8 16 0x34c6eed6a5cfc34cc5b5d255315352d8a5dcd438ec26c8d99ba862a65968aaaa973713ea5d3d4338e7e16b5568a71a777929729504264ad6a552336526cd4da21774552cd716554ca75aaae6caa252d51a2d0c143c1dacb7b296557d572de8aa5cddf234238cbbc7e0cc495338f1e23cab53d5f35ce352d2c52d5271bb4b7296f7a48ba96b525537b8f952697372a662aaaa5d3c6c982d716a6c982e39ac9c544e32ae86aba6eaf95f17655d3c6899a679af434ddf22ece32ac71aa2afd2cd0aa22ef4b5bcd7c7d0e922cc9393ee32aa5fa774f4dcd73155f0b35b58d4dade5d9619d9af430a52fcc327dc6a79ae62a878f546a60e3a4acdda38c55d0e7e66ca7a6e3e4a9a1aecb68a935ee2a8d2e6b2f))))
(k 7 13 0x4eca5a8acd30cd70d77ca9261cbc50cbf38d9a38c8f52e773f15654962678d15a90e2c5314f53f5b982668f9618a4be5356bc9c52aca6287c992cd2fd3d9d85fa95414ec66a7b5718ab4d1e8a34ca3334ba962669f466a6aa11465899ac593866b13535fd4914da298a2ace3b2d1c2835ba2aff3f1b299d7e632b)))))))))
(br 156
(br 140
(br 104
(k 5 12 0x2dac08d59a85a97e4d9674127660d3535a2c4cab2ca6ca8288c9c4ca7a91)
(br 154
(k 7 15 0x1322a53ac52ecbf304b52dccf26689a2e4bc8b40d174ad1320b3b4ed845493b1226cc4cd72a44ed2f6b98689a653b7d1224a9664789230cd94e8af2dc9d2fcb360952304b52cc4e966c32fccf19e61a3d134c8314bf175224a9b254a34d22dcc319e5dc4e0b450c14bdea5a89d30499618a92d5aeab12f7a8cfa292b9da26e31868985fa26992544da5e606268d6099e276a789d7aa2699534f22656ad5)
(k 8 16 0x2767ab04939ae7aa44b5365451da28aa7c6d434bd378293b35d6d4dcf5a6aa42ea2d6caafa77114bc4e9b341354a97a891365115b476952f553eba3556d2a5134ec35582549b2f5a68d513b366d6be9ab4163c4a952152b7589ab4da2cac5b4b56a9414456dae86ab5dda0912a7531318ad73556da68e716e8d09330c54add47b2ac46092a548b751d634d18658a8ed5a2c5ca3a76514a3bd5aa1631b2ad3715d254a927563453d43c9ea60b569a0ea4a9aa7aa749d922588ea6aad4a93668253cd74ee2303)))
(br 137
(br 154
(k 8 17 0x1165993ea325c7f2744e9b4619663f9765b8a3628a31fd3aa10d54348f52d5e1fc6b4ecadc7c9b6189523c73678c533cf55991f27d052c65993b2745c27ca19390f7352d76254b3177175fa445996e5db44294e36798a4e9ae5f96e1bd7335cfe234c517662a94995054643522a90aaac9aa86aa6718d754d271524fb9ce3369274bce71766ac7c93a56a5bd4a8ade71d64fe13b24c994fb54b309f349329d2f68fc3522c1122296af294b32658a2cd9e276915f92745d4b5d96e2cc952ecb76884ae5ead9c69396eaf54ca5bd4e74ecb9c7d82304bb33cbf176b738ca5ced53451427393f45c5dc9ca34f84ba769b52c8bafd2b59849aa688942994a83cb9d1f255110a588a0d3b6889928552b50bb5052a5a9526884993252acc771865196a952a4d12dd3a2a69593a9534517398cf49d4b45d1e2ed0552dc6d9)
(br 84
(k 7 16 0x6545ce323c39d4ba2a1a264bfaa8931a58a7a96a16e4991657a5d1b52ca494929aa9294bc95ced536868ab11ea16e9bd142fcab5515e49a7ef5469451665d96e3fa8b1b28b0d15e9b9267ab8c8f274579eb2952895295554fc4996eaf315634d155515325891a578b128a8d499555d4bda6e93d14b55bd04304b32fca0abce72de1a24c93a6ea52de7f05)
(br 104
(k 7 15 0xb32c4bb364c10fa5f8f725d1759849aa68893eb5514a586a6e9b47c4445d5a92aa291b304d91e50d468a292b8b39d623654a46cc10ca794a532b71665d96ab2a526a9624a4d5ac94a50559a2a7b2714b8ba8247cf594a77432828693abe94a4ed2f3053351)
(br 134
(k 7 14 0xd52954509f5a99a60a2245d5733c9718667916e7bda6c82851c44ea468a0abca327d536a8a69a5115654a274b5295454c91f54d114a49d2d4996094f15e5194a9bcac2d4994f94a45a6d42c511b4c94254ce727cf26684693294a0a7f515825aadc44531a9b121224ea9488b169a29505aca8254caf2dc895059a5358227d6b51067abce79495798a3f43)
(k 8 17 0xe318b2f49c4c576a6cdd4b12f535418dadeab94d55e6e49d436a846cbb3b8cf514d9264e74d96b39deb271369e9eb432bb512367bb144dab69da36b7a9acc9ea8a334cf304b12d4d5ae8609625ad9c9bc293b364608f34d0d95b86f13a51add3f5d628469426aac4c12d4aea22c53697e2375d122579326c943655d4f5514b5252a0a22a69629d29493b55662ba5297ba2a369b9b24ea22c5222a29ea9ec9c66a824e96ab74acac5053f3654bc2aaaae8c322249aecb52fc6a91eb3294954dd3609523d2260e15550d946aa6acd144ad3f468d92c6a75d62860a7c5aabc95acc4d93a4593e57a5659cafcdb0c889b2abaee4e2965d9ab3d65d616b4a51aa58a55412c29ed768619b551956531495294b2d146b92ab50c51f49d2951659b656f17)))))
(br 130
(k 8 20 0xa7d5c16f3322e9ea1a7eaf35cc339ca2a762dcf516f3b514a98bb4dcb77a8cf34cb7a78d353d47294b79d8add7d4f4de8aa9a48bf54c51d7e5d96e9bbd4b1a6ec30c32bca52a755afd145557e67942618a15bd3c59ebe54aa2a79873b28e2de9ed37c8d5304b354d770d3b3cec38d5b4dcb754d3cd79f83b4a52dd475069e59abca7b345055ed714151d5ea9a934586c6d3556531058e9aa3b145fd7cb734e62277490cf30e9e304ab295ae34cb766c36369aab311182b39aebda762eaaaaa73759d5d59a9e5cd2959ca9a5267d3e6a16e67a8e5cd6159ea6b353c2dcc3a78d93d66ef98da8727)
(br 134
(br 102
(k 7 16 0x12b47c499174ad5e556924ac4a94aaad65474be3ef9133aaa8b4109147c6959a66519a65796e27c4da56a993e791c43a85a912856a60848982c4dd4691c4a14a98a122c5344315223c9a38552c4450a2257475628af47cc1286ab29)
(br 152
(k 7 13 0x4449919e751221da518ea912762224479285592753254b14a684449962a86a8a474a312519f3a5548a6e953aa50a12951714b2ba6aa6518be9464cb165ea3873dd55bac95324d5712b4d2af2f51d82d5054a94f9a698345)
(br 162
(k 7 15 0x1ce35d4797aae95be51f17355d535ace734656a38c1aaea3ab668dce3eafcd47692a489326285babce74ad525a9a3410c52542fcd2449761c9c6a54882dd1aaf17e5d99e719165b946a55484ad3354abcd77c9a34d13550cc533cd3346564d4d350cd18fd649a8af54e9ac1)
(k 8 15 0x18b28d3356cad957355055d2e6add1c59cf72fe9a2fe8ea5a831b0a53569a1cea5abe559aa832b1464ad7e7b99f4fcbfa5ca45496a5198a4f8c557dda5282acae6a39d73a3cbc23681a974f4384d69e9114250535a7ad4994a94a47d2916a488ef4f5f839cd32dd5ba78ef1f0ef2b5187739c24555a6a8276d8d2912b51e9f3597852e9e4da1c94cbc1c9329560b0c2ed5b8f89d1465597e4aad4912655d959739785fb14b734d430b5b396e244b59b9cf2b0b58fcd45a94a9ac5c9a8a12fc8934d6b291c62bcbb38d2238d3b2f61d6499ac6b690ea5853e6aa68b3a0a8c2d4d65b87ca66a92dd56bf26aa0bde3e18a538f661922a514e5595e5ab544aa3ea9bb44a97f1116a8896f418d8adc7cf752e5226ca94d494a3eada36c530c6a93e549268fb12aba529ab048fad65e18a5ac7d294beb2d7))))
(br 139
(br 154
(k 6 13 0x59d2f2fd4b1635ed7e97943a5b5d2b186b7d64b093360d6f524d9959ae2aeaccacbb51c2aefb635ecd78f8a59a28d5668671d145edc66b967525593de5727)
(br 147
(k 7 15 0x1aaabdad1b58cab0a58d8a53dd47559476adcc57e7ab3a6651d4155533579558891b2ad33a49b236531555535268ad72ae2ae9bae8d54a67a15247a6cab2ecb3157735795551561a48c3304bb739a2505b3431476199a529765b85499a5aa95472dceda48b762cb32eeae30ca5344cd8889ea95116cb8ca48afb8eb2131a9aaeb3c44b29b273d04baafa2adc759314b5962d5ae873df5595068a2d5db2b)
(br 152
(k 8 18 0x2faa19f269d74305373652b4d2ae5d850a6cd74ad57afada4f6860c132ac4a12556e46d375a55769d944892aed17b2bcc34cebe5bada13a9569aaf5517e669ae4e89d5b8719e49d4d9533b549a1a94335f26089bd9562768b13b4a5a6d14142c14da862fd1f69b540d9a4d34ed8d84ce926cd35555666e5246d6a93acc8cd364b12754da28acac43baa6ed2744c94258b56bac507749a8e5b955515f216e57a8eb14c871d94bf554348e32ecbf58d354aa9)
(br 162
(k 7 14 0xb72d4a951c548a951da662abccd30caf95262aa65bacc2673d57a066ca92d72ae6ca92e31634ccaaa9276c6ce766d6baf94940da737292314c3305ce6c8c52cd5f2b0c32edf2579622bcd12c5aa769034ad69acaa6594d727ab4abce794d0c614bf5d9a22ecd13348bbd96f5ed579592b2ee871f)
(k 8 17 0xb68b52754b5523ea5d3450d49b191b58d7b52e9a2ee99e043f9565aa66a5aa93755543ae95f52cd350e7a17e6998a59a44529292c4a162aa4aeb64769629ead6dad715f9b956a9a3694a2252a862924dd357d38ca5aae9491b38c8f55d434a67b6514aa1dd4c52d488d744d97eabae6689428f8eeb49c755b6941445291298fd34bd9419996a4a6d2ab8b171aa755b1b344ad869e89b1865991f3dc2ada19ab725266b4d4312923d372dd9b3db28e323d5350d37ba9754a69a1c6b9a85034451f316b9a668f942cdaa9432fcb323c9b579da50c4ed554d2544db354a1665593a76a6cb726ea59565b93a47a544e956a56b894e1458a225293a4cd54ed25276d758b59)))))
(br 136
(br 154
(k 6 13 0x2ce62d3d3b1ea5f9a26ba7653cb34ecd7346fb1f2ce5fa8e9fa9699ca42cc8f58cab35cd316ba78a395dd6a6aa82ad4e99d4ece10e67d9ca371a5327)
(br 129
(k 5 8 0x30d3b05fb0e9e5b5ae53e771b4cc2569527599628c15549d315a731)
(br 104
(k 7 15 0x16a2ccb5294b77ac6c59cb37a8f5b6a9f2b11b4a4a5668cd69c7cc293a4c9ea46a9ab694a47c8755eab3b04692a60aad1b4a4e32759a47eb2b684cca795a9eb3d4d1b4a5377a94a38caca6cf5296ab27)
(k 8 21 0x30caf156cd33cb72c4a531419ef54c4a53356e4c54fafa76186669b2678cd28dc655a7f5d3d64e62a549389d335ea5353d49d2a1ae93ac4d9162cdb284c936bf2ecb7256479af3d49d4a29469a4e4797e8fd94319365fab75d5a83c96b1baabe426c2852959caf38c9d2dd9a1ccab274af6099ef515134c9b2566ec31876d15faea9ab6d3c71ceca994a71cc49895e9d93ac59589594e5daac3d4b5959765298a9d23cd74fc5d4bb7acdd554a64e9f149afa7a4ed419f857a775f55d3f95a524ae6e0cd3656f1b4a5378f91b15647a5529274526f6a9dd4b50e346cb76694694bd459cf5a9a93554de4e15552cb58dd255313b2b49d8ab3))))
(br 79
(k 0 0 0x0)
(br 129
(k 8 19 0x30d3116228cb32d54334cb135a9e5295e554a51637b3d8578f74f3d656d517eac946a396a698d534dea4d4d361a62ab2daac94d23d5b51d55629476995b9aa8745035d8a69aa35ba6a8218b5ba3a5f372aab0a7aa88a928a61b1551b3869d355195895cbd67a593d514a2d366eada7e3e467bb430ccf528cf56d3d76d369e4fcf7b594517eb1a9e4dccfa2d34a2abaf7af89b57c9bbd49b8c58fd143155db499e9ed3e8e137313d42fe9eb3b0ea61516ad1c5454a549a651ca5515634d6b862abe619a76726c52d4eaf9ee67a8f4f9d8c3162d74ee831b)
(br 154
(k 8 16 0x5f982f50ab51a9e4691659b0c55b5c566e67bcec61a768f09d5cc2aee695488bb5542eee6f93c8c31fcc52ad4249d6a277556083ca647f28493a76c124eb550566295a2d50619b2bb4acab22ca933e9e2542952a59b54418a695966ab9397b17eab6b873a742952ad59d9a37d0bb33d222ad2b294994a96e5a8956c8a5265166096514a60a4ee7504249af2f33d520b72ad32ba94b735f54168d14ac85ad9cc13dc549825a94abf566aa3dcbfbe9a329)
(br 148
(k 7 17 0x2365b53739d52a5a5ef553454a375d4f4152b29876734cb75eeaa57565556b62bd553d53ba7a4e0a557552bf33c52b34b530c26ea9284995049d7a94a2ad6ab749d438fbe4556ce9f93f5069eada7b531eaae8cd3d4a50b76195e52acc5a9da4ed4a7aaa452afaf98fcaca295552d2b7a85496af512750eca4e96a25659a3543a2aaacd1325aa963ed1)
(br 147
(k 7 16 0xb38a59fac76553cd10cd33cd1a2ac69faa2f9095b65f2bc9734aeca688689669799af9355eaae85996eb3d954faad4ca4a7eae9aa688e37ccec68a9f471aa7ca8f1f0a151ebaaa9a29d8959f26adacd11a2b71aa59bd5551a34551e3f411452965614a59b553768868b55f35912f8d9460a9516831f55e569ea92ed)
(br 149
(k 7 13 0xed29a76df43d68298a5e5f4d34fe9aab2ca1536d34cd1a68d350eb22be8345095468a2a8295629a6d528a3445b94af519e4f562a58a9529ab312ea628952a4d1529aa7ad3ca7a9697a6f45a69da4c4aed3d45a994f3b6831b)
(br 104
(k 6 13 0xab54cb77cbd433df33b02cd9af94ee9b45276a28953353b515f2a528a9919a9dac42ecb37a8a7a6e76d52774111a69a865b952234b296ab12f6a1d159a5549da923fa674d5154b1f)
(br 153
(k 5 11 0x5d6fa3deaa9bc6c334f751cb7a7ab671a6e26f512dd438fbe4ed)
(br 151
(k 7 16 0x9bd14f535cab0a72668a7aa7a46acd4aa3c6c2f65d9b2aaad2a98dd341e4b58db54ed1565da76bd8a6a8aaaafcd92aa52a8a5ab3457e8abb33e36f929ea38d53b5454ed4758d6659d5b545477cd4cadace6ba8e6a9daa09f33f)
(k 8 21 0x17339d7b5141eaf98d9cebea8a98ae74728b5723656cd51694a9ea6aa8aaac6c5a63698d1d3d7c9db4f1457c8c6ab6f9a78f55156353e8f5f059adb5ba3a9ea4d2c2baf97aa7aa2a6246c51636f9a69db3750c1eaed35447deaf98dac65bd370ed354a5304b37a9621da58aa5ae244cf334d93e53da7c6e9a98cfc686cea5ad2a39ee59d853de3e2ce7bc6e9a6a9da06caa54ba6859d9ddb1b3567e4fc469a661d9d472aaa6abaa3aa34f0cd33d5130e36a19436ac7df33b1529b9aa5b55b1ab7b50d3b7c8d74ed4f0a3db59aa7a76f98d93ba2d0419f4313a55addf2a2d645dc76d9ca29ea76d6ebe51541a39311ae7cddd3b9f85b9eeb3a8ef93b69f53))))))))))))))))
(br 129
(br 140
(br 142
(k 7 15 0xd199d05631ab351356a9573d2b29eda46448b9a92a4088f588b117e40a654d629a223ea19f3352b33d4ad3b1a6d15a8b52b4c542d14b48d123c81a28af55aa45158a688c524ccf4ed526ad445a9456298655b649da3e99aa22d53353d1f3166a50d1747c54ccca5cd556c1)
(k 8 16 0x57541354acb0c2b36bab8c5a38a098a9d365ce59cb3d055947c5a9865998a6a96347579a3450d953586679aa60bd42d551306b251d1b505ae13a64a9eac9aa60b5e9a28eac94f27d3a51d6a28cb32d5b2c33468a13a54afcd9162a0ad4a6b05eb370c3a7975314b56b8c9354bf2d45a92a5f98aaf3445056b27d594e96a6cb0e8a5454f5649f2a2a7afc5fad4d92a4c17accc5a9aa6095219e91314a1a3ec92a68a4dc52e9eacd74568a32cc9f4e8815ad14514a3baa96d93058610e5f9669d1594c922b52a4549865a966d9305ae18652d455fa74a93646a9b24fb05eb351ae574d99a89aa8eafd8ca8d645aa96d79b8a7d1d4d24e36564accdd43a29a33d06aab34d4f6d23d53da885aa86d5c08a8d5d4708f346c62c4d14f5a6a8cdc9bc6d33a28aba66a5b042beb2a5a8e6cd166b3b))
(br 136
(k 8 14 0x535415453d2ae5650d6690d5754953541a7a772b186a7a765455f33637370c3ac8b0a1b4da7ccc8d9669faae4f549314cd2aec10756098b513665627e57956cd364c114a60ac262d4666334aaa7aabb04d92be99d3d514ae771d1ae3353d9bc5c555369b9a61a49d2658a46d3f28f0b34d373159a45d2b55c4e956baacaaac2d6d2aad3ae836b15b33123a4ad334ed3d47549608a9cc51d4ec8ea774b6c88bcc6ba18ab0c76a335)
(br 139
(k 8 16 0x35545504274af4fdae2a559ada3ea18c158454982abac2bf47c66982acd0e3b3346c3156646cc55ed0bb391d53549274cd3655351569a18a2aacc542e3f2f0cd1b35d5a6c6556b208b58d0dea2b75fa2cdca5aaea29456b966516866c8858e6ad8ab6195e4dafc275866c982d7182579af4399885d9cd72ccd98d8b9c2c9b2cd439798b514d39bcf46ca66ae9334f55d2ba9998264d0cd355a7e141b1a66a1b3461aaa629935d1826199369366a6ab897dec9fa7aa0952911fc3255369366362f62453f27616629a6bf2fe5d4f7ada5e9b50cf52d26c9633da286ca8ac516252a8a534ed6098a64d0c55a7e8da8ad39bcc42c31d4cab25482fc8347cad55c74f55655b4c53760899325592d6ba2629d584ab2969e9ae7aa63376c8f75652f4dca196b4b04ea65594896a54afe8b35)
(br 141
(br 158
(k 6 18 0xd753c4dbdd2f1af475541371d3d56d346d2ae91da493252966b527469869346d20cf85d3d2f4fcd3a493b450a5a4b34a7a8a66cdca08993b712b497da4d445553f30d474daa2a0a6ed9)
(k 8 18 0x15f69a7cbd514ad3f05f98a67a94c3a6a9264d149bb5c64b34a7a7e4394f4feca137a2a7eb4aaaa8d94b130455545b499ec9978cd15d5f99e61be4aeac4c12a253936c9a98b4d547c9935d9d848b35511f345554c11865398a60b6454aa24db24a2aa269cde9a18a4da5ec15449ba9b4576cc4ba96aa28a8cdd865144d9665fcbd2b2faa396264cdd9a2a3376b8a6aaaa8d3c69aa3379d9450d74de8aa91f25895264b34d998d0457ece4daa22cf6933551a78a4acc2ad4e6197f4f0b5598c1364ab5454f679797318654582669b34f1693658a61d9e62a09735154f17e76967679f931296bfd454d5056b51433ccd869695ae6262d3cb5cfca696aa2aa3672cf5f9594f0cd36551a7cec9dd05454fdaf1d))
(br 143
(k 8 18 0x86aba6adccaf1512d5438eab2a3a8a69aac4349754e3aa291d324cd51eab0b56c3368a4fd49354566fab4d163b2b0b4a92a534555a28a2cad5517d306a2ab8ecbc1566ad4545535435563b3313f5ed434ceea2d6d2334d73d6ba3d4aca74baaca57aaa44b34c9a890b13fb4db44cab266d44a89a2c9a28c935ca995647b0cb36c8875545dd47a2b3422e8aaf35d5341266a3aa229ab2aaa64d4499a82a9304d34fd5658d3355c62d747ad46a625eb8b2458993653b435d52ab9a741042aa2a5505525454164d368b3117eac9ee564f72b52f2b297a76a2546ea35cf5548c32b27cc74d72a4619af5d5a88b17e354abaca5f7360861a7461d4c61aadb21b2b9dd454956bf0d92a54b2f3dc5797ead9565ad64619aeadaaf41a2cd46198262854d4753662a091a54d44d350c61b57355590d51541545432b27acd6b737)
(br 142
(br 108
(k 6 14 0x14f4bd3e4bd4e5194b95b14d114e95b3c439369599aad13697a56c3136519a247accc116a538cd59a6a2cc9b29d822cd86ab)
(br 96
(k 6 11 0x1329b2fcc30c31f449a6d6a50c9b5789b276d729343589515a566d52a45a49930e6697a9210a9330c9526662265499ac3429e166993f4d91a26c8d99a6a4d552ab)
(br 102
(k 7 13 0x16b555457517e1eec52bd6795966a18af4ed3d5cdaf4517e27ed74bc874da875314aa196a5f95e50d6661c3453cb32bf679d89fa62d72bf4f30c7b59e6635d33a1a3c2a50bb3a664bc698d254cadeeab)
(k 8 15 0xa959c7c943acccd2b15295d0450c9b2ccd74c8f254cd49a966c4cf4409625295aac93625e95d25554f4f22669594a6b92a61a6c7f449f22a73b4cd2f0a52d61b2b26669aad536913b59ebe19f3f16755d4f9fad6164ad3f186abd3e6a2e6a78a4ae6f72bd3f95a458a0b5abcad3b5dda62c69fad4af2eed32b2c5a194926c578f68590299225ae20485b3cbf16a56b4c4092b22d32c54293f2bc4d67e57afccf17ed1256bbb4d534514a569f21327c9122c8a299cd3155a2bf30d4319eb348825699a870d14e814d5324355350cb32ca458a30d4326a40b14d12ccf23dd5328d2f5144d91e578af35d1a4388f52afc5fa8649b4ccf3442bc44a1d7e69aad5351))))
(k 7 13 0x187412a2b0a773d27a69a826198b450b3d1682cd12f51d569f873d3c52cbc5398b472833fa2cc4544b53058613a5355351574b4b0662151618c54dd4b529a35914aa096b692a45794a54b268a28ac928aa566c34f5)))))))
(br 153
(br 134
(br 162
(k 7 14 0x82a9aa3da482a9aa3aa53529aa3a6af917e51a648b946c91369aa969faaaa1cbd2b504474ed534a8d04d1b494d1daa1a9b2f505529a9414ad32264a930543335931f0a5c5d377683365ea89a6b5d9cf74dc64c7cb782a6b49)
(br 102
(k 7 14 0x285927c953753150520a53ed25a8b5296fa22260da4b5b6885446ba294c552ec3290af3e4f254a862af692d652b0c74aba861835794d545a4c128ca93e63a47547579422dcc12bca1414a7a6e6bbe6235116a5797e5b992a88c92d505546234112b2ae3aaaadaaea5e3e68264c7c5756d5462264ac2444448ba42a0af9326eaaa98349)
(k 8 18 0x5760aaa905354b5b4ca42ac9f55e0a5f9ee51d345aaaaa1a9694cbc94a2295aab471aa4fa5f5f105525474bd83355442374947d573e48faaf414a5355494d27d114a48fcd5824d5294456a1ab1f3e49f52ea2d7152a896e2527caa48f93ea59f3514d5aea51ae94932aaa828884ca54a352d2f505354a56a29f1f27d2ba8847e9f052929a9329560b0c6284fb54c90d54c992952524cc1582505293e5055494aa8cc45b5296096a9aaaaa6a861dca93e6a2305352d55150f0218a5f96e5ada494905b4b0462c9fa7acea1a567cd46ae14d55553690d15a8af35d53510ed1a6d2c18f8a8a6ea0ad44cb06231d)))
(br 104
(br 102
(k 7 13 0x3642fce39d9eb295053d145a09493d6531749c9597f0b052ab495addb29dc747a9278294a4dd6e26c95564a5274795f8a7a831d14b3d1f5295a8ab275054a5831114546d375b91e34c8f4dd4616e9723ca3274a52a57e1a654aa31d2a254d051153c35c9d571f)
(k 8 16 0x15109325e3e9d906889c6b516ad9156c10b5a49b28883ca0a9794640b643656a60c463a316e31ee60d3ca2aaa7bd6e769b0ab24cd526a2a489a2afc4dd1b82a8a9a9aa4ab049d9ceb58e91d4d455a6abb15673ad64e912228f91d4d51126c7d2755654937159274a3559271f1371746d29445764d51746d11475292a57e5a4bf47c55926544bf26d372a6c260c753d4a48ea7a94c456a2868fa4eb526e8ba4e8fa3aa958bd450e3e938b59e88f93685afcad2dcb59a8b5534a494693d165211f3d6b2175f2b54a455a3694aa63a8891108525e0a4ad1f519eeb72b5b2a5))
(br 84
(br 154
(k 6 14 0x47d4b4a4a29458fa2e71abc2dd2f3e5578caa2508bf8b94554e3ed70d739d2b858ab305458f9c72709b35e32a88af464c135e3f3b11f574a55457e27d531a55160bd436576514b55f945629831d)
(k 8 18 0x13b2569d97ea49af4d4dc738af39d627a8c92c5554de9a3d4a5515554ddf31715ba28f7ae8d73d6d2aa8316aa56b34b552c2fd5e73d142fd45a496ad719a5dbd62f291ae8b866a625dd5498c6e92ab9ce9dd0438e5238d455568276c9c525294c5ae39d7e0c5216baaaa8a73ca69ea192795c2c3d45de7e53c9ba4d15375063693c142bccda4a6e938f94153b1f282aaa9bd366224eaaa76cd26293a8a95abc6296a4ed27aa93f4be8ad7a0c7c3d5416b9b28f8d39b8b7336864d86bacf5528ab5aa6419571f23e7aa7673aaf4f1aea7937371ae4daa3439f86ba6ea1a3ecd2dc6caedf230451b14d92948fb34bf2965597e53abc7aa6e571d0948af256fb49ae9222925b94955daf5da0aa29d873ca4915068a28a5b93e71a8662abe0a4155d544c17a9458e93b35cc97c91d23aaf3d65719))
(br 79
(br 140
(k 6 12 0x4191ec335cc511d35e2220d5e498d335deab54ec35d5e2d5ea73a774513a3e56a5b89d5d9ae62d4423ac59a8c59595ad91ae26cd79a8d5445294d656c1)
(br 133
(k 6 10 0x39c94aaa3662e2d4b7305299ab5c7ca7e8ba6c7ca9c94a9273d0c304d3a98a530d3a5591d4d652a29cf2b)
(br 139
(k 7 17 0xc5156c30ab578b7284af16c6b2ad8630c7b3154a30c55b05ea8318a6995e619dcbb18a61a3c305ea57a92336ae252c1156cd29257d16b618a5896ec13354595a6caf98aa19a64c53d5151d182f519a5aa7b114dcdc5896e9b834d625b95ecd30c94932b51aac14da964e8b52dcd634d56d71b25149d4fd7655936569434d49b5a89b5b9627b8aba229b2359ae3)
(k 8 20 0x15d94cfd3554426e41aa2b6a876b4d93755ce75d8e755a76286cd1a657b0cb7162bb7c94f4eea61766295ad924455a76c19ac741774f35d434de3a1ceabd3ca5c45059ac9c59c7d354d31aac550c66982629ab512a3618e951768c3354d32cf2726d4354ca19e8c13155349cd5988b6a7f113d4e7a084dd693e622cd18a98a3ad93069a304a5a82c31564d9c6cd1856096b69366ba53d274c4c1316923d46c98b1d9a8c15753594829ece3ea6ea198ad915ea7b9e8b2b))))
(br 124
(br 90
(k 7 16 0x9b12742ca8d0d1947855c5d0b46537444aaa6b1f358a29ae5626f1d45d1b285c62748ca52791ea50a228f9ad55419114eca14db0c45d5e619429d91d46dea4753788b4c365612bd3b8e93b8da168891d5551b8fb342ab358fa32d5)
(k 8 17 0x828aa35c8f42d3b46d4a6ab0cd320a2bcd71ac57c144da16a3618a753c9b5d8f5588d74c56e325ee15e52b24d315ea3a7695a2285a628d8978fb0cb735ea29d0af649324652b4c51735c53d356192640bd4e72333b42d3a2767395ec348d144d88f25c9b12a8daac9393685a8d865388da0ac95795a12e409465093ac313655a16d75b850a36e350c9314256a3c8ea2257a36a711142c8faf8de93a6d76d90f524d62558ab568ab156d95b9a6ab8d74ad5e2b557256af4ee3a828b734c699565bd3cafa832b4de364acd7555574ee1613a4aabca5ad257d277aac44f52a3e962b72a257d379ea96222ac55a56b714f55a56a4a772750e3ecd))
(br 168
(k 0 0 0x0)
(br 154
(k 8 17 0x719aa445194751fba9194ea55292ac1ae9da3e34b252a7aaf222ea19c695ac8d78c8aca228ca552294d74719eea5847c9bacaaa38e9ec325671c9cd7182f52333b4aa3ad912a7a83548d8ca9247d3f4c992956094a2eca5105a4a32954882ee2e828c329cc92b4bb3063e3dd758ca54b76cd1435ca14c899465b2b50e761a4e529ae49cd74ecf5ae9194a4c923264c7c7b96a82d248ccecf5a284eb0cc52ecb512f52d866296e5dc5db281)
(br 64
(k 7 14 0x18711464f52227a91f8eb34669ea2b3755a63ab52a6529ce4da927ad145a98a539ea52b64939ae2fced354997a9ee222aab0c50b5c6bc74a1a228ca4e94bd56a2444c522619ae52c7c6197664b9c2757e5aa4ef5a292b50ce310a5aaea529414a4b15155aa6d24629a62ae571f2824694549e52f5252a48a12c529ae9ea5ac459a11ba0a228ea9a4454ac324cc5324b72edb317)
(br 159
(k 6 10 0x1313d4a2c748ea6f4f09bad9b22dcd3524d96b9c68f8c534e6e39d573d476cc4669eb411365b98b1123e71a871d3652b17)
(k 8 18 0x54cd546ebb3118a316b27a94b98d3485a4f3d18a649b246d4d669eb4114934e1745159609b27a94142e8b19162468af5846f46d325b91f39e8a5299b1d1ae4898a7a8ed56579444c5325194a9327b8851ae8ea4f5513ac5093275374da4ea4a32f52b27a899356622dd4b2354949cc5888c33d4d54f4af8c8b738e3a956089b17661a929123e739ea9d2145dab2629824995951c9d47c935891a4c89b64a545d9864d92aa5292e323ea4ade8a4454114a62a52a0aaaa2dc44994547d376489b4dd6f5d18a5b9a693d244449b5291f2dca164a545699225ce326caf589b447d928eaad9a30c4aabcad14abb2168caac66addb31705b926aad05198b90b2b2a0c5d3245dda464d9315274accd888f547ce755ca1a3e34eb28c98a66a8a2c479b4cae3ab5))))))))))
(br 141
(br 134
(k 8 17 0x2455534c89a9e66d05490d72daa894a48c4ed34d20aa08c57694a544c55050b4c992a4d14b496a7c99a3354fa49511525b992cda08296d22a52264c4d4953e9a524aa8b7a4932c15d4cd19abaad63a57cc92be69aa264d946993264c7c60cf7416bea8d268b372262bc5499313a6913a099a304a5d45418e8f9314a92828ba8eaf0c92a54a66c7e8b2b18a2277b0818e99252da55209d2a57e4caba7bd3c89cfc6aaca7bd247ba26b3a6f4d1ab4b608a11aac11f252aa49d536a253d4145c549b4559525094a91668a6a2ea0a4caf5268b311315544d91a8598a4aaab49324504c9899ae52aaaa49555263a29662a9b48bad24a15056a2d36d3154b1674dd277327e8998a2a59e559862a57652993650bdd9d522ecc9306163254162c7c475222fcbb24cd75498a5a9827c99349a291f28452a8e7cd25413259b2f)
(br 139
(br 108
(k 6 11 0x9bd14186b335e5e2dd4550656314b79bc743e4d74ae8a8e8b335d2b4de9aa0993312629fc44282a2a6e772ccd15b8599a31d584c95064f3d)
(k 8 19 0x245373d49e9eb7b3dca48a5afaaaac2a4993279e8aead33d53497d2495b26624c459c9d493465262434eab694a434cb7b4d263ac126e95969988294932dcd38e99369a4829a44963474adea98da54994931ae86ba6f5d47555a0aa48ea8240a225898a64854d6cd35ad534bc88d05474fc949933dbd94909330df2a4952629495894b310f9aed04636931d4f522cd0d759e4e628939eea5a7f692da95d765226e95a536926f758e85792688d7569476821e499444cd0a593accd19ead4bcad2949f22166297d5564e69aa7675ad3f58c2fcb33dece97d2c69cac4f6175b4dc325ee4dd2f4fe3b5fa48b352d6b4fc9b5fd6315f8e9f264a7b3756c5f98a69a6f654984e952bf2c4cd4bcaacf454cc54b1c695c9d372ca76d7dea1af672d29ea822cca92dcc55054b94d6c2ba96599a6a38b1316b6a0cad5f45))
(br 104
(br 142
(k 7 13 0x4ed4916b110cd416924fcb73353d296aaa0a9ad92aa5353d4ad136c93d4ad9b810f95a93226f555053d6cdd49e8979794954e4e3d54f2fe562e24ccf52b4becf512a29396e2a4c1336765a89dd7cd353d374993d4acc1cdc66c9db345)
(k 8 19 0x54d9d13d0af25868e8f947a89a65dcb15bcecb993b2eecea7a265463f2f1ea9d983a4a9e1eaf94fcc95253ba8cdc6c9375467664a8e14a64d4d478fc9c2ecb72c4a52d5ea1aa52da676166f551cb5294b72c527a4951a699a16f056c9933d0f5609495a94a6ca260da5ad254d3659a13652ad4cd93c44364b5514a79d9458987cd154d48c64aaa9a554cd1325b9aaa6bd4aaa929faa6b3a273b16f1f27658936d352c7aa928fc9d19a293b56d2b2f6a28932a56acd44eba11353cd39d9069b13a1a5525abd45148241a22a5b4ca46c8a929a4ab646c9a438ca72fd134dcf79dd153611f525665ac9c5ac4d2223e94acc892d4d91664a96aa923ea4a22ab16a4a952b7155226f64796aa2ac59b41))
(br 124
(br 108
(k 7 16 0x2ec992acb3334cf30cb749d4f56c5b966619333719a679865b8cf30ca7958c329a9594eb4ade6f1d0ad529262ccaf6788749d9229d2752d764dd276184eb35375bcc45796a24eaf1474da4eb36695a16656b356e15acd2bd27649272dd764158741095a6aab11)
(br 90
(k 7 13 0x17e9bd453b2775d2bb194bc4eea3551ea668bf54d3b4fd4b336bb29152a999a0b340952cdaea574115ea7acea4a7e49a52aaa5e1a769546762dd553366f1d19aa49261eebf29d372ce763544aa64b1294b7579474a5eb45)
(k 8 18 0x1295051126ebd96e42b1b313d43f9050c382aba2aab485354a589da6cc4176b591f195f966f54751117e61a0aa548d45550fe33cab2fcf5295221eb4d1eb294755529541326d2283274ed3126293ad2f5aeaa440a8e2e9ea262bf498af2ac6330cbb6a885a62a3afcd1b554a155a38de4994a6496eaf0a751d7e9bcec9ba96264ab4dcb75fbd5524c4b70fa2de6224cc92951e59abc4fe6e59a565daa6988d52ce5297bd4a08bf24e329b9673b4e84bcf759b3cbb1664d9eeb729457b250b4514f98931a0a769589759e5ea392b51c8393895214c94c4ab2ba98a828eab4b126295a3aa9368b110a9baba24cb17acc4ba91aa893f51d37aed046196705262a4aa31d295220af98aaa3d54747d3d674ec94a7651e5ebf15b51d4a428935056f3715e4294b2b1265792b428f524d4748ace8acd)))
(br 149
(br 84
(k 7 14 0xb50a73168a5aa1c64a6c912948e9414764e6694a5a92f4dd27a2d2451d2747541a2922598c94758a52abc28e5bd155e2cd4a5a9414a4a52d59a28b41324ed2964f1f252489da5aa84262b1474ed609292d59a52bd4295476698a51592d9)
(k 8 18 0x14d296a396f4924f3d27a2663a951413064e222a6a54c198ada898994f54d465497a94d46549505235d5d44f5136095d3554948d446798a244c5579ea19258922f78fa92264a6a83192334907f5252f3151f429864eb24a54ad145596e4aa8a1b44ad159218b7b5154152e52cd14a5784eb35134f56e2859e5388329d56534f55152ad90954e9494a59a1171f3d68a16e539568b285b281292a99327aa7aa29da59c4c90ec51f63ab518a529ea18a6ada44bdea4298a6ad25194a58253541464994a4f74e88115e7aa6457ca457c646195e93d268a27b2715f4515e94c7459d86f55a9115051d2c4b7294b55145aa8aa0a97296685298a4da9640c744092b4d464b5a8e5bd0493c45b2b3))
(br 159
(br 84
(k 8 20 0x2caaea9aa997fb88a52057f5c499326a31f30671a5f5523f490a49936554e3f4f56ca8a93371b25f9925b9695ecb538c9b5854936555938913666e4dcb72d555a78314c92fd5f1f4dd2fa28af49cb79d8314d36924555364b511f2bd3b3648a97d15ae314ad5d53b54435aaa97a77452775d0d928502b566d04b99ae282a896e6bcee262ccd72fece59cd754527a78a09b25aa9e49daced17e6bade6f1d28aaea969794540945589672d2b73345b99ad98e891334d92cb4552847c87a0d155157593310b2a9aaf26d5b35ca54c458bd51db499a59ca489b2deb616f1f59c9ba7c148fa77414be8a5756b29)
(k 7 14 0xc548d14a118a5bb0424e4da459a5b891a2947444b760d2407dcca92c1a284d9263eb04cf36a8213649b04c54893a99131337324f531534c547522791329ea6219f274dcd78e95588a9a2658a26288e656d14a56cf4a12756e49d4735c4e942b7a0b6426c7d35d496095d4e99aa5a83290ab294bb3564e49893295362658ab5))
(br 174
(k 7 12 0x4c5052f74129e938ff2914f26e52afad69da6e82d14a09eab514b6089eded9a4c488a7aa3c9d22a297b5a5457b8335034119b113556a2aab0d054511189862c7d7e66a967bcc48fa4f3b1ef294f6a6b3)
(br 89
(k 8 15 0xaa922a8cecaa9278fd155b18293aa22ca992a68a2a59a2951d6ccc4596631151c47e7628a5d9aa5895b1315a5ac7e4e49cb77ba8f4106baa6d2c684d94aa696f8d51ca96696a47cb726d4759497decf723f27a2ca425d55505365baa33d23a5ed474dd2723aa6a8282da5525ed4d544b3a9a97a7b691ea4292a91608b131493aea9ea837b26e6ba8e4f54793a459a414992049ea0a2649326cd7978b749cc59bc748ed05b220aa5d7d5b276a9ab6b8c7d314f452d7361d65b6aa2546be295871fcc333c9bbdcbc2aecea5aa6afac22dca5b29ab2715e8c9866b96754c9b35e5ea5a4f29a294d505291aea2df494dacaf23e97a4d472ddee09b499566792725d414dd331d127a2a8f2923a94a7b110d74de3a88a5253a944c94a409423cb556b49)
(k 7 16 0x1b3555345f9ae2ce98da4cd5469e938bf35e5e5a4d99bc75192769b8cd5452f1b25fa9f378ec142ca85d9e763240fd4a69d96624bc5b9a7378e9655cd511c667cbc9dc7d4f56c8c936a7cde0b451679d8d797a6e8cad426f1d416d25552754eeb4113b35d530b1b38e333696a9d3c5ed0bb39af2f2cea7aaaa9967a5c9e8b29)))))))))
(br 147
(br 154
(br 162
(k 8 17 0x59d735e551a48d14c94f7ca4439eea5069697aa45692aa88e32bce7546b25253b2bd3254b044ca6e95a9e2cd5a23582d914f565615cce3304b5a48e36ca761dd734c4d95065673c2c364ad39e9e98c1433d32549922a4c97386b18aa93445d94ab36c8d92eca97a8e754e5313192be8d9af9ce85a8eabad6a494139d57565499592ba5c5c9d956a3b0695951566e62cf2b4ef262a5490b2aa373a9a6ea4d66ea2e6bb2ccb9ded2b4deaf1f)
(br 186
(k 7 11 0x2cc791cea318a59a446ba9e8fa6f572b254d315f56148dec47d57a9a6e71ac2a929271942578b9d4ccfcdc62b55614891f39ca12cca94e859a74a9abd448f9ce2bca995711524e747ef623ed523f535848fcdc8595ee3ab86a957591665595e991aa4cd2522c115ea48d55853738ca9a6e71ac35926e71ac3793c91f38c71abc52a85322ac509732ae3f5323ed538c88d85f2204f92aca5264e358552b5)
(br 168
(k 7 13 0x9ba22f956488a64d2d24c51325685da3ce32ad664dcc54f8bb68b648face6ba5e4bec21326bc4e6e174af57499559c6a9132aca922cc9f6c99254b043155f64932548a9304c527cd12cdb29d0e3304ed35d37b38a9dcce34dd5fac8d74755f364b34de7a54d5f4dd6182a5f5706ac76fa71ace474e7a9ac29b959364e72be2654d135f5378f9132cc4dbe622b5)
(br 174
(k 8 14 0x35c912b4c3157a79ae718e32ae56a1256b9cec6b9c695b64e71835aee6a7aaabc9b12b57915a7be26fa324f9264d12ccc12d5aa53cd194862ae65996b6b4ecf79bc7c52e6e304d1719aa52d83948739c657b3cd71229fb047395eb526e7195ed9c48be91ad92a46ca7b314a6d61524097646b645cef685a57a14fec313226505554fd4755ec22d4c96aab255e525cd5f55dc71714641592699a28983ca527f19294d5d825845cd81b09a460db471cc5b25e589313533e56133d22264f9624d93024cca56b11)
(k 8 17 0x15932529055132649b5c627ca129daa47e5255dec47c739b94b564c926d3d6a91142cad2bdc6414ad4dd1f94d5c559aa264da30c7b354aa9114a628a55088b9cd326083de3e89a57531f24fa5659cdc489ea7cd84aa92a64b8cda35d4b44cb34acc1262bcaaa59b8ca4aaabccdc2952a4fa2e59a57612a92b2b55f1b42a9a27bac28f11a5295a5991e4a9222ec47accdb3722e5992a45cb336b8c6097664aaf022aa9894bacb8c7c966a59564fa573722695d8453852aecb7304f79b8649b5562cc8ba54599b5c781d2b6427cd255d3294992302c930c5395a579569545c7bacc8595aa7a5653a6e9f345b29d252718f526d3a55864a0a6d1c6b09541551e1b499719578116e569a29d6caa4354f2a492a4ca222cd1147e5229c9d254a79ae4da5689d4c4c94ae30bb2b51e88a3e89cdc21cbb89d85b2b5)))))
(br 139
(br 108
(k 7 14 0xf932471d6454d7d38d612b4bb326ba17657c4cab35ce35fca3aa72ba2d042dce315e55b0cbb7c8959ae47956a52eeb22dcbba08a5515933d1025153d64c644fee66b94554e862acaf958b70a55591eb32edc71d0bba0a6311)
(br 162
(k 7 16 0x55a636b1c655adcbb4bc4cd64ad3b4a51af471064af3625677a5898b5f1362d7faf9a7571eeac9a6ba919335555f6868585d966699874335e9654d5795d242b49d4fd9a689da6a84eb55763b582f5296959362632b50cb37b9560ee4d91f132cd76a3abc52d8a68982649863246199257d2d3154d57958d1304c930caba1a163e576e7)
(k 8 17 0x6bb0ca1aecb7314368fe3c922732cc5ba229f25259bdc29254eb27cd74f5a08f95a63a2c35d564f58c85994a68aac9d28468b567a3d51d35d5d9484f586a13d5c6b5089d76528c8bea8e5b99271d76828eaa429359356ba2935d76992aa8c4ad2d51aaa5d24a4a637d2dc55a92ed2aa6bad2aed644d95e55b267a354f58c8b3d254b4fe22292d5166ab38e3a27f1d4f49eaaa5aa3b691ae89d7652c10f54c6baaaa3a4751e192852847babcf50b1acf2e4aad66894a479aeb3a7f11559553d4becf5114e89e95a7a8a3bd557b4d0c88b5c9ec4d5d948a12574955c55bd43d69252c45c6cd)))
(br 149
(br 158
(k 6 11 0x165b9afaa0abe55d9c334a54a93e7ca84509cf311825a99a5ad4b6c9515a559504d9b3852a825bab2e31b2a4962ab35566564cd3e4d9a1c74334c93668313)
(br 162
(k 8 24 0xb52bc5995a52952628b4ab36750cc52ccf92a55e408a5584cd19e66d6551ab85bd95575669268867982f752d59738f719b6b565b31d071c6569b399aa4aa218257a9ce3ac9ef3b0a733d4b606ae9d9a2a48c16cd4c739596c833cc930d3b366d668d9cb59ce7b9a2a5acc429b2a5b1633412b22aeaeb0651ac4699b2f752f16344c1354af30d665f4a952d8b474c42d2a494b652935355e3a524f79d919a39da68d192cd67576b264cf728e6a9da648d5314b35d6b33f186e72d2ba8d519b75ac992d1a0c7c31682c0ad2ac8a5325598fac29d96b584c16c8b1565cea4aaf0b0d52ccb496a54992e72bcb3966f516e4d9666198a57b6682ab941a987395e6cd06b313)
(k 8 20 0x19a60bd49fd7414788bd53ba89b2aec642d62361051d57359c62ac6093252b8d66f52bea3ab29f9c6b0d7623490c9464d92a4911b254992cd4a82c90a50a6e71d251905bb34a74093657b64a92656a56599524cd2a4c9ba864aeb8b38c8c99337b295323264cdd61629136a847da668ad2b519e6aa2668d447195a4488faad372bdf2a4b34d97a8564a15252ab52a454d45db4123e6a9a2b4aa62bd1f5a6b23de9230ccf354c516ad1a8937344ab549755a4b4d25512a58223f4155d434ecabab2a1d249dd84ac85b94a51952c52ccc1a4cdcaf2a2a09524fca52ce92ab292e36694114ba89ee60d4ce30c5aca83376cc7466982a89aa6c96b3d55150c5253f889ee2553f85ab2ab223532ca7ab8c85a82d5ae8c1545db31)))
(br 137
(k 8 16 0x12aba96a628d982aaa7a9ab4119a5a9ae60ca52f2ca6aa225960aaacc45696b7a96b2dce7265374511660aa2364366b2bb334b52c4a915a669372edb25a95271adc4db268228b413655d4be3229619ef555d1fb3d144da6ec10b5b2a3f5d9485ad06222cd439eb44576a6579aa6c9c626e71adced1a2c9a09414bd5357c58573a0aa6afa5eacdec2f26cd055957d2f5de6c54c2e8a4bd4b42cc99e898982aeaaa9f346233f)
(br 140
(k 8 21 0x1598e8d330eea6abe53d050d592bdae599766498630dce9da745890a9108126c91265472c5a67b93a3555eb57cd14bea225ba8e20ab6a7a5ac872ecb330ce750d3ba2a749b93ba29aab51454eb25f351252a0aea505474ed377c87cd14a2a55052d59e1625aa76b76b91d3b5295d54151d8a51592a91752d54b6a9569494ba29293254754b044a5112ed6aa28912cb2951d521a661a229d2b46b96ea3aa4579768f92942a22b513ab2952c97cd7464966d91826c94b5ad4709d23c832d4ab444d9b3a9c739b2214ab3654e41d0ca396750d47a2a771f1526c956e3439452d51113b53e8b49364b9ad631653dae6e50547a1d753613f452ac9d10abb2b2c12d522d1)
(br 136
(k 8 15 0xbb26c2eea655696b5cdccbb5c364b5546824ee52254cd3655d596622ad594c5550bba0d85299f89fd6454d65a8a6294c15551c7679b83d52238d292ad6250846a3a812852a628ab52b34254857195694b04628fea9a6e60a5255936b5a4acc6cac218337ac8b51b24eb36823044e96b5d948aaa3a94abab516ac1a4b4415ecd54454e3f5da0a7e9d8b0d74e3a4855aa6acadab2b34d9296629b8b4a973716966d25755463af9)
(br 133
(k 7 14 0x32448d04b3a9660c74a294a97ca4505ae1b258d169e7194253e520cd42d94a2b6662a4842d145d95a419869da746bb34a19e97353d47365414ec9dca5498fbe4b2a92649b25151d50583525635ad3619a5a99e6096ea9718a0a52a2aa63f3f09d3651e2dcc12acd9718a0a5252a1477538334c9a9d04a4ca63ed1)
(br 142
(br 124
(k 7 14 0xd3286b495e9fa762ae3e9ba52b50b55a69235eae57a764fd494ee3ea18aba891fbab34558d335ca53354394aa450d4fa9a7e50dc654c61b8eb22dd57156a5d666e38d379eb641b240ad4af2a4a7a8671a7bb14293b524bb151b9d0ce3344afce962152b72c46c8dac32d5321c7434f6ea2bcb52a6c345)
(k 8 20 0x2ed1652c956995f450f540a8ac495751364ad0812d6c252a3e2e95acd0abb39eeb7252a8956c111f4ed9a5a9322151f3d53b6093ba28a59c7595052f50d3b514c16c93b2ad5f52ea2204a92acb12bc2b4af6690a5ada49926e265c65ba765595ed91ce7ba7657d142aefa5bab2c115960b5452dc62ee8a609aa5596f51a4acc4d8d63055616a6ca6c8f5da762048b2ed370e3545534a4d73549552a82ac9834b2aca29aa94982a0ceca2982949566adac71956b75995150c5cd05556869d94fb5d145dad6a5937372d2a1a9266949a2ca5533f1ea73a7a5248d2cc559625b94aa90ab4ecd38f9ceb5a29592b48f9665bd24ac9e4a4a6455aa6a24f551514e35242ae3e5a9ce71d64b5ca5820d3491165454955c7ca893f3b669670b552b8cac8ada0a96aad4c4c95b3715a4ca97451455593d2d5c69bb05b2d1))
(k 8 15 0x2a657d045da77452caa0abaa2ca41ecab2ec3d5165597741a99aa9d8564d5a9acf7b27eb3aba9bcee8a14a5d95ead3d652b32762b567490b12d4a9aeacaaa8692a6ea4c9aa648992c422d6f414eca9aba9dd1c5ba8f650ad82aea4c9635913b264b1ac966d5324a5a2a922ab69274bf9565a686abd14ab99b5d94b444dcd9ac8f52dacd3655da9a8e1eb7d061dad47828cd2aebb5318bae9eb371569b8bb2acb3326a25ab568254553324af35676a48b290acd5244ed4f4159a6a94f5ad7652f9)))))))))
(br 140
(k 8 18 0x264d9325434a4a2c7d5125255a82a3aa22828d19e99116b132464a5267be68b2b4f52f0b32d74516ba2cd4f99b8b5936b9d5e2e16b374a4d918a57912314cf4884f96e7338cab2cd4f608852bd6a6cd16564a65e315731b32b19ea798b2f29e4fcde9615671cad3da8c7457571a683668aa5aa254c742c68aa5902545934d0b3a2a97419594b50c2bece344c12feaea5a9e39e87459488f50e7a2bcd919245a8218a912dcc173aca2dcb36cd166b130a928aa5cd5513e66e97a26d7)
(br 168
(br 136
(k 6 13 0x1534dc53d776695e314cd3048b89c34b9a6e5d9ea9d956b321aa6a7a9b8c1334c5364c9898a0982d2ad6b2c355da79ea9dcac9d9eb350bf35d56256b531495a6ac125662982a4b361a4f6a71d)
(br 134
(k 8 20 0xaf9fc4d5355d4915356d4f345223456a60a8a5242fcd325d2254d6b3dcc52fd5254d6a598bf558b52cd831d16a458b535556adb5c2eee6adabc85a82476eac4982cd141537666266a56eb3139fc7c2666aaf857ad5570e747caf5a89b2bd5276cfc2be7ea5b063a3042a5daac9833f2b357898579833f5059a1325799ea534c4c9dab52b2b495e52b149d28257b34c11daa0a8ea9a29872b27e27f133365661cdca5936a1953515654d5599f862a6a2ad4aa9334c12beb5a8eaccfd45958e7526164fe6f31)
(br 137
(k 7 19 0x4f966a6a6ea099254cac58460cdce35488f2568fcdcd7514c1598c15153f351225da822cd574ec7d95b44504d75668a9e85ce774527aa1d4ce38e9453055338c6baaa71cbe6a2f6a197e7baae5bae6bb0d7bf97eb9cec2a6835b2af0b1975fb3645ae75314a64dbe3e26aa92ba9ad4c9aacb459893d4c4bf0f52bcb331682abae698d156f959354ed2bb0931165364f5a0cae6f3f)
(k 8 19 0x35d4f0ab54e8671aceaba773f05f5737cabb53989aa97a86a08ab55c4eefaa0d4c5aa76d59a89aa5ea0d4c978faab50caf599a2564c91735ad5955c74b9a773511d4c55617e69aadae475359dd4c5d96a6895659b567e364d5234995246b99a6097657bdc529766a88d2b4a5354995267ed132428246a1cc92bd76a990535e86193059d99b54d75adaa68b1f14a669ae5995b2ec8b9fcdc7c8514f99fb3682505599a9312a4a57a9862762fcd3a28e7b0a04628c52bd9a5f9ccc1097b651f524af2a59a609a6ab38c44916d52b27696615640a77732ce7cda5913b5592d6ac9db41a28bf304b33453b719492051f2fcb3345ab3f8ecac35531a79c6a196957d419591d4c4294c954ab34554d4123aa9aae28264aa68acd8fa5f0b))))
(br 162
(br 133
(k 7 15 0x2866297ecd4ed4939ca79c657d55524d9a1c750d14aa49cf314bc4f4e7a197e4d6b71718a98a3a9a88b98262cbd31475b29d84fb069ecbeaf130a551d59b4b0eaa99a60d53a090544d5514a66a26bfc99795b58553c66ece8bc4e9a53d592b6a7d04364c9a7d56aea1c7c17d2fb4a3e9d84d922aca8f416c89b276bf4f5cea4aaf2b)
(br 143
(k 8 19 0x12b116ad982869665bdb42bcc9294b395b153711d95a62949aed31633457654d4f4bef656549324d9304b7ad891564d9306573513545ab634e57431a29acec2b5735b8c550d7351d5e51d73b19a654d65475416b8b763d53a797553dce5ccd32ce2dc35ec6a4aa6eb7b0af35e0aac962475295355966d0d5619b433584dda69ad8d6d2fe9a8c52fcb789dec6cda66c992506f6b68d93266b7316e9aadb531373dd1617caf44d6f435d857ca4324913b4ab35ef660cd9b6d0469ada4398b470579aea932682177933def26ca53350d99add5530b79a9a662aeb590d33598acd15e73aa66b95954d9b43ad859ce7bfaa464d4d54db45fa8ea4966c5129474d754b4c59ee67ba0b359d93b53d5719353575a09ab6d19252a8ec528e57a92d32f6a6aae43b4b5950e573f)
(br 134
(k 7 13 0x13f39c73a82a5a93170cdb59565da86ada26ab860d7cbb176d31825dcd5ef371697b8b2aa6a0cfe26a7cc457cc54d63a54cab90e59d575dc4cb9d0ce39fcbc3e4a91f369429863046696e45b24a3a9a8ea82accfcd35796d4d5432d44e916b72bcc533cc925ea930dcf2b)
(br 130
(k 5 10 0xbb4ee6ef72dcd315726cd797a6e6356598a6a9d9534d6b713)
(br 137
(k 8 14 0x26eae9da9ea589db4553a1ca4c52b6a98c94a54d59e86a5cc5370ad366ce3e97e599362cc9f08bb3a6259ded4f5b8c93658b2b2ca9d8af4ed326492b45cd114a5bab6b36c86096ae74ed6594cd45a4d15cef613d50ef6bb978a0ae77b9a8a9a82afaca9adee624c5439b8a1c74f51b249ae6b3ab264cd4b39af2f2ca6ccc736282a9a6b31ad8d72beabaab1d4d55b9d856d7b56683675cc7d4c497b15574de573f)
(k 8 22 0x16b2ce7e7cd7cd30b5304d9b5a97352b6a194b15f437b835f06b2dad9b5d58139cd9505352b29ad0d5b9bc5d53034d4b9bbde3aa3cf456ce3ba8ad9c7915f9413e59a5a5559e8e316ea497d3658a9ad6c69d4c569c69ed0def310b5304d99acec7caa662a6a1de2e13655dcd351af4338d171c66baab3b9fcbc9a8f91565bb2489524d3566fa4c6d24d4d3a5a82264b32044d881354c162deca4a767c96a59d826ccd43e9492d53b5a58ad38e96959559136a798b7b18ac8a7ad32aeacd0e7f2b1414ad4bab855a56a5b3535a49ce1672b52d435794f52d538e92b5555352c57d0d4f97a766b815e6b903435b4d3b495b34e82a4c5e7f29))))))
(br 165
(k 8 18 0xa4a7e3658a4fd53698c13666b1d0a94dcd95653d50c302769eb37505531d9f89fa8731869a22a6a09ee71b64609ce2bcc538cbb30db3319a9434d65313137354c13b63aa38a951d5d564204d52be3aa3b1457457aba71b66273534d437b94728f5d26ab528ec1192a0b361a61cac26ea957d591b2c54d49a9b2a98d55d535364cd6b9c695a873f8e93f316532f11d5253d564d395a86b182cacd2ed8189ab34334e524765e2ba6cc4e6a314d34a5351413165e9adccb4aba4a59a6cd0c9ea6b5b0cd554b55a4d98ea7a9a8d3314912d4a13653d4d5ae7acdc9b8b53666aa0c4e7f1713d98aba3d53744d4f958aecd4d38bc445f9113662653ca94ed4938d431c6d939e3a8b969574a1a2ecd94a5f0b)
(br 174
(k 8 17 0x3562e94aa73153d0513150d9b1f12b50d5f66cdc4d5438fa7aa3936d74ec2c4d598aaa4c53ba0a7a1aa40da57d535415553794c4c899eaacaae2a688a7a3b71a2bcd5b48d538d53ab9b3172168890b445356099a549b31398a761cf3519a6b9eb4115955e6a2b71335d3ba08cd30491365595a56b55e635326a34e82a496ad52d6ada86a79768594189c363e365533349ad647aab65dcf43e4a9336627a9af1f2630d2ae6c86ccc7371353e6e47cd53d5314f5132c259a63110cd354b544e8244e9b0d14189992a4a7b3795853c58ac2b53159a45d5e444f79d91f6bda4a9a9eada765d860ac2cd85c144ed57669ae98d046b95b66a9e95cde533f)
(br 154
(k 7 15 0x11f45d6138c8fa2e4dd2b3663a9de04c18aa47d1336a528585d9ab1f45d0b4eeae26559435224ed1f45d0d2ad2942d6a2a6ab953cca6f1f4440b753d7737277331323a98c2ce3584579ae5590ea08bb56d0b899379e9ef174bdb33f23e8b8f9304d98e899226a9a168fa22738e78edec8ba5e8ea175711d4451f42d325e55942cf216f1f38c9b284e75491d56d0b7cad456d5389a9e38e3a4de3e85b667f75)
(br 148
(k 8 21 0x2a50511f44d37458f627aa4b03174153751d2f4d93795a76cd17619a8ec5d134dad628eb535656345439dda44ad2f45d5e52a9a19ea520a40a9a9ba5642a5eb3b163a294c56b8a6c7d177a8ad324b4992a4d356144464a14869d471a865f9631076915b815663e5663a2fc36c7d1d9d95e97a92b0a6e88c14b4a6e594a9474af5253d4dd46a5116bd94d8fa22f5312b090a88a2e2163a5a69ac56692b56d61504222cd3b4d5614d786a767aaca6c4ad355898eda442ed33d5a84c4d75653b21a549626bc76ca34d0b4f53b5646bc74d16a8cd35d3b4758b691365f82ed43578ab22d9aa92cd593463e5a65e6bc1450cd32dd9a62ab6474c5b4a573721a68ad5833f)
(br 149
(k 8 18 0xc534c364c162d663b374ed4750c334c153499869c66acc418a69a9f373563b490b389a3a9bcf45a491899aa8f9daac9ea5255905a9b251b1567aca82a4a9f37282a4a86e33563a4749d314474f5acab6334d9a6a92a7cdc3667689a9e76d86222ccab2bc972d429626a786aa9f695854732582acd345a8c52a4c966d061a192528c956541669322d311325830d3b4f5354d99886ac74b4c2c6aac3134de7b3f)
(br 157
(k 6 14 0xd116944559504d32763e8988fa167c9b3314454d157b48816c9831da99aa2a4689f259c75c6b08d95054d1c654c765f3f)
(br 151
(k 7 16 0xb99b2a9c751714138c506b67b92671c5d360c13e662aaaa54352559262a0ab2a686a93331555412d55989a6e1a434e3358989825a9b3135d9593655626c812a46a8a9564f920536a9da4a9b34d938c6cab2ab8e85955989adb414c4d9526173f)
(br 158
(k 6 13 0x564d92dcd305ed57b9aa6564cd3e6866cc5e7f1d1b311050d773f8ec4cb4c2c2a71342d11334f93667f31)
(br 152
(k 7 18 0x3e5530cd2dcc171aa66a9b3172b26caa6a1c4d1f20a19252a8313869ea4dd538e8868d54dce3ba8d550cc97b975acc5ca99ab1f2a66a9c654c9986c4c44536569c70b6083e4c92954186a6ea998aaa8e37ac5ca32a71f2a654ce3bd953adc4cb290d88a3f0b6689b9c71d23e4dbd5b33f)
(k 8 16 0x304bf8696ab1899525666cace7caa71d1415661a68a871356c66ab27a976335752ecf5a08f55669a6c8b5976adc34d51773750c86d34d93d42d4d96b97b0d92cd6e53d5269aac6b29e62d6d9a54c8f4dcd3355eb418f886aa741858d53342a464b3499869ab411415dcde26176bd9aeb5c342830db495ab50a0c2e1acd2aaa496a4cb04d91432a59a2a4d35a8b32a5822a4b350db2ab1822adb2ac842eeab530455b3455b66aa3346b956d9a0d4c60a82d51b2ab9522b2a4a9f891b2334c1364b57bd7c7bb4ca49b343b588d36476982a9aa4b71b34334d56224a9153692b2a7aaaa4ad2c128628d553148d294a989a2ea793ed95dcde3b3f))))))))))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private theorem part2 : ClosedState 0 238 (0x1000c400000000000000000000000000, 0x1e7210000000000000000000000000000) :=
  (br 132
(br 133
(br 149
(k 8 17 0x619579da8f551465da862ec81b69514fd4328f6955eab4917bb282bf51baa237b43eab311474c6a2c6c84bd0bd8888b2ecbd68967222abd56762d2ababe8faaad12ab119f85695738dc686554bd90858ecaaa955baa8d2198855d124eb45312f4d7a4cb49dca4ac83ed656159529556764b4aacecbda39694bd59486860fa5de2d43295554b58d35c4099e969a29d17aa3d96932517350eae96a765e9769facaa4899122ed526aa9493b40d570b72ece244e742657a5ddb4aba775527ea7aae97d26a221f6b294bb4fc4ea93692e2baab242d56c2294bb54d2d17b8d19e81a765d97b513b529908f728d674fcb289aa89769fa5e94af4352b3b6365bacb55529e51a7e97986a9d266345)
(br 146
(br 148
(k 3 6 0x23eaf97b314ed45)
(br 162
(k 5 11 0x4ec4b572469525854a6112254af5491523ea924d15953c8fb0a5a98a74aa88f25abb556e289)
(k 8 18 0xa6a92ad0aaa52a4489215a5614b54d5c83dca398a44815855a0ee914b47120561528a3a454d5857a53561555522b4c9242b0a62a6aa4bd26de451ec2aa94b2f65aa69475552d5371a29491d0984409164d84a17ea733cbb2acae8ba3eb2498ae52207751a452d29d7a06d63722d8a448160451cc56154868cecab1346152d942aca3176a5956d148881344714c55a50d4b3dd234bd4d0b7475c8915e9d45eac22ca52aba88a9ab8aaa9115a5da8c5fb1d579d9065354b5244dd1cbb9795734440cbdc8b42912af71a18752b5711065d98ed11771196a24a59922b4bb14fafb2676324bb978bf54cc92ecc728cc30d249a4557a392d40dae157324d226d2681a44811138109a31d5749b46860c9294d249a22911dc49a46c70ee688c229d4340a8e629d)))
(br 143
(br 144
(k 6 16 0xa93254b9da5eed1d4574c99dd442e664d754b9da5f5913b2a54fae9515c54753c95bacc53f4a494cb4b9296186a8b8ca72fd4f9fa6250cc794d542455a5e8ab1cd72549313b54740e9f4d)
(k 8 18 0x254ab554992e4594ad53d6d5467e97a764bd274ed4b2b6baa693f4ed7127751aaa44aaa46829274eea2810912b4bb52e7e51d4b2767651d4d2755d97a4ed12961a3652a2a48a953ecb6b2d76d17a4b8911d55a2aca34c95138d4f54dd60a0d1b5a365fded0f31c2777b31ea375aa8a7a4e9fafcaaa7eb8a76a32d6a790e9dd2d53ae85d9865bc14952aaa30a32e555b2afc4aa0aa9d3d4ba682fcd1a8a96a7c143b99e51d74a7a974d97cc451cbad354651d175357eac8a3a585f977474fd4b3884eab4bb324a1c3da214671d1c5fd353f54c519af4b98cb424663e16a29892325f31aeada9685f98f31346aa4c52d3469b2913b31d3f54eba5753ba4ab24ed234bd3fa88baced5748cb18bb52e766bd24bacc6ab11))
(k 8 20 0x90cecd14b45396ea3c8c8ba8ab2ca4a392350dee2eccf30c974a4b7274998288da46bb2dcc34aa1e50ce35184ecbcf73574f25ea7c8c52d1ca6a968d98e4cd4ca19ee2a4bb2acb754e9e9fa8f65498a349ced2da1dc9348a745186924d3aa889aaa9daad14551d5548a9424ca5b2aa24289a5753ad109a24ea2768930915f99e774e90a9928a514d15550ab9a48ed0a52a551909469494333d4f87d7476a8e87d3494a8e8793663947559d9213dc90a4e9fa46a71566389d569a24dd0c87a4263b5c4a843956499854a2cb0f4c95a4eafc55642e3968a32fc3450a56ae42fc755195156a445364297a0a20c8f43946568ad28d22a9146538a92b4a351d2d498bf254a728d2f91a657a52d495942fca34e90f529ae5ed7431ca5a3abaa9a7ea5cb431ecea5aeb5588cc58d))))
(br 129
(br 143
(k 7 17 0xad2f4d727512389925c9674117257922598f34917281147535559c9479b94752e7e5c54758cc916657ce54d979375554d908a3a0a33d23aad04e251e57514952d2aac2afab2aa25e9665b4519664aa375541682a689bd554d3b642504812cc67a8cc7535219697b225394be4aa933e82a428398e58d2b97aae26eab31cf74bea66ba8e242ab35cc72ce2f43)
(k 8 20 0x2fcd32821613468a9c955a0bde6ea7c8c88cb47bcbc5066e41c6c1935d51432561aebb52d5566f2117eaca42b3136d70f741e429ca3668d0c559a62ad435f9864bd212a4a35993b4bc5551a699526bc8dee3dcd150d3b2b05fcde2ea889bafcb38d8ab14655a76b92bcb32fe42444d146c579674795b8c5f890ced725994334caf23ea60935ecec549a668c8d2f7b98e61c944b561908555723c9a296abcab2649d2b4a32a4b3958a91fd114bcb308f20d7a5ca5e59b4e4acf))
(br 143
(br 97
(k 8 21 0x10f55cc7256a5c848798e2b4a590d7491a7664c1463c34326965d84e6e6a4a969ba8f5d53525414b326ec743c5d547ae92aa6a4b219d9415253128287cb50d545219594b4dd052acbf31cb38dc9c5994b9395331d474dc59c9e36518d755d472ad3731e468b9fca99668b88dd4d172932b489a315b534ad4622eab22f4b4aeae4e52d1c50587831a8d1b41d8e3235d4b52b253554954d90d0c46c4b98348c8151cacbb2bd2a1663dd2d1b2ed2b2bd3a1b4af24cc72755a25679254a3484814c54a08995a42a32b572b7)
(br 149
(k 8 18 0x5b433d4691a865985197e43aacb3b6d04b6d25294c4a8a521564b99e7196651aa451adc51d2338cbf4894667d442aef65994743a0c34a0ae29483455755966539472321c559c6519673b1474733ea208733d2287aec67aac4395667932a32cd5238cab2cc2ac73bd94e6d2a6b195ea312a5596651d5d0f5b85ddecb30a4b5d4b3464643a76a3aa6a355d0fa1d54a3aa628d5367c842ac68d5d6e59976102b7518a9a8d571665d933479397158e8687a432d)
(br 141
(k 7 15 0x12fa8a350f2a72113a52b1ca720e5398e90a1ea92a67f083274a5638a51ccad29e4287adc3f94e6397ea3c9c2dd0751e426397e87a76a5d0c29c832dcc982a9624f6b2dd7e31d5154e5e192a9d44a917731d07a9a774390aac15aa9add2f2ac832a4b93f92f2fd8e51c994c4cf54d3b878529e4b90cf2ae9ea990acc4996b0db4752c649765692b215b8bf2cc90aee762cd4b15a59c853949d9ee3)
(br 157
(k 8 19 0xb9324bd890deeea57a1e83aeca0c8c51a4287acc53ac66395b2a5462ac9d2bccf29c6397541cafb9a4c5390e5cd4729c8754a8c31d77aaa8e83a0a578d6ada932358cb995e98a96a4d4d762ed6608748a8ebb2e4c933cb328cae92aa69932171d44518439235958ea3dd491d250745d762fcbd91790aeca3718a359d0c56a72a399269d6363d492bd47286ba95ea49468714da98875258eab296cf5d8a499ebb2ad6727)
(br 145
(k 8 14 0x17e7ba5e28e969fd045e923394152913a538a53f972a58bd3454b3247f51857af49ca0e57ca43fc15762edc64fc7125e9ba1a4aa0b8d25e88d8c9faae518fe5998f5511a57868a36bb3955d444bc793dd174a5055d9c6254bb4bcbd55cb92ccc7559731dca8922a390282a24ad51aa43d89da587b4fd4b519c6112689b4ad16c82a967f08344a625499268a8cc755949263532932f51d3f1ae52d2d4f2bd76b7117ada96a79c629cd131d0712268af50520e63ca5175d8aca4a96b02a0d541327352ca5a08a331d23392837f0e6a7b455743)
(k 7 14 0x33d1716e2ae9badca92462e67a7f6b16643a2eab2ec5b99e5c9661414dd92a92b5512cc484954195ab7192b1c9d56252b7121939215baad175dd4c21c912fcb928c53d93215591751c9090a4eadd774309d2cc9724d6e176b757ac6192ab2bcb32ec57a4eb1adea62a2af28cb32dd3958d2767826552a8a1c90aae59add27a3a874b))))))
(br 123
(br 105
(k 7 13 0x9f26c93126a527649a0e4ac21d5595a5f2d24e42a925ea494955e2e938a723e464ac8350d474bd23968a71569b23e7645d3b29ca348ceeb90a728e46294b91de2e49afc55e5691a5e9385c92a44cacbf96a9249adc2a5232aca325477266562ae0e28c932457e48c934793ebd)
(k 8 21 0x4b54b494578af52d6e3252d55c9c5d854aec9392aa64945fd0e4e98cec2ad7264a4f370abcc498ad7494ec49d0a9dd0dc6a5c5c98a2ea5cbc5c97e8b89894690cb5494a4b5abd6e4c529514b29475aee6af28693a4aa8d2418d6e3a90e67a2f2d14653af498ae65fced7628d452aa41ab264a5e46a2e2e56e5493693a4aaf16e2a55f5752498cec90cb45b952bd55cac958775495a3d83b90a9f718e3579251fd4315ee35f83f9c6bf49945494a1ac2928eab2a5a54cad7a214af24cbf2a27f17292a349ba62a4a5b2720e958855ca4aa912283a4a95952bd5593b4c52b25692a34a4a429d92135cad28e5a5e95327d274324a41d2b90946a91492bce34866296c9d764c45ed0cc58aba14bdb1a4257cad6f23))
(br 135
(k 8 19 0x11b48c519a6b3857d2fa8a96a397ea7c8d1b15269abf3b5dcc498b0ced28a30e5aa9a4e2ee428d9a7071da6993b46d8651cdca28a52e4b388a424c4bd4bced45d5f55476a9697a631124f3b5da5a25e9daec4ed76b3ad8d32e4b3246978ad4c52f9daed4e1671150d3b215454c52d4ecac17ea5c8d1b4ee6248d4d46d3b8389db4cd19b8599a661d5c90af4afa4298a0f3b95ca45998634cc39bace8690634c9da4ebb25a90946b31665192ec395a0ecf)
(br 81
(k 0 0 0x0)
(br 131
(k 8 20 0x49ca9719272550ca8952a1cac5daa32334c9d8fea19414b549516564ed531639daa6a8d9c7d4352b2b69697b4334e4e2ecab24cd317b55d659da4ee39285e9373b8da1c49c49c8c91cec9dd152d5d857a7643a5a49aed5638d7246c55cad9e152bb22eb969895a7696a4ea1aed7b4b28296a2222286a8b2b1fc52511488fe52e8b23292a6a1b2728b2d5d8768da4ea1a57aaf2b4dd23282a4a1b2724e8ba8e9b926abd345dcb4d32ceacd158624e88aed7a951432869d95e93c8cd32869da4747246a1d444ed4734e4692a4d7661855c8cc34addabf08324d76699865e9a24ac2b526bb26c5797a49b0cd35fca413f2b48d270b93ad0ca1de4575455355e27f5588d457630caf2e491aec93c44a19a72d71869aa34b54d2746d2b679375154d55491cb65321)
(br 139
(k 8 15 0x12b2571b2865b9529090ab31215992b5f922d325a35c639da90a5e9dd0c91a76a1afe624e5495a52d2cea597ea1a5f4595aec5594325b2b5da74aba5628b2b968b9526229d8a1cec7728a85256aa9a32d4445695259cdd2a262a289d48d242cc7725cb969a4f3b26e98cb45c91a4e922989699bc457e293234e54d5c5412aea495a9dcc4a4cde0a1a693aab311472ec9f9daab4390b8c5e95e4d8bd5f84e9db2b4de9655d434de5e4be5a90ca482a5e242d316e82932e39b894d152d2ae6195f552cd2f95a1acf)
(br 151
(k 5 11 0x14faeb3d452229dbb42dcbf325263b5114ed66699573719ea397a5f94e51e930d21a76cad29)
(br 149
(k 6 13 0x1572ae96aa2a2d6434eaea384ea34d39b96ebf2af4b2529895750eaa96c8451c9d6196e2fd49a2857a9347445c617a59d1d4e558a596711515da596525159e0e333e2294d55253b6431b)
(k 8 16 0x21a4aadc4aa9d43252a285bafe628692a2e4bf29cb7a1d5ca196e2e4b7abd3ca196e50d76a5cfc4ca522be0a24cc32de97470ea2dcbb16f47a1c84919674fd4b31ca7abf212fe6259453a465baceaf1215155f479292313153d4749d96864a45dcc4cf5e86789134e8f2528f23504a8a465b95f4fdc667cc69288c6c559526992198947a194757d6725d21514a596663ace604d15154ba399e33e43251daa899e254cfbd98e53643318dcec94b0634e769f9572bd491533b8296b56d3bac9572bd111933b9089334c8b2cc4453b5f9491533b8293ba593b90b8cab0aeced1190bb42f60a4c55544642cf8dcdc4ed2da1a6e252bf98a4214733e930d4dc719da67cc4b3c95054a63727)))))))))))
(br 144
(br 148
(k 8 22 0x8fa5aa10a1534fabd2b40b72d52385d55075355d4d6ae48d0f968b7575474d4b38fae4958798fa5a26aaec7d2d5ca9450d72aaa6c556364d6a62ed572f646af1425495b050c31772383a1e5353d27b2d2f616828a7c2ca38fa56d72d21deafd1d33aea9a2ee6a47cb987a165760a283233bd1f52d3743c96c2d056be041ae87cd53f5060e43ced9ba8655e7a38caf8fc9c30e6e8f8d39ea5615aa54d52b85a6657854d74bf82cec858a1216a9186918935d93e87de457e1491b5c5a9a62bcd754d560e9d8bb172c2d54839369db5d39a18af21687ab72d0d757d8985a1f574ee7a16b35c839677151eae57d554d46d89675854ee5745)
(br 158
(br 60
(k 8 14 0x3ddaea10b36baa48d3525789326c8bcccb348d0323288a2e91a07956b9a42857a5f90f40d5a9190348d1f57850c2c57c8d036ba4442c69a4685d3cc62070b2bd0e8ba952b12695a22919da5f857a544d95ea92f461936ad284d21765f95e81a2234a546ba16bd2ba8786976a6a91ab45e95a57a85221464d90b3dd1748caf5db5c2fc9b57c8585a2e81d0ca10af45d767bc7c5da6669a2e81acd4b3b1668f97e71859a548742cc91ae43aa44791a43ab4618fe71966a11194dd5f4ae76b9a0e9b3485dcecaf0e2bd2665195f1f1861fd235e98ea1489172849b3dd0b41c7f2767b95e99c7d4b27)
(br 162
(k 8 16 0x488ab2ed866bc2ca59af1743ca98b360e8e9b8a392e69c2d074debe26293b8cc38bd5c8ba6eaf15f230952bd0a2468bb2e855c8b8af30b48cd3509174ad0f34e91c2d532d2b695a96306a7937535ac5da9f5f2d6afdc4abac3478595f730d750d0b30c9b294bf31d225aca51a74748d722e495a46af35d530317669a864ad4735e065397317a549775f52e1629c9f24cbb33e1f3b14743cd75486baa57a2e51a51d0f42d2ac48852a48d48d3b2bd9319)
(br 152
(k 8 15 0x2bc9b1c67bdcd572ae719de69cb51f25a779a73b07bb269ea38d3575421c4ad246b9a44b9aa4a11235d5e9732aa6194b6b5355d2a235ee6aadd63e2fea3dd5331da69a8f5f52e761795450ab9574aab22bcabaa12b435d33b8b1252aeabcaa2325ee91aa65b0b050dcd1f4b6165989328649aeca32ccc39d864d353b959732a32d4ee464ad231273b69c3c22e87a76a3a46b942893afabb3249f216d743d23548b348c9f28d5b19)
(br 147
(k 7 13 0x2ecd330c5697ab333cb9a76abb8c459c66996751c618f6d79d8d75e88f5ac3f98ea54fd430b0c334cb39d97a33d430f21e6b95e38d43abc1c42c95966a1a770f2eeea4ec61a1659daea29f95e7bc7c4294743cd747d525e8852a5924a95b19)
(br 157
(k 8 16 0x1ae87aa440c81a56af2168b97a59a4681b5c59c3d522a54269022c448597622d1c2fb25234285d966519a6af91b472bb3521f23549351953e234a356ae453a665793e569ee2ec9f2b5722ec87284a3234856490b40d0f54a948f8d377abe4d857aecd38b826eeabcd4d5b5c5515745e6eac5da5330bbbab0ea89ee69d7c999c68fd2e1648cf71c67b95e56a3c932876b2960630cb92fca529c9f24ccf0d724d16bb34e1e91)
(k 8 16 0x2466920e33cbf26e0691a4450d47838a3af4bb55caa976a3c461638cb7464649770b51e3e599114d49f216add1e061a70b47cbb2dcb327e1e43d191430b40e46b910327d231762aa8e56c2d72a504b51f3489352aa43090a5baaa52a843a875444a145976b909b2a94218c93458ce4cdee91859465985ca3245d1954aacb328c46552bb2464642c932cd2327e06d7042d3d395085ca14af6492a568ed24d4a445574fd1f13f4455785a4641cd72fc9b8195140caf8f8a134c97294951ed4b22c9f2ee1f4f48b0d2b))))))
(br 168
(br 60
(k 7 13 0x5a8e2c32572735cc929e93a765794f4ed275e88d6496a7d2ecad11f49d5b2bd07c8991a6a6a8293732a38d3eaa9133a9aa5a82856a5a9ae74e20c335d5b87a3e83a1681d344dd576195e6bcb633591354ace247c8fc1d2bc89354aec2b891f21eaaa5)
(br 72
(k 8 19 0x9bab2a79379de745c88da16a7a1f1f2073726ea3a4707ced742b39d83a3681d3448d5f8388f2aca581a7620641a372b2bd3717307ced1418c144155b46cb94d4af77852ced2753c9da3657cd5038f847e6b4f23f27839574ee579125ea191f46e6e47d4340d379d85cd3c819733b20f599a9372ec9ba8e85a4707a2de49b90344499a6b1f24697a3e958cf81abc9595791a2281b5c33d8342d2f5753351d5f4dd3548e0647e2287ae69e40ccf2f45d99e712865e8e333d5f8195eb915e8197b79a2d5454cab4cd4d85a6e918b992b53d73aa95a53ebaa6c2ca3b8d1b5e85f906a7ae6a6c2d2b54c64b8d338f90f54ce352d330cf879c75d2eaaf936a9cd6762ec95b3d1f50eae578af1c6bd2671f2eb3b2b60b31)
(br 90
(k 7 20 0x19e438c6851554d4c27d0aca86c8cb55d47d5520a622632d554c2752b443d2b988aa26299c7c56a673b27d0708f27cea4bcb511575355c8c33e8b94c6aa41c9f1f4b9a293b47d119391f4ed4a812f461a365110a2aa5b1dc855c92620c8f2cd4a4d97aa9)
(br 84
(k 8 15 0x47c33d073b448c9383aec9f3268a8f8479c495236b21930518662af123879ee17b31127a7d145692b598594583a06d710540eb2aa90b40e8a18f0b416629b2ba1748daaa6a13e5e9c4aaa6a56a349a10a6bd54651c85689f47c8f5757a5d9c42228aaea6b3b15ac6cb51f15aa29ae9ac0c33e068fd55022053117b450e25797b555353530ae43230742e5a49a76578f72bcc942cb35160640cab2cd714ee3e40ddaa5)
(k 8 19 0x31aeca73dd1f21cb713bb090b98984679562ae062eca551e7640ca3cef1a276529848db889728d3114e5191e1d536b8956850bb20ef2c8a965a49cd72ed0f4c6ba072c6a1e4184730ae2850f74c4c27d0a326d0251cc2752369a9a9370fa3a95e38d232470323f0b43d0b4f2864ace333e0651e5a57d144b53326d5f8595f31aa93eb9146879c638eaa4684a1d4d74fd55208e208b85a9caf21693a1ea306735d3b4c50a973093ebd1ae30c874b6623e91f21d03528c31ae8d99e61937315650a9510e5295e2169d9ee7197645ae47541462b09021f4a211f5192e17647d154d5550a3eae4a2aaa96a3ea530b24ad)))))
(br 118
(br 152
(k 6 12 0x16669a85574ec64cb51f0bb30cc7489922b4b715a95ad542244a322cd3495355367614b1b28d3f8f8ac96aa13265b0b192569ae578e319)
(k 8 19 0x2168b9eebb1523cab53917667956569672b2863c90a47b24a1095a6ca347d6a4ac95409923884651f9da6e795052b1c55a34d414945a8f2459a5420b247a228f89f4a9929291f569e44d511675253c90aa1acb0c26ac350a4a469f4929de9ba562369fc9487d0c4e6069fa23372371f13ba6cad86910c65589b9338fd75394acbb27296c9676a523e4ed333dd2f0d34e561aea5a9acdc4d69f1f8191f8b8549931b29aa0c7d171f52356632af276534a5586569197653c50c952d25b2b29a9aa5b1f858a124495889232ee2e28d811574cd2d85a564fa46a91f632d7036d654d47d2b85a8650c4ed86a5c7cba93eafcad372ee1e38d258b81f676af95e30ca938e3f4d48e33270bf49d3945d1b38e8657a060c3a39925fa730335d0f9b881a166baa452a447d3245b94a59986a1928586175721f3b14b0346d2d4fe5745))
(br 58
(br 147
(k 7 15 0x50a3f0b41d196853116a50992c6d848fd053915399abea0a86699434c62e4cd0788a3e878bd2850747d3185d7483a1651d0f42e3e98dd48f94699a622cd422c2a1a73751b557505315692a69c144cd4743f1e85992409194ad0f42d339d925c090551c29e4add577ac992a3a96b5c64baa0ea5c3d0b8faaf4d)
(br 152
(k 7 17 0x15f14d71a3eef29b432c21225caf51f566aaba8a12f6baa685594ec0ae49724d5d2f4a12565a9192d5d450d76f30b10bac850c2d1fae90baa90b25659a9f1fa6c3c2bc91185795092a56c146495e5c97ab088f95e8dae493254c92f69b19)
(br 157
(k 7 18 0x11146d0f42c71ace6b9767b94e45da6af85656122d4eb914722e9e53a6c5cb8cbf172d78585fc2ddf2512d858c98ba4687a0b430cf81a8e9f976858ef50e5a175acc2e9a87cac6494e3dccf29d0faea5a82cdc2175996ac2a0947204859e4c9a6a0b191de30cb94fd4b858408fa2357264d36331f26681a168d8e34cd0b2ed1fae91fbaa324950f21f434dd1996a0b79)
(br 107
(k 6 12 0x3bca720e87aec4bd17a1a331f1032ee864d95677bdc4a90a5e8f21e49b5084b9e55a5c9165d656284b9a68a1255592e65b0b)
(k 8 18 0x81a0e9b28e9192351e0e82b4cef0bb3c8fa91c643ca8255c7c1a6aa9770740d0f47d0b5e519c08b52b4a3a84c948cd243d0342c9b23ead1035aa048512d42cf2950a6a8692c652334cad20af44aa4682aba92a165a95a690825695e8c90ac90d385a6e87a561a6c6a0f0b3c90b42a8471ac85554d5752b50ad4fa0ee8ba1e95936cf38cbb1df1f2869fa570b31a42d4347d0fa7d3522c32828f903206f71430b47eb257c9b8aba1a3f031169fa228fc2d0f19e99a3e91842922a126cad2d61642c8b88a1f4faa94343c85a1ea7aaf2b29e99c7eea48ca0c1d0f44487a66ef46447d0243d1f23e95c2d6a23e55a5f0b42881156852d50b8cd665a50cef4450f47ca3a5e919de3be2287a3f4fae885a3e87d1c85dac97b2496a3e7b95e23f1943d0a489193bcd3c6d669ab9)))))
(br 188
(br 38
(k 8 17 0x2a4c32b4b52e4a520e8f91f6ba77411de8fa168cd65310ad1f49f9d97261891a970742cf74ed195d93b52e1e1535d972a91b47d6b840ae485a0659a1ea92d6b242d0f33cf747d1b2be63351763ea8e6b859aa4c32d6b298c9417a5fb5d0f85857a76a920e9dae4b52f57640d1b42d0f678d77bd14859ee176b91f69e2145c95ea92d45496a46af6b216a4697a5f9730b3dc41d525a972bb18640972cfa2d54184ad509a705)
(br 86
(k 0 0 0x0)
(br 107
(k 6 11 0x9d9571f0a2a0aaadd49aa768b30a5b0b14a479465785120e87a32615488b408af48aec0ca8b4b6164da32a72162aca35c90b5f9362765ec2d0547d76f7)
(k 8 17 0x10722c29cc22cd06a917a8b94553cc251a76b902c98485509464ab0c8b96a9d99e9b22e43a9423e83984855293629e7ba0e6147d31564a520e9b5493153d1f14530c1c57a3f1710b115caec2ed03aca365785dd3d599ab1a29457aeeba2e691c1c53cdd4f0bd83aee8a2174547d3557662910bb4650598a9e20caf30d372cd1b40ca54ec54aee8a22e85a069dd151148dc451cbb8b9258185dae4a530e0e8ca7c46d0347d22528679ee97a3e91294bb5793726d3548d5f23e5dc2d115c8bb38c528ef619370717640c147199f0328e5d9469285fc94ef2ed722fd2d0e503529370ba2867c0c9ba3f111865fc1c30e0683af505acd54a3a3e67898c2d07262bb33d1f5c89da331f41ccf2ed870f))))
(br 198
(br 174
(k 0 0 0x0)
(br 72
(k 6 8 0x61449e8285c94cea4a95a0685d149390392a5649d398fd3483abe77a1634d5f3bc5cc2c85c7e9e42daf55)
(br 162
(k 7 14 0x12d1364a2e4a9256325e8d783830ae52335cc326ca553e570b046ae4952a4b335e32929272e60e5eaec4288f2cd0b26d524a893173032550241d0546d2743d0b50b3c2eccf2ccb727d5e4d92b2ec9f29e39976615c92a15285a372b4dd270c348cbda393e93c1d4264b8c5c8b92ed0af7)
(k 8 19 0x13b40cb35494a4fd474ed4f4e50330d84548a549cd730d044651f2dd3b5791f938614e5864291942d0f14295a1e85cec85c9cf747f2a1845793e959e4c93dc813e9074951fc086f27c81107a399259a1e8523e43e9e43e76615c8a12e5af4d0c22325e98572cadd4193614e5693ca8242893992ca976af1768ca3ea0b0c40b5cc3051199d91941d0fa7925528a9214b90c32f4b9a79869a53d3ba093bb8cb4cea1687a062f5038c8ef42c6b9726195b192965a2b4a12f60b592161c48d2066ba163e987811ee8f8bd47d3f85a1eb91ee8590b8fa969e20687aa499d7cef0b954c2eb355))))
(k 8 17 0x5ba3f554b45dcd491c1442d3721691a074f606aa2074f96a0a2cd5f48d039ab5c244a51c4aacd52d4169ec3192b89ae3ec640bd47e1677a1f4faa843eeaaad3e6ab9045d0ab9254a935ca54592b38dee4ad472a4c32cccf38e0615faaae5255e9072ed254ad5e2a525204c31c65a206b912b54992af35e334514192a1621eafdd5699a8bb33c83b8cf742e8b272ea4088fa6671c5d0f4ac5298614ea92557a29f1b8fc2eaa48d2b38d1b3dc4894e35d524a8a78dc2e8a2168ba44a52064a2946baa65a21e91a37755155f2be6b31))))))))
(br 156
(br 129
(k 7 15 0x11b4953514323d2238d1b3dda25092548d2b3453557d143dca133e4aada6691aa288a5687cec4d5229996a2d68e68c7ca892b6993324d3b13b2546d17265369a95928cac9433545e3ec322e9992326dee21c31d325097b2326ac350d178fa22d7)
(br 130
(k 7 16 0x277274bd450e352cbb33d41515860a133cbd719a6911926996ec32be62286a0cce4e4cd41267319d9af1713a495432253d514c230c618fed74ecbb234d350d27489bd26e71e0559a88c90bf7b976998af7197a49d5a2bc552f67a910b74ea866217663aa29ecc438d3d98abd5323186599ae19ec35093128e770f2925094356ca8a8694d3d862bc59986a1a852993850a83259da8b1b)
(br 135
(k 8 16 0x88a632b111286569db4c9182a6ab1f52d2f9dac24cc2ecb39dc7d374f6223248f93aa99882fd174e8feb368942a5099a5e5fa472724c2672752e3f3b13b2a9164ecc5764c63621d2f28649aeca3262bd2764997abf69a442f4c24eab228695a469da371f2f48da4d221519da968dc7d5513b8f9df4f4dd3329ea5cf622b084997e8f99e9127a5db266209d5b89d93c7c69a96cf296a2ca45ba3ea5cf542c30f61e4914c49d5f96e09352e771f1465295ab0bb52923e49a743c9164cd3aa161845a76a913a794456614f21d3b52ada4e97ab09849d8c5a673b8fa4414f30cb395a7699a94bd3c88fa94a74d5231113b54cc576d7)
(br 136
(k 8 21 0x26f1b55d3f177172971f28d3348c768e315f55d7354ca371d1c8dd6c8dd4533869671dabf4cca395a6e2832b38d3351e3f2712b8fa464ac95c7d5f48e4e99d6421b473b555113518d8a3a5f1b26aaa91a5ba5f2b52e3e99d3c38ceda48e314659bb4cf4d656998c72cc2cca12beda5b4c2b2373939df5d122369df554d63f3b1225d61a9690d091d0d75474b56d3a9472b68fd753a2a6a3d9d7519f59b28a32ec9b52c5acbc957694b99cc491a2e0bd31d2261966ef2dc9b122d323f3398a9e46cf4539765983bc7f48c7ced23e98aee4624e779669ac7d319d87945e66d7)
(br 141
(k 7 12 0x284a9256aa8cfa4abc3b6562f6872724a51cab33ceda1cec4aa4a4a6565fb0c979db37025ca52dd7e67d95c6768a9a86911424c94a57d15ee3de67313525b942a48b768aa21daa3a3e9114a55a3ed112351938a11224c9429523ebf618a9a9a7529b5112aed526630d)
(k 8 18 0x16a76932c327d6b51d294cc98cbc546569b8a89a248b8d3329b2b9392b4ce626bbdc33d6b24547938559663ca5f2b51dae14a5192a57a44519224aa85871f14254895966cf3b4f716647aed5e09186a4ae34f45e943431c6515ee344915167a76cac2cd423bcf7c097368a833309150e7b23938f72a6bd9653252d5fa5e177537ba7ae31655252d718912d59e4f491769577bcac7b8b55093d2cd7b4317e7ba7b230bb2ce564f4bf91c7c2f5572bcd39e9ef339885d9a6679db2b38cb31eeb29da59bbd471ee3deca679daa3d0cb2a8f312625dccc2cd5277a871f9d84ea554b14ba1aeca3b3c516972947c2753f9da5a94a3ebf286284992468a8fcf45f89d47d2d9ecc586276bb17661c7c5dbb42ed5e61a77612765b53b8fd048fa764f53b99cc44cd3a3fa85af17))))))
(br 162
(br 72
(br 154
(k 6 13 0x12a6797ec334c52e5652d5f4ee8f1b1265f9ee76aa295c8c838a1535479899e4ee570b21641d2b294d15084be16a3cc53333d074dd4f49a770f236a1a1e67a162e4cf2d4ed50e5703)
(br 146
(k 7 15 0x2a49d93baf8d3a3aa69198651d5330d7e51ca9dc67b074c434d4340dee4bd9e28e5ebdc5ecbdc63dcc74bd31768a49769da57719ec5caa94a4e832606349269d97a631ee8f2ec76d56e20a544b1a76bdc7be1c44b4c6ba8e50a77025249d98c2c3bab653a56a3981345414c547a5a662d45054d4edda40a46a3ae4bb2f5ee27649bdce342cbd51d7f1b)
(k 8 17 0x14399a6f1729ea18af29cd750e7a66d5558e92508a8d25a9c095129cbb68c8c9da4613a55567a8abcc39b8c3a1c6c4cd0b48d5183a6ea1a8e2ae9dd467b271ee1425f97ad738cb5b245097e5ed1e4e19f755ac509777348d552fd2f25eaaa47491674f6fab9a9aa3a5e91af6562545584b5d95ef704a8ee9da48b6a395e5eafd2f0b9294bb31c9d2bcbfb288b34ce351d235eaaaabcf62e38d3333c559434daaaf73b52f049d3dee1dece978954d89b52e862acc7779c61554fd3255a9a935f8bf595514bcbb5ec2e36284bd2fc3dcbb38eca2eea21dce32ed3a5967b230bf2eeca28f652fd579e93a57c5e0a1aeab8a5699168d97ebb142a705a902839594ea3a6e3bb3c9d05eafd4b85a6652e469799e9ea4e1f31)))
(br 90
(k 8 15 0x2acb92bc9b23693a1c7ba4e91dd44ed539286b91a4f4b24e5dafc83a6e9592ba0840aeccf38c9d9285d95e4dbdc4e976bf4be6210ea12e4a914254976531709d1865a9a92b23c8313620a6451a9697aa66249d25176a3927312632b4084d88761a0c98cad430b13392a1691a8e9a90b9591750d254fc0c54656167a8a6b2b4dd46544d15fac297a9624cc3345470c24ea8c42d4730e5a4997abf2ae9593b4b4be6217507226530f1662c84397e518fac310e546ea3eae4af30830a8c30d2d292fc7d10e9d9889343ca72ec9b1a575274bf21da228cbf19eb907aa890a2aa1c411f5025049f136a90c281164bb1913558cbb5c52b546166892d8784499e2fd8643a04af3463359)
(br 84
(br 130
(k 5 10 0xc911bb2864d45419d94281a6d231065996e6793e6490720e97d05315dabd0f)
(br 81
(k 6 12 0x854eca12f57224c8b6b94b0f38c9b08122491a7644c3c44902832ed726494a32483285370b043a0c9f43d375c9366b99f03)
(br 74
(k 6 11 0x2ecc90bb4ac838ca068babc24d7642d1764a0659a6c25a49cc4a1858bb42e2e83a06d720e10b38af3516054196849c2e62a514a418bb6ba0689)
(k 8 19 0x4650346d3143d0b256859924fa0e5da6c94a5a98b5c11f412864a9a8e335cc92ec9333c5d23e3294a62af14150d678d9ae20cbb4ad2735e162532b584d34654338e2e2ac9311247902a1926bb15e50a0c9f0a7aee5aa9b5c37af60e51c9f324d74ad35818b8ac2bb24d0352e1e2566bc2c2f4a12e4c78599ea3a970f1a65793b1798a1ca58bcd2d0b5c65a3244cd2750c8758d2ba5a6b610e333e974154632256aa9af0b51d1752e637520e85a1e2571924b0b49c93c3d0f59038c7f31e5a999af718b8b9684d72961624b71818a5252d787a4e91a320b39d99f0f1130b15e35c8c858c99d8b950e4719a886b9669fc0ec21a9bed94e32f55555cbbcb4b2ae64996558d6b50e5b0b1ae95a172314785a46abc6424ccf51d6669aaf0f98cf498a6e50d4f4c616959574ae468d89b294b3819294ad614dc69cc61f2f))))
(br 78
(br 80
(k 6 12 0xc99ea5e6b8b72bd0e35d314a9ef1724693a528dc1428d8663c2c6b9a2538fe63c1c9494e30cd321d1b5b8c34eca3599a30f)
(k 8 15 0x4655117e3e8a257cc4598c35295e46984124da1366ba54591567b9f4af40ca22ea82a7b190af828859ed85252eb4130b2495a1e43cc2294af40c7d36242f025d50518a7b31649a424d860fe3b92681afcf75292b4149f35d5e7110e4a8c340e0a9294a0fa4a89530a14246c351957031dc9ea52a5a886bc0c852dc28c958c96e9291a6129682214771a447a94e2891311ad0720f435d94621692a2e49b24494d698aec832cd360873ba664cd26bb2dca721e92a8c8ba4ab36ba0609b428d249aecb340cbf10a49a8d8640c51a1687cb44d98659a6651cc485a0659a1f5952a042ec439064f8f691956e317eb38b8ab2bc9199f198d821c935dabca531e0e2324d992af296060bf59a0643a961ed1))
(br 66
(br 140
(k 6 11 0x21649cc54118424c9529c9957936d110e8d8519847185851a472b20dc60c6a35dae44a91a29cbb5ca041c6a321d720e52a828d14c67ac913d146a8ae4a7264c2a0905388c31652a89)
(br 148
(k 6 14 0x63d2357986abacaa4cac27caf2edee4ad4397cc491a8695cf44f5315c94a618f75a523959770b176499a22edee9ec1c6195ea393e5dc144ed5734d0b4be7a2e4c395a0f0f)
(k 8 16 0x11b4dd2f15f2343cd717685a8f272d25e4c225431e0e8ba1ea1c089792a50a2421e5d94e5ec1cc379526e22dcbd2bcbb41cb328d0343da248cd70b3d554995c2cb3af297a9f0f0955d9865c98f0725759a88b3a4f072a251cae832d1699685993b35d0b50c5c50c3c8bc16e2264713244ad27858992cc3099eb987a0f2da8864c9c31c8ec20ef96c5c5ca0652c3da33d0b928cbb1ae5d9c727091d95734bd495c9865d8994bc952acbb1c57b2b256c9858579ae5d993052544d9564f97657992f74bc2472b51cd75c6ca38cd72ee5a50eae64cf45b966639925dbb62e3dc954bc5d9930b8d86b2ec2651b2ed724f94a46d0ea708b2ed72cf24e1f31)))
(k 6 10 0x992552524e64a1e146b924c9b44932d102c94e51cad124ad334112b46d0f27d173dced4ccc41364f94781505315c93281))))))
(br 72
(br 90
(br 152
(k 8 20 0x97ace9aaab0b14b8597f1f4ad254351726a536f242c9b2ed432225e95e8fafc5d21cea09385a2257a3ebf10b3bcd33b85d9a70b30cc667a56874e84995e8fae29aa225e8bb47d23ba936bf556cb1b053a1c8897abf4ae16679c6a394b2fd4754ce38f94797c9c1541f8ea9d5f91b2a54e0eb1b28618d269d5d823c9343a751b13abf6192b2168ba8e5eafd2f69c3c85ccc4ed4f4fd474ae6aaa97d5562e5cd3f55d4986a3ef705fc46168b8444bd5fa8f0b45d0d93a6619cd38790d47def8113f97a9e46c97c7d1743bb42153b2f6164990d9192b2f5231ee439c629a935fa5e4be765ec2e362fd5952d2f48e3e1a6619268709351da66197abf4be1f51)
(k 8 15 0x48d2b47c8fa46acae44dd0f5f8d699b0c28f1f2bd57a8937c090b4cd7551cbfa8f514be93270504ed546565dc1e4e49cf74cd2f8f91f0aae45519dc1e36525694ac57926acd461a47d55435374ac61de449d452f8796981cd441c8593352cab93c7eba2ea99a2448e7e9ba5699d4499d061a2569ba468d90b8fcec26d2fa8a074f566aa46d2b52c27676afa06bf4be6b11236a7ae28891f38ccf9fa66979474bc51e965fa5f119390b23e99c0d0dac8e34cc4994a4ad0356e6a88cec7b97e97a234f21634d437ba667197e97a23270a9c9e1686d66d325))
(br 84
(k 8 15 0x47d432848945c838bb8fa6e50c9cc0885a8e71c7cc72f4af24ea25455d4cc2ad2f45e5649a46d7a0c34649a69da2e4d847acea1a3f5193ad33d2362864e47ca79722e60685c8c4adae6997297c3c5d9a65cc351b13d47eeb27a888743c93c2d1baecd48194641d339d86d4cca58d876a9a52bdd2fa7850e364eaca0a4fd8d9e8acc9c44e057146ebb2521e3594646ca3b2869ccd3f11f93a7e9dc2c4597267976ab9a70f9e87ba4f231235e9269d8e325671a9e4acfd238fc2c9792a7bc6c5d98e24d1b5ec3450d3312b234bd762ecfe5399e2eccf49a3624cbd69c3ea331)
(br 168
(br 152
(k 8 15 0x71a925ca7a851aebd1ee6198e5e93a4de6617a55c9cbaccd4385c8c5352f4f50a9d97b2b0ab9999e9f9336194e51a8e5d94f938e330ca5a8c9d0e6c719338d53bd98f3f4be171f08fa76bf52d2fae9495cd1f33d3b9a95fa695d2557a3dcc74ceab1b04297b27858bd48e561764f94a852fcaf55dee498e330cbd2ed2b8dc340aa4792f3baed330eed330e7629463a9d0a48d3333ca3ab69da4699aed1b17e6793a8db0e3e14669afc9f33cc30711d53a67a662ea0a5193ebb13b4cd475d99e61ab52619e49a8c21c5d5d99e49ab477a7d7b0f)
(br 134
(k 7 15 0x48cd713551cbd85851c2caf8f9c7270af48d1f2f4e3aca9e1766197f0b38cd12f4af1565794f1f93cac57d5342d479388f95e5397a85c9ce351a9e30caf2f52a82ccc2fe82a4a6e99a6a579262ae3ef714a5f85fa0ac32e69e26abb4ac4d94f4793c6c8da6b0f)
(br 130
(k 6 15 0x55543186a39af1f061ced1b4cd478fa6f2704cd0343d0bac94b50d3358d0fa7b0cd734499cee3e40cc34bc1fdee9fa06d71af439186ba873b2f491abc85a771f93cf458c8f5b64749)
(k 8 22 0x53eaa5cc1d0b246a3a16b19593de071f4bc7b91f81cac9e85d946d730ccf2e5038f861a0669aab3b58d4f95a5f0f25615357a936735c8f8392326f3b878bb33ca728cab2bd333de3f271554dc9bc7e7693c6c0d7274c391cf61e71a0e9b8abacf3d294a7d54d71866b9730f13baaa7b3f9592b4fe6a28c10e619024aa948f28e76a3a6abb29ccf2f4b916b54e7aada9e6ba6a34f554d6773f38e3e43d4140ce308f1469da7ed738e7b231725594e4a946b293b9ac7d3706b47d866bacaa5aea9aa9f2b99895a4699a6f4f0bf4bd4b4d63e555359bcee3607d3894e5b54f4fd732b4dc52d3b5260e6356753d7f43d634cd4752d498fd74389729787d27692c2cd64f11))))
(k 8 17 0x87a5eb4a4f915c485a3e838c314a47ae33b50c9ea66d78190329e6bc1ca1c5e7e0cf9dabc5fb0ca58d8d32fca495338cd33ba3e50c2c287594ff22c0c151b3031793c94266919a7079390b8f88fa5f913461e43d1f4be0659d435e52f8dcd493a5e8d88f902a3c9e0b4124e8fa3697a0647d2f9991f0a156676a3a5f2725f3f40c93afe4a5e51b47e6a24e9ac7d2fa088fccd0f9ec4453c5f9a63b9c6889432785a869b82fe17274be3e2a6509aea79c70b4f6469992f4f491a7b2713f338b8bb38cd3093859c68fafd4b33c42d1f5f9c61270b2bd5a539423b99e874ce36286a7aec569de9ea9ec334c5198642d3d498a349cc38fafe1f31))))
(br 84
(br 152
(k 8 20 0x26ef74bc5aa5e94cad23049d953b2f6a2508a535cbdae8e30bb2b5724a992529364ca8c77a7a9f8d795ccc30aa256ad451a7a91b1e5b0b05c94a64932a331cb5968a32d4c79fc7c2beaba765ecf54da886396a5c9af0b49c85a671f96c64968998bbaeae44191e3ba945da524ea6caf7b869ccc8713657976f74fc5756f2b6aadd5935ae662ecb334eae63cb67a176648ff3355d2a1a659d752b97c5c4d8539c6bb126ad4acc94395e998ad4acc92edee5465e4cd514ac6c6989d133256a2bb1772d4ac8b25e4cacc4993243916a36b9294f428c9f48c7b2cd339d8cf8f97b510b320d3353c9f48e7b2d5c85d926a30bb968a31a6bb3d4bc2ee5a952754b0f04accd5e6393705)
(br 82
(k 8 18 0x2ecc934cb531c91a5671a670d1af1746c2e53b27cd73265a92c0c969a65c98e2669da572d85a068d8aca5f2d8782ce1e81a3f2d9e84ce5a63c1d1746d55a092d5a447c932bcab31d0eaf933518691f43d3b42d074ac4ecaf41ea3554f6520fe63a36b4cb64a45d0346c4ed1b96c3ee242c92c5c214873ddae93ab30d2529ac3ec2711ae9599245d0db49792e42ecb92d60e87cb4276ca9930f47e5b3d25e8595e83ca4939ae639663b8f74995f0da886b94664cb45cd4555ba887992326832d21a85a3693a1f35107c6ca525c086bcb48da9f25b890b43486c3c85a868395e9e8c6ca4f72d61b5124659dd6c26122e8d88721647a3e59a83272651717659cee5a2368726459cee6a21c792cca32d3415864a81)
(br 87
(k 7 13 0x82a3686d0483a068d91712ba7c3486a2f574cd1ba0cb45cab235cc94eced10d3890a46ae486d66836912d2086d214615ca338112745ce28692751d170d30d26aa6c6503b4d844be328da060c2464833321a7bd5f0223282a1b575a51b40eda22c8f21c439ee86a34855c84b4e3190e269cd50312738c144ad2338c36b3510e386a468f9664ccf78b8c948c834ce3682a06a1)
(br 107
(k 8 20 0x12f45d0b4ec5d216959bc810f29da349d0ac9e61637a3cf725443cc641a1c3c92a4395110e712061e7b94d43525142969a4a59ef811435985a4c4b527859ee4f9268b10606d968aa892748f2664ce168318e933590b20d0e4b5354951f435ee4350b45d2a42d1722542ab1334b53d284f78590b20c6f21c859ee935da6c4cc48ea3198f9ee10e4c927512468122e1e50a8c4663e4ac632ed2324c990bb255273b8792d2562eb32164da2e8ca4a10e9326ca36389322cf74957a28d722e56703)
(br 77
(k 7 18 0x20e85cb485a8450c6c8ca370345c2ee0e2ecb54bca334cb34ad038c896a5ea7a6ab0b24cf2e4bb2d45d94f254a450a532b8592d4fd332d5418b82048b5c9665a926ad10249aec82a32a8b26373b13e64840da4b52575120a64d0cb39d8bb3249f31a569564f993510d38394741968c927d4327)
(k 8 18 0x2bea991f102a741e8647aec531125691645d1e42d4e67b8c4491e4faac5d8ce42d3b878895a90719d0f5e90f478a74fb4c1771f3bc7727d125691e23e16a309f6994641cc971a842350e4bce32b48d9392f3dc9790e899d8ca1764fa1e5990f2cced9dcb55d276919da27ced1ec5d10a87969079488786a6b512a243ebb6138891a3d1f45c4f6a31925691a3699c3446acc699564591e25647aacad8f96703a089fcec3f99c8f0871bd1247916bb12d9ea5f0f20cc213f274ec8193e4bcbc71a06878bb40c6725f0f698691dd594191687083968bb27e1a45bdd022d24ce5a45cac43a9e8327c9ea5e8590e4f52f69a070f50856c7d2311f409065e90b0b2a24dd1f4090a5ec3c4097a93c344089f43e77030552061e41a8546b9))))))
(br 90
(br 152
(br 168
(k 7 14 0x10b2aeaa28c8f2bd1b2acea6127cad0ea579449183b8c2834ac5c9d4ad858a321c9f48c3aafd2f5d4ad8c8870fe4e8eabf4be1e991063aaaa879761754be164f9564dd54752b572d15645da86ab9a68d851a1c51a3cad1a64799e59a64971ee71a7d7249899a4e69a570b2930d08733d270f17f1b6188512b3b90b0b4354a81)
(br 174
(k 7 14 0x5097b0b1024ea53172671110e3448128616ad13691845cb74e90e42a949330d0245d72bb24621e2e88a7c4fc814444da5f0b3aa53550479768728cbf6184c90e99a74a15297217accd2c4996ebf4be530f)
(br 148
(k 0 0 0x0)
(br 192
(k 7 15 0x297259695353496a6b7593c2c2a6a6cb496d2cbac9e169da671f04cecb2d556168fc450d09da5896a66a7c2d1943535286eb230699372d55d272ed7e99c5c4ed33136a1c2e5a42d571f64657a1a8fbdc0755c8ef6194b7551814b4750e5a9aa9b0b2771f2ed7e33cbb2951f536970f)
(k 8 21 0x26ca5534b9322af89b294b9b6d9450881285864d94a5cdd4ed2169593a2e2d4d95b56c4b7a8e40e2443d1951ecb6d274b1de6ce5b54d556962ec51d724994b0b434af7b8a12ac1c6a3a7e9923c932757e2050e5d94650b0c9fa669194725d2b8592d868a333c9925e1e50ae438d333de56a3abc8790f9aa94444a7c2f4355ba9848f95e4d94d5556d43d594665a88853cafaaa6a5565a61d082850f30cd54d17e7b8bb43cc32dbc89b4642169928523ba881accb42961e7bcd5254e9792fc692054155559265db992168fa1e33ced4393a21cd12649b2757e20ccf28eaa94a992072214785a3f6d2f268a3695d3555a5851d724d90252aab0b435ee2e6b249)))))
(br 172
(k 8 22 0x14a15b250a6ab483618fe5ca5e52c7c3c972b8cad4229495c9cb920da32d1a2cc943350899690b54d43928f29aa4e49d4791a562f32d4d5a2b0830d574dcb93ae047940c344ae5b4110b53d1f4de5a9a93f0312b76861a765dcb54f49d3313b51d3396cae164ad378194149d338fc4450aea6885c9d449cb32963e9b9272e656a13465a86893cde230f02ccf2c349caf13e0c49f359768691e59ae65a2bc872e47d68ac207b55f02c32e47d40a83191a2b885c94a93a864a4aced9a853542689d4ed4d61a2cb254d60620693b4632a084d90261a4f0b1db0388da44ad334bd021031f8585c93b2d48c87a4e30c8f96671ae65a818c92d14d1e4f721e3e49a5a52a061a15f0da08b99a830cb949caf8caf32d47c2e4798fd7457caf27e4e9684fae4c3295023cc362351)
(br 97
(k 8 19 0x2331f1031723f1116396a4f0b23e95c0c24ea30f22230820d044b9266112b495065d8fb1144897215271dc8f27c34a75024d49b1064d95a34a529310a4993a814c9254d426d173a95a4fa1e93a36958645e8ee9598483a2e59e3681da487a068da2e8fdd5428712d4d51120d0f5086134d02a8911222510fa811846918147e5a9aa8292a850e5d0a5cb69241d0fb8887d2c7da8ac2142b0d2e522963e977514d42a8d24e95a8126e3210346e96a192887a565da3f4b889e45693258d27295034ed2b5542649d1f632bc8834497351584c22884b8fe7695a7743d0312e569a49d10e1f4ea34d354ca4d0247cbd10b46ccf3b23f2788afc25727504998b24cd354ed235d95b198f8bb2b499a7693a5681256a18588f936bb4dc9f8888749d3b4acbd2571125694a861e4de06a3)
(br 147
(k 8 17 0xe3294a1a6c5fa5eb3216a311e5990b5194323c42d1946cc669a86a72aca343886a2e815848bd048fc44b3529174351142d074daec26ad1b489d8c8644a5b2cb44097652da6220a52e4c2a3dd569a09254d575436c221a59cb54116e26e8f1913b5291f2cd723ec444c97335a8cac959562acd321d2f8b8509a257c35237ba0e9f07946d0e1d57234932a0912172a338cb3408a350ab427d469797e4b5174a52f52888a6b2b25694b4d0e222a31355b6a250cae170f)
(k 8 17 0x15643da681a1c21c8f5d9c681afc69a3e8d9c623d1f5d956f72168394328d372d32b50485a0f519684fa964a23ca327ca12e4448a327d7351888719764fa0493264a113f27d03445465fae66a28c77164b32849f3c911284a509aa86a55da064998c449a24f91e50954ef22227d4ad34385cd445caaa56caba8ad295cd5254a4fa23e59a5f2b08f48d335396651aec5465aa6a6b0f2b4438faa8a529f8ccec81a1642c8f40cb34ce225093e17695c2d0727d6145d410932747d4d5a244ac3192164fa33510a3a38ed5465641d1b5d93f119da6c779564d9a62fcab21c2adc695bde1a48d1f8190325697a3f3b48d6117351264a8a67418c89b34e2e26cab10347ca3a3a564fcee22af)))))
(br 168
(br 78
(br 152
(k 7 17 0x102688c2a3cb52726616a3043a872d4fe1691b1d7b55c4f52d85a468fcccafa5e9d84d2fd8630d0e21d4a30c43afcad4c87d29cbb21ca5648a568c3c2895a648c213b87a7ed738d33408e24dc1430d8e958c34be1e99c6c2b53247d9238a36af)
(br 82
(k 7 15 0x47c5f90f07102688e24ecd796c2c688e2224614bd3d17e979c4d196c3c5f8f243a6b1b099a1e9e9071f23c7d44889309662fca347c5d93e63906874083249fa49f43ea24f21668f8fa79276bf2ace3111075c52b4d4e22bda329)
(k 8 16 0x11c9f4495a358ee4291e55102559a688d643c96623cb320cc22549f23c831064f9e4e24ca522b5272063597e43a0a891c4b3204aa4142115496a6a2aa042690e22902204ab11acb0c5193e6394d1db112b244546a4cd45f9472923305619f428e76948a1a0a409669994695cecaa4d52920cfa40d4141d054d495a7711ac83ea14772566397664c464e9b0ee818e220a612063b93e891c429b6d8ca669aa04aa53449a563bca481a3ec0cd4fa07d40c65334b420e7d4dd03354f6b2d7111aba06518649af054d503444888c268a8cfa14682a36c91c4aa2323ea6a8191f40cd7829c59124e51a06d1326b2af)))
(br 60
(k 8 17 0x9f2fc13ea4a0e5ba56da106b228caa28d921c4519055956b0c4a566859765199232a5156b5c2aa360f72d946bb2fcb72cd2a344411675956a6c389760836d0e268d652a4655a64abc4193e569665e95e30caf35eda990bb4a8a322c87266bb2dd122074315f1f0d7858bb9dd5481e744eeab3d3890338d66071cec6b552165db5cb38889f26659b5caf2661a2cd02215030451f2cc41d5359d764d93d858bb25c9b266568f9c657966819c50dc8a92a5)
(k 8 17 0x35ac96448114652c7121d2f3ddae21691a8cd72934b3dd3d4be4e0d73faae874ccf74bd2343e9e48c58d53889a264a473d3dd4b1932f9dae4638c743a1e193274ecd7519ef812768f90f47cd79793b23cd743886a929ea5e85a232720cd740c85ced464ed4f2dd277ba945286567a86907a09049e9ee9790e879c5721c45ea25a20ea71a8c9741c9b295022948793e529c48164d64449a2408c9206b2950649af9f4ccc78585da8e64aaaa331e3e47d5f4ecac98f0b4f6328d843c2d471a35928691cf61f31)))
(br 180
(br 150
(k 8 18 0x8593ac0a1a45d0b43c618ed3ddae579e4d2a11794e8e20b3434d74a9a4a3324f24bc7913b6d5097b111434ed042b4b326942b6a7a15a6928e5230864946af26d3ad104da74b3938da308a161a043250d88981325025e9a24ca7a851191c48c8e299a169d2f6221a70743d030f30b4349ea154220e81a1aa1a08952b45e9b44d919579669d688ad15a519672710f42d3ac340d6438cc92ac8335cbb978b7324bb4394618663a84810a1309db113c8813450b43c5f8f25190e47af3114ea94689411bd354c9da3a84da064c92e4d14e4c92e25c8f40cad2657e4f946ace04869468bd0502103815c481a8687b454121f292832f21681a1e97d641c6e242d0368a833d12b20e169b90b2ee1e86a06a0a8d0ab9)
(k 6 12 0x34d254f54151d290c9344a192a530b28305102a0adb17068cee0e92a5e94a0aa0c6c27b295090268c3c4fe4aaca829aa668da1f11))
(br 60
(br 150
(k 8 19 0x4ed86155ae57db44ad036ba76a520e818bb878b785a1b5913e08b4f55a3a9064fb1c76a529ec3c42eb294ccc9595a818eea361845b0c7f09348d8185a06bd2dca3256b36b8c72ccb728d0d4d899a1ec31128f96649b1d4a4cca357a84ac91230cb714699abc5196e99a6c579ae4d9a52a1865b9c693af4b32bd4212735eda4cf02892bd922bc9b0a332571579862d05b81142694e8c32dd1b40c938fe51b8c2c9669d24e86a6abb1ae6195535ca19dc2d3352c4420e87b0eb29d8ad1041ed3ab6d241ed3a3ad6702286222a9491069d284391854a81176718ad3249927c2755a6493f3b4d8e32ec4e9326d27a9dccd0328d5ed1)
(k 6 15 0x27a2168b95ea51f6c32914b254d559081d6581928691f6529a92953461cd61ea11442964a811768fa5e8da069989f2e2afccd034fe4a27657a671f9a9591178fa94699ec444da363ea1ed1))
(br 48
(k 8 19 0xaf035aaca324d866892a349711562e9c5415ca2475043d726ba8cab24caf2f4c398a82990439ee97a82a728281a8d72498a0ae4c34ca043448148d415c8bb4ad4152852a845ec44812554d1468ce0495a868fd058610bb8a845d97a4ac458128741465ae0feabd04d1625812dd0f25e4aaaac0c4519a78266327bd952f4f5419390f0b2aaab9294c3859ae1af6587a3242d0f5061a91a8c20ced24cbb6195e6ba5442cbb2e51bb8aaaa6d2c1726194aa335d3385aae8ba3242ca72ec9353e1f3d12b51d72579ae5dbde6285222949a26bae2518a13461e30cd7186419aea34cc30e22b89a2a6c3caa23caf2cc61a84816052735cd245d233dc5d906919eea3146859ef3335c2ed866bc3e622ecc935d0b4cc4c4994a616819aea313398a522dee297c3d4a9d)
(br 36
(br 78
(k 8 20 0x40cc31a64a8ba0a4293530e821544a9a4a596a04af0ad214b3254bf28d8646d1753cf74d8316b94a578810d29990b0b1865990699a7b0f2beba214774b4af465321027bc7c26ca545d032d2bf323249520451a663265b0b4670282cc420d864d94a2c9654bd6d64852a67255044da1651a1e99cc420d4a61a0e4da06ba575994cd6d9e85197ec343c61cb441a6d3d1764f90687a5a9ea947d44c445288bcc45fc446194b2d41502579c4ae85525b314d981465355b4ae92b3157859a8cf721cbf324af1363d9c54a2cd0f40cfad1)
(k 8 24 0x410a594697906221898106b164d72cd0dacaba21d4f4f6cabc9955e58153eab1142ae41868988a9429c852094a951729aab438c752550ac914427aaea1abcae495429a44a8892be22294bd254e33b41d49b5c92a59d050a71042d199e8ea51a1e53a92b9428f726ca3568852952b310512544aa7a769ee8598a6422e4e9db02989324a8554489f43c64cec64c9c254f7b29955e5556667b3142b441a55a4c90a2a94a81))
(br 192
(br 78
(k 8 19 0x324892ec8ca22819174a542c31a24c942af35c224811a47d35d29c689394ac927cd330cd73faea34489284449030b45d8e2ecd351d3fab8af819110fe63cb6b28708192a828b90b988c92262294840932989a22c9fc2048920d36c7276a0976d796afc61936528810b24db2489889ae9b9254460635d318ca8c4d94a81a76ab95e6b97624e44a524c94264c2d46f7034a04d12bca12245935e66144893f946950b76b93224f254099305)
(k 8 17 0xad2bd41444268d22cb44bd0a3288823443234a525fab2b92642e4a34349b208d2109ae8913156ab21364d1449f0b632912a35c9323b4328118e1924f97a5d9866b9fc50b1cacc3d0e448a0a22ed2252a4445ecc4209a244902b9102a5518c92f4af35cbb28dee8512e498d22f51143c8895ab926cd7448ad29ced06b47d17449da67ae5021866bafca34a53235c6b9724a54aa317a6b97651bdd0a3108ca24ed4a5462bcd72edee4397a1a2889ae8908f1948326ccf24d4643a04da55))
(br 78
(k 8 17 0x8ba0e7baec98b252b0ad286168ca06a322e81a56878bb11250cb67a43d7e2624c97f2d4a50f25b1140d1951b0c4f52d35a7e4b57e7b92951a068cb5c4d9ae7d0d72ec34e168d9770f5f9ee1ae8126546a522e81a2251abc40a8305055ac8324b496a875953d25466e248d0553525b0841e5a82d668230ca325487888a34b55e4b496932872cd232bda249511345293e87120464c454a4448f90f0f0f745d3643d0e52cb47b92d85a2221e1ea115e18a46aea1e52b44878bf28cf7294879695e994166399)
(k 8 18 0x11925427a919fe828892b4f2224ac9c6890359095bc93355d199e9db3131c9897a4a8eab688234ab264931465592b502135a210ab9888d1949b4cca82b88ea13e6ba7661a824d9c4a31b15cb451144898912a4ae5022ca769a13b44dcccc5414c8a1324bb1425e9325db5c43c85a066ba1ea34a5425e932c325e5d9ee5185d3dca3cca942625d1424c8bbb19e9ee40d0d4645e9339951a5ea6aaa2664c9461c7633db8a923451144864507acae33d5361e94ae50a31)))))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private theorem part3 : ClosedState 0 238 (0x1001000c000000000000000000000000000, 0x81e7210400000000000000000000000000) :=
  (br 102
(br 133
(br 114
(k 7 17 0x1632748c93a472d28259c9129d519fa8ea9a6a196ab29cd72dd53a6a422ae5a54c53aac9d22d2358cacc746c14148932ab2747999ab697a361326baaeab31c9d9a92a96c645ba765198e658c7539631f)
(br 90
(k 7 14 0x12653abf0d34c7523e35986c72e42c698ae2998685b94e68d8e362fd1f33d074091f29d565ca0cb195d296a3cd66231d4d4d6324d523838a5a9eabcd5415655141d475c61a9124e8189fa46a3aa30d5390d14eb9a798e90902484b10c7b1b332d4d53b83a7c5b8e6748beaa698d3449d5141ca74ef16a9a632d4bd5627e754d44c6cb2d485515c859d472de32a9d65574b5414d49fa4e53d461b2b)
(br 88
(k 7 17 0x13523ea9a9a9ea5a4f52b23296b5d1f4c66aab08cccd3f22d3147d272a27d4866a4d65ab929ab092b24d1f4c66a96a044d92b4654f4f49326d319aa3e91a74a3a423263f1b13349e9ab0a629e9462e65a6526253a3e6ba36a5)
(br 92
(k 7 12 0x2a33d27b2d43447d314651b424ea30a5fa3e9f9d67a27f3126751868751993aa753d96dd4999334fea235c8da7e759892b4cd1b2668dcc69a9e82ea0c3fb24c7133959366397e839d44ce56839949998ed796d943a9792668c9d53d489332633f47d1bc089dcad2f46d1f4f53fa893d9096335d3b2aea8a672b4665b35)
(br 91
(k 6 13 0x4ad2d4649f4353d14fa3a7a36a566b93f350c9544d755a364f951868d79ea544acd7559028d93e8d0954d6562548b1dd924fa742ac8795899a39ae4fa94c7)
(br 95
(k 7 13 0x10d46cc7093a74a0a6b0d31cea84a8c40a12339168da54468f64a92626a9d0514a9230d51b24c312a83a4214e48a5448d9535958a8a5b650fb3513563a4493a7a2ba0e539269564aac96a469ea3e2ad3b98a364b61a27b2d424c746d2157d3ba393f40d092629e9572d48656a518e49956d7)
(k 8 20 0xdad71464b8636ba549fa6690a6a8d9ae8d10d4f5319fa3646eca40d1b9aa424aa444ad0e2b93d24d2e53a0e6ba94419164b9262d2a8a63353e93613f98a7a83aa3651163acd5220c7354c4506be97aae8ca0ea5ab72d4252124248cf55123e83cfd2a595854f52b20f2d428959ae8313a418c248916498fea712a42c1c1c54f4850daf8de4992a3fa6d4ac92ca26493244a54d6621cc9328e1a1354c8915289155cc50d6593513252a6aa70791fca8aae2ca665a4592f48d573d1570d6b86ba6aa732e3235d2329e0e49d2352c53b5d4711649946c91de3ec712a4d90d4f59623e83b0a96a0c7d10620e63a453631d336511f1f46b3532c21e564b9366586348c8b4853f4b53b83a55563c84da653b4f4ab31d4ac3)))))))
(br 143
(br 101
(k 7 14 0x1565998e9bafa72ce51b04aaad1a2bc954c96212349a0e710e33d4750d529394dcb14ac7fb29ca5ad444ed7e83a7aa791b4f6563f84ad075598673df54199cd455a8e5395e589865a98e9a8914ecacc74d745d2b999ca2c63719)
(br 141
(k 7 12 0xb72bd3b324912949d16e5a92252b64cf2c486a6a5356b4bd3b54d4fb19a2254aea94b517e68cd5659c8d92d533434a998699cd52142656ab13b51d379a8a70c6ab93895b3cb1aacb18c84a91eab4695b2551933cab2956eb3)
(br 145
(k 7 14 0x14eab2e4b1aca629cc74bda9f5d1b30d14b9ca673d0c29c4b951d4b526ba5cd2b5263a4ce1a35d2b156a5ccd399e9492e4b54753d4de77512ba2acb32eb3d596725ca1b6d21a8e8ab2ccc3ba92a5a9624e858dd4aead67e72adb19)
(k 8 17 0x2a659a6f3549d191564f54f3fa762ad3b938b52c63223aab4ee6a56d6e30cb733d172324654fa8919215172dd3aab2a73b59ccc9a8fe22ed98695121b2746499cd4832953a43491679624351d2c565294999fca8a9210f6328ca895f3330d3b16b53a685396b514e61b270a74289d3451d29d2a29d212554a29d6ab710a4a94a8d21a147752d67e4749d5254199c64b1a92618d954563a9a7629aa0db54f58d3b9c8b9a7b632925c8faa7d44af99cd55633cb123448522589a25aaad170b1a6a5e3a851214972d52155a768bd4c4d55697a7667a2e5aa42b919e97a2ea09179cc35672b))))
(br 158
(br 154
(k 6 14 0x98b660663cfd37544a38d783c8453d072fd6335ca74de073b3248e9ae839a6b1cccb9a8e9bcbc51d3135ce981cacb7)
(k 8 20 0x16334c27cab8192d48646959ce5ba9c81a565bb3cd90958caa73645995e6197e9d15e618bf3aa644293a4659eb912b35ede33a5ab181a72488d348d2d0b154d47818b135e4669996758394d31d3b35cd92dd090a99aeab23d62679665f93a639d62f7504749f2451eb130d2b2fc4fa74b31965994eab1ae4f89b53b1c186b33a6564fa8e1b33b265af378189b32cc730cd32aca783845accab16695a6684a34c326c4dd315897e27d3ad38b84faccbf26cd739c8329d6ea505591e81b64b3468d94d8ea3f89b1fcb35390345d9e1fc59a6d3a2fc9d2cd371932d51e321666bc5ca5344a75ba549b9669ca628b88baf69b9591741d4b4dd1d22f5f58e664cca7919034cd1724699a975d4dc4c9a2678d74c5625ccb45653135e2f39425a62672b2fcd739d6f65))
(br 103
(k 8 18 0x162418ab4dcac99ac693a8e1ca96a7e9092699a6c5863a72aa29ca8ed39b8e52ac9b6193154448a728ecdd0d26f47163195992716eb1a7e5ed194fe6649a6c4db0c4d94e4e64e5ba8e5aa32b3a786c972bd9229b0b74dd474dccc4b90d5389125cee39536d322cc315b5ae4e9ba9e979094b68eb395c6c59a969b8ee5b84b6b69ca6e86a929b49e369d84d9665acdd0d698b38c85a93ed32ac5c9864a96e2e7229b2ca429222dd334652a5aace571728c96a6a9c96a2e4b543426da651aae5629aa5a932715e5194e5aa1a5591ed399a9e6392d4d424556519625a9339acad8621296a72c39dc1c4ee6a9997146d473949da36a72769aa5a8dace3251d492b33326aaea5b3b8389d106ab46c98a5ab91a651a9c559028d97296acc8d851abe9dd5d1b51d6683cd65703)
(br 108
(k 8 20 0x97a9a9dcd439d3b4bebe2d496ab6a0a956eb68c95955b9ac6c324b296b4d2be97a96a39871d4d8a6c74c95b91a51d1d9a91b2f251cc92fe62599af354ce07371354dd478dc9c93abe65a6e469aea8c8c9396e5f92323c8b4ed036b94d9b9971712732e2e39cc351cb70c3b2a8f2714a4c96b518d84c5569bc0c739869fa8e2acb329e4e468b55bc6c9391a65c5e9a051f22b8d9c8b2cc91a694a2d6a31b4dd5335c52e36a3aa7318e8b314b534c38da4f3135e6b2b16355a4612ac326cc927ea8a9e4e54f56e4e42aac255369390aa72a2475319a93993ad429d2755acc9a84ca6cab2056a42966b78d895cb5334fd1b4e4cb8bc349ba2e4755d81a664dd0d91852a6d862569190e9db0e4f07)
(br 88
(k 8 21 0x26ca7559869da5e7394a9a9af512c2539734725a97a4216aa7cb46d4bd21a392d236673749c64a9e90ac253cd12d68e9986b26a7d24299a8eb395c6c1f5474dce72de572325a536661732d46c564b9a6a4f33959339ca42a4c5c95a0623ea65a9375dd6349d3e739864b4b59da464b52b4ed534dccb25a5aa728b94ed348cc3a38559865aa76a78c34ee4f4d246a8cb493a7696cd667075744b53f8b896a6e069388b917afa6c2d44b55d4db962ed31ce8d932b749e664ad4f49e6b3111d81a4e73aba97a3646e6610348d2730d1f475451b5a9374bd2b2e55d46c6ba0e8d973334c66b19)
(br 73
(k 6 11 0x9b2cd2386a7e8cc6c4655b27ea69673116e4b5474ee334f2324696e69a3b378dcccd70999b851e9ead9af190ab5f632b2cc5379997f0317398a969b8cb35da65b96619775254e52d63317)
(k 8 18 0x10334d1b0d383a32c30a561a5e9b14a41b1c6891a1ca9d9f49583893a5a8cc1d060ea398de4b8fe3e92ac94e4910fa488c2469274ad0740b9536ab1566191a4ad3b4c519818699369da9469a769f234c34662e3a50d5352b4664eb32ca5993eb912a5c94612795a331759a9e46d4f254c939ca33b84aa2ec92048bb9536b712b34cb983a065b9668dcd42e49d54cc74de0627da65993b20eab34d5f9989bd1e5e2ba86c64d357c8ca1b47918ab28d3b93813f1f6be9b46662919314dd5b59ec69da9e97aac2c6a7aad3baf94f4765e7b0874d99669967478d8b92d4cb48c6596b1b1352d556659473373825b5f16d734dc3ea3a5a94a4291a41aacd312ab399c6d6ea7))))))))
(br 92
(br 90
(br 144
(k 6 9 0x24f0714f85c9537151a6a4a9ba6b1f19e44a3e6152d47ea250cac85a3e42cab2bccf47e9f551769ba6641d9f1d)
(br 168
(k 7 13 0x7b41d2321c5d9671f12f4d5554ed7e63c2c63a3e59a642eca35fb9c48aaa3f8910d683858a57687d2fc489068728d3a2048526ca52449d5db0c40a0e59874a9c9b3bd072cd3728da6ab0bb27586539ce59a5e9f2166986b4be3683a66cf)
(k 8 19 0x1034ed1b4c45d93f5d256232c32655d4c5474d475371de67a3e9591fae895a16cf2bad3978ed575d219c8b9ce9190683a6a9d13a3fc6c53aecab20e8b9ded343a0642ca740cbb5fa44a0ac29aaba4cd1b40c8fa675d9894b3a52f206bfa793340d5dac91f3b63b9911f4d576918c32fe3646ce999a0621d0767aaa49095c9e4a5c61a0b395a8ebca9f271472ce4e77c7d31a692741d1f4ae6a47d5b4c6aa2b72734d23ae955224ed576069b93534d3742c95a6e8f93f275763aa8ca72ba3eba4cf99e04699462ac9f102a52846190652a74a3a25764c8bf27cab2564fa46c32369bc9c4ca2e55a5e4fc65da3a483946d325e8dc653599851a9683a0c51a0e7690723cd14e94e9f1d451aecc713261976bf2aa9a9db2f858972848f42c819a69394b85a765da36874cc9b942aacbd9f2d)))
(br 78
(br 132
(k 7 11 0xa34bd4f1865da16599473d1de9196e93a16a7cb47d21681a369591f41d2b4b4bba5881cc51f1f54625b0b41d170d6509672b47e7a26428c9b95a3664976a55fd94528b7ae8a314abfb290ba68619665dd2c5ba8c85cbc5bafc4a42e7b25)
(br 168
(k 7 12 0xc33249921c41d1fae92746d33a6a7a31ccf34d33869d481a363bd072671fae89593e63c0caccce7a4dc5d9673d53d2b96a1aa510e588e20874899327297633289f33cb153cea4292d4cd61748679d485acd9433d472ec9f55cc74ce4e9795731c4f56286cce9e47d2b27d4b4f67735)
(br 72
(k 6 11 0x33cd31631b2fce7262a78b121cbf938e74d893a334d40d4117f3127e779a73d3ad9441e4e99a3e73a4658d314ee07251de5da0e93a668fa3735)
(br 186
(k 7 12 0x10346c264cf4bd0a328bf5c4b12654b2d2662ccc31867f0ff4f4c44c986a7a626d4ce5a24eac9373340d3513e4c53595976b89932d18e642fce92c65a27c5dafc91a16873a51f6391f42ce92c6664cc2bce7289624c8652149918cb498a8f0347d465c51f51eaf81)
(br 154
(k 5 10 0x9797f0349d3347c63a671b16626f274ed034bd464dd0d41d0b63999aba672d)
(k 8 16 0x8c9d29e91b4ce624909f34cc31a4512c49924ae32d058c9e5a40d1b1624f92342d9273cb49275262b88e9ae827cc339c8fcab3359262a7a7a31cc323ce7ace2469de44be4e99a764664681d74932512546c649332d3a48d24a1425e9da83274cc4da630312f63a671b15f265073a8b228cbf30d4f4193e28d2f4f50b5b4b1649314f54f56458a7a98a9f9995a672d24a94325478189b1928b94a4dadcd351e6648c92a4652a639993869a3e77ec6768d8e9264cf19e5897e6504f97759ca94d4c73264aba49ef2b89632509598d3b2654629e93cad1b4ecc9164c72ed7e58a965a311032dcd39884ca8cb14cc2c6daace965a1d28ccc431d0e18e874deb2998428ea4914465518a331c651ce649d4bb5f9d20bf249d46558cb6ca4ed231d33340c4f9763a87f31d0e294752ed465f9d24ac9f42cbb58cb64b81))))))
(br 72
(br 144
(k 8 16 0x11a55cf4838999d57d8f85055bb69d275a6a3a4ed330e33aa7f235f51f42e7b7527e2c4e333c819c642616679ce759595106f27c9b57a3aa8b8ca72de8bb3e6e38caf28c71a16758f83aa17092174f4767a08995a7a77a3e858fb4f2a2af8cf4f6167791b0908d95a7a77c755942d5426f3393917af89da4e95b8d474cda64ed3322c51eb2aab4d098590b9ec9422d3f5453d859a62174f81a3a47d379da3735)
(br 168
(k 8 16 0x2ec8f84cf54d4348ca0e4669a47d0746d198e8a329c994ce1a7492f4cd3f42e7a4ac97a32a7c2c8fa56859d29ec8cb3216a3a5ed3246859365998e69aa733232a3a568f9d31b28e48e7e69a670d3add42c4ed1297e7488dc754135ce9526ea20e74ccd3fae88dc9d0927ea7a671d43499a7ea7a1a251332661a8ca8284dd448e3f5d3a90b33c4257681932539c685a8c9fa1ce942d94859a648e1248cb331e364dd4f2fd3d5749b81861a3e27e47094bc769c667c0c679ce6198f1b2a8e92468fa3697dbc47a767194e8f99c4bce948e068de14979467d42d54bc863a76a5c9c85ccc63a3a9dc6eea3e88599f274cd0346caa46ebb35)
(k 7 13 0x40cd342cb2a147549495a928e92bb290b3bd894c6aa1d485d949ba5643a264b4b075b290b574e32ee4aaa90ac28faa326e9f91a555de0b253cad378392b4dd3f8ba4a18659946ef4963e85cf44753dbaa7e42d3d47e4b2f0aa5e89a4c85590273d94cabf)))
(br 132
(br 66
(k 7 16 0xc315171a4a85a3f7b1af570a126c61936a399e5d97a873fa162251f42cda38d1f2250babd2c81a2e5b9072ae9ba5b177190341d123bc7f39cb75397638d3b8f8556af2b0d7266af2d53d1f85cf445d1b6792d26e164950b8f8a745d2d5dcbc47cb3958ef8da064954d4f4cba5f2d858b326ca129cab7193791c845d8ab2ddc648d2f3bd271c677965959125da5f2d858e33448935ce73ea3ea3)
(br 54
(k 7 11 0x23f211de8fa173d23e64a8ca584dd564297868b8d0b9e93d555a642ce347d4675194a58d7325461c4858d6993267a21d311a73d28ceb651c616e93b8d0b47d1238ca3a96a7c2d1f3a8a319e50a168fd2eca42d1f38e7b25)
(k 8 16 0x28d550e741d1f51a652f043946e310ebb38841986459471f23d1231c9f1764f98e874bca33aa944f4a34bd321fca7132519d48fa249726c8f34b2d529742cca334cea448babd29651a42978aaa3aa4838d564297e343891297a432d5754a7d2ba554e22e8c726d213aa5e8d1474853d3b6ba51d1d4ae5a2653129485a7a28e568ecb4c925a98a7b5db29944b55d3a8859ac8ea3c52d551f448e347d0b27e47b3c893e8c6a929e89491d751b2513e988d3509362f54655c2e91a8fcf49ea6e1d59e8fc8403146d0b39d1a409fcbb55936bf23e47ce73ea8eaa1f49b2ec8d2164799e5da3e89284679c68f9d471a3e5bcf64a2ec8947c324fe1fd2e63976bf0e24f4ea449742c8ea4491e8fa8c85c854a55)))
(br 66
(br 144
(k 7 19 0x2eca722d172dcef40d0b16e40ebe07d38e5638e3f552aa55cb48f9573da89de0b733ca126ca7a095697a969fd554d4f6174f2467196e8f93f4b616a8d6442d179e93d536565d63e9b8639ae71c2d1f4fd1792cec9e9c619f5535c719666bcf507a889bc6d6e2eddf1d23e2b2a0aba75256894fe4a2ac895d5855469a535511f63b27)
(k 8 18 0x165474474d74dd651c89944a8d2f3a46b959958cf5dcf4419ae8e95939cea23a95a948eaac53e5693a3abd30c4394697a7ac971895d55316c4d8d954d186639af595061621aa7a0d2b21693b12a0b24b291297c759e490e75da1664a3a4c855ece50ab2e3206cf42cd72166bb1cbb438638c475518757494f465374765e2ecb710b18d6455eeb311774f9ee6438d0bc6a6663838d073f9af8d132c7438c935cbb132559ae5d992739d43a986649ae5da254633c4dccdd38108f35d4f9ea1a2766ba8c2eccf9da9f3d29f2f176e9c28acc64cf6153753ce9b28d74ec63aaf4f476ab51))
(k 8 17 0x2644c8a358e048909729c9935a629993151a7a6049f5890b6b88728c8935cc9264989ae8cac4a13ad949584b94eaca04894392b4dce32ed4653e5e749ae28e95b1a492ee7a2566b924b2abac6e056250c94175123e8b13a86a7793238c4c88935c754956274e34819c66b9de9ba8cc7c0d5471a165d9469992b42ca72eca135d3328eca26f8155519575633523e3bc8347d3da79ae29f2d5744d9a677a173d47c7199e85a7a8fd54ea42d4157483a2e8194785a3f591c68fcec5ba4e85d3c85a3ed710b47e765ba9f3d9292728d3b4fcd335ce73288e96d58c1c9dc9467cdc67a768dc7c6ba76aaa3e85cf66b21))))))
(br 107
(br 134
(k 7 13 0x27f2332d3542c17585cc52a5ba4a97a3a9accc3bccb595076ca6a2165fa94d99382cdd24aa94b74766751216a8a6a48ccb29d511312fe8ea0c2d335e90b28d41649a605da5eacd1e169ba66794d54b2d09396f1f29cbb4aa6a989173b47929d2d4c54a29535999595d5074cd2d28ca7699df39)
(br 99
(k 8 19 0x47ca114e2c69fa4277a4e9aa7b1f17e96a7b0745d4a47d3d50aec8fa2ecb23e8ba32b32c21592ee72a52163e05da6e599e4d9529cb394251a294a127c9932cfe0fe74d454e4b4a148539779494c53793a3323091a94ab26d762428caac3a6a3232a29acbe3eaf9274651f5262f33089395495451f529334252d5565e23244cb50e15348cc3263333ca94136a89e54a55a642f4bb22c9b30cf255a84912aea39252665f099e93330d0715357e769195f5de673d09354d4a50c7e4224298a5aa55fc2c0fe91a2ea52ccbf234bd32db22128d4c452a629b4d5254654e12d2467a8ca6a90d1d5f2fe1703)
(br 155
(k 7 17 0x13d1fc4954155547698d3216772128e4f4ed91a57393950913d9ca4272ccc91a6661a7665b64648b2cf46d0db2d14a2967a36c8496cd5250c327d23a8b95621515e91a2cd7f555954d4c5174944c8daafcd5b227b511635f46667031214e4b125e58a4251b6656484d99d89ea3aac8a1aac853949646ef1232bc99769b32715b1df55594cb186e59c8ab394cb9fa3245d1999a6a458cb5556348e771f)
(br 64
(k 8 19 0x1354bca4a3f27256a4ccd1923e53a164cc2de66aac2d172673147d62e50cb57525555232a95557525aca3a3e8ed4753323f354948fb948593383a2e8f9da795287f3b4a70ab8fa0e77aaa69a4695ac5221463fa94e51625517659962911e52b2107729cab5d96e59a148ba463ea3a8392f48d174ed4a9a91748d2b9f92b42caf9368598641a0ea548e4e0b192c2c55a468b96e2ad1752c7c9291758c1e66d9092a56d9484d34c4e55894e42cd922ca35f96703097c7d5540cef41db272a62990ea14a2aaec95a7e8f946b74c503728b740ccb155535624a8ea76c84f20a53bd762a96f2142a846197e5ba5e2ecc32dcb340d4309)
(br 71
(k 7 17 0x34d862ad77334ec2ee664ed3334ce592a924867a8ca620bb99dbc4cd599eaaa98d4e5a84c2c2acbb2c4bf4c52d8594941e768cc9c266ab2ee0e10b476a7214b5399e90992a628c893a7721b0a7f2313b8590b48646ef11a9fa4e8c8cb30c7f24e8caee461873d41d1952667171268b898c2c9894ad95e9464654e1fca31464da3291186975895e2c50b28d7f03)
(br 129
(k 3 4 0x2c4a74cd0b)
(br 176
(k 6 12 0x55c2d070a355c9d3f26a30e459a70b45d072768eaaa9fcf557210a52f4b13655751133265564fa8e1424c962ab85a2ee50649325194283a2eab95898a7a90a5eab8592f4c53f51e4709)
(br 183
(k 7 22 0xb5aeced55cad4f365330fe157395055b4b4e55a4d99586caae6690c5d4725a9ca426ccec544b730d654253f48535242b19359cced5616eab99a331f061891212aba729694a50aecc930cb74a90e749465893b90cac4b65717559a6ef2664c5571625dcecbf4bca994f9a83697642c7d253952d27d5f9d93b53e5697c84484bf95a4a96a624ae5f09242969b298ccd570b)
(br 190
(k 7 18 0x53ce5561759c90a9fdad2f54e3e9141d0923e9791f496a721395170e5a89b24bcab84a4e0ca839caab9c9399ea432324283a2ed320e919362152548472c1d56af8e524c909caab8bccc16333555564cd551e6a22ac83aa333555b21f5592669aa7aab908b726cc91f5591125f99250aae130b)
(br 50
(k 7 14 0x17eab22e4993699a7e65a5a859394c52519d2d3646592f21394bf55ac459a664999669a16215254c442a663e8da72a24712c556bd13653a1613f45cc63693e2aa446722c255b290a144bd514c6170955b2425db213f4bcc69345c8b19cd32ccc32fd22a5)
(br 204
(k 7 18 0x4f51923e2db21475099ed4c24283a7a74a5a98a32ab5e9922ad3150a149593d23a91c7d3141d564b5314755f9992d27a96aad3185a54849b2324b1544d92a2911e52a25aa8d4d0b650a7a3ab195a8e8f91f2554798a32e51568c91a0e26caad7a47d3342c84a62ab50c946c9427296d5355f90a7296cd4495354f4a790a727288728db2a5)
(k 8 21 0x1de8b96eb33248fa2e9fb0c930a130cb795a3e9a9debb22d0726c39a5e51849db248aae953a48728cb1a993f4e52d28d2191898c8c42492e2e473f4653549c97a47394863e4f51927a8fab672cad218b95324cbb8385d962ef16272a425fa472726d194d586ab1193952d48646cb2a62ee0e27284cf454e7b218ba8ed315349ea29e86d364a3968ef47d35908ef41d310c34854a8ec7e7272cec4b92753e4696931af9534f531525194842dd2b54d65a8a4e9aa331f23269a4ea9c1d57332664ad2349d334c54e4b4e5588a125ab15d8bd2849b264b15b92f1ca396a64ba626cccc24485a89ca24da623eaba4cbf56485a9c845d9b227a98d7c9ea4b5749cbfa9cb44aa4292a5a2af1f2667a98a5e5fc25570b))))))))))))
(br 132
(br 78
(br 74
(k 6 13 0x15113e5f977651d48fa6e9888da171f4c6cb4d195b6b3a59a62a7a0e5da6e97cb42a2b0cac9f619a242d1f6497647cabc2d0339ecb3d29a988c94ee3e3a97685a5ee5)
(k 8 16 0x97d24324bb5fa5ea5cc44fd7f59d2f52e3e47d2fa488dc7e7223f4b98e94544b78fa629791f26d312ce5623d318191f23d3185cf49594157e62978c94ae7a9b90348d2b42f4b2d1f45063e83a2e8191f8d91f91891c7cd1324524d16a63ea5936a51d67223e50b0cb32fcbb9585f9772b41c95a163adb57996881a8c95aae48a3645d4757d9f1928de4464a92ab32afe6216f171df2b0bb2fe3e2fcbb9695795c2c5f95e59c0e7b6520e5b864926a7d2ccf2fe3e18631c932fd770705faecc993a9f1f9da5e31cc32dc63946bb1925dafe1630ca11f4bf59cb3958af4f4c730ccf42cb38185dadc5f947a5c2e4725055926e35f84957ee35b9664c5374958638d8e21d9e5d9232dd461466191b5f976b717e5dc9e3e47c52e3f234dd032b32ba891f4dd035452b979254bcb2cae16e5))
(br 94
(br 141
(k 5 15 0x91184b71d682a8ac22add5310a4dd5474aa965fa434d394a50a8cbcbf52e3e90a635d1b31d)
(k 8 16 0x8fa2ebb24c45ce54949795b0c8fa432332cd325696a7e4fd1f9ea630b14e6cc0c509122252247464cf5513b48923e9891a9eb64a69664f51d77a16914a92b53d0712a44c7d3129c7d2cd0a41d490c242c7c30cc4b312a5f9669113d574858fa5a892847d5284ad4997946a597f0b0c23a9131f0d68f94259cf481a565f966d99290b2fcb34c55172aac93a4628489365311a691a444f51d3c92d49da2649124ed1748d1d48a16ea27a96c2d0740d234a8a3c7d494e5312628fa733d13250cb51d5285593e5197f0b2cc85b2cd340c8fc8e4a41d0b5451f4c5ca8f23e5396e3bcb72068fa4685c28429b253a3e65cf46ca632d5290334e4a47ca7544ab40dcb371de839865fa2e47cb7496466585253f51ebaa6c7d614b497c95310cb9791e8fa7ea3cf4bf85a06c7))
(br 76
(k 8 15 0xa5136295a63fa1634d1759b2c4da7a42a4e3f88da06af2cc4d902851fd4285b3c5990e57942244854b4d925a42e7a791062ca554a294a12549f5189528dcac30876998630db228c4196653b4d4a1a64d94e97a95ca4f4a14b4934aadc59850a9c9f8596e55875234a55190e27a8ea5aa59790745dcac712e518c71f4fe40a5a1068eb8cc72168fa631b204f22cc670c79e9652d30827a592cda64adde93b8caaa56939270b18e4ad233b902699fc8fa62a74891d46db24683fa1641b652abf)
(br 80
(k 8 19 0xab11f44adc4d2ec4d99638c8d3bd5e639664c52b5d8b33248f20495aecc7a38cf48d2b554cb8fa167523e98921525315e4a3226aa45d0346d312dd1f42e9ae502ea9f4d4852d4bcc2156c92628fa56bb2ccea1d52d5274211e451d45d44a1451d76818b7678abaac55adcc331e1642d232cd3730ccb8fc942ad7618e55c95314ae1630d392dc792165bd5465c963e25a3ad6463a1dc6a50fe639394b52518663a1eb22462ed04794fd554e455dcb2b4b455c969618753176e331c204ea204bb429caab51d9445d4d71a3655885b0cb7234c2324af4b4cb2ccea9517659851b0cb32ec98a929b93eb72350a484875284adde85b0c7f2ccb72352aed0b340d2f4acab4d8ab156cb30cbb156b3698c946a3e14eabaae161c69b9572b52c95c7c719570b5b91f2dc5563ea3a7e97c2d8f3d)
(br 100
(br 70
(k 6 9 0x17671c1c48d17aacdc38ca3aaa2f2b0b7535c651c7c9596f0b11f71a4695a0629ebf52d2f2de172522e45dc6958bf2de173d)
(k 8 19 0x74712bc353941c69b5d89b23d5626d4624d5e7509b3a954104b2c7d3113daea428f5584123c9ecc54e28c8f4f99429cab38d362aa98afd214bdde17f3193861bbcb229d1e41d1b4bc1c6ab2b4dc8fa88bb2ac7f27665c5d2f1c698ace8bcae7a2cea5a5e9e9c45597661bbc5f8cf278f9254f55f122458d9479273b1767518e459464baae16a51562ad4e579b44bd212fd565783fafcaf3654a7d042e7a979ac87485565195e11e4d8faab2bc55aed4a852dc5552d5d88f2ad314dc4d9de91d544da2e77a4f4d6c893a468ea5f3725b31bc8b3caca3cc6ca24f071c65d94f2b14ea6cdea24bc53bbd278f895a3e98d5498cb61623e53a5697d4438d4f558fe61a7e4fd762ac8f38c9353bbc71a6c55c2e7a53442e5628e3e98d9429e568fa9a9bd447194685cf56e95))
(br 103
(k 0 0 0x0)
(br 82
(br 104
(k 5 11 0x8fa2ee348cd30835593f0b46ccb146c72cc85926bf)
(br 108
(k 7 18 0x9b4f531156a727a8d883cad2342d1baa93b4fc83d552f4951d4f5178f88329c9b98aec7d23c778a746d552551aaf22e26cab45d8eb323a98a7a8ba164f88590e9ed551710e8b94f1f4c49b5dadc9ba628fa0683a4e8590b4f49b9d89b55a2ec32363e8619771f1772b85a2ecb)
(br 72
(k 8 21 0x13d1d4a308fa4e7b1279da46871fc43a4c524934c5655e489aaaba9ea4f171de8ba4eab71891b8c9339cab47d4ebf3b446eaa9896645c438ee8bb8c8fa631b5faec26a3e71976498fe1764997f3b23e989132b778e31fced2ed3145e4e69b0c49d312cd768b85fc7c43a62afc9d1771897c7d374c525919495944fd7e90a5e61c7d374c63681b1c769264dcc77191b5d85f946e33b53d4c48f2cda6cb14e4b89314eab639a632cef1de894f52b53d7627a51cecab24d865552b49c8929cbb24c262e324eaa9ea4a4091e40d8e8718e93aad7f0b)
(br 64
(k 8 17 0x23ea3b1c63a8e858859068bc7cb34c57638d1f42ca74b9312cc4da62479caab23f173fafc164b35da3e76c84448972ac7f5f9164c48b658929651f4c57632cef26c8f63a1c2aa6e3e90b2ba6598f1f1f4e52ed12154451947d76859474bb30a8c0ee4fa24e3185463f96e5994e14690d55652cd314b57625ca365a54850a7aaa3a969174b6ca47c216bf32cc32ce568f8c79d91f9bd555da882cafc9f30cbb4b452eaaaeaca61cc5da7914e559662eca723cb31e58e16697aeda675)
(k 8 19 0xbb2ccb730c47d031fd2342c95a7649ab7175f917598bf28d764ed1761996e315122f3d71d8423abf32dc659ac2651c68f8c332dda22ee329d1f9e88fd56a33709dabf51aa931b28bb8e9697688fa168bd555d3b6431b08fc6d0342d7e23681a17554c536ab8cb40d2311f5d9cb0b24c9f5384dced1759b1c46d662cd968f84d93e49a9c2bacd8e7512151d2d8392d56ccb5466e15681a0ec730ccb4de4a40ca7c2e7a31cd32dc29d8e4724263c6cab98e8dc2eaa11b2cafcc331ccbb39572ac858ca49a8c8596e3f8b742dc69ba36bf0ab4bcb7918b7718a4ae6bb51ce585a36c718e85916cb8f8728ce4d9a685afd1e08e8feaeb8d1f2ad0b5f96e42d44fa89)))))
(k 5 8 0xd95a4a35daac38ca35da7c42d2747dc638e469ba36b7))))))))
(br 142
(br 143
(k 8 15 0x17a6498e2ad4b5ad445585fdd5552d6a22added9394a996a48c63d44e58cb2d35119b4aaa9a9b25bca5986c7a89ca5454ba9cec2dd566585b996b52467396e67a76aba890d6c9cb2b0679e8faacad2a697b29d6a728e52eb594f6322d35353d3d9a97d16e4bacee354ca7afeb3b1d4b14aaccf4a5c36a333133224854ac9ba953faca6a28e7399f2b1cf333653514ba998f3ba88c32ec565514d61abe969546a6a4cac30cd129cb32eea663a6f3b5a88f31d37162e372c9c2ae4e2adde5ba6a1652c46d5b96b5951d570e55d563b6a921b37558e7b51918718e755c9d3532c86d466621a63dd5652d4e52ca729565aadcba8ea4a9ca8da58b39df6f2cce51735464e77a6ae324e9ab1e7739)
(br 158
(k 7 15 0x5dc8d4b30d0732d3523caf88b2ab634da7e2f299244a5235559ac0c1964f9869b4fce755ca72f6069accc63aa61b242aac839b2e3196b3d4c52a6ac78190339d3599ac351052b4e9654cd39594b29f514fd472dd5f34e46554d30c32446d4a9739aac45998ea581874966aac8caacaddf2114769aa254ce331e0673a6e4fc919a68f58d6783859c8ddf39)
(br 153
(k 7 15 0x4ac59cdca885888d49db3592549bce52d545611a72171c8c9b0c9b394f5865e748a8d3ca7cfc2c56686b174715661d9ce729e73a7ee9958b2ac3474fd4d9b97516e9fa6eb134ce998c6caf94f9a89b2cca732cc738e321ceab28ee395a7225a488e372c666303)
(br 129
(k 8 17 0x147584aaac238d474d95558553a8cec5554ba3cd53f051b952155d35559515bd3546db24d4a734c539671b678b5768cf3b6c214e588c3b39671ba394b5aca72972f4ecd309f294972bcb33451a2cda7471b25fcd5c72b27e33ce3958cf5a9da38e734912ba3aa6364915565e51ce5bda7e51cbf25e9da5ab2aaae369851eeab2aaad91b2aab8e6b3109b27ebccd5b238dcb250ab31d9e584c7a392d4d5310c931e5aa8d1dc719)
(br 115
(k 6 13 0x2ec6ca4224f0d326a2127295866594f0d4de8e33cd959cad2f093afc49ac661cdd2b6c93f4e5da24c8330cbb4ae8ea49272e6b19865acaea31b11b5d95149db323)
(br 103
(k 7 11 0x4e52d5542f5c65d9a663d2c55a1b2b2a21464298ee35465a9ccec245c66998653d2f51d6657d3f53c58d96621b32f869554b45b96a2d5a693a6b4b25a6c969aacbe6e4b5d234cb316157cd3589925acde431b)
(br 131
(k 7 12 0x14754cab25a9ba92157379cc8c30cbb55aa686953a392d768c36ccac9c8c7a88c36c939544e5a9a6ea3ac33b12d4e5624852d12d4998657cdc8f2ee8ed31b234d2752c72a6aa8ced234de7228eaaa9ea898f3b2ceaa98f4b48e5a2a6a5cdd274d642e3)
(br 141
(k 8 20 0x4c5495354f2465ba9e978faa594b4be6295b95552ca2c66e98a572d296a6a572125aa6a72b2824e5e5596e91966618bfb2d554f16a42d342dcb3aad2e6e1795be5e9bd55391925b95555987355961a2ce9794f552d45d94ea55b4c35e4aacd4b3b22baa7ea7d96625bcc30bf4fecab72df2f95b642bd966897e639665a97aafa4626c8b2cd6e24da62dcbd34c9b618a6ac38d16272da57b2445295f58c84264916998659ad42f58697b66564ac2cd8d48da55897649b9472b0ab2ce6925a4914dcb52aa9ca6a4d65ed986d1c276b4ad6aa4aca5cc65a53d4754d2d9094f6957559672ed1552d4bb97a729f8b9a6a914852d112b516797ad64bd6e6197b6055f60e8f550d9a3db4196b12cced2ed6b61958b3a44b71564796eb52ec8504b956b129cb35acae921c69129c48a94850bf5d93276ad495a729ab661b51)
(k 7 14 0x5d8a8a73494953793cecd90aaa773f4c5b229f3f366a22cd37909499c8559874f96c8c9ba7e16b2d485da1625b976ab54ea22aaab51d5349c7d4c5b32b2764dd2b4edb24ec5455955976a994f9dcbd3112a429472b96951365611b23f98e4aa4f2d919494c537594395659894ba4aa3239c8aad1ca7aa6aacdc9592f4b6aaef4d642e3)))))))))
(br 152
(br 114
(k 8 21 0x45c8f0b717e8b9fd4a4d9871b09126c9330d5552c4e97a61ba461936b11232f8d88dcaccb8b846eca9dc648dcd52f81b3c30e3681927117b293a5ece503ac893c8d03a583cd94754d443c9c93a768191b40cfe9d03fc9d4b4d53b5296653926c72bc2964e910c263af25792748af57e4dcaf1b48ba6a81d5c8192329c9b45e4e9158848abb1b15f3949d3531e5e51b8c96a329392238c479c663cb459dc665ce53f8b9ce538e34ad6130c619969b26e71cd51981d1c5752d3caca2dd62294bd13ae9196951c64b6565966eb18b858c9cb72ec9332d1929dce4e54959c465174e95f466ca5eba4576beb14b46189139cc358a6f4d8d9461925ec66073311b4cd3a2747d5a93328d622f54a5789d5963214a2c5871b55e6a09d2c4bd295871b4cd3717b5351c58b8e4f1f)
(br 156
(br 170
(k 8 19 0x6c9da679c6aec6c27a8daca9171c5d4f07920ca755ca1265c612a3aaf5220ab4ed224cb8d7e1223aaf4bf5196a2f54f5988baae53a45762d58e61bbc2be4bcc35b6ded91965998663bb461b8c63b3d658d8cf2d53b4f62e46ccf1b25399eab9596d4be069b1365597a236639e4ab5292a2acc75aadcab9735bc2d136abac4bf4f49ea852212b26cbf769c78d4dd6516571d5caf94eabcf48f2aca3528266364fa6e2fd1e5594b4bd22ed1f49bb3d6ad3)
(br 178
(k 7 13 0x54c4895f2332c9b29a52c6d0315357d7334ce38d95338ca39589fa8e67aaed38191b2fb5d55e676714957da1ae8e351d034cd1f2f68fabf73a6dd44dc3c9a29d244d98b956257172ad6a4b52a4b4ea40d9f5918626e56998b791a7e8192328d332dcbdaae5594699a95a62d6adc8cb797671afb2b4fdde2de3f3d)
(k 8 15 0x16f51d1f1de3fa74d940c81cf52d4342cd2328c91a7695a45de45d2b28d030acd7e2e8194653a97334d91f31d474cd23939d49da56a592baca36af862eb2bface55a373347eba09dac9633356d1f366ea48d3f40cafd64a5db58947c9195f4ae2e8fdd67a24e81d1d5d24681cf51b13a639b375969475255f4cd4b86a94beaead2a8e9985bccc2c6672b4ec1a7752a9332ff4b1b23661a569da8eef2b699a8f270ed51da70324e779969dc7e9a17f1b40d3b4cd5b48cada465f9de8f93340d232fcef47d5b0e9b3752369da4646ccb99a3fa5ae8ef30d6f40ca5a4681d6481d758119e40e8e6cdd65ab5)))
(br 150
(br 170
(k 7 14 0x11b24d033ca9446ce34dcf20551d53661ac4bd284db8d21691a7695956216a52bd0371a6ea32468ba9e48d031324dabf0ba98cf40d0b558ed33d0b8da6eb501e71aa53a8e94feca2f43bd3f4dd1757cf25ba945a9465ea65da0a530e167945d039eb1c2954f2bdc663a9691a6f571c62acc738e161323e892a530e460e3b3a56ef57d4f8da6ed9)
(br 90
(k 7 14 0xa5aa70b364ed33c69a9e81853c2cbf639b522f655c6a686a6f470c791a0629cef31e169f26685a9610250a9ea593ec334cafaaea794ea5aaede534b396242eb274d96a651d5353d4152e1a5355319f65625718dcac434a39597e2dc9f2c5364ad4f5cd1942c8bbbd861dab293a79364a12c54abb)
(br 146
(k 6 15 0x1769d32c20699a9d4a2169d619967913b34d3a55c9d5dafce917e1555d52b64d11b228d3342d034eb243c992688c2bc9b2bd06197b0b40cf22ecc2a124e81a16b1)
(br 82
(k 8 17 0x31b2b3249592664d5cc72ec2dcc3408bf2cd3340cc331d374c97664a8c24932870c924976b11665b9474dd3dc6885a065ed4d0d24ee34ed375194742c61c7f85a2e81cf4a3a9eed2168dd9499638e34fc5fa7f174f4ef4ed37ab88d9975f2570b999e4438995181770b46d0349d4ec721abd324f28502ca1aa32dab8d5d33596561e495afccb3a8a34cd766122ea796e479969d855c8cbb4fc5dcadde4d95331cb72f4ab162c92ed2b8592b6956527e4e505535954f8da6ed9)
(k 7 16 0xbf17e439d32b27cd12044fac440cab28d0b6798e5f8519b29b48cbac9c4dc2d620d91aa6caf2cab11f5921b29b31d3242ccb31cc95097a750c331cf231cb75954274830a7b65275a226caf31cc34c851dd47d3a4a164881a36af31cc35ea1439d034dd464ac4ed532ce369f93ea3a6cc317661c2cacacb274ddb226d53276a6a82a9c6ce740d2330cd917661c2e6649cef4deae95)))))
(br 174
(br 170
(k 6 14 0xbf63c2d172165ba6b1f0ed2fcb133c53a2e5e99e753c97334274ace63d3c54ce748d1758906bf1a6739065fa6ca4a9e76ae21d3433548c6c1d4a731e169ac0c31e1673a3e42d6d4f45acd606d9)
(br 90
(k 7 17 0x10b21c47e32af9ce859de4dd2c32ca731dda4eba48fcbc1dcc72f4a785afcb2a9ead8c32f6168b8e928d4f9992332e3e679b226cb3186579669da471f4cca72c49aa3e8cb2c59b4cbd133a7b3d236314f2fd2785893c2e3e55d619d9ce8ba461ac8726c5290e4dcbc529865597ae93444d89274922b114a58afe362968d9d258a44c326e66bb1365398e73a461374f81a2e599de9f)
(k 8 17 0x15f53cb39652967a589d26c997170a7a79970b39c8cc7c16e61946c931cbb85897b8d5b48e2e38d23778e353d538f91f21669aed7e2fcbb17e2bf4b7195e99c94a0a9ea56cc9c1d4d1264b12f4bf1b299a9ea52fa58ebeb8d96169295f3bd179d9a665cfc30cbd32cbf29cc78589155eda24453a7da6596330319231d763a4b799933166538ee47d7ea517e465d2b3d95231b02fd23b131c52ec6a9b661642ce3938e38fa760bf6ccfcb197f2f4ee065ed4b31e3735)))
(br 170
(k 7 19 0x10b47d171866794d6854f1a148ac49fa46b89d6160bf2557148c2caf2dcc32ce3f1b55c26cc34ae17032c69a8bba169dabf672169ad2c2dcaabf1674adde858b5e854159591b6af78d0bf48d565d966a0a567394e578752557b214b54d90b39d865b94f57d3b5054b758daae17f1b163b3aa6a597f0b4ac9ac0c8da062fd614ae164ed2b77e3442d1f29ce75598e16e95b0d7357e3681dd67ed9)
(k 8 20 0x4df1aa3ad438e4e81885c9d234cd03b090b4cd03acc945f9324a8b5959c62d63656485d2e6681d34c6a069f93f40d1b28f8db384e96ac6c9d6f55d3f40d7eacd948194a46d63636cb6d0e747d619986397ea3c2d3393a060a72ccef47d4f4edf4c751c45ce753efab798e8fccc4652253d761a31f39ccf45d6553d33b891f4ce571b40e9a14f489864ae4e9fc2ccf24f47297338689b32d2b294c738ce747d1717e91abeb98c339cb74ae960e733ebe61ada9da6cef42cb7a694b1b55c42ce73bd1786cfca6c0db3750c751e168f858936ab2570d31d619395f66ca5a5ea0abf6319f2b8d9472fe065d53b15bafa76a9a6e606ce54e5f1b29e9b97e958c94ae374b55c5050346d3b57eea2b68da077551e962c70b46d5340e5f3f0512fcb56969657ece97c9db3352663f9368189597f039a9df3d))))))
(br 147
(br 144
(k 8 16 0x28e4dc2d33ad97642cd35f8a99870b31e9e599de173a3a9a9a8fa99ac4c92bdc72513355851c2d3f638ab698adaed8629aaec2d33364c3a98bb719419195357d239cc1c42cc3a989daed569c9662ecc93966625450aa24ad1cc939439677391633571c7c1a63e97cbf2ce9a9287296ac8d3551216addb6fa1caa8ada589b23ed34aca9b25a98a6966812ad7d545755b6c219250d352571cac256bfa768fd654138cc992a6a91a7337)
(br 156
(br 145
(k 3 5 0x54eb7074dd2f)
(br 151
(k 4 8 0x1352d5491c655ab651c3456e1ad34cd3b)
(k 8 18 0x71a369dd24b2aa2999da2678b30cb3588e31da9a9f4b35f855986d93b4a7b8c38ccfb29da99c5ece2cac2d4c2462ee3ac9472b2664cefa0e55e9773b2cea4a9e3199253967524635897a45b3c4a94a9ab0dc62fd8e2ba7698e5faacb3942c3a9c1c2fd596197612273cd4a4966b5558abc584397eab2ce5896b5054f51d7ec317eb38d8b4ae71b17ec75667630cbb095595515d44ad66faab2953b31e6651d7353cc1ab3632ac67cad3303e97e55a92a5aea9a5ce6a72cedc71f2a6af8b52fdce8b93553c28cbf61dacb5b3ce78f8489325f85fa45512652b7529535718912d55122e718e3544a561d9c8fa8e71afe363b4a34d4e333da622f75294b5aa6a3a8d5f99c347694e6796250966b38c32cccf8d9a6564a334d0d59e661865dd5f5fab36517e55aa6acb9496aa651a95c737)))
(br 150
(br 155
(k 5 8 0x186739928db3c2b2b359e568db64564e959e56ed1865baa6e3)
(br 140
(k 6 10 0x15b34cb325653c3433e962ee9a9d992728e52d68f1b0c38db1c2dc5db0d3a5e8a35886d31d51214a3649cae3)
(k 8 18 0x12f54dc6c91c6c32ccbb51c9f14653851d34a555e1652cb3a899d0c92f6161570b6995e61d9cbb1de85a846c9765194eb3a98bd2c4a329645ecea52eca1142c32bcb37183ee2c5fa966454f58acca5a845b6a3678d8ed2a31b74cac29651b24e50c3adaedc66395157d4b95c1c32616ad9b22d4a355c8397f0b06197b6d5d8bd5e592e326aae96aacb646c9c72ba5856ec66497f0b2ed23052c2ebe16a5f9766194b0b39eb242d5f39ccf5ceca6ccae7e03ca54bd284a55a592b1b8d2ba7851cad5d56c21cc3ba90b2666ab2db4b6ad2b2a94b294a85d668e594b52b25ad1c4c9d26ccd6a30d0bb4ae762c61697966176ed56c9597b471a26497a5d97f0ba98cf42c95d1e1a2fd5317e43c2d8e33c5db0c5da56a50ab3e94abd394a0ad2a68fac928e649ca95966a7ac5c725)))
(br 108
(k 8 20 0x619c68b91f999519f92b5e55b9dd34ac82cf2b3466f4d4ae14c0ab22b3334ec5461ab0aa72b51c9da8f1b25737a6ad4136719874b95a9e58ace4acc99b922214fa276da0b72ae9658cad6351cbb2d4c9a8ab3652ca28f515ad742fd172a2b6d95852d69aaed0495a3e5d9414bebaa52b64d8bd2fe16275632ccafa08e32be5e9b84d9665faec63a6e9f282a6ac23eb25479d8adace9dae6a7a6eafa5f6325ec92977f51e66244bd38c718a52f6b2792b2528fa59a8c649225eafcb19592b9fc94289853455f33cc91dea30e3b199287576ce186599767199d6246ca34ed0b51cbb15e619232b5f82896651c995f9870d16a58c95374aca5a5848c365f35)
(br 114
(k 8 19 0x4eaa70b186599925f8c930cbf1f692a8830e168dd9c3089b3c922a12cce9a694b2c4bf3a66b2b13b4d562156d327c9b5a8b12bd922bca52ad3b48ce35d94d5e879544e9638d35fc1c5994e8d855a44790fa9d0f299325c630cb751cc72cd1b38ca7166bb14ebf326cb19055aa6b526cb7324bd8597626caf39e66a398e11e9d11eb16197e2dcbf14ebd2bcb17193359c9433dce8d91b71a46061b9e56bbad663936ad8e7a697b5952d673a52599cdc2bdc65d8992542bc915b53b4aa74a52c58652cc7598a8aba9aa4ac338ca7125a5a6ab33e84e97a528a58da76abb0cc71865ba76e327673aed7f1f)
(br 90
(br 149
(k 8 21 0x2d34d146a7d94a55251f1f4b324aa08d34fd57283255969229274a7565b4df499a8e76b0260569a6d4cbad8451d67644a3da69a52c6d370c334702a3899a8e9db4857aa6519a64d9574b51c8f93ac6da6b2b0c34b4ac29b86933c991e4a50bf3e94952da4914e83e97f5346d614dd6254d6143537c0cd412a9d932b294a9a93b1f132a6ac4ed6193e186af97f0d54e16518b12f4d35593627c58ab24d97e735d9662ecb3678bf2f4bb47c529230d2cd4f51)
(k 8 18 0x73ab6c331cd30faa79224d98e8da9c6199e63a770711b4eddaef2cc42d4b54d3b46d8652d6651c7c539468391b2fe3e2771f29cb345c9da9e92bbc58c1c48d6259a1abf488276669da371f08f9dbbc8692263c1d864351b236b139cb74d8e92cc55a371f0ab45cd2da6930d52874966692448fa0ea55748fe04529cebf9a877936552cc7494b4bce928a4447d62bf1534d5d2598bf86a948cab686d66a2bb117564e79994e43646585519d821c9186a9c4894b0726e1663a7c99a1aa990d918acaa6ef6982ed7ead9470d31e1630cc74ecb38f95b2cb4f0bf619671f8dd1c2364f9a735496c737))
(br 168
(k 8 19 0x57469ac225e915f8ab27c875858e9d21abd3245e99e257954e85d57a74cad7f58d473250727d3728e998732668927f2a9da682fe8e9993a912661a9518e4ad2228e3e9d34917f07296c397fa094fa3c7eba19c51aae3f98ebf0c3339375fa442fe8e69a678586a941cea321cbf4889f5888cac29d3a82447d585496197e9d2652a31c9f166bb2c421d8e4dd7e915854a23ea4a335d64d945284fb0ca590ecf51cc93ea5e4acb351ca355d7e6397d30c9f3bccf2ce74cac4ad475f99274acf1f53d0720ea7b1c6499e8fcdc12b9b2ccbf1f53b0d48cd4978c2c355d4bd7a0813a6ea55294564891c6ca7d4e8911f43ed359285)
(k 7 15 0xac9228cd3549302b3a322666551e92acd949fa8e9d91727e599a661afea3afce7e88e94fd172fd3b51f024ed6329f475feb3250ce4f8fa7490d23ee346c5d93ec73c9654cd4747d2222eafaed1f5fd4734b65b49474cd3f0bf71ac24f98f3b0fa5f966ab147718ff1792a9474966a3875594bf3a5478c9478fd0451c9127d0b39e4a5fe0e2fe3f35))))))))
(br 157
(br 156
(k 7 15 0x1876d718aea5ae377aa246871d54ef2a32d2858e99851976ab98ea8b8e6aa9c1c55ea2a984bb4d4d30cef45d834d5c64d6df2b29f1b0baa37735b55b2c49d4bd4a4bdcaaa955324e50c94e996589b22cd1b4bd49a891b769233b51baaa951a2f4bb2d4b3324c377861dccc2aaab9c6c3be8ea4946ae8a5b9aaae30e352b1e6b1f)
(br 141
(k 8 19 0x38ea285d556f2a285b24639c6bb16732d638595f32e8ea8aaa9a8b51925e98f5177d241925394a58852cbc71afce92c4a7488e942d56a23bd5134c9da68b397ea5aa2d99a8a89b267d545899e6ccd56a38c7d1c6d91626797a619a674d1ca8b265a3241c7695868f355b5419089b1366197ae329cab33dcb37049d54aba89de5566a5a8a4aa22ece5a0d74a48932e69ba5ebf2d6a22d56777d545f9a271ae6394d99baab35528a0aaa729925d97f0b122729773561c7ca683e923472ecb8af25d8911f68f4d505515a89a96aa7d1cc99684dcd4bd505cb19)
(br 144
(k 8 17 0x10b176b89c72f2ae6992271ae2648bf1365fb0eab2ea699cb6114a61b1c2ed4aabd4ce38595e38d5b8b89f326072510345d0b3bee248d762ce9b2944d9df1748d923bd6f26a81d84d338e8f3d0d9b89354f68e649de3bc71b4e2e7293d2d4e591cdc3bca7176ab96a9195e9e9de5f4bd5630cc9364b53bccf9b8afaaea5a9877abdc72b0aea8e9f9caa5858a729452a9ac751cb5396a238c52b1dde1877351ce39a8b5394a8cd66f1f)
(br 153
(k 7 14 0xe54da6a53a5b2554496aa3194f41caa9b2cc392a321cb255453553553a794f5867b0b0e585a6a4d5413953d8caa22acb531c4f8c37198f1918f0b14b5455771cd65aa9c1c2c73da8a324953d69c8c1927295751cb357cb63317173c6ae2b18a9dc4c958e7aa68e59aa331f)
(br 150
(br 99
(k 6 13 0x1192b25ac2d353bce3284b30f2559ca9290a1d5254d53a4c89f2656a1e5429b107a885f92ee31c4a124cc951cbb778cb29c8f2fca11465fc1c59cf24e9433d85a6aa5)
(k 8 19 0x1de85abe4dc1d2f2169ed9c5dabe979ca859a6959675729cd91b31707d5897a649862ccbb24aa7b0c929ca4293a50a5677a5eaf11739492a5b48e54d4274bb24c97779ca918bd85a6a395a6a51355460e91a5eafab82f4b32ed4aef14a5fc2c5d9669b4d5b22ab072852b4bcd3064a567292eb10ee47af4bf859769a9a659a945d9669b51b8c30d5785a468b8ab324bb3a4bf48dde2b3472b66cc5c5fd5ca3aeab6a2e719a6aba6b672af513a6562ece53247788f8ba5eaf8ca9e136d922f5728d039edbcabacebb85dbbc9e96ad38ba062576752cef4fc5dd5d3d85d4c41cc3719da4e9364acc93963240e6a698c94d4da1db035a8c3ab89b6c8b12f49d3247694b691da52aaab53662e15e5fb8ced2ccb5365df37))
(k 8 15 0x2bf2553d0756d2351d351635fc52cae7a64a9aae8c7ba817aa551ccf325c72b48eaa9ad442955d5f962699664657aa398630e16232af67b9438a9a4f52b4d92b29e4a4ae169ab64959ca53ab669a6a4952b859478cad48fa0e8b8b0d1ced3651f9283bd47619cb1f1ca466a26ccac546568cab361a68769b2679512bec32b2c257cbd2345d1faa8aaa4a42d253bc5ac65871f4bcaa9deafa332363885aa31f4bea631d0b54c556a71f23ed95466b3f))))))
(br 172
(br 97
(br 114
(k 6 10 0xb734c999c66589b2dc9d38e569289d2f52d4fe331711945d4d26d3a26d1734d255891934d9f031575598e38d624ace34e94b0b)
(br 156
(k 6 11 0x4b4ef26cb743427a8f9de555087f1b491a45626cd54389a647cbd2669e9a64dc5cf26c8ab27a8fc5d3a86a9434d239baa2a79de3bd518fa1ab5)
(k 8 22 0x7351d6939c2ed2b2fd4731d698596f1f1758698eb0c651754d0348d374948b9668fa3234d17536d3330b52953d85aa69190b41d1f2324663eb599933496075d05aa5663ac2a0a473f2573385a6e23e85ccd6eb6b6420689246919eada256adcfd33ba895b293d5b408548cf54757667855d57a4f5235892b42c4acbb38d0b58cc7489b240aacb69b2bd4354a48cb2cac85a6ea3a47335ad442cd753c9021a677cac8328c479a69f2ee4a15685a7cbb4a86cc5d2340c1155151e1a63c2d6a41d0342c5a9b299c5c4aaad4a2a2793657a214b529485a667920653616b6da5424acb52943d55553254a99c6bb58cb41539fd560e42d0316f3392885cfd338f9532f42f64a5296a42aace3958779b28fc956d1b28fd566f21)))
(k 6 15 0x4f52d5952b43448d5d90a8e9ca7aaf8914ac85396a24e95157db28d0bf346069b085a8a565aa5a72c6471a464dadc959669f82adb32d48646ef))
(br 182
(k 8 19 0x15351e3e9ba5ee32d659a42a396554547779cf2b12b48ad296a430314733caaba9759c92b294ef2acb74ddb23685f96e52dd53aae89d2945bb665a2acef2dd5390852b64b7b2c6c4dced4f643230b7aaaa7aeb2b29e91a9213b639bc6ea24acb145c9198ea6a2eaea1a8de157523e83a0691a3636a2f6522e81a369198f552aa9ba56819de83d3c4acc78facaa39a6a5a3681a0f359c85ba6b1f216a7c0c95a825054d9b9379ac6d176c8b128e81a46a9a369ba548d90b41cfa5994286a946ca1755236819039bcd4294bd4663677aae83a474f968d355d0b45d23465415753526f5114b28cc72263e9ba9f39236aba2e91a172d728a89b25ea16a6d5585155206829ea73751564f57a85a9485a9ae54d642c3)
(br 82
(k 8 17 0x5563e96c6d034dcb14344f92624556e327438d0e869564e55d4f50dafa4a8d0e381a3e6ccd48dbbc2ed238da6e5893a2149d395c6b726e38c9da79632c7838f963838a8a6b4f819a64ad2147dde2429ed3e161de3fc7ce54ac72a24e313541e9f391469d12ad91c64e9b29ccf49a9a677a1672cb53210d9697ebaabb1b14b48eaa86a7a4f6c71f17f0321a71a364352b38d3da7c2c4ae5a8fbbcd35e841ed691d4483cd448e424aa7a5fc2c83bbcc739c38d2e7398e33d8d562ba74a4ab74b4d33be2ec3)
(br 72
(br 97
(k 8 19 0x5d4bf18540d3f1c69e267754dd8558d6586d445d537b1aa24eacb492966991740e32a8a6f4d10b5447f52d37a6a82d913f53cb134e924cd3f606a252d1734d37a6b94a0937a7a7e8384ad1b48d07a7cfe164d9de6994f45e07552c628e8b9c7195f474aa65ea9a58d3e6623277d3cd34ce46a0d743bd1f3b67e29651c650b34e666cc9418e58c64d953e166988ca9f1f41e6654ca89434f818a8abaaaa331f51c50cde373526a20771555352064aa969aaab63a89514d5b28bcf4aa93a32aca5555da796a2a31b5753d41ca145d3659d3d4354f779374f555435a616f5254f55e565f98f1f34d474fd4b1631b40d079ace45355d4f61663937574ed4f6a231dde54cc74de6b21)
(k 6 16 0x17649a067559485254e538c9d4340cb325033a4ab51aa90a72a4a8d17e33c932ae3683a6c4bd3faea06a6a7a929cb192562fd552ccb523d3d32ccf81cd4909269fa3659a46ef))
(br 77
(k 7 17 0x27b3f51e5a4849da7c2c9fa7a9ca8f0313d2ae9e638ab1764fd8d39838e54f53981ccc6068e0cf2ee32a9cb5414e521a7c6c9c8a12153d28cab485927293f3710d2ad3d8584cecf0b4351b2ecb7a7aa6739de0d273aa29d54c7d838b14f4bf2852128e6ea3cac96a7e81a667183eac67317071966cf24cb719eab16eb58d9ce176e38389eb444eb244eafe06af)
(br 62
(k 8 15 0x5f99f1b3bce541d2309193a6cacb1b5b9394952177855494e54692f2fd219ab8c2fe6a544bf8c91b031b27791ab32a223f219a96acb17e518e952ca31539292ab11635513a58cd48c9de9ad3e5a5554f324b1163b294f2fe6a51a76a2216274a133cac24d1b274bf409d246c9d50a0c4094274a7d6a53d5d495552164ccb48fa67511465f9d26493335728329e4b5274e529681cd4a8a0e4ad3f52e6a77d3e7247d1b53c990b7a7d4499a4a38d1b52e5b0b6c8aaa66a6abb0b137aaabb5125a9cabaa6bbc72cd642c3)
(br 52
(k 7 19 0x1b33533c55e5a8fa467296b191c6b7246ef10b10255c7ccf41966769762ba72a4a96ba496956872ed122253521c2ce96794e8e55f8ed33d0b3bc85cb5350b73bd0b5a9129f1353bd2d5a91ebb16485b0242d37a6a5ae54a89691295648bf2552d2568f97f356c91f4dc4ca3f4f3bc40e9f3534e724b4d94e67a4dcef2cd353264226b2d2ba85a5a4dda677a6ab512a9aa7b391de38a6b2149542c3)
(br 192
(k 8 19 0x123575250aa429ca81d448fa073525a8d93b192569fa3691966ef2462ae369b883719d2b704b8f251885a5cab3be9e895a8b323ca3428972acbb27c5193e59d8d0223291a5a77a2e16e55c7d174648f41d353bd761de8ba053e72ad52a1946ca5485648369de329073bd1f42d6a909ca89156bf2cc8f0e54852d5b92b4b54f2d66a77a556223eb538c72ac49c92a9ab653210e42a24813253528c9aa54b114d4a94746d395f9395455d4b5614948f58d3d3ac3)
(k 7 14 0x25a869b23652ac92044ad073bc6caa31f4dd124f8a8a54a34091b4fcef31d373cad47291b969176cac4449356c94d96aba9baa223e899e9629d15d5aa4a9e9c69b9715347996a84242869e4d91b2c94a8ab27caf44902688ef46d0323c728b76ca5ac3588cb23e8588122479419334b5353bd764dd0d9587942d3ec35a93346d0312d4a9625fb0ce94e9212dcef2ba92a7a324b14ae4296b0d434f)))))))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private theorem part4 : ClosedState 0 238 (0x100000050004000000010000000000000000000, 0x100a1119144111100000000000000000000) :=
  (br 90
(br 148
(k 7 15 0x17e47abc3c8e70f57e1cf276d946c30d35f90647a941a45d28c9e429c67390f93a6c10f0f5990f47cf72bce75f90f4d9c638c854351fa38bf39e565110f47ce761a4a09ac72fcb739d363dcd32153b2dd4a34cc333d1f09b2ff2a9ac3d471868fcac75294f21ce9b28ce3294ba610875b4879ceb69e4db28d8652a046da164f9862bda667a545772a9aa8e5b55d4092ead)
(br 78
(k 8 21 0x89a4edb48986cf3bc81abc2269149d9e9594af725cc707f47d2214427c8b7ba451f2791f4395e0f2690e344d227747c61a3e87abc879380de2d2c8ca3ca46060c33a8d6931dc690ee9121cc221c694bafc33c6d856bf34d226198e4385f956912368f98e87b0cc210e879868f93ebf33cc7938872952e085a1e8f9dc5748c615fa8e9125c8727cc7818cf30cd31fc9f39a0c7b99e1869990f0b34d031e68e5b9031cd3e3dd0334e1e8f23e81a5ac891340cd0e474a43513929ab390e315edb9389e2fd2b1b65fb0c8711367a66718f2918186d90e3cb3ce69c87936caf46ce349dee4bab4819c640c4f578832dc7f528d2194790e6b30f22c8e6ad2892e25)
(br 168
(k 8 14 0xdb52d1339c44c9e4290f4655751cc243d1944da639c73a449b12eaf5f89b6abdc6aa5e8998e5f8c7355ef1f12b44da64d9865694909b57def2d5f97313ebf2b58e8fc2c44d0bdaa6a44d0b47cd50614895ebf28eaa2964b95ebf39e561b651a5c8f9ab4b2bc8526d2f4668e54ce756b8c31cb785848d547b9b643ab4958d89130c9521c36d2261afe1e8688f9dea9a8e71a4632137879c6aaa8f3b0e64890e5fc7c85899191c6ad51cab2549757b3c44d4d3550d71a5a678cf2fcc73563f39)
(br 188
(k 7 15 0xad11336d8617536568c41b6b3464ef44cab23d37678f769a44d5081d1c9f46cad28dc628cbf8fa16236bf44ca32bd9e33d134bcdb26c0749b40ccabf09b32b55227525438d86349ee438e34d94a282b5d252d47d0339c2fd9e9992731e16245ee3dce74dc3c31e16898a3719ce8fa0638d3747ba89b21c7310a27a444d934ba47d0b2acf726d2a61)
(br 58
(k 8 20 0x915fac65195a1b6911a4a330caf2b59f1b0832b5394d5c72723684a4f2b067c6d7e639864dc0c5fa7293c8c57a6e5f95b8193758c57a0693b3d39d0c4c244c34d5664197f0f2268195e212a6c9d3b4dd2313bd0c4d1940dc7470e343d03a594689856c4ca361913638b323c916a8c34bd4748c9f31d0f08e45b3ce75fc7c43d9e55946579575053751d4d899b64d89b36dab331360c29b44d096394748c51b9c9b27d7e1b6912b4af28d9ef70f730c40cf720a449b5f8f72fd8e2459e136c71034894a639ee4da26bf25a5f8d26db3f6b0b)
(k 7 14 0x38d0342c5590b4e50943d0d1bd66418834391ecf21a878f24382b64ee343d0b40db6c319e499366d9c685892a3691a6d53425eec715534d86439ee3dd2d4d863c2cabc4d1947d03a38c3186bf21d190a4b1cbf51d337ba169b878b323c5d1a67bb8c9b08d9047a24d2d47ce7328babf48899a8f1343d0d47d2d9c831e368ca06e310d5fa1e63c2c718e743d7e63c7c43d1b618412fc5d48b3f1a61))))))
(br 86
(br 78
(k 8 16 0xdb24d86399ae311866ba0485a8e4ba822bc731a4d714422a070252475194f2848759c9232515e0ab27ca7504db9ea470349d3925d7e1265bc7d0f49d8630c81abd0949d3925d8f050b73dcd7baa26be818e3133c493a8cb7521f79cc844dae43b1c1895e43afc8592644e3e40b0c2488acf19702226879b62fc6561a5e33d5e43c0c8da4697d2c679cea20c331eea678c4652dc87144f21ae39994288ca2cafccf0b41d48951504731e52f35)
(k 8 19 0xe343c71881a8e89a46e31c4ea24ee39eafc3cd2b5fca47192679bdcd72dc134758da6e7192594b3c73a266b8248653c9d61647d2f4954323e9dc2d031474e5039e903a8c4d1b1359eaf3277181ccab194921ea72a50db464abb7a165fc1455ebabccd43991b42f1abcc95ee13d91a3292a3e5fc0cf7206e311f4b4bf81a7e7b8e693c2c7bc6c33a8696a054e23e8d8db249d48da96b7a8735227254659e1397199e96a33512883aa4e618fe539c70533c85a36a1cd44da0a849ae85c9652c70f2092af5f95620693a268db8c7f29ccf1672d6396e3691e970499e91a26a4a3285a678e64095691))
(br 91
(k 8 20 0xf23f98546bf35d5710a43c42c2d1b96b4c718fec70d633a7a6ba5aaf25a9ea9c34cd73090243c69a7a82ce52519cf321e99a1692b5d264d54519421651a7ea3a7277b5d331f4ee7bc169221eabb5c6187349d4b6bc146ba97254e63e535396b65a11f3f8e66923c399648b1dcd723e1ae63994ee349846b9a681528d3113415256b98e0a305618311854ab320a518ca7ba9c6199e414a2849f50a1278793e339f53d14a8ca0a6ba3c9757a7555)
(br 82
(br 99
(k 8 15 0x11347c48d4e4394685a868fa270339cf71b63c9464d8858991fa7a1a7b91347d7e750bf42c4d8ee8f967291663ea152624d0b4b54f2fcaf4edee2ccd31b6439a6bf4e9052465756b81cbd1b1a68ca9e4dbdcbf53c3c434b37b8c329e1e938610f24b8fe619dc4e9163c8fe9692e930ee3f936858585fc2c8728d4f3de3e4ecf742c3b97e438fe7ba8f1f8993d4950b47e06d706dc3d0553c82c950d44dee27440e4a829d56d545c644d09544abade73c167a44cd740d2753d4b3563f39)
(br 95
(k 8 17 0xf342c8d91b3f88f92681bce163cd47126a9cb48da571f39dee49d374e455c7c3a8b2932c693b9c9cc0dc638d1b1ae9192b7bc7c24c3179a4e49dc66bd2652a355c25c59545c647d27538f32ac4ba73517b81e96447ede81a1e311226a956129c67a5750f38d2725c7194abc1de7b9951f2484995e378d243a061d0de43a062d2c825d0352ea2939229c96465272818b4e223685a3e0adee9c84f47e1e2450f8190b4bcdb28cab6bdbc622287ba06539467521c4508e24c972ac453b87747cf24790e2484921e066507b9e69c8dd26188a325cab16a06359c4c29d1c69c89bae70b3bd57425392524793b0f46471c6d234991943d1b96a2646d131f4e35794546d534f49bb8e06d3)
(k 7 14 0x43a9cd73bce310320dae35d1f479234151b36d4e35c9b42c9d5189ea9ca321e92a1689b5da629d1314e918d24990a9d1dc498ce4e936a3779c6c312633936e71c621a8da9c8d9571f1e638ca4189229d08f8fa3673a4ee3619aeaf12d26d0af7)))
(br 115
(k 0 0 0x0)
(br 46
(k 0 0 0x0)
(br 95
(br 78
(k 8 20 0x26a82a4a939169142487b5c8713e9392e25cd27792b1f5097b8349569130c878d86928e1f49046ede1ee65c09a6614143dcca51165223498629228f0269985ae48cf753d0d4967235c7d4b90e9313731d4727c9721dc6878ab42d2b43dae919237b9e628eafa46d59cc7c0be4798471489ae24c558926d8b23893e9135c30c24876a88a18424a44ca46509069308fa43914849968a1864b9ae79a727592cb49c87993f3548cdb24d8627a53cd47524ea6a3e7194d5167aa0c1482c952233c87a3eb79224fa6e4dd270b54cdb6b8329229f24d0f031ee699ae51d2b3dd0f35e4e7986b4acab2471f38d258189ea8ad515149d2b6267a7bc15259c92eaf)
(k 7 14 0x2166b9665393ec7087065234c29ea449b1f54e59b4c3a8fa949ae6187999e4fa467ba44c3126d78f83dcea9130d274a4d7a48930c29e8ea9135e5a4da8c244d7ae91a4ba7247c93b8c49a1ea3a4e91bdcea21e6b9c75d0e2971af279483894e24922752567aaf))
(br 99
(k 7 18 0x4ec87b4c77c8d1b1731573d8fc4cdb23644d1b26cd75584dc8d1346d5ef70d726d4e1bd2d28c8726d3524cd348d6612696b5d570b087a7292a0a89a1671b0c819ee40d2d3dd254d49347e16d75993e6d8d20e3829468d9b6c31b685b5d4e09da829393f3d89a3e85b5cc32163b9f46bc655644d0f49c3ba7b0338d190a23da146baad1b57823d5e51184d71947720d0e9d)
(k 8 24 0x43d0b44c4b52243c91578af40d2d6ba7435c9b4d546498d54f449a7687a3e51a3281b5c9ea3292c4c7d0a7a3f351ee45a4cca44e4a914e8f34d499c3c87c6cf707b3aa6a9ec4c911254d4d5214915994f0b64b9566d90ee31dd193e89153a755ecf10f48d0b46cdb5380d689a0a934d5ae79c3d1b49c6bc7d2321e82a469f23c25cd787a4edb38c19e1e36e4eef26a89b3c40945355359e881a4f35127819df2338e0a6da9c539ae48dde67aad3a05f1fdae69a369333d0b1ae779e66da9c771de4f99e429f46ba6c679de16d032048553a754621e93c14db11953a3ea344c488a742cf48fa327189336c975991b41487a4a8db6d1e12d1b38cdb0ea9153a745994e3bb3c36d4e1c52667a555ec3)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private theorem part5 : ClosedState 0 238 (0x50004000000100000000000000000000, 0x100000101010100a1118140010000000000000000000000) :=
  (br 176
(br 148
(br 92
(k 7 13 0xc3186a718f0b38c9d1c6739fcab35c93a7639e1285a1e275af4b05d6295b1fcab9a96a9290f3cdae6aa8c8593e8788797679a94b72ada62ac87a949d6ba4e42cd76abdc30d4a185aab28c342d2392a2e629654d5255492549d0f31443da66198aa584cf435516929463e98646cd730cc550e1217684a5781429092153a1c8b7174851fca52ecab354c305)
(br 107
(k 8 22 0x3dc9998669d3c6d96e53a66698c713ab7314d385cdc0c5294bba78974fd3355d632eca560586db29eaba7ea6d9c6a90ef78794da5cac7bac663a974327693a9627eba5484d4dbcab0c5396e619a75d5e61f3d2569e94e3649d29d862757653c5b93b370c33d85a87052a69ea7ea38c353e76a193b50e162c685a7e4fb0caf959a621ea34fcf799c1c52d639592b27eb1cecd34ce0e2baafcecabcdc7ba77334f4618f734e9eb1d2e172527e4ae9630cd341d373dc9ec2ce792830e1e234ab2cd635d9ef2b51d3749c9bc2d438294b4cd3f4dcb70f742e7b050a1c167283e15474a92b51d4334d3314b95bbc93a6e5bc2c4f5b6ab9574fd5d5ba6f0f62c24699522576342527a595e5d89fdf52ab694b49caea72c516e9cd9569079ae9434ad539c97693a96a52d2d54967b17)
(br 147
(k 7 16 0x14946d0750c858d55994e7185d98651c251b7789da9aa4c3c54ce4bb839632b4f3a18629670f42e6edb13927cbb3560ea1a6e2ecad46dde8b8aba9a9ba92db31d0b8794379d9c30cc777a6ea1d2c7798683a365da87051b6799c6738a92956f50e128bcf43cdaa9b9b2f7)
(br 97
(k 7 16 0x50d0d4ac424a54a845d1c52ac7394ac9f143a793e4e91ebb6d849c25632ed462ee0b0714f4ee0e56a12a5c2cf30db28d058389fa8eaba970953d4d95a46ef1815b50917685a12b1e1db629b2b28f0d41d4929aa4d9d2a14f0726d2b3bd4612b3b2bb494fca7ce45dc260aa5c3c4a8ad92ab2d3e96b6c5c2cb0948d3b83a1679881144d548d3928f8787a2f3d)
(br 157
(k 7 15 0x9318e69966db3549f2ac41d0b46c714cd2558d765990b46d0750c4351baea9cad9674f4958e5aa9422ca75753d8795d868cb31ce72eca383a36558f7998db27ca5928955aabc6d84f956bb2d5ee13e4bb6ca52bc4f956cb126b1aee0e2ac4aa0aa5aecb32b5de4f49ea0a92b6c9f20e77aad8e15646aecc773c241e6548f36d93eaf2ad0b659662c70746d0b2b6a5c3d8e7d)
(k 8 22 0x11b236951aa5b9ce5dbdc224ef2cc9d2ee1e8db6c719e68da73050755995a256afbdc872b4a727d2345d1b43d076c8f736d5e21495549461a4af29a4ae14aea8e4aa869ea949ca7aa18933a94b4f54b651de83a7a8594732def251ce879df055d883a1e691cc43d436d9eea5946cb5a89e87358db6bb14aa7b0a27aa5b2a4ab709f53dee8da2e7789ba94a32dcdb87acc9e9b6af0f75b91b43caf6d90f4fad5a636d1742d1b51d4310f42f4b3d27b6523685c9446d0f6da2e2edeeb521e85a3677c158e1474fdb65192a51cdb50d575967b0728e9fa0aa5c6c36d37414a3aa74b95a36ef27e99a8e3bccba5a6e9ec3c4ad3752e1e71937495432ed8f0b296638d39ec5d8b09))))))
(br 158
(br 132
(k 8 22 0x10b2bd071ae83c4d3b276d339c5d93fa69b29d85d9570b1865c992e70932bf42a68a75b9922bed6d71ce59bdc30d0224d562bd72d38bccc2ecaf8b865c5e0e297179ba7628e8e9f81335bc5eca324b7a98b7326bed78783f9264fc5d3b1538babe27caf2ee770f698b2c5d5351cb4cedee105a9abe9dc3ca76d850d5bb2af65b972a9ad2b19635ee770f5fc34e76a9cdc34e1f5713e61d1c36e66abd7c61cfe1657dc72b1176bad613eafad6d785a8e9d9174fca357d6b51c9f6198e8396f42c5598ea950db636d3b57d334ddce51c7f71883cccc74ec83a8653b6c52eca9bc4c36d3fb29569ba770b38d69a6c9c24e0e5d8d7a39a65390763a6641cd39d8cb34e6e598db27d074dd33938639a66dced332cdee54d470c32ecd36b9ee49c7f54d8763d7e164dd3354dcf25)
(br 182
(k 8 16 0x11339d390d389a76578af659ce7985daa70f4e4b7a8f4b6b8f71aebb31ce71aef331eb5a8f039389f93951da6d70d36cc4ca5c2d0339cf39bc5c5ae169d90b4fce740d391ce5da8a34caf2ed476bcacf31ee2ede681c9e2ea713f27e4e50c9da8a4fd4b34eca36e9b2b54d478790f2bc5d9b271a87278994b2ecaf176324b74e95f278b94758d6b9cb0c85a765797235caf09f8795eb59aaa3ceda673a069c9e68996b2c672a066d9e67ba173b38c89a866a9c654d1e4f5d1ce44d0b40ce72a6ba40ce73ccd332e2e1a69da4e5d9cea540c81a0a3cabc39d4a6aa0ab95394728e4b2cd1732cb70f24a99671b9d8723)
(br 162
(br 146
(k 7 19 0x13729681a7f6b173baa6e4e9ee699b64dcdb41cbb5295f3b20653a775f0a952d3f39d039598e57d77231a65b9524e97691a570b10391a17631b64ea0e2962e859cf472346b8d789a16c925681a9691a8e686beb7ce4e5)
(k 8 17 0x4fcaf44c6caaa4fa168790f9da72a5b4ce728f03186b5a06739ee1aa9fb0d775ae16ae857992c35ae76a391340c9da96aba86e73de2f272ee9d97263b0669843d8e699ce5da95031a6819ceb91b664abd4e42d1341d2740d3f39ed61769fb9ccb1769cb4e2e14745f3243d175392c71acc9d996e7096d361c8c2be46a38e738d0b21e6b9c6839a673cec55a965dc8d476192751d1342ed6196e70b787b5c2dd3e2dd3987b4c34ccb87a8ec30b36b8b751da673986af8bcac39cd35242bd6f32d3f73a9669a936b081364ab6b94b43da67b9ce61d95038b9b61a67ba071760e461eeb9c9c30cc95edce684bbb2a071748ce3af8699ef1736d5f2067bc8ce341d0b44e7733))
(br 92
(k 8 16 0x2772543d23257170f7275ae6998663c4cb5a46b294a639ca1cf6ba6c9c879ee43d13958e33dd033cce7206a39e70f42cd59391324f0b40e4a44c4e9ef274ee2e2c689aecc734c9d91984204aa2693a30c6bb546ba56b1a94c94291a3249f30c64cd48d3688bb5c63a06abc4c6374229505b2a9a9a98f2727463992d68990339ce33cd133dd0b938d54ad278b87b9a64e9cb170f734cba52ced630bb3592da449d8a22ed738daa9a85d23535929caa9)
(br 82
(k 8 16 0x204ab698b32acd32155e63977172172506ccdd2b55e2e2cc9f36c7f31cd32bc6395e559a6bb928c734cbb2bd86878bb2dc5998664977174d50f99c4c5d9b66190f41cc336e6a91a8e2ecc3859c663a866a93f2bcf742ce50f740aec6baaec78bc9c4952330d4339ce3828abc95338989f4fe1649d134ce1f6321e85a2610f53d74c34ccd39196b958d92ecc72165db4c932bc89dbe4a2ec5dabd0b1766498ee518ef70d51852a6b98e55b4e2f3b)
(k 8 15 0x14d99c4ca5a7f6b5742dcc789cdc839ee44e573515789c94aea97232467387395723618f755d3792d8c839ee4de4648d3755e2e1cf4b15f5758cf39295795cec4d56b27d236191348d0738cf73547bc5d0b5b91742c8b38d8e1bc9f2dcf748d762dd35abc9c534c31876387a760c738ebe9ca86c30db9998e2ed4351d863ccb751d4f0f1565696e5d9c66386aa74bb27c5161c2cb2af266479cac164e2bc7196e2be672732a82a8e558e750e4e39e76c3918bb31c324ad6b92e5b976274af6198f270c732ca91aebbba95e7bcee2e184792a64a18e2556e3dd771716555d6e25d396490755d3b45d77330615a49f48d395d89ca469d2ed5d57b0c308f254c962669))))))
(br 166
(k 8 14 0xb4abf2743d0b4dc72acb6745d0526e42cd951e4e42ce30bb3255ed995885cdc666273384d14c52dea3a1645e662ec999ab6318ead9665b9b70f145425b63bce3a5d1ca3976999b6c993885a4ea3d9cb2a16a3a66db52e5634cb731cc91968797663893e04ea6ad96270d0bb93a36a29525c893a27470c38d94f394b993b8c93a365ca270b06996e7d6d99960435d27c08c23cdf6265cccd3a44c40d733bc46cdb779af81514b9899cf3320a73acf27bc8c335d675750f415b335)
(br 154
(br 92
(k 6 11 0x3550b55471de45d9c685d941ae87a166164a745d830de5657193f8589d98e319e6c334cb74ec4c308ba5291a4e96a8710b38ef2216739dea3a4a719848d1c53b05)
(br 162
(k 8 17 0xbb31ccb1972b34c25c42cc2bb5e4d95291b43d074355e6ba9c959766ca4648ebe48e0b4f1eec1a8e7198338cbb9190f324d32ecef50d838d863e0c7b32cd734cbb899b35d2268da06859ee20e7bc4e764fcdb39cf7558779ae7b996719a7132271b436be91ccc58d7671a162bf3351cab21cb1a56e342c53e5687abea39e5231aa60cab57d234ace4a3b253a2473b17671d7c71a1cabb28abbc9132f230c2c9fb8e0a35ca1c4db2c3)
(br 107
(k 6 9 0xf71466d9ef3395c3c8385dbdc8729f0513adb95c2c1769ba4ef736e163029fa7579093a7255c094ad982c9414b2530db230d435da162acafd5427ebf4756d3f4ee6713)
(k 8 18 0xa3c3d3740d0725683bdc71c141aaaf7b9c6354d39982aabd7621e43d5e556ca1617671a7e99c1c4cdb655933494ab7bc6c5dc3c9534295c150b21ed952cec5b85394a83ccc6d96e799465994af742d9238d8e36d0d16f6da0a4a8cea528c9b5d967414f76cc9c39d2740cf33bc551f53abc887a3681ccc9394abb6d90e2729fc8d2b27f1b7189536e162743ea9d0b2ed4642ce38292710f49d2a38e0b8121ea56cb0c3dd9648d3f4ec8b27c8da9ef74958e2dcab16e55bdda62a5252b4ab2dcb34e9921572746c7b4ad86494b50694ecf3a39a6adb0c18543d091253d43bc91b5ed274e6caa55d82758677a4e7b96f831a6778a9154b729576554d3718e39399646ccb7bd7cab1de59b062ada73b998a548c6395661c9d334fe162dc1cb0699a56699335b95431cd392a66a18c72bd16a50f3878c793b0db313))))
(br 156
(br 139
(k 7 14 0x18514b5d19d3bd0789a0aafa97455b42ecd5898c530e9632e0b4718aa38d730cc52ee962ecb382830d5e69a7e77b6627650d53149da2aaa30cb3364a532efa5953b1a6afb06729aa46d1696ae895a969db5d0334c6aa8aef89ccc34e56b295e4955517f529aa4ed14bf8ee579caa9a869fd96261dd69395539d8c1cae9e274c534c95b2cc784891aee4ef7)
(k 8 17 0x7520e6b9ef3b2ba684f79d8ef3dcf340e8e51d033cefa27707b28c1aaeb2b8cd93dc3dcbb35f0679d1e2641d373cd031771382c9c89a120f736cb5879c689dac32cd37b9c6aac254f9d967416be31af756c5aa7621e579de55b14cb34c77bdce384d96a639d073bcf399cac81927899131b2719f6ba26e83abc574d383a954e38cbb3156a38c89d944acef40e0aa595e89d6ca5d1d862ac9f1eec1a96616baaa947bea8b074144fdc67bc4c2fa4faa6bb2b4d37b99671caca39ef3739e1241cf399c8c27707519474dd336d90931cab4ed4fa58a394752c1e0a51d33365de2ed27257051766598f3b7b852c15e61de739673b18e2cdee73c264629f471aec09562ad4a77b6491a76f74ce2681852d55d0cec9db0652c8c81d7cab274a3a2643a368b25))
(br 164
(k 8 21 0x10b9da8eafafaa5cad3f0bebdcd72b67bd2e569fc5c87a968b917becccb695f2973b1af1742d47b28ef36ce541efb272be8baa699917bea8e7bcdc93a3679ac61696b56595a8eb1bdcc71567ba66a5c1cf31ee99a8f1b9d899ac6ef51cf341ea652cdb28c9dabef731d4785a062ca85d2d473025cbde2e2de859ef3b1ef1714b59d83cdafe7b9cb5fa2c94d514a46947326eab290f2368a514be9e717998b29aa52b256313b6db064eeeb471b70f939812949dabe3de8f09266859eeb1d164b0d05dadf0b2bce33651bb590f3bd5f6192ba7aba2cb2b4fc85cde2e0a35f6169f8bb2ac9f29caf6da365acb94ed537b9c677a8f2b1ee779ce718c551d0f8dcde124ec0ebad6caaea393abe95b812e451e5663a3673c24a3a073f21256d964b05)
(br 134
(k 8 17 0xf706db16ca49dee85ab73b1de89a4e7bccc9dacaad9e689a664ed277bcfc3dce78485d96a6598e6118e7924e6390f9952d1c2bcc321ca314657c8cdb42d8a3e93a3c8d94a93b57d23314858f742d2b36676af94b60ce336d1342e463bcd336d133dcafc2e4a4ed5f2270f9386d9a67bcee67a118a4ed5f1f4c921db3b92e85d98464a742acaf21caad90bb6c96e954684ad336498492a6693a462ecc730923084f2c5528a5cac62a267bc3c629874708b9758657aec859eec904243882938e231d273c87baecc264a96cb45)
(br 146
(br 162
(k 8 15 0x8da4e89a0685e0cc0a076b2267b96f41d8a4489f28d1330cdb22685b2555d0cec7b9b644a2620e85a27471665baec85a26c9557435f093b64892ecc5a58d9226265389f39def1710745d13a3a6627cb949cbb35defb9216729926d86d21c7d3245a2744e9925dc8d5f1ef17ba8f395099a7ec63bca72bce732cc3a38f752cc39587bac6a59570b45dae0c2f75d83c8ba4987ad9196891862631579185b62166bc4cdb64a942ee8e19669ced23998c918579276168d)
(br 163
(k 7 17 0x4ecd752cc31ce7bc9c31e2616e518fa8134c2aa3c9d31dae36ce71f44fb5cc79388146cc722e9d61e0417647ac67f838afaed3b77a169b9ee738af314bb4ddae55ca72ed3b639a613b834ed870929615e3eb6cb532cc334e362bcdb32cc31eed324cb5478c32b4739de7b9b638aec61a6eb5409374eca72ed2763a947b8a32edae29c9b638b718e53a948d698d753cf373986b9)
(k 8 19 0x11718b5b2ca84a46d922e91bdc62927530e741556799ae9394624ed71ce939e66ba2ec5b28931966905690e91d5d8e6999623d4a5caac8395752d5f2762693b5dee39d278184faded731c64a0b5f28d2713eb1a970714ab1a0aa5aaaafbdc7bd3e1614f7b9a75d1ee918ad3dcbb82d5d5f1b67bc9d63adcec6b852a12d95946b99679c2e0a59493c2ece212d9276a7a130b56e9649d3b34d632bdb6196639726b9e669cec9da4f652af5f48def370e73bea69d877c8d0b3cd03a591b4dd0304ed7ca56b96f0b6d8b732d772ad5f48c699973b7b8779ef3b2de273320a8ba9684882ae4a5426ca44d1712b34edebc9053ee5469a5653a0aa5247096c8899a73b1a6539971748dee40cd741cf744e673f)))
(k 8 17 0x10b28e52e2e45c9d89cdcf72869b9a14694b230c58b8ef0dbd0b1676448a58bb170a338d7659cedb22bd566851a4ecacafa469dccc33a9dc5e6613b13325379186caaea5c5c6c9c63dcc9274e385cec719ee45f06a5c8e5795041d0f9d9569fc4d43999338b83de768bc3c3962f4b9592b2ea4ec1c43d0b1320e519cf4b91d9430e0e59a266485cb950f1b28496ec90cb8595e2bd076c9cf179b9de26ea196ef728e5c98e4eb8c4fa8661992d940ca1aee461865da1f0b20ea1a9e8b8f2f7061b5d2389a0e7b9ced951e4e2ca44a5cb2a7681996839ae77a8c326caaf0d73bd6e579665c9ce9d093b5d034e93ec30c216683c2d234e8af13a498c272c2517b2aec4ba76659665d98673b8c5ad3b4fdae819ee719ce2eca5b0cab3241ca76cad90db46d6e819c6739036590945ce35d8e75cd1e5705)))))))))
(br 192
(br 137
(br 146
(k 7 14 0x52c699b68daaa63d1c9591baacecaa9af430b32ed0b9d8ef35d27a1d74a3a465cc83ae74b23e63973559aa8779049ad66dab68fe2d1b5be7653cd72b6861ee61a174b47d439ada4b5a769a8db1ee77a3f2318f3b31517aa93b55d4b50d5b34cb31b69d9a6c723c56e0a69a76caa3ce46d986439664e8639a66dced97b4947bcabf45)
(br 132
(k 6 15 0x165274954dc394d338cdba3ab691862d4cdac8d172766bc7d33aa96d63505a692b38c7b98e8f91f71d56cb395750b36579)
(br 188
(k 8 20 0x42ce328eb59c7331232e63e6ca66619ae46e8e1565bb8db653d4d30e1623ea3d746c976b5a9aa3c9ca7936aad8c659926c97661c6c8da865c986554ab83936a7ccc9b9ee779ae87d17062d47d176858fa8f8e5324bb2adee4d04f174513cc871f4aa549aa264f35aa249511f4cd0b186e3279d49396a2ae66a2a74d9cc859b2471b2c57956bb2e48f9c6c323ed7364f62a4db32c4fa8a55aecb32e4b51b285b0d225155f58cd52e4e32ac71a6ea2c8c61c6da735)
(k 8 14 0x11f3bce311795a6f4516aa18d942cf723f5daa8bb34c8fd954d29aa1a3e9dc8cd486a769a93b45d3729f351b2a1ab651e9e8b95b9998b9da28f747d2325662a9e53e3f172768ba6f33aa91f4dc52eb6c523e9993334d8b912b7552ab8d51e9a55c6a8c35ad5b93a6e53c9b32cf734cbb8bd1c4e9ae53cad554e538e3f3b1ee9ba3e71a8a354e55153ac6c8c5ae8ead8a7b163e958c534d2b8bd36da35271a576b1c6c332e7b93695c5c61a0e9b93b999ee315233dd1f8bd56cb39))))
(br 74
(br 107
(k 7 13 0x2dc69cdc1a6579ce5240cac2672b9ca5a0c3274b3a2a972b94c5c559ee2bcb7274d52ae6a9c9054b49d45d4320a4ea2f2b94a6f1f1b6525394a6570909493b2b8b8bb34cb73561e81899a06bb2dc9130e3e479dc2ac9d9c939a29aa1ee9d9688f9b67b9a69d9a8c34ccd345d095365307)
(br 132
(k 6 14 0xda98b5513b4acc551d79baaaa8293b496542ecc3176611b4ea4ecb42872d55d4b51d2bb4875b691a82ca45d53952d0561a6e4a5964a5a649d55252a3aab072f2abc3db74d)
(br 82
(k 7 10 0x18486d250510d3ace418742a7cd54511748d1f43e722929c9ef1f48e6ad908babd965ba4e29d3328a93c5d7634c45d8cb361ca441d4747c83c5e7282886da54920f4594aeac526a82a8a629371865379)
(k 8 17 0x6da2e7395671b14b340c1fcb545ca7659a69391729d7607a36b2cbb49cea2ecb54e89f2ac996c9294145b9573955494a1a28d158aaf10f45d5b29e6d96ebeccd2735692918a33548b1aaaf2fa9195695a1ad915e75246d320a3a9aa8ba469d9c8698eba11058f9478da469d15e698aad99a8bb38d330ef23d76999c67523679a1a3cd4b3be3e91a2e99a765a21b350d2555f48ba4ea7d341866a8b98ac29ab490d587a2f6d4165249cd34b5034154745c6c98b1b28f2320e8d94b8bca494c3e8a22f4f1aa778d546e6a94c7ce3bcb0c1bc872ad1b38cef1458631aa7d254d3a8435864d57634cf79c975b223e8b89ac6d1f43517a4b0d3a1dec318655cd6f21c641d3ac32a5aa91))))
(br 130
(br 162
(k 7 16 0x9ba572353c9ba9f1743d555ad650bb93a8e99a2eaa8b327cb920eaf40ce745d2722e65c3c8bb5e6e4ccbb7795555d0356c7293f3742dc77918642d334de2e7188bcdd3356d2b53e368793535ef34910f275472f2b395e85aec939969da8e57b5c27487ada9f390c32bd5321e1e859af49838af39c5295e4eaecef35c992e44eb0e5729)
(br 156
(k 6 14 0x1ae63a2e81c948ba6683cdd0915b4ea6e30d4f35e2f2b25663c3c95a6ea3856eaea396679c96cb2724a9b9094deab23354e326e24665d5d5b4de4b29)
(br 148
(k 8 16 0x24e5c95b61d3c2b725abaa6a7cec958d73bcc747e4abcd2c579724ad572b5af37107a39093cd2755cd79b94707d134c262952469ed990c254a9f0a176a3c1d091965b98a6c95e849af37ce9633ccbb2e4c320ed792d74a59c6a78d753e4ad485d9873a54cd487a16938af2e66e8da1214fa3c7c54cb987a8e799af37aedb46a98a2ed2b26631469aeabc56cab6c8c730a96761852b2757231c5da6695b8cdb15ae723ef33bc298d30f61887e1c639465dd8c5d95af72ae6da6e87abc47d2ba5a75af49)
(k 8 16 0x49cad554c32463bce79da8e4acd751eca58cef1df3751ebb092a6a3a2e2b51732cab43e3607551d76518da57b14a9aaaa3a36d9236c2a765629e5693b1f46cb1cae7627656e15532564f9b2a395b7d556662362d204d70c59daac30ce7b79b68da8e99a7428d1f53caf62986bc93a99ae4a7a677d31e4b4911f2751b9ba666dd34998c352c8fa17336c88fb0d3b4cd4b4e86caac61a74c72e64a47d0f2dc30d3a6ccee3629a53a8f2724e42e3f4f04e9ee3e4de4a53b5ef335))))
(br 109
(br 146
(k 7 22 0xc727295a0ea52662fe519deadcad39574e741e52918b1ca5335263646e8e41d1b63c248da8e73a6e46d8eaf23683d144ad6331e0e13b47315338db0c99a6aa3c9c1ef2b56d47576529398e73863ca60e79a6ed70bb274c76b8a2a6b0735d8628ec746e1235d454dcc793c2c49d238595703)
(br 132
(k 8 21 0x21a4cd4b56cef35e5683af2297631df2b35e876551c95a1e858a5abf2b2770721e65a4683a4e6b98f4f25641cab4cd2bb19ae85d0ecaa390f42c85a1ea3d96f32d5f443cea5aaf2a3dd4a3a1e48d474a50b43e5a72db4a3d74839073dd339194787a175512d52e0e99a5677a1e614c557d2b43d4b39523b689591b0f48cc5aace4a39479ca7628f2724f854ee5a99899a770d879caaa92951ce58da174d2665a53343da128e83abe72df64e85885df4bea769d959855d5554365b49)
(k 8 21 0x4ed290af28c972dca727d8627ca56289f638a530caf5d8a7bdcef26d93271297bcacf309ab0cd53dcbb272c59389c95a4f977274ec5dd165230d2995a8f0728a51d434ac95d1652aaa7218699d955d86c8c525332d5797ba56918d32cc699aaaf51652256af5d895aee4e2572920e95aed8613672c9c22c9994a56a5256c362c3c57a764c895aaaaf256a3c9e6a5261a4ee6662883a8695a941323ed14e79598eaf9492d4ad234d4a2a6a63a4e57d1c2954583a5657ca42ee0e86a4e95aaac54cc9499699a1a629670f61c6c2bcc38d98a87a6691c0c5d98a948639225999262cdc5dc352b93894a46a3a5a95c1c4fa8e95c9d0f61c2c5d858e0e3166f291eea69772d26f3325240cae1e81a8e1524e9665bca52d12d93c1c94cae16d7)))
(br 81
(br 107
(k 6 9 0x14b4e52514718f3b9282751ec32de4f073bc52e3e53976355ee62875314d594c3c9c94796a4a494c594a9b09)
(k 8 16 0x6396e43a4a38d4e3ec9c64a563258a928e7324d39dabc649266a9de69a44bc935214b54e98a1e677b14d51c6d34ae524ece72064ab90c70c750ecebad8e0e1f4ab93862a4b2752e0616f1f23cad26de623e799370d46d2349503137272bdce24f072b49b4ac629ab038791f435253152977b0c9b9de83a169396b4ce569193348e1a62a724ae5234d0332ce73be4a4ac4897640a1ebac1c409aaef61d144ed4b50ecabe95ab6abaa38e54acd350d4b3bc778c7b2d1e4a4dd4734cf742d2b3beaa1dea5b0c63a64639ee4a4b777aac3dcea42b265a0aba1a96a3aa7652a6be8c72ae47559c8929ca75614c52da5d12b9da8fad11b4dd1fa3a16afdf69234c5a92daaa1687e0c93a36c9266b2a5a9396b753969b09))
(br 123
(br 107
(k 6 13 0x49c14b0726cb493b4f2b64a15253b1d4f2cc4dd4a6a9524eae452aee5267d6f17664aab4f95c2d1f26e99a4e64a5aa9a72a392594c249d862cad55859770f)
(br 132
(k 7 16 0x9d2ad3715a958afaacec639772309f699764093a7398e57d1c2875352d4f51eca2d485204b7324ab154610c7649d489aa94757c5d0eba127455d96db2d14f50d4b2de4a96afa53ce72ac9f4ec95d2d43b2a8e30a52cdd47ae9652dcabb6ca46345daa8c7274c913b5349eca6289749d2551d4b391479298ac289cc5c92ced5f26e999c747d694757c9cc5efb49)
(k 8 17 0x10d495474dd0746ce71471fe731717669a564ea165aa2e2ecc734e4a2d51f4966a4ac9aa4a95abe921325594b1f4ccaaacb172672321b259c8a50d332d4ab51632ad4abb18e959965dabe533b05d98e9aaca61314d336525055cacc78b8d332cbb2ce4b3925aa7a2e92de41c72b5b95627d664acef43ce341d77295285d9931b48cb31aa62c3c3165692c5c5b956ca94ab2a6b0d57d144cc9da48c51f48d0946291b495e49d9294f4ec9d96885cec529e65ba76d32ac43d236995e5b93e55b545d93aa3a1e3bc9d95d1652b90ab42c9ca6a56acd925c96a5253920f355da4a2165b949a3c94799c6a3ce58b27)))
(br 186
(k 6 11 0x13b4d5472a6b5a769ad2ca2abe93a6a52d35439555164b7906190e64adaaa9af4b9697da492d3969b09)
(br 46
(k 7 14 0x4ecb947d2758cb1a5ac31965c9366198a95a1671c24d320e6594f48d0f18f1f18e69ca52618f0b3a88da564fa1ed324a84a7293b1ca9628a92451221e43dae81b4d272a54e49c85d149ba1e8fb5c8941d096c8d339cb347ccb256f340d5e1bc57a648b256c329caaa92a5c25c687)
(br 67
(br 200
(k 6 15 0x93a7635cb7a4afa95c940a99596b4bb286bd2e4abc943beada2fac2b650fa4ca4a7aaa5ba3e4a696a4cb4bea46a992371ab65b57d48e533912794d34838c746d2743e1671a3f35)
(br 214
(k 7 15 0x10951d854aca1a1e31d0f424d74ad85a3a92276849af6551d7d574c2d26972924683ababca9e6ba3f35296aea0e6b94b50d6584943bc9799aa062973b2dd2920e8fcd484df52b51e93251c638d2ba5894d2d09a48d74254f4eed32d13b52e3e495654d50f435b24950794a46595478490748d0371ce4959ae9d8b5396134d)
(k 8 18 0xcb35cf3196819ae8934cc321e35d0740e3e9316a2dd0714b3f8ea44956d723c9f43da65484f55c6bd2d8334d0d63c2c52c81619565b94b79947639ae818d731e164a5a69d15681a16325096b9e68396e46d0d41d09658b341c94a469ca1a9aa1eb7698cb3ccab5794b10a3aa6a579dc9b41d86d9095abde6859962dc77905a61050f6ba06a718e24ec72e4d534d393e916355354e53249d035392d4e5491734b849554e5493544ea37355154b61b8ca28f352e5249e7213329555396a929a68c72bd2b528a3a975d5948492b3cce5b4c956d554458e35798e69a1e93ce47295e4350f699c74553482c5)))
(k 7 15 0xe3236969caa517659a16819e6719636592945d1f4958f3b1e685a0e71a5a42ce345d8f27123779ce1635d93aef32ce78ba3e63a1681a1ec30e76496a2ed8a13aef43d864a44f957076591f49d1b48d2b51dc685c2445cef84986d3))))))))))
(br 148
(br 200
(br 164
(k 7 20 0x10a5392ac335c49cb79a93242ef482b1a24b8563527dea5ad921a18e699e4b29d46398a3d22463a5a85174594c8d93e97641d2f45e4a4bd275a869a4a87cf52f2ec52d1f694f25dd9462bea0aa55e4b9)
(br 166
(k 6 11 0x35d4f49d0d29e38cf3938974d4a96b86ba9e59d1753d4393da4ab954f48d9634e58627a8bd8cd53cd0f4e64e25669c3d0b6bdb428daa3cce75aa6a31552b9)
(br 182
(k 8 16 0x4bc858f735e7f1f0a9213659faa72b434939695c9ae2d32b2b6134311f4356a21e91cad1f3bd0d61ad643c87c2e9f3b0a93667ea195b0514a6a8aa35d4f4fd6349c274a3b792e93c3cf2355a5616d230db249c93976d74ae2e3660a2757214f0f45d522a42eceb951b257ade4ba4e5d953050da659525d96f49cbb3ad94859175bd43699576d9c6c52b6133d186938f749e9e9e92730e1a35cc349d232d62e614c55f5233de1339)
(br 190
(k 5 14 0x2c6959ae4feb65d94aa584ac9d42ce7a59ae82a7ec6c25729aa8765)
(br 156
(k 4 7 0x13b38c3dd278ba1e9da9507)
(br 188
(k 7 15 0x1950a3286db3dd0552e1235d07415725a51f52d4b6563426cad41ed325085da54aca86d9d449e16a59c6c52167ba0f2532a951c7052b48d07a2ab1a56a961224a8292ac691b092b5533d0a5da64ea7b3335)
(br 154
(k 5 10 0xf2a52a4b921e43c87a973b38d1b3e91f4fd0f4354a2973b4f5724f64f69)
(br 158
(k 7 14 0x30d32719e4264f3a51326c9566d879d28c46ba164b98736e4e42e64bb494599764acbb17693c78c341ed62ed0f2bc6d214a9275b6414bb54c2eb1455a149d5b869c3d2b11238aed4b090852961279ae439cdb093c7ad66dd949523e8795ec53a8db4acbb18eb72bcba4690b0d331e1e93a3e47cad718c72ec557bc2452e1679c942ecaf31cad56e126ba4f17529aa294c53557369)
(k 8 15 0x34c83a3e79ad450cbb85286a520ea1b546158d849856350f93c348694b959691d4a96ba0a2772b0f31f4375220b2b56c6b8c395cfcb39ee82a3e2ee573b0bb275074adb67b8d782d3c42d2b6d8bb7b8d73dcbb82a47432c65b9de879ae174752d6574b8490f27655976939aef71ae778d32ee0e42e8650e1adb0e38fa56868ef43e134b5285da566bd2c699aa6bbdc959e66ba8d055cd943cb3258cd72ed4b84895d2f2a22ed72c6c32bcca90a5689352c9f9ce8da0edb3a8d716ebb52cba2ec8546c242ddae619f419655bde1255d5352e168f8f78ba96d325)))))))))
(br 162
(br 146
(k 6 14 0xf736c9f615575e4af8bb29caf2e70a35ef266d1b1de4f9ef2b5fed2599746598636d5e6b9762edb22bed25cdf46bad25cd744ae168da0ea5234aea7a5f60e52c57b12aebde2f39)
(k 8 17 0x34cbb2f3052bc46d5342f5ecc90942cdb264c369a76abd9ca3a722bab48b1d76db3b87865b0e961673b38e5e43e4e55d532dab4cec43cc3abd9d072c661d6ce321261b2e160cb26e1ea9ab66bc2d4b39e2e41cb338ccb4e6473d0db294c35f57f5d897c2cc35fd1739d2741cef6b871c2cc339d330e734d673df0ab7af2bec1d1b45ec69cd0c2bce73bcd730eaead8adac70f22e7bc8cb194756dcf7d21e779ce97d2f0a3dc32d392bec6a3a2ea59cf3db490f48c82afb0930ccd8d530ca5b4afa91c5ce7b6cac43ed661a4e8b91b49d0fc296b5bd1749eda4aefa4ed272bd053dd073bca313d4cd4a93c3d6338eba1765d57425e6598699acf075d9de31e1ea52357d1ae43d965c986b6afb2b2ba77a5f05308b1b0b075b4ef4adb349))
(br 182
(k 8 20 0x1371799ba2ea3b5d2b30cb59866b9deb4cecb5af34905298b3b49c939b6294d56bc2d2345e6e4dc52952629b33b868a531585356935d21e7395bca8c543cd5bc9635ecadc9ed606592ef76b976b18659766db5e1e61a4e8fa9429d4a939465d986579d5230d385b56ba1a75d2549d4b5278b9533d18d309522d7635bd792e69251cbb30c859c661a37490e348cf230cf4b92a6bb052862869b9d523caa8e51d3705493ba5b199536eae716d33d0ea8dd75236295a0a9ababb3d82afa15a2ed0d57655374b56b09)
(br 164
(k 7 14 0x634c39ee5197269d749a9ab2d13d528d745d1b626ba35f1adeaf2414f75cd8c10d3bd0f6d92abb31c6b8e350d176398abe9e48bb654a0a39e6a53deba9a9e4d93e9732706396a658b1aecb53093d235a6235b2a514a7d2e6ba10d41cdbb9d7433a6ca96bb85297251ae2eae71a5ad251f77b3b)
(br 188
(k 6 13 0x15d414b494b3d37a96b3243d95b494b58eba66666d70faa920e7198a51eba185692a67b2724a9692aca8b18c2d8ebf43196b1ace8ba1e69d2c82a4b5721eabac7539e88fd1d3714b3daea6709)
(br 190
(k 4 4 0x21325674a3aae4264b5d)
(br 194
(k 7 18 0xc534c878d329d766123f399d92f2bcf74ccf32c7173bd0749479c7dae1b677d6d4b51c6da72799c73d1c7379390552d256ca9430e0a4296a30c4b95ed7529f4c19a6a992fa5834e5e7910f5290a82984a99e953cee5411b52a0a5aced2535ce730ae416834caa32d1f38cc234cf53915a9c9c73724b4b5282aa94d71f60b09)
(k 8 18 0x56cd34ad7bb5a951711756d7656d8e579a60ba3c90ba5079d29d58b0919550e4e634c552e130d1a92d72a6a847dae30eb1b1c4b97671bdc87b4caf9d8f72ecb331e4ea518657a4e10f41da65da949b30d2635dab950a569976939ef172a46aa0ab49528bae46196647d17308f2348932bd17ca8c31b6b5a5f9b18e5d92e932bca98283ca949da4ea59c66d9d4851b4579a5172a58b099ed7420e8ba1337117424a32e66ec528e9ba1305354429ab0dae9374e5479685c9aa54b2b6734d0b24e5ccde6aa1a579d2768d899d744f976b995a9cad23dcd341caf9eced4a4ac9f2b68fa0ed7234a5a5eada0eabcf58d67434e766da963dd0536d4b918bb56d4b35e1651e375d8488dcec46c255d5c8bb42d5b4351f41cf345f2b25))))))))
(br 156
(br 182
(k 7 16 0x2dcc52ccd54c96b1343c8996f62ce38fa5681a5a93ced5f0d5899c638eaa44dcb2318a1d589275ad91c246298b14b35dcaa7dbd992544396664b567a6cc5c62b126ca96d693b0d1aa639c64ad2f4f527899ce6653d3652f878b5315553661a3650d8bd348ba1248c1ad358a44cf7425434e90d34d13555b37d)
(br 166
(k 5 9 0x554b54355b22696a4ee323e69b553d0c78fa66719332dd27869f4c5)
(br 162
(br 178
(k 6 10 0x10f4dc41d2b7bc8d092669bc4c34e26778ef7bc5c639864c993050739865dcce2e0c357aff1722ea9c3e5644d0738e4e45c4ca2e59b0ce791cf4324694253a9b94b414639a73d3de2e71a4f49)
(k 8 17 0x12727b174943dd474ce0e43d132a51243d899e949435b240d334dd1726f2f44ca1a929ec3d4a58ce344d8926e89a879d5260a625496a90f57d439ad7444d1a6293d3173215f23434b5c4cc316b30d4b5de7b174971355089314c32ce7630d2540d0e4f5473de2e30caf4c9236c90940dc62974740d2f38d2713d8b9b67ba5e71a4f370f78ba8e43ab651d4b9dc3d4a28f0724f0d43d1a28e7bc5c8b90ea3ab70f38daa48d0f9ae1438d374f51350d6b4ed0393886dacc34f65641c9d3dd3d9286cbdca5a2644def3d2266ca1a7ba0f473549d8bda452d2f0cb95a86aabde2e91a4a819233bd2f8990744d8a2867bc5d5548c81c94aac4db244d09525c644d2722e89c968f7d))
(br 132
(k 8 19 0x1534dce31c7ad27487a268b9133165e276c78f8c70754152fd0d6d4719163b0b1f9187bc4d1750d49322a4b0b1f2bf3d558686b791495474f6a648cd34f5139b8db44cd34dd53314a523f851253a91b918691f322c2c8d0571d74a3a3e7192f32d1f20ae3c884ec5d5f38c979c71f51e937d31e49ccb44d1f4399256d3b525b5495134f6a63dd1f18f324b3929771345c8fa0e8bcf4a4c158e292a9bdcdb24b132930522e839ce8fcf5563dd3d47d13415232cdc60846196a638fe649d4629ee3aa4a9e9a53b651254acab31c95ac663cf51fdc9b54ad3d47f121054396672c8dc6192da95bc49d61a47c43b1eb1a248f9eec5bed543149d6b45a3dd052a7251c64ed24b1a0a71a3f3d2b79db2953676fa86ec423ebba7bb923f892eeb5a7a96ac68fb8c3ac36abc1)
(br 167
(k 6 15 0x26b532d55d38cd5153aead25ab0a628a9a5f5d4176a9a935cc889a2e81a3f5dbe9054d4b37192d5f4b54d5aaa52745292740d1f639aa719853556944d3a7d)
(br 170
(k 7 13 0x2ba61863d95374f62e9795d9ac4c6c9c63651f38d33899f48b8cb2ecd3354c34f4e336c45eba5aea626910d52553d8b95d495223648fc4cfad7266629b547c34d0f44dee8f9f58e44dc638ea60d938cfb91614c2a261f4d9c887be871ba98698d315ab3b)
(br 190
(k 6 11 0x113ae90d47ca59b765c284cc8f38e2765ce90552cd328e364b3a9c4e4aa52d2c39174155dc29275cd2b86ea41e4939052648789a2497b654b911338ba3e54d474bcf345e4f49)
(br 137
(k 7 16 0x31b0d6751726aa1aa645d4b2525e2aea58ba4b3d0a9c94ea719aa2a725354fa26f174cc5aa66479c79d0d3639b555aa6ccc954a55d171574de2eada6682cf7536527a868e326e60dc7b51378ba5ea9cf4dab32a3aa725112699c70d27697aa671862c8d3b4bce334353da899ee732494c5868d32d4b36a8751c66ae84b31c66b91528e3494d54342d5c62d51238db3913e8e34dc929b30d355235d)
(k 8 18 0x103614a551c4e976b1c5c9b9c71f43c4e89dc2a6f27342628c5c29251a53a71cecd5434869ae6ab0b8d34adab1aceb0a49e1a8b8a5928d0c9d634967b692a671a6a15650d8ea99aa50d53838c386a6e48d474ddc68fa947ba3e719f452a6e6a9c68fa44529ab35938bba6aa1c3ca3a671732299c9497c7dae40d6f1a641d1f52b1d5320e82b8c1c72f36c639a6f74949298a46e454b0d14a9ab56775d127354e33e8b5a0a8bc9f521266c9771751d1f0c78bc9d4a1ef17b191738c8baa683a56719f51f43c83a3e95ea483a1e8fa5671a967765)))))))))
(br 164
(br 200
(br 132
(k 8 18 0x1a51cb5d5d492a575518e714e5289326dc14b724a82a5abaaaa5d0551f556479056390571a9414a96b2cd349c69a2ec530ea60dea594acb0fab736d2730cc55590f45d1f35aaacb527638db316361865596f1f23e7bcac2b58662c9d2d718b41b47d216ca8285518685314ba4693d3154ab90c59d8b298a52cee3e47cf7928db18a2a92a55a94b7938b2aab3baf9655d4955562e9697597c3425e9998f854960a5596b18e5da4c8da4e92a1682adecac6a5a0dbb2a4a4aa0ac324ec74b4ea46a7447cdb42e6686a3683abe42d1f46e5e54d5f938629ee6bccd3f49d0b8b83690a6d8ba52a7e85d958d11a4ba76577d)
(br 92
(k 6 15 0x9d244214a5354e526b6915d38e0aba9aa72a6a918f9634ee562946ada491938f72dcc92d2a51aed5414c58bcf44d44dbca7a4ecb42172734d3b62a6a9693b0d)
(k 8 21 0x12546d5343cef45ce715346d8623e739dec34e9c64d4c36ad3caa9ad5356ab28658b50d34d0b21699a74f75964a0b49d38e7a23f330ef4eacb1b40ca79df4b9a9356acec168ad2ed1e4155d1b62d5591f17664c952d4e8deb1aaec96fa6ab5c868ea42afa929ca30e6a1c6c35a9655f4baa7b25394856488ba16c32249d26ab56ac9c8398b5ad3b53cd554d2f34d338593b4cd278ba5634cbb0c36c97681196859a66da3c858db9d9a6c70aa4890a839b6ab9295331cabbe92f54c93ac65a4d5d6c5e5a1aa911e5691a73b9a84ccf4c523c96a6ac7878552045d22e958c754c855f64ad911e55976be9c6918286da4f653161aa516e5296a9da4e365864ec16b0d278d89d93b52c953549d8e1222d55852da4d9415022450559430d1b48a4eb48f3354b53a6a88f93a6ccec8f94e6cc9e1a7d)))
(br 132
(br 150
(k 5 11 0x10a2bebb4be8a6390d31d479296a5d13d3668a1c693a0f3d36d2fc2af2a527475)
(br 130
(k 6 16 0x859ce55ac76b57d479ba76bec7c8ba8f332bea38cb36d0f1df4538eca2ec9752d572770a276fb2b26e516766da571b1665da76639de73a3699cbc5593a5c8db63a3725)
(br 139
(k 7 12 0x4cdae8590b4eda64ad0732cd35dd2c428d342d4a3a96a62cbc4293a6396a938cb34d8a5955d3abdc2052730c7b9749d4dd0a09f21caa30b4cc749d4a2a6aea4e63d94ea34d372758b3d27a86881434ba4e8ea95)
(k 8 19 0x752b5ad174314f73a92b2eda447cf75e5274bd8a5a5ca92aa73d6750d2a641cd33964a13b0f21f0b959c68daf3451b657dee2e49d395259e8e386e349ead6435799792f42d8a0b4b9729432e54b4351b16fafd1e4a3dd0f58ce346e8b5d0db25431e3e92a4f3d266739de42d768f98b2f5295731d275146bc945da372f2ee1425f0d27436d2f34cab1e93a3a8b58a0b96292a5dc29ca434e346e8b6d1de59ace286db93a967b92799a162966394e7bced3351e3e36d6f3dd6952e4a41d336b454ed2a2a1ef72bf4b958e341c93a0ec743c8fa4b535167b650a2d4c8da572f25e838e595a6e99d1f0651cd704d62cac5290a3696a62b94ad4c8719cb4b36cf71ee8fa672f0b934cc52965f0b5955642d4551ce34dc6da5ea5caebf7d))))
(br 150
(k 7 14 0xe51693a9a9ab0b18f072da99c3c35547b6c5c35db6a591f43e7a8bd8ca5a7a25e9ee2569c38a551c5296b2f27447cd95292a7b93ab4cd6f24bcdb3dd3d928f74f62f270af176d724cc38b8af30ce3af93242c8ba1e83cf4b19b677a3687a5f331de83a5ed938c77a5f795293d38d794cdaa30d794ce6b45)
(br 146
(k 7 14 0x10540c85a5e729ef4b574beccca5a36aa93daea1a0f75558d435234b2cb33de91b31cc520499a970d52881d747bccd4b35d1f296aecf46b9ee63c1d2b5c9074f4ad4aed33b0b9173835190742cd74ace53ce9651d0b3965e1aeb9245ee6d90b47d0336cc741e7b271ae77a5683a5e6d8d73255527ce54ae164bd3b99895a0e86cbc5c8bb3b57d177b90b1766195e48974a59232b234c93967b45)
(br 134
(k 7 18 0x1b64aa5e699849145d335293a6c88bdb55d628612ba69a9697a2e999d48daa88fa1e7bd74d945d6d2e430aba6db1430862a5b2a6b3b1695970e14a7b98a6ce945c94a62d94d5ae87b93a6c96f65998f742c958bc9c1ee87cee3641d0b54d0f38e4e174a538e5e9aa6745)
(k 8 22 0x20e64a1e364e39bab71b3bc9da2f3326681a3671cbc5ae2e30c30902bb364e342eca45eaa45edabe8e397cac57676a2ab6a9a662eea2ac76b4cd3b2670f958879ee64cbb69a074518a13751d0752aca6ab4e165d9e67bab75d52cc316b95a07571656155da2a77338b88ba673723c6baaeb1a06c754c63a06af24485a06a9a2e99922b938c1c78b54ec657b0c30d33b1b563e4bc85a0697a9d450a531616b2a0e7bac75d61cc325f3315d4ce16a3b543de8a6a8af63c5e4f3d24e2766ac7d4b46d2f1866cc9f0e49cb523693b0f623649d2e4b1ec48dd94b1d557d99838ec71f46c47c951873d5293a5cc9ef24cc61a671b4150b43e8b35))))))
(br 188
(br 166
(k 6 13 0x46d2711f899ce9390b4169eb9654a5a4e4fc38e268bccca7a172f4d54b13352d0b6b9e6739c7275cb2a52c6397271c9c8b94e4ccbedb3d0c7354e3ca94f395732d)
(br 162
(k 8 15 0x2ac8b9c6a995691ccc55cdb898c748cdb2ae0f2f064a962e45cba4a9c73724e91a5e39d171b29b1ee89206d79b9de4dce73be8617261ccd5713e87cdcb2c9c73cbe0e26ea1c8d2f71c149998636532538ef35c5d9dea3a0b07ad9471965c9a6e5244d743e6e65d3730ce73bd0738e873528e8ba1eaa90f49d0912b179b899a1cb46595e73a065951739ce340c819ee719cf4793882d955d60d6b555639990b4cd0343d6338d439693340ce32c684aaf139792fa9899996ab51d0521ca71a664c5ce70c2990c248a6665b0e473d24681aa69790b22463c194b1b24ec4d2f32ec29caf78b869324ef36465a168d295565a452aaad9184e54c97fca95348c89a47473967b25)
(br 154
(k 8 19 0x82c7c2463f3d1634ce3e96a9692b5c5d8611c64d9a6b9da68e9999730c9734d075a6860c272d75339ea962d4bb072e32750b4cc719ca4e9857214b34cb9ba8fa615a72a2ba99d1c5c92fb4d54b49974bd48b51f55228661a95b22ac4f956bb2cc7b93e4793a6aad4b913a6ca1649b0d231320e9b9c642d331731f3dce341ea615f619b2489b7131b725a38bb614676a595332b9244a99ec9c52c6ba0f5d898d54b69e5753d4b64e14b9392738cfb694f54f0a9a5e8fdd50342e9ebea472a1768583d922778f8e571c4c71a969ec9c89a1e798ba4ca5a43a1682d3d7214eaf2ed4b0e722e4ea5a06c72d4d34b41d4c939626154e593a5a92e6447a5a11713559aa9123e968e32b53d93da54b91)
(br 150
(k 7 18 0x35d225c9b284d54aacf448e7a075254f7919729ec24d74beaa48e9eb4816cf54f27ac72e62e22e9796a915a5ab9512f40d4f52d1729e92c8e7bad0a5c2e4eb19aa6b9e687a3646e9e53d4b58cd546e2f652969e91f43c9ec5c85a1e4f62f6d6b90750c5a54b394a9639c73d1c737939474cd4b4f491b8c8b9c6a3cde13a1)
(br 170
(k 7 14 0x287136544bed244d2246cc365cfa65c9b41c8d9b691cfe13914dc30c2bd173a9ca2d664e3594d548859505a7b3eb1b2abbc7c8ba1687cbd235c82e595246271f4bc97ccd231724894e9198763d09655ad5338c2ace730cb7a990b5c98e31dc71f36e133d)
(br 158
(br 208
(k 8 18 0x2275d52c819323dce73cd039b8af40d56478a386158ea6cc953134258e1af0b39cf31af035c85da8f092e4997185c98f6352d5338caf61889b1cf7244a96ac7c26f1754d0f84ac620a87d955f5ace389ccc8b887aae992ba82cce2642d074cca9b4ce736e132f12231d2f5d47295f536c43095e7292297d753389891cc95752ed29b95d4dd4b2ff5339434d53aea969bd1e132523e839ce2da5c9235d1525c92269d2e272325ea1a463cc79b148baba51f32d740ce71464ea0ac35c85cf0a54c2d1739d031b74348d4b6392f7191338d7358d5752c55e176b48e6f27)
(k 8 21 0xc348c4d0949edf5f58d6925f5d414979b69184cebe416d71742cab92254cbc61c8d562d5944bd23d68a5b2e654f175414e51924c96e618b59940e3e2ca91654e71b65da6673a170934c6b96e83d8e4a36cf340cd39791330e47531232ea0a568ea72999394aa2066cad22d25eafa9e91a4f995282d2a72a216ab9cf2f14b1f216afc9e12c70998fa6644ca9919225392342d86295952464e2a643a165b926639cb1f49cad84b8c1d455b6a4a30cc948a0a0c98f8bb4cce792d4c899b72f84a7422e6d48ca92e93a17664d950a4682e8b2852a60a33281c15955d4aa19918ad284a14bab2a55528c94882c956852744d1544c9b49172ae445d2f48ad2d5))
(k 7 14 0x5d5053dcdb614a9ccc4494b4d9af432b5371334dcf742c5c98747394d92464e4cd438989be6ce530682d1e135d172b2da493a5e216999a75358d4a2bea9d0d3f84849cf7b99366b95b430c736d53528cad4e128dcfecb91)))))))
(br 153
(k 0 0 0x0)
(br 166
(k 6 12 0x42d4f47d031c6819f4b912f4ad438991f42e4e5c8756a4b9b2c342271f38c7d2e53a4ccd41d4d789a56879ca8b9aa648994ac2758a64c9cd54bc5d992499cb175ca6b3d)
(br 154
(k 8 19 0x494a50aa7d0fb27352226c335c8f9c6b9aa8b92964a44d0f46c89a3687d5493c3444d277b9078fc94eba1187aa88f95aa52e64aae84fd4389a1e287134ae3e86a94a5976aeae7236532ad4972217952e64a21e44e3ec34949595ab522661a3e719f4438fa7296ab9c8a74356ba49c93d74c324e575578fa579106155855a5e57a7e8fb5cad2ecc957d8e9bac725528369c64eb0ce54bd9111a2a8db5d495733d2ea55d0b9289b4acad52b6441c9f3bd0f61acb45)
(br 200
(br 150
(k 7 13 0x87d4d4f55ce32e483a4a77a7e54e7aa788f276961d4852ec3a9b6a55592553d1742daf6527aa793a5a92a86db43dd0738cdb436ca1d4996c86dd4cb931ce39ed545565e495031ae4bcdb276125cd0ea649c9fac753b2a2e43d0b45d0346c38e125cc1c7ba37259d897b6479a125ca758d1e65b9b765a785b9c6853949d11736d0347d0b4ca956d0db42d56216752958e5c93a71c2481ac684c967b69)
(br 134
(k 4 6 0x4fcb2d543172a36d2f8496552da491)
(br 158
(k 8 23 0x34ce72daabb6d0b0b92ac8f31d2f8995531e7685c7c4eeba34d3b3de9685c9489a166da97270a5d4d55baa7e55d0b11a52aac5a2ca97a14e5295732b10b30d074ecc739cdbb291a9d05ccace52ecc78fa4ee30b9b5864d2cc29c679d755558e7611f41d55aeaaf3b62d7758d6b38caec4d4f1a66d8d38990b8fc265e38d5d42ca92ea4e95285b0b89938b7cec84cbe5630a958c734db5d0a9452a149528679a068fa56e5554aa94a14bad72ae62e5ad5d53d2f1ee2a56d32d4f176a8ab29455952b930a71946339aa4e9532721221671c26ba5763e89cec21f099dcac2ad4a0ab52b5cf33de4e959a6395726ac5eca14b49cc985ac6c70af3a90b2a90a38ac6ab18eb7b330992da523)
(k 7 15 0x4fd1b4ec4ad5d9d96335d2b9fd9485a5618e64cfd0bb2d54a9a128d87515aa5d087ba3e8590b5bd8b9532b09aa91f42c9f90b3bcd33dcc75742d9da5620e4d9d47d215570918ea995647cc99fa56a5b283ac253b69))))
(br 170
(k 6 10 0x1039d89dd2d374372a4ed95235655c8c51eed9a2c945b5176b8f73650b38e7635ce330cd9a2cb4394b98f8b9355139792fb1a5a4bd2d206a59ee6ac5e8b3d)
(br 150
(k 8 14 0x38c364879c73d1b2a5c2d149295331ce39ea1a434efa2d94959c69b90d4dc994a871d4c71d1d4b3a94bb296b6d0a39c73b9591749e6e42e863dc41eb6a1dd52fa28a5849174248b9b73723743b691728671aca8ba8f0912b3ce8ea9a2ec30bab294b45868a39cb6d8f8adced53257431ee72d164a21e939e671a0e35606c35ac40d2fa2aee1ef5b9d9033dcf393aaf1714ab6a2f1f2868f8a1d7ce5a2c9424e69a952563a6e28683a5eb1aec9d3de8a71c267b69)
(br 146
(k 8 17 0x1052574b28eafa96a995a35cad9bb0b5d0d3aea96a9a6f3d107adafe3649d3970a9593739e7b4511b52d1336cd33bcf742ca52e67635cad45d9741ce54266e2125ca6c84a36ada18a9ab6a5ceca5a2e8fa2656d0c6bcdeca15e72ae441d1f9da2693b1c9d2ee50d1fb2e6445ce52967693cdc4eeae42d6549eb655cd3a1a56afa969bc267a4ad0720e9da2f5b136539a62e49f30cbb29cdb83a570b1076bafe959caf71ee5195f5d93a6998b9795e22e81d7d4bbfa562bc9d6491a72cf68b69)
(br 134
(k 6 9 0x16d2945949d2361ea39c72b4dc2ed36839c614ab2c5c8bd1d0b95895d1d179b869bdd1351ce342e5f69)
(br 158
(k 8 17 0x52d7339c87a6ea39b764eae594c5d7ce3a5cac43e6ec387398685d4ce34de962ccc331ce34deaf1f0d336ce7ab8db42d1f2f713aecbc35d3b39cdbc590b44d8e71a6f2721e938a3a0e9dacb276189b9c73b51d5f52c3393ba1c9e12206a29ab0b21684c9ed642c63d1cd51c689aa543ae89f4ecaf10a5495e4e8aa72ae4324c359d43879a67ba974535429dae799ce65cc75d965424b94e9ef2707f52da6818aea76d340cf3538d339cf34ecde2e515272766aa4e43e8b5d5ad1326e55cf73cd0372aea6a87bd752ba2c5c3dcb336cd39d94750d5d156f749d17b9aae73c265e2af6b0af529ca294b9b2d74a18c741caf3deaea3a9651dc63966f090b2aeb995c9c6594856395ec3175594e52158e29503154e55c903324e73ce6f178fda523)
(k 6 10 0x9b96595843d4b2eafb2b14a71cdf0a336a59024e89dbecac6c8ababe5d38d8a4ecdeda22e85a8f2b4dca3cbc1b32b50d5f4dce72edb6d309))))))))))))))))

set_option maxHeartbeats 4000000 in
theorem result : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H4 := by
  intro c hr hb h110 h127 h112 h125 hneg h
  obtain ⟨F, hF, hc⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · have closed : ClosedState 0 238 (0x10200c000000000000000000000000000, 0xe1210000000000000000000000000000) := (br 138 part1L part1R)
    refine use ([(110, true), (127, false), (112, false), (125, false), (126, false)] ++ [(111, true), (120, false), (117, false), (121, true), (128, true)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · have h111 : c 111 = true := hc (111, true) (by decide)
      rw [h111] at hneg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [h110, h127, h112, h125, hneg]
    · exact hc q hq
  · have closed : ClosedState 0 238 (0x1000c400000000000000000000000000, 0x1e7210000000000000000000000000000) := part2
    refine use ([(110, true), (127, false), (112, false), (125, false), (126, false)] ++ [(111, true), (120, false), (117, false), (121, false), (122, false), (128, false), (124, true), (106, true)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · have h111 : c 111 = true := hc (111, true) (by decide)
      rw [h111] at hneg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [h110, h127, h112, h125, hneg]
    · exact hc q hq
  · have closed : ClosedState 0 238 (0x1001000c000000000000000000000000000, 0x81e7210400000000000000000000000000) := part3
    refine use ([(110, true), (127, false), (112, false), (125, false), (126, false)] ++ [(111, true), (120, false), (117, false), (121, false), (122, false), (128, false), (124, true), (106, false), (135, false), (136, true)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · have h111 : c 111 = true := hc (111, true) (by decide)
      rw [h111] at hneg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [h110, h127, h112, h125, hneg]
    · exact hc q hq
  · have closed : ClosedState 0 238 (0x100000050004000000010000000000000000000, 0x100a1119144111100000000000000000000) := part4
    refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, true), (108, false), (92, false), (88, false), (84, false), (80, false), (76, true), (98, false)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · have h111 : c 111 = false := hc (111, false) (by decide)
      rw [h111] at hneg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [h110, h127, h112, h125, hneg]
    · exact hc q hq
  · have closed : ClosedState 0 238 (0x50004000000100000000000000000000, 0x100000101010100a1118140010000000000000000000000) := part5
    refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, false), (144, false), (88, false), (80, true), (160, false), (184, false)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · have h111 : c 111 = false := hc (111, false) (by decide)
      rw [h111] at hneg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [h110, h127, h112, h125, hneg]
    · exact hc q hq

end OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H4 := OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4.result
