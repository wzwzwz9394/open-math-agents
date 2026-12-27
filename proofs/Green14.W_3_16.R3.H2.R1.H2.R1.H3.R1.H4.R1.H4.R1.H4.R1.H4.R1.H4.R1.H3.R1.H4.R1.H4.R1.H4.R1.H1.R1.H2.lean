import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @ordinarybob. Symmetry-folding Central238 SIMD verifier adapted from
-- @bigdegenenergy / @GusEllerm / @wholien / Michael Siebert.

/-! Refutation of OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1.H2 (slice p = 117) for Van der Waerden W(3, 16)
on N = 238 via reflection-folding multi-lane unit propagation and lane splitting. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2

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
lemma pow_dbl (n : Nat) : 2 ^ (560 * 2 ^ (n + 1)) = 2 ^ (560 * 2 ^ n) * 2 ^ (560 * 2 ^ n) := by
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
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 560 n))
lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 560 n = 560 * 2 ^ n := by
  change 560 <<< n = 560 * 2 ^ n
  rw [Nat.shiftLeft_eq]
lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 560) : tiles n m < 2 ^ (560 * 2 ^ n) := by
  induction n with
  | zero => simpa [tiles] using hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (560 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 560 * (2 ^ n * 2) = 560 * 2 ^ n + 560 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)
lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 560) (hj : j < 2 ^ n) (hx : x < 560) :
    Bit (tiles n m) (560 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    rw [bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 560 * j + x < 560 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 560 * 2 ^ n ≤ 560 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (560 * j + x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 560 * j + x - 560 * 2 ^ n = 560 * (j - 2 ^ n) + x by omega]
      exact ih hh
def AtBit (j m x : Nat) : Prop := Bit m (560 * j + x)
def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b
lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)
lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1
def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 560 → ¬ AtBit j m x
lemma low_lt_512 {N : Nat} (hN : N ≤ 279) : low N < 2 ^ 560 := by
  change (1 <<< N) - 1 < 2 ^ 560
  rw [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ N ≤ 2 ^ 279 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 279 < 2 ^ 560 := Nat.pow_lt_pow_right (by decide) (by decide)
  omega
lemma masked_M (N g : Nat) (hN : N ≤ 279) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_512 hN) hj hhi).mp h)
  omega
lemma masked_and_M {N g m : Nat} (hN : N ≤ 279) :
    Masked N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (bit_and.mp h).2
lemma masked_and_left {N g a b : Nat} (ha : Masked N g a) : Masked N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1
lemma masked_or {N g a b : Nat} (ha : Masked N g a) (hb : Masked N g b) :
    Masked N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)
def shR1 (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M
lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 279) :
    Masked N g (shR1 (tiles g (low N)) k m) := masked_and_M hN
lemma masked_shL1 {N g k m : Nat} (hN : N ≤ 279) :
    Masked N g (shL1 (tiles g (low N)) k m) := masked_and_M hN
lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 281)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (560 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 281)
    (hm : Masked N g m) (h : AtBit j (shL1 (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 560 * j + x - k = 560 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 560 * (j' + 1) + x - k = 560 * j' + (560 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (560 + x - k) (by omega) (by omega) (by omega) hb)
def force3 (M d r : Nat) : Nat :=
  let d2 := 2 * d
  Nat.lor (Nat.lor (Nat.land (shR1 M d r) (shR1 M d2 r))
                   (shL1 M d (Nat.land r (shR1 M d2 r))))
          (shL1 M d2 (Nat.land r (shR1 M d r)))
lemma force3_sound {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : 2 * d ≤ 281)
    (hmr : Masked N g r) (fr : Fact N c true j r) :
    Fact N c false j (force3 (tiles g (low N)) d r) := by
  intro x hx h
  unfold force3 at h
  dsimp only at h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨ha, hb⟩ := bit_and.mp h1
      obtain ⟨hx1, hr1⟩ := shR1_at hN hj hx (by omega) hmr ha
      obtain ⟨hx2, hr2⟩ := shR1_at hN hj hx hd' hmr hb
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
    · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx (by omega) (masked_and_left hmr) h2
      obtain ⟨hr0, hb2⟩ := bit_and.mp h'
      obtain ⟨hx2, hr2⟩ := shR1_at hN hj (by omega) hd' hmr hb2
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
  · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx hd' (masked_and_left hmr) h3
    obtain ⟨hr0, hb1⟩ := bit_and.mp h'
    obtain ⟨hx1, hr1⟩ := shR1_at hN hj (by omega) (by omega) hmr hb1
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
lemma run_join {N c j g d p q a b} (hN : N ≤ 279) (hj : j < 2 ^ g)
    (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 281) (hmb : Masked N g b)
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
lemma st15_need {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {j g d : Nat}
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
lemma need_left {N : Nat} (hN : N ≤ 279) {c j g d p q st r}
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 281) (hmr : Masked N g r)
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
lemma need_right {N : Nat} (hN : N ≤ 279) {c j g d p q st r}
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 281) (hmst : Masked N g st)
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
lemma force2_ok {N : Nat} (hN : N ≤ 279) {c j g d st b}
    (hj : j < 2 ^ g) (hd : d ≤ 281) (hmst : Masked N g st) (hmb : Masked N g b)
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
lemma force15_sound {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {j g d b : Nat}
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
def two15At (M u b d : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let u2 := Nat.lor (Nat.land u (shR1 M d b)) (Nat.land b (shR1 M d u))
  let t2 := Nat.land u (shR1 M d u)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let u4 := Nat.lor (Nat.land u2 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 u2))
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 t2))) (Nat.land u2 (shR1 M d2 u2))
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let u8 := Nat.lor (Nat.land u4 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 u4))
  let t8 := Nat.lor (Nat.lor (Nat.land t4 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 t4))) (Nat.land u4 (shR1 M d4 u4))
  let r := Nat.lor (Nat.lor (Nat.land t8 (shR1 M d8 b8)) (Nat.land b8 (shR1 M d8 t8))) (Nat.land u8 (shR1 M d8 u8))
  let m1 := Nat.lor r (shL1 M d r)
  let m2 := Nat.lor m1 (shL1 M d2 m1)
  let m4 := Nat.lor m2 (shL1 M d4 m2)
  let m8 := Nat.lor m4 (shL1 M d8 m4)
  Nat.land u m8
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
lemma two15At_sub {M u b d i} (h : Bit (two15At M u b d) i) : Bit u i :=
  (bit_and.mp h).1
lemma gatherAcc_two15_sub {M u b n acc i} (hacc : Bit acc i → Bit u i)
    (h : Bit (gatherAcc (fun d => two15At M u b d) n acc) i) : Bit u i := by
  induction n generalizing acc with
  | zero => exact hacc h
  | succ n ih =>
    apply ih (fun h' => (bit_or.mp h').elim hacc two15At_sub) h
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
  have hp560 : p < 2 ^ 560 := lt_trans hlt (Nat.pow_lt_pow_right (by decide) (by decide))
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
    · rw [show 560 * j + x - k = 560 * j + (x - k) by omega] at hm ht
      have hpx := (tile_bit g hp560 hj (by omega)).mp ht
      have he := (hq (x - k) (by omega) hpx).2
      rw [Nat.sub_add_cancel hkx] at he
      rw [he]
      exact hm
    · cases j with
      | zero => omega
      | succ j' =>
        rw [show 560 * (j' + 1) + x - k = 560 * j' + (560 + x - k) by omega] at ht
        have hpx := (tile_bit g hp560 (by omega) (by omega)).mp ht
        have := hsmall _ hpx
        omega
  · obtain ⟨hm, ht⟩ := bit_and.mp h2
    have hpx := (tile_bit g hp560 hj (by omega)).mp ht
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
lemma maskE_lt : maskE e < 2 ^ 560 :=
  lt_of_le_of_lt Nat.and_le_right (low_lt_512 (by decide))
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
    s.1 < 2 ^ (560 * 2 ^ g) ∧ s.2 < 2 ^ (560 * 2 ^ g)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma step_sound {N g j : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal e N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step e g (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  have hsym : Sym e N c := by
    by_contra h
    exact hn (Or.inr h)
  let M := tiles g (low N)
  let F := tiles g (maskE e)
  have hMlt : M < 2 ^ (560 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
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
lemma advance_sound {N g j : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) {c : Nat → Bool}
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
lemma tiles_one_le_guard (n : Nat) : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 279) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [tiles, tiles, tiles_shift_eq]
    have h1 : tiles n 1 < 2 ^ (560 * 2 ^ n) := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have h2 : tiles n (Nat.shiftLeft 1 279) < 2 ^ (560 * 2 ^ n) :=
      tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) (560 * 2 ^ n)) =
      tiles n 1 + tiles n 1 * 2 ^ (560 * 2 ^ n) from (eq_testBit_add_pow h1).symm]
    rw [show Nat.lor (tiles n (Nat.shiftLeft 1 279)) (Nat.shiftLeft (tiles n (Nat.shiftLeft 1 279)) (560 * 2 ^ n)) =
      tiles n (Nat.shiftLeft 1 279) + tiles n (Nat.shiftLeft 1 279) * 2 ^ (560 * 2 ^ n) from
        (eq_testBit_add_pow h2).symm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)
def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 279)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))
lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1
lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (560 * 2 ^ (n + 1))) :
    firstPerLane (n + 1) M1 x =
      firstPerLane n M2 (x % 2 ^ (560 * 2 ^ n)) +
      firstPerLane n M2 (x / 2 ^ (560 * 2 ^ n)) * 2 ^ (560 * 2 ^ n) := by
  set S := 560 * 2 ^ n
  let x1 := x % 2 ^ S
  let x2 := x / 2 ^ S
  have hx1 : x1 < 2 ^ S := Nat.mod_lt x (Nat.two_pow_pos S)
  have hxeq : x = x1 + x2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
  have hgd : tiles n (Nat.shiftLeft 1 279) < 2 ^ S :=
    tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
  have ht1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
  have hle : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 279) := tiles_one_le_guard n
  have hle1 : tiles n 1 ≤ Nat.lor x1 (tiles n (Nat.shiftLeft 1 279)) := le_trans hle (le_lor_right x1 _)
  have hle2 : tiles n 1 ≤ Nat.lor x2 (tiles n (Nat.shiftLeft 1 279)) := le_trans hle (le_lor_right x2 _)
  have hxg1 : Nat.lor x1 (tiles n (Nat.shiftLeft 1 279)) < 2 ^ S := Nat.or_lt_two_pow hx1 hgd
  have hxg2 : Nat.lor x2 (tiles n (Nat.shiftLeft 1 279)) < 2 ^ S := by
    apply Nat.or_lt_two_pow _ hgd
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
    exact hx
  have hsub_lt : Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 279))) (tiles n 1) < 2 ^ S :=
    lt_of_le_of_lt (Nat.sub_le _ _) hxg1
  have hxor_lt : Nat.xor (Nat.lor x1 (tiles n (Nat.shiftLeft 1 279)))
      (Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 279))) (tiles n 1)) < 2 ^ S :=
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
lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 560) (hx : x < 2 ^ (560 * 2 ^ g))
    (hj : j < 2 ^ g) (hy : y < N) (hz : z < N)
    (hby : AtBit j (firstPerLane g M x) y) (hbz : AtBit j (firstPerLane g M x) z) : y = z := by
  induction g generalizing x j M with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp only [AtBit, Nat.mul_zero, Nat.zero_add] at hby hbz
    unfold firstPerLane tiles at hby hbz
    by_contra hne
    have hge : 1 ≤ Nat.lor x (Nat.shiftLeft 1 279) := by
      have : 1 ≤ Nat.shiftLeft 1 279 := by rw [shl_eq, one_mul]; exact Nat.one_le_two_pow
      exact le_trans this (le_lor_right x _)
    have hsub : ∀ i, Bit x i → Bit (Nat.lor x (Nat.shiftLeft 1 279)) i := fun i h => bit_or.mpr (Or.inl h)
    rcases lt_trichotomy y z with hyz | rfl | hzy
    · exact xor_sub_one_uniq hge hsub hyz hby hbz
    · exact hne rfl
    · exact xor_sub_one_uniq hge hsub hzy hbz hby
  | succ n ih =>
    have hx' := hx
    rw [firstPerLane_split hx'] at hby hbz
    set S := 560 * 2 ^ n
    have hlt1 : firstPerLane n 0 (x % 2 ^ S) < 2 ^ S := by
      have hm : firstPerLane n 0 (x % 2 ^ S) ≤ x % 2 ^ S := Nat.and_le_left
      exact lt_of_le_of_lt hm (Nat.mod_lt _ (Nat.two_pow_pos S))
    have hdiv : x / 2 ^ S < 2 ^ S := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
      exact hx
    rw [eq_testBit_add_pow hlt1] at hby hbz
    by_cases hjn : j < 2 ^ n
    · have hby' : Bit (firstPerLane n 0 (x % 2 ^ S)) (560 * j + y) := by
        rcases bit_or.mp hby with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 560 hjn; omega
      have hbz' : Bit (firstPerLane n 0 (x % 2 ^ S)) (560 * j + z) := by
        rcases bit_or.mp hbz with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 560 hjn; omega
      exact ih (Nat.mod_lt _ (Nat.two_pow_pos S)) hjn hby' hbz'
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 560 * j := Nat.mul_le_mul_left 560 (by omega)
      have hle : S ≤ 560 * j + y := by omega
      have hle2 : S ≤ 560 * j + z := by omega
      have hby' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) y := by
        rcases bit_or.mp hby with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 560 * j + y - S = 560 * (j - 2 ^ n) + y by rw [Nat.mul_sub_left_distrib]; omega] using hb
      have hbz' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) z := by
        rcases bit_or.mp hbz with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle2 (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 560 * j + z - S = 560 * (j - 2 ^ n) + z by rw [Nat.mul_sub_left_distrib]; omega] using hb
      exact ih hdiv hj2 hby' hbz'
lemma tiles_one_shl218_lt (n : Nat) :
    Nat.shiftLeft (tiles n 1) 279 < 2 ^ (560 * 2 ^ n) := by
  induction n with
  | zero =>
    rw [tiles, shl_eq, one_mul, Nat.pow_zero, Nat.mul_one]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  | succ n ih =>
    set S := 560 * 2 ^ n
    have h1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    rw [tiles, tiles_shift_eq]
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) S) = tiles n 1 + tiles n 1 * 2 ^ S from
      (eq_testBit_add_pow h1).symm]
    rw [shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 279), ← Nat.mul_assoc,
        ← shl_eq (tiles n 1) 279, pow_dbl]
    have hprod : (tiles n 1).shiftLeft 279 + (tiles n 1).shiftLeft 279 * 2 ^ S < 2 ^ S + (2 ^ S - 1) * 2 ^ S := by
      apply Nat.add_lt_add_of_lt_of_le ih
      exact Nat.mul_le_mul_right _ (Nat.le_pred_of_lt ih)
    have hpos : 1 ≤ 2 ^ S := Nat.two_pow_pos S
    calc (tiles n 1).shiftLeft 279 + (tiles n 1).shiftLeft 279 * 2 ^ S
      _ < 2 ^ S + (2 ^ S - 1) * 2 ^ S := hprod
      _ = 2 ^ S * 2 ^ S := by rw [Nat.sub_mul, Nat.one_mul]; have := Nat.le_mul_of_pos_left (2 ^ S) hpos; omega
lemma le_of_sub_bits {a b : Nat} (h : ∀ i, Bit a i → Bit b i) : a ≤ b := by
  induction b using Nat.binaryRec generalizing a with
  | zero =>
    have ha0 : a = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      have : ¬ Bit a i := fun ha => by have := h i ha; simp [Bit] at this
      simp [Bit] at this; simp [this]
    simp [ha0]
  | bit odd b' ih =>
    have hdiv : ∀ i, Bit (a / 2) i → Bit b' i := fun i ha => by
      have ha1 : Bit a (i + 1) := by simp [Bit, Nat.testBit_succ]; exact ha
      have hb1 := h (i + 1) ha1
      have hdiv_bit : Nat.bit odd b' / 2 = b' := by
        cases odd
        · simp [Nat.bit]
        · simp [Nat.bit]; omega
      simp only [Bit, Nat.testBit_succ, hdiv_bit] at hb1
      exact hb1
    have hle : a / 2 ≤ b' := ih hdiv
    have h0 : a % 2 ≤ if odd then 1 else 0 := by
      by_cases ha0 : a % 2 = 0
      · simp [ha0]
      · have hbit0 : Bit a 0 := by simp [Bit, Nat.testBit_zero]; omega
        have hb0 := h 0 hbit0
        cases odd <;> simp [Bit, Nat.bit, Nat.testBit_zero] at hb0 ⊢ <;> omega
    have hbeq : Nat.bit odd b' = 2 * b' + if odd then 1 else 0 := by
      cases odd <;> simp [Nat.bit]
    rw [hbeq]
    omega
lemma bit_shl_sub_self : ∀ (g h j x : Nat),
    (∀ i, Bit h i → Bit (tiles g 1) i) → j < 2 ^ g → x < 279 →
    (Bit (Nat.sub (Nat.shiftLeft h 279) h) (560 * j + x) ↔ Bit h (560 * j))
  | 0, h, j, x, hh, hj, hx => by
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    have hle1 : h ≤ 1 := le_of_sub_bits hh
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
    · simp [Bit]
    · have hsub : Nat.sub (Nat.shiftLeft 1 279) 1 = low 279 := rfl
      rw [hsub, bit_low]
      exact ⟨fun _ => by change Nat.testBit 1 0 = true; decide, fun _ => by simpa using hx⟩
  | n + 1, h, j, x, hh, hj, hx => by
    set S := 560 * 2 ^ n
    have ht1lt : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have hle_tiles : h ≤ tiles (n + 1) 1 := le_of_sub_bits hh
    have ht1_lt2 : tiles (n + 1) 1 < 2 ^ (560 * 2 ^ (n + 1)) := tiles_bound (n + 1) (Nat.one_lt_two_pow (by decide))
    have hhlt : h < 2 ^ (560 * 2 ^ (n + 1)) := lt_of_le_of_lt hle_tiles ht1_lt2
    let h1 := h % 2 ^ S
    let h2 := h / 2 ^ S
    have hheq : h = h1 + h2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
    have hh1_sub : ∀ i, Bit h1 i → Bit (tiles n 1) i := by
      intro i hi
      change ((h % 2 ^ S).testBit i = true) at hi
      rw [Nat.testBit_mod_two_pow] at hi
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
      have htile := hh i hi.2
      rw [tiles, tiles_shift_eq] at htile
      rcases bit_or.mp htile with hL | hR
      · exact hL
      · exact False.elim (Nat.not_lt_of_le (bit_up.mp hR).1 hi.1)
    have hh2_sub : ∀ i, Bit h2 i → Bit (tiles n 1) i := by
      intro i hi
      change ((h / 2 ^ S).testBit i = true) at hi
      rw [← Nat.shiftRight_eq_div_pow] at hi
      have hbi : Bit h (i + S) := bit_down.mp hi
      have htile := hh (i + S) hbi
      rw [tiles, tiles_shift_eq] at htile
      rcases bit_or.mp htile with hL | hR
      · exact False.elim (Nat.not_lt_of_le (by omega : S ≤ i + S) (bit_lt_bound ht1lt hL))
      · obtain ⟨_, hb⟩ := bit_up.mp hR
        simpa [S, show i + 560 * 2 ^ n - 560 * 2 ^ n = i by omega] using hb
    have h1le_sh : h1 ≤ Nat.shiftLeft h1 279 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h2le_sh : h2 ≤ Nat.shiftLeft h2 279 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h1sh_lt : Nat.shiftLeft h1 279 < 2 ^ S := by
      have h1le : h1 ≤ tiles n 1 := le_of_sub_bits hh1_sub
      have hmul : h1 * 2 ^ 279 ≤ tiles n 1 * 2 ^ 279 := Nat.mul_le_mul_right _ h1le
      rw [← shl_eq, ← shl_eq] at hmul
      exact lt_of_le_of_lt hmul (tiles_one_shl218_lt n)
    have hsub_eq : Nat.sub (Nat.shiftLeft h 279) h =
        Nat.sub (Nat.shiftLeft h1 279) h1 + Nat.sub (Nat.shiftLeft h2 279) h2 * 2 ^ S := by
      have hsh_eq : Nat.shiftLeft h 279 = Nat.shiftLeft h1 279 + Nat.shiftLeft h2 279 * 2 ^ S := by
        rw [hheq, shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 279), ← Nat.mul_assoc,
            ← shl_eq h1 279, ← shl_eq h2 279]
      rw [hsh_eq, hheq]
      exact sub_split h1le_sh h2le_sh
    have h1sub_lt : Nat.sub (Nat.shiftLeft h1 279) h1 < 2 ^ S := lt_of_le_of_lt (Nat.sub_le _ _) h1sh_lt
    rw [hsub_eq, eq_testBit_add_pow h1sub_lt]
    by_cases hjn : j < 2 ^ n
    · have hltS : 560 * j + x < S := by omega
      have h0ltS : 560 * j < S := by omega
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 279) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 279) h2) S)) (560 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h1 279) h1) (560 * j + x) := by
        rw [bit_or, bit_up]; simp [Nat.not_le_of_gt hltS]
      have rhs_iff : Bit h (560 * j) ↔ Bit h1 (560 * j) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]; simp [Nat.not_le_of_gt h0ltS]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h1 j x hh1_sub hjn hx
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 560 * j := Nat.mul_le_mul_left 560 (by omega)
      have hleS : S ≤ 560 * j + x := by omega
      have h0leS : S ≤ 560 * j := hSne
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 279) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 279) h2) S)) (560 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h2 279) h2) (560 * (j - 2 ^ n) + x) := by
        rw [bit_or, bit_up]
        have hnone : ¬ Bit (Nat.sub (Nat.shiftLeft h1 279) h1) (560 * j + x) :=
          fun hb => Nat.not_lt_of_le hleS (bit_lt_bound h1sub_lt hb)
        simp only [hnone, false_or, hleS, true_and]
        rw [show 560 * j + x - S = 560 * (j - 2 ^ n) + x by rw [Nat.mul_sub_left_distrib]; omega]
      have rhs_iff : Bit h (560 * j) ↔ Bit h2 (560 * (j - 2 ^ n)) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]
        have hnone : ¬ Bit h1 (560 * j) := fun hb => Nat.not_lt_of_le h0leS (bit_lt_bound h1lt hb)
        simp only [hnone, false_or, h0leS, true_and]
        rw [show 560 * j - S = 560 * (j - 2 ^ n) by rw [Nat.mul_sub_left_distrib]]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h2 (j - 2 ^ n) x hh2_sub hj2 hx
def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 9 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 279) has2
  Nat.lor m2 (Nat.land mu (Nat.xor M full2))
lemma pickMask_sub_M {N g : Nat} (s : Nat × Nat) {i : Nat}
    (h : Bit (pickMask g (tiles g (low N)) s) i) : Bit (tiles g (low N)) i := by
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  have hu_sub : ∀ k, Bit u k → Bit M k := fun _ hk => (bit_and.mp hk).1
  have hp_sub : ∀ k, Bit pool2 k → Bit M k := fun k hk =>
    hu_sub k (gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) hk)
  rcases bit_or.mp h with hm2 | hmu
  · exact hp_sub i (firstPerLane_sub hm2)
  · exact hu_sub i (firstPerLane_sub (bit_and.mp hmu).1)
lemma pickMask_props {N g : Nat} (hN : N ≤ 279) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (560 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 9 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 279) has2
  have hMlt : M < 2 ^ (560 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  have hu_lt : u < 2 ^ (560 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hMlt
  have hp_le : pool2 ≤ u := le_of_sub_bits (fun _ h => gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) h)
  have hp_lt : pool2 < 2 ^ (560 * 2 ^ g) := lt_of_le_of_lt hp_le hu_lt
  have hmask_le : pickMask g M s ≤ M := le_of_sub_bits (fun _ h => pickMask_sub_M s h)
  have hmask_lt : pickMask g M s < 2 ^ (560 * 2 ^ g) := lt_of_le_of_lt hmask_le hMlt
  have hmasked : Masked N g (pickMask g M s) :=
    fun j x hj hxlo hxhi h => masked_M N g hN j x hj hxlo hxhi (pickMask_sub_M s h)
  refine ⟨hmasked, hmask_lt, fun j y z hj hy hz hby hbz => ?_⟩
  have has2_sub : ∀ i, Bit has2 i → Bit (tiles g 1) i := fun _ hi => (bit_and.mp hi).2
  by_cases hhas : Bit has2 (560 * j)
  · have hf_y : Bit full2 (560 * j + y) :=
      (bit_shl_sub_self g has2 j y has2_sub hj (by omega)).mpr hhas
    have hf_z : Bit full2 (560 * j + z) :=
      (bit_shl_sub_self g has2 j z has2_sub hj (by omega)).mpr hhas
    have hmy : AtBit j M y := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hy)
    have hmz : AtBit j M z := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hz)
    have hxory : ¬ Bit (Nat.xor M full2) (560 * j + y) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (560 * j + y) = true from hmy, show full2.testBit (560 * j + y) = true from hf_y]
      decide
    have hxorz : ¬ Bit (Nat.xor M full2) (560 * j + z) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (560 * j + z) = true from hmz, show full2.testBit (560 * j + z) = true from hf_z]
      decide
    have hm2y : AtBit j m2 y := (bit_or.mp hby).elim id (fun h => False.elim (hxory (bit_and.mp h).2))
    have hm2z : AtBit j m2 z := (bit_or.mp hbz).elim id (fun h => False.elim (hxorz (bit_and.mp h).2))
    exact firstPerLane_uniq (by omega) hp_lt hj hy hz hm2y hm2z
  · have hno_m2 : ∀ w < 512, ¬ Bit m2 (560 * j + w) := by
      intro w hw hm2w
      apply hhas
      apply bit_and.mpr
      refine ⟨(diffuse_bit 9 m2 (560 * j)).mpr ⟨w, by simpa using hw, hm2w⟩, ?_⟩
      exact (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 560)).mpr (by simp [Bit] : Bit 1 0)
    have hmuy : AtBit j mu y :=
      (bit_or.mp hby).elim (fun h => False.elim (hno_m2 y (by omega) h)) (fun h => (bit_and.mp h).1)
    have hmuz : AtBit j mu z :=
      (bit_or.mp hbz).elim (fun h => False.elim (hno_m2 z (by omega) h)) (fun h => (bit_and.mp h).1)
    exact firstPerLane_uniq (by omega) hu_lt hj hy hz hmuy hmuz
def splitLanes (g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let mask := pickMask g M s
  let off := Nat.shiftLeft 560 g
  (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 off),
   Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) off))
lemma splitLanes_sound {N g : Nat} (hN : N ≤ 279) {c : Nat → Bool} {s : Nat × Nat} {j : Nat}
    (hj : j < 2 ^ g) (hs : StateOk N g j c s) (hms1 : Masked N g s.1) (hms2 : Masked N g s.2)
    (h1lt : s.1 < 2 ^ (560 * 2 ^ g)) (h2lt : s.2 < 2 ^ (560 * 2 ^ g)) :
    let sp := splitLanes g (tiles g (low N)) s
    ∃ j', (j' = j ∨ j' = j + 2 ^ g) ∧ j' < 2 ^ (g + 1) ∧ StateOk N (g + 1) j' c sp := by
  dsimp only [splitLanes]
  set M := tiles g (low N)
  set mask := pickMask g M s
  set off := 560 * 2 ^ g
  have hoff : Nat.shiftLeft 560 g = off := tiles_shift_eq g
  obtain ⟨hmask_m, hmask_lt, hmask_uniq⟩ := pickMask_props hN s
  have hs1m_lt : Nat.lor s.1 mask < 2 ^ off := Nat.or_lt_two_pow h1lt hmask_lt
  have hs2m_lt : Nat.lor s.2 mask < 2 ^ off := Nat.or_lt_two_pow h2lt hmask_lt
  have hs1'_lt : Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 560 g)) < 2 ^ (560 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 560 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le hs1m_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right h1lt (Nat.two_pow_pos _)
  have hs2'_lt : Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 560 g)) < 2 ^ (560 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 560 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le h2lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right hs2m_lt (Nat.two_pow_pos _)
  have hm_lor : ∀ a b, Masked N g a → Masked N g b → a < 2 ^ off → b < 2 ^ off →
      Masked N (g + 1) (Nat.lor a (Nat.shiftLeft b (Nat.shiftLeft 560 g))) := by
    intro a b ha hb halt _ k x hk hxlo hxhi hkx
    rw [hoff] at hkx
    rcases bit_or.mp hkx with hL | hR
    · have hklt : k < 2 ^ g := by
        by_contra hge
        have hkle : off ≤ 560 * k := Nat.mul_le_mul_left 560 (by omega)
        exact Nat.not_lt_of_le (by omega) (bit_lt_bound halt hL)
      exact ha k x hklt hxlo hxhi hL
    · obtain ⟨hle, hbb⟩ := bit_up.mp hR
      have hkge : 2 ^ g ≤ k := by
        by_contra hlt
        have : 560 * k + x < off := by omega
        omega
      have hk' : k - 2 ^ g < 2 ^ g := by rw [Nat.pow_succ] at hk; omega
      have hsub_eq : 560 * k + x - off = 560 * (k - 2 ^ g) + x := by rw [Nat.mul_sub_left_distrib]; omega
      rw [hsub_eq] at hbb
      exact hb (k - 2 ^ g) x hk' hxlo hxhi hbb
  have hms1' : Masked N (g + 1) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 560 g))) :=
    hm_lor (Nat.lor s.1 mask) s.1 (masked_or hms1 hmask_m) hms1 hs1m_lt h1lt
  have hms2' : Masked N (g + 1) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 560 g))) :=
    hm_lor s.2 (Nat.lor s.2 mask) hms2 (masked_or hms2 hmask_m) h2lt hs2m_lt
  have h_lo_1 : ∀ x < N, AtBit j (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 560 g))) x ↔
      AtBit j s.1 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 560 * j + x < off := by omega
    simp only [Nat.not_le_of_gt hlt, false_and, or_false, AtBit]
    exact bit_or
  have h_lo_2 : ∀ x < N, AtBit j (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 560 g))) x ↔
      AtBit j s.2 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 560 * j + x < off := by omega
    simp [Nat.not_le_of_gt hlt, AtBit]
  have h_hi_1 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 560 g))) x ↔
      AtBit j s.1 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 560 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit (Nat.lor s.1 mask) (560 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound hs1m_lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 560 * (j + 2 ^ g) + x - off = 560 * j + x by rw [Nat.mul_add]; omega]
    rfl
  have h_hi_2 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 560 g))) x ↔
      AtBit j s.2 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 560 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit s.2 (560 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound h2lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 560 * (j + 2 ^ g) + x - off = 560 * j + x by rw [Nat.mul_add]; omega]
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
      let p := Nat.land (Nat.shiftRight code 1) 255
      let bit := Nat.shiftLeft 1 p
      let l := collect h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      let off := Nat.mul 560 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red,
        joinBits off l.blue r.blue, r.tailCode⟩
lemma collect_cover {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} :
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
      let p := Nat.land (Nat.shiftRight code 1) 255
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
      let l := collect h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      cases hcp : c p with
      | true =>
        have fr' : Fact N c true 0 (Nat.lor s.1 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fr x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2) fr' fb with
          ⟨hlpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_left hlpos _, j, lt_of_lt_of_le hj (Nat.le_add_right _ _), ?_, ?_⟩
        · intro x hx hrx
          have hlt : 560 * j + x < 560 * l.size := by dsimp only [l] at *; omega
          exact hfrj x hx ((join_lo hlt).mp hrx)
        · intro x hx hbx
          have hlt : 560 * j + x < 560 * l.size := by dsimp only [l] at *; omega
          exact hfbj x hx ((join_lo hlt).mp hbx)
      | false =>
        have fb' : Fact N c false 0 (Nat.lor s.2 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fb x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h l.tailCode (s.1, Nat.lor s.2 bit) fr fb' with
          ⟨hrpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_right _ hrpos, l.size + j, Nat.add_lt_add_left hj l.size, ?_, ?_⟩
        · intro x hx hrx
          have hle : 560 * l.size ≤ 560 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 560 * (l.size + j) + x - 560 * l.size = 560 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hrx
          rw [hsub] at this
          exact hfrj x hx this
        · intro x hx hbx
          have hle : 560 * l.size ≤ 560 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 560 * (l.size + j) + x - 560 * l.size = 560 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hbx
          rw [hsub] at this
          exact hfbj x hx this
    · dsimp only [leaf]
      exact ⟨by decide, 0, by decide, fr, fb⟩
def reject3 (e N g r0 r1 r2 r3 height code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add height 1) code s
  let M0 := tiles g (low N)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true =>
    let s0 := advance e g M0 r0 (Nat.land z.red M0, Nat.land z.blue M0)
    let M1 := tiles (Nat.add g 1) (low N)
    let s1 := advance e (Nat.add g 1) M1 r1 (splitLanes g M0 s0)
    let M2 := tiles (Nat.add g 2) (low N)
    let s2 := advance e (Nat.add g 2) M2 r2 (splitLanes (Nat.add g 1) M1 s1)
    let M3 := tiles (Nat.add g 3) (low N)
    let s3 := advance e (Nat.add g 3) M3 r3 (splitLanes (Nat.add g 2) M2 s2)
    let clashes := Nat.land (Nat.land s3.1 s3.2) M3
    let active0 := Nat.land (tiles g 1) (low (Nat.mul 560 z.size))
    let off0 := Nat.shiftLeft 560 g
    let active1 := Nat.lor active0 (Nat.shiftLeft active0 off0)
    let off1 := Nat.shiftLeft 560 (Nat.add g 1)
    let active2 := Nat.lor active1 (Nat.shiftLeft active1 off1)
    let off2 := Nat.shiftLeft 560 (Nat.add g 2)
    let active3 := Nat.lor active2 (Nat.shiftLeft active2 off2)
    Nat.beq (Nat.land (diffuse 9 clashes) active3) active3
def ClosedState (e N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal e N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
lemma active_step {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (560 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (560 * off))) (560 * j) := by
  rw [bit_or, bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 560 * (k + off) - 560 * off = 560 * k by rw [Nat.mul_add]; omega]
lemma reject3_sound {N : Nat} (hN : N ≤ 279) {g r0 r1 r2 r3 height code : Nat}
    {s : Nat × Nat} (hchk : reject3 e N g r0 r1 r2 r3 height code s = true) :
    ClosedState e N s := by
  intro c hn fr fb
  unfold reject3 at hchk
  dsimp only at hchk
  let z := collect (height + 1) code s
  have hle_b : Nat.ble z.size (Nat.shiftLeft 1 g) = true := by
    by_contra hne
    have hbf : Nat.ble z.size (Nat.shiftLeft 1 g) = false := Bool.eq_false_iff.mpr hne
    change (match Nat.ble z.size (Nat.shiftLeft 1 g) with | false => false | true => _) = true at hchk
    rw [hbf] at hchk
    exact Bool.noConfusion hchk
  change (match Nat.ble z.size (Nat.shiftLeft 1 g) with | false => false | true => _) = true at hchk
  rw [hle_b] at hchk
  dsimp only at hchk
  have hz_le : z.size ≤ 2 ^ g := by
    have h1 : z.size ≤ Nat.shiftLeft 1 g := Nat.ble_eq.mp hle_b
    simpa [Nat.shiftLeft_eq] using h1
  rcases collect_cover hN (height + 1) code s fr fb with ⟨hzpos, j0, hj0, hfr0, hfb0⟩
  have hj0' : j0 < z.size := hj0
  have hj0g : j0 < 2 ^ g := lt_of_lt_of_le hj0' hz_le
  let M0 := tiles g (low N)
  have hM0lt : M0 < 2 ^ (560 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let init0 : Nat × Nat := (Nat.land z.red M0, Nat.land z.blue M0)
  have hs0_init : StateOk N g j0 c init0 :=
    ⟨fact_and_left hfr0, fact_and_left hfb0, masked_and_M hN, masked_and_M hN,
      land_lt_of_lt hM0lt, land_lt_of_lt hM0lt⟩
  let s0 := advance e g M0 r0 init0
  have hs0 : StateOk N g j0 c s0 := advance_sound hN hj0g hn r0 init0 hs0_init
  rcases hs0 with ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩
  obtain ⟨j1, hj1_eq, hj1g, hs1_init⟩ :=
    splitLanes_sound hN hj0g ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩ hm0r hm0b hl0r hl0b
  let s1 := advance e (g + 1) (tiles (g + 1) (low N)) r1 (splitLanes g M0 s0)
  have hs1 : StateOk N (g + 1) j1 c s1 := advance_sound hN hj1g hn r1 _ hs1_init
  rcases hs1 with ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩
  obtain ⟨j2, hj2_eq, hj2g, hs2_init⟩ :=
    splitLanes_sound hN hj1g ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩ hm1r hm1b hl1r hl1b
  let s2 := advance e (g + 2) (tiles (g + 2) (low N)) r2 (splitLanes (g + 1) (tiles (g + 1) (low N)) s1)
  have hs2 : StateOk N (g + 2) j2 c s2 := advance_sound hN hj2g hn r2 _ hs2_init
  rcases hs2 with ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩
  obtain ⟨j3, hj3_eq, hj3g, hs3_init⟩ :=
    splitLanes_sound hN hj2g ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩ hm2r hm2b hl2r hl2b
  let s3 := advance e (g + 3) (tiles (g + 3) (low N)) r3 (splitLanes (g + 2) (tiles (g + 2) (low N)) s2)
  have hs3 : StateOk N (g + 3) j3 c s3 := advance_sound hN hj3g hn r3 _ hs3_init
  rcases hs3 with ⟨fr3', fb3', _, _, _, _⟩
  let clashes := Nat.land (Nat.land s3.1 s3.2) (tiles (g + 3) (low N))
  let active0 := Nat.land (tiles g 1) (low (560 * z.size))
  let active1 := Nat.lor active0 (Nat.shiftLeft active0 (Nat.shiftLeft 560 g))
  let active2 := Nat.lor active1 (Nat.shiftLeft active1 (Nat.shiftLeft 560 (g + 1)))
  let active3 := Nat.lor active2 (Nat.shiftLeft active2 (Nat.shiftLeft 560 (g + 2)))
  have ha0 : Bit active0 (560 * j0) := by
    apply bit_and.mpr
    refine ⟨(tile_bit g (Nat.one_lt_two_pow (by decide)) hj0g (by decide : 0 < 560)).mpr (by simp [Bit] : Bit 1 0), bit_low.mpr ?_⟩
    omega
  have ha1 : Bit active1 (560 * j1) := by
    dsimp only [active1]; rw [tiles_shift_eq]; exact active_step hj1_eq ha0
  have ha2 : Bit active2 (560 * j2) := by
    dsimp only [active2]; rw [tiles_shift_eq]; exact active_step hj2_eq ha1
  have ha3 : Bit active3 (560 * j3) := by
    dsimp only [active3]; rw [tiles_shift_eq]; exact active_step hj3_eq ha2
  have heq : Nat.land (diffuse 9 clashes) active3 = active3 := Nat.beq_eq.mp hchk
  have hdiff : Bit (diffuse 9 clashes) (560 * j3) := by
    have := ha3
    rw [← heq] at this
    exact (bit_and.mp this).1
  rcases (diffuse_bit 9 clashes (560 * j3)).mp hdiff with ⟨x, hx512, hcx⟩
  have hxpow : x < 560 := lt_of_lt_of_le (by simpa using hx512 : x < 512) (by decide)
  obtain ⟨hx12, hxm⟩ := bit_and.mp hcx
  obtain ⟨hxr, hxb⟩ := bit_and.mp hx12
  have hxN : x < N := bit_low.mp ((tile_bit (g + 3) (low_lt_512 hN) hj3g hxpow).mp hxm)
  have hct : c x = true := fr3' x hxN hxr
  have hcf : c x = false := fb3' x hxN hxb
  rw [hct] at hcf
  exact Bool.noConfusion hcf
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
    (hk : reject3 e 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState e 238 s :=
  reject3_sound (by decide) hk
lemma br {a b : Nat} (p : Nat)
    (h1 : ClosedState e 238 (Nat.lor a (Nat.shiftLeft 1 p), b))
    (h2 : ClosedState e 238 (a, Nat.lor b (Nat.shiftLeft 1 p))) :
    ClosedState e 238 (a, b) :=
  branch (s := (a, b)) p h1 h2

set_option maxHeartbeats 0 in
private theorem part1 : ClosedState 117 238 (0x310000000000000000000000000000, 0x2408000000000000000000000000000) :=
  (k 0 0 0x0)

set_option maxHeartbeats 0 in
private theorem p2_0 : ClosedState 117 238 (0x80000320080000000000000000000000000, 0x2418000000000000000000000000000) :=
  (br 122 (br 94 (br 96 (k 7 22 0x257515094640a934d2958d274b1595412c63da3e51a6cb742c14e51c364e4da3e99a566192b1d4bd5d564fb15151b1691a7eab840c2c931d5275551d5398e16d0b1f51d2047b325366196e99cc45294e5ba3a20cb129d3f49d1d53e16aaa6eaca4735) (br 81 (k 7 17 0x55676aba0d4f3149b29c9563529325314d49da629b9294dd314d6aa4d51126d5324cc5414694c54d6489da3e98a0c8b54d3e24e8696246a0d53284c54c53795d451d48454d214754d9bab2a8936938864faae314c942c8126c9949e628889f95a1b0f) (br 102 (k 6 16 0x4aa6a98a9d29484cf474bc7f12693cad0b06f4bd26ab91a98a16acc3cc916494a16989164caae9191aa3a5690a1e9f2924fa1aaa8b65093a4092149d55564c9534a1293114361e9b) (br 99 (k 7 22 0x6d2855747c956356b4a54f27cc924c41883255114f8a6314ed534fc8b4dd335748d4bd05509721ed62aad452104ad1cb0c754e9592664890a7e95aae41a5e712c53eaacd42850d4153fa8ae69aa6e98a5299a427f2af27062408fa508b63fab698a1a93a3aaaa6c3f936a7adcc5) (br 69 (k 7 19 0x1232046f24d2143d6b3249fca47b10c7f2354f4ceee86ac29ba564450d24d378f94137a6258d442c5063f94a4aa3a9599220c8d2c47f4fa473504fd3e40cbca14351f14d069ba3a4fd924c61e4ac2c3dace9fa4664a5e98a9e41c9c0db1447c5f41a46b3a1e4fd295451148d33bfa4e20a88a4f495342e93f314753547c98bee5e9b) (k 7 19 0xa0d448d1cd232e56d0a0b161e8fc844bce2a48c3112850d254750f6a9ab69791a98a1b2747423495446a291a4243d534353f938eaaaa3a5854149d0d47616a71274c5214de8e554934c541164991ce3ab72c453a5e2f8888b69fd2521504a74c469aa92f4fd27564388f7314361e5b9311ed2f3ee3a91a6c12a419c5311a47fa8a3a2e51a53a4658a429f)))))) (br 98 (br 99 (k 5 13 0x79534911649b24c451a52297adc7d19d2b305054ad475648996a829490a9a8ba3eac44b) (br 64 (k 7 22 0x4a519968ba971f4672329111e8549cc143d05534b14a53525c8526d2f23e5ab8a423fa2a4592d454851e592668a4a8e37abb314556d484852c61e8caac9a86d43c7d4dd16b68754ba8e3c91a4148953d1f51d6526d194e88b48a944d8b126d225594a9fa323f8a54e982b7) (br 69 (br 88 (k 6 13 0x12b20c5926c893249148c48ac6aed34a543c4d6ba5d2b6959460c50648a469b9f45594a4da1eb292241a462e90a8d) (k 7 25 0x4b5214a46943d4112e7d5fc8f1c485135492e4cd53491a347b11a668da9b4ac2ac9b82906448ba47a7464906a3244c10de7da46938f3552e4a3305194a58d41575575415b4791f46b5949d13a8948d064680b9368fc55274bd330db5d4fc7d505352a3052248f64895a4e51a47152249ba7f198797d124791a51942565564ea28d094149d1fc8f48c7722522a5)) (k 7 21 0x2628ca35491a47f26c7d554852253720d2b04dc1431575155c8ba9d4a4c923c913040ca9a2091e608eab68f26487a978d24683897246a169bc25194553a4488f488faa508d2744b1fc452952148a6a60992b7)))) (br 96 (br 100 (k 5 14 0xa32249b214954fca52c493aaa98956a38ef1d1b4c72dc3ea3a3a99a55a93354cd2d) (br 142 (k 6 18 0x14d505311c8c64598ea69865393698a5e92cfd8951d2b4d451c8faaa16a9a7e2869a3aa1ea0a5e92c9c98ac247a328f93642cb446581aaacac6abaa6ad2a08d333) (br 88 (k 7 20 0x1234dd2f4cd2b49c9fa6e55c64a6d94b7051b5d2b3eacb35525590ce518b63996e752c65bcb48f9754728296a8ea7a92939495ba748509d215415346949ca34183a3aac685a1e2154e448fa29b2f49d1f28d2d4d48948c8f4da2c8cb1cae936b1916959f685a1e2aa3295) (k 7 19 0x21e66a1b0b35d334b5472dd274952b21a96936b29124a90a21aa6a4e2d99a811752f6b97224c954dcb9a3aaa5365735544a12828fa6695a828fb1abeae295d450f48d492dc87c9d0b8692a978479284fe1eaa8e261abb4d2552b1d55927632186a08e24aacac69030d1d55d42d2f2166aa5)))) (br 102 (k 7 25 0x1d53397a52858d29d88e1c936a68baa0a623fa67514b49a91aaaa9d27224a127446aa24293a9384e93eb294e4da8f51134752569da8297c9d0f88aaa8582aea29ba4699a7ec9223471411762246aaa9fa7d2b9a8b6a4e97d05359088d2465ab94650d11a0c746d1c9f4a5214454e4b5474cd3750a56c30fea3) (br 100 (br 91 (k 6 13 0x24e9692d4aa7e85a3a26d1a911b65a468e2a0a1633aa25caba06f2d1b52942c4da352a8e932971354b48d475114aaaaa3) (k 7 14 0xa6c553f5043931c611d4a8a6ac692e535592162a48a344b8c23a8f2859748293ea08a72d1349388b49c8e88ea4c2c8d4791d43d054454d5255d4b90b48c974450f5254d4f91f29a94a3a4b8ea5d23d3612f354ae5ab123a96a764fa22a30ba8e8fa0fb2d4766a87a2a48895859460fa96a554d2947f099a5555aea5a3f94aa69728b28ea2ab)) (br 88 (br 99 (k 7 16 0x1065ca7c8f14c674b4ea3eaa2b0abab69552b4752f2546753a524a91e45895958e6435355363a215714b8b297a34912769590223b354bd29544954f92e9b92288aab1912d4fd3b2551d86aa697c9c4b91a5c8cea884ba227b4d4675452a2d942b7) (br 79 (k 7 21 0xae831ad2323c6725cb92549ac2553544a54452b4a4fa8ea1e3a8318fa18a0c7545ada56d222452e27e52916398c691a0c6723c974e9355392b1902e9daa6a0922a6a928294642a3a034a71cc75294652153f5ccb92551d9aa524bc2c3ea3a20c5f265234591e9b) (br 74 (k 7 21 0x16b4a48f5865a52aea1bae2630ea8d4643142c9b127959549bc3c99a4e8794a9ac74144974a48d54e569fa1641a3a20d368b0978e902b1a466ba1ea388f0de299f697a3a8ca227b5b9561ed1d4bc632dd369d09ba5f3f4ad3351d4953eba9487b4749b4ad194ed2796a44888a7a2e6a6b9228787d43e1685) (br 69 (br 70 (k 6 14 0x9adbd892946b4bd3721441a1a3e93f9a9431d2e49390286c3d230f65192e94a5f2b53c51a5a8e8f691) (k 7 19 0x1747d4351f49d0f2c69ac74474ab4e9469b93291912538692049d4354a9ac644b49a1493a5c8b68c88f418f63384e94a9723c5f4bd53958fa1062f8fa8f4dcb94893542d278e9278798c1b91ea0912a88d653a4eb697214c8944527474ea428aad349a91a82c4acace8ba449d5615747d475515b66a550ba5550f4758d434ea4c8aa5252f4e9724894e3e86f518be47a469b)) (k 7 15 0x9bb5c6f4acb723495c9d2913595a923a86e94a4e5bcb4b1c3e4e95a165191a479064da1eae94a974fc67425375245d27f4f15533a6884a2299d36bab6b065251949e5a911222454e328d64b5422fa1460e927da328fa5a5052f4b53b28d2b4653f41a6e3391950a9e28cfa9d))))) (br 150 (k 5 12 0x51d6eb6c144d96eaed044ad452b5543c91aa6e35473aa562e92ba8ac33545527) (br 78 (k 6 15 0x92a3f414ed3f4dd530ca994bc8aa341ee2246a832b42d2e2aa66b290652abab693243d5946a1648a2c2225d236a285a429f28291a4a95a670525e4f96e3aa0aa9a1695) (k 7 19 0x13b4d541085155659a9836b4dad29265ba4682a6b6d6354f5964a5044d51e422962a48a34458ca238e6638da4193e508ba06f36b1a93c944d42436c55334ad4728e95a4e99b1b354684d20a88a4699a4a938979a9360fd1a8b51c9f174b752d342ea0a2688a4c91613e2ba67511368b5943d1354a5b9235d))))))))) (br 130 (br 94 (br 149 (k 6 20 0x9f2c4a54c5490cc6751e8246aa64aa5eab8baa494a9ba8e58abb2d56553554a52a6a092698ab29a963392730f55d462958691a6663b14314a354d0d2347d87a8e9aaae998b66393e58a46a92851d) (br 84 (k 6 17 0x46cc4a1445355e52f28c8b42c2caee45a5e16471b58ee3da9ca34bcc538902ac926a09463d93e9b1f66258a4650a2286c3d33) (br 152 (k 7 22 0xc9968c9a8a4d1d10fa8a6aaa840c3d3585a728e96ea71066485d0a992a0cbd6b234691bd1d2dc7b29d4f4ea463fa7221e9f904b94d54129d4f4e45b54c6f48d1d458fa9b30c1ea166493a46a7ca8a82ac853a3aaa546a651c46a4c5752541565532deae64a9e9c902429369a93ea3) (br 155 (k 7 19 0xe29d1f56d29434cb5554a8db1b54d47504935294122d2d54cfa40942a3272c730cb129c3f96351e82a7a468d0de1cac249c748523a0d23ea82b2ce51d518ba61c2c125331ce3a6498e91adc545466394e91a8f35) (k 7 16 0x151a393e4fd363f96f2d116a396ea98ff33554b2c750b43c4da16aaaaea396e99ce414773b18a79c8de2368e91cd499a4664a3687939294a36556d324a54592643483594b14e8f6295469b10d5292651a46c0a5a4aada7fa889b32493295471c479274a7a725894aa330d8a32539295235b92f5061628cb15452351d2f1be6b49))))) (br 98 (br 150 (k 7 15 0x123495495953153c648f69b4dd3531c5068e97936506723f992b7122c7a465251ea396e2d87e17248935514b80e9a5515b536b130ca7a72a0864a2c811fc9da491a11a41a05492e662ab5253953535504832354755936488da5887e56e56a3) (br 88 (k 0 0 0x0) (br 164 (k 7 18 0xa5087aa4c9ae8ce5b98e309023a9749128c790489164d8f25b9dcd35290f1d4592448f5490251a826d25e4996ea391b24d0f2a551426ca6494a29a4526c8f564a5919469d53c23d2316c4b53db926cda24a2c77585415d54a5c891a4c37a3c7b19c95a8c95594812ac914e98e69) (k 7 19 0xba9faac8f2dd235b53530c97245391529aada46a725bcc56112e46a8ea993ac4a5e879a6989532b58dbd2256d51c95a8ad68daba9a99248a461f6722ca48aa4c3294b7425594d4c94e5559b826d029b92e519530f5453545539988b94d4d32548f28ca693aa9204c795a4d4f)))) (br 100 (br 91 (k 5 11 0x3d4de5ea3926bda3a7748c632c44e63a8aa92a7a46a896288a1695) (br 88 (k 6 16 0x4acb54d2745c85fd068da5c9f2ad834cd799693aae94a95698952ac9f4d6a34925b3728c8f13a9b42d1d) (k 7 24 0x2924aa7e9acb412a92a72b0af2d323d511fd3596a164b5311fd335750b544faab03d1f52a5ca7d4d0662fd5c7f22c3f14d1b5dc5ccbd2b24c98a7c83698375253f20d315647d24ea233a6e01b31575578591e9d151a4a22498d36065e958419aa6e8593ea5034a929a9232d5353169906858e2a34746d))) (br 88 (br 149 (k 6 12 0x2c6974dd4931c9f5344ea5483534894b8954fb4ca30834d48f35c95969228d09da4a9a46a6ea9474a1) (br 155 (k 5 11 0x2e6bcb491214b927495a4c2d231474e4d74765a53946b70d796aa335504a9) (k 7 23 0xd342ca34d461164c70a725ea126cb735c9128ca952935428d26d11169aa25490a85a744a93e9c9ae50995a8a12b6a6a05a9cac641972d323c9d35d0b2d28e14b5523c8d2dd472a6666ba8246d6342d6127c2f52a4655a9e8526d75544951f48d35d3f9a826cd5111a442a7c6335cb6d1cb79685246942aa24a9426ba952d51cb79ca1e0de3b0d))) (br 142 (k 0 0 0x0) (br 92 (br 78 (k 7 16 0x2e906488f64b8939588d245234ad161d44524d2ad34dcba4993669aae18a5e998e63780f918fe1ed2ab710a1fc84a4c451e485444a129eaa45a474154d2526c7d29c8b25d7b48c8d2961e292a3a829395aa45265698a4a9791a9f17145541564639bafab184596ea7d26624a93ec6aaf0b) (k 7 17 0x5d37244a126c392a48aa6e349427d594754c54908ad26c6b2af29b9423f897aa7495944d1fc30cdd354a8fa9593ea0cb50b0aa4b9a6504c324c9f0e52f1dd0b458d25096f4d04a87a628aa574d51d5d4cc954d4a54544d1269189b2b4feae34a9e153311bca54ad3542806964d727d6d5e495215354ae5a0d52b51c6919c855c5428d)) (k 6 15 0x2d1b52f4dd31244479428d25c9b255511f49aa1a3ca5e3ea624689f52a56c32744458d48d2f494a54c53a4688d48a1aa8add0f))))))) (br 134 (br 94 (br 135 (k 5 12 0x141a8952bfa9475254851531ed8b254a5a4c9d1d17351d1d5664e41ce5630ab2b) (br 145 (k 5 12 0xa89624f91aa6acaa08935484aa4c6b5bd1d3526aa0952bfcac9b) (br 195 (k 6 16 0x1332950b045418ee85aaea0a664a98e4cc835053654d54b75952d534852951b1d52751a663b98e619534709526c8b99a3651a771d039a891a5493645aa626c8d5047596a9a9f) (br 185 (k 7 20 0x16d35595334b5391d5475568e4fac68591a3e9598e8aa8f8e2a6a6645a72b685b52a84852b645a3a14b3953d415249d544e2b693e9b11a4da6a85849b06ae23a4e638a8a755742d353389d284f6135d2cec9cd5d1d2b72751ca151a0c28e4eb1aae99a7e9a8d2274aa4745128d361551a858995b87f2350b4cc9b4191695) (br 205 (k 7 15 0x11122ca1519164e8f68e9c52d595412a2a0a3404a3a3a94a35aa247672638e6b72aa8ea6caa91652c9c8d2a50b5054e5b955475369da565b27c4e899a9d674e54917e4ea0a5ab292a23b47205414691f858551ed9f2056b2951f42c9f33f394753683) (br 164 (k 0 0 0x0) (br 84 (k 0 0 0x0) (br 65 (k 7 16 0xc3564932556b4ed3f5dc8d47d4713a710a329495556a22aa5a9fa6658cd48faceaaab6638f6499469b2770b26a3db16bbb26b4a9a53b1aa895ba3a7e52a73270a527ca356551254b19a93a969514d51d4688d5dcc724cc31ed1d4cd399381fdad2760ca32051d1ed360733930e17af) (k 6 15 0xe7271c48d1515ad392354e5089d52a4c96a72a094a3a8159aaaaa32822f8ee8b13b5ae8e8e8ee9cade6a99a3e1c96ea7aa6baad696a724594650aa29b))))))))) (br 102 (k 6 21 0xa70a4c6d7f464eaa888f4fa5688a943091240acaa14b422c951b6a29a946d749cc334d0b528ce2c95653a1e8c94247d7d24d274ed254e5474d4958eb0414d3250a328ea464fa7ec7) (br 96 (br 82 (br 135 (k 4 11 0x49a925196250a72a3d451d23a9c8ff274652b) (br 107 (k 6 15 0x1352ca3b90a4529d511b57722cb71c66b4928d4113528d412544f1dd073b4645466a8e88f93a56919469308351a3a99a7f1f) (k 7 20 0x5044cd2b48d4747c68aee8faca4aced49276b1a890a10292a82a7254634ec932af2b698272351f8c85b858a39862b916a489a8590258d364e58ca0a921feca2522c85684810e4539363192ab19a858ced0b47d5d5949d4d5468346cd350526a38ee3190a34b1a9a9164a9624d94e4ed354951b29c9551c9bb2822d754726e3e21542a9c74b7))) (k 7 16 0x9346d2b1a4631a72529cd122d1f2148790aa3a3a3eac4812b641a9a91a1e2dd1f31d77a8a76cad0493c74a9928559535b20c7742d4d1c5519a935429428d4e42749b28c5129e3aa882e952850b54755d51655812dc9b58a5a40a9295)) (br 104 (k 5 12 0x284a1a6a16428b6879aea90a146d2ea52ad2d28c9d) (br 88 (br 74 (k 7 15 0x1f55233d8d79464b731c9d1141cc2d35c9dac84791654cd5814449d3e88335d4a2352b4ccd38e93463da69592e459474acd727c9b4e82d61524811b4a544547b195985a728e9a50f12e3e93e205652747d475a622d4a29ca55b91aa11934e5795552b115a63e835a92aab4c8151c979a93585a1e6b95285) (br 82 (br 83 (k 6 19 0x505511d51916d0941a8e971f4892343a902a391ab2a148f4740aeaaa822dccd1d1f527699368da3246a2d230d2ad88e47a329f43cd7) (k 7 18 0x10a51aa46d2746f10a3696e4faa24e9ae87d6c9b0a14f96e9c88b275362049b27539544a36ba8e87d2424ed34252b16d233694cc35fc9f23d2e1a58d4448f8d24ba16469b434a7d469f82c66d43d8db5986938fd0b0928f28c8d4589723c9f1334ad234652e5191e4fc445b4e84d516632753b28d6302e4f8c64b95599a7e35b4c61ae6c38df0b2350a83)) (k 7 14 0xd4d320c31d06b68daae92f1f29c05b41d8e6a4ba56329366bcb4a114e559ae2294285a142fa3e8e89f22d1e1a88a20c45094745b1944541836a6c29195424fcfa26ada0be831f4d7285472a48142a7539))) (k 6 14 0x25d2334c4c9425392a8d26c1351a4a94a75165352764ca34332249529d116ba1650adc46c532ad4a53942a4b0d0f)))))) (br 132 (br 98 (k 7 19 0x9b28d4f2dc149594ac4d58d165191a3ea6e428dab11644b34495916a0aca55ceaa7a6e38aaca51fcc726d4f4652b28c8b46851a350a20cc72dc7f48d5d4deda58a92272b11f54f2e54758d2b126a33448d4de5b35041cd5332750b54c9152aaa34c550f) (k 7 21 0x2dda15655324c713a91a8fa82a393b9baba3ea3695b04b11221b53ab0a669c8a319635552773534c9b29ca12768faba4ed95822e6b2a849fa82a3c7d3b4d5625ba942de229691a40ab2349566889da9a9991a1fe6abeaca55ae4d147d4a8e947154c4c7)) (br 136 (br 94 (k 7 16 0x1367da94672e4ad8fea6ad6b3aa299b22a7a8e9f0f4531dc7b2554f2dc4fa6c8322c22d925b96241cbdf62a299d8c6f63541525478f8b127c5b2944724e8da8ccd1fca995cd45b9369793e187275053527d2395b0f2d) (br 88 (k 0 0 0x0) (br 102 (k 7 19 0x97cd54143d335352d34c1665a97a3e97a56b1ae351254912154951c91b4d3b49e4a2ac951b431a823c8da268ea96b22c929c266ab4588e3994e368fe96a36d74ac95a9a9d88ab28ea90ac696a7e6ab90710dc6918c79a88ea9389927d2b25c6f9a89a2449f53a5ec7464810812ac9752a363c81127d4e9692721542c3) (k 7 21 0x8b43d36298fe269523e9351f4ea4f88b4c8d29088a13b3aaa28f9ec971a44bcad0f4bc4ca7d3ab928c274ea349ae4ca6a97902b71162e8d25349b2ad2f1a69f5b48f4e9462556ec930c9795d53e5e4bae6a0a46a6d456d2147d1d5275ca768c9865b8950d39da66939564d93b53e5eb2ae4a70a949d72c325eb74a62a08b6462a3a9a6b946cab2c72f594a32dd414666aa5)))) (br 135 (br 138 (k 6 16 0x2a6518f698a5253cdc54aba39a62b094653d5c952152326e49aa69193f4d2155926d4a5395629aae94639a949f29c85948f7490a527d27a6a924293690a46a147565) (br 142 (k 6 13 0x2173746d27173a9a36acce53f1369790a93a94a350ac53151cc95056d03542cb19b93626cc998a721568e97a4ebd) (br 88 (k 0 0 0x0) (br 146 (k 7 16 0x1725592e9894e9cdb4a93046492f25d474ad395292f54a526094f5129a9cc646498a3049d4aa4ea08c540a423694e4f92309f669224eabb575cc952a3391ed362caaaa74a3304911b4a92c96b48d53264de932ca9d28d812553925d563a8da5c9225493f46d2b4e5232eec08da38d44a754c64c9c9f5054a10252946c5324b91cc7b29c9f66d243148d559465293e538a39395285) (k 5 12 0x46cc49f1eca12ab2742d3717a50db493a952b13a46aaa5297251b145093f19))))) (br 125 (br 138 (k 7 17 0x9b5b8e6bba569d34c854d48b31c9f294a4ac69893eab96e13a4d956c9595594b4a14a9374d51f4ed572dd4ab930c61b4455572639025b9224e94298aa4189366198e0c47f25d4f12ec326d4a25a9da44a54d56e1755624552c5) (br 142 (k 7 19 0x2629d5b936aaa5e4ee6abd334d34a8da94ac24da82639566193eb69625b9a29a84aa6a97a344a98eb75349b5ecb4a502f68231d6d654bd479a9224e9423f98224d2d1ec7f495294bcb14c5415ccc9699371b12a53a9a9b94254d4147d5925f3730d3551c58add1b5298f39) (br 94 (k 7 17 0x554555324aa8e3c8aa9168348c9551d4e95a4695535615254756d2b5549b14e4d8f695a5eaaa2d3e0ada5f31aa9d5511f4c551d2b5496e27d4a58cd45384a89d4a6db474d47553c8b4ac9a92a34a7d1a2aa3d9269aa5e45a0d5328445a5e3e8f6b6a6a4992a9f48d361ec7920549505574bcb112691a6cc36289d1d4691bca1585351acc726d6f2d) (br 102 (k 7 21 0x14d23491275470754ae6a48a9a9da6421ae4955c4772054730c8f9a93a30d3234a32a88954d54f1d4854c51a48aac4992a96825cd5231b571254ea90a324b522a4a72a7284535223aacaa5126428ba9c842a6d474fd3b9aa9a268d2368632053b1dc91274951a556449823054ac9) (br 152 (k 0 0 0x0) (br 80 (k 0 0 0x0) (br 150 (k 7 14 0x6a44692e485304c326a2153b495499c9724684aa929297297a3aaaab4ac1c906918de8b5587e5b8b6618032354153455224c31d56d4b8608f683554954d826a329720c455349b22d22b11dd471bc8948d4f2de825c8d248a5642aaa9d) (k 7 18 0x52b271f56c9346d554ad37464b919321544b74ed4d14b57524214934d9864b8893247f5253b1a54d3048d21447c6924d23648f6b291aa3a9242a75564889daaeb2a753525cc75b891549354a4c92452b5253755edab4a3269a6a4d93e9488f2ae3e539165a50aa4cfcaba76649826993ea9a32b2a93392dd4b25)))))))) (br 138 (k 6 16 0x48b157154c9f2dcc92555d2853ac493eb89565098654acaa6cecb8a9abaaa2b4b23351929d9464694e42942949869acdc7d4752f02dc8f9db24a7475612a53b31) (br 142 (k 7 18 0x30d3b2dc9da6a5bacebd535534e4b13055356491538fe41916ad9860bd9ad957163d59504c98dae61865b962bd564853267228677370b14ed4a9a82956298aa66096e9aced379fc6415dbfb05795b49f04adfd3a35a6ab12f67e9b92eb3c7d27) (k 7 22 0x18a4da4260c654158cb90b73107d27e3ab1aa526c0ba32a0ac490ae5498f88d9d96e465312e4956084d5254656531555214289754a6e29cc526c8d5d47f27c8928c8198a766092a52a4e8555d3903955d3b5594652a3260a6f1f66898b249547c9f4e4938a6a0b7e53b169f93f8fa72aba928316720d4d2dcc95cdbf98cdd7b35))))))))))

set_option maxHeartbeats 0 in
private theorem p2_1 : ClosedState 117 238 (0x320080000000000000000000000000, 0x80002418000000000000000000000000000) :=
  (br 130 (br 135 (br 134 (k 7 17 0x50cb12844d9795e8ff395ad8955d6d2a4469524daa2a28de3d562a68ce5596241ac246a9aa755c7f25cab24cd7b5b2abcc8c05d529c9262b6a950c83a0946ab9ae91cac559432bccb4ad0a539263e936ad92a918b325) (br 149 (br 132 (k 6 18 0xdc206bace90f4154c7b2c53a3e91b1b21d9369d7f57d5b4fd574dd539ea4698a4aa2aa43ba7a2eafaafb2e5f865d052555d534c4b15491a91b14d7) (br 146 (k 6 15 0x454e90a3691a3ea97774dd232baaf56ca366d8f52652a9837946a9926af4597e294a3164932055291b1445ac6a6a8297d0cd7) (k 7 21 0x19ae4bd2c5571725897aacaa6ab91b434dc189463fa7e8aa867aa7a489924b93aa6d9d3f56cb162d6f58c892357b32d4328d8357c9354d16c509746ca332c8d166ee58902449114f5793e926a90962c91a58902a294a448c4ab658c4537694fa4985ea75392240ba94bf2c415a8c65a5c5254a49aa58a5fd6717ebe566866bd0523))) (br 94 (br 174 (k 7 15 0x51d0b6594645972629523e845bb94958d0495137bba7a57eb2a3a93394449fa86a28b3abc9f19d5b4fd433e992a489ea86a99dcb156c52cdc9f19c9345cbc2368e9bab2093c4892519633727d734f49557aaa0fb371933d29464d255927d555151729045946a9d0d0b3247d2c66e97926296aa9493f1d) (br 160 (k 6 23 0x4dd5b52d6355d775554759c58aa52f22c471ed5b1cca357ccb5949f2c652a3a869eab22be625493ab3a2203d4597252a7f6b4f54797d2456d554f53951e52ac9024e972a295353) (k 7 17 0x80d45015a4b14e56f1ce922f9272f48d29234a346c80b0258aa658e529f93aaca373713d50d652755752d472164f90258aa46791a6e22c9f48d4794943294af94a45ca5510711e686588cf2327c9d2a6a605745a148d1647b2c49b1bcaf0a28f6852c56515c8d26d674593b6b51c5b2a67ea7))) (br 55 (k 0 0 0x0) (br 84 (k 7 16 0x50d37565314be7aa2afc9526c09f5f91a5cc9523564ee9b8bf539635728246d4a40a7aa5a8677033214eea0ae7475ae4a496622a3254c4b15153d9b94eacabc5666ea113d2765e9890a8aa46275415653faeae29eadaa8cdd4d51531446125747721c85bb92e2c936a5a129d13a849b5511233d2564a27d2500bae4973a9024f8f69d2166d2c49524d4f49) (k 5 9 0x21323515414bd311eb250ce3da8eb12149290ac9)))))) (br 133 (br 134 (k 6 20 0x27f49574671dc7d505595cd352349d61c80a6ab7a9a2a4c3a9c954d5163c8fe548af011dcc39fab2caa8b2320cb72d257a72a0b12a1afac7ab2aec7487) (br 84 (k 7 19 0x15d13f555412249725551296022b6a4a133d48cdd6327c4fcd4a746d435ad4f3148f2c537524b79faa2c6829d7a4a9563fade4b96f4f5651b9a8a184c8d454c40ae7e93b7158d31255555dd435769315) (br 94 (br 142 (k 5 10 0x30e469ca633f5747b28c25516c95042595e43a8a9ca463f946b7) (k 7 24 0x11b20229ea4c05431dd02aa94aa29394193e28a8dcfe6aa73256f27e519923b9075721cbbd75615d4faaaa92c0b2a5c92930d4a2e93f9aaa227f6b28c816047b55d415b5062c894a8d92a2cdcb7020a86a72dca380aa2b190ea29924fcc4458eea0986528874f9929a96f2f275671064fc2933f9eade9b90e9789b989869ac054532498ce5165baaf23)) (k 7 24 0x5b5923ad3c874bd552e51528d1b3147711b57ace7ad74b70eaa702c6af233f4a52347f15ca3454b92bcbfa798614f234bd1b55c7b2246520d0aa68477aa827e93a97aba50ac4c3475312aeae8ee5fa3ac92be7e4392e9f)))) (br 141 (br 134 (k 7 21 0x65393f2d5dd554ccabcad390a76995e4ea573f475352829aa729fa56d721c21cc629469475494d5414b996518a553a7e5f93f4726739474a51e49f5dd552fc4da74af53946c7a564aeae9a8feb190e28cc693a58aaa9f94b4118d352bc31a934f13b6b4ccbfa3af450656acad69ea461872356d5d5055f4cd555652b9fa6a43935594a55b5255255124a9f5055b5668ea9) (br 94 (br 149 (k 7 19 0x15f266cb1f4a52e5012be82a78591f4af404c99c96196a92588566ee46a2c7d4cd3f30caf2c58a164b14f5521f4952c4af4bd9763d753252d5253d9acdd4319c968cb3152fa09425f93e5490a2b74166d2fa7a67471863397e51a9e9993b57) (br 154 (k 4 8 0x91a924aa7d334e56b32537) (br 159 (k 6 15 0x5cd2338aee5291d4ead657986548b6a763c19e52aa93a99a475729e54a469eb021a53948d598e8b33714e57a66b5d1cc9) (k 7 18 0x51a9cafb1e4f8ee648b65f93a99d1c7f2a462cbc31a58d7ca3012a0926a950e024e94a1849d2847d4055568d611656531eb18e845a74a51f59337061a83813255d295334384fa9c7fa7a73392e4af214c3284b129d43564a5555413f4a95b66e29cb0972cad04b1282a93152f4ce8f49)))) (br 84 (br 149 (k 7 16 0xa0ac4bf27d572bc7d4955fa4ab6b8ab299b06a3aee468fa13aa4af73760cadd1c8d23d3f406829295729436d548f5666b5d1492458a9f8a3d252f4e92a3ea0292df44d5579b9a6bda7ec185ef023caaa9f94c9fa3a873d) (k 7 17 0x17760d2f27d7d26f2325f4713d48d511ecc327cc52757d556ca214af5de8f2526e99a5f4125e7e96222a129fa82adcf5333f497254a52c52fa398610b374fd232c73d09fd948a52d1c4295e4aac52f4888548d11564c356c7f25ca55055f10e45cbd3e4f6034912f51c7d9e9fac791a28e9fafd5f48d7325d3f35)) (br 79 (k 6 13 0x2924eaaa9ca8277284af4ac9751e7a30abe4aaaaa494a3a94f3514f4fca7699164d93f7e942b117e58b0e4d9a6c9) (k 7 18 0x3266e9fa5eaaa735d52533173251ae9b94aa4a22a71a6468d2658d75791e5191ab93249d474b11ec931fd394fc8f0b94b93a58a5e258f647d3ca33e9772349d4b5491ed1d9289697244a4abba526291a9a94a8ea7265a5e6629261d7d772852f1dcbf4fca0a7e508fe5f8e2a4992275254fcc9565394f457eba99a7b4915dafa7b2d629494b66b370c1cd572cdb5d172b))))) (br 149 (br 98 (k 7 22 0x2bca9294a3137579461a54a3daae4797e61957548a963d3c2eaaea58a9659a65fcbcb4a9eaaa6ec6d2d3921c971a55ea48a3a4ca323c7b25c874e937458cb25d4728c872bc93548af4e48b4cc8d4fc7b25d8e282af30cbf4de5b25152ab8d2638a357d352949aa7aa4b1ec0aa55731e6e556b22a47b4b469a3a7ea0c24f52c42969e53d3f4b5164a58e988c34253f2c53d54c8cbd) (br 84 (br 159 (k 5 10 0x15f2fd5eab9a663a8f25284bd4dd092ae47a8645a6f23) (br 132 (k 6 17 0x28b474c491a3a6e48986c0a9251a82588da47d74591d4a3a62a0a4a9d24a1668e4fa8a47cf4c73023fa6291ab2508f65191e58a828d) (k 7 17 0x4f4c3534b1a8e69986a0a7b3322c4a9374ea7a32d1a428abd36ae80a6e6591f5d2e2aeb3b455e53d4c4fa2fe6663843a7aaca155d14a8d61c542af454f4fa45986acc344597a6382f4f2a1dd48b61a1a9ea8f231a625e44abc9524c3ea3c7f5249d50d3d28e969b91725))) (br 105 (k 6 17 0x99906469465f90a458aba5cc74fc8321e1a94a5e55e46a4a1288ac69ea3a12a0a224b962918ea2c53a2b8ee9f94a59d7731d414bd3f1dd165fae48f) (br 161 (k 7 17 0x58aef4f58ccb1f47f235252951d1c446a4a9fa8e8eabc4542752d2352e5557e25e474f5253f5c933474972bd4921d628b266a7a7e4e8beab90e2397e65c34a312f4fd7e4a8f252d9c6f15d1643abea3aaea58afa969511cc357946bd) (br 154 (k 7 15 0x25e9312e498ba8d5044a8794b4f546aaa9f088a2d0d1b52e212854f8b0cb539515334348d4dd2ab10fa4bd454cd164797e57a1aa50da52a7a25496a971158b24a329e9f5755b32ca34b48b2962280a7a948c74a64699a6ebd) (k 7 16 0x4b57a57cdc9730c9f2952f52d3f4344e53f48cc35065e3da1299b1c64b5ca323ca39023e9864592252a5eab94f91a124b5572158f12da793a6bc8d474fd094cca55c5415c94651c9f53cc74fd2f55d232e57a8d)))))) (br 134 (k 7 20 0x31c972a48b49445af263d792849b5892eb7ad2ab94a54a9b012dc27cc755cc646b02509362d96eb12a54d295594960261cfd3304f9cf0e55863cb56f514a5a79061636d57c852a66654e4b470a1e1cb15ce7e99b12b8ac292c745394a4e9024f96e3ea7ed7) (br 94 (br 84 (k 5 8 0x545754fc9d22d354c4a893752d519ea62bcc0533) (br 78 (k 5 9 0xb720d1121d372953f45b24b12d298ac31d14e41a7c93) (k 7 15 0xc3a66a765d7930c9364ccb4c48727c9993e41a729aa7e4e52d21cb119c9f474fd50d31b3cbc27d3f27e4d8e2a8a9d2f80a8a6498a7ea674f1628e9264fe02a7a6a64cdc46b0c7126efd5c5472351d5398a3f93945a7249ada7f5c54551d1d235422d6a7a5f0121d332351d4d9924f5474e49fa9e43d5c3891a5c92a41a6a9f9fb2f4f89b24d6ec7))) (br 84 (k 7 20 0x9e91e9b96e5292a4498a58ab33f4550922c9344434e7a45aeaa69428a98a5292b4924a8aa96bf8413f5794f57f2769e172a4a7a7723cc72867e9f4c46356d1e55f99a96a89fa9ea8a2ac9f2c53d29d459f996a1d1c55d6d9aa92092d955f4bd439e8e2baa14b6cd551295499f92b01) (br 99 (k 7 21 0x451a5374d4c32845d0ba849269b27c27c93538ba329364abf54d2dc2aea7a9e8e9793d4f9429692a8aa6a8d2557951e5a979066190e8ea9a9c94f4bc875ed6b2732d4d67aa8a6e14796b76c5a7a97a72438b6d34dd4d23e92185425ba2284ac442822e928893e47a548358a629b92692a3a24d6ea6b242447d53d369b834adb4958926c5) (k 7 20 0x5469e9fa72b5d9c17a5ccb21ca792e80ac4b729c9fcdc8d24aa8b5cfd04a8dac95469e52a12438ee6b94e1a67a92eb7a7aa89367ed3cd7588d359d470fc67274831fef67e93a3aabe9ea8aa48fe1fa6ab9284a50d3538d68490650ac48b4bcaba92c39faf29f))))))))) (br 133 (br 134 (br 147 (br 104 (k 4 9 0x1395290291af4c147d59454a9) (k 7 15 0x97334bf564b7444a94548108bc3ab2a4aae565112a71d55d01a291b5854d5648f524f59f9025c54d4751b9ca9d35302b993228e6abd2851b55d594fe027aa9a8f8be92a5baf4a54fc524b7beaab3526a5292eaad355955e7288d3c9da928891660b1e91a3a8f46d3511f3b4454a5249726459444cd2354e265392047523473214a529c7f20d7a14e4491b1b5cc975351154a2ac3)) (br 143 (k 7 20 0x5756b55c23a9eb59575ad699aa42a492e9e82946eae4390640aba8dac4a14f49722cbf14349b8815a645ed056bbf87168a7cc150c458b594abca2d6d334831f52e4fa7eab8ee5e93568a83390bbd148daea46a0ace4ea6a9e9a25d4775ec7b2f54348e7f1d) (br 67 (k 0 0 0x0) (br 159 (br 91 (k 5 12 0xbd2a49956646a2c051957414e1d4eacaf2588d6ae95e4c9571d23339) (br 171 (k 5 16 0x698c635936418a0c057a4d58268c8cab5153d46455d555d04a368ea66ce563) (k 7 19 0x1bd5d205594e4a51573523d1b2a5015249c9627aa8b5969cc12f53963d35505895763a4d632a48469bc819082f561a6a83010eb49565353d4c3514c4ab2afa8aa1aa71d91a9c6197ed19629d8bd1435e9524a8bd67d75256923bc8d815653b80a8a486329a941b1aaa112675e4b13d54527495304d129abd504a54d43d47f2f586c4d0d3b8eabb67))) (k 6 17 0x25d595053b5554ec795e80a86b692aa4a765b8bda29419c9a32155d35053a956f1fd492ad113068213e3eaf4b1304b73f5519e9572156d9a9ea8aa8b23))))) (br 104 (br 138 (k 7 20 0x117374652f49d352a4533f426f29408d2428ae976ae518faa194f292151b26f2f5289f9aa627ea7a0a1a96ba9aae3374f49f8eabd6726e16c915791693936a52ac695f4a39490a9895290ae29ea6ac5097a74911b4ee9394634a3a9b90ac9) (br 126 (k 6 16 0x4f531132af5249d255394dd1f49cc55ad352557790a869baae8fa4e40a46b88675c4954d672bd3044de6a9dafaac9220fa4acdcbd5793e479566193f93857d75314e52752c752f63f1d) (br 142 (k 7 21 0x286752354d5bd1b575414c53b4dca3156be90e4fabc9923ec949c03a398d64dcfd5d59e864e946aaa829aa763b916318e2a9a45355546925636af1d4c12748714d3b1cc830d2a39ba4e26ea314c8f1dc9f2ae3e64a945051b4849b1ac474e5464f8fa2bca721c9b47c9f20ca349d4a98a7a234af2949b28c870ea9eaa72727d392c71f9a93550d315851f26b3749c9fc6e46bd) (k 7 18 0x489f45d579572927642a6e48a352148cabb247549c2a95e4e91a519929381d4bd1b2cb234e4c947d2798aae324468fea79466493f6d556529baf4a12a509156c6a3f575b672aaa9293a6e3c94664a7a4690a2155259c835cd3b55c874bc649169fa5e60a732746c4fc8d1f11b64ae257a46978fa60cdd7b35)))) (br 144 (br 142 (k 6 17 0x48d4b32448cc9575395ed0d311bcaf5dd4d264955157954e46bb8de5fa6a5796ea09933f4ec4d5415e8ba4792e8899327) (br 138 (k 6 13 0x5bae48349d5543d655240ea9d5c987114d531037d3c994e8ee20e5e46a4ec94a4949929396e5ca629a952c5) (br 98 (k 7 15 0x14323d4d554578e25ca8aaa8eab749ca30dac923475534bf4b9525e887dad3548d0e9f8c93b9354a49793a2c172c949d398fab6aa89ea74a9514b948d7aa496e57d0422d2ea090eb3aaa5c9529397ac3) (br 126 (k 7 17 0x9aaf453a6b654f5295345ed253b5045482dae66a9ca92a0a5266850e6ac3a4640a9caa92aa5add395ed3d6b4c581246aaad93aa796e4aa869da9294a832f09a98694c0539525415e9229dc9c2657abba72939224b95e55952379731f) (br 102 (br 97 (k 5 12 0x156974ec22a6a88cbc1dd564493e9ccfd234d49150d552ac775067e37a22a714f27) (k 7 17 0x1172725d55097418be80a7c595022a8e23b932a14c68a9cb2a9aaee252a1d156b8fa7ebc91fa0a029e8951c69e555352550193af4a7a828dad64f850d4d4592a9aa734f1dd0f49d795052eb92ba1c5796054557555b38b92450156d535350f2749b5552eab4f54521c712859548d4f5eabaaa94f4f51950d399a8ee938de514bd50d0f4d5278892aa7)) (k 7 20 0x14347d4f20d5b4fc91c9d452156b14342a96aeaaaa2861d0a81293235854b515559f96e5d49f1e5295045b2dd114e5552bd4b5169e4055593a9c45a22b593e4390657b0c262a2a86a732539b5a821c4bf50daf45946a28b69ca9c9526c7b1fcb72be9e438714c54f2dd41978aaa734f5064e20d2753e3f35)))))) (br 84 (br 138 (k 4 11 0x24ea79fab193e9ea6a98d247d23499) (br 98 (k 5 11 0xfe628b42497295192249514598aa68ca4f0f20491) (k 7 26 0x814c49b58d554be033f57527524b747d4528aa7aaa3a94e5bc448da22328fe4da963b94a6194b05e4090acbb325c91653986469829fc9c7758e02a2aba48d3e8fcd6d661b0eb9ab2bba9ec09329daae4b96217b318092a5c8fa528a2af4975e4b12653d55c894ec9510a4d4b730c8d2e4a0a9d7a4bc064e30ebf2bc974fac64882e4c146d7a3ba62c0c04914f6464d63efd46509))) (br 94 (br 97 (k 7 20 0x3ba468511c7546d1d40448d2746d1d1c487458fa57a653d106a52c63a91a72afa9e3aa029e89b972a7cd51a40a2293982a486090a5349d1143a9c4fd0688a362c55d4463a43a024e6923aa8424652cfd5f5390e80887458fea48a4cbc2b0fd014c51d579729f) (br 83 (br 147 (k 6 11 0x2cd054f4e53d555711e98222e9ea2a72adcd5870b79ca0252a464ea1e8ed4c4d6365b93aa2a3a20433294b7bd9073f) (br 142 (k 5 15 0xe62da82aecfd0f52c9b20ca9a36b0c8d311ec26d3ab728cae9373d55d9fa7ab2aee9ccd511) (k 7 21 0x459826694a2d96f3f55d5d284955547314a4aaa69aabaaace4f5514278ee45b0eaaa723d8bfa955d4d4f51dd399fa8a831352954955d5f1ec959fa7c52a7a4ac3c9493db99fa7aa6a9ba724fa9e0ce7ea869a8eaa7a2c774093a4e50f98c8c5950f4e56d9bb2e24625a145b262fd5067e2fd3752aaaae92a2827567d8b50d7755d7348d634e66b1b282a1aaaaea6b11))) (br 76 (br 154 (k 6 19 0x15cbf1dd1b21d1d4045d1cc4b3d5625c8e2648ee2b92a41a2cb399c790a2cdd2758d4f4049b21d16a5a8cb7136808baa78b63ca5e88972af23e5fab6a7a46a5a0298a369f) (k 7 18 0xa2b250f3f4af246aeaa6aaab69f0baa8a9aa1a9657a369f902a9a4e24f2946d511349d64a47312dc49cb15551651aba4ac0537518fab0a523b8e64d8aea8d4a98a8293af654d3e4fe46578792754148c735bc741634553c955e65e5ba3aa6aa28da5311)) (br 62 (k 7 22 0x23e9acdcc920c5fd5b404af1dc7b4da626697e24f354a51f445465c8abcd53f4fd042a6a355e4e4d8a398ac664a5e8fa3691a22b3801aae671ed3954d1b4fd3c018634fcbd3b29529535314d57727a9892b0f46c98d0d5327698c750e64a729f8af3b89fa7a022349b4045b1dca5334a123ec123ea346eae26aa35151d2529aa952f2fca13266f5d) (br 69 (k 7 20 0x7115d35474af1ecbf5ed535cd1148d3aa29423ca0252aa64283f4854eafcb1285531cd233392a51d9d1b57d6b141a492a57c4442cc4fd4065e2d70f50e3e8da728e8b691a6aa9a1c3f57e91d3c146c943e527ea8a4ea363d4772e54d5166211b6490643adea7a8caf4066a087518aa3697e4e94b5d1cca18ea473703121d395191a4da5e4be463995f28d7346c4b1ec4eafca10a14d57e672543fc8e9f27) (k 6 16 0x26a62aae88ad68fa72948f28315e15e9cbd4cd408f538a023a98a9b555452fc418ee5f8f29f2e43d61eaa96ea793e918a4bd622444834de3a649729d)))))) (br 79 (k 7 21 0x5751530d194259a5caba52a02a49465796284a2a8cd5d6f18687172971dd1b055d5d51ae97245a7616238a47672e4af162578791d57252d5e9e19d5746e82a4c7cb3c7415a2245a9c1c8a156d01505353d54f48d1f6692a25549285623d57252ad65051b2453d30c850b966aad092746734caf24655ac6ae104731dd5f20c2ca6a41afca5254c092326c91254477aac49d19ab95254f3f) (k 7 21 0xaf1019ba7e8b2dc6490ead8b15598a8b1cc7f21cc15cd5552ece51897956669473952d55456ae3f4c52bd5768d5159d2e11b58a2a66a7e3bc75559b8af5b9371de035d1ea4de3a669568a8ee88a9d27097589566097251a765b94ea49ea668f53a94aa5a5e294335a74bade18eae9faac8d1eab95253715626ac4b710ac511b1564aaa2be034f))))))) (br 136 (br 134 (br 147 (k 7 23 0x256b38fa63936bd2c48b48d7a5ba9aa8a5aa492e6b9623da36c7902bca8e63a9d35089584d356e8ab693aa1af2b48c7a682ad449d61ccb2fe8e2fc8f31ca8ac65619daf330d1a923fa8aa1ada4daf4f644ab60954cd2e2f936aa98cc729c7d28c8b09ab0a63ad98e5fcad634f18f2529e928ae99852ac4d32fd2531d59959aea908f66a5a8d902116bd20542929623f8cd51d432f51d46d4a44952c3) (br 143 (k 7 14 0x1565195d2b254cb2754708f52a429f1ec3db1ea29991663a3aa296d51d2ba1d1543257355ac4cb5d3d31e32b184a9f49922d5220caf22ccb4749d4d826d163791230a5c5f19cc769ac428ea523c9d2851d28cd34ad7ecd28e91a6650656528a8d3d414ce6a58a4212b2b5168632d3354933505360c665937335d59751e3abd) (br 141 (k 7 13 0x27a9da7c1d52e5fa5abaaab2b19c7f09b05a9528d1929d622a57e66a7ad7474afcd52350d33505875e9126b8a7a5c9f5e5625fd052b30c9f56c3d54453a665890a3ea756d0eaa517ea4b5c58a555347) (k 7 20 0x17f5e92a3a8c65b93a4492eb29562dcc72f4851f4a758952528c6952b0d453d335214b53f4720c19d624f8f2968fe4299ad714331d6d294b15b98692c748b34c31d522c57a6694a2757e518a9335aeb3838d0d2d25b3553d2556c2c6a24f9465ea666197eadaa68e545354cc932fc8357579496ae8c9a72b)))) (br 94 (br 149 (br 84 (k 5 11 0x15530d5d525333ed2755cfa499f64394aa495e6389e97e3db0c5b4cc8b3ed7335) (br 147 (k 6 12 0x14351c8152c715445197e2398e58d3ca54d5771062a9b532d1b474fe96a8e639634114a8eccc46d435290a5ca5a2c962c3) (br 63 (k 5 11 0xb098e61932a5a47514851b29a9a891a7ca16394652a374f2a2a5aee8dc3d33) (k 7 18 0xb3a82a5d1d6f12ac743d4f32c8baeafaadaae51a9af506d97a926593a51ab6aba673d2645dcc3214bf55457295161bd4d5552d4753b4f4c311d5e4f58e51d0c4193e5ca9e147a8a52aba5a58a0c990de8ea5a5890631a54ab9874f578bf5ed5f67ca55bd1b4cd4f4b5162e4751353d4a5914b53311694ac5491329f11d8e1948755d4735)))) (br 154 (br 147 (k 4 11 0x42a8ecb95349474a756d55282aad3ca3b0d2d) (k 7 22 0x178c6c72dc9b2a48b2bd57067546ce3ba66a5a9e2a6ae6dd674b68e5bcbc57d5758eeea39526395e4eca953d575acc71d642309323e90aa2aba3395e52bed3d22d3e18ea4996cfa8e90dad439784d8aa33917632fd6225f5128d4750e8229e65b24a9998a1ac2b9a8ebaac665d15414f63b1f29cab84fd5d6397a3a27ccd2555f474b132c3390ea32be8e1529f2bca31bd4353c6c7f)) (br 164 (k 7 15 0xa558d2158d4a518ce919425391f4f98687d154714552d576454f2de5e9088b918545f650d172f28f2328ca78787b554c263916c194f415c4c94cd4f93bd4a946c7d91653a4699a36ad891c3d1b55d3354a5e2523fa4745276be7a97158d0f3d51ba8885a396f3d) (br 174 (k 7 16 0x2b6a7a3aa3864a8f67a1aae554952bd4f5bcbcc729e50906a396e53ccca911d51ca9266aa52c6c4d8af3349b5bd4558ecf4356e5eaba9a54967a1abeaa9f6adcbd7546d4729d4b55e7a2ab3d94c3c116a5cf55725f411933353d3b7a92f28ccb55e8aa3a3a23a639928b274a52bca326d57a19531f) (k 7 18 0x96a3a85254835454d514f528ec48634d952269628ec7c8fc9d55286aa94f46d89a390626ca928f3d5d54548c954a61e998aabecb3d0cc720c9f2a65e2daa3d04c756c75aa94e64a52a6a8b4328b4f20cc39394553d6952d4151c9f4bca98fc84a5))))) (br 84 (br 88 (k 0 0 0x0) (br 82 (br 154 (k 6 20 0xb953497e346d265a95c5495b565424fb30c53d5138a92a6986b8a5e9f5dd2f52d631b4b94ed755a54f25d4d95a3e93ada6bc94b717e5b9d541) (k 7 17 0xa6d949d43caf3ecc327c5346d48d4f2de2a1e89aa08ea939dc974ccab50d274244521cb726c8f22caf4e9872525e0889a61ac636972a7a7607e6b16ca307d4a932af2e54f1b4c38ab4aa089749c79050d4797903254ccc693a82bf22caf4e83e9169f504af30e9b2b)) (k 6 19 0x45cbd4f15d3535cab25cfb57a66658fa5d1b4b72e47521e1dcab5550f48cb929d214faca978fa10e3c8eaaacbcb94254f25d271ee5699a74c3))) (br 99 (k 7 19 0x4d52d5751f5c52b27ca1474af2045d29c0d69f24cb7134a749cea28aba1e44d4a8a28c6a4aaaa693e53a13352eabca832754495a4f192dd620c6bab0eb193ea8ac49b1b4932dd92f50022bbd446e268ea71594269fc9149c834c92597a2d754b56349c79084632447b24d3d4d83fa644551d3e24693acb474756327d4e8c902cd) (br 144 (k 7 21 0x4bc549749d254a56ea2a8e95a365193245a54bf27d35050d2e699a56ba6a46b2a5e538ea2ca3da5d551554f0d253cf46b5b55d7aa6a265951745bd953546c754aa8e4fae52d30c811299aa7a1c88e3fa1e4e9364fa8e6988da65254b49d23e8b43c45a6aab18c9ea5aa6a8a8eacaa10074ad3569a7d7e5388dcd52726ca7a5eb2a369a8fe47ed69193693a2ca71369f5c8f5244ab494a727d86cd) (br 149 (br 74 (k 6 22 0x1771fd2e288ae2295e419323a9264f88aa7c9917475135559a989494994cd3515e4e52ae414ba894a7d578922b92e4498cbba2d3b52491aea52baa4e4cd4b25c8da9747074d749d3b8ea5ab128c71) (br 102 (k 6 12 0x11949c7129e50a5e2e9a7255047b4ed2d51cc328e5299296a7b3553d3ebf1517aa36968ea92a5e91a6a07f20d3b58d1b25cfb352653eb9) (k 7 21 0x9f29b155050f46d5da18f5a8abe9285362a8da74c3938fa9a8f2579ae30d2f53d2548d4a9687a87f46c8b52d44751eb35244d74b53eb914b41922448d64783aafa3245a862a93a939ae42519244a32650f0b920d2e659435064ea490e97a468b7aa5ab115b2756f4f55d50d295651948d2f58d1681))) (k 7 20 0x4bd471dca725d15162a0aaeb68daa49965caa21f62a92c7caea3a61a331b09b2e55b29d324094a618fea5b352d25f6325c9b5c4f51d572b28ba5ba8e4f9465395e0a8abc4d3247322c8f8fd754b464b758aaa35d4725d254ed5552d752dc4b95e8c9eaa5ac5278ea5a2651f9792e6b8e2a3a763d94b8eaad1b4a49f2a226a52a549ca32046129d9a95))))))) (br 148 (br 135 (br 94 (k 7 17 0x46c15d4e509328fa3646d3156e3a1b4cb21d5f4bd5b08168a82aad5d2334e418de58902a79ea6d3751cafab69b9374c438902688f76d539464fd57afa5e58cf50a4dd2a95a3428e6ec2a8a8fa02116aba9d419ea632754448493575554c53757a4e649215f485554692c54751a461264a8d245936af32cae916a9a56a348c37a8e9ea4693ac68ac5) (br 102 (k 4 8 0xa4cad212aebf284a7232c149d73) (br 98 (k 7 18 0x2faa9b1e8aabd4947caed14c12155528cb148c2ba449757b4e4cb47d5e5897e51a468b1bd2f4c47d5054557922a48da518ababaa4a8e91d14458f845a96ca42891d14d20baaf2acc99e8972455b4ad314dca31fc8546b44205473455e5362a4f68a5fa4eaa8db21) (k 6 21 0x4bd5e42a8a36a3e43a6ec6a829cac6af15f1f25ca746d478ea4e64a92d10fb2b0a4a956d55c52a6eb69227d26c854753157a4e36a9a46c54bf2c53d)))) (br 128 (br 154 (k 4 8 0xa7aee93946b1afaaaababd) (br 144 (k 6 14 0x5b6468da8e61932a696e5199495524815b6ca95a4e1467daba8da8f1daaaf45ea469b96d93a5e2858655a56cd61545) (k 7 25 0x504a0851916afa969db3ac996e9bdeccb4b4aab0c7d06f414bea639af53d0aeaaa5b932bd5c66e9299252a5ea2bec9f0a0cfc8f4eccb21c97afa8a69cac5299ac2a4a648fe3891a27c8b56f0ababf49b1fcbac9d4155d2f30cb12844dcf4b1d556528f5d4745ad574294a49c8d53d2a5063a5ae7a64a8f3f5e92e4fd2f4f4d355d2595c6c14f3d2547d2847f51c93a86abd25415e98652a62caa4b23))) (br 126 (br 138 (k 0 0 0x0) (br 140 (k 5 16 0x1574ed251dccb234c32bd1d5e55d55cc150e3e4996e53a4e92a4666b1cd74ccc5) (br 142 (k 7 21 0x851acc354d3b57d2f3ed47a195352d3313baeb12fb2156551d2f9b93e9889d9454fc634e53b4a97e4da9665d763ebd494a9a869ca554b29c8f61499515717d9369fa5e4f812ab126cbdb1a969dacb5d50e3e98a4a66b1c0a79ba66fb26d1b51d435e93ea6b0b21) (k 7 21 0x334892c53d4948f8c63d9164d91290a6a98a7a4991a4092a28ebf429369aa76ab8ff4932c952349914722e924ca427da474f4c57a1173f2f4a325d629f31407d5f9029192acd32caf1c5214c4934fa4e913044953ead982d7)))) (k 7 26 0x874dcc728d8b2b474bf4849f2aca7264a115f5d54d3557d4d554914f4992fcab284a5a665faa71d27cf52c6ee4f525304d14d54526ca14b49f474995558e5392e4ad77524c951d872fc1ba9429e6aaaa5e96a8ea7af49593f252871d8d96e9b8316564f936af294bf3246495e9a94ab728450d3520d510c71f89e9aa86c5579923d8c95b8c350cdca78abeccd)))) (br 142 (br 94 (br 135 (br 147 (k 6 15 0x15351cc7aa6b9a969ca464994779604934e53d5ccc13d4cba388b52a9d1f18c5b5852748755686af95348cc1a2a5e5d67a254a547e7210ea34bd1f32c63a3b444868649a46a3a7258aa741) (br 77 (k 6 14 0x14b3ed2f0d9923e92a52a3e4589d2164649aa76746c91aa618cc13445538aee49a365292f4a9068756c15337aba4aa72cda1a96cda364994a2e68de5d4b24d3d17d3120e46a7) (k 7 18 0x2b29f8c61323ca754d27caf28dea508fa4aaba6893f0f6a754c5721d7f46d5d256be97a3410e9d2c4a51f57e22c1dd167da547d2355e59d37518951f53d2c48d12a3aaaaa31cc7b2fc853eccba3a463c8de51896851ec95344990ab4552cfb575410a0d1d59345463d91691a34a55554f43))) (br 134 (br 143 (k 5 10 0x8d57c9b6594abfa7e4e91a50e4ed113691b0e9d91a4ea7f41246b9a6a52b3f33) (br 147 (k 7 21 0x2ad0d9b48c8328ccd8f6b0c6c06d1d530c4b725501aaa46cb98e3e9624d916b38712dc7d9f94a51d5328d55604a553a729ede42153f2c48d538c15149963465234b11d54224d4a638fec308b508ea46a6a3994abc8f24c80e8ca389f4a72649b234a551832e7e75195534eca350d4758523146a54eb4491986bba56b3ac26266a5fae69c8c75ce8eada860e4c75b94b33) (k 7 23 0x3066690a7f471414ccd190ab2a29064f832a349b26c7f30d4d294d1b699b59485414ad3d514c75ec29c6f1cca54e98e4a8d64da8ab71863fd0e7e9ac8d634e408f0e9db1e9195eb997e282b294f432beb2cd4bfa38ff1b))) (br 128 (br 147 (k 7 16 0x14b43246a98e23597f3f51d469b96e918cba5b12528a55ef0e45a97554b48da1a36a74ed2b1f53d4d42435522d42388e63ea6a4c91b5291a3fb0c31d626496e4693218eb16753b4d483aa99a22d4b41) (k 7 20 0x28e9aae27b3048b53ab2649262bd3248542af8af5ba9652cdc9b27c5e53120c9f52d595bd6914363c85412968e4d9172309f96a8690cac51dfa98a76388feb6850d2a22eaa5f8fa64cdc9f0fa4fced31aea7aa09439594a4dc6c4deb29d94a64a8e0a7535214b6f235d0c836151b4f49f51d41918a3d7c839596e9acfc9a9421852b4d561a5ad2af96ebc8a196ea3a969abee5a4ae7eb1a372f)) (br 126 (br 143 (k 7 17 0xbdac6b2b4acb3f49d5f50e6ab29361c8de4993e5f94a58d474dc934ed694c5335d52c750ce5895eb8a5e98a765f936a5bec9d030a553b51932b29363b89526d5e3a94b4c5615c4934ed434eb444593a52a76a582f4fd5d4da6333) (br 147 (k 7 18 0x99a74c722c7924cbda644d49521d4568a829ca46a988556c7b28ca554ef254e673730c30c9b65d8d28d1b5bef699aa7875ccc722c9512d4b4dd414cc9baca725e56f30c631accb1fd413d49b9197e2ab213d4bf4ce8e5655b54d335854b43) (br 125 (k 6 15 0x3acd49d24d5b12ab7295234c46892a53a6abd93e63a4698d1c3fa39ed5b24cb145ab2a3c6d5d3054e5794a29d3a5baa62dc934b4a52a6319263a93a909077b13a529cca2c8d2a12149a75a337) (k 7 18 0x585555955915f539633f5568e45b4699b1eb0aca256baac8af2556121499026b15966a528b1274a55667f3726c4ecbc9f13a56ca7215339b9364fa5f31179538d661987a3a5e688a5a089c8d6aca3699a8263cfca0c849354d350064ea72d19b93e2eb4731d6d5658557d53215354bcd126e6323)))) (k 5 9 0x57d0ecabba47354ad3d2569aad34727c2bc719acbc9b))))) (br 104 (br 100 (k 2 2 0x51a2b0f) (br 82 (br 97 (k 6 26 0x14325d732bd4358d4b54d1518c8b1f54725d392855e5390646a468c8ea9dae6b2cdc8da7648ae6b2a873f23c60c9d2f) (k 7 21 0x13b4eaaa9cc65474d49b59435c9b8fa8e9ac34a3c9d2f13347ceeada569bbec4da3e9b9470f1469fa5e359ae86a1ea583b8d65592a4389248934c64b8724e9414fc89495454e4e30f4ed2b13f59c96508faad92f0d5e49b94635a368fa5715a194e4191b2369f94f0d24b1f594fb07a2ac552f9a88fc3d454e5354ed0943484de53f11f87ade869f64fa9a43e5e9da7e53a7632af)) (br 78 (k 7 22 0x11e7584ae2a1a4e86a1e4d887a468f8e27524687c952d558b2a854e24d46c127e929fd2b27c3118d19184fd4f4911e4710e4c7a1d31bea6e1fa71254874349b4990d3f52b24c71494834268e16327d5f21eab0f4ad2d424fd47c71ac822df537434551955951d2b3ec7d24d32af) (k 7 19 0x46c9f51d5e61a463aa65273040ea914f5434dcab4ecfb4b50961892c7d2d1fc1532d194266a45a569eaca41a8cfb43d82638ca8d2855524255837912a331c91454971749927c9ba3e34906b8aa6978899ca32aca429faf2af06924d475663e4baadfa5080eabe1e95)))) (br 100 (k 5 12 0x4d4bf264ab2c4b7485566097e5893eb9a56fb31d1f32cf51567a982529630f) (br 138 (k 0 0 0x0) (br 102 (k 7 17 0x4946f29441a364964ea086d2652551d4357ca18fc344d5414853ea9a4efd0c64fc3cfb069295432fc477da822966a55a1e515252148fa8e87a4a5390669a329aa4e29d4758602a508fa6cab99a025d86b044588b1dc635c53922e4ec08c69eacaa129cab27e1a8c830a7d5350d3349dfa7db0c3f52d26e4649a4ec7) (br 144 (k 0 0 0x0) (br 88 (br 99 (k 7 20 0x49cc354d355053727e5a9d9ea29c955e65a9ca47372649f26eadcec8f5c5f69784aa764f91ef5ae88b1752d4e4a74ec9920d5e514fb4d54326a26b634ecfb51c2e9f6af27c9752d2ab28fb4ed2f22c4750d4b16c977ad763efd4cc10669a76a0cad3351d014d67e53850e7e8f92e8d34e464fe8a5ba723d5333046b30e4f0d26b09) (br 134 (k 7 17 0x47d2e49cd75190ea52249b2dc5f264a732c5b94a8fa764653a364b94aa2aba9c923999199590e9a9434cd3548d3f5145f8f9a6264a5654f54cd354e54547c9d93a2c25a6a52a364f53a429a6a3a7c4fd4e4e8c6aeac634e5625ca532d2346e669ca76a38a38ba4bd74a5185954ed331b4f5468975b93b5cd1b4fe6a95) (k 7 25 0xaf08b2bc87b39a64cd2ea3ad28da46ad9477d96e53aaa2876146ca76355b5cd8f5792ea996e7da7e97ab2b7d75239bbf457a3f1949d0128ea09365294eaaa7a849ae8da021464ba8e9fa9645a0265a46a0bf51b29d194253d9aa7c46a122868ca7e8b23d1f4ed4720295529ae939eb2b))) (br 99 (k 6 14 0x7d89abf53d52d1a3490a80a12af4cd3949cb748c695161a80a5e9ba12a11d41ea755c55d2bd657ea1aa7) (br 134 (br 74 (k 5 13 0x52cfd4713f47937332752349cb743c43abd2b468e269a4e5196e4ea8e9cc9487a4ea7) (br 82 (k 7 21 0x51d1f34cb70df3f43e323e8d26993651a36a1abea390e5b8719395d538539a54d46d5d4595d31a742694e3c9474fd095a5192dca13ba6b652c2b1ad2495359fa8a0719dc956757d8926d355a547584a718e4f01) (k 7 16 0x1dcb729d6950499a829c96e28e9ccccb72e88a61bd449d1b9d99691aca2aac68fa8f2551d3d99a029fad29c9268495e61a4a8514e514d426a8355a36658d72ad5f4d8774e91e438da51a4e274a326caf5b94750a3545))) (k 6 17 0x5435b1a8da66aca72a39d4892bd01595192125753523d1f1d6be9aa7e8faba8ca669521d4749c9d11cd7529677acad0f)))))))))) (br 145 (br 134 (br 94 (br 149 (k 5 12 0x544d118abe96a7e33a874720c9553d35326a187ec71a2a7a8757) (br 135 (k 7 14 0x14521c4699633cfd274094aa8a8a62d6754e8e5254d544a5516864fd438da9ca6936a89521484847340a9e86caa8b6b1b1ac9063eaf2d2aa293b2aa293e90b4421ca1a9c67408218daa2ca92646d5150eae4f8a93049359ccd20e8e51e8b41) (br 128 (k 7 18 0xa4b02aca869ead637ab2d4a7a4a8d2c0d947d9faa26069aa708d458d6318a74d9521428b234a94f8fe31d6f4f29a9914d5649f54c7d9f90e9d93254a4ea52c226ca7a7a4e43cd42a4ea468aa7ea5a4ca42a6aa23f66ab58a152b0cc3adab5aa252a6a3f88b2a47d294cd9f8cd1f68f41) (br 163 (k 7 16 0x1dd96a1a9cc753c299ccd12543354e31d424a8f5334955452754d3a671ac630ca31a826394a5491aa78e635932b71869e91a508c66893a5b8fd5b682529529329ab0d055924c8d5ccc32c4cb2551f31dfa2953b32ca12c48d25549a895793a0d875b48553dfaa8abe319265292a14ea0d5d5f18d490fd4f639a261895668a8d149d1cc63295529f) (k 5 13 0x13b349524a99a4594f3f5247f53d3d57c29e9e3fdc4c7))))) (br 88 (br 122 (k 6 14 0x18ca5505472dcc326cab1370f4ac4794232906958b24d93646a8e9396f2d50d2b4a94a87a5c43d3695942a792b4a8fa47a4e4ca744e9424a8fa539369f25629265d0e1e7ea9e93a668b) (br 74 (k 6 20 0x14ab5adb4353d3f5e44527446d64cb27e8e4da8641a0245a932d4ed2b147524d3b291733184991f431aca55996a1a1e53936ac916549a695d15190d32a50a8caa265a5645a02ac94b35) (br 78 (k 5 8 0x53c992853e4194221d17654ad6d116348c2849323ea14479ae5b936a5) (br 82 (k 6 16 0x814d91e8b2dd471d54527cd3a49123e9a4a909a4793f1f143458ea47a564fa126990e9991a8c96ea10a96b9a684912879164ed3e41a56808abc9d7325c9f21d1f5151b4cc4bb5d2b30e6a85) (k 7 14 0xc118e53a5a39a8e54a7d0112d80cd49fa4ea3b02a798665d965a3e93227f4722cd3a294f4046b25d1b30e6a99a14d72ad52698da6390621d65615474acd796a1e2ac9b25c8f8f89aa2d471b46119d965098f4723c7320cc12acd74ad710ab25ca721e1261cd50f42a3549))))) (br 91 (k 7 21 0x9506d274a752a7a46a769692644a6a1e4934b49d4ab5ca1164339424d8de4492a3ca9ea4a7a96a4e63c045049ab13574ed73584793ba34891c54929d4526a9553dae65859dae7719489585212657332c9aa2a43a9d8125549808a38929323c88653275ae3aa127752942a9) (br 99 (k 4 7 0x1a3475252d4050a6191aa492aa94acc1) (br 96 (br 154 (k 6 18 0x1a3651f44a1ca94611654095296a9d3d025511f51a9eac25448d4da92379164995623c9353a4e6199696c0452a02659872b) (br 160 (k 6 17 0x7aa8e9d1ead723ccd34ca94ac650937ea925448b46d47368f24590e7ad0d455fc7f2a61e9da9e4786f0ee8f1fd3b3d454a4c4d29dae35e56a51574191ea7a569d8711e4a94243d6ba5a658ce8d) (k 7 17 0x494ab4aca15d52751d4353d334691650af24ad86a489a196a655cab21c8b50c93524c351ca1656027a93a3f8d63c916439524a94e49c3c8f11a4d85b539528fa329da8e49b5ca1a123c92a459522a48ba6c06caa54b53d))) (k 6 12 0xaba3a7696941498fe45a94872851949d3566a56504d1ac28d514854d4a3cac24e8e45a9e4b8ae93a02a552552c3)))))) (br 132 (k 7 26 0x6883b92261a8ea4d34859f92e49a3ec6a6ea9147a690aa4982d192a729584dc854fd530127d399aab2a5504c72c52d0a0cb47d2accb26c852a50f5948d5893a6894a92a2a2a5392dd6d9ab144dd6253e6a50a7251c974549d165489354b90ab693aa3ac4ab30cd34f96ef5) (br 135 (br 88 (k 0 0 0x0) (br 94 (k 6 18 0x93a9e7a97ad64a99a8167c9f3454551c991165395268a5ea2d0ca6cad1b1435395f51d1f544a9a48fa18290a724faa28da8b3d68a57311825b46754d432eb4149d5f285519eaf24a93301) (k 7 23 0x19aa8a8a45a92558ff2508fa962293ea992642c954a4694e4caa53108b274cd4e567a6a7aaca62a0cac8a992b283bad643a2c916299a4a9425395321006d0d4b46d475cd2b4fd6f4ea94abad29ca7aa0db5814c64aa2a423162a4c93e53942ac996d1))) (br 128 (br 138 (k 6 14 0x28a4e9ba340566a63a36a9215590b95666a40a4a34a552b285354ec99214a74951b27d725b922a54b54912b4aa7ac9) (k 7 20 0x594d75c53751c8f3255f55c7d5e5892640ed05512944f99725255390c3504b1304a95957a52d2406b4ed4b34d1a4aa5b355d5720aaa91b57eb3a9ed95275b453cc74ec8724d314dd471faa94bc7fb2a4e4ca1429dfa4ca54a7a5e9cace22cc74be7e96aea4bd2d584771ac9529d3e1337520d4b4b587355e93d29ebd5f5894dd2f51d4349cfd29e6ba8e47ad65398eb69234d30d9b21)) (k 7 20 0x2e4c54f52d274d72852118aab92258afe4aa5aa394a2a49f4b64a28a7ad34b72c4a9272a991ab69865b94e54cd5654f52527e3214d4b57268942549864798f2b2aca75949590eaf98e53a7cb709b5ba8a5291a4fab25ca569a98ec98abec58a3e629565b92a529a28aa4a5ca42234cd24cf56197296a634d1a3412953547c29e324ea9ea0a5a9aac4c74f97a9b9214fca52c68e1f672fd))))) (br 135 (br 138 (k 6 13 0x13ec9284f514a4f9524087ad753d546b23029e89a3cae4a564cad655ad37274692046b58d45214c9b28da3e996d1) (br 146 (k 7 18 0x608c68ca86a3a753758d7f1ac8b4fd5350d5e5fa92499eb5d3178d3342a49f1cd65286a9d254a659327a99a316434d49c154ab595020faa93448d58d514ad4a909ea4ae8666a4f411271d4852ad7268a565f90e1223490ad1635451f54d49d4a669ea4f982c9) (k 7 22 0x14d126bea7e9588b50662a392a68992bd2c5655e926cea9aab93eacaa2af90e6ba8e545418096293a933d2643ec99565391f5455e9565253e4091a9e98acd2951915b102ac93aaacaca52356266982b5aca1f645831a969d56d363ea8e4ca4ebd0fb265415e97e44922429029f32662558276d63fa8aa192aa39325094793af4ab2349f46642f5))) (br 128 (k 6 18 0x18d3f656829ebf4952832d1f52b2a4c75348d214814e5494c57a4fd2732d639a94209b57a8e50a86bd4d4c73265a929222ad272852d66a8b2102fd52a54f6568d99296ad665acb15) (br 138 (k 6 21 0x13eb95149953d333463e938ea5f986b898f352449d26b4d2dc5ca6e3aa8640af2bfa4a48a369396e4c986a531410ea532c952649f4944fb26566ba4e5b97e55a42f5) (br 162 (k 0 0 0x0) (br 140 (k 6 15 0x87304b74842552b47cf59a96e90a7a54b1460aca4fb027aa5b251354a986cd63aaa4a97e3e9ea66a726098a13ec74dd6290a4a52bf4cb) (k 7 20 0x64af4c52249523c8b27d212849d4f4b1245874e54717a9a9232d2949b25571264811c4891f48f3153d4d42429aa7a9da7ea7cc489256aaa93a95e1a290a76a4aa4cd2e4954fc9b6b854d2469085504935c4714d55159692bd1f4cd2629aabe9eae43ea54d34f92213e9ba4f354fd4f5884fb36c3abac098a4ed253b5fd7953c914fd4afd))))))))))))

set_option maxHeartbeats 0 in
private theorem p2_2 : ClosedState 117 238 (0x400320000000000000000000000000000, 0x2418080000000000000000000000000) :=
  (br 107 (br 100 (br 91 (k 7 18 0xa3225454a51134c4764683a26979624543d4778ba4a94cb44d1b52240d0745c36c7546951853d24a4b52526c22cbd49544b148c2545d96aa28a8de9f8ba863d898a4a5fabe9f4dcb121c6f26c7b81a7a9d04ea4d3a5992a3c8ea5890f2d4544fc0c9b4462e9ea8a3d9eaad04953d0fc994049d53e473f58d131bd3e1ea952246d4d4ad57c7313a9f28cb18b8ea9b84ac95172c55f4d5454a606b5) (br 154 (br 150 (k 6 11 0x31e223e87f91a069b9eb4f28c97a2d3f06323cc74fa7e2695b254752ac8f26cf528d6253d634de5f17) (k 7 24 0x69a947b2c53f4bd2331c7318e81966b52049f90e4f92e498d24090aa9842c5d53514454fc6158a5e9191e45c631553f54d2f55d2340d1b5a97e6d26c4ed113d5374ae2e4b8399289f24d5f4dcb1948fe808abae3255a5735ad439f9a63f92e49a8b6d4dd39545174bcf59197e2d4b98d9f4237575753b28d6a409eb3d)) (br 105 (br 89 (k 6 17 0x1fc37932b3a231b2948da7aa8a5aafa1cad22cab15322c919694f57d7754d395be565e64a8e9499891b9fc5d47b5ae656a7ea68eeb194a88a86a9a524ca969e89f07) (br 99 (k 5 15 0x10b2d5551d4ac535362e4bac422a88a7d3b18e2e26ab49957529494f5) (k 7 18 0x12a4ec95454a4ad2c55d25e278ee568fe9f93e2556243cad6b41c8eada91a763197c3f1fd2689a8ea78a4a5a851fc95149aa94a398fa9318d3e9f83aa5e9f93a40d25311f51d4d84b6928aa7640cbd2303ea4b2f62d535dcdf4f28d111dc9790a568fa88a469f25a3bcfd561f4309472d4fd1d293115892d1cc8328c7f11597aeea9a728b1dd3f46d7317))) (br 161 (k 4 11 0x17e4e95a58a1d0f26c87a5aab4fc8b4bd23) (br 77 (k 7 16 0x10b492b4955aa9e3ca5a528ff234750713f5251192a467aab51b2c5232447f1de5a8e9464b6721549128cb598c5c4c62e4fa0e9694643a3649acc0e93e4a90a83a9698aba7aa2e25a98c5d4b48c7b1f4995690e59926c70b127d3f8b90703) (k 7 24 0xa525c8b099224b336ad4bf2ac690957a90e5289a5f9324b92688a067d04953ea2acd231ed2f1f52b2d2468182653aaaae288a722690aa314c635ae2e83a1e9f89ca5a19a8d3b5949940c7b24c4ee2e4ca8a328c29da069c912a369c7d266569ea3a9fa9691a369f25d5a0d2bb93ec1a0e4b6569f89f1dea31759a4a5f9fcb1)))))) (br 91 (br 129 (br 139 (k 7 20 0x5696a4d8c6509629f0bd1362713315555d5b54d4e5513667e9a94643dcc7f2948f13f98a8ebf9b29296c18e76aa8ce3c8fe6f13ac4a269aaceaad7c569723da7231922204631b47b294952b4a10972d4e4fe234de18d6a588a89ecb30fd6318d5b61e7f37) (k 7 18 0x14b21c632d54928c470c6b94dc6fa389913eb529c8f949795452956d4b5ae5b131130ccad5253d66d414d68e478ff114ec9fc356f03f2fd3523676539363fad64091e732947b4ec6308a3194abf2cc952965b2ee7e898de2948d2bc951465fad66f25)) (br 95 (k 0 0 0x0) (br 89 (k 7 16 0x13a989bd4767c912b53f13249942134b2bccb5094551a5189d4aa6a52a724fc9f0d39f93e7321c6f588274d39f9cd3b2ac87039276769cad64994288a127f26c9f5689f4744967e5649f2e541474b196a75156cc5c4f) (br 134 (br 131 (k 4 11 0x9124d62a0a6a5a8ee529029c95b17) (br 137 (k 6 15 0xb55048d9fad69c94a5792a49a23250995a91a8e9dc89514952954d2b4b19fc8d5f09d2b67e9295f2d) (br 87 (k 0 0 0x0) (br 145 (k 7 17 0xd90817aaa288cfc9b21c6f4b55127db24994a9a82d8de4f91e49a44a558a9ca6a8a49a229a94a991dd4f51c9b1e5593647129d491de5aa695a4caf6d4ab2afd956d29583544779fad29ac5c8093696af29daa3251251b4732267ea2aa231ad29e84ebd53e54410d3ebb9b24491a9a9493664b3f4f4eeb5) (k 6 14 0x5aab23fcd4791b239a3a3c922b2a92929363bcfcad27cb126d3ab6acaa0ab23192a3c822a448d5049f5655a3bcb45a9b339))))) (br 139 (br 59 (k 7 22 0x16f44ec25c8c655aa2479129c8d95a92a4c9367a94252a6b3f1bd6713a2346d5aaaa3ca729693e529463f9433b25a4da129ca26b091e3fa6a535091b5515cd59585394b5359fa63234745456a16a7ad8d3b28556968f248972aa8de8e8e72f) (br 64 (k 6 12 0x52537528ce3cb649d23a9ba9298936509233f28c26b3758a3a98c25250c2a0a4d371e55a528da6c946b294339) (k 7 21 0x1e54a9691a519724ca3ad92c4499b298a2608a328be46a4c6f5c94e44a74525a63ca9e9ca7e509eaad15f48d1358d1e4d95a4bd4251ad4899491840de6196a22b1454a52e5229291a8e942184d633936b1224ab1ec9312c79454712855913e588f6b94953a9a84fcb5462349959491425354553922aa12256a95))) (k 7 24 0xb5294b1575774752d424a129d2552c6c9048f15c590c47717c6b1d47125501234ad275395a9724ca262e29d4e56d40529234611d53d0c231ae55114a5a8dad94b64a2929d4747f4b4f52b4892c4a184c8ca5c1c2d62a9f90227ad92c4934b4b913f3b8fea490e97a6e499ea96a54bb91a8335)))))) (br 85 (k 7 20 0x953c774c4de4695b174a51113c9f0b6a5aa4a566abca8e0054bd4b8aa55414fe0e89827adeb1a5e46a7e1f6f23ecb453cfd11425154593f3b946d327c6cae6a7a2284a929692f5048d1f53f458b54f947358ba1e10a87c5d074552d27cfd59ae48f0b5c353d3d52d0ba86c1c6f505099aaec59afc9b) (br 88 (br 77 (k 4 12 0x43c6f4bc3f2cc43b4caf23c9f29c7b24d03) (br 105 (br 89 (k 6 13 0x1494048d57c9528ca529c21499426362f94e9f4fc5b19c23695264a54ec9d3788d97d4f2249518c6f1cd3e1cc6b9fc5c51cde9f9224e94707) (k 7 22 0x4c8e657a4c831ec974fc23a831f5294992e4ca9e9f80bd26a7c5caf14c9aa22991ec9716c874290ea8a6a27a9291cbc5f1ec4990a89a529f08b4f4fc8bc1c3e90a83932af25d2a0ce4f8be9fc8c3f0dea7aa6a0a7e4fc5d4e0631ed0a4ca7c6b19c5b2349756b1ca5274958a7a1a731ec8357499405294f98ea1afca3)) (br 70 (k 7 23 0xdeaf25c7b29d23042aa6a396b5f504734362e4dd0d91884935414a6564ee0eab89e898ce20f1752d2b4251d44d1e247815ad294ac912144f18c732846b41d3b0e6276953d94e20ab631a3cb3a7b023e8c29aa227aa9f512155f4f5574ad23264912d54b4765e27a8f55d3744d074bd2b284b39f830a125390a3ea4d4f57b1ca3) (k 7 22 0x2ecbf4dd07474b346d0f4fd2f2bc5352d1f4af504a523ca753d2f88d3d374fd2f2e4bb4e509544a52d5695353d91a0e25e3659813507214fa3aa5aa696ac78b85c976598da86cad294fca0c1d2f4dc2158e96926295726ca7a7ac8c10a9f4dc932cd2d2e58f1746cc651cd49d)))) (br 95 (k 6 24 0x11555ca1504897e9f4855cd3b244a12e4f58d8c688a3a56a1a69a7c9900ea8c0c7f50d372cc872050f) (br 93 (k 5 15 0x15151d3f26d57455131f4ad474a7435479f93abf8df2341d0f26b2f2ccaf) (br 87 (k 0 0 0x0) (br 71 (k 0 0 0x0) (k 7 29 0x1415252b18c57244711f48922c9b2548313c276369f28d29234a392a874344462ead50d0755d131ec9348d2f12b4555743d269fa3607493454a326e9292637a3631a2d0f13d030ba538e227a3451a5477116519063e9263ba828dac69f94f358b8a35b52512b8aa7e81ab29cbf407d5752c971ee2a2e9b29fa03354f9355349945d0f4fcb529c9d2164611a4ea2c952220fa4692a961faaed32147750e5eb9))))))))) (br 135 (br 101 (k 7 22 0x549dd314748525c176bd2a54e5ca564ad2e57840d311dd492150d38a3a4e97654af4b1a3a129f494c550c4f4794a4a12549d4f8b137a8e2c686a75dd7a02fa1a9e1a6291e64a129290919e5650d2f232aea3a6e2874726d5f5ad4923c9d24c6d1ecbf08b54a7d628e83bab6a5a8e98a563790aa4abe45a7d434dd233157b2f) (br 100 (br 95 (k 7 21 0x27489274ad215399792298ad650d0e2baad4f18c59eba56ad698a9e4ec2ca325e5595a518ee23a94c2d5721d32a394a17cfabd23c970589570b21d474447f18e52988ab92a36b310f2b15d524a354d2925d038594a95a4a9f) (br 79 (br 133 (k 6 22 0x91a7a021d93248a066710a8f2047b17c6f224771e47f4749d22ca325c8da5281aa68eacc214bd5649d524b998aba8daae8eae28aaa717) (k 7 23 0xb32f4934f47d1848b22445d315165e3d92ea7a3651a0e5989ca62a2a3a30a7a9490ea341c994fcbb52d2f1f523af9fc1cc6b24d6a589123f9234bd17494f53e89e5693248a06b50e23d8ee30a3a92af64ca5e852c4812247f558f24382448f2945d3b87e40912379323fa0f3f21c8e9e5768d9169b)) (k 7 28 0x1dd1d57c3d516abada4d90a488778596d49546599628ea23172743496291a5f2b2ec4f52985aee5590e9292521515474951b5112b6a614392a52ab16aa793aa1d1d5f2ccb12b50b8194d176a2349722a8c63c9624295a45ad63e9eb3723d57059ab4811f6173146c9d475118ba46162c51ed4340e56970669888a3f91e9fc1cbd))) (br 98 (br 94 (k 7 22 0x4a957535ad471fcbb4bd1b4c44e53daea923f93610e9ba7e49a2d074f49d2ba9ca6eb2af29ea96a193f52d69a4d065e52c3f9f66e58ae655a7b5d40d3f26c955554912fa99535ee6eb9a7ab1a369f8fa499624dabe8b94833adaa1a6e9ed058d40e6214157d5397a973950d3155d7b9593d0a3458dea3ca53157d2ba7abc5ad1b459469494a98a56bf48d17) (br 88 (k 6 15 0x524f51b4bf2cc8faea7aa3957032b4a9534b54f54922d5ea197e369528395a43cbc4e53d50d412a65e519665fa9f2b0a323c7d55e824aa7234a064da7e979571715323) (br 85 (br 139 (k 6 12 0x51d4f22d3940c598ee518feb591b3148c54d347d1a48d28e4a8aa12534ad1a48d988aea9a84dad419c8a7cc53f456468f) (k 7 20 0x4bd4722c59928eaa087e772d438a3d4f44c7f41c57cc5230b9a6aba9e81deee2cc95413d4b526e5e05d0991a2a989034907aaf2248d294a954447a2c79274811fcad03a672fe5ea796352d5328c18c77294a319d1ea1aa7572a6bba7a9792877555494c53d25c9ed1e530305ad4c8b2549392a5244a064695a5f90e3f91eb3a0eb3)) (k 7 21 0xa991ab33d47d084a568aa523795aaf1dcb326ea68391e934fc3027aa935d274a5a6f7750d5f37acf0351d6b50416a96a92b55e5fa0e4dcbd4f2929ca5281a2aa6881abd6155c4721c9b97c2c9c94920d39a091a858f540d2e9fa6e97c5d23)))) (br 95 (k 7 20 0x9943a169ca232f4a51d51cb997aa6b68998ea9eac8f69ea221fe529c94ebd435154ac4bd524094eb6a524e52985a2a8ea7d252223a8c242aaea3932086169229d5b40bc9d225529ca14b99294eac8b151d2f42e3a8aa52ab) (br 93 (k 6 17 0x12f48ca541d2f4f90e8692e95a86b685d1d5569b9fc8f2c4b5099534b31f46d92a7a86a2a958b591a6e5e89953aa42b69f50d1d1e5031bc7797a461bd4e4792e9b) (br 71 (k 0 0 0x0) (br 94 (br 83 (k 7 15 0x287395555d44ca988ebdc4cafcf54f46aaaa48671ecb51cc8b2bd363fca49fa8ea1c6c2ca8eaf680a4d3f53d1a8da863fcdca92bea896329594b9a4b2a8eaf2889471e51119d519e8aba6c7f4fe72475395e54953e872303ea72a4d456b9ba1a54aae91a2317) (k 7 20 0xce85a523f9523ca22a09729790e8ba3a42c711fd1747487275664593295a0e9f1f453d5f21d419ca229e88d53c9f4f555524b314f55ea69b1fc43d7ca516b504b153c8b9b91b0b94a862173757d4327d3d4363a2029b41d4942d434dc45ae4a54765e50e56af)) (k 5 9 0x26c7d2354342d2f2bc712a492a5e5792a0851aab)))))))) (br 131 (br 99 (br 134 (k 6 12 0x525392344fec6aa8fe5ea6a9ccccad4f53ec6a7299ad65d96e9a92a11e8d2dd4527d352ed620b679244b134d5b2d) (br 137 (k 7 20 0x2d67ea4a5a88ac48d404525551be221bd7a988969cc5c0a958a0d8797aaea9a0248a963aa4c2c4992e4b52f62e3b926c92ec5465a3a9625488d2a4fd2c49ba9aee2ceadb36839792ea5a7cad314b558c772f48d26e66b59269b86f96a7257a624f84895a4f8ea9cad499535714b44a93e6f4cd9b56c8895ed39784762d5b58e7e23ca12d48d25f115053113e97936bd1639793eada4e2eb7) (br 136 (k 7 17 0x2c72d5cd4f55c832e46f61d67574a8cd55f2ee5b3b54ca78b18e35f34e8a9a91a575614ed67afd3d3d514bb20cd34d65a149a2a2ead1c4c91a48da889950561664aad24ad54d71a5cbc5e89ad553d5fd4920cc3236764594f290995b95247ade15ab730d5d2f62ea985bd9ca2d255d4d4bb2554b2f65e152a8d254d5752d4d49b29d5322d6325e9f33) (br 148 (k 4 11 0x12f26d5727c851455bad4af1f48d2aac5284a7) (br 139 (br 94 (k 6 16 0x72b72a4a72849526d4955c564b746936509624acb43fa5e8324c6f1599695258a7d3527ec919b4da623e8fe99a6a6296339) (k 7 18 0x349435911e934b53911a96932aacd52a4b986478de4688d2dae2aa9325a9524d93e12b391552d2e48d5092d4e55127c992d526b70832b4811be5a2e47d24c631bd33285511a5539c93e5496d4b48d9aac43896e4893624d395649126cb91a5331d4b14a93f1f4794bd0a0fe97a7685568b710649a724f90a47ac4c325e4fab65ac9)) (k 6 13 0x2a2b5314ad2e531525355d4d318b2d0a73311a9d91e5694254ca94ed552b5359788b99a5ac3099add532cc934a98630d5a5d84dd456ac9)))))) (br 100 (br 94 (k 7 15 0xfe4da5aa31f4bb1772f0994d63688a9689a624d62e9e8528fa4cca5314bd4b44d175a8b55d8c62550b264632ed3a9f22e223334c4b91549b2065a43a671742d3a94932252994e49f4c56b5d9294c4931046d4f5395a95ab7) (br 89 (k 7 16 0x4f4a49865acd55d594b7a9e3f96f332b411c692c45b4793e4b92a25c8f499334287f28d3f34d5b1710a27699a869aa14c52b67b1b0851dcda23685315374e67a3fa672911e4f836ccd3527c931a52a6196342a7a56c4423c4f24d2a314b937a774f2444aa3d623fa1529244ab5e49752d3d26d3e9faba56862cd54d5657f5245d574914fc9f2b5865dacb2d) (br 139 (br 79 (k 6 13 0x4e51b4d56d4c4850c2429124a9723faf2589f416a624da9a5896e97a7ead2a31148abe399265c962148fa56986428854dcb45c951988c642a8e4b849adc7d2165a9f94a8daae9d) (k 7 17 0x12d20d4d4b936b126531444771fca52b53f043224852c5495ed3a488feaba948921495114b1244691e5112b51e31896a54931dc3ba3c7f4baac25c87369025355a4ea221b65a27562a303bb1a9d2b6624aa72ada9e4b9365b66a3147f1b499095b0a2aa894998a2249a74ad0ab25676ada6a56ad65e22249922952b4b92d562b70ab4796e4190ec3)) (k 6 16 0x16a851fcb72c51b534bb4b5515b976429625aa7e97a36348bb34d1b3e8c4a2a9dd3c774bd3f28e5aaea2aaca62a4a7b515d52f4fc61c6c3e9872d4fcd4ad27513)))) (br 105 (k 7 17 0x4fd1514a9aaaea7a5a4e8a392651cb562548ee56a7f1722a2c5111fca51bc932649a93a3fa66950ce778b8af54a5eb9216469bd3f276364e53f8b8960ff174549d2a55648a224795a21d4a57acc9c95a38ac70d1b257a2249a2a59a72948c24b5415cc9355547445399aac699cb4932a52f4fd414d5554c5155442e94a98ce4172b196926a3a7ead8b83647f99c5d7742c932be1ab7) (br 98 (br 139 (k 7 21 0x25ea7a669da7e5a8fea69721d54d2d5334bd3f5b9b22cc8f565866a5952d5620b143a62a34bc8b4fd7a535574ed352e4792554b392a48d2bea796a3b8accb51b2d4774cd573a95233a7f472745194a9f9391a4c32a49b2cd6d3691a3e93a588b0a7258926c3a5e598feb730e5a06f4088aa3a9e2dadc6998a4458a361228122ca32c65a6194a2c676ab952bb89b28c8d564a951d572dd7aad) (k 6 21 0x2babe91e9a8fa9ece55758c57a5e34966998af48c54752b52d51c1d4c31fca59aac71b15b1318c4b14d2f26c935794a55a265996eaaa6661916549535693a26c871ed7b5d8debd)) (br 97 (br 134 (k 7 19 0x2a53f5a58d29d5f56c975c48d2c623e92aa8935ae7a56a86a89492f54a4995ab8ab6d9c2d5950c49a5e724fd3b25d4363e6b1b26a469225683f5ba8654a9f3315b112ed4516213f3f24d815ad7a5b976176b727caf20d5b2d) (br 139 (br 154 (k 5 9 0x93295554faa4bd2d4b90b94f96e4392e53ce52d) (k 7 23 0xb1a3641ada2e4ad16aab8d2934fc911e6c23a9123b91e568e2a5214ab4f97d43ab29b94e4b856cbd372f4a725d4f4fd5998c2d2d4444893e2c73f18d3323c975c6b24ec914cd2f88844a7ca725d372b54a8d1425e91a3e8e25392e9d90688a669f94a10698972a4a7f2f46d3ea908aa62a4d7c5b9792e999629b95d9caaa0f2a92453f284b1568b12b65ab7)) (br 94 (k 7 22 0x20ca71dd7f4dc2b94e9bcfc264c78df4950d5eafab6a7ace9f94f4fc34966509273b56d5f2e4a72a53e5681ea7cb12e5434dca71ec872bf591bc939c8994fad6b7aee438e2831bd4356d8f57d379ac6c43cccaecb407cbd532ec9a9359994ea1c4531) (br 84 (k 6 9 0x42d247da795e4193e42cd53356a76ada669f93e9f94a9eaaa9da7e6b1b4bc2ed492b4b761c7158e5f11) (k 7 19 0x27b3929ca53f4de46ab24c8895bca45296ec3cbd732acb94c54d4b4149b89331b535314556a96a5e539133554cad4442469253a6e2691a808172bd374e45c53eaa8a558a73490868d4d63698aa609d015449f21c579b2b194eaa90e5c93e8096f4909b358a8b19689b8b71b54d314b4b7569494d622b3))))) (br 93 (k 4 9 0x12f97af52d12a41c453b27cb35345ec3515) (br 168 (k 0 0 0x0) (br 71 (k 0 0 0x0) (br 94 (k 7 22 0xa0abaa2ac6874ccb74bc217472e46f57916539366714a09b1de92a38fb2913fa7a82b3ce49dcf6361fd5756c8d8b96e88a7b5f5ed494a5675748bd8d454e53f51c6314eb722c45a6e5a5491754c95979114bd0ba5a7c2bca78d94728e5aa5a52a2a7216294aeea2af2aea2686abd4b85a664da0c13b9fb0ac6d057b5c5674f5338da96274a346d4750d3b9693f97aa701) (k 5 10 0x1172a53b27d2f2bd3b3f54a8a9ea2a52896c5ca7514614f96680a72b7)))))))))) (br 139 (br 99 (br 94 (br 98 (k 5 9 0xaa99d3f53c2056e1f50eac892ad116ad408ceaa8d2a8a6c7127e9595aa9) (br 88 (k 5 13 0x246a38c341a2643a5e37913959265a63a8d27c27d06498aa95aa539) (br 38 (k 6 10 0x12f4454732428672a4a2288ab47d4e4c9a89fd1d2be88a1aae9315863a5aa568d11d444815095a46a6247532b714ea3a569c9925b90f35) (br 48 (k 7 18 0x9b2fea7abe9b943631e48d1fc17682b1aae88a629aa5f335243f8f25b8274bd3720d35b1ce5114d53b5656d4c5234f94e26a9f2de8eb58fe4c495aa9115088b525371c50d0fb315049bd64b79c89b2656d4ed494dd9226299435492854148c7930d371ec4c8f6b705a98a349556d444da7264a8e4f9424aa462de3a6189f4e66a51d314d52f4dd2328445a6eaaa9339326a33f) (br 28 (k 7 15 0x16b4bd5aa38de9599249cb51d23b39264a9099cc57f1fd9b5255a4988324e8e142afaba8d2dc9b4be3a26cb79cd9535136afccd2f48d37265315d55a1f4b51a59237a7e538831a4c9a38438cad099256a6b9521b5924d312de7351) (br 69 (k 0 0 0x0) (br 168 (k 7 15 0x509324a8bb55137630aabd5599a94758c9b2de6250a469f4b426d2a3ca1aaca8298ce41fc794b52a4c8a6c907330cfe3d88e539069684929c834692a4dab421a847b20c994fd314fa469b94e234a70b798a647d48c9b5690361c98a7c692de8e11535435372dca1566722a69b2dd3724d9225) (k 6 11 0xa74cd574bc9f2e55f46a5e5b9372da393eaf95a27cad1bd6e27c934d8ff3100b496958757d2f1a51a5baba4dc74a113f5b8b6978d2afa6ea490739)))))))) (br 100 (br 86 (k 7 14 0x9793f2d5a488ccd390c33f265030fa43ab2bf92e20d232553e4cd443abd51d26513479029b91d2e52a588491d4794b858cb53b4e53148d154fadc58931445514f8fa3a9024a8b64cb4c96a66aa841bd47d4565e9f9155248123d3398a3a9b) (k 7 15 0x978f53f55c5d264c3153968728e93647a7f5319c2b1fc8ac749b4fc8f4aa9ab31f49f12d4a92ea68ea31813f491252b14d2b2d44496c754d6991eb11220f543a7e4793e49902b1174588b6b4a4aaaa7e8ac752a61a62b712e4a93224c7d27d3f2c436a3d2f255039a9221f5152153524d361268f255334dd6eb5)) (br 97 (br 86 (k 6 15 0x41933512149110a50a5a57e1aa08f297a228d4bd5b48d394751e3f91a98972145224c95b4cc918682cbd5334e52d245492866eb71ea9192f4ae221d54248d0a488a14352f504992448548e7ea9) (k 7 18 0x24a8aa5696a5e8d1325994f352844c53ea4add554e423d3f4dd073553c5957c75468c648a3a17d2f555352e4915256ea8a72b11263eacaa8888cac8316ca124d1a48a2a0ba91a6e979233f4550aa927e979592c73524d3e50a669ba46284934dc8f4895f53ca94bca195850d44b15949124e7221a4fa469ca856eb5)) (br 91 (br 142 (k 5 14 0x1e4b125f37435394fc8f9d92e5b27c9b039cdd0d5692aa126e0cead284959fabaf524d25) (br 86 (k 7 17 0x272c52f115592048d5453111e98aff154c55b51d639baae204539692e4da5e5b27c5256f57e665265e9d846a3d392e54727d2f9887b2449750499235311ccb12df2f9bc0d0d1332c487b99a6a3a46aaa5e11e91ccd5f4be9286c44279621853e4d861468f248a5ea12822e48d1fca11b422a8e40a769196aaa2b32d4bd6550487544a92866e2346d1d4612128150662f5) (br 98 (k 6 14 0x2c4049d4674bd412d4f516a931268f1029b12c3dae4816244b968da9796a379472d5554c5895c5657a92f499369116a4b9221f926259664d91e8d) (k 7 17 0x96ac4a11b4a9050936759688121c931548f16669aaa914e5692e46158a2a0fe751e493545529513e27c6b1ec93455723089327c914546150899284935986b479368d103235153d926f51b4734c48d18c6b25d394349348c5b1551e21a8aa449948c5b53d3622a911b53724c75264b143542b5)))) (br 142 (k 5 11 0xceb8a8ea0cdd3b434855852b4bc27f2d89926a9a56d3) (br 70 (k 7 19 0x37a7ea09ed4ead8c6398954b90659d1c8f2be2065a819424b6229da5e4790e919118690aad24c37a7e49a469ba5eb8a44de1f916a7a6e42ae2ad83f9a9425990649a269dadea095f4d51356ca124d2347a5f2b) (br 84 (k 4 7 0x10324d3f3d4854448f1a6a8a7f0d) (br 98 (k 6 13 0x7d3d90e41cb44f4bd0e41a5e9a902aa9a5030d27a853438875989e3ea06910fc3787240a46a087e3aa6a41a5c4b4f69a89233889aa3395047d4d52b97a4c1869aa0a5a49a3c439164191e97902ad) (k 7 17 0x1d4855752d1b4871f5372e4b312b18e9e51cea49a5e9faaab695421c676253555d2f44d0d4ae5a9d90d4f92f265277f445956758d1f5715a52b4e5532e457d5321c9fa4a1a89a232d4bd0aa68a392b2d5053b435115552b12d1e92a9f4bd5ad3))))))))) (br 98 (br 91 (br 86 (k 5 10 0xc92cc6b24c8126c8700a448f230833984931e5020b57146a4496a9e988c246a6e91a5c36ad4bd) (br 94 (k 4 11 0x53d3a5192a9c90e3f9269799c97b24a5) (br 70 (k 6 15 0x8d59505314fd4d1dcb92d53f40c652f87e37896519264399cb32c297986a3a4604f3f4bd8d48cb553c6f98a2a2064a4fd4f3d509566e2911fc8f) (br 78 (k 5 14 0x1033f28c4b2e49321cb2d252f1fd1355571ae84a928979b4b318d4a0fe7740a62910b94c65ec9) (k 7 17 0x25c61224811fcb9424a540d2e40962518fe3d93652931524932c522929b2a089527233a5c8123c9b28ca5099d257144c819cb1228a2a92a46ba6d1d44888aa2681a4a98a4492a5ec65c8fe5194f1fc81338b52e89c8c25cac23fa449b9faa34d1091ed2f324c308e59a725c902b14881ac7b4e5623c98489594352e47f504c34b81ed091feca951b5890e4c92c5411dd472d))))) (br 97 (k 6 13 0x754b4b14e55714c9c9ea8da5b4f2349120c9354a9a48906528ea3e956468c27f075198b6558c6299dc1c4915fcee599065891a8f) (br 85 (k 7 17 0xc91d47d2743c8fa388674b4d99c93a91946589ea2ea048b1e50b25a7d274a36494a282c4acb2d2a48b3d47b554eb4f17f40d5519e72649628f0f6519524e9fc4d4ce49aae91a663bade59a342932da7ade98afe43926ad) (k 7 18 0x34c2e49a3e92681ade3bd4c8f27498a367aaae9a9723e93b0b153499734944cf51ac7528c8319cbe2da060ceb324cf523475244a3378b347ac4d907946cda3a8faa09064891a56891234c920cad55da6a5)))) (br 105 (br 91 (br 86 (k 6 14 0x1ee6685a8297d25312349900bcfc6d48a3a5391a97a13312556112cb32e4a3a7e97a67495449b2d2a49f07f27d2389972a494997a8eaac444b692a0a3aaa87f635612aca727e62a3a5e93) (k 7 22 0x8e91d53aaea8a66979129d4d47509f4692259aa48e813538ce3d8ea4993e44a6a97ac498b24234ee5486f4252d2c4ea98a6a3399297ae53905a9da5e2aa1616e3a21d4951d094ec31438d64baa23da1b2d4753513c9f24d624683dcb4772357249551455529508eace4a58a26a488e93ed9538e24a972a5)) (br 92 (k 6 18 0x1dd3a6942c7d55c22c791f69e3faac83504ad15c3fa34932640628b2165aa68674692217d115692641ac43d92a8daaea52a415a9f8fa88a2d564e94aab932498ee54a9d2f) (br 100 (k 7 21 0x139162a4a9ab6a26989264eacf5f1f4a52b4569567f23656aba0bf5344d7912ab112ac6a4abcaa244922b35743f1fcad968fa166af4f13951c9196a7e8ea9a9aa2a216629d88288a9202c4ea3ab6a0c6703d42aba4993a4194a9526d62b11e465555392951d174894c5255453f5754d0fc9924a96c447759949294891f53108998ab2b6a2a8e94a4aa1451d6da4c455a9f) (k 6 12 0x274ad21ca9214ce5192246a225683799c59245112354e9d853a9a9cd250d4d4ad25a53a6b114fac47f085525b288895364a71c53e56952a5)))) (br 100 (br 91 (br 94 (k 5 11 0x9527c8726d1d8ead299a4685a223c81870b2d4cd0b5c81bcbd59475234da7449ad4ad) (br 90 (k 5 10 0x27449a5f313d4912acee58a3c818c658a727aa24489124e962479ea9512aad) (k 7 17 0x102b1224c342e5a4f8fe3aab24d9723c8ba85a3a16196a7e895242e4c6b12931526c751e5223b9261131be5a9f13496a2b1d1d5469529e44a2aa887798a226196aaab95654f4548f22551083314fa660755ca2247cb5555456211e4d9033155e162632d4ed258ea741b5623aa0685932308731846b48c994f896a069f42cb113f1d4548ac453aad))) (br 79 (br 77 (k 4 10 0x11e675a90abc912ab1cc7f1e48b) (k 7 20 0xb9c3986b4abab7d2539474712547d2cc891725ea733148d3f4bc518da49a9a5e93298a46309863ea7e979162f47d1b46122d6a25e96adb495654d4fc368ee43a77315c44eada9f90f25277233fd44b10a58aa7e3092a448973e9565c962146559729791e951f4b14fe5a16a45d44854ad7b3517a979222f66a3ea2a4e89189a3a15a51a24b563497c5513524b9106479729d2f6630b)) (k 7 19 0x10b4b495a5a98ab51d21cb1204891f4592044d4ccd2a395aa9ade5894d294409f5551dc8b4c66a4e8773f88f28e168eaac8183695d0b4a926349624286f14f9aaa64da548f1fe5aa6a3a126859fc8f2655ab310b1c4b5428faa989e3a90652836cd51d1f50b47aae25b3542d1d1f4eebf896accfec3))) (br 77 (k 0 0 0x0) (br 97 (br 91 (k 7 18 0x13e3faa2b18f24ba6a99a35494e4b32da9b9b53322473195223c91a1e63a4ba945912e4c5229cae459ac45397224a8d24aa4926b94250d09f90d0924d3146a9c972853e9ba664953148aa40b68a9fd6627e86a92f526711244932855258ab421a1a9993258a122685f1c5094c498ce45549458a44971351e448a4aa50d4cd09135372455ab5) (br 75 (k 7 21 0x24d390ea3e91b1b64c58c752d55c530f2a92cd0d1d555215354b4a119e564895755672a8d3ca51dc83055aaeb54b4a75542a966b19a9422ae3ecd531858b146a3a48a3c529723d4a552475536564890a6caa29ca5a47a3a7f049a4a8d5c90642c635a8ea4494211b410753ccd53154aaa0e254ab6859112e5391de36bfa3a832854a9f) (br 79 (br 84 (k 7 16 0x22b2b14d9fa2ac6abf23247255667e84a7656b0e48e622b6568aa9226292a7652afe3188e2ba7e8361eb60ea8d554bd1f4a11dd575717aa4a2a554a708eada0e6a4367e2fe7f21d879d823a949da4c995964aa78419fd7191c6c26af522cd92f53f52443214a1afa4a0f32546d6726a428eb494ad154c5062927acd511455572f) (br 72 (k 4 11 0x5d95a62308ea53a5e8d1fc9316aa544525) (br 90 (k 6 13 0x31a388ea3e90a5d0968d434a0cad259fae29ca56afa169fb2e8353cb323db202f635cd2b9d841a48b35ecd43aabe238da59942478573890aa514a4691e958be9294293171a8afeb2a2b23) (k 7 16 0xf238932889ea3aae497a2295a1aa48da8a8ea42926ad11a5ca2a95a848aada92aa2a50fe95a7289106b9a3c9faa259912478fa5090a8daba143395348d17b3524d1148d2d8688d48d571f6be9cae44720c8923ca1958bd2853923d51a4a4a2a28da5e44a3a539fd570f2349123ec2c8f214a11ea3694e47a354ad9)))) (k 6 12 0x4ca6a7f28479234588fe47a4551554ad17a9fc355d544792f54f9aa222f511435414c53f5688d2b5551f4d9445222b526a9)))) (br 71 (k 0 0 0x0) (br 94 (k 7 18 0x8699d574fcb92154927f3557cb78ce955949356541524b1a8972654b92153f505599a94b3917b5e66eb5aca998e6b4a1a9cc74a90f33ba8a46afad2aca7e54a164fd69445515647f9a93f59e72c08388fe5494f1b2acb1aa258a8f2d4fd2314b39a48524b3575391b4a51f6be419fc8d2a52395a3a9f4bc29e8e1fc87a4a669ba269c94a0a59ca76b1a7f3744c9f8ea5eb7) (k 6 15 0x12d234a91f49d294830f596916529624e90b3e91a9f25a468fa4ea2692952a712229e5aaca22910ba7f5c4a94cd3a9a92e122a9454971fc9f46892ac69f52a72b7))))))))) (br 99 (br 129 (br 151 (k 7 20 0x8d29238993334ac5e95aa2a934112aa92e4478d29907250952c3a66179361c4592a5870bd265a8af1e52d0bd53164de62a9e51cada89325691a59e82b5b0e96a9efd4ccb524457a5ab7ad24995ac500a99a9ea4aa5620f296906b796a6f66d3e0534c9225a8e7374b49996a6f27d6e2ecb72d48564c4c2d4912354b27caf5247919c2bc9548a6ac55549e9fa2dae52d54496b256e5f90b25) (k 7 19 0x2647b5048d5bc95132265ed4d572fd4f57c4fd3cad2dd672e5099d9fa5398a64a9216b352a57921aa793e54a8a99a82b1162c9314fd9593394a6e9889f544a5a6ea892e378eeb71d4c5324488a5af4972c4834f94e64ca4505fa64a132b4cd4f89d1c8f)) (br 137 (br 151 (br 100 (k 6 13 0xbd15a3c8e24f9269b2c4ad26511a8a4a96ae2998de4ce7eb72152b0872dd574a95a15ab12dd3e4d93292972d3) (br 91 (k 7 18 0x912351d0f521d6ba8a8a9f85aa548f2648d57491474bbc39bcad66c3fa825495e569455753953ed65a8ee49aba488ea5091a99314ad0a13b8ea38ad449dac6b53ec62836b2469296ae337262a2a72b8a3aa6a4a9fa5b230fe469ea5493e4784cabc914cd2d3d55ad3) (br 146 (k 0 0 0x0) (br 94 (k 7 19 0x1111268891170c7d4cae246a4d31524b50c6a4a7c8b4fd06c3a9e4193e88aa698a7e43ebc772c4af525872ecde11b472b52d53cbb1fc8b9b80ca2c80d3cad21c992ed3f91d442849f2b5234c493458bca9ec2a7eaed453213258952832b5494c68223539284954fd6afd057a0d3f3ea629987a91916a79365d89b56952c5) (k 7 19 0x20cad4fcb2b0e9f57adf7158d65a28af9faae9b94fa88af9c9575a8af0d5a91d46d554ada094f5065afd5244e5474acfd378af40a824e4834b45aa45265693f91b144995e489eaa4a2299aa425696d3d1111cde8e865a5aa0a222f5250e5487e0a4874fd112a5412652b5795a0e694a7ea4a3aae95e9511c83505111064a8ca8ea9a4cab53ed3))))) (br 159 (k 7 18 0x6755c6334c8323c4f8a2d5d47424c569c8d4b51d4e5623b87e27d7b231fd3317a4acdcd35fc9b5ce66b1a964f9ea9c9b318d395544d58cc9474c592899a6225ecc5098cc5a3b06968b52852d31450ac49f11abd47646b7) (br 71 (k 0 0 0x0) (br 163 (k 7 24 0x12b5450d315495b5314949c932a4aa2a0a1a549228497a2832b5250d2a414c5d419321faf5269288e972954c4a142541314912d4ad2356eaf4ccc9111284fd5b8fa2d996b5aa65395f4f1519495298afe8eabab195e9595158d29588ce648dd6355c9918c415b4651d485444af525514a483324a92353169a12928b92854548c546ba3aa8b292b44ccc56e9f) (k 6 16 0x234a95447d2f458ade8e91ab3aa6abc8c283512e4a9665714254f524fe56a650923484dfc7325c5f2c46f524b553ed691adcc9))))) (br 145 (br 151 (br 155 (k 5 14 0x1453f44a8aa7a5dee24f692a39924a96266e8a30e6a5269e92d44546ee8ead6aba8b39) (br 167 (k 7 19 0x5456b23cc9204b196a9a5a9529ec0465cc4b897a80a7a17b451a53d4044ab26a20856715a48962b0c049b2e65aa6d24588de292b169a028a98654d4cc50b58f2bd2c4c3316a2699925265aa691b353f496aa299d1c22e8aa5a2292a6aab9a72b) (br 146 (k 4 7 0x9fd5d115249fa3ab723a3eaaec94b4c5) (br 149 (k 4 9 0x9fa735fa6ace9ca629ebf4c917335314d3) (br 152 (k 5 16 0x3f4cb57cc52d64daf54d3f461ab4c5234cb51ea25ca736716f236ceb0a9a5ca973534ca8a8f49) (k 7 17 0x2fb354b5815351d4458362d6f4e59b4fc554b6a28ea8a4e5694b55f2f5475c8231364fb2abd2d4b7c0d44b12a56551d4d80953475452c48d2dd4727d966766b3d00e4f8b63252d2c4a93151e28b516252d3b957a68afcf4a9315354b54d0b55352d22d3650986549df166654d5f5694b5875e551069314ada8ad269a5abee55572a2bc90a5a96254ae2abad25ce06ce154d3214c524c912e68f49)))))) (br 155 (br 159 (k 6 12 0x2ee929eaa62c6024caca2f5653f5895163a5ce724d5936b19c31d5c2a52a62a7a56962234952c542b7) (k 7 23 0x2a2bb4048d29a9d99653b1f671fa61acf2b5954755cbaadac49fa56a12a6a3a9ca8e99b02bab3a50926b6aced58fec7ae6a3e5450ccc3dc2726bc89dd1581285494e533b5a5621cb12e4971633923458c75474ad96474614f53330cb9234935b975425512ec952dca7abd7c268ad324c33149121575a4a12a3996468c3958ad45aa74f)) (br 159 (br 91 (k 6 13 0x1732d494a91dc711ee5a7ea1a3b8e2950f69b2644aae2478fea7a351d27c4369238a025c92aa116a309524c9424693e8ea72bd) (br 100 (k 6 14 0xb91f415c7e3d8fe9b0fe96a544aa3d1d2eeb2aa25e92a1ed6aa9a3a4ca56ad26ab101b572e53b22c8f4e4830fd6a958fe92a7c4f962c3) (k 7 17 0x9ea028f2e4bb51d2a62ae2509fa46a3a9da56a4a8e5d9bc53a5a808b7d3cb6429ec7e9a65d8f645906a4942849529f27a8ea56ab93e9c87b27c8b4ac8d51d3954ce203f19cc64fc05474771e2daf5252d6a4a4a9a84fd5d3d2f549b8a1a494a95142f2c54d55d499593d4ed2b3f58f4963ac3))) (k 7 25 0x13b4f4a74cd4d4e531545092c4b529c852a4a11c692439329991a8eb5e9ea621525f959275f54d253257359c2f65686acea888d2a5392c4d33f54e6496e525794e5454353d4ad6a2de4a16ab72353184a7c46a1a5e8e6c1ace279fa2535134d4d4b5254253e3f5a72858f4b98a6492529a96a4ab0aeaa8d248d59cfd5156f4f)))) (br 98 (k 0 0 0x0) (br 97 (k 6 17 0x7f1bcb32d5392a471494afcd5532854f2bc56d5c67116579523f64a7a9625f63aa497a569922934b4dd1560cb12f66a2c74b284ad88a732f43456ebe41aaea49729b9fa92a52589933f) (br 100 (k 5 12 0x1254449f51c794f4b12f52d4cc4be9647966a2a7296a667f4fc56966d3) (k 7 26 0xa0a225dd2c9acb53f6248b1fd534bd294dcfd27e27d474fda15052d7ec753312d4f54f4bd4d22c8f889374cc732d54f26b2f4348f0f73f4693ea2a5aada762f88e4b9664597eb7a7e4fd75414cd11424ad53d0d6989ea1aa691a5a8fa9fd1d2f4dd5224c9d8e645a9abc97a9baf75d50440cfccb034cfacb28449ae8739da969fd1c9fcb5fab145525))))))) (br 151 (br 91 (br 129 (br 133 (k 3 6 0xa4a7a5797e9bad541) (br 136 (k 6 16 0x65335c572c8a264da745caf48d52d3359d61525434ea5a9e8c237a8a06d4127d672fd4b5e91acb167968b2abab895d5ca26b1aaf2526561605514e9335eb24ad) (k 7 20 0xc25e8f2bb2e4671d49d234155332e4b55a563af88e3a91ab5a8e2d48d4b66e9cb2c912b44fe72af91a9893a9997296b145353f5a9225c93a96b24b1976529415cad29e8aea52b4860d6b224df8766d37b8a7a11d4bb197e914b5511124789d4892a4ee6e5a936bb62898976caaa29d5753d13a5c9364a9763f8de9f4b48d658aeced4b5c5134fd5769692b1a758d4a4f54c498d35355452d5a59325))) (br 94 (k 7 19 0x13f54563554672bc9f1054529491a7446ad43fa269ca22ae8c249a16b94dcb5a924fa9e859264fc80a52771bc355a49d2646d4f56a9aabac9284284a92356a3f932b8a66378b3cccb5131516a296cd49f91a528eb2cad03b4ea5a5ca6a3f8f2389394aa525295e5692646a1633b14bf) (k 7 20 0x13ac3976a8a4680a8a9eccd4b504ad42c91b0c56ad4bf3f427857c4d23699425d96a28a38933236197e296b52c4d90f56485ccf48952d8696a3a4ca746d235a53d571325514f4fd4b64b2350491c4c318f69d95ed316abf4fcfc294b932d311b481514bb3f4f5254d34e52d3264688cd4c5))) (br 145 (k 0 0 0x0) (br 95 (br 129 (k 6 27 0x292ab2ecb9284af2c49f2a53553d57294ad13a11c531c54d5248154d6937aaea51b56b4d54f4c47523ca91cc8b2458a4389baae3990e9d2153509dbba2d2d2e49f64997252d4526ee9b93f0b) (br 133 (k 6 13 0x51c166834927cd934cc94e461ad6a0a729dcfdeaa4ad6a38fe699926c95e4ca6f3508b284b53649f5eca515) (br 85 (k 0 0 0x0) (br 149 (k 7 18 0x2245f2152531549284731ec772d4d932c8a87ec553f46d674f4a13b9254d50e5691b88b0c8e84950f7d59d371527ea72a4a4b352c51d2b58646e228b05f8aa8a45a7e928852953f1bd4f495a633a8e294d332d259aa93355e52961ca5454b91bc8b2b4d32c4a1475fa9f0714d49f45b2462a82b3a729e84c94ac34e55d1fc6f1f47b505379a992a3852d0c9f51cfd8e93d4d622bd) (k 7 16 0x88b0ca5314ad51c549fac7951314a93f66e23a3a88845a0d391fd01474eea557c7d22ca114252b0d4f2651d3f457b3af44445753c8123c992d47d29547549fa9f34c4fa82af89ca827751c811ed5f5af169da3a37cfc9f87d2145cad4d34f95e4483fd247d529326485ed8c673266f35))))) (br 105 (k 5 15 0x10e9d93b2b5252d54d0b295254fc52aa4ab474a0a4a4d8bea7a7cad) (br 101 (k 6 25 0x55d4760c474e656a6a5a80a92aaaa6a5ad6a2a9e9b90a5acd51d50cc526c0aaa426e83405524d4874b5491bca14fa3ac3) (br 97 (k 7 21 0x715252527a7aa8294a3aa6b1e9ca8aa4a4b374445aa3641abe4395a9f11195a6a42a4a27c894942ea16a4d2c8729387264ee5591b04695b15b8b02a0a929ecad534966ea90c6c0a76a0ad658926c8a9280a5603c939b8ce8353d5757c52ab4998d8518e8085914a4b18da8a832ad8750e22bd) (br 98 (k 7 18 0x450dc574d49b23e7246a3630a1696a86aaa6aa4a5437a0485a1c85a6a2987e438fa47a2d4129ea926e0c648a8e4988e6f21d3792a8207725cac8323d163e82989248ad22ba266f52d7640d5aa50529dc935ad472d48b4f50b8190e9aa2aab2561418d91a4d95689a62833e87a458791857953d4b568b5cdcab60d2d4fcde1f576bd) (k 6 18 0x1f4a92553521d675acb51f53f26e36a18b922c875449b50e225589526c931f626bd2451d4949597aa1936bb)))))))) (br 95 (br 136 (k 0 0 0x0) (br 155 (br 129 (k 5 14 0x6497aac94a5b9435d16eb5504a7091629324ea825c9525296b775bc952d4acad) (br 149 (k 6 16 0x32cbd5799259a7a9da5a4b8b12b53b294bd628c665c95291fcc9314b146d2d2ccbd9aaae50857a36a52153d2b5592f552c30cb8da52a9ab6a2a3b47132fd) (br 133 (k 7 16 0x23ab1294ad2d43b8fe52a62ad8b695aae98a52c6c4b4a54da4b0d3512e5198a5295ac90a52de728099262a8e64a74a52d4c3264a71165aae253947358d90198a8a4a5530533f2b4b11f4aece4a51b2c3504a78e942bd04f55da497ac32c4a520547365152ab358da62a9) (k 6 17 0x4f41fd3fafa6a62af44f4b92e8daaf89658d25252c735b594a9faa477202122528d2c32c4811ec6f14a5190aaaaf6925ad552ce6a64a3b3b3f4196628cebd25cb35c4a53256743ab747)))) (br 149 (k 5 15 0xee9da1aa197264916579124ca76339b32542567bb93babb0cd32135f1a66498a998cf47) (br 129 (k 6 12 0x6f29c458d94f8de298a9506aeab1be76b593553b15929d1b4a92d4a55049f5bc955f1569cc3567) (br 150 (k 0 0 0x0) (br 141 (k 7 20 0x216c386a3a569629c95cc90a93b9fa69a7d712b7874054953c43692d393534e7264a3a80a9f3b4cd6b57c1b2bd2a5356193a26a5694ac32d49d1ed5f5cd3e45a9d8f1354ed553258680abeb5d5cc3ad699a4a1629f4cc776987b6299347) (k 6 18 0xc91d48322481404992c53156d4f5056b27c618be64a02ad9a6599563f97ab71f4a72ce9ca62a095da3a7ab58c3364c91329d4c53d2f56e2c4bd1ec8b5389f84c74a9))))))) (br 129 (k 7 24 0xb557ccb4cca1504a706f27509999323d96a4eb2c633248d244ad3143da825a96246923295249358c569924891ab1946a4ac24e9272d2e6be5392d9f95e98c4d3b5bcb8a66324753d94dbf9b294a72a58aea089d3f54d364b329ca94e5419fab646ac60c6a1a9a9a92e38946a5b148d5792d2bc5758d5b234a93654155e7725) (k 7 23 0x1233f47558d472bc8d4052d16a6caeea0a664cafe46a3a2a2a2a5b5f53ebaa3896d7c79524c52b6ce3b87b254ad284c59f8ee4ea548131487294932b4a7364a126535234cb476462d4d93161657af4c308d4d54f2658d274892c45d66a13256dfe7ea7942c351e465792a65aba2be57d253f2b6262ff3f4ec933f49d2554732e4aa90c52f4a79493a0916c9933f29d098ea8eb3)))))))))

set_option maxHeartbeats 0 in
private theorem p2_3 : ClosedState 117 238 (0x320000000000000000000000000000, 0x402418080000000000000000000000000) :=
  (br 133 (br 91 (br 98 (br 94 (k 5 12 0x64a74a3909b2439264da5e4ec5cbf514ad2bd71) (br 139 (k 7 12 0x5b274fcc12750955cb112298c641bd22189564b9472927e9c91e2594a4320497484b94fd373a8f229e7524d572951a234933d5374bd3f2ad9335163a6a5290a92988f54ec7723c9326f2f2ac3791e499364baae9d64a121e55b15) (k 7 20 0x11ac921c61465471d412329324931dc9d083414d4d940c8509294972253b23c8d29495939faae8d990a2a4e95a48877295212b5868c92684acc1dc892555d2365e9a93f25e4e6493a04e325f95a4de1240a4303))) (br 100 (br 94 (k 6 18 0x5f9ea1e4fe408ee39a265cac683a649f2ac7aa428e8864fa4f1726c2353d4a66a228ea4a45b4aa02b2a8ac117e9e8f69d101575173d43b53d1a8989793eaaca5014a8da4ead4ad) (br 142 (k 5 15 0x1a6952fd212752927cab242ae95b3b5ad294d62aa0a26ac8f59fa7293c5d11) (br 122 (k 7 16 0x4d53f8ba464c96a952057540c9f5a92e699374fc9f50d2f9aa62488b38882aa6eabc5d7726d4b50e2a8d30411e9fa54b18ba235d2fc23662a1aba3096a409a69fa2688a7291ab453d66609725fa6e558eb3d) (k 7 15 0x9d4ecb34dc49a52b8ad72f90a4693a269baae9930cb525e939029895390aba0d2b4ab26f6455da4b1a9492656936abc5c469a64ba5e5592f4fd575244a4ee51926478d29525c4a51a4bc0c4051a9f2ad6a9e97f35)))) (br 97 (br 90 (k 6 16 0x1494d4ee4b96249a0256c9d152bd195040c49161c8d9fa1aa3a4656a2a4ba7c278ee84b0e568664b8b697a7f174dc10d48a829e8ba7725cf55f95a49942a9) (k 7 17 0x5c94e49942a925caf4a4b13051d1225094e2ca9ad1d528a95e60a030d4dc46a6e5ca7250a925894e579824fe2e8c97e4b9fa509128aa1a754455259abaf500fa7d016c95e4b9822fcf5224914555225d3751d274e4224fe4792ea393e93c762e27e91aa4c12be1aa5030a0243a7a97a229096d025992f49893425574fc84a7ea2a1af527ea15247925f1154921435392951d4dd5ead)) (br 105 (br 139 (k 7 18 0x1fd2f294959ba9293a62ad27d294d44a9626c93a4982b46759a6a4aaaa539fe6ea3895898d9989653ba4f1d55d4d9fa9eb994ab3aae8c8fe13f4aada38cee3a469263b93ba09b2b287527d3f1dc8d474d99aa2b0d) (k 7 19 0x44f54bd275b55d465554747745417260a7a4eaf3277abd5314e55d1b3374f4a129c778ea3288a0e8aacc49db2a292a454fd2cd41555454bc9556c847a94a9ea6a508734853d4d49524e5e53a7d2727d2f2e53d235239a95aaea26a494a88853ab52f27c95295358aa02a0aa48a95a43829a9d7e89aae918d914a56a3a3ba229a926a74ee4f0d1559aa7a8095a59a7309)) (k 7 22 0x47946388ee3f9222ea8a3a9024fa64474b15653293a8aa4a730d1324ea629ca82265275ac714e63a9b952f54bd29185190f297a868ea6e948df154d4264b127d29479129b92e8aa06b524e8ea9aa284394686afd4f2349fa4e949fd2321a46ab473294932bc9b4bc9f4ca0e0999aacca527c754be2e26a52ac69b5aaf4156518ff1748c9b1bcb12bc974e44fa966a295358aa228093ab9))))) (br 100 (br 95 (br 94 (k 7 17 0x2e481518ba8305d3f8f2a78391e53e938ce26e4b294832148126a7f4a47b1474f8fe7749d469911c3d4834a53e408ea7d0ce3d8be358e234a521ed024295a308865ca4f7703c1b0fc7b4c8ee978fa13f90a1e4fe3e8ed9d5f17c43559554fa2c2ef4f5ad5d27c6b4584fd75412ac8111c8549e3a6294a9d) (br 129 (k 6 17 0x41cc5014dca35d5512cd274a56b27c26652a8a9ea4ad65893e9cadaaebd4a54442baa31e52f669414bcc15290aa78fa1f5565893e4bad73514648a5258ad64ba4e308ab9094a9ab149d) (br 79 (k 6 20 0x46d9a4593ac3575411f469514a547c713d48b8ea02b8cfc9d88551e8aaa93b4463b2152428d1f4f4a566a9245a033525f154a48f9ea9a93a8a94a61abe97) (k 7 13 0x2cac5214915ad2928c8f25f154753525c9e8fa4893a4b92f49d556681928cb953d2725d019a965524771b4c54a5358aa3a8b186224916691e8a849d869715c6928c6f0d2ab62851c9c5f51d3725d01569371b55d49d1b444a32450f5285f245311748f22c9712ead48532b3)))) (br 131 (br 138 (k 7 20 0x2145b1a4772ad2a3a902629bc5f1fca52649d2b44eaba498ee30a7a6295a61c8419c69294772755ba4aae9ac5c49a5e55986349314ecab4be2e2972f908b59aa7a544d3445492549146c932b4694f5668f5fc0ff175f4da55a268d91a5c95a4ea42a58ad1a48d574995944b9de6210a88972ab97a7a0831b19c775253d4bc432ae6a9f) (br 154 (k 7 18 0xb2ca5314851b0ea5c91a4c90644a868dad71f2944a5214a9063098652a7a449468d966445729f30480a528f94f52d3f9894ab34bd1f2ac7d56c832551e6891f24d53554855b54911b42aaa554ee52926a4a63294054b4fad469a42988d22f8fa619365582c4a56996b1f59440c6cb34ba7a97b143c9069792a3ea7e4fc791fd5642a224ca96bd) (k 6 15 0x1032157cb55452755d49186468d23b946599729d97a38abe851f55d47c7b244691563e93a34a96bd2e55325d6aa4a7c8f))) (br 79 (br 139 (k 7 23 0xa32cd592f551524546aea7a3e98a36292c347e7e97ca4b112e544be14a7e478caae94ab32e47d7a92a8f84ab35560991b52f98d44615aa922acb564d515e9633534c9d26a114c32cc71634bd4a5359894abfa724a9393d62658c8b23d6f56447cfd675ad5f3d63f1d0256da6d4ec692ad212e49d2b6928e856d24a4d3c7704ea3d1b546de5ca9eacaaaaecec9b988f52ac9d34e5e2548d2ad2f4766b15) (br 97 (k 0 0 0x0) (br 143 (k 7 17 0x163294b54a479224d322d3f07da3a52b5aae3ba824a56b3d3449732e5e8f2479a233ace45a54831bca35748f34418ad4971fc8b559a6449633515751e0645ace5c9672a29490a589123fa7a47916ab46e6a69a7e89bd4214f555a7a518a359c914f5a258ad61a3474f56b9a9164ba531d) (k 6 18 0x5ad295d5574bd234e51114190a5294ad5454bc7f1ec790b54d9f4ad22c9d2e57a4bcf4a512e97a22a9a46f524298a5f151564291e3b8e294a2a9ea8a5292b1d)))) (br 94 (k 0 0 0x0) (br 75 (br 139 (br 142 (k 4 8 0xa3a6e4aa26f523c5acada3a6f1f49d53) (k 7 16 0x56d4922d6b47d3746c28c99568fa469021dc7d524ad1b45daecc53959ac64c92a58a6e0b3a791e4dbd51f469034e51b254f5266ba11f62aa258a8cd35290355d1f5a95616d55c7cb95ad1b4dd033e8f555c75485392d44e5892054644ad645c7cc32953746d9b35274ab8feaeaea5595d28c75234692049d2aca4d4c77988169b44d174751ea8d274a54a4c39ba4226f492ae6b15)) (k 6 13 0x1672e51650d32a38faa099a8eaac17e529088d4454355e2a8d8b5669418e9414c4ab7aacd6b294949ea8893b03)) (k 6 15 0x2b498aad1d0774565298abe6f4f4c54a577504d12349993a3ab32742ac936293249d5a8e93b2110a1255d5b49d2ae62b094997a829fa3a9cc5d01)))))) (br 97 (br 139 (br 75 (k 7 18 0x1d50d2e45499a194a946cf55558a435155097223686d1d2955d39454b92fd3c7720c2e6ab6f53d079a9558a91b41d4a949429ca428c889284774e59a28e33a9e6ccd51986a3a9f172a08fac9a4298a9a9ca3a9499a7f26253c851f5159a942272b55961a539ea8e91a8f) (br 79 (br 85 (k 7 21 0x5d4c923153347ac64851e5492f547505214253f4e50d11e7a8fe848e31d4a47142529554692cc771f56a549a23f8f241ca922d575ea3a449ea41cf51fd155c94e0fa6710c3713c4717c871dd6f4bcb51fc8b66cd4508beae8fe4491e548e2ab9068a9ea84a929c8355694e81) (br 65 (k 7 15 0x9fcc5074652f1074bc7f98a929494ab9aaebd08b4bd5523c859a8fa468d98c85d2354d58d9b23d7351e624c541524bd24c814d652f50b2a6a5290902b9a6a46d212b6924be63151674fcd2b8932b52a55b1fe368c95b45b0eb9c346c94aaaa3253a131d) (k 6 16 0xa124c7934491474bd2b4cd2e4839428b1fc4c57294a82b6aaea3ab78729d090adcc4815fd8d55d297a9eab917d5d55d495b4a74c62aa3a722f61a4fd478e93984d7c85))) (k 7 20 0x9bcbd49504b14d50d0b58dacaad95f5253b4c62a5248ca923ca7e588bf3920c8d9aa3d472e44a5ea8ea2a86a6210d27c6d1919d0710d5494a48ebd572b44c55727a92ab2f73757e7eb983955d29484be27a725084ecd2b4812a4a545433a455fa788ebd51549d0d4e54917a86a7255a0423ac150636a54d4fe10648c34ad1f57355c01bd5152351ea7))) (br 131 (br 134 (br 147 (k 6 14 0xa7d54a7524cd444a54d5513049a9622954e6c8ef392a44453b63c7521493304b5a494ead2f45395f536aa4697a9aafea7b0f3f) (k 7 17 0x4fa6aa190e4b94f395948d15f5e91e52a82ac899294b50852955e9fa9ebd27d7a479322fabaa7d94cdac643acaaed04a4afeb6d7cb1aea21e1e7615ea8a929dd1d594e55550d6f2b6d7aceaaad6b294f3f9ac6d4515fac8de5aa6a53c551104fa8ea7af4911bc975151150e7a236824c91e2ad452d74d17b4161c6f9fa2b21)) (br 138 (k 6 19 0xad56cab4ed575b51b50ca763537554b5a53714c411eaaa792e4f9fa2ad6ac7ab25c95256d25114f48d15b2e56197a7a5cd295257da1a63212765991e6891253adb35) (br 126 (br 144 (k 6 14 0x15a9497a752e42ab3f51d2f49d4353d295e972c2a150693a862db3ab7a9eb292e27ee63e8833453d5955e47cd41254151d025e972c5) (k 7 20 0x29e68aa2a190e53adea495e37a7f31295474f4972c452676aca62bba86b791ec895929d49aa982adcd468a6a5894a5497a17aa74f5879fc9c9d91e52b0e37cbca78aba765a94a9f2c4a7af55b9fae64386930411ca52ad3ebba4e43926bd566924b94946c9722c7750d274fd3d56e6b29)) (br 98 (k 6 20 0x1212152f4646d1a66a9bce5635554d514750af49a4ebd2c4b52be9faa4a527a910af23d2f9094a58ab4b9) (br 102 (k 7 19 0xa148489344b34d45e95a8889e39829652988ef3f2f51b27e94aa2988ee97cd54728f1126b3f4e4a151d7a408e656a22979132141abe04b51d1155d06afaf4ad1bc8946cbe46d515648124479224ad296029f053545574a594a7cd19f8a55e86f8da0298a8e9389fd1d871bd8f49e4226f3f1bc8d5cc870ab5567e8d8e6a8a9e37ae69f9a94788a9c0bd639093e52abe97) (k 7 20 0x27d5d555312153f24d8d10c674fa86a7a02c39569ba72aeaab29012abcb3a382e97256a9e948b685515559fa86c39024a527214bca3a5eabc452713f264b323c71404b94fa4e9785ca7d52a38294a924d065993248602af2e420e7ec7a2293956a7a9c0fb475b6425296a9daae948b5a537151d315567e5553956d478d94e9f5ecd491)))))) (br 147 (br 95 (br 94 (k 6 17 0x97afe3ea223f2ef2f4a4794fd7b46d3b53e6a2cc8753e8e5696d88a3a9911d8896a3aa8e94902a10eea7af63fa7ea290227a9ca3abe9795aa5) (k 7 19 0xd94ec52a8280a8f4926451d328aa3a7e94aa7cd511a6a9ebfa7a6c8fac0902489624cae69da025694288aa40e4fd2b6b2159459524ba8eb52b5624099a15b015b63a2d4d92653f2a48153e6a514ad2a53588842a22348fe8f25cd5c6d735285295a43d2499444773354f0d0a1444911d53b66a92539525ca2a7ea6a5258b21)) (k 7 15 0x21aa51f48d63ccd08d296fe29a227f1475994abd8a4a825e99b7b8dacf4f31ebda2aaad5caacd43ac347325d4a3c966439323ea2246a3d212b4214a55557aa38de9ab1e4794d2f53757d714c52150529a4a8b3f)) (br 145 (k 0 0 0x0) (br 151 (br 87 (k 7 16 0x2327a96283404852924891a5690652912468a95ea0d21223492d5433b83bc851b5153d80ddd4f56c2f5ea9e89f534914f539a49499f95a4670e526be80d5c5fa7a4c8bd808de9c9a2a79654d591405552b642a6a8ac3a9617ea8a9642bd48d50d454f52188d1ca6a7a5ea02a3a9251d019aa8b37) (br 155 (k 4 12 0x51e6aa791250a729ea031b2454546515) (br 163 (k 6 23 0x1f66a48ad2bea72c0a02acc6ccd2929ac855d5ac475156352d434c54d13140545535513f57f6453e5095a629625aa92419226719190973872429aabaa5a9ab1ad73f) (k 7 18 0x1214d5394a53d2f490c054944458c8f9887133a7c811fc8923caaa666a489425894a26aa78e23baf4d92a48923ca5334918889a92258a7b3f8c8bd808b1a7ea1cd541524912b44b2856b44643670ad98827d166c90abd3349188ac694a029ca32206428a847d24895ad5d1fc715dd3958d0150e6a87)))) (br 136 (k 0 0 0x0) (br 159 (br 163 (k 6 17 0x4e5875454b57509505615553b56cf5316a0a1331314b51214e57aa0abea49359dc6c41883539736b0509eb3d2653b8e9537f) (k 7 20 0xbea86a4932c3a33292a5352e43bb56b0a7ab88a541a935553c41a7c7156c8b8da9a5c8bd14262952569628123aa52e74e0ee572c54929535a189d93eaec74b952543bf935bbabf675ac4e521504994d61a948814d4a51d5392e57f4a4a14f57a12c83244715253e10321555352c5195fd52a714a5898a4c95a9a885554ad13252a6aa0ad6afc75315e8bd2455337)) (k 6 9 0x9e967354554d3349aca51947410b479a94218a64a1295552ca3ca82cacd53d8e95d22d3931652bd)))))))) (br 88 (br 98 (br 139 (k 4 12 0x4e4938b26d2e54d1d48d9aa5d2f4fd0f2b4bd) (br 131 (k 5 9 0x2bca921d41116b358c65578a24695259ad6bd51cad) (k 7 17 0x23684a868c9eab325293b0eb5a8ea7c0c97cfcbd1ea8da6a939fa8c90e4ba3ea0a9f355354b43d534fd271eafd54848d64814a4895ac6f4d4a525cab81826906ab2b57abf23e46a7e9da52a4a12aaa6ea391f4a48d4f43f24c834988e489464b8ce4aa12a7cdd3558c4253529465319464aabe87d1e06a087d40d4f54c974fcfd5484d536a792a4291a45ca5473f57aaf))) (br 105 (k 7 24 0x27c56a124f94ebf4451f2bc2b46f294834fc6953ae68ea761bc50a5497524a355d4d9ca4e9a91aa094a09ca52843f5048d4754f1744443c1d668f9454454129c53a949d25d355ac875f95f0d4bcb90818fa5ea6aa694a268e93e2fc6f27d3b59a46fd) (k 7 22 0x45c7d2952c56cfd4f48c8ba551b26cb350d134dc2366a4c9169ba3a4dabd5515e5990eb5a9a88a2f0743d2f49c88a4e9ba8e20cb54dd4f25d59505494d52751dea5696747c872f4a2a72488ba7acdc9713f3549e3a4e4b52728ea8a45a968316b490bfd1d3533aa73f17c23e9e8da72a892e9a93aa48834e4a125d6b2786afca5222b9))) (br 94 (br 98 (br 145 (k 0 0 0x0) (br 139 (k 1 0 0x147) (br 95 (k 6 21 0x141594571dc85045371a53928d4d4f50354e629488e9f8ee33a42939313d529535022aca95acaf147379aa2c1744b419022ca9e12d274dd6b21d49485713f5169d0c6a5) (br 147 (k 0 0 0x0) (br 87 (k 7 17 0x4855546c692e52f525574dcf510f454d53926c49aa6818a3d049b53d3f0a35068e49d16429b94508343e7b5d53c9509ea32165240d4a2725190a4d99ca297297a629ea6e548b642a0e6a7d3f44ea3e97a7e4daae9b8328f29fab4591a4835c5faa692a1472926d2f524694c53720e6a52b4440a82066622d91ab8a9a9e89fc1d2f908a1a36874dd4f5acf52961e102c7cdd2141a6a8b) (k 4 10 0x2fe8b214a955c7d2f2751b5acb3)))))) (br 104 (br 87 (k 7 16 0xd26547cb51c481214951554e54f4fd314de533f51d61555654c48526642a59374c5212965e082ab12c334de3f3523f3d3426c94aa093a90acac3956a599529565485358fa9a9ec34a383e92b5d1e5714d67258e7ea5a7b1d12a252954093e4c68ea083b8e243ce5814a55546c9f52921a38ee43902afae294a6e854747d9e96a97aaf0f) (br 83 (br 135 (k 6 16 0x2149ca4f2351c91c85551c47327d3d19d4316cab48c7b26c8b3a9461574b4849b22d2327d2a4e53749d4b1d) (k 7 18 0x4fe36a3a72a6acaa9a6b312950d0a6d1c5b22e7e9ca824e487265475348d28e6a569272113f9a946bfabeb1ca45a94a20f4f16a46a9b3f55d3728e6a5689fa8e9b9d4952e6ceadab0ce4a528d358e846cfd4f1fca32f2abaab3957c9d86c5d234f40d67ea3abe528671648da3b1eaaa6252a1a9aa0eafcfd1d2b4a3085529169ea6a7f28e918ea5f258a31fc834d50e5452727)) (br 79 (k 7 16 0x89a9290a529eb0e474d49507d1ed6a3c91d4a8fe5183aa553d21c7f22d494c4a31066aab157471f6429d8718fa36498a08e32114bbfc7d4d8692ab596b948a313f4c63e90aad2f52e6a52c1c9ca52908be98a269aa92ad894cd51d5e5214e47f41a5e4a8b54348328c19d315a90e2f86a51a923ccd495475571728e51d574a51d48e7a8fa924a94b0f) (k 5 14 0x1374d4831f5474c49d55479285133a92a28d5a2c906ab26ab3)))) (br 102 (br 95 (br 90 (k 5 15 0x51c7115d1f40d061c8cea3174b318c34a7c0c677434674193e9928494a6e978c693a3e8b) (br 83 (k 6 13 0x296b0cfd950bf374c90e9ba1a3ea364e5eb4753d2721445817a368ea2d5d2667e5190e11e4f3529e86a869ac444e66e94a02202838da9e86a220b67b40e4e4e93ea5) (k 7 16 0x7aa1a8daba9094638a2240a75451fc1433720ed6175025c90a1068147556518aeaad6b4de6a49e2221d3e8b4dc830dc775ac475190a318ae438f24fc8346cb94f90f27d427d02da2222a4242a752928d060a351dea9fa8b31445292161e4590d154851c4814d63a20c0a4613c9314e9463d90a1accf4722c81a1d3e9926a8ea5e4a51d28c9d9b887a189fa4e8386a9ea5))) (br 83 (br 135 (k 7 18 0x475953d50155caaa729ea8693a8246a7a51c754d2d54550e62809554f53921d1b1ed4f255439094b7ad1d2926c2bb1d405310ab2149e967aa2e8d96a24f3d1471d4c45cc849f26f1746d0a19d1b3d4b52555526536931299ea7290a828d890ae33d5054b4e56b8e92a5ce8a989eb2326ea1a2e938b5d2d1b50d4126d278ea8aa51635155714ca32767aa1b12aea0690a4f11) (br 139 (k 7 17 0x13f484f5435132e64aa364fe729ba3a2591a4c90f350a30e49d46c274e69e8eaae0e44f1a54157c991ce7f470fe869361ed2746e3aa8abaa3a943aa4c428964392aa08fe458f2ab475395a4151dcb90ce7b12e6a399364994a509329f) (k 7 18 0x5155541ae6a1c851327f1b4dd812ad5d2558f90aaeb9abe989462da6f4753c5767ebbb36a5b2aa3a1a9b93f8dcd41fe524fa9494c44a9a46468fe8196a31e8189e59d1c572951b4c43fc1e7e88a6a0d2a548d1151e9f27))) (k 7 17 0x959c94a3aaad0120c992cd6b2647d2d4a54192a3f93a439874d4a51fc9d83916338792468326cb91fc87574a12748b06a4a90aa3aaa4daba5a93b075596628c9d518f2598ce4da3652d055d28450ad51d1ea998784297c7f295072849b47d132642ac8d1e66a4e8caafaaa879327aae4958ba7d27))) (br 131 (k 4 11 0x29f394fd555949951521535115ad27) (br 95 (k 7 18 0x4dd3928c9f0f298a863dd953223a829c93e5ad0a558eb47296428fa45a05274442d6aed9d4f4dd1657483445294bd4f4051d10a9f4c94f93815d32599473127caf404855acd48ead626ab5a0d4f5263e4389f96a992748153e4f0d) (k 7 23 0x10122cb54dc107472055e559164d89988a4643ad611a34ad4a92948b26414db52f1ec9568c695a8f2439674c94a45a7cabc8cb99aa6e4d50d26ca294a9aa7e3b1f2cc3481ca3ea0a8d3f0dab910ab34e499156959aabe568fa4ed394a53f575414d51f2ae3a52c5c309163b9068f8e24d93e428fa8bc3d27)))))) (br 95 (br 83 (k 5 12 0x15940d3929498a153ea6a32ae877819169a94aa0cfc3f) (br 132 (k 1 0 0x103) (br 163 (k 6 15 0x243415748553d314e4f52e5494bd35a0932988c23ea9a9aa02ae8992829d28491214f54f94a02b8f90e8317d0186966cd2a444946529fac5) (k 7 19 0x4650d47c852947524238aa6a8a9b7950d9a34a653d4e4c51f5012e549044506b6a659a508995c91227cfa4290d0f54a5487d629032068696680a4288a2a7ea649fc748e88193e9922d9a7ed0440a228693e7d25ec10831f4b321532a4a033514f40b14cf6726a88a028e94a58d494c4f54a4fd404a54e5354750da0966a98551f5492a515304c54a5772151f2961e87)))) (br 98 (br 87 (k 7 21 0x26a89a925192643a7eb290b2134495514b5424a99f441164695644d505493d53d4c485409fa1ece5552943453d97a121dd4944d1faba420bad11851f1f509438a0c7e8e832a44a515409125ca8a236064aaae27a44a63294e52155547689528494940d3f53c9751d414254b0f) (k 7 24 0x4f6aeaea2f2929a60a4642a425192a8d141549465691aa513547c1d66aa0a928993b215755555ca5a391e2ae8ca9ab0aab3557d312e5499c95a8a9499e94626972479eb41465094552355d1f2a5032555551539294a6a8a8fa069ea4645ca61e9728a9e9fa0a7b34b54fd2aada82ae8c1b69733516b4d29e68a829fa94fd4f67246856cb99aa9b215153b3f54b55d3f2968e234a556a2b07)) (br 96 (k 6 14 0x669fa89a5247a025ac1cf51a2a15cd4f23d0355d355250d2d4f58b90d3f5012b60ea716a52a3a878b2af) (br 102 (br 83 (k 7 21 0x464a10599493ab34c4b2a2294c8409e5290a9ea3a224a94b0328e8e93256a46d13d48ca62a39ea4aa428689fe9e32ae8aa1390e498b63892ea8a8f57434534e593264a59aa3b1728e11aae9165ccd51351d214f8fe2d8be3794251e22989325694b07) (br 75 (k 6 12 0x2e488a8e485292063e89c1d1d48d414e5219493a40a3a4c94a3a921568575cc5c15b314e4a38b88590a025c92a8fa470f) (br 79 (br 139 (k 6 14 0x1292153941c7aa06b6a265086142ab48d1dc89ad4119023aa54468955aa5e439163f8f6518ee2fcd53f3647923469255075c5519a942545eaaba72b9) (k 7 18 0xee75234a1214953d4b32d51955d3927b2925287474d1bfada81a423192a2b946239063f90a26455d479aaca94a72952b413a0d6a378abcd53f4847f5c9164450f1f17d94a325990290a1a072469a5312cc3f17c7f2e48b214819a88fd3d5d2cd134a62307)) (k 3 3 0x404ad4bd35)))) (k 7 21 0x1a26723d574d529294a91352952968c1c52c3c2a91a4a923351f54144c952356d434ad21ad92fea4a628994621a524aa131f22c235154348b1bcd307274914f81b9164e9dc9323d3d48d035381f66a8fa953d5050d51cfd5794387ad4f511583a4697a128ba82115468fe26a7280aaa42cd5451bca5445b2b9)))))))))) (br 100 (br 139 (br 135 (br 142 (k 5 9 0x9f23d1b5ed4192a5e98a2a58a6ef52ac9893a5292abd) (br 138 (k 6 12 0x9b2af511a5465980fa9aa2ae87744553214b394936989b52b2149d534ad4852548d3f492ae9890a88aa695cbc2b91a52ad63493a3187ad44856bb2ebda5f37) (br 122 (k 7 17 0x62ab6a3b06b0d046bcbcb32f41f489566a29f2342baa335cbaaba4fac6a8d2656a39369195697c45375b42db41294954da8ec6a5e98947b8b2a3ca22a094a5cb128d1145592e9b94698d76a2428eaa48a6d049b5ec52d4cb92547d4bd7351e4f25) (k 7 17 0x16a4f97b29614ad3ed2b4bd390752f56b312e5374841dc8f5751140c9d55a362b6ab4f9af3f28d3127541445794858d10d112559a4593751d6f625315054d5a9728db68a7a06ab5cc9f23445accd1304ab8e6519563e8de38a566bad6a21365aa769211251b34a522c3491aa0a3cb9274206a6bdafe47ab6d706f2f1f64e126ab234a327420551a688dacd1a428fa5053a9762c94b1)))) (br 131 (br 138 (br 143 (k 6 12 0x57d6d55b2269d24b5295215c57709f25e9eb4aae96956a4cd4a8ac669aff2f0bb3329e312a32d6a2cd8b5a48b59a8ad53d8f3b) (br 151 (k 6 14 0x5531d331dcc320d3561cd3aeaaa5c90a6195aaca9a999519a8c79bcb5312d44b4de5698ea7aba9d16cb92b4c3052b5294aba8a62b38c36290b3b) (br 79 (k 6 15 0x6f3452a55abea69365690a61cb55305baa295104a5a4ca4276920f572418e331484afa9e6198e42956a696a8da92564b996a6335) (k 7 17 0xebea687e398ff2d039a54931dcde31936ab9569d2beb54d53157ca55fcb966eae1fe6e37a229990a4c57f9d93b4b5694c69e8d135aba36236769093a5689b31e6628e6f7718e99a76419663b922528931dd11214911a4a501b491328347b0c4c4b5544774cc87a4ae6aba7753)))) (br 150 (br 98 (k 7 22 0xb91fca691ea3244d31f47f25c8723d463b8b6488fa29eb721c772547d4d8975c8c669837a5c8f599261e53f5e529146b32b47d44a34ab4e457cb72cd3144cad44a72204692dc56acd3509ebd2e69e042b0ac6b9abe47ade7e8fd04234815349b1843f40cad272b356d2e16681a66975ba7e1f51e24546b10931fd22569562c5a64291ed3cbc2c4d12ccb91dd2e9795ac3) (br 94 (k 7 16 0x2769298a7e5c8ab4db124ea9aa3a769f1d44d9564ecbcb08c72cd8515652ca8c24ea9ac48ea8d1466091a9c9269798e28cc726c935cd3e56adc29d0453f12aaac2a4a7211b55d0a3b92a5ca8cc76253e9f98d97a8299a7735) (k 7 22 0x112b3274c12e43ab1c66e9ea6a66c2a7e479bc455e48518531598ea4e9463ea341363b91f2928c7f4a8c24491a1c93a638955ca7c555354ed56639132f15559a6ec3061cc5a93355918f554bc6d3a96668a3e4f88d4853926c8934cb14bd554450a5d57d28c27d2f216b25199a453452aad))) (br 154 (br 94 (k 5 14 0x2669c8ce4d96a8d93e8fabe979838d182baa428d8feada929ba9e5ba67294fc5ba768f8cec5) (k 7 21 0x53d5f4dd555bd1b2151f4bc755256d40c9daaf3f2069ca6e99881d6d375454d9fa9e263513055d8fa36a4ca42b84dae57b1f6a2aec44ab4cd374e52146eee9da7e1669fa9f2925d1b4cd3b1a5215451112eb9469214e53f9783f525374ed2f1a511295861035ae7e9cca45ad725596a4bab63eaaa6194b5110b1b2253ecd15b2e56daba6ea7a5e9f8ee998b525c7d8188d34e3e1c676c5)) (k 5 16 0x15f5451a4ba6e3fa9e99a7e9791e40ea261ca499c44d31a469c84b9)))) (br 125 (br 99 (br 94 (k 6 16 0x16aa791633aa6c1af294a4293a6c5311a8707aa348121d36b71bc20e529da2214fa8ad291a76674fd5f9aaaa9086d5ba569f24f1d) (br 102 (k 6 19 0x174cebfad6188f239a9e9c90a4a89e3fa6c98a9e428feaa8ce9ca921bc7f23d2a48acc690574c51aa4aa69c8d2b54749ba429c91e8eab4c3) (br 142 (k 5 16 0x1d90a4aab53527c69304b1baa2aacad6a9ab6b4b0a4aaba9a9364fbd56347d39) (br 86 (k 6 12 0x131234752048726c952dd3749d6d2a35153d534ad5b5552713e47e5676458a690a8d54c8b9bc5539) (k 7 20 0x11b1f5dd5340cc36253b49cb75240f49f8fa76156065b962a4cd46953446a224d4439625a91633a354957433adc7d1c47f4aa824a4831a56a43a77515047f445352244aadc852c53e9882e4b546c955d5847d30446cc4872dd5552536f54845c824acc831ad7754c9f26cd322d494dd1f214694aa9a1314f9364c89f23e3f51214bfa2d6b15))))) (br 102 (k 0 0 0x0) (br 91 (br 142 (k 5 12 0xae9be2a56962a3ac29acee6e92aaa98a829aa5e4795a60bd49aa4e56af539) (br 154 (k 6 13 0x7f2348d2057a7aa9aaea528ad3d390615ea728aa4a9f2c44a51a3a962a4a06618ee0c53e9795147ad4d3) (k 7 17 0x31245492e49d922919867f26d570832f58c49d295c65ea392a319034fad444ac64faa29b88d225472447f28d413064a25e61962518feaad445890246c9e5288bd4ad13b46986a998910cc349dea3b99c8f1e55734d11c685756b46aa69891f3b524f503ba74f55467698a7cde568a7cc5114dc5539))) (br 105 (k 5 13 0x26d1d3f9124aa945f186a2a3a7298a223ea9aa0a9e9fab5352c477) (br 78 (k 4 11 0x106ab53523475414852f494a52353f) (br 94 (k 6 14 0x832554697a349b4fc79254b91f523a88a34590b67345295547d20c6b0be36979369fcd52126abc9371d) (k 7 17 0x1f49fa068da93292c4a89e51b5116b1b5547f22ca394a8226c8523662588a8a8d3f9abd4429668d946618819ea4da5eaaca45c5477aa6a2363f515253b5a8a352c952103fa8c8554cc3244da2a33b2945acd51f4688da691655c548a90a456628d93697a8ea0a069fa429cab45295a97936459ea6196230e371d))))))) (br 129 (br 98 (k 7 21 0x14f47d271f40df3714d27495334c5575994a33a349d2b4ab0ab1bd2960c914947751aaf5318c28cb318e5a9a94a41ac4275255265a98922c89ea9a96a44e5a94a66c8d7c4316c671dc7f4c45d26cb516b3f46a721129ca675f19d2912d4e53655a533f48497a9848aa2b79466f24d620a648c94f51b5372b47a92ab51fd352f65eb7) (br 91 (br 146 (k 5 11 0x534b98fe4b9228d4fd5d0de559dd5b18c9f4da6e4fd12525694e49f4a92eb5) (k 7 15 0x17b2ad394fd2f1fd412cc9f09397aeaa692e469629fa824fab53124549af96237a4ea897aaaa5e9b8fe2ccbd2367e2fab646aa65893744aab5f4ec555123991a9b8fe3695b2f136488c2518fe4ba76aaa7c0452a5caaa44a8246a6e56cfe5aa898244a6f2f5d55b1fc48cfca34b4a8a7c9798bd4536be58a923993e97aba12539264734bc9f2549b4a57a9f897a7f312556b35)) (br 75 (k 6 19 0x4fa8246929b5a4a94a6299a348724d4107e33a7d661132d534835748b26c6728c9f588ea529335345d26d563ebd44688d54cb126d4f18cab10a9f3455596a4252ab457d665893e51ad49d) (br 99 (k 7 18 0xcee6afaaa7a9224aa7c7520c994dc339a5574aa9a48a62928bea091a4d932b33041f48d4992293a92398ba59a9e4fac44d9314a48525441bd513535550fa419329b4fa6ebd12a10a9f1851a88a429386316c834d93259ab4179624ca6218c9354c8324a9aa62a7b0f2f5fd36219661053eb5) (br 79 (br 154 (k 6 13 0x2c9549264a51c428ea2b91f52f0a89e48b1fc4928d9a44aad4f47c35d7d2f2953f55511a890a47d3194af4b10a4d7d554c59322ca394962b5) (k 7 23 0x1672904689274672268f90e36a5e53d7fc990ea3a5f2d5c5574fd292c5eaba8ca88a9a4eaaa5283d57244b34711668d52438a549d2964b510a7acc4aaf6a88fea7aac94c44ad2ff2d0fd214c4891bd9a529065aa5e45a6c4bc3f2355122c7f47d5b4fd5d948b92546f18cab1c4912c4bd274855553f22c9b15a4493a45cbe5a556735f)) (k 7 15 0x14d2719c3f2653f11aa7a7e9ca4ea52b5412d4b10ad49d493d4b54e535af8ee41883224772e5392d4ad2c63e5c91a49a764394acd1e4853d49d282a4a2290a72a7ab4833fa8c2b6b7a726f53d53bf9464390631a7e9b)))))) (br 136 (br 94 (k 7 22 0x26a991d44d1e49788d21c6d7a932ad1bd29051a3eaba9aadaba8fa8d5751d1b2ce5620d4722d555365297956555363ed45237a90a9080c263bd51aaa9321a94a5755721c494a97797d44852ad211f66a255135b65a4b53a9f2da15a4d947517aa4690a662b65a2e53ab7) (br 122 (br 91 (k 5 13 0x1634d4bd7559a825466a91a5e8aa76478fe519228d57453e4ea6a264ba46ad) (br 99 (k 6 12 0x25e8b1755d555155347f55c5459a4a92553c8b46acc08a3199d5d26c8b1c555a8a7c4ed4d18c8f4cea2535412152f4688accd5d4d92f1148d5364ead12aba82adb54d2448546a5e5366a4fabab1) (br 79 (k 6 17 0x6130cb92b44a4dac6cd54744d1f4bd3b4683b4a93609b2352a95acc8b30d2f668fa19a95534a3558bba767f5348d51d6d56d44b12444aea242abe948c39793715) (k 7 17 0x4d5292c48d04aa3c792646f318cd4da8213485184f28dd3c8f455335351a56c314551b244ad5554d4cc853f926b347c29333a096291a528aaac5252b2c6a24283191ab6a3d5b53e6aa3b0c5451642a9a8a91f56a369394a3f9464692236962173a7916499fc17ea2b1a2a99d7d66d7)))) (br 102 (k 7 18 0x2526193e8993aa513a26a929798653d491f43fcad776252f30c63a3eb7a5f41a88a7acc1cae49b2952f2764f252b41548d1fcb3a8ada26a522a28d245212544d2749b4be4aba9864950aa08eb2d2922d7256152b59d5b34c4aa8d491e44da8839b1d4f3ae252f21c591dd475753b4847f4cd914a44a90a9f4b55608fa88c2adada92a7d8f01293e95234a5a8a4296d3d6614a8f31c7d4bd8735) (br 86 (k 6 16 0x4f8aaab987950a52153ea9a4e61cec9b2dc30e924da3e55aa73329e9396e99a432f4598ebf90e418fe599864fa26d4a5eb691f2d1f541) (k 7 19 0x975b49126d5f1664f94653d2e91ae44baac5e65a94aa24badd330b7368ea34d244b9725191e13eaeaa2a69bc9b25c53cdec7957494cd6e9d30c23f8d5554f2ea45154311749529f5d1172f5249da883b9fd5349d46999a61a642a7d666d26c5d23ca7aac4d53e599129db0d2f0914f9464789a4b92a42b5292adac6a3e8d1569d8aa94b1))))) (br 154 (k 0 0 0x0) (br 138 (br 91 (k 7 15 0x9510298a528d12a9f4745253726502b48aa98aba13f2d315754748d37a444c51aaa972aea923a92a29ab8a349f23cde8ea5c46a4e27c672ac8637937554c325d492ac934c55da8ad4ad2624b23d271cc5b2355a5a9724892613f492354f4752a2d66e1b47527c6b5c4b9575492b4b52548f4bb1c2565a9895a2065e46a3a9b) (br 98 (k 4 12 0x25a52aa22caba44b0ca32b499a35314dd1f) (br 147 (k 5 9 0x16a529a5579da6694a344ac753154d4f0ad63a3699b0f2f) (br 77 (k 5 13 0x1334d2a35d205235c4950ad4f8ea5aa7c751e48b28ea64794abbade99d251f) (k 7 20 0x4f98e8fab4952652329459ccd3705a63ae415a9f5de9294912bdaea9ba3aa6a8cab4bc56d37294712e4912d46da68f2137b8d34b947d69566da98a341bd354f10c2d47c6f4a53136a92328f2be88a34861ced2f2ad4a0a222a7c8f4bd2a224ab2e4794b4e216a568b2618dabaae2b6ced25322bcae292adab3ae74d25c569ae8d9473715b854c51b51))))) (br 142 (k 5 15 0x48ade3e97ab5ad565993047d554854dc950bd2dd2526d2f6394b3f2ad470176398252a5f33) (br 146 (k 6 15 0x692a29d44912152709517589526a2b513ea35b4a521c5049fa8aac8130444a7e11f51a6a9260811a34ab1dcb930549544c4a565ab7) (br 150 (k 7 21 0x7727cc130aad54c93a8a6e429029fab2a68da53d2f56d3f54c93938498c727565726093e3882cafe49b1abc92ba521c7d205573052922536c712a1dc9f21cc123d36ab314c390e3a95a31a6e499360d2810d69f14c954dc934b9563b894a547122445624c51dc6d27c8d48844a549f1dcc5518ab26d82b7) (k 6 12 0x15f51d3747d4f1e4a558cab27c4f851a7e828fa8e9ba5e56ca0a9aa9a5eb529ab163a82978ee9ba35492ac9525cb15bd44bf98f33))))))))))) (br 145 (br 135 (br 107 (k 5 17 0x22a9d2b47d558d238a4e46a3ad124d2b09b1c52927a4e956a2c95394c52768a9ab52e4f5304b1) (k 7 22 0x7b18c7f254812c4bb21cad062a2c7d3347f2652e658955dc8425d3a25d8a348771253d8aea0a36971a56a529454fd5a8e91a429494c5454555f47596d12f455cab1fe7e9292a40a3a5da22499967a877528b999c93254ad5edb55f21c8b46d3629b3f4c58d345494f49332c9d1a2bd2b6a2a38bd545154a49546a7d27)) (br 107 (k 6 21 0x2551b2c54f265492d5359fa7c5ab1c8ea6b2108da7d211d53347d49668ea4aa428e90a46a4e69b1d2d1f52b4555a4b5624cd563b9155296f113d4d1) (br 141 (k 0 0 0x0) (br 99 (br 136 (k 7 21 0xb71434aa9a959064d9a6a0a4e0552f475454852745ad6afa7a4fa569da86ab96e61d254d8aa2613e999872f49d2b96ab4bb5d5250354d84be8a8fa4a26a644ca7d72479864bd5f59d534ed71264954ad214752d535470afd2543a2a5a8ec9d5acd0b9a2cb74ccfb2651fa291a266ea2b49f4acfb47cb74752abd) (k 7 19 0x11e8d5a9376d2934d5d53d4744ad3d8fa42a9a9aad16a92a7c4854955c7d0a4a15163e9276193ea0cb4995692692849c7d51e5aad55d4d30cbb27d511a4934959a27a56c556a4b43f4d4bb1f67e4a89e3f90e1f65eafaae5ba6c9314f3da969786716f3f24c8b1863a3690aa8a64215359fa5aabaa25b92aa38e29f2d57b01)) (k 7 22 0x112a5a5f1544ccb0974dd1d4bd6f8aa553f4b44ccd54130c4ab14b53d43ba66aba9e43a9298aa296a829ec05113165e3d92f44c99594c54e9825a95abd4942a269c565698a7296a26928639f9a22d66a2271d525414b4c33d5254d4b54556e9f))))) (br 142 (br 135 (k 7 19 0x273394c5a265a7aadd7d4b4fc7735c934840fa9f5ad5d4fedaaf90e4bd4c254a55193a3d8ee65a4a5898290d1c4fcbd372fc22245aad37486a68f92568a7e9793d274a352d7a65d0c24d21a9996afa5e6897a58a3f27) (br 137 (k 6 19 0x27d454552d4cd11494d725d214ac97265252144722c7d35c834f90eb791e9793f6993666b1c9fc7cd1) (br 125 (k 7 28 0x1fd352765552d6111d5b1c48d2046d1e53d5957a56922a2a4a9a9eab7304d34e51b18690a5e92a6a7a8276b6a5ac33b4d4bd49539304f55b917273441e49f516229c85b9ea56cecbf30d59404792c64e4d916c712a34a0248906459823b9765897a1465d93aaca72950debd4d4ad5b9ea9794a8dcdc26e8a4ea969285b4959da8e45936ad494bb2c58e5fa6e939a260a731f) (br 104 (k 0 0 0x0) (br 128 (k 6 17 0x27e979467f494d350c8d1661673b4d4a35f9214d4c34956e6598e26cc7304a32ceaa4a95ab722c5553a5191656afc7d2957b275945998293a5e4fd2725ca35ad5d4849f5f98649c6cab) (k 7 18 0x12f459864bab4bb28c992fd272acb72cc26a9f2fe36a292b99a4a2349f34cbf6393a57c6397a90a36485ae6993b2b4965e4d9565b82f495aaa83531f5454cd214d41fccb23d5335e823e92a45a672b19a52996c317e5ba9a4ec964e5753d49d33163a2a7aa0a6665a4e5fcd423996a293e4aaf53ba192e939a631ada9e945a393ea59262c49f18d6d49cbf24d1634c8ba0b1d258fc453f)))))) (br 136 (br 94 (br 91 (k 6 14 0x3ed07358c23fa7c631cc871dc30a6c9320e9901fc9c9f1dd03574de4c9f65fa8c15d2f1d52a65a5a7a8829eaec12a819be5a7d996999329d) (br 99 (k 7 14 0x97cd46d556a242af2991e52d4f44b51630a7a22d364cab5292ec033a34995c9966aaa95a11697ae4ad5749b55d134a5ea968048f25f9263fb34ad3ed0a0e294893353d44693642bed135e52d41d2a9f) (br 131 (k 5 17 0x23f3d4d52f274950babd91a51cb4a7cb51358c9b4bd4994af29ea824e932a6aaa52a7d27) (k 7 19 0xaa8cf4f546c9d0fe979964aa9f2b4842ba97bd545266a24693642823aeca891a9ea8c61077a8a9e7f28e9799637a82672143ec6151c6e6a0f6cb2b485294f52ac674593b1f4b46456d9aa1c7b52aa6a7956a6a7a598854fa1e132428ff1f51a5a10a4c8c6568ce3bc7c59d5621c6b4fcbd4f459554e84c93a96a9ecd22cad28e4ebf)))) (br 122 (br 99 (k 7 16 0x27cad28f4f34d4b55c8d56a6a4892624d66185625dcac9b12a9795a95a9699c4c1b4612348534c8b4f97e4f55d5884f90f2f52d4718c7da82a1ced5b1f12ea7a663d97e2356266a5e4d8a0a56589848925c87234955c55a2b51727) (k 7 27 0x4bc67214b11cc8f1fc6d54d3b28c4a52a419f46d195912fcb92c4a52156d22d3d34e3e2fe3646a7cc32dd4b49d4d04695ab73351b24e4e4595649c5fd4c9f57c8f1fd1b879f661acc2eea2ab9328da8e698a0a4b5146c994cdaea9a4e458189964a972b88de7da4a4ca36458ee58a7d4b50e1e22ad32e4b132e5e61cad13)) (br 102 (br 97 (k 4 8 0x24a9aa5ab315ab2b1cbb27cab13e5694b07) (br 79 (k 7 20 0x17594b1a909663094b074f5254ac8b12a3394a90a8b1f12b4d525484ab2163e818952952183885114bb254a5979fd1346d0f096c1d25294d74f65e214954955d24d212acb5cd4a58f9254bd1f87a369b2744d4fa37916044d74ca368793a1af251bc9746d0759a34a29561aa5aa691a94ad68da6aa9a56528611bd66d3) (br 99 (k 6 18 0x5f8de93a264dcbd1f25e5e39a263d8ee37a4ea08ea26a56a6a4d3296a7ab924ea39f64597e83a9eb313d9dac6969164d89b2652744e5ead) (k 7 16 0x59d36ab4ec9328c7f4bc8f49c8d25254e9eb38eeb79518f91eab1563c8ff2f83a3693cd44bcac97a5a8795a5191a9392526dae154914b4472747f18ca35fc0c0529ea369593a4795a94afc9b978a897e9e94b2f57d2b8f92e93a2c5064e7da1e839334954140cfb2fd564583391eaec3d1b3ed26b3)))) (br 86 (k 7 18 0x4be86558c2aea7a9daa695ccd551ae959268b41c69a8a41a26aba0eae9f4c349c11ad326d2d6391b59a56234d34ac9f254698ceb5a3e16f452e65ea994d4f88795b1c9d4ca3e879369690aa2a36a993241a7c6b98e41a1e5fa5a93cbd332cc90aad160b924d07296764d956b2c7cb754cbf46d0f7d82ac9d3d13e95a5e45a92c72958715) (br 82 (k 7 15 0x17f2b30d073ec9722cd34f93ba9a1e93a66979866d1162a9a699a0e61a4f4d13322d6661a343ba744fa5e9da8e55a6a22e3e9391e388fe318fa9a9462289e6b93e4bc0d7e08a6b95645c3cd31fd6b40d3b23d275998725) (k 7 14 0x8d2acd323d2741c9b2ecb74f91a26996879ae518c722d1b35d4f43d662a73b6245543c9f23d327da675d4b5764e92e09d4d91e9d93f214b4a8cd55631c975249d58c4e88a4698e96ccc9f2da4693e991532352e97a669293a4cc9c1991a3493afb5ba54c3)))))) (br 135 (br 138 (k 5 15 0x12b5247f49c87599164a93e3daca6ba5e55936935ac8513e98a5e8d16acb) (br 146 (k 7 23 0x3453f40cc135c8f47ccb2bb5764d7b5ac7b61c9353ea645a36659ae4792ecba6c7f2fd2b4bc8f9265754d22cb3304a335e06959a22d47d26d3123d6b4bd1aa49975115659a8e6891a8d97e9fa5647996294bf2365ec5) (k 7 20 0xd14854d52565574b32c53f4acbf23ccb262a4a26a3cbcbd1761315a8fa32a352f514bb1fd1b22d3e9397e2a63e97655a5cbd12ebf1fc8f2572f32d8b3d35c8392e519ae10b0747c779f8f21f4ce52a369f2a68711b4c55b5eafe49a072f254d725d36a3828d1b4f90eb323c9935c891f4954bd1a51d2f9397ecd))) (br 138 (k 7 21 0x5aa4c9b53c8522ca31dcbb2aca527c16a2dd449119cc555e768d9a661a5cd335d2131cbb2dc8f1dc7f26a89a369f18f2f36852956b1a4d5327d4353d2f4869a2d49f34c770439da9a5ae6e61a66a1a9f354bc2d54da8aea69b1d21468b31339a976438ee2ada249a552f27d4996c1d2b2fc14fa9ace4e6b9168d93e61a5e1515c48963ad4b354cbb3165655bd4cb) (br 131 (br 150 (k 7 12 0x4b9229d9bc58c0ca32ec8f956d112e93a764891a589f425e42c328299a5e2eca35b98e03568aea2d1049b5053e4bcc727d3b49cfabd6549aab68da7e9ba769787b1fd0a3eaa25da7d2f4ee9e31a06a1aa2ab2ccc72353b99aea12eb32ad86cd) (br 158 (k 6 12 0x1310c34891a51846a7cab54d6acd2dcb124c9f235438f98e9da5eaf96e2cc834ec7d9389b8daf45eabe8fa5ea9a7e5896ac5) (k 7 16 0xc725d2149cc323cd3063a4cbb9da5d1b20d65574776193609bb6c7d5b40d535553e1dd5657d3f53d6ea493fa6840e3eab2ccc70a3cfd515263eaaaea8daa69f4dc135662f976418ee4fa4260956c3668b353d3f2dcc34844798642a7e5aa623f96e8d23e8da7e589f54d40d8a47d75574c118f3f1319faaea6ababaaa6aca92aaabe9f03ed5daf99aa34fa663ec6d7b35))) (br 137 (k 7 20 0x2d53646a9692a5b03007e9f47d717ad44b149d553068e4784abd44991f271c48727c9b2ee5e69b1cc51469ba964fad52a4c8da3a90e5d8e64092f23d8e69a5a2a29b922f54b5335ac6296aafa929b98296cbc9f81a0290adc92a5a58a42559a2d7) (k 7 26 0x1011f49f4fcab4bd2b09f4bcab81b342456ec50797daf2aea96c3895969164b89ba096aa48976583d52d588e2c728cbb0a34c6a2b892e2194a5aa7f6b654cd5766a4694196a9258a7ccba3a8606725c893890a48a7cb5334551fc9b50d5662a4a2baa09f69f2c5375248b304a2ad4cb50d252944ad6ba8a8658afcc597c7c2fcc134e8e93986808a36b92f1b))))))))) (br 136 (br 97 (br 131 (br 138 (k 6 11 0x97ca40fcd54349d5523cbb4ed4355517a795ea893e2a2832ad43978a6aaaadadd6b2ad439688f4bd7f4b64ead) (br 102 (k 6 16 0x339064793e9da5ea4a1a4be32baa14bb0992cce29097aa1d142ee6697a94ad085294a756aea9497a96c9c2ed4e4796606b2d46571635514f5214bd3e45a4f35) (k 7 22 0xb396a4eb8a142a74593a8ea195e4f9569da2ebf9722d942539265793e43902b7214832ac45d0a9da34b33072796ab53515a5496e8c93e5d95ea54a450e7a99a528ba5e968a3cb5615a57527d1a528bb27cbdcb5215789ab7a92b9aaab8a7a999764c94a94a0c8b13eb32e66a56cad61cd92964ebd))) (br 139 (br 151 (k 6 19 0x2ab3b595af4cd49335254d52d53c1068b1f54f2acfb5248d53d5a528864caa5ea6ca4a428a166824932a48baa9099418c2bd31cd9454cd9aa5a9f2451949c3edea96a6a93a666ca2ab7) (br 79 (br 140 (k 2 2 0x42cb523) (br 91 (k 4 11 0x12392aba9a8c67d92ea51b30d1eaad4a52d) (br 84 (k 6 12 0xa8b02aacecbd5055aaea9a5eacaf5365159a95691a8214fa8a955d92d5d0d48448efeaeacea7a566c8a5a0aca9082ea94bd3651567e6b1b) (k 7 18 0x13b9294acd2b4d92f50d4244ad2920dea5ea1a8a95a52a3646d164b9b215a5ea1b2b364cd48d9329d2922b2d264a7c94fe17af5294d94b4e35116f53c8b528ca1c8fa8a9326ca5a4955b1cd6725d3ba89168d4b50d4aca55247f46d9a4a4cd65cc72947f5557b35)))) (br 71 (k 6 14 0x4ba3549574a595a5a3eac4cd2929d962b2a449dd55152dc488a78fe31adaaaa93510baaa8f3276394a4b50d295093d56ead) (k 7 22 0x494c74368e56ae28d33a928a8679394a1faaa548f69aa9c8b10d334b33389e2357250879548cd48a2aaa94a9724248a5a58c794b55a1fadc949b284aaa5c9ea5ea5a2a25bccd3b4852322cab434fb53d5546c46cb55a9a81e51a31a5242aaaa49222837f5652552457535529490a3c8c683529b23da5a66a5cad19e567f)))) (br 147 (br 91 (k 4 9 0x294a4accc78a9539691e2a61a52ab529) (br 99 (k 6 18 0x914a4515352d53aa295b34a955453906abaf52f2e5152a2cca2a9690a96962aa9223290a832352b455415b43ca9b4947aa660d4154d2d4ad55a7a8e5265ead) (k 7 17 0x2f4795457f46c5d55186a5a56a429a9fc568ad2a69a908b394a6a5e9321fd3c27a3ca28a294945245422c94753a6a4184b51643cac5c516a78c74933545099459032113240c34b929c16824692874854d20cb929e2aa3a5ea95683faa2a9c351521a8d8f2a94a52f528ad48471106a95c4b31561a8e95a5ca5299334154a986ab6a495aa74b44ad492e6aa6694e94a8e54902a11064295a8ea957abf))) (br 151 (br 91 (k 3 4 0xad4b4c758d29) (br 99 (k 5 17 0x832b4a12c57a23d1a4cd44cd2142e57a6691335495214751529295a2a92a3b2318d19) (br 145 (k 0 0 0x0) (br 87 (k 7 20 0x1622886321d1a329325f956aaaa549174548831c4d959d553ba8aa49628ea9467046d1d524ca8645a2aa2a7a8eab52d1451dd06558dea5ab633a7cbf69c8d29499a890a8e88b02ecad3d5852d525552153e5891652a0d459a91d2b53d4b4ab2355ba1a9ebd) (k 6 16 0x2b4914955552d4729692cad2d29495a4a7a8e252a2a3fd44a89ea4598cb9454814f9122568b5889f528fe55a5b35135669eb1909f9a89f264b17a8f552912b2a8a106872255a489218aa4aa9))))) (k 6 24 0x545352a55750ca1ad254a42a0ade9ea345321437d0cad1ed4f7a94386a5a8e99a2f50d1eccd2cd4f9aa4b2b057332dca7086d3d7b52c9f55d0a5baa214dbb55e8a92a1323))))) (br 94 (br 101 (br 135 (k 5 12 0x4dabf3d28f2f2552922d4b57e46a3aa29492a48e4e81a9d2b50c2654349c7f97a3e33aeabf) (br 143 (k 7 15 0x23aa3a824d916a7a47458e9763c8ae3d97258a4ea3a9694a9e9507f4747321c8126c794c8ce239173521a8e8c4a434115f45a964a8cf5d1be8a147a8d74b5d051b01e41a3a90a2d4f19c6f9aa7c28aa18e952a381e99aa2cd4a94753e5193abf) (br 147 (k 6 15 0x25e3ca8a991425c937332a52d53c1fd320caa08f2a8a652d22d334e952a7afca307f53e465faaaad8ae49a06a714b3fa2681ab63ca9c1fd2f52eaa46a64954cd3a9aaa29498eb7) (k 7 20 0x4c92a33a1c7711aa72a49320ca0932aaa8a539529a86f8187a9e48757563476269f2fc9ea9ea58a97a99a9691d1d54b4cd4753d2d9aa8a89a9e95a8e38976b1aa24191aa124d4110e1e4873f91a5892a9f116a091a7aa6c1dd138e9069915122e5735132a9639135555b29f3d13af527b1d264a94d56f2f)))) (br 102 (br 79 (br 154 (k 6 15 0x256c70832e46f29549a894f9091d45c7c37a8aa5a42ae93245c1c41a9d1b28ea8aeaa08df1f4b50740d2f46d2b4692f3f94b17) (k 7 18 0x21d1747445efe95a3b2d0de9d2149922c83a9c4a52fb18ce8da5a8ba824bc8322d1b4c94a9b13207af52746f2649598e9528d578fa5a52850a5e3e9564dbd5232962e8d94f5151c3a936458fa32973754bca1264a3afadaae88b8ce51b0a28a5f2d4852aa891f43d5b4852f46d2b264a37aa34bf)) (br 95 (k 6 15 0xe4418eaa6a3a268fea514a7aa5e96c9c7f43a9e9d22c8e9167aa84b328ca72869788ecbc7d28c7b4ed33a38fe53a06ab09ea828fa4ef5534a55151ba18af0f) (k 7 16 0x3c976fb4cd632649a93696a8cb322d1749c516422834353d5f5247b46e461e65251c755b46ca9a935f504671fcc3c3c45d3e4e9a90eb7907352747f58c8b26c8d5dd27839754352d534732d2a695690abaa884749e6a8199cc4a4e2ca5242a370f4cc7f8ba9d2b1235d8de8ba8e45a568e8f28322d173ec9918d4554c6f57c9b0371d53cbb508ea49aae3baa233a8639d1c8b26c831fcbb41d4ec7))) (br 108 (br 139 (k 6 22 0xa71d45b20d214ccfa4590e4eab25c8aa938fe97a54a9214b729410b4f1dc834bd1f4347f4ac952953e5bcd50f) (br 135 (k 5 12 0x97d558548d1fa19523d8f23694ea793e25291d4d034ad2f42abb3d1d495) (br 147 (k 6 18 0x11d26d323aa8254a8a999724694a9aadc9520d1f03dcec7f2dcb3bba86a9c345d56d32a0a5aa7a5ebf05bab48324c951fc8d8682a91ab711c9346d235052d8e94a9aa9d2b) (br 131 (k 6 14 0x147a291690a973daf96ea0a8a3f955a19064d9172d44c196baa0c7c5bccc379435148d968ea42cbca5) (k 7 18 0x2875551d3d4acab5c95240ac64d93e4c90ea2917352951d1674bd472e48b4ae6a56a3a8683aa8b0d4bd5d504a528e8d94a45936979471dc7f22c6d4f572abcd44dc753e91c7cb313e3aa8a94aa2aea822365cd1d2b4ce6a4d63a554aaa8eaf90f3d2651d08b5c90f3597afc4ce3a5f93e81a7a9aadca7))))) (br 142 (k 6 16 0x48d3d5044ad14bf20c9b2c73550d1337cad3e3b9425f8c64994e5d646578938fa26a2891a547344c932bd6f471629a936b195eaa93e5ba5a41a269ecbc2891fba936a2916a0a5b27) (br 122 (br 147 (k 5 16 0x26c7f4bd53a8aeaa3c5d4352d411bcbf29d4f2dc7507b8ba5e5f9068b) (br 139 (k 7 17 0x21c552854d46aaa548ff2b22c56aaa89aae588a74129cb7095a3ca49b2ba29aae439625752a4dcd4284a9aab1a23b5e8fa6a1548b2c4a92369f2f13b5b9065494f9a93697c841eca7bfaa6a4a5e47ec65465645a8e14cdf33) (k 7 22 0x315753e438ee418a65695ea0a4254aae49a972b514a714fa896e9095313257332425fa6a5d93689858d4545504bf135256a2468ce90aba9f2ecaf2a29b7da86a5a671f22c2be5646a7a5f817cad6752521574811dd432dcbfa0ac6569524d856906389364ad452113ebf4591f4d6672f))) (br 154 (k 7 18 0x4dd4439214812a47558d410ce5d8c6238eab5ac53d2fc58e2e9e976a714e8f91f1fc952bd06459362549b1bca75d883a154b4b5552c53f6d0ca9f2c63ea9a5e99916498de3b9494ecfb4197e3ed4f4be8ea094e93d1449c49d1d333a97e4caa257a3e1271f554fb4f5074183fd54714f475234792a65645c8b484a2c7d5729c8188d22c8352d2f506c6958e2a6d450725e8194f3d2c53eb9) (br 158 (k 6 13 0xafcbcaf55d471bc9329c9f2468fa4295a5251eda5db03752dd511239795e5b8de58d1f3ecb71bc419535d4853e3ee8e4994f451067d94f55) (br 150 (k 7 20 0x5e48351c931fd2b27c5b0bc492bc931bd72b68a7cbca7ca942438e25d93e15e33a34bb27d6217657a264193f6d94a54750a3ae441434ea4a89558ab294dd4539369789593ea9ae4a12272f3a94720c9f5655d4bc5994897c9caf27d63550c8d9d615552153e5e53caf21527a39557da0e064a749d479488b29d4141d3358cbb24c9f51d6345) (k 7 16 0xb5d446125693ad75521475525815558d614ada8a9a3a90a4dc5c81a9c8b12baad0d3350453e66bda069dad6baac690abe5f95e83838953414cc9b284b150e3e2467b2dd6750ca153c6f5d48b24e4f45))))))))) (br 102 (k 0 0 0x0) (br 88 (br 122 (br 101 (k 6 16 0x95a1d635154b2a52b97a76a09263193ea2952c725eb729cbf48c54916a09516388b959464ec9d0928f0f) (br 78 (k 0 0 0x0) (br 99 (br 147 (k 5 16 0x4ac4494ea7a6a554696e97b1a2548d35d3b29d534bd5b515551d244851d4a9a5e8f97ea1a528b) (k 7 23 0x11d0126be509063395e56a1c85a39264fa972b464a8a1a42a8a26656a3afb5054352c46c26765c8a94995e5053e94c7ca725299a9e4fa3f132dc8b12aa4a26a8a8256935545574686f5b9532f0912ea525b98747d0953d5fb6a8253a1ad755c9da669a94ea092683151a6a132b07b8d25c8b252912a32f4693eaa844e674d1749f47d0d4bda53a90d18d0a2da40c7d5f2454f4ad2f434b72155b17)) (k 6 18 0x20c81424424994bd522a8de57a531b54d0f49ca593a6aa0a863aa8ab1a122350950d4127e4656a7aaea3a9795eb74ac544af425539aa3a9183148d2b54936879663796ebb)))) (br 142 (k 7 18 0xa5a3e84a865d9966ba672b29c8d49c364d3234d78f94e8d8ded332c6723d1b47cbf5d5352148b939770d21a435ae8c91a4592e53a4e5ba544697d674d4a75048b93a565d92a4793e499567dacc30e6bd1d2722d1a1458fb4c8723445a548f2dca1a569ecbca72a64a91e9694f2756b1d0f) (br 135 (k 0 0 0x0) (br 134 (br 101 (k 5 12 0x4aa6a8d2fd3245a86b2a7a3aa924ee66a088d9a89fa2c7c48d1e8f97f27) (br 99 (k 6 17 0x2d16a245c9c9f08baca66a294e41a762fd22d32a269a5a8b922b706f266ca538c24595eb688bb4c8b2bd1323d0a8d4d4690864895aa8c5c995b906498de33a3e4f95e3094e565814691695) (k 7 14 0x25a93a669a8ce95c5cab515072aa3793e9a91a578812b535478f64091a5392237a94378eaa4952a293246a5496abdaeb747c99891d3c831bd6f41caf465ae6b936a1a55412946f4ac8f2be3e4f93abb040cd34adae93a94ad4386ba06834b45f4f86995b2727d415b9165594ebf))) (k 7 22 0x206b727ca32568389145c755ba4e46a5c812153b28ab3284a722e9e41883a551348c835152b2152722ca74791311d2352c83978a14fb1c3ed0740c8f44d2f639365990695956bb13e958fa53a8ad9050922a6ace8b5149729c8b9f69f6396624f552054720d7f95b4c9394eadabe8193e9daaa8d95595956bf))))) (br 108 (k 7 22 0x12113532caf4853253a5a474a7205331ec8eaa6adced8d17f47aaad296aa32553c8d41d2327d174e9770d514b94549992714ead91b0d1155296a821d53e3084d91e995dd414b50727c7f4f56697965516065862ead1a65da4ea5a8aaaa869a88f53c34d4f6b8eab1a82978d734d4725c9b4f976919b45c9523a936479029d9295a8e95ea5) (br 101 (k 6 26 0x2749f4f45493a4da83275456323caf2652f27d232ee4a9e8de53bd55d4b53540c28e7593c34614251d) (br 99 (br 86 (k 7 21 0x5c93eac862752355d28445224912056d09f8b8af46a76408ea95424ca91e5793eafa5e89a9a2e509564a13ad5451d2f63cea50a434549c5257754e66908d34b53b554994862e4ce46a191753d2d9395e12d4ac1c8f21d234f65f1504accca6229424893e4692349d212453257c344f95e97a271d2763a8a09039b11db518d0d44c972bf275362ea1a3a4edf657a12f5) (k 6 19 0x8ba0e7da4246a669196622ae48103f35465218ba8a89a82a19429385597aba5da529ebd4992a246c351d)) (br 107 (br 92 (k 5 9 0x11b175252157491235528193e5788aad11a6994e378ea56a9499) (br 86 (k 7 19 0x2823fb4d5158d5d4bd21264811d54d1fd524f93691a83172ec526a27a976489a6819232452124c671fe268386b1ee4e49d332449b8bc350909ba7b1e93a5e528f6469334ed498b9664fc544487b48a2a434eaa09a65991a5fa5e4fcb497a1a939663fa131d12aafa9284a06af) (k 7 17 0x2eea9a9e36a5e4d27c26a3475132438b63b8fe3a922578bf23c7f53d0749d1752852a3d4f1e448a647f2bd1a4fa430d4245949f2552f2254a3aa4e0a6578f293c1d2546a43154f49f59577236a23aa2a4ca4269a8aa18d39188d97855c5d43576129e95ef5))) (k 7 15 0x9d1648d23c2769246a6aa2a7a50a2b2f22b1741c4ec3483a8297c1caf4bc2064ef544d3d90a3a9688aabea9a5b2759814e663dc9c7f2be1a8493e26697c541fe6696a76aaa4f0d51e2ead013a757aa2a46a832f41c56c5c46cd55252966b9))))))))) (br 97 (br 139 (br 131 (br 154 (br 79 (k 6 13 0xa95555b536ae1d551456762ceca5b692b5047ad4a92ce7607e92b2c34874852d1565a94a598ee9da92cd2b6908e24598e54b3a97aaabd) (k 7 22 0x10999aae3c9f6afa36439828f4bd3f484c54b4bd015294772a9525ba9d4f0bd9fa9e52a5ebba77371329791243a92b99565394a4b91e96a0c96a929d9068d8cd2d48b2f4b931cb79fade55cb73155999a5f39234ada72b097a7da62b68ad9d4bda7a76528ce3b86097a27b0652a9e7e5990747)) (br 138 (k 6 17 0x56c5b5c4ab2b69a9d9062a6ab2f25f335242d9b2c0a1252a9337485314b45f4992dd592851aaaa5a68ca453d2f4c5372e48948afac5) (k 7 16 0x2d4a51d53355539485492f48116a47b14ad0911b5095ba92a8887aa916b69594284b91eb10674baac478f2ad2e58a14e9f4dd5527f4752539174ad6688531c87584409563b90e68a8f6d20cc55557b2d2a4a888ebd8b6234b75545cd6e63cfd472f48599a3238b1ab0a94b117ca752485564d92f672afa9e2f48f58eb2c2abab0a828d4e4acc6549545553365b0d))) (br 132 (br 98 (k 4 10 0x23ebaaf8b246a8e488eaa988d51e5a97) (br 142 (k 6 15 0x9d93f3528559575415842867e3c8fe4b9354fa825ba76a51432b4dd154b55f3055356d3f96a1a9591e49942429564f906ad) (br 150 (k 6 16 0x1d447a7eb12acb319c97304851b48b589668d534b74dd494e56551c6d58a847f11a50abab92449f34411e3ca34c122dea32922246aa42ab515) (br 138 (k 6 23 0xa9234c72dc2aab896f4d86aae2b69333041d4676a4cac2a67632966368ea48a92529164986e319a2ad25cbdd555b3f96a50cdd311494fb165ca56aeb0a98adab9a6f35) (br 154 (k 7 17 0x12f471fc9f4ac23d2e5b91a9193ea3a7e9d98295a944acfea9304b122cb38da9ac996e33aae55d4d48d3719d5d31cb72cc8b9f8b491ab1478ab9d565544b711ab95748f4fbd456d6d20c855951e9b9379f97229a775a55f2e48d2156d5953eb5) (k 7 14 0x1e96f495b5859f90a8cabf235555b0755a8fea0a922a5515055f46547528295694942ccc4ce9aa090aacabeb694ea4ce4282aaa7e772b051d2e63c3559526665b89f5b55f6340c67e9992ea0d26464fc8b5446396e4ba8eaf8eb419b82fa8d2c6a260d065648d334fd4d575378c88d2d5371fd5d54456d05492153f30662f5)))))) (br 134 (br 91 (k 7 16 0x4652d4549f8bea893e4b8fea72cca1575334d5155491e928a160a35554e425d12499224fd514789fa3c9724d3e60ad40b75551d3929d1d9f9824ba942a51d4ccbe93a72a4902489265386d1fc9124ca79694aad) (br 79 (br 141 (k 7 17 0x2f4ad12ea096a8aa4a8d03d5aac2b295a3f912689326c92e66d4448c87554fead92eafa56a934a8321c4722d555e91e3194a598ca2bf5b3453b4fd4766d5222c5bd3f38932831f4675a8f53452e66a4735) (k 7 16 0x38ce5154ec2728b58506a9cfc5047562485494cd2d5491a67f230655b57a4ba332d46a4653a2a42aaa968ea92902a4a3a9c91d4e5654b6323455b48e6a670ab61d5f1de7e2d46d1c49936493a8a468a95a1b2b5214a546a5a8f)) (br 75 (k 7 19 0x751c4851f4d1334b54e4d95252d22cab2cc5364c3468ea495255a9aaaa729a8a611a52a9d35279434f20c9aa4ea8a929694258822c6d1dceaa89323e8ab35245413d56a918a4ccd6549434cd449cea92aa277505234acf5528298f668cad252cca546a3c9aa5691a0c8929c7d2454f346364790a8e8aa9c99a6ca5a7f) (br 83 (k 7 19 0x236adc9d7b54541554a957d350cd345559aa469695a9cc6c3f0ac7b31ebe5597c831392952d1fb46c597b26a528fd33d78a3c9d414956d545354664611a92982a8a6a2f99d560acf6afcfc93a72c7a9a9999326a46a5a5694a489031b26a9faa2b8a7248ccebe339331ec772957b55891919fc609b2668b2568d946a6a4289306d5295ac13647f245061a2a52c51d2b48d5595124ca11c51950535236468f) (k 7 17 0x9597c8348c26a83344ad1c4b321cbe48cfe9917f9fabe59a9ea95248ea44a124c20d32428cd23542a4bd44753d5f22d5515518d06afad4750c6854cd494e49117d622c64611c234914e54242aca8ea8299a0d235255a8f))))) (br 125 (br 79 (br 94 (k 6 21 0x1474696a41932afa369da5e91aba2ebd493484d92140ad0ab4abaa896a63a7e97cd4a55540fb2f9aa46a395652afea92431d) (k 7 18 0x2ad1a3aa655117f0799ab6497564b74551ab91f451d4f8da923cb1a8aafeaaaa25baa55d11ea8cd51551c47ade9a4992242a36549353eaba3646911f35465292dc93214772627aa2a49a4aaec6d1ab51254d48f21491234799f8a3aaaae952a7a92f54e454ad2aaa93255063646e2a5ba940ea9aa5eaca35555ca5242cb51d0671e4b74690e47a46409064c96a499524294aad)) (br 151 (k 3 3 0x1eb1d4d52d) (br 159 (k 7 20 0xcd285394b4f50eaa92447f12d46a4e9196aaaa8ea895266932ad142bd09e13e8eaea9a6091e3f899aaa46afd5d21535494dd271ed1b5fcc148d555e8aa89ea49434723d9a48a7224f2d48ca94e4cd568bd52a9cc5) (br 71 (k 7 17 0x12b60cb34a54f96aa2b1276a126442a5648a729da9250982cd45420d2e5b982399228ca4658e72a795753e562467635a9431c632ad5b2447320d2e5ba7258ad54d485519696a7a8b258abe95a822a32d2d5553d5414190a9c94a498279eac72dd4ead) (k 7 20 0x11d334c514e5b952a48c549cb7ada4663ae615ab34e4b91ea96a2ab7314832ae76454a6a4ea8d55494949115b3b22b2b16f392b648926609a29592e66a371db7a6a22a94a46f55249124cd9316be7f2d4bd132a8a72c9cd45aca57b18c4696aaaa364f49c7f2a4b113258a2a5a9527518a54a448da952e5095a03fcb52ec52a4c12d4a50a91e4914b4fe58a721f91252ab4a15b97b4f))))) (k 6 17 0x99ab4815744bc7f27d5245cad81284a758c974bc31a7c6c92e8f2dd1aa4a5b4d3141b53e495234dd6e9994e3c95a42a943e95fa694253a669ba92b6906a8aaa25d8a96ca44dd6e4ddb24b9171d))))) (br 131 (k 0 0 0x0) (br 145 (br 99 (br 132 (k 6 18 0x14eb6a4ab9d1d15aba6a9b85e9ca92459223792eaf9264f91e509498aad48111d1fca9a296a1fe2aad) (br 134 (k 7 16 0x75524b7b8a5aad4d424d7a96a2a5be6a47933010a141ab28094e5ea871d0aa42acabd4ecb73794396aceb9a92928ce4b52552573514b74ec7ba78674fd1d6b322a1d7d8f4653b505655b535116b2d0cb78ea4ab9a5a0d2b720c7ba3a933f) (k 7 20 0x24eb28b927e6ab6952bd23ccd0178ceb3cfd5f51cc153a5e4d5479594798885929272dd2d23c9f25e90a6f650835e8f24b9125b93f35496031d2d4a99fb2b50cc1204912a5252dcbb4f4b14d5394767eb285aa0d2557e5e9bc642d4fb2a501a690a2a2fd9aa9249e5212f50a76ad24e3a2365b15))) (br 149 (k 0 0 0x0) (br 69 (k 0 0 0x0) (br 147 (k 7 25 0x1825a881304975292d56c344bcad534918aa32a931490a6a07aa9335754fe7aa1a9ea3b1ea9b4a6165a99a424ca9285545b234962338eaa792e449323f91ea89524fd5a2f65aa4d14a3a7e9998244aa2a52a699a973586a721a2a298252c3539485512a5298c91b464a955d2d23df61b4ad4b477364cd2a69a8fea793246af5211353faa646aa22aaa602404ad5248f2951d4b4d14a62aa7) (k 5 11 0x56a9e3fa7e48a8ea93146f4746c9529aaa25a9829f98aa4cbd0d))))) (br 147 (br 91 (k 5 10 0x25ab12849129ccb36486a9515484869429fa5e478a14558e4065a53926ad) (br 99 (k 6 16 0x1948f4fd2f465435b555589a32d2647e8354555596a6e90aa6a3a7ead0cb0d33562a28f6b6aaa8699a56a8ea1a5e9aa2a9bcec073aaa84a72647f2b6029c83da9ca150e1a7daf525) (br 95 (k 6 16 0x404815094e3aa6acd1066592253a8eb11f51505d1d5427ea5a429028aa6e53ab49fa8eb6a9b0d514b15d4fb456761fa6a4ba5ea51024c8ea7e9629bab645a5e809665690d50901529f6bd) (k 7 19 0x2cd474d53768d5b0c186dfd410eef659b46298f69bd7cb7d4d154b4599fa6ca5a8da6a1666cb0256a670d1e4fd4547baf9fcfb4846061aa0a4a8aa665cd667da428f17a6ca6a9295ba386fa99965d54d4e4a560cc3c6d4754cad1eebe273434d52551dfb3f)))) (br 91 (k 5 15 0x969ea3692650aa63f8f2238d6c71649357a8e4fa5e53ab4c125ca5) (br 151 (k 7 22 0x20c5ea032b4cd1b455193449889a96252af256abe5668a72b293e5589f56d794e4915149f555fa44a7aafa868c94aaf2c5f6484af24d35809976705ed155d4fcf5555394852d4d4409275b52d31495fa576865584caf5f668d1c57d1b809f6909a2a1a3337040a2a45a8a43a846f2bc9f2f5352b54724ca123a7e458fe4c95a5d95eafb66a697a9aa8f5b495fa44a869b8932c4cd2f602c7) (k 7 24 0x4253550ca15b51954d213d4bfa4a5987b57d5b135a1a96af28a9aa7e56318329036b20c67578ea2dab2429fc6351d2b17cbd4d495bd4cd9b88d4547f99a32c723c2855dada9aa2aaabc867a38f6a5a1aac9a7afa8692a1213f474f50950d5f5fa6e0a751d9a9f2c5355a48b2cc771b290af29e9124895a66b1e59a8e4f94258c3471425378daa73f))))))) (br 139 (br 91 (br 98 (br 86 (k 6 14 0x89bd42dcb48f3669a8d525094e5552822b25991e44aca910f6369264da0643a5e5ab11eabd29452c54b5) (br 72 (br 88 (k 6 16 0xb32355d42431cca2d9655348d2e4de51966b344c512346f26c891a47b28cf5a786926cf5134b39f9260ca69574f5134871f60fa4c0fa365e1d54d3d5894a5275951f2d) (k 7 16 0x1366c9262d1fc8f134b31d4a30519bd4996acb2d49d395c557a7a7e478fe929a49cae2abac72f2d43f8f63a8e2338ee97899cb626908f59f8532d46f494774bd3f1fe528d07b7a946319f60373f4553337ab24aaba24e9d48d594cc79c6ac29ca9509)) (br 138 (k 0 0 0x0) (br 156 (k 6 20 0x9a902b0a4a0529aac29566541aca12a4a9b2d575312e56d09aab22a9732d5b52a93a12a48c289a82448dab68ce5ccb56f4b9265256a5191eb10ab19c6f55d2a98a9a6390e6caf4a5) (k 7 20 0x4d54956cd9205292f4f52ac9d05b9698e9aac2fb49d4d44d31157210b64aab689cfc8724d2517a53c6f49d579aa66212acc1cf55cd3148d675240fd7a9496260912639ea408614b9b34f968f59fa4a3053f2947f21c972e4b15d52118e484c12e4f54dc8f56d494be6a4ba9a1094b9729523c9b184c128d632d26a4d8de439ea63af6aa75))))) (br 105 (br 86 (k 7 22 0x4242f87e4092601e5e598a79f9094fac47f5f45cd04baaaa4eaca3c93290a83373f95597a4e99a8e4fa629f9b289c74a50972448924c9f4cd0929d62a08aa1fc814e4a73663a17d1d154a71fd571ac934a88ec258d2c49755c9127d41224a752c344095293a426ca1a11a4ba84a749cd95298e4c93e9889da5a498c6aab273757d335655327d3149cd98ea5f15) (k 7 18 0x5052757d314952123a408eab68e253a4a4488155d2d5254f28692919da324ed599c9279a86d4e5359f93f8e8811d47b4f8875086749ac458aa52a29a734fd331bc7f3066aa092d92b5ca127c586769aa829293f1d46c34b910d27e6a7daa64e932aaa3b154a44a9826b9429fa2623b3b28c7321ca155c609665190e4b8d68994e4cd42b12261a1d64a5c8b38a9524bdb2a5)) (br 108 (br 94 (k 5 15 0x272752b4814356d96d9499584a72d5035993e5490ea8a7281ab2b1a5e9b8ea5ccd4a52731d) (br 107 (br 129 (k 6 19 0x1ec734dca326eb18ceba8dea8d253794a76ae93aa093f27541575499895a506421b47f1cc67574a39abd5391e4244a95049f28d4a3c81eedf414c53f534594e97223d6b25) (k 7 21 0x1292951d4dca902296aa8d35492267e91abea38de3b96640d35599381cd1ab521c812454946666ae8ca2cc6d2365a2d64a8a84fcaa38ab2339464fa34b11d525524f54b66a4cd255653528e3a9cc34790b14b53986a2a90a525d54aa093307)) (k 3 5 0x3d4b14e4a549535))) (br 107 (br 142 (k 6 15 0xb3205739ba829d06f4fc8f27d3a84a721479d9bc794953f425394cd829f96c9b0cd5d11d654cc9f424a7569570d45513) (br 134 (br 150 (k 5 14 0x5652a498ea7aaa29511cad16c9b49cb34e91a1a58251ac46d18335) (br 73 (k 5 10 0x2c6a2338eb35494a4905351cd1e3f8f2a9c9c9dc555d18339) (br 122 (k 6 14 0x53eeac0ad2b085fa6a8eb292a594b15f69216b6d2b6833f2a29d91a518ce48ac4a52d55154d5b304a326e9b270aad294a368ee40ab33f163512ad520daa550583354555d) (k 7 17 0x15b9b2544a9228a8eaacd94a9624218d6439663a953350aea44c12752a56966b10ad99a4a9c96a3ad046952a32a3223c1f4ea72399469a8319363c946a5225828a89c9124ca556a469a492aca3cdbc9f2ac9925491564de3f9529f895b08a8aa567305259a8b2aa64fa829fa72a516a60cd69277)))) (br 138 (k 6 17 0x4d7acdd3319d274b581494b54ed4d978fe51a6e4091aaca469389d83a662a8f256a945261297a5b352c6c3a6eb5a6691a6b29) (br 146 (k 6 17 0x4fd1a608d24d93a96aba2e89d545651e5392a47f52a524c9464893e5bd5b54d5d4a5634e53f4dd6a1e57303) (br 150 (k 5 12 0x13e8f2446b4aa825091a254b32353a51ac52f1fc1ed22448ea3693e468f2ad) (k 7 17 0x1311334793eb1295551a4752654d5f67e1c56156d27af92a27e7b28c999bc0d4f0774e5335a4a3a6aa3494bcb1a7e5464eaa93e0cf4d4dc6f544c198a9208d9fac6a90eac19a85523e9a4492a468ee37ad4671fca354652015a4a833f2dea892b37046a9e9ac8a9331137b59563b8d6c4a468d575522e9833584a4297bd513)))))) (br 94 (k 7 17 0x14c7b27c9b4c40fe9556d311b4b94f902569370707b11a3c9d46d56d3e43becb1a7ea093697aaa19d1aa48f649a7c875547f205274fe522b662f511a1ac9348c734f96a4090e4c83aa54732648d205234dcd4a380ca46954f9361369f21e72a085326c99254793d55b0d04fa769ca84c12649386a6e9887b7d90d44d334da5f1d) (br 86 (br 142 (k 6 16 0x5b3f8f29fcb5415c56f11e26ced5b18cb64dd42af936a9a8e33bec50c349f44d2f09dc55635e65a479629782193a82a3a1a9fa26f5) (k 7 20 0x84bd51348cfb4dc47889a26825ca625492226bd48a3c8c28d4e49555429a825085d3d9124687e2f90e974bc8127c468caaaa124f9cc1891a31ae4a09b45946723473269ea9196ac4b512721d2e338da8492299a4617d1348cb52551a3cc3450aa248acaa0a642aa66978ce5c95327d0d2545f244b94ca5a98a9315)) (br 90 (k 6 12 0x10ec660c0d395453f1f64955523d393a8d25891a39c0c33a4d3f4fcd4245365491eaaaba5348d19d091a54158912f5284236a24de129ac5424c5b284ea4fa72488352847322562469eb0d) (k 7 20 0x5083d99c2f2a491a5c8f2cc3da451d284478f65492e48a349327d624d85092634c745926ca960c35030398da48a7c931ecb326c971351546abaaa93f2d4fc530f47b2450d5254d09796a129aa1a30a3a8f16c96a1ad28c2a12e44f9220ce9f23c912cc5b21e5a49e1a3093f56e3a9524c2e52e509664991e48a35621628e8fe258ea97a54a126d416084a9d42269f2444d2c51522a3552f5)))))))) (br 99 (br 142 (k 6 17 0x16b4fc2b72d535f63fa7e2548524c798690dafa355513f57d4e439f69093e3f927354e40b7355349386a5a989f69b21a9aada539ec731acb1604ad26c8399947ad8fe9ca769faa696c9d2f) (br 134 (br 147 (k 5 13 0x1d4a7264ad57d335688e53936919069dae67b53c4da9eb990649d5d3f) (br 156 (k 5 13 0x20d5138a7c5468ea7177a8af6b6a84d223a26c690ebcaa2338b6419429b2b4b1) (k 7 16 0x27689aaecaad28311d5f276a0b2b23635632825a92b2b5541c54e45ac691a3eaf96551d232648556a564accc58a8265565504872b4a12c549af82b4ff65a896daacb424ca727d06af949a8a66ada7e8316d9757c9fabe49aa2a72a34fa38fe1d47f2a48727d4f2c6aa54533505775356356d5f53e5735019d3e41d8e6a2365a20e6649a469b))) (br 122 (br 154 (k 6 16 0x24ca727e97a9e98ab649a9245a7c2a63eafa92ada9e9faa2338dea0a42aeab69f8ea712c4a95253f4713e24ca73ed4f4fc9f5489f589175513f2b) (k 7 21 0xa921c8b26c814cd2714c7f4bcc524c1ed3e9b95a3a9025a8feaa89f24c7f4bd524be4e19d8a4bd1f4dc0d2645a62a0a7ea9a9aa4a6697a9eaf9135055f22d3156d3f5249553d2fa89c53e3a841ac6a4bed2f53d33958feaa8509751f4fd3124c814d8839398b2914f27c9b4cc7fb28ad27c8d2a561576daaaa5e1522a526a38df654a58a10e7b4be4f21)) (br 154 (br 131 (k 5 13 0x3d8fe948dea724d414bc9927c60aa4b13142698ab2962aba52b4a7e9da9339) (k 7 19 0x5cad2468fea69629f264c525e9b2d4a916c6f56ca75544faaaa7936979415555bb1cc42c7935bd6d5063ebbab2a6abea78feaa88397896ada773709b29d55b1ab6afa9e19d372a48753e8e096955a57b55c792a577958952c4a75552b2a5030b9a79061a67e9d92a8fa56bde9d5b10eb193690a9aaaa9ead92a1eebe58dac4a9069594e15e4d3efb)) (br 84 (k 0 0 0x0) (br 150 (br 98 (k 4 12 0x136931c4812347f136ad48d2b51c7912c87) (k 7 18 0x15a94906aba46a721ca124c7f08322d071fc9348d13bca7d410bb3f56d4153d575e53e3d96550555286da2d92691a6d2f0a181a9298adab5ce5415353f4c54956d3e175392554159440c0c875685093e2e95ab29264dc1eaa5889fa3a46a9d7c2c5f64dc5551d392b4531c49b07b468a638bed2355d2a12d5f53c652b4fb51cb1aad44276fb3da26ab90e49a5eafc9d2b)) (k 4 8 0x991fc8b5548128f29137394852b))))))) (br 79 (br 84 (k 6 30 0x2633f55c4f0855b0dc871d49328c5d164731ac775251b51d7f1fc1d0371d5063f8d62c8bb0d41d0f4ad412b47d4bca5) (br 108 (br 154 (k 7 19 0x1e55164d1b52541585595a55d22d210823a8d23c90e2d52a5c8c999d6b29d1b57d1b6325a418f25c91b2b2d64aa9a3a90e91a8eada92a88ba3a90e4aa471b03e8ea473f22d2d388f21a561534750eaafd64acc752b46c352f1463a9069fabe35947544752556957cb95652f38a723fc0ca5) (k 6 17 0x1f4836253b3fa9a4ed1aada570d3ed212ca28e90a5297a7e43a36fa49ab246a5e9d906a8a4643a567f2c52b2d08d53565afa1a8fa5aa0a7697a571d40ca5)) (br 88 (k 0 0 0x0) (br 102 (k 7 20 0x2528faca9fcb531504a54e51d24d2b48c8ec3cf540c50cbd3b5565aada7e7aa52a6a6257e569c94a2e9569793291d447aa629d90a8d93f159afa77075053120e8524d1396a5e95a4687885908658ea34af92abaaba978fa41e72358eec9a3a4c51f264a34bc4fe62b3abab4ab68da43074751a95a47350d14a91a438f5368ca2e8fa52887234ab5090a2548548d4f41d0d545354c9169b) (k 7 21 0x11b231e55b5d5551fc63561a8cad6547c3cce4854c52912aa89f68689490e8d48d0aaacb52109d4b6bf1d20d4147ce2b292a2950747d5994a62a4a7297aaa95a3a438f290a5a3f9294853121d555bd3964d1d4ad635442d4724a83e4290e52beca88c24394b0d51cd41673554d232ad1f5e56586a62a4a264aa5e3fa428ea5a9b))))) (br 149 (k 0 0 0x0) (br 83 (br 84 (k 2 2 0xb524d35) (br 108 (k 7 17 0x1275444fe926766d5754cb153672b195f99acb0d5752127e9cabe569632d504a52be9b8fa39a7293a1a52c7442a069f9727dae69b88249898a46b994a9bcfd06af8fe0853da7e58c36722d33f21ca34e5671e63b35) (br 102 (br 135 (k 6 15 0x5350d476af4191a36a9a7e5061a52a72bc8999493f8ea6d4714dafaf2b696aae92a4293f8ea528d175534859894a9c92386a428ec9d37) (k 7 21 0x2d516bc8e73f07c3316c6f21c5f24d5328c9d14a43ab6ab92637872a9947271a29b2544e8a24a8f252a5298936a0a421ee4e379fc4689a9ec9350449a2699a1a2b9566faf935a787b9f8e61bd3560ca9c354d46d234a5070851066aa6a9293a473f24ccf471369aa6eb694aa984d9d5672ef35564abd05791fe1b3904b595355fc9b54cde338e6968b5aea3c9468dcd55349ca0d9d3986a271d)) (k 7 21 0x1a6650926b557c752b4795547f28f2728c8516a428eb39485374a5311393fa4e39936868d24aaa220d2948d5f2aa832d2829ca4294a5aac873595a74e66293a8e4991a9b92a899471d13f48527a38fe9ca469994aa8ac621493544792049921c8d4b5653047f28d2386a3b35)))) (k 6 19 0x4e58a3baf64e9822ad0355a06a4c7c672046f304bda768f9fc775192a50cb4cd20c9c8a34ed8a3052a4c90697cd4a918a999164a9524ea3660ac6569069b13b2b4feabac6b3)))))) (br 135 (br 147 (k 5 12 0x50ccb52e8e45ed5472b573364a53455391a6ea73ed2f) (br 95 (k 4 7 0x4bd4b2ccab47c5968e97abad928ccb) (br 161 (k 7 19 0x13d5550e8fa6e4c5215553da3b44ad2cc8d26c8512a52aca588b6565a24299a8da626f27aa6976529175f0df530de4b2a6a6d1d671a24a8febc9b25890a98ab28712b2108712d3f57ee656d1646ae8aeaa84b2548b214a5574b1182c4a62428b3aa6cd15cbbb59f6ae9176527ab28ae438ee3caaa1394ad910a5292aaea72b2962aad1d56a7) (k 7 26 0x46ae65d8f6cbb56b2966869ea4a94aaaa273f514b3b06259274b4f422d67b581bd0a4aa8a52dad139faac5053d4f8a6669268719c770b6dac4994ca3538ce43d4c14b5cd4e68cfd6f54eda43a72236b6a963ca9cd19ea3ea28204ad365659fadea59a2a9afeb9a369ca8aa744d1fafa63230475ad8b2ce7e8fae6b3926439ea16b6cb2a851f4fb2cca3346daae92a57983471a29ea7ead9266599b2f2a737)))) (br 125 (k 7 17 0x121050bf5352752797b2253afd1f2ec57caf2b5fa2bd6e3188092a46a1d232ec7320ca70a5cad23575637e94eada7e8e4857b18c8311c8b4b4ad1ccbf9393613e98ac2b4a4e9193260d1cbfd154b2fc9b8fb1c02abab3902b892a9aa632f14b8fa82b0aca41a628da7c7548d477e966b6a4ed1) (br 134 (br 147 (k 7 24 0x5f26cc14d4a11964d93245ccd5b50d4b24caf9ea65947584ad204d921eb2998f260abecaaeaa69eab0adb7f27ea39a29aac2a5b2cafc6d5359c4fd8f59d475b561c3d0e462b87922cc119d1b49a9d1f145a3854cf54ed0f4731e661354e9a94645afc29e7eb0a7a9da86a59424aa669ca8a9a8651e40cc734ca663d9264dd1475235354e4816c85b638956094ab7) (k 7 23 0x51c5053ba387bbc9624c9375f2dd3365d6d25535514a6cac486d65babf432bebd94eb6ab295a7aa1d1d4191a7248c48e7e5798243926b74e49b5ad2b89b1cd105666a7144da24a9064693616b9c92b5f51d6326c9d23451d3b9acfc68d2d3e145bca64afa7a58a8e46a86a5d058e4d52350e665153958ca54fd4b2aca322cb5a7d7f1f46d53)) (br 128 (br 147 (k 7 15 0x48d47247334d52d5043da8296cfd6721d3591926a9a9cb328d3b0a0d5429eaa40b2ca15853a46a6a5052d4cd8e6092a51adc734acad2ccc74bd3f56e8e9d94614e3dd555b28471204d95b9169a94abf) (k 7 24 0x13f2b4a11d49528caf2cc2be8e9fa5a9985066e7f51caf27c475b936484ad566d6898859eada3e96b44d364a819d4c7f61c614f6861cd6e54d599aa66a0cfd311674fd4e3ea8299d1e46574754d4af51c8550d3395b1d3b46c669b227ca128d592047f4eca59596ebf2ac3648d9f9fa96a429a92a608fd09ad0d13656d6b4a669ea629bc8d6352d8e57d5e8d95f5fa572f)) (br 108 (k 0 0 0x0) (br 158 (k 0 0 0x0) (br 126 (br 104 (k 7 22 0x654d57651926658f6398feb5a7643aeaaf8aeb8a54b19429dabeb295a468e63c9d53f10eb9ac28b27e9d4c44d5595848b2aeca4d92abc93a5949d4fd4356d1b555215c5314e4814d65eaf49c90a9aa3acead8fea7) (br 99 (br 83 (k 5 18 0x9f262a0a9a9aae2b38f7434856d4e5695054b57c4b44d6727d479fc8d5b5fc5bd5f91ab727) (br 160 (k 5 9 0xb14c95ead2fccba3a6a9d94791a52af97e9f12349e7ea1a529b) (k 7 16 0x12a4db364197e4fcbd5f13e4bcacac2dacdc9b2a71327d3191ab69497e26f3f2fd635752f24e3f6b49c1fcaf22c852557b9b96b2ca4faaa9fab75997a6294d1d5f2d36b25f4b50ca5cfca2cec812ca4dabe41a4d312d64da63358f97b0e64fabe5f8f257a6347037354fe5612a89de55f5352b27e95a8edaabf454d54b48531919434ac9326d1f2fc834be4e99))) (k 6 17 0x5753f264a597a62a0aa69593e459665184d55996bf24cc113f4d5432b4f551d5b93a624f95689a9c19748c6b4ecfeb1a74939b97e4fadcaf))) (k 4 9 0xa3a5eb726f0e5bade3e9368fa5699a5ec7)))))))))))))

set_option maxHeartbeats 0 in
private theorem part2 : ClosedState 117 238 (0x320000000000000000000000000000, 0x2418000000000000000000000000000) :=
  (br 103 (br 139 p2_0 p2_1) (br 130 p2_2 p2_3))


def cells (c : ℕ → Fin 2) (i : ℕ) : Bool := decide (c (i + 1) = 0)

private lemma single_fact {f : ℕ → Bool} {v : Bool} {p : ℕ} (hp : f p = v) :
    Fact 238 f v 0 (Nat.shiftLeft 1 p) := by
  intro x _ h
  have h' : Bit (Nat.shiftLeft 1 p) x := by simpa [AtBit] using h
  obtain ⟨hle, hb1⟩ := bit_up.mp h'
  have : x - p = 0 := by
    cases hd : x - p with
    | zero => rfl
    | succ m =>
      have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
      simp [Nat.testBit_succ] at hb1'
  rw [show x = p by omega]
  exact hp

private lemma redAt {c : ℕ → Fin 2} {p : ℕ} (h : c (p + 1) = 0) :
    Fact 238 (cells c) true 0 (Nat.shiftLeft 1 p) := single_fact (decide_eq_true h)
private lemma blueAt {c : ℕ → Fin 2} {p : ℕ} (h : c (p + 1) = 1) :
    Fact 238 (cells c) false 0 (Nat.shiftLeft 1 p) :=
  single_fact (decide_eq_false (by rw [h]; decide))

private theorem one_case {q : ℕ} (hq : q < 119) {A B : ℕ}
    (hcl : ClosedState (q + 1) 238 (A, B))
    {c : ℕ → Fin 2} (hA : Fact 238 (cells c) true 0 A) (hB : Fact 238 (cells c) false 0 B)
    (hs : ∀ z : ℕ, q + 1 < z → z ≤ 119 → c (239 - z) = c z)
    (h3 : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1)
    (h16 : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) :
    False := by
  have h01 : (1 : Fin 2) ≠ 0 := by decide
  have hn : ¬ Goal (q + 1) 238 (cells c) := by
    rintro (⟨b, a, d, hd, hbd, hap⟩ | hns)
    · cases b with
      | true =>
        simp only [if_true] at hbd hap
        obtain ⟨i, hi, h1⟩ := h3 (a + 1) d (by omega) hd (by omega)
        have h := hap ⟨i, by omega⟩ (by change i ≤ 2; omega)
        have h0 : c (a + i * d + 1) = 0 := of_decide_eq_true h
        rw [show a + i * d + 1 = a + 1 + i * d by omega, h1] at h0
        exact h01 h0
      | false =>
        simp only [Bool.false_eq_true, if_false] at hbd hap
        obtain ⟨i, hi, h1⟩ := h16 (a + 1) d (by omega) hd (by omega)
        have h := hap ⟨i, by omega⟩ (by change i ≤ 15; omega)
        have h0 : ¬ c (a + i * d + 1) = 0 := of_decide_eq_false h
        rw [show a + i * d + 1 = a + 1 + i * d by omega] at h0
        exact h0 h1
    · apply hns
      refine ⟨rfl, fun x hx1 hx2 => ?_⟩
      change decide (c (x + 1) = 0) = decide (c (237 - x + 1) = 0)
      rw [show 237 - x + 1 = 239 - (x + 1) by omega]
      by_cases hx : x + 1 ≤ 119
      · rw [hs (x + 1) (by omega) hx]
      · have h := hs (239 - (x + 1)) (by omega) (by omega)
        rw [show 239 - (239 - (x + 1)) = x + 1 by omega] at h
        rw [h]
  exact hcl _ hn hA hB

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1.H2 := by
  intro c p hlo hhi hc hr hb hs h3 h16
  have hp : p = 116 + 1 := by omega
  subst hp
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  ·
    exact one_case (by decide) part1 (fact_or (fact_or (redAt hr) (redAt (p := 117) (hq (118, 0) (by decide)))) (redAt (p := 112) (hq (113, 0) (by decide)))) (fact_or (fact_or (blueAt (p := 121) hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 111) (hq (112, 1) (by decide)))) hs h3 h16
  ·
    exact one_case (by decide) part2 (fact_or (fact_or (redAt hr) (redAt (p := 117) (hq (118, 0) (by decide)))) (redAt (p := 113) (hq (114, 0) (by decide)))) (fact_or (fact_or (fact_or (blueAt (p := 121) hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 111) (hq (112, 1) (by decide)))) (blueAt (p := 112) (hq (113, 1) (by decide)))) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1.H2 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2.result
