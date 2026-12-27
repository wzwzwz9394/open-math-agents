import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @ordinarybob. Symmetry-folding Central238 SIMD verifier adapted from
-- @bigdegenenergy / @GusEllerm / @wholien / Michael Siebert.

/-! Refutation of OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1.H2 (slice p = 117) for Van der Waerden W(3, 16)
on N = 238 via reflection-folding multi-lane unit propagation and lane splitting. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2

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
private theorem p1_0 : ClosedState 117 238 (0x2000300100000000000000000000000000, 0x48243a490000000000000000000000000) :=
  (br 97 (br 131 (br 138 (k 7 19 0xbc9ea699527d15249a4eb5ab4575632b4a327ea2a4a42c688f99ac211c77b193e3a8dea3aab2f52441c84a763490c9d33a6a9531152c390e5f9475a5494c57d5850a5d98a448ad906b6a76a4abcbf29d4b3529ab6837a5ebf97e6d1f442a7d4a9a8af2454d2958b29) (br 122 (br 148 (k 7 13 0x8f2148933420d9a5e95f55234a310a6695e5997a628ea50d64bf2bc7d2f6e2aa8bf4fcaf1f66b390179d94a578479aa825d53528672a69399788d2947d1c4bd2bd6d5367ea4a7c2bd519aab2a4926bb) (k 7 18 0x4dc4091e579829f61d6f554b32948f2bea24285799b5551e7e51d2f59d735b48f999473558c4d69a3491ea09824095e5e93251e6651cc4102bd4de629c8de52912a88992a493184c52bcbd0bd26551578355f91b4728c55eb649a76b3b0eb6ac229d8d5ad5b24ca3aa8c21075b545495556d4ed5762d67a3a7c9f2bc8128eb6aeaa299b369dac2a4a8652aab399ac6cbb)) (br 126 (br 98 (k 4 11 0x56a4d71262811bd591f48f534bb2a491) (k 7 21 0x142ab82b22c9328cbb2bc995eab237d544d0498b2a1aee5faf4a94ed573add55125e06b414e53f5349310b6d2ec9152642408df6509fa5e8d23c81308aad5d434c4a92ac8b1a63ea5f49304bf14e4290249a72bd15238a72a4a62a3ab73b3a8995790a9991e49906b9aeab0a9d2f56d492f587122af276a3122459565790721306ca555472fd314bd39524afa897735)) (br 134 (br 154 (k 6 18 0x27d4721d223aa9e479169b98251ab630851a96a2499533b29c4e512ac922c68d653a32af155308ea45a4eb8a72bd11a9fa668cd94bb) (k 7 15 0x555752f56561ca6cfc1d555335372b5519fccc9f13e5794eaa94aac91230226a76a56148d2f6831b1752153f2fc6f9baaa546669cc64478a5b29b2a3ab6b48df552ec6cd367e4996d53491224af9c8b2a2ca734ca91121c90e4c95aaf2ee832113b52982295a5554613669a4ca4327)) (br 154 (br 102 (k 7 19 0xb8a72a1ad73f4cd6f08562d8558499555559fac25598251a72a8d3d2753893ca46111d3eb7a8f572ed2f2fc22cc14c56d4fa6e43932518aa9065fa3638a14a3538f229d76bd15b50c779498a2694638a629b976a7a8f3b) (k 7 17 0x332349328d2714a4690a3a88524d432951b2ad4f3929ab8a769baaf4726e53946bb5545591a49d1c83908619faae94a66939163a98215e60a7d33b89730fa52ade5f94643926aaca4794bd499c89924d55485494dd76bd)) (k 5 11 0x25357174812ad3b0eabd554992b4a1272b1a5e5597e066a72fcbd364ce189a620d16a5)))))) (br 95 (br 147 (k 7 14 0x7d40d39284d948a7220d3eb9a065396650b349ac5413503538fa7e8ba54966c50ea852646b4fa6e628fe1b54e4084fa14814dcc551942bd054d351b4d4bd28c4d2261a97a92534a14be2aa51355194e4dca723c9127c6f1d5425493b2f55b4a54a8a9fb1d) (br 151 (k 7 18 0x13d484cd46442a869e97a83524a1264d99aaba4498aa7a7a9d8851fd7a849425254a2453112ca159549908d94f4a18cd9c2865284a428a95e5498a7ea6a5ea929ca1c27cd99a942aca8244932a79359090e107434c53d8ad1c549429c83d4a1aeaab155052940d394654a42881545159e93951d35668a52857b37) (br 155 (br 142 (k 7 13 0x458f2b0ab2a120ca705facae250a2a3eaa4a306550a7a3f906538eacd2cc28c653648b296b0cd5294c9423aaf4579425ea762451b4e515424673fa725ea529f8de53abc9d912b3aa4ee318af4a4cd4ecbd4e4911bd46a5) (k 6 12 0x116bd265094c6c29da7a628eaa4aaa3d4a9b889922d7b3526aac94d4d53d576aab5a669f8c5142bd092a59cca406e9eb2a1a2e9429cc64afaba45a3698a32b884ed5e42aca51a966a9ea5315)) (br 163 (k 6 10 0x9ec750913dd9ae27adad334ec2ad4999a7b1b55a3a62a82a497a529329dd6ca08671bca552d6b4ed098e98b7f) (br 187 (k 5 11 0xbd53cc54d53923d654f53b132ac96b9aa7b195249a965644a55354346535b194f50d5d4d67329) (k 7 16 0x4d686b5a131d4649f484c5a1ab698a929ea36409eaaca6a28650b34bd2946d2724fbd50352652535358c84895e5e932a54d4a9067bf90ef58ea9c8f27619d4eeab3556d3eb5b4eaf942a494a11e52cd55f5aca129d035353d8c9654d53b5256b9084f942ada7a53b344f94e47bd43f94e84af49d9eaafa963b67)))))) (br 87 (br 139 (br 155 (k 7 17 0x62ca158491525314254d21ca3051a970d52d55295c452a52aab143164399d3b594a3a3a52bd282b89424ca7e8ca1262a62ad282b8ce44555a8da82aaa7e9a93f5eab29c987528654ec911845918c3d1e45f284a72f4871dd471d) (k 7 16 0x106bd535191331d43551224a12d2a52b49c8abcd541585215269619919af8ada3a629d947474a15452923a94e5499294869fb69adacd2f0be8d9473552c89544a146d394c5293d4bd22aad53a5e14e915052f4a4510f4c5164ad3f4853d51f4f)) (k 6 17 0x14a4295a7721cfd2f43f4ee8aa3c5f56c4a549629824995250932aaa3d4d565415255f4e5294ed1952a064289aa1281545159e8a556867264bb2b45f4f4935ecdc9f)) (br 161 (k 0 0 0x0) (br 151 (k 2 1 0x294ad) (br 83 (br 147 (k 7 17 0x2630355c5d4939490a913a946b395225303284ad55d9a53e52852b59528555484a33157b3d18254a42c298a48942aa932fd294a3a935753d514c4995249e982a8932bd4fa3652a6e479479fa73350a25091a5194a90b124c8a889aa50f4fd5d4bd28e9a304a39ac345266a4cae65086d94c541829f1bc773aa2a2a9429ba7e868fe24d474355526ea548d1b4d55728d7b1d) (br 159 (k 5 12 0x1214c43d6af35215353149123d0398a327e9892f4cd5461aa4d6ca697a8198a7aa36a4a6b37) (br 79 (k 5 10 0xbda491af55b4914569e8c91f3521b392b6a7a928aa6b31) (k 7 21 0x2b5214655b4c48552c6b4a48ca428aa3a94a96b1a666729339434bd4655912e668a87e29a3690a72949462f4f52447a99b7f0fd1d346a32931b9b879535415258f3f50354521ad94943539a59fd3555c22662a5a3250922a6a929c9fa90a2a949374554b535191ad214a4f5529392466a3346d2f4fd46d413d4adabd3c9ba1aa4a7242a527ea9e21aa548861244ab1e5035698a519322b51a8f)))) (k 6 13 0x434a13049121a852b4fd5097aab9b2aa94aa49ea7ea2a1ea869428ca2a83554673f50a5683297c891fca52159ab3))))))) (br 85 (br 131 (br 138 (k 7 13 0xb34bc28d761f57e40966268418eabea67552053b293141d2bd4f50d334bd2a1469f4bc8f2bd6d5a97e5983ca048b29d8b352b4751dc952cc8323c7f28e5299a5e06eaf1fca72fc57cbc9d2853b4ce8e4bd5aa5) (br 134 (br 144 (k 5 12 0x5045d4695e9d48d1dd7a5491a5197e479228f8bd28491536725795aa5) (br 143 (k 6 16 0x2f94ebd224be8ea459c45f34d592b54329e724ea7f415951903aa36c3dcd8350d5b3897e2f94e9f9a735) (k 7 14 0xb3334c14e4a5bf9fcb523c6999a295823e96a3a8754cd5b294a35e9262f4552a4a5544992453f34d5f352b41d54a5a8c2bc9024498117ac0aae9d8ea56a949f12653a66b5a095b5656d225062fa7c9313430912ac922a88be4cabc5e9124f8eaa9afc5fa7eab91ea8926bba9e6b1b14a999762d4a55966b19))) (br 126 (br 154 (k 7 17 0xeb492255526495584bd17b3f56c5aabc2653b2cc952bcbd19eaa5dca74fe8e419d4a758555224bf1853f54d474fc6ca9a7657cc4a49064fab72f14324d4e699525791e4c97e5184d2fca3225225cd3f1f15e5e92659c84a1ace90acaa0a9ab0a8e53aaeaaa9297906a5a66bb) (k 6 16 0x15b5263e99a2ea9a96a6a7ebeaf5555b5595046f14b1fe2644eb28d98d1bcaf5843ec6d2f264f5a08b5a6aab310989d4cd0a2669469c8f2952bc691557a4c87d31455a08df21)) (br 122 (br 148 (k 7 15 0x123494c4a524c755bc2971b555dd1f56ca4aab3550c3a93a24912498fa4ee6aa6ada4695e52d456d28c9129c93635571bf1e334a1ac8bd52aaaa68bd5956d50d555366b3911a8ba5e5faa6a493a1dd7733) (k 6 14 0xaf2449f4c49d2de47b1f334bc2366aa5922c1a871f2aa1129f5bd4331a3a99aa4aa2b0d1cc50996691eb4946a497b559ac6cbf27eb6a491eb0aa2aab4a28651b34af575412f63e97a62a6ce513)) (br 154 (br 94 (k 6 16 0x15f214cc5f3348d2fc8b29e52a7a7e97a3ea4ce40cd262f8fe51a7283053a3e99a937753d165a8f298982a3ae27502fabc5329d1f4a8fe0252651aec20c953a94e5995e519769f) (k 7 23 0x2328fab35d5b576811ccc128c438d2a50fb8d2ab4d224792a48b0f45929a7529c21cce9d8eaa3a3441a62a48499d51ead92a1155e4fa8eb694e23d1f14e912548324c694bc9f4c54746ad42f91a3c902b794a4c8753153350cb31fd5b1c44d16d1b0b6bf53e76a3a5e90840ab343544d351c9918c9f28c2568651aee3ecd)) (k 5 9 0x1d4175e8b2acca4c54ec294c59dc644eb3a468fb2114ea1)))))) (br 95 (br 83 (k 7 15 0x40af4892454926441bd4c5465152952953d030ea14cc152b1e7e856e6a4eb1e3fa9e812841c53a508d23da957a14b0d43d551553d425312f5413f606a4cfd0d475394858f0eea556cfd3154914b352f547a193f1f) (br 163 (k 7 19 0x4cc8355489575099993159a377f3153d1c56327a57a775b5242ca50a87215e94a4c83fd6c77225912953b1ecc8a76aaa13438e9318ac3ca7a66a4a7a20cbd5246128491264fd56d3d3357fa1cbc5054a8aa8d730c3cd47b4c5460ef352f49d4251d3d68686a7ab990f1f) (br 67 (k 7 16 0x4e97a509d48f2aac53f5210c2a19229dcd503143418e28c9222d94281a954905750699dfd91524a594a429a9fa50e2b2f17aaa9ea599537d2263a9ca4250e2aa498354e52166a193ec8c7529ac89dc75394a54b0f5cc575499aa1e7aa1a8ea7a8193f1f) (br 179 (k 7 20 0x8b2753323c69244992055f5dd592943aa84a59d5214e9329a952628fa4482d529765091e7727d4940c5266a50a76aca9ab2a32409ea8aa8222a833049152a072f0bd3d65ea7a96b6a32037595615667ac8bd483334d92f4898e9318a91552a430f29ea494a8ea1e9e8713f5314f54931487a95465253d81ae71f) (k 6 15 0x27a832c2aaa429c942672ecc4cd5216ca7244976508fd81d0c52d248f0372f5066c818a0d033d4fdbf976a4cbc5da067aa1a8a96651d3c9f8a35767aa4a424f69f0f10f29692819ea4ca1a8ec7d73))))) (br 135 (br 138 (k 5 14 0x671c53a548d2b322d6328d431f4af294c52aea7a5f29) (br 142 (k 7 22 0x552f4614fc4d1c4832945eaa6c12647f2448b584b351cbb7aaba9f9234aaae8caaa52a9c5e96628f3d4c57f5f55916ca54654e6ca762cd1e54d5f5b28c14ab35095a459821d54762521272a52cd555e981579b29d9eb431795055f5bd3968d4b585314f57f91aba23caf56d4601f58d599fa7a91a9c6351e871f) (k 7 20 0x15ec52d555525571035390640ab650aee07b7d3353129c53c8d8b2913e2ef212871f4be8eb8a522828f936a9ae29490ea740802d6a62916a75de46bd11f9ca869792f9e8a591aa72bca356c83525555752f23f174e55151c5356cb320d555751b5395e51a5ebd2eaae95f5911b5999a4a8fa57a644dd0e62f5))) (br 83 (br 143 (br 142 (k 7 18 0x27e9ca82a18fe7557428922a50fc22d263da464fab43da748f22469284a0a728bbd4ea9a834a2c811547121c9b1ed292748f52b048d1575cc5359c67a3a52d1b0659d7f52a7a4f66ab19614c5094e57922e4610e75114a1334a525479234774248b4984acd52921ca551e86bd06155c9127467918952449f3f531408de48e6a3f89acfc89256864c91ebb) (br 154 (k 7 20 0xbd2d4fd34c8d4fd6316156d51ab9168d8b29327f235252a4498a9eaea20489296c62c91a5aa6290a7e294c1698fe3d933471235aa1a7a90244ac6469a64ca7ca7a8e9fac64794a910ce3d9394fd673347319d3191ac6bb1474aaba3f98240ab244922529324691743) (br 126 (k 5 15 0x14727cce3dcc4534356519b3946d7155d432bb595253d) (br 122 (k 6 15 0x2349f5451b2074722c9f338f6ae9028dcc422c4928a1a4f8e3392624f8759c977410759c93aa5264910bb9e9324694a499a645902234cd2f67298a364fa2f29) (k 7 14 0x6257f51ca3aff3f5851b50c2eeb319165a0922b1aeaaec842b48b22491528aab8902baa33390cd17e8e34ae249a463f93e408499223b8fe6093a46942cd949392fa5698a5d9441d2d5263f8f68da8662d1c91dc52920649a5234a87212469f5ecf495))))) (br 71 (k 5 17 0x294b54e531264911a4a11e461254c52b5031268d1673f53c7f) (k 7 18 0x11b64eca8a993ad9a6898f68da1a672c3570ce89a1a489bd392429c95aa0a9519205594e52956c6fbf91d51d0d4e6362b4f68a9fcb508d8f7317a8eea5a4250a725ea7c46a1ab19324aa323d9a73502b54a5a98b6d5855b4c626a4a6a81cfc4c606acaae508408de4ca52accc5ea8d9638a9198686696a44922469663fdcda358c991ee6b4f))) (br 87 (br 139 (k 6 15 0x26b474e4f55e8fa44ab2fd0bd9ac34b18c63b87669ae71d2d40252650a064fa6ca514a8eab68f24417cc25a8fa388d2b982e8323a7a89f97a426292298c4c99) (k 7 18 0xcea7d5d0321d471352328aa1c50d1c8b41d0c99139849224c62a7e932d19169fc4c1dc87544ce5093521c8f24ca117d13434f55d96a12a9ad5cd34f92228649a7abb28c8b26abd8e8434748b284895249152933354748952d7b4fc9f5057f5cc7ea3b1340cd328444dea8da6a9d97d5b2668f1f)) (br 143 (br 90 (k 6 18 0x8f5255d2a4ad1f4911ec9513cbb51c8b2746ca8e4795a86c8d73095b9a12349363d8ea730dea317a948df13) (k 7 17 0xee46d053946c8f0be44942388fa469365e9394c64647c7444d915d4894ee3a86a4244e62388fafd0e691a36a38e33d14762d1728efeb9ab64d85e91a45923394a47b45d674bd0989bd5491ea4ea46b299a4d9b251ab28ca525f9faed292247b42448c5d9f8c694a749b234914ecd328e3a478de9517a24643aed831cd7323c5ea8d1b26d2a9e8bdad88f6992334d3d2a4913069335)) (k 7 23 0xad8e63c9423f90637902609129b2754734c4ca3aa6cc5157a9fa868e2a4a32a0a965a84e92240bd51d456529fa429c8bd23515524992d66a2d51e44acca302eaf5093a912379663f56a4bdea98a1b13))))))) (br 95 (br 79 (br 83 (k 4 12 0x7a96a27a0e2290a713343f2647b1e48b) (k 7 18 0x1475256d56c45c1c5aca593a1ea38f753294f54f47759c4321d311ec088d241d2751cf53e9850d4256a06a9a8792f4a67aa392f7ea12869751d27a710dca54e85d18c01e6ad92742fa0f470e2a543d09428b190a10ab98f2752745f93896272641743c3745a0c05c990dc675c4712d5094e88da7e1fcd471274fd4f50f4250a52acc2651f2428d8d2851f68e0fa412166a1ad4aa3)) (br 142 (br 82 (k 6 13 0x3121d6631a66419363a9fd5358d1f0d64194e1eabc20475486caa088e8fa4e86a741c53a4da72418d69aa1a93a6ea3) (k 7 18 0x21d27284a31ec7a8e2a71fc38942754e47d0874196638aa624eb321c6d3353220d4e348671deca991fd4149c7111d463d89921c7b29cf5508fa07f41aa69d1f4ea9cd1c9b083518d693a8e98ab69ba3e38a74a726c7b10d3ba4e9ba8d397a9160fe38a74a122cea8100a2bc0d61ab2a62b0e4d329e9360d4553e8eb35)) (br 135 (k 7 19 0x14729cb3cbd1f284991d55549d4107720d3a3e8834d8f65a8835191f53a8e59a4f3111b97aa6b99669caee94a3e26284aca4a51b47efa9d4e47b29694aa6a7a4ea7059428faa340942908ab215cda750cb547d6d4dc51a9d391d47b21d274bca15c68f3d) (br 163 (k 7 21 0x26286a8c90932628968756c570fd09598a631a6e8da5e8f8633d8b553890a95494d5094e53d2d4c55199c9aa729798aaa9ea9eac659a7e99932264794c4851f4c54d5390fea72bd3b524a34f642056871fd2f46c854eca318e4e830873d54a3c9b252c1c642939028347c634e8631ed4275) (br 156 (k 7 15 0x10f354253146d032cd7d2058f2bc4fd27524f54254f47e6a8183aa2c13a0d2740a9c7d041bd485535275f50247d214266aa30eaa11362a99a62902288294d49b18d1f518a34254942842de5518692920542a5) (br 143 (k 0 0 0x0) (br 170 (k 7 19 0x949c44b1dd0717d214dd8f40d0d09f94d5149e6aa71fc10c8729c9bb58f29d2d6a10e2438da289424d8c63f93aa52629490e869371332758d4308781af65991631a5e3fc9d075751b15d3a4d976d610a458cea71fcaf194b31e4a32666a08793a5eaea6f2959c510a7210af909469aaa29da6e93c354a83) (k 6 20 0x1d4a52658f485336457b2045d425491ea9aae6b8ab64ca13773f50d61d6728d1b09fbd46321652a58a590c1c7aa7a4590a4dace8da427ea6b2f)))))))) (br 87 (br 135 (br 158 (k 6 15 0x9d3d5312b48fa6243a529bae21fe3a97a04b505756d0a3ec851f51a6e8e9ea4c51d4ea5e1c51f4bd3e5aae347) (k 7 14 0xa747d2f26555505a145d895f45566e4da96a7a3e5988f936af966a5a0555538b347d2f50e8f3114e254f54194645967374a5410be219368bab7310ee9faf71f40aaa4f8a32cd554c53f48451d6d632764ca4298b0aaad0c9f2871fa383bb02b2aaaa0cdc4356c4e90e4facc84a9c51c7d4b1d)) (br 143 (br 154 (k 4 11 0x58573505434f7265391c4156d4917737) (br 142 (k 6 16 0x32a7ea5b235d45d294f50d50453a2eab90ea19369fdac9f0a31ec9f36672a0a62b9a7aa1a7f4712b5d1c4a73d67252e6286ae252e5256d739da82459369ea4c518ee9b93a9f9264594ea5) (k 7 18 0xa75d8d63bcc449ca49b28ee24da7e3b98a52a6e98aa294a83392529f8f238a7c8b079b2afa18d3f98bf549484428652148b5f4a50e2538d242916caad53ba0936296430d1471dcbe4590e5a881a6285155295c4713d4b52744b50c692ed4e1265ad7d415c5634a692215294266f3d))) (br 151 (k 6 15 0x13124d35524ad90a530751d4f40c19a7694a134357c42cf51b1fa4595a9eaae84aba8da6aa39773727251d3926d8757e122a3317e97713) (br 158 (k 0 0 0x0) (br 131 (k 7 16 0x1fd4d106499659c9462fb2662cd5634c6fa989fa4c946b195aa380d684694c4ad308ad629b24ec6c9c9eb132ec56c550b6829fa62be92a3497d294932ed3986a960e4be8beb2ce4c551d4b0774a93e5994e2faec999ac845c6724f93a4c9769f816543b98be458c73928caaab6518be834c4419262fa92bb4de6b29) (br 155 (k 7 15 0x544953c94a4296a9302b1c5267b21c7f1a424c879ca7e84a971340d3b0a34c98a2b4c140d263494a4d50a9d90d4d4ce56a3aa5aaa9d83e933f9354753b12d0e5aacc4e487518763d96a338962d9dc848b6af24aac347555294e6a28ea366cd1d5055540e7624ed683) (k 7 15 0x155419364c867352b40fcc5214a51d0af3b4d4a5255091f53f8eaa2a493ea392d1b1f4a4ca531424ad4851d51d3f419559dd6ca5abe90a5298a067aa8e2dd3ca5a428ea8eb084ac757d546729fa1298a1b13))))))) (br 89 (br 135 (k 6 15 0x21d09474f519d5722c334a5063caae438b29ba52289164298aa1a048ea951b1ea13b2149d71132f555c98aaa38a131da394a9f) (br 131 (k 7 18 0x8b10d4c68e45a6aaa9764ccfca524c7f11a9d9165095a9a94a086428b29a9b3392ecad3fa1cb52ea965d946338fe56932a392642a1a9c94a00a4ea1479284932364ea96425ac932647129485948208863f8f2b3a0d4924ca51c4bb2666a9f) (k 7 15 0x19c8ea8f2724f1322ca3abe43a3652d374d4871cca58ba26a1cfc2954733d3c509fcbb013258ee11cce8d8851c477498fe2ceb8a52852a28d56d3f53c7f2666a2154a4ed654e52914f31525090be41cc50d4a53a5093246946f50393d509a3942499b2608e31d0693f936499b24e8e24390aa514aa3a3a94886dcd8756f264ccd62e9f))) (br 135 (k 6 15 0x246b9aae9fa4294a82a4a7a4dc7d5554c28d4321e3a8eb124fc25554c4834fd0323f21a3a3a95504834f48726d215449f55e469484b2841eca326d579c93a98a5243a54c540a9d2f) (br 131 (k 6 10 0xa3274f527f2913b211fb1f4353507ec868e949029aa1a4fcf54d63ea709549946d3876ab91e3e5365297843275573d6269f94e9f) (k 7 26 0x4f53548c4f5494d54f5bd635ad0d91b463b62c2af234ed214aa829edcc4ea62b29314a96a949429f8f6978af132469929238876318e67f028a553d1f4ce1f9424c8fe43a269b16c7314d3505c2b50c9aa92714aaae1f8814c946568da28d3a628f20fe3ca549aa649d57cf6aa93513c3b484372555512d234381f946875a93626a84a7e94a7a98c8c4726c7f58d534f8ae2da9c83))))))))

set_option maxHeartbeats 0 in
private theorem p1_1 : ClosedState 117 238 (0x2000300200000000000000000000000000, 0x48243a590000000000000000000000000) :=
  (br 97 (br 139 (br 131 (br 87 (k 6 17 0x774c5294bc94ce5315045d51ca54fd2f28f375558a54a933520c4a515538e29aa5eaa906b0a92fd1fa569b28ab1a54aaa52ac70d) (k 7 20 0xa52a4c1334c52dcd94c55522ca1116a49b262ce49a8b197255d3d3722cd9435499c957524b722d5a5f244834cc90a6294aba86a927710a812aac52440be7720cb9abb4658982a3cd54e5490d2354a2a535558a1459b22aaa1364a5335355bcfc9322a5498a6c9ba6695b2f)) (br 83 (k 7 20 0x15f4851927d59535274c557293353149a90d485151bb354c529a4a322e69f17d9a6294a58c64fd5048d2b4a946d27ab9212e4b13050d4e4cd464a950d3d1d13f9aa8e2b502b3abe54856a0561314a91dd294d6922c33f57ca9205195cd472954230527370a58d946629353f489434338d6a5544992c4a12a69eaf) (k 6 17 0x698daaa97abd7f0160433b224814e46b5255a7f2a529284ba912aea66aaa6a66cfca35b98a106358aea0aaa51ab4891a53515ac54a55e77))) (br 79 (br 87 (k 0 0 0x0) (br 151 (k 6 15 0x149184ad4f4f54a49ea6b494f4a13d4852a51506a6ecd4ea88949485b243afc529523095a831fc93) (br 147 (k 7 14 0xd9304ad1bc8b294911844461a98a02aa9823366a4c9113354a94cd57f4fd67434694445355a9ca429aa7a94d2531266b6a6a52aaae68aa6add2a4ad264cd26b57a7a9e4256a829f91d54871509325294e29e22a7a6221aa54a5115c46150469a48451f515215b2bf) (k 7 20 0x30eb3a320fa9d2953da315c759aac2afa8290a9298a762eacaa8912a78836688e9eb712854f59c9957d3b5694b1b11d1b4cd7a8d22194ea4a2244a524888952942b715a8f11d8d91ea4ab69496e6ea22d9)))) (br 134 (br 131 (k 7 14 0x11549ca6afa9fabe8dab25cc8993a72a529e21d4d5c49c95a41a84d9939374fd334e6368c92657ac4528af555398da8a7ad0411f554e4af8d9399fa9ea6d54dd224a72a477214cd5c48d4fe4e8acd4a286e90e6691a569573f5c6429aade5553f28a9fab64f11) (br 147 (k 7 16 0x9a9222b54a439268f2c51107e9f8a6912247d455455890a669424dc5920d1153d67224b1244a3568a15485b23ca11ad112a4b70969728c8952afca6a7ab8a2a554ad4fd39534875c4a9a49263b89fd348763e22a7) (br 155 (k 7 18 0x252a4b111615f4b21d8d3348b4d4dd28cee539525923cdd3054522c7f334ad2bca54d55b9f9631d23abfa9e2ff4d9f96252c8c3baaa4395e9ac544ed4a66a6a3b9521dcb725c8b2b2afa66a94ec7f4790657942218fe539220ee815550aad1465094ecd4d4dd1b257ac440a963a57d41224d91a4b910257942b12a4f52aa9fcd49ca3a9fa96365562abf) (k 5 10 0xa72c53d2765790f214457f135296aa9ca9f1b2b4dd5b95e41b06d391e9dc755f)))) (br 84 (k 7 18 0x42afcb724c8d2bca493257a32b2a4698a5e9bab483a9d014dd072248b24caf2145d2ac9ba025ca924194e49a5e42a12759aa2a15e2ec650148d27455622bd4ac508ad1e0e4ec8b1b54d5f8499baaa4c84f5558dcd515424ea5ba4608988a633f48d372355af51573d4af4d48756cb122ca59f96b0865090e379169890a529233f57d011757e93a431d) (k 7 20 0x4b91eaf912399229396e568fe5fa768ca9428c732bcb71dc9329c7f5692f6ea7a94a63154d452bf45694a6c95611a56a9280a964197d474ec8757b1435a024698a4b94a5594249b34445319f91a6c94b1d1220ba52926dd45499044b7501478ea49ab535334c58390e3fa3a28d1141c5551d888ee3aab4972e4fd0d222a2a40a84d93157e8b))))) (br 85 (br 131 (br 128 (k 6 20 0x2b74551d3f8faaa42aa643a96c52dd330952763e57a665b91250a7a489355c9332150458a6650922469325ca629eaa549304ad1497eacc142b32de52cd) (br 86 (k 7 16 0x111334993f51524ca10cd244a52856e8108f4094a89a9ac523e8c99a19b394f6b6aaafeafcfc3b54c2bccd154593f88a668aa3630ae4a1224813b933464a553cf5454a15bc35310eeaa9626294a02ea52c4c58f90a8aa6250a5f1708f528be58a5428511214fe3391e529325892ab3) (br 72 (k 6 14 0x33411e29cd4f54c5164292a4cae4af4a439916a68ea9ea22b1045429167a8e288a427f66912a49525892ab3) (br 156 (br 44 (k 6 20 0x1e71aa5a8aafac2ae90eb2a3289ab27ab15552dc469830d0534baae59aca7aaaacd4f408d4b90a9f90e57cd4f54f58a5bca44b966b1) (k 7 19 0x52a9c7d17d2f47c5d234571578faa68da6630a5e43a8e3f48717caf1dc8d5362e0fa5f64d654f54d22ccd909174651b44d210fc711dd66c55250d1027aa2698a522e91a97a7ac108b4d53d62966b111f514763eab630a424491f352354d4f58a7aa928685bee699a3735524a518d4727e90a2e6299a954f572508955898275)) (k 7 19 0x129514fd3d424c9944553b9a7ac4a6a979524b9eab7242cd46cb1131a7aaa7aaceb9a96abcd4b14f4874cd8a60932888529fc9959a5e102669325cc845cc54f54bc6306f4bd5b5ce6a58ab2954f5110b93b91a8f9329faa4eb47))))) (br 151 (k 6 17 0x55cb94f4a919a9f65c8b59d7f554ad14c4aadc4f9225c8fe57c5c8751d3f0fd5346e9b2b72a49f2be2e7aa2b13) (br 143 (br 87 (k 5 18 0x2fa5433c5c6f9a9fa9eb150d3d509264a92849d294914749f) (br 79 (k 6 13 0x1d42fa04a1072995743ac84f52544a94e50c5ca319ccd1a440bd54e509128d80ad1b3aa9c8b9a8f65191a2b48d4251ec1) (k 7 18 0xb94249a9ed294c406a8d1d26a27280ae4dd2761a449424ca3a94a362fe98c755d4d47a8be9ac35fa9091e8ca8a7aa7a568e64ea02c528502488a1505314f491445014d52927247a7a5ca2266ac64696256d3f48eff0d0cf1745851c7325ccd1bd572166a4e9faa294f55d293ba32c54aa9ca9))) (br 137 (k 6 18 0x19a5c8ee599bd7321b4f15a628b33154f3789ea71fc594a19992239d5c4f2247f2942cd25313667ea7a52b70a7accc19ca4298a9286a7c5c98aaf) (k 7 20 0x29333314954549f4c5574d44aa6a9492286a724f99a9f265595754937481604a54a53f2b57346eae43547455434f24d1d08d4d5414c529314cd1dd15a795a43a3a53d0d464770394654aaaa528a97f8eadd1b29e5b99a973f8a9b7645a76a5932674a4de3751d3f45061aa3a3a7eace8526286c544a9824299a8d9127e91a3ba7f354faccaf))))) (br 91 (br 139 (br 137 (k 7 18 0xaaac28cccc9f53d2729f2909f94aa29c95a8c8b2ccd21465595ed392b4dd2949529d5db29633f55c9ca7d298ea1215a44ac293cfd4f27c14ee64892e409129fce61aa11415561a9095a978ee84a6294d241d4dd14a509673f1bd3352d578e93f4ccb186a5297b644a94a1932a55a349626b234a58e94623a58a824e94b3727c371be1aaf) (br 131 (k 7 19 0x2952915aaa92a1d565555499ca52fd127190fec09fa52ad2aa9552b66623257d55695856d5f4779f875a083f92657dccc1524d99cc340d6af58aca4c8ea3696653a92434af52982549bb354c4aa959569b38b2b56d5e5615454b60555a78de2955e90ac614a58ab5616065e94a6a98c54cd) (br 151 (k 0 0 0x0) (br 83 (k 7 22 0x3350d4e481234b9a7ae6a3cd4fd4cc3a8a54c515254fd4fa1a3f6725caaa488752a5392e4ee56d251d0a51d66e3bab25364e4e952a5d1e2a86a4294ac6434894a5651de728ca7e2329fcde3a488b8ca4fd555094e50d244992251d4648d59d3ea121a8aa3293) (br 89 (k 7 20 0x435310654653a45b7433461165553fcdcb913529461254714f91648a7227582359734911d2e4dd8aaaa37932a09129a90d476ae948ada49dc5883a868f23b8c2aaab4953f45297234a1339485192445951552d559ba331d4a4fe5552926ea52249521e7e4c9194fa844b93e475428c8ca2a9525c88ec5541569124891d4ea722b49f4cc914a5394648c93f1d2e54ad9) (k 7 16 0xad8e933651329503ca1b4d584fd56c5549504b0a72a08eaa4a775522466ca444cd422b47465293354b3a8fd48909565515054952d5a256734f15b1d3f55153d294e6ca44ac28c84e4ad506ca4497275585b2a4a6a66cfcb2aaa9f91aa9a9abaab4d98e846a3a2aa62a4ab4fd2e4958aa1aa09129aa52af)))))) (br 151 (k 7 17 0x3f4dd51cb1454af0a5244cd4c49356a8a17238c54fd24d1650a926e8754e4912b4cd4ac85090a79d4952b48d458bf4d532849194455d255314d5098a9096eaa456a4e9f932469ba98a2b13262a4a7a7aa5222c889627ea2a9a9ba3b4a49953d414a4997a9125895a1c5ba8ad6ca55f9428492a00d505393f51e9895f3f255154a6269f) (br 131 (br 134 (k 7 17 0x1eab9c9c5d25c933f4951eacd574b1364af08a162add357193a7a8caca5254f594af9aa420ff872462266abb555045354a3baf3493d4c133493939b2ac95eaea42a0ce43b9ea589264443a9fc952948f5053f4595ead) (k 7 23 0x13923cc12964ef54c5012649352d3f574af465474544aa52a7a229fa7b55204932248d194ad5b421c8151cfd3aa9545284a4a8abeada9fa55352e5ba08252916ad14b292e4952bd314d62a4f4a54d54529d9b2119a26293972a3abaf5294a1524d92c52225602262f5254b14655a2648b4c4958aacca49265cab25096252853d6f2fcea46cd4955149d2b5797aa628c95e22349132ad2bd372c5314d62aa9)) (br 155 (br 134 (br 87 (k 0 0 0x0) (k 7 19 0xa5254ce25ad6b7acd6755c55545a6a3252cfd4123c4897e8a8ee5688e952529d5155753f535ea00e3694654902c69bb1d2445693a3992246ac4b8cd5b22ca74cd375354e479524b1505152cc8d254a54391d49e7649a2c49d194e545a695aca85ea5ae217e692e5393053d274ada491e528549bb1d11ab1224bf23a48a9515508c129555634890758e94aa7d2cb890e3f9fa9fa9aa2aa335505ea0bd26a7)) (br 89 (k 7 23 0x1fd4f23d494fd3929e0dd8ea529cac28ca6b3f2256fab89e8a91e3f8ada49dca4a4eaca729492280a322b63a438fe2aaa294b1d49c9553c99465299fa844b5cd3522c97164b119c5f28c7f284732963a0f60247912a7a72488456a6448e69914545524a55689fd5549205192953ad9) (k 7 18 0x15566a926094a8a93ba3a324bd3d1d14aaa9228f0962d9325c9ba52a52aaa0247cfcb12bc5f922479ba8095e98955374934ed192bd470ba4791a4a95e848be538e71d1bb1548e6a5694d44caf46475294b12f28992a9e94e5094a7a95f1d232992fd3d504811d4b13647b22e3a9894a095ae8be53c7531225eb7f9faa539))) (br 132 (k 0 0 0x0) (br 147 (br 137 (k 6 13 0xaac44a92846cc549514f4a62aa0d2539334f556d8755466d14a52a622506024aa7298cfc0adea3d54252cee6ca2253e670d) (br 167 (br 134 (k 6 16 0x334d9454ad17e9cae64092e52952f514b4911ed99a93a5095a03a4491a56922a71bcd9589d4454d94cd1a2a4b19a94a6e8f5365571deab4d) (k 7 15 0x1451356c972992c4a1294b5aaa599b252ca42a5355c4b3a4aaa94a624cc54a4a7e4a86c92aa3a7252a34c1364b3b8ac29ca623093260d344fa9ac3aaa98a92a3cf66a4e8b32755352652f50255475554e5ccd4adb5a52a6a82988c2bfa8eaa93a56acdea80a42cd)) (br 173 (k 6 19 0x951ea474a5454733d57f4849528557b5a6511434935245f22a6eb06589667acf547445451268894b3554d31265295253e445495f886bd4a52b579445874a549515614c4995567ea7) (br 179 (k 7 17 0x1354fd454553b069aa982c6ae24aa8a8a8bf999229ad24cd049a67719a93a56aaeaca92a09633d1ea8a92a909269aa9243cc4555351d49529ca1485bb0109a8ef7160cf29aad650aaa4e94abf31e8f17e4eaab4d1837f21c554c15169b3f53ae69d85ca2248a6a52afe670d) (k 7 17 0x13253d55111163d99a9ca7af54cca54541a4c19fa666ca770d27f3108b4453d99982529ea376829cd244f6fecf92ac7a2252a624f91edd304b10eecd294954ec8b4cd3d24e6a26ab7aaa50a22bf6bca7294f563c95a987aa6a9f255914cd39a482776f2757f2957e4ab1f3354e1b73))))) (k 7 15 0x15521a7a9b3355fc5699a9ece4a28ada9d33889119a94229a6f5156729ca156d35529fa4cc844ea42a2b0299a926ca833114121b33576aa9ca32555ea2967aa9cb34cca19e932594f529ca9334c198855666608beb361d1958e76d39bad92c4cd295112ca909825895acbdc4a14e4b3132ae9422fb0e37b2ea3ced3dadc74d921c77184a7485ba669fa9ca7a5081da7c6b1fd1d4e4a129dea52a2329))))))) (br 95 (br 134 (br 143 (k 5 11 0xafa5d3b4dca54fc45c9c6f41c26a6a5492c6f475113a8a223a755756746d4a58e7ea7) (k 7 14 0x9da2c614d4a74cd456c94a9da6aa095e53c75490811eef6b390e59c6ca294a6c95e9ac544388aab5394593e27d4e14aa2a6b4f4ce9226b33565b229c9d5e5494cd4d5fe229dc9c4ed67515354e5274385269aacaa65b5053563e6e5785d4b71b4d54d2a48b14caf63d4f3f14e145b8dad154e58f296662166a5557f4f533888a557a8307)) (br 89 (k 6 15 0x11643cdca5252b5a0248a129cd245d45a66378fe4193e5290a9ecd5110a68ca3aa7a6e9eb1f3f15b072129494a4295a4ba0ec527efd) (k 7 16 0x26b1f4bcd91f54d1d4af2148fa76a8a9a6c90aa2aab1926a808bb0910684a4e42a949d44422c9d18912369322ea9ea6aa63ac5445a7e4194e43c7447d4a4ba129e916252889229eac64a555444d94ee4eb5a5f3524e97a7aa794e45a3f3f6e92f8a84c9171d1855a06729e6a569063e93a4bc7dfa9f))) (br 87 (k 7 26 0x5f8387aaaa27171054d29d3d2651510a3090643a7624a12465153f51325284a2a45506a4a32958ba7a1ad0744d01535174544917552c527f356155352d4f12e0e5187e9d8823da22a6a7abca8aa094e8aaaa80a270d4749f) (br 79 (k 7 24 0x474215169a8de3091d4a93551d5d12f1a94717185062b6131f1ba89a3a7e8ad1d4695fc6127e850ad33a129546c0d4ce368d225a36afa52a58f85292a40912438d30d4a409b751393a9c86a3a6e95d2946fa4a9f3b225570172b52a52ce53f2774153486b750946429e1aae9476ea7e1f947354a49dc74fd21a6e9fb138ba7a88acc7d) (br 83 (br 143 (k 7 15 0x19d49312a2894a8c9129ea7e9a88d3f5132b48da946b2be931bd7240c341d54162abe84a228ea268691aa99398246a723f90ab19127e9268c8c2a8ca44e53528d8a54a92a09ba86aa28e935374fd4a4a3315265cc5c99) (k 7 17 0x171465396555f51459ca49944ca7aa656c9d1d10d3f4ea8eb26b995b1759c949664889152880c35151d47d4a86f21d3920c7d628a2bea465287f0d425354a5151d49fcf50a56d245151d45d55255472967e474fe33a9e5ca845cd074a53d2643f5995b1122e94a6eaea8a91af69e90d56d394f5455ed234a69250a2244ae693)) (k 7 22 0x5bc8349b052f365112853f1064887e468a17ea8e8aa2262acc8a88fa2d1b245331be1a4c89ac7ca124d5544d4d5254106ca466ac2aaaa6a825694a5090649c3441c55098ba0247c40ce5478f8ea52aeaa08a39a9baaa9268ca9a56a9284a2b1762a3a1bc81465134045951d1520c8d244c52b47ea1a2fa6a8ea324486e9fa7f234c52850e3388699d1d3f49d2348937907174456697))))))))

set_option maxHeartbeats 0 in
private theorem p1_2 : ClosedState 117 238 (0x2000300000000000000000000000000000, 0x48243a790000000000000000000000000) :=
  (br 102 (br 91 (br 135 (br 139 (br 122 (k 6 11 0x2753337224c12cc275325e91a9f92a5e8daa69838d4fd4e2c860af54d24555598914bd2728d6b5cd3731) (br 155 (k 7 20 0x57294ed311194a53f252a550571599322955a5cd34950ad4fc79599126ea768cacd9d2b45b25c7b528eab88da132935ad3f4a9471d28254e76a7a7e9cd5423a95ba8da60966aaa82a711d52a724992e98932b68934a96a51aaaa7972a0af4988a58c96a56a7eaaa8303) (k 6 17 0x9dd355d5643291a4a98a4dcc52955d270654a55d40d6653a4c9f25c7f465274a53f2b4a3a9cb528d412245d69a8eae69b98d6c6ca761023c9664ca765aaf4d9256634f))) (br 89 (k 7 14 0x9eaa6aa92b29515113d52750d312224492ab2c841268aa1855aaac28891a629ea4f451cdc9dd0d4f3d51125d2137d0452a0212244cdd5594a4e091a6a954a8c9124fa34ab4c6064a8b92248d4c52149a9e43ca44d24d475951d5044549d3d8884e92a7f21c932357a445eaa7) (br 144 (k 7 19 0x36461e86a2a4e9fd04952f4935cc51495a1a9e49a329912688a52155112b4892653130e94aa69330ea3a7abd3394f40d4ba6ac2ad9223793f5537585294c5224954ea320a69891256ac34353d6b505199fa9c4c94e4f94350493a873d19489315455ae06bf) (br 129 (k 7 21 0x14d13f2f48d1fca324d4e4092b294055351c26cb52557b51662bca0288c9d3b29ab52554540563554a51e5415c4c13149d224b99794e9dd0c1034156495236625a94e9f8915748d56ca324d4b534bd3054e4ecf4a520499256520f54c94a46a9c53ad4a2a54898ccdc4c94a228da8897a4093e6096a14a5c8ba6d2f481504b54d840dfc9155afd23) (k 7 16 0x4dc8d5b4bd3b4c4bf16a6049ba029e96a949649324f4b2e64fa52a0a0288a7b5d03b4356d4527c958ea5291a8f3f3d54e21818555a19267727d0148e7aadaba3baaa8e9024c9ea93927532c64f5314e54fa193d4e51d29c8791cfd362a69b204972649f07b25c9f94a62a349d7ebd))))) (br 95 (br 129 (br 155 (k 7 17 0x15d9a8baa19eaac96a99ca56153429d415ed539aa76529678f49c5d50551274b3294b5575339497b55075204b5294bd94a8a86ac3012972f26ab0ada9ea9a2e93a59c671a938ca2f93a9994ebd96680902a09fa9ea5e86acaad) (br 151 (k 6 16 0x1554c55d30d7d1fd3d9495a16a99ca567584ad2aca5808e290dfd4144400aaa80a4e2e93e7aae535) (br 147 (k 7 21 0xa6cc521434c510d45ad487096bd1169d26abda622eae4948ada24b58ce99cd53f2d6aa86a44b3444a520416d4e328ba8897a5296a0fcea4893a258ce889646f1948945946408ee59986a0a769f0539722fcc50d4ca2252a7aad155514b594ace52aa28688b2d4815eac301) (k 6 19 0x30e75adadb35534a52cd5b458b2408fe438eeb694a6184da9cc3294b51dc6512d3e599564f5455360299ca5412b44fa6a52a86b3a8a568e25cc450d)))) (br 94 (br 89 (k 4 9 0x45c754f51c184ca814d4f511443a949f) (br 79 (k 3 3 0x264a517c77) (br 81 (k 5 11 0x49c4545a747b20e814454725ca52642646d1c66e9c9364b8f640ac71d) (k 7 22 0x13a40ace4ba7675575112650123b015d4f55147b1b5354e4a556c794741c55b8ea727ad0d11299295a819ab7434c5333f0f645a6aa59321fc6d2ca8b1ec97505398ecdd2f51d2701c54b1fd314ec851149d472053725cea4c83c93236aba98936a72047149c9f9021c5163a8f652a733725d478e80b4d24ba62c69564d8b2a68c238a5e2ea5252a74b52060333)))) (br 89 (k 7 18 0x83c85014dcc5195b29e8ee449824e93b4fa03294c5192b44593a99834d55451233526c9f9f9333655b9393ba38ad61c744044f12cee4e9463793e4490ea5045cd4714893a19d1d56d194a54b1115b1fc4d28c972753b93a3229e9194986f5) (br 79 (k 7 19 0x29f35474654fc4a4f29957481358ca56a429794a44b745a8f301093a0f310bf0d4bd214ca025ab646e96a2f9b24b9231129c568be378ca4ba8e3ba1a53bd48892e7a89d4ecc11945cbd4a528f1193a8c9b) (br 134 (br 136 (k 6 16 0x12713f9394a618ca40ab4585515fd3f93a874726aa389155a8ea58d64ca9c9b204dd504c39fa76b99471d) (k 7 18 0x1374fd2153cb2a7e43a66ad4049fa95074e4911fd430759394aa3a7f1d5053222d3f1948948a7249d5a90a029eb0c7b2aca5aa21167793a72839726093aaea9ea0a42a303a936519029cc9cab9a93ab2a425147954c8b011b8ccd3915da18de5fd43999374cd3550d869dcfca994661a7e9cc9e3ad9035cdd2724532a8a7240a8eb2a82f5)) (k 6 19 0x26b4f5e5274f52f5155d50446532c351d4328c4ca6531585355b539315659fa3280a0e5193540a52a0972d929450cfe4b9365193a514b2a8abd986ada833f4ed2f28d2745a5311)))))) (br 151 (br 137 (k 6 16 0x12b11294774c44cc8b2755688aba499764f92e4ca469baf4754cd4d294c525481576529ba72569fa98825cfd4d886753d49f5e9b317) (br 131 (k 6 15 0x53c8b2b4b9a6d6d295f57b4fe22b29faaa93e61c85371ea4f9ba569724a9371751d514fd7b2d52122d3d56cc388a2e4fa73352caada9e80972a38754457f4e5a34f44ac0480ae6669b93ebd) (k 7 17 0x2f602a2a7a88a96b2ccc4d53e45ab24895a536028caae9ea232305e58cd96054d22c9140555909eb452ed214c55d4f5114d5af50430ae606624bb243012d55d444995ed0c9345c254bdb3a9626a90a4d3e4b898a32ab93e938ba7ea791637d6caaa9a9e96aa7a32a395a2deb3d54aea627ea82ad53d8b8ba724d57aa1a8b37))) (br 131 (br 94 (br 79 (k 5 14 0x3ca265da9c9928c2187c9b1ec652d41c96a4722c59a5c5b) (k 7 17 0x6b30445129304a38ba667f364b522f3f1fd315c56317ca6218c25594b5188b2273f0ab4594b9fd556351c60a8c875fd4e11655ce49528c9d5c8aa97d364b9d4336b9a6e98a523aa2ca310c4db049e14ab2c849549c973f8a74cd552cca5255279f96b012642264e85e23a1a909dc13c7b53876b3a1a909fc432d52a4fd32439464cd2e1dd36bb)) (br 136 (k 7 24 0x2e2b2ccd3f2ed470ad95a51a8e8122cea114ad5295d4a93f2e6bb51d4b25c6fa2c8493ab6368b69529c552346b2e4972d6e2b9aeaa894645aa661b1aa3cd41e547194613f87f5692e6189e37acca5a26619465994a4aae64ba6a14b899173f434c3187354eca3938a58c8599466f56c5b5cd8d58c9744c8b26e529f) (br 122 (k 6 12 0x59a72aacd49d4ec9aa65792d4ad186409129f5549952c9128f3f9ac5d1309f45d554dc992466a4eac629a23a7d374e5639f97729) (k 7 21 0x3f5395469eb48699f9862d98a99cd45466ab1cc45354a5161a46a7a315334dd3d52c9f272619673f3066b191864fa7a51a9a598fe80a67271390a8a54c556d6d2cd5dc4a8633259a54c356cc5304a39cd3d274de6a1ba9ca034f4c57f65d795155b9fac72913f9fa6d4aa5a8eb18beaa9764c93e3f95a5cd349c9763f93f2990ab223290a26a54c5665a85194a4eab6a5a7e599ba4f972569334d8ba1ad9)))) (br 155 (br 159 (br 94 (k 6 16 0x14344d1749d1d4d52340c89a529ea4e9187e3591646acb132ec871cd555848b4c54348e7223602234a55144eaaa39cf4478ea9c80a828b9fa7aa7298a6aa292a4cae40054a9aa8a4aa9eb3) (br 122 (k 5 13 0x2550d48cb553aed1730c93d55131ac81141464751fd4d4cab539) (k 7 20 0x57b92d4914d5434c9770d4a54d08d6eac22966a234deb330c4caa29c96aac97222d7150445ab4b5314c32e5358ba529191d197374794d46d8eaaaa0ac2a54057110ead59976d9061cd5272d54e44aee9ab36a74cca551523585414c50d265764a9724c53d434a5aa85391729435455c53d53561808b5595315053d5689eca5175356166d35435195556703))) (br 167 (k 7 16 0xfd5457349d4555d2351ca754d479a94aabaca91a7289a8299c354d131aaae64b91656811529a89227725d864a626a6aa69cc5c2ed329c96a4a5015053546a464594548d3145d292a691cd52a22d3145d414d4995caf453557514bd234959ca7626ad92348cced222955ab3) (br 183 (k 7 20 0x1195952981a2c6b28d1d24cbb4e42ec798e94aa1a66a0c348e986519773512954501555472ec614a932bd0f31d4e53350531255014a503574935153549ee649ec24d63228252aa2aaa0717464892546125d2756acc8ba768ea02a3902a1987999761a48d584b528c992550151e066188b946a2a6ab092e6092b1d40503599bd23) (k 6 15 0x254f50b34ee3ab2a665e94e7aa8291c354d4a40b4ca5cd942aa56e62b5512e4dd6c8de3594e0ca595057aaa8454a5ea9dc5c3691240955599724a95a528ad8ca465ea1b03)))) (br 161 (k 0 0 0x0) (br 139 (br 137 (k 7 17 0x3b3f50d11d46666a7cfc9f0ab52d212648b3a916278b29ca62b6a6e7e94ae61979fd2c8b4f92e139a6abab692b21273295450da7af46eae68ca529392b415b46122d7549cb554497375294c47f5fd3e93052966aba725595aa5cfc978ea1ad904ba7d6361cab52e52f5) (br 167 (k 7 24 0x13928d3f1bd0d27d1a399822995a4e91248a7ea58f6558dea9a1a9392a51bd48b296a992a46aae199469ca1a93af5212762766cc65319c9ea948671724eaaa52aae6f254bd0caad9825c92a5ed2c938de61a5d3e12a7f55ca527c5f1eaab25d222755ab314e4e94659ac65e42f9d52927d7a3795a9b) (br 179 (k 6 16 0x99b369393e6eaae23dfd4b1473d535305595d55154d414cd2798889a5a9a62cd55563c97564f540d31545338cacc8ca629b) (br 173 (k 7 20 0x252a5a62aaa066f2449724c7aaaa5f4f8ad504ff6f0238f26ea7cc5554ab2b51d5066252a1b7f089465414a53117d0306b9aaaaf51cd3e66cfe5e9164895a5d69655cfc0def558d0d464abbf8a9a5273435271ac86d2cbd2b5214748b2ae7ea7075aa9668e8bfc0c6b16d6324c470319ad2d3ec78f55d57faaae27ec0c48acca51ea810cc8cd2d21434bfaf4ad474ab58e7e9b) (k 6 13 0x484ab37529575274cc86d2d9f29d1925c4d4590ec4326cce5c8ee9d4a495244c119c612e52729e963992e9f))))) (br 137 (k 7 14 0x48ca54d1337d2fa5c33404b3a7b0e3bb1ea5af531222246bd1bd114593a01d453169b21116bea724c92e4e8ca5a82d553a8d1c2b4d960d4ba7b1b45246230d13126551514f54e57a4354551d5b2462212352d3e5696aa2a8f114e4b33169b3f) (br 89 (k 7 21 0x9130cd951d214450d26c6b174812749321d41294434a5249fd014749f822cf4c5254f529511538a686a7627ca756d4d4c5294fd6761a66364f527c5f2b69f4b29a235295fc9d05e954faaa45a729d94a8ea029990e6f0fe3791613af5444ada797a97) (br 167 (k 7 17 0x6b54d110f522c99244894c53e54e8e4f602436ae56c8d4b11186a6280a9a9094c09a4680aaea3a22a313e40cd53f505012948d535296c92a458b8a829ec054b1d421a7c972049d4fc995e8a622e229b2aec3) (k 7 18 0x2072330c2637316d26889ea6093a3f91691a7c7aa229aa82a598698aab3f28c5fc5f3793e5eae6b3a9649a625694ab8a2286a8a9aa8e5cd4b07cc12b48922d26a981f445869f0c381a728ea973f28d4f5b25d33))))))))))) (br 97 (br 139 (br 83 (br 79 (k 7 18 0x1fa8e88e869273915148507a395f8dcc527089265194e45f1dc73a79759c93290aa34f65d4756e0e3fa4ec9a3649cd42ccfca3a7286840cf294b2f4f17a818ef3f1fd9346c86b04919aaac4e53f1fc938ca4f4b) (k 7 19 0x55cad3055f11a34a9ea1245731fc2b4ee5991af540c54521988bd869fa3f67299a4e21a672cd33484fea59074c4f540d4d52e7e1b4bd4fe3aabd1c83877ababa90a96993152728eaa21abd226721dd22598fe60883aad033d47f52e7e8ecd41a50d49e9e4fe328ea0621a8c99d214d4fea517a93)) (k 7 15 0x28433a3a99aae7aa6a3f91248acca30be508d64cae65196a979ea55a6e2f946c5284894b97a59c1cad1215451b3392e468c639a7e02e50bd4ad194852f94a126868d290a32674d5574a5ba17cd92250d294bd4d49fa8eb9a6a9da1add2ce0e9f)) (br 131 (br 134 (k 7 15 0x4fa7eacafc89304b37aa72a885194abf27e773560451830cd55f53af4aab644f97a6094a2967253912a8a7a378aa93e9cab69fced4f9ac9c1469f564bf2ce6abfac6a8a7a509b31928a51ab606942946a722cd91b275142812ec7d1c57a37c844f53f2f50a5d93f5293f8cab29a8a75fd6f4ccad4fe4f11) (br 144 (br 136 (k 5 11 0x4fa8aa7aca9f2b54e2a9b371294c5d1c539459fd8c4fcbc97a7ebb) (k 7 16 0x5cca72656594d158f375734f9325f95638ab65389a93a948d13e5faaa5149fa5e3bb1aa7a66b9ae3653155594a14534551dd326291a4496605d2153e3789aa1314b328c892654ad914653aaa4b8a73a91a27c555451c54f475b44f975294288540826d85772fc711d4a32048552af49fa8a9ca6651a9ea394f2cd7325d4e237551f49951c4e6cb3f0bf4f14ea3a9e2fa7e9f4f52f5e97735)) (br 94 (k 7 23 0xaaa7335205312e24189fbd4c149d3e5192e9ccd49acc55f53a9e2e902529b31b2845f4bcbb182408fa468b2b593e4588620ca54dd392ac87204bb2867e53c7d0f51f487539464097f395bc5fa9eadd553729e51aee6b2909eaf65a942832fe7e5fe4e97a8f11262b0a9b01) (br 154 (k 7 19 0x1354715ca5444ab1556fe7eb9b1e7aa8e24622a72361839fa4e9e94aa72cd4593b262f906d9b5ec7a328d9deae5da622245fa0c7d53c291dc2fe523ea8ab4ac28cb7434aecb34c676a3a5e264ad912554c153c6cbb4bdea27ea785451a1cc9d1953976b2dc52f51e229f) (k 7 16 0x5753d53e529d9fa93a367ace511514ad555474c49ca36a2a7a7aaca98842dc465575652e25aaba2257eaf92cb55d50a249826eacab6a9a2d6baa29bc559066091a429ea59a04ada325da965210a6e97552acaa28b5b19572951d2f2ee229f))))) (br 95 (br 155 (k 7 22 0x31ea1504d94c45aa362333b5354b3503949e6a5293f51672c7942a389aa7a3aa72a709a9fa948b28ca18e88b80af41433bd2c3b33a7259916998bd22c871dd43565355067e2cb7facaba4ba76a3a7acac75412d5393d440af44896a40967350bd5391259a72a528e36515752f48ecd5515553f29e4e2771d27f353d5398cc3419d3f94a8aa894a86955584b34fd759aa32c791956a5f03) (br 151 (k 6 15 0x119555395153d56d470f5ad90e3b9bb3553d272951140453d5d4c53956d4149e7627db23662250c842529fad9063f9294454a2960250af45293e4cafe49e529aa2303) (br 147 (br 136 (k 4 9 0x14fa3b754520d7f28ea5284ad2b2a8a8aa7) (br 129 (k 6 14 0x4faf46f29d5910aaa9125a8e25ea1a99244752f4813167a99a8aa689f4cd4e4ca7ea8ca494a1a9fafea6a94ada9e409665194b35) (k 7 19 0x10d2850129ca514556489244a12ce99a731d868f2a0a62a68a3c35399aa52d92ab1d204a54fd395b55156499869b14756952d759aa8aa6a8294a4253535565395455559d7f4feb73b16b459321326cad650c745092e3a8fe4090abd2a2a586a82988f21b298a8f6b22d3b19e6b73))) (br 163 (k 5 9 0x4f57f5b53152efeb6ab69f484c52d662aea6a673d44e5878691d9e93dada429dacf1b) (br 83 (k 6 13 0x222138ae439dd392d285434a152a6a9e90e88af46f2249a90ab58de52922439124186746c569f2ff03) (k 7 20 0x102912cc69314b51228198a8da94a11d489265591598ea065eaaa52a375f0489d4992944b8ea425ea228d9069f4cd3527a8c93e819ea988b35c49f56d5f8d856575ac889eaaa8992b5118d93d40d6d186d6508509064cc75334446b237194a4458d66ea7c5e8ad6bbf8ab314632d499224a14a46f07545ac6774d686874e4a7a72b8a522c690a1a8c9ea5694277a189e9ea50aba8ca0729bfa2299ad777)))))) (k 7 19 0x2f68e37983314048724529294ad246a2ad6c38deada525998252a7c930b5c75554f946a88aad3e629ba733546c1d69e60afe2ab3d20c775ad7a8ea370d27b5f4848e8eeaaa8a9aa8e27e06ad8838d912568a73f29ebfa66a2aa22955b11)))) (br 85 (br 95 (br 83 (k 7 19 0x23a994055351d3d0558ea8e3da9e5d8fe33c44b9176a1015214ad4e47d58d47a1c7cf509cc1d0a4cc19c7b29abb3f52a221a5114c61e8f8fe3ea8e21c1354a8893a712e46941942bd24450d395dd733d5193a8ce5353c7d4749147c839a80d223c754f66e7e8394c8388a2c1e511304493d47d158de458d29f0a54d49f8c93150e52a08bb2b5011be3e47d2987b2703) (br 131 (k 7 12 0x4d47f2f5227aa1a8895a4e93e80a2cc52941be225094a4a4a5284ad15a37c456614b90a8a9ac4555294bb8695540547285115eccc29b3f28e428d93a98a527a9354851f1c4a1458889d54d4bd5d5cd3e99) (br 163 (k 7 21 0xa559e6aa68eebfaf241a728ed0d3d287534c4874fd734040fccc8dae6272909dc87a1a02378762658b58e7ea9c3423f35436c68890e37aa69f9bf41ae69f2a6a19023f946999423e94abd030ccd39535675153556d314f67eb3) (br 67 (k 7 18 0x2849d3145ea6a2a8fa4e9ea62a5e8b2948dace90a52556a6b18a63d96797a062748ba1c451b54d214fc7140529252b3475594e49f87ae64ec80cbd7346cad22c53207438f9532cd4b412b29a94a1071d26b5526b635dcbb2ab03a18b2c455d554c5bf9672b4c55fcbb405194865e9cae733) (br 179 (br 153 (k 4 6 0x8ea6b4315d8b88a4280ab28ccbcb3) (br 82 (k 5 11 0x81a9b21374573f5195551b4753507733aa6c9a36bfa870d) (k 7 19 0x23f411f49b435012843b89ec841f94645c7cf54349ba0a04a2a1aae98a7ad65191214fe7a9da32baa9aae9ea86983435738fc4453d41b1ae659aa686a868c92288a3651977351351551b276baa9a7a90c74888a6906a2a7ea0973314ed11819fa8da3a4753f50e1aa989f9774553531474fd556423b90aa0ad28e97286b267aa969dd8c97d0d732c6a354d1b9a8a319cbb5cc33c0c5354cae99))) (k 6 17 0x86a0c7d40cb3206bf9fa9e97a86aca8ecfcb999a734310150e428cab286921819674f28d731295d95a41841d8d325ea3a80c7c8f9ea80a729e97a8e9670f)))))) (br 131 (br 79 (k 7 18 0x98a9a88a729a98245a525a9d5012849fa8e8ba968c8ee9094234a2243a9c4c8fe23e429823fcd494c45395390246dccbd04e9bd4e4d4bd5aaf2408889d481304792649d4e47f55ca7b9a8e8312a5a91a429168d9828b97a1dc974848b1fc472f5115c8b54195aa302b9dcf52542c9424a99c6920c73538b52849537894a9cb52b45d2e62240acc2bb21255572d57a7aa22273172f511486522f66313) (br 83 (br 143 (k 6 13 0x4e4bd4c4a58755954b565299cabe80d0d472f506afa2256a8ea8a96988e6ac92b7315a45ab6a592b17) (k 7 19 0xe483a3936bd4a4911a48b5644296a4891659c44ad2642dc84f54cd0d20d7a39ab24ca32949161825da02a127eafa522d8f28ba26bd2354a272b3264912eca3a0c733d5199a851cce438e6b31d4772b48b889fc952628ca5250a428697a4a84aa26a2c84f51232946622458532354719c731fd0d2448b3d51b45e6a5f142808fa4e87a418ee215013054a18a5c9dcea2ca22489326f)) (br 75 (k 7 15 0x632e4bb9498a42a333346c8b11f629225c917212b4992d47f06f3d4a56293a3d55a488773f8ad244818fc5c5d8fe2b53aafa7a4c91640c343ca66908ea80a364e9363f9165c96abd071404de889225696ab3) (k 7 19 0x2f47f28ca146d53405212750d2b49534902608fe509ea5e8c24e9292f602528f5405228895a97a2c4e880c85454c5194a511244bb2b67e304bd26d351cc38a0256accfe2ec911e48b2b539405a3544c197ccc8697a469364595a628c559ad4154812f5315b6726e93aa39423f8e6488184e27a9fc8d1dd662beb3376e68f95a2854717)))) (br 135 (br 139 (k 5 10 0x20698a96a72cd3b13f98a771d2f4b346c9b4bd3b98aa6f54e4a3) (br 75 (k 5 10 0x29c8896b3d53c9b4a54e4a51d5056759d4c47cfa09534af44298a4aa52b353c8499) (br 83 (br 129 (k 6 17 0x59c950553167a556864c92a50e8b2147d57464f52f4952cd975749f53d554fd8362d595fccea18df310bd295235feaf29) (k 7 18 0xcf455548d4a4aaa42a7a528093f23a90a8b3d4a4b58891d28688c849ea8680a731f12b4fa39439880267f3d484a52374f4e52947c955153191967574b526c7747d2654deabd14d90ab23ca528eaae919433d265194c51f398c1a373f4847f1ed067aa7c126bd24459254a55763aa7a0200627f3d888de85534c515480a949ea4d199095d465592958f54c7f2ae4a8ff4f94965989eab3)) (k 6 15 0x15758c7f41cfd2328c4a6ae33c0ca2c84918eb1f4e52f3d53d46d5d54eae408ee808fe48d0e9b0cea09225ca0241ace5a91a438feb3)))) (br 83 (br 143 (br 141 (k 6 12 0x15940557282771ce1a3792a949115e9779aa8f4326a444a586a5256d394054309f115e84f645436053fa38de8304f9a8d2831beaea7abe9ca8e9fa7c86a7aab8ee908772545b17e8e4068293) (br 161 (k 7 14 0x2827951c7d2e4a11a49925c0f335434993b9634e46f1d51d4067e4855a954b8e6af8fe43829cd55f4f672bf9395052957d618ea020ea7321c3ba3a4640506bd29eb18d3112f5011825eac31d14b414e61a506422ef3921d6320e6a8ca2c26b8794a9eaeb4e37a02406825e890cd58150499405515668e5055b03) (br 191 (k 7 14 0x2722c92b172972103e2eb3fb1b46b99195cd29486ee4699d4a37a62a3a0cfd544f52462e1fa8ea5ace9e88b9092152e1a9316a4d9eaa3a833f24cfd5e9164aa3294a72b9a632307ed2d3f55d015ea329094a1d4bd3d4592ba49cf4a54865303) (br 171 (br 129 (k 6 16 0xcf354f4912754114194ac25e93252a339b08753d83245655b5595866a4fd2920c932d68a13f352f67b632eec8b2abaada5296aa2a8373245615766a5cd4b5ed41515815667b47282ad) (br 139 (k 6 17 0xb49828ece49d2658926a8ed1c59244b927cf52b42f4779ca8e4c92256d8c6f4fc4f91d505653146f9ca96949eb13) (k 7 15 0x4e339765289e348de831ccc1ac71352d3926aa0a26ae93ab09769ecd53927b295e58353d5dbd89ac74bb53d4b48d13b396328e4dac69ca9e52c4d239faf4498be37b0691a26546ce4e95a28e56a9f1348e7e9504f3f52926d393066a4e9792d4575cd831a506468de5cc3f60c5b19e464e58348d734a6269f))) (k 7 18 0x17b1d464912b4594053153c954f53526d5d68c5353c7d56c8b5e89aead014852a4e499244ad5955d4754b24d5b1fe2f7357c51e7e349269c9414e516af92a468fd474598ba627ac4c9ea3a7aa8aafa968c92a9ca6a98ae7232464980faf4a54fc592568e2ee6b030284728e9fa4a93230a223bdcce64d40b26e06afb069f))))) (k 7 19 0x489163ea4d474e40b3474e66286a32aba5248919528671ecab8be4c8f67325cb39a95b4f0a7ab7575fd4a48a362fa62a3a6a999665693181cfc8ea8e3ea621e8ea1d4ee28eb3509ea2ca06489326f15a9a94a8ca52899228eab62fea54c566378e6999fc376625aaae8dab28c8f52650337a1a8e9827aaea9893245a423db2e9c9fa8ddcda34fd630794fc8d2669e7ea530364e6a9f)) (br 161 (k 0 0 0x0) (br 139 (br 79 (k 7 21 0xad274bd5fc814745ff1690902a595aa0a8f032729496a3a9fa3fdccd195a3ba8c6e9eaad8ad2e503254bd1723ca37351bc813aa6c8c8ee5a8de50a365c92a7a9025687a8eea69ba31cc50d4653a46840a1add464f53facc2750297abaa8aaaad2447d53469234c12e4bd2d49528494bd6fa07556a9a5e9724a96a7753ca13d68f13) (k 6 14 0x4bd1d1fc6f4ccbd5bcbe299365c9228e95a3f8c5254dd244b9164ad3f65f134d433a528e9725e91a4895a3facc24ec68ca524c9225c95a4e890d8e5e314ad244b92648151a3b1f)) (br 77 (k 6 19 0xc2bfa0628972b52b4a115a9920c911e51d16a3c9229092a2d4b9164774c9d4811f47f4044a942408f2608b63fa1c6f) (k 7 21 0x13d07356a6a4a9464891a5e94255e06671bcb927e918c239a2651a7a81b465722c1295a4aa5c569424aa0687374ce3c8ae4e8c29fb22b6b7ed1aba40afe19c9d2d47fb989aa527d5fd59265a32d6063782ee7e9091a671839f8b7571fc974a46f4be261ba7d1bcb5264b95194f8d9dc0ee3f97a51982899d4854a48d3751d4d4f5a081e8fe21ab5323786113c57604fd235134a5034fcbd5a91683)))))))) (br 93 (br 135 (k 6 13 0x952cc9b3047b4bc9fa7a989331d53e8e4d88fc75015284ea7f1f475038889e9ed4328d319189fa947d2554590a9c0a78ea22a7a475347c9bbaa5e9093a97) (br 131 (k 7 20 0x4cd0d0dc471fd1f57c4501f41a662d8d2b55cc41a94185299f8c6aba3e9b16d063fabeb9a6441a8d372be3facc9d1e4409365294289a663c8c69093a1353259a5c27ea51e65227f2988860a7f299aa1a10698a9e4aa973f4d64202741a1e3ea713f30497276269a89751ae659859d2c5b26d3547d4e9f) (k 7 18 0x567d1fc875ccb50232390e9792e3c93a775043e92a3aa822f932899829b1fd2e29a429fa8625cee20a9e9e93a5aa064d8f2419670dd5f2be9b4e47758d434fd214385aa1a9fc8d131047721d030ad3ea7))) (br 95 (br 83 (br 79 (k 5 10 0xb5cd50f294870150a4c93a2596a4d94a458d283) (br 129 (k 4 9 0x8fa1c678fa6e99a9f350fca322c94c4527) (br 81 (k 6 12 0xfe3a92ea9a1e2b8f64c867275552d527a392c852528dac622e3e8ea4e7a93335022a98aea790a3b8f69491711) (k 7 15 0x1514d5272748b4442028b52d67a98b671284991e46726c1de7f1d43d1f529394fcf559d4f4dc99045cfc9bb2c751f9a8b0a1e94d0d4f4cd078894d471438fa6ea393a349163f81a48715cfa80a3a7114d292743fa64961d43d9c46d16a87274388fe795281ee8e2a8a70d56c9b1c50f27aa3a9a33ad47f22e2283)))) (br 90 (br 128 (k 5 11 0x505fac49d5294394636aa2b8916a125c85434d9) (k 7 21 0x13e4da0d371342a2318ea9fa0d030e53e518094da5e9b9648b03ea0d2e9f8651746b45a1e439661d886a0d3e10a23a7e7527c6743d4a692b60446b0963597421a94adc450645a5e4d8444d683a0d2f4f91187a644d64eb1a3e87a2283a4e28a9eada8a9ea06318ce8fa1e47e221c9d46b4e5361454dd435751b56c69a3aaabca0d2f43d32322bca9aa8c45374e50f5554a712964d93ea1)) (br 82 (k 7 18 0x26e7757d535a54f4bc53e9ac2ace86c0452e6ea18e29c92f1d44418ce297c354328c676fd4749d8b03eaaa42388f2949fc8712186a529d1ed065093613a02946a3cdc834844e8730d0c6311072726c718e8b2a6e8fa8a8353ca11ec9b87a649f) (br 76 (k 7 12 0xa33d455215354c5eaa6a52a2a6a2dcc5294d54526cba2750228e2283051d3b3149d537aa8a9490b0f10da29364090a888e2c8a6b1d0351ecbe11535555060e4fa3b8ae45a0ea31e43b21c2ba0d0335840cc68690aa6852831e46b2e53a9f) (br 153 (k 5 13 0x7a8088a30906b31d51151d27aa90a3fae2868f540a0227f874be8e8ea229d1f451e02889eaa1) (br 62 (k 5 13 0x8fa0e9b8ef39106ae8cb4753c8398d112150f2065c8b91e4d94bc7541a7c41a6c338feb5a1ea1) (k 7 20 0x2c6438aa3ca7e33a155d1345514d6b15c5f0dd063482a51a224089610231a4280ac6a68aa3a86a8343a740450d554fd4052917465428215ca6a9f1fc20d0f5451b9393e80a6d1f5847f5c50d50480c9d1d4dc9721d3aa28f21ea86a74792e90a28d394048090e9b03780a1450c747b409070ce83a6e2f8eea32cc8725c799a89d28622045011ec754d43b2e4a320d3e8b))))))) (br 135 (k 7 16 0xaecc4f5093364772e6631744449ad5012947a96aa2a5d3750c9ba022ca8614a4b27c13a4c593ba229fa428da865190e855748ed14b511b484974296b114a4a3a0698aba90a365aa4e7a52dea1cc7f2969ea7) (br 139 (k 7 19 0x1fd55214b52553501e672873fab6498be4da9e4b99c0b23fd7d1b1dd2ea5a7f1d0862c91a8e96a5090e0fe6521ca72540fa4ca12d4a521a7e94e98a1452a6c7717c8d5949b9890e5096a4a9fa8394a42a1b872e62094ea7cd48e2aa9fc4ca75cd6753c5566a6c93a3cc1e9628d1b24cb519d072852e9f) (k 7 19 0xa39ea5f1dd35444b5294931fc6d428ae2490e3596a5292a7a93a2f8d23b8fe2949d4c4b51640ea149533a269f0851fc8d1dd3e45d3c2c8b519c7920d451654753a6a888bca2222a522ca02a72047e4d93a0ba2ca6a3ca6686a8e88a1cfe319334b8538c73948511a791b2553d405134c48d4d40f91a4390a8d83fb0506a725d3f07)))))))) (br 110 (br 97 (br 131 (br 94 (br 79 (k 7 17 0x364a4a9eb9aae9aab6258b52948d214753053529cab2ee7eaaca50d40411b3d4d5013668e50a52c3842a95452b5692e48d4d4831ad4997935458aab64a72ee7f211354fd165191a60a1a4a6aa458862c8f251ae6b4cd4a12e50d4fcc13a9295548d405b24d54f27) (br 95 (k 6 15 0x4a53242a225c8aa3c9a56fc5352a42832bea72aca314e9f9329d9b251a5e55a9a9ea8a2f652a2251a7a239729721cd94fe43470534b8e26c96a4c9464f64220c9952c04215464190e4c94a9794ead) (k 7 21 0x111509329b98a36cfc5f214794848b222ad404bb28caf98b514a34451b3b91718ca603b55aaa5090b21444be5c9064a444481315014d4795354a55c85655253d0a590ad29ea929ad14adc9cb997a5ca1981555492e4a1294795ae429b9294ce3693a8a88a5cad05390a6ebb3069e4189aa2287294ad21527314992367ea7))) (br 139 (br 79 (k 6 14 0xd92e53f28491454aea94b79f9824ba42428b78a926aaca490a2b2f4ec2dd5d454b52e67649a5ea4a4335) (k 7 21 0x2428ca2c6d4a490a524394f3f1832f0b59a9265b96d4c8f2252b522cab508a1538a120d2946d3529d2f55c93589750f45322c9320c90cbd5f4fc79116b71177f29d4b550754dc8957d4aac88f8a926979338c8a5908294ee8f4fd2f24e6a9153d7358d5d2ad595954d56d2e3c96a609229aa76ab90699848c355b365212d4b757cab9fd1c9fa42aa90a7ea2a58a82ad)) (br 144 (k 7 18 0x31411a47cfd2f28d276c97e4cd3fa4ae6a513e1d53e4796e2aa3645a94bf2e5b25395656840a362e9729f8aa3990a8695aaa916a5a4d0413ebb28c8a2a90a04ceaa6b2aaa9160a3c3aba9f2ed634cd1b2c64993e44a8aa0a2d430ee93cfd4a5cd1550d3d4698b291472062a42b2a11a97c5455569b2ba88b5ca9a4a4576529f2b485245832ad0d14255a828b52c44176a51b5835c4878898b35) (br 134 (k 7 18 0x22c2e4ee409161253ea197f3558d5957c939aa9aa8a8a9f94e4c90ab294a23ec6af93e60c65412c69d97ead81c8c7492ce45d548d58a3226e45a94b14fcc12d4aacee822936f0d2bf29caacfe6b1b0eab3ad66c90aa794e44abe8a94d4fd3b5cd1b53d6b117335442c622a4aa33513f45aa98327) (k 7 20 0x364bb215455b53b575825d8ee6c96e3e932888ca5246b2ec752dd6d5a91a0eb4961cbf15ca72255b574bb52ca427ab5514993053b9495aacaead9c6427a53ca489554fdbfabea2c9c3a8fa5c4d2a4976a3a5e4fd27544998882f0972d4a322e0327574a7444bb4fd2f4654752824c548b49d7213f34adaa2a333b49ca72e547609194bcc14a52735))))) (br 139 (br 155 (k 7 15 0x2969699a2b1d53cc52e42b4feada76cfa9e3667e8b2852f1492b4612c519478ce97a8eb53042ce368c85e29eb35ecb92f96e44848d5450c751e554a52f5294665e970ea9aae647a528ca3a8156417d254d4d4794248487f031b49328522212a58db1d46d4f435352e55d6086d474a14d4c19f96ea7) (br 83 (k 7 19 0x8fb3ccd3f29b31157a7a7e8dcd4999128aa42a124c8ca1571584bd2c47d225415d5271b4a18e9faaea1a4fd4f2e66ac10b1cc50d4cd291d48955ebe3ba32093a3c5b9a90a912434728f1b28529a790697) (br 167 (k 7 21 0x13f052ba94a8c85e294b7555154d4fe5a92e2ba7d1b1b21dc852d5192945f22c73091176925c94a46a3290a1a2e66a5cd6e10cee750ea459823395c86a5242a2aaa95a50a82894f98a3f9620c703526c642aaa989723ca369117cb72850d22d27235414a52e8f) (k 6 16 0x72c5292dc9aa2a9498284a7cad4fcb542481305294d53eaea662989f5b95a9fa373107fa3afeb8a8227e76aa89727d4157d5d4cee62fc3427d3f9a98a42a4294abe98b1a9992f19)))) (br 91 (br 151 (k 5 15 0x1e48925cbb1fca16ca52a497656a8288c85093057f4fd4324d37) (br 155 (k 7 21 0x215fa33671329194a5da2a8ca3a469dc9d9b228ad956c8d3063a8ca2a49a2c8ea4650aa2a098253a925da333f097364c12864e1dc8b1cd3237a323f8aa52a52d929c93424c127ea18ea2a1fd1d304b929ca52868ea7accad) (k 7 17 0x1170d2b5318ea3294a64c52d427a8ca2d0d4455551c775a91156912909729f294a710291916608d92d4992948b4faae8895a2b44a4b94ec99458ee519012d5212e5b24b91288a7d511fca325c8b4c8b588a928e9020a6995897216c9752c357e264a52e4c51bc23d4a455328e98a58a1a43b648d284525625c9424698a9726a5891ec159834b04ad2fd4f27))) (br 95 (br 151 (k 7 20 0x44535224d90d948551406ce58a624c89fb0e912d64e2c50eb189aacb012c5115c4b958d312d5094bc0c834dc405094447d4ca52408fe42972908f21492e64281a1288a5d4a5595abd0bda2aba80a6a5aa2a8c90248972a4a4e9da8eb52f4ad295032e481172794552108e38a443894a3e92240932b2a2a81a5cea888a544894a2280a7a81a12b5222914656345424535455214464e84d6cd69f) (br 155 (br 129 (k 5 11 0xaca6a5190a5694a915142c4a52f4792eebda773580a9ab0aff952053b69d5f535229f95b27) (br 94 (k 6 19 0x29245aaaa7cd55f534794fd452b42952e5aa865994645c355da48659888b9aa7a3ca129f95b1b12745a86428f2a8a7f2905298aaa52a869fb2a2369750d4b28d3f22e1ab08e31d) (k 7 16 0x2444891b2462a8e91680aa2a7a4e94b666a991fc0862a93a0294a3ab1132ad13b26522a8a52a53654d4cd411fc85515325194e4091b244b322c8150ca78aa320ea9f96a31d254d515154ed1958899a96a3a7e58b64a78e81d636a28c7490b3c3ab22dced514654b0d))) (br 147 (br 129 (k 7 20 0x814c4fd2c4912d511075224a529d3ec3ab6a4b5ebbace43a66526be9dd54489325298a58912529d5935156113e9902b515dd335cd3b21e6ad38972d48b5e97d565495146f204a7cd4bed4429a9683014fc6fe9ab98da58a7a56a022aa62d353f565491be621133f4ce237f) (br 134 (k 7 18 0x9aa9a8890a8e94a3fa3c8eaab6b292a88fe52abf1b28c5a9328aa3a5e90a2d47521549454812253e538d29127d1d264891d47f564850e4bd5454a695477f26a13a8aa69871dabe99a8e2449959d3c8094c2ff875247f2954557cce26b0151c9f516a25249f4ed1773) (k 7 19 0x22c4531215452d52927ca5252504a54a511aaa7aa2af4a48dea79511660240a92d94f5752e48b4f858daca75ed5553cb7902a35e8c9dcd4f28e8e8e9875d54d9d95b8891d8dcd4a0a6a62b067e8a594a765555b8894e8ecfc42841af4b928e8e9da02449228e8754544b22c915693b0a65694680a5247a76a2d256b4fd4a4552953e2321))) (br 83 (k 4 12 0x814d54a2c96243c34c54c498c0c891b49f) (br 163 (k 5 10 0x46d225296a29c355b2933d15b3114b212b6a4a6a672255d2e5b29e96a9f) (k 7 16 0x1231b60d194ed0d0ac535ac94d0d2140d352fa6c8d23c92262ad65a9622b4b10b19a90ab2ad70d47545575635ad165aaf45ec8503438b8a65432056b2b42adb31d2b8b1264b92b52112cbd40d6baf91d5fd032f5635291d4d44b484a52e4bd1b25ac442b05ecc53d2b63aaedfd495ad3f67266ac90a88a06b5afe9e95a4d5112956b90a5377)))))) (k 7 20 0x24503474a5434894444c8da58e558381a4250a220d2918ee88d1d5759e9a8d9825356613ca32ccc15e90356a534f1024ca22a69669490e8f060acd51a494614d1b3051d8695a1474f2b57a44aaf5f08da07555ad1d48a525ea8f3f0773aabe5ca3a1d5424290e889322f5292151d43489285828aaa29f))))) (br 91 (br 95 (br 89 (br 135 (k 5 12 0x1a53a3cca4452b5154446c8aab12a51d145474b149cca8891d275118a93749d1d2f54a9926309) (k 7 18 0x1bd37575654c5094543f2224ea82aea1251956992c49b8d22aa1258a5c873044c9fa88a2a9094aad465291494f5319f8ba7ea8a4cc0da1a9aced6b26a2a93a62b642a916bd9385e95a8b5764284c041299ba02994846f295752a732a09454552745a220ba94a62791b54b6ca644c95688902ad50488ac4459fc12d33505b2a92967e2a61260c743695a4e962528d95197a4552e60a129f)) (br 81 (k 7 17 0x6c90252c8529464529321349951d4527c9b25c815e9292f936992d54914d212e44caa49d205b227c8b19d4f51e221e48b29c81295113063b2703a93ad95061aa486f52902948b2c750152d472055d4257b3703fa64a9204772949f50d094757a44854a2d292249d31477296430f) (br 79 (k 0 0 0x0) (br 153 (k 7 20 0xa4d3d731d53a4ba0ea1d35354c53d4551d2b494a6a5c8a256a228ea2c9a932b8a768aaca63c99594d9545674ecab4fcc1a38d9485375c54180822d32a38f6d94eca72ac7f154a53063b0d0aa93a6e268ca3aa1a8ec05095144da64b928a938bab2ab516a394a1e4a51fc813145d59c9b51d4f49d2f1d52e22c995aaf44e8ca23a40a2c97274892acaa8a96a2765ec05094648952972a9) (br 41 (br 169 (k 7 27 0x2aa2aa2a40a628ca749713f41d27454ea55ae535314a52020f67ea2c6d274a52054725cc193a2a8c893ac52152c7b51c97154ab29ca53063b0d0991750e278f24b89fc74514554f43d2141d4949c77274b11e516144f653956a909fa6eaec3d4550d4b546520f240a8b4f1c46b9e862329b24d92e62a9294a02a0a7698a6a86a0e8b29642548a958d4b28a9926d352949ba5e3abd) (k 6 16 0x223214754146529174b54dcb12650d4d4ab41c53e22a4a6a5298a948ab26cc545c85654c5374d529474a55e8bd485492e4a52ad5286cfd47)) (k 6 14 0x4fc654d5294763aa0a4255a9e4eabaa3c3509304b52944d4b54350751d329095652af45e5094f5411ed478e9123793aa9)))))) (br 98 (br 94 (br 135 (k 7 22 0x8087aaaca4b90e73d255274c498a7aa287a4ac8ca3054c5e81234771c4a35553b4fc952943da7acc4f54d514974c461554a31e4951c643430b394a8aa1ad73712a4fd3d5543d2554556ee230b12a4ad698c84a9c9d5d4dd294589b21d3728d76a71662bb294ecb908d2553f59cc452cdd1653c9b4dc754bd2f171432cd37a2a7b09) (k 7 21 0x2628b25c9b12a4bd1c811650909b4855b49c471c4ab4584a93d2e84c044844348d134252a39936bb26202a12299a449184b30fc8d254712ae025ca7a3c8b22f9454a4ab21d3748d095da8f3f0a1a664a8cebb1e4c226e129ba2f2f)) (br 89 (k 7 15 0x21c97254b101749d0944e6eb9c049349a329894660a4eaba02a1a7e49a2e4ab055d4990e4da34771cc9888124c8da6a769d0f29728e526c8276929fa8a9bca450d19a68e32128d01528529261ea86b9a2c8d25ca358a130f) (k 7 19 0x143525314dd234651513f53a8683a76bb51cb558cc125e9325ca304ea0461a79724fca6abaa0a0e47a266f21c612e523465674fc67a6a828aa62a2a6a8b2aca36c88f49a7721022d2629a9e89d54c120497364ea2ab294ec297292e555455099b9124da764ba4ca52c61f17))) (br 96 (br 80 (k 6 13 0x1d61246a0e9392abd4da7e4491e20a26a284f53ea7a0eb51d57a4690f598878ba43d153745c8d1d52b2924e83a2e46c3410f3d27c8923d61a292a2262e899371d) (br 94 (k 7 14 0x41cbb4247543d1d32b0f4cd175aac25488b94c5f5850e0f687a2e534a840cf4511e523498734f9014351727e0ea713f9e88232a9e12b451961e4facc3092689a1222d1743c9f4a8da539764250f29d3541d0d4751722d271ad021ac9f4256a9b) (k 7 18 0x99a3d0f2e493a5e83a8687a6e4e96a45ee64596a4d8f284a7e97881274b54246b918869f50c4d5024eaccb9a4a26692cabaa1a29719574b94c66aa496aa3a765bc5da2e8f22d3d2d66e09e3fa7cbb405138390945d139794908ca549b8e913172d61e93))) (br 94 (br 135 (br 89 (k 6 15 0x452948d19494a6ea1a4280a948d254fe4d9321e46121c33a046d50c952354e8b0aa2395a9e8ee368ba93129aa92aa2a124ca5c22c654a5114754a80a6255526295364f92ed9) (br 155 (k 6 17 0x11729a3a771cc5c94a5092ea58b54ec9794ae29e8a58e92aa2a4f734fd732b499194958e9b2aea9e5a88b4fe52a8a029392f530a794972a2a128ea8ec7a8d43) (br 161 (k 6 16 0x16a752ee7ab5a3aa4aae4a909a2c8d31554c7cbd5d29aaaa7aae8c2a2c8454e42a4a62b5a3ac79214c5495ae7e2ab3d63e8eaea9aa7) (br 167 (k 7 22 0xa75272aaaadaaea52a2aca5d9433d3643d9b2b52a46ca5c2548d2e49eb19dc9951d1727ab9c855149d9b45c8ba43314446d5ad8311d169f93e3f9322aa94a4ea8cf545265172928bcc43296b3f2ed36730308e2a89429b9497254e4e4ba8e4c95d485479893ea34242d58d55d53a48f651ade9091a5caea93b2a42521a2a22a382e2b2a2eea7518445ad4a92ed6d1fd459e93228aa8d249998c8d3b) (k 5 10 0x2428ecfd1749c974bd6328c3c9169fac651a9c7f))))) (br 151 (k 7 18 0xbb1d4815547b27c73234b1a5d2384a665a866c78e63d91a4bd0c532651756c930a124ca955ace2392e8b96a3a89b11c8d1e4a925c9927d239882ed2e9fb225a88e4fd747948d7d2e62263d1727c9994a031304ad762624e52426869ea4680a6b37222a5a2e5ca424c952484f29aa02282ab234472e49b2d54b9f93f07) (br 79 (k 6 17 0x7b22c04a3aa2c8d164ca6c9517c6b10c1ad164ac4c45a8cd925cb314e24d6a4592e425666cc5c94a26939325194f07) (br 159 (br 90 (k 5 10 0x26ca150c44e4e9b952539570151cbb94a022b8862d9168ba228495695) (br 93 (k 6 13 0x11d42545436c284aa6b5a929aa5291a553d504a914e8709b94d3d556665495aa09334d9334de262190f07) (br 84 (k 5 8 0x554d439a346541d092354e5c8ee328e28b2aca5) (k 7 17 0xad51d66838b63fa648d2e4752ac9b23a2cb2956d0d49d3d4d50913354d3d3bb12ada8625c74752e66e54c2047953a273751543365639191d55aa691ac635acea1ab6a71cd132cc7110749d1348ceaa2aaa9b05b228f24da6480aac7e20e23b374458529a86b3b0f3360c07a56a9cb94a66ea1c8c4303d1d44b41e6f132ac235270fd5a86a6a949565caccfe8b)))) (br 63 (k 7 17 0x99a135d14d4553c22e9ebfc8d3d16650afeaaa7a5694e84c74575554d5415d9325560259a7a8eca445a9e4a952a2c8d5b51c1491643a8d4e568863989ea2d4f51cd95992e22e2727166167335d54b56d2149d5a3a84750d1d6668b3652928f2149d5bbf94e242ad1d51349d0d4d529a7c5c11359d0d5d92e3accd17264f214ca3254932e4a0a7a93a6e49acaad5151707) (k 7 21 0x13353956a19466c8e24aa2ca126c9724e8b937364972d4eb4708b9192e51a2622694a555b2a4972843497e4eb1895234992056d4dd3d99a26ada4e8b2a4a32844324e5f8391384c043c95253902ad21224689a1a775ed534252a4a52e222a0a7a90d8d355d60ebb)))))) (k 6 15 0x41c5896a839363fc350f11e4fd51294a33796a58942a920e9f2b461485155c45944e2ea2a6aaa93351cab28c8b86952598b314a83c5d2f58ca326d2322d3e4c51187ae499))))) (br 85 (br 95 (br 131 (k 7 16 0xa35d8ce80a75454d4ad244c51818898a9aa2cb93a9629aa8a4ca36b889d60aa647d468a90a2e555565454548547d170d1438f9463f90a16c8554d012454a458914ed534ca9a58aa40fa7ea3aa69a97607d46979222d94e33a7c00a812a51f514ad1550d444b927c7d4587d27d46bd) (br 151 (k 6 15 0x13b5254a88a2a56a629d1fc8524443c7d434851952ace4ce6a6c93f4c8b248962a902b5495abd10a4fd3b4ca1248a2237a7cb1b0e9e9672f662809fa21e6aa5a860cea527cbd9089ed9cbd27e2303) (br 143 (br 129 (k 6 15 0x2be81544a5244995dd353f53f20d4b2eaae98a52a3cbb9faafa7aa358c314bd274855394ac6a825693343) (k 7 16 0x242c18452b487274a52454b14e4593284dccce435734f5514d4c7d8cc3a7b478d8434ce54d9d094793e836ec9a972aca3a7ea7a0679a8fe8e90a889f491016a515ece8485f56946e6a41a3a7d4253da3a8c23b3fc395a52a8a86cfc7b1fc9f9114d4c590a2d1d54459506bd53886518c605a6356565264a7545093f68f43)) (br 163 (k 5 20 0x30e8e90288c35015c4c559490a3ab34c4a92f666aea7a21ea77f56d6318c5e96653) (k 7 14 0x294ce3ea137f69d550271d4d4264ce2428e99ca5598cf4153d3d52577576c68191d525034c57f99ad33353d035746158d7f2ed77a1854a028e8ce572875f8dd9c3397a26a3abb9228b23b0929566184bd42477b187da193181aa629a1c1173588a9222d67504458ee4196799c464298894a3681474ad172408be309063ec44875e93e28653d111de6a56aa6a6c6606a7))))) (br 131 (br 98 (k 7 16 0x99ca5212f423f214552e9da665aa5e9f93a60d1ca926a9f89724e7e52926bd28cb521652979824e93f8da9a8993524d47274854bd3346c6f21d3f10a49a9c8f90c048f91e51a5e49839c7d33908431cc932d5523182aa5c6910c7144c872a4a324d7abb) (br 94 (k 7 14 0xa311b5174e42a1abd9f456901ae92689a1aa2a2c0cd434f4a322e3e8993f97ad49795b171274318cad2e63ea996a8ba269991b28c633f94397a5c80976286a9982439165f2994a8da3e182a12149b2351b22c7517660a222c95a468ea429fd0647d26a727ea98c6909765192e10cce8893f2b4a1514851a45f4594e9f) (k 6 14 0x3aa2eaea32a291a44a8e832ec6354d199aa5e899469f27e51c9f22e6a4e96a5090a8ca668dc342248d9aa025090aa9))) (br 83 (br 143 (br 98 (k 7 19 0xa2c054724d1b0bb58c8f55d479aa929e9fa84a63032154150d231ed762c8eaa3a064190e5891a499314ba7a5c90abd1161763aca5a759d474c449d0445ac647a7a8d9273540a332126a94a6247a32a0a9f17) (k 7 15 0x5acd5452152900ec0d1b3a8892ec759aa52a2a0427f3d3493d398be05f3acf66a9f2e45a92327d51285351f67abe93eada365691d8889f4756391a2ca3a223e92a3bad67e4b84fa42a2cf45346d4353c974051d94840d151127c8725cb52b49512aafa8e418f64b94d7612e5312e771ec8503e6908e4fd0311d431247d5da363da843aae47f2b54abd)) (k 6 11 0x204b32145966244a831d3f50d29e59a3b35284aaa8e849171d5755598947868a3d3d335266a5a83922c7b4f926bd155a7a96aba669fa52479064fe32c5)) (k 7 19 0xbd07759a3eaba66448fe8dd1c8f23f1d2b498a2a8fae49111e379225c9164690a56a1ca32e4972342e4ee589f4a9214834d4208ceb51068b5e9124e85197cb94d54720c2168e47aba339bc349724795ab5609320d27e9d5292c4b51192263e3f93659cd4a123ed91dc2aa5d19d493a9b28faba869628e89b2ce6abd8ba7d43)))) (br 94 (br 93 (br 131 (k 7 18 0x9fa05431c4ba2ca22a1982a4a6aabababda1a7d5cc14b3f419528992651ad5371e4a0af6a1a1aa3a7a89aea21a7d666423ca6e0fa29b46b3a7b6361d0d9988fa5eb3a1b635d56a9714551af63b8c14fcae418a3438f6a702b90936a5a5e9dae652e2618e7e4a4a321d134fc3b1a56a6094e9f) (br 153 (k 0 0 0x0) (br 83 (k 7 17 0x1ee861de632326e4fd575a67a4fa631d57455d512d58f9baba9fca44c53d446ea52a5265d4f1dc9f51e7eaec84732855f0cc4133ad6298561fa869e92e518830354dd512b52e4a94a315063ec0c733d8c49dd032944a94a91ab50d4fd434850e0e67711c414fd6340d3f1f) (k 7 19 0x1094dc2b612b594aabc7d4f4443cca4b354c9bc7521167598f6a3a3a90a5e1264a994a9284411c42d476b7946288e3234aa824398b9f8fe8792e44d2955d2f3c8394c511544974ed414047547612774f63e9f)))) (br 95 (br 79 (br 83 (k 4 9 0xf28489e428ae83aa48b40c67) (br 132 (k 3 6 0x3c94a88a7f1f4748b) (br 69 (k 6 24 0x318ba90a1a8e8861e8da5c9d4451e4ad17ed6a290a88c9c870d958d5d31c1c16303474ea2f95a4c90a32876671eca31079aa3a88932aea7e438ce4b8f26b) (k 7 20 0xa910e42a22d9072752c49f8862baba8340d5325c672cca312e625281549e1a05b43e7ea892e8354cb328e5247e220f68354d0358ad47903993a768fa1a8e8f6979368884ba0d111dd2f1ed1d28c799a888a3e94d453f41c889e45f3591d1a4671751125cb31f56299)))) (br 69 (br 136 (k 6 16 0x24e754a49926e7a2e8c6588faae96a94a4e9d9330f1274ed3faa9024cabaad4cd0914ea08a651a7aa1a3f1d) (br 154 (k 7 13 0x28a971dd3f5053326d2129ca35bc98a7e53adec7a6690c6c8340ca31e4b950d634cd213ad5443a7e9b93233a92348fd9329e4e3da6610f27484a947e0e12726d023dcc46551c043da3ea094ea1a7a9b875b290250e671d) (br 46 (k 6 11 0x2050f2b4994fd915351f26e5a8fd3f93a8a8f8f64fe873110a358fa3a96a3485898d4320d334d94520c771ac7f19d332915aa2a66a6c24808eb0d) (k 7 20 0x14359d770a94b90e80c7d5f475534341d47d538ca8193259cfc476528dcdc134a746d0fada6ebd8768f90e266e641a3a86a7e59c9c9095a3c8e24ca030713a363396642afa5ec3d19c4b1fe624c8b3266523d8c68494658820a0698aca59a669da6e54b14a349c858083398a3c90a438da4bcc4551f5333aa1a47d3f18d3b4cc991c57f28c0fc1d2719d0627a328fe8712cb11d55a1d63a81)))) (br 81 (k 7 20 0x2e56354486a0d3127a6e93aa63b93642a52818c61d4631dc851ee1e1d63a7d1e41d496a28f62f936a88ce81a9c1fe1a2fa624353117c772cd0349d06136652150d296020ca93a627946d638e93750d6740d314761e9908da0d0318c6725a228f80f8ce7b18d033e90a3b84190a3da8a819c4a943d4ab52d69b96aafae212d4529d375c485314b52963e47e22a6a3b09) (br 77 (k 7 20 0x4350329c428bb3f1314452f1ee361864294933939031745198a8683a1a1cad47f484854449492ea52e4eb5506394abe90aba9aa961d67e98a9ea8859a06872051b1fca71ee4e14931a7f274851b97c05090623d84b96b094050397a9ebb94ea987525ca794a22152a7908a55ad214448129e4f0f1524ba6653a131d) (br 89 (k 6 14 0x9b896a88f2614250f01953c771a463424ca11b4a51132aaa56a1ed93c894a3a87a2284a1c6942a648d81f33c9c4350d1b2143943d3288a122aad43890a288922a8d2a4a12a5) (br 75 (br 65 (k 7 17 0x1214a51d151b5ae735a3b06a0a7a5446343e868ea8b1f2529ea9a9aa8aa18be31c1d03236568ea5d0e55d43c8151e62a1861948f25762290cbc2b50d4c9674bd4d5ad035aa1e3ea3a538f6a3c9c5047d2d52f59545b3b7e3daa22b54793a628eccc2cb5db38ee5a86356c574448117d4d4060699a3b09) (k 6 16 0x54d2f4456341c5749e428e8ee99aa2b1a22978be23a9ba526cd4e1e84a3e3394d670ad3093252afa33a1e3a96a18b434ccb547612405214a51d1d53725f3349d5341cd6631018fa22938fb03)) (k 7 19 0x20242a1e948cea4a8631a8a86a122da1c51087474d63da6aa8a0287aa4c511d3c82a1a8d636a229a90242840d5d8095a870fe7b2e243a4e46e0e80a123b90a835490105b43aa46349c2b40c772589e33a0c6d053259ec851063910318c851a5063ba9443c45095aa64348f6848564287d17c1e46d41aa63fa1c43a1f034cd523394aa7))))))) (br 135 (br 79 (k 5 10 0x1625a8c653d1c93444a5077499623fa7a53a1393093444715aa2e4ca128ed5ca3) (k 7 20 0x14321d1d137ba9168d9631709aa8a0258a6463142b528e939fca3a6ea6a3a5aa8b090ff1113d8ea2222e52908ba2cb374a55355e2e45c854f5115156a931165154d13455424a551d1150e9e9f850946811ce7a22d1a147474184c8a6a7a529722cee0a68b574a120c4d9ea047728d85255552d5274a45ac44b9a950e182459e41567a268f2671b4a52d45f28a7726526a7)) (k 7 18 0x3cfd4756d7353c7f04b19c7f5250d55d35609324a91a9f23a4185340d4f20c578da263ca124a9022ea5286a6aa79fd2e9f96a52c51e6ac696a4294aa0c351316a4292731555210b533a5c24e63094fc5d43)))) (br 93 (k 7 15 0x11e9fa06b9b65134888e6c92e4d6921f881514a523e3e4fe220c64795b374395a488892052e47c7c9b446061b28fa06a0a3a874cd520fa8192e63475531bd3e9483fcdc8724566bf40e32a9a929ea8a91982aaa028aa5259a3b0f05f926b55646326a9fd04366324e982a0ccd4d8688ab649d3049344d529493f4d4c144d3f07) (br 95 (br 129 (br 136 (k 4 14 0x13b43c875858d4bd6d52d434f5412b53346535) (k 7 20 0x12c5d25d4b5454510e4b91f352949fc35372b5411459bb5641a7eb4a5ea5c04a4a7aadac20ac95491225752a67a86ad4a5584c513fa0a7697d14acdd4c125da719d3f3aadab095343a6656413664914ca5e9dcd6022055aa8c9c2449f9eaa252a8a4f56119d0e4ba449f6548f54ca9d3d4b9aa7604d3d9bb1abfa6656c6423c812b47d2b2a52252f9b93e53a3eb5a4f0f)) (br 89 (k 6 13 0x274a553c9143d194749f26493a44838aa9a56cd595455275a63aa088720c6f114618ca528793e4eb6449e2a2646f22d51505155766a1bd4b11) (br 79 (k 7 14 0x11fb393a6751d29116972830722a9ad243a94aa3a1eaea5e4bad4632a47d1bc9925c97a7449cc6a094e8b8f93f2055d3044c94a3e8ea40a746f22e777347d5d25d194a5355051d4548b6c95b22d3d5750f88a0cb59352949751ca94560f53) (br 84 (k 6 13 0xd63da6ea191631a1e874cc9390e9d1f5634551941a6e9791587a82435338eb64a70f62776351d0680a82a8a9286a4e5661e1ec9929e3b1f) (k 7 18 0x8b53d3f5f55953463202a3a7eafc9d5d20465514394fc8f465352755f53666a789151e6eac9595247d2048f1fe4e0cb3752d4749e3ad929411d714553a8ca3a6086d11c8b50d5d4dc872d52253d4b3b23a52a824eaba13baaaff274fd4f50d194cd5d45c4488a8e2d49123c972747f1d4992e28b4194a08e92cb9574872d511458ca992047d09688a7527294c71f))))) (k 6 16 0x9f4ac5ca2c3c87ae4970973f5198ba8294a029d94e51982a2a7ec7c655551d4946d2722e4592e51ca50187b1499))))))) (br 94 (br 142 (br 95 (br 143 (k 4 6 0x51d6b4454128e9ca535d1e48b4fa1a9ca6f35) (br 155 (k 6 13 0x1d4992c47d30d415148528a9ca3651a9a2747f22c752a4a34e56ea09dd4b2bd5d595532ded28d8af9c8f298a834710d3bab6a3ad651e62a9877aea8335) (k 7 21 0x16b9cacb434a55d2ba46e6ad5a9a40880ccc7f27d6e88ad621b554c47b27c8526c7f444811652cd715ba2240a2c999f451eaaaea96c3bfa8aa6aaaa5aba4ec457554c774a5315b56512ca9cd4474e4aa89911d3938933b6a6ab7a183fafea593623a8240a725593eb720d111f54730eb73f099a1e99aa8406cea9c366a2389dada52a08faa2a7327))) (br 77 (k 5 15 0xca88aaa5590b4324d2329457932528a645c7c7d4350116f2744d33) (k 7 19 0x135532a53f46c7d25c8b4cc632bc8328cbb2c48503f9aabe56a9aaaa665042b56b25d0a5bc5c9fcd662a294a27e9924d5d1fca0a748b28c10b175c54187a6aa2a5d3330d5f14aa0aaab8a6aa2abe6e80accaeb5ea3a825788515d4ca72a09624b90ab387a663e9874307f5692ea295e13f13cafb2a82650fe851d62e418fb1304e6bab8d155e39a4655a623a90a86a2f1f))) (br 135 (k 0 0 0x0) (br 154 (br 139 (k 6 14 0xb927c651ac4e4b522c6728d0697b26af1cc531e53e218aa8d95ead997a7a9630e729fa5252acc3a92aa5b2eb5a36ae94b37) (br 143 (k 7 20 0x222948d35746d014bc7b4d92eb522c8d8b5a0d4159d011e4a312e5ca7d37459392b64faba8351d0350d372a29722c7705198a36a1aa511222a35a841a869fd1c5150651a06a8a5e3ca7cb5b2e26adaa0a9e9fc0532bf01da6d1125ca35a8f24caeca51364f9113b936a8ae619d069ba76a7946951ecbf5a9523c94a236834bd371ed4f27d165d852c04bb27d32af) (br 95 (k 7 21 0x30e90a9686ad28dace88d0c9f4c547404ad84a57a96a3cc53f4e48161a06998b9a1a82ae8878da8a88cbd492da33a72369029f962a4a3614798a1aa7a143caa29ca0254a5c7f10aa34fd86405492e55126ca94e6664c501155495b42cc831ed3e51a8f1b2524d96e3dcfd6a59c3f4bc2556c5cd4fa8b2f014fcb6ca51b4cc9c5ae62a1adac7a7e5ad3249e9ea0aba4c56b80a5ea3a8b37) (k 6 11 0x131525372474f80893ada928881eea34f4fc819388b4a55d2ecb52666ea3827d3299a732759adc83)))) (br 134 (br 139 (k 5 12 0x51cad2e4baaa2691fd6d4a95a5cce4b726ec590e4bad2a5d95330935aac34d) (br 143 (k 6 15 0x4b445954dc8990b4752d3b4453f2ac815b6eac29394fc8ba2d3c579369397e42ad64ba6e99156298274fca35fa8a2bd2725cbf44e224dad523) (br 145 (k 3 6 0x2668aa69765acdc9f) (br 147 (k 7 17 0x1ab1753e4ba9a519024e8f29993256aeeb317c7f2aaa695a2f8ca3ca42b0828d864caa35529231ad68e059aaa0d6d2e6222e90220c9b1549919c41db4b512c096e7474fd37205395268abf0bf25c67a29024689a388d2b693e809360f6bf4fc935a972b7) (k 7 16 0x6554f27f3355c18c4d4fd4f1fd554ce0eb5ce551444223555ae9a42afa61a8e5b66658c87b2947a295b53d5554d4b2dd32a58fac3abeaa96e9ca8ebe8889669f2e4a92bcbb235873f2aa49a9ea395a9c9764acce0f2102e53a54962bf2be93370a713))))) (k 7 29 0x54c9563c9b2ac752dc3ecfd3912c6755c834dca551d331dcbf47d4f2832730c816254d2c7235c410e5f54d2f22d874fcb352c504be529774590eaf8390614157d1c9b294ab22e3e93851e3ea1a6297a5cab21c715253f22c9b5fa4617240a2cbb1c5475bc842ec931d4c34ed334bd3f838a322cab8f906939394bd27554a35fa4641d2f5dd4b1647124c4b2bca349d6f29))))) (br 97 (br 142 (br 95 (k 7 24 0x2aaa3acabcb06ca8c63ea76afa66a6abaa595e4ba7255c35632cc9f4547908550a6a288b2388f2ad89da72aea848f1acb74f906265434650d1fc8f4e566579591f46d5744b4d57127d3156c98d95520970d2cd633f) (k 7 22 0x115224a928450877454a922d1a9c8d2a363ba7e50a3c892a54aaf5fe6237af299a829c8e623976ae8a59769cbd557575155092249946458f21fc6d1cc9722c792451ea28ae912998da1fc40abc7322c971b51e54c5d4ab71532714217f51d2912c671e52705e6e1d9424fa0237add1b1069bb568dabd4a86acc2bd42a294694a2a3c9165296743)) (br 134 (br 70 (k 6 14 0x1192be6a4cc5d2146cb112e4494231a7e2bd1e5888f41cdc9fd0d1116a8aa9f332bd5f50d3f4649f22b2105b27a6939ac9198891307) (k 7 19 0x21410337588ee99c6d3f4644fe8ea78ff172dcbb27c4f8a3cdc975f96e5dcd4af4e5230112248541c9393916b1a2e809764f95e8d819d1b2e4554fe4eb1a2a8cafc932ac5653e4ba6f170bf8aa6638ac6ad9764fa022eeb693e9fa36bf939378ba666a20e8f1a46d18ca90674b91e46d591f53545afcaf58818c552a4b125eab2741916bf2bd1950c9f90b0720f3358cbb88a46b5)) (br 122 (k 7 19 0x47d34b12248d575472a4b91ae6eb727d5b20c418a4a7c7d134834d4b194aba8da8ebf10ab345453d31524b3316528a952b3abb0711e234b51b47d2153f0adc548559d499791241a7e9da8298c1c17e5298aba9aa32b34f8a7cd54b46d5d4ce8e41c83112af46e6f17) (br 138 (k 7 17 0x15b515332ad4ab8962b31d42bd6f374c52fa390a3a91e45976b191a49d3f351f45d9060ce479664f88b5c9070716f275297f210a5488ea588fa9891a1354927d1b484832c6a4ccd3b51d318393b0ab52a97492c531598992a4b1174a114c7f0a43b20c9325c890ea2dc7d20ca12c54b28d5e24cbe98d1e6f17) (k 7 17 0x8f22e9aaec1d5550c8920d4aa4c8523465594c48396e59ca4076b9926c55b9494c5514dc22d2e9f9265aadcbb47843b0eba8dea3a029fa36c559a86418fe11a9117d39485552eca950c8328e98acd494055e29e52a3246c5caf20d3e20d0105a54aba349b4ab0f45d46c1b4b194a328da22b52e44fa157f35))))) (br 98 (br 62 (k 0 0 0x0) (br 82 (k 7 20 0x4ed2f4e5410798fa869726d135153f001a8aa19ea3ca0d492a4bb43e3e89a02a7a9a47abc9d4cc468894bd165ca1e4547928c45a454540445ab5664e89ba2d0f8183c92232afab387ac6839125695e97c5494c6521505392728cac73544e2eb7) (k 7 21 0xaf22c9719d1754d499aa52878aa7a8de811d40ca825a9363c8d25cd342d0f45d8da98896aa87a878ea03097c4d44d026d28c4522e752bc3d48845d3f9a9d56a5cadc166529d2b49ca262331f48427e51c7e6aa6a2b171ea8aa2d5e3aa0256a1e10749a668ca42a794689c5d394053526e47c0d6e8d))) (br 95 (br 85 (k 7 20 0x21a81a92a993e51d3d29504b3475335742aa66a388fa2aad9068b57622a08588759f90a8fa2e3a0ea5b8eea2adaada02a7a82aea633f4bd1f1ea8aa4532ad23e8ca8ea98552a56550cb1175112051956c9f43cf547d5d8e80de4dd556f1d0e45d585512c48144666aca3ea4cfd5d3d61a9d) (br 91 (br 90 (k 5 11 0x13249d6d9ac0ca92b51126b15404aaa8f531ec9b2249f40ca3938d28ca230d) (br 78 (k 7 24 0x489275c9024d9d465405592c549575374644fd324393699946093a1e9946511478feb32a4970deb14a4871669b31e0cabba667e4da52879628b132a3aa9021439f8decaa2cb295243ad6c7ace48d5497465594c5296966ecaa4e40ccd4151ca33a93f1d04894693aaa9bc0cb394aba4a5372a55d4bc818c84ed29598eab1936a093f3f8e89fa32a8a9f3749cb95261af5) (k 7 22 0x58a5298a7236a2ca126a86a644349f28d27b5a8e9cc7487d041230d40d3f999ea3fa5e4f886d34a958d5904556737869eaad8ff2728686c852f4c5014c8f650d0d40c8b4bd19888b3a08488da33ab6992c497086a0298ab69925d662c9e4752247f14dacae244a8299cfcb34e4b2ae3454ee6eada2a1659ba329cacd6387a629093380a2c7b27e3aad))) (br 154 (k 6 18 0x4fe4e81a86428baad92e4595e33a0d2f24ea6d254715404db44b91e338aa45a528195f371164c90e94a3e97a361e90d9992754d37525595c4b94288b25d3356e3aa0abaf5) (br 142 (k 6 14 0x1370ca27e3254a4e2e821d0633a7e3ea1a6ea2a733f454a9a36aaaf33725d275c5434ed114c911998fa2b5339bae29da3ea392ecabd511aea7222e8b0d) (k 7 16 0x137535554bcb349d49505594cc61d06a9dfd4319d632ed2f2460699a9eaa84fa75669bca54713f5ad375ab0ea1a9e556664ca221f49b28a7aada42a640ea2242a933346d392ce278ce9faa699a0631a6eb5938755c55d25c5d514815f53927f4d53c5aaa2a2cde321525aa928ca9f3b4e49ca8f2716ab8cdcbaa8ab9287118fc342b54d29359204b999afa51cad2ce6e4fa1e0530d2cd3393a2297a5315))))) (br 93 (k 7 21 0x12a2f99d4728c972e433a7ea1946408c64f92f1f4dc88923338684b1fc9f8aa52a0a5f074744b93e4aa229496aa4a2b0f053e1a7aa527d4a94aa9abc0b586a52a0a3a9f294538fa2aa195e89a66ab1324da0eb1a8220ef54451544c670774566e89c356a9090227c894754a1314ca663ba762ca9252aa73727f2126d0f185034bd5ab7) (br 91 (k 7 27 0x45a4e4da4283a6a4fa5e918b298a874d40539244a1a3446ccc46a424da2258ab55122eaf1853f1749d28a93ad69c92e5895691a6e8a8acc551349d394689ba2a51b0a4fd355949cb34e62e9ac349394d14fa6c9d4348d5586a8a97a722aaa395f374e56356d4326cb39abd541) (k 7 26 0x14f4a9370d455555154d22e7d1947aa754109527e1a2453a88a8287a9ab31d4a52b47a8a2a392a3d95e2ead47f25c4fa35212c48b5056128ead2143790a5696af58fa9a8aa6609ca9e5190a9fc366aa0c7d132b531535214562e5994a28698c561eab)))))))))

set_option maxHeartbeats 0 in
private theorem part1 : ClosedState 117 238 (0x2000300000000000000000000000000000, 0x48243a490000000000000000000000000) :=
  (br 104 p1_0 (br 105 p1_1 p1_2))

set_option maxHeartbeats 0 in
private theorem p2_0 : ClosedState 117 238 (0x4400300080000000000000000000000000, 0x2438000400000000000000000000000) :=
  (br 82 (br 84 (k 7 20 0x3a8b62791e9b51d0121c7d28c92936478fabf2248d27e7e9991a91a9e85a8648e6a9ba8a53525516a24f9375fe82ac89f8b9dcb110f4d9629193e479863e896809472ed5d49485a6c9b93691c3d1753c9f23d013bd24116775c89d8eaa24f91a5d8ca4495661a922e49f224bb5ad234da4c5f8752c4a32fe569188961895ac48930cbf4f96e1865fcad771111207729926879a6895355995a164e956af) (br 88 (br 87 (k 5 14 0x851fc5b234a150cd314c8b2568ba0ca72dd0b30c9d) (br 136 (k 6 14 0x1ae5398669c5d472fd435146b9064a98645c9c4da7ea198645c8d5d10653986459a647cccbb13f53cd7b1a4ecb9865c94f4592b2b) (k 7 20 0x8329d0f35c7d28c41a7c8f17e53a048d04a538d64d9ae26d6135d478b93e87a8a0a73e93e619b449275474cd1734e4680a6b4f4dd454cd731fd432e55551c29a0cd71a6bf43d0a5bd24256831fc6f369024d93e29e9598c7f2341da6c29a9d4329ea1a6e4394f494596e4fd231ad2b43c9f26cb75da842574160a924b93a20d4d47499c9d232470f53d2b459764ad27574b929c9b4f9515252af5))) (br 68 (k 0 0 0x0) (br 96 (br 78 (k 6 13 0x141a196ebca669194f8ba6eb0a567742d27312b8a8621f1727e87cac9f22e82b0a46f505336936379513ba364f91693) (br 128 (k 7 19 0x14d4e51a2ba7e91a3ab4a9aa88473482b9b4b71c48d194369a48553cde29a8ecdc8549d2bc0853543432dd514d55f2542d4527c13695a9b2553d4257a2c3b8691c4b726d0b53c5e5453b94285a56ae24d5e45a9c20d2b4e47746ca750ac229d5ec3) (br 168 (k 7 18 0x9f4e57753d3346d4145d1e3390ea991aaea368ba9e4f937618835387720d2a45d16a115b938eea2986918db99a361dd1b9b9164aa4c20d428594eb092aa2abd3508335d615ad479aa1e1e54f6366e4cd174d55353d0b14e9f11e8b9392af5) (k 7 20 0x21ea7aaab5ad34348d6154d4130ca745c4aaeea0adc9334c9ba9f0b22e5caa66b9164a9368d8ee5755b2350a3b96f392574f46d555153762492d049cc2eae09a9596e61ce5475051748dea57d0b2dd45579777927d35)))) (br 128 (k 5 9 0x3ea168da82a2d5d2727c216e64da9e5ba828b186bb) (br 78 (k 6 16 0x26c8348d063e9b65b91e4d88385a566b9767724c1ba8e5d8bb42c8f3ba365b98d270d29faa68da828b8de859631f5062a9ae9391a49a2c078fa3b94e9f) (k 7 22 0x33a1e6ba14952ed0b1a453a2e3e91111e4d84cab16d2548d1b50d4ea7a1e9b9ae8516f45459761352a26cee444aa4fa8e750ee4d92729c3aa5523445a61374e52542a8a91d2493bd45524f11458a0a147f4456348cd74ad474dc93254f24f97779))))))) (br 96 (br 74 (br 64 (k 6 21 0x4d7a99644c9d3f26c7134d0b538899995e95d155d46d170f5b88a7516d28bcd44e5352aa57252752d) (br 88 (k 6 18 0x9b13922ca72a4656595e858d34cd0aaed151722e9991691a7e9c96f1d31936478963f906b1a6e29e468596ea193f458839997629e1e95a3af5) (br 40 (k 6 14 0x31269aaa6d1e5963b90a458a6499843b92696c044fa02b92343ba0247adc45da69ba165b9ae4d14595a9e96a2e4d8caa32eca9) (br 70 (k 6 14 0x4ad0b48d274cca9285815b5514d52d25a9aaa38924c2849f4cd6126eba9aa7220c931bd3344aa371) (k 7 16 0x1250f52ee5b514050b4d4509eaa899696a3b395e49aa8a4ea9eb09422eea229e022c22eaa24d9bc9f4b4c25a5351b46553d454b4a109fa2d45793d4423ce254fa2916b2ae6ae95e8da4a9587a054f52ed12658939127a9a68ed155d165174ad3914325269734ad5d42d4f58459225514e90126caf45c5ba749f2ecbb71))))) (br 78 (br 150 (k 6 17 0x1174cd256da569ea7e9194eaba4e99a865468e9b9a4b714793ac6a19a69994351e565ba6e91bd4bb1a6c4977950d350ca726cd241976b596eb9) (br 122 (k 5 13 0x4fd9953a1eaba3a49a573d5743bccd7920450e568ba165bad74124e8593ea3976cba8751) (br 168 (k 4 7 0x932854e9ba829fa665097781) (br 160 (k 5 10 0x133229625393ea390224b0f4cd173bd5c87a4c92cac4cd2ba39169292540ad6cb) (br 176 (k 4 14 0x1bd4e6d93f2758d3f55d7951c935752b45d4f) (br 184 (k 7 17 0x24c419765bccc5ba1e938d75dcb7595164d8b28594e4fae4266add35a96557345d4793aba2856555cb748d6b20cbba1877699734fc945364e44a4685abe177334951729cb71de6e8791b5bd7361d334ad2758d4d574cba1c745ba9ea1a8e0aaaa53af6bbb2eb3e049f5e5435cd5f51d4f93a1f3d) (k 6 23 0x2674743d5f22d5348c9b2fc8f21c832acbb5ce6645a165b9ae91ace87a7e53d354f50c50f429facb251169fa1ea78de53cf481))))))) (br 122 (k 7 19 0x1ae4597e698668e98e4191d919234dd2d8ba824761609ba9a2f2787a9c2a644a1647c9d1d4b434a7a9fa8e969072353a569f50c8b93ea7a3a53a1e4da8685abc8ba1eab03d18e4e96a826188185a66558fea1ac453c45b8a2e96b1299b1aa1) (br 66 (br 80 (k 6 12 0x28a8091a96a7a8ba4a11672998e56527c939162d9368590e4fa2e50cb2a0295d151742c9f4e48a92947495174e51b71) (br 92 (k 6 16 0x8d1fc4746c8324687a168ba8e49aacc799a7a9687aa0a1646a1e92916b2af280a6cc318e4da466ba1ea397e228eea718645a4a04a8225acaa9) (br 142 (k 7 14 0xd350c7b43ab6d2cf50b4dc53a7e93ac249b0d3916548d431bcbf51d4e32d6551c89549573321669952b2c5c919b6499ae9ba2e95a4e4f95e54a8f250932bf1e2bdb69f943235732ad3d55d17a3a1741) (br 162 (k 6 15 0x58dad7954c9fc78e29baf2a39534f25ac350cde69a7e93986a193645aaf2b14f3328e9595f0f2a70b2ad650458e2a765a6ea7a56549af23) (k 7 18 0x13e54c9d3f46caf02bd0da553d8d27d354cd27b885a4d6d29fc945a45a5591626d618796285a674108293af227e829ba672d28299893959969b91a4ae1e4b64648d474de4a2ea9bc04c34cd71554b14f64e859a54f35c9f91ac6adafe61a5641a6e0af34c04cb35c8355c91c9d2b5e67a99927aaa2e8793f4dca949e4a4952d45d0b4cd2b1368381))))) (br 101 (k 6 14 0x2a49354ca393a6e6bdac9f19c77205524391e939464fa4695893535365466b2524a9ea3aa38b151e569aa5ab5d04a6a7228e6aa1962548a99b8eec325aa3902588ee548f333) (br 107 (k 6 11 0x16c7720c6922c9f13461104c63ba564fa8e9b89f18c8b2052526d264d506af08920d5e939269ba6a26a8cb1) (br 77 (k 6 12 0x2bd2d21e368d33ba4e6543c87285271dd2b45c053324c93a2e5c98e45a1e4995e22cee83117508ee8595e95a029a9729e9169f) (k 7 18 0x284c3204b74cd234d4c724c27d3d185425494644942a92053348d2d19cc734c8b5849327d353b9632b02a9dc4d184db31c8b5093e2254651d5658a0c14d069aa824487a51828646b1a6ab09470145cc70c7586469aab640a2e9f4ce9e20241a4a91a2e30a84d327aa320477202a950535959628f)))))))) (br 84 (br 70 (br 149 (k 6 19 0x2b69331c8512691a6a2bcfe4f9dc79504b943d236551d51ed2acaba4df0270e82998f2cb674871475794658a24aeab28b98e92a66a126aaca823f9265093e639464096291a3cae96295) (br 71 (k 5 13 0x14129d631f4d946d73254ab2c4a124649aba9aa82495274d57258c043e91240a7ccb) (k 7 16 0x4cc87add5358c7d116af2a2b1b0c8548d352aec727aa0a6692913411f495224931e63a5095e9aaa2a7c8c892c47d1ecaf1819ba9f1b25493545352aea8a6b27808b72cf2317293254891f4af2c4a387a9c3ca7c1723ca3a53962acc6d73a3ad60ee4f98ca724d6b1e4a30c7238791d4955127c794d50151e4e47666cb))) (br 74 (k 7 18 0x1965c8b931d2729c6526caf226028b86395f695e65615f6948d4524ccb50e3a4cc7d2ad77891492dd2355e2ea792b55caf9aaa2a2ad64799631d2753d1b4d4cb539775907d9aabaa4adaacaa2a2aca5da4711022d72369a68d9dc9332c49c74ea4492b5d91e42944a2cac8f544ab43cfa448da4d8925d8b2658ca28ada50e3ab1) (br 66 (br 135 (k 6 18 0x3da825190291a3a55a2caf035524755f989505235ca3a938a257c949f15351ca6bf1e47237896409965193e49a4657a9c1dca12ac735c94628a4f1728a7d2468ba4e8e956b1) (br 128 (k 6 20 0x519629f8f263d16d6aab4249a8ea1c9d4962427ab132e932324669b1249a871d4acc7903254d45ac81555735249332d478da6aa2a5741) (br 79 (k 6 14 0x292b124c872ac811c5250fa45a6c7730d471274ae4a9ea16a4a8ebf167918d3224a122c7b1dc9b2fe3a3c91e3ea9c2ea4aa38e23bac6578faa08f2cb) (br 142 (k 7 16 0x5148f4cc9d62438aaa2ecfc99ab655d1caf14f171f41bd2b9f95eb999691c94afa86a9ae6cb89350d5b1c64e594a11fcab56e7e63865cf5571ca8e9195e63e1c9b56c931165f936b3ab7795391e4fc9b8bd6446d7e3c91ead9569fa2e63a1657d0457aae9eae6b1) (br 149 (k 7 19 0x16ed2a79d4bf9a91ec0a6e9f861da67abcae4511115d5431c64e57a7e3ba2e47aaea7a8f591362890e5fa7e4491e57d048b21cd328d431dc51acaa69aa66a3a9e51e8257aaf450627d2049fa2263a2eb1) (k 7 22 0xacab3494954156c7f18d3328e6e4999655aae88953504794fd59a39631b1373bab663aae99ae60f29994eb95653658c5cac8351657e53a1650aae2889b889254f68e58c9c890b99b2c7d6547aaa9eaba223c9634516323)))))) (br 88 (k 5 9 0x12b0dd2765a924ae468b888cad27479f5551971d) (br 64 (k 4 8 0x43cbb3eab72b24cd348d2742c9f) (br 46 (k 6 17 0x49ae55922c5cc5d231ed371e4935cab291a4ea8a7b0f2248f22ea9a6ea3a46d095eac9119e90e5f9172b2669ba469ea86a8ab2bb0165d9125791f0b172449969f16e57996a3a2e45eb29ea871d) (k 7 19 0x8b5f9423da36a093649a565d9568bd644d996b1d4c3942d2326d171bd271c516a38f25d86f1dc7f49887d254e4f87f16cd31e4f6b90b75643f25d7e32d4ead956959363c976499428bc745390f26d7f4ad7e859568e9762ecf67d))))))) (br 92 (br 74 (br 77 (k 7 23 0x46cb1274613d8fe2b98e349ea45996a19798dac63b8794e96e751335e55993aba8348d6518f37a4a9aad62164e498694b6465ba870124e99ace5ba470b26a9f24685aec91927928eb0f1634188dcd6569c8c74f8f68796f17) (k 7 20 0x1174d48d2dc1448d4596e5db2caf34d432ac45d339aa1e5b93a46d33a19a64ce16772aea4a5ab2ccd631dd171cd1125b232746ca7d1e57a8e4d4632bc772ddaea1d3c2ee4653e4e4f92387aba49d475750f54e2ef528e54d474fd594b54528ab193a462a6a12bc752c68610a3fa2296ac49327d251566a04d9aa7e4eabab11dc7524c8f698d32f32d4ccb148d475a457c94792e2b4cd51b2b)) (br 78 (br 79 (k 4 10 0x7d91a8e53e7a589ea65a5b2714f0b2fc77) (br 59 (k 6 16 0x4aca3a8296abaacd1d3f95a6e51c732ec8b4f47f26e1e595574b54f2ee474324d1711724d59446aa09629916a7ccc2ccfd2d4f6565c646d324687aeeb709b9d6aa9197646c2cd7) (k 7 15 0x26f1b44453a8649c9c5d4b53d2fc7d1164e9bcad2317f470f54b53d2fe4ea4a8247a0c2c88a8db5cafa4e9b96ea397f0f0b10a732e3688911939d6aa919264cd2d4f53f4dd2324e560a5254dd1749c6f36c8ba46a0adca0ac6aaa4e1e24cb7494b9a5b2746c836ba2cbb))) (br 66 (br 99 (k 7 15 0xd308348d01938fea3acaa11ecaf06995abe45aca23a4c7728ea7a66b4ab261d553f164b586b2d4051151e4e3b92d51c834d54552646a714f0c280a7a2daca692b7412af2b1dc3c87a8f3a9175948b4694f1dc8d29cf69b) (br 59 (k 7 14 0x234d34050b20c8d48dae3f9869997e859a64baae16ab8b9a6a2a5a888f291a1e4b9259fc04c34cc2cce48343d2d1e51aa70bf8da2e80a466ba3cac8c3235454b523596863a8fea9a2e1d53954d5751616a114f4050f45d2b51559504c20399fa663ca354e659234d41cd0cdb15c61445451e48f32d169b) (br 69 (br 77 (k 6 18 0xce4ea1a4687a22a70dd634ac4195d0b2168f5043d59453ab687a36a0a561b86647c5c80a4e85ac6a7aca8ba3497) (k 7 19 0xe2752c50127a8d44493539963392f1b0418a7a192f3d4d52d24d7332e032317b3a8d29cbd4b10550148d4e6582f48ccb50d535652550ae68893940527271533d52748d4e4b91a579429689729d07170b14e54550ab257883469a63a9272b12750d4eafa9257a2eb9996a0a4a959625fc3c49a6a4ba7a5fa1eafa5634a4ed7)) (k 6 17 0x46e7a8b9ea25906a7ce47129c6d0b48c4b20d4345da6a72fd0f4ac5391e3ca84d720235d734ad1a3f9a6a194285abc0bebc8f6d34b64e85a4680ac6a0a2e57a1e9b)))) (br 62 (k 7 21 0x534accb4b5164fa2eab8f2a78e6479ae53956a09a64be8caf14e29cd320d2b2847349db64f92e2bd474b4bb774e45094e619963992e479bc45eaea390624a564055e6593e32eea96cd44783a538eec71b2b1) (br 70 (br 99 (k 5 13 0x29d5b4cc25284699ca8f2727b234949ca6caf1dc619423b92e4d916268f6579632b) (br 79 (k 5 13 0x45575b2b293685a7f174053d1964da2e8b2be658e6c3116a71268f) (br 69 (k 7 18 0x14f49cf52acbccb525574938f493284af0ea96c5ccca2eb1ae6508de1ea666712e8da82929543d2c5354b53942d4e46d632853629c3d939970124693a6e53aba57a2e830a726d17938eeb1a7e8da8228693a83011d64a9e9435ad734956345e470f0de4f536a092e24e9b1fe6a4fe4649cacb292e37a6e49ab69ea1eaf877959965ba4ed7) (k 6 17 0x117504ee55a3649a2eb28c614e99a7a6ba57716c9e55d494c31fc8ba84a78419266ba6e5ba6b011c64a66d4e35d2b2dc9b8b853a4a7787a16af2c465a5621e55124b21bdae97)))) (k 6 15 0x26c26d4e95996a1a6e8b0c68ba9eb2a7e3d0de614b44945ac4a11dc293174e5674da6e5389c9e53f51d2d9396ec713685a1ebb14e55a46d3)))))) (br 88 (br 78 (k 7 17 0x1552ed2b23c4d95e509239590a4f90b47a6f172465f8f665a6eb596e8b22c7f1ccd342c9f5fa463292a8b92742d375ac6f479ae4ad2732c6148c954d9a44a9aea3aa24fa1e4cd2353d574dd2da197e659164793eb0d35953333d27b2d2564e117630ec952eccb43d2723d362ee1626da67d1369993e20c8f32d375c53393a7a85a1e28741256564ce464ce92f52c25b8c2458cb91a7ea0a8e4f92b1d) (br 70 (br 142 (k 6 17 0x142429b4c727e579b2659474723c8b27e579164798e69add3793ac6999a68d9aea1aaea398e31a5647a7e3092b23) (k 7 14 0x12b1643d43d0126ccb2bcd7142b76592a5095e42a0240880a050ba098e4dd0149cb751c9723cc720db5954e44ac9b308b24786a28818cceaf28ca123d0208ab1a2e338b63d2aca10951e8c32304d32ca74de5b354583d639f46ba1e00e5691947584c72dd4328c8b4ac8148e5a93a8e4baae57a166198eb1aa2bcd36ea20ca723c57b5d0af5)) (br 74 (br 142 (k 4 12 0x3396f713d56354d7d4fd2351d2b58539) (br 149 (k 5 11 0x12345d1155457dc56126cd34469e8b976aacd55d) (br 122 (k 6 13 0x3fa1699aaea994e4d96f1722e99a8e9ba7e5b976a1c8c972dc8f4dccb9198e41a8699aa72726e8b2869fac63fa6e8baba5d95f0f) (br 62 (k 5 11 0xce578f6a723c31d3d574451e578d6659766994c21d572eca687a2e578f69b) (k 7 20 0xc72bcd31fd6320c9b32d5542d3750c65937332ec50b4c9b32d43405354e5472dd4e4b51611d472ee6e32ac75553c6323d3948d3f2ed6334c88a24b1a6d2d50e6620c9b22d232dcbb50e1629e1eae95f4508a448ce85a1ea390e57896a369cc05554cd175447527da6888af45cd341893a674f13511479ae65888a2d551ed391bc810927342c85abd3669))))) (br 66 (br 105 (k 6 14 0x25a4f8da669a98e888a7a7a9acfd799193e4180b4e4814ce2e585795053327d178ea9ca28fb2b18c338ea37a229a8fab1a564d4814fa3abf) (k 7 16 0x12d14e8f20c4bc5d6b5544191e9bcfc9ca2e8eae295aaa4b8d63db1d330cba0a7e61a9e5fa674f48cd727d1120d1d23ac7a22c351c9cc5c08ccccb9381991630a8c832bd3d2fd3331c93a469e8bf99a7e57bd66a631ae4097e3a94299906478ce9f956578976380332d3e7f157538e621ac6519069f83aa3a918e680a3c50956a0a2e51a0c7aa4643a3aa74592345d0245cbf20ca74f95f0b)) (br 50 (k 5 12 0x28c6723c7549d0b4cc97285351fd232050f20d0b51936575764ba7c3f942a3ab65bb1c49) (k 7 22 0x12e85c5c9b29c45d494dd456065a85a4e18cce814fc5550f50d4f93a9291a6695ac68e9174cd4f4dca72dd0f4771b270a4411ad3f27d3558c7f30d4f505114cd551352ba289b4ac872fccb29cb749e5a8b216bb096cad634794e5bb1c9393e859363f96332d3750c41a6f2b2aca71363fa830f29b1d45a8e43cc353d174dca742d5e42d764dc8f5acab29d8e7d)))))) (br 154 (k 0 0 0x0) (br 74 (k 5 16 0x3f9a6a192d958ba675850f20d53555654949f50936a2a16af07ba1ab2b693e85aed27) (br 78 (br 87 (k 6 13 0x46cd72054934cfa41b2ac0a3b2553d114b4879b68ea4a69a9e9b91b2b1ae5b9a695c5ca89a646a7d0b) (k 7 17 0x26e96ac6b5a664d9026ba8e4fcd74dd339591d4f4a74ac9f879251b6a190269a9c8328c06e4a5391e399069f938a7cdc832ad515248127e16bf10f468b2a48f2a722c451052591aaa29c7b53e4e06e8d5247b23e2e1666608a69cfd472fd5549d3d22436d5b93a1eae9378bdc453d663a1168b9a651a471d2056119d5152616b7)) (k 7 19 0x21ea3dc5175456153d2d2049f4aca7a6687aa28b9d49b29d272dc4599d0f4dd0b45d61b0a56a18c6d1902831969f5791e4d8ea55a4e368a75ba668d49419c9cc951d286a7149859364b8ceb6a8e93ccca327d7e27299ad62593e919070b29d1713f272469ea4e4fa568d618f285)))))))))

set_option maxHeartbeats 0 in
private theorem p2_1 : ClosedState 117 238 (0x14000300080000000000000000000000000, 0x402438000400000000000000000000000) :=
  (br 102 (br 97 (k 7 20 0x1072b21c6523c774748538a3269a364ae4eb2a2e85a845128e9fa4e0eea15ac9f4cd652ae4a49e9241afca393eb28ee8597e8d9468c90b49d2545d5b53cbf0ee9f3d5194ca9c4ad19135063baca8b93ea7a3624ea8cac6f478959dd33205651cd1b5f91d24c389dcbf2a29f4654e46576a5) (br 93 (br 133 (k 5 12 0x233335ad2326c8717d35284972e49b4c89ba0c7cb71724fa6a3fa3ebfd3c3b9069f9722f93ebf) (k 7 17 0x14127d6325ca098e4b8fe3e93e8ca6c2829bb297236a7a8cb5c834754728ea7d0c4fcc71f57f23cb9276823b92a50a3225561bbccd234ec9d565794f5475042fd325293b258e84c9423ea6d5b25c4cc65474eca32049d2953f1f1ec48f7e9e93d5657b576ee4fd47494794d5234f63a26aa8a6499a949d5fcbbd0e832b)) (br 91 (k 7 21 0x9328d3d1ed331dcbf25cc74aab6ac8caa79469d8d28ca4a968b6379360794ad94b926d4191895938f69eaeed742caeaaebcafe9da829eab2ad9a6bd8a1cfd474f6461d49b27f793649d494bf9398f1d) (br 99 (k 7 16 0x4d43da7e498d2acaa220e829e94291cac4cd1c4da4e91a763f92395a7a9f1bc26d3234a7a50c763e37ae21c5234ce8ea78f65e54753e4e24e2e48d3ea71325e63238a823f8bc8b690a4b1d4b4714f5515c536a79231fd3b4f85b5cc538b8f6ab) (br 92 (k 7 18 0x77538fa4b9331f0a0a4d3f2ae3e3d87720d2324d65538fe18d7f4722e8d87545926abaac6d29e5f9063ba666a3cabe4aa463f87b93b5c9b05751d4f93a7a4da2e6b8afccd4353d4749ca7cd517496ee144bf51c834fd4326c7918c9d576832b116908d63e8f69e9324bae70b07d49d23319320dd233f94e25ca722c7b49e165f8731fc1ed4e458ee2e9e52513295285369f) (k 7 25 0x29d3b1ac7b34ca14f5795055917c9b25d615cc509323cac29a91e9da7aa09371f4849ac6ca357d270a122a6aa08a2be9323cabe2fa2c10692dc54929e4ea78e629e368fa7c2a34331a4e4f8ff471028d9163fa4e3d8994f94639b5c20506a79414ec8553d4792a6a998518aa4da649f52abf2b)))))) (br 122 (br 88 (br 147 (k 6 20 0x22e472dc634ac958ea52a46a1a8c4a8c69d4a75d52e4f80d5185f3e94a65d4453cfd4f4cc7d2054d1eb4aba94eb6a3ab08baa2831d552b4294a4aa9291a2ca7a66ca932baa3a9d) (br 162 (k 6 16 0x15db18e699916638b199c9b2bd76a189fbfc7cc31a9ae519964d8fe5b94e6192e42a8645c8d8d51d55) (br 153 (k 6 16 0xc8c7d2b18f432744d55157d4f959fd6755d8925c8131e3ec6a2e6b997195252329c8f89d95a929188b25c8f32e3a0ad76c694e6ba6c4aa9ec69030b) (k 7 22 0xb722c9b635a509dac631a0cb931c958baae5768e658cb61cad434f41ea8663afe8ba322967618da51ccb99a94ea3c7cbfa6a9da330b28640aaeb3b2e9adcc8135cb92bc8531c6342ca714ebda6a63d8cb0a9e5fd0e3ea39862c73535cb730e2e2be63a775d14ac3214475054735d4f95835c2c9b4655f29eb745c5bd1ca735e473f)))) (br 147 (k 6 15 0x4cd3b21577265354fd752ef4d27521b5a2e9f93abca7665a564ca9ea18a73dd5432c6f24d2e5b94f56d4e9197f4711e3da9aa4af29da9e4ea7e31c2c0f65f9d49d25d5b19c714589d4c94e9f) (br 139 (k 6 17 0x14a3fb1abeb365792a4d9872b29d4907727c45528aa26d7d4a9936195f351518f9873f5b42835195b229db0e9fa92a3ccca3add23) (k 7 20 0xaac8ab69faba5793ab98c64aa76a18b59d55d2ad1627532276499dd6325c9531d7613a8b174952653e5454318e8f1f0c35d8a6b88b8c7d36af8ce65a8650e8e5b9a7235549f8aea865da3e4aa8f776248b999434cd9b48e9e9a8a1a6aacddd32264259337f1ecc72be824f81289a919a6a532d872b)))) (br 82 (br 88 (br 83 (k 6 21 0x694590a3a8d6228fa40912aaa4e832fd19254b097e8c9131d53c1cc6d465a69f236d7232af51cb7) (br 74 (k 6 13 0x31106958de358d2abb5146d3318e2e971f43eaec450d6418925babc93a2e8321c6f4d88a258fe3391e5496e8b) (br 69 (k 6 12 0x4791726d068d90f632dd271354dd54b390e5ba3693c748b972a1a4e4e90a9ab4d1f6449b50d3b57ca94fec69190f2b) (br 79 (k 4 8 0x1464b8fe6997f491a64e89d3ea168326cb9) (k 7 20 0xc68599d1b34c93a6c1d16c7f1cd3f1aeaf2dcbb09aa791e5f8fe9392e6995e8da2e20eba4d8ea959244794233a568504d418d23ea745855d5050b4d49fa2e4eb2a45e6aaba4f2b47d1919506106976b893aba835190e5b98d35d1d1752b2e56313a3f8de519ae43a0cb190e2ba367d4d9b4268fa938e61dafd0eb1ab64e8ca5791251a564ba2e146d74ac9d4791b34c9d5458d5552b4d986a9))))) (br 92 (br 78 (k 7 16 0x6d42c6311b90882b9a4a8b94393926485271153b2fd07550834ba2e53abe5b9269395347d2b1292a4649ab2aaa8e938cebfa2e41869c5d5f4fd4353c8b56c45a0cac31a3e22a164ca46bb10b3b9065397e9f) (br 38 (k 5 11 0x1d57b5cd164b8d25ba4ed7152bf34caaa9aa088b5054f9a92b2b0fe54926bb) (br 58 (k 7 19 0x12b1b44753ca935c45a14bf106771ccbb15245a2eaad96a2bd8d791a369da8a90abe48e9ea1a3ea38995d97e01b174fc7751cd74855f50e5741254478fe53d2b24e8ba824796ea2a6d1f459214a8ee3eaca38a8e690156429aa4e319a60fa2c99aaa3e1dd770b11b23c6724d165f9769f) (k 7 16 0x20d4349d232545726b2b47cbf0f29f26d0b0c3959aebba3e85aec368a60e94e3b86d3f92a8593245c9549c9927d1b1dd365dd6e8b0534ad0b4197ed31868593e8faa420ceea791e5f9ae47d3e13f3514f9ab0c9595a4615cc32550b0fa6191e5f8b69f548a0cad0b2dca72a4bf6988542c6927d1f2544529cd3b297625)))) (k 7 21 0x3fa0a3ad750c16d8c9d5756d584794ed59504a38e9331f0663789d91946a8cac05ca34da829d912bfc2c9f0a32b9a76534d575a48f28d4159d6d8e8f2283498d8aaa9ab4c964e858294fa56bf0a891226c8dae5fa16b722d1703ba2433a189521c9746c9945d264fa164e9a6af093a7d2b5fa468ba665d8dac3))) (br 97 (k 0 0 0x0) (br 74 (br 92 (br 149 (k 7 17 0xaa9747749521145424ca423fafa31a7eacabe4ba66a7c9d632be99a2e9b2c62eea3975ad1d4512657d92a46afa42acd0c496aa28875a8ab291aa413f5147d6fb9c5d335d6c6afa86a787b4b8de2293358b2335) (k 7 16 0x5149ca92650b1bc85c8cb70696b8be85ccc7b6b8458f8e6a19964ba462ad2315d764c8d24d53e4192350d332648b1bc83859dc4ca8ea2a6a99b2d2358d1bb9a168b91ea79765345c6d3648b5152157c6f50d0b2644fd172653593a1683aaa3e1e53e47d769b)) (br 88 (br 142 (k 6 17 0x47e3285a8e5babe8dcfd4359595119225958fd156d1072748c8c912b1af2caabaa713fa1cd49183726d3f46d4749d234ad0e4fd3a85af333) (br 149 (k 5 14 0x3485a57c5c9b4fd5d5f55f53d63117348febc9535528f954cc4cd0735) (k 7 18 0x24ea7a168f95e9911c7f2dd0b53c9b4b576a3a4e6b91f332c685aaaa188a57a9c5da8e35c9b1acaf2ec7f28414d76834c89fa6c7f2dd194cc458b8b1a5ca12dd191148742d4e2d2748b23e8b93e4ea32938a1a7e53a92afa772725a9dc5eaa5b9272de8e2ddae6912731952a19162ed0b1fd1b45d272989d1168b8f64c8fe8349c6f4d9232ed2726ca74d6327d))) (k 7 22 0x2564fa7e50d6529c9326d3a41a16af13e95a6691a8641aca3f9368590ebb49c49dae8da3e579764e959958fa22e99a56752747d07d558a23cab29093243a56bb46cf61768758c2527f2126c0f8d639926578e25da423c9ae539464596e8946d27089928c0d166690ab28d9d556578b23c8fe479364392e90abe918de8d9165ba4e538fa9d8e847d564caaa51a761990ebbaed5b59c972dca749e16a9))) (br 146 (br 84 (k 7 16 0xa750429f1750d724b9565fd553348c0fe7b504bf25d7269a472b5b421c7b174998f8572fd2395aec2d9a63297e5591242a7d6548ccb5347f4ad755555b9f95d5568e5396e535694cd992dd5b939274ca831d) (k 7 21 0x2393e999568fad6bfafc20656af14f17595230a1c767e96aa2a7a4e47aaa8badca18eb5b1fcb724c7b49d7150c974d8eea797e99a3e918712dc931fd2720cbfa397328eb7ab6abac69fa9a2cd45475dc992feaa99ace96a76b1947aeaae9fa9b4348cd303950cea22d06565dd41114991ed761fd7747ca7115272fd3eb9)) (br 170 (k 7 15 0x69a9d5d505734ec26e863fae4972c4a33a95f4f56ca1d1ca0932adb2ea1841a6489284bf1868eab84dabe5fd0e9f2b172a0b12b19b2ae94125d9527cbb28d3ba7c2cb59464d8c22394328d4e4fd434ad0ba796f2715b49cd39fa8ea0a7646d3b55d4f51c5055751c9753ea251e4e22ae4d3464a096269a32a95365717) (br 66 (k 6 12 0x51d2b45c9b20c995a52d2a5590be6c9525c94e96932b49d458c745c8b919c8920d2da3902588d229d3e14d6d2bd232c63b65) (k 7 20 0x41365332dca122ca917e418bea3a3e57c74b1ae67b1c4552acb758c792ed214b56b464a942d324d85ca5b231ed271ccb1d1d7f2dcbfafca35de9e28e4197e69ae52d1bc9b4651d28d4e32b2b2a547154711dd2d2dca78b917264a72ac6594e55a7cbf2dc1b97e418995c55b485951a63e99a2f470b9379963093251e428ca5abb27e999b258a328fc76ca75)))))))))

set_option maxHeartbeats 0 in
private theorem p2_2 : ClosedState 117 238 (0x4000300080000000000000000000000000, 0x10402438000400000000000000000000000) :=
  (br 142 (br 102 (br 99 (k 6 14 0x569b8fa8e9ba647b26a61a24aa1331f8c8ee9eb02b28178b69922d2145c974d8f6a718c8c9328b92abc8ea3f8aea64a164d434e4974da429e8f6ab136b7) (br 97 (k 7 16 0x3693e9d8e2419565d91e8c9174dd2b3b88b49a64651064792659516b19461dcdc9f58450e76a9a8b2751d1718d1224c8f1cc971b44f18ce26081153a94498bf37a8e44a72b0b1a2fd374285dcdc9f58547b285549e4a8b893c048321561595474e53f45c3b93e5f91e53a2519528538ef0b1c5194ca7aa1) (br 91 (k 7 16 0x29c6f16c6519cab14ed326c58686bcb26a0b129bae70f35d1723c4cccd23594d32acbf4d53d58501478859468b11d122fd3510d2535d3334c8f584ee24a47a4e91cdcd74cca34acec539ae329124d9822e84790d6122d5718c9b4e96128a93a6e91dd5332745b22c9b225324ba4c29eaa4ce4aaca7a918f23a936939994d48f5fd171cc9322e8b5155d49499aba9093687a4a479dd3231a72d9) (br 93 (k 7 17 0x2952e9ba849348d47184ab1ec8f1d40266ea9a7ab0a8e9d052c7d534dc8f2749b298f6b8a54aca8a52ac29a8932849b4a93a9927d0114a4fa03411634dd3b48d2b51d41528c24c8b2c7d2b3066abc93b25) (br 96 (k 7 18 0x4949f42c7b49afa91aca8ba8e30b129c8aaaaa7aa108a5fa8e2aac29d10b34cbf51c551c54e8511f69a8e8b8a131945858e23b92a0ce3b9177342d852fc69586ca4f93607f478de3b9a4714e8f20535a51f93c954742d6180a951913a17e4d9dc6335d2748d471646d226665549b4e62e9aa025d) (k 7 16 0x1415748f18cd3594ec8951c5d49425c8f3ba323a93e27c77538fe2749b27c6340541194f200d3ba9c8f1fca344a9426ccabe84fa954728c89538c620244a94ab1ed4728c8b92a66a1029a191e998754d91251d464dd35495334593a4b8d655aa61c8be539428fc2d1955d47494ee28d3b54d470e53e99)))))) (br 82 (br 88 (br 83 (k 6 17 0xfa69936a195e6927d470949546c6f16ef549d164f9128d95e5092a4391a37924751ea3a91245cf52247545a8e20c7351d3e8517e28b6143c75464bfa2c871f48ca55478f91a22c49509365b9b4c3) (br 74 (k 6 18 0xc4a91b487171a2a367d2348926cb735d474e46511aa11fca632a761895244a327aa8e5b9ae4da3634ccc28f1f26d2b4deba36a7317) (br 128 (k 6 18 0x13f46da55b50b47cb71b4bf26eb2a0a3646aaa2fd359daca3495e8fa9a509365bc2543142c335d27) (br 155 (k 6 13 0x34cdb22caf234c1274a92dca346c44952368d32365634d475945347d7e7ad8c459123f9861d57e8ba365b91f97236d7) (k 7 16 0x48d3349d1f1f0fa42912bf0fa6d8da51b5c42d1245a2e87a3693b2e5b8a90ec9fac63aa7299abe939b71f27cc3478a323d3325c5b6b91746d394dd6d35849aea3ada87a3285a869ca4e9d90e8fafc69a5c4728d1726d3f1f66610a2e8486237afea10628597e328fe60b0cda7a95e0fca12248f28cd726d274f961514973d4af43c27f1f26ec71749d1683))))) (br 96 (br 128 (k 6 15 0x42d4d48d2746d6993ac69bb1eb2a468fa5635f276456354d692a4b7a297356e6aa6a8f250ee4da5657b0aa2ac2aaaca8da3f0928a50aaa57a168dac2b2a8653952c3) (br 78 (br 56 (k 6 16 0x3027711cc2c7cf50c48526ca7014a665bddd1f8c93b5555f51d0f494b78491f5390aa193639136696b93e8794635c8e5d956345062ae2e7aa16698a3a191f539254d96f41) (k 7 17 0xfe319ea43882bf465610de6ba3e46e864fafc9335cb792a328ba569b9dd5b0722088d8e69f96c6f34d2711cb7ad92734d692a53f4248fd064a36ca39ba3c1a6410d4ab92a6c464d326d2624ed113717aa83bd353b5954347d3f51e4a830f54593e3b936a7)) (k 7 18 0x1092da69ab647a3e99927395a4a923669a3e8ba5741049d7567425171dd7d9ca4695e9447ee265f0261a5657d37a0a16a3d148f8fe5496ea392b6114355e6687bd40ee531bc2db44c341935215692a4791dd472ecc346c6b9b8773454e4a971464d73d4510ee8351cd7104c3b99a284a32b0a34bf29c2dc773453350d8d26f453d6e250ec2859a43ba2e1dd6151d432fca253a168526d9527))) (br 84 (br 87 (k 6 17 0x153224d14fcc350c9745c6192a4b8a0a0287d0c6354cbb2766e4f9decabca2e929a238a023c91a4e90a44a822557f4993f1f4ed255054743d674d6da95a6eadafe4a95749a3e80b5cd3) (br 91 (k 5 13 0x9f97e69a3c4ca0292d5d0f919168b9231cc8f18d174ce6e0bd33a197e7749d5b) (k 7 17 0x3ea4aaca827726499a4a4cab2a0b264fc7c04a53465374ea6aa2ac64a93293126a3137090d7596368fa4e999a62ca6b4acbb18cb29fcd323c9728c9f91eb3aaf1f9ba6b654cd6749d1f4dd2b535450d34cd2b51712a69129ac25435064a236aba4ea6a6a95a8b2513728d1fbca82bfa56cca7e9922439a6aa6c2602bf45c6893f00d49a7e42cdcee26f1b4ad2725d7ec3))) (br 87 (k 7 15 0x90abeb69c50b22ca129c6b1a42aa3ec69461865520d176347d4266a35c2aa6a6ba0d173f8a0cdd531a4a35851f85a25192329ca82c6a364de168fa8e9d8711268b7935a3e6badaafa1292a7e5391290a6a8b943486176528685a122133b43d0b38a3e9293220d4e9d) (k 7 18 0x41ac684a569acdd5f49c4714c931ac7145d4729c18a6a9c8de9ba1245a4e8da5cb2a6e85a36a1a8d1fb1afe84a32afada3ea4e8d8fe4d94e419ea19d0946d469f91f4ec7349d5f42ca326e87a328da4aaba4e51a568fa649b1053abf))))) (br 74 (br 96 (br 146 (k 5 16 0x50d0d6d49d3528cb727c9b16e89185394fc4d9447151ca9) (br 83 (k 4 8 0x5142c8709f192249b136af3d4b7) (k 7 18 0x162459131f26c2c63f3954c6daaf2b235552af1b5f42c53946d65becfc9c9468d93b472dd2b3d58d26d45465614d4b72271249cbb42cb71649b124894d6e29c971225474ad354e49b46846aa5712888c9a71f554d7224c726cf54fd2718f472dd633343c28e211849f2bd3f2249bc492b47c9bb8a729a8a22e28ca6aabd956126d2b4e51a36d634d53f4e44f8e654d1cd326d532dd6317))) (br 88 (br 139 (k 6 14 0x13354c9b49caacfc54d5b58e7e4bac2aaa3695a4f591ae53ac69ba7e8fd1c579a69ba328fab25667e4daab352e6c8cd5796563eb396e99a8ea9a369d9af39) (br 153 (k 6 15 0x1a76326cb75552735da641a6a48d0ea98e66b96e4da5c9d3d41a6b9b6cbb8f9aeb19965bd74abc6c46d2bb0d1d3f) (k 7 20 0x1968f8e6a91fc45adc832349b3d4af0f563c87a1ac6b99a65cc8964e3e47d14f558d532dca1aa70f9ba8e8dac246cb743c893d4d74fe762b28fab680cfd4535d534dd3b2874736e5631e6f36d592dd57515479cd753524ebca72ae8a949cb726595574af4491e9f8579a6639bc8fb6c976556523d552dc8fcd465942308ce398d24ba4f238c91f48cb74d9532bdeaa7))) (br 76 (k 7 19 0x57cd495a4f5926761464b09e52137a28956519763e8f236ad2998c72ec5bb2ca304e8b2a6af232aba286b2ed0a3b98e478de43ac690a6e8da4c659168dccca32aeaa65d1f48d7d92de448c9347d3331cab28ed25da42b08f3650ab1ec734aca726e7e9d926458f290a367509396f455548546cafbc86db0a469aacb01) (br 40 (k 5 13 0x62919563c936770ea9345d210ef3b214bb32c8b) (k 7 21 0x17665a5657a75012c28d1f5194d5755e48ba6a7527e91a56a3aae8da42b0976579563f9ae378e6459962126d4348cb2c853a9a8bb2bd12a2955133aa83b93695cfd239294f691e4891b51b51579484ea0a1aeac7691d5351b5615e5211e4cb1951b891368cae6a1ac28daaa9598eaba4ea2a469a831c596989aa393aa722ccb46cea0b26bd9473094754697759))))) (br 162 (k 0 0 0x0) (br 122 (br 96 (k 7 17 0xaa72d2cf428ca1d2a258934c710931ed1727c4b2258951d4e4e556851545c55d464715093665986c4a3e5fa84ab26c6932c9f5c414c5d0a5d2dd651472dcde4f9a29189bc5c5da86a396eafa775d27cd11ca7a109434f55db885bd05274cd475d55d4fcd29d13345c5d5055d45a8e10ba0a7a9f216a730cab4cd434289f4e96eb1) (br 88 (k 7 19 0x1352b6449423e8beb1a6e8c94f332bc9ba869d90a3ea46bfac641a2e5396e4da9aa1d642d96e9dd747d0ea46aba959963ea9b419fa6a18c8d26c7f1d5235353f50c8ba7f359993d45d374cd3f4d54393a2c9d95b1aea09f475215179fa7aa3a6a45e4e0d6ae8ea8b53a7c8fa564b81aa9b191d55f4d5439f8a79396ec7) (br 104 (k 7 26 0x136d0ac23086210a5655d74791a46593691a9a6c98657a169fa65274d47112155a82a68da9394e4f8b1a6cc319d0b1fc9cacb3f49ca7509d49ec2d6f32c9b47d8957c6348d4745d2b35d5b27c7f2ac93ac94748d3323c934ae4248ee215987d0d3347d1742d2324d32538a0a7e99a42bcae2bb1439fa6690afcea93a7414e61a7695a6ec71fd42519963c93a8d) (k 7 20 0x1714e5471552b49d3d2fd331e48ba14ab27e8329d1f578fe4d91e55a7651a8693a72998da8d14eb72ec29b3347ed29cb1abea42b8acaac96e8b9d422e5398642d667e9daaa95a6a4fe4ea188522c7d2ee665d64242eba9913f4cd3b464a71e52149ca39d57924e995f8bc94e9fa470f4f4db1b72750c5918d0b27e93c5d6e2f24c8faa19dd3d36d5e9d)))) (br 78 (br 146 (br 108 (k 6 14 0xa165a2e615aeabab649d1e539274dadc5ba4eb1a3ebf4ac5099641abc8917e48d6e958b79393e99) (br 96 (k 7 18 0x4ff4287a2eadda56547cd327c854ec20e6eb3aa64fa2e879ae5b9364ccd326e9b714ac8dd0c1351fb6a865bd05279ba86b3a56a9aaaa69366ba2e4fa1e5b88badd8354ccb24d1b2157527cdb47e4e50e829fa12692db47) (k 7 19 0x8dc3d7e559465da7653a824c99691a56a3d0d3f425272346b9269383bd4d335b8b9d949b46d0f59d6f29c892152b91a3e07d26c8723d764299632e4648d6e5791b892469590a9954e12a186f2ecbf51cb7a0aa469))) (br 66 (k 7 19 0x1b6559d49faaaf2ac8fe22d322eafc3d956299164d8e61b8f2a7504ab3a8fa8b8960aacb1e47b1f4ab1cd324251756cab26c8b264cb695212e92691aa403922c9f20d7e5599649937552eaea3494e36c8d48ca9a0b043e88b1f48399a824c8be6b99642cd34fa1222c379162ea3d471ec995d51708fa0aea7d1d552b1) (br 58 (br 88 (k 5 12 0xa91b6caaa8fa549371751d436553d0b748d8d8c9b6a6a8f331595963254a6f0916f41) (br 108 (k 6 17 0x4cd06aab6e6ebc9523e8d251d324d9461f59645a3e24e4da3e47abe85a36958bed120c69aca32bf17e939465552732d2356e66b711717) (k 7 21 0x54d239f9239ba76b1887596b33f59d6f4ed4d4ad2336e8649a6690a8ea08aba3e4ca829dcfc5f48616bb1479d8c625d2729d424d83fa32b2d659604b2aeb34358d3b51d955e47957d338fa82bf0ee5bab62647f47d1b27c5522c8d25c7365899add1f2ad424d8659367f0fc9717565a2cb70be995f8993e85094c99232458e23cadc9b1ed4e284938b92b2fca72dd0b45d21a0aa469))) (br 50 (br 88 (k 6 12 0x4257e419b33b2bc4c9524f8c684b2c8b91e43a851747d1e5795b4da8e6d90e418d34fd94509364cdd47d) (br 52 (k 4 11 0x13b87a7e99a2eaca4e91a7ab72bc7d) (k 7 17 0x1e55b26e8da2e85a4222479b294d49abca18febf49c4ccde69a468b96e1173732c9b56d212bd1742472197374f4466128ba876555d2747eb2a99f8deaba3699a469da4241a32448f22ca7ad90de3c9268b95e8490e3d9464490607732d6e5fa86ad8f6a928caf22483b293f5654328c790535b97e85946a1a775548c8347db29906b9dd0b19cdb2256e4d906508c268a3541))) (k 7 22 0x95d348959d539986f9ba7aae8834ce8ebb9166595f693441a30f2fc8942d2741916548a934597612766589332c711fcab20c611087244c2457996419361cc843b89b20cab8ba7a0dcde63e12a191632e8d91edb1ec5f6895e65dc45bd374ad1b688b78b92bb4a4f5907332d1751c7b549ae5395650d5e32d26449060febf4acaf20c896ca6450cbf5b9564dac2539960deb729c996cab24595e69))))) (br 88 (br 66 (k 6 17 0x146558c71f28e8ba672b257371946d40431b5d3550414c875847319d16cb2a42f8e693a6665895c24494ed4149d176b9b63098663a3c268be6d21ca91d48b1ac6720cc32ac6d945419e8c24798ea7) (k 7 19 0x1522ca3cc32bd43186cb21c8326c849063fa7632c53a12b9a7665dd5a54591229d8f3330d954ad174ed1f26441584895048318d093688ba3f61184d726d191f53342501505a532cd4a118e54a8e4ca1206763a86b99095492e69c7cc322cd926c29d16518ce3191ecb04e6d9b2a1baa823084113620946cb2253b2644db6533424da75)) (br 96 (br 66 (k 6 14 0x13647d05095853524e289563baa699a1eab89b4d4a184871134a9a0cf43f47b0235a8643b12578c23495642caf1dc8735ccb4d92550d9454a6a939429eac301) (br 154 (k 7 18 0x3459d9296e548b69b87a4d90655a7ea19373b8a348d3350cd719d3720e3e6251b1e53f42c8330d5e89171ce86b3d32c8dad2d2ae232eea8c86ba4d71124614ecaf22613650b2c26aeafaa6a3a7ab0a8701) (k 7 22 0x14d84aee3795f370ef3f54cd132cd726d1743d33224a9a7ebea1e91a9ab2db4479ae4d8daaea66b72baa681336d1f28e0254a574349c23ca35f55326cab0ceb727d133901718ca32dd134715b45d1f51d2b449a741))) (br 104 (k 7 16 0x486eab2a82aecdd6d3b8d69594d5964a495655191e3aa4acb1ed1713c931b4a32ca33a5c6107ad95390655b0c164ca928ea50926152751dd1f1e49b1ec9323e30cd48b539a56f5754d44dc5c9357556c7) (br 84 (br 146 (k 7 17 0xa68a29a94e4f9ae774acae92b5ccc3214af849137918916ebed767e95957ab9568bb1699ab644b0ac4d94d74ae6a55e4e40475a6da4328b4d954d5cf1242a47811ae6591e6396eb3a46a6917aba86879238fa8f41) (br 66 (k 6 17 0x4fc8d1b618e67749d3313d6195e4ca1ea0ac250586879dc931b55b1d46b006c71e5092ca9cd72ac45d8e8f13f6195e9591e87a2ed2b0a99a42b0a1280956a1) (br 58 (k 7 21 0x28c0fec32dd4d5666e80a6aa19dc8b4cc15542bba129a926a9a8f374655b22d434cd6e3c98ea726453c7c9e94e87a66d7504938862f8e651c9ba6b3f4654d25c51eeabc9432761a1ea0a3e99b2cacb126d) (k 7 21 0x992bcc7144c3224a0a125b86b2dc592ad61478ee359863da86b091e3ca828f932591f46192628a12894654e58602425412646b2bd1b6b88da4e4ba3280b0d3323d96237414cd0930cc72c64591e3e93285a2e9f0230132cd4a1)))) (k 6 19 0x91d0cab1bd673ba9c611952b42946a6b0cb71fc7d574af14e558f251a5657a022bc5393657a2f3f4ac8fac8baadcc3a6a4223eba99))))))))))) (br 133 (br 93 (br 143 (k 7 19 0x63c67275711d4dba1b4618335364a15dd3b50ca512a5c99a4d9dd6b25cfb4f4dc4d9ea4b8ea3b9725493a1f411c673e94751575395fd3f2bd4a90d046d93e5faee29cd49d4fcdb2943d5628095f4110743339725480758c3320ca52fc6dd0c4ea8d0e3f46d2748f2c4b927d2e4da42991593f54f4fd4326d634ca429c942d1) (k 7 21 0x9b55cb723c770774ecdc9d972a894f30e6e68cd5591434e66aac8339468f274cd294af50c9b1dcc3a7a74a325c89594a9204d928450a76832544c9524094237a769fa3caf1dc54b0d339b93b68c65411861325c962f51027725cb765c318ee6c982689325b9469ba789929437a85414f4d12746ca8c4d479344c17a90254a3c0ad4a689b25096e779bc8c2774f30d4a5b91e4ed4369e82579a26c92b21)) (br 128 (br 144 (k 5 16 0x152bf56cb74ed499f94661a864ba72bea3e57a9527) (br 147 (k 7 24 0x112b5ae64d9fa8fd14a34ed7d48cc34f48d29e47d2a4f8da42b0a9faab4f20d4528a4da728f946a734d6222d9a9d8c230ea8a8aa56188b17c8328d329e91b59364a918254853ad69baae9f94f69ac44197e5291ec99a6b929e4787ec18faa62e6a547e926c96e61a7735) (br 141 (k 6 15 0x32a9dae6955546530d3923460a76a9ac6adab2bea869c8faa526430d4a4d94e3eac69195608b58d9342a77650a74592e2393ea55c95547a86b9b0e5f9724d94e4b95ea5575622959b41) (br 143 (br 160 (k 5 16 0x26e2a67ec3b2a26e8a69abab15448e52b26b695ebf80b34e7e3da869da729bb2aa2ae4bf14acd) (k 7 16 0x408d64bb1b655c55d6547d028d3253a56b26daca5499a11e4ca0d614dd4364d3b1f55f52a9f4532ab9a6eaea8abace48d0fd50c772e68a153619faa29b97e55ca52a55158d670d39fac64b946163713068a55ea3870ee58e7e6c9464baa3232fc549f4dbab8ce588a660916b38f65fab373a78a761d4328c588fc55254815cc9914eb9364bf4ded735)) (k 7 20 0xa88eb4f9aa82ba932428675896e5199a6cd5cc12844dd4b494f45cb024d906b6a86ac965a7ab2b1b1655d049950c955d4b13053d6050a29a35a6ec1564772dc95a48a525542137a7ae5811f5496c99b3f))))) (br 156 (br 160 (k 7 25 0x1624d8ee5f9726899a3ab2aa28a62c69ea88b1afad6c98b151881a1852afe9fb04975657d17d25c6d52a8ab11d42a94ab9336ae16260d166f1f4ecb74cc5394661ada8dafe9d97f2e5735648f344a32da47ae668d3c27da655cfc5ccee3ea98a59ba671716f21) (br 166 (k 6 17 0x388bf4f2bca725d575cd5b5155f11a52cdc9b0db49588aad09a2a8a8abc9fa46a6a29475234ada9eb925dea3d4d1555b29dc9c53a925ca6ab195e58d363b9a2106a55d66ea89b31727b21) (br 144 (k 0 0 0x0) (br 154 (k 7 14 0x25562b8d3d55267573446094a56d4f25d72469a2f51365f9a2d92673b13b2fc753d477334d9a790668c6445c6c4b94627cbf50ca1cfd4eb984b9b2b8b4d4314eb18a7669b2a48d35cdf53ebd9565eeae5797ea19b63bac773a7860a94d91d5a31f2db734ed495ad6358a7eac9b2011296ae9f9dd726899a146aa936b1334c316db9ab269986b9344c11a651986a70c1365632bcd3b9d269f17) (k 7 25 0xdb24e9da2e9ba3244ac27eb4d1711f734dc83225192dd334ec36a855326c7f0cbb4e3ea9936d93044d9069d9824496eafcaa86956142e6ea8ba6e8514f4ee3e5ba6e3a9874511aba9369eaaaa2aba1171f4dd532dca715f8faaeb9a2e9b90aaa91ea9d3caf1b25796e9b5152a5fd6408355cd35fd37588aac6e553f545852fd5b2ad4528ccd2bcd18f91f4de3653cbf56ca34ed1f3464ea5))))) (br 79 (br 147 (k 6 15 0x23c2fa7ea9a9e5ca8a52afd4914569a9cb9a36adb0c41bd49525d5334c9198269a9c9d5891a668b5a2c39a364ea651727aa754d729d96b69d5346cd328d7e2fca75258771) (br 139 (k 6 22 0x182a4e0d635ad1954469a9e4b86fee757585655ae3e53d8cd35256f67d5530cb99a64bd3ea25ce2a2acd35567f3546cb98e69f9734d5615254f099bfb0eddcfd415763eabced53) (br 143 (k 7 27 0x55d4953d7d5ac0a6ae4cd3c871df126c9024b972a4ad2ac95761ed65f95e9fae629da33546d5d0fa8d969525615cd1b9aaba68cf4b3ced2107e94eadad68d9a6b11166cae4bf0b14aa3646972c13466aae853ac51b5055d20ca13467a28d4956d4f1dcb94d4d19da43710c12bd215256b16155d59614432accd1dcb9a0aea8cc8cb28eed358e7e116c2ac48d2a4b95d565334d148e7a0cf6765e777f) (k 7 15 0xd946d4158e7e8ab1b3505ca96caa6a926c94f9d95f210ee30962a2ae24a8fa4c97254943571dd1e016c12e440ac4a4b16ba92b631dc9b4d4cb9873f486fe4daa2a2aceb5a3607654ad67316cab26c8d216af4f53c8c97)))) (br 170 (br 58 (br 144 (k 4 7 0x14f50d0a93942a55c4d9) (br 147 (k 7 14 0x4eca153ca797e6194ebe9fa22d535cd574ed4945deab12929da6eb59a2a7a942a2b92e69fac4d17a9862c4b930cd12a5b2ac8a8afd579d8614ccc32aea95c4fd36537a493328d2b3536936a7ab69ea6a7e84ba2d3f7a9495655b5e5356d57254a766894f59c7f564a356ca9345b21a26d2a5874d) (br 154 (k 6 16 0x514fc9b54d49254d93459555d3358d3b5ccf52a49525cc356d974fd4eb9842a9c95a7a369d91b3d54d5ae6e68c5c8b9699fab6aca3719) (k 7 18 0xc3264d92c55f5c4955145bd3c7a92e619a23d47723c834cc8904654b0cd19bab2adae7174f42feca68936b9a866ca76be94fac82b2bf28d4a4acdd5745c9b5ce926696faccdcab162c6d3c89615715acd126d7355d7da0ab64ec8b2e57d5cd3f9ec6c2dd453d4cd4fe66ada9b19)))) (k 7 19 0x5257126cdb28d3b5f4ab2bd59254142a4ccd4e58986baae2acab651bd66e9d9a257ae717364bf27f193342c54e4d9324de669d96b5eca35f9b2365a223d7b5f5a756c7bb999a08b5454a8f5acd96192b270c32bd43529b29392b21)) (k 7 25 0x145504cd56d652542c6aea4aeb235857facaae4bb86d7b4acda86c38fab4b42b8aa291ad646afa2faa8a9d5d1967a17e771ecaf22ca327eb092a31916c3dad739aa431f0b3a3e15f7371d8529cd15848f95e4c9b35b526a2b6d5cad8ea58cfe6aae9499dafe618a199c5d15)))))) (br 139 (br 88 (br 107 (br 74 (k 6 16 0xd92952b1ac7f7aa563d85ea884d60a3c8911aa70f6b72ac9b1a446d2b4d91e4193e55a745596e4daa44d96e3f906af) (br 122 (k 7 17 0x16326d273f93693a6e44ac6832ad5d076b18c691a9485112428f6b787a9ba344da5691a6e4696e93a746b51c0b93653abc11a9f8eaaccdd634ac9ba6a662349b4ad33a0a924294d51d2b26d334fe4e4cca549d3f2bd4d9aa0418d4652a126095e4e851a0caf4ae3214d52a9ea32045d4ac631ecfe539369f) (br 82 (k 7 22 0xfe8cb6c7510c9f2dd5318c6f1ac1151958d064e91e3196ea326cb9224a72a4691b5275191a99a7223a1e9f9824e8b63389d418de20d3e9597253a142352b524311d4a918c9b2246b13485518de4f94f1f0fe3793e2d9065396eaf) (k 7 17 0x1395756d455518fa9a6ca8c5b0d98d96e8494ea913551a9ac126d4d4d47f43cfaac8b64d94e379069faa654abcb6a124195e53a14b90ab1cd334ad1f8aa3226a5a42a82065215b64fa326c9cc46a8c7b4781053e5b3644d2bc81215062dcaf27d72524832bd6d2a5369d)))) (br 149 (br 77 (k 6 14 0x4d4f51eaa365ccdd4d835cc9f58d0f1f4a5045bd58f5d66a40aba34e9aa0a72831a6a08da4c93e45a369c95752ae410669cd49d5794a7aa4695) (br 74 (k 7 18 0x1150fe8f27caf8aced474e469295535545655555d07274cd950d22f95eabaa652a4699c643273b418d68da6ea98834dd152752e99841a5d164fb4c8f8fe428f647aa41ac7f1bd5e4782f88aa7a2a8fa8e6323551106af27c7f5c93963c7b46d474dd513e9375295118d1955d3348deb35) (br 92 (k 6 15 0x7f3a93a2eabac6bd47d1b49f5548aa3696c9d3908f46c673f93aa091a8fa9485236ab8f50bc594ba9a6c8a54f95f350a14ed1f46d4a4e95ed3) (br 71 (k 7 20 0x3d6769ba66c8a4635912ada9497194c7284d9099639b24b93a529828d27c3d5375bd57acaba52b0ab0aaa5669a9ca67192142f9324b9b20fa99a0d57535ea4f8304c757465414e54d4dd1b52cd45ce6a409b2abb1eaca5a4e8a5276b72709aa9) (k 7 16 0x6307a49d0a3eaba4689abaafef52a5415453351c633d5068dab6aba4e56d379a91a8c952a504b4d6299068d8aab6545ea4f8a6aa293bd46727cc62683f95e619a68346eaa4b50a9c823aaa36a0d9719c6751d5b3d48d2bd069b8a6abaab5149d1946d4aa1))))) (br 135 (k 5 19 0x1162d92e6c95e2c8da469324292abd88a8ca44aaa5290aa325506b18c654cdd1b26d23) (br 155 (br 156 (k 5 15 0x2eacadceb231aa25ba66a99538c912955342a2b7912ac9fa57dcd1941a954121555) (br 140 (k 0 0 0x0) (br 65 (k 7 22 0x72bd7b6659148d6d5757945432982278da519424bd45815c47ed04db276a55253f1fa51d1d7f5ac04d155d4a8cb53f5ad4d4695b51d6b554a54fd4d9a92d5751511a31b4e1caff510f6bfa7691ad74753456551b1a67557ebd418d4ab8b123a9829faaa32b1a428da2bca530d234fc6d6556d4266abaad65ce5a89) (k 6 11 0x1532dca34cc5ba7e2398ef5524c31fa4aa663f9425ba3ca91472d424f52954e61a668d93a3fd1d73)))) (br 143 (br 156 (k 6 14 0x53e76a7b0a8c94ec8a970aa78be539124aa76851d4a7dd54951d6d16da56449b224a732349464fa2774928d6d58d4a29f734cd915ccd411b73b1882b69722e6b58f6aeaeb6363d36a7d6452a7741) (br 163 (k 6 17 0x53ca3172adb2a329fa50dcc6360d4f2bc7b28d6354465accb56129eadac2cad05491fa56e7e5c8b1dcea2c88b953e5a53a9229d46a0cd4525413a93aa9) (k 7 17 0x14f235948534cb956d51ac9533f655152a349504b3aa2c989aa9ebad44b95867616e92bc93aada124d682aedc40d72314e44b4c7b2a37356c979a89a98cd35ce7e34e765254615e96ac22aeae4bdcc9b30f611b5c3294a348d6b9ad447aa6b3f0299ab2269a76a8aba9fd250763))) (br 77 (k 7 19 0x15e8325414b355cd3fab899a2c971fd3f5255723cb75751b99a7ea0a740da8346e6651a6aa52a43aa54afaad6d2353c49d2d254d2305237a92d5095246d7116d555047b57a7c2f2af4a9463aa924194a50a6739) (br 167 (k 7 19 0xa31fa5c92a24f49464952e4a1919569f25cc317252a924ace496a36a09523046d255faaaaa6b5cb4a55254d292adc9cb1cd4b72aca9a38a3d8d6b2dd5336519295499c88c9125b285414e49511c1cd4a969b24ab4c7b2ad5b2a53ea7) (k 7 20 0x69c8ce55551c99254a9165810fa60aaa4aaa234a12b894a5095e8926a5295f19116a39634f96e4695e61946f50ab9ab22ac9b652a9255dfa52a7eb5aa6aebd51b585495368e4a8a398651bd495aa91b4b47ed553f5664e1ad6e25ca3534af30e32548474d5632a53f5b)))))))) (br 82 (br 97 (br 83 (k 6 18 0x4d69a9a9428aaa23a99a9f94f93a6e35d1c892bcd30bfa935138ac21b5fa9391a699128346460ce44190a669126991a9f) (k 7 20 0x2e6a4942a6ce5154fd231236099a42a2a9f8c645a7d1949c6b56c0ee34d36a284ac213e66a2a3aa3c6b13ca949dcc8e428a0a6ac1214754548941883698d14b88b30509334852254242519635234d4857aa3657cac1ad35b9a2aa694269a3623c9ab453f22c6b2e495946a92851934cea578849169fd44d34648929a8aada6990a9ca33931ac4ba6a8ca3d0737)) (br 91 (k 7 20 0x14c6336c5b1147312d334d44e88e55aa637b173348cee318918d254d952a4495e519ead7284a78b0a2d394d55d56d3327481a486b255ea5094169912a70114ee318d237a6eadccc6d2a5273d5ae9c92e50a3c43cd728cd2505ea9a9429b0998de349124eac2532bca33d5ae509368d) (br 87 (k 7 21 0x4ad374d49ace53f46d2515112a7238a544dd1ba8a84a990640a9ca693495a8e2c74d4953b55e82358aabe937ac8a320c5551c6b27d614fcfe8fa72b2aa29faae8d8ee53a6e2d956328c6c6d051525c571064b8ca8aa7e6a535354e632d10458d632a6e8f8de44a6a3f8b6535cdae218964991b4faa4d3) (br 68 (k 0 0 0x0) (br 96 (br 154 (k 7 18 0x3269dd8d3f277552558d33453a76a7d1d1b0cd99a3651b5d371a11092a3c91a52422a46539a6419a29f1f48d1554716c3ba9c6328d1b4dcf219d3746ac27a8ba4d9a2d0d945eeaec3acaa3a9e8f8217aa6e3ed044b5109f16c79506e6539569ba8e39) (br 178 (k 7 19 0x14ea3ccd2347d3728c932e41bdae8fa6e4cd0620d020fd3653a74b3a9ab09377318cf52a561a48ca9293358d474ee3e4a94235c9b58caba782b26c8b344952854e605632554f54ca1555471dd0f29d1b9bd440ff514fca14ec855ad1b43e6e4a94e4da3f7b23e4d163555254db4c2893e4e902aea12adaae99aab19) (br 160 (k 7 18 0x47d3622a744d12c51e8d9363d8d19e56bb9aea38daa36a71374f51eae9b89f4e52b53d478f92b53d3756d5d47e762ef7326d7d5746355d1f51deb5111f4db4d49246a7abaa9a66ad92656e8e16dae35e761274d29d4957547634775e66efd) (k 6 16 0x24e6989aaaa4c812aca326ca727e9f2baf551c99a6efd5249b94eab9364dd5dad93b9989fa3a7458c9f54d6957656bb92b49eb653ace92851dcd5d4e66ea3ac351)))) (br 105 (k 5 14 0x1161d89eaba9c6f2847d254aeae61fa7ebfa0c6724d3b47c456b29a8ae4da825049b8fa772b) (br 84 (k 6 11 0x95a3e6ba4cab1f43ea3c0655639aae4da3e9595c972743922c4f144ee368c642a3e8d0d726e468792e9f) (br 78 (k 7 18 0x770ec8b1b49729d571af6518d4f1049f2831f2e2f5035d1a7727c45498c6ab94758cd7a794f538a0cad371756b7a84323d5b29c830d2714ac8b8fd454908faae7749933538c6a7aa64b8774f9eafd13b95ae67ac9c10b57ad8eea79268fa568d91e9b) (k 7 18 0xbc9b59483284931dc282834d91e8facaa78fe428c68d8ce259fa690551a51f1f4ee36a2a9b9368d05655c69958d633a369f07748d1ea793e3795628363534f508445454a79547f6b8d62492e3c9ea41d944ba369f9aaa607e8312b338f28d90a378dad71065390b0f1ae9f4e51a106a691a49aa72b48d0f29cd719d1b9383b926318de8fa9ed73d47aa7d397e89fa0c6f53d534e48f11e9f4ad0f46d368b))))))))) (br 154 (br 96 (k 7 17 0xaf1ed4130d2b27c6b912cd2e2a495699a32f50e4850ab35d474dd9a8cd9509534be3baae1d85b418e28fa4a4ab2a9c93eb0838a6e2aa9ab888ab9a890a1bd4f4ed191dc28e6b914c34dc8326c4ab9b2a3555) (br 102 (k 7 21 0x1ecf526d194e54f27d2358e9e38ab6c3a6e8fa8e3e8fe91a566b92a136794e47f35c771f53e2832b1649b2823da6e91a9e6f27c4fa5d32b91a64da929d8e29195d1b114d947d471ecea1dd471ec9518d5b53d236b9234f84fa8e8ca658eab28c0996ba92b4d9519229364489992e9948e829cadc53cf53652d4649f48d4e51a56c30956ba5a61aae8fa7281) (br 104 (k 6 10 0x9721499bd47946404d8eaaaaca34acd72b247c9f28c8f46a56aa9aea93d47730ca7155594956d4ad32af) (br 84 (k 7 23 0x27caf2dcc3584b909316c974fd574ccee51a9a538b94f91e126b918e6e2d94d251727717d5b194a75847d47ca3224af6ba321c8f79725d3b1e50922561504c72bd1f4643d27d5735c8aa663ca12be8f64f98e3ea3ca395a355501b5725192e4596e4c94e7b1f5193a9ae5785c8e651b5c6266eab9463ccad614651a95) (br 92 (br 70 (br 156 (k 5 13 0x506a39d2154735caf4b44d0dac327c6d29d6b53d3f22adaa68e2aca5ad9) (k 7 19 0xab9fa4cbd5671b585534ada6d6b0447d266a296ad2a0a7e5583f1ad3653986479956ca2a8da7c107935acb746e6e5592e4f8b3d8d3b5958b5b47edc55b5063e4de9e99d1c969166985792e61bd499094089ea9bcb6a24289a1fcaf26c9f36a26b5a22b72a7b22aca562a20c9f53c6d48c854b5594dc9730c8f6ccac1547b3b8e28dab242a2d563f9a746d5e9b94e4fab60ae9e27e569191ed7)) (k 7 20 0x2564d96e3f9ea4fa54af25c4a8f6b887753c7f26eca61a12855044f932369b23b8fe9b95b5954f55c9b5c49527cc32dd4d5568249aa2288f231936a692ab58f64f9865baca8b0474faca5ba6ed97a8fa75)) (k 4 10 0x3aa3e519ae4793e8d4acb39269520c85)))))) (br 160 (br 70 (br 122 (k 6 18 0x2c6c087a9f24d3320c7f4defea6ae287db52b061a9f855f54d958934faae4de1e9f989a3d444991eb7344a33f4d7) (br 84 (k 6 11 0x8547c7d6256e578ee53ada2da855c84eaa34f24e4aaeb5c35cb91f64a48d4e9f24a688ea5cc3c57a772b) (k 7 22 0xc35196e691066b93e0946dabc551dc9d2ac9fa89a635c675bc95092f285246699aeb6ab2a3847c9f51c9b4edb50f34d574e52b302ab8c0b6c8b5cd3f2dc9f54d5e638daa3a6cd761d771bd5b55d7f4e4c72dc9354c9f51e5a51dad4fcd731c8b20c9b56cd38fd464a2694735c9f027ceebedcca753ea2639d41ae9d264491070a85575a526cd3b2ae4638ca05f51a1e69195891f5824293ad1))) (br 76 (k 7 23 0x7fb99659da9e1a8daaba5a22a3eb930c792248fa9c7d28caf34465087b34855357257906519a232a6c48d3359d2d1f4f5539469da6e4e9ae1ead727d251c469154c35349b1f55efd091a2c772049b4b525114c7668cab70af4e986a9) (k 6 16 0x9fa36a6bf50f4ad1f13a35d336b9f46723c6d27c657e90ac10a37ea1e8fa5642b35827aa6e998ca36a5a3594e47a9a9cadcc334c750754296e1a76514cb74cc754ea56a9))) (br 164 (k 0 0 0x0) (br 156 (k 0 0 0x0) (br 166 (br 96 (k 5 15 0x155779b93eabab6c5ac6a3a9e40a4ecaa772542533) (br 122 (k 5 13 0x2855325ca728cc31e44cabcab3449b4ccc715628ea8a7e7e91e4bcdc9b4cc939372b468f2b9) (br 126 (k 5 10 0x1ae4daa49d2bd5528f3754d5758d5549c9b4ce2ab9) (k 7 27 0x1091dcb707324cde4fae48313f545334dcd35ca326184caa48b14e47adc83ba98e4d8791a48f36c992bc9728d535ad7134cc3b9857b5c77a7cdd2731d6158ca3ac6b8ac2639a73308f0de50a8e4c9867f35c9f364972a2af55c795cac25182ca3c812bca355c79584c7265532b26e2a0218794647a9e6b9a73749cc70a9a8a4eabac72b4ec9b928ca51d3b4dd2b364d7275a28d)))) (k 7 21 0x1473649330ca320cd131d8d58d550a323d3735dea146caba8ca4abf4a11d4b59fa68d44cd4aca3972a89b2519aeb3c9cb39373d4a356d7331d6153cd24692eb72b66b96ea7aa69b1374aca92351f2bc83284d1276ea27c8330d554b6cac296f47d2b7ac644ee3e54a4e87805ced55364a99593715)))))))) (br 145 (br 88 (br 74 (br 153 (k 7 17 0x87365364795293976329a7492dd4729ccb2ac83b293f29ac67e916698cb49d37452bef5067a295652ae24ea7f1916e4d93a46889b1a8ebc97269cb4057636354f5c47d14e8a5c91252855e92a9abea2acad753d1f4fc8b7aa3335) (br 188 (k 7 21 0x3075118c8522f128faae60ac669ac2b594b455f51b3f48d4640b726c8f49e8a7ea654f29c8dc64ea32d1943c654693f2dd676b4a75b48b4653b43d45525ea428458a32d466fa52d6429f3f46eea42952698a726d0f2dc9719c8b34e8a4e89b58cd934c8557d012265a52a3365) (br 167 (k 7 20 0x51cbb59c8b58cd75b9b23f9757aaae69a3e34ca722ecab197654d249b50c53c652b17147956a998e4b94e4f936b19a6a398923e5626d174531e4e93e63ada309323fa8a46972a8976a3ac72d2c2b8ade5394525cb912f2b5b4d72050a4ae6e5c54a8c83149d3f4b52b5248b7a9194acbb14cb922db24ac53a8937352925d9aea38959b6b2a324fa5c3295639aed3f5bc9ba2dea4d8d726d3f22c9f2ed3b59) (k 6 12 0x20c7313647aa47f46c8531ccfa7e638b72261e47a028da328b21d6327d014d88aa384dcb53544a6e49c9b2dc8d22dea8ca9d2b)))) (br 122 (br 69 (k 6 20 0x4dc4f17c5d274cb2354918c6725c9b534cba9d41525b35ac8732c72518c63f9364194f9392e9f50cb71065ad4119d968494e8fac70f0675fd72a9a7e43996418394554d54d3d5066f2b) (br 79 (k 6 13 0x6b9064b9127f47ca123c47e12b392ea7c654713f1aca3659126094a4b972fd13a96983271b29b1b2a7) (br 64 (k 7 19 0x10fb1a56baa9e9ba2ab59864dd415b4b7235358493593883969faa351c5248330d1950d272dc9b19ca73f4ea4b51a974fc9ea4e31a5a55a3e8ca66a39fa9d8fd51c651cd4a5b8fe2eb044690923441194296ba1e3f99695a867e8be8521e95a328aa3e93a5a9e8b2a3eb68be95d052d4f5274187550a66a783ad045f28575464fa9d) (k 6 16 0x9751e922fb5d2b50ca1a6a8cade95a0ecea0a6a9ea9e509726c93aa1a8f1f4dcb1a6e3aa923f9425c8be6ca8f3349cb1a6c6c84d8ed2e9b94aa7)))) (br 82 (br 80 (k 6 15 0x53a0237936b1a1e84a56619a68c93e97046bf91eb190e4494e99a6e426568ca2ca19365b986bb1b6459866994f9591a85) (br 66 (k 6 15 0xa0a6e4ba2e9e0fadb4fdae3aa8a4fa3cc308bb09ae4fa0d430a7a2cdb524a66993ea743c459066194e69a2408f3735d1f54e6aa1ac24180ba09872b) (k 7 18 0x9f266d751493a0c4592ea28fa4f906a750cd314eab93fa793e4e9ae99a6c2ec9f28c87465065b8458d26193f4f46422e8a4ecad2747a660c12a52747a8e5b96ca327daf3b1464ea9254a3cb934eae999764d9161528f26c9f22c6d43895a667e91a8f116b94b9012ecb99b81994c6728c9f6b8692249f3f68e585191348d26c8934d4f1f))) (br 78 (k 7 21 0x58d370b92849b23cfa45d3c3eaa24b9fa96a32991069b23d169986237932a7883508b68c8ca26cd2a488a143490a140b2c8b27c09a3296a0c4d51e122ec9b22c9f5cadb6526687943a0adab0a125b65a2049f2a46515241c24692e6ca1af4f266ea850a606b0f4dd166b847976b1cdd8526d2d84a8e9583eb5c8f50c9b54c8b4ad37a797353d532a6b3d85851072d24e65aa669abe5ccf48b4666715) (br 70 (br 66 (k 7 19 0x1d44d25ca663a9d2b10ea14546520c7330c3a902329429998e30d0655a1e6b92e4127e51956968c6d717d2b1d48319d1e6192ea390e5091635d4f090ea33a8e8799661906208e6559ae3f92e3191e639322654350656b9) (br 154 (k 6 15 0xd730cb68fa538d728d4122c9a5cc7d0904d305ae3f682418fe4798232b22b096e02a1cb4a797241a6e61cac20541264c3566029b87d6b94e5ca56cb09b0ca32328c2d9) (br 138 (k 6 15 0x27b1f1948f20d0f4ac9b28e6b8fb2d0419b47d18c6121d4649d0f4052d5649b4591e51d8ea18d986b3aa69ba8e6ba663293647a32958c6cb27a22d1b35cd32a4fa958ca8ca5ab2972d9) (k 7 23 0x146309044493641aa28cc24a131cd9136448a720d1f4592ea0aaf013654731c8950d7f96a9ab89ae54a1e8c91f32c7d364a10b25c892209364794e509a68492f4d31c49cd747d0fb892e54a333d0a66ba56c2b22bf996a1a7b2dba9d46d)))) (br 66 (k 7 15 0x29d6b4f4db11c6d28d570ac6330ccb4f53f4dd5355d71456ca4caaf4f50cb9d84975948154d379a84f54eab92eb987fa793229ac8cbbc82269ea190e9b906b9d94cb1f683010ce12e6390f65455454fca91f54e25d5710d3f46cab5c92d65d1c46f16ab92eb9906439969f) (k 6 12 0x13253a9e8c9143526d430a79eaaea79368c9d4659564faae8c94e4da9f4d28f414b429d439682ddc545544b98f8aba83012ed969b93f35))))))) (br 82 (br 97 (k 7 22 0x173012848d305352153f2ed1915959d414868ebfa8a45a7e42545224f54552158c5b2987ebf976772fe8b4fd274666e8327c4d4f5215274cd3f5fd3725e9e8f27e23471525272a2a4a4293d0d3f46c752268e6999a1dd355854933489206023f4d34648d49d3ea72829aa7635834eb260abea7dbc28ede4bd44a13d515146dd9eab3d35219b8a94dc679f9415356120d433d68f2b) (br 93 (k 7 16 0x9b256508ce773d4934cc496a299a9e9ba7e7ab5c84d1c24c4ea2b25584fd3d5192248a4d84515cf536d3284d948087711d651fca35aea2bf91224c9928c89548972268608a775b9fa24cf51dc471f52b23f43424a32dcfd4dd04373b8b67a87e508feb0afe44a32549192855184946b59369f) (br 91 (k 7 20 0x1323a99a43912a722a9a85e3aa82a38ceac84fd43b2ab2a6ae64d9a5092a515a4a4e26a5967e8aaaea88fe60a4a9a8842f47d3d7350ca39d86725d43012c2668b2d24a325ccd4d93244965509ea9dc3c3683066ab08fe3c93a5324a99a9e4e8da6f5cc08a6480a6cee5399a49547204a093233a4a369ac282929dd524eaae76519ead7) (br 96 (br 128 (k 7 15 0x26e8b5ed6329c29f37a8a76b690aa194e21d635e4d74dc94a94255726d5f28c9f50e9e49a8e50ca153a561066d6f53b928551b6134d49c9289ba9c8d68ecab8ade4fb23254ac29ecf4f4ec7da890a29d7308b4eecb516447d54db14967e2cb4f5cc8720d5f24d914dd2b5261253e4f35) (br 154 (k 6 13 0x1ace9fa369f5cd3750c0fa6ea4ac251a365c92a53b5ceecbb229da6ea7ae6688fa14ea7e2422b08d16452595d4439) (br 178 (k 7 19 0x553f53351c848a8d5e829da1268af6b9cfc674ecfd5e68a26cd319c83a4abe425413d4d129e8e99c7d1904dd5d472542d90a45a4a3993aa3a32a74fd3c3b9ea2668d1fd1e9f8549026692aafccc854d96d6893e518a9274955446926e4a5449d1a54e4cd515858946c9d8cb5c516aea6a922554eb99ea5354f29d535ed415a51ba3d0c689ea8ca7e539733454329d194191737) (k 7 17 0x14ea2a7cd726d371344966649a8e9ba754343d2b0d2b3ada93ad654e86bcb1253a661bca71de6e04da59da8eb0d44a9a8e49a6687ac24ac87946a78ca47ac2d72da45a7d527a94e99acea9ac6b7a563b91e8da9e4f91d3626d0946d2b1ad334dda60634ea76a6a570fa184ea9d4326dfa28e878de9350da516b4dd4351d7b4ac8f1f4eea341)))) (br 79 (k 5 14 0x4acee33ad68d91e4e9067d2848f91f093d48b49c34a8a6ba9c29d169b) (br 107 (k 6 17 0x15c6f46a92b98e23e8da8f2551f1fc9d20c990558fa3ca34991a4ee8f93a41a5c2753547c9959c7f3ba4c3bab2bd8f2b1a429f90a9aa8aa0caca7) (br 149 (k 5 13 0x2f23f91a33a8e418ee6f1573b9267aa6c8547d351070914534c8350eff41) (k 7 19 0x13547c29dcd5725c8fa6d850851a563235213b9425045350d3620c9b3188d4852a938a14ec50676419428f24c28493b2a9c50d3f4248f3b94f1f2772710a4b8fe4aa4e9b458234ab22c4236a3c9724d4347c9526d2754c064a90a12a6a92a8a3eb9a9e3aa76938c61d5263f83bd047118d0954d272352e4a91f53c9754d1ca89368aa4e292b9d353b3d410a7655a02a8d0686505523d63e6d92b0f)))))))) (br 154 (br 70 (br 149 (k 6 19 0x6b9ea968fe6354cf53648b26d71a7a869ea9ab4b5a2164aa0ae4544d99b91241b3a7aa5ac3344a3146b8b3a42a12c1) (br 128 (br 96 (k 6 14 0x2c2caae2a6d3c8524ccb171215a1b2afacaadb251969ba86c311f674ec351954d1c47dc4986419569b94709) (k 7 19 0x24c24d3b5353784a4e45996a8adcab2551f21424dae9f956a19066d92a2e2a89073710b3f5b4a8c7d5950ca8d0458e7e61b2a8ae14eec4aa49f265592ad435cc9722c379324594eacc7c5667ea18a95ceae8aa4e85534c3a7971504a75967a12e8fab24cd8cb732c8327d4d49c93255434d94f47d8514f2996c7f254d750e5ab90b71375920c631e4aa9682990a9eb2aa725ca930c9b50d2d5c92ad9)) (br 107 (k 7 17 0x1253b92a9bb2b5727ecb4ecd954adc26a368f93e9b8de5392553c5469ec4afacaadb415944d24cee36abe9f90b09564a7548771149f4fd516c92a4cae4d1054ae56d4b561226ca47cc2a687d9eaa2c1) (k 7 23 0x4dd1619d8eb923cd1172c128c6192e8d9464d99622ca925c8f46ccb31d724a8cb47d615453d60a3e3ba7a6c98665a9a7a8c393a1247ae48128c8921442b4484986b690a939969eb051b456e29f50cb7)))) (br 74 (k 7 21 0x54d256ba86a7a6e8faecaba9e92912d71e48f50d3747c975d824d32d74949750c8b5b94ecd40431d595248bb18995c55950e0253ea654d4f9ba4e5b8996b92eb909b4c82b8ee3e9568da65ae8f94e54cb9809128caa46ca4a43ae67ab2aa2aaf2b30426c65225191dd766594e292b4a7f651dcbb20d196092595a02811724b9026ca4a49a36429966394e495829f) (br 84 (k 4 7 0x282429576310501584b9) (br 96 (k 5 14 0x1763ba7ab89134111441a9cc32ac12a7d651568523e9ecacb7) (k 7 21 0xcd9ba9d1f19c2b26d4e329868c8e27aa363f92e3ba7d4328d2b35c7e8f2b1986b2a9e9ba4ab68448eb4154cf530c92a7d3766aeccb137334c327d615d8ee53b6411263a8765664a74b48b669967e8eeb740426d06268e2a9ae2a194f14d3d5c4b74dc20ec61076346d9a37a64c350cea5c47532cfa1328acdd1f25d0a19aba90aa9ae34f4252530e5627dae26e850bc6d54c9f26e02b9))))) (br 160 (br 70 (br 122 (k 5 11 0x9d0a725e8f4347d5751c6b25e1e50e5606ea3a749b4f91f69ae4d7) (br 96 (k 7 18 0x2b959463e8aaa3a5ab198e5495630cd751d2ba78892fea3c7d0f31d630c26390e9bb695131d735b816a7da6147474acb72a68651dfb25424a3af2699a2d483d2acb930c8b20c6926cd3b2a564f8c285) (br 104 (k 5 10 0xb690ac728ccb1f52b1656191e558fa95aa50f35c9d) (k 7 19 0x16c7722d0950cc329c7d2149f8ea458a68096e879ae3eb2c65cad1f11ec7029a4c774fd1f32cc3549164fac64da5a6396769a8625b475ac9b4f480a8ebcd3d5943cd32de99a8f570b5a6e45d3c96d1cc7b6936ab9575656d4b56769937a1d950a2cf3f4dd1f4ed576049f58cd75952d5cd698093a5baaea18d7a893e5453f2a4a734c8b50e3e6391ba3d3d0f08b20d1f80ace6393e4ea8687a6c96cae4ab9)))) (br 76 (k 7 15 0x449ae95b347732ca71f42ed723bd0c85042b1d0f3d48718ea735d9a3ea6c7a92d2746d544c722d9a80adc409ea559164fa9e29936fd1942c68d8f27a946852749f7e92b32d36d1047d94a72153aa29864da56a9) (k 7 17 0xb734c7d1148511f4da8e0fcf5115457e8b71f9faa196e958e29b154452ad9a6993e35c5da1e4f9ae8fd94cb1f54d5e52b16351cfdb2a3e69b12a1aae96a56f54e89e93a8d9ae87a4aa1a8ea2a9d374ad0ac109b2149f5b5ea92aca0971543d2ad1f5d9832535c9f5ec7d16360bd4854eb441064a4f90a9b9166594e3e9120ab3ec94857e8ca61a8aa9))) (br 164 (k 0 0 0x0) (br 166 (br 70 (br 96 (k 6 16 0x10381424c720ca926e6595661cfd3b31d471af37b6b4a5483726c932757919d3369a5643d2b51e861dc8327cd72ad6351cc7a8c9575) (br 104 (k 4 7 0x20ca31e4ab4aca935c9d) (br 84 (k 7 20 0x1af3d4652b0a7a9d7332e029988cc5551264cb105334fc656b81d878d730e57a309f49cab2de2a95d857355c3d16499565819b956b1a661ddaeb0a324fa7e878cb0909f32cd730d2bd194e3b84ca76b99867719335f12519334f19613251268c956c7) (k 7 18 0xce6b87ab70eec31f41fc8b65936a11475ba752b11e6ba4a9592657d714948f54497053a7a7ec2a4ab99970113d4593eb9a4a6dc3c29b5cda358f27a93e6c92645af66192ea1caf463b8b1a023ccfcd31b25093b4f49d7121f432af2b25d334d88b29c4155c971e49bd1cf520c9b27d0f13f3bb5e120a7a39163c91e7725c9b27ea7a8ebc93e499364baae3ccad8eb9)))) (k 6 21 0x7726cbb24cb19b29394eb735c9728cab2eca73455927cc33f5633a8f28cac2848caf54942ee1249ac6a384295ab23e93e43cbb27cfd49d4329c830ff2b5c9562eda22ddb29d)) (br 162 (k 6 14 0x9f5c57f54d1550cc3173431fd2d51d095e4a73f4ea5ba32f565426d762cb795c9425ba32538465765590a45ac687d4d1f31d52950bb51cd79baa6a1a56cd) (k 7 17 0x1dd2b30d0931c955e4bb194b5986a3a12a794e5591ea93f49b2846594eb19368fa565d92a4e87f32f2e7e92b4735c8fd8cbb27ec353e8ea994e4a8ea5b976f527ea8aa65dcac5da6d723d4534ad6347c9b668c70e49b2ad514ac9d2ecd749da32d4dc4aea68f98e469fa4f98614e9f30d9a4dd43635a319)))))))) (br 154 (br 147 (br 104 (k 3 3 0x27ca547d2652aaac1) (br 96 (k 4 10 0x52a4d2d28d4f184854f48910a99ac4b7) (k 7 20 0xbf116a3aae5b8a7ce5374951a0f2b891af54d88d4a8fa6b8834f87aa2d1b4cae49728c1aef551d468d8fa41ae24f9a68fa8e6b8deaae1d594e55f25a9716cbf1aea3d4d1b2e33708ad3b5a5625cd951d530fad32fcfd26e9e2de7e92b5551c7d4acd799ac41ac8d7a97e3ea3695a9e6b93ea395747c7d35ca354c9b51d4d12ef54ad3b1eaa6a766ba8f3358932a5))) (br 91 (k 0 0 0x0) (br 141 (k 7 15 0x6cafca728c1b8e22d9a296a7699a56a716c73525334ad25254b913e51b04bf21eaed72c2aba92958535ad254cd3b2d932a3ada28e95abeb92925ca6695a94951d499388a543c7cb1946b991ec1525591d4b15dc7329cb92fdae499a65065737) (br 126 (k 0 0 0x0) (br 143 (br 88 (k 6 12 0x80d14bb544b9ce4239a73336499a2c6b529ae579765b4ad4726c4d94a95a869dad65389b99916f514ea09a737) (k 7 22 0x1374ac854ccbf12b2ec9f29d477a91526d4ea790a5798e33a83395c49f29f4735d2b25a7d0a2a8c94a89ae95ccd374687a9cc8324d334cae445a02b5acac3a6e6ba8e5d9324d8e24fa940d63b94e42a955e5d91ad109bae6a2caada2aa4a5b5954648b9c9a2998d61a2928fb5122c39125a8a8b014dd4ac1)) (k 7 21 0xaf494971d452ac4bb2fc14aae6ca7634d5f35d5e6894a4f976518bbaa6529a6aaac4bb4b97f4f08d578fe639763d933092a3255054325533b992e6c8d75892d254b1518bb3647b2c4c7255064ed7f472debba8ea98bf235a22964a1c68337)))))) (br 160 (k 7 19 0x2a2a36b8e6ab9a74f57c546f680abe69cdd3950cbf0f5a8ace63a7acaa02202654848354573afa42a8a9e99912a52cad150ca1bd4c74951aa2829a949d4dd0169c7c3b95e58a8690921a790e63abea89ae5554d515259bcac689625caaa5de5602b52d466eaba8a5fc3cb7) (br 166 (k 6 17 0x11b3751d63584c73d55d2fcd35dd434645f98e09c9f24d3935ed6609772fe4a35cbf68c9c5f8ee8cacaa284cc656327ed6908a3aec3d0953d33) (br 88 (k 7 21 0xc753d375556b43cd72651b06b6b916a3a8614aa1ce4d74063e4dc6b8783eaba52a8cc72bc6b95a3420d0f958e6b2a367f22d6728c9f214a55dd372fc9d8faaeaaa5aa7ad68db4cb9ac6abbf4b71a63faa62396e5fa86359ae95c9c938a58f96eb183ac6c5f2251947cab6b97733) (k 6 17 0x29a86419ea8d34c4fa928c9a635d19524d34063ec12ec993444dda2abc3cb713968a4e5d96e5f97327584c73d493adc8527d651fcfd25a8d53c5fc653284d647d)))))))))

set_option maxHeartbeats 0 in
private theorem part2 : ClosedState 117 238 (0x4000300080000000000000000000000000, 0x2438000400000000000000000000000) :=
  (br 130 p2_0 (br 136 p2_1 p2_2))

set_option maxHeartbeats 0 in
private theorem p3_0 : ClosedState 117 238 (0x40300180000000000000000000000000, 0x4002438000400000000000000000000000) :=
  (br 100 (br 70 (k 0 0 0x0) (br 93 (k 7 21 0x42d495054f4dc31e2b95690c8c4f63ea8cbd498aaeaaaab245537565230cf2185a82ad8555ccab23d4342d23494ff26d154bd1f8ea752d0fb0bf5b4ecaf50d131f50499133375d4ff4be3aa7aa23aa7a47d375b616a493a7d) (br 85 (br 98 (k 6 12 0x45d2d46d2f5651f6544d9f6a4ab641a04390c47910626a9a8b8c27d4943b20d3a4991e389165192e26cfb5b4f523ca38ba8a89) (k 7 17 0xa48ce4b8f2a389a389129ca44449ae8b20c92b1c4b44d4ec7324eb641a7a56d1245bed2311dadc7d0b1c42fd453d7a847eb63bcd54d5d4833a88f2663b5b24cf548c711d55120d3da289d926a9a8696cd483276f53fe92b69f4a325e908b69683da6cd720cbf4bc9dc764aa4a1620c9b2fd0b10b41a3e5fa441de3ea19551d8aab22b277244932b2833a8fa9d)) (br 58 (k 0 0 0x0) (br 145 (k 0 0 0x0) (br 153 (k 0 0 0x0) (br 81 (k 6 19 0x1438daa29caa73709a4e9128fa73274752d1ae8f9363fb4ab89024f8c6358de4193b1757c9bc2d454288fc2d431ac9b6290e65abc97) (br 54 (k 0 0 0x0) (br 87 (br 98 (k 6 15 0x49c85734fd63454697da4a1766f1704719c9b4e4979793a31acb1f53d431258face8ba769fa6e41bfc2da6e8a8d644a828baa68da430b) (k 7 18 0x26d26a7c6c7750cdb125a1aa69ba7e90bfc8309320d224b55727d1f46d4f23f7926c551a513172728ba3690a76af9124cc2c658287554bd2d4963a9ea249b47ca68ba1610a3da6d371947f318a19fe8bae64fa4a96c74814553d26f0b4188549a749baa64da4d4f174db32cff8da9a7a850c934ec5f29922891f6998e80e512b68e29c9363f93ea4a4d4f8b899858854f455194ff319064b53a7d)) (k 2 2 0x11d47d0b)))))))))) (br 142 (br 70 (br 97 (k 6 17 0x232459f6ad92e93b2c4521cab20d2d27c8f24ea304d49d96b08aa30926caa5ac2acabca32a718d6455327cee498194b622aa59651aba8c97145ca351d2fb2a7325146f5) (k 7 19 0x12a46418d21063992e4d1543ca249b3d45d1a52a309260f69523d5b3d49320d4e1ec7f0fc9727c8f24ca754b1c498e298a6ea19963b9064593e54b3a4c4ab42d1f565654d4351c48321c8f27cea4e88bb4230946aed9447c7ca954cd726c9f28ecaaedc471224aecc5471961cc8727cd723d524d95632d354fd3badae34192832c4d309523c8e2b8a8c7521c9b27c894ab0491)) (br 78 (br 76 (k 7 16 0x1474bd254ed0b23c9f13e3e8e31f3fcd71315c5413ed2f4952149dea1748951d3f27d655f65a7f89fd6497464ff51d3127c7d2263ebf24d171ae196363f8fad758c592ed5b3ed1f3fca635d4653926af) (br 81 (k 0 0 0x0) (br 58 (k 7 16 0x1f68faca2d9961bd4e4f91e418823e84c477abbed4b4fc3ec7d1b29d56c10f55594e4fa169fa4e8d9476349f26d273fd653ed960ab7a922bad65194c47d8fafd21126a3acebeae2196a647acf57484954554b4bc9b5c6460de41bd45b4ee165550b4cc975bd217f9754947151d314563ebb) (br 146 (k 4 10 0x1eabf2acaf465654bd2747d17035b28b371) (k 7 18 0xaa9f68d8e4ab6249351d1b4cd157da164ad1d8f55cdb28ebb59cc12fe6e2ee4628fa1a191693d851f0cb26d2232882d2982aa97ec69162c857bd4891348b2a465634b0adeb9b12afaaeb39ff554fc2a98254db472a6cc42cc645d8b2a7e8f90eaf2ed3132ada6095624ccb22cc120c8f4a838d9d5545c9f4fcaf12665964617ad643ed1b2674332cff49c79aaa9b71))))) (br 74 (br 96 (k 5 20 0x23ea2a7e659ad0b1cd3751d1b4c5527518430a8a35ae2a71e49b20caf224a3) (br 87 (k 7 15 0xc4d490648b2290a2e9ca8eb888baa49120e4a5d122929a47da5e51a3eb0a7285814c932ed850b2672654a8a896592641b266b93e97a8e8ba3ec89372c71f20d2154d0b45ec2a2ae31500bbd9124fa2b79) (br 141 (k 0 0 0x0) (br 101 (k 5 15 0x23e54a4a7f8ae9b90f6356ca325c8326d331552d) (br 93 (k 7 17 0x17b48d4b54a724d9471f3fd55494ab20c52cab8fd0c5deaea5aaaa1bec979fe17d454d5474e47b50e3e39898a72a58e64bc7c359f72f54d0b4f8348d64ba72a18c71f518a36b99cb18478f71f4bd191c53936d5942cff35d7955a6e5514397abe52d3925d43515798fa766ba6f2d) (k 6 11 0xbcac692a7f23233173fc0ea864b8e71f106930993cc7d274dc6f4980f4f24bc7c9b5be468a88fa65271d686a721e3e9b8f63f94e4b93614d2647a2aa9)))))) (br 62 (k 7 17 0x6645ace55ae3151849f4642f936659864f8e29b9d48928c5064e8fae2998e69793e91a8f45bcd751f6757f61599645815e5455b5129d97f5b49b5c4715362a26c8f9266baec7f4fcbf25d1b245373aa642ad45348eab6b044584ac68117b98ad854d5b55b13472066e2c0822ae2a6c54651c5328c89b9dd7156c9b15b27c9bbaa8a8aae2cb33abca3298c7ceaa9) (k 6 12 0x7913e8b26c6d4fee29c94e39a4e47d3e9ba44cb22451ec64d996419ae9baecc727d2357d2742d374fd43a0b22c6acac1))))) (br 70 (k 7 25 0x1895648b48c9b4e59b16565049933355054d5589f54a7317464a3891d5d275446945c4fc5d474f5511a5434ceaf2524b394854d4c48bcb519232933d54e1a4912a4f524d39215f647b0c4f94748aa23fe32419eacb274d72b22aa2e3e84990e45b5c6750c9b2ad230729f20ccb3fe6a4de9a47e161d632c1) (br 154 (br 58 (br 93 (k 5 15 0x7b048a629da86955263e9bc2ccb33a6e999aea3a3e97b2265895a88ab150ce7ac855556d25) (br 96 (k 5 20 0x10b2aab3a66a7a169193e2c74915502acae24ac5d4ea1996f546cbf1567d10545) (k 7 23 0x9f8da2e4ba2a90a629120c53514f50051ac8761a3e478863d8e64da445320c6322d0abf2247d1fc8bb1c229863b9eaab049ab24b94e91c5cff5555363a5429cbf49636236bfb1862288f245a8a17e6593f7145d373e98e4a9712542d5049fa3e7d5954532e8e524935953b4951731d21254cbaa8a9ab6a1cbd65495aea9))) (br 76 (k 7 17 0x17148a42a0a6263ad2595064d27c5fa2545246a19f69ba631535c271cd4f6ba4e6198e98a468593e4190b5d92254842d7639aa24298e41cdcc327d718a9f47d93e459ae419529982bcbea38d63993f1f23cd73ed2520cf54b57695) (k 7 20 0x23e0c685a86a3d255f4de2aad94928cf59eabc8594691a5abb176cb18739106a3a4e459ae65a36c12165da8eafaa67d8f6639066b91f85a2e3ca8a7a946539236351cd74e51b30996237314e4f55152d4484c5495d9dca74dc7946ca3149488aaaead24be62a2abc938aa55651318a9ea85a7230996272b1a9cfb0de4b986499f665a72af26c5b4891685))) (br 76 (k 7 23 0x12a4da7eaf30cbf2ec49e1696aaa25ebf1353330cff48e3731514274eaa2aca5f987190973d50aa891e459464bd374952d5654f5cc556b9871727c9b3ecff579371d5593ed2f2a58e5f8fa3d6165da8b414547d92696a866b851c5d413fd0b4c55e5397e2a345275275c4d74bd0b45c3c9867dac655a8657c54bf4b4fa49cb4c546d504af45d2d4fdeb4d) (k 6 21 0x2ae4a4d8fa9d3152f085a393e1064f84255936f516d829d04a6d31c651ae85104c31a49ba9ec592a6609cab9cc5c9ca6f0b2ed45))))))

set_option maxHeartbeats 0 in
private theorem p3_1 : ClosedState 117 238 (0x300180000000000000000000000000, 0x4042438000400000000000000000000000) :=
  (br 122 (br 132 (br 154 (k 7 22 0x15ed0ae2a3b127d2aca71d56d5753d4956534292a7285abc55214c26591255b120ee7d51d554dc4d4acea53aca9ea44fb54448a5aaea7ac515b51c3d20d33628aa915391e4da5e7da5a4fa7a9ca4a959ae8d31a85848e349f4e551a6aaa928bad292bae9f642aca46a94bf) (k 7 23 0x125958a25090253aca61a92aa92f4ad512fd3a91a2a468fa2469bab69cc2c9b51d512369a5964aa54c56d5152d2ec87a4a43d254b55e468c552a6661a9a18b755559d4dd49204c35b4b6aaa999872d5344ea962e2daa2a5a9594ac5494cb918d725d455d9492629ca9d2f295551318ba5eaf246bb534c385b553d)) (br 135 (br 142 (br 70 (k 0 0 0x0) (br 147 (k 5 14 0x28ca548d3d51c4ec84975c4c14e52552a829e916bf5e4cb22ac9) (br 133 (k 7 17 0x2628f8e3435dd5356d174ec8bb04bb8e23eafc9faae55aee8baa653857a0c6b26d1f29f1e6f1766ae1d171fd915ec9f29c7328c834e88328651afca72bd322849babca329cab27d2a9cd6428d7322e6e4fa2e9d982539564d8e650cbf244c19ca94a1ace9ea769888b5f8a39ba2ec917fabace2fa8298a7ab693f52c954e53154ca35390723) (br 77 (k 7 17 0x1d4088e5714e8ab4aac61e5322bd220ff4354d63266b28ba725d29ca30c6366a6539468b9bc27fa3645255b53d32c9706e9d28d762755653c8ca18e265829a25155652a4597e51b242753f27d395f982a5) (br 83 (k 0 0 0x0) (br 161 (br 56 (k 6 16 0x1bc8725c4ba94d91d56f2fd476353d48caf32c8b28cc12fca51d47b52d3a20e7b413251f2b68f95691a7b59036a953d1d71aa09b339) (k 7 20 0x256f24ea6e418a6af8f6af0452754a65afc971cc50aec5789e3790e5d982af8d64ba8c3992eab097baab295244751755643a6e508239bc955654748ca3c7d3a3394ab19160526f0674dd1f57d674e9a15c52aac974418faafada9292a1285d48a822493aa5122c9578832bca52aca36084ba94792847b2ac8b28c4bb257e26e64982af9bc9d2fc8b59c6928d9663)) (k 0 0 0x0))))))) (br 139 (k 6 15 0x28e6a90a468ea0d2c6a9d37989f695a2ac5565250732127d2b4c4815650b26c994ea2a64abc98b0473) (br 133 (k 5 12 0x3255549c7d29c57a3e51a46772fc9b354872ecc1b395d264af20d494fd4e25f5d9ba4e4fd1b31) (br 145 (k 6 23 0x262a71c539b3a8641b22b6a7ea4ae26494a8ab14d74ad252655932c51559389929f9424daec4f5255b4654e49b29682ac8bac1) (br 96 (k 4 7 0x249f49c6d295514e553) (k 7 26 0x132af2fd3a368d23ad0d5f3153949d512865f54b26662a090a358e2c0aaa3ea8a5f4712867a90af2a3d0c92aeea5a8aa08f23ea7b514e495a4255b155e93b548d18a1434eabf5d27e824d95db2a4e3546d2a235a8f4b27c8b25c855dc9b49e4a5449b4844d57e2a3e91a9ca9413aaf52d8961547a1aa246d6426d4a3dac2ac996a497e4c922314539e92a4b83b4dcbf3e8da93a724f91ac9)))))) (br 133 (br 142 (br 147 (k 4 10 0x9b9d46b1749b56ca547c4dd4a5194ebf234c9) (br 139 (k 5 11 0xa529d82a995e64cdc3391e8fcfc4794f37609b248956aa93664ccd15) (br 143 (k 6 15 0x8d9156ca32fd3b1ed43286ad983371ac9b2bc39946578ee6d97ea70b9abc753055b2eeae2be6e5f94f3906b2eca532646a197e57cfc8d) (br 85 (k 0 0 0x0) (k 7 18 0x30cc9296febf55c952ecaf0b8a62a9ab277305975ff0e55e46afa96b389d2857f4318769c95294534d5572354eb3a875b13a8aa9631a72aa9b241cfd73264c6438e64cd1e4ed0614d329d1fd7623c1190e5fa848b608772fc8b3558646a6a6484d582458ee29a2aabb0d531b661afc913254a0dc794e48b234c3305460eac10ac8d30d4e2af932257b4fcc961c7f2645b20cc35cca356c6194a3ca9d5f37))))) (br 138 (k 7 17 0x1b4a32649d36e6eb9afaa1abb5548c4bd3750d4a988fa4d8b1afa978ba55ca493a6ea54c57e45d2f4c49b2655e910a530d231e551a6a62751275f95e9f03fcdc95575314c936bb4f453d371b4a3aea4e27cbb2bd37545579ea2ec9) (br 148 (br 93 (k 5 11 0x5f4c9f46d26d1f3257d5449ba8423ada9ba54a89368fa7e2ad3250afa9d) (br 100 (k 5 15 0x23eaf22cbf138bea9b2645a6e5193e10aa35f9573d1549914a6d2548d) (br 79 (k 4 12 0x2a6b9c9d2f4fd632bcab29c73132c348c8d) (k 7 18 0x618a9c992953b4bc9faaf430eebf5cc4694aa9a8697a868fef4894c499295535795629d7ea6850c99b1a0d3754d5f23cb8c8d3b1ce7e26a5faa6a7264a193a66910a51a47b1454ea6a6a2e9561a4a524e835faa218d4d4f55154d5e11d875517e518c353936aa85394657d3d515d4a9cdc9ba68a9abcbf4fca148c449463fb0cab9e94f4ec2c94ec350c7f26d2f2ad1f4692b39)))) (k 7 20 0x28d3d26d835cc872fcc12bd37234a727d3923e9ca6e6093e97c8d554fc6aaa24c9929bb1aa6a67172aa919924a9832713f4f4a753543a7a5eb9a6e9c8774fc87214810a3a89329fa875d4dca713f3d2363e5345355f5129b3f30cc14ce2eaa8a6ce55555ca528cc915551a6652a72bf69551154b894e9b92ad28aac193cd46d)))) (br 138 (br 142 (k 6 16 0x57cdc6b2fca34bcbb30e6e9d81d958af979566b9462c2bb30e465fd0d1f29d172bd4348d534aaaaa694a5f8e24191f53a2eb69969b09f6da6ea18b3ae24faa65094f555354a519166498e91a5727) (br 100 (k 7 17 0x14a8fa672f13b4bd51558e32b2ac751a53b45d232fd2726d4a09234a5e9d8e6918fb48d4b1ad4749d172e936a562d34852a245d27214af31652a6cb41567531522a8cf4116c4a8e4ba5e8fb1495ada5fa3f5123e7da66a4d754a3d92a5d98e6d) (br 158 (k 0 0 0x0) (br 148 (k 7 20 0x4aca34ec9d2fd334bd2d0695d91665946529ae57852d3553276562bd4b9798e5fd0d17256c354d3b50cab5554f2754929cbf5292ab68aa96d442655e538da919765f94a9b14d6757d30d4a57936428a4d8d476a5515557d55c48d3c9b4cd318b8a9a449d516469782746722d06a52bd4f1174915f3795b14aaa9e9892e97a864d811522a891697d4ca79ae97a629f4dd7e6598f27) (k 6 16 0x36d1730d231235d956539868b95eb687f3392e18a7699a46398bb2f58c871dd275546729d1619d3348d4351d894dc9bcbd22c527cb0a76bf09fa89328b94eaf52d352d))))) (k 7 20 0x36b147d25d1d26c9d324950d996a9250aa226d3530c51d2a4b8feaad4475505216388d2958a103474ed654bd23484a54e992ab2565a388a690ad230e7eb1ad63daae2a8c394a3eb287b535655549d5b53f4b5216287d2651d23a4ca549d4d942a8abc5363a52a6e3aaa2c1))))) (br 106 (br 133 (br 93 (k 7 20 0x5493a3f9029c913434bd7307ac314d23157525214a56348ceece9314e577485294d47f4ed2f2e63e8be4ecdd5e12f20ad2378ea449dc911fc7d4d556174571cc6da1ae67fa1c7b1d4692047f4aa0c9928c2ac7330cee8f1062ae6f17c832552f3b90e449322da6c671314aa6e2c691a529da633f52d5717d3928c919469acde3a90afea494328d49475354de7b1f) (br 97 (k 7 23 0x1a952911b45d0624cace3a90f1d225234e48e90e3aa848d11b8e91a42a9453050a3a9b9fe489de86ab90a18d1d454494752950a9a389024889a770fc8509d5e174c51f44d43ab68ba0c6b19ca322e4c94a3690a2f9464691d28d65285512648d1d66e8f15720542988ce08da865284a44a94c51946aaaa49294851520c8d369294655e268aba6a4c90e5794a912a4891cc6d23d3128e3aa7) (br 87 (br 65 (k 7 21 0x4fe72459468ba9d2f4ed5d27551194795dd3b4550e94a6aa4ae6c7916b2a727f84eacb3f2ca8a8d61d8ef0f61d4e27f1d545654a549456af432721faaebdad68ba6a458fe4a94a239554548ed754923b394d68611d4322d4737) (k 7 18 0x1ec50d422898c5b5cd2f46d572ae6b274c69f8cea58b6239569bab62fa2e4750f1ac4750c8751ae71f0a798cee5181f45d4fd394bc69a4a3e9129b1d545738ba6c1344f484571650a2051f4e8a2439164aa3aa7)) (k 7 17 0x13f4251b595231757d4c4ab134751f53d1e45c6868b91ea7a72083488923aa9c9aaa48faba6e7707b1b51b5cc8b21c81134754c5652ca5190245a3494a1241a9ea48f69d53a144591e9ba4f3b073538da3e9234a53787a728494b1f)))) (br 135 (br 93 (br 145 (k 6 15 0x84a74895b4694f44ea3e95a7690932658d74328e7eb6a764f86e37aa6239224c8d64a94636a56a9) (k 7 20 0x15113db0a8a4c996a5a569dd0d57040b5d2b57a775327c11c6525d06a583d3ba3e3eabc7512155a76658fe9522431e634fd594deae18d96238638fae69da7463c7f21c6f38906a9a769928e8621c772e6ae8d6a3a42b39960ca4aa3e632655e9fd0c9f0d69d93f5328d524fd5328c9eadf59255394ee331d03e1bc5d255473eea6418feaf94648ca40434ec647f24506a99f6ff)) (br 101 (k 6 21 0x51e3b7b215a34fca74653d285572752b23a8aa4240cde86b5b06bba3e95aceaf9439793e3398d2914c97037a8a4a9163f9de8694a563392e1bd1d5ad2927c8b25d2f8ca0c50d198e92253902a3) (br 87 (br 81 (k 5 10 0x2cb15411fc7918c95a2e7d4f5430a54553d1e5ae8f94e4fc7481) (br 65 (k 7 20 0x6307d8b8de7f84aa7a4597573505391be6e0069d5390ac51fcd717d555154e9299ea731900d675853b4ad7948541aea324b8faaca8a21cd725e7aa390a27537495477fd0caca8abcace438032949d2553b24aada2a97a76b89719ea7e5d1eca394a9dce6871d2329f) (k 7 17 0x13b4f4791be329290ad703d0bcd73da7697cdd3956c472e72b314c52190a438e253a7a409323791d35a568f93a1522a92e42aca219dca7245391fcd74acf60536bc75393147f55d0ca1a368ea2a4ba520e47d4640de8b1de8635a329ec75511ecb1ca5176b8d7959394a5375ad412063e63))) (k 6 11 0x8abee2e35aba9ea9d2921d371374f5214a67a8489aa2d954e851cd4348cee519022d90a43ced2b2c651ad62a29fc95155164643a76a1a571f)))) (br 125 (br 93 (br 140 (k 6 17 0x8ec7c4d20d654fc4dcb5564b8da4d90e9faa2aab023489ab284d24d312065a9532d3d13153e9a4fd3d91aaa968978e93d4adfe24e529d23aaaa5e9aa7aad996a9) (k 7 17 0x55c7d294754727c7f23e991348332d3711f474e2475364fae29d09991a9220a568fa6248a8a3689b9964f9dc8f26c718e8fea90ba9e8498fea926c694e63a33bfd3f4bc969969791d8fa6e12e9b1353a27454c8f9baaab7ab663a8e95c755309)) (br 82 (k 7 17 0x455674747746442a8420d2640a7e8d8c6a18ee3490a50a923691a910775b54345d1b4563a95a324291ab2aa420cfaa0aaa94a32a691a02ca48d25d09204874649b4e9129c87a348814dc97459520d5150f48aa744922d22c5) (br 85 (k 7 17 0x47489234eea94e450a44830694893948d1d8c84c94254d1d1d8aa249556d4964d1525c751c496a3a692a49125aa39123a8de8ea2a54a763fa862ec724c19c7f26c898ba323a8951d42f5552e4991946d1654a2ac50551f54f0c62e20a5e8da128fa329d) (k 7 19 0x46cd4950f545134591d53d50517555192b6b6a46a186f27d23508ee1ed2a9bc748d4f5410f44d51c858da7636a8a4f6325090e1de2a8b83c9dd2b16ca116f5155551e128dcdd5b147658499d6ae3c91b4652f574771ed428aa5d170979798e8ba7c4566ebf9424493e878eb0c8a922a0a7a268ea8cb149d)))) (br 148 (k 0 0 0x0) (br 127 (br 93 (k 7 14 0x9d09ba3d47549024d8d32509b3e8da13552b284d9e891b2c9faa73726f2b53c974ec6409639a7e91b2c7954906349364b81fd2a83274992a49b1ad5f1d26649ae6358de9191e8711d4f52c6f25d6b48d3d485363389724d5e18c9b25c9ecad8f5ed3b1f) (br 87 (br 142 (k 7 15 0x1192546924c591e49951ca19fc90a8a4994ea90fa4d9476051f238ca378ee9929c8b21c6720d965152a0a23c9367379244108ca49aaa3e8ba9c8631fc8f9bcaca4c694a94e139ada3f191fd2150984539963c9434d8ad9752132d474189b49a744d90eab84d9751f21d1b564a7485424b8b8dcd575658147d6346d214894318d1f55d5359d214e92647e733d) (k 7 17 0x51d374ed3a318d640a7ea99964d92f2b5153902ea0ccb4de565367319273214f416ca72649d65ae64986b25c8b276564d8c6abc6c26e2e8f6835ed3a3ea329c94d2749b95c5c24c7d545450f4674e51935996539364e55152d7b516871f)) (br 82 (k 6 17 0x4ea4d3b50d1f1a43d07324c6b25c8d92a4224e6aa6a4449aa51928506a791eabaca468ee9ba861271d3148d595221e8fe4752b5251b4595242b0c9b) (br 97 (k 7 17 0x425514fd431fd1904dd16a5cf46d8eaca46aa2a3b2c6b29265a6e93a364dd168b92f2b4dd4984a8298aaa9c88d5094990aba93996a188d8d9319ea320e67510c6b54a4e33a6a3d93247a3249b2c07522419328c92ea131e3aa7) (k 7 15 0x2c69752c8e922ada4d3348d5117d5b47d2352d6d254931ee3a42aa29b097244f637a662f90ea1a472b1258ba7a1264da128d8fa4ea19398c8b1a46a193693c7d3f20c8b8ea9c24c971548750d3b47c46526358de918c64ba3e562473d48898a12a2a6aaed24934f44e91b1b50c1cd4345e8e91c7d1953b14cb))))) (br 98 (k 7 17 0x1199bb3aa790aa49532b5b49b4fd2d2926356d8d4dd494c4894e931526da4c6ca9c8a54dc774ce6a4ad374680e9bd3b5ac892ad554dd354e65b171d41235d5951f528832449b5790a4dc912ad522e2af2a4ab51d65215594e91f96cbc4b49d53a768ca5e08f9693aa72956d1f52254956514ea4dd459c8469169b93aa52152d2a65723) (br 82 (k 6 16 0xac91d276329a90a48cad1f2a54d1dc49a9c892a43d2446d28c8f57e3a46aba54519234a9526561b51d244af5390ac32ac9b) (br 78 (k 7 18 0x25cab1e52641aa699ab296a9a196a4cbd3f03d92a331f5653b1968fa929da5e51cdc54d1c37cb646aa892996a925c1ca9b194b54725b6d5555f8eaec4de569da7e8da8e3f9191fc7120565525594b65ea6c6555525714747d1c44dcad3b47ca74dc4de3c8ca05470c6a98babc8d) (br 70 (k 5 12 0x12d9b9163aa9cab4952f46d3b47d2b2624fa568f9226b90aa9) (br 84 (k 7 20 0x117025e564d9ae932ad1bab9769fa2e12c91947379d822575585559594e91a77374fcbb1dca2c559651c1966e51aff594eccb4963e175615554557c7451d3532adaaaae2aca4a1dc6b53c9b35c62ce872a7a7eaaaa2aca8e9dcac97ab31f2e87a13b4ac7121d868fc755135cda98a92b2d7413f619368cc75315254f09abb1499ba9e5197635d1cd727cab91a6a57d3485) (k 7 32 0xd21e86a32cb5711f589564755551d534a7156a34dc97c954730d3b1c59d5553f4bc8753d5e5588a238be518ee32a9a47a6696a8e538aa42a76a49964d819aa6afacece9aea4a8ea7ae6a6abca325c8f11d57a6c554eca7aac8529c2ecb4718a92db294f2ad171dca721513350c346d4f24d5e5d9fc6d))))))))))) (br 98 (br 132 (k 7 19 0x511f50b555654655253cf422c929fe914f51946d474e52d539f604a7724d2d55a568d2fcaf1532f4ec9163ebabaaa653a66c6a72918ea2163ba8f75545711fec7a169dd756524448d064d8269c4454ed221c87a51916b29128d9aa8a368832349311489304a94e9376443d29d492462aa5) (br 135 (br 138 (k 6 12 0xba7da2e95abcbf25e9d9f68b92eab28c7348c4dd2b5789726d7e54c695392b5194755a47292a51f) (br 162 (k 6 18 0x8b49656458eea492a4ba72b8902978b1a8c972bd494fd39ae90a5389755caf4e4894c52328edb2904a90a98a3f294bc6950cfa91a4ac91d41a4bf204ab48e523a94e54cf565) (br 158 (k 7 16 0x48d633fd5d55d5b4bcaf4ed2b10a8f946b6a5657c949da3f2107320c2eabc7f4091a11b4091a8fd8d569192351d47291233b8ae3fa92a1ab638a4a3498c5f59cfb1dd3b50d2f51d1f42d5e9b8ab2fc6b2146948c871b54646b24a9) (k 7 19 0xab99323155315b682a5aee97a2e5ce529b8dea18c22c8e2bba5e95a0c9b136c95794608e57a56a48b68120d0a9d010abd4ba9a8e4c54b54d574ad496065e369475d022d4a989564dabc732fcba691d49194e98a2e94a6eb9a5e1fe94a9d0a64a568d04b5cd31aeb3a58e925ce7ea08a1aaf41244a3ac698a36471f)))) (br 133 (br 138 (k 6 18 0x41d8d5510614929d7d45a2eab9a4af2328f50d5345e7645afa5195e9126c51aaa953d0a54894642cd44c55748cee55e9293ae28ba6e9ea6a519374288b4dc8357b24a9) (br 154 (k 7 21 0x14a43a764a90aaf28c8cac6538f633a3e8dabd2321c9b23cbf21502909461068fa9d1a2354a9114f54d6955d5d20cbfc891fad91f5390ab0ab22fca3a684db6a4ea4ce420eba3c90a9e947550914c5174bc83484892ad5e4a97e1254a5191ac9) (k 6 18 0x17111697aae11ab2aa69bcfd3b14f2754d3f55d4e578f64190f634852255846a9aa72acaf17673291d490d04beaae2e95755146286a9d5e5234a6293a6e46b24a9))) (br 81 (k 0 0 0x0) (br 138 (k 6 15 0x45d294b47d1e5451fd3531cc31a49712e2549154d2d53cc325e6e8d94d54c9153e2e8fabcbf28e9b9364589d91892298ceab840abc9b4d47f8b92e24537175868fa94a9) (br 127 (br 100 (k 6 15 0x23e91a6e958e64190e5f91e26c731054a9d1228d47e8698a4e9fa66a98e69197e4191e46cf43b95f4d07698a42b2a82918db45) (br 70 (k 6 19 0x2e15a36a9a6ea1a7e3ba46a70f4872747b39a86638eaa58be7d90ea6a6e488d64284747d3f2754353d3346d4f472469a8a63da76559f6aba0c8f46413d3b4d489485268fcac9b) (k 7 17 0x14f2253f5948392d1c9b4ad5d514a188524caf1f5229da8a4185d5ed4d24656464912c6a3aaaaeacaa70ceab5351734ca460cad67495371dd1f5149b20d5e5f90a53cd5212a42333d5349ea9cab555634853b5966a7529a15f3719d4f4ecc6cac911132755c55d6f30d2951551a6acb190e62e8d248a763ac6c9b2ceb2a86489363ac7e4a2bca6a3295a868db0d534853b47d655066aa5))) (k 7 19 0x4e98347485551a44a52e9f86629a422eaaeaf3253723e97a6e91b1aaba947503dca51f52565bab1a4090aab963ad986835851f4d4971fd4f4e44dd5b47c9d40abd554ae5a3ac5ca95149aa525553d5c45d2728faca3da8b3557a465f845d29a687b35555651748d5293a2955319))))))) (br 138 (br 74 (br 133 (k 6 15 0x55d435d53161d3721c9d26c6ccd4751239babeb18ce4dc7421d571764590651cde862629ba793eafa4a629a94697a3a9d8da41a2e268752666e42b244ea9d27) (br 147 (k 0 0 0x0) (br 135 (k 7 24 0xa1cbca89191fcd3a62a493ea3996409f55e9195328d235594f291b49d1d44868e6d8afcc5552eb0aa28d2c09329d8e26053b26642a9af3435c459e86a99434846f4bca736ca638aa4a1a6c9f5781bd5f4326d965164694c744da3a0629b27d3b4e88e9dd1f4ed565290ac9) (k 7 20 0x1435449322d350fa8e89a96942c725d1918950d3755d659a8d25dd2b58c4fd1c6d4dc9d26e5251d3728f432847f26e3abb23aa5262489974355d8f8e976b8a5626b1d4187f49902a88d215741cd5518b89b8fa32a7abc51421264795d98eba91637922bc8ea2bc9323d5d22c919892f3746d17197478e853528f6a9)))) (br 99 (k 0 0 0x0) (br 82 (br 100 (k 6 13 0x47477214a8a8697afc13aac8b26d2918d49a1aae9191e4fa3e8b94d9a936fb1434dd5327d4f18ca35f8d612f9ba2e4293e834846b53d5e4da6b0b) (br 97 (k 7 17 0xbf574a6cde92b9b1ebea2e5369eaed547d117584a146d352bc759bc751927c25a6eb9aca9d95e2a88f25d472863a1fc994ec852bc558ba461fcaf2149327d528cbec22ea8a46549425197e8cd35639b9f6958298924ba6aaf94647aaac0cdca18ec241b5431dc992bc858593ea725f25) (br 87 (k 7 23 0x177aea42afac2aab3a50a3235aa72f28d495b5171461f6c69793ea9ca51f09bafea3abe6ccbca32bb3b1ad6547e86a993e94c74a708ba6e9795240cad4f54d1b9aa92b2a4a53c254d10f19d2ba18531a56d54c7d4981c68650a2f1d2046943d064f9538ca9efb0aea3a9acdd21a1aa651a2e4dd4ea793f0b) (k 7 22 0x4ec8526d3a50cbca35b4938ee8ca56216762754650ca51f14b9d8ce539425193650e3e94c742d94ea790a8f942a4aca929470953448a32b2936878fe1c63aaba3efb2529aa5eb1a9240a1e489dd3523c9f2aca91ad4f9da363394e938bea42a7a747d4d50a595464cd430b)))) (br 100 (k 7 16 0x28d6547d631547750d2f2bd172acbb48d5f13197a929ea3eb6a4693a2e8ea6c2be31a5645c7523216868fa2e2acaf24d1d2147b50c834d91e4fbec1874ce6e4da8697aec8b3b90a3f9315193b55a2e2864d8fe632646728ca184e8327d5f0b) (br 148 (k 7 14 0x14326d1743c9ba8699c2d272ad5e4fa464197696a328b8af2fcdb51c7f57cab48e1e2fe169390a9907f2649f1f61e7da864987318c9b4aca308aa120d574b57e0a120e6e87c2d2b3ec9b494d751d7681) (br 64 (k 3 5 0x2fcfb4b51749d25) (br 142 (br 76 (k 5 15 0x45d1f4dc935ec9f23c73262bb20c7115e5494e8f95538ae2afc3d234b45fc2d27) (k 7 19 0x4995e43a6c20d5e634ecd747c7126ccb879174327c919f690cdd2f50d0f5d9964d8fe38916a91312bca946c7f9b91e459364fc2d2713b47d2d2849b32d0e4190b4f8e23fafc9ea1628e6d9166b88471a1a5a8b88398a3eab152b8af2908dea6a4e859b6418e2012a1a6265aa465a6d5f1c455e6e38a430b5d9434c51f559d4a7)) (k 4 6 0x464a94cd2f2fc9dc2d27)))))))) (br 99 (k 0 0 0x0) (br 82 (br 142 (br 133 (br 143 (k 6 14 0x28c5964614cfd61a1a4e51a769ba829ab04d91dc304a349ce21da6e53afc55e86ad81f51a6eb994eaf) (k 7 22 0x266a12a49d4eca32bcd90acaf2c0cfece6093a6490e187556aebb93b3f5054b68d212af0f22d5eb2b045346c8d254892647721c8b0711a5064aabc9d1cd4e549464d86b1fc871dcc126d7e9dd0d27023cfe36cfd1b6c8b6509524fd9756d3559d165394602e8f28ca76095746c9d43c630aca705d22cc11a4712750f4ee868336d172baa354d5e20d9250ca154c6328d7f37)) (br 132 (br 87 (k 6 13 0x8f794fd4b5548922d252b69c8d29a912a3a1e8314761aa63e9dc57c9d25c7d22e6e3f94ca127c6b25d19276b641bec97a1ea9aae54d94549469fa4a3bc7c47c698c916a7) (br 97 (k 6 14 0x2fcfb585370ce29737ab912518fe4788f5388929d55b2a4c8b26eada2e95c5d7f46d2f1c477625224651e6091651acb3b09a2eaca049820c8924691636912a1) (k 7 19 0x11ca726e55c7d46d854955549abe11d4228b194e49f4963e754ec41a4a539469a91f651a49b1360722394eac82b55154352344d494e2b28fa9d5c6ae31ace87a5e4ee6e539064ee327dab6958d2af9464d84d1c54b51d3b1dc872672529c894de3e4cd42bf))) (br 135 (br 87 (k 7 17 0x6352dae299f6ab92e35ace6c8ee45a6e29d9d5f35ca321ca5a729b98c6bb2809cde21ace83a389293a9b98d3f8f88353d0c239554194ead8dea58c60de4ea4a6b94e9bd96865193e8fc6456d2159d474de86465375047d1c49d4bc9f31a96a9) (k 7 19 0x1615dd414bd8758d4746d3f4e5290834eac6a1a369fcec4328c9b2ae93a829ca7e8c829d3a9cac248e0d3b51c9b25e8650c9d58d374eca951c7c48a8426e4697a327da724fa529b88348cd71b49529c3fc9c9b2327d8ff294dd4210ebf22c9f48c954de76518a7494b891a4da8f4327c43a8d298fb0447c9d4e51b4853f26ca3a1abe9da4e3f91a45b24d9)) (br 127 (br 100 (k 5 17 0x388879fb46a2a0d533ec6b5051b0c72b5791624a44abc6d2748b8fd0c9b49c8d) (br 95 (k 6 14 0xbbac2bea8a94d0d3552cfb59d190a52726d82539321dd2e4492226d3a51e56b3854aad374aec71f09ca44abbaac660a364d912a1) (br 87 (k 7 17 0xa1d1d1722c1fe36a2a5645a6e4e88e9490eb2bec6300f254912748b3ec7a339dc112774ac9721c9d4dc8ba19267d86b48c7c38912439264593aa71939ba56458e292a7e9c94f255749d5e5294e5c352da329c8713f5149db293fbc86394a7238cdd4112f2b51e862db2956d790a3652cb392763283) (br 96 (k 7 17 0x1dd1948d6551c9d4cd2716d273721c8b1ac478d6a3a46b0a532b0eeb2a6ea750c3d08bbed2b33a4e22d4e43a6e23d3351d652ac7f50c873aa84a0a52aeabeb0aca0da8d0e471152389d53749527498934e88f28467438949c5255580f4d49d49d4e153454587da1c7c8f93a3e92a9b) (k 7 17 0x47a56a38df3f64c6746c29cab20d1b4adb224a4a15a5283a189244a9d2555d373ed1b296aba6e99ac28da3c77508e226a6749d1b55d3749a44508fb5fc8f29c7733a36970eea90b2b653361d995fc6f418fa218292856148d1e49a36938d68b))))) (k 7 17 0x2555b2ef4b4ad355ec8722c9727d2330cbcce4595829493a4392e1f55e91c7c948e6c12a49d8ca6ea09479aac6b68b2c658d274a947d3757936649192bd535354758c8330d6d585379c8baa72c6a83352849b90c5c304a12553526eae9ca525f992b9822e6ea94d49d2852950d5f1b))))) (br 132 (k 6 16 0x12240a744d634a32bd5329c9b3052330c8d1378cac646a9e609524d84d3054991a5f4d4acc68122bf1c5fe97d75231d49b2e8934ed1a4298335) (br 135 (k 7 18 0x438d74354cc997d952b2325fca49b47d4b5fadabeae2b28fe2cb4922c971be8654a324d96519c9b49d7e95bfc9f28cb6c8d1727f2942844ca4455f5278f9b22827121c714bd215753f41a5651d0c38c64a927d1f29d5e1fd2726d929d12f47c69a8a325b682549b26d0275ae938869b4ad432ad4728c91c7d2f4dd828d) (k 7 21 0x11b093c7d3b4cd5da3a32959229d5b5352774d2a2832da93a729faae54a32ae916a49578db0d1f46a9aaa93a3fa56cba4e26952a1a6e5fada8ca362a34d2157d50d195951f4e5353a936c126e20d555163244a36535215049d95a722763eaf0e23f93641a4690a2e93adaa691ac9)))) (br 146 (br 132 (k 6 14 0x43d1b13727d1b576e250d6d1f5752b58d5529abf32cafc4aa53d29aa9b42b2a76a5a7a99a461cc644ac4eeca50c651f51d3d5d98275126aea329da568f9428d) (br 157 (k 0 0 0x0) (br 135 (k 7 18 0xb2aee37db4ffb291a65b0eb9ace91d0ca1cbc1d51b318fe5191b370a1236876f18f48e864dc7cb9ade8fcf45481b92ecb55d6f36547a1a468fcc43654b54eb69eade0dd7155523aba3f411924692a6c93329282a3aa66c993272e2a9a5e93ade284cb23573304266caaf4bcd9a18b2d6d533667aa594719) (k 7 15 0x56d3d22c57d4d4745d2b0ba46a84b7c8c2ad6f1d582649765b4ac8758d4129d874dca957cfc9304d9d48d5092664ccc3b9564f52956c8329d5e91c644f6871f1422e247916a147d5b51d7e469064c99327)))) (br 74 (br 100 (k 4 13 0x47c3d27c8f484ef0b26ca346ccb4b4931fd27) (br 58 (k 6 18 0xdb24d2f25cff5d9837151d0f9b92e4da5e95a664f94e9fa4e8ba3620d56c485966e3884b8f8be4daeabb49e175921e65922318c28b8fec48429da163ccc521) (k 7 22 0x18c5543d0b4ed2d4846f4fd1742c9f1fc894ad06a99b62453638926af182498e66baa48f21698877438e6968878fabead9ae6591e2a5fe959f61cd3e389264daec339f6b9a5a38ab67f9261675dd3b4b521225074311ba1bec9351d5e8f9aeab1fe1767f996a926d23b8a3e98a5a2ae523051f58d1b4849b85a4f95))) (br 58 (br 93 (k 6 13 0x13d4dd2fac94326cdea3a4225d571cea66d89b91c3c1b87121d0f15d378c9364ba6690bfc566323c952afae226789aaa8e9bc24479073726cbf4854238aea439378f8a1ab8cf0b) (br 95 (k 7 18 0x13f4847d2aa1559629b0f3f18d6754eb2a0a8e90a774328ea9c9c2cb435bd3754eb3190cac295606e8fdc5739eb22a691f3652ba0906a3a62b789b19653916a0c9d3124f194aeaa2ae9b92f0f51d5f4cd1f4c6ca59642ff10e9ba7641a824fa369394e29e3f0b236978cba3a3e98a564da42fb) (k 7 17 0x6a50926859f69ba569d97124e7a3031951d432a455c2d654d4ed375c442ca91655724eb22172324cfbb88633db2a360e2931cc8743c20c937d8e62daacff32c41a9d2723c4dd432adfe27b194ed5746c214dccb1859184a86aa24ca1464fac1))) (br 70 (k 0 0 0x0) (br 50 (k 7 18 0x859ec7721d5b27cde43ac231ace4fa4284a2e0ce1695b2a2fa0c35d068fa4c4790e658e24f90b418febf037c3cff5490e9485fa3e4fe1e16bb0ff8ca365f9528b8af85a4e2aa1e518256ca5a42ca922cbfb2a6420ca32ee861bc7f2bd5b859268ba4ec9) (k 7 20 0x51cdb50d9156d0b4dc911fc8f0cc7b22c10a4ea1a333b56410c6f5cd7e20c8f5d8305074326cd746d1755a841fc8357e6eadaceb98831dc7b4d9ae286560b6a9bfc3b2a45f7dabc21d0699a12509165fa3693952cb4b4594896ca321ed96959f68b9fe1f65342d5e96a642bdfe97a665da7659c5b2fe168b91693a5ac9))))))))))))

set_option maxHeartbeats 0 in
private theorem part3 : ClosedState 117 238 (0x300180000000000000000000000000, 0x4002438000400000000000000000000000) :=
  (br 126 p3_0 p3_1)

set_option maxHeartbeats 0 in
private theorem part4 : ClosedState 117 238 (0x8000300400000000000000000000000000, 0x8008243a080000000000000000000000000) :=
  (br 149 (br 145 (br 107 (k 6 17 0x1574e99698a131f4ed1145505535211568649a529eaeca1234b52c44252523d692c521455463793a4b84ca1290aed1525c5349a7ea9) (k 7 19 0x16a4091aa94a55f47cb13349d254895053d2b481629625a8399227754abe68aec7b284a523e84a6229a8247854a2c555d49d4256a909024aa523153d415293d54d3457a1c44ea5ec50cb2b5a25ed444e94a56a54a8a4a3d93282c257658a5ca897a929626721290a2298916a0a7a68a4a4891a218e23b99222b59514894ed31424a52f41bb5757cde5a9328497a68aa495335763395a9f)) (br 151 (br 107 (k 6 15 0x16b1554ccd12e4999b290cb44d52b12af25545452b53b26509549258c888a8b514e53d25d214a6a66891989a7ebb1964b95a9d888932a0a7a68a1caf32d7743) (br 101 (k 7 16 0x12c332ec6360d5b109258e6c5548fa649371f5626691a1dc31225454146f214734256a50a4cbd093b1a06848988faa0d4519424ee9f05eb1519264c913aa2ad42ac2438aed2616a5ea5284a4ec65799755d414dd6712d6381a5d43) (br 93 (br 79 (k 6 20 0x9fc0d3b2d4991cd0954d5b59d573646f2f53123d4b2129da829ea8a98ab6478e657aa4d144c5aa4a689f688a1319) (br 71 (k 6 12 0x2190689e0d093241b2c51120cb53ed45548fb2d51149632274ad225412a58a84a4c09a2eaa53142526689bc97) (k 7 21 0xa95153d4552134454a43032f529062c544c9baae89aa68cabe4ca861dd4157d794f5255fd6738952a093268a42bbaf294abf034641b55c92a5268afebcacf532a71328662a6ebbaceaba0c94ce50e139628be8c9528354c5315d0749abc102bd264b548515344c614b435de062f5034257757d6f5fd8356d9750cde1224095a84912c54652697))) (k 7 21 0x629a25ac1c5710e7714c8f13754d8a6498f446865aa062c6f640a7a7aaae478a6af992bfa6e23a269caa6c54650e1718cad4c941d032a53e6b0c5c1a6e55c4dd8a5aa328756c9f444d6831068386f4948b4f55344d4558e6e2a6ae338a94b9ad6723421c85234fa4a952928964b8a68d95184a0c1164a5696242a128f12e84c1d8a10283b148f26592234dd2148720c4540c8f2f56a93)))) (br 157 (br 79 (k 6 14 0xaea82a796a509925eaaf1132d4d13a599ba54596a6a342f50584a9a8a9327d96a689baa92aeaca22a6c649ea824a9f668a3f27) (br 67 (k 7 21 0x2d4389069360c95424499524aa3c8cb34dd1528c98a84a865aa7aabaf259a82bfd451f5d5293154d41515839a2bb119314c9344815dabe938c6a31625aaaa66a7a8c8712353d94a0aa0b5c5d8e28cafe116bf9a298992c5644b546652469528295150d5f5fcdd55ca8ad4a93467aa68b5314d18a9432f481454d12a63eaf) (k 7 17 0x771528caec8d3255f2952716a9ec9d195355d2a5512c5663ea3e8498a25546185195dcc52a3095da4c22cd147e0e8c99651a6eaf8bd5dc8d3158f57cc946499504aba0e5ead4a8ce57b49a86af13a9b9964a55e54576589294aa3e4f5a23757650966a6aae51a72b0d44ad334b149d1949952d7))) (br 161 (k 0 0 0x0) (br 169 (br 107 (k 4 12 0x5da329ea4288916a0ca4b1424a941527) (k 7 19 0x1527ab14c92d50918a62ddd5551559325214f5412f4cd57e5284a22974590ea28f622a82839923897a5692a40a0a2ae42ca519545674258a54abc35902a310e6cab6b792a94c45574e54d3d509516a23651b2bcd14454f4e4ad8c962828634e541334d15bd57939529f16a2999a90abe8897a3da1246511579028292a5495152d5f4e53d505932a50953d7756d674153ebb)) (k 6 18 0xbb254a122cbd52d4f59cb52cd57424659668aa342faae43aa5270aeb2d079ea2a439225792a5da130544d1908e5797a65aae52849d5cfb23cb544c8741d1a12f4d254cb5554f4463329)))))) (br 129 (br 133 (br 91 (k 6 18 0x5344f48f5fd739ba9aa2aa7293d4bbcbd6315d07a8b5b4bb24d4d1b65293a328f2ba49a8497aa4ad2f66eb548d6b) (br 87 (k 7 19 0xa55f51f254bb5656b21c9926eb51599bb455513d5354553cc9a18ce3dad65753d8f932bf91f2127b1141427a46963591f433a948f5e4933254d2f66e097accf55b8fad72912e27a7d64d4d516bab2932aa91f0562c8b5a5439bad668a432f) (k 7 18 0x47d594145aca523445215ac9906d4847d4e92a3ca0c3456b8fa424ca4694a0a9da5e3d5054bd8b232b3a9e9fa5f599ba228f0de49a764c90e2f240837a794a4acde3268aba264b124d5f65d272965288a42ac8ce45cdc9557d550de439270550d47575111111bcc9a7926439332109d1e551324952f66eafca52eb358c4a4fa5a8b5599164ca4613d48cf5abc7cb368c8b59d214ed1e97aad87))) (br 145 (br 143 (k 5 12 0xd12d56b5e421344dd4f5765091a2d55228a9762c94ad3d561) (k 7 23 0x2a4bd27547535614e56d4a56e4b9a293ad5511fc9f2974131425262b12a8952b6d2d455056e4b81dd515b9bab1cfc2ed6e6eafa5aadf57316e72518a5da43670f60bbaf962a88c693a7eb398b3d0a8aec7f5491a628cf256581daeccd19cb155d3c9327e82a72529424ca9646a9a18cdd23483544a95053924ca8c952748493b467a196b7334bb16e68ae64199690a833d49cb126652d7)) (br 151 (br 101 (br 79 (k 6 14 0xa89ba5491a7ac945164a94abe5ecf4b149c9d1f6526ca725e96251e7a9f9167aac2fb07194c4d21) (k 7 23 0x125284b52eca892e1f52562a224f56294abeaf1429ba3c276aa5e96213a5ed04b58298a0aa8b286422bb4b4fd5744d6f4ead646a8797505056544ebd5453354d285859283ed4758e964ba7e45a82aca754d234cd19b795fc554b50cd4755d6fcba8266916b1ab2a6cdd210d2bd9489d5657b514975455d30763505471ea5aababfa86a2943054e4ae9169fa86b1aa3253472913a50af67ab7)) (br 91 (br 137 (k 5 11 0x2caa3a9b4151418d74d955ca11dd47536aacbca43352944a9ac29eb25) (br 125 (k 6 23 0x4aafeccd756f1e5515654520ebd52d4d94a72a099b552c4a9cf5433d43c85092a934f5535148b94a4ea19024f551255435154d5d8a9cf56b555435154b5358b252b561) (k 7 18 0x284a952d2132569335459292e65d6a57aa64a9bb62cbd535474e4ad485535553b58425ad57658cb52f44713ab0b2e530ed8b54d1665d3b2ed53485475654b58687372ba9e92e4f97f5a926a08b1a7abd97a37ca66e5095a4a52b07))) (br 147 (k 0 0 0x0) (br 79 (k 5 13 0x544c94947f2a4dd2d53948541aaa7a8285493264d44912954d1fe4abb2bd13) (br 87 (k 7 17 0x4a95a4c93a549ba3797a6489d689eb510fa94a7ea5aa2a6ac26ea7a25ca8c1c7715c8b28ad123e6ec50c59e952c794aa6a96cb9eb25129494ad62c4cb51692d48b8893da098a6882ea0d4b11cb558d139294d90d0d5f) (k 7 15 0x3753d64545505291c4d12d4a9535211253754d48505548feb3afe9ba261bd8a8f141414c54a47125525346a24796a0ae349bc8757d0750d594ea5c5460ec55154b534bd2d4cd94a722a77f345479e9ea8294d23ccd2d4c93d64a11b07645253d521416864152550e26ab)))))) (br 130 (br 146 (k 6 20 0x2325cc911251b165dae6adca46293b4d2dab35066e9c9ae89aae2ed4d2a4d92ad13234c513ab39fa4e2d4a14e4c52ecd74a53fb5adc9bd4d3d) (k 7 15 0x4ed3a2acf575445452f676c293ec5abec1a265856d4f68eb3d04659af6b13d65a274f16ec554c28b272456e2836d13f73255552668e55aa6628aad7416f97aecec9908931573bad1c5dd4c41af5419b8076b75a9164fceccb1669bd1d532fec549d412ae7b29)) (br 148 (br 146 (br 169 (k 6 24 0x5153955d7324475314d92354d28519899764eadcaf61d514f53f25c3ed7356d3d5b95eb18d73713f1455550459255395bd6e9b8d6ad92e9eb5cd1) (k 7 21 0x10f1f364fb1fc975fc286ba4a9225793acc8a5d75715051965ebac0896a2b56a8b1373285572ed4d58c659424a976d70cb255b157706b19aeb32ac479af6b9f8b1ab649996d692e412c7795b465ae93ab8af6d1adeb6b16576b63f9b22bc8b58cd92d465284956592e66e5d195343b976ad967739badd3d)) (br 158 (br 104 (k 3 5 0x127b6d1d5b32cc5) (br 169 (k 5 10 0x15b2c97a9098ab9adcbb2ac4dc55942a696b6d5bbec5bb1a5892e8ca96d7) (br 163 (k 7 19 0x1765ea776d2c55956d410af83b2ac3ae63b8fe669465090eb3226da0cabd1dd7365c7d2bd9690a342983ed7a9cae6a19bab6588c6a753913ab1504d93356613f975ec3faf4b165a42b7059b2cb77daaea0a3f270962ac32e96c395658addf6c5) (k 7 17 0x2b73f2bd4b09f5aab62da5ebecd732e4eaba82bf848e2d4528c935fcd7a5a42b747cbfaac9ba9638ab6939ae4f8638893735d6e566f25e888ab36d04fad4bb2756e3f8fba32c42c962d9b14d1d7d4bae855e6ea5a42b756e8268cb1214ab52c7f314add6c894652750599565455555f222dadb4b24f8c524d7aa5addf73b)))) (br 166 (k 7 23 0x3ec8f06bd4d79544add0563c2aae3ed5d17c8354499a39958358d5323c7f2bd7b5054b5e62644ee6c3afed1aae90aba772aca089f505572cd7b93956419765555b3152120d515768f074fcad9623faf69fa8257976aca8e41966478afb9cdc3594a6599a50883aacd732cb72967e9b93319) (br 70 (k 0 0 0x0) (br 170 (br 140 (k 4 8 0x5dad4d12eeda4c98aa599b3b) (br 102 (k 3 3 0x93a654b20eb5) (br 94 (k 6 16 0x4e54112a9d3656e3fa825a9424c976578a2a2c7521497629070732c1975f5648549c7f3168ea5a7241dcca898a65a4ed1) (br 174 (k 7 16 0x3325a8695292e658a56ca8e1e8fe5daea578972cccb12f4757c8f05d12c2926d1b2a6c9ae47997411573b4e8771bc4f27d42b7189bb85d4a15baff779babe2ef6ba38b7a589d2849965d444dd3955d4752cda4dd3a6588b4ba8a4795e3eda2c5) (k 7 19 0x2e2a990afb35c89504b558c5ab447dd1d5758ca1484955b95e479ae899762d66e1b4d15b682a59373ecbb4ecd12ac8552cc6171626dafb05a52cdcaf2652122da350485344d72ad2e31a4cd1d41345969d))))) (k 7 14 0x894fc932a26294266a4e5a8b56555d5048f3356e58c1d4b3445596b632ecaf23c950da8b2c56e6882ea2c8f55cd16283f334bd314b13464f130febd23ebe58aba2ac833ed7323d8a6b99666a4e5aaf31f16a8f8fa65af29d942669a25898b19)))))) (k 6 15 0xcd2eccbaf90ea1aa66b8add04a15bb2f3d1a35fd4f51cdd9ececbad141dc8f5bb2aa78955593f2ad536c8bb35c6b53e7a49c94b12869dad62f5626ba8f27)))))) (br 104 (br 133 (br 87 (br 143 (k 5 13 0x13d37d0c9ed1d3b4a5314857753c2053153d4b3b8be35a4253e8c98dec5dcfd73) (br 83 (k 6 15 0x17a4ea155b23c7f22ca12b49147495264811153d51d4c96a5e91e1428e9ea4d23d5d2f50eb308b2757a5694a284a9294ad2750e83) (br 155 (k 7 19 0x119d1a8ea5a767722c4720c3fdccbb1471bc5d8eaca97ab24c939174b55a565315514bee28cd0c324a52f676b2a729eab294916a38de2f4bb3150e4ca76b2a745123cbb2648b2a487314b523abd51cc9b8acc31e9cac2479931d5548729566a38f6b5a5f7b0b356e3a7a8c2a898a9e97ab2a533f1435d9165198a0a652a3ae61471d4a4a122d6753) (k 6 15 0x476aedbad697a6290a2a8765d8f594c896b4722c4c91d4a45f5ccee908fe2595f12c99a3a62458aba32d1b0f434c52943acc570eeb9906ad8ae3d87eaf90e97a628f)))) (br 83 (k 7 19 0xbd48d5947d3a3490e3791247cf515284f51428b4747f244ac90291a8e262b8aa69ba7251a9f4b28709165514a57a1cd2328c98abad1abe51aa291a52accf5218f8b3d4c9fc8d5128c837aaec851314eab29494aaaa125551d4f43694a42a1c8dab9562948d0f49d19cab204995089393a45c74ab29539425ea2053f50c8722d092ad7d5451b4a57ab3) (k 6 13 0x3d4b9a762f8a651c7c8310e9d906bda7f3714abe82a9033d554874293d05644ae29fcdd214c4ee20deab355d2110e469d9462985f59ab643906ab4bca1))) (br 145 (br 107 (k 5 12 0x40aed294c51d2873b2353d27ef5214a7284494bb25467324ad5594f1f) (br 101 (k 6 13 0x4f4bb5848f2a4631922628d2a51d49d154fa87671bd290ce54cf541274772d48b2f481235295393d2351d494912a53f3f) (k 7 21 0x536451d5fd571f4a5451bd531152f4a3a8a265488f93a9ea5ea91f4bd25d7641a7c4c53d2b95a2b53d5fca32451d8f886508ce419253d53d2b5094ed154849757c54a76379464bc7c6b20d768f1518f91e9ca8694abea9a35252248f9ea4245a8a509ea8a95a2548d4548f9ea9d22c6923d8a8e9222f45e98a172b49d23c5728c9f1ed213d453dea8facea95da9d27))) (br 151 (br 101 (k 5 10 0x2baec9557c8f25e8e2ba26649195d91a5eabe4ba7d27) (br 93 (k 7 20 0x51cfb2f497205193144f52ea58e259c3bc96ca90b1ea0d74991f5592b42ec74bd5142749741a8b3d578a8ac29ed752156e774314331a9684a8e298174a91e5455453d55902af1033b6b863465f75327ca384ec95574dcb0c75594a5472b541515391529f5789d27d7b13) (k 7 20 0x18a874a5532d56360c22a94d4d7b37a8abf95a92a82aba3298ab6c52d5294e547266268e9ad3d0a25aa3a308635e8d6272218c635b151943a0c8f0532a477629928a88ab14a9425454c5191fc1748b54d6762a32b08ef1303f9dc5762a3b4357a7a28aa0af6449ea9ca7ac5475294557f4955758d2e47aac23292aad3a5491e358fe64a4e44a7c558448ee4795a9fceca12156a2ad5ed7))) (br 148 (br 85 (k 7 17 0x2329ed4d4f09589a7e479aea7aca8c9073fa7a8eabc20d3a4f8c6a1083a26419f6951649d4f4a36292e0aa89a74fe5095f51c6952c631f48728c833ecc525d1abd0b2b1a9e5195358d1d35d92598571fc4352ab246907a394fa5ced254f4871dd0751c7329d132bd8a4fa3aa8a32bda7f1f) (br 157 (k 7 18 0xaca3ebb25489214912848b28ca53247f51c8c8fecb234bd137628fe294992f48d4655959b462cdae7da3e1c4832cd195da1d59555154745b464a521d0747c7d4e99223d6a489161f48cabe4a99664a753d232a8c7d5e1667f55d53465769f) (k 7 25 0x2f51f1554deda98a7e92913aea7a7d96b8fb1417ad69fa7a7f20e8d49c89a3253a4e9f852a14bb23c8921d6646897255514c525454893ec412ec87295469f8fb32d1b5456625886399067f55c60eda8f8fa4492250a4a8d17160d5759a3e5ac9e8e09d4551341eae50a8a5457a5dacc8cabea69f))) (br 138 (k 6 13 0x1132cca551459ceca127a59aa6a2a6e509166596b51d215e5539d93b52aa459d1d79645452655e166595e676539428f9974309dacd3ea9a8727) (br 143 (k 6 21 0x89946bb2ce4b8ae7d912548825694a9f2acfe4394e13b5d5bcc935e26bd8e35f58c29ca351d635155957d5607d57d75632f4ab5fd5b9da7a29e7e65d0c146ab1dd8f4ed375d94b1913f27) (k 7 19 0xa5eaa2a7ed729d193248f27ccb55cbbced3715e419f68d9422ecf557ea69d1a4912b44b284af5597a9b99664a4e102bb324cb55d3749e773d0bb2cd6b29d1b2853e55a767da122bc6347d2955d59e8284ab2ab16627556c78f67f4eccba193b098c4cfb4f53e41966bb28c7a95e5093e65a9d5232e4f47))))))) (br 144 (br 146 (k 7 20 0xa732ca7a8e3caaa52ae69d69515515664ab2e53c8754d4e54dae65add6b0aa956bba3916649ae555815f563514975b997430ea45aceb491e6b996b59928fa2b271065957645a4e35d3704e8f2631d4996156f59e2a559b34327ceeb18cb50ccd2ed378caa62b6b72adeb2f) (br 83 (br 145 (br 161 (k 7 20 0x5f58559d41334cb52c34d8453e8eb0ad6a9b0245a169fa834d30227f815b89faf43d12cd72456159d9620d9a629762ec6cb02b999b4da78572dcbba0cf4bd2a54b624a344d6b584ab254a55356e4b9325d99a62997452ea4e98ab99964c97715) (br 152 (k 6 14 0x15f59d0b65c952b54d2a56e66b125950b478d922ca337477cbd3cbdb5c4faed1352c59d5f52cbb6ca176b) (k 7 27 0x514ab57c045976a2e5f46a5d95635a54151c9f54d73252a29775f5b84527d566064e8d842abec3a82bd3148f27c912ed27b38c52dd16208ee2f91a668fa2593e498de51acec092e5490a62976bd28e62abf2909f24d7a94a972716f4165823cea3d8b256adc9720c7d1a48524ccb59ccd4a4ab6bcf45367ea0ace55987585652ed1d5e5674e541a394149db22662a0a2bc98a5dd14c3d054b4e65313))) (br 133 (br 143 (k 4 7 0x76af50d4f1cca315d4ea529faed6b) (br 161 (k 6 19 0x3345bad6a38b75f56b2ed4b1dd4721563b9af46f0bd23a9eaf294aa81d22d3f59cab5857d2a702afb16a2a97a758c5596e579762b8dea3955afd3e7ab5c44554e78f15e5ea962f71ea795739) (k 7 19 0x16757d6b4e4ab0532a4af28d66b5d1c59c9c8b46cb3cfc5da964eaca42a2a579562ce8eb1d3c2bc9da391ea2a96afa4f1b5558757d4d49d4b4fc9d165889264598aab244a92b48f2eece2cb472360ee8e9495f8757d3f4e6b603cb31bc57d7a549225dc4444516488de479424eadc376a6b1d1e9f3d1063a956439325da7f19))) (br 148 (k 7 15 0x8741d1328c9115659b0289a2a8d294bb145534e2aa93a518d92cd564589510a36aaa4a8ee7147d2647d4a48b145d49d21c8b445666bc9caaa8ab2976939164894d9f926a085192363255395ad07154a0a744693a8b8989328d73474865097648926baae68ed4c9d32c58f02b9d1d3f9b8cd3659532c9f314b19464f8e6a9a3a9d49c930b34690e93a8a479264fa842ca9637a467ab7) (br 98 (k 0 0 0x0) (br 140 (k 0 0 0x0) (br 136 (k 7 14 0x4745989327c8b53cab9eaa68d8ad91a54acd1b5ac7b32e7f5f083cfcdd53e8e499166c9468a95b2cc59d7c8b21cab27ea795a4693e49ac3539eadc57ac6c884ee04dd32c69459773d154a530e54e7a4f69e5c68ab1a96b4ac33f5bad629eaaa8a8e95abd1645093a5b94a46acca2a551555d0c53d1fa3a96a0a8645ad727) (k 7 16 0xb9abeaf13abb2b5613352711b2bcad49d7a668ea8aa4c13abb23c8322d5254e4e56a7c1be8e2c95a6eac249ac64589f954cd2b67a6ea96aeabe348de555794e4937aa834713e37b6443ab6c6adaa64f926459526e8d2a595b3d5ea2a2962c9ba51d1c548b24f91e349033d24c8b454eab70364a11568f3d5ad612b48ba192a498f5294932b4912556e2453eab))))))) (br 160 (br 143 (k 4 9 0x82cb44c9ed0c7728ac549cd72a499) (br 98 (k 6 16 0xbd3669eb1b6aa5d35551dc8351ccb4dd3b0551f6f6afcf422d6383a6e554f5a1cbc2cab751d67899069ea8723) (br 93 (k 6 12 0x56acca325c8f4ecd74bc559969d9ae59d0c8723d073d4594e9372f53d3d55a5192e3794ab71474e9969fa6e9793256a0ea9) (k 7 14 0xc33b32cc951d6f5f658aa66a0e568fa439069d89f28d6741caf1f48747c445b9566bc8c276b353cab44d7a4f95222d072348f01aace3b372947715f5c4bdada6ea3c4d4f5b842c74cd184792747d2659691b644f68e43a0e6b84dd138e99a9d5141aa956e17d5522d1d5147d294d74ee4f29)))) (br 76 (k 7 21 0x5490e4ad1c7746cb34fd79515534eca9cdc5990665d0cd728665a32419194dd3b2bc41996a2a77434fc9f54d7650daf2f49d4f09f5d91e6bc8c3fa4f2947c14f4ba7ec390e9da8f3159a322b63e66a4f0b) (br 69 (br 133 (k 6 20 0x98a8ab72bc8757d1b9daa6bf94ab38223875be0495554a5284afa1acc6496e9389d8a8dacba525eaaa3ca8a5195a2752928d456e92a52add6716e88a8a358ee64a5caf59d3d6b) (br 145 (k 6 14 0x226a1a7ea9adc9723c444f5584a55951350cd93653d375294553aa292e4fb2c955b89eb149d3654355d3c83) (br 167 (k 6 15 0x9dadc7d4e8fe454b332ebe1ba9da1cf5611965e8fa4f94ad95152712e6ba9a912cc7325c6b1b45529432cbd5cec652a751513a46996d95b85bcf56b4e6761953f29) (br 181 (k 6 18 0x47a2646add1141d535344784365a9aa98fa50a2241a0f152c654d435153f1fe0ec191e41b1454d378995665caf594d92f58a478fb3746d2757c9f2ad4d4fca18390729) (k 7 19 0x12f5cccb50ca14442766ea9cdca5a193e498fa3894241996b9952af9bb3b17a479969893e19643adcbd2ae5e54c8d27c9520e7619659ace4b9064aac252d0e22d907f24d5b5be76bbaceb2abf3d0454d7a9cdc5eb02489ae65abea2cf56f2904891e6c97a4aadcb3554a59ba36af956a6a8a658cb20cbd6a4b346d3962495514ab29676171a1927072ad1b20c8f60c18d6eaf92eb397a94b2e5ec5))))) (br 62 (k 7 19 0x13f3d5859d3740fe9f18c7b4553baf9ae93ca43157655a86939af23176a1a7a47aa693c2c49ace9eae635996616269889383a5ea9a2a5d9ae2751f4f44ab64bac56862e97641a7220e7124652a1a3e9da7a3b992a7abc49b2ca7a7a7a9924eaacad28d8a0bfcf56b1acc956d5f1f3745d9568f54e175d) (br 133 (k 5 16 0x1dd7b4fc6b284ab145295547928cdd2556e8d94aa3a8651c9557acc3651159a3d23) (k 7 18 0xcb02756e6b9525595e5dacd3fad84e99ab32ecd7a9a3613aa3a7eb7a1cf56b28727166898f6478fe489426b8973192e46a8ab31ec7735c8f32caf2aaa2a54915b9134f5395151f2acbb1665d8e24a8ee5e9b266b2c9ca8a8fc9d3e3149532e7e8dca48a90a669ea5d85baeca3254c5479b24b9152eca91433f46d9632c954a5af23)))))))) (br 159 (br 89 (br 133 (k 7 19 0x1595f5572b237aaea757d53324a551d3b14a5ba974d56495265435158f9baaa7aabe57d3d424d99889caab4f3354d3754521e7719444284af214f556cbd2c4992ad1151d4e2cf315dd570bb22ca756f2f3751d114eeba17a4e93252cdca9224b12156756d474453b84c7429cb79e9322be32afaf268d191933d2dcbd9b812d374ed8947ddd1b11ea71114599a52a726ca9ab755e9f29) (br 157 (k 5 14 0x506626eaf27da8b29252a3c6d614645b916bf9024aadca998aaec19764ca32a3a131d) (br 163 (k 7 17 0xfb504a5514cd5355d555252c509585114748da0eb9a2258883cf52594a3a8732c98a4aadaae8dac6a99311254c54d505967da3683ca51a898cb8ea7c9e8b8a72c499627622a8a9cb6aa265a9ad99298ab095b494ad65d87424dd5853d989625cc5353a6c956a8aa72530f312c54194a0eb7) (br 91 (k 7 18 0x4f6224a94ab1ae2898cd4f4a1254a93d6a6a2c95311254e49f56d4ebbabecba6219a4e9af534967b1d424c50b9d8d5b61d4e56e823c8954954158c8bbb93d494cd29ed941d412f589134d9154a52c4891b5164f9424e8de39a9c4a94ea0b12aed6ea729) (k 7 15 0x8ca9c5d504c9b18fea5a36296b7290ff1d44c8c87194a724cc64892054e89a3a5894e5a933191bc5f18d5d5056144d76add4c6b9b2535512950723a4ac653922252a34c55389fad95213d539b23fa96ada372927b1dafaad37))))) (br 79 (br 137 (k 7 24 0x2dc8f41c262a29bab0a12bb214af284b52ad072b48346d527054a4e91a6e99b232b4a6c74b5505894c498af4a141caf23acb5b8cb48d795751baf8b750589588bb979f74711e65ac256a367d91ab8c7d19) (br 145 (k 7 23 0x224bb039afadaa5ac6c1a9aacb3a9ca3694aa2536d294aca36ad6ab846d2adaa0916a2aa2b72643baa64a84b2cad58444576b4a9a9e90256942589169d90a7a952469561fc948d1e5d735467ab727aab53888a529d8da5ea8a4aadc5bd44a9425974f04aa8ad6aeac2ab3295f4bd5daca9e9969d85e8c6bb32d612c33d549ea5691b1f) (k 7 34 0x1292a5055a51d5dc7f22d6755c3b29c53d1d254f51b234445254f51e5e8fe8e9054a5114f47753adcfb06d584dd444231d4f54594a8ca4a8f284954256e3e95a5e96a1b95e2f8ee43aeeb38ae8f956a79f6631118fa5297962a8a320cee64799a7d91227a6ca767756d1f19519225962b6b39628fad64495a8ea338353a0c2f4bb474c938952568a6a52aba9d3b2f56e46909157075dd572dcc753))) (br 94 (br 91 (br 101 (k 6 18 0x7a2d412045914d1d4dd5b51c7944d090b4acba39ea1239ad698a8689a6ea70b298a769ba1297aa484aec6514353916328f29512344d4ea1) (k 7 23 0x1d284b53140e74357cf55cd5b01da1ab6a5cf54758e3a54e5241575444955455955d4588a3ab692ab5aea34a72b9aaeacacaa88f628a0b4350646a74bc0fea6b98fea1a8e8496a53a625dc1c212531dd479796a53a9e4e646bca9a9b8812b573194953757f8e94313)) (br 101 (k 5 9 0x19cf56b4251f5054f44c10e7a89a125d9ea4a9bcc5) (br 87 (k 7 23 0x5dd452a54b56e16558f694ae6b1a0ea0aaa9e9169796a831315451d56d3d264d997a9e9c8f62ba3e20c5f63c8b4c52f8596a8dabf4312a459ba568f75329ab5aa65aa9e9ea5337056c7d074f55542d0e9baa6afa86378aea715b364ad1de5e4be8e3d94ea68ab8ea6e8fa9f13) (k 7 21 0x3069e9325a94223906b1aa629a8f2f46d3747d2922ca9aaa23a98ad6aa93262d0d5f4a55353d47858594f6acc7c3795b4359c88d3d294f6468383dc2cad22d6b41c8ea1743222a1aaaaca8256abe8ed8c0971d4a67a7da0ea7d4c3bc4c2f282ad2a2adab2cf46cab686a0a524f4ad2363eaccf4ad6956d58d535ad57315654254542d4d4a541a791d89c8d56a7)))) (br 101 (k 6 18 0x1763fa9e84a9a9baae146e629ac653a8260d5f5948d29e262bf13a3adc8316f3b47c1d49d26453534474eaa0932a69bc8d539060fc8f6b81fca7b4a232557c3aad692c7561425414ed6f23) (br 91 (br 133 (k 6 18 0xa78ea0aa2cdd5b53d651cd3158caf4458323ca2a226caaec4aa2a1ad6bcac24a9ba8ec8cab4ed2f) (k 7 19 0x57d234450754c92d0d3b56c7f97ae682a8237a6e8e91e4451d1bd4d3d5054ee462be26bb12fa18dea996d57d594c5370daadc748d54ca1464ad8991d91b641b3135454f48d1e6ba1222d2ab10e628aa5ac692cf55b41492ad6c4b2e738ea6289856622b0cf54155ca10f6d944e46a720a4240ab13252ad412bcd95548ecc561176b488f2f2c6268891383a7747)) (br 87 (k 6 16 0x83ab6abcbd3b54c83d1c8329d371070b47d2a97abea9a82a3b0623a766b86653883a5e8742c534ecab1ed0647ae623c8321c6f4dca71ed1f53e26bb) (k 7 19 0x1dc8321cfb4bcb144c7f4744f5053d47391b163790648e26978a6ad9f6bb10ebb4c48522d4728513314f53665e21cab4f63eb1aa68dc1d371622ea9a38892a9e29a7b114dd315cd1347ca6cec993d48fa764c9ea47a7b235d916d723a8f8f54dd652ba9e9eab0a8aa795a4cab31f4c5478589d23c3abd5411dc9536424a7a889b27b28f1f919aea7))))))) (br 71 (k 0 0 0x0) (br 94 (br 169 (br 145 (k 6 17 0xc0a9e4a56e5dcf48e99a4ea12b796a4b91b815349d4e5095594628a0a2a2aca549925d76b590b430c51c55f53529475732a54e9381e49db9ac72950c8151cf52b51d3656f13) (br 151 (k 6 16 0x13d51d512a2afd6cb54242560ebf8ee6c96b4313f136648b5465288a724f952569b2669295a8e651612b72aaafab6c1a8e51e869e89f3b96aa8abc30a56a5c6f1c47d21c737d8b7899325a93ebb) (br 147 (k 6 15 0x50d574ed07534bad1587685734455983a6eabab72920f4f1eaabc2d1d2a220ea75ad6d4e5511e44ed04a0a8ea296a9ba1653ab34f949372ce3ab7) (br 142 (k 7 16 0x14753abd134eca12ac052add1d4d51541949ea9c8bb3658d4a57368d399b83c93e5099afb4dd399ea12b7147364974dd455b9560735395a57952ab19960575b7add454e67a4f67743042a9cf59cb0eaaace1775d284991f4a763d6b51c28d4ef512a53ab4972148b2c475849465bad6539ea50ce66e11e5261d7b4dd2924c42ce55f56e7b0b) (br 148 (br 133 (k 5 11 0x972dc5f29643a9c7d55ca11e4c51c4952647d29d273763d6b) (br 168 (k 4 7 0x2bb3727d39515476156b) (br 98 (k 7 14 0x139a3b0eab8d2a2abf3d5ad3b276a3a9aa086551c6f5989eabaa2d1c7d5354153c1c2cd9129d655757b8388bb9c4c3ea7a2ea9556eda34a733715eb5aca9d94633abf4f021b744ecf53753429348aa5391a3ca8e39aae9d2bca325c8b256da0875d1d45928cbb1e54725e8ab7) (br 91 (k 7 15 0xcd07949a8e4bab245a747321d450aa43ab2a591a0ea3d8caadad49728c731c526a136449946a799a6cd2d135655b3ed3724ca31b4dd4689bd34735653a0abb18eaacd3cfb4dd4545a9cbb11608b53dec791f62494e57db47524eaa071ae8c6ad8f28b1bc672bc972ec77a299a95) (k 6 16 0x13b4e49753c839baadaca7d9424eae65394c7d2f2ab28d9356d5f5fd579ea9a2ad47364dda792a24d5b28d579d883d8d575d4955953b56d4d53e6f6d))))) (k 5 18 0x28f435dc935550b56d734f54f57c9f82a766ece507444fb)))))) (br 151 (br 101 (k 5 12 0x2a6c693234a1a26773d47f4253a4a92e50adc4f6c6899ea5ba7cb1) (k 7 19 0x6741d131c48358c4f50b08785ab64ba8eaad0c8b4e5292d5061b2a3a7aadb14dd20d29838952b55b554d9474b5abeabca5471de26af0ad4f5552e8e237a0cfb2a4b5a18e64993212aa2a7a6e9524cd0c57a4cb5838b38eeaf3ee26bb2842ed52a8a7c20e5356d2637856d8a549b29e91b073768639865254772a43bab49f2ed47375098996a1cd42314a12a4ad13a5495a49ab63792ebb334b527df6b7)) (br 142 (k 7 18 0x272ab1dd472c689946a196737031a1956ad952588589b2a92cd3f3b0c7b02b196651cde8eb993e98a764588b29c9f2b5b2b70eebd9eaaa9165b9620e25395a470c4a10bbb98995694eb3116598ca56ade6e398270a31dc3d0ee975fe125b95ac1aaebb46d5b3d56b1654e45a045692ab1284d99c8bddad5f22c993651f1f49798c2ca38a7284970714aa76b9942989dc655b9624c853a4c50ade1729) (br 152 (k 7 16 0x27d6b8fa962ce9e459464c9975f56d372ae9ba9e7da0e65cec7fa7a0ea2aaab6ad6899079bab6234cb2d6761fcee6e8ca53c652bd071dccd4aadc003598868124eca26eaf29e3ea5976aa945948afa6a7623eaf51543b594f58ca363d375bc774ed6b5549525d6f0b) (br 148 (br 133 (k 6 13 0x27a538fa5195f3746d1f58d454ec0de7ab792a9daab1126f6b29e544b5274972bc8b53e6ea2ac6b7) (br 91 (k 6 12 0x3528c6525cd9166339262985a209c4af16639a347f24d9666a0ea692e9d5142745a12ccb1dcbba28a72ec97274d266a540ca935aa9e4a91a3f87f4b887234771fca75353aa1) (k 7 19 0x1264a9ba3693239996519426692e3f957284a344c9921c974e8196cad7470dd5ed5e6696a5190e4c93a6ccec27c874e48b25d66b99969d8ca13e65916839567125d266c844d5f4725ca72ac4ed668f9764c9bb073fd7c8d94ebfa9a508fa46ab6a09621c63e3f9479bd448393d4dd5541cb344cfb274cba3ad651916b989e9467d3eccb9da9e63c955892ec5))) (k 7 20 0x2d6499624e93254afaf54ecad2e65794ea1acf4505996ab2acf475cd514ed599ea12b3d1ca350d4f126635055f5ad73554cb5653b27e730527a5893e32cbb5cd5118ca319657ae6a194f5f14e50c2c549765592aa2962235b24e94265cee3f111479c9b25da8aaf93f13534b7)))))) (br 133 (br 147 (k 4 9 0x1734a5595d5554e53b29ef555d1d) (br 148 (k 7 13 0x4ec5a96e21cb72754eafcf49956d8b2ae9c8a75b51d27b5928cc9b89194a94a22d6e274cd475774ed2e43aee1f83f5b8a22d55e9ddcd5508b25c873351a4e96250cf6bb3712e9b95628a9c9bda753a9a4eca13649d5badf4f) (k 7 14 0x49a9cb52bd7756c5f55ca1b1240a72b0ad5b33154f5dc34a9e53ade9a668932de7ac7ab24acdc55e866c8af334c95652ab8aaa6cb1e3bd74790dd2ed7fb9aae42c266e7a8370dd1a49d294ab2c612b73d67622e7b1d0af1dc58902a7366724c8959daaec3acf1b))) (br 148 (br 91 (br 74 (k 6 13 0x8924cc52c4a11c49d1bc18d3a9c926629e4fb4ec87124890bcb141d194947949a9e374891349d2362237a2c224b1a399a5098a97) (br 80 (k 4 8 0x49a74d929ca50c68924d3a4394f5d234a3) (k 7 17 0x6113a38a9d3d5055d18b253ec29b99baab94ea58a7668f23485f730dd6544ca3a6efb41c9ba2d3a58a829353c0bd0753d5d564a54e96266829abaaca8e9d324872c4b1a2c979e8b1a2c441e4897d8d6588e646844a95074f459184b98d6a0aba9d24cc91126490e83ac5162ba8b5199b3b0674594e66a964f88ca9e8992e8b27c731bca74e817a7465588c2d9))) (br 79 (k 6 15 0x3751319ac941ca728499b8db46d56c9511b92d446728d452ae9da26a79f6ad8cd4f60e6c92e0f244cf4992c551614958dc6436ab651a26a7a8e9ca8327) (br 85 (k 6 14 0xa75a9649552caaa4aad947325459ea9aa5a9e9db1444a0f510b92ac7aeec49b29daae8ea9ac5a9689ab719) (br 167 (k 0 0 0x0) (br 157 (k 6 16 0x155d5ab2589af073351d375732ed831555149d5a98a66c6437526519b24e9765898b3d126fb5bd5b) (k 7 20 0x2244aa348537545474cd4f5551b29eaba4692a44b14b149c9ba0e12ec9274cd4f4af46c838332bc775a9ae4e964954690e4f422eba20a9a6491a9ec1c9d2c4772243791692912a29629708b468de338da6c9623b92ea762ada66af2aca3ac9a7ac4aeaa692b37171c4b0a6caab1356c8b3ec5c66e3892a7dc1cb9ab266ab683c6e3230ea8a969ca8e45a9c7925d1d2755735c9bd05992564e93)))))) (br 142 (k 7 18 0x92aad3b35c5792e630af49aa53927c4ed3925cb129e8649a26a5ac6495419b9269d2b53b6b555604aabecb13755b0aa66b02a79e86ecf5611b253cdd138a9432ac9fa386f84adc4e866cf55b555452bc5793e4ba22a1aee4a4a96214f3d7da764dd3284c642764a64a769b93245a2b27) (br 136 (k 7 16 0x51555464b15b48cd3d4b16341079e1aae548ae99a872ac9d4153d4654e5f686a0ac69ea96b727c52b3495415b237a749737493235672bca2afe52ae6b38b26ea1d4b1522c92eab27e2a1534752d4f27cd75dc94a0ced1b) (k 6 16 0x3d4a71bca34ed8a5a9b24fce54d2ed379e91a84a9a4e8ca64d414e45aac69ccf4d749a9e1b2a7424d7558935088d7a9924fc95454543d4dab9a722d51a56a8625e8e4e946a79ae41ca34fa7727))))))))))))

set_option maxHeartbeats 0 in
private theorem part5 : ClosedState 117 238 (0x3000a0400000000000000000000000, 0x22438000000000000000000000000000) :=
  (br 135 (br 104 (br 134 (k 6 14 0x11b59c972653750563a1ada93abf591f53b16d49c5f4ea42a0a729d9825d946a2d1cac93695a7a55d594753f48545a184ed956d5f53d46ea24764f23) (br 142 (k 7 15 0x30a79b93e7aa7a58d234fd7bafa35455549b9927f2ed3b1ed2347c8d22d3a4b9671f53751c6f25d8f22d462748d53d0ca1abea585546c7f4bc9d64a7e5394366dfe3d8de03a60a7f5f505432751b91a6cb8a72bb946afa5ec794b91a7690a829494ba3a3f27) (k 7 22 0x12f4dd6350c7fa523b94eb18e345235091825d92eb1aa3235d6ceab94653a8e9f89d51dfeaea762bea1a4f234ed4190942b88471fd594c4afb5450d5545085a4a42bda46a0a5e98c9e52544ff5b4a728e133d07f1ec9f425414858351d5f4e92e9399213f3d51d65154b2a8aa4a8293cc52b5c509918e6f5))) (br 132 (br 91 (k 5 13 0xcbcbd1d64d0d26ca12e49755c932a541a4ade506626aa3b23) (br 98 (k 6 15 0x126a0aa32b4dd454ed6b095aa5269bad64d8d258a932f4fca7152539064ba76baad7652c5575069255cf5275052c65680c8d1f) (br 77 (k 6 17 0x31a05391cd4d0dd4b64c5d5cd1d3fc6f5ac31b1eb29169fae6c9a1a4bd0d3d56f4052b919fe8e8f67747c0d2b1aaea0c8e928090595a7a8fa1a8e8f697033525014c6463d92651a3ea7) (k 7 26 0x53afa8a7fa5f2b5ad0d4744ad0d504d54752f235b51b5ed4b61d3f09794cd54e8fa5d9164c9dd3b4dc4f8ee4dd31b992e4dc2b22cbb9588a3da6eb5adab9a63053fd3b1d56547d4d47450c34d521498a9d263fca14c48da9c8b1f4d55181fe1a775cd1f355314ec82cae46a9)))) (br 83 (br 145 (k 7 15 0x26a8e5b8eea8cf51b55c9ed056b2824dad7430d254a8e371e5314a56b4f8de40973285472046f19c8558a364b8c549d43a0d244f539458ee40696a093e93a8e12d471553125c9b5aece2154b1bd8f26d6b52501a1c84179ea9e88d1bcc13d4671dc4b4093ec3ad29cadb3d55d515ad494a4c5406e61bd29546363058759541544f552cb147e8f3f) (k 7 13 0x764592e589328dca422eba4a92f1d59d1149e628d93ea8a3e938f2475829491d4451f49d2e2bf3d3d5271dd16932229090a4998a2c71d24311b38f2948436d68eae7274dd8345a36a326ec7a620439fb1eafd64549466090b4726cb78e89eb54795149549d058885f8faada7a42c749b4447949dfe446d743)) (br 76 (br 134 (k 5 13 0x1374ed6347c9b13b7a90aa2937414fd1b9f8ee40a36a392eb38d295a862dd4746e8258a3f23) (k 7 20 0x57498a5691a3ea0ca4a1a5698a3eb2a52a0c85271435f92aa5936988b757ca927c5f59f2f65505294c55b097a196e1ba5298afc54c7ca18f68fa6eba50d5b4ed4160d2351d1f9fc756b03b916b725cbb1f4832c4a327c9b8ea8a6b45b5bd4512f5f27ca398ace3ba76b296eada74971548d22c5b9bc49d6745a6d4b2ec9f9082ece6a3a8229add3748e7e2763ba87112353155d234dd3f95bd501)) (br 160 (br 145 (k 6 19 0x1494f4a94047d2151d25ece4f68e8f9ab6d07752501476ce4baea6a98a90a8f432875151409e9b1e4d524d028ea8a54a8e4badc1864260aa294a8b274c4a898a8fa96989632b) (br 161 (k 6 16 0x23432a3a93ace429528f9628b1bc7d2ec8ea2290a7645a4eb58de9b96ba398aa30c53e8f65c8ee5496e37916972de5e93a029c95b909829eaae8fa1a8e92747d1d434fa314de8da6c42a4e9d8df2b) (br 177 (k 6 13 0x2348b49a751a349625c90a3e9169f2ce88a8ea30b59f5463d93a459069720abf18a45aa424ceeafaae9fa6c27e8b4854712c934dd3a468f24b952b7) (k 7 17 0x4455741440c9c9ecac6f46c8f99290a36970793152e37a8eb5dd5463b9765b9524d93749d3b2dc773152b5ed4b4e837c1477475821f49b8de4d3f4bc4f531514a997a3a9ca768093d8f88d97f1d5ae1a4f51f9096d3167e22280ace971dc83546561956f83)))) (br 174 (k 7 20 0x3ba6c7b24ca127d3d50d4d51d49405374c52947ea28d8e6972356319cc516732a625fa567aa6e23a7f5ad3147d293152e4da8c5d93e51aa28098a98aa42a543474bf285628f926378a6ac54524d314851f474ce126a190ca91f4ee4d88faa4f5254c54bc8311ba1abeb1a3e0db369b4b81fe69a18a6bb8e640972431bc979054753969cff44501a1a6ca924d6e8b) (k 7 22 0x136b1a732f48c7b27c8d4c5295dd7f50c7997ab67f92394a72a68f6594531cc6f56d29234ff536426a8b9a6cbf4e4ff9fa7654aee49adc94a9b37404979fe91a5280a6f270b2d0e464fa7290a7eb1a6e9dc351f))))))) (br 127 (br 132 (br 91 (k 4 7 0x136bb4051d4f4bf444c5) (k 7 22 0x3ea0a429aaa2a7ead93a4ca625cd9d3715cc35451b1dc3f8671ac9ecdd6515cbf20d469f972238ee474d14e47953cd51f0779a83f9169ecdd1b4052347e3a9da6213a178de932fcadcdca14fe5615c934fc9d20576a92a62c46927f1147495c7d1b4f50e27f2b5248ea7aa290757345393b96710a6a8de82a8a8ec8c992a473444932751f28d4e9b1068093728c83276468d94ec5)) (br 104 (br 141 (k 5 13 0x4753d485314f53b25662a39fa9093d51cbf8ea469d264c31f44f5474a49b4e63aa4a42a8a3ea1) (k 7 15 0x5511547284992ecd53244c67a3292a9d2469ba35292fd16619269e8e63693722ca747d3d50c009fc9b20d424c891a6c7358d764a565574a5a7ea98fe45cdca9a7ea3ac6a1a532b48c26e969186e45a4f1f24ea187f38ac646aeaab99294cf44c91a5556550d3d3a92b31106a3a52b2ac691a7a46c853b1d)) (br 97 (br 65 (k 3 5 0x234a119c771bcfd) (br 69 (k 6 13 0xbf48cfd4fc852aa9ca42cda3a88a0a9a8cb011d549446ce48e860c69a90a3cafc991fe57271bc2f6b18dc571f4a15863b370494f499415015dd1b54a52888ce77) (k 7 16 0x4b63a8d84f32ace3e8be2ce9392b908d66723b3746a8c23a13a9ace33982a74fc7744419c5f444e2358fa38aa28d8ca919fc5f04c6b13c3066e958fea8a223ca36773f55246d212155b4f54547527234534446f53a4c3b94e3f8a72fd469ba642869ba9a95a3521515551e546608544ce9ba4e8dcac4f49932a1))) (br 83 (br 142 (k 7 14 0x93a8b5356d4367c26d164ca8e26d5237cfc9ed2d1b4f54d56e4ea2a622cea9cf5314d49b919fa24f5348d3d4866e1369ed4c10e7b239fe1d1f0eeb390147d43459365b87d23555264a92752951d5b9f8bf5d) (k 7 16 0xa3a9a7f1b47cb7b6e42a3e9ba4e9196748cb749cce9fce5112a49ea6aa3a4eb198a7e92755c39878faf2b592747e22919d44c52d53d49459526090aa1a6a9489e9c443aba8d30f3f49cc52a636a682370eae8ae51a53355552d1849924e6928642305351a63f01)) (br 167 (k 6 21 0x714ed4358ebe324df1f3f5055cd1b48d53485465f90a4e8a1604fd4ed554fd1150c734599c90a2231aee8daae5fa8e772caaa98a82ae6a5a86888ceb725737) (br 76 (k 7 16 0x2472d274afa7ea994749d3f95953a19278fa471d54417d2d95a3f111438ec048d84f3788a41a8aa32ce2da2cbf2750e549352fc9d50d514a47f4ad3f5ce6e354b94dc9d4a4ee0e649a871d4456f5d2142bb1f445234fd3749d532de5b6b) (k 7 16 0x4ed272de1bac61f8dea489d9b96e41c14750714dca9a4a4f1f4fcd5444418b3aa6531944ac7f3786146906871352c5438ecdd469f828f12b7a22874d9723b91b5497e1631f4ed3f10603e3a648af5f518b65f88747d3a4ad2650d37672869da36499dc2349d1cd923e906a1a7e3b927372a48e92633add175d))))))) (br 130 (br 147 (br 149 (k 7 17 0x15f4dd111ec4351d354c54508b404feb88d24ea5a60a7a0bea9a867d20e8ea2d04235837d4f53722d3152cc14b5464b9373c9721548b25c8d1f4795495b4053d5e53720d4b5096288b0c1169351cc92c63a9ea7298a6a3ca2333) (br 134 (k 7 16 0x69286b38c30125d454e55f4dc9326b39515473d49d47493a9a364f93d5151d51e4648d2d1c55763d11a1a6ea72c2a294eb897e8ea5a2b31d29e86286729b8b651a86acc057155545214a1c74a94dc832b69f9eb0c57d262e9023caa6a8a6ab5906a1a46a3a2333) (k 7 20 0xb108bb5a52c32629ecbe0227c9328d929ca6f23445474cca1808d0e9ea3926c3aa224e829a85894254c053159c3f25d6b25d6716d7950d454d93a3cadea39eaa712e4c5294b57980ae228aa75d52d3268f4f13553d4b2a5315e6029cb0c51e633391a6e2a52352d954dd69515392fcf550533287473263b53))) (br 149 (br 163 (k 6 15 0x2a649c6cf54755f50d4554a6aa2a52588beb3aa63091ba198b4148c50e369aa8b4f2744b542a1b269a86e62a8b33) (br 155 (k 6 19 0x2822d8762b9623d85094cb199a5228d86319fd573e91a9ea9686a5e40a9eaea82a4a360b284a5e972fcbb52d3a58916a908b8db148348c32636a2aa6969624aa9ea5a5335) (k 7 16 0x2ef1b5154352d5726a8e90655d675258191a2258b0eceadaaea9b129aa629ca96a2a3a6295791c240c63cac2afd9e22a2a86a5a53412528d8a60459718aa32a6a6a198699c6d35514cba229ac2480c8d2e25ab7937235053951555b380ce968493a96c8d1b4cd55abd3d0d))) (br 145 (br 163 (k 6 16 0x9f54d514dc4d50d2957cf5314b70f3671635bd69a9abeb396ea8a8b4f3f4832ec2352f4c553a8a9e5b9fa7aabf33) (br 134 (k 4 7 0x51551525351e56b18cbb) (br 167 (k 7 18 0x11a5ca726d5323458a7b353f422c674d4c153a5ea98a75aece4d4fe2ea98acf4950c4d4d52f0108ab74dc0429d5bc814bd6b1e5164daa642a86339fa9d1fc4b1ad351f49f1e52eab9539b845cbc635b946c9) (k 7 16 0x3959d2d404153534d53eb594258b0d4b55cbb26abf9675fd57a4a3b09106b3ce4852c5afa4a96bf94254abeab9768eccc61d0c5453a509515da863b96e5494e474bb3f56d4ccb94f4c9a9ade2ee6b37)))) (k 7 14 0x9f2fc772a4c928654a6aaf887c3ab64fa9c1f546548a9a893a53d04a9cccc7a72bba7aa3a82b9957a1a6612ebeab33914747274b91b4791ac6f1f4a34bb249fa99534f02dd5d355dd474f85c8fe8b55d474d47d27d9230c933257751d4180a3b2f09eaaab2628c63bac547555655650d4ccbf1de3a9e91605351a2d334bc7d64a6b37)))) (br 126 (br 142 (br 143 (k 6 12 0x8eb29ba63332c625e6698a6ea3cd53b65c4592e9babe9d952a397f5d538c6399464b926228c232834a2c731946f096a325d2a36845a557150c934ed3ad1) (br 147 (k 6 16 0xa9d1d6728cc912e91982c3a992a1d48b26d4568a7eb394e99d0cb74d424c83688f5949529196754e6658cdc9f0b1aaa86308331ed4325c933054ead9354848d3058701) (k 7 21 0x17eafd0d5b4ed733249d9a91d53ba1a7e99d1c2aa8eb2a66c982b5482b4e9739f9629dcdc2a69d534caad2c296e95214a95d6625883ad4d394eca759e86a2842a8a328ff652567e99aaeb2a9aacad23aaa69d1bd79266955d4a72153f2c545163352a66f23))) (br 170 (k 0 0 0x0) (br 145 (br 141 (k 6 19 0x94d0ca1d0475544452a4c1234755455980972be9873f27ebea87212a6953453313fb08ea4d9a2c2ae693c3493cc416cdd35) (k 7 20 0x11a8fa6c934dca330c0fe60a4cb747d3abaa8a6184ebd52d21493514c15385f1d5463049d2e56229d2b472a5524eae6abac6a8bd49d2a4a71d551a3b1a51e4e5050a96971a288b5c96249d369a8a75acb926e3e4aa7c50471a3902378f558a3e4d9524aaec243274fd635454d4dac2b996e1c42e56db298a2293e9ac84b1a788692753c614698a8b116a90d2973054e51d214a5354c54f55d864fe8301)) (k 6 16 0x1164b926418ca9f97e4fc7cc35045194e2292685194c18092a262a0a14954fa66133aca8e9d27d929ac6d453d537)))) (br 128 (br 98 (k 6 15 0x19245a7f871fd2725c5b96261cbc5194f290a95ca628b4b53f91a8e9489712ea74fc7128ca98f86321d3f2de13350a329e5a9096f5d2375516d4b44591d3469) (br 170 (k 6 16 0x13b5063b4754454ca925cbf28d2d05f59cb724d5fc3a9d352a6a641a86abace9eb4a49a6b410a149a8ea5a424192e9688b9a982c38ec9d4f2e427a9db0c9b8ea92a89534f5498da7eb5a832f) (br 154 (br 132 (k 5 15 0x644526cea5aae4d96eb5b1659ec6a5cbd5727cb15356ba794f2356d3b434aba9a8ea729793f3f) (k 7 19 0x1735d54b61a5b974fc14aae3048bb5a7264a42a5a92988c6a08485515672eb5ac6a72e7419f89f87b5327cb5b0cbba7c8c25d72a5afa98a4e65e3a5d9829f8faa8a832f1c34bd4758cbb8ecad5d286aeca418cb4714c551519574da429f97e5c93e4fc2469f4ef0e5fa1d4f2e5294584990651a565fa1d32a39520a694ab74f5052e53e4e2cf631c49f4c51d2fc45ca4974854f1f)) (br 178 (k 7 23 0x27ab6a87473243296e4c90aa08c615f45a8e54a72aca14b7474a154475525430075ad43539773d9f91b57c652dd4130d4b1d44b96eb6986518fe9f9764fd832d50d51a7c8c29d77575574fe368eca48485da5cc11de9eaba7ea5a8e61a872d214a94e55191a5298a82a4a7b2f2a21254351d6796952a4a72a7a6294a5eae891cfc9751d2f4ed435863b1f) (br 174 (k 0 0 0x0) (br 157 (k 0 0 0x0) (br 66 (k 7 18 0x11b1411f4a78fca47f4ad2165494849e9eaca532328ea48eaa197254d05578dad695cf50924e5c962a393254cbcaca96afcfe7ab0aceb1a868f92d4fd1f2a569bca5631854cad6324664ab33f50d574a497a0822e36b1aaf4129f2a978a94f47f5d4a325e131d11b458fe4192651a42d29819ea86a48c6616d684a5a51d3f5ac97a0a730d) (k 6 15 0x24f3d4ad3f47cc95654d52d39504c14c50907a5194260a82b19922aa7ea692e5bcb41ba96a093d5064e459368f91f5396e23639aa6ada868b304a19fa131d)))))))) (br 132 (br 143 (k 6 14 0x12f48d3b55e1a3d8fa88a4653a6648e7f1d1974ba7e6acacbb13e307131d27c8522ca313f2343a2225b231cd1110eb690b1d1ed2e2473f53a6c95a723a96254a6607c9d4dcb12a6469da7e53b1467) (br 141 (k 7 18 0x4d463e6a3f90eb9a46aec75115c4d54acc54c4c38b65f9028884aeee3f9e4634fd3965d492c48761e6a30f3d4e53b8ea472f2a23a962439aa4ea1a2394eae8d2589164c8c35b4fc9d8ea7250a66919359dcdd4f) (br 145 (br 155 (k 6 24 0x28b512dcd12155f03ece69a419a295b5451a56f505494642cacb729d3fa293ac507525d3f5b4c522d525890e18ab88faa0a5e971fd52ce87f519064391631cad31152bb2c53f346a25b94f351a31d) (k 7 16 0x7ad9d7f15352efe4e6ceabd24ab8acdbd695057160d4b5266a5093b2b4b51d0fea29eaaf8754756e58e6aa884f8d64195365195515158b4b69262a573f09b27e6aa29ea62916198aa5d9363fa9a99cd49d4b4a0916f53152e4d4973380926ca15b94f4f)) (k 6 15 0x10a5157e3bcdd332ec9bcfd5d17c7d549aa4bc6f25c9354d3655c68a7a4196337265339ac7426c8325ca353dea8ea5a5483ca5cbb52d4f28e6abac44c5)))) (br 98 (k 0 0 0x0) (br 152 (k 0 0 0x0) (br 136 (br 143 (k 7 15 0x9eaa49b20cbb49d2b50491c749594349d3b8ea52a7a549392e5494e2749751d4b4853f19c3aa9e7ad5063a1ace4fd364cd762ed2ea38374fc6365d4f52d47484bb549414fd434ccc993d1541264951c4fa6497e3a8de8e8519024a9368720c08a56409628ec9d162574153c554cc9926d7608f275496321c9b3248322c671d5292ec9f4752e4754f35) (br 147 (br 149 (k 6 12 0x50c8128c975d44b9464abd42c3475458d5352d1163dcd4ff4126aaa9167aaf2b7a874f0b52e38946a59528ea82a7805ab7512c66a4752d6ab0c10a9a509aa619522a66b33) (k 7 17 0xa35849553d79252f512651dad1697a7ea492152682a78a7506864c8b7a2d2db5c354b4d52f4fc9ad05494185e61a94a7c553554f61d549aa4296a1a0fe9f4c82a61a94a9ea5a7d4320d8624d4e20d23534a99fd1d330a0a65471847d4cdea9693ac928630e1a4a8ea9aa7e5389da869fa5b7913b86b0c63ad8f5145c0a8f0d615594d6671d)) (br 141 (k 7 16 0x30f1d4ed4118d5d30c99cac9f48cc95453d50ca9524bf3ea7653a7e318a14a49ad453f48d861524e9d4969ab5158d2329d614fe821ab2b4fe67470a0a5d875249b498a397ec38c630a7d1d4a52d2c58691a672f06193ea0ac6ba9aa4dcaca796a7ea485392e9f3267b4f) (br 149 (br 163 (k 6 13 0x1834ccf518d4f4ed3f48c9f29e86986a68971bdea97d44d529e61ae6bbcb54127559aa9ea6ad0c504c396972b4ade28cf55cea294a9e99cd405f35436a29093a4d6664ce7ea9) (k 7 18 0x7ad454126d2eb4af25fabecd932aca4690a77674757752c4faea16cc32a4d525aa8aaa6aa6a67536ce25acb93abba667f35429946cda5e91a6c0c66aa6aa52f4f0c6aea9e99986b99431eb5119c6357d3d56c4dcccbbb0c47b393d4cd533f)) (k 6 15 0x1435045d9924fd3c9b4bc5ac45aa23c902a79ea82618bb474c3a1a8f3f5d4836a986a08dac6a8e9799226d2f22cc34cdeaa1975a68972dca7a2d248ea6661aa2a0896a9d33504c350e8f0d))))) (br 145 (br 147 (k 6 12 0x2cf3d485515254517ca762d53254a6ab25d6be59d7399aaf1d0d1b0aa29ea9265d53254f563d494fee631953a1a6747) (br 163 (k 7 16 0x5951b5d53b584953d5715370e68a92a6ac696a362767e3d4c64fe675f51499a7e3780b53e9ba16da31a56a92ec5cd376184fd34a75857dbc8c65d8bb999a2a0d449f94e4ca7a7aa8aa08de265764b8c6b72ea90976a6aca60aa29692b43) (br 143 (k 6 13 0xe25492a4d8aa4baec8d22ca75fd435d5415e4bba2aae31b3e1364367e7f1d2a29aaaeb69529d9414b8c64da7c68a832b) (k 7 21 0x55c429525892a4da6a9f4f47557d9b50cb73d6bea9ae6b19a299a36bfaae6654d5d6da6096d4aa8a4f533514d19a8295957355e8659e831d1414d952cb9a29e9639aa86bb16eb38aa9ed4468aaea0cac9a8bcadd6357cd7ccd9550463344ab9a2418c6a0946cacd63ab7a86a889fd051d5e4772a47d4f551274b14cd765465737)))) (br 91 (k 4 6 0x1524da2c974e9169a936994fc63) (br 147 (br 154 (k 5 11 0x585594dd67625714f456ec2acae2c4b0d3947c5191a60a7e45932d118258a7333) (br 172 (k 6 11 0x4eb448b1ec935e5390c6a193d9fa72854dc53e1e8e45926bcae224d9957e7a9bd545e499ba96224d169e9479fd1495) (k 7 20 0x4b954951853310a388864a9368f8d28b63c3894650a3ea29524692ac12c53d55d2b4dd77535532fe66ba92e42a3ea194e9d13a30b1aa19624a916992aa4292ac7c6d874fc0faa2b445b2fc6350c8361d5fb08ea9cad255485264a92c4b4c6c42b05869f92a0eb435382fa425faf32b4ed395b66747))) (br 143 (k 6 13 0x9ab45414ad3b284992a5652545066a95a7abca76504a75480f71a9da7ad1a1d149d0d1a19069da82a3cfc9a9524590a12d3b4dd439f93b33) (k 7 17 0x26625ebeaba4d594d409552a9a6aa1a824a982ab98d5a59555c60aa579235454d6674726ca0ab24ce8eb9a6f3f1a922e6a30cd156d5faca429ca829dae64d5bfafa72aba7ebab0f5b5654363c56d8765284952ab339b93f64c95265333449d554275595055757d75aa8c69fa7257d414e47d689d42347fc38fa49858d56669c92aa12bea1b0e9bcee8f1b))))))))))))))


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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1.H2 := by
  intro c p hlo hhi hc hr hb hs h3 h16
  have hp : p = 116 + 1 := by omega
  subst hp
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  ·
    exact one_case (by decide) part1 (fact_or (fact_or (redAt hr) (redAt (p := 117) (hq (118, 0) (by decide)))) (redAt (p := 133) (hq (134, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 121) hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 111) (hq (112, 1) (by decide)))) (blueAt (p := 112) (hq (113, 1) (by decide)))) (blueAt (p := 113) (hq (114, 1) (by decide)))) (blueAt (p := 103) (hq (104, 1) (by decide)))) (blueAt (p := 127) (hq (128, 1) (by decide)))) (blueAt (p := 109) (hq (110, 1) (by decide)))) (blueAt (p := 106) (hq (107, 1) (by decide)))) (blueAt (p := 130) (hq (131, 1) (by decide)))) (blueAt (p := 100) (hq (101, 1) (by decide)))) hs h3 h16
  ·
    exact one_case (by decide) part2 (fact_or (fact_or (fact_or (redAt hr) (redAt (p := 117) (hq (118, 0) (by decide)))) (redAt (p := 103) (hq (104, 0) (by decide)))) (redAt (p := 134) (hq (135, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 121) hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 111) (hq (112, 1) (by decide)))) (blueAt (p := 112) (hq (113, 1) (by decide)))) (blueAt (p := 113) (hq (114, 1) (by decide)))) (blueAt (p := 94) (hq (95, 1) (by decide)))) hs h3 h16
  ·
    exact one_case (by decide) part3 (fact_or (fact_or (fact_or (redAt hr) (redAt (p := 117) (hq (118, 0) (by decide)))) (redAt (p := 103) (hq (104, 0) (by decide)))) (redAt (p := 104) (hq (105, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 121) hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 111) (hq (112, 1) (by decide)))) (blueAt (p := 112) (hq (113, 1) (by decide)))) (blueAt (p := 113) (hq (114, 1) (by decide)))) (blueAt (p := 94) (hq (95, 1) (by decide)))) (blueAt (p := 134) (hq (135, 1) (by decide)))) hs h3 h16
  ·
    exact one_case (by decide) part4 (fact_or (fact_or (fact_or (redAt hr) (redAt (p := 117) (hq (118, 0) (by decide)))) (redAt (p := 106) (hq (107, 0) (by decide)))) (redAt (p := 135) (hq (136, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 121) hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 111) (hq (112, 1) (by decide)))) (blueAt (p := 112) (hq (113, 1) (by decide)))) (blueAt (p := 113) (hq (114, 1) (by decide)))) (blueAt (p := 103) (hq (104, 1) (by decide)))) (blueAt (p := 127) (hq (128, 1) (by decide)))) (blueAt (p := 109) (hq (110, 1) (by decide)))) (blueAt (p := 139) (hq (140, 1) (by decide)))) hs h3 h16
  ·
    exact one_case (by decide) part5 (fact_or (fact_or (fact_or (fact_or (redAt hr) (redAt (p := 117) (hq (118, 0) (by decide)))) (redAt (p := 103) (hq (104, 0) (by decide)))) (redAt (p := 94) (hq (95, 0) (by decide)))) (redAt (p := 101) (hq (102, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 121) hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 111) (hq (112, 1) (by decide)))) (blueAt (p := 112) (hq (113, 1) (by decide)))) (blueAt (p := 113) (hq (114, 1) (by decide)))) (blueAt (p := 125) (hq (126, 1) (by decide)))) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1.H2 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2.result
