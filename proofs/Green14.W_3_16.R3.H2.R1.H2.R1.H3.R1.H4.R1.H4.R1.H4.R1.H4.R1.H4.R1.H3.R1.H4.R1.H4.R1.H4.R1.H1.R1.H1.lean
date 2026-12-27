import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @ordinarybob. Symmetry-folding Central238 SIMD verifier adapted from
-- @bigdegenenergy / @GusEllerm / @wholien / Michael Siebert.

/-! Refutation of OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1.H1 (slice p = 117) for Van der Waerden W(3, 16)
on N = 238 via reflection-folding multi-lane unit propagation and lane splitting. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1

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
private theorem p1_0 : ClosedState 117 238 (0x30a000400000000000000000000000, 0x2400000000000000000000000000000) :=
  (br 95 (br 83 (br 65 (k 7 19 0x21c96aa347505294c48b08b4e4718e88794972ada421e49d4fd1b13c7f2d551a3c2c86cdd1155c8ea4219a363f9165aa737343616969ea8491da1a52c9a231f11d22d7742c7f5f61a7e90bad94588847d478e9024ca5b0d3f54956e8727) (br 41 (k 7 18 0x14f4c55f4a42869eb3a624ea528ea7eadc2c5290a50a9721275292061615b1b829394849d86a1227f0b52d09434fd1de3a96d0c8ea0a568ee43a7a85275452ca9fc75394a6165098ebbab688ccc9acdd57024c2d2d4d5332c408c24a129686cda5288b4f1f) (k 6 17 0x24e7547d39264ad2ad5b4452d23a08b8ea5b0d4e57752686588f61ad35475a32ac8ea64ad1dd394748b82d0d63424b11ee36ad88b5449d2653366d5b1c5298f89d8894243))) (br 133 (br 65 (k 7 21 0x1dd634253f51c6743d055052921c94a4e8fa221fd631e4ad17e1a87a42994f450e3eada0a43cc54d5556342561445714f5411de3a979fa556524764e86a743b87749d29474814e8d25c81e9a9528b4e4475215143cd6d51a396350d1197b0697) (k 7 17 0xc308c4d9ea0a409b2ad58d1f43cb1127438feb99628f9214355a5c82d64a1e994e51d1c475324adc9d2f42438ce52947d1d43cfe5695ea50458e2888c294a1c77359623f8f68497287a840cc998d68ea0a635ccfe5794918d0eada2287aa6474b947c87524c94bd0943c6349d169d14f47686b3a5e88a879719d5f5dc3b5454759d1147666b98b147511285863a947adaa697)) (br 88 (k 6 18 0x12b2655731c9722d1d17d392843aa5c994fd571f48128527959168fada8ec4493a3b0f4dcad256fd) (br 108 (k 7 18 0x155939169d17c9793e0e568fa66a992e23a923f91655cd4b72e47d13a4cab69987f274754bd1d2bc7d2a535958854d52e5bc44ad1534bd294c5650e2695b4b94e95a3e90a49c45cdd914e4ab4c51f8e9374e61a4cc3c49e3a4387149d06a488da0c7d2a4b74ca2245a9ead8504fe4590a4195243a929d1f47b26e9987a7256d2f05) (br 97 (k 0 0 0x0) (br 78 (k 7 22 0x4c51d5b48527e97ac664a82a3a3a599a32e6869bc6c54e228da6ea3a12a1a1a8ecad1d43cb722c6321e0aa7a5686a5ab6a6eada925ca6297c9c1cd2753e36ad93149ca99073d2156d52d4d0b39b9071d878f588a57293f416e7321d6d5963a16f1d2aca186ab65ca5e41623330f5475375953141ab69da521d53b56c713251b52529a1a5a978c8c74b54c52d5952f326671f) (k 5 11 0x429170d1c50f06e9a9eaa94cd115461254a22458f69999294a1e9921ea1))))))) (br 89 (br 93 (k 6 16 0xb3b263fa7b1d0e71142494bf50d50d3b4f53f8e94209d8ed1d3d1bd7f1de1290a924d622afcac4dd1d7ea9a948fe84a9e88a7f130ff0f) (br 83 (k 7 21 0x98a4294aca428690979ca529eaca67284a0aca4091a7a93242a0e0a58c6c9b9061029aabf7754c8d93a9e90c34fd09acf4b14354f4c49d8dc245848382a1258abeb1c4c46c444f66e93a264a9ea55a66426dab2af64ba6eaaa72a0aaea2cf4f54cc4bc4cd9444fd52c99c9ece4f56f1d) (br 88 (br 135 (k 4 12 0x4291a95972af92f3d45d1b44d5142495) (k 7 18 0x93c4509515354a54351d373f4254971b6227ea8694a8a9ea6a25c9d28c6f4f46b469320aafd4a53d516725906f2ac812fae6318ae19a76938de88aaf2b3d4694a92e4984b926a19465f4ed1b9b8853049d3652989c742cb1ba3a569f8e607f4a8da9ea7e4bcac9924e229ca5226a6e256a8c5d2950d272644d7e99c215faa6a920a69397c4bbf53b8ea9e12e8553d3f54d5f49e268d9eaad)) (br 108 (br 135 (k 6 14 0x14794a2e9da6ea9a9f412654b4ed3765d4793c15114853124e0452c8d25bd047154d654e84e9fd2e56cf42956e569568da271d) (k 7 17 0x1fc95194855944c802a64954f50699946a78831e4572bc7f256564ba73352dcad14349cab2f96e89a371d12e0818dd1d3d2dd274a47725cce4c8571dc388fe9cc5d2d5152944ccbab69ca2ea3c9c4ecf5061dc669ba1a9996e8b87f89a756d2acaf02aa317c9724e3b0521a51a7a4b92a4b53d25d512553595a8a8e96f11)) (br 78 (k 7 17 0x7fa3693a8e834ecb71fe9ba271d1514ed3f5c5fa89abaa3cad4f16e93a8ea99138ea9a68a570f4444b51156d2941abe5b9473fca51b5b4b92d4832148d87841a83054a4b93fe4e0ff11425374a543436562ae258fe39a1e7fa0c9da7e5b9c4329a465e4e7fcdd114ae3b3d2543d32e8296a938fd348aaaca627a8f29692a52aab514a440a848595a76594468ca4b9564aa4e9ea22b746cff4ae3b33) (k 6 18 0x288da8ce4b5264812162e96ace8ea4293a6e545faad99d3d0c64ba7a4ca362a9822364ea894aad2851113d5961e8b9fa689ea88a3a8d8a9c9c7f45d6525d5f55caf4762729)))))) (br 83 (br 137 (br 142 (k 7 16 0x1375cca9514ad294d11e4eaa693ab6d3541574b14467eaaa62b3c2d613d41eab6d5d5d625119fa8659d3f2a537a2a6296c7c46a5a8d94342d8f21ece54a7f333369bca4999fc4586c9e48bce93aa1896a29ea948feb7) (br 86 (k 7 14 0x52a4e7ec35394846d4c4a92a499b28c24aa4e3aaa258a8a54686abac723555390f24b97733267272be1a98c2cf50f29f9579c96e062c6c2e62a098d9391a9ba5a8d8871e4931dd2743463a1a8d4e4b75de6705) (br 93 (k 7 15 0x954447d102998faa2c445b47cd142cfd4a8d13d5327b0219b3234452a8fa1694a823e9dc5bd2931c66b3a3ea18ee7f0b52a6c2408ea2ca1238aee8f88fbd5674e5314b4773445b3f4863fa1c59d054a6164c9ea0d5fa9b95250cfe83) (k 7 17 0x30a34ab2b6a128fa5a8d0d91fca695246b1534810fe57a3e938db45345292e4545ea4aa62c2a8abaa3684a5a868a79ea5b96a4b94aa1ca50d3f49988290a7e94c2d734c537aa9d4918fe54a42939a2988abce53155423a7327486169ba5249dea3d63e83)))) (br 143 (br 136 (k 5 12 0x38a1c7f53d5b2553326499cd4ab2043a8ce45a123cb229f94b9192699c7527) (br 132 (k 6 19 0xd15447f3d531176a90414fcd12ec83a1ace5853d5755252c749346d5751d435b4b19c90aa0ad2ae9169face24ca3584854fd43575419ea92a8a62a7c2d5b) (br 133 (k 7 18 0x14520c3ca95452d48324e82b392352d459ea4e9cc353f574a3aca9fa73314a4b114641866d7b3645926c1a72589454e647352eea3b161ad7358495344a52ec872748b91aba52d45254752748b51ace48d731f4229463ca6aa38ef674e408a2d43418af28d2722d271d) (k 6 16 0x20d456cda34dd39286bb4cc61d4b1af068b585a5645375b5351e5414e56520e86cd89d99c74418ea9e8fa7aa8a2649d254a51f48120cf55d9161fd4b4ce3a1f55b23)))) (br 145 (br 155 (k 7 19 0x15146c4bb2aaca629494a7ace527514a911aad16f5ceb298ac23caa6a394a99aaf1d132bb08d4f49d55ca32b73aa3932a794a8e916b727b35345215e553534f549d3d4cc3cade3aa8abea7868a34812dca55691d485492dd3d3d545a395151cd93448120cad4f49d485770d2c40749db2ab24aa4212e8e5da663c8ce90a3cd95755066a29e56a66a094645d14f5535354861a57d472153f53d3582a52fd) (br 167 (k 7 21 0xa304629c354d31cb10f7094c4f517f86a62fd0425c8fa79085450fa81264952dc4ba961a9fa6227e45a3652c2d2d114ab2353d829ea1023c94a45aa30d415317e962ad4a5354445c68e1ed5350d414d61a948a17e8b98bc412b4774fc9d50ca38592d504a942e2255a7abb) (br 132 (k 5 11 0x3c96f1d65eaea6c2cbb57d2d4348e939474a6a0a1a68a9a5ca5b47) (k 7 17 0x2cb3f5dd2149d472b4bb57d295446854d52e42297658ea82b0c84955b5392d54da3aa298a529a85153928cea5bc749d545292ecb9aba930b4b48e89ad2d4565cd92ca46a835133c9d4b6ae2cb0b4b53d566be524ad1f56d49cd11d51d535214b47f25b3da3c349e90652a5225d4568e729f87f074951dc812657629298c2ca2aa48b4b4b749c8d4f55a49d8f4b54b594974c56151cb755e3b05)))) (br 141 (br 155 (k 6 12 0x4f5334e5491066cacb432855157cad53c9e95a41a6a1ac83a1b1ab394a8eb12bb8f65399943052c527) (br 167 (k 5 11 0x162ad1dc7f1ed413d5094a4aaae73d3370d4a4f53aa825590b2c46b51d331dd5a5344497) (br 161 (br 65 (k 6 18 0x4e4855567b1d57581525314852d2f72727f0961c8ec355120a84b0e90a6b47504aaac6b7a8ea0b0f2902fbba1aa387e078aecb90ec3ae70b) (k 7 19 0x2ca86a725088b2d5a22090eab57c7fa0a938da54aa2ad065d31b2a66acc74ad5edfe5aa73395650d22d5342d09485314d4b2d04b14a6be2bea391d73c3aee475472b494a5a40ae69888522ca54b5551e63a4f54756bfc5b68e40b02bb9170d1359ea72a8a6240c2556531dc97)) (k 6 17 0x27349474972ad114f4f54341eb352a55f62dc34b53d298774758c7f4d6be5895a8e952d1a164bae63ba629ea23330ab29cfd2727a5b5272a50b5267ec9a6249ac6545492a5655551d42e8e83)))) (br 147 (k 7 17 0x2caeeb091651a8641ce5471474f14645a7aad063ccca39ca8e51c7b1dd069ba7b3548462d4619926c9aa61d84d67294a62aaa0c9351c3309753ada661aca32b69f0b27a8698eab8f2834e4934b4f5c1a5225337a98d6a38a391caba8f0d3fca0ce4954b537a1967274ff99c7454cf54cd2d86a92ada82a7a7f11) (br 122 (k 0 0 0x0) (br 155 (k 6 21 0x50d9d5a44b11a83274972546ca4c81126b128cadb2952b09762f76362c5315353255395ad43a39359ea524e6671d) (br 133 (br 142 (k 6 19 0x51c9faca1a5472b48b0ed659ea0ca324d3343451d2d536dc972bc8b58e6a9eb1e64672aaa5299a8ec384bccd734f57950529424b8afeb2b0ab690e5bce4afab81e4ad20531b2a7283255874ce7f43) (k 7 15 0xada5b0e50a4c7f12c6b0ea50a1a8322d5554d5f4c5454d67a7ea92a3cfc9ca6657a629fa96a2a6b4330f434cca69f93250a964b8ad5197657d3c57d3f9e8f24baa627aa99a3574cd2154417cfcff4e686102bb22c974e505a7ca40eb2125cbb4ce7a86c4567)) (k 6 18 0x4d67b1d5255b4a5534854f4cc4e414c8db995a45ab2c0aaabc953655167a94aa699cfd475ee3b4324ca3))))))))) (br 137 (br 91 (br 86 (k 6 18 0x11a0e65ca3a98a92b9a86979ad172317caf12c11a4595f4f45d314bcd6bba5e3a578f2b0aaaaea923695297a8298a8a4ca5a52b64c72464394225ab6af866bb) (k 7 22 0x55d334bd5f4dd5b4a46f5d9ea815849921c9723482c3c8882f94d4534a2284a1e82a62999dca54746556c97a46a1a628e9fcaf21d764b9164e50d2747f4cd274bd314448b187aba7e2f91a3fc750925e167aa54d909d42d3148d092a4f53aa1eb9)) (br 87 (k 7 15 0x5a9c4a522c85324fd4248ea72439762f9170b0c2abc2d435552d4bd3725e3a959b2222712c5654750b1ac875da54a908baae8ea7e8f9ae16468a6a989c91b1d4b5314bdb2204792655f1ac875dab44ea169895223992b9) (br 93 (k 7 22 0x24d0d4fd215752d4c43d8af1113b4157d2f4743790ea78beb3895077508ae4a95a52932bfa0c68a0a52aeebf8ee9357c2b6462fa1ea217c47adbf4348a2a0a2294a3a2f8ae3da0c93485534cd093b89ca8288a92c4d5d5559d312233f4a5214cc9f97d0ea7962afc2c3c9ea87926328a6508e2849063d88e888ae97a3a5293aa9123a8a864c90625ea13b86e238ae879523790e82abe7f) (k 6 16 0x2a6b2916b1b2f292356147d427ea4d2b4747e91a4590a8e932328fa498c654ac4b9035cb5fa329823690aad)))) (br 143 (br 135 (k 6 16 0x834e5454a5a385a4e9bae654803345372b5515cd232e67a9595149e1aa314256a6e21c775c5574f529504a98ea4286aec6756c5468eb5ace41a52ada9eab) (br 133 (k 7 19 0xc4438ff454e51d4c52f3b8872fa128894758a545055ab68e2a78fe68a6403a753d27a90a7e94a84a90ad1f49547509a1ace29a4ead87750d5ba58569178356d4315d3951d06114bb9dccf22c56a8e42a1d0991a8c07f5751c875dab697a4c6b14b3b8be3d9168bb3649871b9aeeaf) (br 132 (k 7 15 0x1411dcaf28d931055d4b48553d114f495a7aae89ca22a2a769edccfe97a47514745667aadb229ca9255a8e63aaf65234b14b64657b124f65e07528c8b2c4c66391aa5a563a1ac8322cc7a0d0c9ea5697a7e8897691a2ea4a62a096252a3aa9) (br 136 (k 6 18 0x954fd291f53d2bc9d1ed412852352d214a4875253d55cb15198e99cacab14240a7a498eebbaae9795243a82bb156958ee5195e9193b1d) (k 7 17 0x1394cc4b5395d6b2bbb2699d454927a3fa820535265a9ed1d45a1a565055a25aa0a6e5f1dd332b46b46917232b5375cd6f55c493653d6943fd2d650fe68d149d32733a1c74a8a8a5de72a78ee20d9b9593751d2b5d9a1515338e8bba3aad9c53768848cfe9ea8c8b2bccf1acc75ccd451d4611668a8e3acda666395abb94327))))) (br 149 (br 65 (k 7 20 0x7facf434d5394bc8ec252143d11096a11eca0a3a3dab61fcff2548d283354744f54721e1aa4a729ba827fc9c939fe9ca8343678799ca5aa283d9aaab0d50d3d4c51d48511505b294a8ca924ec730cfd123a3aae4dd5731d0d8e986909429fa5e645354fd633653d7f95223a951dcc7284a956d4184a5225ea1506225461ebb) (k 7 18 0xad2853756cfd4247b2a54314268b3cd927463a1a849b2bf99e3c9ec7f4a9375095256aed27176c34ec9d438be3d91d4ba4284a22ada6e5495ab9a2e61abcb91116ca4284a2e0ea56a3ad95192e6190e50a666384452ea9a1e3da548731ca167a527e838a6a3fc353b4a52f13518d2f1fd1d4a903115050943d7677)) (br 88 (k 0 0 0x0) (br 136 (k 0 0 0x0) (br 65 (br 161 (br 133 (k 7 17 0x4845d87e52a6a4a8b73f22d8f3fd7325e56a5ca3bfaeeb5ae6ad8ad19c9925e42ae942b49824ea12b1aa22b6374713f61d0d8ea8297d9c1354bdbc85274eea3b2ebfb02a0a120eb35505234e63a2b87ea85519497357) (k 7 24 0x2b43459e56a7e63274850cc8b28ca925ca395a96a971d49d7723429b660a6198ea097323484a8a42282bb25eae3f9613445f4b5575fd214768e9e89198e4caeecf2b4d930e4e9ac345dcbc939569fa526198eff0a9a3a823b9fe4ba6aadc240c63fa7a82952c3b6541a3a7eb78ae37a126192f1b)) (k 7 20 0x2695a31977514c4975146791a82cd4a9484284a32949d255768ea0a2566a90a7efd4a446855234a8bf4714d5464994ad111aa131cb96798656a5254c5c2b52951ab6178d64998626a548debb30ca34a63a28cbb33e42ff11d65c7751a4727127235452eca9518ce4bc3d1b)) (k 7 20 0x4144753aa19fe9090a4b98f3346caf4a458d235195e1a31d7fa6661a3682b64918663992625d4a9c92a63895578755b8a55c93250b3c234b7514991ccd1678c693893255464292f0f12a3e91d434753d56e348557ea5ea99b2518e6950234aa8294a7a9d91a42619269695ebb))))))))))

set_option maxHeartbeats 0 in
private theorem p1_1 : ClosedState 117 238 (0x30a000000000000000000000000000, 0x2400000400000000000000000000000) :=
  (br 122 (br 104 (br 93 (k 6 24 0x4de56b694e9927551585675dc952452b54c5f1dc9328d774dcaf59ca72fcb37ec751f53c578b1a563c9d5324cd3a44adaa0aa30d284a92d53f13ab8a3e3f9524f932a0ab65096aa887f94c4d09) (br 90 (k 6 20 0x13744d173651f4ec1274d29e2a38a8203a91aba4fd061aaca7254a953146c712192e4293e28a7224a9a4994227d2f45d364891324cd22ca969f8aa8fa7b29) (br 145 (k 0 0 0x0) (br 95 (k 6 14 0x24e9ec6d6547d2d5447d1563e95e52966318a720c794ec74fe4590e539068da3eb294e41b06aba3e9ea87278ec554128450bf4a914b09) (k 7 21 0x95aa2539271545d35424fd2849f54c454fd27ca74c8fe4888db64fd9a9529e895a8e4f943293f50d93a2eb99fab3a7e99a764da4a1fe26539531d2828693e994ea9a8484ec9c93c755152d0d4fc1a62690a2a8ea7f170ce8aa6d3b10b35424a952899aca4493250aa28bc35090b71346acc75))))) (br 103 (br 92 (br 136 (k 6 15 0x20ca4a54852753d5066626a97a9aa0d45061fd3e57cac4ac771e66a4ad364595f1f122aa93f2729cb725723) (br 138 (k 6 16 0x2ec8f26d552c54527c99a3e3894aaaa924daec992bd7731c8b26d63555674ce865b94f5949c5893e5796e4da925594f4d) (k 7 19 0x4bd2b235474955f4ed532dca726a5da569cc8d3d2a24d9223aa5a92a8a9e97697c7c4694a4c8f6579369983fa6d53132af9594e4f852a8f535c4832728d264b727e4e27d2b4f496a6e9ea6735177431767f13f272de464d6a33764d832ad331fc6759d2347c274a1296a24ca472b525472bcb749e2f0d))) (br 88 (br 83 (k 5 14 0x1531162562a8cd35294f5474b4452569ea4a2233c8d3322284a8ea8a531f1fa9f) (k 7 21 0x2c69b91a4fc55274255b246ada56a38d64594a42a865955e9aa4e575462ed431f274b73f4235594cd3f505350e694a671d55497205237ec5d519b93ea4a12888ce48ca49fd192357f28c94a3a4ecdcc7958a34b51d4a5234dc84a34b6cd49d8fa3d5323296a7e94a8a4aafe99a829ea5ea9a868e91d8fac656c8d23ca51f4af2749710c9518d490632754d439593e9b)) (k 6 20 0x27d1d294a741486a9e9b9dd0d4b5472645919e46908a78aa5e9da2eb724d3323c8347c719a9429d912a8a5231a4a908d28e94aafa2a5ba82bb46485))) (br 95 (br 143 (k 7 20 0x9ba7648d0c831ec9b49d9b47533484bb2448722c9b4e4793aaa2579512ed4a3e94349d731fd3d295358ea825ac34a12a42ec91a1b06419369ca32b68fa53c244e9332a49d5db069da824096297a4e106a92bc718ec4529) (br 93 (k 0 0 0x0) (br 147 (k 7 21 0x9d4951d27469504994dc8356d396c8419234756d395a94a56c152f464fd4445349d1e52d1f5323a95a45a3a528fe5ca2286c54a3a2a94a22544ad47541275119987b21d7756d494d5110fc8b41a9ca3a7a123492b435cdc9b28f1d4bcb91ee2a53a66a0a6a47622b1) (k 7 23 0x28e8e9063b9229ba3a855955168c6f4dd529c92e5a93256c145c9529c95e8ecd4a50a9d1c776cca52f253114650925a9da224ba5e8ca6e8e95b151331cd4f444a954d2948a5a8ea7e2b82ca7abd8e63ea9e96a5e4ba529aa3a7f2a68e56a6eb123256a225588eaa535294ad435154a47f4653729ac6c5a125cd37204a5264ab465154a5471fd06a7)))) (br 97 (br 89 (k 7 20 0x83464b53f4a94cd672c48d1631d0894295e988f25b952ad1176ca3a9a9fa548468c63fa5d3b57c9923d49294b9284895895b2b1b55f524b9544591bdb25aa9e4493e8c9294b942469525684b99c2f2a4592b51953d6251d271b) (br 71 (k 7 22 0x51364712ed3b4a42647f28d721d8e25da535f0212e51d59d629190692a1a6ccd4998e241a4b193f48722a99972afa92ad5356b214d94b5214355d2bd1b24d331628d29b29295554762a828e29acdc31d371d562929b28295b4f) (k 7 19 0x21ca92349f1b25491a43a843f8aea1a2e42ae54910ead1296c9763fa927e95a5ca6a23aa6946ad4ad192d4265128cb653d284971b33315a9315a38a3295926bb4a5359b9dd375750d26551504a11431756d2d27c7f82a6a5c83fa2e993f4b536489123a19faa524c3cc74978aa220be52445194253505751d09548fe8ca6b2326a548af3724d7683))) (br 99 (br 92 (k 6 20 0x4ac9b1b48557d3395a3e5ba6e89a865ac54ad51d411853527aa8a962366688a6eb1a128995aa70a94fa863195aa0aec0cd132dc8b4a9424690a11a952456318d1e4b45f23cbb5687f4f94eb1) (br 86 (k 7 21 0x4347559d2b465334388ea591655c75454c53b1272268fa4e46a249b4cd2d2463b150ea8aa8ea9ac64fe664f956a70ba5baec089a8a93132aa8aa0a5a5be6ea1a9e9fa9296a82c1a8a4763eadc4d165d8baa2ac79ad5f227332ec9bc7c7ed054552d4f4ed4947a4e1cc8f54c892147d11d3e5581b4cd4b2ad4eb107952666459565da7698a2f05) (br 90 (k 6 15 0x26ca753d13594912851f1b53d174a92dc632ad29535769392749816caca949e3e58c9f20d3d2ad4f112728aa8e4b93e48a9a58d4e8d095498be5b8954b9564f89f508fd53ac449a66899768ba7705) (br 59 (k 0 0 0x0) (br 88 (br 83 (k 5 10 0x11d465833f53399a52a8a824fc4d3551d0922684c7cab) (k 7 16 0x99a5aa78a2a197697a76951f56310c9f23aae92d4cd4525b5124c9f2ed2a5448d4752d45d493e94547652a6c4c5c4bb4a9523da6623a488fa6b49a9655c7c3a96e1e8fa5d9294f5474ed3e9ba3e4695649916a123a4de524fd513f446aaa54a6aa8cde2e2271727d35475292a28aa833358d3b57e569e82a63a4594248c5d4b5052924cbb63e3e8f)) (k 6 17 0x44cf29fa5ea7a8aa8a664955189c7c7d425473f54d4148f889a671f8eaaaa3aa284ac6a727c226a1c753151d353a951829fabb)))))) (br 93 (br 143 (k 7 21 0xcdad4932c4a54a52d434ad06952aaeb89092b5371a6824dd624ee3a89a534300f58aba968ee8ea2294c642750e47932999ed5b4ad5788aae9ea66b9cfd5d52d6128d438eace499569d94aa39629ba62a9132a3a56489ec6f2ad3b5c95ea19268c9521d63a348faa094a9496335) (br 137 (k 7 16 0x1f52d49452a865c49d9bc55392a5410b8aa58992a46a0a5a348ff05a8ade7e498ee43aae55e56afa824c83f932a490e3aa1aa755e6658a4291c4455d43548e2a09592a53f50d199996e4dcb750c791c62a3fc745284ea9a6d165495a87d58a42598ff29) (br 149 (k 7 19 0x2a6993f4ad1fa2e543545535fcafa391eb11fa2fd9d371066ca8e9bca42b4b11a5714a5fa9fc7491a8a96ac4a92555d4cc779b90eaca3a9fc64a3cd5412829e89ba64a520c7d21d419aa322b63b0d1232cc8350553a390e3bc24af8a9967875cd4b20c9957d23aba32508ff11) (k 7 24 0x56972a74c96b0d1a5291294f5735054f11294b14245bcf4952b54755d53828d29aa8252a3a9c8e290a66475214d53d7ea520ea4ca53654753d5357320d451e48f2e62a4a5358c8fd4d4a958cdc8714a8aab2a0a52a69691c5352e57f3f5411bd714a4a12a49929a4cade98a829ea0a9ca5290a5a8ed1c9ecfc2b8df374196343)))) (k 7 17 0x20e4a99ae290c5ca748c910955690a9e8ca1065396259a774d23c9b2557d5954a1ad36d34b1255855951a90c55351a352d2b91a724d84da469f22d1f2ad1751d432dd379ca969996e93a2e2aa5a3caa2b490a8d9a93a59a270d))))))) (br 126 (br 100 (br 95 (k 7 21 0x1950895296242ca49b4dc99245532253557953a495b151a47d5052d28e9b831ca54b4dd895349d585554d569aba662c65ab98ff1d1628a9a2a4a43275944854a9e8634a51d4fd5eb3a6614b2126d4f274774bd4560d291be9293c2cab) (br 137 (br 93 (k 5 12 0x26491484755243ecdd235051d478d21dd1243a74c709321da2a0ac2aca72b52c4a5) (br 88 (k 5 12 0x15f1654120495a3d234b49f1f52725e8ea2e85926ad4cc46a5aa28fa5a95a528ea9b) (k 7 18 0xa4a9e52a4282a727725ea0a4d2d1174294a828ea55d435262a4ea4e4be5a22e834e5269b4dc95a6e689124357d71534a6d044dc75494b65e9ca4282a2e29f21515514541da728b8fb2f2761692abc9fa6e9793255c6d4862aada9282a2ec709d505174b51d4bc993b91e278ce498a69390f330ea535498aa7ea0a4a1a52b4fc8745d41998fab5))) (br 77 (k 7 20 0x55d2145d494b48aa3a43a5b01117a484341ab62fa66938de4bae633c54ea53d2b21d1722e6956d3ab52247f33c1a62e4fa3a44a7a8aaa680aacb107f85e2fa56218ceb3d0cc644ab629ae6519569fa2eaf0aba4f494b52f4ce2e58a0293) (br 71 (k 7 22 0x57c74ad4854926b254d485475555349731e2aa5a929699e94a6641c5c8a92e639328295a99a7e90a2f23404809124f98e4e885475152447d2749f5884fa3aa0ac2a590696a75212645b5d91718c6b30c5b25d392ed5f2b53c94a4658ace57c2cab) (br 65 (k 6 15 0x10b2b48d30cff1564baae61a6a855252149c80cb6868ea729ea6a94976ada9aa490196a2e61cac1bc852b6ae93a42a4a2e96cdc93) (k 7 21 0x10e3fa6e4c8f64692e4fa252d45cc730c27e02a493a8b962ada6e4ba4699ab42155eab85695ea2a92a3b792e3592602d9e638a35da668083fd2fa19468babc631cd23296ba368ea2c90251a8290a96b9aec9f31c972764ec9bd152150d555262a9eab5331fe56772ad0b)))))) (br 104 (br 142 (k 6 17 0x9b29d3b4ad253fd064f9525791e1ec8151d334b66e4992324298c54a94cd2d899564b54ebb49c8d2765c62a9594ea29769fa5a57acc3ba4e3a94eb28a2558d2bf) (k 7 20 0x8990a98a169d5146904ac4e5e9da46a3a1a8ba4e5fa160934b4fa50aec77262b326cbf29e9a42c2d1744c9f2cd2b2b4bb194694c5515153ba0a653d2d42bd0d3fd2142c935d8ee42d7e9394e0152b42aca8b9555992349d395552545d432ad2b4ec4a9565493249aec8b484b2afceaa4cd44895a92a2e2e8e24b93a448a742d3d49d2627ca749d3f0869292f352450a8c91759a569da5a5099e8d)) (br 103 (k 7 21 0x58caf27ca1a9ca348c8f4ed33294bb2dc475635548958497255298e922a7a7a854cc99aaab1ab694a7aa79032d4e66e858b0952b1aaf1d4a49f56d4f4f527091d8527465552563a4fcb50b53a025784ba2eaf4049f29536b11dc83) (br 95 (k 7 20 0x12f26d4a43ae6618f60c63da6e44abd62a495b151a52d504b8a5226eb12b55e34a663f84eac48720c71968ef1d2844755e96c644753a949629aaea508ce45a7e8c92996a424d69327435651529ea0a349325aa52295432452751d0d595215cd429888ed0d354c5474bd0156d7329d5e1719494a9118c93a0cbb555390aaad4847f2a6930b) (br 97 (k 7 26 0x3ba66a0942adab53525c1a8ee5d92b56a0a5290e398c4851b47948481234a94fc8b4052745d4234a5a832c47f27e7fa1650a0a8b84d555216b6a294a9e95f17e2a2be3a0c6032b42d235b562418e292a3c9313349c7928529295251c4a94984ae2ea7a14ad4f51549ca558a02b3) (br 93 (br 88 (k 7 16 0x34a555b404af4dc7b4b4a14f4ad0751fcb52265e85a46a68952d565274472950b50a8256c4d4f4ee668aac68aa3a2f96d2d918de2b5461353a57542475265787548e2685a3c19c6f1fcb64994289accab) (br 84 (k 5 12 0x11380a0a9ea8eaf1d43792655a969d42ca748c92a8533) (br 86 (k 7 16 0x1534bc8750d0b4ecff48d4b4dceea394253a4257a76599fea54ac18f1348d2da2a924e8533fd2352aaa5596a9dd044dd4156d332bf2d2848389a969d85449d4c533ab9dc674b53b919ff05048a46a5a6697cec9d3b9134bd474ed26559374ad1944d019683b8be35a24815dc8f4bd5f1d) (k 7 21 0x1064350b10c7d21c83918a6a70ba9527c2555d82a82a6c4d2f4acb38593eafab6a0a96a396652a6ab0a7aa7a4a94a5697d244a9673b069959fe82a6426e8920d2f4654d89a7659a4c3aaceada6ea1a5e5993989a568ca1a154a51a49f2dc952cd32a1)))) (k 7 21 0xa124c754149f11955d0a5092693a92a7435132a2aa8ee9da5655d131523a82a6ea487315445a1495ced498a84b6ae98a7ea0a96a394e9bc754957cab266029e942ad1fc47c5d154ec9f95a9e06e462fa3ab18863192693a864753748d5130f1524e932854e80aa613e935147522f2d50496a5e50a72a69330125eabae693a571589ac412811c75355cd498091a9e9628c8fe509269da2ea9))))))) (br 130 (br 95 (br 133 (k 7 26 0x13b332bc77053a1b4e5fd8154d0ac6942aeaa34715b4f1dd394fd3d1be6645986419739ab0f1b15f3143c42828e4e8c68730d6d428d264d94b79e8ee87a629c94b1d2aa9ea7260a3a52a62a4976809335399241a1f290569233356d3f51d534a50f50a8264a7231a6327) (br 135 (k 6 17 0x1ed77294c93053b16531424b990e6494a7f434ad03a94a8592a1226ed98e97650a22a2a7698aa515024454253b245154c56b4e94a508f65c63a8695ab72ee9b15b6ca2a45a629e9379d96e8890f27) (br 93 (k 0 0 0x0) (br 147 (k 7 17 0x1a52930d3d324ad4dd3a6191244a2ab3ccd8354c833b942ad88e9aca11a56b26c54a0d5b53d5c7f252b0a6ea8a72a9ab6a3a4a54a6a9fcec7b13d568f6619932d44411253c74994dd794cd5b1d48354a1a24542504a716992a1a53a529ba66b8c748eaaa378eaa38e2ada44a0a0c994ea7220d3926cc32756ad9) (k 7 19 0x149274a5424489066ca7e9caaa96a3a60d0cc914b434cd41264c94747d1eca5a3ae64cca566c7d2669e3b867539864b9fc277474e56a6494a969833506b9fa664180e63aa09068542535a389d9ba224b80dc75115249122c9d4d4b523a751f483106812654ea90534055f1b50ea89666192e41932ad))))) (br 100 (br 77 (k 7 24 0x24c8ba264c8ea92a4ea6a2212534d25172952949c7520c7b12b1121d3a4493e2669d4a5394d49f4f45f49ad51d2052d1318b933a1a9e4993ea9a1eab0954e9124b90a43a8c23b3327d4f0eb314fd3956eae9e885a491d49d5f45e5a44d274b53347493a3a2fa971721d26ad55e164fa229ca3a8a946a988667912aea7a9aa96bb8ce9face7f8a649a2eaf) (k 7 23 0x31a6743304c724c4b62aacb56b398e94a67271acaf33d172ec93cd44b4892653d5d92e61d0cc68d95a518fe38ab650d2d4fd351fccf9395747567575354c52946e1649a2e834449f12e61a5260a7aafa6a4e95e56855e529ca3698b0cc1252af59e1625280cd565274ad9ba3a639768f0e215794a7e98c2d371c55e3a8ad63a661dd5f4fcaf17d874a57713)) (br 96 (br 137 (br 148 (k 5 9 0x1014dc8343c752da4ce3a4debaa9d5c8eabcbb61432a869c9763aa4f2d) (k 7 20 0x2cd1d18e9b94293912af8ea9316c5bd34851a4c756419c74b316e665793f8daa64f89bc6d4d516720874d8fe5993ea6a9e5ba8a4ad7cb0c74a8abe9bd4e5a254a92bc9d1a6630148c5791e4fa7e91aee1429695e4090e8ea662ca548956d6e848febb28a54d5745c5f61c831072749a465b899936b70ada2a724ec9d172ed4255d5f0b)) (br 89 (k 7 20 0x1378dd454750cb74c52d57c1748d51e7696a632713b8e95a0ef1746d0d4d5254f527499433324a8e8839b9365ba6b292bc4fac2a58ae579269da763793aaf9125095eb9a342aa4c378e6b9ac2ff9b89dd9c21b51469273761d4b3ba523385493b25565394ed454c55f4a61e4d9295ba6b010ae4f88e34a86338eebb) (br 77 (k 6 16 0x2acc780a828e93f254a49306b276aea996e33a5a448772852d54d87a1a9e94c9d4fab93ac796eb190eb2a8633a62b9a3b0b2aeb996ea7a3b0f2bc224a192aca9895a93a5a9996f17) (k 7 18 0x77284714d4a92150b30eaea6a524b68f231011a459204a54a68e61a16b98ef1b49c2550f4056e618cf2d56119cc74991aa6c05534a4814f4b745c6757a6a2c825535544c35bc8d762355a14b0156cbb43ccf4d4c745d073727c8795a6193a23691a52a143cad3b95eaf98e2be52ada56a3a63a468d27414501294c78ea764195aa9126a5a3aaf2ed2922e8dcd50f9ba168f)))) (br 103 (k 7 17 0x93529464e8f6a717d171ad0b26c46942a295e42ca5475254050f4d84753b23285011ed4e35adc9f20c2853743d3352a7aad9fe35aec8523c1c6463ca9288a02639fe85a3650d5e53d012bd5b27d0b45d3652855478535da1ea9) (br 99 (k 7 21 0x11d2473d5553110d332092a178a64da3a4991d89a9c4cdfe98c05174ecbb252a393149c934cd3711aa79432344d4e8b85f49d3b4cd138a8a94d4ff264635dad52d0774cd1a4597650a2a2647726ca127c7554ee641a6e475522dc048d26f1548c254913b952adaa6bb89a76082a3a7b2d4cca14ee4e7fa2ead) (br 77 (k 0 0 0x0) (br 93 (br 86 (k 7 21 0x2e635a86a8cdc23284c34b4ee43956b720ca923d5323a9993a3c91ebba7e919420f2489dcaf21d5b57ca15b907132cc1de2659c3c49bfc04641aa723a1a66508e633abe9fa624995e4782b34323c735149d91aaaa69dc935053357caf4c53f89a1f0b) (br 90 (k 7 15 0x19c7b2449f20d3b4446918d3504493b3721d6e12b373193e770532249f92a524393ab0bfc59c3c0f68956c5d2449f0a9224594c4f64fa54995b8d3136357f4d55f51e4698a8249a7216d5f48d394c6269fa529ea1f0b) (k 7 21 0x4cc9aa5a2e8da4494e3fab23ea652507d475294dd4154d3b4ce8687ab67f89cc75254a5334dd611fd5f899132247f4d5293fd4e59a953d1125390e2a6a0ada368faa6a633f57d454dc509273389859a27254ee1e858d92cd374ec8f20ca342d4329e3a9a895276463035d55e7f252456d634ff5654d505455254b48d0f4ed35888a148d112ce7aa9))) (br 71 (k 4 9 0x1359ba9e92a3aa52850b15e85ab487) (br 89 (k 6 15 0x4194aa4a6aa5a8a989325bc05112154f1224c93e338f222e914e54f27c4fc6c8940449e6eb9c754a4bb6425c93448d65090a4c95246a2a11a934893eb508d8a96e2a602ad) (k 7 17 0x49dc5418eaa248a1aa54a501554994ec235b280926a1036a24938aa9280ab5351454e493595154a5312453d5aa6e5aa4a42aaa528fe45b649724d3154a2224eb094a4690ad90ee86acf0b4054215785a2aada4f434b4935693e83)))))))))) (br 134 (br 136 (br 90 (k 7 17 0x54545aa93e8d93b2731c63c8d1345c49a27330169063da6ca30ea3d92a9f2cc4d532a6ab25c93e51a7ac3132bf44db263cac4d4bf15d1721cc748e564995657946a2a271f091539574f5ce46a5ab6319668c97e92a6a26b5720d5b958ce1353a9ed5721c991334156d2b2ae3ebb) (k 7 20 0xa726cb31d47749c8593e8f91e4191f4ad0b5fa264aa74c32349e92299a3e5f932a08d249d89505574f553264b32fe5619e7544c994fd353358d535646b56d1314d2d555254ac9919cbf5d85dcccab46d5f4b48345d352cd2717685a4f1f12744db267a2e8fa669b0cf3648f284a36b4f633d3e91ab25daa72b2dd2a4d51b48cb749d1747d1314e4fb1d2542cb346986b9)) (br 142 (br 108 (k 6 24 0x93a7a34ab255a56a1afcd15c555093afc715b9064f94647a3e89a5675166168d9568ca1e9194657a268b9665ba569b94e49a4e4f90a4dab48d4d4c3) (br 104 (k 7 18 0x2e72559ccd3d33d0b1d4283334f5591f5614e5454d6aea3a1ebb14abf4ac9352a329aa4ea2a8e2fac289a7a9b95a2b57653893a6aa3c947b1ccab4f5376547d5f9471f05318c972ad174ac8f24ca344cb3529769e93623695c953d4dd1342d3aaf) (br 96 (br 143 (k 7 17 0x4e99e95a160ce863fa2ea5a8e5a50b5d94342d7e9ca4ea54f4449454e5414f5364093a2554750c774dd765f94aad1618ba7a67837a1d3d2fd4ba1a5604e26af09ba0a72a395a9e89b31d4722cad17cbf4f686a29395152322d3d9aa32ab) (k 7 18 0x5a53723d4552d0f26d1742d195bac2a090a4794a43cb71ad1749d9e5593ea38cf2ae7a56a26274b35348f27cad4f57628a67afa9aa8eaead2a6cacb78089f85d5c4cd0144c9f51d4a9e95a5da3254e1693956931439599e8c96e4da1689a2eaf)) (k 7 23 0x1dd4d4cc91a96b0ace57a7aa3927a350d23275675853d504a58fc2d0f0a1c7d3385afcab45d372cc4392226e81534911e4af585635da5699aaa59a2f1923e4eaa6459672705599b0e9ea02a295ea39568badc9b2348991e1f916a090a10a4192289a9a8d539362ae024f9765bb1c85a2e91a4ec3)))) (br 154 (br 82 (br 143 (k 7 19 0x2374726d011e54953d574cc99d45392a29ca36a3a5699b3c9bb452328caf24c9992646ab639a4655932419724d94695ad421caf2acbf53c7750c168f73366d3780a362fe8e5165693a2e91b0403543254775c806a55825192657922bb) (k 7 17 0x85a4e8327d3953c9148c5f8d149c9b42c9f1c4b542a72752ca46d2742d1d392446d1d5575fa46a710693a369ca8e4f91b6096ecf22a53a1693aca4599e45d3746d8261a4c1694e3c8fa4a97e5ba4a6099ea793eaf0c167a82599863fcac156ae5a90e60aca619225793249aec304a32ecb32bd411fc9730e5701)) (br 164 (k 0 0 0x0) (br 90 (br 93 (k 5 9 0x834c9565994ed91f49124c95d45154cc9328c914c9571f) (k 7 21 0x2c65190c9142caf2cc59a6e8da169310b4dd23a893e4288657a9d3951d4f93a868ca365592a319069192715c9f3454728c839590e8ba6e5b98624e4bab692a6c872dcc348d174dc4da8ca38ce9f2ac9346cea17f3753ca3db55b1c48d2dc9f26c954cb648d85fe0d0b5ccaf50ca3a3a8299982a89435cc832fc9b2549331d4116bb9afa41d44a32bcc19c8579a25f932d9506571f)) (br 95 (k 0 0 0x0) (br 104 (k 4 7 0x266b34ad1f4e50b1d4d9) (br 96 (k 6 17 0x10ba8ce52330d1b4f48fd1c4b1fd271acb727d4f4dc4fcacb32563395e61926a393e55a6659a6e8596f01) (k 7 19 0x1063390e99a368bada93a54ab29c7726cb32dc69214c324420d3ea18a6239565b81ecf237956d94253631c34a6c5b51c9f2acb718ca32ed325796626ca751c53a7d630534b47720d23538fe4a93247d1757d534cd274d8279069b16c4d1fe564b53e26f2b51ca746d0b45c9f57b3c5990a29a7ac307318f2e4791628f3346cf2b58772446b4e4631e47527c4fcac8314f6b22b651ab9))))))) (br 160 (br 90 (k 7 16 0x50caba46a6aceaaa670b236930a29b23f2b2dc9f43c47c7191aec63a4cb929c9d99a469ea3692a1e9585398e55d448595ac0972c128c9d1732b43d1b8f98657a34042bb43d458f90a4d9268596e61a365797e99) (br 70 (k 7 20 0x832b5133450940442d4757d4f44d334ad0f5c95a6196668a028523e4d8fea793e1572346d3351c4b2469f4dd829588529d5a5b9125796661a02a55c91e32a26358ee498cf4da56449135792e4f9461dc896396e5396661a0325) (k 7 21 0x344bb2ccb72fc42a465d8ca5b926990774cd4747c855c9436891e959864480e63e87a6d5f51d374ac9728caf2dc892ccc38b9475397e519865c92e45ce54f59cb727d6327468a3e44c8d330eebb8596580a953d08f95eadc2d0f4dd2ba2a2ea1aaa4d85e50156d6728cc3a290a99a3660c2d17275022dcc321447d764b916689865b93957a92ad92660c2d174ac9b52a7aad))) (br 166 (br 145 (k 7 17 0x4acd1295092ed4b0ea87a12cf244d144cc32b50b469762274552c6d23d334dd2b528a8a94c14f56a4dd2b5cd6144c812453aa114e9b8de958fe3cab49f33d0f4ac6f4647752d6130cd14690292b6549) (k 7 19 0x13aa5a88f62f942b55544d9d4994dc9bb0d4931cb72e52b0ee9bace5b972b1a57152bc31d192dd4928caf9b860a35272051995b3c10d6a3f972569565b96692b644582857116c81608de4bc4c4cc86669eace8b841a26a7d5c5157e46ab69cb6450d264e50e330b)) (br 158 (k 0 0 0x0) (br 172 (k 7 16 0x33cd12cc33cd995ac6b296f1526ca52ab394654928ed92ed4733c8547c7f4ac8fa2a9e47d1358d2b96863c7c9f46d6349c7f214cf8c89d689434acab27d4f2dca1ab48d49cb5256c33454b2314552820d7e49986a4d151393a9e46a3268a2e19f1f45e730b) (k 6 14 0xad5155124d13345573042ecd130666ad215471fcc325c68a9c91a180eceeb72148f2366e15abb89856a16bb23c913463f2343c2de6e8f93685a2717)))))))) (br 90 (br 154 (br 127 (k 7 13 0x11151d3346d7359cd23ba365794a8ba6e28d434dd7261b65273648d304b94d9464b98688c2e168da7e6c95e94a4e5c98e31e223ea9c4a5369da366ca6e61ac54f4ad2f88a8e9b92659aae9da165894abb) (br 155 (k 0 0 0x0) (br 136 (k 7 21 0x14f4948d2e58d5553f454c729cd95753d46d1930c5c91a99922b30a4d551548a4abf17ebb32e8da525f85993e3d95e26a2e51ae4bf25caaa55b2488fa53c952349b49c9f28d621533e8aa589b295244b35dcac2b6938d69b2ad4f28d1b2bd925f9b24cd7321e56538546e295b36c6ccc8310ea3264935dc7c1328c946bb31d333663e9397ea696745) (k 7 15 0x2aebb4a4a325d634f6929fa325792e5b836ca53159d2f4654da19b2b99292dc9fa7a6d3d24c8325d1b3a92a528da3e96246972a70b14f54d4be928c8ea4c841db55b2c4852e5496c8994fca526c872e4a757afc20c9564a46539464c8da1254f24d2f5dd575d86d9c89146a8f1f)))) (br 138 (br 136 (k 7 18 0x1714bd3b4cc576b699ae65da8a2fe77490bf99b0e879668dcf52315d3a93a4b97e598fab8cf5672c561a8a9aa4a665252f25ebf45cd931d334d9515249b4cc9d46ca393cac11b3b494a755d5b526a293acaa2a671f) (br 133 (k 7 21 0x12f4a49727a97aaeb2a2eb9b0e4b95e5b80dca5314bcb7a1a329b1b3675355155e5ea495f98aa691a5248d0e1c53e2929b1b4932252e292c9215873664e4bd315796f13094b454a9e91a58a9d1b30c4a57149db2a49625693aa892f57a7abf) (k 7 17 0x8ba6cbf464b318c5748d13939626491a5589ed6d3623526672c6b72ec5984a8fa4319c97234eeb09364a69226d6226c8d2cd275127617e38ae64ba953d53527264c91491a6265ba4e59a7a9b234ee12a9b4dd3b234bb49a745de765f9371f))) (br 136 (k 7 22 0x346c6936a993ea7a969e93a55a2e8f9729dd754904dd756e9da4e8fa829ea577d0d4aed1f45d492e49f4ea33650c327db2aa98e498952a4b324d765d0a95f98e499724aa3e539448ca4e5b8baa6810cf649aceaaa76adaa64faca5cd34b1aca4b9269dacea9a5e4fa573d54919625273651f368a14e9d444ca3063331d54d54c9f504a7a56ada824bcf5554a53638976c923e649665b9868d) (k 7 17 0x4ec9321d6756ca929d3731d2726d4d18163c7d5b53b4ad4d94aaa9cc65571369395246c5c9daecc90a95d92e55ae25b936499825fa3e1d48947c3aab6529468faa69b5b4bb13a4393e4b936b721493176498eaaaa8ab6a9b1994856c9394a3e9b49d9247d1b0f)))) (br 86 (br 150 (k 7 17 0x1566196251c75414bc4aa3699a5e3ea3e4854329c7530cd98e855a0a354912e2af431d4c74be3a53a6c5d8ee8e91ab7136589b290a8241936c2a362e538d9324a78da3a1ac770c931cc34ce02a0a7258c74a73668629d3d26cd94de4e5d91d8cbfd23) (br 80 (k 0 0 0x0) (br 142 (br 133 (br 143 (k 7 19 0x1452550e3c9434fc612750f52d315050249aaed592a5193a3cdc59551d313a8675894abb0af2750e49a9658a8e529314f54351ceac149c28ea5ab29c9d46523c8b2448529506bf113a293a5192ac90c99ca7f17) (k 7 19 0x14325ca74049532480d9ca7234b725c9b32485a198247d5d19535310ea515a3214b154d015f94a68a4e4693e4db6451d7e5b94eaf45c9310a246b0a7ebb26cb1ab95e4b9922c4af1d5653662e29d6f13)) (br 127 (k 6 17 0x10a46a6e51a9a43d0c55d39a1a6ca9266a72c527464bb13746aaa9ea4e8c93653a4c4dca5809125d90e8ba3253abc1ad47a193e8ba6e8ccac163372948729d76d9) (br 128 (k 7 26 0x2bac15c4c34f52147c615057664a66a3a7a3aa364594755962599865194d9b92e898aeb04c33651b4329cc72fc10e5d5d8ea4cd455f92e50d33254a72155327c974f54d63986a906344c5f22cee43a56529624b9563a94e25e95a668121c9f2ad8e599b29b0eab7) (k 6 13 0xbf17e4fa8f272c454e6e55976b723546aa96e21d7eac90a40abaa292b1926c5b9b24a90aa2952c1a8260a3313439525fb0652a4e648c95191a21d362ee2655a471f)))) (br 128 (k 6 13 0x262a1a668fa7a9b2ac4ab644dabea6b1cc32ecb893663962b72fc8f8155353d46a1e5593e599765b97f3b) (k 7 20 0x42956c92fd192dcbb2a693abe89b64a6a7a9b9766ca4c5da4e4394a559a26493e5c8472acb3468b327c8d5bcec2353751d926caca5996f1728a95a8e8fc8d4d419b257abe4b91aada665ba4690a4ea98bf5145d2262d8f26492ea2ccd215952345e9226d3346c8d8c95d4648d5454d484af1b2b2b1ea3a4641cbe86136a1b25239e89f15ec93651798c2cc7))))) (br 82 (br 138 (br 133 (k 6 16 0xbf555653250f26cadca49523d455745fccd1748cb92751d2252929d4722d2f25d065551d1746732485225366895e4a52f2e4775fd0c4bd29275215d936a687727d725ba4e539a313) (br 132 (k 6 19 0x26d492dd2344c8d254a7a8b3ab3aae47e5eaaabea2aa6539368996e91a2f652274d56417ed129d4da199e8b96f1d05fcec8d2e4772be5617e418ef2b46d2f5368649a9335) (br 135 (k 6 14 0x16744d2f1fd92565724a966588fab0a9b5147489a6e5992f5f9628ea3e67927270ce8995659a34324bfa49563b972468d997a3a8fa6c3b936a3a765997eb7) (k 7 15 0xb3c7d3316d372ad4757cb32fc7109753513a1abe5f8e21dd372f2551325ccf534b129cb330d61a19365fc74b3ae261afa4faa24dd5f5c5599dac22c55e04d7125c9f2bc9b194956c93ba482f29c932acaf0abc395ec92869daed49544bf4ce3f35292b7)))) (br 142 (br 137 (k 6 19 0x25255e1e4eaba3fca49fc05172c5363ab0485abd37364b329c1de168794ebb0a7535768b9664badd2b) (br 133 (k 6 18 0x8759c9b2c4c13449551caf28e878eebf23ca749d1724c20a4e439028350d231d58258926518ee26b4324d733053f578aba96cf59d3f24d295da8e246b15392751ca750d7f1f) (br 135 (k 5 11 0x4a52733c3b91e94a4e5fcdc91da57f234d128ccf549622fe4e52d371f) (br 132 (k 6 15 0x26caf15d47609355fc0401a7e7f906bb34458a76a395ecf24ca748d170a5a5692a6d2351d825395e5d97e274752fc8929cb128cbba1c7cb7) (br 91 (k 0 0 0x0) (br 139 (k 5 16 0xa5a72a6ac244953655ad334ad4720c9b2cd2949d57) (br 145 (k 0 0 0x0) (br 128 (k 7 22 0xa277555765551c9f22ca32bd1b2ac9125c812a45c4ee2e221b64936199e94a766490a57956892c42a9026c92e999868d8ab95e9da4a99cd6568f10a2448f275835353f1c48d2a47f51c85959478da5255acc2359e558fe38966a715eb68ea419695163ea992e4287f4ed1f29d5551d614853f9aafc1fe3993a3fa9aa99dc8722c93609565892e3a94e4097e599b29b) (k 6 15 0x95608ea519866c9625396657d0cbb6091e39946589524192723cd16c88323e5223e66a384592641b3d4e59d665dcdc23cd12edb2599372b))))))))) (br 132 (k 6 20 0x4fd4317eb1a024b99ea99872f2dd1317668a8661c8c47a025bcec8094e3291e4093668966ad95e5492687a765fa274d4ac459dd652a55b679864ba8e4289a5b9665797e254b32fd764994e8da4735) (br 137 (k 5 14 0x14d97aecd12a48f25cc92cc8526cababab29b2599a24292f292bb1f49c8d) (br 127 (k 6 18 0x29cc929e4eae54e4b9524f92659986419931b49cbb4dc9b172419121fd6654926939770f0573255749d4746d3b4aca32bd9e6196717) (k 7 19 0x2b76d595475d5375f4bf5466a4ea965f55b24d4552ca921d474de7694c7c6098664a6e9492e538faa8c6c9dd34b707f5f936cb9639581aa6d4b60c7f28cbb364932cc59d1d37182b794a3e05e548dabe91b1f54c97534abcacb7918bf93c3c5cd49a8af69394691b06b291e9496e6ca8e1514ed054d5cd374e5292dd5d26c932356717)))))) (br 80 (k 0 0 0x0) (br 138 (br 97 (k 0 0 0x0) (br 78 (br 104 (k 6 15 0xb6a152b409329eaccbb23a94d5d614c55f29d0f51c8f2fd76525314f51d23d1757c2cab0ab5b4a753523a1ae2858eb09) (br 100 (k 7 17 0xb947d292fc892ad474052f087406575f24c222af4cd1e32912408d641a351309757c8947656498ce43a661dcaf21e264cd134763e2929990644af697c451d8ba6c4a84ce229b4dd3d51d724395346d710fd3151c8121d7e9193e419132715e4d956a4d0c95b0655abea6aec1734343d274d93e5da8e0c7494bc9950d312bd7e4792625c8b20d2727c755ccb95f53123d234bd1d89a2f0b) (k 7 17 0x2164d93e41a9aaa94ecf56cb72ccbf26ea1a3e5da2220d7e446cac2a6442e9a42a3e8d146a9cad1d4da16a1a8e9b9765bab65980cd6d4baae9d973114dd011273392e858ea8ea6e80a14858de9babcb75f91a89926b1))) (br 104 (k 5 8 0x11f8ea16af932bb4dd0f13685a6e9390a9aa5ac9) (br 100 (k 7 17 0x12d80a1698a8aa4a1e9b1b52323c57036a467f57e563391e85a2648a7c4d09747cfe8791aa1a4e49a168993e1d4119178ea6a691fc9323536b11119693685a8c4ee3ea993eaf90e9795f20d2f4751f56e2287a2685aec4191f50d534d91eab) (br 92 (k 7 14 0x80cb5335154945c9191aa4a5b5942c7d0bb4b49b214af95a368b8674c47d1dd3b2ac9f4c962b0ac6ac91b2b4ce02a4ada23e173509f2cca32bcbb0c74fa76aeb23354ce56b68a8cac915963e4ae9311) (k 7 21 0x21e88912bb1f4a71dd27234ab26d1d95ac244a324fa5e48a26aaa6644d269b90a4d6025ba4e2472b4bd555253354cb7888915249b5547f29c9f2dc12f4331ae63f8e6a994e469365bc052748c4dc3d1923b0b6796654c809267f18c8928eb34dc59d0c91c4cab43c9ac6489c2c57add76b1)))))) (br 100 (k 6 17 0x15e519629b48d3b51d1715e8b93f134dcbb2fd2b96a0257a563b9469b982899629d9768fa465fd0c5196299a264f9269492e8b80d25d5e8797ea3c2c8f94727) (br 104 (k 7 18 0x166af4cc8324d2722cd924e609764dc3d1f14358d2b54e4a41a5aaa9269ec24a1a3f0b44c09cde4195693a5a952467fa3659a56b6c253324d1743d273651392a168110f5d8a72fc7349d3344e3e4793e4b87149a766c9564d9d44ec934cd66518ea54a5653a268fa16969b28d) (br 108 (k 6 17 0x1338fc95714f5854c5375955546e6e5baaab98e641aa64d9624de4e8fc3d2b07e42a369eaa7251947555552398d25bc0543286a3a1e8faca41a4f0b16e4794e41b3d13) (br 96 (k 7 19 0x9b44c7723c26d17558ee9593e47a1654a6e898412a4691c49b468bf42d2b1ec548968f614931fc6727d135890f4dc4d42c9f44d02852dc59912388ee4d87e49c7cb31dcff4cd2927d2b40a022027fa8267d0c9f34a2e1770f4056e4a62693c9449c8fc2d2d1cd7e751664d93e418ee5b8ea95) (k 7 18 0x439668923c7d20ca72ac951d488a1f25165014392e539069b820d278f95e42c954340a165b9255fd2b405314dd1f50c831f4ea32afc329363f8fa5393e45a1e3a96ecf2344ed2750d474aa6e8797635a265b96610b429363996f6d49d2f4ad0f4dd7eb1))))))))))))))

set_option maxHeartbeats 0 in
private theorem p1_2 : ClosedState 117 238 (0x400308000000000000000000000000000, 0x2402000000000000000000000000000) :=
  (br 139 (br 107 (br 96 (k 5 17 0x1635855bafa76aa8e69acdc8765c9f41d2748d5301f4a95a5290e4f936aaa4e24e2657d459d) (br 99 (k 7 23 0x27c26e5a9da269b9fa93ab499444ab24cf52cc0f66e8891396a3a1955b65a9fa5e5696b51215423f902b992a1aa4633932429eaa08f69f8b09eb514795b3712639c1d1a5593f52cf5535514b4a5a355d01723d4b58d232d51a1acde6a2b6a5cb511634b53d46d4ed1d1ed1593ac50d) (br 100 (br 113 (k 6 17 0x1b49b14996aaa9889a2e92d4eaad5f4744b66a51a3ab110a8eab537052ada7647a72458ce3ca362d9367f44c0ba74991e5351c4a32249126c7549a7e2d96a2a33f4ed1d59c5b4bc753ba22b7) (k 7 19 0x5ce0e32abb3514cad274a32251b48cb74dd5349c3e8fe9195aaaa26519134e95e9b8a7514741354fd1c8b5365a3b826a93353f4b79d95157c854d646aaa3a0769f4755f214834d49b9889f93a5e0d28b254832d51d9bc5525)) (br 108 (k 7 20 0x12524c8b2c47f2053b4fc915a5272a325598ab22c871ec811b49f5849144892d2d6f68c1964a93ae2b091696ab33f4bc9fa83493ba75394d56d08e923132bd2f3ba769ba720b49f3d54258a6a8d093c75494d4912c4a1598f69791a4f90f44d234748d3b92f235475855b445511ec514549f44a9425e7789a92929569da6eb5) (br 88 (k 7 19 0xe63d92a9194aa3a764ea476b3d54118ca5554fe4493b3d522142b35196a2546f57cdc2549b369265792f4eaa22565a24c9b1fca15055b4b49d56d252725a5196a2124ea7eb32d496ab69fb0288a54a52b549a8a3b13) (k 6 16 0x754dc8d4d42550d7a8ea1149150475234992250d44cee17542e34442bca12066e4da92c1a469d8891e4a1329423ca5a7aab6a0896d85159d9fc97a7e84a44b52628e91a9b718ee93ab54b)))))) (br 137 (br 108 (k 6 13 0x49448906b328c911b4b768c7552ce52d2d42f9463eace85aa32d48d3356d1a7196a389473942d274196e9787720d5754d2f2a50b2bc7d8eaf4a1) (br 98 (br 100 (k 6 14 0x14b48d4d93a6ea49c6258d6932f49b0d22f672928892b65a4e61658a8c5b0bd205395652f98a4aa5a5aa6a6eaf) (br 94 (k 6 14 0x2f1a5095d4b5a8c9759d555650b24e99de48d1a5935cd2332899d05237a9574e5c663a0cb70baa08b35296e5ad094e439468d6918af22d31409374bd2748d3f31d335487a90e3ea5e9348d62ad) (k 7 20 0x126ad048d955749d6726d492b4a349ce4751129c8f6518df2d1a92467251abc292ad2458f230b12b52f234c19c93a2891a4ba5a3aa46a5a6e718973912e46aae4e96aad0129ca4471d24a34984ba46b293a5aab4917a822ab49528c9157adca920c56ade9c9225256693ab69fa1699a5e5b8ad2cd2555ca942c812455ea5))) (br 99 (k 7 18 0x952969ba5e4badd07324b323cd495a64b263a8ad5b9429ca4e3eb5284aca4696a5ea925bce4f516e7ea7c238cac92cc96a463e992ad2a6a2b127e998fa918b52fe9f55491a6eada8841ccc7d4fd534dd235486f25d5148c934bc91444a94e5622d5923a8ad4d899a6e91ab68d4bd3f27c4b2649125a9ca5e2393e91a7ea11624991a8ea6e91a5ead8de4f9229fa5497a2249a6d6ee3) (br 178 (k 0 0 0x0) (br 100 (k 7 16 0x139097d2475c1cb54d5c413e835e85690a96a229f4d8aa4bcb548d39244a325d372dab14451d5bb8cacabe93aa657936bfa767e58d73604bda8b1a3a82d947574fcbcd24c126252962af182579465b92ebbaf672a58ab973a5a625eaeeaca7f3959e3b0b093988de8ea9a71a5e4b96224c7712c994be5a5b6222d50b5ad7b33) (k 6 16 0x952d5375ac75234554e4692a4a52f42735157d1d5ec753911c651ccb32852d13a9b2c56e52cccaf5ea4eac9024490a50a7eada5e2952f5655e276629988ed2c472849f4bd6f0b48d25)))))) (br 131 (br 98 (br 100 (k 5 9 0x9326d77273615466a4e8952f47f98a5a58a8d3304e448af9ba7e7e95a99a5ac3) (br 94 (k 6 14 0x24cb31fd411ed624a8fa4b90e2f91a2555ea598e0d56331cc325d554fc792cce4a956c1e4812a4c324c5d29682bdb22566723ea62ad) (k 7 16 0x1f6724ba6aad91e569362f8a951a4ca38faf518e9ccb49c8634aaaaa0a6a4594654abc24c7f1e6724e85b4ecfd4553548831569ea4e4891163c9fa755049d2b5464b849a6e51ce535504ad57936a54c42d4a92358556aba4ed3355e2a9f8e2244692b6622466a968349c4b12b46754a5196a4b95a5895eb2a5aaacde72c3))) (br 108 (k 6 19 0x18ddc7929485ac90a479664b95ea4af638942b2a2b37142a4a453b27d7d0695a9223194a589669dce4469632d13e296b5896439fd3f30ebe2561699952bd) (br 96 (k 6 14 0x1d61a569ea4d98e5488d2b5875132495294bd192aa97a4aa1b3525a578aabd97a469523d48d294c99a89ab11592c57f9cacead95d434bd9ab02116ad2f49526caf4d6630b) (br 99 (k 7 13 0x1529cb0c47b252d2f498a669a9429ca5a8889b524ad5e5114b59213f2d555394cca12a57ae33f40d3512f52d9a91a59e152d6f54d2cd55524ad38e72489fead2849344549324b5245392a666b11716495a46986096bab24b39a8391b4c31f66211aad4465a4d66715) (br 94 (k 6 16 0x4cd56aca82269329ba6652af24694256b8ca91394988e548b288a6ab10ad27dc67ea6628d2a4cd3a57b24b3) (br 97 (k 7 19 0x8f1e4a905f5491e7ed6d351c469324a1295592447554a6e56af69dabe4f8ad98a726485aa76a52acb322ca92366a96b8c4d56a569427eaaa98c549dace12e9328559294a92ae66afac206d9da9257ab56757d4d4cca96356198ab62e29cad58711eab28caf22ca99ac2c9aaa24dd395249ccd4894451654992b1) (k 7 18 0x95043368fa30a9a4c53a7ea7c894dd112169ba969687f46d4d4e57756d2d55c3fa6d4b3f53ead15a25b352247f534ad26d393f53eb14cc0362a4d8e27eaba9fa968d9629ca6a96aaaadc2d510d55728d6d0a9a669d1f551858e33152d3f11271963392a3112ee4293aa3cb43aa5a51a17354a8711fcfd26c8323c98a5a5893a8526b1116d3eab04ea055d5554b55d711de167e89b9aa5a9b88f588a6af))))))) (br 113 (br 134 (br 103 (k 5 15 0x4ccb75550f475395050b9caaa5289a37902518fe9996ea3a47351254fa6a5ea1ea926c8f) (k 7 18 0x2a2a48ff2d15651b2eaf96616c692ce8f3502141966af8ee4c8d23eccc85a923fce4b743d1d14a91abe48adb7763443554859986ccfe4a3656365c11eaad8d073317341966afaaaa8cfd239aa3a4cc89365592dd354949354e722f53525e5ac326c2d6669294249a4656a7296a3a0f32d5c5335553549491135394756e2a2a493e56cb5411fca396e3e8fead95aafccd5528eaa953350fb394757ac7)) (br 146 (br 100 (k 6 14 0x26d267d1749aa147f2a3115253b1164b8f24896a40b14a3499465a92e229025593e42a229da752d27e4fada62986b72371d) (br 142 (k 0 0 0x0) (br 99 (k 4 6 0x12297adc1d5513167ea9a89063a90a49a72b5) (k 7 22 0x5048d4ec23e724e91a9da8d3f26c974bc4da5a46ae2a88a59cadc544855255d2254a8888946c874c5655447d445525589f8db3f0c51122c791c46c9f5312154941aa4b323c2951a5453152552a9aca3196eb54f85498a2ca633f2dd116352218b5d444ab53475216aa0a53ea82a4b15652dd519ca5ac30276ae3f9dc8b13b4909b87a7e4891e3e93aa9012b716ea316f2d6293e42956cf)))) (br 152 (br 94 (k 7 17 0x63a6e992ac8554c2faa4ada7c9ba8c12d3e499233f99e4e94624d864e9032f504cf5cd475aca38581fd3e558ee85986aa99e51d466a998ac98e91a8f512053343ca3275528316ab3085b248b1a47143c834ea7256a6a3e97b20c611c50f1ecad0de7d4d546619355498ec5) (k 7 19 0x12e9693ead2d42d52d639667f27c8321445c2d5a3ba6a38aa602424e6e41a6691ab47d54b0ca3274afa169d8e25b8ee9b92dd6aa220c771c70a0e3575a90b58cb72d4910732d47785aae5ba669d31c0955a5a8e351a48a8ad4b79ab2422491458ee4b96a1263ba470910d5954a6a25a8124cb32723a9dd355b9463485b986772059287b1409d40946c51656e4593e63a6a6184e87a488fac531cb754a3acf)) (br 155 (br 100 (k 7 16 0x5dd591d58a3fa8c49b1ac331c9705356aa32052f6295d634b52253b265866395b15214b114658cb4aac74a4ab28d8c75e9629f8b196a7735133471dd4d5553b8eab6b8a2aa4a6aa889328d629f986b7) (br 103 (k 7 19 0x2250f4592ea38ea4892a4096ea51265ba74349123e91a4a96ea35952d07f2158658d391c56d5048d214814d5461074148d3a8e91d5baf4c7272aa96ea104d969464892da493a5e94242a6ab12825e9424292a9a8faa9) (br 97 (k 7 20 0x4896a5e962c51c4a147456a345ea7248aba5a98a4bae24e543595245e896319169d91a17a1696a48ae236a1246a9a831d51d214ee244852848d4752ea529a5690a6396a588ad469325097a38c8c7b52a7e308e67a96a509624b98e3c9323a91a968218e92d284932d4f556adc1735ea9a834ec84a7ebbab54936682918fa48aa45ecb5454854fc975244992eae93355535234b50735) (br 99 (k 7 17 0x11a97245512b47d48d2da9a821f91a398fa308a69326485167352a4a112a9f8fe8a922398964c966508a19c8b14e5894bc7f12e5a235414bc914fd5a4ec935c4913d5338eadc831394752a259063f896a4c612c4212dd5557d425495abd) (k 7 16 0x1391fcb12648d2951d4d4a928e9cadd0f0ab530d48d0f4694eca32a49159a6a919475ccb12448d282bd91257c799ca8d354ec752b43ba5d2f5290f2b4b11a4950ff3929405d599ca1ea8a8d352a5235e82552e5a9465ed1c771fccaab25ea5ea6ce44b274409624bab4a525eb29ea46a456ec5))))) (br 164 (br 154 (k 6 12 0xb1ec48b425236641dd3e648c958ccbd1ea2ab85aa54b399a46544b1314629b240a94a39caf445b14b355547364b14cd4a54a134d28f6d3d5236452a6198a9ca1242ab32d) (br 150 (k 7 16 0x5b5511a4414fd3ebd2c49b1365b8275888354d7a42986c919261a663faa297aa63253631946ad058b1ca3274c93656e42d1c972b46f588f69797aac98638b12919066493ac509533e1255aa26c97a978ff39) (br 151 (k 6 13 0xbd505530bda096e56922be83d5f5579ca7e0bc9d61d5b3d69b8b2a4ab61c852f59e618eeaf9114f98f7715a9c98f3b18b81) (k 7 18 0x17d5249aa2c351cc91bc30d412c58a56992558c91e4ad2f5415ba8e679866397a58a2254911b2d8c731871bb68559868351e7e17aa39cd655c4a9a8cccbf951999332dc9f5462a848abb148530d519fa1f2342d5f09dc6ca362abe558b2a6651b149b5dd5f4269a85aa2314c328cb727c3fb250b2ac950f4b5568bad44c52c4a32b4b742c42cc327d5f22cfe5a9466ca957b39)))) (k 6 11 0xa8a128dab49d28483a8a66a9a1eab962a3a7ebd2a2b6946a6aeabdb14a931a4fada7531cbd2ccb75489a309325890b35)))))) (br 155 (br 89 (br 108 (k 6 13 0x14116e54cee2593b4d495b08695b53b4549144a952d12657aa6459064283324d533b89607d39b0a6abd2b29983e5294339164915351d3b83fa66afa94975b97f4cc8525891476a69aab6c3) (br 98 (br 86 (k 6 15 0x8f5954b2bd3b5247f18d2d1e48d2ca3c8ba449024551a4ba5ab709149a922065a51ac415d222e816ad926289124096246a9429682a4a5ab28a2988ba22d0222c8158af4c1) (k 7 19 0x14a51a8e8311ca8ce4b7272989465bc3cb2a7257a44085311bcffb2a6a8a9658db662dcbd99aa6968c15454a40983396ccff2dc92a45354ed1554c49a4a4093b7116e8a8d70fb99dc18658aa6a0aab3b2f4835c48eb2a5a574fd6752d4c6725ad84950ce5b9fa58aca48a622588d30d315555e5053130cfd9d86920e5a89)) (k 7 18 0x4e91a378c6b58cab72b4892e6a5a9a96a929c815a72a5ab3734b58152555a89425556ec331c8ea8ea99faa88d231d5130d2d3f6c2ad91d8794a9a9332549d3f5221fc8d22c8f2155f24446b0cbd304fd5688eb048529469244fd44ac4468c645922b756aa625a6634a6a4cae64996a2dd510ae498b24cab646ab4b516b3554d864ec54a3))) (br 59 (br 153 (k 7 14 0xd0432f5264292ea56a45ea84b9aa4529825ea629348c9728549565523f992544a95951b5252d56a2a173224f5529fc912d449922a925d2d62b0c296724c8c3488d98e9395c5655cca55246b2452a648c3454bd314a5504532555ab7) (br 138 (k 7 23 0x56b149120d4a3a90257114694d43f53564ad47b4b4994756516328d8aa9932af234d9284324894b55a4b864a766c92244a940babcb51f4a4ae657ab52d629324685d4b47d234a6a5ac6b166a50b0c07141af664a5eaaa9aa9a1ec53654ab2942cf05255b094b58d594cf58535366c6292ad32646b7) (br 108 (k 6 13 0x1494d526968aec317acf28c86a4a9154c564716196a5eadea512c6f48d5324c972d58b3904ca25794b5869c93a5ec750f122878914e52d4d6c61964652e3ab7) (br 103 (k 7 19 0x25caf4d4c9294608b7294fd3146f25d353a97a2a4962a48f2c8a5488b764a4c0a29321489528324a5206f220d8d5e0c5428305758c8b2254a8346c591d52d62982b2a3a2ca892f551548bd50b0c730c352b125b942549932314a10f5494a969d5264b959578b24899353) (k 7 13 0xca9a96f635653b694af155a0a5e9aa929cc245bab29db245e56db1a937119539b9ac664ae2d292eac87625d4c2a96e609525697acdaee4d539a48ad9dc8c498a5bfc48d652f1fc569529fc8d2d618de4096330cb8a8c8b5053b1fc48a7eb1c8d6f65))))) (br 91 (k 0 0 0x0) (br 169 (k 0 0 0x0) (br 65 (br 103 (k 7 17 0x1ea974750d48c8d1cc415cca889730d39254936299261a5c6f3247124d392551d5e9b242a9489091af5415947b1d4914b5392558a29912a30b1ae2f51a42ea251551d4b30573629393f4c525d2a31902af31c578979eabd5c4d92bc95236a240912a1) (k 7 18 0x51d02458695e92ac54548eb242a6964b90a2c91e2a2a51848d2b48d528e24492e48a5a57a2c631655b4cc8924d6548dea24d5aa6ae657aa4b56288eaa48b184af4d5612f5b22962ac30a1265153252662b1c2b5552a4af06f7aa8e56a469c8f6bd2558a2f4ad224af2054747592a3)) (k 7 18 0xde549fea324c8d20495589023692a56a625a95157a3ac91ec87b647315a64b04994cc48d35555392357f324a11bc64a3a7aa4d5b58b1c4344b28ca8b64fe5796a15ac73fd1a3648d3d66a11296a8cf515ead2c49762b0c61a3a46a1a4089abd485505652252d5549d272fd2351d5886494a489b27aa3a8b23493434955186cc75513144b54942cf)))))) (br 145 (k 0 0 0x0) (br 89 (br 146 (k 6 14 0x4d4b71fd5349c016e7392a493c752d262b888d1319c8fe4c5229aa4ca9b1aa246ae2a9a76ad95b489535fe8ea543c3b94624d1a448b2a4586b7b981d4c53f244af4b536c5) (br 134 (k 6 17 0x63d459328527419499cdcc5f2dc4b26c60956af9365bab48da4553474aa96e93a3a34a749f25c9122c89b1942b88c693a723fa5a4d54749cacce49f5ea1e5ba3ad9) (br 152 (k 7 14 0x3f9524d8df512052757c4eaa237ab6b725aa8aa6a696e4babe5ab0c5ab1c206ca378fe4b93651a4e4aacac4ad6b0906a9a753921e952b57a2446d20d3325c41aa49dcd4bd61b14525534d5868eace4ec549f) (k 7 21 0xae97aa6ccc992671d444629624293f350b162d591c5654ee8ea987f4f8a59ca1e5cc58a82a58dea8cccb70baa0cd4146ad58cb50f16e1fd6252cb125b5320d77b9ce4b562922429b258aee559524b942b3a225ba96a8ccc9f0c55a916aa8e64893ea89fa5862a58cd4588e26c98a34cb4999b248aca5a9425893356a5a7ece58616a7ea5a9ca4cc5122a6a5aa89092455ab29359cac58f49)))) (k 7 20 0x4d6927e91a96ac486a2d270ec812ad4aa549a5a39ab29f54d31164952a4a0a630f2dd9e2b66658b0515081a996e4fa5e85a6a2f24a926ab2dc8aa5a9aac6b116e9aad42c65a98a7e9212a9a93eab22cb728e4ac90aaa85651659e9892a5b8932dd4d3f5924c9525a8c98a95ac716a638b2b3c8331c69234a52c52656840b3c9331cad4c4b7235ea3265ac5)))))))) (br 134 (br 103 (br 94 (br 147 (k 7 15 0xbf12a99868e82f3d4452d4eace99ce47b4cd1148d4754d421471d4d5522cea9d6ccbc8d1b4fb2cc708343e7aa98ca9acdcb753c91a8651b121a5715ad551064993e53e46a1a1e2f9e84fa1eb393b831ec4593b534dd4f28d1d48c6393a2dccdeaa7) (br 135 (k 6 13 0x9aa9d0da327c7d2a7372958f5a429e87391519eb46b98a79bb1e3baa71b2dca894754ca72a48d0be41aaea3adb1da196eb193f23) (br 133 (k 5 15 0x53ce549bfade52adab9a6a4bac7234cc5f2ecb759c48d4e14f2358c83555672dd6d28dc71d) (k 7 15 0x63906319465ba7e52d1ca94d4c354916318fea88eeb8906b192d659539aa7c50c8a529864f96e40aec4f952bc96e71ac629ca521c9f5cc839fada3ca671d13e52942548ee133afa7b3948ca491a9ea6a9f0d6a925c5968652c754e13f394d533142549234f56354c634fd1d731dd96246a3c7535294a19bc6d67)))) (br 108 (k 7 20 0x2a32753d3f2248725d529ca16479567a906c3043d52a71cc9b13467468f2b7039284932ac9b8d9067aabc37aec20c7b42c8921c9f23c9b5d95e93a546910f539363d9375792a9693e4193765a164291e9d) (br 96 (br 133 (k 4 8 0xcd1d5051b29d33938a79193aa12dcbb14eaf) (br 145 (k 6 15 0x2aca75456954c8d30c9e8aa8d274952ed424083d549ea3b9434b54d5449d53a6acb106a397614abb29c5954ea29aa7f3717f29d474f96ea1a6f4f) (k 7 20 0x21ca75ad3524d5b13553a7e52d1ca394ab5a6b3710a8e93e8ea544d22c7b4dd26348961e502a191251c8b50d064e8c7ad68d29cf52553351c4b274835088ea6d371268d144815487b4dd6e26c8350d1d24d4708ba8a02a7a3aa193aa72a73752c9cbb26e539525b93e6593611ac4ad63da4c634dd4347414d364993e31a8e3da6f53938a99375b58d412dc659425396ea395642913436064a56d3751e370f))) (k 7 15 0x8e4394abb27d4f224a72dcc31859f996b49131d9b8f6a794e499c69a93e16537295864d95647c6c8ec2c54e3a55a8a658a791ac6429c68dc3c5ba4647a3ab9936a993ea194a61935215111c5964ea1f27)))) (br 97 (br 133 (k 7 19 0x36a93075dd5f53c2d5b25ead64987da4ce4bbac73561cc09b299a7e9a90a278ee9cdcd614cd3d5343b1344495251b656d4d60e5e81b5425194a458d23fc04832f57f2752c49cbd57d015b4a52bca325d7ea591e4f96e7192660c745091e2f8e226a3a5d90693ac723) (br 131 (k 7 18 0x306834e49158d114b457c63246724cab7592d74526553534b524d510935ace4a39392799951888bd50d6b4ce5ad92b427a72aa8eaa192244b026caca508b1af5514cd431d4895ae5a56952a9a22e315abb) (br 147 (br 108 (k 6 17 0x1268890e9faa5612849f23d714cca8a7ea1a9e43a6a8d4e4b728ca89324991a5488d8d8a19c95b9f8b324d3e51ad52d1264ca665fa5a9c9469191abd) (k 7 17 0x4e40f9394690a4494ac11d4b51519bab4910da8d5aca51c5591a4992448b55566acacca2d3c772fd1b4cd530771a566a797e998d73963ca5c955550a86545355853950c9928d5914251ac24cad4bf6589bd4d4353cb714249afa5ba86ad28d3596c0511)) (k 7 20 0x6d4bddd6b2022b48f2ccbf9c83691b672fcb3505779995215e54982cb244bf2ce6b5f20cd7a86c3abea79564397e59a6656ab660cfc15d5f66d6b6c8ee528a957ccb1dd26554919acdc23cad4cc96a92b7474ad23efe55cfc83495355459b5c5c6056a7c7b5ba864ba6ae3a7ac6525255353d5455f50ca32dc7f474ad0569dc7d54d2658d221fd124caec8f4d66e2e31d23d5f52d9723)))) (br 91 (br 133 (k 6 16 0x29a546d27c8b2048956c931057a4ea8299a7e32a9a48d43131731be4ea1aca2da3a4594a9b2bc93b64912b4e31160439f9831d99a8671a92bf) (br 145 (br 99 (k 6 15 0x2ec754ad1d5f27c914fd3d474ad07b475764ccdc3be6d768e96a3f93ea7922b8a6e93c4cab22cc1) (k 7 22 0x5cd3d49549174651fd0f28c93594792049915d1d13d1e63aa3ac2a7a1ebd18c8b27c9129249a6ea8a5a3c8ee2467a2ae449eae349d794dca793e92d1c29d3ea2aa236a6f3d5a83ba3424aa4cfd3d3bb4640a8e1bca72253e9ba754518c15cee4fa6a9ba4aa4ad5b2d707b35c9d4d4a515c9f3ba5a13f53b5d252852d50e8ea79379e91646a66c1)) (br 135 (k 6 16 0x19b27c631ed4f44ca35ad894dd771834750cbf05fdae6e4da4e29d432fe7a5d860acca32b4bf27e8e4e6264ac7549101bba3a6c92725) (br 147 (k 7 18 0x17723542c4a5a9a94a3bc049d53424e02a78ee9f52d431365e94e7ac7427d1d5cd66318f6a7d1c8ea724fa9e28d1a208733b90e3da26d92b44994b2355160c9f4fd134e8f63b82549d498df01204776086d254775a95a528d92964695ab314c4fa8c7b1cc5b295112d46f18e8ed712244cb3474a180a8e5eb1c36543b594e52880ace8e3586359cad1dc9b305395166628cf696b06bf) (k 6 18 0x26f774fc9f4049335c4e97a9ca8a7a9424da9ed911a5ea72c12ecc750926aaa8aa0abea4a5a5eaca56a22489b3330ee6c976bc83bb0545364bd2b666718c19cac31d1ae60912ad942a1a5a6c92f25))))) (br 85 (br 99 (k 4 10 0x8d35cad24d07555632ed3947501) (br 145 (k 6 15 0x27aa69ea968e2b6a662aa8e87a9ca901ba3a52ed5615354e31d0c9310e20c9f2251d284471fdc653a7a10ba38fe5da1ea1b8d1d25c9ea7e0ce2f25c8d21cbba1a669aa9d7ad912ad7) (br 133 (k 6 15 0x26ab1a8eb295ac0b042a55d1a69251e729eab2458bd295514e5631d66abf25499a829c94a5e83aa0ab251ac2bf24d3927ce329e8e2f53927eae4ac7497) (k 7 17 0x106ad26c50d5b4fd35a3ac24da72c135ce312aa8a723f99c7b1669f5390e8e8824195220cad27d634754314f0123a4e9034324d4f5992d4f55b4e60e4fa6a2f5434d4b52b4a51ed1d4fd4f47608a526c83aa5012b47f58d4f2cca189ea15529fa0e538d99ad1d7e26dae4bc6c51d82c7a928097ea09ae139a3afeb5d0c9535e3a54b12b684dc047d5dd39524e3364bb2548d2d4d76064b0f)))) (br 94 (br 133 (k 7 18 0x13548ca31032744c4aabeaf2ed334745d9424589350c9d9e94b1d4e56d56ca8a7a99adb274d523039a7c814d6474f5391d27c4748c3cc9caf8993d13f275949d4ccbb83b04971334fd3d28553a395a29d952947f366721a533205435c56122d392956d8e94622d3318d73145b3a7ea390251a0e4ebf) (br 145 (br 108 (k 6 19 0x12a51952bb4f51d15157d1d71a4e0667d20d65a1ac29aa6ea753ca490e0f8d63b92639aaeb09e5814fc35aa4a9c9c3fcd4bb4754e51d062092e9f) (k 7 22 0x97afaa2a1a6e43b2c49e7a4098eb59814f8be439168eaa6b7aa287ad73d6594a9f8acaa6a4cf5512b5579ba86a74d428e8ea4d965454e56a9e9accd1328e2a2abcdc8744cad54ac24dd339aa3a23b474dd3f54686bb12d44ebe8e96a998eeab97654a1e2ee862a2bb50c679a97125a569529eac3472a3352ecb0cfc9ec758ee3)) (br 79 (k 7 17 0x836ca93474d41a47d38d8153d3f53ce5511dd3f10451dc63bcd54f2a5b26053a38d394b49d53e7a52c6d1d0a89b29ec6e72c4adb0f14e08e59d6d676cae68d90e36424d11ad90e34a9c6353e8e5289fc1c4154477304a132ea72708d1fcc796c4cbb) (k 7 20 0x13538d591fd071eca71fca96caa6c394259c7f5f8836592f1b2ce71c757328cbb07338e724eae65dac6b69470f065d4d3f539472731c6c9964e94650aa2569760c19aa5a4e94259a7aacaca8d14f412b4a58d95f2cce35b5338e841a3a5295ab318e4e3d8f551513564e328e2cd4719573274d9938ee7199ca928e6ca6e89a7a71c7406ada54a6ea2a4e719470f14ead2eea64cd8e93)))) (br 95 (k 5 22 0xa9287271fc6341ca126e02aaa8eb19123fa8671a924095a419529a95e5d94631a3b0b4dcb3) (k 7 32 0x2e6aba9ea6a269f93a328b98f2428a64a91653b5cb5284ad56e4e8e89abf8a2c9e2626e369353c9d4dd432729ba869aaecf509b56d255fd3753ccd07a9856e4e9aa4a99a9ea75cd434dcbb41e8e29e3bd5cbb2a48d4749d27c8b23cf54d64627d7d1075344993a8e8e841c9d4e26a665da469322c065809a4852b4955b5895344d9384a9175191a361ca849d85853c6c774955ec1))))))) (br 99 (br 137 (br 91 (br 145 (k 5 16 0xbb27c91439c64fac73f17a5318c96ac42c9229322c9fa5ac52358d475154a527) (br 181 (k 6 21 0xa4aba1d8e25a9925e8969752ca94bc992443fa85271676b46f6155d969ea8eacc87254a7a6e8b166931015092693992a5a9e9b) (k 7 19 0x9112cc59be6d412655b6cd8355c6f21c9f097244b51c487298ad3b98a379cc09dc63ba226326e3792eada528b0a280a965492a8e9224a5ea888eeb308d2b479474c971a2293a5a5d98a8aa6c3d48d577062b8c65e98a5880b22caba2243aba6b2ce9326d2e5d85d9dc7337835923ab2c6e312d2f55158499cdaaea0aec5091a4896aa4a9aaba8262b16939ba4f2f))) (br 145 (k 7 16 0x2647f2b4a7139a8aa339265714bd1d234a8cdc56d3ea627c611c551524a92ee7ee308d25c7f568de5d8d24a94ec549c4fa724c97662ca49ca3a8ab0ea2ade5495197a5223ae32a4bb5cca79b8b1a7c914dc735be9f654e48d272c52a4a749e12a2adaa68aeab9af5121d6f444bb9f8fe2b413a5a9cb149f2ec62aa4a1214d7a4ac425526b7a529f8e241a925e85771976c9) (br 79 (k 7 22 0x888deaba7eb1992e325cd753c75305152c4ad06924d6912dc6569928abf501163272a4bb0b623a6c8d2966490e8a982808ea0bd23dcd4b21c631be4e4b976568a8a3a9796a92a6243b8cad454c935dfa284ad54849ca51125c871cd1a222b54a48522cc12b53753) (br 167 (k 0 0 0x0) (br 73 (k 7 17 0x1292ed1d4dca156d0749c1dd635848d1f5394a57b49cc5419768ecbc9ca9635e5aa29fa8e8968463e8a66f9b89596a8a5a98301234a154442a52beab6d73d4919395219c719bc8d1c6b0cdc9b9429713746a8a4890243a922990a4bb5e5eb126c3f4b530536195625e92e478e2c9) (k 6 16 0x3249b2a48d5ad2740992949822ba4e5aa02bd97635a0cc525cd761d011ac9714ca932c7d589325a9065d90e6b8ee3f5926f)))))) (br 131 (br 138 (k 6 14 0xa7532cc9ab0cc520cbf4f8c63ba4e479fa6187ecd5274f54d2cf2d5891b354c4d72cc99156712448d49d6a16d535255a62cec35ac526969c64192e599422ccb5574bb6194e4695b371624698b33) (br 147 (k 7 15 0x4aad4fa32942469669c9fab11e4bd1749f926a9ace3198a27a96c053354496ce491266ad58992ff06baab51245294f55b17cbf4dd6212a4897eb15ed3f2f4ad64cec29f063dad53d234bd3f5674a52631af639a220c7014a4fd234bd11ea69da7c914e5534ce6e389064c9525e9924f95a1d84f8c6548ae35ab4931a602c3) (k 5 11 0x13520c9b5b53358c8d5555112a3fa553d58c8d5894e50ab22849518cbf5ecb4a9))) (br 145 (br 101 (br 164 (k 6 17 0x555092a6955d534bc8558cb518d3525cc50bb4992e5387aa953c5d92a2545f14cd72152929d4f23cfe318bd5491662ac4429622727f58c855091e5d9022148323d528a9ae4aa9a9f) (k 7 17 0x24c58aa2a71c4c52a4bb25c0496254982979ae9f0d749c8b58ab26297a7189f2f69e5ae5f3527293a12a898a60b0e3e98aa72846f22d09545892ed620654bd71a8a529eaec848e3255575da4ea2916b19acdd8f05f21e8e4bac694a7ab2a6a548a94f5768e98b535e9af3127b25)) (br 107 (k 6 15 0x1379ab8c4fab5273049312693a6a3fa762547d49a34472ec632149daa294a7b352b53f9b81cd5b514a44f50a8492b3562e92b14945256a3c9022147523481589424a9764c95aab) (br 167 (k 7 19 0x4f41fd421a5167e91a2f8fa3d88b4aa6a62a4b7112d5b8faa993e4589f56b24628c52b485a48fa4f8e6a89434719e771c62a886b18fe93a22c6a5aa6b25633f4a127d626091a16d52187492a55a62a3cab08b08534aa23e92a4896a5095646aae39a4e9f31454a4e9b8eeadb885aa5b51244cf314a954d273f68ea7) (br 155 (br 154 (k 6 13 0x5e99e9791a954a4693f54d6345b24d625d95246a3c24b514550922c752352ae32528aa7a549826299e8303d3d926a7) (br 169 (k 6 16 0x50a5e9322ccf244a9454c52c49917aba90b4747449aecc91862f92eaba9254992a3a665dab41145319d264c8bd215492a54d4f4c5624665d95aa7) (k 7 19 0x5095a771ecc50a23d8d258932bb24ea8a8aa69327e95a549925a97662a0c589523d9865d98a8f05ad75acabe54c7533545732657aa6aae509225d95aa727a5092aa2ce4bb24d5758cb52a4a3cbd7ac4a9a11ec5214a92ed6358897aa5611fd152c48f5358664895284c34f48b5b8b72c4c329d5b49))) (br 146 (k 4 6 0x4892a3b92eb52ed865b93e47aa4a7) (k 7 20 0x2525da9cc551c7717762d4e2fa8e628e2969519c99dd1a3a6496f3f1932f4d53ba8b2ec5ad29da6a3289a3892a84858c25512d67253a9a968b52c4b7284a75c4a9534c5244ad42496a8b39ab8b712a9498962a13711c67e18a772ecad57d3597a5a9524c792a54d4f491122ad20ca127d730bc2555256a9d3b2152fa3d2424c7b3157a45986afa5e6495118a97d1c854a692478c957d2f9aa3b31)))))) (br 113 (k 0 0 0x0) (br 147 (br 136 (k 4 10 0x2aab120d2933d3319f2535cc94b515) (br 138 (k 6 16 0x1866496f374c53b4d53d4bd292fd62a2a626796e9d9928b2d49e98a6495a3b9964d677511669d89bac54d564c92b4b3a99864dcc3325599acb533) (k 7 18 0x54ea6c1d2c6f2fd47589066499e6196f612ce6b936419164f96eb8bd5294fc969eaa6a7299ac47533ea69f9866495a5ba765fcdc60d6b30d2f2dc9b35cb332c9f16245afa6b8f24fb073b2fd3fb3cf432a7a106c116c8d28ea9a5ea7a849108f49a9e50a7ea96796a9d966122a7a5ec527d0133d6e4048f4ed3f4b49f33d866497f25))) (k 6 25 0x3155b68c8d10c632a4bb4d90e358eec5906b3966b19862355726c7b292abaaa852852d54cc3326662674f2365e9d99725133a7aceaaa765d92d494a9658bb978b564c44ad166b1a5e67a52bfa671d)))))) (br 94 (br 154 (br 145 (br 156 (k 5 12 0x1572a258aea9da8ae33d4973fca7bba8a84ab27aa9210f77515c69d96f4369d27) (br 177 (k 5 17 0x55cc35856fa8a5ebbaa69f9eab68c52dd3f9e963374a5831974f4cd0b) (k 7 17 0x12f53d9b5dc691ed334a485126b52653d0931a596358eea342c545c66292eb72ac328a7157a8a5a94aea53abf4971a7e146cb2dca730d0b20e8649945424931ecc52c45d5c63b8fa97adeb8a92b0d44f54a458cfe6e28e7abb27a0c425abb5c6ae9d916afa37495bd3d4fdc64bc0992e5b9b2b0b0e949ea46a7e93dc43bcf4613f69e9f))) (br 147 (k 6 14 0x5398a41a5e67963554cccf4fa825894ea397e28ea730e1651a9f3d324aa8ee5f9924acc47f885a66a728d672cc8330e729e8a5906b996254a9c9530c7d4f8c524cb527d930719337) (br 136 (k 6 18 0x12f998fe52956a49fe599b29f94e9dab6e354cb32c4a74a53f3653e5f84738c58a823dafccf36471acf3da38e3294992bcab2fd931b2ed574b46197e5392aa5aab07) (br 141 (br 100 (k 5 11 0x21d4a97a7abf24c9533cb532c4f5295cd595549965a0e4aa7cab) (br 79 (k 6 13 0x4727e58952468fa4b8c3671dd0b59d0659b36b992a9dabea4ab620e8ee300fd1cab42e92234e342d4754d559ea9c24cb37194ea38fa5892b07) (br 156 (k 7 17 0x832c67d5cca72fc77d491a9f947848c3acaaa29d4a30d067ad0c930b325cab2ff223e88b538af7194a618ab30cbfad83bb0cab41c1c53ace6ca767f90699a169796338cf56557b2cccf54e8e2560f49) (k 7 21 0x29cab41d6324c7b1ad3f18c17b8ccf0de4b97ecb2eb3716a5597e9b932b32cea1aee4a977565415ce7e1fc6156549264939b8c37f996264cb5253342c935a4ff2ae5e294996192f49cdc9bd9d2d2cd335ccd963d4950c87286ff4a4ab42ec629283a16a8d9c7aa8246a165f88e5399683b8c43d0e8e83)))) (k 6 16 0x61cbb544ab52d775153d5253199ad6aaada98a7aa4946ab97649a9ce327d631c683a72aa92eb7a8699a0c4ce864394e56d555ad4f4cd639ca62a8a9241a7abf))))) (br 174 (br 142 (br 137 (k 5 14 0x26e9c9fab7a8a54d4d3f4cc0eea725db2b750c65a865b9b32f25f6120d0b) (k 7 18 0x13357d411c6b3986c3853e5d6755ccb51d617f9766c85318fa3abeb9aaf3961d67858ff2ac9ab5aa65d91a599476f2dda3006d955e1e54d0f1dd0b9d8d997d0d290e354d735dc932a4a767a5e9da525997e364cf2eca75ba1229c995b5332cc24d333b966848cb734a55551cc0d85fe1614997e97d1c7733d4330c61ccca1a76b5d963737)) (br 150 (k 7 22 0x57ca3a670756cc9585514bc5597e9ba8283a52718f667ab257a8253b14c79075154e8eaf8b59fc831c4a75652916661ac257962c53535f9c846aff5151d395250757d3e1a49f54c712fcaf2ac9941d5f648b1264ab27565326871b4fcbb2dc97ab20cab754c692c4995d8a7cbd57254c12c4b74fa0e41c4d09) (br 148 (br 137 (k 6 13 0xa762abf0f284c1514bb21e5d95f2f53ca2a729792eaba7c8327241a665da5e3bc2c29e1e85976608774f93297942b7) (br 155 (k 6 16 0x4119d3b16653a965d94658a9e53d3ac5294c9524b15948d685595b54771a9eaaa77512fc599421ed7e97ad6b7) (br 131 (k 6 20 0xafa1e8d324bf1c69cafca11069f30ca325cbb24f46aba66a794eaa94a3253b55d492ed33bb933c6c2c9d91a40b1afd0932ccff2caee64976619465794a37aaac5) (br 158 (k 6 16 0x53a8eaca76a5b02a288d5fd41b6aae5f8a72fcc94bd6f0f2bd3f30457942589564b887a753929c976298264aab1b10f56cab27ca72ddc64e98227e9e3499229ca1554b12757f0b) (k 7 16 0x28eab97e45a7697ddd5b2fc774ec7b58d4755e9e4bd4f51cb555cb171c3cfd4fd3321eb18b12fd2f4ecc32bce32958aaa9924f8a72fce3afc6c10251a777753cb7164b129dc613a55abe4bddd5b116b729ca1554b15f9770b))))) (br 141 (br 156 (br 98 (k 6 10 0x186b321ccf2fc498fea70d62550649902af04e970bf1a54a4a99640b246a678ca578554b97e3487a6191ab1) (k 7 19 0x524b1565134ed734dc931dce332464cf4cf162c3a3aa67fad689a5e67ae6aaafad6b1ea4a76a09c49eae6a7ab29f9feb5986b2b1e9da34156a7a3aaa9ea667aab2529867199229d9e9bd0caa87f4ccb330e6eb2965a18faa4a121666193e7f38c935894f545475950f27d1a83d7c4cd534fd7eb993e3b99e499c6316a7d0d5527d3d5ac935398651eee2fd652349f30dbd6547d4f60f0b)) (br 136 (k 6 21 0x2a297d243dafcaf2ac9754cc332471b3c832cda14fca4ccc9da67416348d152aaaa21555adc6a0d454f5254797a662d5933d44ca7) (k 7 19 0x12f4dc9d9665099f474fc9f5fca71663ba7e58aa6afaee28e59986e3585432fd734fd5f9ba26196a3cdd13979079d93f410fe59956a1aa63147f60cab42d2f50d3f1c6979569fa87473fd062b7374bd969320c8741d4354d0b286acafcff29cb32ae1e38ca8cbd0742c834fca74fcf432d611ad0734906208f65a95e32d3e558e2c9))) (br 151 (br 137 (k 6 15 0x4248d25d96439b30f1f4a554caf3f4b72c5533152a4993a4ca82bb2851117646a8a3b92e88a0d4f16753c9355d96a9ab64192e9f) (k 7 18 0x56c38ea29c98a4cabea9824d47b3b2cbb65c5ef0671a165fd6d3b54e7a4a827a88ce62ad2afa16c0a7aa58eea2b8e925b83b92a45a4d4b2c424e7aa3ab6cbaf64ba76a5b2ca9aec3fafd45126b79b8524ee6594255c2563554d938ccf31ec6ac68494a5dd148d54c65a8a64976a8942c3aaa9d96f3da1c3d4f)) (k 4 9 0x1451dc95285764692ea7add112cccb)))))) (br 159 (br 137 (br 89 (k 3 5 0x4744157d1127cbb) (k 7 24 0x4765f5759d071ecb10f6439624eabe5685292a8752d8a379524c93157e0e25a22bb4dca149c52a728e85dd148d216216872d84eac8d9b2ce52d474e391a22aaa9d452052d474711e55f49d929c94a578c6379eaad9167191a23ad94c53949d4e104c957d392358a0668b2ed4b1645118cc9254a95692d50adc1075141d1d8590a4ea5a12a6b214fd4b4bb22c9d21d2764a2242d6f1cd629f)) (br 145 (br 155 (k 6 15 0x4ab14a92c53d28499159678f64c8be84aae21225b3c7b9c98aa497656a9cc9294c527509284a93d9169e9323651a0f24ca9d3d1963a56adc50952a290a38d5a3da3a4c9625dabec3) (k 7 17 0x2a29ca8e54a9c5453953afed92acc92b4c32ecc518ab70a95453e3395142d4e4a9424595a61a725d895629392849f5bd2421557475866782752a5494246916429ddc655a4e27ac1294b7524992352d38c7d2575256956609773652752acaaba125bab33910e5b8d6bb1535156568cc3db42595a71d652d458beab96e4ca131d53d0c116cf364b727b51539fa4f57f5698a2f99261ac74f)) (br 136 (k 4 8 0x49c9f33cc34bd3324e9799e99ac683324bb) (br 142 (k 7 20 0x49c5cceea72cd577f956619ea5697e5d9c6272a7624b72a74561d675b55785aaa565533d4cf93a5f4310b03342cb7b2b0eabd0c39ccc9f5cd5351d4e14785d95391ed731cd274ccc3272b74bd7e2dcff2ed6628e9cae30b50d5f4ccb74bdc73d1477193261a860c9b2a158b50d396457e4a8b9aae56a7b437fa5f312cdfe39a7ab58fa41976649ea3d99e4a98656839adc839997eb7853b3cc98d9c737) (br 147 (k 6 15 0xc39cd0cc951d6b59aee53a8e64a86a799eb9cf49ecdd410539b3395ae5262aaa568acbfc7b21cbf52d5f5ae7a64c1c83aa65f90e5aca552d86a3c2cb7) (br 150 (k 0 0 0x0) (br 141 (k 7 18 0xd99d98a45a8f0753d7716709544f529cadd1d335fa0e5994eaca9ebfada4fcf456d0c5fd4766d5146a165f98aa1ca495156678a714f4333ce2a3962286a9b3ab9986d92c4cf3d51a0fa81584a520d6542455ddd554f56b213478588330c8d204b151d5b33cbf4f433a8e3d8b241acea72cd8b3909d4f57e20e33b8d534f9564a99ec9133ac962b5abe6799337) (k 6 18 0x5bafc7330cb1234872855f52d5722ca55f95e5598a6791ab8aae1c67755d9bbbaa250a9683042c9294994c48d545412854f71962a5b0e5ba7c83a9cc7aca9db3aa796b9eaae5bce483962bb)))))))) (br 164 (br 145 (br 155 (k 7 17 0x1545db8d3b25ca158cadb28ad58a124e5092853bbba5e20d877b151b08deabab2b690a9da1217b5b6e2b0a7a9cd44a14ed7f58eee5459b4e49355d1b979dc50c9dba8c52a4ad9e92ab690aced4c4f4a3515634193a6490a589521dc6725c635694e94a2c2d6725494ab6a5299a7aa294e458ce5694284aaeb7) (br 137 (k 7 16 0x1972c5592a5315156d54cc3d0d6325c71aee8494ebed4d61a8af254562c18a94f96e324b727529284832eca727e175708743cb7aba16b8a22a1acab0d7c294099763eb2ea25895a4b84bd455724d534b58a42545859b32f18a71929538eea9952859b34f) (br 101 (k 7 15 0x4bd7f2a29f58ca1071316beb187f2ecc354ce321d433ba67770f64b50946ebea89fc714fa87695454b5d57f63d6b4c543878c5ad658d7cff4c54550e7299a9c4e50f628fe2367f4b53911d3e971529880b5cca95d44ea1f430fb4fa892e544e343d4f5f4b12849730c9f94897b14852c4a999d5c2fa9e50ea64b942548feaf8a7aa2cb9fc53a62cbae297aa53f47) (br 167 (k 6 18 0x8594a56a1e9554ca9284c522c039e902ab92aa9aeaa2a5a62a1667a66544c542d61a38a556956a758cc3) (br 113 (k 7 16 0x1432fe56942c7d7cc513ea2cec354bca130d6122d0b3bafe9da86afddc54d4b87962a1a169c9761feee4195a99a9c50cee5595a5494253af64fafeb7186284a9314f25895a4aa7243ce26296e4a927a35f543585392c6a23153a5654550cb15b4854e65b5706fa1a165b8b742d4e54834c2d3329cbb2a52d33d0642d5a509874bd1b2552d584b154d8b47) (k 6 12 0xbaa296a124e957574bd0f27294aae8da1296ab2bb9434743d573bac2c3aee42d765868e588b142d5a55a52a7)))))) (br 136 (k 6 18 0x1fd5130c0de5a93a3fd44b72ccb1878a3d45638d986a9ca5135046191b52d0943d9667976a79678d976a2aae4fab6a9a76a5a9f51718a9c3caf19cbf2eebe2ecc92be262fd6f2f41c2a63689a0f33) (br 137 (br 133 (k 5 13 0xc5544b71849d57d92629763256ebba132f18b29284a715a5ba9ed592e5394333) (k 7 20 0x14b54652408c2c51dcb3254a12b50929e648ee949b250cb421c95284b3bbccc2ace5574dd7529d39a8acaa0af2589b2ada0e8dae23161e2ae9b94ec52850794d4c830a73f497594b11fd1b659525ba7c9889f50cbb2a53725d3332596529424195a5790f32cbb254b153cad2a4a53249315e2755525576a7d4d2d62862aedb32f)) (br 135 (br 151 (k 7 15 0x17d296ce1968ea2aaeaf85d95667a1d47b5a6e1dd6732d3757e360bea8b12675bd57ad8a955d3751696e30a93157e6756971b12afa8a84d4cb7de8ee426a2afacec39561630959c7db494a9d8cb2fcbb2d4b7beaaaa98b2b8cb12dcbb1c6cfa2a9743) (k 7 18 0x2867ad957366c9f59d4f5556b32aa796b531c6a7966a9d7d0709583a8e9eaa265a173b03fb0e93a3b46b997e9d966acb12a1cdca390e2d47d5154f276963e8aa8d9665293aa39fcb1a8a7aa9aa69328cc2a5d6529d3d2c53b27414d3c872fd8a19ea75dc874ec05afe4190e7194e8dafe1617ea327d932829e942b35ba0f2916527d572ad47a79c642a76858b75fa0f31)) (br 141 (br 100 (k 5 9 0x26e30ad267a7a7f2748b5f99e49852a7ccf7192b0b50cac8d2af95a5295ec5) (br 79 (k 5 10 0x53a527d294836c986678ee9e9fc38e5e58a0e529b253aa46cace97a8e8494f0b) (br 86 (k 6 12 0x21c53a72b5a1241c2d5927aa9294859267f8a15894ac34dcb3164a73fc513ca5a3e92640861a2c875d43d5556538d62c5) (k 7 16 0x599565f9c6539fca89ea55a5c58ad42cb7daf83783a5e7a8a73650752aaa7fa6e2fcfe4994a539fe558e285a5f6733c31959a18bfa8d4c5fa6e4ba7a62abeb3a399ca9167b1a729692959d5941ca97f8b3ce5294b5412a4a1a3859ace50b0d5150e6e0d3392a59f60465d1c718eec4cde5e83)))) (k 5 17 0x13a5295683962bf21ca118cc92d4812ace356c9355d7b4f65e284e383a0cb720e9f29cbb)))))) (br 137 (br 133 (k 6 15 0x14e2f98a71a3b3956d4f5544bca54141d670a3a592ea294eafa12a8cc4a11313054b0ec63569429493a4f8ee274c55dd5f649b327) (br 79 (k 6 15 0x25a97aee9ca9e37b8d273255b3049741cb32ae2cc9329ecb52d3156cc9939c64b8cb48d4b46ca42592a53966ada52bb) (br 151 (k 5 12 0x8ea725892e54b2c38d4f64b14a107962ab50f3641c6c52a50e9b9423b95ab0aed5b) (br 73 (k 7 26 0x628ee71e55593d545554871c4a34247930460a6ea7264b1274a31ccb5306528dab63e9424aa12b2860aa28498aa7194f538ca39ca464a68b0f4c42c9fa989531d13958a6e54982428eead2bc4ea4e60ab6b090a8394a3e96a5692e7e896ae2c557b245990e3bab6bb) (k 7 20 0x3d99252952bbb149d0bc77365614b5274dd1d53c50e1eb6a3a25a62afac27a98aa78c556a9c3da9e62992529425495aabb8c2d3d4e34e4b12d4a5264ad29d4515a71aa5770dd61438de3b89c9ee6ebb26e63))))) (br 131 (k 7 18 0x1c4956b516d916e1659d0cb365d7762af65895b27c632ccf5af8932b4a1594b161ce4b690f2db3d1475b53cc36280eca631c6d5785a8a2b664c6d6d55d45a1ca4a93f46197e55942c494e2fca71dc5f85a8a549fb33127374c54b28a16b9ba4d4330d4f27e52989925692a29d454a4c92fc5f9936d858c13249d99831a6cce52953a4d434cc4fb0cbfadc9c1b3455854b505339395f11) (br 155 (br 145 (k 7 15 0x1625489693212a32649d22c97314a114b3947526549425684ad452f50d769385dcf51d49e6684ada429dc65aea5a9421b9472b4bb256a2b6939ab90a99b8c544a260a86d190a84a4e5498a3055a1ed76a7) (k 7 18 0xb9aca5093b471dc8b53cb695296b0e9793b3d55cbb32ed910b335555b315510a7549c69c966a1829ab6936a49d2847b2db514ecc153e525f8772ec972fd1d50e5f0f2726ca521dcad365738e97e96a9eb0a6327)) (br 152 (k 7 26 0x15aa3a525d932558a8a868e9fab9e1d39176a2b6ec9a3abf93eb98a67ad5d294cc2fafe4c9eb476595f3f69e09d5d96a4c9dc71216aed4a3aafa7233a8ecb2b4ab16a5495a55a9d4f71c8d3b18a29f2338d554754b24d3359d4e3bc2c8eafd5b053adab9aa262b2d97a38ad99a522b43352d231de165fc9cb3) (br 158 (br 101 (k 6 17 0x1433393e5498a64aa31b514bb2a2a1cbd292fd5f52d3309f5beeeb1b0e6783e9527aa8a9f47463afa5ea792d475395154ba38936498a5dc8d57) (k 7 21 0x52d4765d43025d1d9d22d595ad4e6494757c6f5f89f59c7487ceca1bfc85ccd115452d13a18a49916715992e22c971f485236b2c092e3e8f260ad6a8aad0b4cca91ed1127c62acca3a4d4f1b0ceb690f4e51d51d0b5ad6d21e33a8a96aa2b5d0cff65cad3043165aa2b0285ad688a674f2ed4f234bc24d8aa1a9cad1bd11324bf30c9f8d967a8abea28b37f91b999529d94725cbb57d099791b51e175b)) (br 161 (br 147 (k 5 9 0xb12ccc530c61d6cd948c91a727aa3aa3b3d23544eea3a9e94ab65697ea7) (k 7 17 0x12e3bce5575c5555b429e72ab977295a551424a7a8e3e942a896637dbc6332ccf30d5568e72475473265a9d8ef1b0af9b3394ee36ff13967a3a0caa33d68e21c675d8a893a96a528722c6753c517187719d6d0bea399e8dada96aaf1d1827fab43b9c655aed4f231b2679768598a71a8eaaa76b68d9314511bccf28a42ab2b6a8ea7a9e46adc3c21ee353cf52b4af25cbfa2a12ada532f)) (k 6 16 0xde4ebf95e99ac7455650f425614ecc518a679c73950446d8aa08a3a7262b2d7359c169625099e4cae25fd6d3393d5551))))))))))) (br 89 (br 154 (br 127 (k 7 18 0x13e80ac4b1ace9baaa52562968b5524b14b602a7a724fb0c51d3ea7a869b87211b2580896c1d4353c6958a12c10aac951b9d9864f55e939265a85d2d4c12bd2639dcd434a53b2dcb152602658a4c94b1c6ccb197272055b51c9541a5ac50a592a22b09324da0ebb) (br 141 (k 6 16 0x19d3936423522a520cc1264b556ce649abe238fe2e96a4451a4dc31ddd3341d062ceadd747f49cc12c54936672969c6c335c469825894e4a8d952a7c6198253926ae9024ca5a5291a6b92aab) (k 7 19 0x101445475549f4e4d72ec9529c9ba66b8a629ea9ea397640b14a930483a5a65a967aa227e85d4e57151d4a419325a8889b28aa669132d2d1e54a58932a29965496a9eaea6093b4689996c0492a5a6cce58616b014451553c993647f082b151c8091a328e2a54f830e4abaa2a989fa4692a914b44ed1a96a6301162d727d391eac15bc9d09))) (br 164 (br 137 (k 5 17 0xafa6ec5584851c47735cfd1949b4e52d6c9264e5ea4a8ad6b952508ee88adcb532c5aa7d07) (br 127 (k 6 23 0x92a44834cd97615011bc17ca56126d3716543c9b544974ce4ab74f4ad05b25d678dac5314b40839fa3684ac298a458a5894280a0e9690a9c95a9bb0c9baec9f44429cbb4dd2d589fa4fb2cab) (br 135 (k 6 17 0x13b94a4ac535cad4e54d2ba9ea2a4a91e6593a6b9365da9ab12d451e4a22c9d3153d58a7222a865492a56add31275295b54d494b75fa725295256a624b94e4a96aab1769f) (k 7 20 0x254ab50c4bb0cfd2d47126c9f13b112a49ca8e3fa7a9b91eb1274791758a3b93641a0e5a854dc47f4442470e418fe88a9eafab75d10954a22508de5890b3d4b425a354f4859b9423ba0ead6185295a61c1cd909154a5a5895a528d347254b525c9329d566b82b4fe48b0c9b4fc6cb7)))) (br 169 (br 85 (k 6 15 0x2369b15d5122d0728ea920ea52b48398e865a93e56a66499074d91d5491ac125c234712a53183a3ac33f495) (br 97 (br 147 (k 7 19 0x3295c7132c2258a8e95a7e8e2a59823f50a932d4999cd1111c52dcc8d3fd2d28499c199642a529ba66a5a221fe99cdd2941d26770b1458c63ba2299afc6c85eedb3b36450cb54b4c6024b63a429bc09336a35311cd2953d825a922215b29f) (k 6 15 0x27a48ae69faab3759d4f2144957b50e6eb39fb1d4449f61c30e7724ece2450124d1d27cff4ba7f1b069285599993ea8a764993e4b9425f953014f5264591a4292e5793e718da8a989fa88c1d4b)) (br 95 (k 0 0 0x0) (br 79 (k 6 20 0x574d28d2d48541cad20e9b2547329e02c110f259426b8de855342b274a326c73939fa48ac4e3364a52ec97) (br 82 (k 6 24 0x26c3795e4dce4fd22cff46c4d5748d2bc6544d3711aa726c158ce5d8ca3787e2e9dc4895e7105d236ba8906f2bd13929628da66a90793f533339768091a95162ad49902c52d4d7) (k 7 20 0x1026729c8d41c469bc674ecfd9caaa34a9a9ea2a848a244a4440a5a971faa901896c9b368d219cde4e90246b041448d5364e9693640a26d7364102508d24ec9cc52a45f80cb4c5274954a5512848b1a5451945f3d539898de455511bca93153351e6e9eb2c7eaec1bcc141d55255391a63684a56c28d5546528c9d5cca94f5338e91b8786d569fa4d84d24d554f4a92249562922475768892eff)))))) (br 93 (k 0 0 0x0) (br 137 (k 5 13 0xa74cc7361c82c1a2245b64a127cf524531446be548deb75bcb5) (br 127 (k 7 28 0x5b52d5054d53c852b4812d49556419a754542563474a72a54357d3320e53936ab4dc26d422ca76b0a12b71278e94e54a7234aa24f9365ba12b12c24893641a525682dc956e42562c54f428469164912a56220cad4b58a4fb0d11) (k 7 19 0xa9234832b49f15c67a39ae88aee53aac774dd433144953b66d5fb3ab6b584ceb2b5ddd1d57e6e88b0c9d854b049da8e2d9476cc75112b56e50d6b51d5b5f96a244d9274894e49b5c58a0998ea9a92a82a893e9ca8a5ab644ccb5114ed872711a94a865393e3b9b26293727c836196b9ea2296810db25698a58a6ec393a6307))))))) (br 154 (br 84 (br 145 (k 7 16 0x62a9c834cc8f3d49e9629389ea4ea89b2c3658595393d54483609975a96e9f5b4c32653123c9f32cb12dca77193f20d0b29c65a195123ccb33d6d525a99b8c527ef51eb8d9e9fabb15753d960c69fa5ec6cf4fd9ba165b90f63) (br 141 (k 7 14 0x365495b66ec350cff2ad0b2864f66e2fcb120cc32d6e246a4420cab50d374f57e6091a67997470c320c5d1d4da244f6678da4b90e48a22c351c48a12a0abab1174478baab9ed540b4cf2c5964bd5f23cb156c977185783a8e5396a9f) (k 7 21 0x57a7a5192636b14ab2dcb53054729c9f2ec832a6a1a7ea78ca7e91a4f90a5dab6c319ecb524609865dccc62cec5b996529626caa2419eab69713d48322d69634932d5754cd2233cb730cb54f86f2dcc32fd3d50551141236da9eaa25aa8abaa4cb8afa98aaa4296a9997ecb3653b8093d364bf63d514ec7eb2d3353cf5a3c9c618f52fcd95b4b193a92aa976839c711))) (br 95 (k 0 0 0x0) (br 74 (br 126 (k 4 12 0x4893ea3ab6aa93693ac4d741ca51e499) (br 150 (k 7 21 0xacb2453aeea3ce56127c7535d3741d622a2b1608a4ac27d5b559629065859251d0755c6c3254740562b6a8aac94641c9cb7424196b1ac48328cb729cab4e4a9962d7a493252539a19832314b545474fd925395f11) (br 70 (k 6 19 0x4055e93926848b2348b146e761cd25b6a4624d063ab1446d3953d27405232ad4a589325ab64f527c2db5c26e4d91f1b3fd234e48b588ea41a4a4fb2c27cd78da4693b0511) (br 62 (k 7 22 0x1bb2c9124c9f23cf535d378d8bb3d5379188585a0293a0eb104291648ced631fd2753d575151113671db5375756298a4a41cea80b24a391557a469c8da5390639852339e4491c4815c5235b5695245da7633a928d906b68e26d1d4378f54a5a865d1d391d4934052748d6224acb4c54f4fd571dd0b2ec2d6476d41d92454419021e8e2a532cb14e4c915e9d926649629b8ee41c6ebac5) (k 7 17 0x3051b364911231c53f3051b49d8a6ca4aa5264a39494dd6f4ce4698ac283a7e2dccb4cd3f93982c94251119e649ae658d73149133d632d4978d8e329d0935d43635719182b4dcd94cd4726e4e35d072de22b111707174ab2dccf4bcd92c5334dccb8a8c49029d996c5929827a867b14b513649ac4c93d4ab446375d))))) (br 101 (k 6 14 0xfeb7a7b234451b3e9362d92640932b1123609c63e9b24f4c694992a3a3671a027d2929e89284c8d5559d1b31a3d622ea141f646408b296a8aa9aaeb395e4dbf48d) (br 83 (k 6 13 0x91add0b2d479264bb3fd1b20d0701548cd742aba5a9572dd26399eb2727b2346cff2c4da46d2396b048d) (br 107 (k 6 19 0x1368da524cad49128c8b2bd111732155b3e8dab149d0124c3e9fc28a464ccb4fd0948eb2748d4a4095e7aa5a58a36c13642d4c123646b7) (br 65 (k 6 20 0x8dace3e92e83b8d1120ea4c6d3f3e8388fab5429163c8fe51902559324fdfa57b252d3d42ea363fa8a9690eadb645cc9b1fe0eb18ee7aa8e91b04cf) (br 77 (k 6 16 0x5cd2552d633fc7f55d113d64e968f55b9feb19566788f5b364872ec5896e46a5a7aa4a579766cb8c54443939c649e228aa36969eaa497707) (k 7 22 0x52d153d5114b52552aae3e922328f264a22678f645982968e62d9627ac9c5450baba5a8aa7abb963233fc324871a4cf2c4994b4f52347922e46b395f8db8cbb122214a316c9352cfd4456a1f49128d2d3f5623f576468a58465aa4c6b5cd1b0ed2d2ecb13d58307))))))))) (br 84 (br 164 (br 137 (k 5 17 0x4bd0953c9b979ea8da6651a465894ec526e91a3699b2d1127cb74c4ad) (br 145 (k 7 15 0x951f4a743d4314c5927495588575db3c8314d5da6649ada9b893244a36794e9e85390e4bbd49338d62c50a323ca727a8b5892651cab94e45ac5511445d4f8ee9b92e41b2c2e8423287210ebb22d8a388fa4f4871f506296c658842a7cb165b0c2beab8caa7a7e5bb8d63083499463ccdd86ad) (br 146 (k 6 18 0x67aab5316c9351d410e397946a091ea553d8a5a95614343936ab5f9432952f24d6f0f4fd3330d3b21e5a97e9d9964f986418bfa08bf33ccb27d51a394f1b) (br 126 (k 0 0 0x0) (br 152 (k 3 6 0xc52acbf2d4512b4b7) (k 7 25 0x33dc69b9062055b13a9e8da5ab8d095f836ac59629abf364cb33e8626e4ad0d6e56c3c21e7b20d7e5a9b22029d294591b57e3ea1d0723d3725c9526ca73fc6358811d3a52a9e3dd1c7d41d564984792a3bcdc9b29c7d54d434cd9e29d374cc8365858b2ca741cb54f9374bd115f50b2454f1749f41d51364b140427c7f32c83429265898b3d26e5892e8894a7d61836926ada9e7fa0e9bb0d5b1b)))))) (br 98 (k 7 26 0x4bcff2ed0744c97c8d0b26d273d67a8daa2a797e2e95aacab6459ea9da6697a96379768589bcf5574ed092b646015255050e838d993b0ca714e6195eabaa2a0a02b11864794e99ab6a0a8e8da5e85a4693b3d31) (br 97 (k 7 20 0x19e52a3684a62aaa82894cd512ecad49c6ca7a7fa131d50551494bb9baceaa9378d90e97a6293ab63471d56d2f4c616832c420e7a92a82a8ab693ac65b96a21c834bd9115d7756cb749d3b36616528b749d62bf0226e3254f48b13d5d91642cdcad91842d834be7a9da82778dac698b8d1115a9bafaa093e364c091b3d53537504ad2c64e88ac65da6307) (br 103 (k 7 19 0xa596f4356d4f284ab3648f0c73766cee4394e4791d999565d942ada8eff26e9990e4793e55a8f1b4bc0696ea393e47c9cb1c445896e2992a18365364b7424a19b8b7a1aa22557688956a3c8c57a46a696e92a62e3) (br 95 (k 6 18 0x474f54951155d0749d3d14d7322d5b4bd6753d438d94747543939c688ac5310d94eca1438bfae68715d5b50d4f8d8c683a22ab9c6ab2b485a2271add37) (k 7 28 0x4f50b53a26448c657902aea827fa8f1d1bd071953b5344aa346d27442446a85273b916579629d9eaada8e9e8952754eb70b789a0e57a7c9b01d545254048f4a93a4da9491a8e831065897652a9e9dab6a396e83aac157434dc952c6464781bcf51446d2d5124ca2253adcb12555348e2625e91c4e1683b64ad)))))) (br 97 (k 7 16 0xfd42c6759d1b56d737ea924c912b1aaa648771fb234c52d426ae5691db388d48d255bb8cff49c874e559378b2489124c8853f5921b54a2ac2596a558ea9ec2c366b2219fe52a36365fe62568a14ed535ce4e9693d88c1cbb) (br 103 (k 6 18 0x16d7755d472748d2acfd42d6715b42d51255291dd828318d632169388ebf94e7e8ef234bc32567296168d942469ea3bb8caf21cbb) (br 93 (k 6 14 0x2b8c6b1cc4a902918e664a223796b133fc054a589aca8e942b1a7a948c7114752d56cb73fd294f4632bf072bd926ca6c26d9243a0e53a770b) (br 108 (k 3 5 0x23a4e9325a91b23) (br 96 (k 7 17 0x74af51e0e3bd4cb735d6705b2ac8d26d3d1d4b12dee63793b8591e7324e9691e4da0eb18daa5903294c54d21d67475474bd275861649ee6830839e82dd4f714b495a7a172304dcb4af2848d57429ebe97ab6b720e0223b572bd074c527859eb13) (br 100 (br 113 (k 6 15 0x2370719d5d224b12ad1d4bc6d1f5134bd1b51d234750a2ab1d515294bd579dabb0b54498a92a5a464aa4a89a9a4e9dc42cb41053aa292ab7) (k 7 22 0xd727a2b8abc1e16a3a4a5793b5359c388d64b4ad1dc854d91e5ba16731fe564d7495471b63656a5a8ea22b9a4e8327aa492a58ade85c8c9395a368e32d2bd5756555525514c54d4746b27457ade0241a46b79fa2d4af22d2f4754f48c4a95e45add2785a4b13)) (k 5 15 0x9d2c4a1488d64c9024695a448f3232bc0f91b2357caf5aa9696a0258ab653a231326c8b))))))))))))))

set_option maxHeartbeats 0 in
private theorem p1_3 : ClosedState 117 238 (0x308000000000000000000000000000, 0x402402000000000000000000000000000) :=
  (br 127 (br 126 (br 133 (br 142 (k 5 18 0xaea6691abe9fa9d5754d7a448bbcd55553a8e67932ab95ebd2a49b688d16496161d0c9f24c8f) (br 145 (k 5 13 0xc94d545544bb2c4b726b314fd5715253a825192e55e6a98d0d7b24d53) (br 161 (k 4 8 0x83b24ab52d774e54f4d531) (br 148 (k 5 14 0x1d48b2653b2845a992c32ee0ea59364b9265b94e9f2c42c4c529d3583af531) (k 7 25 0x1354fd3d2854d5046797a9dd6cc930c17b3527b49618c36489caf4c9564c568c1c51d316293e448ea9aa7a1925ba6a5c94a54d9451cc55321c97aaabe56ae264acabd1874f28547c391e4c53508d30ca35e57a64acaa0a7a49aa7472934fba94d4d4c950516595352ca62b0d3153cb2a9ebbabf3354e7e0bd61a8ebba633f57c9328d53314b757a772129f2f54563))))) (br 142 (br 148 (k 6 21 0x4dd96ab90e64986b6b165791e9baca8baba529364fac4bb137a1a8e97a2ebd4853111265a6ecea4b2b) (br 153 (k 5 11 0x14a539125891e689925d96737039a9cb15ea4a6196664d0c39a5a548ee929132b) (k 7 21 0x41896a725c7f5e9564495ebbd0ca330d2154c9b24d1730ab68c32c67e529124daba3285897652aa4833244995208567485615744b53aa6bd1524ea8ad19b8b4ace9baa4c745e4a45e336549c68952152648ce24d624ecdcc331c9f49d9649d2f25cc3a195a12abd31c51a7cad294c30952f49f4fd966195a96ac5259595604f672ac9331d8327d3f53d1cb3))) (br 140 (k 7 21 0x13927c4f95b3d55d51556e2b1a7257a5b3f4dcbb5749312db2ade91aa29c99f174bc31d6725cb3baac2be922aa90a93cac2a99f4d09d966bb49c896393a688ee468bb2c4c3235216795a969ba42a6405553d37575625ab2c59b14c39fafe18b3f5fd2748d4b4de2e5d827d3765b1e4ba2eb11dcc39599f29) (br 101 (k 0 0 0x0) (br 139 (br 103 (k 6 14 0x48a72b124cd12a53364a7252aca4892a9aa52549dd470bdb9916b0a8251912689631dc9755541595474e55e831492968249932aca9a99a6a9495258a6c67) (br 88 (k 6 17 0x2969c9169f98eb093ea893364a832d1bb3559992529864db02578575e92da3a826e98a999432b08b2a4b36198e4dd6c4acbd2ceb6b2ada96ca459a829c96a4ac675e96e54a6b37) (br 98 (k 7 18 0x14995aa29fa4e91a9696ca4a92e4a32b4a3906545295852352d3395816a572550551585211bd664d8af5c55aa526e94a4a96add551865452b52d6f4fd2754d2355d214ed333b92b68b2495062d5a5ca8e91d966e8390e9f92a4dc9554cb91a561544b332483525239695395842a6659cad7732652bd) (k 6 15 0x15183cd49caf4ad2dd374852d26c9d2255b57a9691a663a8fe5598e5b9665e9492453948d4b1dd2561ca567)))) (k 7 26 0x34461a95311d495a3a7a9aabe49a9e9bb2651a9696aed3f2cc49a5a5c94a539524aa7f3303a63a7e53ca5530a549aaa43a56648a3d9cb929ca34c53d21c934dd5e9692a28d29256618d69756c6731ca72ec94a8e548e2932bd674fc872557ac522c18e9aa965493eb129d3f274c9485499e8a1ce5314dcc95249f94ae6a99a2314a94f4892b52b274c92c6672758d51)))))) (br 110 (br 94 (br 133 (k 7 18 0x11d55c8725d4743ca32865951b50d4d4ccbfa3662a66a8d4d3d2caaad748dcd53f51e6208e3ba669fcd48549d0f88851d3d3350d3f49e524fc1e67eafaa6518e73d2949aa8ab1a9699abf3d625674c495264a54d55552c8d9fd0d274a63aa713faa827b3f46d5557587b194655a0c35aba8361cab9fb1a51afeaaa4e4ba7cc557e52a395b07) (br 98 (k 7 20 0xaaa5735216a2428d23aa7658a9ea3af69f8aa9629732e572925659b0e9394ea7a76a98eb3116658a522face3a94a4391a4998f1701dd2e49b0d3f1fca794a8a63a4f072a4a35c4659668b8d2b2a6ec4a5a2cab23a94e51a46a2ae3092dc25e56a396e97a4653a6e8b94f4dd3d1a449a4651a5f4945c4bcae52236ae9524ba2f654f52b4be630f) (br 88 (br 84 (k 4 7 0x23481194974ccab28d65) (br 70 (k 6 11 0x169ed45275b4a7999f6459b29ea571d41c3aca46d13f33b2a59a7291a562d33d194954e5114ad618e97335) (k 7 22 0x4e44b2049729d4f1cd5348c8b4dd2b3eccb2ccaac74b94f422d4e5ca528b8fa959d451d292847d204b5445074cd4e4a5114d4814cd470ac39195664a511205862cd3f27264a30b38b94e65a9e8daa20ab2b4bd3d4ce2291a86a284acaca78e91d4dc21d71695434aa9eaea7a369724cd546548e6a43c754cd3950d3745d1d236aaa3a9e942a2cac99a564f926a2c1e527f))) (br 108 (br 131 (k 5 10 0x14f2945ca34454594a5a9c91a5692a9994ea9c9ca9) (br 139 (k 5 17 0x265232d4af254974b49330d294d496a8ea4a7645a729f14c9748d299a95aa9952af95357cacab) (br 142 (k 7 15 0x551cd394c4a32945794a939464d4aca72b995a8d25ca2aa4812647f538fb4353a86aaa52999323795e319862148dcbab5731d53d194711f6a6a38fe294999acdc4f41b1cc6750ece35a52afa6e9389fa3a672b) (k 7 23 0x1474cd5b4bd292949924c7f1ac7754d27098955539aaca3fa9ca953c8d28ec314a569529e91b2b13e97a7a51a660a59fd2fa8a7a7713e42af697aa7471513f916b1a5c6b2353309f29485619469daa6998bf2757e5627d4e5bc4420c8d53a5e61c8d37098a7b5195aa64595a49a465955d4448d54d4e548a754d6ea1c3d45)))) (br 149 (k 0 0 0x0) (br 83 (k 7 23 0x273539ba7f1d43c9aa5b1b53d1141c2c2695a56d2dd272a41ad0a3492f455547f11ab4cd63a9f9662598e2a93e5bab255b0a54a8b1d1fe12ae94283a9296847474b588cf42927f2b48d8d9525ba4e12ab7264a52147f2a63a83ccc0af77235654c4b5556364f899a349f49cb588a6e526465b8b74f4752d485155272361e10b3d27c994cca54c63b29) (k 6 17 0x2ca8ba3652a22a896a9caccb71d4712663a91a8a5a94aa4aa33731d071f63ed3745cee9895d9e85796a8327ca15160e8eca4a942567))))))) (br 99 (k 7 21 0x10745d1948d4347427283c5d2599a468eace934accb424b92b5291ed192153122481474a92b4991454741aa649a464a88524a8ca62918fab552495232ad2648d12aa155a9c4fd56ab96e3b9864ca6a115529592665894ad4912553529c7b2a60e27ccb24ca75556d2ae1301202c5) (br 98 (k 7 20 0xeb294254ac311e41a6242a050f2dc9b12b4b50a5a9721e88d48aaa80a4e14994c3d6e8492b194a32048ba45010774a537a49269dc3d4512280906a2a2ea0a6f0952894c6d3d555352449aa5637a8a4d92e49c6494c5d2d58acc3a8aca0ea28d32d48c95c649343d6249d4a46a1298a54244ee478a34489a408bb6526d2f4ae4a48e8246e6a83a166c90f46e022369fc652b48d0f4f51758a62a9) (br 101 (br 97 (k 5 15 0x9f51a6eafa8693a46995251b24cb34f449a849a89124c57599023aac49bad509) (k 7 18 0x14943d2b202631294764e498838caa29aacc257194e94222a924d95284a3a80a6aaf25418c9b4c93a50a92d924e438fe4649190eb78fea1acf2b51c934752a9492706b3fa7647a8c9354c9b4f93b2a8ca9143d2b544a32849d2554709d94c9c99147545294048f3066a8792a8d05749a86c1a56b5a4e7f59827e6a4aa8abf93293aa295c642cc9b27ca324cca4ac750f52552b1)) (br 97 (br 89 (k 6 15 0x3c95a8d9429e9224c92e5accd1959c4687a95a7256aaa4c94a2371150d194fd3348942b142400a93ad7371fd3350caf4ae3a4f6365ac0485) (br 139 (k 7 17 0x1dd070895ba8eada6a26f3583a9292a628ca563fca52713557561529725aab6a3a321dc9f4192ea49169c8d7354b4af57d1995956508a52852d83b64245071a51147a561f48f54cad4596aaa9429396eb1) (k 7 25 0x91c2d5b5250109e94a46aa29ca8f294b55549d734d67ea9c1c931fc4ba325a9352e53d28d45474974dc20d4a838e2949325ad45274b48588a8a989278e8d69f28523465b25689393f1d46d2907260cd4b580893a0e5c942889ac5f25ca558cad33))) (br 76 (k 0 0 0x0) (br 96 (br 88 (k 6 14 0x2dca726a8ca163ea2e4ac9b45cb74665a5b25659a8a87a168e96a692a4475172352959a4654a168c8a64da671d4bd1b41d5b465234a66a0dd6a9301f234ab3ec8f8eaa28ca528b93eaf) (k 7 17 0x12a46c04a743d292d465275094650b23275224143294d66ead936b3c5c46493285664d8ea539135b3ed074752b94895c75512355d2573541e0224c9ac8d1d85a7c26aa726d074f9262c31d4ed2926cad4656626b3359e2eab)) (k 6 23 0x4d48312c6322c7b4f4fe9fac6468e29d8d64dcac95c9cab4be2291a629f12d41d3e5ba6655c5ca9)))))))) (br 142 (br 94 (br 133 (k 7 21 0x14b14b46c7f2a506a3abea993f3d24d4528d27294095b399d562b8ee619525195ea3891aaab0a662aa8b26533bbb4458d17352ef5f4d6cab6aaac5b1eaeb56b1ad62f96ea5cfc5de46b992ea2a1f5351c4c5af64535b2ae6a58459521dd951b5cd060d8ee5753f39ac76728d4f43) (br 149 (k 7 24 0x1174acd53f57cc75fca9146659524dd4668a8aae94a9bb1257966b0cd45f2a48330d7602d3aa1a4e13ecb25d37135a9a8a5d95e4faf6a5a4e9fabe952a56347127518e63398e21d5a3b9664b9064f95e688a1b2caf2cc974dd5348cb4d7d114e8a34dc9d5dcf44f98950cb149cbb57d5a9a986d913a4c9a259a86a298e4fca454d626c8e26794a4e9863bafe59a2e9fa4e9bac6af95333) (br 158 (br 154 (k 7 20 0x834dc58e7eacac2938e67dabea994691891c857152d27425619ba6658ebeb1aead1a6639aaa3e9a2b3dc5614c54b4258da1a9c6502ab455749caf28c711b4795a49f4690a9996e5dacc4dc9312d524f96646cb9a873f246a949d4b1fc935392751849b26aba9651ac49faa9064853f21d7604da2cb) (br 161 (k 7 21 0x17f19e638fe99ae254a363996f65538e229ea6618a72746b52cc355d3f4bd964b946752cc0e298cfd0f1cd094cd274a54e5989d6cca3658cb978fe8527eb28595712dd6f9fac32343d164b947450a7b28e22c47f6592e51aaf55) (k 7 21 0x2469bac688b0a94ab2b4952a2a723f98e54e7ea7246498da3788b24d0f5490ea38c65d8fe14f3f24d0943d711fd3a61946cb10a3facd554cc15a3edc5332cd614e5235148d6898651831e8aa6aaaa7296cf3653390857eea569b2d5b2eb9c8d5930d2f60cb32e6a3a5f455567f2727eb98f21c4b118cc94a5594444b298fb5596661527b88ff6d1f612645896238e675554ab1fc9f538cab6966b7))) (br 161 (br 148 (k 5 10 0x9d2acaf2cccb1f499082a75b5453b982a72cd572bda255cfcb131ca3) (br 108 (k 6 15 0x8b5782e308e255afe4693293a0c6b0ceab48c5721ca94dc97419329396e51aa6ad26a98ada519359caaa2d9dd6b1e49ab455557c46ab4a9516ca938459323fd1421a950f5752dbc939a3a66a7) (br 153 (k 5 12 0x599563a94a1d5a29d2a4c331cad01759afeb11ab2b48d2a67eb09663ba9c1996339) (k 7 17 0x4aa6aaa90a4c9565192eb331d270cb9c90ab9a62aaa6a9692d9398ea729d7f58d5f43f2e25acebb86b9caae5193948d5731d7741aaa6184ea2ca308b9b8be1e47f325063996263ac251996950eeb0906a2982349635b89648c8d58552a7028a5c873054a4e99653883274c1468fed1b281da9c632a4af28ccb1fc8349cc331e8ecf)))) (br 152 (k 6 21 0x1d5cd0f4a88242a2e9fa3665877548ca688fe6197341d954b2be59aa67d8b9d2cfb5866b471554d52353b6412b372b4c745c974fcab2cd6e419533316f29) (br 155 (br 148 (k 4 10 0x9991a3a94e5d95ed128d632dd4b) (br 153 (k 5 9 0xc32cc975147557cbb2a4a7171254a53b8792347f5392e08566b7) (k 7 18 0x5cd61324611a4b128cbb1455cceeb0946951899aabaa6a72b495258a9625ac2a726a8314a468d23fb4483344bb2bc8b25d63234a957eee378d6539622e735235555aca90ea5d9165190ab694a58ab55f0fe57976d1b2b64b315942af24e9b2688a758d653eebe52a8a5ed7354d6d2951754aaa05c1d6a6c4962da892b6dcd973ed635552f5866b47))) (k 5 14 0xbf8be539663baae38ccca3ac4a799ac6a58be4c96e45ace97cd50f4a499a8e45acf27))))))) (br 86 (br 108 (k 0 0 0x0) (br 73 (k 5 11 0x13e53b04af2eca94f5012dc999451b4ce42588ca4f828ccc8349ca98b976c34650b) (br 87 (k 5 16 0x26d6d50c89649666092a529765bc04d12750b29d17) (k 7 23 0x133639664794a4fc050b45c4ce7e51e86bf9f699a32aba82ab54d2727d8e8ba6e5293f4849d4dd1764840acc6d61a16854acbb2561fcb7589363ba4227ca2ace97a7e0ff6754c9757d5d4ce8657cb127d6395b1d370414f91e9b96655b04a2aca5991a9096e9ba66aeb0e0257d3f4ad2745c992748348495b253728c42946c327e8e27e9393e4ca463bb1d372dd4e4ad768ccb4d1)))) (br 99 (k 0 0 0x0) (br 82 (br 108 (k 6 25 0x26e99906468fea3aae29a2eb2aba9cadaaaabe8589ac5c8b24e9acad5742d1ec3152b6ac44fd523390e29d0cab256bb2dc44902499563fa4e4fa9c9b13542d214194ed1) (br 136 (k 3 6 0x2c59e61cacb329d0b) (br 149 (k 4 10 0x10680946cf275472c4bb2cc8f286599a329) (k 7 19 0x1254fcab20cd1484b72ec2ae57b464a5b96287a2e94976b332427da25794792966fb0b32646580a7e044b72554728d9e4e91e10ab3588b35da52538b9ac36547b3cb729d5d2053330cbb51d293ed822259251c99acca725c106cfb295294abcc968cdc2529b6099220294a2d4742c6302766e4ba8ecf46da254a0c85982a75794658935429862e657916d12547f214b12dd0f2ad6743)))) (br 104 (k 6 16 0x932352b27d2951d5324d9e999024da16bb25c4f5964b9268b932b332417aaca720c8746c7b1e4ab26d9e143929969b4dd924093e49a1659932af0cad9) (k 7 17 0x11a4c90eb994eaf23cbb2664dac453adcab20c48c832553129d969f3244948d67a02419024c9b225ca3a54af28c6b2049f58867a548d2bd92464b127c83204c95d8a951ccf4a56f4cd2360cac9325228e3fa1494a7eb9a329f5341bd0aab2dc93255824c95eb31374947d25582359364ce5657906267372ad57649b317)))))) (br 146 (br 82 (br 136 (k 5 13 0x26d6d4848d4cd274cd72349928ba569395ecf2dc931299596e49b0c94acca7) (br 139 (k 7 18 0x9d20d8a338a96192290a8e9c9a25aa4c33cd141a9aa987764a8e9cabcb72da5a8e25ba853b13948d860c9a8a52a0a92c52755e50aa64fa772b55c272a0aaf534d4831dd9e31946498f64fa529b16d4dda25196e51d374ac24e6e9fa9256e4ea3a6a37a5651a0cb2912914ed8ab3) (br 132 (k 7 20 0x24d130c9f18a47a765496e5d8d206f9db14ab5993e9d03fa0287acc876299e8d1065c93e54922349514e4a733d234dd6927d2b4697618ca92ecab204b933c8b27cfa4044d36a9e3a87a368ee54ad26892a2691e33b15391d49f404bb9d90aa4cd431986a1a1e5d90648a8e5793e5396626da34d) (br 135 (k 6 16 0x16556d4720cbb48c8f19e429165b97321544a115729ea6dda9ea4acca7ca462d94c95748351d236796a478635993e247494bd472148d949564a542d1151a690a4fa8294a032b) (k 7 23 0xfc8f29a2ab0f3b25c9520ca72bd45b9a6e2be561de9ebab14b6afab91a49b2848527662b24ae93e13f411f53530692b691a4d5295255327d2b59c55d1d5e52542315290a928491679869c96a59a528d1d49f30459a76ca19f4959527484c52559218a9995637acccf9dc6d57))))) (br 98 (br 100 (k 6 13 0x4bd3b11ab8ada9521536579472148d29017cad5e5192a5b92d4d96a9daaf174f44ad3750d45579769991ad1) (br 97 (k 7 22 0xb3057ac694a369fa44894b5415b495ae50959a3448a0295a5a9fa7e8d4c5494a55754d4346d412156d4b49351489578b31746d1ac674b54353c895ba04bb1d4a308ca45494cd654c45d404792ec48a36b29d4855b53d4266aa9) (k 7 17 0x16c87a034d20c5390634a752d0d131d19539174654357a028d254a327a80a9a36ae29daca42a56a08d14ac9b4650128d1a46d193052b236af40aab3511b68a76aa98280a56a2a1e91a6663947292430153d6359a4657a2e3a98e22e90c3e82a4aaa5d92a0ea9092f014f440aecb52bd5545d499a887accc7554bb40652b7))) (k 7 19 0x2ecc115e9da9e429f624ca73049d4fadaa1ca47d2e4c71224ec85126478fa9f4ae525c89348d3546d3f2e54e4fe6657a028d22eb709ba4ca15998ea1a564fa6680976c31268094251aa693a463e8daa6b2d42419122891a0cd4e5ca5e8ba4e9dace20e56499660b744943292ed8624d964ec445d893c451b2bd3e4690a30adaa19123a84da363890a9da7b29514bb535336896e2558e4de2ec9))) (br 150 (br 86 (br 140 (k 3 3 0x2c49548499) (br 139 (k 7 18 0x1675f4fd275042aac3324979b98e4193683a573304d92e64a8e49db54d3060e419593f8c649d94af2dc77224c96745ecccc19b93795a9291b149f09c7751a46a991639926438b24b9624fa4e9996e4c956d9) (k 7 17 0xc350c9d4e489314a724c5268249982c4c05553649553422b14a12356d5ea825c9564c9364f9925148d18a99a7655a5e4a93e5bb2603210b1619b2b2a4216d838ea8d4ad3d524366ca4bd0c97987275e84f92a99cacbd648932cc5f20c7521ca71dc1dd4e61a7657a5ebd62c6c2acc327d275ec8d09))) (br 94 (br 139 (k 7 18 0x974cc8b4fc99284ab25527234414e4b127d292752a9f942bf946b09929caaab598a2dcaf5d53530ca3314d94e4ee4cd663165258cdc2d6d94a9664ea524a47f31cb3afaaa9989c93eb14a4a39a9921654c5467511d3331cb33258b07057a353530ea2aaaa620e4ad555348c7d5893a5987f5857f2355357e664f8e224e3ca96a4ac2af962a9a66956c8a8c8cc74ccaf2cd8b2b) (br 132 (k 4 11 0x4c52b9aac265ada9796e4ec45494dd43) (br 136 (k 7 13 0xcb25e589769fa5299cd44fa34b71534cd5d236a2afa7e5156f3d28e9aa7eaf9925096661c1d2711aa9a67472c5331628d5355954d7f30ea24282e53eafb64c733cc32cc85939673654d5755f12ab11e5615f4cf5c8fa5dd44b34ce6b2b) (br 91 (k 0 0 0x0) (br 141 (k 7 17 0x14cb14f49d28527545434a41065e98a8691a4e83314b91fca183aa21d9f66594f4f1d4a150d5149d352e4c32bea641d6694d1c50d27a98ca5596683906a4a520ef4341e6b39077a8aaa32aca94a422c5074a66a9f0cb54c954ccab4e99ec918aaa89f33cc12bc979a981ac8af2cc83555671d4a12c49f36535a39475667a4d6672b) (k 5 17 0xaf4b5ad332e4832ac692ccc328451a6659a3422b249f4ac2aa5264a6a4a98b2758d43)))))) (br 100 (k 6 15 0x13316e3ba0e99a364190e65d952b4aa9b212752748c30d374a46f234cf51d4640962439365b95f17) (k 7 23 0x11b4246908d2e541908d291a128ca9c9d45c8da56a6a8294a2e8caaa84abca312b192cd3358c975454950d552e66a949124ea8284a4e91a2eb741c41c854accb40a861029325c34a13010f5665c96eaa9763a946c31298090eaf912ac8ce95946619470e72b4ec9340480a7644acd298d859cac892149329c6d2047d4f53f4a632848952dcaf26d5324ca32cd498ba46b1)))) (br 154 (br 94 (br 133 (k 7 24 0x1076798b06aeaee57aa2a5a9355294d12bc8390abaa298284a3652aa2a4d1d3f2cf6329298ca44caeca34cd230b8c8d2958d3ead8a651a66aaa8f4f4453912341a9e5b9552aa28cc3a5a4655a7b7753cb755e52b3a8e97a63430ea5da8e51d274fd394cd4f22cb290ac354ca34f453aa63b95e51972c590829c939c9324f976d1314a325cc394a2307) (br 139 (k 7 21 0x18a34956519324a916834fd3b23458d4b5259d535614853f2975541a47372c441a94752a51b14c973648d6185ed2e518d6b0b0c8d628bdb0c8d9496a399a2998a559888a8eaca92a5a54d14a53e2aa599ac9f4a4c51470948d3b58cad39061cccb1499725195224298aaa439d4ad92a46cad3f31d332cd8b07) (br 132 (k 7 16 0x32c0febb5894a3b84bb0d9f2b2cd074fca7106af54e56499f6b188359996626ca55966a8a234727ccb53ae29c89fd1d2b524932cc9f5889332ca75cd9f1b4dc10e9b994d130d6d5d94f55c831dd3e27ede9c8cb0a55d91a5c8bb589a22ed5367a735195a8723) (br 145 (k 2 2 0x9f48531) (br 136 (k 7 22 0x166b11dd334a54f4bcbb09f29c972cc774a636a4aaea5a76a799e58947999339785328cb320c8729d76fb32d4ecb99e5592e9d96259986a981d70e9dc6d73a3abea7aaea597611cb99f8fb97a673d25261c1c2644d5c91630a7a5794627c3b8a330c8d57d53a88519de960a64e99ae5696c82ad547d588519f55b4cca520d0730d76949672b) (k 7 15 0xa75ecb34ccc328cc54c54b5cd5317631cfd3751d7b94966a9a7a519865c819ea74761d274fcb36285ce4d3f4e667214ac4ccc32cca727ccb33c99aa89ed94cba3a729d841d2699ac6599875b49d4aacadab18ee99a76afd2425ca7266ee58a0e2ce8e9dd0c58f52c6abaa4ab249eaa9dcf4b1cae5227c6293f5357cc3625292653b2a6cf4bc20ece62a0e43a869ea526596667cae631b)))))) (br 98 (br 91 (k 6 12 0x953b94e268b34ce2e4f612a49b257a164aa442cf0e57a7e43a357590a8626a130112a63a129ea76bb) (br 88 (k 7 16 0x1474ac7532c1998e4991aa589541e56a3a4e94c652b4244b26c95544b949d0759df44a632b2a668b863acecb45d3b4ce5685a8f5d122a3a7694a6e8ba1657d5430c4a636aba664795584ae2b3246c72bd2233a573d5b406f4991a9d94a478ce9fc1cc328ccb93a1301) (br 82 (k 7 17 0x2bd652569ba92b6c5d3b23636a8aaba7683acd4f42cbb24641ae297a165d94e20d654bd0b63d3b55c9153cbbae96615741acaa7d45415a59146c245da3641aca2cea6b1e8da7f075556d20d37579b23aa9e9dc845c5492a53b3ed374fcb33664f9919d2f5d53f1f459abc752dab8a4f3b555375949590aa295a1301) (br 97 (k 7 20 0xa3ac6a4a0295a8a8150d3d080a129341d4353c731e52b25d1a1b50623a4e9599639a7e8d525710f28da7e42ae236a928153d22b326683a6e98a9e95adaa28da93ae2b394a02b5554b91d434a8cbb2964b88a328e23d9268d8ba368be218f29f976428cb405212e5092149146c7d4fceaa9) (k 6 14 0x305015552b2e5655048505d465533d31d2145c9d94665d345392a8c94680a3490a468c9228dadab190b46d234654e419194ad674052154d1b4ed5e81))))) (br 128 (k 5 15 0x7d609225498e9316685264674ee0e9f9b3274accb) (br 93 (k 6 11 0x26c831348f2547d1524db2ca72ccea58a7a519964c966b29871911e539964ac8c6196e839069194f0b) (br 88 (k 5 10 0x255454652913d8c8cb51622c742cb745cc130c9f) (k 7 25 0x4c51b58d432654725ca330cb73051113f474c5555753d46d3b42d235b56394a6620d4a10647a9691ca5311f56742d865b849eb699ac69ea8e9da4688ca567639824452a2ce6e932e4465115053151d8e859294453e1e8da3e972529825b95ea74ac0d29cc6453d1d2b46821174ea5794a8b819a7cab4f4a34c5729b93214622e46a9e8f4f95e54cad6d4dd436196ed9126548ea9c8fa578cecb)))))) (br 139 (k 0 0 0x0) (br 158 (br 94 (br 132 (k 6 17 0x42d4354cb72e5494ecad2bd0751d8aa193eb6a1653a7e9cc6d4d0cb97a17114dc4baceaca0ea1a7663a6ea3abe546232b) (br 136 (k 6 14 0x5750755d3f2cc8330d0b14ea5986a395f9fa765b59659c851b28b3354460d6343d4f56cc365cbc4ea74b156c9f30ccf658fe59a925c8712c53baa953af90b2b) (br 144 (br 133 (k 6 15 0x1dceaa492ec32bcbb24ca1555454cd4b54c5192638b145de36d1a8a60e7e93a960e68552ca32ae9e5d97328f5349d4f52c39a8ea324ece215315b5296553e4fe0ea7) (k 7 16 0x42a9ca1b2aeea5a56a9d7ca3a62b995a6ca972717250966b7116a92ed5a875396e5c97641a4695996599263882e6a6a5aee794a5654689354b154e9fa6ea5a9e51a56a9a8e59a662a75f27d55b2976648c324e95a8cb321cbb24d8b0708a94aea5b42988256a6246adaaea52649736562942be8d31b)) (br 148 (k 7 16 0x1493255513e97ac6a7d8d6f56d3b52c9f51d2fa491a0ce6e97a9f634ec8b515552c55f52eba4bc9d4c55f52c9f95c3d43042a56b32c4af29d234fd8a5096a1759ccfd2b4ee86aaafb476357f5253b6bda550cc94e5233155593c6c16d163aa7e5d93e554a129e0e2c664a633f4ecb728c97556870b) (k 6 15 0x28c9357ca70c324e4ea898aa196761d55a9987919559d92797864b15751fd5d27ca9b2c6c56d4b5fd3b95aeaae92f48d6db2a8eafc3e7e61a8664a724b9569da4ea3a5ea6a1e91abb0b))))) (k 6 14 0x41c90c65514689fa3533555315ba12b333c066a398e694ed2b94b44a927e8ca669192646d491bd0f4cd2b5450954d6632e7e9d95aa292ea8c652b424b95258eb115ec9)) (br 140 (k 4 12 0x67a1e4192661ca475594ad534d142d21) (br 132 (k 6 13 0xa49a256a82083a8af55b2b54125d9795adb0f04297c3d532ed4f4dc30c69346a242cacb75e84acac93194895b562a095b23) (br 144 (k 7 17 0x40a5259aaa95ac2b89925695263af47b0ea3798ebb936948b264d354121e64a52618b729c832eccb409363e8952c8e212ec33444b906a73249b2dccbc398e672ce9b83f6a53b28cb31c4854a49580a828596eaf312b28ea6196e539666399e548c35e8bd94a824ecbd51c8360cc34accba6a473f) (k 6 13 0x2cc97a82afa8f3151aa29d9a2ad93629f634ec8930566a68b395ca49faa29897a94c1ca0a525295a5b962a9c8caf12707541ab6a796e9397649a0f294bd7b0b)))))))))))) (br 133 (br 94 (br 137 (br 142 (br 159 (k 6 14 0x952c4a92629d2655faa94ab8a8aae9ba58b1e88aae91a7cab94aa9a9658abe889c6af2a6a6abaa0ace3049d1e54a9890a58a8aaaa22a70c23595e0174b5155a4e9c6608f63994eb7) (k 7 13 0x57c8350d2e5396ebca9a689453448b5b68229e42bbc8ca191fa296f29129afabaaaaca5ba2f312dcaf28d9b25c835b51f8ba46a1868a55a5535715954b2c5450534a94aae96e94b06af394a93a68abad592e5398217767af963254a51ec73274c18ba8a428c733)) (br 134 (br 156 (k 5 18 0xb53fa9ea7235715149554d2722c21a7d172bca32dcb922e93aee5b97699b6499a5d55) (k 7 18 0x51511cda964f916c395e27d6f3f57c9729d710ad3068a90abea6afe204545a260a8a569515154f572e4b7a08d110e53aeca0a9290a22a89769f1ba5c94e6c95ab79f8774bc8cab868aecb95fe82bba42578aeb1839941bfa8abb15d639f92f1f45c5193e6e81caaaa9abe4ea7e7e539a327151b192eaa88bb64b529d41274c14fd6e889495454158c8729c9d3044194e5bcfd76af8c733)) (br 126 (k 7 17 0x2da97414cd3f0f23aa955a4a972c52bc695954f214992954ba0a7e99b254d04a9f94e4a94a9f2ec528da469655cada40a8a5a97622c8352cb116c52916a2a5ca9886bb23ea29624092651aa6af4fd8a5083f92a5d95e649554d68ce49d10a296408ba95214a8abab5be8871d499a6a469c89fa9cb74bcaf20d2325c9d24ea2a7ebaabaa5a47415344e9269196ea9aed8b31) (br 104 (k 0 0 0x0) (br 110 (br 93 (k 6 18 0x3a3da3f2359c7f15d5f24c9f4bc2b9464fa96b9aa6a6a46afcc5335dd572aaa6a82af9625193e91aa71110ea98f2afaaf2941c57d233154d9fa52a0abb21) (k 7 15 0x484a34c4b10f24692a408eaae926255754bd4548d2752d3f989312561214d91a2d6355c975450951ab52909e4ba4e91aae8328aae90aa98ea8b93f5455324c24eaa7548e62a7a0f3f48d615cc975b49524c7f5752f8884c6aa75576420bb0753c771e531948a29ac952b5629f)) (k 7 17 0x53ab4692e48120d2f4e4bb097a9a964a97251abcc949d752dc0255545a726488b5b8a33248357a965dc84ba88116ceaa481949cb764aba49d065dca49096e2c976a69633f0ad524bb91ace98a7e9796f09)))))) (br 131 (br 134 (br 147 (k 7 19 0x13b3364c8b54d5f4fd5b38c934f44fd5b41a669eb0c9513aa3171514953a8c26c9825aefe518b99e93a9f20431986aaaaea79b299aa76b28d8f56ee2bea924a97252ab4bc97d20d3560a7aa68ad8e246d7d6d4d5865c8a55f92a6c94739) (br 139 (k 6 16 0x40a92b6a965697252af2a08eaaace54d28250d1c7d2e4ad15c9717d56358ea9c92b3328d6b0d11c69fa96b9aea57d1ca34e6da4a9825c8eb35) (br 143 (k 6 13 0x51c8322cad5b5a152d7db197f58dc65ae873f2d2bba4251b0ea5a8aa094b61d4160a233d2e6a18c13f5763ba7a9f917352e62e6b6ded79bea7ea08ee458d12fc976866b39) (br 154 (k 5 13 0x5855b594a52e47f29d534f5395cd8755421d77419a24a8be9c6bdd956963e8eba9419cae36d) (k 7 19 0x1a4bf29f2ad4943475b45d204552e5a1295552ab414f43a94abca92b6ab6a7a9aa58afa2aaa1d4a529c29c6951d692e4ea30a14dd51457d2cbba094750d3928ea1a22aab0cbb24d4b9e8e3186a99b271d55450c8d1586a9a974750ca5ce420d86a1a96bb9fc849d29a555474f67eca848506c995b651d4c9adb4117f3d4e63688a8b33))))) (br 126 (br 148 (k 6 17 0x286a48c6bf24d3345c9a8a71c4a31fc834d54a2baafa28aea82a5514b52c517b6ce462aec50a7cc54e575576da99906528fe4c9265d9569a91a5a93ec9) (br 139 (k 5 13 0x315392b5772e4835b54b254b6cfc28e729fc7c55ccc9998641cd49d) (br 143 (k 6 14 0x5b4a51fecab88d25892a6293f3ace54514a5fad2a492e5c90658a8a4acd49d07e3c96aa490e5592e5fa8a9a90731) (k 7 17 0xc31749528ca724c18731aaa8a5ccd481294c90d13155328cbf20d165a935505532fe7ea2ce4a583cd953f4c4ca4096da5a7e4ca66615dd810539fa665cd9543429760c23290b8d155659a8a59765794299a7e53d948b52864e04a92849f1a5391e5334fc418e2baa6a53a9456aab313a82ecc5354e4bb2bd6d1552a99a9d4d52ca32ecaf51d952a53f0e2a59465d992a530f31254b962c8563)))) (br 110 (br 136 (k 6 13 0x1634fc972548b5cd352db47554a12ee7aa494a19e824595527ca12ec951f5359fc841dd6354e7eaaca42ee529eccc30f352854954d3faaa6727) (br 148 (k 6 19 0x28493a66a293f50d4922c2eafc1dc815090a3a91646a9ca3b1a0cab1863596253ad66c94a428ca2bcfd5555c75419569a8fe4baa6519269f041a86a152a6a318631dd265193ebb) (k 7 16 0x1d4e2a52aca7284a910620c935291a4a8f254d4e29e7e5095251d1d72a6952558a2aaada2e92652902ae92a184a125481a2ab414f3f10d5f2ad2a9e9860c5992547b1fd4251926bb0a19ea82a29164a852d553d2ec95515539fa6a9f))) (br 158 (br 136 (k 5 14 0x172bab24c322d3f285554a5634ec4fd924391649c7cbb29d33) (br 148 (k 6 16 0x9f484a14f8be5893a5392ea997e516aa629776b4e4c3a4e8faa65da7655a4c485464995e5d9569c8faaa96a4fb244c592a6976a997eaaa9335) (k 7 14 0x156b920ca724d5d5053505922d4529e7e4ba6b1f5352757cb284b94ead57c21aaa9f2eed69c82e6cad5a92c329c3aa926294ee317f5350e8e0fa38b1483284ab4985d1315cb06d1a66aed947d47d6d2ee6a0eea31f4ab24c8d4692eb2a92be926418d255abc195724195eaaa7d3f2ed9321))) (br 154 (br 93 (k 5 12 0x31e5193e4990661a6620cc39fc853b14e4f94729444b1) (br 100 (k 7 19 0xbf28c8d4cc9750d5712e46932359276d2557120d4b444a55dd5749d395193e134935c5572e55f8d3053f1465c93e99a369f95e98aaf6515327c35214a5445565192e4cd434fd3154d7f2905292a46926bba96d5c85391a527518ce8d8a9a4cb928d5757a7ec5) (br 156 (k 6 17 0xca6894ab6aab8d28aa5a8eaaaa699d9495038a947d60d3f4cd4e61a9638d5e5c946c52da41aae5fa9a529864b98a589476d5c5452fd4d28753c8aba0a71fcf2a52c6ab2930549) (k 7 26 0x41ca54b255112e4b12e44b344935aca72bd995856954c6752cb397e3addc9f097316eab8acab0b36aeadea0d3e4215e4fc851fa2a66ab8b2c85334456d47e7ea48ab8d98258d1c53a424baae99abaa4842b441a321445334296a832c547b692a628c315793a96a191699a7e54b2a832529f252c8a969fa42a09d4951293aa76b0adac5528a9a9693a76bf3454936a9557429d7325ceaaeb14aeca66355)))) (k 5 10 0x815692a63c619c8afa38af5d95338cbb9f973214cc588a6d4e72beaba9f97729)))))) (br 113 (br 134 (br 142 (br 74 (k 5 16 0x2a691a973550d3f0a7c6ce491c85115c5555e47527ca3274ab) (br 83 (k 6 15 0x91a873d1c47b205895e5555a54146c34a6ab1902515215549dc789988a864fd1c62555a2a96b69028da6aa993aa3c9ca396e4096d4d565556d2556833f2c339) (k 7 18 0x17f2722d6f58d3f50d3950426a774e4579fad69190f451a555294bf27c991d4a32749fa8243a72529464fdfc57a39398b8a52753951ccf116a324e4e83055d1d231dd4354d3f3466a4d52150d7112479346aa18682a68a0a7eb1a0c9f529359cdb55f26ab3a429e89aa7290afe4ea7b471dc9cafe2993a9eb02b5d2d2349d06af96e71))) (br 156 (k 7 16 0x5109f5a82eb652a69504ad2042d56b55cc1ca8f212a9e8f260dd5a529ed48eeb5616faa683356d2728cc39a94e7d0e57149d4b28d1f9aabe5a942a8a8290aab6d106186a397e51a0cab9d64e4fa820b5bed45951d54151e362fd355056d8fa96a505fb654b29e6aa693e0de4250a7ab5a8345) (br 79 (k 6 13 0x1475b68eafa923baaecb814a97479f92a1e66b23246a38ca2ca8552d559fa82438ee5152b211671dd574fdaf41951558fe4ac5cb7) (br 86 (k 6 12 0x831f49fd1495145a3a9eab8aa5290ec14854e4a96f2314724c6391c6ca394e5f851be9464085fd347f634755296e4ac9c2948b24d062f92a939471f27f17) (br 170 (k 6 18 0x536a2a393a9fd6c951fc9adc5814f45c68eb0a7f4541aa65babe143455f5352553d5c4eb2705456361947356053f2ad065096e4ac5c2a93251d4f2be8a51e864aa7eb6a8321) (br 163 (k 7 15 0x156bf56c9324e3ea22a745c9ea852123e91a9634a429514e5f9434549d355397e57ac68dab690830a7a908768749c4eafd0e9aa8a528f6b28e634a9ef662d3d318544bf2555b8da973528b21b38559422594a5fc7cb2c854d14eab8be61c8c53c9e7e05b3f6551b05b272962e832824d541285216454d34a7e208a73649328cfa18651cd4a15354a29d3fa292a75) (k 4 9 0xfd9aa7f5761c955256d9ab2ac0c5d4b46ca7))))))) (br 142 (br 143 (k 7 23 0x5742ad2a56d150f48c8317f3f5054b5b6ba4c95a3d8da3990a3ca96b2b6a4eafe98a7a51b1e5f8312957f514954e4af1ce7f4704ecec8d4c565ae8f2bfa7a6892a3b94645807ed2b895aa0a96671dd6b5ed879f8e667d9c9aa7e60c9c9f9164a93a428fe518eeb399f17) (br 152 (k 7 14 0x474d4c124caa2fd0a275914e4e36d27c1d4c11549d057a59fa4cdb539a38fd414d565574fd675395acaf9fa3691a0c0ead1a3916a1abe8da469c955a981cd164c99e4fa15412dd559f929ae89f93f4754d6150d9b46d5d48e6aa7) (br 139 (k 0 0 0x0) (br 161 (k 6 13 0x1cd615568a90ac6a5aba9de1ce2afeb1a36a58ff7732535091aaa9a94a9ca2c73539873f10a9d94a9ad9c4a956b726a538e691aca5967347) (k 7 14 0x2734748d692dd1b49c21ad3211164f96e4ea8f3f13ab114b4856b51c77a995351cbf325a557e7e852ee2768eafa76a984ea9e9627e67a9ca3a0c9fafc77429925fccb65222a9a7e57abeb5a8e5b93e1e4931fd112152753963551235ad3f53992a396f452aa5cd69a3a76b193e91aa659d5351e7f35))))) (br 126 (br 143 (k 6 12 0x1355952915ca324d872d54b0875dd5e55a965fa4e51ce483295395f8eabf8875791a399262fd4747ca94a91aca9fafeab97246a4e5192aad) (k 7 20 0x25ea58ee5594f812557d1a5914d5392e44298a4aaaaa0a97496543a8611d6aa4083f56a7262cc40d28b51d3f2d5559ca82a2a6a4e883357355cd4153d5f54c539266194643d1c28d8a9f932ad27f3998c9d5107f9ca8a9aa9a28f534d6632358c52eae62aee55e86c396e98a4f29)) (br 154 (br 152 (br 145 (k 0 0 0x0) (br 79 (k 6 12 0x21d3f6fcb91b41fd725590a2bacb475748b45d06438d93888b53c84a7ca4555294f53f324874194f1b) (k 7 19 0x33a7aab4a4992fc8733d7328d4b29e5e93aa256c835faa69da966787551a7e45d56a78ce11b3aa2c872d4935392f21d4b2d533552bcb7197a29a214e5c9464f0ec63265530f25799e426083454d1ed4e5baab7b54cb947d5153ca393851a3eb3adeb9926831645519cab545633062e2ca8fa0c7b1b4b72be7f4711722d636ad51519820eca3134934a4b75596ac9))) (br 161 (k 5 11 0x11646aaca32bca929ea653ad664946a0aaab9adf4751455c87b6ab653a9329) (k 7 24 0x2c6a3abb2f5cd4b2e4bf28d5b6d5a95055da3b5693ad2a5aaa29d5e45a36325479fc855713fa5a768d8aab6a4e58aab2948c22d4a4fa8ab1956549722aaa3e5461a8a9e2fd629e853d3cbf22c5299258c9d1b24f1794d253916328d7351d1749d6724d065eda7645214a53f242d11635ed3fa394aab90e8ba544fe8e8b94ab9558a32ac15d3293a925a9469fd1d294e5635fa471f))) (br 139 (k 0 0 0x0) (br 158 (br 136 (k 7 23 0x15707d169563b8c6579524fe845510642a5b0ab1a3eafaae54e520ab2157c7958d573add52f574194a748d212dd574f89f48e1e3aaa65f957545234a5772dd922bd634be8f4502297e4394253d1d4b14f4f9084197abeaba5355) (br 148 (k 6 13 0xb5315454c50f5553bae9a24fa6252ea6a4a4c28b3f57c9353a3ea498752d55abdac67956a9a7e35a62619314f98b2315d4fcc1aba4e8da62c91929f93eb7) (br 144 (k 7 20 0x234a90863ba8ca727d4124d1f14761946a9a1e5f9a228cad64926850f24f9262b48d1064f88298aa6ea21ea3af2a09d4932aac2a5ada43d71123175a25fa925cd1c930b928e8eb68eec942abb65029e8e30a96a9ad668a9e852b55d98ae2a087727c5d2dd7224caa50d542a5863256b51d465f849d1c775796ec553ab6ceacaa4a7241926a5ac28fa4e9d96eb5a8e2a947595555c55e50943595712de7f45) (k 5 12 0x1dd4151d3b47d65aaa72b1a8ecea4eafcfecaa5ad69f94ea7abe3ed74b748d4d29f53)))) (k 6 16 0xb8a3ea1a5eb5a469ca2d6319c4868eafaaaa78d23baaeaf4fc57a54b129423ea7a2d462955e339629fca4b7))))))) (br 143 (br 95 (br 81 (k 7 16 0x2ba124295ea749c4e8a8d0d3951509104aec587f29461314b5192851ec811d52e1ae4e6329e84a4e8ea76b1a723a93a3dae4dd4d5094751152d2769c7b1aca71f84c9fab1a6a8eddd4b4e4ae419dc58cad4750f50d271ec6b539923b9568b) (br 161 (k 7 16 0x10d2d48b1247d4e4a117d5447f1d44b4bcc65443aaa284b6e634750f418419925698a3a87d725893a9ea1256ad67e92d0f475169704b568dd1c5398e94a18c9741a1e872768e95a2ca1e41aac9c88b2bd51425292d4971dd068eb2647483c3a9c4849d4251d3194347) (br 80 (k 0 0 0x0) (br 65 (br 185 (k 5 13 0xa2a72d8a1e908fe9756ca3a1eaea729e93d2752c49d0e1989f6726a771fa8b) (k 7 17 0x1faa922d8f15d7dae97121e928696a9ca4f3f25c9e9925aa723acbc8d95a84a5e938d621a7e2bd6d4b43c9aab686a962a3352749acf54b57509a384d53d4e68e752667ea4b2e8e84f1d4b521d5128e9f96aaeaa2c3cd49aa631d26b2fb39314a4a55ad1d878a2896948ce3593a9ea5d1d4fd0d13c408969ead64b87ea71dd1763)) (k 5 16 0x21e728495a869ba33a3a87a5c711d53f23a9d59c4bd2e43a2ca50f6ab))))) (br 83 (br 159 (br 65 (k 6 12 0x29c4a379b4c5514e4b1a1298ace88d847d50c754c54757551445672d565208a73d2ca86a8a9ea62475314f54748d5150dba468575052362932ad) (k 7 19 0x21e6a52aaccf12d4b0b2d2d631a3578ea92a8ac246a129c942a292a6b21c8eaad7f4458b2668ea789ea8b1d545093f4c52655a0cd772330e84a528ea8a5c8ee9e99e2587717d7d285114a5454f549545612ed4f1398eb16a7aa28491da29727e98a4cab435a7ad5b164c97288d1e46ad9cd67)) (br 179 (br 81 (k 4 14 0xa7c247556d0d3f52149d4122d871cc774d497) (k 7 17 0x4750f575654f56b3f535135aba7a5db225aaca3451d20cada3921275095453146da329a224586ec849d5454b5751d55d1b22d11559fa0e71d5ad6553d9f7307ecd5495c5112d4a6868289e4b952c8d1a4bb9e8ee569176318ab98ea88a82834250f4752719c773c916d1ab65691155c8b56d0f2b52752a960e65a9177343ed615a849423690ac122c772d5a293)) (br 69 (k 7 17 0x16526a98a1294a7a531dcfd0a6759aa1aa2ac64d50d5149749ad69e8962e763919464250d615a74a4fd4f56b1f5073903c972fd43672126826ea1224e7a98ab4a0a9ea1ad6919a2a4c3c61e8688ad694a1eaea62a0b4f1d2829ea6a88926c9a3b27) (br 59 (k 6 20 0x3454912786941a4ae60deba88a525ce7a1a31d4a5392ecaf9ad5da33463ab6a8a529fa3ca52b1a62a49265198f2baae6790693d2c124e625a468897687d3c19f87398d6ab9465d90f43) (k 7 29 0x11d2ec52a1a4c96a4692642a120ae3a3f946d149c51c3c830fd67e6aa5a425d9414c539486c286a1e94a4e156a58fea8aca794a43ac3c4b5acbb182839e8759aa1a50a6290a52a0abaa4a1e9e90ab5ab62c9327368d4b12d6316a369425298a4690a931fc9aa8da228e9e2727ea8ac7cd5215755b0a69ea8e87ae658c852af4752d49425312749968c8c204994ba0d4f1ddecad))))) (br 85 (k 7 21 0x45c4346315c4b90e951d4a611ab68ea8e50973395250d56d315752f375298b821d2a4b9ba532e55b4f66a9fd8c3b1cc5253fa3a6aabaded190f23246364c91d47f2047d4b89e9f8adab8ada3d0c208a64f5732d47f43c8523a9f9027e91a5aa6a4aa1e4e9352b53d3f4b5b1935b9d9d433393f43ca35ccae15eae578bb0ec4f50d613f53d43856abab29fb3928d214c52f2d5354a62e83) (br 93 (br 67 (k 6 22 0x3f4328d672870f66ca1946b1a8f2324c3c88eb1a46a1dcc331b2a298a948c636862711e4c152a42a18fa24d5e294c550d52b093a0f2a5208dd9e9464c8792a4a32655a83) (k 7 22 0x68c472bd3f18c7b62c19f670dc63104a12b53d485a348cce8350c41d5ca304a95a6341ade398bd8fc955252f62d6349946424fe50a229cade95474a92753d5ec9355ca358d3f28627a5eaea4207d4251a0d3b28a8e8f26893a9e90690c3eee27a9aa7639aee9333d2f28ece77)) (br 87 (k 7 15 0x10e8b12c5f51d4b05ca5e56a5d47358f633a9663193a38ee43aeea345c206b635a1a8e917a590eb991d3892a932bb635cd4b50cee5195a4990e2b62e0ee8ba544124cad0f33d50d2927b3fa8815a6313c671ee8e678ad3f5298bd8d432fa3a12c678c640a5ca32c68ea1251c5d7311d1683) (br 159 (k 0 0 0x0) (br 81 (br 139 (k 5 13 0x6792e5ab25651dcad55d0d475094e44d51d65d29314fdb1b4684a0c94a1b4b) (br 69 (k 4 9 0x13b50cd12477708d6749d5b1ac83) (k 7 17 0x8321241a7290a768756da349d8f50c5716543a72aba9e276465c86e9ea427ea3a86ab4694d432686b3ae46ca54754ba9625c8e93819256a9f4707c8e2ba86d197c7f1474e5573c8968499e973598c58e1e3a8d641a969193d3f92ac93750d4753b52c5720c41a1c9324688a3a4a94aa8c3d393c9315755129511594834e479474d14f475848aec74a5314fd2e50d2847520d3a77))) (k 6 15 0x3acd4c5265314a49d4f4a114a7745d091163a9065c96250a7b39121105634a5068d9324ea7a35b243c9424aa4245a86b5acead8f70f04a58ace4ca52a0a629e9528b93b1d)))))))) (br 139 (k 0 0 0x0) (br 95 (br 134 (br 147 (k 6 14 0x75509328e9ba5a94ac354c9d29c3595a8eacec593aa3a8c1a67e0f38352c7fb3b164e96955545206669cd9ca5205a71a54b4f57d22d391fee651a8e83) (br 142 (k 7 20 0x1791ba53ac6a2ccca3147392233d0ea90af288a825bd9d5399ac6baa9aa2946155b4acab0a836750e6a11e7a9cd1c7722c9993234b0e6198b18c446aabaa6aa5a8ab2a0cb1a2c14b0cb7b3aa62aad952d3d4e565276873f) (k 7 18 0x2d347b2a22a9d24b5cf55f2a74112e50886b084352ce48b1424ca8a5383f1574318c6b30d3352ca328497085998faa2aea9ea86618c64b947473a887a1aa6a5aeeb99869fd1ca12641ad61195164ba964cadd3327e99a042e4c3429424c95e4b946a55684355549584a15156d146a52054b9c829d5539046d4a538ec4f4fd4552cea578bf4728c8b41c841b23ad9d3fa3ae735))) (br 142 (k 7 24 0x57ea6aea7e4720d3313330caf37563a38539fa1eaed94596ce7ea7f35297390eb552c67e53ae6c7aceaea7616e8ba292e518ee22e1ea3ac299a629a84d51664a125794a4ee44539935f25d4b28d0f26aa9d1eca1167532465294a325d6d4d5479cd0d27116a5a8a518be3b8c66ea7e35afe618a9d1c50e7e3fa66a5a8a34add6d1559f946a5a1299ad3353444e92eafb26ca9388b324975b6733d) (br 161 (br 148 (k 6 14 0xbedddab9fa0d5357cb705fb6afe97a7eaf8fa52956c963d654ecc3bb9565b94a5090ebf9069fa7b39) (k 7 20 0x97374a1274b92ad414f4d12d5550811e4692e4a1266e2c48c54ed3f5152f2e4999a9b214aaab754b27f352848f775ad313146ed1ca1264853f58f5745dcea4ba5e50ad631a8e4293355085b8a96bba7e7e9024cb24a56241933d5cee252a9a87d1421467a3ada0ea9fae5929dcd69e2a7352ad5f5049ad1c8343d3f2853d9cc841d53f00e7a4099252aaa63c7558d415f53961d534fcb55566b1b)) (br 158 (br 148 (k 5 18 0x236a2a6b4f62d3965d5f52d3f18c6b4bd275fc4453a42a6a6492ea30fac321c25d3f15eb683) (k 7 22 0xfd3328d5f29d4749d4d2dcb3a4e9dcd53f10f5314e62a7ecb8ceb3a2d3557d471f4c925ca657868e9ebfab655a144b2dc6490abe95ab5a6a35abe93a2c45abd460768b25d8612e31d1ca352d3f4189aa5d2799835a5c7f28c8b50c84b384e95654a8e53a6a83285738d8c6a796e51c2403853a8e509d4a318c7f1acc320e425a93a09d2d4c3b3a8e8397a6711)) (br 152 (k 7 17 0x173324b754ca32bd634a54b4cd3f42411a422ad555d26545204855955ab1a524bd274857328d0610699a7f2126565a3897d752118d9328cb787b749d106a39869fa721d4c590a5eb1a52fd12925d2729ca32ceb9a52a594683aa84cb0c7b2dd532aca32e72758e8e2bcab1b4b718a948e2a8a4e41a8d9335) (k 7 17 0x87294bd274cd39424214a0d552f5153f4ce422e9065aac6b286328d1b21c97a7e839492f5354528e12dd1160b9169f94243d95750fea554c52adac590ac6a893aa285ba4e55b24b528652fd28e0d6b9a774722ca33254f2c6227eac625c8321e5335)))))) (br 83 (br 161 (br 148 (k 6 17 0x8eb44dd4f55314b5355152485688bb4752146e7a20646206733f1169eb02a4d7c3f916af95ecf982a9ce71e98aa2a6a7a9facac089d265774f) (br 141 (k 6 19 0x434c52728ea1287a82a54f4586eab2d4cd16146b0ab9ecfc7343c838ea82a7a1aa8a932323a55949b3a7235d1c99a8eb3a8298ac6a49a2c3ae735) (br 144 (br 154 (k 5 15 0x1d5395dd9728d4b515872bcd15857d20d315a57764db561cafb9a7b4748caaa733f) (k 7 19 0x15391aceb4896dd5055529b3d3454b4e46ad165d9235deea5deaa5854d6255529541628cfa29410cf8f5570e5de7b5f0604a5c3ad68b5dd67554bb6eac211ab71f4691ad5d25f025dcf53333ee2c7a7201ead2dd675a5392ed0f52e834f2bc48e7abc94a62a96b08aaa1aad584d153f1e536929ccfc10b755753d4cd0db3a46518bb2ad1d3750d5f569574a3a988563d312a57d434a3c395f47)) (br 142 (k 7 25 0x17798a66a0b0e3faaeaf90e4b946234dd25c7f4a8825590d42a8a298873ba05614f55521e558feb72c2afaeea2af26ea729f91687aa6a510fa9a96868a2d4cd12acb7ab93d27b655ad8f15b3955e7f230772bcc1424d14e71eb9a7a2150d4f54b596ce55aa6272c3aaaaeb453d4c4b19fcd463d7f2b6667eaae51a62c3a1e9ea7291853a9aab47) (k 6 12 0x29256a7ea6d14d151d410eeda89fb04b75692e2e68f0d1767ea82a3ce45da8f3d28aa9a9e42a82a59a27ecc4183579ca7a98a9f35))))) (br 167 (br 81 (k 6 15 0x1769cca5212b4a2cf47d1ed510473155d096e9a30f4354733c21e8b5449dad8ee35a6aa5b16a3c9c458ee3d99e9a97723) (br 153 (k 6 12 0x4c441214b72361a9caba94a62909238da22772ac60a4656a221ec972984619abf5307eab6468da5298a233f27e8da8a9ea6a93a2367) (br 145 (k 7 19 0x4a47b2ed3f2528da8e8492a535535851b18b216049952d5198a7edd444cf344949a24692ea38ea56a622b5652dc29ddc7bd18d68b52ccf07312cab42a36a58d63ea7c68d1e4255a8e6798b752d4c130f45274970cc7b58ea61acad1ee7e5dcf4fd1823f88e5c92a1d4a12548b5447f8d83e8aa4ab04b7569ba5d84a9a25c8fa9f54cdd14cbba392f0d1320d639a433152d3f49d574f8664b8a735) (k 7 20 0x5b896ada8a55b2edd5dcad5967aa3a72b0a7e5dc85350773114987a629f9769aa73290a3a72bba6aa6c86b694b168895b93868cf5274261e1359893b271119e9a27e97698acaa3a7216f472ad399aaef21305092231bb9856a1e60977734fd094370673)))) (br 145 (k 0 0 0x0) (br 173 (br 148 (k 5 11 0x87abe87a7f26bba7255ec6296b1a8a9cb0e839f946a9cf4a5) (br 147 (k 6 16 0x2d69ab0ea2a7d774e50f2b982629fa67aee1994a3ecc5575dd5166d4968e6a9cae2afdcc1cc7d61d0f4f8b8c84a53f6e6931474e6e6b8abe87d4c2dd163ca96a4a6aa393aaba8d11) (k 7 23 0x2be27cab52d87294a934581505391ccc53c8cec794ad493da2aef734343cb0eae9526e956869a353a394620d5e459714e5454453514a25abe88902b8a6a9ca8e5495f539fc8410a508ce5a93a56aac97a9ac62ad0688ace13d4d51141e0c539fa621ba98a728899ec1cf61eb99534e57731509445734c583afc6d57))) (br 152 (k 7 19 0x4f9462f92699aca1d481586ea4cdcca354d3390d1d095448b1338eaca7ea8aa4afa9acfc770dd2544ba3956aeb0e458d15749524c8b2ac738ea8b0f2d4a9a7a87ac69ac6c1fcb7274b512c41a8c9557c93aa902bfa1e99a9b27) (br 134 (k 7 14 0x182b492aaaacacca973302799b0651d7c68d1c8b2669e95aa3acb3f1472949328d4161c8b689bb21266888ee26a8e902a3a228366d8b61d5f9fc6c46d492b4814453352d5541abe106c166d2622d4727) (k 7 19 0x282b2c85634cc533f4d146c109fa68cd50926ab8b4655a0cb713e931a2a3a5ad2a28e61726e9a23f9763e95251dd54b61e424588e95aa398aaea0e7e292aee0d6354d738d921596661555466aa4aef7357d0f18a9328d339396b3d))))))) (br 163 (k 6 17 0x246279465f3443b5fc95274b9284a55cc7517cb55450f558bac85094351d5fd1b2b48d4f4634391b2656d4251d4bd315458646d1d4b8964854767) (br 171 (k 5 12 0x6eac284a83355fd774f41ccfd0f4e417cc35250928cee439572327e9e95668a3a6eaa329) (k 7 20 0x586425a93ab2a66949426e95aa8a5c5153534642d4a9691942a8ddee2c4a6acc982a893a5aacaa09a2a6aee5dd9d3d4256323a296aaae95ea89425551b425315751d5870216a4e9dc3f5256119d514f49928428b554e5633bafec30ee8dafe84a3a33a72c5abc065a256aaeee3642ed0e9e89664916bb8412955667c754923b1b4becf3f28c3151d2954112cb546ece5591633a7a9193d4ba730f)))))))))) (br 134 (br 103 (br 93 (k 7 17 0x3653d2ad4948c14a832a4ee50957570b9c8c7326d674857728cc3478674f30ec992ab9ac61949d304733467eb9ac69ee1d0ea7860a6cd117c371064e942a08b648cb914d4a772aeae1726895335275654f5415aece908a551c7cb7) (br 96 (k 6 15 0xa8a95392549d8fa0d3312b1949d2346c5906191a4e9aa2e8c95e9f09b61c8b525395454a54c7c952bd7d9aabe5ba9b0127aab8a7342c693aae9a2a0a72a52a4a2c8e3e1c68729c9b45d5e4f96f1d) (br 97 (k 4 10 0x972151eb921c89474af2a431b8d17) (br 91 (k 4 10 0x974e4813644b404a52752347467) (k 7 20 0x1bd2aa9aa53d2749f2848956ce30bad14e471a948f936a31c6a7055a949d68a0c9cc5c27e9b15c55cf5498fa9a00e2e45e66a0893a669aa8237a6d432ac45a22a745d3d18358d4ea195e83aa8514752948b59d4f1eee6b5d44a92aca74fe6a4fe8290c7d1b04ccd53647a7b27808ab06f4595e478fe4b94e8d28420e0290a66a983aafea0a2f1f458fea4a953d9ca461cd2320c41a9d1725d3eb9))))) (br 97 (br 95 (k 7 18 0x16ad94ce4e99525390da54a029c97251ad491204ab6c8fa57a93350ee2ad634e463544775353fa49324483b96ea192e7522481524ab5095ea54f457ada4b9ba5b9b293c74489524082ad1d3514ca138d4a00aa528caf38e3a9e91711) (br 113 (k 7 22 0x932842c69090e3fa96918eebfa0293aa5068aa348905ce4ea5a7f352ad4548d0657a951d23d3911e369529389ca8e57a0d015296e49d42448b2c10774193e2667e47a2aa5a9e938da3ba0335237391f52350db2c0a8227d5e51cc16254f50c514fd4b57d4d505232ae922027727d194e4a94f54244ad44093e4cabe8b8b29191628e80c9d4348d3d4e5422950a2f845c74992951557893a9692ad) (br 131 (k 7 15 0x13314b219fa868baa25aa2a2a521554ab526664e5494ce4f4d1454e54993aca8cd653d292529825495aa29565c976234b92ed6d37549908af48555514b99ca7b41052aca46cfd8d4f5714ce425a8a5514b95c53393c44122935251b5a902b28bb6095e5c95335) (k 6 23 0x2ad3f5a93250a42a4a025694abea9ab5a36acd9d5f4e46ca9642a929a8a6a7ca188c9caf11b99a9a91a5d4108e9e9b290a3aa6a2a9195515b1d58d6523a90d9d3963d499fa0c932dd17)))) (br 91 (k 7 16 0x8d454ad22ca32754344c50d494cd39899024f942a3aecab45ce310152a6a9e96a43838e3aa4a544529cab2744aad526475132e4a557836a95192ad7150b0428a9fb664e45a421426d2a47728d4a28cb94548b245499aa329e89fa64939469d116ad4e63aa08a91dc8b5453f4e8ee488b2549425cae2a2aa25accd832324893a8e916a338e22bf) (br 95 (k 7 25 0x9d4854e8ca3e2f8c6a29065d8fe448c26c94147d4d4ea2add4d4e323a7193a5d912a68be57b048dce4998c231a3e2f906ad284a323a8f8e39f94644a7a1d4d95447d1515290a9aabf112bce328ea1c7d0e2751b2bca1a7ec19471f83942a9132838de43a422b67257a929ea2a0ea6c946a9a92dd9a94228ce320e228b053a95426c93a2963ed1) (br 96 (k 7 20 0x3d54c9f2149d2b5392bcd12a43d205575b66a2693a44b02b290a5693e809728d28412a0e50858e3e8dcfc68ac7235f491d345c91640cd5061168346d3318d534d549534b9286722a6468e631a8a85284b95255a1171f80976a51434d53fb284d50a9ca7aa751eae2055e8b89ca8aa1a464e912812a45293a46abaa0a2eb0a728b8f93f1d) (k 6 17 0x22295264a12d4ad07120ca7134a13aa2a9a8438de31a0ca715b28ea79a871d1cbba095b1f45d1546c9b21e6a56a468f93a44b6441912af5ab448522c2995a4da2eb9)))))) (br 104 (br 103 (br 98 (k 6 13 0xaa90ab6aba4d5024a93a10a8d9168fcd54d43d1a7ea9c48a2e4190b35504fd22ca740aaa23e632255b28c8311d92af016a1e34d2652beac2a6a5e50ca7234a31d49b2bab9c7d559aa945566aa9) (br 126 (k 6 21 0x1f54354d7353d3116d2f3b8ce2395f11c9d1ec5b439464552141ab627297a7f1f1dd535ce2eaf59c750a28eabea791e4ca7624655a55395fd214f5493256528e3ebb12aa749c8d) (k 7 17 0x9564a529ea821fc7c8fabd2729cc136435a51d5cab57a764d9b25489d29c8722c952bc7726cc928cd98f887aaa940eea98ce23d0d1b08ba18be98a7b2f53d5e4787726ca354d35474d92bd2f535293ba76508cf435d8a553a2e93c555b))) (br 100 (br 142 (k 6 16 0xa3b8d351f4951579d9163389d2b55f43235274f410d5a45912a348d3f2ec8d4a95e9aa4e5fa7b1f12a52a8257a2b13) (br 126 (k 7 18 0x5fd2464693355456957d2f5795a469269f9322f9164d8ee3a9569dc84419469e9164d9325f8eb272722d4af28d59234834fe6a62ac64fe664e9354dc5d231765f95616aaf2fcad28c8b2347d9ca7e9393b524ab1d5435ce7a0d4a192648ad4a32fc992366a5fe471f05d5948b57a6618aaf1f48d27c8b196725d8ea4c93a4ce2b13) (br 154 (k 6 16 0x9b1a4c641926af22ca549d2323ea4adaa5e1d4b26d915254347c779492a91a4eb52b6418e249e9226acaaba3f3d13e8d07148a8e9895626aa23ac5499) (br 70 (k 0 0 0x0) (br 138 (br 158 (k 4 11 0x1dd3b4f97e3aa665d95697a8f712bd57) (k 7 18 0x13ea3cec52abd572924ed234cd2f5d94a5246f1d4834bd7e136aba7697aacc52ed134cca548d2608a52a5e2aafd0a50d5f5f4a393e41abe479363ba2e89cc498a364991eafae6a1ceca1cbd5e9d13a0970750d214bd3b23d762d8d24c89d5290a8d9164ec9d5f9b55f5448b2ad3b43d4351c299569dd947598ae28daae2769f20d6b55d775c4756354f51e4e4c65e91a66ad)) (k 5 10 0x1067697a465f20c71525575c40fa77ae8eacfa4e8da6329)))))) (br 142 (k 6 15 0x4fcc231a829e946a1c7c9f54c538764e8d24d9c6b3a2e9d91b1f52ada4195e9a912c13643a9fab98af20c4d27ea53f6868ca7a8f94ebf) (br 126 (k 6 19 0x16d244551857f525555955929c8909e91ac2a490ea1947358fa2a90a553d274ad5055327a9daa64993e47aaa4183a9229ec7d1aa495eb52844c9124193aaca82a4942bf) (k 7 15 0x2ed392a48f20c24d4e4f91e1f5066c9d4a35b43aad28f94ea514e388934e46338e3e20db29d93e8d2e29551c2849327d2345ca79484728c9f53c8f54ca74a9063a9f5495555d224a72549d5b56a1c46928c891f50f1425793a41946bf528039ec54ad))))) (br 139 (br 137 (k 7 18 0x2969988eaf90a94a7e8fc754912eb111d4b2d48f28c5b526726e90a46b14d91dc8326415f73a9b1eb3a969fa3ea492115950516a5b14650e2b51d413a83559ca6609f55d4b394a49d2da90cfd554c420cce3ac9) (br 143 (br 110 (k 4 8 0x565734c4738ea6a5c96ac1) (k 7 18 0xa3c84b5649622c6cf21e7ea4b14ab00647a0c919a97358a96a49464e9529091294822c751b4b92c67261d4b94a94b51365594ab08da3b9465887728d72a496b3564a8e574a50af28d923aacb3919e51ca57351c28e7256a8eb9ac58afd2ba23a546b55ca959ca35cd3b5054b5890615d528db3f4ed4b51c816545293a98a76951633564aca2a5b229471224a9030a0d022f88b9a952ab2bd831d)) (br 131 (br 96 (k 3 4 0x6ecd4a5314ad) (br 100 (k 7 21 0xab9dc954ec9c89f2ae629992a5191aa5ad4578568da52b82956655d9dabe2548f1fc7326eda56b2254d6326cc357cafacabb31a4ae2adaae1363b8bec8d24755f489204c59491a0165ca7c771b49b2bd312ad499aa4213a349029a94a5caac8d99c543b83babe424f8b99039114a4dd25612e4b12775b9a94116aad9563e8ff4928c8931652fd) (k 7 15 0x9cab645aceb0aaa9097216d29156aa91b332e52158494cc62a5697255d05152d56526427d8d52956aaa6658ca53b465ba54835a76ada9234a62a3962b52a48aae41997258aaaa3b766ac305f8aa829f9ba7ea66568fd22a949528ca42afa7e98a448112e43afe989534726a8cce458ab586c5))) (k 7 16 0x8acd54d374cf0aa1264aa6a5aadca562906558ad575293f57d4fd414bc7ecd5921024a94afd284a92c50f27d9f49041b166a4c99ec1943191392358a5598219ea926c9daa29f9726095d1d5b2b5596621036d254aba492952854d59545552e5933b59447cd5293664ea996a55aba56b2ab4db55d9d8ab52acaa6aae02d61aa6a5192b52acb7948a5254c99ad248d8a83248356cc4a53663ae3)))) (br 144 (br 98 (br 100 (k 7 19 0xbb25d3b21417cb751d5f4ec774bc837e91a98a96a788e5bacaa3a7697ae68d2ec834c66a0568aaf126579365b906368e63c91aad46c4b83ba3c9726d5a49cad234635188f936775291f49a2633c224b97e95a5291a9a8fa974ed5e2bd1324d6e8b0a32ed478faaa8aa76af926428fa3aa3695) (br 103 (k 6 15 0x165152a692a5ba762454d57d1552535504a757a0420d2325e6aa6a2a5ba76af30c8f0b4e32dd4d4ed156050f408774aa355501d6733552d29504a943ca38fa2aa68a757a76a5) (br 143 (k 0 0 0x0) (br 91 (k 7 17 0x20289ae44d64e979ba932bc3d3f45d2b48952444db297972539124895ea52fd3b02f9da2608b1b54a46a6d472fce36ca029ca8ab3a6c3b4bc5f38d472fd2e53851514ad5051351d494ed2638d13514ad24d472955e98a0421c8d2e4a54ec919aa26a49fa95) (k 7 20 0xa19c68d122ad224b91b2b990691a5ea4a4e49a76a550d3f53d4d5cc5d4ed472ec874c4859aa92a09faa2841a35494c5015684191ed92bc94a2c754ed4a8110120d651269eaca839d66a7ea9220ca322c7524d3b5295aa9))))) (br 110 (br 97 (k 7 20 0x28288a7a5da6a3bd9d23116baa7e88c9c8da5c4fa4ecc8f29e94529a46916af91e7ea94ad9f94d99a360eaa5235112ed3f24d3394a6b0720c8b28c534fc7f5290e42a7aa2a2aaa96e36955234b72ed3f94a6a9dd0d1d0529dc85408d24ba6aaaa226c972bf) (k 7 17 0x2ea51aa68897256aec9f26d2352c6d4d5119f9563d8fe3393e56926226919d50f27d315254551d3b2aca95cadd1b41c07d1d40a6a5ca923485b9d4a341d1f5246320e22948bb1fc854745daa454adca31dd4abf)) (br 126 (br 100 (k 7 14 0x4d4faa4a2a3caac7710aad44c4755a2a91a4b99e448faaf11ab72ec5fa3e4da8c6b26ccf48cee2b9268995e1134323cab135294aba1c7d2324d134b83f99e8fa274924d3b938af5253b2fd6e8b08ba495e9192657d711dd15266265ba769f) (k 7 18 0x4cd4a9ea923e96e56942a907d419429da925282ec7fb297ea52a4a197eb2c755a11f3555485295492ecad5cb0c950a722541579865d91e2ae029c91e4ba3ea19064ec954cd4d52d6948d324fcd46915325d4d30e024fa95492ed728eb3d29)) (br 143 (k 0 0 0x0) (br 138 (k 7 18 0x44d6e528ea4291a57b24bd93e6492a2871dba91d57aec0f5075293546a8e36507a695eb91f44593e8e91ec329d3d2fd5b41d274cd3b51c9f619724d97653a26a48a1b0cb73649b2eca744d4a214af51d7f24ca72dcbb3649b27d138e92a226498ef31575234bd334f5431c647a9e5baee93a7ab8a8f3b14a2eaba9da8a4ed3351523b2d243593e49a2683abd92ad) (k 6 17 0x28aaa9469eaaca720caf10fb3a369fa66a396e3ba4e5f8e3514959da8628f4557b24bb0817195e20e86c315ea192e3eaa5115f9264d91e6493e4a95f89a4e6794ea5)))))) (br 84 (br 164 (k 6 19 0x1fa91a3660987350fa7eaba89a366eb149d43cad425274251b1466aaaa1eaca82a6aba4e96e4f96a2768fabf01535137ea953d08f90b2758e6aa093aaea9a06f3d4d55584a4689ac48f956a6ac711) (br 154 (br 98 (k 6 15 0x81adc651b2e52751d09295010064990a3eb2a31a9a9d95e4ac6522a3a4e17f1f25d09534852be02b11234ecea57a3e40a4e528ae8b71f53602cf) (br 110 (k 6 22 0xb12d4976ca0283aa293a7a24551405278f94616d4a41acabf48ca71dc5947f8e94eb727c8d24c06d5350d3d58aca5baa28091a4193e93b04b9) (k 7 18 0x29ce33653b18d628097641afc9327cb92344f531245065c8fa5296246a8e8897680b0c286b0946aea02a0a4ecf364838faaa5b9861dd011f4b15f93f1d2ec8764491404b94f4b153ca78fa663ba4e23d632453348c9f4c5551369394e4bac443aec55d638f93eadaa6539c6af6796e2468ed5d3b4c4af61926fd))) (k 7 20 0x2ed092dcb1095515624191a42c652710b314f423ed29893e88aa64d8a194a3aaac9f29d272dd3b2bd823b95a47d4a29a7642a022153b6e911589328749c7728698a323a92252a7a3da22b729ca1ab57e0bb3bd0d2327cab23d272dca71ad9e2777f27ca51c52761c7455e3a9ea769382fe86919071d584dd2d53d2b4b98f94289bf43f4cf80a46ac922419766195aa69099e9558ca62c5))) (br 95 (k 0 0 0x0) (br 154 (br 74 (br 126 (k 6 14 0xab9752e428c25dc7c9127d554c4b749d1514e938de4390155d2e4886725c2fa194e8fa5f0153c914293e5daa238d1d2449f54d5b2ed2f4555e4dac549) (br 142 (k 6 15 0x854ee86b4b251112e48977014e4e31e53f22c67ac5929394e57c7c20d5e4f93693926c14c51923edd) (br 110 (k 5 15 0x47ac4a32955326c7924c772331f555629d9766c9265194a418c6c527c49b0499) (br 98 (k 7 20 0x4649354d1546c47a1c49e02c190a339223992ea748c752c63ca7e978fa91a4e3a91a459c6589364ba36c912e8c99298ada514abc553f5551b4c5193ba76609464050a47465731753b52d6d5255b53d5338d154c55546ca329d5ecf09b57992a3a4e49a02a49199d8eab7) (k 7 20 0xfaa767ac48d20d5b38c38cfa97a226c91ab949cb751d0720e265435dab67196e589074693655b2436972718de499469392e3b87720c9f25d1bae8a298a8680901938d6b692e919c67d28cb71438a96249a0291a3e8d6490e5794e0fb192e53120d82b5))))) (br 110 (k 6 23 0x2af73405a356d9749d862d9621a5821e463445374f24c8725c6b51c831bd3f16c8310ca35449722c7920499234c124d472e5864da96a996307102a7) (br 126 (k 6 13 0x17593d2c5b1929b2c4af2dd2351c971264fd4b49d925796251c8354c8b49d3f2c4af4c5730712948c972dd675aaaa8e962a3b8ca7) (k 7 22 0x758391e58ae49b33cbb2bcb7364a71769fa3660a9257871525514c5012e5151ec6b1472724ec11cc5b2af2306f2ac8561962399068d8b1608b60a4755b54d49c1d1e5b8b12144c49320cfa5b90146932c92e4752ecd94d80b61a9aaecfd154bd4b46493106b3c6c8dae4af14961a02d948c972c446add4771836a155d5349320d4eb51c71d)))) (k 7 22 0x1492da6494aa2a9e5b9626794f292532f48c2da465aa725390e3a92aa6aba50c4d31044b0e22809632c4d91dd451dcbb44465364991763ea9ab690a3aad4a7a960ea5b0cb79483ab0cb15f48b274c14ecb78c839d3cb94ec6b20e62538454f51930cd991a5e89b751b0954ec911c5132bd1164913609766e9b261a4f1d))))))))) (br 103 (br 136 (br 94 (br 91 (k 6 14 0x4bc754b50d4cd631dd233253d0e39793525c9399a5250a469ebec9da4e3b88e7aa471d4fc99a4623a9d0f) (br 84 (br 142 (k 5 8 0x51c10a5c934cc9d27e919de3e8d91691a7e59e6693a9ca5) (br 83 (k 5 14 0xe34588e3d8d62992f1b1dd4b4fc147a2cf53e93c8ca7ccd1f2430f) (br 80 (k 6 15 0x126755156322d494fd3330c4d2745527e7f424cb25c5522d3f4868a8d9469998695816a5cc728d4521eab3d) (k 7 23 0x79435867d86635a465293a9756c5f0f4e322e8b1d42e7514f4fea3ab62da463a9164e8f60328da2e919fc8b71a4ea29f69f43c26aa2a1e4e8967f4f89ec6d214fcc30b6459032b435332ed233ba3e518ae51ea237a9a86ab290a1245cac931aca347c9d4cd235150f0ee919d52e08e45a9eb88da3a8f69f04a93275234cd0f93b2c87)))) (br 147 (br 83 (k 6 16 0x2c5451ed474fc9d52cadd251b48d334b51d17171ad64faceadc35412b68e91665a1e8da971f28e4fa4651a674f) (br 143 (k 5 11 0x14b959929f972639eca517265d050f2c45065699a969f98f1d) (k 7 19 0x28b471549d86a52999928ea1e6501f4f9552748152d4151a7e58a3a5ce4699bd465ace5c98e4e8f6831ac8525559514b12e4c7a48fa509864ccc3284a386a5ae31714bc7b52dea50a5a7188e64a674f0b143c6f56c8345883564a14351d1072d214474be96ae62ba1e65a542bd6d4652821d468db2c6b294a12e4634f843516b932c7b27c4721cb126aa325aa153d8630e672b))) (br 63 (br 175 (k 6 16 0x5ee4690a96952e46721d1b22c8ed1da765c6315e56a5a9e49a369798751e465c96799b2cc70a12545090a40a3ac752e56c38ae8daee87a66e3) (br 154 (k 6 15 0x619b23d8be5892a94d9c752547b2c4a332d3b17e8e02d5293e8397a3699cac555c34352b8b90ee318694962a5a5e9da8f4f) (k 7 22 0x61a972f4ed73325455ad1b53d235352d2470d4cc5054741a965d8a1518a51bd4f1f54b28d8699962505af1bce386a46107559680343cb128d3352d734ed239ecacd4d1c7721c9715c8b6355b5057d5853d4bd095d54d95a9207ea38f69da9e3792aa5962519772b4a5337aa8a46e1acb))) (br 154 (br 83 (k 6 16 0x1472da7b28c5356d63a3a664fd618e9631f57d5511d9fad6b1a8ea4a3f1b2be9f8b63b88e9f52d4f) (br 101 (k 5 11 0x2569f204c320c9924c51e3ea7a8d3346c5505e97) (br 92 (k 7 20 0x1044b92a9db22afa972b3ece31f423e6b254c63e9c6af134391c483554951c46f1ec372953f17caa30d16578eec6a64851418fab6a7cf425ce356d7330d3395ac4750da248fa528ea6c825e5ea392b2b4fcc69f) (k 7 20 0x14d26af1cd1722cc7063959168ba7c9923e95a962ba8d3315e29e631c4e3126a392e4588e41abe5e5191725cf646cf5484a345d554ac4715d95a369f98c97364834f87147c3ca8a755bd1b4cc998e8c7438ceb9a968bad6e34cc7b22c7353c35a5c471f47528a9f2ed6295)))) (k 7 24 0x2c71f30c29e8a4593a4ac8d7527d1b554aaa7e63aaea392b2b2ee8ba7eb3ab6a09725790d51c8753d5f59d5756ca528e9f31d419594e51d6d5dd4f524cb5153f29e5228eabab643aecc729e662568f9f665a8eb3942a792a9d31c5798e43942a7d549fd165ef507ad75065d8f2498ea239b29d2858531e5e9fa96a7850bd53f6163e8da665194e919492868b3d)))))) (br 122 (br 88 (br 99 (k 5 14 0x9eae4ab165852048928499a4ea8a9cb75251957438e323faa2a4a4e5ba54c3) (k 7 17 0x1351fca349d230763aa392e45a8a3fa4ea8976a4a1ccb1acbb22c7b51d275f44d6a2ba916a4a4e50b8d3b95a1e91a5432d191cc8522d275b64612795994975192b464854754548d0f71ac64d8ab53a7cb721e97a6629440a744d10fa48ea45a6a952248521e7d7189f4784d95e449164f9f44d1d4b9214285029393e9d0e34d53baea552395854535504a52453b95d756d12b47214754563f17)) (br 97 (k 4 13 0x4ac490f4651348b1e46d484854553d32d23) (br 78 (k 7 19 0xa4cbd275cc7552d3f23ca8c7d3b4cd2351c8a9ec57254751658d22d73506a299a76a3abe93a472b4f44d916b88d2aaa8e3fabe4cd5f65d3f51d5795a921b64e919325bc342772f07f2c8869da8eb9cac8f3ec752550d4fea25393f45d2b23e4e9f) (k 7 22 0x4f9fca3aed3f2bd2a4184aaa9173898f511944a934a1264910e42dd4a8fa662949f4256326cc7b6a7ea2a821ca6a2e9b475256268ba9a899c9c9facf5f2ef352dd23504eab2aa34d15131aa8936a0cd63e4f8fe147505075113656af96e90856d1f41a8ea4dcc63938970f6a0cad650e2bb49d4729cab9992b2de470d0d2539568791626d2f4d547106b9a66a3a972b2ad0f3aa465badb3d)))) (br 82 (br 134 (k 6 15 0x91b8ca34ccab1d4bb08e9b255272dc8f0274fc9c77b9ac68ba4299a4626e3ea39766195127cadd045357d4748cbb1349a906a7942918de9fa4ea3b0e56b9) (br 142 (k 6 17 0xb2a8e41a8a99a2ab0bec6456d5845dac33b49d334ac7c2ecaf54cfc6195e58d2cbb1e4a320c714fc9b1a47749d252bd2a12a9d8ae51aecaf30d2723d532b0bb2be569aada5bc84a7) (br 146 (br 182 (k 5 12 0x9396e8fa6aa59371753ca73ed454cc9da9e61a6721) (k 7 18 0x13330c9326ce328c7123c6d29e95a66b4ae64d94f354a5151350f32452e2e0466ac5ae660e7e3269e61a662bca952c7d22d0f5cd172ee5653d44c4adc4ae6a30cb738d3393a46b2a8251c93cfc750af350c39592671aa5652854129ea34d0a5a471751d0948e569f91e9f4cd4111471c9c4f9369f916428ae478de91aa572112a95d9564095e5b94e9d)) (k 7 15 0x594b6ae2a3acb1f52449c7d25e9241a5e9f53449e9ea3a5e8f95e61c85552744d5725253b8fa9a93a8eaa96f17192a4a2e9ad749ad353b51d3348d7293b3a5784597650d8d3b51d2349ca358855e9a97a9e37cd441c9d47285872b)))) (br 97 (k 0 0 0x0) (br 134 (br 92 (k 7 15 0x1365d8ce3fa3e428e67b48c1ec8b59479a88631dc7b29d3648ebe4ce4e75096a38f2caabe42aca6910699a6441a4e24e833aa7c95aaa37914b711f46d272bc8b25c6927e9e32c9f1a4ee03e832ac6f57d3325d1f2ed360f69fa8e8324a9accd239596e95) (k 7 17 0xaf01d464934f5555791d5ba748526cab15c9732e3e7193e38e569191e8b94e5ba4e514bb32c051f4552bd1b0fb2b48c4cd235ccbfd1d615b5598fabe93aaa8d8aeb1c992be571d4aaa45d96e8ba363295e4293ea1)) (br 138 (br 78 (k 6 16 0x5cceca14cd2f58499c7c8f2bd47204b10bed747552445256a220d3693a664a996631bc7f48d5751c8127d33267275889f26d5e5dcaca7) (k 7 18 0x15122d3519d1b163998c6b124ce32bcd9284458fe8b9465397d5b85cc7d2b46e6a8f9468ba464fb24d9174a129c22ca64dac51b496da3a9b4496fa312318eb63645479aa92b694f4ad624d8e26c9f44cd3524c8346d23365f693a2eb093328d61276a794735565271a49b95cb428eab9aa36939274cc8b4ac9b27d5531d235894e5796f1d)) (k 5 14 0x8cac691aae4da664ba55632b127baaca4b9763c95eaa926a92aca72dd6d))))))) (br 139 (br 126 (br 79 (k 0 0 0x0) (br 97 (k 0 0 0x0) (br 77 (k 7 19 0x11c57a9655b247b1b565265726291d22d4a2bc8b589536315654a4c971cc106b914cd11d51ab28f68e93947696589537312e3d91a2948d275728e91d3256254ccc58a8c54d624aa4a2a692a927328c85344a926aaf152934884f25d41274af4a4c528d0652896ada813448b27eaf4d4b928c4a50aa698a3eac69aa834929455972529471f2c5935b) (br 143 (br 92 (k 6 12 0x275ea9c922589928f51c4dd35a39929c939244ee32a5e9728ebd18c8b244c94e5069d932af27e4892ea3a929c9923eaaca9) (br 88 (k 6 18 0x11d244c92a539294409928aaa29c94a5466aada66275528f02d90a8b1ec6731d1e999524bb144294a1482a5493a8f31e3a4ba8e91916a89232046f51c974cca59c93325d234e5518c86b5791295) (br 84 (k 5 15 0x15eab92e528f24593aa5a7f1d1d52328cc54ccbd) (k 7 19 0x1474ed492253f4e5512756514c7731c8f042a252631a2a4e9062053a4ba46a38ea90a24d11a33558515215563b91ac906955a66918daa5122a3a7201f2f18d776492a24c23d224e8f240d94af25c4b90245cbca32554752b1451d4b94a4634946b0abaa494a3aa421d6721a51d294734cc7b25e8ea769d2ce4b8d24190252aeea348d2a0738ea1a932cea325d21525391d5a2bd)))) (br 65 (k 7 21 0x59d615448b28c953267f1048104d1d184333b8b62790a1928ea469494a9d4d52f4b8d22f916312b9a82a8a7240b449525c409ec9a92a7ac8d46bd25eaa9224a91a21495236c6c5831a9535234951ec913b9024ba8e2f495464d125ed6af23c22d4a3b992468953246951c9756c6f5793597ae4c7) (k 7 21 0x7320523314690972744b17526a5254892446b0936291a4a8b6318f6358e6b7126a492e5eaa41ac4ea4ab718ca564a72b91151ec9d264812542fa989648abc5192a63c74911bc9716d3322481102c598e99b252346539588ee499a216d5229299b2491594f55ca3d47)))))) (br 135 (br 149 (k 7 19 0x2baa69b2a0d44a3545595ec7d2254a469325894638cc18ca46f54c5290e320d7d564d1a8a4e98a469d9471502e505094e5292923b9063fa6d4a26d62465494c5392548551a76c5146ac8c598a76a6a46a991a93962bd2a44267231ac693902549824da4608d5e9126093691a4b512a6828aa330d) (br 77 (k 6 17 0x163a0a4ecbc950918b295ad7b5cc629ea4ca5293cc4a8ce4b11631d4650d46c519524197225f495056d24d4a5084a9a3253155556499464a3485274c5ea2de1a58ae75b) (br 113 (k 7 29 0x59a09223e8eab9a8e9b942aaa424a90aaca9298a72b94a4d11eac149ca30594de4b91a97a8ea0ac29342484a4693bd54a3d5153454640b1455d2724d5954d464a93e5c94a5091abd2c47a9829892e4f95658c7415660d356d49d21495317aa3b192a48da4e4495b5193e549564ba330d) (k 7 17 0x515849732529345515cd7759c5b9424c8fa9494a0a61abca96a1165295e9928a9712dca92f51b4254162a4c5b1ac294d9275264b9926312f0cea694b2e4b9268c9cca0a7249a429492e15b28e82a6a2af562a4a0ad8222ac54947b5ca3a8ca0cb1)))) (br 100 (k 0 0 0x0) (br 134 (br 94 (br 143 (k 5 12 0x151504714ac296a3394755151aee52a829fa3a99a7251d2b4e4755ccd549142a9) (br 113 (k 6 18 0x9ca95893d57738aca96d44855547f4cc7547428e8e95a3a9ca6691c9c4e5862396547546083ada929c92a7112d959fd3e91cd42844b264a34d68e9ca8252a3a398d6b7266a9) (k 7 17 0x1426892a9c90a751cc37c753548c51d396757356523a0aeaa692ab284e98f474e51ab5a3b514b4b9524752544d5ad3f30ca5534a8d55234766a831a21bd4158c9d4cd531c58d7aa46077618de91a66519fd535292a606aa030ae4954fa82ab91a8312b234743dccc29506cb91ac39a812d86abaa63da66adae51d549551ed4717d4d4e53354e4f2b))) (br 142 (k 6 16 0xa52351aab26ea527c395066a269124ea3293b04a309330d4d54d3351ca39b9364fc75494a38faa44955e42a6a4794693a72d902d9b93635aaeb7) (br 82 (k 7 22 0x68cdc8b4fd3948d1f4ac9551ea24281291e398b76522c851b66a830a0d463e672a52754c1eb2b2853f51d49a890a4eaca9f08d615063faaaa3846d44a155e56938aba0d9749d3ea99525583ba0c4fc7741a7d532ac974dae45453518d4d419463053528c8595a4e0a1a8a4693a8e49a0c7d1b44d7191254b0c08a9ab4506af0eab7) (br 154 (k 7 21 0xf541a8e8f80da8f4692b8946d579583b9fc91a548f56c7d4f8a65780d55941554af1dc8d1bd1f2bc7f56c7941cad39167ada7cab25d36b928cb7204e30959593eb6a32b091ea4aaa4d902a91ead108fae5271c65cac3654dd95469eac1) (k 7 16 0xd1a8aaa9396e4dcb5192a4aa899a4e8aa34f57195e54d1c8f22d5358c8128cc12be56b3854cac8128cd124caf30519554b79bd35395244e831e56b6a3e9ca34ab1333790a9b5c84e53747d4792d45556089327d492bd3326d2b555524e56f41))))) (br 132 (br 94 (k 7 22 0xa56291a3792640d04991d4a17aa9a186b190aa528d232be6a834e4a9035d04b15258a9193e4c91a082a912f22d3b3c892a528d391f47b2344ca5c855ec754dd4b3b8be18642a949f2648d418f691ae42b29f2bd0691b44b19a85c9a2ae93258cd477969432b59405d0ba7e831dc9724c75126a54e4b1629531f26eb6c74b7) (br 142 (k 4 10 0x20d6d4dcb747962a39528fafe71936b296ea5) (br 98 (k 7 22 0x2bb2b4dcc72dd470a3468fa49982a39375796ea4cd4a9025a0a4644aea468838a9a2b2922a38fa5487d56d6b7a86dab8f28319d3b24caca45856454726c5c4db5548d655266a4ae723aa9423d22ad8a63f889095cd4b748e5a754545f5b49daa6479c6aaa7244a451621552b1) (k 7 18 0x136b14c4d12f69aa3e8caaa508a3a9b375951f4ac5d12b4dcea42acb35575495c8fa4555115523ceaae8fa48aa2e308996942aea924ecac8c9231f2a648a9aa49c6aaa6c95a9247a465c93ab690a9f588af235a2f512ba0915ae862aaae45d635851f4af346a2a6a9226d6e2bab92dd4107a3390ab15948d2443fa925596ea3c54930fad12be6a9ca94a9)))) (k 7 18 0x9158d4752b15512556530c52ae4c7264b129a752523994658aa2a38a63592ab747413791af64da92a56292a6ca924aa76a390aa54cd531bd235c98e0a2c32749b51d534cca327c48c8d624c94d4ce4e8ecac12f2b1e55554d3b13a9152a6251827d4a468eb4d132468ea5bd652d5ca3ae30abaa36d469a2629371f)))))) (br 148 (br 128 (k 7 22 0x1371f49c515129eac4a72dc9f10b21245490fb495273f5214d53ea49025ba94a143c9b93b2451b51c8346aaaa6a9c2d5145d3248f9269da36a525ea2a96a6a8e9baaaaf15ec321ea34ae42349825888150c5351d212c52f4ad532dd8ec5) (br 126 (k 7 23 0x15e91b152726c8f6498653a8e5593e5dc84c718ab158d334bc9d0b15596e5d926479063b94e11b1f5bd572c53b4cd3128698a6eafa765b98699cfd2f54d7a4d829cc99b936fb51e424fc753d56c5d98b19) (br 135 (br 94 (k 7 16 0x23eada56658fa24a4ea3a8c8129c974bc71ac4b703455355eda58a353142aaaa295d24c9720d2354d4720aa6b8aca3c8d295a629d08d49a46a74bc4bac58a27cb148d4b55d3747d3b9387db14a7514a348d6f3d08b49d8f5390652aba215f63ba3e9896f1d) (k 7 18 0x20ac4873045da324291a60a7d1f5249f3253b28d5f3ed274dd2b529965d8cb2962a2ba95a8eb2aa61371f4ae4a9ba4eb6aaa8aa94428a38f8ee9bad68aa9d3b62b44b7053d151b4f52327691add8a509565d93e8e9c721)) (br 125 (br 140 (k 5 9 0x26646a3a95ac46d11568a569994e9d2dcc10f53454d48a56c5) (k 7 19 0xc5a3ae2aaa8658942bd4ac5794e589634fd712953ea747caf344972c4775ea5655cd427ca147d7b2d13f2507fa3a5e3ba5692c7404caf29d4d4cc9b629b25082c4c545cdc87959565d93aa3857d0d715146d26c7f51c4baac69284854d4a5034cdd455351b579369592e96a8ec56886495e509c4cb20ca74953e2c4a154c9f26c711b4a7234b712e5393695b14993258f15)) (k 6 13 0x55547474cb2c49f0a5284ab5949f68963232bda24d8fe45a6ea89868c91a4bccb58d3751c9b55ca36284b93643a2d6225d8f2b))))) (br 142 (br 94 (br 132 (k 7 18 0x1374f55f2756d47cac8d69f8fe9592eafcf51f28c591f523549062ea97a369fa773d3466acb27ab69530798fa373d4fc9ba7eb2c8d526881564668a96c4aeea39f73726f3d59e6a4dd4aa709aad22f8c24c93ab0a8f2343d539ba7ab7) (br 126 (br 143 (k 7 21 0x1474e54b49d3f4cd2331c0a86b1454b11c9aace3aa66971ec6f58976418f233a76cd9bd6711cfb5cc972eca320d5e498ee52a54a92740433760eaeb4a72939a9a3899a29069989c9e48b4c47b20d454ce7e584f555d394c54752ca3b388d4cca9aea9c29ca9b08e23aa7e2c651a2c937193acb163a1a62aba8ea2932a58964d545255234ed71595469f97612a98a655e2b33f24d713253ad1) (br 147 (k 5 14 0x12f5c56728ea32656712dc65494a2954755d455544b53986a590699d0c27666a5a76a9a6b37) (br 125 (k 7 16 0x1a365abd0d6351c16dc6a59269350d472953555d2a24d96295065152153547918836893a28e95a9cdc4dd4759c734a916b288b65cec5c4a54e96212f355749d539525bccc99906a58b1344a927686ab96ea38aea46a2a6a953466e2a76f22e632f) (k 6 14 0x6b4872ec3adea290625a9c970a79aa7ea9d5cbdaa6a6adab2d1d2f0a2e1d91b2b1aa0ad22734732d691dc8b50642998cb344a3a993a1414293a54a9cb731e7f372bea68cba99b59a91731)))) (br 135 (br 91 (k 5 9 0xc65d9263bbed0d4e52328c0b44b9b916a1a46a7) (br 84 (k 6 13 0x93cf55d1374990aa1a467751ca31f429abea2d4e7a90a628fa4ea18fa11b1667aa6c354b28d535cd3191a9ca5) (br 147 (k 6 11 0xd268b8cb19eaaf2311658aaeb392c8d2558353d0cd1aca96bba82b3ad249c7d374ec5f55d9d5c54d59cd927c7db6a6f53) (k 7 16 0x1720c7f32cc93050d1a2a9a4264cdd394ec7d2551f5745bc95554854b891aba83265762eea611f5d9164c8e2952154a7194715d2321c9720c4f4ec8b54d4632c65589592155554c4ea9404516418a68d53d0c3ee869eaae4b81a4a31bc8f475dc9715d576582d565699eabaa092686a344b1ed45555312954f5f)))) (br 125 (k 6 14 0x14329c7d1c55938d6f505333452b38d5d4849366eca91a826896329c9d1f4d19ea6695cdca9a669ea6f2f0a71d471254d1d49c627e5747) (br 91 (k 5 9 0x1ac1ae4699a72e32873528c8b274a550ce391a9c97) (br 84 (k 7 19 0x26e931fca322c9f27c5f1547b54c4d4ae4e238ae51932459c49d25c28765265332166e48eae27ece2f9dc2345525c6f17cbb1c84d4c9f42834324d794de4699ace8f85ee3643a868f94cc11f45f28d574cd6749cdca4ea190ea9a663ed167a48d1f49d33b0a9ca5) (br 147 (k 7 16 0x17c9aa467959c9354cd951c346b2aa8f232c934fd064cd591a52a9d30c19d26959869ba94c700191ca324d9641916b39b29f05a9995f51d77554cfd4d3371aae13b3322d3f5eece2eb2354ca546e6e8f91bac92a3ca42bbac3875b55754d47555334de86a7) (br 143 (k 7 17 0x1594e5933656548e6e659b253acec8982b49239fa8ea0a7ab0a7220ce329e673527231a8299946259874c94e65906329c69ed15330a3395849cd06eeb98529a2a0906af28d574cca731f0627aa7274a35b561506465ce8f43) (br 141 (k 6 9 0x4ad2a3fd1c9717fa3aca9e93acb9a94aa1a666195e959dc50d335559b3b8d7372c29aa7aa98b2a675f51e8691cd55568c7350d331ee6ea7) (k 7 16 0xaca9aba98e4aac2a389ea7eb9a66cb31ebe8d514a516d51595685715066e9eac299cd42eb651c68a9e93a01ade3c932a72eca55ccc39f98e5d68ea0d0c2553d9fa42a1a8a3fa6ae3025c854d55d59a388b4fc9d1f56355ca538d33af98e9b9574cd5f5853d9acad39)))))))))) (br 126 (br 104 (br 87 (k 5 12 0x57c2ecdd8320d2f5e5650aac7926b992e9da2a5a98a7e44a8e246c29c93564ab2b29595853b1f) (k 7 18 0xb7a8ea9abf2352d434a90697a7e4d9261474c561575374d4978fa4eb39c69512d4e18d534ed2324d52c7322b69263693697a768f9ea834ec7b24c8f27c871dccb05131df623a6ca34a9239b85726c874dd2221c7d27d6554850ee35726d772872f51d3b47d674dd3abb2aa979563ea6a4fa4a51a4e8a91ac9)) (br 100 (k 5 18 0x4dc8f49caea42aaa25563b91a5ba6e47a4e36962c75cccb08348df69f27533) (br 65 (k 0 0 0x0) (br 84 (k 7 17 0x31d6150c7922c45a241e8f252916b3a3d3f49c3da66ab926a72749b1169f9368c92761a425d92e4eb2c4a912c1926b9a324d94eaf0b994c9b58976a3d0d6721c711dc9b4c4a74ed7314e9357a4e998f214a8f1d49b29ca1abd8951d4b4c4ab9f857536aca6e4792e6348c46a4d8f1f) (br 79 (k 4 7 0x85464cb49ca329c65c8c97) (br 99 (k 6 12 0x8d3d4ab08b7aa96c2a468ca6e97a2cb752c9719d237194ce34fc6711c87116429563da5cb0c8d4b8fa54ae88fa46e34a8c64b9868f0579a91a3d8a1cb54b718d644a32ae9eaa7) (k 7 20 0x51d3b21c971bd8f49d8352c42dcd3b8fa6e65b1eafa96c6b06b7c8c4fe3f33555534bc10aaa3a8fe4897665a6697a6efb10e9ba96c6a4ea9aaa80a5eb7a6623cab29d0aa3a765b867145335bd53215015552e26ea3a771f5555f4bd5357b8c2ae9baee9fd0d3b49e3ea5aa665847a3a66b7bd48fa4e80aaa5792e9b))))))) (br 122 (br 135 (k 6 21 0x1d4874ed5312ca32653a3f9574327c10d0e9b4dda252aec20e863f94a3d9564f95329d2747d364f53951c9527ccb29d27287375361ac14648d136539224a9469da9691ac67dadcb1) (k 7 26 0x12328f2b27c8f24c9b535714ec774dd1f48d7626d1f4dc935794ad113699926c729cc323527048e863daa65dd648f5c52aaaa6e938a1ac293916956393e53ac4b718e52ca5922c732ca75355522c9f48d63194fc1d54722c7d29e7eb88fe908d252a724698e9384accd4d4e57149c9fa9a9ca566914395a469a96ea6ae29ca4ea56093f1a4ab4cc9d2dd274e5b30d)) (br 134 (br 108 (k 5 14 0x2364e9068fa4a9c8faaf26e772255d51c7d549464195647b0c99a6e9ca8e9a94eb7514bb) (br 104 (k 7 19 0xc3ab2b0a8299ae25592629b658caaa958831e447495834daec95aca9288aaf1fcb8b0527055c7d52459364f906719261358faac9f60a1e8da56659468d5144794e3f9369cabe4fa6a95a3638c8329d3527ca957af2938eaa5) (br 82 (k 7 16 0x864a87e9b926298fe772bca32dd4730d272ac8f2865bac25390626c41abe45b0661a7ea3cacb1ac295c7ce35351b808ee9b38cb749d5f54d4d24d1b51d3729c9f4e853c8d1b51ca927c954048f59c4d68a92aba0667722d5d4fe86405251e552b3a8f1f11b48cee41cdecac1) (br 84 (k 7 17 0x65e1d1910e9951c8913649abca72dc7f304ab09b2dc8f51d3a5d8ca28a42145126251b21602658bb1ac8532d1b22caf164ab23695aa655a7e2e96f014c9dc651bc7f28cab24c7922c9b29c972dccb46cea95093639465596e57845b0c971d5534855d1666eab8be99a1e7724aae9f401a559624cb728cc312aaf27d1224c48d0f498f6b722c8523eaf28ccb27d4e1556717d0127cc724cab28d1e8d) (k 6 17 0x9b55a152523ccb1368f9269b95687a4e918af5b91e8d5148caaa38e253954d1b5c495a368d578a28796e93a464e94e95))))) (br 78 (k 7 22 0x27c256758ca363fa8e5291ad108723c99295764f95e47c79194af49aae5592e4d996a394ea925665ac452d2a9ba8eafa764f95e2470946d5222b3348d4d51d314ad1f3a92b4caec9712eab2348da95413243794a49a2a4d992af6894efb49c5f5595d99239a469b94e4c92e31ebb49cc148ca78f93e9d8b38bea393ebb28c9729d966cc3cb7) (br 140 (k 0 0 0x0) (br 82 (br 135 (k 4 10 0x8fa763fa6ec1455212dcd92ecb1) (br 132 (k 6 18 0xc125c83479124dcad1f2aab2a967d8ed533ba4a47956519264b87724ca35fd1b2c4974da8ea929c5552549a76b290653a568f825c5585554a95951f29c69579124db44b7) (br 128 (k 7 19 0x9b23f452ad5f5554154d4b4da4e5b986578a2a4ea5b04a59e49938c972c40c6b195654a77454563f6151d2aaccd43ba7d1b0369da9aa9abe6c986182c325d3e5d86c90a9b23d1b25cc3548c328c8357a8e718a1c7d6f4fd4b0c75766d3751ca3d7d53176519c73b49d1b4acac152fb20d6d51d125ba4e2dd364794f21) (k 6 20 0x991c54d4cd2351c7324c631fc9b1f4565215d90a579a2c923c8d12a32ac24dac49f01dd529c91a8b57956a3c6ca7304b7)))) (k 7 19 0x47ccb2629098e4daad231fc9f25ca34dd0f23487936aba7696add1b25a8fa76389969ba62b88f2489064bcd47124d5e4fa8e878feb0946d149ca724e9a8feaa91ea988f25c9f1a5f65396e469364d4635549b2dca727d5e65a1eb1)))))))) (br 145 (br 134 (br 154 (br 149 (k 7 18 0x4b4f546a8a52a3eb9344bd1520c6389529f12f5347d726895961561a88be719026cd4d4f5c51f5e852d45695850960d5d3d11a549765ea7a8f9a2c750452aea5cad2458c2cca4aababe6092a1b2c3212b19766198353506a232e2a5d67b37) (k 7 17 0x5cdccd95853d615492f4a32ae6197a27982a531ee66ca929e9473732c5ca2aa0aca9eade93a7ea8b05154f4d95cd2730cc72f497a78cbaf4c325c812adc69f2dd5350cb92a47724c874a9a24084cb2ea68fa8260854d053f31d7a618689eab28c6549825ed5cc74f96e1069527d4abb)) (br 94 (br 149 (k 6 16 0x25b4743d094fd4f54d6138d572ea9bd34c729438d8611c95468e351030b0ca525553cba8eabb7f4321242851eb2a7b0c9fa294aa929ab0996a19eb41) (br 79 (k 7 21 0x25a93ae39b11ca94f5535042755d47254c12ec9d9f8852e4992748b43e82318e2a28fea4952256a23a85851aac9525c8e24e90a12cf553d7e7a292b4aa3472a7454b53f28f4d5655793b2cc710e539212752d1c54f13b41524a9a388bb8a1e3f8c729d5120e7ae3) (br 93 (k 5 14 0x1c46b11dfa389029d53c7f254a51f4a131cb72a408b474dc8165a9f53106c3) (br 135 (k 6 12 0x3b9174338c9329ca9d1a3ea88a7596865b68e4aaae8d66c29d47a1860d0eaea2b6e45ac74113dd692aabc9cb7116718b64996e4b9465cae753) (br 163 (k 7 18 0x32e9ea4e5babf3f53d431f43b54cc721c63aa64e9963194a9314e9725a9ea9e63854a125ba9d515cccb2554f50eca38d91544cb4dd09a981f9268fa8aa8a7e849eaa7286cb294b7a0972752ca3aa86a49fa7a92e3990a519729ba9e52b0c7f03aa3ea724ccb18cc72e497255fa3f8fd2e4f52753f32c634685cb6b5153495215493d5214b6869e8a79394332d8683) (k 5 15 0x16d4cca361d7f514715c5415bcc31457eaa263ae337535494f497)))))) (br 82 (k 7 19 0x1068d524a91fd5f50c8b49d3729ab2a9d4f54c8f0729f4ac43d634195693a7ea991f1dd2753a9e479094f83b93e84a835154ca957e56b913795926a493e2068e20dc67e91254a4ec308b539c6b701daa6779ba568fa824493ebb) (br 160 (k 6 13 0x2ab1c4953aa2aec8493e4ea1e32d7647a5653a8aa92dc2ddea4f98e4289f8c655d1cab96ea8a8ea9c3d2b27d1aa2ae4b75353732d634ac9f4e91e328ab2a48727d2b194b74dd1a5da8ac1) (k 7 22 0xcba38ea958fea8cb54313e38abf452573749c5d9564ea4e3b94ed90aba2b44b72a64f98665aa45d9869394e5bae28a9eb1905ca12f54ccfe5b9c68c9fa3284b68952638a732d43d1aca478c692a9eaba7e99a6e13e9755e56b1a8e638eeb942468cc758d0f424ab3a90924c65204cb1664aa918ed10a1a1ea12dce32aca927ccb92b051b4d))))) (br 126 (k 7 22 0x38c65a6e4a8822988327d3d5ca862c4ab27ca564cd547274c548a3eb290645a7a92a6e519963c93a349472ad924294eb098ad108f4d4cb3d5726893b6292a5dc842c53e62a72b6a8a929ea419a25daca2a64319504bd) (br 135 (br 149 (k 5 12 0x3d51a6292a4fa12b928ca913d97ac646a42cda9abd22ab108d5362a9ca125157a98d5d41) (k 7 21 0x14eb1af64fd956d4255147ca15e94a589925b953494f4a0818c6d52a5ea2a969eb156308552b24cb2eda24fa9a5bc94b2c5414ed1364a127cb92ee4a5ba4e8a9ea5ed4ca99c65ba8ea08a717f65a7654cc551686a5af67a1464fb4650aa67194ea5af4ab294bb2dd617a8197614ed753253da19c74d27c955962b21)) (br 132 (br 94 (k 7 16 0x1474dcbb1f4d14e5315247f4accb20d1f13f418faa98ea58897529963f90e5198e832a553a2a62a789714658d14a92145931c8d27656c51535258aa7a563f9425d93e2e6be5256f2d1714b98eab94e41a7e345765b8c33d4d128d6b5b52f2ed532c66e9c82b3445567d6329497a9e58dbc831724fab2a928d7126455a88be46a9e58d5d8313ec72ea97a82529625d9a230cb12ec8b506dea9cde5735) (k 7 16 0x4952d5042c5eaa49595052595871962a4a62f5595514b5159aa7c3891a8cb441dd2b5c92268912a92dcc7046a7696cd48926eb6ac5494ad8e5293a3d4b1e35394ad3b2151aa4a5f355156d4552d688a3ac56d24c595954127552c5)) (br 125 (k 7 18 0xc9314b151c29c9f5ea429acb4912aca513552c94b92acb75452d2ecb129c9f4aa9ab0a7a2ec5d92e42922b131537274c909ba5ca11fd6264a86af90ea9a2c1ae8e41a6a4291e3ba7e5612d95a2c831c4b72ec7729cab256c527cc9638baaf6b49b2b0cd5455f52b524a7a566394f4d1933d908ab2754d1a4853d4a5314a168c5412b9fa66f5274b731d654e562a29a2929829e95229ca94ac9d5158b19) (k 5 17 0x25471524e3acd7d454dd71045d356292a8b1958c4bd6f5166e9693ac505b62b44a749d652dd21)))))) (br 126 (k 7 18 0xa1ac4834a92658c974dd435499335224995c986498ea41a6254d815559293a92a68a1ae54d524b724cbb2bcc352a3e5792638a95312149131ca94b4c36292b212ae0474a9c735294933249d314a1a9e5d9c7214cc4dd76999924eb463e4fc542ec7d4dd152a53261a7213ec74ccc317d6262a4319504bd) (br 94 (br 135 (k 7 20 0x316b65db6aafa833d4e59151424d8a50d24b95356318b3718a409a2a4b2c7f0c5275494f499285594191aafaa63d97640cac7da92b715795a8e68abe2ba9307f7aa969f719329386253d2e52ea6a74994ec87a19760b56f310a9adccb27d4725d4b7aa3721) (k 7 25 0x163578f2a52352d31d59418d1498ea58b1449aa4732ec9f5347f30d5357d35063a99c6ada923e9729b9425790252a569989fa3ae226e7d926c3a82c527d655acb951c524cb2c49921cfb1ac9f95a8f352861264c6cb750d27)) (br 122 (k 7 22 0x26a4cabc95ac4b73047d9026093a20e32b198e499a231cd18f96f0949c27c8355d85256b284ae57120487314d151d3731c1ad2aa393e2faa665a6e6398652ac6565baca90c5427ce3224954dd4a4c9b24098a1534aa926338d6249531454a14f49932da24996e18a65d96430f) (br 138 (k 7 26 0x58972aba8e4f9032b14ad131d4d024d434ac7d2738ccb9a9b2125615663eb7986a9a4eab93e9b996a8cd565284ab4949ac84b72c51a638af314c732d63a68585273666a95284815365a9ec04365655ac953254a62a762ae4a992b9674b131445976b8962cb14ad94ee5617655b25a30f) (br 82 (k 7 23 0x4ac9bb1a82a1927354dd4b2a446c94418619f639d5c8513f5251f54a76a8986b1a9e68d964b095355554d4fb2af2b49429ca92aaa8e2aa8a9f9b29d986b0a561b295a76a7c95355269b2149ce31a249a42a19c60da409b29b2e4851c47d25413b65225364f992559426cb45370d9a1a6ea5c844dd49a6a826c9c72b92a770f2131b) (k 7 18 0x2432d4fd474aca912aaf2c5379a98e2c4c76065a929264acb70814699249abc6d30e4254a4e8dc049d4f40f5552dd654b5399a8d22a5624ea57191968fa929daaeb2ad6a3a5a639a24ad474ed01465255151f549264e96f0909b2a4b14ee56b5a8e9092626d6e419a30f))))))))))) (br 100 (br 136 (br 94 (br 158 (k 6 24 0xe324c95a3697a52aa86a8eadb3543d234b4450ff4528a8571a7c9710abf1354cd2d51551575c649aac4faecaf2a28eadaa48c29d28ab52aab7) (br 142 (k 5 15 0xcb2548b20cc752d5f95b8d3f4cd8d47d3551513) (br 154 (br 148 (k 5 10 0x485335154b49d1f46d2b16a4fb2c21cab4b48b7195e4bafcb7) (k 7 25 0x2544c89a5ba4e7d8c69522c391c43523499154ab5c8fa45d4755d2f5245524c8b2ad4aa292b2ad453aa0eb695b09a3090b492347d2ee93c1ccbc6b8c4ed1728d724983191b511847525d6a2a251afc9525d1722c932d54a25f4546d634cd3b0ff4f2d5569fc7caf23e51451d2f4a996a0ab71f54c9f4b5550874a9465793e63906a0ab72ba8a0e1b71ab68c2bb)) (k 6 14 0x505466397ea8a5e3eb8d332acbb2dc9f2969997690a7e4b89f958fa3aa0e55a5425455a9a529095e4ba7f45)))) (br 90 (k 7 18 0x1469b30c714ed8935d152dc6d49d414cc49cd424a7d4d80e8fa7105233a0e9b43d232dd762e53a6b824efaa3a2ea69f6925bcd4a348c9d1b56289a7c2ea3e2aaa24189a3693255926469125882ed45332dc9b49e2a89b1ccb11f31a2e248e29283ed45795949b24c1f655042348da7d5566ab1ae8bb5ba4e44935494992e51a51d332dc5ba4f251f455585656553a95) (br 82 (br 95 (k 0 0 0x0) (br 142 (k 6 20 0x83136998b1916c29371f5852b5551b51c9314c65438fa9d91e48916b19a91a93a54af4fc9d08d97691a557f5048b20d4d9593ab6a4a9fa7d130bb95a2721) (br 146 (k 7 19 0x1514d5c6b3b0d1f4fcd7112af26c9da5ea0a965765642917a49299aa429f9362ee9b4d53b5da92aed447b53cfb44c7d23caf21d294fcbb4ea4e9f2ac9391aa2a9e4ba423e8ea4ad3b53c851f48925d6724d869fa3e5585c8fb511d53b4853f21e6a579368b0bba89163e91a48a76b6a6a938ea95) (k 7 25 0x1492c4752acaf2ec38d765598699d752122e518e641a0e918d23b8ce7f4f93242a5e4b91e2e43b58c47db55d2ba8341d86499355d8ea575626d09596234adaa3a0e42a3f175752f25c552ed724493699a74186919fc7b14c8523c975ca3e519364e926579122bce258a34154911b48519c89235864d041aa75158d76a29169091b13b27d534ad2f5d8ea459628dcd527368b94695695)))) (br 97 (k 0 0 0x0) (br 138 (br 74 (br 142 (k 5 17 0x22ee63b936b58f2b6aaf355549d46d2d48d534844d5624e8fe4c9c6419369994691cacb7) (br 162 (k 5 15 0x13549c9753cb743d5348f0e99a5e6d494ab26d51) (k 7 21 0x4cd4748411bc89333555572a48ba1e4930b46f9da2e4393e5bcd4177b19ad245d556da3a9b5252ad512ba176925891e28e3ea3a0e32c9b28d234ccbb95aca9d0fe4c8ea26d355b9261164b96f3531c8f1235ccad0722562495468d1a94cd6d9aab6c0ac64d87f5448557d7756c9b8ba4eaa85762e91b8d4732c9b4cd4f9295d2ecb12beaed1d754cc9b35335556572d))) (k 6 17 0x8f0d1a35551fc3f4f90a2aae4afabd71224bf26cbb13e06c8d9da9293a7d1f5c92e4997b4da8e559129795e2ba4db8d492c5475ba6717)) (k 4 9 0x1552156257a665dcad6d2acb7)))))) (br 139 (br 135 (br 94 (k 1 0 0x127) (br 142 (k 4 10 0xb757d473049f2ad2726d254a557) (k 7 19 0xd6692b4630b91c55d5bea29f35c850b5719ae2c55993ad2b198aa8ab4408ee62d3462d765614aa6abaa354cd75b6765596f4959c4dcbc25693ae6b596f4924d3e97afa35e7731024d3a9495a98a9ac51168d2c546162ad65d6f3751c0fb392354151d2f304ab215c6b38c59b96e959ae4c5464f89a4292e91926a0a8e9d575291f44eb14c12ac455ae4f8fea3ade9325))) (br 126 (br 143 (br 88 (k 6 16 0x4d1f51326cad22539314934e5234bc89a8a5ac2a528e95956d8525c939a9369f8c52155b89a2cb50875a95a8a8ea96a6a44d72c7) (br 142 (k 6 15 0x17952d474192651a6e459564293b25116ac9365593aa3a946d344c72b3152f4a3aae92a769fac335) (br 151 (k 6 14 0x55a6b6364d37524c725c894e491579565297a6285f56ab22ad354e549295363ba4c275152255d20cbd2e5573355cc760692bdaeeb3ac6adb12aca5a99a6f13) (k 7 20 0x13a5597315495214d42eaf54916a2ea5a44a26127594d5152254622eb62a2af2d4b9565af6362d6b147139b896ae29a8feb697b515ae4626a4ea4b374e57348e76aba669f8b5274ad8e242ab2b0a928b2b4812e4bd558b5294af1dcb922d1328d377725a1128aa4acda7ec728c775a93a1c57a528c75c8891dcbd22d5e8d)))) (br 137 (k 7 19 0x5ec0a5a5f5891749da481c6a6518ca9b906af6884bae47124c51a949d5e8abd04a5526aa5cb0abaa4f2152d772f54d564b11412b47d555125ca9aa4cb6b6c51dd1d11d4bcad2f5710d64da6ec52c48d2d56f3331c9f) (br 88 (k 7 17 0x30c632e4a8cb48725d4755c4d16c1992e9ab1d2927231a7643a8e2d912a9abc47a7d3325a2ad4b2f89ab4a721f66a25c93638855c93f0716357ae64fa6649a6c16b51454971fc6d5548b15526a386f215414e493205074a54611295ae78b5445354d5e9996f37) (br 98 (br 91 (k 4 6 0x999a5414a52f0cd631d43b40d6cc3) (k 7 16 0x1414a4c6add8d775cd5341c6453955d734eea69691697a4c5ea423ba2a9481f9a525485394a4b1ae634ac29cab2a4d04aea763ba72a8a8e31d4c2f6a294a8e41c8e6e8ab0aa6ac2a5a92ae9a4a54e49149c2ba5721cad25c633bd4e56a30af54d5b41d4697ae649a669b08f57ac2af88e5a9725294617497294872444714641916438b24296a56a5a4b95e7720656c3)) (br 148 (k 6 13 0x30d53504b51b4a50b526d416b8af28d5331e0e3f87f5b98749126a994a0a54ea8e8ad24751fdae91c940c7635ad534955e3fa665ba473713e40a8d5754c634d55e458ea618fe63cacbd) (br 138 (k 7 16 0x8529559adabe3b906a397299cd55507730c9f11a56aaa4293ab99d8b9224c34d55ebca672b5b4244b95748954d21aaaf24daa3250d2468da40a422b56e63856a4ee6bc856a42bcd54815cc9d535514d55f3724e929269d4fa669b8ba6389d559375bb2226c2465692a6e41a74c71c56a618ae9fd334d4ab30c9354c4fa6d255654a26e9594a2d2055b49) (k 5 10 0x5a9025e94aab2dc9d474524b9244ee5a92f3730d2b))))))) (br 154 (k 7 17 0x344bea8a92aaa728da6e95ca47752d334ec9507736a3e5892a5796a4d90a13eb928c2e52ac2ada94ad4b1126af46c54aca92559632d11a968951b477214af52c46cb4b151846a7238a623eabcb5294b928d2d61a66c518d5192e52a66639325a947505694e5554f95e106a31ac9731c5246724c6b1fd5571a7caf4c4774ae524e40bf214b6b69590e9da62a34cd8abd) (br 138 (k 7 22 0x449267198ebba6e0ee9f51d1f2e26914630ac6a27f2d53354cc3276aeaf2b6ad73b31c972bd5747d472c585a8abe9990a5cd472d6a3d455f535334dd859692d4de5290a342bb5195ace24c891d4691fc9d98a42bea3ea6819d2a4293a94d244cd365a2966646a6c2748d499365c9314c6ba3f912af926428b2bba6e9d4852913a2ba8e90a534d2b4af4b48d2c5469988f25c9133ab8a6e9695e499dd86c5) (k 7 25 0x34a358935c8f264c747cb925455174734e4752ad552bcc3224b126d514cc46a724a88a61912a68ea11aa0a62e3af8c4963954c555534c3506a2ad1364495b4dc631bd5f55d4b1d49321d9b5dc3b8bd24da14aa5256a6339224b1518569727721586c5))))) (br 145 (br 135 (k 7 19 0x10e5193e428ea8db8a92a2ad46ba76658d293a52b88e29ec553102ba75451a50e21d1f2546b23d465291a4592e56b151d2260c538e92a9a373d2acb744e5298af49550cb94bc8d27d5338d6544e2a29576a3a526584fb8ca32ecb75e94523cbb51ce332cb92dd8a8dc844a50e4b962658b12ed4d22ccb1ec3ba7c712362a151506928732cd79e83f9969f52cd72564b2b) (br 126 (br 137 (k 6 13 0x9e42b0f53345775ed4b4953f2c465a56a596e4796a9f264a52dd372f576638595c49358a7f510ad2e54d0935696ad1a985468aba8c7574dd8357e5690c540835c55a5ab1c919f9465d94b1f) (k 7 25 0xbd4ad6d294b11623466a5d93a5296125d4755d2d4d65692c7d211219b96292ccca7aae41852ae35720d254bd454f55f51c852c4ad22e569baca49a3e172b5204b72c571106ad2ac8fa4d8e20553b8a869baf695a4e9790a9d1a51d4d41053a4b8e24092242a6a8ea8d4531c6590aa2a7c991e48b1535193e9da3aad2a69aaada230cc7204d1224b727cbb2ad4720c22d46b29129b976cb2b64315)) (br 141 (k 5 7 0x1352c51d4867a8ea423f92738e6a9f4943fa6aab) (k 7 19 0x4ec95212b5312c51d0abac6badb52a55ad255d4349d3727e3aa6aa29e83ca8ca9aca3da749910aa50ba9f1548b13aab18aad475a2534ad595451a4b915f53d3d9da92b71729ea7c29692a2a7ab9aecab32e4213b1d2c53d26a5689d8ea7a475162b562a3149a3a6a41a4acb8ee9f958ad135a7a7a38e6ea389f95a4b3b16ab6a1d3751c714d4b92c4692dcbb2aea28ed5ca895b1f5258f15)))) (br 142 (br 135 (k 7 16 0x2742daac559f4bf1c447e868aabe89a6e4fa95270ee8f93e899c69bab48d09e9febe5297e4c5563ba5ee31c69eaec9744d3747ccba189347e4e4f56ebd12750d5a5593d4c45596e5fd0c9f44d4732e2a2f652295768dc84b1) (br 128 (br 99 (k 6 16 0x4d25d694cd2149cfb51cb14ac9f2151f2ac1131f559624797e618ee5bbf4c116e6191e4b92b514454855d0b71cd5d1fd0e4fa565a1fc9b0e46324e7da7d0a558071fd3328a9792aab49e3ead) (br 154 (k 6 22 0x2bd1a9f5553f50d2120d371dc9935c9b2dd2f564bb2acbf0fb4ad3f2bd3e5597ea54cd1f09b8fa6e9793e95aea939622a7614fcd727d4723c8b484a325cab52a5a95) (br 149 (k 7 19 0x186ad2ec1ed5e4e9960e2874dcbf9da4ea986b5656f13246b0aafd846f164b132d868b55d47186359963f8a2d4c975a48318d3bb3aae61aa6a5aba7dd1d4d23c9dcfc25cd23f9875f157a2a9b2f7e8ad295361127dd1d6722b83494a5484b0aae47ced5f93a7c0895696292abf274fa868f92e27d4695) (k 7 21 0x25e469364a9c638d6e41a96a697652c4cab51d3b49c2155e559863697e5d8fa50d132fc535ba7a4297e51a973730cab30aa2ad6bba969b95ea1cbd2d4cd3f2a6a1c6d472bea9a5e998f2a3a9640a869fc9d5a49cd744d3f554c312f4dd277da7e1fd066b91e899368b2fcbb528170931fd3351c975b90a51a86ad1f64d96e51aacbb4ac851f)))) (br 126 (br 143 (k 7 15 0x4ed5eb697e55ab4bb32ca39565e8fe93a969ba76252bfa87454553b11b25aeb1c08a7d2f499a2a4a8ab44344bf5e98e55a4a488fa8a94a58cd49d0bd55a7699a273f2f54335cc74fca551c832752d55d0e9996951d5797a972b) (k 7 24 0x12f31cc325299cdcb14d49f494978cba9a964da5f55214a55155d4d6669095e458a9a9a9a91e4da666597e559065dc862a2ca65a7721576522acbb2f58e5893e92bed3f10e4f8fe96a8a63a6a52937588cb54d55534bb2a646aaea3abe9a986a68fe5d89f4e98f6915f798aa4a57cc32c4cb58d3728aaececaea9b5731cbd948bd30e672b0a2caca55652150d333462b13)) (k 7 22 0x1354a4e32c52b27d395044d57b4749d3d494a1b2d370a6af153a19368face938988739da36518ee659625ba4e9ba549f4f66a126950ad5b91e579773726c256772727c8332e4215f3b26c9f958952155322c774dd5a9a9223d9565897e4793f3b55cbb47d3363c549793e92ace9996e2f457e6ea6c55434ccbb9098e58a3f13)))) (br 126 (br 143 (k 6 13 0x2765594b212253d55b5aa2a8e24d625f91e4d91ac729e9fa864b97e5aa6aa49065591abd14aa2a56a7ab2b1a4b2f) (k 7 23 0x1539daa263d3d4550cab51d9720d852fc9b58c5dd258f1d48d4ec7f2249d28cd720d3745996a3aae54d5f51ccb4bc831fcc32c53e5258f2b1026393e449365aa5e9b96e4993a9dc9d330a5618853ec9335d37579765f96e5598f012f46187555afa276932acc358d8e4e94a2025d93a3faff3b4ad6b51c894fd5326c61a0c41d8d3e12693b14ab4ed7b07)) (br 94 (k 7 24 0x52455cd52727caf11f4c53346e6a9b98e50c55aa65180ac8b469fa62a9c6d2b28c775b53f35235a29393a2949d5f893a8c7d0e2a525d3756c4852751a4cbb62c1d2f44d452dc2ba339c51322c9752a9e989025b84f8ca8d515275949d54cbb1164ea8a9892e97a363eb14bf13a98a8a5aade7a559330f) (br 98 (k 7 18 0x43c47d0ea1ced1330c25ca580aee9e93b8aa1e8988726c5d2bc8d25d134052d5b986ada76a5abe419f6a9a3697a8a958ba8aa26af11543d1aa48da96add0321043ced4726d278aa829ea3646aca1352bea699a4c13aa52d491214f69aced1f5056523451cb51383814b41236769793689a1e1ed1) (k 7 21 0x12b4bd132dc5453e5f9970f09f1dc8f5a9968f956d10b14fa7e9d9a251a3e55aca57c1d2532c4f4e3a4a76b2a3e929971b5a9165bcd4814844ec9f33a1e9594d4d549226a20ceaca8e99a4ec74bc1944d0f4ad1a8d9965780439d95e4b91658d44fb26d57ae974934d48513e5d916589b46191687a4a3f96226a354a153205316764e3f8aa578f64d95697b449f234b74ec54a9a4f2d)))))))) (br 136 (br 97 (br 93 (k 7 20 0x4ecab2c42f4a5266ea9782aaf4b123cb9a8a128ea5ae34651525e34aae4490e5c91e4c8bd1dcfe4c9026ca0c9127d4f2245d21a5093e2e932b52e52f4951d2a2a3a1a5e932a55483bd5d4721c4717c9938c2e5328323d4f9a886ad4dd4b4818ccac63a1a96895ad4a5204f52c44fd334ad4f4f5ba4caf66a2f4a54cd6d14a2e972509025e9329acad520aa86ad6328ac1cb7) (br 113 (br 94 (br 142 (k 4 7 0x5168f3548c5fe5658c9ccb31cab) (br 147 (k 6 13 0x116b8cd54d69d8f2a233d1d815e53386a5a832a252a3645872a5a8eaba0ccb234b321e6a58a5b2b26b07) (br 149 (k 7 18 0xe3515d48d97942a4a8eaaa9e5995e52a9658823506a58923d94243917512c5524ca46f521446e8e59d552bd5b2c4a11f441d5d4b48ea242cf52d15e544a512f8b95eaba97631fd0655d7e378a59da5b35) (k 7 27 0x2e75f3d524bf61c14a5ca0e6a46b36c3942126238ca5290a2ba0d534711b4a487576a258a5e90942a6a52a521c61484995cd3b54d5751ca92ccb12854daa90a9991a1573322c7f554a154e1a96c5d4b53d45065c811b4795cd612650626a7a58a925cd1d559aac61072154916528a92ce6650c1c4a53322d2155d2d514a5b690d4b6a323)))) (br 150 (k 0 0 0x0) (br 122 (k 7 25 0x1325598e4fa8aae94b352da2829a8aa8d5754b28656a4aaa8dd452314ab74d5194258d22c795c43bd24adc95551b47f215218b91297a7a4be46a2a962350d535535246d2153d4ec9ec8d452653e22d09026e047925d3b4698d1e4434254b4ed4aaad44a11b44353354d7d52ea2908da42aaa9da468918752d1a91cf656a904b95e8d2153d4d46332d5d10e4baa5499596eaa94ab11171d) (k 7 23 0x224d9b68fe3ba4a90916a5a4693afe4295e32a56c08894f88b494af1f5274893dacaa48f2843232b46d23555272dc7921572b680635753c7b25c8554a6a9da523f9172b5b426aa6e355d5556d51d23526a2429231711295a7648c9e4a8380a58d6949962ea242aca44a0ea5a0c914ccab515230c6a2a9e83a7c6d8692f8ea94b1)))) (br 88 (br 142 (k 6 17 0x25d665f94b1b23d575f92e599224595244a7ebf90a8a94a47cacc708b6eaaeb390a47a67272dd19) (br 72 (k 6 17 0x6d22a9e8c69190ea6a7e8c94b2b4591b22caaa8f274cd6355d3f2349ac6566dd2dc852a43ead4c7) (k 7 18 0x11a31cd4935e91250aa30748d272dc4294a44acccb31c9da5e1165991265a35ea96aaa22d4a5a80bd46429f4b931cb308d1fd669753d5721c694a5152cd32848fabf11a8f18eb511e5f96aa59a84594663cd44cc5496a14b523c8aa964e22c5989abfbd4cb49cc74b5552d6320d643a346512c994d463524cb2f4bf55485112b5295532b))) (br 138 (k 7 22 0x8b22e5ba4ab2adaaca92aa91f174f90a519354c9565fae48141c8924c40a2e93a925ba8416e6da491e6c88349da91dd25092aa2c58a63ba674d3f84f9fd1aa7ae5239596d839424ad1249a3a5fa94a896e42bd42cd1251c894bd335152524d1b9392208d95a8ad99a98ea496eb5) (br 108 (br 82 (k 7 15 0xcf4727c9da9b272253353c7d4bd23066998de4187aba9fc431548b2164a468832355708241cd52120429c9dba45d272d4a9235232e245a5e4cc75129da8e3fa66418df35225574753f0f292a7e8daa24c9132724a8ea763fa365c916a9598938ff252351d47cac44a4293aab07) (br 94 (k 7 14 0xa3a3a3f8d696916a78be57a64a325c49c8d21506408aa1528ea64974d48b5f89aa2cbf5542ca8c54a5d2d19c9f5ccac24c994756755d2b53cb59aa8a0c6852049311c7f4b4b91e64e4bacc27f2b55d3353d414ed6d45d5259a5a5554d155454b48d2e495a8ca924d714ce4f07) (br 90 (k 7 23 0x3891a830748f0b5329e92b4662f63565254f57753d974bd6f55caf515554b926519dc267354ba4e06b144891b48534a7647aaa16cad074c926b32dc4b8515325590f0d4653d22506928baa90833748511a9da3c99959274648d2a47783926135429c51911c771ac932e5669f) (k 6 24 0x54947351ad232e48541c8f2dcab1f48923a46d175555b53d511665191a578be94a7645aa32b9a92b42a0e3e83cc9d3d5453f251348b114b70ee8d23cab2fc959947d2155541ca35c8aa8cb7545)))) (k 7 22 0x25663ab6bead4852468b97e45a943f917554f459204b72cc6d4856d49d452a2f52452d1ba468b52a5198b97a96a3665a5e91a4a2a4294853fae2a2acd2d2245a9525ea5aa2c1d25a389a9bab51e48da952549d2246d2d31c8f8e96e4f51955d334ed272dc0c5454cd7a45912a88895a9424b64e376330749446a6a93a4a8cb2c9194a4cb9)))))) (br 94 (br 91 (br 95 (k 6 12 0x2755b2cc7f0c6869d49922c3a9c659a669094efb4d5475161a9d8757da7e9792e45a7b1d09ea3a4cd4d4e2d5b30f) (br 108 (k 6 12 0x2754f1d2e49f2d44c96a329ba8ec8caf966a8ada8ec3d174bc75294875d8de4592e329ba5c88b3aa5e5a91b13) (k 7 16 0x552ec992048d3d52712d4fa464b46b5da1a46a929fa671317cfb1851d5bd5f51cf54ec6b4bc7b5d83baec93474755247b7193e9501cbed2f44c7318d234fa7a4cae49981cd3e4aa1b234cd1d5544a4b548d1d2ce7a9392b0f53a2613e97c4d3b4fc296669193f4853389a3aaea76a3a1e9521d3d2aa87a7aa090e9fa6aa75db749d))) (br 147 (br 143 (k 6 17 0x4e996bfaaf2b3d56b4fd7331c9543d4514b2b9aa8aa0aceaca96b6a1e6e865d854b8eab73b29c0a728506c75251b28c67a39163bab637a1e934cd13) (br 142 (k 6 18 0x1c659a423894f4759c364a322cc77194a5997e276669face4fc344e946388f24694a6e95287a39066c92a2553e63966999172b) (br 149 (k 7 18 0x4757d3f4ec6354ca32cc968b91a2f8f6438e65aaa6429ea4a98f47276bf0fa8990a39a2e2f97f5b26ac392a2fd35524f5296762862e45ab659b8c4d4a526496a6a52a82a31ee2e1064ad547754c428ea3e9724ac340dd55565a54acb451d06388d63bb62b4cd53e5fb642fd0f33) (br 135 (k 5 12 0x58aab4959d2f1c65994683a9ead8a3d6e92d18ee45a5ea2c8d3b5ad96f545cd9) (br 79 (k 7 15 0xb68bc4ca72cd5348cc75fd874fdea6ea5a3b8dd839495653f54d714be9e5554b4e9554d5594b63652ca4659068d94e9193a16641a46cb7aa5a8681e54e3594b2357c4718cb328c9da7d1c058852549924c635987d2e4835c60e9194ad9) (k 7 19 0x129274b518c71374b922ca5254a913a5fd455b28c32dc64a94a83a82933640998e4a90a4ca8a96a26458f6e33765e839466ca0c65a9cb313a41afec7a7e6395353ab659a2e07565a4ca528cb956cdd36413d5346c9d295c69f8feada9c29526b32a6658fe5393abf86871b1c6756ca72e4dd2944e906538fe63afcb328e9229d2f5ec572ce9f47)))))) (br 154 (br 139 (k 6 12 0xb1a0c7527d551c6172e3a8a66a5cad074a42c53322e0e8fa56dd07a2db474bd418f93e59a5d415355b4ccb12cd2f4ed2995b6509) (br 149 (br 151 (k 6 13 0x12b1c854fb2e5f94a57b8c970a94f63aa7a96ab98e4b871d555756ec6b14241f6c6ada8e9ea3a8494abb0bbb1a3ad9) (k 7 22 0x9532d6251952529c71d545094a42e5b26594a5d98eb38fe21c41a8a968e996c72ecd9295571f5c694ab6b98f52151d23566838b338d613d5512e4a53650725a71ab6b8d3d294268e12b1d424a52e4613654f4a53d56d07a9a7d1f1752cd7357d57a395f2fc529c696abe3ec9fb996646d1c770a56c97f571292edc6c754ea22ee133b)) (br 131 (k 6 22 0xbf47d624188720ca31fd4f53926599c74727649946aea92aa8f21694aad8fe952bd3d5048329c874fdba71966bb1214a53f1dca720cb94f5ba59b1a9f) (br 143 (br 142 (k 5 10 0x2c699a765dae65295e6c94f4515651d634eee665a7b3f) (k 7 16 0x2a526a294aadcbd3f5cc575ba6597ead94eb997d21645494bc7f55d515cd5b2eb733d483a8a42adad28da7a75bd9b2af29cb928d3b2ad3d2fc25cceb124233ab741172b192773b385338d212e4b15756955cb1d1441a836d6382c68b73574b9972aed8cf54ed3d9fd1c53863b8ca73d52156d3d4fe8e0f6439469524d3d1bd7732e763b95131d452bd875ed6356e5ebb)) (br 141 (k 7 18 0x5e71ac29dd556365cbf475332aa4193e27a43963552fc955055b719b2a4cbc5beee84a7694ab73f1bb57475a9ae29f93e5992a71abb55545497da1a3fa762e2e354c7117ef520c7f4ec8e9ba65aa65a93e529565c97f0d0fe4193f492c33db39672c6b6ace9faeb3d2ef6125ef505623a5e65b8cbf426b747) (k 7 16 0x57cbb56d41524bf24c874f48347471ab6a8dcd5124c7754ce3686aab182feb6a4d1d4f1dd3f94ac29e95b90a6638d331de3b3b1b2499471dd6921d452fd3d525c665949998cb8e9063749f5149553c9938d772f)))))) (br 84 (br 142 (k 6 11 0x1569ec34fb17d2b43d3b2c52f4fd0f2c4bf4e89fd1d0f2757643d2e8989d4f5134ae662ce9fd156d48e3ecb28ea2a1e9fa3e8987da1e42cf56d3653321e461f4855cc8720cd944d3ea7) (br 134 (k 7 18 0x45d4129d451b32346ccb1759e93a20cc756ccb9f865cf4a58dabeb6aa2a991b99e6d7732ca329d5f3d56d5055353ca5918d98bd1c1eca78fa26a986c9967753c992a2e32ac7f1e4f59193a52aec5fa8265abeb6a27552da544cb21c655b4e391a268b94a9f0a6af8fe0fae31dd0755d3f364bb214b52bd3e25e2e38d0e5f94b2b) (br 158 (br 182 (k 5 10 0x8dced4752d5f54c4faa7234ccb12429da668517641ace558c754c8b91a4345) (br 175 (k 6 19 0x18e4b92690b2cd90ff2b48d45274854f9462a92655916e30eafb127074ccaf21c0fe4592635a7d0f2ec8791a66a70a395a4253a66bf) (k 7 22 0x3554ce350585514b51bcb1659b25dcbd3331c41a1e9fc7c3d4c738d672be5e51a76ab90f2b29c9793ec6962a092e32ac6a99c68787d21ce3366572332cbf2acaf2c63641ab6a2a969f9465d8ab83aae4b9f6638a0dd4499425f94655ad4f5514b18f85917e9dd05635c55b958ab2b6b131c7f0f565b5ead96aa090a2c9565793e93364bb978b91724bb64b53d6477b))) (k 6 24 0x41a565d93e90a844d4fc12a429f89ab929cb15253b57d4b54c7553cb156e5e8998ea69471dd0f2c6569f9762ee6627646519164b94e90b2c21d3b87a3e839469f92e4194e99a9abf)))) (br 70 (br 90 (k 4 8 0x9592a38932f53655d087d7d3351d7153cf4b3) (br 122 (k 7 17 0x1172b4f483a8a42af88ea7a7e97a84970feab474c6a523087a41a0e36a129fa7c8fa26a724228f3d4ee36a094753e668984f5294fa77514fd214cd4b959478781dea641cf5414ed134344bcad334fe4610e4b9265898f3d51e5ecb) (br 74 (k 7 16 0x156519664994e5327c7726471144654252102cdb5b23a8a2058d46565992653ab7472573f41c29a0eb0a276dc2cb40f3476054f4fcb30f65653a4249ac6b68591d43d96c3438e5689a7e3ba5e99a3f1d) (k 7 19 0x6e916b127c971f47124c4747d4267a96a8283a36a70a72865a8da1e8e8fa8bb8ca6973130e35c946439264ba2655a3ad94a421e9d1f49329e7aa39b28f89ecad4724e1a89a2e94d441856d646aca7e84cf53341d1353a56328a759a5229e91ab6aba0f5347c1ac848da7d335396641cf517436da14e5c92e40932359636d1dd1d4ad2f96a155d)))) (br 168 (br 63 (br 139 (k 4 12 0x10d27c8324d2f44d4b7aa1a55a3ec72950f) (br 134 (k 5 10 0x5065699927474f4ab47d4544c5da8e41a3e8994a95a8323) (k 7 21 0x296e3979465d9bac1d253b50427d5553e5ea594e5dcf5455ccc71eaa2acea3c7c7a95d5dae2a2a7b335340f5aaa8a9f294bb3665ebfa3e99a96a6c4caea969eb1e55a8f2d177231d4319465286c94ab331c439324e9b23e94ae31cc8344c774fa3e32c2be9f638fae322c5353463264a314747364b31dca59d827d625dab71347cd938cbf03556dc66c8ea5892f3d51e5e31d2d5bd0f47d3d4be472b))) (br 110 (k 6 13 0x41a8d2a43aaab6972ada7c8b2fcb32ad3d0574fa668f8a63d98e2a95618ea12bc6315d062464fa547920c41a94a34f4ab43aec1dc7952aea4eeaa3ea7a93) (br 82 (k 3 4 0x11f4cc9953d2b) (br 158 (k 6 14 0x50a4c9d2cc2197ab659b528322cb19eaaba7d1b59c55dfc1d4ee5f9b25994e8fc3d3f13e5d9465f9665793a6ccac1968324e5ea5ad69d90e6394f55) (k 7 15 0xa7a8e45956a9945a09c6b1c8c31d13a29472ad132cd175a9723c93b332ce9fa6625587a3a825ccad5512f27d674e9165a90e5189f5393ea7a3ea115c7b255410aea7d774a906bb13e932ac9fa9d8e0ea9d21ea74cca35fbd48981e53e45966d921cc795b4a8693b4a4a724d1b4bd1343517aa8afa9eada67133ed6751cbf5553b4be8b2d))))) (br 95 (k 4 10 0x95cec8eaac8b524a352d45157074bcb3) (br 89 (k 5 22 0x22e86aee539c72d535493750f504852aca55151313f294cd3b4f4f52ed1d) (br 83 (k 5 13 0xa5b8d4728ccb36495214a546d3ea3b1e1e52d8e963232ac8da2733) (k 7 19 0x91d1d2f25741535494353d12f4f4ed453d4256d92847551895514f54f4a15057627cc69dc1c5324d3331cab22f2d31d494a48520f4544cf54f94a519568da665da1e8eb8c43e8ea292e12f3d4352d498f69798e087cb92f2b514a2d25712970d6bd4f5dd2f9190d4b4438aa979eb2b2649346c9d28d0f719234849752e262752b2e666cb)))))))))) (br 91 (br 95 (k 7 15 0x14ea92e52d2669d0a55491258916949b28aa3a968928fe96ace8e96aaa549730d4bc8b4a5494553a11d4c94a3dc3515484b922cb16ec9c22d254a545454ab1626c925294996ed4d1d598ea1d4a590a330f0519232743d528aa52b5) (br 99 (k 7 19 0x3ed332647722cb3244b148d712ed1d212a897653d474bc75574952853d525624d897c4d275448b4fd4955446c555d4f572f5151719767aa3a9f9669e9730d13629a771fc9b5d8d69d91a4fbed274bd5524c2a6909d5769491b13509668eb74252469628accc9ea932327df64983a936a49524aa1a4caec912349f2c626b5) (br 125 (k 0 0 0x0) (br 107 (br 90 (k 7 21 0x4c936aa94244aa24891a99a924a963170953d91a48a7d3d122468f54d49f2454e379323292a508e244aa54154d8d4656153571282a6d1c8d27d5f14727d259fb64bba8a5193ea8cf646ad8a69333f57d132ac95999369a83d9464db65332449527e4e2253556cab8b95f0d) (br 122 (k 6 20 0x35c8d5d5464e9d91a8caca3a8da84a8a90a46e3474448de3f8eec6aed0f07687a12a4a6b3d4bc49912378ca59a1eaea5e8b93ea492ab12bc8b) (br 110 (br 134 (k 5 9 0x1fd132ad234cc469164ca26b922495116a504495565636469a936bb) (k 7 20 0x11948ca144c930f725585594b529535354ed476c96299a2a2667f2be928cc5d3d0ea5d9129f94657889b655b4cd472844593eb9a9c71094af2b699a254a9e889b64394f471454af2aca14bd335cc849991a899624d9564986f4c93328c9954c8d4fd3b44d421de268b4d53b51c4d5cc531fc9f26d4f43cb1234a71c54ab32665da464fe26a391695)) (br 82 (k 7 16 0x7f575292bd332448121c8b1c49b2ec4d226489165394221a1ed94ed2344d3312abb2eea738cda2a48b4a51a4dc94890a71fd338993687a4eb0adea3a7671a6a8ac74254912246d91ab69a81fe469aa4e8b91a4fd45c6579724d9170d) (k 6 21 0x1134cc79154a329cab0499dcaa9f94655966448de57916a926ca9a655da8a4a4891643956448ea9aa2e155354686d8e8de954f49ea6a928824aae446aba87a8a99a92b0a6b15284b1))))) (k 6 20 0x2bb13514af2a6423193ea52c4b50a72ad5b24d472649b27d6b0d4d4e322aa7a1ea2a7632a5ea392ea54cd230f47538c38e2e9f8ea4daaa9d9295289922274752a5132449aa35454f61ab9))))) (br 99 (br 90 (k 6 25 0x99a4e914ed7753d7352d534bd2b49c8f1cd22caa8a2e8de49b2c851b448a9c349229519693a0e95a3421491534ba2674d47ca70b49554a52938d719c9129cab2551af548c19c914d51a93a6715) (br 122 (br 70 (k 7 15 0x284b311221a1233916489436d10e49b2d2f0a18ba5f1313548942b913b3dcad354cd094fd2f2a35322d0e59a2654d264cd3555d5352cb349d1944e2e9520e8fa9c22cbe3aa6a339194d52a5093353a5eab) (k 6 14 0x4d5294ad154bcb91fc8b24e99a7e95a26979131d45c4553e4bb0a549565394232ca71fd138e8a94d4b925cab284a79e9d55d0d2379264fa32aca2afb4ac7527c8722d3f4549fc9d138ea8aa4aa295)) (k 7 22 0x2eaac2d1bc9929d1d23c871d48b11f2b4bc9f45d512cd2355549021c9f96a3ea28da73b9abe47d268e8a8cad1f5154991a5e999fc2cc8f1bd5f54d7d29d2f27d6d24d4f5853541e5a48a3a99a4727095a3ce697a3aa9a66a792e539664752645956b6a0e8d))) (br 95 (k 7 19 0x11f41d5322c31a66b3a0e8f86ca52747543d1d22e76871946baaa8794a4b93a8ecbc4d48b47cfa3aa9a8e93a83aadea958d743cbb47c9d92e2690f3556ca75aaa5154b4dd26654a3a42a6a8ca5a9f9196e912b3) (br 101 (br 90 (k 6 19 0x23a8e8aade8fa1c6f44d33016474fc7316d4b1bcfb31a9ea2a329394e4d9191f49b4993246cd52328e939464d5264794ea9) (br 84 (k 6 18 0x2cccb475793e87aa2a2a662b87b4e9324a9123f91a599261bc48ca35bcfa2da7d5b2cd3324dae2929323c5b48c918b649a7e4e1d49327d4ef5) (br 89 (k 6 13 0xcb13524a11fd470cd154f4fb1bd0f464195ba7aa8e5092b32a75454d4f529c9da54a13f8de4c9129f) (br 79 (k 7 18 0x13526c7f24d2312233a32939162ecc644a332b4f5153ed4687ae63f92b2556d4a53d5251559553919362562649b7445a7a9a976518fe26c9343d2748ca30de4da36a3a6a7f2ec8b3e9354fd511fd2724d232467d5b4bb4abd43d51d54e4eadaca1bb2344d0f0651d5674ecc63d9029fa272723c47c66569d) (k 7 19 0x25e50aaa4da328749c5d893a3e8751cbb1fe764d846a7e8aa1d4797821d478ad451991947a394e9fa3e2d9f6b98e63f9767aa668c93671a1c00cfb3d5195250e37a66459c6938ff2f0ce6b9165da4e6a95))))) (br 93 (k 7 21 0x674655326d3538c8f11f51ce39aa1e89a4619ce355caf4648f26d0795a544aaa42448f54c9b9592687a2683acd0e719ea2d4e6448ea4c94218d83474e357d535580b9795e47a1e89a4625a7aa3b235155d4cd133f9364988f2649b25424629a8e7da4a3eb69123aab64d92af524c99ada84a329ec75135491359b5c9d) (k 7 19 0x9b1d46535c8f1f48d41cce4b9162aa5e5791a559368fa669aa8a1247b48c8515436a5c911d48f1f4ab12e8d2bdae954f49d0a349d0723d1748d3e53852cad134f445599563291a244ab114a528d3b0971ccb349cc68994a082430b72329513524fe9f23c556bb74f5)))))))) (br 97 (br 145 (br 132 (br 101 (k 5 18 0xa6a82459d56d4dcc14e52d22579454b13155103c9632b1ac934e56d4fd65629324faf4a1474dd) (br 113 (k 7 18 0x9f2252b27ea4a6a00d76589169c94195bd4a1cb4c710b65635252255124d415255f2855296a6a47c3486c7495c543d56ea1a3a95a7e31d2b51c4527d1d2152d46aa214b494ac852355120d1d8683abd48d5b485225795454950552ad08aa5b1745a8e54976c5) (k 7 28 0x31c2f52634912439335154d3521a2a22e30d3b98e9d877a4aaead9b9126ea3a9ac541dd3f5848d2b5395b4dd51d154966ec52c45882df716355a5d98ea4d35574d4dd8a98a8ea3c9f0a96ad4950d8f45d3b52cfe21946afa7eab8d65d90e5895a46af58a508bb6ea1a928496055f475494b4b12345152d5eb1525a384655a62abea49ba96d64b90ee86cd496c762b2b))) (br 126 (br 139 (k 6 11 0x53475215254a4a154cdd584ad14648a4aab92e9696a56952c528ea0a5a2148f294c52b4915c87f6e952b1) (br 142 (k 5 18 0xa55fd3f49dc69daae3b91551d5f95ab47123c71916b6a6ab113ecb24c2f5c7312a5194cd25) (br 140 (k 6 17 0x4a4ee63a7cb7205392c4ad3153b25cf5214a1494cb5a93b31d6225d8a569532b24d33594454a924d3d2056558e9a6e95a5da670d13321) (br 134 (k 7 21 0x15153d634ad334d4cb18e6390e45a0d432044196a99a847f53d272ad7a4b96e15d272dcab22d5249d4a488b720c9128515295514f55a92b8c1b4811c4a52a4c7a3a6a284a965a4a930a1294a927d25719729e96154d51494dd4b65648ac62e4a1244a52a4bda7926bb) (k 6 15 0x1733551cf550d572c57f0a1294536aea3ae4cb4f95a5895f20d172b495355b56a3f92eba9165b89da9abcac32b4f4a15c9564095a4ad6292926c7))))) (br 134 (br 113 (br 86 (k 6 16 0x2a47f5453f5dd175494a49a5a3f8bfaf515214a54b48193a3aa0a0d4353d5f13f51cbb5e91e4894a8aaa349) (br 142 (k 5 16 0xa5468da92a8a2f9265dd1d194d48f1dc5ec9cc72dc97) (br 94 (k 6 16 0x13d38acaa494b471dcbb4aca38ca4fa366094a4298f4754afe42a4223a7b47604774ad1ab5a0d714d47f08d2a543a38ee9ab2c16aa12a72e9f94a63a9f27) (k 7 24 0x26446ad6a885731d0665cfd214cd514954553e9a8da6aa4aa5272dcbb2254123c49d0663886a791e5ad5247abe50a4eb896f4d465154cc499b2a78ef5150c8928eb8886cb4ca3652d332ad451d5432a55124d1ba0a4a32e6aa4ad4a0a6aa296a5db049aaa29f91660a5628489a3a4ea5)))) (br 101 (k 7 22 0x23ab89dca113c439464592e3ba4e9b93f50ca3a6f4d4852d49c65245324dea2c2ac2a190241a7a96cad6b5dc9127d4b4cd3f49e6a14d9ba4e4ba4aa2aa63ad923c2e66aa4aee93942ac93ea194d6b68f15) (br 71 (k 6 13 0x2ca99a5a9aa924bac644956149a690a63ab58d58c49cd66f1547431d3240a3a6095643aecaf942b0976a591242a3aa0a6a969832b) (br 149 (k 7 15 0x509125ca8290ac2a1a4b470a32656353c9f2957a44a4b514b5354667a8da8abe90a8ea192e5462e8ca5a9280dea2a59229697641ae4999a9478e912d90a146ae56158c81a6a325a912569769685cb64819a94b15) (k 7 18 0xbb31d272951525c3d52d5d9b34722e639228ea9ab5aa617a50d8c891fcb728d1d6c9515b46f21543534c72e3358a88936519b8a9a9a97248a7e7731ca6a841dd26a1a6a51af43f9429aa32995d88aa94bb15ac74f68f3757c42aeeb1a6a6e976aca7e6c912a097b4f))))) (k 6 13 0x145564cb14d4666ea190e8ea2d5f51ca1a52a293ea49968c98a5ca7b21149a6cdd574cd2d56ab294962b1a8e52416a52bea8eb7a5ac55a65717)))) (br 139 (br 131 (br 154 (br 98 (k 7 17 0x851dc71294a9374b509ba8cbe439ba5c83ca5c5e8fa3da94b93396a59a63470673754d4cd159d95e4292646d5b5aa45025e90aaa962599525657212e43d453b456f6ab9ba99ac25aa6296cac1c67695a665aa3339) (k 7 15 0x27684a8ece8a6558f251ae4a54c456a3966b3b46abae63ba72182b3374811acbd17c779988f9d946932a48b46d6d495b4dd47a725a8daa397a25cbd4e53f14747294915c95212f47544a945539244a523566b115daaa8e9c9722d4b12e4a94ed3129454d5452ce57a2d48d1d5655647d4fc598eebba66bd2b3392ab2d86a2ae3)) (br 140 (k 5 10 0x719334d7ee165a6390a59adaaa96a54ac45a98aaaa6329) (br 84 (k 4 12 0x14151cc1224d99993ebec352b4ed092c531) (br 126 (k 7 14 0x4ec525474e652599025e90b63545af99a5a4ce76934acb911e4b88e599463e9725a9224cd3f161a395b215291d3f4cd2d24d915b491595392d4b394b1451d1a4592e5991f594ad39584935465a51d332ae2a4ae52b1) (br 98 (k 7 17 0x948ee970f53f2728b55d2b4253b17a528c63b91eaf214b12d457ae2b68da5a96651a7e1e48d2c4bd51cb35961228242ab49751cb3584b9908ad51cb52ce62f5244565479592614aa3d366e13bb1d351b99a424cd475f45f3765298c544995b4ad555788f1a49358972c387a3a8ad9265ca42a39d4b1518408ca3eaa243ac4891e5474e55b2d) (k 7 17 0x2d5294b46e89f28c932f4b12d4a56c96627d2b375574e55d594b52465226eb192eb0cb5c62c3476155d5a56329b375c5573752154e2a0ab504b999c36e2999325ca8eacafb1527c1dd6a6e962489665eca46ca2a71a9a5ec853b013a055aaea428684f9333f24d7a94cb46ca52b29625ea5b39b6863ccca38b3292b50938c6ce6e95afa4fa8e51e531522ad6a7258a8e948f32da8a3555)))))) (br 126 (k 7 17 0x3f952ad04b394649147414a6a4caaa8ec552559c2a33958d7d56d2d56515a481dc832e6caa52145992a32c5049932832dc472aec72915b8ca2a48a4e94a726e8da52a6a5cac45289a906b53a95e4095a5262ab39ba3aa9651e829d9eaa54b452af42bd4a5e90aa4ca4b562a3a12e99d352d2156f505394a47a9ba5c9524ba3b3503b479528ea9457d1d632b) (br 134 (br 138 (k 6 19 0x544fe5bab7374949f51d2b294631dd53554b79bac2a4a4a93ac671a674d06ccad49374632dc5fa3d6449cb402c931f5372dd6a535515c89352a92256b52dcab205c735) (br 113 (br 146 (k 5 11 0xa954d895b48f8daba8ea4e48a72c0a4c4d5272dd9754c914e54b493652d) (br 164 (k 5 10 0x7751d4d54d715955123c4352ccc9f4e5414b45557aa8a664b91e1dc24e69a8acaa6a0d4b35) (br 150 (k 5 12 0x14107e7e95a4ebd23ca8ab5552dc8936432a8497) (br 156 (k 4 9 0x2940ca95334190e05c872048b50af4ad17d55) (br 154 (k 7 13 0xd2369fa3275545617a966a95b493ad48daa35149d734cc8551d4a468771d55151e7e0e29f22c8d4ad6643af41fd32558ea2d2a8a32a0ac283548d214a9fa0d822051d47d94a393e3fa564b96a5494718d1d2f42fcfd9549d063b89f3d47f22c854751ed9) (k 6 16 0x28f2725d712ad63595331fc835b5712047556d551fca88eaa51b2b7999473648b54c774fd679392684d3431d47a8a124b95130252af4979996e49d0519)))))) (br 108 (k 7 18 0x6e8c6992a5514e5252e4b51263f956458a696a3a9c92ebd0b8a37352dd25489ea264b3a3a928c8b99c8b32a63a4489a92eb3234b92a4a35ecdc579034b165614cd47469ba458dd96a725e90a2a52722e3a8ca4a12e3f90a45a4a549ea48acca309f31ab6269465992e5eae411b5b4cd252656a4290248a3e6b2b) (k 6 18 0x31cc125c8920499284a912c8510693ab4dd2dc8da445f15149d5aafa6a48ac75b4651d1472b51d3d6822a6aa9c942a6a922c6f5524bfb22a598e3591e50b13654e58129755a88b32b56e8ca5b37)))) (br 132 (br 113 (k 7 22 0x4ac8d22c85595395b5315245bd5b6255aa8a9a0c5622c6923a94254a3212e3ca92408d2c48ea5893246d051995a36b28629672b58cab23d73c6ada9fa324faca8d11b30499594b12054b5d5249b9725896647a92a8d366a282ad1c5495448531662f5026cad61afa62a4ada8caaa428b92c48f9a88d2b48362acb2d292102ada92a9916ada6aca3166a96a631501fd263cae252a773756956b2a331d) (br 138 (k 6 15 0x16f2d4745291e5195e7a8ea46adeb75b55f6cd9756d47a6a5a418048eecbadc8f57e3b372922356296afa6ea3a409425ccac4dd8aa6a924f8ea8eadac2cd531) (k 7 22 0x7a8b4792659a92f52dca9122579522f497214a5234a9244295354e66f1d59d1c1395e923353753f4b4ada491a2c6329885e91a42a0c752b4a94c5192c457563554612156d23491419663ba33352248ccb5393766e1eaeab8966a52b5552c4751b54721489235192a5315244dd735f6a2a3a76aa84591a48a0d5728c469467723c87bda922e55d5567259cd4aeb749acb656c5))) (k 7 13 0xad2254706ab32e49f0a358a5351172b8b0b514b46d206568ea42b08a12949928caf204b123c779ba3456973474acaf2b479529465a90a448832cd595f52b4c5552d4a39492b15a9597246acd62c50e356a6294a3a4f937ada4aa4a8e5888b27d1d58c9723566b7))))) (br 147 (br 134 (k 6 13 0x1c654a6f014cc87202519c6cb3753f5b4832b5713053d21ccb719524f946bd0bd5991b5496e92946d9) (k 7 18 0xb341ab294adaa1aaa51a724fa6abd464cb08f38d965698e52a66b12a493494286d922c715291aa295a9284c9b2a551ccb514ad5498228b3b4f54b276cb5654757caca8a51aae9e952d9153a2aaeb0a2a46cb6562eab332ca34b47d22d613f45d566b114a71a5a58926c1116baa8a5f9966c982a99a96152d4751428f6127c8123d4b56a4d5507952b64cb90823d5a9a9832d2a49327d8f01)) (br 91 (k 0 0 0x0) (br 149 (br 126 (k 6 16 0x852bc7f1e4c72653e528be2697e59b8c2ceceab98e4b8cba394a97ac5250af22d2f31c8780a669f976a908e5fb22399154cd4741abe5854b21cc74b5472c602ad) (br 138 (k 6 12 0xf5294579b27ad1cbf55c0b346c049f5793751d3d574bf6c98e428a57ad7ccb51d5f4bd571fd325193e5d94a8498f35) (br 128 (k 7 16 0x4c5719a8fa3aa5e3f91a22d2d1d4655897660b75252a454eae47982afa8e719623fa8e891eca32649750d5754d5923c4792e97aaf5f26e47cd5b2584a1a6ac1a8f454a54d5056957d219da941523fd1547a1b1296abe52844e951aad) (k 7 27 0x9bd1c791749128ca95ecad1d4af27c89554a51c5253747720d8323c5497a9294a47a6abb32c928e24f996e34642a53528e8ea9a4a47a322be9f2ecc131c83494a52b49125d19718a3a8d1b27c8d4cd3f0519c7472cc97af8a5d1d339aa6408f4758d334fd963597a5f916a29663b92e92aa5196cc3529)))) (k 7 24 0xa39c6448eb371f45f54c8f1dc8327c7132d21375314ccd94949b97ea190e9e8ee1473755f4c8fa9c92244afc934949f1529ea4a9ca66b8b2c5eacc9fa3c2fcb3548ef376c8b39333550d251fd33244a525dc656c352f4a4a191a3ba6e26e5fada9da52a52ab4323ce332e4232a4aae86ccdd6154d3d4cd4132c7786c0401d6715)))))) (br 128 (k 0 0 0x0) (br 94 (br 142 (br 132 (br 143 (k 7 18 0xc713fbca969eb75652ac9bafc43a9ccb0a724e8ab0b0a5893ab294652957232574719c8b4dc971dcd12353f1ba4a996c72c268a9e46ae83ba1d6531d774dd3d9d84731c7f184b15948d32d3d9782fab5612fc9d4bd3b254d111a58a7ea755d0d171414b5ba15a558de91a7e48ceeb0a358518c9d4a9965fa7b6d) (k 7 20 0x754b53b2c454dcc9d344bfa99f6acadab0a5aa0abe4296197a369b8b12ec632dd3791d0d451f7354fcaba729b97e9fa6a8dc342c686a28d19a9524b91a5f9664ecaca1996b6852e86b6ad2afd953a9ba8a27c9d4dc832cd6d5d8ab0a950d4d87956b48f67d97e63a7f47515375384dd5fa995697906a91fcc7344549976d2cd261669da7ecb234972acbf2ec79344a79a83aa6aa72753f5bcf517)) (br 126 (br 148 (k 6 15 0x12752d4d27d650a6a193e55d4d71515854bd3f5747acc42755d50d37a38ee97a771f14728d372c5969792f5f89d28d4a59cad17) (br 143 (br 139 (k 4 6 0x13720d3b52cab24c56546ab99157a7ed1) (br 157 (k 5 13 0xad56aac991946b24c772ca5d9329ca7eaeb44a91c4116959769528d6254b2ca52bc9d) (br 151 (k 6 12 0x25d623ca8e8752c7b24cab1dca94e54355a96a3a6e4b893579594ea5698b441fd4a56956aba8e4b9524e962bf) (k 7 20 0xad575574c5672e34b4cc58c9d2bda2b48c6418de529695fcfce35792e3caaebd93a98a5aaca72b197eb694e3f959a1a7e29c8317d635ecc750d3955831ca76156d2aebb633ed274c49d4b54b1d57349d1c14686ab93a51429946529563b9a253d0d6958d331966394b3715649dce6aa5a8e03f55ab4a91947721c564ab26516d11c632952cb9fa6214ba394b6158c5895a52aff574fe5723)))) (br 153 (k 7 22 0x59c13a8728e931dd237d8ad9baec8d25c7f44d274fd1703149d394997671acc91a9c93254874e952a29669d9c69aa4293ae2aeacea1a7e89b2d2b29455a5e4199698a7e95a729bafc4e92e98a4e3fa6a9fa72b7) (br 139 (k 0 0 0x0) (br 113 (br 137 (k 6 13 0x2566e43a62b793eb3d4d2b15a538c727c3ca9e7e5da965c52b54ebe43c8c40d9d2b48d3111d8e9b8ee5793b2f2f243b1a3badca5) (br 149 (k 6 14 0x31c58a5a4ea547128c792be8e874fc438e6638ee5688e9ba8f2f18e0cf7f1ec85106438963db2c732bc47a38ee9f04eb2c79a395ab7a7e3b89fabe9520c7763a6f2325ea5) (k 7 18 0x1371652754797a6216f49abcb32ec759bb44bf29c3f88ebf996388ee4e94e4fd4718d565289fa54815bd472b4773467e39a9a3f8f29ca42a392645a9c33aec56adcb4a74a59b935346632328e11d450776394f232952f2ce862b2a693375695551fd43515672966f27))) (k 7 16 0x24663bed3b0a25193a9b94a57aa72b26e1464e90663a546f204a9959f6cb12d43926b1a7eb3a545f2a49f274a36584abed394bd3f4dd5a32c5358cab4bd375fac41d5439195e5f9319f93e9aac67daba5bacea7)))))) (br 125 (br 137 (k 5 12 0x75499468d52c49adc8329c6596e53ccca2c7cc727d23) (br 135 (k 7 18 0x2dcb3234735393a5dd4c8332cd10bba0a6f539ea9aa2b2ec4a5eb4abaafa7693a63472a697aaa939a2a3aba54d4d564995aca32955d3452f9b9625da6329090aad45294775fc954be86a5a6e49a4e4fb8c659a31f) (k 7 15 0x1374bd4354c127675de6a931ac6f1ed414c58f48ebe959669bccc9aa6ea1b1e9588727cc14dc9a952a70e29aaf6935a48312a9db3a4e4d53750c8d274d14b54163d274aceb47075a3a5e93abb2928e97a4e91a86e3))) (br 135 (br 91 (k 7 21 0x24ca52ec554a3a9a8ab58eea5164ab1baad2748152c3ba648d28d45a1a52b1aba7aa9ca1a540f24c8e2551a4810ad9ba729393ea56c982a2860cf6524a9eab30930775291aa74bc7526243a72ad6c982a29ea4ac4c3754b25d6d49d0d12e59a8eb1aa737505392db311baa5932a76c9460ad2749751ea6b6a5f434ed4b58e7a166a9cdd3151652bf) (br 139 (k 3 3 0x38d314dca9) (br 147 (k 6 18 0x5cd8b515414e56b5fc18347538c637967432fc9f4bd672c53b123a197e9da5e9cb64196bad7d4351e464f9665fa7697acf3d277292a73717ea2a771f) (br 84 (k 6 15 0x8daaf3d4c420e8e98d0d0d54e8ed1a8b374bd3b27cab5749da46a1a5e51a629092327c7d4853b4be7a58b2ca51563d9629b9965394652afc919771326e7a97e9eaba9dae2989571f) (br 161 (br 85 (k 7 14 0x1e4e256aaa8727485296a68fa7abf96251afc8d10e832ba9d94a90a7245962b355c97272ac90ab1acaaaaae1c723575395156555ebe47c85295552c55da3881565455753955ea62b9472cd5f46a9c2746128dc69890695) (k 6 19 0x25c3b9629e93a4ed472c55338d6751a7a988fe85294d12554520d5947d572424a90aaeaaac194aa9d1d4e4b87f51d454bc835fc7129d7e8732c3b9ba44cdd5196245a6e4a9964b9bcb3)) (k 7 14 0x51d234dda33d4351338cad0b8ab294cf4b8983374eea686a151f1c695574177232c52f658854f52324ca315dc627ca55751b5cd669d8274a72c596b3aa624c6f5fcab4ed673d2555d4695348d73555574bd4589d7cbf)))))) (br 134 (br 143 (br 139 (k 4 11 0x37495559329b94695cd4c727445aa4ad) (br 145 (k 7 19 0x4f54b5aca525c9d21d4e5d92e519167a94a3f93a49d643a94b41584ab0499f92eb9ac67adb5714cc506ae538a7684e33667e99a7a0fec33509e8c64a94b8713d5d9c65395663cfca3ac8a7514c725d8d5c4a3abade18e9612a9ed146f5dd57276c2a0a8f43) (k 7 16 0x13d13553946499ba68d5c952b47f5845667f4328637d2ce32dab3a0c6f1ee7e2f9c6b2ac3735e53d565614dd915b46866abcce6c6c98fe5b539a5957958a709d1e696b9a4cbf939594e4ab505375968747))) (br 139 (k 6 11 0x4aa72528ea56adcc749d354ac0619ab056d15ac79996d27c878d92a9a94a56b04c720ca39385bb04c79cb8c57d3749cabac8ca9c90a4b9a24cacd674ac9fcdca91e66ad9) (br 149 (k 6 14 0x26a54aecbf146a2a4e5f98ee34d5476caa63b99654d765692a899665289fd7c831ddc69f060d1c7b27d764ba6a2bea327d35275b26392a4fdc723) (br 137 (k 6 14 0x1459badaa1add835bc0c7434fe8aa596f232873914d2dc79306da56a8b236255f4e4a59fb8c6c93a5391aa0982a2a7f33) (br 145 (br 113 (k 7 15 0x29cc70ad539964f8cb63ae65bd15790b7a9b1e63ae73346c538f24a98263a42a08419aae65ba8a29cb7296873f1654f67e8da66b0a82908cba1a8b4707749a66a3dec8b4d54b4cc772bf3f54c2d9a260db5435394a5b83da9cb74d58f27) (br 101 (k 6 16 0xd14dd434f9162f94602d26a29634b90e8da8629b2751d5358c5a56520f0e60cfd4b5c4974ecf5414d49fa8eabaed6d07a9dc4f51d4531d269f9769a90e4a94f33) (k 7 17 0xdeab584bb2948b25cc725450d4652a662ee42906d92eca55698e6e92aaf921a3cdc9f15fa2a4ea9a7e7aa6a8d94549d1b6c976304f5a3aae999354f4ad3d56e30f4553468d65272ac6b2de7e63abe5151bb8cf44f4dd52db263adb2163d6151d41254a5a193ea7))) (br 93 (k 0 0 0x0) (br 147 (k 7 19 0xcb274d946c4197e286a74ccc120d96b989d5198e0dc2aa9d4e582638ea9ea8a51af26cb8d531677349d1d371b2b998e6e8e355256669ca6ac3a8abaa7e60862e96c3b8d6b54c3f9264a98256dccc3d0e8e4581ac8b5cd474eafc8d24cb311a49ab4c19eadc0e4a79e9b29f) (k 7 16 0x4cc2cb5f5ad4e4a92659906ab5bc9f2873d10ee3126a993e1d906acac60d926329329ea1c8327c6f18d9607f43932a725c9d4f57e564d918c9d4f5871246b504cb1be865a6ce52acab0aaaa0cd49d61d3d50cbf71967471334d563b396737)))))))) (k 6 18 0x9fc7d2155c972cc4eccd292bc9f46d33658f2529665694e4f9c69f95e6097691d7c5d9469593ea9aa5392465796690aa694d0cb7)))))) (br 135 (k 7 26 0x2aa628ea2b8f731615094a4a92352f0c53b95a548f6a9a1290cdcb10c594a132b093acc9928e629baca528fa4692eb98eeb19273721d5155d4b49d3b42498cacb2a424b9312b4a511509165269591ab34bd230d2a091a3ba4638add8a4f962f514d1c73958d4b235665192e54956a0a460aa4fd048b535575eda32352730485254a9272d925e56b294d9b96f0d) (br 126 (br 98 (br 148 (k 5 18 0x47d2b20d7b58c7554d2325c8595a0ea4aca9ca3ea3204b127254d3962c852c656b331cb7) (br 144 (k 6 17 0x1d4a59ba5aa5a769fd953312d1643a96d4ace93a665b9729fd551f53428d53b2a9a99a465bd1c155a151d5531ca32e51f1c73256a8257a7f394bc95) (k 7 18 0x26e599026395e832dc28d62418c2a88ca3c96e3a902ad0c76ad3b21d93b2a66a996f4715a9da9a99a8e5bc8c23ab68f90e639025695e59cad49099accaf1d4c72b502204751ecaf588e25187e650e56d1dd2f4cd47524812cc932821ca5e4091683126a4a6e178ea41902979c54a294b15c841a3eb3a8c812dd3331cb121cd22a6af31cb72cc83a26978ea8f906aad652b39))) (k 7 22 0x2a4871bcb720e7aa6aab1ac7b5556310650aaa9354c9f5354111f43a8eadaaa9b8de3da9a95947a09564f9267a84f9ac4124e6a83ac495aca9cada42a6abb93ea4a4eacca563555232843d14c3341a729792a3d90ea3ace3a85553a4b9670758d392b5569ba5634856a723aa929ad652b3d4698f93ed1)) (br 132 (br 143 (k 6 12 0x314a52acad5e4731476295a9b92a58a8c931d4c744cab30682f55242b6829fac6959519c9470d0159273932e75a3923569a256672626569ba8c41926c7629572d) (br 134 (k 0 0 0x0) (br 166 (k 0 0 0x0) (k 7 19 0xdd6d227512a420d2b4b90e9892a549262b23791caf1074c5492dc8e9ca829588391d1c51d6656cea24d069198e5b9310fead92683624b757e276596aa25f42c946b19269798e5b966569623ad04aecc5311a48b505666396e5c9625491a518ea89a5f6548dea12611d66328ba638a68300755d8d6d4b94c5413aaba59c1cb71dc24e0eb1ce5230f6096b3a824391cb94e5495193959a469798e58cae6ac5)))) (br 134 (br 143 (k 7 17 0xd93d4b5284dd4cd391649d14aacada5ca92969ea4e4ad624f551d6d2e68215a99ac6c7344af28ecb512c64b92657a6e5693f2b49da08ea51a56a9094dd559524c92e095a8aad95a394a0f6d9578ee519a25c8fea086eaacc7504a39c8af1f54151d2366e5735) (br 108 (k 7 27 0x6069a899bb2b4fcb74dcab20ca937467958ee9fa0e4392e49a6e2a95e38c939ca92999565bad4b92cd2d1515b672a49725689ca96c0a269bd7d534fcb552451d5b21f2b27546b295194baa149996e0ae99a965cd455f584b796a9b650f2429163b946544955256b65d3eaf89f154695468e27e725b84f8d2b4aa34756539599725ad472de6e09671ac35156d6760d3351c1e572ab92a9f4e42be6e5735) (br 113 (br 99 (k 6 11 0x24c8b4fd2d9aaa2aa8f2548fe9f4cd3902dadc714ad6a27e969c47f2dd3e95266968feaa8ea9381b958699ca844b6a29fa925486b9994d525239388d254995ba72ad) (k 7 14 0x27d3e9595a8d24c7928d2d21539554a8a669c926429fcadd8c87555391fd2b48d3e2347f205564c8b1d45391dc7f5554735056e6b2b519424995a52aaabba723ac9c4092a9a92642aca46abe3d55a1c48d2144191acacd5534fd2357d394b55649d516a52d4d53944d812956ec1)) (k 7 19 0x2caa12552d4e553504714d55f17cb28eaaaaa654a9a50aaca549c772b4554a12a89693aa63896346b1a9c8a091ac15690ac094ab308ac08ea2c95ab70560863f8dea3d45971a566afa4e5496e4a8ea5ca752b)))) (br 131 (br 154 (k 7 21 0xa92d4a5264974a47728c4b546c52c4b32bda25c8fa5794a2398ac18713156159a3e949c65a871db4a9418ea51a4298d1c28d5531d8aa48a331c8b7192e41a3e554755d48b31ca357d3f5846951d1f90a533928e28cc75547f71a765c9ba548a358a969f18a7a96aa3a66599064ce524fa632b) (br 84 (k 4 7 0x1273127cd9274e32c4b5) (br 98 (k 7 15 0x56c7f4ec871ec75262a3a6649ab2a6962ad4ad37519724bac2aa92abba3e1474a93a3b926b321cce639594c44ad1d5b2ef5512ec73a862496a34e5339583ca623ba72a320435abcc71f48756cb40d6bece53b4ac7722d5edd) (k 7 19 0x5656651a54a11d45344c4b214ab1672931ce318f552cad1ae671aaa94ce52b162f537428e9bb452b9495a8f962585594e57758d134a44f98e5c932579621c4b947d21585634e499164b14a93a59db52b969ba8d)))) (k 7 32 0xb7568d2ae91a52b16cb375e52356d572cd4b2ab3f49d2f333335f40aa7caf47d59534b12755158d2b3440358a638e2abaea45aa69796290abe938fe2a2a9a84c52949d2cc77266aa5789ba9640dd41fc8e2e916b19624b90e57a46c54cc62b1e565b8bf98eaa96250d452349cb74fca4c1))))))) (br 107 (br 126 (k 6 19 0x474caac8ea505029d26c911a4954eca12e5490aba4a94b54d43b8b92749b1d54a979262d66a44aaa8ec552518192a6a528ca57a5a4c9129b9658c8399dc7551c632255b4dd6b29) (br 132 (k 7 20 0x952ca9893ea995aa4a8250a5a6080ecb4892a56f1d535235191494d54d2868e9faaa51cdd512a72f58bd5130a4c8c895495aaea5a9cc349693a5191634a32979523b95e9aaca86c7428deb49535516a5976148926d625266ab0aca86aaa97a3a98c54dd) (br 137 (k 6 24 0x9d5456d27c692049561ca322d3f30539244b94b57549549295592d44fd3959cee5692696b8caf14b8e8aa48972b0a929c96ad9) (br 135 (k 7 20 0x1cc712d48998aa22a693a5eada6ea592a1a46a32588b79673757d274bd414e40fcc4a5a940ec95978eb6495554296c6bdac55b5ad932deb5af74d9ba4aaca4e24e5e28e3ac1b2eafa6291c54a9adacbad64494b4dd53615391556d565556ea2a3654a262a5b02aa94add454b1a48a9a1c992448d2256b29) (br 134 (k 7 21 0x5ccdd4e9122aa4ec75824888d56a329ca82a89519aa5a932e5490ee93a3a9189643a94b514d524ab4967e8ea6a27ef549549555534764eae9499c8a92d4ad9988d96b8caf04cad4755c567a68f227e3693f4d1dc631e55a408e2599729c8ca2da499dd375ad5b2ce6aa4a4a4496b54d3349c9ba6735495398eb642b49ba6ab22e66a57a5b15) (k 6 15 0x1dc892d55958555524b326d2d2b4952ba5ac9caf58d295752d28c9ba4a5e46894a05554b66eb14c49b92aac8e31d)))))) (br 108 (k 6 17 0x4696315485294652551c9f4c44997239941594dd92a2a4fa9529465312b56658c3d351154d51a59a270d2651d) (br 98 (br 135 (k 5 10 0x949029354d73119a6a622933794d253b4e5194256256a824c5eab30f524c954beb69b) (br 137 (k 7 17 0x692e581564911169c94615b5928c9b1a5812e65a57ac54905ea50ea2c9ba52a9256a6248aa30914a3a926458fe91acab106281485491b49d294b5568328feaea969bb07192cd2148bd44bd2148aa296a8329) (k 7 20 0x2949d5f55d4853b2345d5452d564b125a9b9c646ab40394a44aa646d1d31272a4b8caf24d1528d23244ad5893a529ba46a5e4d44b1a4a3274a51dcb346444cb4915e539375159ba6309494949464aa72528a4a5b392b5553b941091224a33d48a4aa5237a951955427e5b1755725e328aa524da5a449725194a7a8deb159a8efd))) (br 96 (k 6 21 0xb351d3937555474ab525132a4b926d314d48d2961250a729289547557544a14e4a58696ae30b293a95614692d53549ab671a92969725094b3323b0f059c95474e559554756e94a8ea4729) (br 113 (k 7 19 0x26aa6b18f29fcb5515cd419ba26a4ab5352e4ad5249524c7f96a4e9baca2e46f2249525c81928819098324ca6a832d54495524912a5195961298a2a1d5479488d9a88aab519254b34c5354ed2751d258ebd4244f55547b27e9a4aa2a9a92692a829ca5a8ea930d) (k 7 34 0x1094d4f55246d1a49127c84c74650977a91a7e8c62e932ad594671ed5f54c4b244935ec693d55b9b97297a6a9193f1525b194c50d4cd25375291d4b50aaaca95524554254d2cca923412aa9cdcb349dea508caad272b523a4696a48966a4ca5628691d99c4c3f62a89a7299ae65997256a3a9b))))))))))))))

set_option maxHeartbeats 0 in
private theorem part1 : ClosedState 117 238 (0x308000000000000000000000000000, 0x2400000000000000000000000000000) :=
  (br 109 (br 94 p1_0 p1_1) (br 130 p1_2 p1_3))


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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1.H1 := by
  intro c p hlo hhi hc hr hb hs h3 h16
  have hp : p = 116 + 1 := by omega
  subst hp
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  exact one_case (by decide) part1 (fact_or (fact_or (redAt hr) (redAt (p := 117) (hq (118, 0) (by decide)))) (redAt (p := 111) (hq (112, 0) (by decide)))) (fact_or (blueAt (p := 121) hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1.H1 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1.result
