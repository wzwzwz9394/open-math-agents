import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @ordinarybob. Symmetry-folding Central238 SIMD verifier adapted from
-- @bigdegenenergy / @GusEllerm / @wholien / Michael Siebert.

/-! Refutation of OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1.H3 (slice p = 117) for Van der Waerden W(3, 16)
on N = 238 via reflection-folding multi-lane unit propagation and lane splitting. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3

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
private theorem p1_0 : ClosedState 117 238 (0x300080c00000000000000000000000, 0x22438020000000000000000000000000) :=
  (br 81 (br 149 (br 127 (k 5 15 0x14338a92b8a028498a674dc375bc318d634a5c834749b27327) (br 136 (k 6 21 0x51c4b6ae4598c7f66d3b5069e87a0a8eaaa9e9054d49d19c2b57c5fa389a94a42a36c326b4f1d50593d6d431ec64d7350d51a3a96878a7d6d4d2755d57d430f49bab9165364f490ae4fa0d0d) (k 7 17 0x2f2a3cdc8347c9b11c93a6a52c049d4b55d19151d4b56e6e4e88eab93e8f9064dc25430973f94b5f325534d4833166ebb9098791646d5b20d37114c99389ba92bbd3c8dc2483a3c140f64d91661c6d3782a6a8f8f287ca551))) (br 127 (br 65 (k 6 12 0x994b475114735944761e8f89e33911a1a77214458358d3b13c7d2661693d9c6f0a1c2d1d538de93aca4c88a8b) (br 69 (k 7 20 0xb5c7c3ac2ca941454eca3e8d285c75094e44063a9ca0253125432744d1f44b4d4811e5112a51d3a85f87a9c8d894c2d9350e3e82aca9d8de848c68799c1a66e87a7284a9e1b9359dadc5ee169da5296a36a1a9288a0282a6a618ce87a3b27) (k 7 19 0x2ec31a4532946147d0926a82a8e25c275ed471a54e528de152a14251161a045f26e27a85cdd273ca5a94c751146d86a392e8794543ccd50d2d4151d4e49b59d4e5251143d1b25d4729e1264a1498abaa3a12618d29a842cd60287a3a9909719e72888ea49d532661e03e711cca94a46326e3a7d))) (br 143 (br 136 (k 6 13 0x994247b4c8de3190a105169e93ac91439ea4e9dc3c3da9d0d1494f8f64ea7a4194e84d1ca0af2aea1ea5a131d) (br 142 (k 6 15 0x2c684a6e968ec7d26d0152d6351c4d1c4673193b8f09cd8d271d54a7ea5a688761f4c7670fa42a5ab88f641a1286a023aa7c9b94293a723a90a869523e936a19351e54e8b) (k 7 15 0x1bca73f50a3898a9a94b015053b1f53d51425d3b51c7b27d51a2ad70f50cf513280a123aa8210680ddd4e6491b4266e09952a0c812150926ece93852a155d2755126d6325c9ba7309404c60c64f64d6315bb389a3e90635a726750cb183943d021ba027e8f6338359f5370dca93f4d1214799a82aa74589ca1eb1b16714047b1ac5721280a5c93a0d3f0b))) (br 135 (k 7 16 0xa198a4e4d127c979e94b214dcbfa6f1b3d5091452dd774593aa094a9e845cdd4754e364fa630521a96b19523ab1ea9a6e13621a728b4256e42965274974f5052159227475595394ed094dd4a3e95318d5d2cea98c74327c32c9cb74268f1d28e62a729b8a5204b7266a6314431e47d26cc64dd2745941265515750b4fca451c975d4994ec8b27ca590a1229e36a894993a0a5ce5311) (br 133 (br 155 (k 6 14 0x41d44c552d432a7394d4c340452a62a9cec7b13c836492e3187e61886a2ca58087920e7327424b28b2d751652d3a86a4e84a7252c744150d295094d47d14b1dd19871b) (k 7 19 0x2726490a52c85351f49cced515ed0152c40696c5aa642a876718c275924094a3eb0661c449f14e974242724baca814454e9d8ff1b2a63d5164d8865046720539264a7418f65ec9b08b9ab02a4d6c64a02ad8fb67474a71169a8fa3d93a59c7927503534444fa0253acec31f80299233a2c811fd351f54b62c4593a9f10a459364198640d9c46153ad8f641a7d395ed3d46e7727)) (br 147 (k 7 22 0xcd4c413a6a5294296c048350d4d514f52e261906539a2459324f8b7295474d537869b156cc32942b80c742f8cea1a3aa394e8b3d57d545315152d284671f497294812a347274a7b26a64f9064366b051165ed57a0a5a8694eb3ab66189d99abc9ea4ea83494b4a4c349920d3e083a1dbd4b56d2d51e3b11) (k 6 11 0x45c04c927d572a5111d47f4ec32430d2f8f29c9f51284814147d434a91d6a61d4a91f49d1c53f470b2649427e9529a886a12a1a2c974f50151e3b37))))))) (br 97 (br 79 (br 141 (k 6 16 0x73c3aaf3f2956357d4f51c8b13d21d214155234a1645a4e4c8e23b4d48894a4c8ae2233d485523aa6294a225099a8294a8ec9c5729e1623a12a3a035b10a93932ad8ce458e32b) (k 7 17 0x674c5355ac8720c8b4ed9325c3394aa2a9294a7a2e93d4c90ab494a9aa42a288e6cd9d4f14faa94a3ea5d4b888d72f0a4974651ca92b6a7e9dae29ccd51d296163349aa2d6b1cd2155c83296024fcd921d734755955d5382a5a14a3891642a53355e62209c2b4b53f51d3b65c29d01c999e1b2704bcd48b215054b62223aa919d2d5146184a0290a1a07133e9e4f2b)) (br 80 (k 7 15 0x22287484f52052b4350123a908ea8683b18d211b43a31a0290a6e7b0ce7921a8121a750b64e545614451d2c4814042d8591184a5c93a7697a4241527889115b5491953786aca84a163fc7149d0d4250b4bd118e88693c6d295352d475214ad6520509809ea8b08b8087a3e90e40a8a998651b47152e3a10d591f4811bd1d52ceaa9) (br 82 (k 7 17 0x257113f46d4751b434418e619e3697a4e3f8119ba9220e1a95a2285195010793aa02ad9067fc853754490c9e1624e29a6f0b51e1a49d0b888ff1d50d49cd14052f8e8bfc452f58d37404c54150d958a3a1a88a4e85a3a674ad370767519a4ca3b018d8199029ccd50b59501314853d50d84a5c25a3a4252b5151d4cc650bc491f4792363e89290a3a754b8a39d5271ac7d4ad0544509428dea9) (br 83 (k 7 19 0x4451d4dc88c34b2c2d093d4a940484a223481a4ea80a72ff4750943505445378dace02cc6c5b4cc99a79dd674451d2373757c4f8591b23aa1a0a40d9c7b1ff534046993a5c828f6b9a02404ea66932368e23e8f27ec74c5545058d90259e2241a1246c834e51d58d1157c8150e1687) (br 102 (k 0 0 0x0) (br 84 (k 7 16 0x10d21b1d3f449c7f9aa57013fc6508788a427fa8a86a0a46d2143505808471f4798e897a3a438fa58c6d0d42d213aa5c4c521858e6868de1fe770dc7521d2f958779b8f6889fe98ab63d49c7d4bc730171cd2f9b9d4718e84d662209730b4246f4ad1d236ff416028b) (k 7 17 0x23a349fe7a9d5114a46d2146298cc54a48b1050a3f9fa269ea328413fceaa8a0c4450b41ae44451b3f8da859fe15ba89952e809ea7e9274b545474854ac5546d160ff114c4ff3f5014856543493a370b11b49c4580a1295a1a04e228b3d572991c479))))))) (br 65 (br 79 (k 7 22 0x10b49c7751c4d6168894e794b47749d3d4b50a36a0287a56889363a8fa21cc6ae94acd1cd050b59c52187a1a0ea8756d2949d734761652a22828fd4142dc2d0f53a748f932adafea6a228e94f091fa072848ea528faa4a232f043271337385a56bfa5c0859a8d2a2935216ce8f99231c2d1117c454864eb18d13d5394b51d4150f0c65c8fa39a5c174465ebfa569fa768b) (br 83 (br 133 (k 7 19 0x27f29425114d50141537266b1a86358ee405431dc6b8fa428e879214ff206fe294db1dcc52748b13a148ee8133d947b3063d92eb9a6eaddec8eab7a736c775163e3db56cbafe23b4387b6ebd8298ce8b2942b21c7b9f8795266ea597f4de673930ea089d12c8b205054d533444154693b8d682c747b9f9339bc3459d334dd5b13d73b58cf27) (br 147 (k 6 15 0x474ce158cc4b66d4b405475ad571438e96787a0a9fa033928682dec99036caaa3897434dd9b8e9627ec3423b0d1c5415ed053168640a1ea5a667b) (k 7 15 0x1114247751ca1ad684cdcc559c5451d22e22b1a027f94347487275632647b4da227336d395ad35504f55ed011ece20d2269624cbfc71066458d225aba4cc747b435fa62c7c14a4ea224cc752147e86bda523d894a227f91658dac7b4d91f4158362a1b0f))) (br 82 (br 102 (k 6 11 0x11d4ec4fe86b9a6e9cc2c3baa2ffa8a52429fabd93642d1f28b113f4ba1365290c2cfd5449bb284d274675ac793f49b86a642b9fa40a1a7f9bd01) (k 7 15 0x1114a4ff2054736c334a52b43cceba8fe3c90d4450fa8a649398ab3a1e4a63e09e1a95a228e9367d2a287a527fb4487a3a5465686c24752221c6168697240a0a7fa8e0a48147c311dd27175514ac1e4fe8f9fb0d4c8714747343481114de23a71534854ac2ec3441204ff689654152b4354d476129d)) (br 77 (br 67 (k 5 14 0x86d19787a15c450f47d1d324ff18cdb298de9d1ec711f499) (br 147 (k 6 16 0x1622f93a3f20501446d68eb26325394750197a2c1aa3aa0a6486b4421a9d1fc8113e661a51d1440fd011a4510e4610cc4f588ca5d459a2971f473) (k 7 22 0x12f50e1e999437f8c61750d958de9d25e2228fcbc9cbfe66879b6958851d5112525d47d3997c2c734352d4750141497972a2a7258a2286a3a94ae68fc3c5768682a42bfa1e8ebfc174c72b4584ec7d33444db215350272b4351d1a47b848ff475a2972647d))) (br 76 (k 7 17 0xbd954ff9ad45794b5271150f3d4fd085d54fd4ba1e228ca7a90a849750112785c342d70b4cd098f8ff651294754348616a89fa43d0a1fc714ac6fbd898bd52b3fd2d114853f5092e8ca23f0b3f55749e1a1ea7f4244a4b68ec2d2db2a747aa3a868f54d4d95145f2148b858d23ea561a4d919c8b2744b10fa286a16a12451644e8ae4ba12f51f4feb1) (br 62 (k 0 0 0x0) (br 78 (br 132 (k 5 24 0x5f9790e9dac2c4afeb9ae2a0a6f0b1bd5951c7f103053fd332171120b2b5352d4750d) (br 104 (k 6 17 0x8566d7343c8585ca4714cc732632721f210af2b53490a4eb8a56ff24efd0651d48b7fa7621c671de16378e297a4e95c752d0538e9fa30a1640a5b0d) (br 69 (k 7 19 0x4342ea1a9d9029fdac611bd2b5051d0aa2eaba858fe4098a3899c1fcdc4a52d49cba90a564b08c672e465214c610b4444b3fd72631d50f204aa3991f435fa07d0562a3a97094a3e399fe713f52d5950d2ea8237a3a77) (k 7 22 0x43d1147d2117c73534853f48fc352d4ad271c488881325214f50d4751185885a3a39ad69daa282a225361d217fa8e435479395b95ccc8f8e30d3fd31505290c461204753d5214455b61cfd1c53b3147f257271ce666f)))) (k 6 10 0x40d9c47e5aa8c2d114ac4d3f529999855d10b184ea3f50a18d72398fd43d01414672158a8b13920616a898b09)))))))) (br 153 (br 100 (k 7 18 0x2160691fd5729a5c7349d3f5c8769b474771f4136229ba5698a9a969fa4b5fe23a9aa5a88a2d6e9923639a563b9fe8584d9f4d12652ea509785a368fa76888a61dae6a1a6e9490a33c2c9ba171b4ad1f1fa7fa0a21c74a7a3e62a5696a5282a3a774451620a8e96e98995113fc77204e61214a5511cdfa95c6d6749c3fa86abc14b709720642b68fe93a530b20b11475369d) (br 149 (k 7 16 0x18d0d3fa74a94e41d46731a5c5f888d290a82a9a1a84a3a54a622874559d51316fe3fe6e476368b03ad5d7f46d3d5062284a3a86a6c19d42549329aaa262a523890d4da4e2e44d264711f49b17d27286227b) (br 163 (k 6 18 0x1214251162d430e629a5e969528ea6fbb50db625f1e4767e9aaa71b5cca4a764c90eaba5ea99fe88ae7272dd67) (br 156 (k 7 21 0xb12846f2dca547553504f5204b7434c503f0b4588fa16a0afe8e96e8b17d634d8fe9787f5284d1dc7d2dc794b942754142c6828562f8cc571f47b1bc812dc79538fe4387fa1a8b55d2f1e4b75088e9cca15299c1b6a72dd2e2c5632dd365910d8ea6b0903a94ca58598b1b) (br 142 (br 134 (k 6 12 0x1f45568650e7e2c74355d678fa36a718cb6a865f14e8dac6b9a22aba8b7f04c6355d4550c732c5636d845a747325ca14256e4c94b37) (k 7 18 0xff14a4e9c55b2a69732a7e8feac96ea1ac252cdc0ea8b294591bc9b4147fad8f6428abbfcbe1d45957c97299a24cc2cb11bc6347c4b9165bbfca59b87f9368fa1ccd2649719c1fea19d4671156129942268862fa3e8b53d952709e8b1dc9ad4d5719c5f0ad675388729c53acf053d5094453a3e871528cd1d56722c7d4bd2e2a6a717d674d95b3f89ba2c974245f5b94319d734155760d2f4ec7b54e4e73)) (k 6 20 0xa4a7a3998a3b94a50a86abbfd37262c3a9eafa6ab3ad73d3659150ca125ca550549908ba14f4f5064e9bc2c46c97525375ac6359e169aa8a1353d93ab594a5bc2d4393a5b0d)))))) (br 57 (br 161 (br 83 (k 7 15 0x51e1b1d4a4b3c443f67e414fda3a9e9ba231b077584b152c752f2fd504d127f0d51e3b1f019204ce4bb2ebba6ea3ace938a7c6d2da9ad6ff2828d96ec7a62a949c973447554d5b2958f2dc60d5ba9ace27d1e3ab58aea8f1d2153156d6b7f9414f527416230f) (k 7 24 0x1d51d1dc5f21a82a527e9fe42a9eb59a45d204c917c6f1d51607a774391d3fa74b110ea51f42745f334a51ed6e8d85e2b8fe428fa9b0871368b3fd3a9c9025494a3aa3a026a926cfa970264a4711d53a4d8f6d1)) (br 169 (br 151 (k 5 14 0x14f4d4f549c40e5e63272a535574874ee363b96e7a83f5761e9ba2d1d) (br 141 (k 7 14 0x4753565d294c4d13f4039fab8a3a9ca76abbfd3f4f4a53365286a769ca3b0f159204a929602a49fe869a327153471f4475fea0a1e4d68e7ea024064f5b13a549fa64a8e52ae29c89b5553f49cfd2a60a18a4ea2d31334a5162fd94a774f) (k 7 16 0x26a5fd933447d52c858eaaeb598a82aa33726c4d94a4bc04f551d6d5155b3447d8ea92a7845aa29f94a5493b0555cd12dd1d4ee1b2708b5060a9d9a21524da4eff1ee429f9272749f26d511e54d2d7452dca53365214eb75955d3455b26d3d5fe3b0f))) (br 127 (k 5 8 0x54c252753cb129c7d236bd8d23b96e93a5c38a4e5b94e9b) (br 147 (k 6 16 0x9d8292ec1acebb96e86a929d8b8dad41326228793b8ea2ca51524b9363f9f49aa0a7aa8a3aace8e96ea4825e8eb396ea0cd4bcc75054b62287a9c458fe43a52d1) (k 7 17 0x214c54f4b125c77539a22c49b555169d93f290a79f884adcb1aeace869a31d10e8088b27ca756d015492e94ad69db2e68aca58afb474752d4e5019a87ac3d414e52d435354051d65d3626c9d3d58a12f1d435fb1f1523fa1252898c757b4b4fd4d59b47d4e4bb4e23f354c52d52480a1e82a6a4baaacbdad7b152dbab89f69cdb5958763c7fa780ab6d6b564a725c82cd66e09a9baa5513154f27e771b))))) (br 49 (br 161 (br 104 (k 5 13 0x26f1d3fc814a50b4ad2d5244589a9d2147126eada3ea493a38a1ea505e9b) (br 167 (k 5 11 0x1fc8b9cad67eaa6a3a5eabc9c88c7c9cc2cff0358ca8b1fc775c8ea97) (k 7 20 0x7f1629c8fa5c96e276625bab60bb2e1187e4bcbd274e5214351f8784542d351f47b648879531d23a973241fa223da5eb72e44e5424e992b2a3a7ea6296a6a5c9fe5b99c4bcaeba8b29443c4b4c52942d654b4fd216c94755b19d161bd4a9c864a2d2b19d0f1dd2e49d1155d2947d2d4747156c972e5634acb2b4e5ca5696cbd3741))) (br 63 (k 0 0 0x0) (br 177 (br 91 (k 4 10 0x13f51d4b4dc772a4ff294a14254f) (br 69 (k 6 16 0x14e128fcbcb14a4a14e51d3246b64d2b11d8fa82b5a1e95880a1e329d49d2e65e9727c7b15225ca682a1e6da16b390516d014753561c80c7c9727e5e7fa1c25f0b4b52b5090a5c9fa6293a67) (k 7 18 0x7709f84cacff51d6b14d0b47d21548c28719cd93440f68ea5b1f59d0d43c5498a87acea89432b8484d2850f68a5c9d097c7c864e8b6212869fa8e90e2ea750112b47d0a2eaa4979f4cdab89e21e2c972428f7092949d324753452e9b))) (k 7 19 0x13593a8a629eaaea568b1e49d345475044dd6da0aca299fe979a31d1374dcc91ec978295290a02a693f6b3fd169592b296824ad276889bdb63b0f016878a6aba3aa4c340fa10fadc9c970bd163f21ed612f3726cf613a50afa7fc9d0f1ec87294cf0b)))) (br 79 (k 0 0 0x0) (br 132 (k 0 0 0x0) (br 161 (br 41 (br 135 (k 6 14 0xa725c7f2dc438f65094e9c8fa3bc151b4e53b484ff4451d2650a3d5374763e86a2ca52428882f90c7b1f47f25e3a07143932a0eac3f56c972e45f9780f8faae9b) (br 127 (k 5 12 0x574975ed4710e9bd4c4f132db538ea649329b94282ace5ba220c5394dc751dd2d8ea2c8f85e9b) (br 143 (k 6 18 0xdb859faa74dca525d3b55c492c54eb6a6eadac22c6724deba9dabea0a5aab92f1d4bc9b94a4d8e23db246494e6d93b47) (k 7 15 0x4354eabacaafab71d4e54f3253726b3b444bd9923a9b69d9b28893b470a7646420975cc85514c51b649294853b1f5779c86894e62c845d5943888b53abeaec753156d4914e3f94aadce67e4e49c90ac392e575794e587b099252c749cca66f0b1a24852956d49594db6490e9fa6f2f)))) (br 69 (k 7 21 0xc2a0ae5494a51d4bc4ad1d54a7220a88c3d1d1bc6b5093a2a686a630f1bd5f4ad5d3fcbe525928721f6553d2d4a52b4750d1bd1f3fd3a8d8f63c8fa2484ae9ea4ac627a837761c7f4bd1b54a7219539084d14354f509dc292c985a4e82a1a268774347987a3a3590b0c45d475654c4ff415524da72b708ab2a3e7fa2216f1d47d214461ea7) (k 7 18 0x1f54f19cb92dcfd3fcf52dd0b4350e938ee134f642a1e5ca641ad32a49523a96ea1066e1d5d5963a9c90d4450512ca99384b1ecc52a63e21dfe2de1ea7344164e2358d23d8ca428889d5294756d43d0d4e4cd3e8c25c88505e8fc750f444ff2954e649a25ba6c2dc351d4d1438ca2e8fe9d))) (br 135 (k 6 15 0x5ee7a52a7e8ea731b51ca94ec993d416d6e338ae2f92ebb8faa3d6d0d20aa3a3ab6a176716e2a4b73d94e2a529152855452f4594b37) (br 151 (k 4 13 0x4d87f4f5ad162c93254a6a8e9a29755c87) (br 141 (k 6 19 0x8ee1cd12753b4d55b3f426b6f4eee6b5bfd4169d0d0c9458f23b9323e94a4045929672549554c4b1525395f4679ec2cc5564a550496ca44b9524e8b30553a774f27e8eae3571fa54ab6a890f47) (k 7 25 0x23a474772849d5bad6aba0b37544c526c338b74f4cd5393252a8a9a89933d3cd15043353d809b3292767eaf99229e3a22dfeb9b2643ace4b858aab013249d05f9c9424e8b74d4b10bca59fc75519bc2d47)))))))))))))

set_option maxHeartbeats 0 in
private theorem p1_1 : ClosedState 117 238 (0x300080400800000000000000000000, 0x22438020800000000000000000000000) :=
  (br 167 (br 79 (br 97 (k 6 15 0xfd7a9b2549e52d354c7071859fa938b2672d9733988696a14a14044708586a0a13aae8086740505435314844769e16b5a34338aead88f1b) (k 7 15 0x45e968f80fb0b1ee96a9a5a793392d2d8caa14995452d6ec6b8da8f7320a8d424f2119aa249fa38a161dd825488d3f50b49c3f1e56b10d051fb1b458710be218463e8a9304ee238fc6d64ca882e359324a8c2588fb1b31d36072852c46b1d45fee69ea622ca0a389b2a3b2679028c2d2751d0a1c5163e92b1b5ace723)) (br 128 (br 143 (k 7 12 0xc75e4514fc4e53f1cd4b85965564a56357d9fb0e6092a63ab33536e524b5ff432af3f5ae82a3a86af9fa98860a63655259b5065a60ad66d9b25498f5111b3f1632d1be6b2308b919b67fa52508de4b98aa3) (br 147 (k 7 17 0x9716d1b4b55951c16e0a9a8de9b96e96d4d2155c098e29ea5246a825d5612a53d3047366d6e45dc44712d2d304951bc732c6d61fa86a7a9692a6b6ee36abc8c26cc11051ba9a42b38711a420a7a86a5a33a347d3049512ca145a8cc70b6d4ca9829fa86aaab8a7aa098ebca43431054353546ea685ace9e92963982c3) (br 141 (br 97 (k 5 12 0x8d42c3488d298ea2498a9716f764cb3e7724682d4cc1) (br 81 (k 6 20 0x36c46a867ea2d0d2a4b88e33d50d4151ca90f6ea4693d50d6bb2a5a3feaa509fa379d4c11233aa5454c14c5) (br 57 (k 5 14 0x4dd214a45b1bca8916288b68b2a481264959fb2e238df2367d471ed6b0994b8b6cf8df53) (k 7 18 0x32e8b3044716c6f314a90229730eafaa690a16145162952154d2f434dc42c9b4b88d505526090b2554356529295053145b2a471a9866a147d142c12049565cc59f96f0ce59495414c546902529422d8a2144a15445b9f8a1a49495cd095455f4c5219b9ad9745a0aafab2a8a929f92a98a829494a968a094b0d5b4954c44b7ea2c6f02f2d8d6a1a0a9702d9e9fa9892e4caa5b723)))) (br 133 (k 7 15 0xb69c9faa4aae5194c3bb0c7325c59ea24090a519525459aa49824d5614588b68d4b29612536a61cecac7b06a19028292a50a2d57149b09423ab049eb354d9fc8cc09425bcd4cd5a5295ad4314b814344d497b2942b5cf6461fa40a7a3bc8ca11ee7e5787319cc528cafa5a9321) (br 61 (k 0 0 0x0) (br 145 (br 97 (k 5 13 0x9498a829522aad666a34731291d469909423ea0a970fa9955c90aae3a8fa66a94c1) (br 96 (k 4 5 0x2147d10a694d442ac475) (br 74 (k 6 14 0x525534dd3f13f316cb21294cdaf8eabcb36b1aa25ba6e3892146ab30d12d4fea7353f42160aaca6e7ea96b1) (br 52 (k 6 12 0x90ad68d1f5412c53f1ccfd16557d435d549868fa84a142849726e1a3e8e2a5a52a5098a36a2af9630511a8494aa69fac5) (k 7 19 0x711cc9951c814154b1f4b12855711a33932b396e508535c8c238a34812c47d504a14599b3f25ca310955d314855150d1a398de3e9338109722cb78299aa0ca4639529f88a459025199a90bf4409b28299a508e23ea944592925245946b1aa284a9b65314cd4694a3e863c347d364a952d3f28d6b4a4cd4f68213f9ab02afaff094f54b3f56215f9ec85094a4c5416a771))))) (k 5 16 0x27ac98b637afeb8952629b61fad75326aa30eec352e6f21))))))) (br 156 (br 58 (k 7 20 0x47c4d686a496ea5a7e5acb73355736d2eab9eaa0a6ee1a8cc14fcc3938a6286bdaaea5a7e7336d5f28d638fc2d5951d094b4a596350d331b7355663e61a7e9bbfc26e5ab886da7f0d4c5093fccd294c53555585a831b0e661946b9a4298a6e629faa5a8210abaa6eaca9b0d3f5554c73a6aa6a12d4d98aa3295733f5350791befaaca6a734a9a24b58317) (br 51 (k 7 18 0x5e4d9a9aa2619629fc148b9aabe60aa6a894b9fabb336753d14d4952d3f2de42988b7939470b14950d3185bfcc74246a8459ce167a8f651ace9fa12868df1f0e60270b5552d5646f51cff4a5435cea665d43544ee5ce7f1b2363446f51aa62d90d4b5274d5730f5313fd5954d473054b61a5317) (k 7 15 0x1ed5f85a7e5b8de7fa3694a2e214b69b30c798ba4ea6b2a8d8faa8a5a9880cc5d1f42c68c240ec6d4642cfd669354a53d0f70b578ff45d8e8d21a7eaea6c894c2d0945e6a3f50b1e535aa90b629534cd0946d2950d0b2056782a5c3060ab18a610556529c994c9b52e2e0dd1728cd58f86dc163650d534ccc12bccd4d4b745c7385a7e95))) (br 163 (br 51 (k 7 20 0x1675baff6516cc33548525c8d06b4454d86a0b433b846c354942505639465856d4a4c350d33a9c8cff56c4852931471a9a22a8abf1b082b0ae6a1a629aa8294a42c4a37271a7b19eaa9ad284aa2262c3274b72da428d96d4d5511a4733f45cf268d8d651a9a7ab1f274b849d213f5475b62c7b46d5116cde545114a4f5215215045cbf4609fa82c9c7adb64717) (k 7 18 0xd7272a4b1a9aa261a828facea916d51274955151f0fcb73b98f0d4d53135429aaa08ea251cb5555a541534a92de1a7a941909279a98298c5c918e64b94648db6314b73557b31e5a2de6628e3e596363da6a9ec2454d1731e5a9ea8a9ba6a99931a1bfc51a2e93a663d98f11)) (k 7 21 0x55e66a58d65ba6e6daa6d184be8cf5274a155d469f9862ca9acc4a12954150c3994650a5c9fb0e4229890b6c952c49b334a5545895057d4c4d58dc2c9f9aa2966914c7185abe5096f3d5ed4d90aa2a29fa4f65aa1a6a9bbfc3fe62a59ea7e88b26d5725e6a3f65a8681ce62ff2c4fd2a30d29438cd54b4a9831714352c7390a2e4aa7e968a352d43938ef11))))) (br 143 (br 128 (br 77 (k 7 18 0x52450e469cc35714252149c934c56d28d435847d25d9542646bbabf4136ca48039fa96a1982af93e4bcb55d12a4192e37a460d28557565304959699b292162c637daeaeae841bf5414b6865ae42afa4e4b8aba73435255957c9f255315765225d4a1067142d2158e7f352424aa6a84926ff02b1ee7e94ae64b98e2473f1ed294c497b19261c55da5abe58c6f24d4b3649925d4b1d) (br 59 (k 7 14 0x282a4a73235752d314c791a864aa623e8f6aeae6b1cd44ba7250a6f0d48549858609546f1c47d9aa3662a94ff17396a16575853046f27c7b9aca486906498e623b7324d2e37cc50b64d7f19d475e52d4a463916a8cfd4b2f3434e646fd) (k 7 18 0x1f53e4398a379267e9524b8671bc935291a48d43a09473510a34a4ebc9832d1437ea96bca826dc75091b605b2d4dc973f646a3883235639fa72aba8f6d4dc6dd6490d7c972a66a7f8b2c2c874d4ff5049336cd9264c552822e8652bf63a59c91cfc4a52d58d79655319194385a8e49bf4db29455d434c48b5767f1d24636d3742ed6a1a5ab6a3a4b987575594c6521176324d1d529639fcd6e653))) (br 79 (br 145 (k 6 16 0x364a912ccd0cc3731c22a8e98bf4a926d3d4450b22285daf161daae638fd931cc0713cc34d663a2287a128593a4c46b3649524d470f50e8e2b38b298bf4e62351667) (k 7 15 0x689e4c7574ce9a9c4fd26ca95ad1b45ca513d6b57cf511cf2cd8e279254771b47d2949b22e2249c8d2a4fd26d6b868672961226cd18d93d4a50d4761e930712349e219fa4e8ee0ef8358c8742c4f163889fa96a1a879eb6b15916435823e8d23b886969fa852227a8ee34886794243b8ae52a743a84f388da35a2c7e304c71e50b274f683)) (br 135 (br 134 (k 6 11 0x5493652d8cd1033aca72a0d0ca30a2a0946a8847a2a929e975afe1d4157d512c4b2cf49551549a1c8d1b) (br 142 (k 6 14 0x136a2c8c8593743216a31ed4709b42d47419635cc175fc6752d4542e4685d5ccfd954b56d634dd3927ad168d89a1cfc1dd1128e161ed0b4dabea389b5491b5d15293) (k 7 18 0x8324c8b50e168895245a7eaca46afa8649a4f731eca324651b26498eea1a223da6ca0c8422d8a938f6b3a86d1173a382528c8b5153f58d4957e1634ea399ca35053191a861353f15958e7ea0c8e233d27e5053d4e5454fd5f4094a2ae9ccfc9757d314f4a391a8e0eea8ab33f6255f8892693a42f5))) (br 142 (br 161 (br 136 (k 5 12 0x31cdb625352c55d5858f8693ab9aba6dccd4b49c9b13661e7a9aae60aebab1a96adcfd47) (k 7 17 0x27f5912ed124f6151d392e2b098e6da6e9fcccafaae91ab3414dda29ea96998ce41a8e96abeb18b9b44974dd2d9a98e1c48d57ca926c5f31eba91bfc58d35a2a9694aca075356250d68af231f3952d6357eba48e7f0b246c3a66ac8732c263ac6afe1da34e66a234c125caf5156528c9d265a2a3807a6151d2a589524caca528e6419aebafd)) (br 81 (k 7 17 0x10d42d114e67aa0a4eb0d149535531021cb285256c29a90d9e93952c97265634d5177a9e55d26c24c4b25d0b1bca64da96919eafd145286e6d19b6a5a82aba4e6aa167aa7b291357ea8a4a9424b892117234d6166aa12d1) (br 61 (k 5 15 0x4995f732755f57e1a93a224da7e7e8beaea96379433307ea23595153f459376320d0b) (br 191 (k 7 18 0x56d734b54b126d14a5174fd0920c4fd4b2645f7aa8a3babeb387aa0d5fb19174fd31998f51cd33918794e5591bc71339cc8758c8d24caf11a8b68bf5111aa0ea793f55d355269f97b458e6adaa42946f24ca925cc71f90e14a41a748784a227f8e6afa6ca5a7eb2aae438d122d3613f91ae6ae9b6949aa5293c209ea9e982671fe2b2bd0614a91a229e9165767e674dce70b) (br 171 (br 145 (k 7 16 0x393653158c9331da39fa72b3b0685a22a0ab2988b193258ad2fd4cd419a9277357c43616afa6a469fb610793aace419322f942bc91a4ea62889b6f503a7e93a509b684a16d10852fac64e8ea49952378e64b98e9b) (k 7 16 0x20ca2926a39429fa6e54d8d273069fb66af93a9bccc4bb0e4bcd55952c8bb0eaed1d06378734d5314e49799a6eaf97320d3352c974dd26fd36c9ea7e9ba964690658d366894b0900b4f5619aadacdae64da4e24ebea5c441dec2bca4e7aa969ca7a4d830e8bcd56d4a4f22293a889cee659d3fb19b70b)) (k 6 13 0x9fa62b3ab69ac2cfd2354b51d3d5b4f2509b64591b731bd5f13f7ea7ad2939859163f4c759ebeb9a6b23041bf50d446ce4691631ebe258de509b733)))))) (br 163 (br 65 (k 6 19 0x26b515b49bbd52d8b8ee3d64651a869090b0d3153d49ccd4a4d52e29aa624d6c2a5a929caba9099a52d459e9214d4af214c5354ee93bfc355511ec7758e6a91a8658a4f112a23c94a9ea2309) (br 122 (k 6 14 0xa5a2298c5c874e4c54244095622629aa389fa6d8da52d634c52733a72849829319a7e98a6da2323) (k 7 17 0x18336cc735686b3a42b18a90a668a353d5144b03ed549a7a9aa5293952a2b6d7b25c6f51bfc969aab5ac2689520f63aadb892e69cadb650a6b166dfb1702a5899a5cada6294a49aca60c8d4109ab453f2a62e3ba8a9e8d1585431c5494f4a913f3f4ea4aa34b191c3400e1a3daba9f9174fc9d1ed8a3155252a7b090b1cd543b9aba4d46750e7ab0a4f11))) (br 156 (br 134 (k 5 11 0x15f505ea29a863b9434b9a2102a29a2a3afa6f0b5645deaea0a669a9a2aca6f17) (br 132 (k 6 12 0x26c4d89fa35eaa4962a294a5152d62aa32314a6758cc12bd5f28c7d574977a8419464b9fe60d95379ec2d17) (br 122 (k 5 9 0x4dd2ecd94294a0d6336d5f102b1a7e6092ea5a6323246459b6a3) (br 126 (k 7 17 0x2c71757d37565234c45b55d5962e9aab6aca86a2a66afdcc99a9649a464b91a4aa863da6aa288350d3f4dd4b48e16103173a9dc4ba963790f0b3346d544931bc8d21c812c506518f6bca8a0d68b1553f4b579524cd4c5453aa6c22eb25190b98a8ad1) (k 6 12 0x57d368da4ea8a873d2ba94a4e4da7b2d45ca52c268a2e919626aa673557d2790a7e91a6260893c8531a2a8268a2e1363bca51765541345234fe6b0b))))) (k 7 17 0x4fd2d59d3316b9fa6e52cd477485494a55d5867ea2a865ad654fe6aa493f9ea42b3957918ef0b1362a88a3895131d1a0779a8d75756d4950d214fe162a3354dd498bc34968468cf3f295511e6461d6169ec247aab23ba9214ab5a8658d4545485495649aad64dcf49acfe1a6a90b4fe47110b3d14a322d0b29a92bfa66b5885a6b874dd675de7a3550b3ba86ff))))))) (br 161 (br 135 (br 104 (k 7 19 0x141575754855b3fd5759545295555c4a28ea85a4e9d1a485a84792629951565418713d92a1c50b595464b91a2951648c7b2648720d371d0aba8f8559559a0a42a28611d48b48d652347b5155f28e3b0d) (br 158 (k 7 18 0x616e33f4454728e91936a5a8a9caf72131505305270035b5a758d455cd472de3a4fc3b9ab8128c7951505101a9a62acdccc59188edcd5f55e1648d4d57d2151cb11ee23870d554c859196eacc750b49cc5c0aae48d6386a0282a22b2a63412b2a0aa6a3b02aaa42aba235d) (k 7 18 0x2cace98a3705534b7af285a8f1d445551599ca82d1a62296d19cd311ad51579ae90aa5ce555435418ea221071d4450154e3ab6a1ac2853888de8da02a4e1d4b4c5419185bd1d4b42cbcc8d11909dd270b5a8b532760a2f28093b05116a9aca46c3452d06468daba4153f9890d514c590a222ca85ac63d96e888deadcfd411325892eaba3688abed3b66859feb2d543893a6c932b2a963a9b))) (br 133 (br 155 (k 7 20 0x29245a6a4eaba8d9879fa929a90298aba4b9cd4512b391d5690c320c592993b232aeb4a923a9424baee9cc6f2e57981869dc9c829d747928ab2cd4af54e3aa4a7e282c3b6ca5525358dd849aa36c0a4698845cd44b264a32be3ad1) (k 7 18 0x5455d22d113b99d9767d1b5244733e9ca02238db22ca38ea377700288a3a62abb5f139bba6ab5aa35348c296676be3a9198b6710139a1a5548ea4abe52672187395250155d8757c47948198d7552555f4a62261d57445354cdc31de3608aa6a92b39fe9eb2ec599a5494301345459184d54abb9162b8d24d9cca1c391a82a0ca9594535164ec8d392be3b3f)) (br 127 (br 136 (k 4 9 0x17352ce696a52adcfd1b1372718f47) (br 141 (k 6 16 0x15d30d3351ccb93ab19b63ab4e6895d61a02a39475f1ce6a96a7ab893ab1aaa399a23c8ea508ee99dcc51d5349d294e8d6519b6971396890f23) (br 142 (br 153 (k 5 13 0x96a2d8f26cb74dcc3b9a6e4b8de4d8bea598e5b9cd2751cdb16145a9666a7a5096f39) (k 7 18 0x714dd3f28d274f48d1852bc679f9b60e6a9ddd6fb99626384154cb7b095393ab60fe7e63952bf94b235cd5f25c9d2bc4cace6c92f2d4e536155a2a733f25d272367b791472853aa2a726c95e4c55f4592eaa839a74a13649722c96468accfd4b1c5b14f54725e6a2bd32d116551e6a5b99a4c952399824ea5a80a9626cc31cc832649d2e6cd1368b0eeb756e7f5d)) (k 5 17 0x40487285539fade6a9863c91abf92f6b5e4a499d4520d35)))) (br 147 (br 104 (k 5 11 0x3aa8e61a469ca8a4c955274752348b86c74c535529) (br 158 (k 5 11 0x123c0c75474b5575ae729690eaaae6abaf305535295048ea52acae243aaa90a8eaba8301) (k 7 17 0x10556c4719db639aa6a3c756b4cd315253f4841ca8ea0ad69fa5a82aab11087294b78e91a6292d82c04fd4fc7331ccd485334a555265532de3a475398d8918415f52d5b487a9aaa7e8bc8331d491618ea524690298ad29ca92c4afb21808a54147b235552755b534c794a5ba463d9066d9171d4e53386896dad1b3551d4cd23506229b))) (br 153 (k 4 7 0x9b9f92e6da231d4e547) (br 155 (k 7 19 0xb0aeeacaae9f8eaa0ae645ab6afaca61c74d54e4a4b0eae961a39869ac150d07b28c8b8e9426a98aa8a72d128eb2a6aa6a8a9ca52a898a2e6b0de53f61d534d60ab583bad6b0c152150490a62d2a0a9faca618faa0c744fe3ab7a4262a52a9ad6a4aca61a833518f4d8095951d45868a6a7eacc354721539524d5315a323) (br 145 (br 159 (k 7 19 0xbcab234a8b6513d20d6d90aaeb2c352d159c29aaa296263a96ab9364aa5b112e305161d3ab2b3a7ac0ae642b1e8dae6ab92a82ab31d1a322a0a9aab35330361314116454d6da41a9a8ead2acb02b127a40962b0ae6c718b492aea4aa70e29aac98f1d4a54930561bcc04c598eb6af268a3739) (k 7 23 0x1214857156569ba962a0a72b2adafd4a54d525514b47edcd85354a48775851d3570eb39070509a82a9ab8c446191a7ea9a4863a5887ed8521a0a5b0d25ab9acabca226aa0a62a733d16586a62a4a426a98ad1)) (k 6 21 0x61cfd4367ab1b2252b0a4a9a2969fa9aac2aea72b2c74d52a64ba829ac1442a0a4eabaa89424a8863a8d62990e3bb6c249423ad7d111213f5055948b57d1130c778ea7214b1d4a6033f)))))))) (br 155 (br 135 (br 65 (k 6 18 0x41541515a3294ff4f5571bcb5aca3d902379263ba1a28ea28d4843ea8ca52048d2c42f24d09505398baae94a7a3bb149ec9c7aaba2987bb9a8a8e9fe52a7f0b) (br 73 (k 6 15 0x23a86aaea2d8d4b0f26a9164b95239aae8d9398b8eeb3aa7051d4cd4aa0aaea72a9aae8d94b1d29a8b7331454d4b8e8792bcc194b467f91684a36a8cf5270a35b91a62a9693a7a909aa2de3af5) (k 7 17 0x22f0b2a54547440a7e7b292408a245adcb8ab2b5a631b31527012159a29ea3a7fc2d471bca948407c9cc52aa4c9ea45adce611c8ba3a4aa42a5add27204f75358c2a62ea9aceaeaa2a28035256f5651d59d21545274354746e7a6949d3d284991e48b1ed092351d42c814354568885916b18f64b962b991aa889762c5c17c75eaa3))) (br 128 (br 158 (k 7 16 0x16f215cd094154b9faaa60a6a28e3a61a92a0b2a84c2d0d5455f90a9a5ba6a8eb02aca0a6090b20d350069ab16b9ab36b57e7e4e4754d563a8a83232432d20aaaa8240a46b5ae69fa1216d5d55cc355616a8ab31b21a9aa92ac8c75ad5f91a529f96e2976b2dd215555f30d4934a8327) (br 176 (k 7 17 0x11d264a93142fa9ad7215254b4fd514e4b585f5320e423ea929c8c582a7ea8a82a6c8c5cca38ea96a4aa29ca7f0b1472963a82a46a8a72aca9257e5a90a7f1b0d251a42b59238daa2a498200eab8de5bb05519a91d96c9d09) (br 147 (k 0 0 0x0) (br 185 (k 7 22 0x29c7425e6a4d4731a42d1646120499284a924d6e94a72c99fa4a8b752a7ea9a8238cd4a952551595054c4954a5393344bacaa6bf56b29c8c7b1514e5795a5ad50531604cd5956b3f4a620ccd2156531539948f655d5f5954154e3aa595f0b2d652559335715768284a6224ca55663a3e98a4765b1b) (k 6 17 0x8dc8c933fcc358c7b5456f214c34e5214fc8b64c30e6aa8a72a4aa6a3c264622cc385a5a3d92351cdb8d94c213574b4a63da0d4b))))) (br 65 (br 147 (k 6 16 0x146a2aa2a4c8d3356e729aae70b4b5930a330d4955d51858939aa470d484cc9824e856969b622c4c9e42b3052d5198e9fc7486a16409b67b) (br 133 (k 6 15 0x99ce4c309d2bc8522c7b36eab29425454d50d0532172eb98fa5891b354344b36eae3d9fe57c74a5aa284a1aa28a6a35b4db2350d1ad3f3d4a1274d1ab91651813ed6abd25411e4db4fccd9caa323) (br 127 (k 5 11 0x4b6c7174856b11dfaaaa72bfad6359b69761d1d04b5ad5e6d92e9198aa32c73f) (br 139 (k 7 17 0x5fd055d5235254d4e4d54c529b1a9694aa299b66ad962af59c9924d731c5634e4c7a0962b5e4c33298608a69cd056b1589d25e3a105b9aaa532a291bd4d122c82a8eaf5184351db1ad682e74c14cc813dbf509045946fd4255124caf51dea6a98e428fd82a347aaa23bac2b697b48cbdbf549594774353f05f6b2a361b187eaceb0d8cd52950530eaa0faa38ecd41a6c63ba7268a8e58d475aeb6c5) (k 6 17 0x1353448d276ae9fdbc855146b22ca348547334ac916c9946a4942a3947a8a6b051fa3d68eb898e8e95764d715d54d9aa92a8a7b0d2da6292e6098e519512348b524a34fcf55366b09))))) (br 142 (br 122 (k 7 16 0x95609424cac24eb2eaf987574f4a31824e916b0932b711b0505328c6f25d337e802bf66aa996f4fd0d54d6f1709d1e5611447d2349912c972beae4d56157caf3d86dd2d3948d463048b5bc2c5b86f54d469ca0a6393a4cac22592e5052655cb12753d57d614164622e6727) (br 104 (k 6 13 0x4d47b1d43db04af22c48cea4c8931b14646aca55d1b28cc19a9170d1e94a368d2a29aa57982519424ec2451a466aaa64c851a3473254c19a88b2bcc352c2cff) (br 158 (k 7 14 0x13f5044b4d49aa46acc6d45535334e557ac9869c8f649a66bcaaaabaef270854fe4ea388b8daa70513f4e6665792e5184528c975151b9186b1cd4b28c793048b5b9a354d23584c312e6b0b1872dd5b5cd4ba9a4e6d95e61e6a22e7eff17b9a98e86aa709) (br 176 (k 6 11 0x354851ed1b5545b2295e3d88e4bc2c20926829feb7217274d411d0a254972957334962b1bf4136e2608d2a098499605552a439298820a68d1ec7d46d6221495355094147946d3a59) (br 147 (k 0 0 0x0) (br 185 (k 7 15 0xfd3349d22d0952d3303b0b55c91cd4a92946d1a479284952749991879498529e4e6b70668593a549ecaba72aeaca9fc6c935babea9942458968d94a58a8e5053f5354555d5f1b651aca999272351dfa0965153525d5791dbc7354d474ce1216ca351d2956d3325dfe30eb71ed5f30d530e69993aaeaa6b6abe61a73570f29712e1653) (k 7 18 0x10d07368c4f51d874256e94a6b5352cc355c4e4f242a128292e4e95e45afe3d9b6d19870b0cd55cfdb1c6d69549aa5292a4c98e7e9fe4ea62829b24b916566b29a9b67eb47b554d4d26486b649d48539117054c56ea390b5bd3151e3723))))))) (br 58 (k 7 20 0x1a31b4b4514cdb2a9a5898f3d63cd18698a7aa63235cd39272a3a6aa59860a64ace6e690ab64353925535305a2adb2699ae6ceafeaca9aa9d454b31491c853f7aa63173542369aa28a986ab68d8b71eca39aa5a9ec243457324e2e51b0e93a7aff2125ae7a8b885205573ba823f5a20e5eaa5858bd53152c854fc9534468c5c7730c16d864a8f66d8d651c6eab0b) (k 7 15 0x255fa969aa66986a6aab17097829aaa6aab0b20b1b4250d18a2a29f96f234a55d82a3696971544cd5653f4b56354d4d51e1a84cf448dfa6a9fe8595e8490586a5a435553552d336365b9827722e858f246a3686aa2d1)))))) (br 173 (br 135 (br 134 (k 5 10 0xf555d472751b5953f4f54151d5f20e7a689574d94a54e4e26d975bc7517) (br 158 (k 7 26 0x79a9ac649942b6e1c4b13d391bd5951c8357d6755d4b15351ce648506acac6afcfd512171bb996ea0a9ad192e37b66b3b26a595eababe2fa8e25b06b18a993684c6cb752d2655d077b117272a609d57574f526d5f545271f52651d0645a169f2bf11) (k 7 21 0x4bc15633353668aa6a3ca52149d1753411b5746d518babe45a8a5ec339fa1659c8b27e62a8a93a92b2a177324c9fd8c9f46d36c189d42c9949c8b27d630e685c7481515a3310c55948d4fd1d506aebd96e4fab3172bb4b24c37a12a5a724facf4757e6254d8951d4b64ca34e642a2a2228f175252124d535c49f5ed394764ef5))) (br 141 (br 79 (k 5 17 0x4da0a4aaca50aba9ca426aa5a459279ea1268a1a98a4c94a5a98a7a9f93273) (k 7 17 0xa309b86ae696a4298c5d3f57cd54f4c5525355dd27a99fa1ce66b192658986ff21a9ea7f1108b4cdfeab8979aa66755848b61d5f44521869429690b3fd119e8af8ce4ea165316d111f44b4cc8b1cd739fc741cd77a9885b45294b5055ae4eb1ae62c26285e3eb0d4122d734f67f3913a26b211c5414b50542529a9ac63f50d58d1d334758b93d30cfd6ed499fabf47)) (br 139 (br 79 (k 6 14 0x212889529696c4724e934342b1cc9faa2c9c9d294853138a12435214153585a5a22d1a22cc74350524d111cd36832c74b) (br 142 (k 6 15 0x12755cabb13355642646f564937eada50a4f334a44d67e99a5a2e705355353d50b485631bd6e5193fabcc50928254d5d7f2dd6154e6685b2eacaf693a8e49d3526e7f0d) (br 163 (k 6 19 0x1694d4ff5852149c398e2d10689ff354b4a33aa0a5b99b311ccfd554cd4fd6b304db2de6a37aba4989790a5224e4ef507a987af9aaa6b186b96a7f0d0fd485114352725cd54b4a33aa0cab96f4b) (k 7 21 0x1354b59b5a5615756d5f57559d91544b0a6b0b28c4756549177a8a5abda7eac94685a6b0d52c32a73335369686f688362a29396eff1873533451c15574b66249d332853f4c652d7a2261adac089da59169f935999fa90a4e518c158a624c942837a854a7ea994a93b0ab6ad2a896f335651128d975ec1d75e57a22a8ab2b1b2ebba7ec1987350b1595534dcb61b55)))) (br 133 (k 7 23 0x36c445671fb0e9aaae3398abd83929549265554c475484a9204af5ecc561ac2a0afa90b46cb9a2c4ae2bc8ff2958a486c29a84f4de9c5318ab0a2284d5d7bb196e1cea73f25ca30db51af64e916b98f55cea65ba7e0799a93a8896ea355cc34fe3a0f233982459a25ba8cb5ae67fa9a8330d3f9c89904b444c3b58568326c7354d3f27) (k 7 21 0xd5535756f5ce629a8d19f88ebdc749faff0964d6b44457ccea9d1c163395456161d3d20c9ed1c9ae1cd125c9d51d4699aae9fc74c34b61a4f9aa948a354c20d1ac4aeea9b468e9474fd6bc389e936aace553275895ac8361d519993e28d5561c360a435470f54b52654a7d3330e227fa6327))))) (br 139 (br 152 (k 7 16 0x272aad5d1d54ca8a0a7a98a5ba6b472a30b217335ba4e4da1285a6668aa6a093e216b291ac1aab0f4cd4727dea49d474249727cd196a3a43d095f50b54c6da465ba8ef54cd590424e9024690a4dc145bc755dd99a454a1e919ea6889a3e9239aa1626a851347d48cf53c9025452742d06c163d4726559625532746ac3cf5d6ac685a3a25a409a24ea6cea9a93e95) (br 134 (k 7 18 0x4b52742c99986b5876499461ea4ea34733f56b42ca9298f5d184094cb1a8d36971639a8d296a16183415ad114752d1b28491a45ac27ecd4971a401f5f0b5245aeaa8eac688a6e665d551534c366d93445495652d93a0c7eac3352c49b28d2d215755249f254f5b1952183415d5594b54da396e93c8c546aec9afe51adaa39529ca4f0f) (k 7 19 0x24e664facabb9634151d4b5454d1634ba9649cd51126a4baba58a5aac926a99fe82a225b9cc1b266a0d96aa16e969cca9595354856328323a38b1cd54754d215fd9b2172748d114f8354b151cb79aa5ab0abb0949c99a9696aaea6a4eb1a6a4abf40749726d8a7e96f059c9053061f49))) (br 135 (br 147 (k 5 13 0x182a6a8aaccc5553fca4c45534151d1068eaf6a4a470d4043c89352d0b51a3aaba0b3d) (br 142 (k 6 19 0x4c541444a5182459628893f3d5653957c9333890cc546bdaae5061a52c8d4516d5fc6791a8aaaa8248e16a5abac4a62b9abf3f1733448351546aeaf63b9eb47) (k 7 18 0x4e5469fb06a9a8ebdcf49ec04f5434594d9344cda4aa280ae688a8e0365358ca34d88554897a8c35474449fc050b366823d4cd2c6726a8c5405054455f13f52cc127d0534616af92610ea2672a49b2be6892e499163cae6a898aa5a8e7b23126b1a8ec49ea59547216909ab4d5b4a954414da2a8cf4abc164731))) (br 147 (br 128 (k 6 14 0x2a7411833554491cfc96d252118ea490eab902968a345a7e5b8563a90a45a636b4fd55475592dd833d0f495) (k 7 22 0x145296afb164da46b99eaa98e64ac2cd54151101e9cd3d11d7b5355f1a2c33fd3f54cdb28cb7858119ab36afafaa6a929fc2d77067533649f30d5924c26d069f92b052de1a13ef5535495053f5bcc388d54bca7a99906ac9862e33d3d4872949f5e6467ea9a51adaa49a27fa8290ce4998f555d835eca3565236254d4e53f86986a590b22cb74ccd95cc9f26b5756539414ff4fe7b1d)) (br 127 (k 7 20 0x1652dc9b8ecf54914660a9284aa3310954d55fa5ab296a7263aa252ceab090a9aaf263ae71d4e505565514b67a19d3931e92b5a969098eb1cf49530463cb4855bc6747477425394d4584c39a8e26299aa580c8c52d634d52d3f63aaf90b405513f50542646888029c392abcc05168e937235b808b9ec150b5ce032330cfd4c54534511b5cfd47) (br 145 (br 163 (k 7 16 0x4349892a9099a80a3421ae641a0afd4f51113d4051aa4a824058a60a227ee4ca9066c75fa82a1280a7a88a925498b7f1fab9a5a60aa28892a68a126a98aa30d2b7a729fa928ea025489921ce66092a82aa52d204993548d2e4d9484cd4449540526424fd1e546b7) (br 128 (k 6 11 0xa0a5a84acac0ab2868a4a5b6b2de0a4ad8421eae6c902b9a930d1cd7352499284815ba0abf9dc1156e6388e50907515cd5f2dd4d27c754d55962ed73d) (k 7 18 0x3e9f365512dd3908b58e168288e986a4a0a40c2d7b4b511316fe235352856eb58c19ccf4fd2167a9069a9fa8292a0c31d2552d21c9ab64671cc9f41481ab885618f24590282acb0b5644fbf42daa4951cd57bf8592553557d5719cd94156eb5aa30d))) (k 6 19 0xa69aa626dac31d107213064758daf11130f4eb5b764d8e74b64cb75858b69d7758d455249b315712053141ad73323b5f25d7354ca3)))))))))))

set_option maxHeartbeats 0 in
private theorem p1_2 : ClosedState 117 238 (0x300080400000000000000000000000, 0x22438020800800000000000000000000) :=
  (br 77 (br 167 (br 128 (br 147 (br 161 (k 5 14 0x96d4d312a7295c56b52d7947d214f5410b74845f31d794a56da9a7aa0c8c90cbc7f) (br 81 (k 6 15 0x15346d3d5ac475e531325414a463cc95bd79a99629e8fea0c8d4b2931f19b45aaaa58fa4b9330b09591a3f2123696a6264b02cda972b) (k 7 21 0x456b458f64cc2d7b4fd1b2162730d26409672a0c153120aaa98a4b99aacca6362659bb5a426384cc2ca13052d5b9214d65f5323485364a518c611953e3498223a7e37a5a1a682306a608517516309824c92a82a7c3045ea0b2a529bc429022e8fa82a5e362a335255294b46930497ab98e06f354f5294b50512a94a7a829bc9918d5731c459334117d6e15785ab3355e5534865f23))) (br 91 (br 151 (k 5 19 0x29a96b06b4ad6b1a6acd92a628ee8b2ee42ab84594a4ccd4c5234c184a7a82c8d39) (k 7 22 0x992543d5b50d1c53d425167ea625197765535495c49fc35854f55730551424c534a0a415511c4c51dc9a8433287ab5a523092a98adb6531432cd642a894382a2c4a8ee12aae990ea62c251a0ea9ac35634f465314c91c6832327e9caaa988070fd295434a5796070eb892aa486507f90c61414ee1fd95815267e60ae6a8c8d16508c092b235cd5d2eca32bd434c8774fcbb544c184c2c7b)) (br 99 (k 6 15 0x13515e52a099a6293e4d65e7fc7cfd4f50943505286172238fa6294cbb34aae3f819aa5293f4bba0ad7352157d3354d1767d254c53f5054f65e1f55747d75534fd5050d48499425734fc8d55) (br 171 (k 7 19 0x216732534b58c5b0b71b14c6f3372b4bc8fa7e39ac695a362da5ea6ae298a5e8da0a7e942a91852d0fabb25469234c1918de771765c82e8a642a9a46c8c528a62aa52969cc6da8cfa4acdb0bc5b66c2daf32360d4d37831a5ac38e629c8d2b56d2f21a8fa56a546d3d6061297) (br 75 (br 187 (k 5 16 0x63a1aa2a0ab71f5553d5cd534144a5923ba42b29fa9eae6a0c6d4d434a4c2cdb2a32f) (br 195 (br 141 (k 6 13 0x324a35954131ebe99252ca531252b28df2d56505a994186898d95715b6429ec8c0394a54942c9ae69e962ff25290aba988beaca8b324a39ea130b064d4d2347d16aca62a0a7a85a132f) (k 7 20 0x6cb1f212a63199239a8228a2c852347f2044650776b98fd1fa164b597293514a4fd48546142bfaf2b6c8569546872326a90aa2ff246a4aeaddab6b9a1a39aba909fe485515647d576863baf6988633fd0b51a131f25a9aad2b1a86859356da52a9aaaa6891d34b1cd5559095147e132f)) (br 81 (k 4 7 0x414de9ec6d092c7232f68d8fa3dc7d0b) (br 61 (k 3 4 0x86cac7336c63) (br 41 (k 6 16 0x1bb3fd2f4248d9fe9aa1297d4c7f1cc949fa693148d2c45d458459b495214251f44e39836204c94345954495318de5bcff2310d47d436edab3f5a745a1297c2d9b) (k 7 14 0x2a24a8ca2c98c4715c7304a91694a175358cc61d49529461242b4aa231d0ca9aca46962968cb3d4c6471b1fd090ead5aa2648c22bcd52136d2915c813255924a72324bb5a4a54a50b535393e95e25b2384cbc52a569aa52424c6a18fa85)))))) (k 5 18 0x9495e9a99296a3e7f9523336d975247b4bd9b52d214ac6f)))))) (br 79 (k 7 16 0x2535f8dad69787ecd98f27424775dd57054a2e3e9c4b922d7f1dd1f11a4286e199163ec6c950651990a949828f9927b31ee6730979f48ba4a0a5c9fa4a9324a46155d0546d113f59210c735bd314ad4d2356321982848b75721b1b3b8a90fe7ea1a82aae3497f60a4e3f25412a631b8b9169ea7e95a53055ad2147d113f5175b50d5cd8f23) (br 93 (k 7 18 0x51a5c958a30de634b88e9f83e8de631ccee4c91f4ad412658e4cd6e17c7f255714bcc7264b191c44fd54c9fa5e2a691a226a92a9ea04335b88e4a9853d2bc6d2745b2a4a5194a111c2be925088e7d3b9233f861254af2927d1fc7728d2f0b12a0ecab92e4a8de7768c992de46254778f8ae63a56044b7adc3448e8a918b6968c29a94a9714d114fc574ac8fa46c7436922f826a96d264686a056f09) (br 100 (br 136 (k 7 16 0x2672b2dcaf28d6b45c5466acdc7c31c6c4ca663a8fa5b9ed232521c8ea96932aaa6a8b8fa3095f2f0fa9aa92a2d049a92ea5cd581544b95fd5da1a92baaaad0af30b25aaaa66aea0a4a955978f63094a85a74aaa0a979463dada1a812516b917c7b428a2388fb3d) (br 130 (k 7 17 0x3da5c811dcb749cc72c6a9a862f8ee52a92518a48ee9d4fc02248723093a5c8c6b750ca32964695810b2d5ca5220a7a1d902971c47f8da2c8d895a46288d29521471528f6639f40fa35d4d6b18c8128d2e939bc9aa623e931a98dea5a56b193151a4717) (br 127 (k 6 25 0x46c42c9550d166d9a2694ad45428a537895294ea39902518fa971fc7159c5f12e4aa3e3f982a9a427713d4592a4cadcc753434a3eaaa629ca56a9a4717) (br 149 (k 0 0 0x0) (br 139 (k 5 17 0x12d42e14754b4b94bd395755129b1496dd451cd692b1a96abbf5554c523) (br 99 (k 0 0 0x0) (br 133 (k 7 19 0x3998a5240a2c7b1847d07549ca52547145aea9f8facd5443aa4ea8aba9f9a24caaa2c6918b651a2c51b4499908fa99aae117434c473264634baaaaea7e2393293aa2328eea51ec7f2bca394cd428a90a6b49262428014d2854b8a2b9266712bc999fc16d72948e2289dc5f4583ba74712bda2ab8fb3d0b693a3e91a36ab9274c88e6895e518a64cc8b5156b4bd1f50ca34b8b6a056efd) (k 4 14 0x22d275d6a6b58e232a7eab8c6b1d254348d55)))))))) (br 149 (br 58 (k 7 16 0x12a971fd6731d1748d714d53f56d7f5345448548d415565a282a4962a31ecb950d339a951979ab11514a0a4699a22979a252ac5455c47f2352f48cd15bd331ecc754e6a4ec242c62234a8a91a2e6386148c6f46d1716d7229a9ca82a34fd3358d4531eb70d) (k 7 15 0x12d31d4d4a53f0b150d634aaaaa68a350d714cd293366a0bd5531d496aa5e91c4577275274baae998ee2f98e28e2e9fa46b3c14afa463da82a6aeb114fcb8c8d1b45d7251a0a4d5415dd572754d4cd634feb663c34bda5ab3ababa9239aa1a18ea309)) (br 145 (k 0 0 0x0) (br 156 (k 7 17 0x127304afaf96ea5c2d934fd2d1bca695f85ac69fa0a96c3485c244364e3ba127fa7f1b146948df170738b9fe8daaa3fd0a99a525b266a18cba86bf96e51a7e8b14cd11f616969714fd598485350ca358d1668c2c6f565414fcc74252d8693d4c4b94fcff555594b5414bd098d8b90bc29a55595345b2922553f39a1296d4d2f58c19afe46d2e86a12508a654cde2fa8e2e75) (k 6 12 0x25d5749d4159cee51afe5b8a64baaf0b31c31d1637a4f110b6b19464b8de97c5c50ca31be4e44636a086b8b9a30d)))))))) (br 143 (br 139 (br 145 (k 6 17 0x14952cc7102b1235fa84982a499a6aa6a38ce5113d49aa1b2b5049ab2423a72b6a82888d62fa629f) (br 153 (k 6 16 0x972c39f13c9fe2d11459436b24cc71ed7f4bc565415e53f58eae3da626392e97c745452e56516a4ad2639fe97a828498290a973911d5298f2b2429a9829ca96b68d246a628e93a96a82c9) (br 177 (k 7 17 0x4fa5a6a238a654bf49d4c5492bd114355703a6250aeeaea924fb36b6856a51553f274b927c5e4c19ca938b0522bb1d31266ae9583bcfd51524c7bf8f61d5394465e274c74acaf4449959d1da5a0c2f8c94e549106b392a7a9934b444aea3) (k 7 17 0xb6a427ad2d6b325675fcbfa72a0afacdb0e86a2cc1524b58acaf2847b4467e1431d4856b4e47d305112be96832724e696a30374e4ff31e96bface41cac8e88b2652b2721052e4ea56a5df50656c4713c83498176a286a7e9ca57572994b2a52b25cf61933944531504a5222958f6326737d65d4773)))) (br 147 (k 7 21 0x88afa42ea28331c5f1627fa234364d1b28d5f43e02b3926519b695a427a91d88aa287a168693eaf8214cd1f8f68321aa32b264d0d5f24d0f356d68da654923a27e4e9828ea0d7385a3649a565ad5787a92a1851c74c54d6034132e42cc192e4ea628da1eb9d6d3d519fe2545f4990fa492943e86a0b44d3a1aaf8f6b58e69c9fa2b6b3a6a3f57c7b8ea8333) (br 99 (br 132 (k 6 15 0x4353d4bd5f4e65ab6a92ae9fe57d6d9e93f4f56d574998ed951109f91a7a8888348e3a3d811aecb997d143a93e3290e499063e8d246932a8b54919fe808d2c50509b6b3dad3397ae6cba569f976f5) (br 153 (k 6 13 0x919b71d2f29ea9218aeca94ad0da88f64297220cb95cd2b4597348e7f114e43553d5d952308ae8e91a4590a5c982ff) (k 7 16 0x13527d294f4cd285453d52f11d809ea27e2220dfe15ca69887e90bfd0d4d4f51d441a472f44491a7ed68b04e4fca52b4bc7d6555d13e918e619a42b2cd4bcc74a1809aa286a5c748d2a2d52e485485357f92f66d4b475235e6224751136d5f0aa49a425ddae1a9948e7e4b8f6afab697a6295a86265311ed2f96a96669352a53f8e82ee7eaba3aa2c8cdb868a29ea614f5512a62341))) (br 75 (br 128 (k 5 13 0x5255f474cb92b4346d310fcc531a52a4a2c91ae6abababba5694a3b41282b2a1aaea3a85c24fd) (br 92 (k 6 11 0x184951a437a82a18f699cac733f422c61318d2257092e8563da0d23359063b93a0d6a0a56853091a2e8f6504dec914191a1698a7b0f) (br 65 (k 7 25 0xa351622a4a62948d2a0a3a9c91d878ae3994a43e5691a1a7d2149d4852d3fc528b394c7b0ad411ce22a4a469691d4d58755dfe3ba5f333f4bb8b5a7b2f85a5686a1e7f8d2057bb8e71165d0f3f4b5ab6ff42c31ad698a829c8d29ea5a8e9fa39a672f48ca61f4a13149d2c4006631889e398fa9494a434d2289fa919747e0d2a5364612750a8b1ea96a3a86ada628c8cad0dc488b428f709) (br 74 (k 6 16 0x43cc911b649fa1450f59c4f214c914ed68b0f619351515215248b48c851ce228da5a2edfa4adff333d523524a6469aa42a66158f651a369aa5e7ea5ad1) (k 7 14 0x6343cbedcd1d4bd094cc84d9d2b23696a127ea3aa31925da42518b228d232ee22a0ace5049d8592d4bd414cc8b3152b296124e50b4a56728dfa28d232756b50d113351b87885a36754365a84a4229946a19fa8595ebb111bbcac62a669194652b244f6ae3d916bbc3c7749))))) (br 67 (br 65 (k 7 17 0x141304d53d6662b3f4ff42c88a032f1827a94aa8a1a6ac24d912a858ca991ec5343511315413d531354ff99a168785d5450d8487f8acde94a741f5b6bd9fa84a1eb3a62576c62390f95a8c298ff99942b18314c98759d47211829f) (br 128 (k 7 16 0x3f58f5d569435631bd7328c48d163b856aca36ae8bb4314c9336c2149fb588b4755d0ad51a1a168dcfc575415d88e9bd2f5499a5fd2b4e56b518a52a50a7e93f571876d9fa8ea169fa429793f7713f0f) (br 74 (k 5 10 0x24c53328fa37a223190a6123a7e97668a746486e324754354a5891a174de8b) (br 164 (k 6 15 0x1113fcfd345094bd0b246bb9ff2b59c8b285392149ea2297a829aa5a3d9fac912f366468d9fa9f0de28d239e94a669268da1ab5a870f) (br 56 (k 7 17 0xa342cd54445d4bc7fa4cfd4ccb39fa85a5f233463a9a9767aa3664a56515295ad592ed1d88852cccbb42cd15ae1a2ee7e7e8992ecc93fd114bd2b25f67918ff2bb1d4cc5346c932a511354de2631d2955148c934a61f9110f508da9f91a9a9fa3e9521be8a5290a10aa34fd926a8518c71d3552159d0b5ddb422cbb318f654ae69f) (k 5 12 0x1bd435acfd324bb59c35d5c934cc7b27c4ad2351891e1cffa1885998f649a5f7f)))))) (br 171 (br 59 (k 7 20 0x1232e4736c9fe7e8e2854ccd11a50920264a1e308be41b04a11bc28493305332947158e46a59fa37aa48e91d91a227f8760f4e64198337a744f9aa7a9fa34ada8ea0285906b1aec9691199a1e809aa9aaba579b694a82435a28494506ca14046f20d3524ca94cdfe5d8ac88a02c998a5d896c05673d49d42d2b4444ec26463f666b1911425333f49941cbc68ac68493a85a1e37a667fa5f1b) (k 7 16 0xcda1a8e9fa85ac631a0c31a66b8a734b34485c3d2d4c535474a54a4c1b4495518b914a3ea0cd11aee628283a191d99a5edb0de87a12cdad66494999a16b18c60a69d2e4991f4188a637a86999cc4f41cfc878634cd73afb368495f8e88397cac106969cd9a31ac668982849521595e9f)) (k 7 20 0x8dd0c932e4db09accd2b50ce21d88e5c91d809b67fa1657dcc1ec9d24caf2ec63889166da5e50c734e49d2ecaf184635cc7b85a027fa0c23b3f544a93f53999976809fe6d8c68d9266f27f0f083849ab3f27ca591a8a6d926a896360cd527e225d9234755d58d51859fa7f90957551445cf9795ec9ae767))))))) (br 161 (br 104 (br 134 (k 6 15 0x4852365c6f5cc41cad5f4b51b56d45475213653d25c9d91a728da56cbab70f36c0bcd972d978ea5b27) (br 135 (k 6 13 0x4bd2349d753d5655d55b49d06ababf3d5b47fd149ea172155420cff438de4b9dc7b68d0b5055f3fa46b68d959531255328d8d9a5d3f57c991fd5361eb656e4f1d) (k 7 16 0x46d654cd413253a9a93257c755158d4926a6aada304a107149c6341992469429d24eafa2caf0872748349f2e9aa5e3aa4bfcbb0a54d64261e3a9ca46b99fe05caf2aa8ea72b294b94a46a4cfd630bb91aaab1a5257a972f3ba36474fd2bd2305d911ad5565cee8dab62b95ea4abf3f58eaf0b))) (br 153 (k 7 18 0x8db1eb6aaac38e2a6e0d3536cb1a1a8e9dd51bbaae29acea497795a0c64a566f57c23b5f88b1cb7039c75395248ea630b46cee22d1146d7f474534b90e184be4753f5b895a6a54c75735453f5ad3963bfc61d7f5c473554ee9eaba82abe2c27aa7a94974732ed2eb2a965bcbc88a3a9c91d535498698b27) (br 160 (br 147 (k 6 14 0xb798f1d4bd392a6a4c3d2d365514f52b2a6959169ca5e3ec1418a5aa8a56a4a37110bc5fc3aa23eafa9ca4687a563fa929ea5f01) (k 7 16 0x12331c9952d7788acb5148494bf5054052d27a63d5191a3680a9297a0a9886323a98aa295ead8f594cd4153d97a5686a72316468ea5c415765c916529233e9dc295165c976a8ac657ab699b3901246b5aa68094982a1ac795b58e3b875b8aeab252c7460c8d4958d31446af0f)) (br 174 (br 141 (k 5 12 0x82a7a972652b54d3f4b535444ff95a5a989aa8e91a398ee4ea164bacb57) (br 144 (k 5 11 0x45c2c3be3cd9524f5445170f18afd4f50131d2d) (k 7 21 0x55c7b1bd014153918e648b998f3f52d5b8ea023792eab96e9cbfc5553f52e2298a932f3f5871515165eafd9d552de222decaa9b0e2e2accbd6554cff9ea9a37a7280aae4c8635acb71ec9921cff63d579887d5bc22eca3eadeadcbd5754d398ec3c2ce98af33f2cb5757d0f0933925e3a12e4396e4cd15514f5812941cd7d526ceb49aaaa96ec8976a5c45353f65f0b))) (br 141 (k 0 0 0x0) (br 181 (k 7 23 0xb79fb2e57c2cff43464a026ac9d6324288962aaa4e80aa28695f0f2926aab2b2a8a969fabec8efeb98a62b90663a22bbac61234852d5fd92b1a5c7f17c8731e5e48c977fa1a0bf1143490a7a9fa1ab9c064e25d8d0f5514a2cbd875bd6da491b3169d5340480ce555534a69ea6ca032144448501a9a225bc9c2de46cbac646a9aafadeadb12b2a7e90c361e8b) (k 7 18 0xa524e61d712547f2147d1b4519f98f23554918fa379425b98e95c9e0228b2357c80cb4af4a5ff1d05f939fe5892d97abe5d91d4b55191c441dcb712a179065d90a548ff23445615567e4465eb388348d5f5b642a8c2c36a6c90b2358d278e95351642a8a030f))))))) (br 149 (br 147 (k 7 18 0xa320b4957c7d22e228e951808a9c05512e4c14f6374165d6756d57434ff15b54d795357b26b0d50539525464d54d4b55b68eae146a9d6d494e4b955c2f16c9f25e371703745d73ad88e7fa92a5a1ea0b445554d4f61a98a722725f25cf6a49fe45ccd3f) (br 139 (br 153 (k 6 11 0x47449cd539295532a3293144a8be949ec7f3225494a6a9a284a829ca3b7f2ae68a529aaaa2b85eab8cee6a997f4750d14d2f1b) (br 145 (k 5 10 0x5bd0d4d47f2c553504a9d2494a1a96d5c96dfd05) (br 81 (k 7 15 0xb9d9c972525566a6492ea6a8252c45535fc9aaa6bca3a96c250f2aa4b86ea48d28323437256a22fa9a3d8979487b46cc95055bb7a1e426a64725287a0b392a684a3654672aba9a2151d294751c5831ee6b0d) (br 169 (k 5 12 0x1094bd4b5252d314a9415755055b86a5e989fe64a5a4be0a5347529) (k 7 20 0x4adbc08ec1c6cfe3585f5b31ca494caf59c16d3e52a3abba5229d5c82a122985e579ec54cd5554e50531caf17cd14752997a5aa6aceab9ff4b10597aeea099aa6a1a9ca530f15e6f0feb18de499b76f4a4c94454b5253531c2b086db68c3b85629a4c6f2bc5f316ae13eaa9a245a524cbd50547535535399780ee97266a36331d292bcf65545bd1d3453531cafa5a72b1cbd674b484a3a9ca0b7f4370683))))) (br 99 (k 6 11 0x4a483315214745b52d5f23a8490282a532322c18493266229194180893265234753556d01316132f12699916a9a72908211fa46afa7eff) (br 171 (k 7 19 0x445293551d40491cb454c8387a8a8e9464e98296a729fd7486a0a80ab6888dd395159736d314d4834754b4442a4975c72ec093a82c8cc0a4c2034b3b8ae4b85eb3a955b9792f48caf9fc24515512665256d354757f2fe6293a968bf2328e1220d5b4d61a49b4486abf33) (br 179 (k 7 23 0x7d56c87254993454516f90a729193f5052388a7aa993d54d2382945262b957d534f61255509d3a1ec8a628ea9a90b069cd8d6f0ecdb06d53adcbc4abfc91891c3d1d24ca0c15512465292a429aa908c24ca3b11978a0b1284a7298a8aaea1e2daa243ab68b9f9ff7f43443d7f7fa228692eada8d33) (br 47 (k 0 0 0x0) (br 187 (k 7 18 0x1ec9346e826891c9e8b24992a2e9077f2ff3f4d4505268ea7e4c8a0c3d012ec9941a0a689172f283052bcdb9c8de88b222e916bf906bd8c528c7f5ec8322dfe9a84d6c6b7a0e5e86a5c3792696982b992e2c649dec49a36bf92e7d27e6f54d73a089f4b4af4ca6a7f97f459dc3fd4520d352ea7286a9733) (k 6 17 0x325014b53d8da3a91a9a5c8ee45aff532fe35a9a909922b92aa30955197245a470f20c7b236ce9b2a49a290906878a8a925c9ea4eb03094854d445055ee472f)))))))) (br 139 (br 134 (k 7 14 0x3f9aa6649ae663a7f5712a3783349885519423f8474b81ab9ab3355049360c5966aa6a8249ccc474fd07550b0add1b9988d95e5b91755425615d66acba7f1d0478d94245a4e9fb2e2faa6a6a3ab1a7d0f) (br 164 (br 79 (k 5 9 0x1095fd734453552c9aa0a96a4e1282a5a90a5293a2287ac683) (k 7 24 0x5bd7f24caf14d5731dfe93b12baaa29f8de7a99a978f57e962aca822d7339aac63f52651a964fd2f88a5a18aa896294a6a6392650ccd4b5d56328d272caaca665894288ac6b998e29cfd572ae9794638abcaccb4c141d544cd913d4d25352d52e5e447068587d2156930551416a6172fd3d51121495223050eaa0cb53517c7d399294b5351fc934bc8349d3f58c7d23b2455e62a9a365be5e54e4e49e530f)) (br 152 (k 7 17 0x27e8dd4d3325c6f58ca324ea29a9467aa8285a9a49957979321aa9aa0a9fcbd5728ec6834b441946a993b3324ca314c735447d82a82ab9fe96a9ac929a9facec193f829523aa6a8da5e5195358c8325e171d0ae519325c90a9aa7ecbc2419a120e4c92c6b98be5b1d506ac90949a369f20a8e883a6a164fab2b2a361268ea0aa0acac5b36bda7f2f55cb746ec65454149d0b46d470f) (k 6 16 0x58e22509327ea42aca3aa6aa72f283295cd271624c9165798249cd43165e9aaae908a73f26aacaca2e91d7e94290a5333)))) (br 147 (k 7 20 0x4352f3fd1152d514b5014fc2aadc5b585351bcc725d9745a7e96a3622d2fc1a220c51b2ce8b3253d4e55f43c975190fb990f355276b0734749f8da1e2fa5e55d2f6bc9741841b46a9c2c974b51b35486c752923a4ba1b0f5187ec753527cc913d674a4ff49957b9b444f63a888b125d0520d4d5849d13b1d4461a98ccc47) (k 7 25 0x32ea4a23775e4d158d095152d4c4db4d5a720d6709ea82bca1252a3a68af65da5b675fd3946d01b195146cfd406a72f2a6ff61c27b1b42511474bb20d63bfa5e31a1ab3ccc4fe1e9aaf2a4a736765c3761ec67f883b98dea5a1a4fc9705e36bf8be68c5f425114f4db59d39435465245f46d3f4be6696d5c93098a653904f6a77f39ac73f8792624d7f11d9742e5e3048b4fe6696adc4fe6684ae6c7))))))) (br 65 (br 149 (br 98 (br 145 (k 7 23 0x2954529a6e97079204c92753d53521344854bcbc950814b8de4aa2ed51a48d00e5054d3d5574b5638b937405353fd0543853404d52152ea308e4b90e4aac5353d4d1565473fd0540529534b116461205434ba42968e24690ac34fcc7) (br 156 (k 6 19 0x5740b4591a3d86651c14d14c53b4b442c7d4d3d5014fd2949d210969d8af45c87c1aae4689babd2645c6f51a870f) (k 7 20 0x28d6f2bd4747c8748445e5e3492a45a4e4b90a58c3c4dd7921d46b1a5e619264298f0906d1548115cff29a3ea0a5268a4c632346f0dea521d3b1ec25c7f19cf2468de30c253a588414a54d54984c5d2753529404c1a9b0f4854663897c3d213450928d5e425212bc8d6191d33057c162e22f0550cf553497d153d22e9b916d12961e293052142fb2f52987454f5355646984a424260220284a5d625d))) (br 147 (br 104 (k 5 15 0x5c63a23a6a4b93e45b6d172152d27d595cc812a296cd4a551d4661a870d23aff) (k 7 21 0x639464bc349f0730f404ff0475187aa22a35249f50a725c84f94642a54b9154973db02528f24ea55315557315d49175392e4b131c9f25eaf1721a588e24693217888a0a8ba5c6f0678ea2eabb0460aae80a2e82b1c8b5093ec30c359c9d88a6290a8aaaa0a9e9820c31d45c52cd42fac347534a8cde1a56cff4851f9cccd41)) (br 161 (br 104 (k 5 16 0x11d472753f2bdfea0a467aa5aa5b471d55c86aab0f4bd49) (br 160 (k 3 6 0x11136d014151f4bd0f) (br 153 (k 6 15 0xff1d14a4a93a5353559c4bcf5914b4bb1127e96a8e4b63b05234b493a9723521bbb065867eb7ace96aaa8288d415355452da3c3539) (k 7 24 0x88972a3afea5aa266a42979fc8d0ab01354f543cff4ed35544d94aa622ea7a32a8aa69aa52807829ea9792d52d3f55e2255e1e4445d43d013548d4c82c51f4d52d319febfade974ecc72351643e735d09faa299296229ea02468970ba1e44719c6f3891691a5b114e4c108b38c148d20a4b98eaec054257b0d0d)))) (br 154 (br 104 (k 6 15 0x4f984754bd494e52308d8b87ab88aa52d45334f4a527cc3a8a5a9c961999515053330d2da389f47573aba469e94554555264a5535234b55730e6f0d2544995e5d91a61bfd29) (k 7 20 0x12e3e9ed774ed571bc8b0c6b11d445c7f5d5715151f3c9623aa1a80a82848f645a7c4dd1117caa7a916329fe4299a9903fd052e61822e2291a728fa03511d65e25d3e38a948d588f66a932bba8a5cb4eab9925193e528b13249955c9f2963a979ea2cf514b51f51c7b27d5728e226460a3d4554bc52d45291ed2327cd52c494a362e4b48fac458c74931ecd52366695)) (br 70 (k 5 15 0x97cf612f548d855754d3fccd2552d3d5a2c297260916638c69fa465792a96c3486c0529) (br 63 (k 7 19 0x554a54a4bb2c429a2e49a85011478888e9ca528ba549d12358a6e9c9a22b9672c62e9493d45dfe34a039343c9f1862b699aeb0d2c62e98a1e9ba529ea5aa2850c444594258c5d312552d4f5454a50f33dfc4b61a8887298a8e848da9f8b9b69ea8a94a02919fe12ef54a499588c6c3682a314222e6192ea0c44d143d3151d394ddea94a8aa6a46809332f) (k 6 18 0x3c8de528fa3399a4bd8e378cec32751722d2327d429993251c4539093505475644ea962e2e53f31d5751e225d64627e8b0d4c501))))))) (br 143 (br 98 (br 81 (k 6 15 0x9ac04c94e4f543d2915e7d325234e47585a5a809fe4f4f58493d213f419d211c57b49d392c61691a2c5ccb196a4238a6a3aa160cd35504c942cfd48cca425eb17) (br 78 (k 6 12 0xa88be40a972948dfa3fd2f565312be5b1750491a7ab3c3cc487264e5aa490f9eae2acc244a67aa8a6697a2e84b26969fa8b) (k 7 13 0x34cc02e127a9fa94a2e974fc8d2024f6127a9fa879021f5013f4ff2bb09484b1a163d96240c5d2e0a67d0bc352e4b1134814591a3f7269fa5f6321d2105e775150b43d2aaf04ac5d012050f5146f1a48ba2d095795d4e45d2e4794e45d19e16809728b3fc9ca42a0a46a3c5d331727ac252ea5))) (br 74 (br 153 (k 6 15 0x4752d614ff0aa3c9ea6c9723d90a3b98e1a485ff3531c31a72b8c9d170554354948561528f615917525714850d4e8bb58bf43fd8e319fa8d) (br 139 (k 7 15 0x27eb09ea8e93e8d2954908e94c7711d1aff097156e7574e47b22d3b4fe3a52a5e1464ec74b9294753293e4ec931ed2327c8b25c993b87b2c48b66c97274a89272927f2148d4b28deafd4351d4d55e3d932508fa4592e2629fd8d3b52d377a89755d3522ee6525372993b4d5374e5470b25f11) (k 7 20 0x4dc8d2bc8724c971546c98c5731c50d8358c9f25c571cc4319c55858438ce61334571ecc663bd412c0d4a63298c774b98e6091a05318caa9731cc1236d6939468b0ac21c778590a9ba4e4998e27eae99d4a3da5a2faecc72e479364f51bc8515caa459463fcdb1f4c727c773d51a99))) (br 80 (br 147 (k 4 11 0x9ca2cc1b5a3a99bd5494f52d1d501) (k 7 26 0x45a6697a7a5194aa29331113e99c34ff007b344b5dd3d55ec6a3932919468e88e2c31d4e5215ad23868a322c97879337fd0d014244de1a9e9471d175633352f21c9722c9f5ad515953952529405211dd3d356ba21d3f52cdb1dd6b405215450d4c92f27d5b55c8b27a9728d37526123d51d4862f0b246a8a5e7fa168ba3a9f93e6093266a0290aba9689a949174cc7731d3f27daa8d)) (br 158 (k 5 8 0xea87d048d19d330b11447d4b93e8b15e6f21697a8b09) (br 122 (k 6 21 0x5045f4ec6d43c75445090fcf291a4e58a7c8b575333341ec6f0a527a0a227ea6645a74a5282909fa918ca998ce4ea1eae9628494a45a5c5053a87a8a669261552e8491a99) (k 7 18 0xa524c451ed2f2c4692349f3349d5d45793e4ecb5452b2234b142c9f52a8e4991a579624fd6cae90a99cbc759a99a11699a86a3d9527654809fe3c8eaa3cd5414be5a4cccd4b4fda29950f4250d06699ab2b9a469ca621e48b1bc90a729f93f6d9a8ea2650b43cfda289abf463155331b49d1d4ff5165a8489927c752948b50d334261a77)))))) (br 79 (k 0 0 0x0) (br 161 (br 135 (br 104 (k 7 20 0x57575484a5a8eaba4eacae33d55545294a13fc18caa288f6348fe2b92a438fa565474aa5e2c98d0b1f4691c40093aa51ed5e4c91646a4e30691b1ea3d9c3b22d466fc592948b4bc740cc8b25e82a2a4e909594e54159c37a94b1d14d8d556531fa32363b0d) (k 6 17 0x2a5d0d4fd21284cd28dea5c8ca459119ea723798a8088b4755798a435d1dc1848b4b91a1cd872152748d39405210ef3d62a1a8e9774104deba4ec752f2352748d317aace9fa1aa08ee99)) (br 127 (k 7 16 0xcd4d53d12cb1334c92754717ca3ae932509871d1732ea8e618952749728ca15fcc9968538ea7a2548e03c4739c44399469ca67271016191a4ca3a4a90e132a16393a51a6b2315e294c79fa6da5c71274626ce45a1638abe3ad1) (br 133 (br 155 (k 7 18 0x99aae609b6a0d2499344d54e4fd5344e5eaa690a80af27ecfccd19b354ec5291613aa54e5412c6babb8af9fb5e2161ab89451047530d419a851b448b25d0d5053f6dc74a8cbc5158651ad64ea7e9c951a0823dbc5129535214a322da323) (k 7 27 0x4bddd015057f07743a6616313aaec4501265293b974285863e91d2fa336cbb163545416052e3154d274fd4cd35506425d9a36712e6dd9490ad6439a2606cecfaff2352c48ceab0aa29487e4c9626694a508a699891a523fb4535294eea899abfae27aa665d9429e9fa82a1a46a3a98aca94a72919dcb130e8761b86544853f55d43539234c34748b57cfc48d425c93a9995eaed5ca3)) (br 87 (k 0 0 0x0) (br 147 (k 7 20 0xaaa3a6093a588f646a0aa1404a30cd8892386a0a8e90d416663ea8261994c522282d5531234473f5231f53931547b5a3a18f0d99a92a0a7ef508ea5e94a0abcb0c7f4cd424e94662cf45cd4751a7ed19863a85154661a7e45ace528eaacc745b5a34fc7522d678e90b2386a5ea4a52d1) (k 7 21 0x1114a54d55d4b5442f1c465234f53f5453568e97a5aa5afeb2aaea28ca7aa72828f288a7a9f8a3a3a6091682a7271404975092162b0c404c96393a30d2e9c94622d0d405219bdac96a427aaea9aa02a5a7262d0451d46a5b0ab88ce2a290d1cb0c75355148b86a7e6aa5ed1)))))) (br 81 (br 133 (k 7 16 0x262a8a7a9aa92b5aae2798240942d110b091ac68a2c87aa2a2a125798a4754d5256b5154b425512b92e313650513c9aa8294d44c1204c92bc9716b7ac3d098ba4e1046a90252a6ad1515090f284cf4af23820a7a8292e4098280a9327545175061ba3) (br 147 (k 5 8 0x1234a5ea9edac82d04410ed235452d86aee87a52d1) (br 135 (k 5 16 0x1aad15353d3d4344f54e62ea2a7b5148429345095449729547194b1535414e62e949fe9ea8ac5) (br 127 (k 5 15 0x272b2c5d1d55d6348c9722ec521d092842f0628c4732be2e05e466da8a8e85f734f441) (k 7 18 0x13a60b440bea29ea6a8e91a58c346a9ea9ac25013150522c329a294aaa649ea1ab09414f50d1b1a73512bcc94a51a9dc24d93d495415612bc7f32529554752c66a0c35121505484e23d51d4d46551d5525caf4e52304b14aaa25555a3a6a5447e919029c8854b95ed1294b17e8f54a4972c4a0c152d25a9192e4ab45310ae689eb094e58b17))))) (br 151 (k 7 20 0x1eaa5284bb51c9d315355e501214815291a4c9824e9766394309475211a2fd0072848e2ea72034d51c452ad668cd55548539475654a46395e4c9a29cbf6c61624c8e24694290d8d4d4e51d4a56561c5c388ee2d90a3d982298c2509329093d345292650922c971315148b2c5717aa7ac5b19b65dc3c82a02b0a82b5a6a84a8a9e80d274b5a6b612726dbd450b453d91a1f0b) (br 61 (k 6 16 0x2342553a3c89e4ba6a61a7258a5c9d4a50f1c48d2c43d314811a4c15789750c5c2b31d5255186a1e6dc9c1e49594a129a83cc5d33314550acdb2647d65d2e25d5f0b) (br 41 (br 133 (k 6 13 0x13f36d6722d09515611674bc8d0d43ca13b962b5d256b545354ba7e84843a84572158687a765c84aa1a8e9429ca5e475726717) (br 135 (k 4 8 0x9d2bc871ccd12648b54497) (br 139 (k 7 18 0x1393248548c8b414baa1a7a9921e60b512952915e4592ea8a4694a9a3a90a82a929c8af25d625d68252bf5094854a57a76199fa949162b92a469aa64a3a11d625450953647350af468ea45932638d25892e528ae6a8b1295739a9436b) (k 7 19 0x2355b6899a4c986999b64592e50c756b42551056a392a9ca4258932669165d5572548d594b8a66a393b053fd09a8a1245acab58c67aae53d58521324b0c7505254d523446ac66a51535275314e4954851d2354123a38a7e4ab45fb23)))) (br 31 (br 87 (k 4 5 0x5ac971bcc342c49ac717) (br 171 (k 6 15 0x2e4c54b5012e72743d63424b09727e98a319353152943d2d689354752d43e12972c50b286469e96298a52aea5a8e9a26ca7e6099ac3) (k 7 22 0x1fc973645f334c122cc3474d523446a84b136cb918a4992f634f4829054f58a4c845a5cc14fdfb230654b99ab3942458e246bfd4b0c525ec668c3c286470b10f93a2e508d13d51a2530b4153d4b50905951d398ba52a2a8293dcd352728bc8c94ac4db24c87d8d2e2c6a54a50b485011c48d2649317cc133403a4e9fa85876b))) (br 171 (k 7 22 0x1424cc7461a3a949ea3787a389824a99a5dcd54a5082b469624e90d415fa31d0962c8c21e46948aeb98b2a5a6a58a76315335853d4742b4252e6091d4a42e932aea12469dd3f17c4ba1c9495cb13058657c2c1a29ec34c14b4ff36d358e90d5c60a80a822642b36e1642d1d345494b4c161c9ca8a169382f0f) (k 7 19 0x24d3342541404c342d273fc971d4cd26484a85294350f0a52848d3149d9189d93a428789d3062e6395ef521a849867f91a50a52938bb858bb87b4485ada4ba5a37aea9da42808fe42a8262ac64ea6a57a133d))))))))))) (br 143 (br 53 (br 104 (k 7 22 0x758e91dbf9c55b1b242a7e968aa57c5c8b2847706f8ea765190acca872725cc11ec715648718c992363a8d9164ba928b812d2a4fa771d45d5e4090a51d3b5f481214575451723a975248b51acafd09524e3a9da9642a36bfa42a48e250cfd4748b45d5e919435097646bfc254366463e8c6b195e9f21487ab94245a2e93881325352852322d470b09f28c6f15eb6a294a3190a5792e3b90ea49162a97709) (br 92 (br 161 (k 6 14 0x12d4e54591a36aea227f8c91644b1dc6f1748d318f648d571ce169712f4295297574951747d1c47b31cc64cabc75) (k 7 17 0x10b1f4af1013f52b979ea1fa6e8b042266833522cc75e42cc9e225491a4be0225e86aa4a5848712949743509234a98b9fe0f64fa6e97a7317405fa930f54453e8495280a6e23a1626b1b4b84fa6e97a7296c5c7d185092647ec05267319a9e9ea7ea2e5092a46a5e7aa6b174e5314052f444474253d18d0b1dca94f884c04c911b2b27d171cc133574c5faa0a228499c1eb4f5a66aa4a227ea5a84cbd2f23)) (br 160 (k 0 0 0x0) (br 74 (br 139 (k 7 17 0x26e9348c4a479a895e4fb3652a3a9fa466aa5e7125d355b50d474c94854b5198e4b9623b9ea9f93e8d0929dc749f1846f2148123526458f65892e1377fa425352d4f3d4971eda527d461464b8e29f2c646fd1574752e14cd54754b55d3910d464594257a7f0b) (br 167 (k 7 21 0xfb355252b18d3f306469f214af1466f0a327cd54bcfacd89f3d646202af66cde7e9ff470c64694691850c8e57c2c553e8e69732e30ec943485184c63a9237e95e46a2c39a96b694aa2a522b93e4ca8c552c6227ea0285a7e6d91668d013f687270af25e86a59925dac63d93ec7) (k 7 16 0x7ec051d4fd2b2ecc925686a167e9c490a343664690a7c21d5e6c99a50a163d87acdc67519623b8e64693e23543474933244e5294fc979ac052f146339923992f110e6609470b21631a623898e4f946498e6f53e8c71946325c3d1bc77578e24696295c04508a2468e267126c92e67aa8d175d))) (k 7 27 0x475271948d595113d50b36cbb4fc9f4353d0ecf51c45f5953b265469497633a7e3b98e4593e46a729688b7f93f27e16216a4d94a54ed2f49d2980d3c28c97a19524f8a38591a8da6e9689980d74b2a7e45a6e292935cd2328ca2a92aecdd0154ada4f61619d0b1e52b4fdea5254a5dc244a4715249f22d2f31d37a8a3a4b91d54a7e52a1717))))) (br 59 (br 87 (k 6 16 0x21aa592e8794ad13fc12d2a255a21bc973054514c990ba4ba9e4cb44f7014bc5d434ff31cdb4ad1110c6f43d1623a80a2290a1e86a549d4eca52a5774342517) (br 79 (br 145 (k 7 21 0x435112a5171f4059b2a292e469a30d475452144eace98a9efd18d094450142d3521a96a6a80afed91727d1017ea6aa4a1697338b9a754525c7d524d9135b9a6287a7e68a1260adaa490a2fd5d011f87d5492d4d4fd30509979cc8586cc2d3f24c3f51c97435a287a228094295a8284952bb) (k 6 15 0x158e91ad146dfa369ea889528088ed2d1b346123e917184fd3452e87a4d0b0ec3f4ceaba3611a6755c8ba7686a02fd21f0b4d44ca5c4ba1e68c6c8daa6e615a5e73)) (br 93 (k 5 14 0x10d8e9faa4a4297a5258c7385b4511424a54047d09731a1291a6638926a11095b501498faa9) (br 73 (k 7 18 0x97992fd4254143cf54353125499354d14a52da89928e823a471d4ed214a531524b9325fa14c4a8e32b4cc6f22c91c3cc962a750103714cd14bd019a8254751b1d46f404537e822ae4c93f51b3fc534d501254d11c58aa525e869aa2499d5d3350f4748b4a47d4046d3551a3c9a25292ea113d848f690a6a8b88bcbc7b3554195a027ea1e99814cdd2f1ecd55b5018e932a9) (k 7 19 0x46c8d3747501154531ccfd1d4c506292c8d2a50165f969798e6898a7ea9e46952532e43161250a22859532f1facb8cf7f135a0a3abca726898e95a1f432cb17918534be6626533444a1404a92e4f62e495344c622343314d546d215144698a6892a9ba530f4bd3309a878c62887268ce442c631947d4d4611252a2c91a289531d07d264614252d575724aa3b0139a5cdb11687))))) (br 92 (k 7 17 0x1356b9187e9ba653d284c53d4791011054f4b5a34f50b3d48b91a7c631ec6f08b31a1e84aae33a2eaf4cc87a2e319521099ba627fcf5173f71693aae3d4ff444a922d091bd0f49d6bad91704d3395293e5c6395a6693) (br 98 (k 7 19 0x8b45c18d924ea4f295ad4348d3b87a8e37a5a586024e5fa4f5fe06f233fd0119d3b56da384a9e4dd0103719d3518a730b424c587f2353d2745864d6c5348c7b68cf58ba8ca2a0296ac2979024a93a7e9ea1d62e689fe8486545d529331d33) (br 80 (br 79 (k 4 9 0x15293a4c7942cc721c9922d23) (br 99 (k 4 11 0xc6b291a339ea8b11d4b0ccd51d4bb) (br 93 (k 4 5 0x126a950d0b204238ce7b) (br 69 (k 5 16 0x3d99c4b2a51749c94a16b5c3d2dae91a8886e0c5651ecce7fa568092a8ba46a3) (k 7 22 0x3546d0ce86a2e2a2751c4634a50f574d52053a3699a80a348726687a02888f64cc9c32a6680a5690a4e8b9aaa9574475ad11434d159438a7a9c9a293a1b0b2a50948c690f50e4a91a8087942ceaa79371d43d3446e1217fa1a919ea8d12b94a223c9263a9c468c2cce2da9ca5266b469daba6a9ea8d484a94dd1d42e2ea3))))) (br 84 (k 0 0 0x0) (br 74 (br 153 (k 4 8 0x24e655c526349023ca748d) (br 161 (k 5 14 0x9099cd543e8e2ba4e85a6e7aa8c9d31c6c98e93a2c87) (br 145 (k 6 16 0x22dfa9d42c3454743476959b20fd68a9e6745d114350b364e63452631a7c73a79ea8788d68a2200dfa3448e858ea428de45885b466eb5846bfcd13f4c95b5113d62ea3) (br 177 (k 7 19 0x3c7545c4725e648de6eaf95b3fc8e95a1ab29aa8782c9931755cd143d1a9315c959ecb122ea5a8ec591749a5e7e8f65da7c19280ab686a8e6e87a9e2196285a2cc721c1fea32745d24c471ed2f4050d9b90e63) (k 7 21 0x19c5cd14ac6f1cc7ea748743d2726e7ea648b05745cc99b8ceaf8a5c5d5f49c8b27c634dcca238a39bc474054ba7a1e1166dc2d2127d2743c4745d2d365a222c6f1f46355c7543c794a48d49dea514cd474bb3454b4a4f54050f958f70b1d5214b56715d6b3fd4f4455749d173650d13185ab686a229f1fe31a627aa3a68abb2b11d51662b8a7690a2294a9295ada93a1b0fd1a8cb1))))) (br 153 (k 3 4 0x11749cff35479) (br 78 (k 4 7 0x12942cff3f5fa85a52ae9aa939471d) (k 7 19 0x392ba85a6e1ea529ea463c9451e541428f67a8a3c3d0d1c46f4b5091317a8caaea6a8684a969828d26a853ea8c3d61ec9a1285a1c673f46f15d46515653d43f0dd373f646398aa8b135518aabb01f3e9fa6a90a458da3a976aea62849fe9303b3f576b18a88e529434d91b54523a9a8daa0a52aea167a9c4fd51a5a21a7aa8cff1cd16498aa42a64810434e296a6485519021c526849faaf)))))))))) (br 59 (br 155 (br 104 (k 7 17 0x8b24cc943cc51c48710a87a12235163a98a6a8f6164752563a86bf4d54248d2943db24c549a750b10da1a7a96a12979824391a179161ea1e85a8450e1e949fe8491b42d2117d0f23a4b8fa7b31a2e017c347b4ca5e84c748761abc09d31aa697a771da1a520a640a5e9d285094d61696ac661a46498e6bb) (br 98 (br 87 (k 5 16 0x46d09848b2a290e9da8640a6296a0294a42859fec33250f) (k 7 24 0x1b60294a1e649163aa5c691c44bd43534ba24a7a99c8d173f52125699a4682a027ec6c731e52e22e8289238a667fa7b2b485013f495a031b4981747b84a7f2b50d213f491a168da13011cd1605d49c248150487595211bd4345e1ea921685234952562ca1e39905424955352d48435612a6aca90a524592a37c3c7b325264387a9d246c724699a2e4b53d485574a46f18cff1ec8bc3d094e8d63a98eb7)) (br 74 (br 93 (k 5 14 0x18c934d4c9294c11cd4f48c7b173526eeb094c7353d23859827ea4296a5733) (k 7 16 0x11722c6f3f479184754ac404631d6163fa848d4d41e47322c63298eaa5051186b264a524bcfe319aa13a75404b97e864a02a548cd51ee6a46a4c28646829fac721a528ea60a02a7a666d90110e8ea1a30cd42f0f50d1be029943c75125163d8531746155d0d1ecdb53c6f0c27fa2d0f4e98e31adc22c87d4d2b53c632985eaf)) (br 80 (br 93 (k 5 11 0x4152f48501544974a484a5e6192f232dd2f3d52b1a47f84a424bc3d430a6228fa84a5e425870b) (br 135 (k 5 11 0x870a952c6f8b916258eaa91fd01296125b9329312e3c892308f63fa163e98d43) (br 128 (k 6 18 0x818da467fb0d491f48b53449c353918d7991a9a96a567fd453f4a4a52644b8fe63a5f43132b70978da7e45c2c54d2c1fc972948bba91a85a7eaea5b09) (k 7 20 0x415170f58643a426aaa5291fd868d8fa9f91643aee276128baba25e163f8d24c94a94831a74a5194691bc9931d6e216971c47b46d0d2747f52c872de862ee871fc8b31d092347b1d11d45d4553cde309023ea866198e4b8fe16f1d21d3d7f88eaa2a92749ea5c7f46ca5848c34247f52e1675)))) (br 87 (k 4 9 0x87a56a8a6a908c75346c274998da6a7fd0d0b) (br 91 (k 7 25 0x9aa16978fea887a82aca39c8d1743d4318cfd1c46d1e5454cd551948ba1eb1a46379fa99a2c1d62ea1a427aa1a8495350d7387a74246754150f12c731e533458c6a5262909fe87a1a8490f80a669698e99) (br 73 (k 7 17 0xb29ea97a135132521414fd31a12a5a8a99886c5e56aa85946c8b82a62908f684a7a468ca458df051d545879fe28284cf54d4358d43d5d55505809faa91f48b85186aa4d9274f53aa424be1e7fa0a9c85180935648c97e87543c734e4fd324e2a50ca64a5a80a1e99) (k 7 21 0x959fe84a0a48602a9216991ed391eabf87f1a5535562e31a7a3d82c9b2a91860a425fe97a5a90812d4a31d466aa19fa9ec8c9a8f695a8686c855d5549ec6c46c152d8084b594d9216724e8459323193a9ea43234ad2d1eabfa5f1764885d4cff1fcb99ce1e9710d95a62aaa867ea66358f6908fd4c91a6d9929c8c6968eac7)))))))) (br 98 (k 7 22 0x1c42595e24d331a4a51acc30a6a9124af829167ac5ca9a9e549862fa31a5c932349d21d414cc4a8ce34a5e9fa2c5982c6c918a2a469eaa4591ec491852e4398e246a949a964e90a46c2f1bc8b1b46716c4d4da2a9fc5b0bd2f22d5298a723da8a9731c5060a9d2148d4b437abd3d5cc252109fc8d41828a931c852361296a9a90c04918de20b171bd571054f5730905b391f42aa550149a8650d5f0f) (br 74 (k 7 21 0x235a34c5591bd4b3250f3d62e97a526a932935146353c9ca2294a02879aaa2a5f2322294a8b3309745a4297a1e3d97631a964e84b8e24e98e6f1fd2f10c8b0ff231ed4b25ebba788d4347b2bc854c83da3a4591a9752e67430a5a648b4a6228dae6808974bd5152cbb48c7b27e9e14b4f8f68e89a2994a2a88e458de91a4c972be2e4748d1ee6735) (br 92 (br 161 (k 6 15 0x2348b2947aac6bc992bb987712647f50622809792747f1ad4d325fea291197a5c05a9693a4c9171146d2f7325aa89454b551a79fe97896c153954541435113fd163193b232234b12f0f) (br 154 (k 7 19 0x1327faa69330d575c5451ecc711b619923d9327f9ec8d2bd1b214994f4ffb8a82534fea989315539234635bc468aa9ea72f554cc95365e55e8a971334b8fe6393e5b40424c8d266e2a291657a2e6f12f54a5a3399a639fe4c90a57a02a2d2c55cb1cbe12968e264a9a7aa1a55e2e7fa7b23) (k 7 21 0x147405795f531283235c44161e3aaeaa3a96b9a764fe473d2832145ca3a9ebca62b1a7687a2f5527e87d34294853fa12a7aae3dc34a0a46aea5ea5a1290a6257d1450531b78c699a8e80a1a4368a3a933a6e248688693ea5c44db4cd1743cff4c499aaa1212f175c4db48d4a274a525d269f8b6458f64fc44af54d571bc8d11ab88ff0d4e454d9749c3dea30e5a2470d4ce8b51))) (k 7 18 0x5b13d97a66a18562d8f66aa2e5151663aa50f1267f22e61a8a30a7a82af27fa1e4fa729492f43d1b6453d5153922f0d48ea231e867125c4447d6a8ea9c8fe99a9e9694aa28275523fc453948d4f27e0a5461e415532952d84a2f4927aa9434c153c718293e3f91a49b0aca916a8a124c84bd0d096554b01))))) (br 98 (br 128 (k 5 13 0x1574a6baa3aae91a629aa97054fca8a6e61a769aaae9fcb482c9cc74854d) (br 144 (k 0 0 0x0) (br 132 (k 6 19 0x53d4721d5726a5190ea39273708e6191a0b23aaf2b1a14a522c4719c974e5463790aba85eac8b6b19a3354c5574b54925c672353949c5c9b92e428d2588fe4391a45846cdc6951d0522cf551a5b23) (k 7 17 0x13758c5796a5233a4ea356cb931ca92bc46aa6a79a294c6ca54f5451171fd4637a4619a8d471749d370cd4348c634b98e40897c5ca50cc592a52949d233552645e8248d864391a46d2d14667504634f42f50d2949d3f30d232a51705)))) (br 104 (k 6 18 0x49c74c312b1d4f636439869da42af48c00a848b53c5f5fc8d2ec5468e2b82ad462e28d3f51c975054f12e61c5eb6a194354517bfc3456d4951926918ea318aa1d5455085309) (br 74 (br 139 (k 7 20 0xfe4f9325c8c2528aa57a5eaba46459aa4bc44b10f6468aaa99266a962abcb55518d1bd233891a9ba5b0d189519725290597a521fc752350d4f9aa4ba4658cd43899a2f8aa8e90a153694169dae623942715e482bd531525394b546639164b96327) (br 174 (k 6 14 0x14f4fd474bd3558c8b4dc6395f46e6e96d0d374d68e97a7e9daae50c9731c9322e0a28d3f1d3d48e9aaa1a8a979eb21a38ce5da5e6c8b14752d3652ea582f93e6ad1d4618526b9a7eb198e53d1711) (k 7 18 0x289fc5722d634fd37544935150d27d571fe8d28727123a8a62a9a8a86a7246a367fa4250d013249f25cf551464a527aa1aa2a0a6ab366f26496abf23a3805a46a9ad29cc354b4a5214fc82c6cff9b93558c6715482a232321a9da4743ab83a8f64baa646a97436382ccb5554d4a5514c122d313d5466393f052641f4711fd552949f2648b11d47114864f4f))) (br 92 (br 161 (k 6 15 0x246868c64b53949d1b4855355c675152fa7afe970c6548fb4f3fc994b916a5afe2f8863f98eaf0aec3) (br 147 (k 4 5 0xce8ba4c4311617b0c7f) (br 63 (k 5 17 0x15297abe8bafe9719c8b4fd2145d23405474253e2f9624ca6e3790a29b0c7b46caf) (br 84 (k 6 14 0x84a6e919fe0df35414a527d238ba369321a8ba0a4fa368b45d2f3fd053ca020f632a9a594694a4f9163e8a0d453d91a424368a97) (k 7 20 0x57a7a978ba9327cff1d53148c7d26545294429fe3daaea38de8baaeae8fa933fd0910d5e808ea2b98615c715296248ca9a5e64a23511353d2c5014b80b2953e24c1866e66a9a6490d444ff458de58aba9730cc73504344d4bcd5213d4cd4c942638f61552631a7e3c8f5414c915d174d51b18d3e8d))))) (br 139 (k 6 15 0x4346f1fc7b8895246a469b814ce37348d37868a34ba12a4d452d41444569545615194a4592e8da9327) (br 132 (k 5 9 0x228be7aa8d0131c19e0a7aa028d312a5c757da2a928888182a02a9) (br 174 (k 5 10 0x9724c8b4dcc72ecc313e5d92e54c755b28663aae4bab653d523d5171112e5d93e499166398701) (k 7 16 0x4dca31ec65234d521c8b3d49f404235394fcbb7fa5e80a1a404c1544f55150da3d6d01515394b463235052eca3ab9011fe86a7e45ac2a92ed519b8811266722cc721d43524adc449f55e4ec325d1b0beaa9ea9ba8a1fd431c4672349f304c322cc72a60a1fd4d4855749c8b31c9720b3786893a7ea3a925498f054854d2865d91aa8a9b2d336034f))))))))))))

set_option maxHeartbeats 0 in
private theorem part1 : ClosedState 117 238 (0x300080400000000000000000000000, 0x22438020000000000000000000000000) :=
  (br 95 p1_0 (br 83 p1_1 p1_2))

set_option maxHeartbeats 0 in
private theorem p2_0 : ClosedState 117 238 (0x82000300400000000000000000000000000, 0x8243a080000000000000000000000000) :=
  (br 91 (br 131 (br 100 (k 6 13 0x1154dcc32cc2d49b244ee4b92a59a5258a6b4959ada9da7ea4a6e56902a592258a26f50864e8dea5aa64d92e558fe69962af) (br 86 (k 6 14 0x14930c9154d332a32f2bc9ba2654a9f194fd5526d5ecea92a9966d4ae6999b266c84bd3d45956d575539f95e9091e2bd368aaaaa3aa331) (k 7 20 0x13a40ac65a91aa8c55052a4894c4953d4a49a6a7a7e693349b4bd7125c7330e42256329d9ea54a0a0d27a8e64ba6cc32253b98d545355d336aa469ea58d712846ccfe524ce6aa58a4a75711b53f2a475594252979deaa3695232d348d31535336425360a186399b48d2754929c9b284af8aa44b3))) (br 137 (br 142 (k 7 22 0x1161949ba72a10dc8b1bcaeb655bbf9fcf555d5309b465574855b2b53950916988a5dc4a954d4756caea8e54cc521625b24854752d4d4e58f55d7a5554d52d9b7acfc2a66e1de7258a525c5635f4716246921d53aeab6aaa4294a626b4fcab4a9160652156ca52448717d3f22d574e55a5e49d4d91eaf) (br 122 (k 4 8 0x8ccdd273baeac395ebfac72932547) (br 108 (k 1 0 0x6d) (br 94 (k 6 13 0x2349529cb526d3f6b6969f902c0a8e6ea6693a6e9784dae75528ca951e624de1275054cc4614e44aabe6ea5a4e97a4255942ad) (k 7 21 0x5348f8caba97ce4c94a54727e9c92262a5232a625ceaa5a92a6492929a93a534f4c4b2a8ea6aaf3f2af2f3bd244a899a7e54a75a52b5492953954acacea6659902a495ab9a734d5e49cd7642b6a6e9796a2daa5d34dd254b394a0aa11099b9554e6421de62948ab2748f2449b28c4d2628d4a8910bd16415928c95212a8ccdd2f15531484a52448d0d68b23c98a6d5aaf))))) (br 155 (br 89 (br 100 (k 3 6 0x11d255035248f25d6b) (br 86 (k 7 16 0x17a14ab58f21f4ed1530efe09ca5284ee4b8c22f4a946531574a5469fc9ca6250a326c8a52063b3f1bb194753f5d53943a12309094693a4a9624089766850d75092554b0f1161594a294964391a4e92e8f) (br 142 (k 6 14 0x272449fd0f4fd9128c975be9a50e5cb128c97aea8e54a620766a5755352e722a75d675314d47944b644e94aae92a5087928495454fe174be112a9184952751f3b09529ee6b09424ea7ebd) (k 7 21 0x22aa7b567f1bd034cd4b142468daa796153e9a29b73454894fd4b29b4f949512a49d82a3cbd21ccd51d55194955446f584894fca925cd99894f64497226120f266a74a72c4a52a4a14a53f8cc3c84a62232a525cbd234a1a69124a88953cb1aace535)))) (br 71 (k 7 16 0xb8d353f52d8f59cc8d255b5747aca555414b6ce42fab6b9b533562c1d9ba35ab61da7e8b0ad5a468d26c89114a4090e2fab4b50e21d90243a355e069184ee2fabc8d375425385aa2c6d4bb0ca488b6c9928e942c79862b453326a2584c39fa3333) (br 59 (br 81 (k 6 14 0x5269b34af4551d63d675bc4488e8de952d4891fcd23c8cd52942618672d4593255e6b12a5290e48a2aa39a6459122c87d9365d3151d034a5392f4a15361e538537377b424d351d5319e9e53) (br 129 (k 5 11 0xb6d554d5cd092b56141497a7ec5ce53b054b16ad28529a692b190af5853f4899335) (br 105 (k 6 13 0x139244892555d4a49ca84a7554338dd2b5553f89e4aa334f4d4a90615091a9a8408d26b2352aaf0ad8ea529894e4492a6eacaa4a6b3f) (k 7 18 0x671e5494e481568e2649227f2d42b45b5497cdd272a1314a7152529925a8ce489434f084a329ca348722d8a3f8c2359528e96a4754b524875446b1a542af0af1fd4fd1833225295754f37535c5939a59173f17361ca6aaa9499a6b4e4455291e70e9ca2e1e13c8b65e7e2facf53)))) (k 6 14 0x40a84f528c6b464ad2f45d55b21248a728ae8d4645ae6568cfd25192b5a62a5874f22d3319c5b5253965d8b29a6aad85b619a73f1168499a5ea72b2a528a8a9aa2f54a48b2f5470f)))) (br 83 (k 7 18 0x24eb31eac322ca334d29113334e51904730e6a12b351d52126c8b41529a487f2fa2ab2abb5360d6328cb330cd398a320b55e922aeadb49554cd464a14a6721fd2756d3c99966b19868f055c752723c8d22d66a9ac624293d24a154cbd3d469ace9e99cfc2aa39946d1956a8d3d3f58cad989420a922d732f4511b54d234cd5986691a458ef4f2259351ac7317aa2b0f) (br 89 (br 164 (k 6 12 0x1a7312c55349d335cc971338aa127a83336662ad4d4a525cfe5892a5e942425715b4b1a7a6a9fce52912940d2ea5956518f2388ee698d2c9) (br 140 (k 6 15 0x1334c4364f59aa9aa9a52988a9b65574ee7e999431d065eab1d53e7694aa2c59eb7d674cd4fc7136454c756d4a54d1dcdd98c3c34d4f3352b39) (k 7 15 0x4ed3f25d610ab64a3a54cd49527f2942434d3a56aa6a795230f0f2adba518532fa7e2ad532048d28c5f34c7f5345355587ace8e8fe69a74d215656a8e8e84d204a98782faa4c52b4c99f9375b23d9787a6a84abaa9aa23267e47a528ea55ea53d1d4e48d0564aaa238973254974ec3cad5ea1e388beb693f485698ea74871448eaa4bd0da448caad4a5354e5b331))) (k 7 18 0x139525274d4dd2355752ca129298a6a7726aa9296488da529ba56b0c3b9bb632546f2ac3b89e449ea5e8199425ecfd4d129456929fa334f59d4ba99194e6c65782c49da49425ed3d1d3d42f69eaf51a5e29b49415192b6069b4ccd3)))))) (br 87 (br 142 (br 143 (k 5 17 0x276bbaf29fa62a390268a6a58b2451a544b9ca629d9069f93a4b9564da529aaf4d35c4a1) (br 137 (k 6 15 0xb0a9a459b3310d12f48f3266f4b11e58cfd570e9425295a9f9a2a6aa6146810e49b4a4d920d7a45922559626491f39) (br 173 (k 6 18 0x22aa6aaa8c9a2c352d3f43c9d097618deb5a0ca92c4952f553408de64932b8a5268a627aaaa8c92a1fd55464f54a5214fd3b364952ea6aab93ab30b1a9a9647a32abb2a51a9a9b162a7) (k 7 22 0x14b4ed6157d53164959ca6a4cc65214a54728ea994f3112e51a327f2b51b165195c586c691e9a935689929492a2b57aaa962236c31bc312c4c909dd2cc94fd863d96287a3ef6418529a2419164b91e6487f5692a8cacc574d9a5a7e8daaac3167531ecb12e830e9b734fd4b5c49fa5429cd1598f65198694af45eac55315a618b23497a37962d99ccdc9b)))) (br 100 (br 78 (k 6 16 0x41cab1e53b51d7314a51a0d3f4bc7d2daa48d24a555a7a5e7715a47a5e68aab3715b1326e98c140d70716c4326ca34bc98a0e2a8140d1f) (k 7 21 0xaba3c834e52141d61245312046147cf508140ca52449717d3961a06775a49934c9b20e6aa9a26272c5265795460a5a9f423c8b0be9b8fe55c8b948e34f9a80469f355b6622e84dc719a9859891630ad2a8d3e2a28c8b2ce422bf4f4bd364196a4ee7289a3426c8d16662528b694b372049b23431cc52f8aa428fab41028f26d53ae94683a26b1)) (br 135 (br 151 (k 1 0 0xd1) (br 122 (k 5 12 0x4b174ab1ed63418eea78c6478d12f5935357321d4759cc557) (k 7 18 0x51b22a75ecaba3aa28dd6c8f4fca684a91a8f29ca32ac6f46c7b11b73be84097a4aa0aaa95aa35ced6a3d3c34672a895a52939c9a5234fb3425314e58b2a481ada1282b16a5a52bba73932aa82a1298a3ca6d3d1b59856af569344b51dc688a694a5699d29c9acd1bb9829eba40952a551d05254bd4e4addad09a98d1204a551e07372429daaea5a72b8a52588b353ca756d634ed7d4a454cc5572d69b19))) (br 86 (br 143 (k 1 0 0x147) (br 82 (k 5 10 0x727aa04c524551265550f425555a2b092a6c8ab190c56869a40b1b2118d524819bac697a4315) (br 163 (k 6 18 0x2a2276b9dc43fd258754d32a79463d90646952aed455b8a9eaaacdd130b8a9ab292b372d4a182ce53f37ad4a77210f646861274c556d158496a0f7612ca0f31) (k 7 18 0x2c284cc53b0633952d2123447a269b9063f9a68197a9780943939468272796296a8d2843290647a0650a1c952749920e699ec7f2594f6b0a4cdd2f26e2a7aa7e2132f4ee322453b2cd8d44d496a6422fb4d415874549d34c834ee6252c3d44d1ac29364792a4194e61c24616a4915953126e5949b316635d5b67281)))) (br 156 (br 143 (k 4 10 0x29c41beabab6b14c9af5474ecd154549) (br 154 (k 5 11 0x2ae8d2f51b22d3b51d513454e4a9665b49534cb2314b11756ba4aa25ed3c914a55d) (br 170 (k 5 14 0x1211e43ba55511fcc326c972d4913494258d74d103b9365a8f24b9a4d12e962bd) (k 7 17 0x12f58cd330c4b2f422d8a5eac3132cd73026d064baf4b5246fad6cc435b5122d934bd6b5e9225a94261cdc0fe323ca92aba5222c9b1eca3284b11bc51d8a509b253ae2bc963495b529a791ab526c8f5e571244b9acaabb15294bc8b2ac7f116b128ebd89894a956d5c56b1874f51ca154441b1a188b25896aa8c644896ad10ee68a5ea7af66f4d)))) (br 72 (k 7 15 0xdf312954d485154a483077378c29b94e89a8e3d5068d1479ba3653a27351c5374ec3dd1d134c5292569e7d21290a535508fa78fe539424185c66e839dc832847f46aaac32babea0aaa91a5d09522e9eb11624d461345473e8ee53841cdc9b4fd134bd551333147caaca48fc0d054e88b40c4315c631851ab5) (br 65 (br 170 (k 6 21 0x82a3af4a54d44a53aae9625ea6242942b50b3294594253b4e98a52a74f53148b46c8526c59cc4bd30d7d485474ed0542519ca89d2f6d2465625d) (br 163 (k 7 18 0x10513b5457a4ecc4aec8490d34a113b1515d2f5514266a9d9424e8b0d4459205492c62a47e4282a264dd0734cb3454c323513989749b87269274ab61d8b55d5b5ad7d8aa7e82a262349d2acc39894258a3eb5) (k 6 18 0x274a5aaea8a9aa4a9ca51753b52a929094e54ada4aad6409625ea7e7a897a7ea526c952c4bd94a0a234bd30ca75849b214a998c1c2d66a3d8c647ada5494a8c85d294b59f94290a76a5a931f24313))) (k 7 22 0x87214811f4772953a218fa518f6d12355b8aa0a5ea064a9eaaacdc9b99353ab64a9a25a86b59813cf94681ac65cd0328d5b58c95a7cd417e6b2126e53cab61aa65a93a51ab6212bd1bc875344ad45673113542766b1aa63da073f1039ac7c5f54d98aba9baaea7a3f13)))))))) (br 83 (br 143 (k 5 16 0x1634e549295214a4b52a241ac647cd46f25335489564293a54a3241afe3a95a66aa2d328d6b) (br 135 (k 6 15 0x13910e66a6e9ca0a8c819d4a589324391640cdd275085329e9b92aa5b0b9349d5128d4f4fe8e4b326ab4a57a14b3963d6756eae15d5351d2150219d5121e8e5599b317aacd6b) (br 94 (k 7 23 0x13f6192e4ed35813d50544c9ba5c73374a928d1341c85555632d54f31228aaa5ad44adcfccd98a4e0aadd4fccd52c17d3a8da96215613767ea795b5557642335134fcd19cd1c6195699a7245b06bba4e2067eaba264e4cd22c9dafc741fe3aa8a964b9076b4a4555068ea6ea7ae6a4a7335) (br 122 (k 6 19 0x5453f2566299a36c6adaae99a82a969385b9ad1c1344e92f475993f61a6e8313a52957205354a4a56195645c744c51d52c8128c676199ab594a45a4ead2c491) (br 80 (k 6 14 0x53cd157d1527e9cd1ca9475370fc8f08f6e90a9ca0547558962f9861f932409ba2433f41a0a067448e254cdd1946d395ce3ab3102b1106b5) (br 59 (k 7 14 0x4b9569a8f7495557b26b5744d2949c5251934c751a347619a4993448922d291d5569b96a8993cce9564a9ba5354758c8b544a54a6924d6ae8ecfc59aae4e9ac5328c7b26cb52ce9e4a4b364c9189a6e8e9bc689374d53f15349465868e95a7f) (k 7 19 0xaace57f59d4f46d2956cdd19a9cae6a7cd54741d274151513723c754a586899165a95659a0a8c931204a5465ba0de83455054a4754ea720ce69264752459b65029b4c6b1eca3a7aaa479064d96a688fe1bc5f25d0258a669f96a52aa24fd069a90f4723c2690b39598910854569e83946688ea26906811647d2cca961d24ad))))))) (br 135 (k 7 25 0x2730358cb10f2c0ac28aab6aeaa231aaa3799c8ca72a32e71b9bafa9086072684d1d6f5753918d5153d552e71b28e62554a393937949922d28dadeaeaa2aaa9a41cc5eaab89c86cca5194266ea512b7d4152149d1d11d2348759c81becc4f523a2d4999895a559627aa52abb251eb35ad2f) (br 75 (br 143 (k 6 15 0x1391852a3d8ea6e923632f4a94754951c2f4b52c551325499ac0d07064a3a4895335526c681a8c3363aa7a5e9b94290a926e952a8a12d3) (br 89 (br 71 (k 5 13 0x5896a44a6f391a499274dd2342e962ad1bc9ac74004993696a56ab64291a8ea6ec9) (k 7 19 0x22c672c4ba1fab53928c814a498a6ea4a72a9b25572069c962aba53315255d25503555372ac819ac771a4b133553648559e4a928499325572c55b4f20e9ba6a99aae29b4f284cd9c877455054e5312927ad74a7a6290a729ba344c5290fd12a9a6638a429ca6ecd649ba5bd378e9bc5e956838c21f95251962508ee468c653cad95ab0cc4baca4aaccc568ee618d3491c4a7a0a9095a1fc0d927f18683)) (k 7 14 0x766322c5303aa356c9cdcca90f2549ea5eae6379354bcbd818a4c6d1d55ea69b51d3314922d5799877b991f0714a5a9468eae6292c9244a11d43ab744e4915295b5194337479694bc8917c7f2a547418aaa9481113350ea99907472aea4902c983b0c64d25731fcb1294cd364c322ca919aad2860e31506d3))) (k 7 22 0x56a8e34cc4b89ba56ae721415194a53505d4653534c8b244b19f8854d5155365e9494a2d47720ca1334de10c7334cfe2c63eab0fe9aa3e9b12ea67aa92c9abaa8a369997a5aae6aba769ba0a8aa6a1b27a9426f4ec952f47941a3206a469a282a2a7f20cb556a52b3048a94dd485195c5633b8a5509a2408dd3d551568c922cd10e2648f275294953148d558fe589524d93a1ea90ab49d365668f))))))

set_option maxHeartbeats 0 in
private theorem p2_1 : ClosedState 117 238 (0x880000300400000000000000000000000000, 0x208243a080000000000000000000000000) :=
  (br 105 (br 102 (k 2 2 0x83ab481) (br 100 (k 6 15 0x5044d1f43eaac9d28ca52341f48d4f98e9b2a2ad53d2d52591574794a5354b84db1c5f1dd562daa498e58cb4ab645355794b0744d1d13919d1553d494d53f4fa0e9298afb) (br 99 (k 7 17 0x3151514e5795258a3a9da2a8154496a763f93ebfa56cb8f255a2747056933574ad472c65b2313e3aa3a96cfd5f53d3b135372255155cc54555a4d5294552b0ad3da7d3714d6214754519605254d53fab95d7f4dd4efb22a15f2d4552b4096255a6b0716dae902a4a5627c91464ab29c7554836a57351d541588a5a8e4b93653a43155055744c794fd5b11) (k 7 16 0x256a5274772a47545529504715296248a6e3aa5afb2b4ab48c15aa94ce2a96c2414a9b20d134094654a460e22dbed1953d094cd1348cde25556a709b9dcb12546f55caba394a4d86ecaca92445f26cad29cab83a2692a6aaf)))) (br 87 (br 129 (br 88 (k 6 20 0x464fa4a97a4c8f65a8aa4b95620d8aa086347ace6e8c78c93a509849b03b629ae5a93e8c91e50a8ca9) (br 98 (br 86 (k 5 10 0x12128e41a263193664d956d2753f56d49465032d174a5) (k 7 16 0x4dcc9cd52d205494fca909ba7a92a59ba4785ce6ab0a527bb189652a6e5254641a444b82955906afa964db2a469464954b58549655299095d4b66f3907b2748d96a42b3ac3731bcf53b929898bd8beafa264ea44a64d546ad8a8a43352bb29524dd4252d25ab39573928ca941d1c1a32f92ad6b0abec9a0e5189b28dea28eb192e772756b12cab2047120e5ac9)) (k 7 17 0x19a7c914a5254d48f2a56b2648d137569325493e9a9eca593ea0a8e38a6e548d2830e241aac9b26a51abe689564d93720d494855ac909f264d62f956549063d8814d83d9ac5f20ca926d5abd09fb2536b593ea892a68acaa488d0de55a7e41aa248a6c6a34b24715965a6e9ea54a329d))) (br 137 (k 6 13 0x1a26295aaf9624e9af2d51c9b89347a0ad6aba3a50652979411dca31be5a1864af5324b527e9296294a92979b311) (br 81 (k 6 18 0x275374c52b525415453b5e9895acad20da32153a5890e7aa6f2d157152953b6296b0926a5e91a4f92a40a3311) (k 7 20 0x7d526baa58526e90e8c92e428c927d193753a6c9025498e4ac442da56aca4ad44dd25b493d51148519a58c54bc1d394dc17a8aa34a1544509514d4ab648de4d57a4d9fd19135309bab1364a71369a98e58a32b52a60e13a58a6c712a53b292b292d9caae54b14a50854e5416294e529621dcfe8c8e24d9028e953732d6121625693653b1cbd07d9aad4a908a9a97ac89b24a902b29526394f634662283)))) (br 107 (br 90 (k 6 20 0x13a7128ca92b48d5b6a253a6e9984ea0d5f344634cca929ca398c551340d394a44d93b57623255d420e89558a94d9a291a063b9464f93319ca353cd519) (br 100 (k 6 17 0x9aa3154a54fc9527c6f1749b1f49d11a0fe589a303485154e5315193a162954dab471122448f2428ea568ee5199a4eaad2544d1d) (br 55 (k 0 0 0x0) (br 88 (k 5 12 0x4bd3729d333d5414a4a88ba4fa0e3ecd5394651d4b513) (k 7 19 0x4d9fcb6c65372aca744d394740d523284d15247d454fe8ca268e9512248cc45491d51d45513438954d8b99cc4744d334dd4b2644444b214754748d4f8524ca0c5348c0da892554188942568ea4ca3a9b549234cd2f1069a90e2e8f54266631b4651ec64d4a9889119196d89a24675582db2d4de46ada66a4a829f952bfc249fb5a2abfadec1a4284ac63d95a8cabe4fd4999a83112d71353b1ca5))))) (br 99 (br 98 (br 85 (k 6 15 0x12d234d4899526ea4a9aa5a8a8f64b4952a60655c855856d12d1591d1c9712181a6284a5a4292f3926e5a9da423e9066896298aba44a2a538c2ad26707) (k 7 19 0x7dcb52e830c28f09a1b5495fd3747a8e43aa2a3c0d3b424fb4c489245155253948c8d41ab525122bfa969fa8e7d90e2c8ea4297a22487465414944ba32fb214bd48c5741aa412d91c25194d533494f553cf648a2683a9c2f45d7d81d5f6bf90f2d175494555a0f7634845b19d075fd4e9b)) (br 88 (k 7 21 0xad2f4ab18e22818bd94d4448ea3154e4b5ac241a92a0bed5b23c6348d3341cc9a892284cb51d011bed75445224b9324a94e4fa7227f63455754e6da444555e86327d071cd475458396a568ecd43ee5a55d7364d0740e6a9488391aa288c6420cda3a9ea5e8fb8eaa513) (br 83 (br 137 (k 5 12 0x1254a5394b53748d6b58c33aacabad6b89ea88a6d1d13f4fa12a92d69192a4d8ff7b) (br 145 (k 6 16 0x16d2229b4dc535054b53d49344c78e2a0a7e48af64fa923fa8eb69a25690238b12a0a359523c9184cb4a912da3a96b5a23150c7d45574dd3f2a6c73527f19) (k 7 15 0x2723a87c7f03f0923ca1152408ce88854a048cc453e489519a87d9fd4f5465a6892f35455211f64baa68e2a2408e28ca6b075b5154868e9f95aa5a331141a6e4fd194a54b26d799ca137320e889b35fd6b2050726d7b14c9e4788f2d4751ec8516c9b1c53f630a94fe2240a6eafa12484814dd492d6c6b8a2a58e6a8ea7333))) (br 63 (br 84 (k 6 15 0x5d42483444d144d15888ba40a92908f281a26a0ab5234d460d134dd21b587ebf8f691a07471ea44b1a81a428a8ea42a44a0a967da3298abf1d) (br 94 (k 5 9 0x12d3d52320488a5a9ca47511acab4a60688a475f25a9b28f3526b1d) (k 7 18 0x14283174cd26cc929ea5abeb6afea499a6e942375a75257f1ee8f0344423a726e99a50a23332d63dc8d1d44caf94290a7ec6a6681a8e9b993515d48144c8cc8448a6640a32afcc5eaa4a4621295375414a9ba2faa2ada6ebf88727d5b484aba3a82a4c0c5b531a892246a428ca0c4bea2a0a7e84a933308a25aeab091a7d9bb2315643a9e46a42a4c4e5a375334dd491932320c9b8a89fccd1351e3aad))) (br 94 (k 0 0 0x0) (br 68 (br 84 (k 6 17 0xb693655a2a9593e91c45035748d1e50639a262e922919ba81c9440e4a3aa57415840dd0295a26b0abaa8a8255a4731464468532349f4ac79215062e86d489bb351417da671d) (k 7 19 0x20c919394ad31544fb9aa6c2ac44dd4254720641a668aaea849ba8ca7297244a122664a5c7b244a12647351c85968313e89a8e9ba0d27a9a242a455127cc91e4adcb51d9a9234463257d034b5394cd134bc8726c5d4d49f41c8346aac810c92c92a91a2a39a224190220c8152d331ccbec45754dd0348e32ad)) (k 4 6 0xb891b512935f262bea4aa94cd1d))))))) (br 131 (k 7 20 0xa891a4495a8c8eab51fca9254b110e4f97a5895a8c8fe969224aa0c8f324c517f5253f52c833fb248d2be38af4b126c5cd515768e31936b0b148f968336a2bca82aed1c8f62d654bd3f5249b9494b51d2950549909522b63207d6497aa4a5c8f2d4913366b030c556895344d3cd5714854b26d1145549649065a9115e95333) (br 83 (k 7 18 0x11915157e22568d29195a9c94a94bed4b3ba3289a12b514d332545447f96841cc4b1425ea4da6625d5a4fe724263a16a8325d234cd1d4e66abd0238496a47a4a8ca6ad128e569626892a9c91e3a8478fa8a8a69ac8d2ec5) (br 79 (k 6 18 0x5944d1a889063f9b28ea6a6e94254af49b23d1515a6e88d2b5236ca264ea32b509b40d1320d092756a4b95a5092ab122422536388fe1f52ea88955195a41a265a99a20cd11653ac9) (k 7 26 0xa32f49d374d11f525455574d50953cdd17d41574a34c51514d5b4958b629325899cb53341e4411d4554b531424dd5758a19d625296a66ce5331415e99a4c851e06ae912588ba5f254f5484993365a08e2a5a9baad0d1234ad5a99a9117b1d2ae58a66448fe9a921525414cd390ef3597868cbe3490a488c72d5193528cad4bd338891e8ea2ac9))))))))

set_option maxHeartbeats 0 in
private theorem p2_2 : ClosedState 117 238 (0x80000300400000000000000000000000000, 0x80208243a080000000000000000000000000) :=
  (br 108 (br 91 (br 131 (br 86 (k 6 20 0x16d40d1944411af529c79909a74f4fd63465675b53b6652f56d8d2454996a8e88965514cc9b912488e6a38f69f96d8ca76a8a828888956ca72f48d2465a23e674b1664fa5a30a8288a322f9eab1) (k 7 22 0x3da846925d8d335292c531314a6a663fa5e274631b51e2f8ee6992f6351c8aa66a72baa194a96889121491ed1ea58be3ba8e449a65092e53d8e5a22aa78fe7725ca998a44bd1acb306b2f8f23d8ee38a0690a52a3b0ab6a623f8e6a484716c7b1bd4b40c714c47353c5f0bc4f1ad1e1c4a10a48f184895985b184811ac712844b696479cc8b56d5358c8d0da488e239ab647b0d4e9f)) (br 137 (k 7 19 0x94d6c7b60d2334d2f4dc49e53714ccb321c75314a11b4a990a4eaea6e4484e8ea5594654d060aa4c9cb6cfd6b59d6355caf284a957494d2c759297b47062a460a52a32b699b390458e68d274ab28527908afaa6b2a43612c52352d8d2f5375265a9cab53104e8f2892f6664fe4a2265a508d39c95e978a995e4595ac4d049151ca9282a3a433f4dd2f7aa631d) (br 83 (br 136 (k 6 16 0x15d594a54f95248a8e5acfd6713a54956c296a66d042959a26cd451c4d4ecb466a1e54c6561235332b4bd) (br 154 (k 0 0 0x0) (br 130 (k 6 21 0x15b2d541234bd5b4a8c94915270251ad6b0a46558f62697a4391b474dd335c428250accb59290e48a46b0a2a9b97a46c3c1b4d349d2226ce4a091650a6e48946d19869ca5a999a71d) (k 7 18 0x1656116d1d51c8798a965890250a72116488e6a8c94a8c64b152c9fce529476a68a919b1853d6d5467e2248733461a09519cc94b15842a33f1cd81a9ac6adaca94a4f1913f23d2958d3a3091243cc56604da6e5ca54fd296242ac82459532557d27545159198113a56a2a8b334a5284bd204912246f06625833145124790e45852b5a90a529d21c2b2a51522c5ba9ace6f0f)))) (br 89 (br 135 (br 155 (k 7 15 0x15ad694a9fabb6d23d2167d8b04b35897584b1a3a7e47d8c30925b4aea47ac35b07f23eb64398c1aeb6a8a82b0a9ea3cec568c62c6635bed294a8e2591e30a774b03ca2c872b53957497584d62db254e4ad5cd754768f53) (k 7 19 0x2c63890e52d35515967694c65114144d4542246b1fefeb4a4e9d1446518444ab4bd25ca0aa49fad8a6a8e93ad29d2a55138cc5391575447f23c8958c652a6b60893d6db5b595574a51913a22d455d5367e93812eb690a75412a5279895b2c6a7af2aee34a121c7fa38a153e7228e3f88f5b6b654cfd414e46256d2ae7e54a5250a4e39a329cd3e9725)) (k 7 25 0x142929127a99a4ea32675bc8f040a964a4ba8e2f8c23894258a7cbd05190a7e44a729989a9bab4525734ed3e1489a9d2c487534a122d4b7a9525e8aa20a6e999411bd5d2baa6cfca5d1ca09473725c9f57d794ccbd284b14b63a57cc59cc144fa3a62a4f1502754a308e29f92a665497a56c4531)) (k 7 24 0x43d39524974d4a6a223f95e4ba42389eac358c6f2ac4e56348d5133691d1e0a4153954cb7d1c638183354c31b2e3fade6b51e1e2a70f40d47568544ee348c24b9ad2f21d4b12e1eafa929f8da9aa66631fcad897cd561415224855a9c8ad99c0c8d129415228e9ea468b2c3479a737))))) (br 105 (br 97 (k 6 14 0x12b4b4529fc83524714652d5356d4fa8e9f8ce772a511294524fe93ae2a5a7c3ec654efb2bc9ca570503f20d52204a9245051655e96a9e409069fa5b472443f465112945f53c1d1d) (br 89 (k 7 20 0xba9aa76af28d7f19ca715c6d224e6429424c946c392a968fe9d92e5753344d255341f9fcce0de9aa6295444a51dca92855e4ed1c5f15f4b87a9894a5790b390998966f18caf34a6252cac2555ea7a2655ab4b6b029284e904a149499254891124ca724acc52b1468d9123394e50a9e4aa943692aad7d96d82a7c4965689a731d) (k 7 18 0x1074e4914cd4713d4a3a9462f8fe1fd5a4ae0a4190a970a62b86f294815c5354894f3ed31214a59ca321dc7f4188d56a9c53896318deb091b95a9e3d896a54632b4a52a4810df2b83a6aaf11a4e952448eaab))) (br 97 (br 131 (k 7 18 0x4b5114c52d2948125c7b1ac914c54e5a91e4590e25a419224fa66a723d31b69470866d2848b1d483a8a345b4918aa8252912a8a6282a225eaa451d2159e9aa0aa294a0a96a62be8eac526e948ea9690a2cb1a99a2319) (br 83 (k 7 18 0x2a2b1a94a94648d4b4bd13e54cfe7f1b64d8f5bca924b571eca33babe47854a34851542a9f44d0feaf91ecd0664893f2d4481990aafa6aa98b33927d312a632fb2bc20485284732a68e19d3515246a631b4b53e6692e5191ef5272b8c151d) (br 87 (k 4 8 0x2a5669697b11525314dcf5) (br 79 (k 7 17 0x7d8fa4cd7479052bed05ad8fe8d2146d1c52d474cd5b422a7d5748d204a951d1b4b5f682a84285f696a3a8297a832567d334875356a3aa5a8e9ea3c9124ad3248942409214651d4d48d20d4a8f16a50857444c6818369dc6b4ad11174a12248138a0a8e91b7a8cd4b6325fc6d46c83474bd1c4feb3) (k 6 16 0x1374144f17c533ec774bca588a0a7da5ab7bed05444a1599273b9465e9532b12b17cce59abf471813b952afa5e479025e9d47f14a2e91a3e8fe449423895654a4440ade628fe5ea0a54a0d1d))))) (br 87 (br 90 (k 5 12 0x4ae4aa7c3d054448395a47a35130432cdae9a3ba5651a2652a231952535) (br 98 (k 7 22 0x106a53190eb5a8eb9a725ea9a538dea98a605b635846f54d154c4bd15e56a7855d0229a751525c8b23c874e53146c43ab4bd599570f06759b0a7aac2978de1477318c6f584f59b8a31bd251ed2f2ae9e12a59aa6812934795c140bd2241b0a20656a3a825050555d2b4a52f24401cb5192a5eb130b351ca54c55a3792a4088153d474897b95c1d35) (k 5 17 0x4c55f4849dad69ca355f2cc719b93e97c14ad4ad1144c56c1d1d106828ba88aa535))) (br 89 (br 79 (k 7 17 0x8dcd5074150a6d0b28ca0a9d284ad444a513193aa69ca76b1a7e272a58ca568d84952d93cad6d29d4f1fcad1294fd8d9aa5aa8c6622a482f4951153e4a94a8293a9a17a222095a3ba427f17c94a6b198192d4c53b4652b83b347da0a8d90e35a223b842a0a889dd2b47487254e281ad63fa0ebd) (br 131 (k 6 19 0x5e9fcc54a94246c572254e4c96a398ee4b9624191b54d1c8f46463050a227f2d48f20d0e4b97a4c962ad0a53152d4c51e5e99b2b) (br 75 (k 7 15 0xbe37d3d254c58a5888f474646326a62a324c97a58cac47a229697a58ab51d20c31f5b54cde9ca569b82f29d02888cd29e9bac243aae92a7298b14472a68e58c3c5351547539185114b4b15690a41a6a408de7f) (br 83 (k 7 24 0x67214bd10473124cd2c4a12d4a326466a2551379611c5134853a508c228aaca32c49560c893f8ee06662ad68d8b615cfca31cc7f41953474645f23c2245952d5f5359a6294242962408952154d4fc412d4a12260b394744656a42a6e2999a3f916336368e97a9888f4fd511ea668e65aa4e8ea625ed6c8c862dd599c99529faa2bf90eabd4c3f9531b3784e94ac5444b53351d02152a2319225570f) (k 6 18 0x21cb12651d13256a4266a32a8c956949d3b27715484952154a829623348522d028ea235b1124ed394c52b49c5f6f0a5335564aa6e409627f))))) (k 7 22 0x314f52ba9caa29d8764fa6a4bc0c6294cb12de41a9254a6aadae6518368f25c8751c435aa5a27d7a3f9254b4ad48d392953562bed3311946c1d45489123878de7711a4ea7d0523d332b56a3f92a1dc871ec8b2953100f495411653f87a32a48f696c8cfb11a4e94a438de8323d332b58a588ad26294bed0521521475354cd115ea9c16516aba964299a5a9624157a48a3b13)))))) (br 138 (br 135 (br 149 (k 6 14 0x88d6d252e655d3b2b54d2151e98acc3453a509626ea7d5325c6b1bd31614a9a8946469026496225f51584a8aae56902afa4ab1d3d535358ac8abd23) (br 145 (k 0 0 0x0) (br 152 (k 7 14 0x5b1523ba3ab32de8eb3965a7abb575acd74dc2cca327cb51ecab2de8e2cca9574dd2dcc555e9e2d75d3447d2b6a2af04eb24a9b69ba85374912aca95757f2b58a6ba9ebd94f0a7a7566dd51d6e2ccd12bea33b) (br 151 (k 4 11 0x1a9487566b9a241ade3fb2f3727c73) (br 157 (k 6 14 0x16ea6c9d652151153c42abac9a9a632a47b20cd1594b557aa62eb5b52d5358c8748547475662e34d2b48b58cd195a5969abfaeab6a9f5129ebf8eebca3ab6a9753484a7b756f37) (k 7 17 0xa9add51584d15cc834448555c5b54b5454d2bcc555ca8dccd194c956559c2a49d2656647ad64091a58854a4353294811fccb90292ada9094ab3244aeaa2a316d5196a48ad7815bb66c7a96a9952b9acc8b5acb9a0c135732b4d162962a8a8d651ec544e258ad42049721c8b359ae58ad6b094614ea63fadd5e4a50b37)))))) (br 125 (br 79 (br 150 (k 6 16 0xa72b5352dc59987874d69e9298e9196e225229da96689865694753d5d98a3a7f127a3b1aa4aa230d5144461aa245adca3bfa6b5b1a25093656a3aab) (br 136 (k 6 14 0x16e55966b6a93255450715b57d4baeae65755115669a74a13747da4ca561aeb22beb0a236daa88fa53a92699066ecd4ad0c730c7b2b) (br 80 (k 6 13 0x56cdd2db4946c31ebaba9f4dd30cd31d692688c3a691b292b51d1275b54b92a925895a8ea9e83cec58b4d252b4c31e922358c6468e254aa32b) (k 7 21 0x1713448930d252d48d2b4a52a5515b4b741d31151bf96e83d6d3518e339a6598f65296e58a9683a6aa49fc91125b8956b6a0ea7a6293aa29a9255bd4f1f4ad474fe0713447a9d1d431a44c930ca94d47d1ba5b9a67f152aba49dd5f0d151d6d9894759c8b2952332692a589d3254f2d523345279dac29583fd24895966a4d63a85)))) (br 167 (br 149 (k 5 9 0x88a469aa9b492b52d55c6b2a2a4a6223e765d6ae55e5a69a8ec7) (br 86 (k 6 16 0x31d632d59348d5b54cd12ccc35094737374a8ac2b2b1a163956e5a95e561ae93268b4248902a6cb52709b31) (k 7 17 0x8b16e3a93a50a6e58a777115c42aac6b2a6c71fd711fc7549cb5445865494a508de588c5599a6224c51d531244508e26996a4e8de6e8ea772ac3facca95ba5aa8ac233abf235cd5b1ad833156b12ed316f532cd8f471662faa6956694c41bd3a5896a1ad36a998669967490ef5711a4ec456e428b12658ec9))) (br 175 (k 7 21 0x1472445d3749d1a261966b55944ad6d27692be935b29318ea14ad28f5d535232d48f6ed515956d584d12a4ad9ba4ea5aae18e599526998747174b11d565a487d34c9d2ccad474a395a84a5935204b52a4c724563a3a36a9a463a8dd95b2aa8b023e95b11) (br 71 (br 191 (k 6 18 0x1655b6760d8deb58969bab6c758ca71ec7f28c5092eb194e9bb0c9b48c122a144469639920525290ead444c959b0aa493630e46b7) (k 7 19 0x34448ca7619623996a4ea44c72c204d8d9b95298a4693ab42dd1693aaea58f24291a4e946c90cbadca35ce769499155e9a93c74cb9869ba4eab8d6a59532b0912b4c94766e88ae663962489bab720d2560d495ccab28e76546ae4d9255248529d8d5864e31d6555c9b28ca75252798937918c34dd4928e576f)) (br 63 (k 7 17 0x44549594a495ac9993372cb3149d234740a113491568ef37495315b9a2a4ae73b103512956d41cd156d1d2a5275a561a389d20f9134cb74949b59692199345ad96922a4953475751d3266225ad330cd12a4852f6c3dad9346c2ce8e54b4751524c99b9375249b4a64609aad92288ab5492c56b2a5070175094ad1a4a9893a54a9261922b748c8328e777f) (k 5 12 0xaea92a69a2b2ac298a469bd1c98a92c9474599472b)))))) (br 136 (br 149 (k 7 15 0x2c400f5f49546978de37646b54cc22c692144fa6c4da756a5691a40952af15a57b4c8f4490aa49ba5093ab0a126995e4f827e4ab089a9d634b12b54ab311a3aa4a23d2554a926987556a5a20d661529a9068f5895ec709797a5a5281baa46d32454ab4914b53e939665fc9753d4b48d33479bac3) (br 146 (k 7 18 0x25d4b2bec63fa929da4eb6a5a639865752f4ecc75b5275f52d64d3c8351c49d2d23c9f22d6e25ca56192d6395e549a6a70a8d3caf164c752e8e4784ba25492d4a5649524d893d3c9b4facc5256e6395293aa21b65a4da5ed7) (br 164 (br 154 (k 4 12 0x9b3f922b79ae9da7c64ee74f36acb6d2d47d) (br 153 (k 6 15 0x11b16e61ab66b936b4abb65325271a7231f425cab1bd5729d4b5ba4e91a2c6f6bd5b61d5d25c8314eb331d731ecc3bfa3c53a526b98ebbaba22d6a61ab664a4f6f) (k 7 18 0x3fd3c1cd6c7d2445b96a6390a6eaea3eb5c245922e2c6a94913687a5a942136b53e89a3a8b72aca15ccd320c9f51ca72cd5b2d4489f53a2ba83a84b120c8b23c9b35c9f2d47d6eca56730c6b56c5d22d91bf952c78d26395e8496a16a3be5c29dcc7d6b8d723d4b484dda7a0f3b))) (k 7 18 0x6356356c8358463806618aecdd8d6b1fe9eaf9a72f55c2cd6eb5ae6af8af699ada8d1d53073a78ea61c845752f54d73a790669ca4aea96b2b4a9696a94ccc09fadafea7adcc72e6aeab75130e5ab4cec4ed8699936699065989a6e8b730d4f1f4b516f5b3752da38b568d514bd5b2dd336b96d52d575bc9696a57962488bf4f30cd34cd5156d9335)))) (br 146 (k 0 0 0x0) (br 131 (br 87 (br 83 (k 6 12 0x99205311bc9d1ec8d2c4b59a96a1991a3e9623f936549168329e45a623f8be4d94291147295864196a4d916ad) (br 63 (k 6 15 0x2a3493749b5b4a89429da53735bc6f56cb8b1ab0cbc8b2a53729641a529b93a234c9294de0fc614389d234a14faccb71922e7375247d4c55a6e9361bd061ae5ed3) (k 7 18 0x12941d44e2b514c63204c91669b2a412e54d8c9f319aeb716e599ba95b4c699024e966a691a90a952d21531204a7a749b10a40d6d924595212fb8aba5493646d452155d3151d2d569374b4694bd474c535488b9afb514a48152d3195b1423ca1544d720d2b27c9b2d4fa27d3a4a5ba2065ab1))) (br 80 (k 7 21 0xab2b5531748d4dd2ba894ec758c912943ab0c9d29ab52c42058e9b4cc07159b5d3a4b8c6638971855a31d3e52844995852b49d1fd3348adc28ead274813a8ca6e91e4494e37522a90c32cc834cd2f4b55a538408ee7f1f4832a68e4be56d3) (br 157 (k 7 16 0x27455a6e41963715253110659cad6335c104735bab6419fc2145b55d4795a62b396e59898a249d1fd2d2ccb12dcddbfab69f1563199255a8e7f13a9f2a37f5996e2f9ba9bab611e89314b76195ba9d3cc55dd672c57f6cda358d4b35c7f4cc83a6863d6c638ef3752cb153c7fa8864d45655756753cab1fe632f) (br 150 (br 88 (k 2 2 0x8118485) (br 86 (k 6 14 0x1868e97a9a3c94ead89aa7c2459324d10c95ad5baea5e3c9a2a6a8f5116d16c9f56cc318c9b23d023b8f26892349) (k 7 23 0x5cd3320c8f2349f26cd322c770a8cc54d4d537b5a5c9b265924e8c76ba9699ac2a49164c65641ac61fd3322c9d20d4947840a750930c9b1953eb30b31ad335347558d2e4d9024f8eea481fd66d73243ba7d3a62897cccc31dd22b70831d47f2768e4793e489364587f1356e56c9122d336298ea7))) (k 7 16 0x13ea3abb3123648987350d647cac539865a936699929d1f4d131ca73795d52d514de9e324d126cb33f89147a6a51d656b48f5744d96e698fb291a647cdd4b0d269cad3526a8da8e7f3bd252f1675854f9a9479882c91634a9cd71d4811949d2c6ca6ea422a47f2c4d3324589929d374c31d69285))))) (br 132 (br 149 (k 7 14 0x29ea8a924195ab3294b157c3ab4d2f0eea58d65996aa49629693a9f15d4d65aa49224ed6a4f9235895297b1c4f96ab9a5ed716a4689aafb5151d4b584dd1355291aa9869599a64d9bb4f62902294b558b22af) (br 155 (br 87 (k 6 16 0x544f2ad1f4b1068a94a9619a6a52b55b3448b164a9629625d35c9d29d5328d6f29c8b46d7357c8f5b54b56d51b8a6a64d535ae8e10daf4f1664e932af95a518d6319625b986b5) (k 7 14 0x27a5ab6b1aa6a7a8eaf8b36b94f5d077a6eb462b453516d4b56e13c52a9cb12d47d344c7a39662c6b32c4c728cd3275234188153d4bb8aeea6aa677544b557cb1568b7584d11baa9544ad6bd242b52f545472d8d248aa69195a3f98e48952c32c72334c2b4fea68ceb30d33bd1d5328d7f56946d3ad6989bacda0a96a6aa3d3d6f3b)) (br 152 (k 7 13 0x1a48330cd32cd3b09d599866396e9f2ff6b2dda154d6653abe9792da7ab4af3665a57558eb6ab9562deb715d5b16aaf264ab2b69f1bd662d67f56d5f5457b4d69f472a25acb757c855ed35a786e95b6b4b55f2dc41ae763a39655255b99a5ed7) (k 7 18 0x53cb564d572cc69204c331cb7294a7ac5692bd5b0b5244af518eeb4d3430ebe1349b2c440962ad29c915856e29e58ab5532ac69214716983151caf628a3b14b135e6b2d07f54ad29a9a656ab662aa7330b3ae655ac71b4d5673b)))) (br 149 (k 6 17 0x13b18f57a66aba774d5848ecb457a5b31599625aa76568fa638ea4891e61923629425493b51ca127ebaa69af49) (br 164 (br 153 (k 4 11 0x22c915b8faad5ccc534ca714c6f11e9b) (br 152 (k 5 10 0x4eb146493641e74a929d6bbfa8e6bab6b1ab4b51f4568faaf93653aaeb198b6d) (k 7 15 0xb6ac69154431ebaa6a46a9d1c8f51a4641aa66196a63966b690ac9163b6b3aa69225b946d7062abcb52849d48962a58faa8ab469aa24f966b089b2cd4735ca758942618b15b98a1626531547624ab29cd7489895855a1227f3147754d8309aa715b47286db2d15e1925aabc8f5fd5330c31ade6e9184e952b3314c72b47d2448fa79975447d20d736bab73b))) (br 152 (k 7 16 0x31d5726d955b4ad5d569594af08b4796a9e428ee5b55e4d965a9a5e53eae62f05611511bd5b27cab1de8e2d4c3314b79da5e4daa6b095357e640bd4f5455e99e143b8de539364295e2dd5726e3a2b68ea9) (k 7 20 0x1815cd5f2245b47d11aaf1a4b69dd53324c5b8abf4d14262aa656abf2d2153b302b6a9eada9ab7abebfacc7d23c771ae41aef6354cc31124e98e5a932c959573ae95a224ad54cc55e573326e212356aa6ad932b196236db49d1d55351)))))))))) (br 98 (br 135 (br 149 (k 6 15 0xc1adf3b22c853d456cddbe99240a6e92a5d374e4bdaa962ae91aa9a9a649bd53e4a2c625aa66b15ca353cbd9490222c8f1bc5729a9290a5ea8d7354c83adabd23) (br 125 (k 6 12 0x1394bc834fc01e8eb59123e94a48a324e537aeaaa4baf4892c4dd1ad195bca4a7272a9a5ec3a36b1a829f9221469bab6a6a32b72aca94fe0725) (br 83 (br 145 (k 4 13 0x7aaad4b2a4911aca3b2aa29fa529290b4f) (k 7 21 0x1464b294811ac46e8e8c88636a524594a3f946b3098b45254649121cb11dc6b518b65490228d065055d5bd5563d3f55db398a4e9493f8ca4a47d6c7ad4d391b351afea9a323b91f37599bca691a8c9ea9295a359225891e4590e5713f7a89481198a129b9a498a6e45a048f21c954e4b15992211af51dc954e491504b151a4ab70b346d6b988aea74511d4851c5531f54b464b17aa4aab)) (br 155 (br 91 (k 7 19 0xb1aeaa8a9a0bf2ea5b269489e45ab63692e6b1fcb79629cac631a42ada76a9c0d4714d348ca528de3a90e48a8cbd1714a64aa3a72cbac29094d8c8a5568376bb3120479254a55c4b8c65219d812cee9d25c4bab5532557ab3) (k 7 14 0xc0b2ec79ad1b16d7351c2b5925292a5ea8c670648c2409626b31ad615aa5214b11e5464690e8f0c2c9a9ab58de31ed9a5e6328d6badae643851a1d1ba3a0c378c62749721c6b254770ad1fc77464434393a4292aa32b66492e4090a43a8e4ac6d5e5969a6495240a96bcaca90cec6f5cc872151eb3)) (br 89 (br 146 (k 5 10 0x2969d2ad672a51b25d47038d054aa89934f4e5193190e4e53146c8f5747fb9abc2dcab9fadf03) (k 7 17 0x41a82aea765bc8551535090dd5e90a7a95e19cc9224ad375a29097a40906389ba97254a90f54692a549024595aaf1028f216b611a40d6d5763ca91dc0baad7f5cc870224975b5353a0bc891fd2a438892556d1dc875195ab72b657d1e76215556cd414ed6f2aca3544c94a637310ada6a7e4490aaad6d739894a5ce729390e5b8596e8434aa5319)) (k 6 17 0xce4b922328e256a9435a0464a34b10a6928aa9cbd5555347122d255eede3f952aeb165698b81963344a9216b6ab3744ecf591ab6b7)))))) (br 87 (br 131 (br 149 (k 6 16 0xd69692a46b07510976195a0da76c18f7472c75b52d13545834a57755d675f55b3766ab0a6289a0a5d50553) (br 72 (k 7 16 0x27e9ba62538dea3986aa92b21414a38deb0aab2d4252906735374c49374b54b27e96a5eaad94c916e9ba274790a765961217cc334c6b5552d324c998669d1e6a828639895b325a955547255714d6534f) (br 100 (k 7 19 0x9d1f54f6448f2151b4fcb14c4ad234214fa28f4f55d1b10d4b469633526c8141416842db5314e9665696240805d3d1a4dcb5212629491f1325a1866316c814b9374a4534fd4b44c5b478fe10d531fd954d9575b) (k 7 19 0x4a5092f4f54154d20487544053756d20541b3aaeb0a6ea6a4298921b18c3ad93789aa76505f1acd1204872ce6a17e425555d94a768289525e625d28296a6e9da622acc329c9734e6a2349560cb31bea34f056ca25391a811e58d2cb4d51da907952936539535590ada4be129d9214fd552a58d4263220547988699ecc329c97282a6d6c87595194c5515565aad)))) (br 130 (br 149 (k 3 6 0x1415251320d3155d61) (br 163 (k 7 18 0x2a4bd2b45752c67204692a471848bac6a4aa5ac264accb12dc6f1ec094672a4951fd062ba349227751aaaa994eb5a36af84b93aad20c6f3249559cdc15c7b2b4a92054e648811bca9494c95996f4f0b1a63979cabaaba969f94f92c4cab) (k 7 17 0x53a0479534b10ee4dafa4ac4d614dd315348d9c93a53aaa832a54f2723c89bce4f54c49d4ec8f40a92aa9529106140a62a0ada4c65aad05d41a82588de9b96e07d371f4a74c55b51096a63374e962598e2c9))) (br 132 (br 178 (k 6 18 0xb352d1b5753b3742a5496949d504b798b1a9ad5408566aaabb2d2bb13465714bca994f354c55154d6151d3f5b4aed2555012a53446f59962488464df2d17549554d151e2739) (br 150 (k 5 14 0x26a89d3cc34dd674ecad2ac83554538dec0aaa5894f89504b72ae9eabad6418194de7347) (k 7 17 0x5057117d4bcb72ad3f2c69e29f2b5c6824895d98bd498c642b6a92ddbaa7aa2b6aba5698523651a9f2b20cb1a09372c571a495b636335512b37513244ad6e5412c6ba42ce418cdd4953d03174835ad57a391e4d9668c95d56d4721446b06d1afa1beb65e88751decb33369bacec1936d18f6979a74f17b49958bed248d57547215199c92b56d035ad3926cf52c6ab35))) (br 152 (k 0 0 0x0) (br 129 (br 163 (k 6 14 0x1653b35ae6b7a427b59cb72543592a428dea326a96aaa90aca9d952b3a0d5b252654e5614853553d6329f3b30e6e274a52a48d7a95a4dd06b32529ca7f13) (br 156 (k 6 15 0x8d30d3560c8f1ddaf11a3bcfc6b57d534bd3b15d928deb398b5b56f370fa4d91aaaad6b3d74795b5536564a96963510cbd554b535539bb52c29362355389b0729) (k 7 16 0x11e6e95596971275552deb73715b4ba6c5565a97a6f131713ba2647ca42dca392a922dca35365290a5a4e9623f8ca9a90a468fa40d6d3624a618fe2ea7e94a6e9da356653d374bd3f89b2519072258deb5aaa51936559660d664aab3726cb30c75b2ea0c2dd5b555195366e9daa29f84b1364bd6d195255120e5aad))) (k 5 15 0x2e2469068ca82b7ab62467eb5c85574acc90bd23696b6ca52f29e53c8d949072d)))))) (br 83 (br 156 (k 7 17 0x6f2bb675854f654d2b896256d25194dd1308f4fd1355535b2a6ea0cb42a35d5e54d594ada496b2c55d4fc911dece4da269ba8256963652faa6963515e65a9994f1dd3f59c8b2b4b7204975557b05345290a3244eecba329495a12e81245196a65afb) (br 86 (k 6 14 0x26f0541d273ed194842f8f63f8914249d5baa254a665188161956f50f65591a409865196ebd2d9026992ea389646986438ee519a24e87f3445721d232d) (br 65 (k 7 18 0x17a429bca5495214b53520563081beaa245a4a9aad63d5f652cfc3495240a0a48a4a8f1624394a6191e829169293782a968ca4a9490a7da376b1a2a54b535aa902234674fd0544c9d214571bcd328c531ecaba391c770a3478969fc5344d5728c7b0fe8e828df23) (br 72 (k 7 17 0xaea6e91c2527495354a4fb30cd115529e9aa6e9556e13354845131d6352d4753c4b839a26190282cb4a393f53cd384a524fdf6839dc25ad12a58658a9e378d358d134ccdd54d55839297d8fa8511635890a2c8f1ac5b899b39190e9aa8e99946f5) (k 7 18 0x8f34cfb1566990a6e9bca3089c25373ec9b28d054aadcc311a36aae3e902699862a90e42884b4495374b11bc6b34c7d0fe814b94d548a92f4fb518699f692a5258aacb71ac7b49cc328c4288e3d946b341ca54d563424d31ec19c4cc3186a3b29f75f1dc97214c7558eab98fe3e91a3586f295a63444125cb11f5463d831618c7414694252589d3c3d8851dc8d2047bb28b36386261cfccf47))))) (br 99 (br 86 (br 163 (k 5 13 0xab2ccfe43a3549206b71ad213c91a44aae97156832447b29eada7e48bed2b) (br 145 (k 4 7 0x5253720c5744c20bec82ccd2b) (br 64 (k 6 15 0x12d0238291246a42ae94b4da569b9f620896419135b96bd539195188c2548bfc16b63f9a61eb65226664b67295cc422cc63d90e699f40ad954f5c4a7d352f49d3b4fe4295a62699069c9f691) (k 7 19 0x1395b47d096c1c831ec8714cf2549f6598189e4a9479071f5095b5514e4bb6b2c4892453984a825ea0e939f6a7ab6b28aa52509969558ca9a0d6971b513195620597aacb2d425334e51290a621fc8b3ed22b7)))) (br 72 (k 6 13 0x40ca6459ea7d91a9b51ca6a06428b75b916fb5847dc1d2b3d493a3c7da56839687b22d47214fab137417c9b23dea6ea4ab290aa9) (br 149 (k 5 11 0x1bd2f4ec8f25c5e90a4192a4da5e9d91e92aa4425074ce5a42a4a953d4a937936b3) (br 163 (k 6 12 0x16e7f1ed5f5854f4c43facc851135bac2428ce9aa4a30bed3121483558871fc8359a546e97aa910697) (br 156 (k 6 16 0x4250316c19d3b53d294cd031068f414d24b54d53c634948519c8f4dacc42a5c89af60a9a9f6b6a5242a5a4b8ea5e8ca8c882a6ac47d12f89abeb7a765e8b34a69e4b896d74977d90aab) (k 7 14 0x8941d414849549cfb6656e25a42a4cb44da1422c8725d564d8ba7aaf54d0fb254ab96a0aa097a2eac4a915b338a6b5a6e918f64dd3356e5e2c4a92351e0c28c97a3d9a29525ca917d2f5525992c94a4afb1573526eaa83)))))) (br 91 (br 72 (br 59 (k 6 14 0x53cfb9192a98a9ea4a96aba722469d4e6ca61dbc2d986319fcad28c41e9ec3a7e3393f6184265a82a9a9d87e92d3c3b17d4747) (br 122 (k 6 14 0x1c4525363890e4bdbca344cad015459024686d4d5bc6d4da5e2f8e29895a4bd6c1188948d1323465459fc3fa123791347) (k 7 21 0x9691b655bd3b4dcc328d4725afb534810309f6954d4811fcc951cc396c1d2502ea58de25896a248d195612b52f7d9864ba6e162a394a89194ad1f67f0f6972560e2f9131a52512d292752747865aaa92b9a4e8292eafccd4b42535495390be430bc9abec8f48d3606d47031034dc8ea38fe0da7261a4627223ca53b55d2d4dd612b55b7da124cd3f4d4974244d95f23cb53127f3b51c7f30e0e5b))) (br 81 (k 7 15 0x651a44d606ab8d689112772c464cc357d0926c6b34844a6e8494d556264a8967f26e06254ee252695e949b7ce43d4d26192e425053d5031dcbe3f8de589d40953b9fd5b57e6e7730c6522c872246955df64d90389a9e82a6211a892c52d4149b44d494c5eac9) (br 75 (k 7 20 0x61a662db2467464892b49b4e52354d2f13356a6a33a464d913093ec839669380659aa6c0cdd351c4c914ca526c47c1c84cbe66929f64dcad5253529563ad82f8ce56a1225acca53ee8f030c6478ce4d86b1c4c956c6f40d16234892c52159883b2519484a52747b1d48b26c8f40bd4096ad194dd254753ecf2bd) (br 78 (k 7 16 0x359122589a3c8e22088a4a97a299fc770ab1dd4d4a521495673f1093f91a37a4a3da2690d3c0b279848aaa69ea4b50290a62ad0811dd479693182a9245889a6c8b4152551c771fd494de0608b81ca4694edf6c9) (k 7 16 0x2547740cbd534b1414c30b319c791d4d2988ee279a4775bcbd40c674cd363f91e0bab33ec8f4c455558b12248152ce4f51f6226a7a628d0bc8f225362a8fe58956c90fb9688923cb126d214fdea585215289b98859a9e5ea0e8ca26794c52d3d55d2c612ad))))) (br 75 (br 105 (k 6 14 0x1596299c1cd6cacfb2b48326c813ab06648ce489065687e55cbe2ac5d204fe774bd474acc920e5a2be3fcb483598ba46891255464d9ba3e93a2e29a8fa46c1d5685) (br 85 (k 7 14 0x1925f23c851fce29290a6e9524d909b78ce216b694d3d4713364a7219e068ca62b7ab68491a0f347174c92c48956accaf8de9993330d512065492a98a6637d1cea5983e91ed12069554c4aaa6a6acc51c6f55d538191e776484cd53849924d97c4d2c4b356c1c298de9c8aaca5254b4ea4bd5afb) (br 89 (k 7 21 0x792342d74f175394951a4da52358ce56c0c775bd093ec8319240aca818ce56906b785e58a66214dd5454917cad20cf5494c63ba3c870661696244a063d5071861890a2aa0e4d963031dd927d863419fd495c5374e55d46495375574a69e44a4a8389391e4b01c2f18d330b4ceaa90e3f9362f89541c8524a209162ac0c4b4b141d6f4147f4c5414a52ba78ba99aba44bd5926f) (k 6 17 0x47c0c7f324771573b916ad82451e45a8e97cde07034bd1b55d3756c8f4ad092448b4660e7d87d9fd214948b55c8f4cd06a52f43ecbd4652148d251ec8155d05418eaa6a0683922a9)))) (k 6 15 0x9d87f45a6aa39a63b952ab4acad18d4a588e23487e698de2599244a5654acc54a8e94a5a9a90259992c32444895a9691a428a530c81534772b487325664d962174a51fcb12b535559528f))))))) (br 88 (br 153 (br 91 (br 131 (k 7 16 0xe6b2aa247d25194d4c90da4e96a45a7e48a6a6b8d26ec442cc8f2b69b0314e4a93a56d34950d24095b5b5051151e7e4b936165514ed5552cd747891554d7979555454b51cdd9aa932d095445194e92e6394a5696aa1) (k 7 16 0x53a770940c458a64d882a6aaaa5a9bad88894ab7a122eab4c9213391bd6625b034d52f4e4b52a5116bd244ec14ad52d5f25f2981942b09ba15b4132469b752988aaa8c8b69224aa12ad2daa0b251935c4ad55499692d8ec4c0c3095954996a7234aa6a0a528cac2b484a4c244a5a31a3cc951d69272b3585190fed754e0737)) (br 105 (k 7 19 0x2928b16da90c988a9a50a3aaa95aa69ba4ac1ca1213494e51d4dd1948efe3d9fc9ca22509369494ab38c66ea26b9a6e3da475f2ae12250aa2568eaa4b1c9b21cc98392d51d11325491ee2658d559ba3b3f20e555494e47d5754d4d51d63b2eb39ba2fcbd3b) (br 99 (k 7 22 0x56cdea387e43a725ea6e174f647dfca3ad683a9a64a52aecfd6948c3d523a497b112aaa6cbc3d4855aca148d3f4a52d5a66eb0a235f47513111369124297a478ba3d50957e3a91aa48e95b54c976354b4ad396156940aa2084f52a5854fe2291c641eb6957ca9a68da41d7aaea5a41e22136568ecd48caaaa6a0a45a5e89a3b27) (k 6 16 0x7f23c4d92a318dd54c1d5f15544d0748d7aa71bb1905d3fa2289a56839074da4e2b4e69f9493fa6aa68da9ba3a2a91637a5d924ea3254acc06e9b2b52a9ca3a36903214a15a90253966d7)))) (br 163 (br 105 (br 131 (k 6 17 0x4d4c9309f6488d63d95a419563fcb54110ec9aaea9a7e3e93a3aa1457d3f2b5663ec440856e3ea84afcaca912aaf) (k 7 20 0x2369a942888d2c2ac294a4e9facc7d1bc6b161614ad88a76bfa4eaba7e15ab99fd4d4d53f14e5a04158d1b4faca9ca766529d611f692fb4292a9d93a4f922528f63e95a6ea6a93a525085d07f5b9664f9472d4ec7d7dd3caf0a12bd299cacaa486e93f1193a46536131316e52c53e5aa4bec7dced233f9062b89557ac337008a526e9f61d8e629a5ca32948337885285414a52d444dd1f53e31d5e89a472b)) (br 91 (br 89 (k 7 22 0x4b51d4a46f1748e8de9a8da9c9428492d474474de6d1850e950be2e8c52aa69022a8c260cceb1aa66ea3a848818ba2da227f54d5a1fc894f8874dc7387a5ca7294534a5369638e93e4749f968bea304d7aa9ea0a229b8b64b8ba6eaa40ed2d41d3e519110aa5292a9d8be89d3d1d0de4b8be5d27cfe20f2d1fd0f475134a4e69d) (br 81 (k 4 9 0xd43b4251329cda8ea24af2742763aa1) (br 57 (k 6 19 0x4b527555531854f244514e4a147535194b52a48904d27ca15265a54a6a2fc1c56a3a9ca131323a4f9125489a5a94256a9d0f) (k 7 23 0x16329cf64ba0e33d3caf4ff1248a2254aae32ac2369ba2994a13d5a5092e0fe6bcb56f5a56137565534a0c250f54505a794eb38f54ee6f234755b09f574874e98ea6ac69b85184a3a9c90929cb5153415344aac6a6ca51d0fea14e4f64e58957d093751160c7b504914fd5f134d441c9f2bca1a48959b9122be95135612854d5bcad43c9f7d856a75634fc672be2703)))) (br 84 (k 6 17 0x14d13595ada3fc452353d3740c85368a7a69ea49d3f44e3ac71023a90a4f90e3d94691a0ebd27441b744ae227a90a8ea76b3) (br 147 (k 7 14 0x13a64a3a50a7c951fcf529c550be2683fbd52b4750f4ba265943d514fcad1fd3944d3b0292f94e9f09c4ba7289a1d7ab310553a9a8190e8e81ed4e91dcd0317cfe378fe88dad5321d4955d3f4ed7f5987d95a26c7) (k 7 19 0x1667da5cd729d3f294912bc96c1535555114ed294fcf559a069b8f65783720e0e91896a6b111551d4dc612a2d74ec9148c96a36aaa224e95a8ea1ea33ec59aac41abd924a54d41509155a7a7f354b5394aa9a4b95a5590a50b268ea76b32b67dafe830b6a5b4956ed6bf8ce3da5303276a5a3a9aad63dcdc7d906d3c8d8e4fe267f))))) (br 148 (br 94 (k 6 13 0x7aa7c6920d2e57916519669b0cf230ff350b5acd351f53e919372715444c692cc874da4663cac14df69fa6f1d4e50f) (br 142 (k 6 15 0x18e4ad2cb5a6e9c9a6b994a2cc955cf324aababca6eb6a832d4e4a693a4d96651a856e25592fb4fc28caf1cd57504a75b9070f) (br 135 (k 5 11 0x36d35273766e39a32a0aeaa6a06b748cc915f2b) (br 122 (k 7 22 0x1ac7518499116b68aaba9662c9755119497134ab2bca315b22c972bca335d6e9b0ea6395e4b9466ba9c832cc64a169244932508579ae5392245adc4dd2e898d6bcb251b4a8b749ca7624418b756ec69fbeca39acb4b5a6ab18a88f54f4fd271557564a46519f4148be26a26ada7ea5861599ae9ba5a0d735b138525d374a9429d) (br 129 (k 7 17 0x3ed4149d2f5fd3f1361369f35c7f2856e5598e57a5f491493ecab20e7f074e44e56e37a92a9cdc4ac64b78b1aae96d7c59c9e9216e9bb68fb4189b3f55cab18d6b4b49f1fc835ed2f83aa254d2726d6d58eb6192b741c639b87f4b5378cd345352d35d4b2bd51a4aba9f88b83b52536323ed5152d4928d4d9ba7335) (br 131 (k 6 19 0xb32dd4f56d375053b514d4dd4fc2ce922c9929a8db4d08cbed8e4d8a49134f1947326d2f48a7e69154d72cd6d5b95e4f8616486b8889bd551b64d57325495466b2d) (k 7 21 0xd5223ea365990650a56a8adb4927d351068527e06d48a96ada9aa8cd57f5aca11d45563a461bb992546534d89aaa9275154328b6916044d5b5192cca11229f5bcb4c9292bd8aab6a262ca3247535cb5244af4db0a32d254faaa323ecbcb02eab334b54519154d74fcc95b65a3e9554fd5107b496a49fc64d79a9495458553c95464dd19daeb1a63cd65711))))))) (br 150 (br 122 (k 6 14 0x43912458d74eadc2eb248329d6b26d2b03135caf54ca722d6e49c974dc8354d924da56955547353d6e6b90e558fe418c6598348c48321c9b0f52a8295f490837d8c25794735) (br 154 (k 0 0 0x0) (br 182 (k 6 22 0x76378be269b5835852368553464894dcc92650541caf5945ad8e319a64ba725089aaa95e951f6bd06d155272bd5323f2a5088291d2541) (k 7 19 0x5545b8832ea566b93a64a559906e41d248b1d4fb1ccd34a93a438f64ad36519ae4454e56d063f9b43a91e652f41fa325b840c5b9baa64d8be95ad75d03f495682b697368aead35d2b1bcca2855e5ad7a53954325ad0f58d2655583a4e4bdf620b956b4833ed231347fa497a0ba9f23d0735d231d5494dc8381)))) (br 154 (k 6 15 0x88b1cb72d4a9295391ae9b92a9ca5661639365389b29d6a699467d0869b94e7d9b416363a4e519f4972dca97ad354916b4d8d2598aa9ba563fa7eaaa72bd) (br 140 (k 6 11 0x12ac6b0a97952b71f46396ab594a818d24d9b5852a4a75b93b4dc9b284a74ae474d44497a4ec694e9c8314e4a12bedb55) (k 7 20 0x3d49b9a6548da599469393653adcbd14981a969d95e87aa6b720cb534e6e54d0734e5e5ea564ee461ea3e906ad97a9196a83cde9b093246b9a6578c758cb73ecaed4d4f40c5bb4cb1af65e5398d09f25cc7154651d57aa9b1a3ebd64e2926496a639af556b42cd7f4254f4dd749db4d539584391c440fb5d5355382adaaaaca5e9a61953253b5ccb7aea4705a4a56939f739))))))) (br 148 (br 83 (br 135 (k 7 14 0x9b9f68ca848b2152752a6211a93a868eb35ac636a293a3266adb1116b295118ca3a468fe4aabc2366e2a2aaabe8dd1d6655a4e7da22bd14f1cca35988cacc4a8ee44a8c912d47327d420094ff02178aaa993b25466225751629a438fe179a45552a4696a439ba45cdcfb5eadc0ab3f6369ebda72a0a62af97a42aeb23) (br 131 (br 79 (k 7 14 0x55cc74d49688a8e26a88b1d4739dcc63d4d5f25b1358ca514d334a14692d8c8aab34fb3facc3e93529a5fd5f1d52241d6d315055131d1a4d632c314754c331d4a1376e64592d89ac6232aaa74a1598cd619f6b7) (br 72 (k 6 13 0x135444afaaa7eb1b1c2be6aafad44fe9e668fa368ee448ea3991ec34b5713d67e478fb3f953368ea3993f3ec9b4d4ee508de0ab349432d16d313d53526d2ab7) (k 7 19 0x2bc4496a9fa624a8e6a8a9e99cd49d334a117a5aa261f95e37a34899fc57caf53477285662bd8639b4c34d3f2d5331ce9a17ac34cc739689b4cd192269996aa88e6b746c2fa66a499a42b4ca3b0eaa750da429a688a6a5293626c8f5a97a618b531c7b22cbd57852a6e4d97a88a92b8abab556cc3226c6a88fa3690ac99bab52652d13c7330d3f1d4a134c7f2f68e83))) (br 125 (br 94 (k 6 18 0x1275455d26ca351ca13aa6ab2abaa5a3a4296ab9d7d1b22d634b413a4291696a3a89aad2712d639669552c8dd6ce250a7ca3ac651c75989865088bada6f3f) (br 90 (k 4 7 0x1673f2dc01a7c8f4e4a129b19) (k 7 19 0x42a7d1b28d5f19c1ecd292a62b68fa4b51357c7d2cdea48e328e87b4788ea32b6a6a4d92291cb593495324b51d5755f48cab34d1952542c72944665a929ea1bb4725d2321542a48488ee7aa329f2cd4a51b0c474f5519164793e1d51d4b48923d272cd7f23d5b44c6b1ec9612dea4587744a7c9b4e805224ab34d1926c9522d4a525115756323cab22c3b936519872d48a7227c913d4a34654d52542b7))) (br 156 (k 0 0 0x0) (br 136 (br 137 (k 5 16 0xc4d55716058533466d955d1f48d29f250b3aab4d6d05ba754faa9af2709aaaa4f2d46533) (k 7 18 0x3756d27cb31dd4f1c4bd33a5eadaa3a9624475595751f49d2f692f51a75d048d6c7f31caf4d8ee5e833a749135dea69a9f5514752696c8b4a919aeaaaa66693a9f51d2352c75634d713aa3d56a2ab95e1dd475459d374b70b9d76c6ced2d912a3552bd8d35e6a556da69c952d25a52d7556d859f8adaaed2a9e308b24fb74f5214cd1c56d4b66a4aaab19)) (k 6 13 0x9fa3d1d2a8e91e57c8f235661c473244a14f89b45adcd15bd3311d27d3a2ad165193241af44b64ebda324db1c8c94aaf)))))) (br 78 (br 91 (br 153 (k 7 19 0xbfc4c9722eaa895249f92e89a6c18cb352d13aa9429b92a4bc652f12d47ada44aaa8b5255326d3f4bcab25cc918e06a380ab464dd456f25b3f2074754c6ed25314a93f598b29223fa5463508a15ec1ca8a32a4c451d) (br 163 (br 75 (k 5 10 0x44bed3713f071a4f53351d4952a3997353d07474fb59e3413f4f59b7523) (k 7 21 0x44a9692a9f1326e6ba268395629ab70312a6ba06aba966ea5b231424aa4a8eaaed313e10c6b0fca11dcd30ac67449ba2255b44d4b3faccb692239966c69427db1e9395e37942b5d254106b6d56d7596a624dd13485318e91192aba44d5b57d3f2bd3740cd73d52da596a1a41bada969669fa9269d752555d316ee04525374857f44c7341ceea78839ddae2c93e1bc81aae969428d41d674d)) (br 63 (br 75 (k 4 7 0x7dc0d1d27cbd076b348c8f) (br 140 (k 4 14 0xa6acab6cb5715bd0f4bd035ad23545274fd31) (k 7 16 0x1135d56f2cca7a6e898ef4b5ad1d56d3112b5d4bd4981a2235a62839ba7d8fb5cd03164d328cb305a8922c774f93752541648f55b5274bd6b4c53f8ee0443e6e2fa7e4792a05ea1134af5252d3269e98a3a2848f2cd3f4c5237a8b323a87a5e8194d234c53f3b8a7a623bd54b34fe0e630965990fa793e28c7da9e91a26532ad7f20691a2cee3246f34cbd27cb34c60f4d))) (br 53 (k 7 20 0x15527c8d078b64392e36a963c92a2091e3b89b5bd6323ca357d275ce3a9188916d3efb2ccc902553f4f34e5e64ada554a53d469a494259c44d70694a8da5eaa6b98ee98839a5c4344d3eb795e29a8cd4d2d56c735cc5b58dae4b5114bcaf4c59307047d954d63c37acc591b48b9ba82988e6aba466ba230f) (br 173 (br 75 (k 5 13 0x1410ccab1cca14bc6691639a7c5f3d5071d51d3241059259a3a9b) (k 7 17 0x5b56bb8922a6c0caf375112848ec841228b4da9e509664f9eb4923a4f8f2bd27e950458fd12a4a7c8b374550bcb31a51d4797a508694a95e60d194756b4d95773096a449f324d7a787da5abca26b9aaab6c442fa96b7c0ca59baa1448734b4af534c94dc5318d635560e5244599ab991a60caf81ada915050735d4d475375d23a8791e579ae649128993731)) (br 183 (k 7 21 0xf5535554c51d374d32626ea1ea6ae64fbed5d25ca5a7d0f1bd1949d215c495554552249ba46a8aaa97a2e0698aba8e92e8f064aaa97aba5e92a8cc0d4f48ca3475f69b1734dd974945f22493aa69f93e379128b0de9b2555d28e0698b5c989169788b224952ad553246f26d2f57606a79556997b0708b6b9f68ea629ba9e58d4b46537374a154e1e4ba0eb3) (k 6 18 0x7da4ea7aaf49504894fcdd20e9f254b343cd720f812da92a260775791647a469e6e9666b94b1bcd39faae87aff5d2ea9f9ba91a1eaba4e89cc481aea969937329697a6319))))))) (br 94 (k 6 13 0x9b08d1fd6b5993641a5c7128c05ce2a592e8792a8e8851c68e66a068d43c7741c7f598aa8e2b388a569f28f3753ea288a9295a2644d2d535314dd0f20d1a8ea0e4ad1d4dabd23) (br 90 (k 7 19 0x59abc694c58112f491b54b285230af25d4a2a8fa36b5ad4c44fb0ee5998323caf2acb3819462a27722c6d2cd33889f69b1079f9564fa0eaba66a3abb0353edaaf8d2a8881a0e59579122be228d14b81a569f889abd03b58716e46927d81225653754a40e463762299c644f8556928ca1e9fc0dae8890f27) (br 87 (k 5 16 0x52a0e89a068e9c46151c7f13ed31e46926c8d1033455f1f5113f83f90677345514d9a6c928495) (k 7 18 0x95524d11fc9f56c254d183a5d0f35c3fa0e8da9e4b91e4663aa487f26c8f18c851ea89a9a92a7c97476d65454955c46a3aa6e353f4950f52c8505a89ab642a9687a4aa4a7e8e20ea693e92d450f23c855287f2248f18d2b465112141bd072ca9e8785947a428d254ab25cb1c6c975955551d415354929403cee4b9fc39234f29f474a16684a8fe52a3afb25d07285a6b3))))) (br 90 (k 7 19 0x1f53553c9719d7546c51cab49d394950f28d4154d135560640d39555815950b6d26ea7adf3f1a49719d4f4ad475451146e4a2dc4b9329fb0251c0cca8ab113692298892c0d514450f44cfb5d28459a0ea396e89a6e26d19819032cd476249925ca14652b26d1331d5192816dae4893651a4f039ab349a8c2d747526c8349d192bb354ac5b98eaf91693d5622b68315b48b16c8749c455090add) (br 91 (br 80 (k 4 10 0x4db0ab6a449b8fe8eb1c7325c3a6e91b5d) (br 122 (k 7 20 0x16689a0e9f35d3725c1ad131bd8e3f9033ed161cc6f22d314745d4da969b9414b49f26c31a5ab9cd5315188391eb5b326da8db44d60ea0cb52519c8b26d7526ecd4752ec92ac9a992116298ba7d8eea58dec951d31368ca3a8aa8e956baa444b6a297a26a9a6ebaa9613e6b99abcaeab3245034dd2344e8e2ce7e98a3a9528ea5) (br 136 (k 6 17 0x10358d2f4fd2334d532ad4b4cca322cfb44d2541d0e9189eb18be89946318f63b936879af55615815c55d22d33594d74fd0f4d5255d4d212e6d5b5229513f45aea51922a5) (br 129 (br 150 (k 6 19 0x48ab74758d3f4bd4156ca365d33544c71bcb31ed53afa96b1a7e9791f3715fa5a72a0c4cad8869a8d24dbec1f98719) (k 7 21 0x7328d8d22c910df3543d535053f4948f26c4d4914fc8b36b024d4d29f8fe4f8ba3b946258c66d49595605794a8aa06a9293e8b1dd4b5d5d41e53341d51a3a8297ac6a5a1e116a528e6e026c4acc59ab647aa7374bca5c4e4a8c8a558c8f4645f27d252aea326d279ab343ec924baa2aba3293a7213ecd31cc94e4972547592a668d)) (k 6 15 0x254631ec8b35cab50451d334fcb319d2a694e4772269f26d1d28c55d3cd226a3a178fe599364f9861f91e2abed57))))) (br 97 (k 7 20 0x4fc1d2321d2f23d39285110fa419a6aa8ea45a62929f6c926a9147403a7e4288d7aa6eb7abe95a622a90a93a5cab27f256491640d9a50a3ab31a281abe4b51149d194c51d5b5033353ea30469ba69c44853d5274656d40cb341ccd1c53e48a3aa5) (br 89 (br 135 (k 4 9 0xcd28ca146c951d49d1922d11) (br 142 (k 3 5 0x24e8ca4afb4fccd) (br 102 (k 6 20 0x9f096338967a8a6a99bd194a9314d90a3b9425291347a56185134f9170756d250a50465094a6f3f8ee9f8a32855726d274656343896928aec4d1952d414953f58d3e1e51f03) (k 7 22 0x2a2f56057f4951144d034e5794dd415d45444922d1328dea9ca4a99d45414dd254d5396656322cab1553f23e060c74cc8fa89b53546e22badb4a5284545034dca36491e459321fcd20372a1a7025294298d74850c91e555464fb4b98e2c9516b90a249169c942418d70f54dd4b446a2c92ac5920c4922c88a84693f86f4e55751e7e0878390ac934d13124a126d194f91f2d)))) (k 7 18 0x14750932378ea69c4c234f54653f4a8fa50ab6fb26a7a93e3e8ab0712a88a4689b5c4b54f9a8c689942979a6428fe3ea453128f1d2067741c8f16d3335d5b53c9534ca34c431aea267a826a9e6990a3a8ef070b31396a3ac9))))))) (br 83 (br 163 (br 135 (br 147 (k 6 19 0x48ccd2456b1cca3534204e651a9b5b2aa5ebec2d512abcc5555bcaadcc535c56d445255055353c9728d4d4e90e31a5edcd391bd615f5974c54d53ea2b3) (br 91 (k 7 17 0x102a8b028497b3719cab4fc189124fd6140ac2849bb312854f14292a4252cdd3a4386f204871fd52b34e4911535cd6b5364a56ac2a78b39894284a72732d458d31474fb5ea4a4489bc749d244775552150a22a31eaa0b1292b1a6ea9b23) (k 7 17 0x46cc58d4dc7a94257a624fc953910f1d2b67dad66e90a8d1c6628d8b5abcb354d1b4fcd19c8b390a228e952bd0772cca32b48934485469428888754ad44e521215314dd1d55566cd1eac9b7652a7e68a3692aaf23))) (br 87 (br 90 (k 5 10 0xd7214a121c8d1f61282a4a8897a56a0c3bc4ca3) (br 156 (k 4 10 0x2a2bd34cad30c42a9491154a134535) (br 167 (k 5 9 0x2a651af6489bd631ee6a88ab698b2eaf8fec312261b4c90a22b6a4b13) (k 7 17 0x4d505212839425495a43a4b51444dd61a9a4aae26b942599ea8891346d4b58d2155d11af906928418debd4456341cd1426a2326a88f6b1cc51b49521444c35485b4c56152d255aca329283a4b731ed3735d639a92d4c49d14c95244a959cc744d3749477186ad69d9409298a9aaaaa22fc1d8637824586ab94669c25070d8f634c62929af7b)))) (br 79 (br 105 (k 7 16 0x5b91241244a51f51d334c35853131c104c71f4a1929492851d4b53f5ad1b3f8b7294a11ccc74abed0908d599524ead61cc752556e66c4c4c5f684a2289a363eaaea494a66ab442a4e90a5ab599a619434f) (br 137 (k 7 16 0x4454131d6f64d8952d4d15566ad62056e3d5524898f210a92de7eab98e66ac6a6a3a90cc42ccb53448316cab31d579fa62a7c942456e3d99a42ce43391a488fe0f8f639adc5b2b53a5aade6b84896a46adac4a4a6691298a72a6966b79f98f27) (br 131 (k 6 17 0x1423358637841599573f20c586a290a125b95261ac7315750546c5b8733348557c8759ab648ac6634b737551619072d1659f8fb5b525514c54f374ab618fe4a97a4196a19d4f1fd6735) (br 125 (k 6 12 0x548c46720ce644a46c746c5aacca533ed3a3add9223ba6a1357aaa4a14e58d4b4ad8d93552b0c12d3a9ca6a4b5223d96ab7) (br 130 (k 5 13 0x2c35b938c7a8a7296dcc6f46cab52c5267e44a36a797ab3c8c5a90a54a0c5ba964c96a50912b3) (k 7 16 0x1636ed8b5554b46ccda46afa976755cbd09acfd9357e62a4a3a8dd6c3daa239ab659a369c94a9ad3c9f9731f5492f4b3234dd3353f52e6a1bcad1f51b2cc8930d4b938a54fc83634ab9198d2947d2d4cd574dd5540ceb655aa23b9665aa473f16c5948c5f33441244735b96a558f641a764a2dd232ce5b11)))))) (br 159 (br 131 (k 7 21 0x8d3d4bd599865b9222cc852349930d9a69cc4ad16daaafaadc251b52cdd285115342acc326533aa8fa3392259906335a65697b6eb1211a5eadcb320cad30ca93757ba6c855d0aaa93335ed6b3354b56d6e6897a4196661cb45951166a662acd148952699312f5064c6a335) (br 137 (k 6 17 0xab2cd1a298f666db55f22282a3ab995ad31fd270a7056f555624cd5752549ceea58ad55527336224e57a50a428e83a95a7f11c6f15a9299aaeaaea6ada849cc4eb36b3475eab7) (br 125 (k 7 25 0x30ef66996b5765c59a231b1ec444d32a4ab5464a96935ada4e55d2d98a242cd512966a93a92aea9a91a7250d84836cd4d5758b58d6d63a96a0ab6a4abeaaac242a36888c320e6a4ea5a9392291bd41fcd3276625aa7288a9a8da46ad) (k 7 21 0x7a8eadc87214a914cc713a639525094a29622469067f3343a888a4690b129c96ab7214d131d27a4ad62a64198e3ddfd394d5055ae62dda364464a66b5cc326a559a242a126392552561595315b51d4eadcc74245f34444ad48d3356624ab7234aba9949b18bfa365ec251158d49418336228d9fd875b)))) (br 167 (br 137 (k 6 14 0x27541214732cd554954d007755ad615355f5ba46b997a5698e69c9c0b5a4b12b731cd39baab0917b39) (br 136 (k 6 16 0x494a931d6b334bd1d5ea1ce4a569ba61aab2742419a4e9352192922569865eaab2d57490aa293ad696aab35) (k 7 19 0x2baad92255b0c7f34c7353414d6e619a25ecb4a9cc4b52cc96aa3352c6a69eb315bd6d5048516e56cb4a6ce49aa8a36aea6a1668d2a4735453568949505654d4ad5295d46eab0949d252929296655a82aeaa683a366992d50571524a10335146c50ad451ab4c6a8255a0e56af49a9c8a3244852d4731ec972acc724f530b73fdcca901259b4ed64251b34eab05))) (br 175 (br 55 (k 7 14 0x6b294cd35d85444ab9cab699a364ce228ea9622539595f6b31ad2d244b56b99a639567dc8cd141c5d642abb3282a9a9885f5ea922263a444855f4d12f613130a6b59a2a325a4a9524b51159af68ea729198ed3) (br 63 (k 7 24 0xdd2851d2a49a5299a88aaaa5ad6b39f6ada0e1eaa6a628d2851d899222840ce227d942811b5611a5a617d2d47441284cd25a692f546b720eab3441f7114754b44d6e6697a2752d7aa364c51d25d414b48d1847122539559a25960eb3246b8a9290a6a68a3a66b16aaad66b9f655ab6c70f598a4e9c8ddace5bccca528d5546d4952c51a36a48cea5d6e12c3) (k 7 18 0xa4b5d6746c4a8c34cd8b46d239b8a36b98baac256b2acb31eb111665593546d49554a95ed875b09ab0a72b58f6889224c646aabecbd9a8e2b0aaea4b02aaaa2989425496e1e8b25693566c1c48e42aeaaea4ac6a6a622d4bd2661242a3b13))) (br 63 (br 191 (br 131 (k 5 11 0x122548e63badcab2f4d146c830ce6697a5490e5bacd5b) (k 7 20 0xc4a5214c74c52330ca90b69550499574dd214adb1d2330c81968a9414cd5094a604a548ca949d095853388a24bd07363b266987e41a46619464888dab70949c972ad7a669558894aad11b52527b7ab6908894b5330e659a372711b28a5ac0d45212688eaa49d2dc49d3a508c2b33343da36bd44521aa89552bd40ed3720cbd2694a54a4248d392ad2d445258d96666a4e7729a96af68eab6d1)) (k 7 14 0x52d3949d3346cd352666488f68d9a606e926b98f0911b4cd23b3c44a13d55d5456e526363d95a63a22fb23a82a429aa6688aa36b29298b442dca1699a28d9062ad66bdc1c20ca14451d6995284a42938f713)) (k 6 13 0x2cd334c47b34499ad73748d5328c17599468d956b2af6a9a4688bec9990616bb34cc9d59c1c41eda92946939571308544946b0a0a84afe888a64d60ed3)))))))) (br 136 (k 6 18 0x34d3548c27e44cd5051d49db8abe899ea91545194b495484734fd7189aa6a494a9188944d5f63a3231ca9619235e92d6696aad0c29a8cd375272dcb54d523a48cd31e26d7) (br 131 (k 6 14 0x2f4b52a5192253a368d33a86f5a93654aa65e986254b5284c31cca92f56e4654b55066cb56e528e654845adca55c5125aa449f902a4a825b8b61fdeab78b75e96a52ab42dcf52d54948aa335) (k 7 20 0x29aa0c756558cad57cab25a8c936cf97aafdac7b294b09a6a89a29a857cda46aa669cc46b4a95ab730cadadab2a049fb454152416daf234d65a4d47d1d51d4b49d4289aaaa3d95ac730ca548dea0ad344feb1a7eadd352d1bd354757b090a926f5149d3957cd326d8e142af91af5599122b56a6189c9a6812a491224b51129ca849b5b83490a69ce49d4b58d4fe4705)))) (br 107 (br 90 (k 5 11 0xd2469664c9a3034ed5f4bd272064da271916ea1) (k 7 20 0x2351952d134dd1d3fa5abfabe4d90a50956164812aca52d71946d1d66acd2f23d23163c493b989baa5a5eb6a32a088f26c6f5247323547534b35054b9684592a8cabeaaa9697aa6a487ea0cb56f848b7d255557c95246b2abe9bc848d5748927ea6aa2a3a76a4a9691aa6a0853af9372d08b26c71aaade40c66064dd472a4815c56952d2f535418eadc0d72d26d315b9569791e4190a52a3ac9)) (br 71 (k 7 24 0x9723467256a51bc694740fc9b49c59348e25a9424fc614bd4b55d6f5249526cb384a33035752d484968f254c442aa853156831c4d074dc5c4b600cd288a2c223072d8f2129429548826a55924253b2851326d278eadd23) (br 91 (br 89 (k 6 17 0x98a245f25d3710239a048944c790dc8b444ab154a118cfe206299fc8b3349b444a19f896ad0e6b497a4da4e84aae8cc748d) (br 77 (k 6 16 0x2cb196556958c8d4bd1141434aba90a225595ab9a0aa5abf134c4aea5e908b2b7c0d69aa86e2050564916568a9a3288cfc3752c971fc1c37902a112183af51d) (k 7 14 0x648c996a62894654d474bd10557d2f299128ca3aa11a63d90e648ce399572d40c6124481374b5424730fcbe4452f57cd640d1d0fc8150ab46e9224bc6f4c4814450500bd54de45a5e3fa452a5a911449314bc971ec399224090e3d87e5f11397a6ea587eb79aca15688125a88ad282a9298a554d18d9307))) (k 6 15 0x964aca4196a4d91a5e9522f4ad344d3344719791a3f8c65e9530757d2eab4dd2b2228395a344fe46906b3))))))))))

set_option maxHeartbeats 0 in
private theorem part2 : ClosedState 117 238 (0x80000300400000000000000000000000000, 0x8243a080000000000000000000000000) :=
  (br 133 p2_0 (br 143 p2_1 p2_2))

set_option maxHeartbeats 0 in
private theorem part3 : ClosedState 117 238 (0x2000300010000000000000000000000000, 0x48243a480000000000000000000000000) :=
  (br 95 (br 129 (br 122 (br 148 (k 6 17 0x132b72ecb12946b27c50662a8a923e9624fc9c30d6e529623592e4fa4f2f0b15052ea581d5449f939a31f4fd752147920cbd3f53230d2e5daa230d4a48897998fa58a6b37) (k 7 19 0x5ca5ca32946f4dcab0a79f4b91c4a3504991d52e0bd5794a60b2aa8d74b11f66e55cd4d159c2654656ad65d8de4f95731116a094a8b305415453f2c47d2949b4cd2f9a9a24c84b10c7f245331bc7d26cd1504999887d4fabe9dc9cb28a4922ab1ac9b97a4e4f9770f)) (br 126 (br 143 (k 6 14 0x2e34f2f2ae95a99274389728b26c57bb93e4e8458fa4fcd55f4a70e51a5c1465ecd69e4ca8a4ea7f27045ca59364cc6a28da45a02992f4adae93a3acdc9ba4ed129367) (br 144 (k 6 12 0x30c9712f675754b4a539506beb495eb5a8694abaa0a9f4927cb3adc13e852956f5f4c39aa524ce92a0a7327) (k 7 19 0xb72746b27d4325d5f56d732829992244a723eb2a3698a195bf946a522cc52c4534bcb7ae87d9acdc2144fd5499b88369169faea4cd557a52912a7ae6bbade854fd75514a530455682b0cdd331f4c39a9454dc9f5c5334bd7f4fe524a67202d7117d62aaa4fa6739514c10f260cd49fa8299a5f29a4c9cd1))) (br 78 (k 0 0 0x0) (br 154 (k 7 17 0x49d3f12e588c67d26d2f1d4ab2834328cc54047f544758fa5288aa69498c994ed535547d2957727d2f93a669f92f27d6e24ea31f4532cca52dd2f50d299baf429f1f6d55530e4e97a66a1a222b8a34bc9f5b85b7365bca51f50d411f52f53e6ecd) (k 7 16 0x4ccc353d1197a02a1963909469d94a6199188a66b5aeb67042a8cb35cc9b4ed292960228d295d55b2f6628891f90c9c4a50193aba97a8687a4288adc4fd514ccbb2ce63370aea2cb728c6f6556b2d72754cc39884b8ee5bad6ca8de8b1f4c349e42999754fd3950d2f47e52c5))))) (br 104 (br 142 (k 7 17 0x9d932948ee9bbd48949c9ba7291505554ed794a53f4546b27dea28eb3a6e9da4ea38f91f0aa9acdc494849120da54fd5557a948b051a529f8ee99194a51f5274f44726cfebd282a9aceac9679fa6694aeeaf8585419dab2949dc296cabd1152bd463ed4c8b46d334fe6e2f64e2ae7a2bab1d94fd4fc9f49d3d6163e9d) (br 138 (br 82 (k 6 12 0x94abc9f18d531dd3326ca49b4851d5672160e87a9e3bd755318c759ba669393e28caf4a53327c752ae924da7535) (k 7 18 0x122b6abd4926d271d49f0fe93adea7a1e4bd3349d3723c94b3a2aa6299a863f957493b8526621fa8d2f1550a4d94b1ac7f83a9f315dc16ca48f57c94cdd3d5c51b0572f57a744c50a4191228abe599069891e31a1e45cf55e949022e897a0c41a8c8f49d6722d334e83b9069791731485295cd494d48f55936c5137979664daa6b6a4e9996798acaaea52a893ef5)) (br 126 (k 7 18 0xaf524a3912b9cf4a32753757cbd27e4cabc694cd431b45950a62af57d4d4751f60e3ba9e41d81244ab1d47da4a7b2105d4ea6a488fa4f9323a91327139a193645ace117395449d519599ea4e26aa3274759bae71f) (br 122 (k 6 13 0x26e42a7b1b51d1f49c992a67527cbb12245a6e51a5e9e93e28651d6d374fd3d8f8a51f49f1d64e5dcd56d0995eaa29e8ea4593628c9954573295331f4759393e5d8452f533544a51d66f29) (k 7 16 0x6b1d48327c43e8e8fa4f315b5291f53717fb2ae69da8647aee48c3e428f8ab948e228d311a4bd4cc7d1d64e4ecbd4e51f4fd655256b4be6ec52929b8832ac9b49cfa2694a0ee518d68b2149b022268b6978faa7a6428e52978aa3ea94755e93f35))))) (br 94 (br 153 (br 78 (k 6 15 0x2aa9fc854f57d2f4dd272da31d3cc5624a55054904d20e0eb8a7f6590a6ea883594b0afd0afd4d3d204672153f9b95693c7511) (br 69 (k 6 16 0xa1a22c8a8abba5221aac7ea223490262a529eadc6b18a3a8d63ea5241a5cb7a6c90a22a7a628ea0259abf672e44355880a64752ac5d5bcfc6309b1d56e31907271328da5337) (k 7 16 0x4dcb2a9f3f4c5271e4fe8da647d0fcb7204b32ac2e4715b46b4054b4450a5ba4e9b0a51ecfe628ea568d614d515154fa9833124ee9387b1f830a9eafa7b27484c54a51d1ac9b58cc603e9ba8a8893693d9d4f335512656624e5558cc54bc9b1d56e97))) (br 62 (k 6 15 0x31a3e4189a3ca3aab0af3faa63a98b071dd4749d372944189ca0c7552aa64d95e97097174cd10c9b359068ea640b52e8e892458ee33a9e9f) (br 76 (k 7 16 0x24e8fac6a7a5f354a5063c89e2eaf64f8ee22266cd521a3a764580d9175d5451b063355c4832bb459b82aadc6327d479f8aeca53513f1152c40a829fc85318382f20e5e6b121475291acc65b8433bace242b747c7b18d164d929295073d5315450114b3546d2748414a36855185928c5191690a0e93a5e9f8c4669165d419fc504a590aa28fa521ac41d94775044192e3596e3ba7d278ea229d) (br 82 (k 0 0 0x0) (br 69 (br 78 (k 6 17 0x31c85511dd1b6056b445554fcb74bc9fc9d374a487a369fa4e25906811434be42a8a52fd26e938ce4b8823ba82409071d) (k 7 19 0x9ba1e2fa4ec5127908b63b9d46b47441a528ea361fc04810fc8317c6b338f62384b5dc3f20e4e3ba8c0d697318fe218f63babc40acc4a64eae98a56a1e21add2f4fc94a4e8ea7e3588149c534fcc6978fe33a6c47d2f444e2568c5418fe8e8be172bba14791fc694a51d574ee1e481475295baac428d69f)) (k 7 19 0x12c854a5113f5393caba1a4b38d8cea34bcb75441733d5164280a22a89eaaea928d902ad1075153b4dd2942880cd5454dcf54a52e97abc909fa41a525baad3f08d8ba854a5113d51f4fd2f8392f47d3f546ce9396e9b09b4fd0a5ca8a7a8e23ca7c87aa662906b9a8680aa29796549d374bdfa8fa7ec2a52aea229d)))))) (br 89 (br 76 (k 6 12 0xd64bb0290ae6839227aa4efd3173726b074850f57922369767aa4ea50aa022771549bae299a0e6b20e2a485fa369eaad) (br 82 (k 6 15 0xab1291acb14293e83a6602536ae8ee694bb1751149c774491e559bcce3693b3ba0e4f8d6258ba2b956888d2222a2ca51d49d1b4059a144fd4d51d579eac3) (k 7 18 0x23a9fac46d2449f922319128095ea4bf50f4dc51bd4631e4891a47728c8b1bcda9f95e4d81fa5c692ec94abd3b2e861a7e4da4e852dc9146cb17e85d3f556c50a23f9ea5590a22976136855744d3d58241d014dca322c9126aa79469b90245ced5d4cc5526d12cd30ea8a36608b7999564795e20e4798a589573f4cd274dd155247f618809453f43c8890a409eaab0fd372bd16ad))) (br 155 (k 0 0 0x0) (br 79 (br 97 (k 5 20 0x49c9f8d23b823839463ba5e8d8721fafe8e86720c779da146544b3441a9501455493f483a8ef5) (k 7 15 0x28f3f4856b132974a5151328ac1d4922c9394a4d8fa25cf6b3a9225ed6274c125d1583d4c4859a8892e7aa6a274fa8e8851f49d1dcde8a91b27511668be851f55d2b465454f54c8391fa97aaa88a92205eb2758d1557516832024592e9386b4063aaaa0e215faa4a2a4194a13d66c7d5d4ec6552511454a59a9eaa3)) (br 82 (k 0 0 0x0) (br 69 (k 7 17 0x1dd771ac5325d294052f5cd5343c9b28c4565e808d28e99a2c33d4e64e9fa6b3b16b9fa668aa5e3a8fa9a8adcf4834bd9a93c442ca4bd155a489364ea4ea0aaa49d291225caadfa54d67266bfacea9a9f274f55d2ad438ad24a484515f51d3d3f50573b3972b5a860ada19126314d5d265954d5294b89d98a4ea8e4f1f06330d2e3ea3aaf) (k 6 14 0x23e4da0e4ba67651064b946809369fd145529217d49d690a3a883b2933988ada289ac53f8be629124792e4da4e3696e51a03350b2cec9b524af5f53a2bd5b1510a5693a4d96e5192eb9a024ce4f1d))))))))) (br 91 (br 129 (br 89 (k 7 20 0x1bd355549325c4a66e7a97a4d93230ee65692f2751c9f18a6f2649f24e62a5962a48fe568ab55d3352d492b4bd316e69c82a8fe5e8be3993249cd4ad9b92eb3c5d432fe8ba82a5a9262a8721062912a0aa3177ac3d11) (k 7 18 0xdeb52b4814841d662a4b367ea4229cc55727d4924cb19ac5d395ccaf52c9727e505ea90c3d11242525455751148422622a4a0258cd49d97aaf4348c5649554d3f8ba4e3aaca919762a689545555b4c52bd8d94a726553b26408d8a469327aca4b97e8994bd715b53b2bd5da292f1e4911bd290f2a32d448d3224cfcc550d732e25dabe6b37)) (br 89 (br 94 (k 7 16 0x7fb29ea90a34711e4ab514b9554ad0553fa1e9e93e8e8da1aa5cc515a4d94629e4fca4ad4753f7a98231b1d1a45d53d494a5514852a00b4f0c29f4fe6a1650f26c774fd8b17095515351754f017298d6c7a5c691ccad2acfe9fccc5dcfe1f95a2383e89a76a1a6612a94a7a32a6a7f4fe6e4b9565ccf54fd431e4b926c9549d1753d374061e8b09722d3f35a1e0c52699) (br 98 (k 6 16 0x11246a8c2ea5cad254ab2729323c4553787a66938ee46c5561505214e4ad8baca89a527e9414c53d2e535515394ecad2ac98c3d437a9172b5268b11a2529ca4255a6b1749d374592b3f) (br 122 (br 135 (k 5 18 0x2341be5d815448f4fe2e5f6924cb12a2cc5655053d50d114e49da7e518ee47a96a1a7b1d) (k 7 16 0x14f4a9864ba93292e513244c10cd448baa996227e6f4a8be89d3e524993fa0a9256a760de7326cfd28c4d25c934cc9cab47408fa8a8e60ada55d3c2ad55499a8912354b5d51323c955265256a3a1b4ad26c9484ea79864786d46d44378be2e8ee04d1a609324091e56a82a4c9e621619a986bfd3c4c91f31555492b51d44e7f17)) (k 7 13 0x1ba9f3b26d1123c7f4a487a4c9924e8891743c8f4fc9b44d114592e22c9f44c9b24cb155c97117118aab49aa2e5593c9f4044d514ab15445a9e952b67617d015953d4dcb2c3d134989543d1d49d13504ab24c8b88b34b89228ba2a08256cdc5f405451567655a9222e4ba7d375248b2ac8f26526fd)))) (br 94 (br 131 (k 7 18 0x136aac84c12b4af1fd2f27d114a493bd53513ab92ab3f175334af28d024695a4f8fe5c9ea9887f3049b2bc9c88e934bc9f4fe6b1713f4d926aa93a1ecfe45cc14a95b330979764fa7f354a849abd5528d274a5365692e4ea648ba522393a49a92558f64b889cfc2f49cc12752a368eab5) (br 137 (k 7 14 0x2b4a32bd3f27c7526c81234b50ad9fa930111723536569724c93e57afab2c844593ea89323f65e57a7e5aa6f4527e5e65e4b8ee2495e5c91a9fa2cb59c95558d53949325d5551d62ef507acfc972bcad8ba8b1d) (br 155 (k 6 14 0x1354587a994f4751549ea751722d463ca4699a7e2a9764a5354053f5a9234ea54309294ea665db1412cfe97832a98e687ab4af) (br 161 (k 6 15 0x1a52e4c8e291a2d512ecc12a24c9825f2744c916afae972beaa6b69eaa298ab585dad49d25c5348d4f98a7228a8b909330f55d1d) (k 7 17 0x1268bc3c1c6fe9a8bf2759c13c532751749cbc628d64ecfc1ca2ca3255551ed8a3a93a5693d2f8b54f9354ca661ad8b1ec754b8ee39956a5983331774c66aa2a9262a7a88c8c9d2be5e22ccd2b51108d275574c6522d7026293e2ea5a93a9ca2c7b5f55d4c67e5dcf49987840bf5954c62f4f))))) (br 139 (br 137 (k 6 15 0x24caf4e95a46a9666d04a4cfd33584328beabc6d52d576299a46ce49f23d2a19b0e379a655b1ecfa6e2aa7e55d5f1d2d42e3511dd8752d372ac954752f94a7e7ea92f5) (br 131 (br 122 (k 6 13 0x15f372555925c9f2045793623489256a3313054108d2c495a89220f55e62cd43693e978b62aa54ab1bcb154c9b2bea3290ad16cb961a963f92b3f) (k 7 19 0x9ba5e40abc8d56c751b49f0b530caf5651e4b90256d24a4cec57ae45360ca33f96a47a96b1ab6a9a9e2b6e24dcd353d6325d5b94b2a4a53e25458a9637aa6a793e9d13e4aad437a6eb1ab6a39d8b11bca352ca591a771c4b523c9b524b92b44e95a5a93638a7d5f1518a2d4c14fd333f4b931676699360c53baa27e926378fe4f972699464da355ea4cd430d339a93acd)) (br 155 (k 7 20 0x22a9aa3a8b52c53244c12d53924c95274475356ad39b99cc49cccbdaaa57b169faa65455594adaa58af4bc534ecf5555fa4e826a925795b8d4ec555535e4d365d675be76b6953a4a9e94d2c29e955191e6f2e2a9cce2a12aac99aa31ccad0ab5330c8f62cd3127734fc4eabd334e63a1eaa3a8d1534dfa46ac239916ae9a6b6d3d8b5cc9323cb5524c51872f092af1ea69cfe6a77) (k 6 16 0x56ab68b1e4974593e3ba963c95ac314c5b234c12bc9d2ac9511598a6ab1b1e979319faaea58f54c527485354bd3fa4894b0a9793e4a62a2466a4a95a57d24cda7a669b)))) (br 144 (k 7 24 0x18646a6a94a82b98da7ea7aa993f0744c8b09f83986a093a9e8f22a93a55926aa91e34a8e4895a4f97269c1c8b1573d30e2a89a3b11043e2aaea034f44d43459564bd8aa2972222a1aaab5a827eababe9268b30d5a1291d6669195a45a4f154fd7d4a93f490c324ca344cb91168d6293222a9f3148f4e84c62a9956a3aaf18b3b) (br 79 (k 6 14 0x448b656a4ea9c1c9b58d0f0627e98723254d324e4aa763d48f2d5153f501524b936a024497660926978869fa560e0695a9ea669cc934dcd51d1414ca9698a3b13) (k 7 15 0x132a1ae65aa5e9f9b475132919565a9268f445336994634d32489764989734c9199933629829f91124d2f5248f2456a55c1c3b9ea60946628d249a6c2a2f583a7e4d84da7eb0bd4b54ed33938d29782cf515753f99aa65a8bb51a8f078892691b3411e9925c692c66e80a22999571d))))))) (br 87 (br 139 (br 142 (k 7 16 0x56c4547256a2a9da6a44acc1f23eb64ecc5391dc5b48326c8b17e7298a76162a0a258d344bd26d599a9ea039479124d97a338ee83564ab34e7e169b1ab33f28d4b4e4d3abc7cab346aea5ada29642b9aaaac97594b26b5ac24fe622fa25794a48d674c11849b204bd344ad2c673135a4c1234491f6ba42a52bca62aa95a4e9314fd4b688d15e868dd67337) (br 138 (br 155 (k 6 12 0x16b894bd315a48d263352b46288b9ab1569544f546814aa247a5eb99dd3a68a9223c793454927499215552055b711492f8ad87a6aaa9078b) (k 7 17 0x1fcdead93ece956839263f94aa8bf54b2c456d36aaaea83b264fa742e3072c6925269e5c91a90cec46e925189da34b9b1241ab566157470de42cee0e07fada3549674ad91e4fa0eb99a69d2e4aeab69f3110221459a9692c5a8eaeac604ca334cb922d63a78a3ab6328c640ab2b18fe4d93f312b6a5936ab8b326ee6b19a65c9634f22d1b352622ab3b204b94852934d3183a6aabb1623c9b2e69f2f)) (br 122 (br 152 (k 7 13 0x544bd28c932248d16347d6ba8a82aaa8eb9946832ba5ea6a4890a27c89469f48d264851fc892c6a9a838b28d362a29fa8eb1947358fa5f5b1692cd5d4feb6978ee478b31646f175352f529a79735ad6383aa74908d62a9eb49264d555344bd20f1694aa337) (br 86 (k 0 0 0x0) (br 135 (k 0 0 0x0) (br 154 (k 7 21 0x14f5249751d5b2cc479a2a49664fa524993656d129ba14b9ab68f912b1926419365c8894f916598de2a8762d9124b9fab9dc4b6d0481d85592c5512e43ba2d37a7a345451259d7418649a52d13148140eb64591ea48ee11646a92a8ab64bb0c939b936419f459946419a25c8fa4c93e559362d89749a6ebd) (k 6 15 0x9fd2477166b191f4f2251f106a52f47d1dc7f44d4b23cb12153fa49719bdd411741a8b0eafa068fa6e2e31f5d5572cd5353c8f4dd5f525639fdb48da9755))))) (br 126 (br 155 (k 6 17 0x1b98297a9eadca46951cd16253546cb95558106e50526afaf26895a4493a15d83a36933452f23c77c9aab8b4ed51) (br 137 (k 6 12 0x15557c69d4aea47916bead24694a24d056b2e2a091212f44ad57911235b3a37966a5559a2488d244a5e59902c5beaa650559484b154eab39) (br 143 (k 7 19 0x89aeb14a5093544b12256a4b9dd5f344814ec8f12c892f49322c83106a3628ca08362ad24491a51df54b3913f1ac8f3b86326e9eda92651abe46ab69784da8d571749f1dc7da4ca4a4a8ed4abaac90664c9b3447753ca323c2a9fea25295b5265222ca323d691349f21442ae4a55888356c7d40d4753cd328d1335) (k 7 18 0x4e4c1484a540c7f09b94ad29faee5ca8eab847ad66a97a7656d6c4a6baa3ae24eaaebea5ea8a769caea2e7515ad2928cd351e6b4f18a4d906aa962a094953d2f5748356cb9af76161e764cab2a7ab6aad4466eb6a3aaaa78fa891464faa2aa972b12f66ab683f8e24d8beb5aa76d4d45197aa8d6c8307f3bab651aa6488bf49948a78feb597d7d0859aa8e97a7e5ed6ca52da8318ab95264307)))) (br 94 (k 6 12 0x524c555ca30b520b26689471f1dcb32ce52b0a8ea4a6297a7ea5a77070b328d5752cb9524822dd3c81a529fac2a5aa337) (k 7 21 0x5591eb5a936d4dc8b0d6611c55b242b926c8324d570776292ea893e459124d8a5b447740e52b511247972819265191641936599619ca0e59c84694fc6f58c9b40ca32d6d30beb94bc8ba7a960e53151c835866e0f6ae40cb352d3722c5f48964c9346d7351f16a8b4a9bcc4b92c56a4a53e8d0b322c9f46aaa06cb390a92a5)))))) (br 131 (br 144 (k 7 24 0x50d4752d754fca51852f2ac85344b308ebd2e54120c24e6a52a826897afd554ad26a7e95a41aba62aab3d27a186812f4a791e698de309873d4bd8a346aa4c87d5d6b649a8ea0ad2a9a5e559fa41a96814c53d2e426aa6bd2651127e6ab2888aca9aaacad2652950e2a5f06aa0aba80889344bd7e9864e95a4d5559e84eb44b94f62b7d) (br 94 (k 7 20 0x16547d474bd4109b4091a3c8fa5a92e4cca54b44caeaa649c445754f94b46a497240452d0d532cd474de7e4cab69db46c8a869b98a51b4408ad565166992e5418da5e88a9735054cc641a6c41a7c9727288a5e933e84fa4c831a53b2756b3d0522369926c832d595295019aa5ebc93a62a722649d17cc594a26fd) (br 104 (k 7 18 0x12944d655b4bba24631ac8f52d4a23d8a408be5d92f4c57f5b5370c69ba62a8ca444e6294a6f530bb9da8e8d91ea590a9bd253ab884eea6ae90a97cc51b56c551f4e457549aab2aa89651c57d44d554de724eaa6a0bf420d4923d3f4ddea5a9532d49f20cf5948938f932a5a5e4dd4930c9327c83112855945192641a6eb50ef2f112b4aa3152edfb35) (k 7 22 0x94a0d5344cc3129618c65c932a9a26f50fa46a529da9e518c28a93220ca35a885264835b5864ed4b350296829aa9e47cecc37e9ea9ca623098a4c4c311a5ca92a3a62a594aaae6d8154d6a31af24795a23d4961cee2a056224d5432ec0b5015058a5d8d6a89129ba921224da029ba2a2ca7e4fa148f0de8d544895adc4610a4d3cde489fc135fac1948fd2628da025da223d554f54ca26b3)))) (br 135 (br 129 (k 5 20 0x2c238afab191aadab2b5946bfbd63e4bd369dadb3125f212cd2927511) (br 89 (k 7 17 0x1bd372d44c4b922c9342976a296a412e5452248f24c8b244d11166885aa490aa296a48ca4690773162cf499171a394a9b81fcdd4594aaf1500998bd41ac8fadb22989431bd2ed1afe45aee28a9922d3d344a29be6f1d) (k 7 20 0x1a23463a4cd5d21252909ea8e8d638a5c5acc57327d2f17a9091618aa1cf4a51acf51a245b471d318c534468a429f26da322d471f08ea6d714ed2f3d4b94c4974846f4f9168aaa6930093bae21578eae27756d46948d242ab2b6b2ab29eab8b44c551d8925cb92b6a6b992635cdc47cee25c994754190a62979a39ba7eb99268f))) (br 89 (k 0 0 0x0) (br 155 (br 169 (k 0 0 0x0) (br 129 (k 5 9 0xf54bebab6abf594a48b525fab8941a2d0499294fd1258aa8932bd4a410d163197ab59ac7d3b) (k 7 20 0x47529524499f4a2a7a94a3a9a9ea584ada1ae63baee28d068b15a9944c8ea524ea26a0cfc5cad6a1a272f53cb511eafa92a5ae21d8d28d9fa8ed7d5752d471bd3b56ef65c6e62e3a323c3b5cd163f53d5c5294e51d52d3b0d2b8dcd572ec8b3b91d4d6864762634c5f2f51356d3d9f89dae294aaa8aaaed327a11ca58a8ce9ab0c5c62a9a9dcbd2534344e5ed1))) (br 143 (br 171 (k 7 18 0x8358cab2d4995449b19d130fa41946498832e4992aca35aa3a52cd480a6a62a86a4a6aa4a7cab0cc6360c6753d631dd433e849a7c692756a5cc932b5328983eaacad505131ad9b306b1ad6832667ebd038d756556d497e94617cfd1a55124d495967aa094a0bed35cc35866a4d0c9328d3d9a94b4fd7f5ec77283134f63ad1) (br 75 (br 129 (k 7 19 0x2ba3bb15512b4b126c8920d5b19e72fd2650125f2961ccb9ea46ab6b693b315043dab6458aebf4c5234a3af529a182f563a291b4f5a4a1d048957428a0d499794b3501225926ad92f27d295444b41aef6b) (k 7 18 0x9318c8d2d4a515f46c9f56d771ed1606634d756b2ec9d418ae9f41ba2c674988dcd5294747d4c96a51e26bd23c0251362926b2a8a449064e936be86293689d04fd5e8854f94a4ca3647aba5295a469faa0b0e3d98c7d265732249344d1721)) (br 163 (k 7 18 0x419eab95ccd32942ba3b5d1ec671dcfab9a9e4c946a1a265aaf44f95aa297a8989f1dcd350ca3aeacabe93d316824ed33210d34754bbfa6290a6a0cab4bf53554531296921bd4b34d7badae6a186de72fd47626d1296c3a42265a28eaba9ea6a8da765ead6b1cfc0df9ac8d546beb9b365590644ce5fa809323d662a08a3314895cc62aaca5234a8af45c956ae9765ea666b03) (k 6 14 0x20ca7a04ad2757d264ae916cdae64196a4e932bd5cd01ae972469060eeba42b1441a253f5a9464e95a5448b3d49d2e4ad4853303474d30922e29aab25ebf5294f69256b0eb9a3ad1)))) (k 7 18 0x24c9712e468d6a2abeaea5c99274ad52d1181aae199a64fd3d7f51c81a42225214d51541a9e57d292b5495455d444f51515e87e28896832ad3d454c32652e0897e97a46c85154f68f4328215a7eb469f9f98a949476891698a2b13))))))) (br 135 (br 71 (br 93 (k 5 12 0x48c4f4f547d2f688819f9dd1d0d33725c931bd3f1a55f24d8a889324a9ea8e982b3) (k 7 19 0x2528aab68e8fe474912d49551b441dd464f5318aab6489368ec8431a8226946379323ea5e8ea5c8aa3b1724c9ea82ae8a54053194a6e51575235312b64e268d28d9268b89dd74ad5d567594a8aeb312355716a98cf44eeba31aaeba91a56a7b3724e2a515413051b4fcad49c3fa4ae62593e3791a4a9269e93244cc5397a8506764295a4ba8a6087f374c498bd495444938eacc9d)) (br 79 (k 7 18 0x1dd7681d3d171ed2f24d2712759d27a09733d4c57366a5293a8aa4c046b53cbb5a92a529a24ca2e12a89505655245f1dd3d2eca0a369fa7b114e5ea157a892242aeb490a3c491b3116b3d8a88aa52aea369fac29cc5cbb504d11ea68b2f3d55ca58eacc7a97a6693a458389726892b8b3bb4e3d4f65aa3606d361d828e2351a7691ae6499dc3b26d76938d71f) (br 89 (k 7 17 0x22d212097298922c5334b9c6d5f1c48b94a4ea18d298ad424ecdbaabb455449945ca48afd26aea2a2255e7a45951a1c54a0932819162f5516145920549566eaaec5caea648b504bb98a7a9cbd44dd45a0a62aea2a7a92a12b474dd1549d5355e2f1d) (k 6 22 0xf52aa5e9e8f2bd4848fa6e9d2651d17280a7298a3ab3a428d946379327a96a1f4a4aba308d2b52e67a3f98a909013e94a5063abd254f51bd3653d6322cf527606ab4548ec5c6b)))) (br 131 (br 79 (br 97 (k 7 16 0x5192e3e9565dcd555166388de2d8d29f85999c434fcc10931b9aad52107d4bcfd57d635a8be8505c96693485677e976a520235a4242ab4891351955d295128897680b3415735295120528c6b5b54156cbf906b6a25791862e0e2b51f48933497524b32ae524a622235a22b57216a52ca576f502dc6d06489125592e518ad2f88d2b5722257715) (br 93 (k 7 17 0x59a826093a5ea72b19a29eaae57d6316c812ac739f92f290767ea7b511f479504a3264ab18c3b26cc19aa7f1f1272f13a4fd2a6694b210fa97ae260aa2ab9ea98a7f13052c5998a529d3f52f2cda29ea6a485134c94b15) (br 89 (br 102 (k 5 9 0x29e3fa266f184b94f4834040f49552d351a51135a4eb5) (br 158 (k 5 13 0x1fa85405312e55d48511236bd4fd152b4910932b662889ea24d221e8d25c956b5) (br 138 (k 6 15 0x85254ad2352a49922b68935a8f2429566895a4ccc42d6772713b3f6a641aae25c852ac81184912c69268ca424c848b8435a8c24ca92688852d49325dfb35) (k 7 21 0x1de628d1a4ab4454f0f433a5290a2ea78fe3c9a29f94a889724caf46fa8a826890a559324487241a4e5e951524859a8b2cc5419cada5c8bd2d4994fe2258a2612a8d524bd2ae52f523651aa2ae9324b9564ed4b2449963d554fd4f49cb9224b1133019a93f49e721374961d3f244c12ac9994a2612642fd)))) (k 7 17 0xad936ab973154fcbd4d4c133444bd4254ad25d6298a424299a4e9a2389cc809637323d1b2c5511a5315aaae4493a9092a7aa2a688611fc8927515b9a0c8aa962f91e274bd214b523eb67e82fc7f16484d145c5f51d06a325e7aa2a98a2313)))) (br 71 (br 158 (k 6 18 0x292ab28d0120c8d2b5151fa8a956b2a768894994a369895a315a99092948531afdf55552d5f30d6749d2144537525511b48d2b67eb32752f) (br 126 (br 89 (k 7 14 0x912948d2d44bd446195ab3cfcd344cbb030cd5155ca52a49761fcab2d4bb41a26f548410d374895a113354a501485418d8962acf299cd5014dd415555f1ccd144d4969a14c118289a923290a389729c8da3f976908f293) (k 6 17 0x10aa4aad2753ca3234ad0f29710c6b3b8be58ab65c92660a769f9061f4f517515314124ce5c8f23f94642a7e775593b1701d906d3569124c92242a6e4e96a2d4912643b9268fa7576d1)) (br 154 (k 7 20 0x3594699d44911e52f5253f26ed1304812c42947f9fa3649982409e55d46d013451122e8daba9720c99294b52233f24cc146acc6092146d11225514a4914dd4945495345661666f59c8924cd130d4a24d323ab4c4c8f24492240a4262a7e608ea61aecab222488da4c8fe3c8794b902809725898224d2a126b53d4b1204c3264c15d936908ae9eaa5aaca5445a67d) (br 138 (k 7 15 0x3fab55d634d316a529a618aa31d499254bb2d52f368b2cc4a52157156849aec6f214a54eb448d6294aba9a2409623c95a4c5294cd3759ded8359d6324d5b55c9bcec8351a964d856cecaeccd5b57d7d52d2f4a5564ec5c58e668b855ccd2949cb3a4ab6bea5f21) (k 6 20 0x4a912d11dc75146634c559936634c5558eb1747d272ed1746c83525334bd3f265865a8fe2e92a29f6d2551352566589365d8813e957291869faea46abb11))))) (br 89 (br 63 (k 6 13 0x3ca6aa387e9495511544f528e56a9259d7a888ada8ccc95334569269a8d24d57a2159a4a9474a535237337ac5c7e842cd5492555f7aaba3499a0f34f8889c862531c5266f) (k 7 21 0xd246ad4532ce99334c3126af880cd4894850aa8a9211a98a7a93262855256a8886b24c614690244cd46d1a4ab2d5314f55f44c42d255d7a9534cd315953d4dd270069e49b1cc3f29a628a8ce49a6e55cd5216282262ea496299bd521063111a6853152a214f52e44d48d7a8e2950fc6927b11405212ad9a6f)) (br 94 (k 7 18 0x1fc9a9844a9367d28c2eace25926b50c22994649abead8c6a9a2e17e6a428b298a7a88a3eb922ead22e9527a499ea8baf6ab9f4f25a94345d5518cf544cfd55cb5ba83f17d1744c931fc954e82f8daac99) (br 74 (k 6 14 0x11a3e8d335574cd2b4f51331d4ad28e37a5f172d62a9c8fa668673788e3ea5ecd46d33315152c4899aaac14c5f47c831d4a318e6aaf93abb) (k 7 18 0x1fa5dac71f2fa855248345499334c328c8d089315567a99a1d5464191503147cfe66aae98ab5354a4a4a267aa66b99492e4894a54f28c9b3f8a4cd4ad5a49d4c5214e5155ed4f97d054f175511d4cd2d4a528cad2752f524f58faac2fa5e5c935ab92641ae6a4b0cef17)))))) (br 161 (k 0 0 0x0) (br 139 (br 71 (k 7 22 0xe852a6a9c9fa5cad5263b9129facc8b1ac1a6962390a598695892a2b4891dd562dd3c599167a8d698c4c5692a3b96b1f0619f5614dc690a528c8161a661fd669bbf44d58aa88d6588ab3a8fd4d8b356c56924cc4acd557505292348950535a8ad23f47f62e4eaeac6baa362562a5595a4d4751bd612d4c522662358524ee45b0e5f4f2e29aa52988f251cdd137a89bbd63a272fd5753528d1d8fa5c9d) (br 79 (br 143 (k 6 14 0x2d4f504ea555dab9163fb4a9d9eb1d4847e96a6697b35227394bd494c48934494a5551c2a42474954a4894849d528cd9ab4c6b) (br 137 (k 5 8 0xb32c493305272422acd39c81d9fc74b5151a4956979628ebd531) (k 7 18 0x1491fd4f2f4fd334474fd9da829f99a224b14fcbd5466a506520d65892b354569e17356e76a7c9d5d182ada94953449b184b1306a3294fd411297ea7f214e459e2aa89824a8f55e8becbb1694ab6a796335a48c9d44cd254892369fa921265e8d62e88a952d45aa347711a83a89352546d20c8d28d12f51ea949a69fa731d036a548d2449b7a8ee1066d17d0a5a8b5255271598acc9d))) (br 143 (k 6 15 0x7ecd4b1a6a81ce5495055d274b90abcd5292b4fd5249d22e0689cbc9a9fa8ea8cb922d2f59d494dd47628eaa894a11262aaca52c66a988ad8eb4d6b) (br 137 (k 5 11 0x4ccabaa6a7ac37da497b395cc5254f22d6b59a6697a6ef51474e46722d5b4853737c7531) (br 77 (k 5 8 0xa8c0d534e4fd474f54cc7a8ee428ab3f91a3192740d4f1dcdeb3) (k 7 16 0x22428d333ba3a9cb0d031bd5f2f45851d989fa81aa694a829b9039c866a929321529498e62e956bd1a47740c891264a91335475314a48d8d87e3b946f53faae05d7a97c934d48ecdd851ccb5225571dcde37b14bd1fd752d4ad59d514dd555ad492f5215cc7f334d355c8261cd4950c0aeaabad2851a6931516b4a662abaaaa3a822ae4130c951fe6ab9bd69eb3)))))) (br 105 (k 6 18 0x8992e90a023f916895251d184852549d3347f7a95632aca4c95d1fe8a9e8f64a9169383292aa0b364228e855047f4c495485276892ead04aa50899a95aa492aa3b047ea6aa492ab1) (br 147 (k 0 0 0x0) (br 93 (k 7 19 0x4eb45453f4a52d47d53d2f4fcab2649e85acd5fa5299a9fa3a7ac8c48cb5c998d6b16ac39563fa8a4cb1691a8c8e91e52a5e5a9ea7ec4c48c9d2967e81a92979fa62cbd61e6a07781e2d6bae81c56a44abab5a824c983350959aaba4ea82d14f4b92825a93a4c8b70323b13b98673349528c9d40d5ca4a7e15677c5935b988eb447e92b215262681d1c668763096a7ea264ea3a5e93297) (k 7 16 0x91334992d49d2468990a5698d03204a317d626893a671fc7a9825e99a4e8fe4296ab9a060fe449627a93a8dd049513a9913ab541d1c1f4b93faae4492a5a8b5254414e9dc9092a44a364589d40cbe97)))))))))))

set_option maxHeartbeats 0 in
private theorem part4 : ClosedState 117 238 (0x20300080400000000000000000000000, 0x2438000000000000000000000000000) :=
  (br 139 (br 145 (k 7 18 0x29d8a4dcb4b7bd53714a7a93653916d3cd49ba6aa0a7690a9a61bf43f6d64b8d64595253e367aa7e2369b4ecd9274c125c4da3eb3bf5492a6fe9f2dc66db4c530d4953ca70dec698eb796a7eb094a4fa365652914ca52c54f50569585377e9ea54d1c4a51f7e9ea9a94a18e9b1dc9d4f8d26092a68b2425575a88d162a5227e6a52ade549eb2b) (br 97 (br 98 (k 5 7 0x25a468ee8353d62797a8a77e94b2b20c8564e5290a5ca9) (br 84 (k 5 11 0x27c973f4270f53f3ba6a9f9fa908f63a90288a9c90a84af) (k 7 22 0x214af474a114e5c962578a64baaef533427caf7a8eaa785c962538ea95ab63ecb498bd4af46d455529425eaa9f93e6c90a528714bc971ec4fa5697aa201d1d2aacaaf6896266825d1d7a8b64990a8d85ecba524fb26aad6d371ec7753cd4b28e6a4bd55920493215210bd935feb63494794a36968833b93e6084b9820fa7c81688a727c5952420c9f54cb129e5a8da429729572fd))) (br 65 (br 57 (k 0 0 0x0) (br 193 (k 7 18 0x27cc74f87a3b89a539024c8ea4594a02bb2ae547294d91d4470ea4587a3ba9caa58cd4a10af2690a238ee9593e68a344aea2b6a3e52a4225f514d6960623bace88af2a4d457faba6c1ed36538ee95a5e57857d453b22dea52a1e317655853532642c514b5249f20427da34726c7596818a9c97174a5255595251f04f4727c7b52e6a4583da7d6756caf19d5715c8b9d8a4a97214b53b2d31d5465efd) (k 7 20 0x2c495475417ea6a38885528713d9161151a1fabc132317a8eea72d6338f6472846cd6b2c58a8e8ce3d8d29713f4b5354c6d68e92e59498aa2bca22a4dad1daba829584e95e2797481284973d9169b2629490a5291a32a76c136535b58ee9598e57894896fd35535444a115e9b3d916ad92e9f1294d5574b65690992b28af87a3a608af474c1254a752dfa93))) (br 57 (br 77 (k 6 17 0x14eb3a96abdcd2124d2f17e5a90a82bca522d8fa4692a3d52652a222566a9f13e9aa96a093594af297a42c92a694c3c26329a9a964aa6b1d2da8e92e4ea9e29a6b1f) (k 7 17 0x94a5e989165caaaf5534d128e6487a3a92a3e8b94b4853553e8d474b12943b902358ea4990a9fa7646d1d552649da8e8d90a8eaaaa8a7d2a639626482565a9f325375cbf466a3a05e6ca523ea7e38a94d52347b0ee8d8f69fb9963350e2a909a9e4ce4baf698820bf4755eefeb581d8daaea9b268785626ec14452164d0f1d552a7)) (br 73 (br 79 (k 7 17 0x6c8b47c7751c5b03e458ee2d94b351b485484a14747a8ea9d2f8b6118d64594e3b9423690a8d25cc11474aa6ab695e3594a458955c92e53ac2fd14e7e8ee50aa43f56d42a9a508ee7a8fa52a6a3a92a9b) (br 142 (k 7 19 0x9aa6d374acf5584773447d2349729d6d2840cd3a4c94a5bace238de791f4774ac752948d4a92e2dd42548a5a568d8ca3aa5ec1a6a712553610a6b0b3531d583539177b1735bada52bd4751ed55144a916461265574b54e428ee23a6a2aa45add3511c85274a54a5374a9a22553765) (br 135 (k 5 15 0x54d2ba4a825398245aa2a6a564d91aa38a726e62f5053b28dac52a529) (br 100 (k 6 15 0x256688ccc146a5e90a626893a66936216a63b9824a94a256a9a42b92829b1d4a5114c1254637b0a8bf55d2553a7a98247) (k 7 21 0x16e54ae4a525c5f4dc60a9c7714a953442a93a668da4294e4aa5a9b16f29aa25392ac19fab0aba9d9eab7a968d91d1a17253cb5355bd8bb2931a0a6e948b2cb56155d311d4a9a9d1d9314919397aa6a0d448b25cc17a9528d897d45295dd1b55e6a4d4c55fd5712d491d4a126cc15065b2b))))) (k 6 14 0x3b86f4acc54aabc470955b98e4c9027b13795a1e7e95290a3abdace9712164a7e8792e549aa98a56968438e9428b0b996a92bca832f4a47d5e4f5545574c4956492e4a6563d61e4ae3a9b)))))) (br 135 (br 142 (br 169 (k 6 14 0x4a52f042c6d4d55edaa2abe97cf53b61c9534636b3abec9afe97a9a9da8b5b322acabaad975a39217a959b9acac7aae9dd0c59547a1a52539265ba7a4295337) (br 144 (k 6 14 0x63cbf4c54d20c9b57d3b26e7aa7a4ba363790a419369315b4bcf525487499069d94b8330653b1e45bd5554c4855d545534a7ada76af8cb57d3b324739e93743) (k 7 15 0x14252a7a97a8f4357caf27d1f4a497a6d3b4c52e468fa52962669524da3e3078529cb73d49b49a764bd062a4e60ee39cec975155759d6346ee6b8a74a546c3dabca722d4b2b2b1514a91474e916578f72f12f14eca3eab61f75aa0936afab254cc43bcee875d))) (br 148 (k 7 23 0xd287026b71ccbf29cb1ad6a996e53a5ccb51cb9aa6959374ad1a4b90a29a77194d14ad8a5897612b5325ca14dca75bb544f8b2a6ac64babece94e29d0a418ca97d252f24c175cc8717c7120d115357552d3157ca75b536aaa8a9b84ee4c6956d3729c8b26c3f10aa3aaa56d4755563539371b1263eb024bb2cb11272f0d345628811163d926a5a629d2ed4513aa9a84c12bc62ada9b29d6f3d) (br 136 (k 7 16 0x27eb1a82a4c7d2b0ce4397ea2cbcaf29c990b5cbd4db3976a3a3695aae6aab2b1b4ef55353d5b5452832132d1b3194f430f649ae64baaea18a8bd53d27e565de362a29eabe4ed0d4b55d1b3665e9b25ecb5553f4247d26d494ae7a53a424fc484f66aa7ea8aae97a873d5068a5c94aa913a0cb49bd484aa3452873d97ac6c7ae6b7) (br 143 (k 0 0 0x0) (br 151 (k 7 25 0x2353a4b95e459424f9369319aaaabb53277434fc4095eaaa569ba869fd1462ab74d14956d379e92e257454f58a6a96e2574551d5d5355b116acab73d4dcd5a98f523424efaa9a8e5fcf54d2df07090da3029fb2ea1d95559eaa24a98b011964f8fa4b9065c97e68a5613bad32559aea9a57abe46936a5a42f5117452ec8513ad5264a92b33d3072ba1aaea3a7f31) (k 5 20 0x5499a2dc2740aeaaa9b24bd349b2a67b215655127b092c4d518b1b50d571aa95a929bcc547)))))) (br 136 (br 91 (k 7 17 0x50c57475411491dc371aef69d916176ad92ecb2bcb926ca119f06474cb53d7b1324ea6a9eb2433d1c4d53d4855b31adebba1cbd633fcabab6b9ac25ca8e5391d4f475524bb51d8f6598f295254d4f475325214d4c7a5c99294a926b2f59c4ea2e9f3312fa4a8ea6916649478e94f23) (br 84 (br 142 (k 6 15 0x13b21d332949b1f54529d33a3a3ea2a5e25d9649aae4d93d65c9b5554b30d4f352849db1c53c8c439fea098f212832b) (k 7 20 0x13f10eb9a9eb1a873512745028cd55b55c9d4fd4f97ae69d98eb1d55215b47d564d52bd095157f32ca3a4ca52763eaa93518d4705b9ab0c938d82867aa79323e9b24294a5cab690b0cb12765e236a398e97cf4b9296469f28b33071498fa4bd2314c4731d214d92f5094aaaab6bb1332aeaab7a2393ea3d241aa5eb931e6a2fc61d5c9731d479ea4650aff2b)) (br 77 (br 83 (k 4 8 0x9fabe9f4b543554933fd1d) (br 99 (k 5 10 0x1334ad4f5ac99d044f578ea9e8e67b13d40b54a11431d0e69f0b6a0ae24fa3b23) (br 75 (k 6 15 0x3d5559c031f5763b90a45ace4d4613d4b13aaaa3d8e650e3a28a5423a4639890cad1d284a54a56b25b554ce5e5adfe4ad2f1dcf642a0ca68532147b418e6b9) (br 171 (k 7 14 0x12d97a7ab6a924aa46a1aec53a4ada8da3ea0992a6a3a9ea469d28a6ca144a93a50a7a4b5833253f4cd5153d2397949a0839a54a120d232663a770314f5436489d545064bd76151cda553d4be568e95caf) (k 7 21 0x4acd5545355544f5bd3da1b06498a1968bb1f4a1266a257cbc8e95e64a7aff0c74f27d1f15e23836a792a8e93e7b5b48e8b24f95e9eac71b0a5979aa7f977625354be7e498e6cf89e8f95e4faab67095529422c91d3253a5ad2f4b5762856b498bb029a1afe3dad73f3651f4193e0c9a1ac6bfae691a3f3f13d6b215554749fb3a1cb9))))) (br 154 (k 7 18 0x15d4d4adbd4c9b2b92144d4a4bb474754f58e95a3ea89723e916b5a5299a7e659763aac42bd2f4a8ea8e97ea50758d9ea8fa8a99ac6658b18e92aa713e4ac33a7c774998ea1ac63d9169987324d434cc4d1d485295726189f5fa7a658418ea9eacf4722c5288f1d58ccb126b194a61a969f539c44387aa54bf474bb4b825192389b29522c870cebf53cc34a54a6586ca8a8e972b3d8ccb22c934f98e63) (br 56 (k 7 22 0x14995aaec3ab6c6996a797e4aa8e8da3a3a8f55da84d9214418f69d0ce3c90a8d93aa523aaf2b691a8ea0a9c4bd231ec8b1bd065f92a534cea79965152f32d4f5d8ea12a7aaaa95aec830878f906aaa2c59d497aa9a9eaaa95b1d1b4f84112f4fd434cece5da524ad335052f50e8ef511b65a573d48d572fd4d4e8934f55e27f1f4f4a3c8d1b5554e5153351) (k 7 20 0xf548cee7face6aa0c872fccb1eacb19d1b204cd354532850e3da74d9106a52141967748cf541a54b953c32d426a96252a2cada8e7fa92a792d475234a549484f553c8ed142ba952a19d2b215514b57e4b4399175553485295455ca5c3554264aaac7)))))) (br 132 (br 142 (k 7 16 0x4f53350547565714acd15756d1cc539764bcde669ba9d2f4eca1516a61b4a129d7321c8d1f6ba5f9374f5012fcd595aa4a520ca3a5e4683ccbd4b9ea029d85dad2a5a773d9ba46958a52bda33512341a82a9a9a9aa7a4f6da4bae62f73d52d4147c7b58e0253a369b15d54d6d4d4cb9b880d4d414d48d26d815a49d9e97eb7) (br 141 (k 5 9 0x62cac97d1d634dd334f55b63d37a3a63493449b2949f4ce56b9cd523) (br 145 (br 154 (k 7 18 0x5c4f51514d9967a8b926cc74fd3d6d3fd4d29c834fcb1cdd572e2a9d3c83cba925d95752986a093eb58b3a9297132bb22c852af2d5ee5e5389f9f8b8d3cbb59d6b9bc04beb86a093e96897a82a9674832c49f19c99a894a5d9a32b04dd3d7646a7e4594f33) (k 7 16 0x25c52506c53049b2dd9757cbb4ac5bcc6929f93e4294e4ca8e3e906959a229c972ddea14ea3a0ca9186498d263936439eb2b2dd8b4527e25ca714cf555d369ba8e136a3b548d22cb95baa34d404a3b0e60942a091663982ab9624293ab297253c7c3a90a9797695a83010211f8a6aba036d4d8aba7e9dad7015649351d2b344792569d6293152479234d55b5453156f2d)) (k 6 16 0x51d2b24cc1514992868e5db272d4cd3157d3b1635ce8e45aa2659764da573d0d5a4972ada5a9ba02296a3a9e65acac528aa957d01c1ab299cbd3f)))) (br 141 (br 142 (br 163 (k 6 13 0x135294794ac6304e951c4c1344c912da1b2e95abe7e8c7a564aa6f699aac67514a9ba564eac29ea6acd3a92aafa6e9593a96ada6a92b54d5b1f49fb4a52b094aa1) (k 7 20 0x15b5552b1d4a998ac2ac9aa52aaa68ab6b8a66bba5225c8795d0c25854a86a75dd57262cbb28e229eb695cd45b55761ea62bc9b29e6a90a573d0e2ad810d2a38d557b2af5b345619a855d96669923c9a257ae3355bc9b9ea5680cbd4112691a6a484792bc8b554cd64ca5284c9b0a6625ca15656130ca54d44e88eaf688c34cd23564a1324d155e7a2a65737)) (br 154 (k 7 18 0xcb4fd6321d595499a4a94a5c9779bad6a992da39a29e8b9294b151c8d2a5fe752bc47cb9bba92afaae55e5ea3a6f2b256978eea994e17797aa3552e67e1b24a8fa39926a9aa25fca52f1d4fd2e4a9a3a7d2309ba4d3f26d334f52b97a525f9964fa8ec9) (br 126 (k 7 18 0x14fa4a3e49a8264c8551282a4cb58509747f0eaba83311a3374cc4ba836124d7d8093e97a66a3ab2a89a24ab0a53d2129d599694198c8c5752e43ac6afa3e98926a498257d4e26cbf29c9348d3e47d771c4af6493348d4354e8f29) (br 82 (k 0 0 0x0) (br 150 (k 7 18 0xff50d5729f535252e5395e28753524a72beaeaaaee555431f56b3054954e52ada3ea094997c0411d5d5052e2023a92a3ea5ca124d594f49ea9cd14697e0ec9d62d1c80a62b1a9ea4a4653a8e9f2a2a3972accad37) (k 7 19 0x4ea6d2b4bd4125f2951cc550ccd4dc97a5654cb6936c3af765325719fa9e9ba93234ac9bcbcbbd455d556025f57b325435052b47d77556426284fd368fa14d54bd714acc951d552ca64ac6b8a8e959ab4319295b16533d)))))) (br 142 (br 127 (br 149 (k 6 13 0x3392e6095ea598f4315e528f238cd5370e25fd2d2d51e86619269babe9091c4daa452e86a3a6eafdec63ace4ea42afa6f23) (br 153 (k 7 15 0x2a6b720c974d5435cd5d51d37a992aa1ae66890a2dd7e9a9520f23aa2c951bd4e2a4ee13c8b5b4bb00a609768f90a9525c45a9d3626ac726b8f1dd07650c74d95b2c66aa3a6e53afe548c798c4b29d375fd7351e867302c9a2b4ac238cc6a6b8b4a8f9619ea8ab9a6b23) (k 7 18 0xa19324ea624aadb5358d3517f21662bc92b215c5590a69aadf450b3abf9720d6d4d642a1cf465af29aa8a61ae2c9a5250a4690aa4a1554a529c832a75b305635745bc05472bec21c53551d4b235216885db2ca1604792dcaf2749751d5f01345535579ecdcbf28e12a539964c8e335a293694a624dd31a5a7b1f))) (br 126 (br 155 (k 7 20 0x48c4b9323c9065793a94a54a9a6a4b952cb11a588ac95e4bac4754a4792752a5292353bd451c834e962694b59b52c2b1cd5b3d49d32d472dc3ca4d331ed4530446d754f610b0a9a988f78752c9354d2f1bd5b504c12547151d3aa2abad1) (br 143 (k 6 13 0x5ed2d59d5d48c9d4a4688cb64ac6c8ad3659a93531da9586e2c28bcccd4730535ae92f94d1433533ae8f2b390a4ea5b4b24658a665299a579526393b3b) (k 7 19 0x4c4d159d6e499826691a589324aabab9a866894b334a53518e6893a52a533b5155b0e2ae96e4d54b57480d1ea641895274931364aadd5d2a55751e66346762de4ed9c11a5d77255292ab014ed4b4b480d1e862dd2350d5951d354a55d9885793af53456530ca1a6a64a8eaead2a5adeab98652afeb72f))) (k 7 19 0x8e41ada39c7ccb595554ed534d4af95238ab6aaa6a5fcbca750c4ae6a54a7a50cdc972bca720c739ba469793eb0ae6c29574d97eb6a3e958aab3ebba1d374ad3b47d4151c959acb41365297657d34a1b292aa1864d0c9f59d5b2a569aa8596a6afdec719aa9622d23595534bd4b0e72d2bc138d25bd855f4ae6eb6a7b21))) (br 122 (k 0 0 0x0) (br 128 (br 143 (br 126 (k 6 14 0x20ccb2fc5fdccaf25c9314b4da76b38eeaca9e5fcbcb092eb112e9f2ed951732f2a4a59aa76a3ad20a727d471deb2a7cfe524de6323) (k 7 17 0x18c22eda62aa323485894de9e9f95e4f93246ab649a969ba8e5092b295049bcbc298c64d94e529765888332d4725ca7295935cc9356652c1a820a72a5572ee7e9bd052d58c9528231e7e5391665a6eb127eb58ee3394a4aa5a9f91825d3e549729ba8ebbad657ab7512952197cd4506465da5ecd)) (br 151 (k 7 19 0x339953f52d9d5541374fa6b3a4a94d50d6baaab6a4b521528b30d7e98adea59239fbf5610fd0d4cb2fca125454e9e9baee9d95eb7b2a86126fd50d29aa98b2d4996ea695e61ae2b5b2aafb563baee9ba86a785556b4cae4bb6a65a5de7ea5cd52b) (br 127 (k 6 20 0x2a45b97f3d5ed292155f4fd4952d36b6a7657971549076514f5ba7e9da569530c94d5457972c52940cc87314852a4732eca714f3f52ea641936498a54fcaf9db0611698d4e464dd8735) (k 7 23 0xa5a7a86a4aea9eaab3726d2b0972843d58575264a95b9fa9da5242ada39d970eb893b3354a2dc8d31cc327d719a8c32352d5258a2ea9aa529d93eafd95715e5695252a2c240bf49532d4323496b14a908db2cf4b594ebda869eae3359f86294f651674c56ba9a87354fccd5c48330ca15a52b1433d5266f23)))) (k 6 15 0x2bd8a4d9265d9929888a6a9534559ccd0c92ed3324ca94ae7b2109d29d8a59d8353cbf5ce8e909364cd934857626c6395cb4469621faae659aa318b15d8b1a38672e5315265735)))))))))

set_option maxHeartbeats 0 in
private theorem p5_0 : ClosedState 117 238 (0x2800300400000000000000000000000000, 0x8808243a080000000000000000000000000) :=
  (br 104 (br 87 (br 154 (k 7 16 0x16a912045f314a92553ba18f64091e618be4995259aec24a86a5ab69fd1d5316931a7eada924c9bcab29551264872ed865a8949849521cb52950651d5752d5b499495b54746487256a6459f4a72774f6356f17e2a979ea9894790aa294916a9aab4d12a17ca72053b47cb364d768d921418a745aa6bd) (br 143 (k 0 0 0x0) (br 122 (k 4 10 0x4e97a49aa664ca55d4bd4752d13) (br 138 (k 7 17 0x1f4a5a6b1aad1bc5c485166771b5842cac2a5afe0fd615f6a642a922150e37813a3cc445a8ea5c869ea1ab6beaf2c8ad2b08dea5956cda8e50d4b9095d204bb51e9a3034d63d13586e32f03f9f522a1a9a4e8c7a9e89a4297a86a9a75925984b1dd7729) (k 7 20 0x15d97a9659aa6a79164c9422b67ea1d3c93285872955b5dd2f1bc2865e9fd1e9b210c6ae95aa1aef1b55d374ed8d5457129ec6a6e989514854f2cd4354d3a4857a4dc4d2f557a68fa9fca4316e2a794b90aae94ab29f92f4c53faa90ac68df19))))) (br 83 (k 7 21 0x1d4ad5954d0916354f5768e4594a37a8693cc4bb21d612646922ca517c8f244591be9a49c841b4c32f6aa5da7f290a6accc3aaac69b977190bb3693a3f9164191e24d5b150bb4fc911be52a5a8e93bd44fd7aa8912a9a4e8d91a459224991f3526b1f) (br 97 (k 6 16 0x1379790a59adaa4c545265ebac85574cd294d5271029a94244aba949eb3f12154a326f0978b235a42ad2acee59889509ea4990a46a3d1b) (k 7 15 0x1472ab213d4a3c54a8ca535126910e27f1195aa769397a458fe1267f5690a94acd1f0b51a4839d9427a9268f8ee4684eab477214693d4c959a3d634cd3b3d557b38c6a190609e834dd134ccab0ee5f47485494dd514652944d593b966464732d4a92acf54c5559f88ca433f5252f4566a0eef54fd4958e3e25e41abf154fc3b8b24aa669fca424469a4c8424cfa90cd44ebd498a6a56a7ea4c7d1ebb)))) (br 94 (br 86 (br 136 (k 6 15 0x13d1e4972acb1285272925592b45979ba58a7e9d9662ce4eb6a2c2355eaba7e93b0ca709730c9ba790f33) (k 7 17 0x9ca71fc8b2656e59aba3692e4d9026e926558a9539422846129c816185b205334508324d13579496188b53956509327d0613e8da15e9b459275149521db261aaa22c9b2ecc320d520a71feca36952811365da9632a4c8d20d324ce8e4b881264a929cab8fcc4538c2266a3d947d3146d4be6254a4e61a7a8daf305)) (br 93 (br 143 (k 5 8 0x43926a4abc9753c5792e9910e6ea96b504e222b52652141896a7) (k 7 16 0xa2a965bad53330d715245d4f55fa196e5aa5e1667f4be669b93a4cd432cd632bd3b2643368699cd499adcc39fca56710e2d4b729d4b51cc7cce62a7843cbe2214eaf2cd754cc792649d94c4c5590e3389d4bae63fa963c84a52a4da9eaf1e53f4ccfa5995222699cfc672bc3b8fe43acc8353853956368ea998f2972a493618afa96a7cfc7925c9d2bd3321)) (k 7 16 0x972bc669b29d3353f5cd56a58fe7f21cc353c4f25c4759853b0d5b4fc9957c84b54dc4867a9aa7eafc6d1f26625ca94fd864d916598fe3649b1629a8d2468f24d9568b2cc22d364ead49d916c35787f284593348b02757a8e8f92654942b553a0cb714e14e88ccd4f25e8e5a92f1fd3f365310be9b24c99a7e5aa6e98d1c975b93f0975086ed1c8324d4f212bf2961a3e75))) (br 89 (br 93 (k 6 13 0xf93a8f4dd6f2953f1214792e9b9858726a948d24d92e649264e94ab512947a424e9514ba64a91fc611a4952d48f439024e92e4ca9c485329e88e418baaf) (br 86 (k 7 17 0x1329b4dd472c54b20c2598664a4e9ea222c4b518ca52acc9204c3a4926ae8512ac87204c929493264c390a3c31a8aa39868da923cae20f2c6cdca530c8320632889499092aaf0818aa428ca4eb5a66b757c8f294b124d0526c834595e7f) (br 100 (k 7 24 0x53c7a8a6ba8e245557351b49954531a792740aba34a3653d539b94f0bebe5d58f15c712ac7724d511e4c35755fa4a424182534f4dd47544c5575312ae6a90a0aa49626f4aa5d3f12a94a761c5372945d44d1290926a49628f1751c4834dd2e4da92909295555f4149b574632348523d2a3ba764994a7f10a5289492e8db152144c34ad51a3f932af) (k 7 19 0x2ba58a9a3fca53111b2547faeab2b4a9b3516b3d52d11464cd27aa59264cace47a672123257a7a9ba9aae89dc6c999a873295355164282a233f262214cd444b513d8d99aaaa2290a624aa5c9d2ad3ba790e4d48921d3b24cfe1024e932a6c551144c61c855e14eab2247f4ed5f11d4b4c67e4845093254a9c5d2548d90a0a9da633f4549d113669fd8f25c35a6e9aa76828fe89a625493a4aabd0747)))) (br 84 (br 93 (k 7 17 0x97ad4632bcc329c2bd7f2ae2aa3a5ebea9b3116aa7c7cb529d572949d4ccdd15f3d8ca8eae9318f9ea0af618fe47a272f2549d29c4dabb3357e2282cfc9f93f4bd1f4456a3f8f210e3c926893d5496192a5782490e772dcaf30d333d51153933350af4c8ee618af2755f4cd4f21) (br 65 (k 5 17 0x93234714d48d44a9a8aa925693551d112654d2b54e4592ec34851f2c48f1fcaf) (br 86 (k 7 19 0x1ccf5243114cd1924c0fd4f88a2a8c848b4c5b909ea98aa68b3149747c26f134f56e9daee4992e53abc09c8b479139fa32a9ad46326416e9b8ef2fa491221d114855f18f4645932a18e65f51c2f56e7e1224c9026b24c8d57839932594cd2757c8124d4ebbb0c9b) (k 7 17 0x1314bcd94ec93225114cc4cd199fa429891355156c526c9913f5ba3e46ad41de8e9098a262a3a42a4b473d1b497264935391246b0c2bd216298650a225593630d6a889d48b1ad1f2bcd91b25aa3d352c49f96e899628926c952eb151121c891d46b24d150ea44a228aa9d1b27ea78ba88912c3264b126cda284c31ad314d4992d51a24dba91)))) (br 90 (k 0 0 0x0) (br 144 (br 69 (k 7 23 0xfe9d3499aa2a9294a7ea690eb1a74cd175223c90246926528438eaa2c44898c24bb648124d5ab700cab5b253956c5214992846e91a4c8ea4298a6c92652893314d91bc715b92ec306b29c93b8a5e379425292aaa8ba4c82dae6595558d4bd7726c995692e55abc0ba46a62af46d351dd3d37497334992b4752ad8683) (br 74 (k 7 16 0x1473258a66932ab1fcad43a523fae6a5aeaa2a6a9f87d2747f1e5353353f9995a1848f5a53552d4f2ac794caec2c69f9328f99c2fa757609a5f1d58a3790a49a9ca1133aaa8a56853aba97d5535335458880d29d48a7e52d55455084f54ca749adc1354a5767daeaca4e91a5096e56932af) (br 100 (k 5 22 0x11a9eae6a98fe49d6c2920c4d456e2bea26a4acaaf2755f2641f67a99ab4cd07ab7) (k 7 16 0xa70ad54d4544ee2a383e94e4989a89dc752b290eaf59c7506720d3fa3922314915788551d274d499528a72445b1cc931dc875254720cdd56b0ccd00a2e8da4b98a0f4c523d229aa8a5299a6e83ac44932bc8726ca156adcb2dcc8f57c9b47cb705657abe33a9c931fd335699a4b82babea718cc34cd4a4cc439065ba9caf4e8d92bd32bb)))) (k 7 15 0x1494ecab4cd5d445475b95e589ba91264834a5834bd3153cb152d69464991ccfa156339cd3725caf53969052a8a8eaea96b9adb11524933d56799aec5d9263c94a36a4e0fabb2c52e468949bc772ac934ec455b932c9)))))))

set_option maxHeartbeats 0 in
private theorem p5_1 : ClosedState 117 238 (0xc00300400000000000000000000000000, 0x8a08243a080000000000000000000000000) :=
  (br 149 (br 153 (k 5 15 0x638be5e96a61966a4d4c835dc69a3d432ed474fc9b) (br 97 (k 6 20 0x2b2c7a8296c9d5d4467aa2a7688a5aac8beaea5e31da698906a4a865786393f972bd371e49354c54bd22aa1a8a649a7290af91263c55529492e47aec4b88aabd2d4a66e4788fad976c5) (k 7 16 0xf62aa3d15554a51b4b4699526c95f24ca956cc75e8acc551b4b53b32547628c6a4a7b5f25d431ed3b56ca951cc55dd74222bb22cd335cc7af9472bd8aa18a99dd05271ae16715364b331d41b1aea4e9169b2f53f46ebe27cc7154b31bd3f51c8b46d52578af2ecb3a189331d414464eb5))) (br 99 (br 147 (k 6 13 0x62ccd5f5fcc9136b55be5e4697aa6a76a2a8296a4cd72269f30caaab689abe9ba9e535552b65e5ea762f8a766453d44c91e4954fd4c4faaaa0a6e9e96627d4e2dd8a6ba273f) (br 137 (k 6 14 0xff3353d2d314af4c4a124d41444bd9995e22b49505459496398976b727d3f12d8aa52ae9294c5556297649cbc4bd313262aa5a7f53) (k 7 16 0x9da7eb130cbb29c186b71fe764d91aa794e29e5a942ce97ab2d24d399ca4574ad2855322cb10d2954a52d236a22ed41af8e269cbc167495b8ada9906548b55cd49544c313e6b9775d143532a4c59d9a62775d5952da8a0cb73148b4dcc353c498e2649375334e5e23c7f02988aba4d926b74ecc52eca9a7aaecbca92866715))) (br 94 (br 147 (k 4 11 0xd2d48b44c9d56ea658a969ea7d33) (br 141 (k 5 11 0x4ee864b9524d8fe8354d4f57c9994ec6a7a96ab40a7b6ca5674b51a064ab29d364e9529f) (k 7 13 0x13f3649551c672b4199264f92abb30c5794e3ca8e5b9424a83fa8e9f2ec8350cc39fca55d52559a1ada53aa633a9e5b95b3330ea798699a868d4ccc320c8b50c40db46509295286ba56cb499a7e96af627f4714e5aadc9b1613eaf6549325acbd764bc9951d4f524af24ca956aa62bf4722d4f2baa994e96ca53f13))) (br 89 (br 169 (k 6 13 0x3792662a9a93b248d274ad04452e5a9bd3b6491a56a1c2558a5a91a889b24eabc2755f2bd275ab5ca716a6c9024ca7e4493a2354e5892a9f) (k 7 18 0xb52dc7735caf29cbb27d5f365470d750d6e53b24b52a53d584ad5768eb191e5d95e2d67651d3b4f8a727d87152825aa9e5394256916afa764f8a761c6c36976619425aa864ea7a53cc329cbb99a97112ba9e986a197622cd3284ad53cc930d4396aa22829ed1c632ab3b27cc357e369ba62282aed1d4f898c327ca74ee4f3f)) (k 7 18 0xc351d9b1fd734ed5f25e41a829698653a8eafc444a586a59364a95a58a7b274c4a3c4c9f86cd14851be663b94d9893e4991aa989d4fc3668a488ea569627a87aa09564aa96bb53cd33d4b1a491a4ecbe221165aab49d51cab14f5b93641aa66197669cce2a26f3d2ac9d2c5472bc774ec2b4936193aaaa8f491fc9f8d89d93e89adc27d416cb0c952b4c526e4ea9)))))

set_option maxHeartbeats 0 in
private theorem p5_2 : ClosedState 117 238 (0x800300400000000000000000000000000, 0x8a48243a080000000000000000000000000) :=
  (br 151 (br 97 (br 108 (k 7 23 0x2ec58d4d4b632a3a7cc527a2bcb52a4a2a7d438aa632b49ca565531515912648517ca157d43336569690e3a96e315520fa4bd6d3e5dc84a6aa22a6fe58e6f0313e98a5a2aa93a864254977490ea46a4ebd) (br 98 (br 84 (k 5 10 0x51d192453d4252b454932946f2462a8c8e255abd2717a97) (k 7 22 0x17158c4dd5e5d8e64babe3a9ea49d6d451c4a521422aa2ab4a54a52d9b88d3890a4ba2cab1261f50948afa4089a2e9568c91a771acf54cd3f2048d4a565424894ec9122d1952a4e052abc938aab2a2a82b296590a5aaacdd5f3ecab49d5ad11217aa6a4288aa8298a7a5d4a55f2b3746e82fa529690a958ea23d5b372ac3c8da40b753390afe9ea1303056d2e21926b290e35b0e45abd3715ead90a4ebd)) (br 93 (k 7 20 0x4f94b1115e49a7a6e863aac9f2bca52046356c838888f374a59097b352b42ac511f475524bd18cd14ba764095a21d32204993753d2b55e52d0c88a5a569024f95e5292d2b64229aaaab53568c6444a86c71949f4652e9d8d69a8b6318e6438ee9095e52890a92398b6c729503444fb56adc3b89340d31465214fc991e449abcc7568e25293e4f4b74653f2954113d6467e95ab65bc45352ff034497aa9) (br 138 (br 58 (k 5 12 0x9eb74a94dca931d5a48a4e42a8664b45470ad50916429526ec8456552a1a6e64cad2d) (k 7 21 0x12edd14ca92453726ebe8fb714a591a8b1a33abe459a6446869692964a675d054d6c871f4dd88a5a98cd563171548fa9aa5abfa4ed130e9a94aa1b2230eaf8d2529335132676a3a5298a8a9bcac489529993269a3215a4895299d34dd4454590a8e27c8b284d32055f21c992a656968471e4852764caa5474b5a213f5b4cd531dd2b3753d4466a10e4e93)) (k 7 18 0x8f90a235b2b58762d7f375192428c95a96a0cbd12da892269863a84a5214991b48322c771f6426897a0fa5a8aa42932bd4c48f23456d4264cf4a49223b9332d93a320ab3d515339fa829baab711b52d1a6add74a551c3894a9bc0d2b3451329))))) (br 91 (br 144 (br 153 (k 6 12 0xbabd23c9168cd72a50320675aa8615da6ad192d6ba8e712b449e9eaa97ab292656d24819854996a7e5953ab896549a526294a9509d254bd234c52a72a5295add) (k 7 22 0x192c527d151cc3ad1cd725239936d19ba6ba2b431fcd91928a9b2d315520657b14512ac752053148891498d66c87340eaa96ad3375bc934c53f5149d5349b524ab2555a56c934f9ae15b50e6e55ab47127cd78aa2c27dea408aa62a8ea296350c27deb5b5bd8326d4b525473755a56dae5295264d04bb)) (br 138 (k 6 14 0x4f4a184a5a458ee4892d8995e4ed2d9bab4710936ea5a5687689a7c9996a3b95e56936c911384a9699aec23d924cd76889ba2bd52a39166b9094fcd563) (br 140 (k 6 16 0x84cb513266ad444a12bd5327d2914a6c9026eb0a96a5298afaa6a133f25a952c53d4fd5f4dcb54254d2a49f4c4af5d9af35) (br 132 (k 6 12 0x52547375354b4bd14396a926ea6b332ca9fb06969529aa76b11563588e37aed7f53d6734d6399aa6989ae8953d7d54d674c5491574d1dcd3a393f13) (br 137 (k 7 15 0xada8e6998ea4d555353d271766b8de4fa8eaad14f52c6a1a8e27cbb58cd751e8a5549f324d79384b61d63999a72918e8199222d0348b2ea0d7549326529f9ae40d762bb4358d9b5646b2056165d4934e66234ad585b32d15535c89a2a4e4f93fa395331) (br 155 (k 0 0 0x0) (br 136 (br 108 (k 5 18 0x1b5335448b52d3b8195269876a08d77f5848f56d2d53c4f9764b90254c9726d5abd) (br 93 (k 7 15 0xbd2c6534ecab63a7e5295a4ea065eccca927c4795a3b8ad4fd9163856d1491295529a8696eab61cd3e5ead66aa2adeb8a7a6e952a5aa21225498e665691e4993e12da1a8a4793ec5a557f26aa2d25614f606fb) (k 7 15 0xa6954f4b556d49374bd2c2a1ac6a7ab647ab25e80e8c7034fc2fa7e9f13ebd3267a6ea74a4cf46d27c8d334dd5a92a2752d2353d7da664ce9ead845a4c7f53d335eca44cd5b51cfb569033ed4334d6356ca931e7a27d4f17d5b969ba3752d5166ab1))) (k 7 14 0x1629ea92a0c0cc953cd3364d7283032f55353d7734eaa40ca6d4d3f4f8a0c0c9f34c8f255926bca46293ec19926b92a5557f949f69ecc4a6a7a6baa66e98a5a97b350bd31489255993254f34eaa489af33)))))))) (br 105 (br 102 (k 1 0 0xad) (br 99 (k 6 15 0x8d07d48a924192a9364a263e95e4ca5688a3e41a9225c7d2052ab128411ec5524b137a2a8f932a911f4a5132c52298a2a23e389364ca2698a25491f498a559262aac4591248936469323c92aad) (k 7 18 0x954893a47926b190e99936a0916549563a8af56c8443857a9a4990f214fd274b4b142522459573500e4f51554a629492a4e90a4a50e47897569625ec8754d554c53d535295055f2b03e9bc874dd4957849aad1349cad3ecb14ad2ac9))) (br 85 (br 137 (k 7 17 0x25abb11ead2a5153253126245ae294a2a31a079725b45504f561c5ea932d3248d556666299f949553454d315534a57da3a62344af51cbb4b4a98ad0c9f1764f9035255351587949522862b5f0c71f555334a54455323c9f4255a98952cf95527d315367f19) (br 129 (br 144 (k 7 24 0xad2f49d59e5aa9adeb4a9a94916aa9bab8a8b4323c9f2a4c713221c83344772a545a1a524f91ebb59493176a2a2246a823257159541525458f9175f2aa645766e917350935d94a50c67a3ae24d80d6489b56916c5) (br 148 (k 5 13 0x1373d4cd4351cc92baa8d554950d655065ab892da299a5aa7ab79474f545aec7d4d) (br 136 (k 7 19 0x254c91895e4398e589069a91e4f95d2b52abb26c8d334a922c5e93e54962a898eb8844d457f2f48350cb52a5769acf41c5432d4ee4f9629ea8a3266a0cd434a8955491b4709b63992458bb51cc95c68647952152bb2f4b52c49b324cd22e6b33) (k 7 14 0x504c7a66a0afa4fa965468f4523477574d12f4fe468994d8892b49b52d8a176863797f57d492544ca829b315922c72ab2acebca82a5b4f51282a4d0d83a3cb47daa246936bfcf420ac2cda826e8c9a3959a4ade9eae335)))) (br 169 (k 7 15 0xc0cf67ea4ad2aa9472c4cda28919aa9ea5a1226ac721ccd2b4bd27667113249b53eaa19e8e459226b95a54a6a2b5473754935c9d9993f2129a9e9529092a9a93e66c645795a54a224fa6aa38b8b1d21274c56ea6315) (br 153 (br 163 (k 4 12 0x52535515555447f2a57f22490cfc934a515) (br 94 (k 5 11 0x4852956906429164ed0c9b2a4b5554425112c4a921d554fd3d5dcd46f) (br 84 (k 5 9 0x13d454f53454d4844f49d889ea90d74c55558e68a9a7aaaa9093a6292297) (br 104 (k 6 14 0x63acebfa9243cb571554d727543d5afeb491a50a93212d5090bb5c6b6a5a77152d6aab0ab894a8aa6b19) (k 7 20 0x19aad1c5492448335d3515d55686a5a327a9264586b89a4190e47aec5db14b124d0922e6a9f91a56a54b50ba3ea7a66a325d9ba5a91a449ba848f245cd54d5fd215248ca5475234631fc4a8c69b4baaa6285c623514d5212d47d22d154fd29554c5ae88d0838888ba4aaa64d0c9522a9b223193155ac7))))) (br 73 (k 7 20 0x2eca94eda315a0c2832b4971d47f1e47d22576d191ad11764baf54b2828a92a62a42ada1298c552d5fd1f555213758b57c9726a84a3f5b317060fd1147e968c971524954251f4656757cc59db1cfb2a28fa32aa8c547cad2f696909f6b392e770b656a2a4895e465ae9aa2d47) (br 161 (br 163 (k 6 15 0x3d5112c47f59489545151ea96ab29ea9a98a9f5d4d5714c4755356931642a8a528aded8f2122f4aea5a4c993355c559535554c52929e4ca6239c87222123faed5947e9277) (br 170 (k 5 9 0xb5d6d3b53c2f6b711645455247aa2321222a8a3329) (br 100 (k 6 11 0x833d47d2b55b4a5490ef7159cadb22544af8a921949915d96244692c70c596a524cad256a627da553f) (k 7 20 0x9aacea4a42a92f4954b45eaa2a49194852a9723eae9168aa9a43a3222e424e98aa892a2594aad2429f9628489726487254d12a425622a09335d535215d9114654d2952156dc498a129aa5a5463eb8b1c951e4a522ad14493a94a7ea4a425799a2b47715c4321c83132c7484dd444639a290a629493241a553d2944e9ba9e932a95d8a4b1c8325562d7)))) (k 6 12 0x485294fd3d4553b3ed2d3448889edc52d51e2b512426897688c652d2a4778a9629e97aa49ea888fb8f99b35))))))) (br 93 (br 79 (br 137 (k 4 10 0x68a56a4ab6b49528a9275f4fd47) (k 7 19 0xd4ba4c8968894b914f47d129454a9aea5ab2a3e3592e9eb748897b5b1325b12a4e97d4b1e44b2bcc7295353896a1dd522a4fe2123e8c793485364b53b8c82fcacbd31d6b0af198ee33a6c8f16d5bb1a4c5063e88a9ea4aaa9ea9a295453343bc7d3f51d834f66a9098b14f4aa7ac1a426e8b66b4fd3b5acfe274bd47caf534994855253d09007ef75f53e22fb61d1f16d37030614ed5ba59f673)) (br 73 (br 140 (k 5 14 0xa6a3eca988ee41952b496aaa94d374954b496c4d8e7dd9c7327aa6cd4a69525290721) (br 154 (k 6 14 0xfb40d331dd714f6a2a5a668497a9ea5a2f6b64ba8b112ca888fa4c896a5a623ba7b1525b3753457a6e5494aa2a6321) (br 98 (k 5 11 0x48606958ee63a7b3714c63d2d3305d1f53a5295a48a564498e9712d4f4c952ca92563efb) (k 7 15 0x21311534dd194794f4fb48515514d788a7a3e91ea5a5a908bd4c9097da6cc18c67da128aa26ada76c3a961f4a94dd3b2c58e7f25c4253111e6b95ea94dd4d4a6569692e324a9184994dc4a499535369bad4b125d8e15b154b5495554559489262b56892d555854f545594a92bb492be84a92a0a7b1f53496aaa3ea9b294de0751)))) (br 137 (k 5 15 0x2668a95eb2a8ea1a06833165a94a624ea32629a254ac695a128ad7c774dc4b) (br 57 (k 5 10 0x4d6124ca7ea912a94d0d3d88a3e479b2fb4b521) (br 153 (k 5 9 0xb0cb5295547dc668a9ea3e94a42aaa5acdd25f6689b28f8d64da929097b7f) (br 129 (k 7 20 0x2949b5bc612bef6b1896a1d156b336a4abea1cb4a4cd53d155a8a7a569223c93a52bed634eca8c24289f5ba2b55d4f54750555a489d549b236722424bd5949d26cd95ac440aa5a5896a1f72d5063e3ea9a9eca537043b1a5a6895e9a8c25493b21) (br 177 (k 6 18 0x4852b25d3d364bd9ba22af8b64dace6323c5a9a257aca5ea3290a0c88ae2a2aaa6ea329096abfb5e9ba528ca2a68d0d7f2a4c535c8f0be9b5453dbdabe20d3d334c54ee7f6b) (k 7 17 0x5a9f6b59a257aa5654d52d4fd2927f192f52126c95a826e8767daa53531471484d15eed68fb663b8969da6e5796957d3f4f4770bd2a53d4d565888a98cacefb2bcc6ad630aaa7dcdcc63eca8a7a634551f2bd372a4b54848fa52a2aa268a2a909719face9edac8aa52b297aa0a9aaaa7a96ace8cced0743)))))))) (br 107 (br 88 (k 6 19 0x14f44509535154a6a2578769fa5ab1a8689a320c7352a4752652950d3f4192a4655ac721c8890a1cd3f10d474ed3e44c9f20d1f15d3b6393ab5) (k 7 17 0x1269733463464c744d4309e9ba7aa933357c755353b4988d4ecad4f54d3754f50d3344e2a4ca7ea94a447a1ca51d55354b02b291f6891563a269fa924ea762769d2851147d534d53eb509f32506909024d92a5484a4d14b58e4eacea5932a992e45d451346526af)) (br 87 (br 73 (k 7 18 0x7d4245366e4d92e84a768fab5411a2c95145166ec1a6237b0f2b1c54740c953753790a8a8494796a569da3f9752d3d129515155353d2c49963895b44c71f48b2a58aaa95a15ad131c996488d5ad4464acac3a6e45a22a8a7a4c86ea1cb5264c95352d4f62a3875d2d52d324d1514998fcd415a98a6ec2c554b5c55947d29555a206e4296a7a9a93319) (br 79 (k 6 17 0xc08f3152a5092f5411064dc0c8b465139aa9a43a2a409925a9834d9164a6a6b192e54a268cac438a324a91a548c65ea74d9) (k 7 18 0x1fc9718aa88ce64916116c512cc9544a14ed099b96a8c89aa2a84d4d132d51f16d191ff366b1925aa0c31a2d8a3ea8268932a993a5896a298d9116c550d1f2581f53d2754d35a564388d45b14a12d5223151f2847f3387f05f90a82c513162c4c316069b4f4b131d92152a89429d22c2557a6496ab141a326f))) (br 86 (k 5 14 0x1152a4fe90a3283445534fc8b58d1349c41a4e89ac489) (br 79 (k 6 17 0x264d14f46f4fd132268aa6cd155535535291bb192352722d13498e2b52544248b49c834d52d4999abd0c61d8fe42626465064b8da4249924d2a5497ab1) (k 7 17 0x2a44452d544832a51919d3f58aba62d54bd0755892a4ca526297b2b1369a922aa84d93a268c88aa26a8aaa68cad194d51f265194848d23d4db1a6aaaa0c4d61293a45522124c8fa5aa6a4aa972b4cc8349d7a9692947d114b5555247f254a11228344d1949d629308aa6e934453b336a2b1a7e1267f155634fd62c9)))))))))) (br 136 (br 97 (br 83 (k 7 14 0x19b6355455ab4bb1ea814d4a551c87071235069396eb3284915255b94aaa90a5a5b99ccd20d3d4b4ab285095468e0df2921e4e56a7c1f922a4a42a795e4f9192be6a27d3f93aa418a9ea19524a64e50a6656906bd) (br 108 (k 5 10 0x49c5553f2b2069095e95a4eb6a3d064793e8ca665ba4eb6acca1af52d) (br 93 (k 6 13 0x63952a4a529097c114d4915496e9494a3ecfc40d5a94abcbd24ca887932438a566d29411b747d44a3296a42a4a7c04248a7ce25b95e4092d56a42224ad1a4814b6328f) (k 7 16 0x1352d20c9f49d6351c8756c5995227655a5b5b4f8fa5a9066ecd44898e4ba4e6e90e31ede34d1e969672b14cb5648fa48ab66e90645a061047d2349155a56025422cd4a4d4ab4f52d25cc92346d31c914fca447824cad6d152cfae7359d9a6a2ade90a4e16e5aa329f04346a325babc9126a3e9125a92250aa22bd6eb9d1cd30cfadf3551d55a8a7a69cac3096a5e967279484191e6494a4bdbe6693)))) (br 91 (br 153 (br 159 (k 6 13 0x94d14c9585355055d25b4f54c7159d699a96664afe585675c68aa4ac73b0bda2a4294af296a9347) (br 71 (k 6 14 0x11529ccd2c4d92752d24223a9639a9e439f6ad24c246da89ab64a99a4eb241cc7144d5da7b1ebb35cad4f50957495b899a9693a6e97163d76b19af3b2cf03) (k 7 17 0x1ba892c4d929c9d24294d1cbd2ce9526c97638e64587b54894a2566908975e9b2898bb9ed9b26e96538d732521274a736496ad289d1cbd379712b52d44cbb09f4729c9b2fd3c40d29524dda39124598e1cd4935e765e8dd525134a49d5ccad25a9a9af3b484bd2ec971495997a5d8be899bb47a794759d872acbd53cc734c8b60c6bb794e7f))) (br 147 (k 6 15 0x1cc9f4fd7f2ccbd2a24eaea5e849a7caa95b0313abdc3ad52d14589ada5e9b261eaa4e992acca575456a696a96a8d3c58afea58e2899ba90a5a9a9aea499341) (br 144 (k 7 17 0x1764baca7aab49d3748d1434f54b2b7155c4d74d53fa79b26f02f9e853e2614ade9eab49f6c8ad8a92a6b9268b28e69154411cc814e9425491a66a2a09255d3d4716cd31527324d22123652a4734554f234ab5687350c5b274ab5d96613f284758991b470675b365154f4b34d453d811d67f532b78724d3ea7) (br 150 (k 7 23 0x14327d470aaad13b55284a1a5249a8264976848de89b1cb124df62dac255af66bace3f95eafa8264afe5da125dd0914c6f2bca157d6758d5b4f48496341a3847ac509a584722cb6ab75f3ed29a1a2703034a44d794a2a6499a5eb1a5da12a09091664f97aadd3d5f544dd5068e50cd32cd4f351ae27cb35395b4d547a0a9e2c6133f) (br 160 (k 0 0 0x0) (br 148 (k 7 17 0xb53ed4f2ccb1aa74718f432742c4d7a99a62ecd72ce861629aad4fb9d853d6753544b14d4d3a3d155f5c58f60d5baea8abf9b25d95f63d7f334bd5a95e2748d2853d2c4b558cafa395f51c8f1fd8789865516870312659976b1935a386d524b529cdda1ab64ec542cd4e9a9629eab25e9b24e992b18955757b16231b02c8a8a8cd8cc956ebe2ecdd565455fcf59d93d5168f3f) (k 5 13 0x8ba19268926ca723cd316d6492647a1253acca99669f375194fcbd))))))) (br 157 (br 87 (k 7 21 0x1355263e4ea8695e1d4766cd923f4f1b36917b4b514546569fa9ea4a8b41554b34b5152a412641d552d66cab52d35515764698e2b4dd31d532c62a2f4c74fe3f09126254ad4fd095e9528b4645988f4997aa29b258a32b5) (br 99 (br 73 (k 5 14 0x15d8fccd1f54aaa958d248a6a6489f46a4e59ad42a63e48a6a8a96299967094b45a92a8b) (k 7 20 0x2f9228aab4cd2f4c92c5795b4dd1c53d4a519112269ba38ad461322b6a56525274ad1956abe818bb4a9069491949c552a4b558a3c349625ea2c5d9294b5092d48b2a48d2fa2a12a61122b5284fb3255f8f8754551f1c4c92ecfeab0419ac419fc9558a121ad53424638a8dd20ccd15258d8e3e4f4895fcdd5b52d334bd255769f)) (br 89 (k 6 18 0x432c4bb4257d4d632a8aaaa3a5636552bfa929391b3f22c45516a0915849527d9fc23d6a5e99aab2745d96abfaa684a4c5da129590646a6a2356a1ae4e8c99a9f) (br 93 (k 7 21 0x879fa963ca8f3357d4f50d0927e4d48342493478933fa863185aa3256d7d0e50d570326a4249d55d2d23cad2c4d74acac819152c575959569fab79d50d8353c7f28b3340d3584a7a6b9335154f56d03554714d4ab09195a96ad8e638a86c19568ca66a7a6b3d5aaa44cd2a3c93a54af4ae857e0655a128ad754b47e6a39a9eb9a5aa0856e12953f89d54a32232712a56a9f) (k 6 13 0x152a3a3e8a95aae91a93ad4794b4cd11e0fa66cd53d64a124593347d6a8a8d723d3f4649f2c555548b124ca94ccad5eaacd9))))) (br 85 (br 169 (k 7 20 0x2f4cd2ce8a81922b9a2a1cd45544d3a3b5d7f5455b2bcbd2c535274c951e7e55d5d51c8d89ca4a952c9aaaa9ea9719504ad27a6e8a3cd543244d32b54e57947499478ac8422e6a5491a8c95a849a6a886396690ab55d51e7f33) (br 163 (br 105 (k 4 8 0x17f4fca129c8d2b509274a9) (k 7 22 0x2fe43aecaf234b5334a1058a9d0e57a9e46af64e95a4b8f2274a7514b124d42bd212338eec5926399ae53ab69fa6689a3e5f5d93f1e57a2ed5e469629508335cdd2266aaf84a97a9e8fa9090657a96509c4b58191a4fc672b4c92c4af2d50989a7c3793a4993e06727c8750d4ecd25cad225093f82753ea725cd72b4794548924d1ab30b59a8ea4faa29fa269993a4aa06909425e966a9)) (br 175 (k 7 20 0x9e992c09bb2952cad555214b4d756d091666496a554c92cc6394a2a22c7d5054f4252d485af095c53f2b51956d492949d4847d2f4a721ca9255774307a31aba5a916b39668ca0654c4c9317a31d09a1ace2a5a6bd93f1f) (br 143 (k 7 21 0x4f71235092757f0797aa7ebca424aaea428e2499492552950d3f575214d4aeb553c635056d214311e497254a1524fb4249b1225da8238b1abfa9f1e57b1c0a47126c936b92e438de4795e58a423f93d2bd095d93aa915d5695237af429e6a90a324e97aa5a7e9f) (k 7 18 0x554d7324bb67d812b50927642beadab2ad2a5a5a84aa28a9af4f59c12abbaaa2a64ae26babd43bcb35815948d375592753d1075d34e52568bb4f57b60cd350e5a1a65e96638a9d4190cfc9324296a9e498feaec4c649424d8fa6693a5e94e14256acec72a2b34d4632a4bd3f9766b856992549778f47890a7a4eaecad575654b44398e5e9677f2ba6f26ac91526395a59b5e7f33))))) (br 163 (br 105 (k 5 11 0x13d9fa9258b24593fa125799a334a12bd4eb337493) (br 79 (k 7 21 0x5743356649aba4e95a6bc851508759ace49cb51f424324cd818fa84a96a0a7e8f8ae8fa8a9eabb2848395d44b554c589932547d376be3ba52b8a929eada2fc0cb99cca0a9284acc59a9d766a4b159c8317cfb424a75e8d76696b35090a4d0353d5e4e9f66689d59a262d54e3aa348a9767d94ea9) (br 73 (k 6 15 0x16f8192b8f84b6be54aa30347cfebb54cafaeca1235132f54b4cc9d3f9525aa12b329c5984a966a9cd4a95eaca64a525396aaf) (k 7 22 0x2563da66b5204cd00a668aa5aa5a5e9624e95b3f4d56d5753d5bd930cc5f58d5f40d1360d33485521554f4614cd6124509819024a62654a3e3322696a42733faed530a99fa3e2fa8689abea714e545673667e4b96213f5d99a96952fb28454a87334251329cfeb32069692a6495a4697ab39624e951548c93f942af)))) (br 79 (br 169 (k 6 14 0xd7334c72bd712f49aca509167151af5b364274c7a7a96a0ad6adb2f2719266abab99f62d9123993b3f2a24e8f6459366e963299f97a49a6aada9c49d7a6e99a4eae653aba9591b13) (br 137 (k 5 11 0x4fd212a49367cb54ad45a793a8c8c646aeab5ca52735c8b) (br 89 (k 6 15 0x5159103d2765690a4ea0a9f49958f25691a42a9ea5a323792e4ea5a953356d08d28481294671c45b1be7ea7) (k 7 21 0xfb374612349d255091ea9e8ca4694294aae4b99b2b35d211773f4b5414648b2b62ba9eaecb12349d2f6526eaaa969594f52d336a254aecd72d45e9625aa7e46ca49d3641f57694b366ca7b5b95a4293a9ea5917031094da5a5892a4d47f26c953ed090bd26cb52948f27606b990955c9d4aa972b4b576938c76ba4c2d9222f94a3eab68c8dea7)))) (k 5 11 0x2452b2551319cc963d053d364bd2754b514a7598c76b9bc95a329aa7aaf))))))) (br 148 (br 91 (br 94 (k 7 16 0x25c4d92a5085f539f75f274d94c6a6c192e31a674f13a931b24b9fd3b2923d4cd516426c98a6e92f472673f07da553a6399a6c9ba539425a916364b318cfb24cc7254a14da7caf27e998fe4b93e4fc9f5dd134e95e3c96a9d9f6bb) (br 89 (k 7 23 0x14740d3d58d41615715752154cab1dd3f26cf54ec4ccfb44a7e90a55135241be5a9daa69fa9a9e8c2b124c51d2e9f9b211a589129d4d495528e64d99a2948d455860de44aa69d2349524cb12854e1ad034c4772849389a7c8b03fccc5acfea99123b91a819bd3a2555d4cca553d7729ea08f244aba35a666f54d3f13d16d7) (br 99 (k 7 25 0x2274d4ecdd54d5f53d714f450c84cd1a6f51e57f57d034b64eb1aba90a7e3ec8b525363b96a5592157a76509862be2a49a444555324d2e558ee57a7e44d3f4cc932bd634da421bd31234cd26cfb1ad3f4855d4ab2458912a99ba16244ae2468c3272d47f5095eb19365249b374711fe7e113534c52726d638992a9f16b99a829d9511556a909864fa7ebb) (br 129 (br 74 (k 5 12 0x6150d3754d475cc9b14c911feaa5d99246abaa3bed634fc1f66f1fcf54e9264492e58a2caf) (br 80 (k 5 9 0x938fe499f690a44d71134895e6b98c5d4991a589123faba57a269f) (br 77 (k 5 14 0x18c9d224c927e4ea995e9fa8a9aad4ab25d5d24cbb2864592eaeaa6fb2a733) (k 7 21 0x6f22c930e64589d93891618be49c7322d2e4995630d4122d3e5053389933a388d27c93aea25492bd210fe398c63bac69f893a5c596195e13ab1a7e58a4516c51ae7b24c9f5ed5b6cc6f44c6360ebe6192e2dea4d54b135c8d3ee665d95e15b5895f71574ab9fac624e9144cbb2366e3ed3713eaa91a4e9ae99c9cab576768f)))) (br 79 (k 7 22 0x29c8b33449b0cb5056668b65d8fe6b96a4acecaf14f4703fa34dd294651755d1acaf50a824e9ae4a893274a79393645c8429cbb4ece76346457194712d47923d712bd35374bb22cc9225864a8fea3abb3f033539924a94204caf1dcdf13) (k 7 19 0x50d4126d3349c7353d5330c79514932751e6294a9a8f2558fe37ae23286f4d8a74fc7f3ba2a618968fec557926911532ad3a57926d72669fa761dd5516c7db253b4cc2db5c7f24e4e57a8eae8286aa649af4f314bb0912ec7f185ea2ca26a1ac6a3d3d3f57d7f969276049b2ed434e9552ed456e89d5091aa712d9ba6aa39aea297664aa75d2bc930a716c7f4fd659682fa7e9d1ac8d2954249cce4295)))))) (br 97 (br 79 (br 140 (k 6 13 0x419bb3b5151b2848b2bcddc299aac94a4495bb8cfc5db452d1ba40c9957cfb44a7a5a91a53926c6aa735) (k 7 22 0x1f42cca546d034491cab40d452645f31cbd2bc6b2ed4f4fd5122d3b4ac893896b3508f5054d56d3d374afc853149a7e6c9125593d4b4d1295215351509153d31a3cd55131d4e51e068d159a48e296871448863a97a0fa599c48f294912d526455ba2b691144892646d544c72944d6e2a9a354f27)) (br 87 (k 7 21 0x544592442fa155b2f4631bcdd4b846d1c2f0f5553754a218d6478dd958b24581ad1642aab214ad3f5951b48b14276b31f4dd468be689513747d17e3681a424592211ab322d032f4dd4ad8a9334ca78a1b44a54897a48506a746495a429fa9a5fc7d4ca7a09d7a6e94abb) (br 71 (k 6 16 0x2d59a459b23ba069d9425596ab1a449320cb3049cdd49574831c56668a7e90956c90b5524a18a9a72b0d18ca426498a49a56bb) (br 159 (k 6 17 0x15690966ac8c66990a6e97a3a8de629166c94287294285634b5225e976485414c5495cd5134e8ea7) (br 167 (k 6 13 0x54d711b563236a89bc4f5399252942970be31aec26aa72868e5a976bd11266889648d64ca765091a2cacc8b04f1e4d348966b1a5a2faf6aeaa69da24f513c6b6497a4ed491dcc93d4bd24576c7) (k 7 19 0x1034b9a666942ab24cb512eb1a56468864297aac8d650b1c4666a629a68d91a42926a9a9c8b2be8d1c53d19d2d5758a3251a971cc2da4d49ad5492f4d90528b335664188d2f52746542488b3485034cc63524dd22c83284cd244bd5596f2d48b244735283d2246d2f5470c4d31cd4e6f)))))) (br 157 (br 79 (br 147 (k 5 9 0x2545f58876389535eb1e925e92a6c96a9a99266accdd) (br 140 (k 6 13 0x66c0c66d14af1f515345652748d1a2aca06459f65898e49cb4b8cf4dd2e6c1987adab22ce9e81893a98b57da7a53cfb2bd3d54eab35) (k 7 19 0x63a8ec8abeb1a571528495a7ea294aa7b74d946cf54b5552cc22a8d94ad13747722cfb4996617a5d984b122d4f524fb54d553196b354f4165666e91b0e2b3374fb498ea4a9126ca344aa362bd1f515554f535294b13349aaf506af83eaa2a094a4e87d46afea4a7aaf1dc4aaecb122cfb4984e91ad14f4fb33495599fd03))) (br 99 (k 7 20 0x8f2ed5f1f46b4f50311e49cc996a7ab13142d9066eabcbd08fa453db8a863ca7b1f55d4f4cc8b455772bdaebf8bbaf8cdaaaa64b59281aacb309a41a624a8832d48d2859f1433d479baa9aba55a56324b1264b516b192553d5797a293452d5194d53d49cd12be3e93) (br 87 (k 7 19 0x14f0bb41a864d65a5753a5c69e18a5d5247d2d48b51d26bfa3e9f8914d4d7555194fd45a9b448d1355eda24aa86aacad3d2c6286838db1e45926a9af67a6c8c226afe969423c92a5d9324653a4682f5e84927499284952f53d234c69fa82a7acc35d6a4c92a6297703) (k 7 18 0x4994b355fca7a3eaaa86d12d496a6a3fae2acaaa528eebfc0d3d13abd0913463e4fcfeaaabe49aa645a06126d122d554f5032351eab15622abb244a554c8d176a7abe8fad4a150c4f1fda24d55550d3d8191693b5c35cbb4393a419561de325e94293af2a49624590a62976a3a1d2b9f8bb0d12763246aba3198aaf9929ea4e932ad2b47a9eb3)))) (br 163 (br 79 (br 70 (k 6 16 0xfea740d664cb34971cc9335d51454c9244455563aa9a81aa26bad4d9166a8a6a5a9323e9566e92a6c942af) (k 7 21 0x254d71a2b30ecdd29cfb4553f46c46e4230abab89ba4294e58a931322ab5aee97524951f4bb47cf551571284b5689623ee7e9582ad76fb5052b5754958e06a69ba66d455311f4555363d032cedad6a7a5d55f62eba40e5aa79ba2ab2d2f47d6157354d3d525312a69eabea4d3cddc9a7e192a294ea4cb553374b553531a885e9f68d94e9353cbe00cd72cd9b35)) (br 73 (k 7 20 0x103044b24754b9424e8e65a91a489516b9bc8192a3b9a25ad748337495525455452114d5f62d5b5cd56508ab6b97353c7c254a135cb11ccc5546065d52d2f4b120c792546ba349d5454928513599fc5b55d20d1f40cb6e458d4b49d5347f688b3a094e4c881a34bd5147b2746b1952b1f45f374b1264913456a2748d2d47f1e49913a468fa55c6cb13751f25503a8abc4854e3c8c257932508fed3) (br 85 (br 89 (k 5 14 0xb59693a6294e41a9a81d44852f44eb34a10c26694e7d8b24e9067f2353f) (br 94 (k 6 13 0x1215d9dd8f44d4557462d4c674fd330ea4e962555355753344d2a5a99b0314e4aa0c5bd4f57e86a2a7ea1) (k 7 21 0x5748720d493352144caf14317b7d9323b95f5150e0639c7cdd4cd135d833aba6ec7d5346c792748544caf628c96985f2bd1a66a547f2843a881cb55d57d55536a29f83baeca757d334fd4d9a87d9224e94a44adb0320d334fc7744ca73f8ada3f5d29d2d1648f8be99a75135347562806ad49546942d1))) (br 105 (k 5 16 0x316a29ea5a90abaa48ee6c9066694e3993d9f9424b53f284cd29cfeb304929d66af) (k 7 23 0x68ad5213343ca7e6e8ee41883345f696932abaf2ae8be3b99a5ea7a5a9a30316aabab34358cc58fa2a8993abb0973351340ca129c553790a6c9624fd8a5d97f3d4d92c503524fb2f49519ca54fca1334a73facc59a26469065a9ba13f5dcd52d206a1a7e7f234d92c4922d4994ad1b47cb13748d25423c0ea229542af))))) (br 169 (br 79 (br 83 (k 6 13 0x226c7484bd49c8d58d5f09d3884b334a146abeb358d8e3eaa26ea7a7db0ebfa369311aa52368ccd4b1) (k 7 20 0x57a74b1284689d4d90712556618d5e2969e6e98e818bd2c4af8984e9124aa6a58a26b32063cb1e4e6b534dd46c6d25559236bd4f497294c921562468ab49d194f53a66aba324d157503274cd295126cd6c2196a11d2146c954655e459ba63868d15415dd4957e266b8b8b0ea6a074944c9d0e2d756c5f2564e93)) (br 73 (k 7 19 0xb129ca12d4bd0ce699ba638afb1ca546cab26d22a896618e8a8be3e94a4e92f5f1d49126cd39581346d4ba26b3254d31625a9569ea26c764829a4a6295a6a46a8244aca4aa66aeafe9eacc9b244ab6b9bc3449d63c715545d9ba36a4a6a16b513165669838c6cc8c850326f13649ae51632af) (k 6 13 0x12111bb79bd334650328a319a681d7c90a6a81a44a5379ea81aa2b9a3666aba998773d69ec90b331d5d4d52126d33142b137b5c17dae9a98a3b99253a065ecfc649624a98e458876297aaf))) (br 85 (br 175 (k 7 21 0x17f176469f61427dcf5492bb455048f3366a5091a52922a0ae37326c9ee0ca0b26066b9a71f22d552ccbd96646941524b34d51f4fc6c1230355eaa52992318baa5ac733487294a75d9664d53d6ba9246d0c2073d52581516e2aea62649af3f) (br 79 (k 6 18 0x3d35c9d2c4c92f6a895e3fb755d2f4a15249d8fafe8ca2a90a8a12db9dfd714d59b565454c4c99fb2683142b32ec565519fa82a6a8aa48fe59a42aac0c4da3281b2f13) (br 159 (k 6 18 0x11319524c9574c54f54f5ec9b34c7da92819a2a2dc48d0dec793690dfccd99a31afe578febd2cca122c545194d4cd2745f8f95e47966d7) (k 7 16 0x34cab98a9eaf6af1fc0dec5184d3544fe8c9766ba6a4699535cbb40d492d5512351f3317aa68c2aa9f64867a46921356a88fe614b53d2355e98d0f569e9365094e4696664a328aa62a88b38d92d55d49514bd234b38991f4f12154549a1926b98c7cd49ac854925b5d4c5572bd8e9e8975e93d50c8d4855d81aff1f)))) (k 7 25 0x2a230aed194fcdd2148b284bd294d72347dd25454b54158a563893646aba6c8fe44a7e5299a5e83ee6aa293aa085d9ec7cac92b3f2d57645c0c6e9225892a4491e5453607d309f6488fe5296a4dc7d766ba4c4d8fa939167da9c5fd769391a53c4d1b0874b94e5296a2925aabb932349758e3646e265d93d9593a2754d40d5d4aea29f8d95091b2d5972ed3f4f44291a4790e529129aa9c634ad9ab3))))))) (br 143 (br 157 (k 7 17 0x7f224a521cab335471a23eaec324bd2ed32234b15aa7a27df68318eb5376ba409526292a1c5a24c97a2ceaf5247761e36a2a4e7da4c2be8ab88af4655f8da9f430952c4b5294a9c39ae66a7eaea36439a25eaa333) (br 163 (k 7 19 0x2ed935ed712349760c9f93e3b99a54aac5a96296a425e8bd578af538539ba9f254a92f477b99768357c6896a9e9f611a5aaf53d2655e53877559ae9315e589f67a9f4913ed9f5dcd3d3caea9ebba6496a42b09324aaad3d5d95229e24ada7da54a94f57a1f6ab2bd8a2f59aa496b031a25e98a5d8be6696a5396b5956d17abeb32c7d755f2d54155cb69232d46ccd55a93430926499ad3) (br 105 (k 0 0 0x0) (br 85 (k 7 17 0x4f463c5521254f5345512f4c52aea0abaa89434ff5654ae221d3f5255b53cc729df621cbd29cc74857d9e9034b889255492d4734faed31096db53f53d31d59f617e7a66b246ada26e92646a66234af5653125d8e5493f4cd519e844a0c5b2353e50c8766b5cbeae62faa38d2d59b5049b3753d235715260619b2d5653d29d712368698a36b3d7c77) (k 6 21 0xa8ac4932d52d3449691ec9204b12f495175592a2fb244a53347d26cdd4f5492d606bb12d81b065299a6896ad729d1b))))) (br 138 (br 79 (br 73 (k 7 20 0x549a296a923eb0c912c4b72772718d532bcd726d4d4ec91224857d8c28d95e379a29691ac2a7a458fa7116a6195246a969698e0ff1b23cd74b4c79d8c731a0c458dea998e1f56a468f2a58e290986dd2d668aa6a7) (k 7 25 0x41a12a28da2fdc4394c586649564c8e28923cbb2dc52accb5375530912cc5f4257620d4746d276196ea9953539dc6b976a39a284916a49226e94e30d6f2d2c4419a25aa7aafaa64b4c91b45f61966468a52ccd14b54e851662a4a5375765a8c2589365baa6af)) (br 149 (k 7 15 0xb32d48d2a4974ccd734ca8afa6eae6b391624cbb54531426924dd5b4f4c317d5350d493767696d7c61abea993da49a65891eb9dbc9b5c5515f56750d3156676969ba065ae8c346a4c9b4b4ddc8962a988d5a932af) (br 163 (k 7 15 0x1347f52cd35ccc54f56b1e4a494eb9af6469a66bd7c3b94e4c9ba6292e69d3c30cee5bace4cabd53bee4ebea8a9a9b96ea48c957d5d3f9769d93b5249929cbba7a5a1865a9764729d651749ea125aced2d2654f57accaeae6146ca99c8452912a790248aca132bb294d72d4fa25cb51e4a926491a695153a5ad1) (br 107 (k 6 16 0x41abd2d22d4f2348f24d3357c77176d122cb52271e5890e2fa86598fe2cebe2ae9e99cec0ef434cd5224c69184c9424b159a5ab7) (br 93 (k 7 17 0x2ceab29d8d2c4974dcb320cfb4cc30cab2658e549734cd43294999da4259d3d091f5ab1dcc92c4a52654f50e769e94e2763e8ee96932d14f4a96193d5996eaf12624c879daf6a79f6c6a96b3966c1ae6a1a5b5f) (k 7 16 0x1a23ea7a3ba9e5aabd215bc9726c5a9a247a42ab57ca713b3751253acaa49261047d2d54f46ca757b0c4d98a53a423c95eb7151589322347f579564b5365f551525332dd2d6a4ac9325a94aa4a6258a3c5c6da58a6e216934f096db5564da924194a7f0872d4994b471498feaf59857a346d4f64215357932a8adaa52047931d2d4c5a2c9)))))) (br 140 (k 7 21 0x9fcb57d5a4cd1dd4d2bd3d5bc29e59abe9530d5996a42a5ad27d88f5bcc757ccd53c40caf595326294a54b0c9692a57adc2be764b861afade933ed4bad83756d29ed33f24d655bd4f4252d3ee6625c9b24caf29c7715299cecb34867abb5dc54a254d374a52c49b25e066894e7da9e57926b2a960fabb554a72343ec6d213367ac6a7d532daa791a45926156b14f48d5bd5353e664fb22d7) (br 144 (br 98 (k 7 18 0x294ab1ee9e98a5c7f07d515555ea6252ae259e96a6abc8712b3f1266195b29c6e94e57a869fb0c852547db8a5a15e2fa1d5f4c54f27e68d368e911861234f57c672deea53a960194a499524892a59d1c872dd4b4dd5e47a665353d2cd339f8c33453326d453d65abb15b5792a4d966a696e5590a2be5a9ea62c9) (br 93 (k 7 16 0x53d5b52d695bc8f57ccd33aa6a86a5ae6b79335d4c41c4be31aee5be355e53d6b59d895357d505455854b969a353e7e611325567eb4a96092951dcb350537334a72dcc3a394a4dd944aac2b78fa4ca829fad25494b330cd5e99254a673d) (k 6 15 0x62d274b4d317cbd30cb723c4b4933d52298d94a9d3c7f4cc734fc336ca49a0c66a44b2a7c2aca54fd22b72a68e27c48aa4b724caf534a79065b9165493ebd9ea9cd7))) (br 93 (k 0 0 0x0) (br 147 (k 6 15 0x34faa090e5496627eb74ee7a5652b504a79697a69ac5532d53130c5ba5a439a6a9a622dcc35053d1f4d12953b649319594e5eb14a9a9f33) (k 7 16 0x5e96b5502afa9faaaa4b1a2faa25266e9e99a2cd6f60d7b2a47f15e5ea0d5327c917a8af96d1c7a87aa7e649f67f2a4d3a39ba54d3b9eac459aba9e9a6b3aa2668b1648f53f8a8a9d733267e6ba7696ccc29c5e9a240966af1573f1673b186b2a452d5068eaca6212eb32953356cab2c49b2553d64d1c874cc9b1ec8b1cc896e5a757cdd4c54154e56c5))))))))))

set_option maxHeartbeats 0 in
private theorem part5 : ClosedState 117 238 (0x800300400000000000000000000000000, 0x8808243a080000000000000000000000000) :=
  (br 133 p5_0 (br 130 p5_1 p5_2))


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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1.H3 := by
  intro c p hlo hhi hc hr hb hs h3 h16
  have hp : p = 116 + 1 := by omega
  subst hp
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  ·
    exact one_case (by decide) part1 (fact_or (fact_or (fact_or (redAt hr) (redAt (p := 117) (hq (118, 0) (by decide)))) (redAt (p := 103) (hq (104, 0) (by decide)))) (redAt (p := 94) (hq (95, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 121) hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 111) (hq (112, 1) (by decide)))) (blueAt (p := 112) (hq (113, 1) (by decide)))) (blueAt (p := 113) (hq (114, 1) (by decide)))) (blueAt (p := 125) (hq (126, 1) (by decide)))) (blueAt (p := 101) (hq (102, 1) (by decide)))) hs h3 h16
  ·
    exact one_case (by decide) part2 (fact_or (fact_or (fact_or (redAt hr) (redAt (p := 117) (hq (118, 0) (by decide)))) (redAt (p := 106) (hq (107, 0) (by decide)))) (redAt (p := 139) (hq (140, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 121) hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 111) (hq (112, 1) (by decide)))) (blueAt (p := 112) (hq (113, 1) (by decide)))) (blueAt (p := 113) (hq (114, 1) (by decide)))) (blueAt (p := 103) (hq (104, 1) (by decide)))) (blueAt (p := 127) (hq (128, 1) (by decide)))) (blueAt (p := 109) (hq (110, 1) (by decide)))) hs h3 h16
  ·
    exact one_case (by decide) part3 (fact_or (fact_or (fact_or (redAt hr) (redAt (p := 117) (hq (118, 0) (by decide)))) (redAt (p := 133) (hq (134, 0) (by decide)))) (redAt (p := 100) (hq (101, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 121) hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 111) (hq (112, 1) (by decide)))) (blueAt (p := 112) (hq (113, 1) (by decide)))) (blueAt (p := 113) (hq (114, 1) (by decide)))) (blueAt (p := 103) (hq (104, 1) (by decide)))) (blueAt (p := 127) (hq (128, 1) (by decide)))) (blueAt (p := 109) (hq (110, 1) (by decide)))) (blueAt (p := 106) (hq (107, 1) (by decide)))) (blueAt (p := 130) (hq (131, 1) (by decide)))) hs h3 h16
  ·
    exact one_case (by decide) part4 (fact_or (fact_or (fact_or (fact_or (redAt hr) (redAt (p := 117) (hq (118, 0) (by decide)))) (redAt (p := 103) (hq (104, 0) (by decide)))) (redAt (p := 94) (hq (95, 0) (by decide)))) (redAt (p := 125) (hq (126, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (blueAt (p := 121) hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 111) (hq (112, 1) (by decide)))) (blueAt (p := 112) (hq (113, 1) (by decide)))) (blueAt (p := 113) (hq (114, 1) (by decide)))) hs h3 h16
  ·
    exact one_case (by decide) part5 (fact_or (fact_or (fact_or (redAt hr) (redAt (p := 117) (hq (118, 0) (by decide)))) (redAt (p := 106) (hq (107, 0) (by decide)))) (redAt (p := 131) (hq (132, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 121) hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 111) (hq (112, 1) (by decide)))) (blueAt (p := 112) (hq (113, 1) (by decide)))) (blueAt (p := 113) (hq (114, 1) (by decide)))) (blueAt (p := 103) (hq (104, 1) (by decide)))) (blueAt (p := 127) (hq (128, 1) (by decide)))) (blueAt (p := 109) (hq (110, 1) (by decide)))) (blueAt (p := 139) (hq (140, 1) (by decide)))) (blueAt (p := 135) (hq (136, 1) (by decide)))) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1.H3 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3.result
