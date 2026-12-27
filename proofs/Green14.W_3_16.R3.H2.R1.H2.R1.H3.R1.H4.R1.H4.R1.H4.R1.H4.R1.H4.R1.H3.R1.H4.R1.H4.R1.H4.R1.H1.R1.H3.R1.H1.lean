import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @ordinarybob. Symmetry-folding Central238 SIMD verifier adapted from
-- @bigdegenenergy / @GusEllerm / @wholien / Michael Siebert.

/-! Refutation of OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1.H1 (slice p = 117) for Van der Waerden W(3, 16)
on N = 238 via reflection-folding multi-lane unit propagation and lane splitting. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1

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
private theorem p1_0 : ClosedState 117 238 (0x800000302008000000000000000000000000, 0x88082438880000000000000000000000000) :=
  (br 128 (br 86 (k 7 17 0xd30554c976538fa99a832d5b4dd1594c8faa39631503e325214c47d4b4bd505366ecbca9574a091e96a973f4dee2bcaba48956a748d2b4c49fa46a5a8650aae4892b335c6febaa5aa5b26aba8ea1abb4169ad65e96b5f5234c54b4b46b5045597ab2a56ae8fa4ab24a74d90e2666995e4f92ca707d2f50d531d) (br 94 (k 7 20 0x504b1143b28aba0abe58891a96774cd5f50c0d635b2ae44d9f65e1fc4b5ac9594cb55d2a4b6a5e2123ea5e9b52d4129d61a1a569997e9b88554b2b1d0ead08da1fd3f2153632906c9134774ad321ad2a49a6e3e807d329485e3e8e29b25487132bf1dd3f57a3a0d4119f53151d5d24c4da55565d803a6150ed65da7e715943b97e3eac3372e51d538652e52f475522fd6335) (k 7 15 0x24ac94cca74c5491f545574132b91847750eba53a4699cd4c4d644c55245a6aa19363b99230c742696cbb2bd37154c12ac9b9a9358e90e38c352907521556a893e4a9452bcc1174752ada69794fa1ca495956a1c755150a82194bfa2ad698c756548549544a72655d10655cd552dd))) (br 129 (br 148 (k 7 15 0xa895f4752d195391e5d9224aac4a10ab929224d5450da9b506ba2bea1a85594d67a1de5a8ca4ed53043e92a3c8eaa3a4e50893926f5575434b53d26cbf2854e21d313249b49cbf5fd32bd12643abe5092aa59324d93526525136c927d1957a4e368498eb352852546582b5) (br 145 (k 7 15 0xa123ca9224ad4e5192ea17c832a5471dd5726e12d515a98a5ea3a82b8cf40ed764d922a393eaba9210551a0c3420d769c8a62c3515395a4dcb48c9aa5edcc8367cb54dd4f57d7697a629ccd43b9725895a4496ac926a2d4d5264a15d86adcd494c4819ca9619d9325) (br 154 (br 146 (k 5 9 0x673750d354992d4989aa4c96abb304236e6578d6ae9ab3915e7ab2a4a8eaa89722d51ac9) (br 90 (k 5 13 0x2cb31575714648d354b11629ba324db049132448992b594eaf5f52f) (k 7 20 0x3abd234892c4ab23cbb354dd26ea4ada7f4649b66d2a4797e6e88354a5a9e9825ca1a26ca92ecbf5e84197e4fd448f5c562374f53a9f4479369b9269397a5f9721de1a25562448ea51c896ea6417eb1264bd5d89b2ad495b592608c1544dd9cccc869210f296a9e48bd4712fd3726ca93a8dd4c8754a84b5ea57dad3723d395884d5582568e578cef55854f4f537106bb2c4bf26d7aa7))) (k 7 20 0x1a54169589282993245fdbaa92c543a29825c9423a95f2fd7a389364696a2f4ab154892d4912c4a91475e9134517a58ad75d50dea1725097ebd23c9f26d491c5419ec249b9bac5a865d99254932a2c84325327a95a5891a324ad2c4faae9432e6120c4b29eb435155959e8e2babea935f67d472ae732d0425aafe988a92d4a12e576c4a961f4f5234c12fcb92d59325)))) (br 134 (br 142 (br 94 (k 6 16 0x14115e7fa2aae53ad69c962a59ea9ba8e29e834312653a7a9caf256a6c4aa769c95ea2a4658a6f350f2999626091727) (k 7 21 0x26e7aaba4291a4accc8327d7529cbb116ba91aac94f4307553c9caf0ead35049b04a3ea822b6663aa6a9c8a1a6a5fbd5272273727d23458bca9d355052752d334dda62548f29d5e272aba55656156d48d454f5414cda584ac5251129597693b742ca959128d1a542a09191fcbf52d5e4d8a24d444a35192fd4b4cc9b55a7a2355a2569527cbf23d194d5270fd332ad62c1)) (br 136 (br 149 (k 6 18 0x61d6714c7b57d575ad45274d5431e4a1d3ca8d752134c636a290a7aae97643ccd8908350c9b1c4dd309325aa6b41) (k 7 17 0x4cd5d25527565574d4874ec4ec7922d26626462195e899a69f50cbd02a2e91a3a9324396a2348b27d0634c8d27d278995e4892a3accd4323d654f4a1aac451569f5045c9eaac91e89a3407cf29eaf4a2a8257a6491538315ac99c4c9919c8f46562ad02d9234356a4a6e9265a97a558a2ad4b923cada09429d89918c6d24cbd284951fc915884a96b2344c9310d3ebb)) (br 154 (k 7 15 0x2c56553d6b7a9ba4c96a439a69f305434ccbd13e5a94ea1b3e558b5ad47f36aa718c872bcab468a096a9329d7a07f6b28b412e54f4ccbd58ce404d5e4f933505622359553d4127cb15acac4c96aa7956a08995ea760fcbd4dd621fca755cb556c4324d3ebb17aa08ee9d9325a83ddaca7c1b0e928dd56d6b5b53b08b25b9a6ea788d4b5714ed39327413d54f4968747) (br 160 (k 6 14 0x156579628d264bd162afcac55ccc63112ad1725887ed32ec55932b2a4a5dd0cbba1a563c8faa290a4794e4d8fe16a60d1c6526cad4ad1a29cbb5149b5e8a2a5647a14b51956323) (br 145 (k 7 15 0x454ab5c4ad464a74dcb521c5e55a5aaaea7a12968fe4faec466868ca2a99ab5095cc7f08556a128d2d6e22b2a2de56134d434f656112ab1ec9f14ca74f5454de8eb109555a6ea293256916439435da564daf525) (k 7 17 0xdd2b4bb2d49f5ac478fe5597e2128f2ad37244bb5ad2615c9f51d7b5ad0611e934dcc6938ab57d2761d378c96abf8fe4a88e9391a45a0cc12be8616b713d549998456e248a9231a735d0fc854ccbf4dd4f69ac41fc71266a2afb069997e56ad662484a9e57a6eb1264b52ed65a1af525)))))) (br 132 (br 142 (br 94 (k 6 13 0x7a419569e9fd424f562c795f4308348d42b6a826aaa410e7f2a45ec7a4635a6c2c4a1a1adabf27aa7) (k 7 19 0x34c12d0e6992647a76a92bc9f4b4a72ac7727a468ce3ed0d6d25556b8ace958a15789553a325f9764888912ca724c8aa3499a5632a7653cf54154b749b0d32ee76ac8ea419564393612d2355d2b1d49b24c89444b3a7ea3aaea192653d65252226994ebed748894f41548834acd329ca2b1eacc6562d5)) (br 136 (k 7 16 0xb891aa0a926ea9e5aa7eb6a7a91a7d432f4baa76a121dba6a9eaa2a82549325896a5cd5f66d3f5248127d5d9e8509fca929d4121c995eaec2bb3b53d3f50ea2c69ba99aaeb0a923a8ae9baa1ced6755c6ed25338a82c4ea9f95e5d90eaebd4438ea9f9bab093ea4ad446a7e4d95e5f90ea0af67b2b) (br 160 (k 6 19 0x97a72d529c979a77f24d525597e57b4a185820156220cbf5e97253937451aa5e94e588fa38a572d4f44eefeb48ee5ca7a468e2b517a58a565f95638abea1a662f5439d9a6b694ef5) (br 145 (k 7 18 0x28b2b4fd2d5b4bb15f53906912ec9f20d1955a761569f90241977474c93695a2aa2b0a5da9d2b5249b2449f5a88d585495152b2448f2ec9b54b5571304b916a46ada2365a9c97250ac487152a1972539aa4d8ab29cb1264872ed2b26e5abd) (br 151 (k 7 16 0xdd2d5332ed2d1f5eaac91a8c97e969a699a7a5aa929cac52508d1fd1350d194a8ee44c95558831d493549432644b1dd7699854b75331f54926c914e4af27d6a143a2a929cd756251cb196b549e952a382f2fc9922c9ba1855ce5315252d50e26999432a46b57c9526576bd) (k 6 12 0x750fc915757d5255612c8d24c891d5521329350d5e132dd234af27d6ad507e2934334ca9aeab24651a5aa72b12fe36aba5ca933d0afbd549374ce11745376865f82e686a2d1d2b4ccbf22e7abd)))))) (br 136 (br 142 (br 83 (k 6 17 0x143585233753524d15515331429e92a2b49b9fd654b25515a1ad292b2ab3a4ea2a6a7503fcfd4524d3d1e5414d4b6a595d505ea4093eab12322b224d9ea9aa4ebd) (k 7 15 0x23d3f44d454d4dd095ab4a1c391948cdd9f8d6ae8b169856d0d57505793c97e6e94387286a2a8289cfd5d162d329ccc156b126cd349cbf1d5ea4653f44c9f50527ae8da8aa7657533a28ab4aa4eb11127526c87568b14cd6d215352fd231d49b24d275e8ad6ea2c2d2a5a76f51955d548aeaa52349d454a97e42844aac8f2bd2734cbf64916469bb25)) (br 149 (k 7 17 0x1a77f50d272f4794fd494d4dd276a8ab28ccec7b52ee6afa9e93867c1951a184da4cad5797350c5355e7e19da8a9694a7f3d46646b50a0b12c8b075d7a9416e8d38a972a4a4ea785daf55d34cb94f4dd9accc52d5d50cdd8a8f2176bd3753b21c9f2c48f34e6a94a7ea0a4299) (br 86 (br 138 (k 7 17 0x29c759096a8d2ed492be1d487596869da464fae64691e8b2a44cabea2853a34b12eca9918474f5655754929e8693d44243792c5322351eb08d69da862b956894bc9b2e4b199a9214cab50c9927d4b2c54ed314eaf) (br 76 (k 0 0 0x0) (br 110 (k 5 12 0x2463255922a7545414bcb52ec87485336a97a4f9429d916439195a97232d7527) (k 7 19 0x87a88ceaea7e89956892549f2c52734c27ebeb28ee3a8c2589565e90290a9c9b2bc3d92aaea42a7ccd6b49d3f4ed165790e46857a35195a93e2ad3b57c814855da08a8a352714d19575622a4b5505765451903ab54b5234b1b3a429fb365ea9f3349c5597a5dd054ef51762a22d9a64fa465f20d3f5252126c464abbca42a7324af6a9733d)))) (br 100 (k 7 16 0x2c46a95e5c96a588632e4d32c4db5d1d44d9564f95ea089f244ab5249b2bdaa226ba224454d4b9524bb27cb124d6a36cf55d24c914bc8b1d56a9d91e4c8fe4f9aa5755e255628d15e4ca460f6468fe3c90eb6a54b944d264bd76bd) (br 93 (k 7 20 0x12a58d4481284548509267a8da9d93ea0d45194fd6a588b8aa4b52c4914d58d6ad75751d453a76452c53b504b91b4834bc67174a124c9f112875a9334ec7748d751a4612d444a9c9f2443d6a9033d1e41959aa2475504710ea9f18c915a8f227d724087f50d42dd1355fc931dd235c52a3d92f284935a95215513205232854ea090e48532bd) (k 7 18 0x11513d7a8f2419566ea928aa469492aa721c064955ca2c2e9ba46a4e9aad494a6429d027a85eae8792d53b22c6bb89414d48355ed73f5748d22c67514929069faba6e8f25f9133b53d5f24a90962c2aae5aaba2d6e21c51693b99254ecbf194a9264b13d5a61ea8d5b4b155d6b504992bab549ca7b7549898a12d49b25545454a991a7cbd)))))) (br 154 (k 0 0 0x0) (br 140 (k 1 0 0x23) (br 138 (k 6 14 0x48abe4daacaf1b4ad2e4b52345755646a66569762b52f49d6b3b12f4693e9591ea28fe4f66696a4eb12a4a716250d3b34d272a6662b3434f5164cd4f1d) (k 7 14 0x96aaca95c5392f4588c2439169297a0f3394cc8f4fd2f4d858d753313741494bba18ad3aac255a6ea3a9d41325a6049aba86bf8fb3f4bd531d49d2123a53a5a4892d50a4e4b51d588b89935150453a6c53c9d7a29cbb2449f2c5275a85daf64329)))))))))

set_option maxHeartbeats 0 in
private theorem p1_1 : ClosedState 117 238 (0x800000302000000000000000000000000000, 0x88082438888000000000000000000000000) :=
  (br 95 (br 129 (br 148 (k 7 20 0x1815154329c7f4e64e258ee48a969ea86529a297a6e928589f46d2756d295769692d4dca55b5255947f648a129672f557493a7eaba6ea2a8697a4a318929a4a51d52f9c89e93f3f4bd76b54042969baaea8a9ca52aca19c93a4d602bd) (br 151 (k 7 19 0x1253d4633249d26cb52f55d5153d52c92aba7a97a9e971404bb496ce568f585a96675ed4305064a9cb167a8d6a53f922a5264c9364f52153d4b49f22e6a5a902569355f48b59d3d859712b559a1a967726a9e857b74b54e4f515ead244a1274a94f4478ea689426096a9ed7cbdbda5a4952da59165952d2c5352f4dd5668737) (br 154 (br 94 (k 5 13 0x405371f4b92c527364ab26c99aba80a6e3ea9c53a95572d4a9) (br 100 (k 4 10 0x3056296a724fa4a3caa252aca27cdaf5) (k 7 15 0x53d335ad2755d492af0d21a93aaeb50ee938da54a94791723d552869b22c50aa48f22a54a6093f5aa7c5c962548a92647909f589227d1ddea57d0e3a92285b7485ae433a7cc12c54a969716549927d5f2c56abb0a76eab21d4ab55c6357d0b23d620eedd57d33305494348f55c6d49d4a7ace423caf27c892447557c9926e1a548af13299a947522cc12a5ba968c301))) (k 7 15 0x10d4053149ca92b48327c776e93a93a722b5ea4049f5ad9350d0d485274cd044dcb521418e6eb596b93c36e22d4af4dc672ed4123e720dd395f60284ac42838d4049152e1a90a4e505279ca9426642a59ea9b8a721d37989429f94a19b45b261595ea2a8633a9ca5286724dd4f4fe02bd24ec9)))) (br 105 (br 82 (k 6 13 0x5a4ad565332e4a749e66688b97aaee9288a9b853ccd2b0eb438e9254e533344af1fc8f9dc3499256225411f68e4faae58a1a55d438e94f0924286a3221aa723d2f9ca128ec2d29) (br 86 (k 7 17 0x12f1ee6f1d25e33ac55749d77564674e4812455f4bcf659d633327d4753c8884595e9d22502214f54f89fa7d6341115409622a81e50258c46be2228ea7e30a2d4f2247927ceaa714e93a666c93a90a7698a82a39ba329012c53350c7b2bd314bd474dca78aa5a99) (br 122 (k 7 17 0x9ec2d3b4352142441a4a20c67435094451553a7cb90835056d2e49d286169da2a94d1d423aa82a1ab64f9064d94e28a768aa4a888539d53351d3b54a531d13e38a5a9d95e2b69994ea1a8f1d4b53b50a5e928d25cabaa0a1339) (k 7 17 0x2e295a4a994353950d934e461459014ca5eab8f6578ca39915115111cc6555d2f1ed474f888a3a9ca5a369d480cd52f48ac40490a3aa5ea3a4a84b04163474748f85a7629c9955d3580aa48aa5eb2a8292877494a78e95723cdd163152e6021296e8cb3d57499858aec458514eae9831d505154961a9d)))) (br 153 (br 151 (k 7 18 0x8f5160248a729e9ea56e2aaea227f1cd1d0f55e9ba9ca368a9126097652cd4b52b4aea7a9cc6464a729b0fe44b365d96a96aba2966a8ea2a065394753d28632568d62ad1d2d4ad524bba1a9677135494dd54622848a552541375694551d8096a9c95a5d8752ad15424b52b4ef57) (br 157 (k 6 12 0x14cad444bb274732bf1b5057722a44692848e22f51580a4a514b6a02a919d874663a871769cd4519204bb284ad21f26dda3677017c3525456e25dc878e8a59c91db5a8327) (br 142 (k 7 19 0x8b2a4c9092a1c7129d5264962caa4ea0a75450a63aa4ea28792a52753ab448962a58e23ca4add13f4d4e6a2a86ab9ba53af445942b294359e6a4ea4eb69435730f455744ed2d8f5398214d275cd575dcbbd0d419b9116556949d354e64a2c48b305bb0d0a64e9baa19ea9ba6b1502ad0c43aa4a71a53a5a54a5888b294a95ec245ad57aea2a6496252a1a329ba5e95a3a90a294eea286b01) (br 136 (k 7 23 0xa7274d95b4dd624539726e97a5ca360f8ce44932408faa714e872448f4fca13d93a5588a54682ad2c4066ad3749d2d54e478e6319712ad35504ee2b49d1154129d0e23d62bb0afa869d1ed278a8fa49d5a9a97ac909b5a91e1d57123d5f59c998a8bd3748f46e6b2b) (k 6 13 0x1dc6114e9c8e65596252af4a9455252be3da4eb59764891ea54948b4b74a4d97a4e4a52d56916abb4f5272452b43c351b0bb21cea528fa5e962f5))))) (br 161 (br 132 (k 7 24 0x43a4ac79eab9a1aafd1c9b466ca9fa950b4e52b4b53d2ba86952b6a7a4d91696d049ea5a3dab227b3b4b68e85a72459424daf48a9eaaca8254a169ca7ab6a5ab127aa755c375155d9152d49b286565897b111169d8d25c56b4bd794f4aed959152e4aad94e5b55b03242abac7a8e4ea9d7a4fd11455ba59557244bd2854b504a7585395654b1d) (br 133 (br 163 (k 5 12 0x17d27b4f504d12be729a932b58c661d3964ea30d26a9e9724893264b0250c851d) (k 7 17 0x7ca5484bd274832651d2e29a9a2a49baa2a3a1ba7aab5914a4a527ebb4d4711a31dc3a1d69869ba48acab693a52a9229682506725e9929488b324a52ee6a52e3b370756e9a25aa52435352e4995d94a041c367b11504b12955a1257a1776b57d59595294dd419c93930e88ab34b2736127f455055b5753717b352963aa7)) (br 136 (k 7 22 0xb53d5274bc994f4a12449d869ba7aa2aae919b2956af927a0a764551997ab5250925a8266eeb52b4dd4a4f62295fa0a5ebb15eae9565da2a4493a3d55ac92c41dd3b22d655ad2faea96179b2d648952d6149c5ed14b2d7458cd51553854956bcacabba7a64a754b4354549cdd9295da0c745dd275aa5e8e93b475594be2a46e6b2b) (k 7 17 0x1923aaf292a7a9dabf2f2ecb147527484585495148b4e4d2ac9764f5270dd611fd6b4e54f588a3b45495aeca9293243ab2b095aa49dd3d495652c53746e820cf715068296ada43a76b5a9f470ceb89625aa452522c9b10e459ea6894f3910f2b9a96551cbd4d55718d2527561564b5a2ca5366b2d28faa29eaab9a292c9d4118752d475f4b14d54153ac33d8ec3529)))) (br 151 (k 0 0 0x0) (br 185 (br 175 (k 0 0 0x0) (br 133 (k 6 13 0x9aa528eaba2ba438713d095bc2ca5ad451d5166e1450959cbd26696424994d68e6707554490d6d6751c7f5390e27a94e1c874d66f6b0995c539215291d56b9bab68f0a0ab4452f47986a6b1b) (br 84 (k 7 15 0x10a8aa1d455451592aaea794ea3da4b94d49928e56a3a5cbd49594e3da7ab2ace9d9724cc2428a7a9aa8a5a97a2f55a1c656478fa458ba9f424bd5949fa76acc74715048ee34c8cad0e3d9251ad352c4752d4bd1fc7b46d4f11) (br 77 (k 6 14 0x88dac3047e86a74c15ecb51b4792646f5726a5eb2e9f957406526727c4e9825a93e958ce871ec9a895a4b1124a5e9a2bca131d50495ca45cc06ae73) (k 7 16 0x1dc753d4735ad3d21c8f14a349923a97a9e9c51b4dc9fa765e9920ee5da0ca73f95b111ba5ea57290872455b53d5751d563d91e5a85d8fe48c3501528f54f8a52e4bd07127d6a5ea3a64c445ebd45293b5a97aa3a2b0d2c47aa65292f48b244a72ad3f33ad68d8ae479fd0735))))) (br 133 (k 6 15 0x326d759295495dd454f56d595674e597404c98d91e23aa2a836733a4e2b577516933f09d5c499294b5b3a4eb5a9247d6cc3b3ecca7e60c9d4965ed6ae8ee3fa123391f4b) (br 132 (k 5 8 0x17b1d5ed25aba3645a563daa4771628e8f6a594f19) (k 7 16 0x8f4747b0b51a47b5ac9d2f48bb8a4a1d458a7a9d29c7b07553ab4dd2f48b8e85c96256932448f68dc9d356493546c7b52d3d95c4547033ac6769284ea9cb122e3a3d93e46c8f244c12c47f3d48b28e8aa8b3b4ac9f9a848a3a45aca3daee96d655d23aae93eb2a5a6091f4b8c893d2c7b1fc6710f2b22d370d14b25525452e5152648b54b2a30a523649921c91294c1494a99aaf63ba3701))))))))) (br 83 (br 92 (br 136 (k 7 14 0x11386962ad27d454fc5acd49d5048d7aa263c8ee5761a91ab2a48559d53f27ac6aba8d0ea991b4b13755a8ab4d251ea5dc8f3a8e20968faf8fe1c43321713504434d53e1f4b5244ad558a2ab532bb1ea3bd153d3a9625195e434f2499325591a429babd) (br 154 (k 7 20 0x99229fa863da9e99aba8d1b4792d5251523e96a52932bb2c42ba57ce5ea2ca7a4daf4528d92f4af28d472649148c9f09f3aaedea3d5472ecbd9e805ae23f93e4994a3c94658ce4994dc34a3a724fa871b28e47a1a9c8a5375215d9471dc5912d3f264a52bd7a989365ac2c4dc544351a9084da429f95291c2ca51dd375e8fa929a64797701) (k 7 22 0x5c46d545014b5313647b40c9d2d417f458da3ab4e1a84a72819b2809658aa943d5012b5a6990f586844d5a379370d69a064ca129c9bab12a42168296a72a29397a8e254a629eaf42eca287bb58c2a0aca91a2ca35e976515322f54aad2264e95e9b86a12b9a62b08508fe4693aa094727521243654c6d651e7ebd27cbb9e828f415a57ab5a370d4f44ca129eaec52a7c2357adaa82b293e5dce4917a96b0b))) (br 105 (k 0 0 0x0) (br 94 (br 128 (br 154 (k 7 17 0x14f4e55d51d5f2c4954dd594c405b3699abe98956099c55d20cab22d434cee60d2472ac831bec21bd5f22d9ba784dabc6d4c5671d4a930e8b53e161f4754c54f5955f4ce4214e6f6b26e4a906558ee3eaec4ca86a3a42438e257a6e49a942f85655ad62ae66909235dd33a1a6e50ee659d073f) (k 7 17 0x53c20caf4de724e9374cd4f2c42148b5291b4128e4690c353f4a4afaaea8a72a1aca9f976518ab28c691d47d574b1256532d2a422d1396a6ea195285a12ad5ad435cd2d59c9d20c8b9f8ee26c779492d4253f22ca93a96d99aba2473f284774dd614b5470a63b8fa89a524dac3434cd2a2864524cad5854b1d)) (br 142 (br 132 (k 6 14 0x770f2688a6874cc7d2753d3f976419634302b59d3a58a6c931112356528c93584a64d85f4ce7aa5abaa911648d4355d9b2c67222e82b4aceae8d15767e17e7a5cd270b) (br 136 (k 6 14 0xbf435156952d7313fa1cf4a35b4931739f9269eac33550527183a2941a589d2b48b9993d2b70e55d156b6949b5054b2768655e270d05261d5752d8f5bd6127541a1ad2b3943b6a6723) (br 137 (k 6 18 0x28a3ca7e4193b0b26ca95bcf53455d9fa629c92a429264d9b214cbb51c6f5786b4ed5d3328ece93b6b1fc5767e9b93a4e5595049d86d0d2d) (br 133 (k 7 18 0xbdcfd3d19d451dd4b55c7b296a91e6ce56a8a9aa8245afe9c8f658953732c29ca965493a9fd0c5f2bc9b9354dd435a53d4a49ba2845ad7376bd571e6722d2b5cdd355793a0d22f9e49d59cd12be9698941a3a8c5d4bdd849ba28a5a193ab38a3d853134f675a696504ad67535515392ec8b50e7e26aa35a4a54e4bb2849dabc8c9caaea5ace548775ec7d1d4871e54693a1a5090693) (k 7 13 0x15b5b5654d449f0e5793a1e539506d649d454e4a52bd415b6978315943e1e8a9c871a5aca9b9624ea83432aebfa8222ad24f54558569a5a6ebcacea3adb2350d6d26d16b2a469eaaeccac2a588b1d4a14e92733))))) (br 86 (k 7 17 0x2561a3ea34f52a44d2eca52c53f44cd5033a7f651075d7a941a2a72153032bd451b5419ea26918f641aca791eaa2a2d3d19c55264d1132438f63eaec5da951b0a3594991ecf29eabe1a177455b4991e49ecc53f5053921aa55948390c2c419625581f48caf24ca349dea4296b364672641ed0b28e4e79246bb2ac8d2bcb1869ba0fb4352d0b2c4a2946a5c8d574cd4157d95216b5d3d0d2ee7b11) (br 93 (br 133 (k 7 17 0x1d50d4dcd14e43a9ba409423ca7e14d434c4a30ed0306651c8c773f95e9515f48cfe3da863e81d14d1350c34a8c519f4089ed21294f21c50d48542994f43396a9d12328cf625876cdace874dd354c487515094fd4952d131df122889aa7a3f09ca521d57b387f09cfaa18f683) (k 7 18 0x2823eb2b0d4e531354f5099afa869e90e89a067f19d1fd475952d4f607290aea7f3328d297aa4221e7a44e9e23a1aa5bd52328d411dda73553d20c873fc444c5ea6ea7a3544193a43cf49950622a92665195e6e96a558ee43a7a50c534f5394cc6f20d373d895584a9484830747f1b533308fa52956ca8ea4a93951952f54f6066a8f54f47720cd55043aaa2b0a823eaae6ab4e4196a9e9563be6e2335)) (br 136 (k 0 0 0x0) (br 156 (br 133 (k 7 18 0x24c952142a8e2a28d298a7e4a99d1b21c9aa0d4564d27ada82499314356b9b84591abea7a2c2b17ca88f29494a6717d3549936348fe438ee45896af44c4f6129aa42a28d252a522546b24ca53c8474249344c61514ad92691a9250ebe89a1a9fa4e9ba2c9e902848f29aa8cea1e4b2509240747546d452bd0951c9b9eac2ca92aa09515b5452bc6786a6ab1) (k 7 20 0x26e629fa6e7a94aaba8aa549d795149b2ad5750cb52cb3d2848327a4dac55d94a4226d6d655472952755d455854f137214cc48ceaa2a8e57906f52c66b0346c3a8f2258ce565a251a8a52871418af28dea58c343750e1167520dea58aa309)) (br 65 (k 6 13 0x12959d350f30b50d2126a50d85134353150d7148d2d49d294d50d484eb3d28a36aea5a42b1293a6a9ea42a1a52773a96a8693aaea2628646a0b268d951949039aa42f5) (k 7 18 0x545416554f5b43aa95453d53556d6b4852724ca8a869092661d37294ab9aa4e4b5294f48560d5b50d210829b94a558eb3549ccf030ea7aada9bc6c4349d3d89d33971355574f58b46cb51d4a9498962968da7a6762d4f5189a9d56d1dd4954537a182a35759d7fa0a92a7c353d4fe470b1ea2ce5191d4b50d5d505492867a52a7e274755249fcb5432a64655c24a1a4294a6313)))))))) (br 88 (k 4 12 0xea33a26ca922bea123e9baa3c2c9f0fb11) (br 93 (br 84 (br 76 (k 5 13 0x40d4344d21424a340515494791f44945b3d93e85c441d5ea6acd541) (br 58 (k 7 23 0x12298a4689946abc2d094543d4d527e7a56a26a293b1149415b435ce7eada8aa3a4a4452551d6756d4327e2699a2a42d334453a50e123c87951a631d40ca3cf606378fe488a651a4636ab65aa3288a624aabe90a8a8e8f28aa6735) (k 7 19 0x115569ec9110f1d4d4835046f27c2be5b4746f448e236a264195e4ea4a4d54388a2aa393aa0ace84a0d9357c88a8ea0abf13122a34cc7f4390948d351fd3ed51f42ba89ea59314d670f4831b4a36a9012bd4157d151e503568fa4e942275031e64a81))) (br 133 (br 76 (k 6 16 0xfa8995e9fa46a1a3284a42d51d43aa749ac34831e4a0a064197d191f5672548f5dd7528aa1ad6a5aae47aef372bc87869436aa6290ab4a1) (br 82 (k 6 14 0x27509485393d50690a92a789f89ad69fa0629ca5432b43f8ea4ea5236d7d1d1064f8e23c902488da3f89e87) (br 86 (k 6 15 0x1aa3f88a627548447b447d2746123a792bc19c7d4e5576aa424e95e688f35f2442f94690a7e085010dd06578f281a1d4109b8aca214479af90ea090681) (k 7 18 0x1291c4894748e9bab29d4910e2812bc8727a75485aa9a93e3c90e36a065189a27e2da123ca86578aa43c75034ab450d20c9492951a4698b54832428759d039e93e4a91328d0327c831e5ea2e26f584895749f21d13405691e4838ea1aa0a7412a7512a814fd2127dba12dea38a8419ca39ea260a234a7e37a246d2747d3d9424892a20d1350d034e54527b0955d3f254912750e44d03284910ad3eb5)))) (br 140 (k 7 21 0x5961aad56499204f655ae234afaaf9eaa54fc9f4c53928ca29ead54f4439654356a3793e6c946689eaaf9326acd4b2a8696ca49a8448c238a6aa28db3d5aaba3c90248a1a21c793d53f5155d564812455a4f96557caf4c943110559233f1e55a4f942266a1ab495374a1a961a57a5a1e4952454328d5d4f4a184a531d) (br 86 (k 0 0 0x0) (br 154 (k 6 16 0x5b4dc91484872ac4f92a43c0c4710e57c3444d0c0130d4553728ca54aa3ad91f51108728e22d54f499b44b2aee99a821133320c9121d45889464f94a1f62a19c4cd0e919ec9527ca32461ab5) (k 7 15 0x12d1b30d1f53d40cf520696a7a40aba6aca5012675d5a54f224451b56a6ca1a4fd2b5d525851b481364872550d53e8650933111a29e93aa0a728694a419466c94280a531d05593f1140d476e9327aa821130957451c44834553d6a892a5243a42dd3d46d4555d4354a40da21eca51a4812ad2921e3a7f)))))) (br 106 (k 7 19 0x107294c426f1b545572bc672fb3f2455d5267a9a91b3907e44a8a4ea929f8a26053f51662ae8fa57922ad44ca2a26a4aba9fae2acd1d4f9aa2a9393a3a92635a523bb0254833a4d4f49d3ea2a4651a264cc6d2351310e418ce8db2a3a8ee89a24af274ab1849fa455b1109fa2aa24ea2aa395248a8288a1709) (k 6 17 0x44d6548d195149d49549147869710fe1643a0654a8b414549ea6252852a32b0c6d15515578da16a390eada6e9354424672a2ccd2328caf86abb352169aa3251ca4acb02ad))))))) (br 87 (br 67 (br 71 (k 6 15 0x3d44d034a4a542c4951a52c0452cacad1aa5693a2a227abe6adce16549bb5f124814349d2b59b59d0b81899424d54962688aec630614695a8a932b9951899a2c9) (br 59 (k 7 19 0xa3cdc8b2028693a5a91aaba162848e4ecb62ed5742c4b5dc8d37d0d9b59c0c9469222a89289354bd1acd92768688a325305ed12350b4e4b5494c92ecad16c7ba2a5a9ca528ea4a89a2a64a02abcdca1a1ace8db36630ad86a0284a22959ba378d14246f214dd3885aab49127d012246f859428c982a3028d0d7b85a26b98a65073655b06324bb3748d26a50529254d1a893250cdd9b60caba3acf03) (br 81 (k 0 0 0x0) (br 53 (br 129 (k 5 17 0x56d4495284c93e95268a125a95a859424fb06474fc8b19c6e95a4a9323554257d17371bd25) (br 73 (k 5 12 0x11d4a551294ca548b2248debd494d52d40548985a323899c5ec449108ec9) (br 49 (k 6 19 0x18569444c91766895a5096a45a16344b8aed2151d015a70e9ca373b2650b2d46aa848baf9872d50b379012d4ad494a19b99343) (k 7 23 0x15a44a163de1d572845d99284c74f5364611a4d521481274bd3450b284ad324b5c38c94591c286ae5b17668892509225a992244c93d72e6aa32859bca39694f4c9356761933d4656f1be3a9495f8894c86969274a66496a7aac256a324d62a6a87d85cdc80b56ca9431bd3766c8b8e96aa8822e3ac10cabd1be162f4bb285258899313)))) (k 4 7 0x224dd4048b2849108d3268e37b371d23b11))))) (br 155 (br 157 (k 7 15 0xbd4a51d08d1c48f649731505ed0d9d24d615ac8faecd4a1a6b2513292a525092a58a6a6eb4c46a6a5aa325e9a248d7d19265352c46f474912e54751976318c12f5412829a972bb2c4bbc768624da70d) (br 148 (k 6 14 0x474bb69d494d57357d3d4bc688a13d49d9696a2f67a23e6b03192d31512f547484d37a97b575478e96b13374a1a6a69c0525) (br 94 (k 7 24 0x15d3d545474a90952d4d122d3d9794633a16238ae19eb6bfc0d266c96280a3ab58b0c0503434b53d4bba1815c992a57f498f26c976ad132952d4712a2d18997c4f58719e16379ba9a9522e4dd1c4f52a5431bc65215328e94a4e92a20285a7b5f44d792872f5fd1d66d165a9ac8e889c35314748b5cd3d85a6a42c85c049d1bd4677) (br 76 (k 7 17 0x6c9128d34521514929628a9ba80d0c932a489b4d191bca52a5766c9aa96ad68da3268a2a6e9a6434a537603350375691a379720ce68c34d5a88d145a0250c2c47a6a6a9a68c931464a35e49127501859a2869b277) (k 7 18 0x12f42c6740d475046f1dc4d51d8594a8c8de54aed1508b9ab24d32e48ea2a6ca3281b448ac9485ad4bba828ead62329aa3a459a264c2c64c0686d992692aeca35656752d5b344b922cc91733523e068a92f3452551d1d6991d8998c514f54b6065aa628a92d80a7a8c91912ab8ad56d285493453d5050122c68c36169eaeaa3ae6adac2a19170355d1b5acd3454b534468c366b5f))))) (br 163 (br 59 (br 105 (k 4 10 0x99454ad28513474d14a4d537509) (br 133 (k 5 14 0x19280a6a5d94aa892a8ed0d7b28424299274669ea3a259765edcc5b66d4b) (k 7 24 0x6497acd871324d59da5252d734360751474324815a6767aa269792144d015ea528189d40d094689d5d9824c90a5a94244c2561485015656923680a43294ed3d2771517a689770d13d2f54155cc184a0264a263462a46c755662d835fcb661c99324bd4f4d510d405651fd569da2b1d48492ca4acc0cb9b9d0c485726ea2a6a92a5a97668a3661dea2ecc9305292d60735))) (br 53 (br 43 (k 5 19 0x4a67a19a4ae197233a5e89b36c18b61729ee4e7694a4c6346c7b085e4d736ad83b8a52d340d43) (br 35 (k 7 19 0x9da03352d5092a53d5fc67425012945f56cb55e8fb0b2e485a6ac2a5b1b2132f121339528de0d292a285a3ad593ec19525ca5e8dc4c9492aa79a256afe8496a8595215a4fa537b97943030d129a4a324b919d0c56a5e5c8ad8da26c198c14ac92c6e26e9aa8ea52d3) (k 6 14 0x56d3594a5f031826497297a3b434ec932b4b51ea90a7a60a6a8ea1a3ec2d728986e2995f3f9029eb063ea76a1a525b14a589ba56a166aa3a3eb4cbd))) (br 105 (k 0 0 0x0) (br 47 (k 7 16 0x1c43fcbd25504d14d51d0ad95abe2dad68d91c4ecb5356a286a6a8d95c29ca452d5f424e26aa2a64a8c19d0d15d6b474d561d35ad8770b0105467a8ce5491d9b52cad27eb6ddc0cab0bb45525324a1a88bd3463a4c8f5948678595a3d83393eba96b294c515436bf130452c489494c92d4d558a164895a44a528a9926ad7c99519761925e9fcd5284952ed563d8b743) (k 4 11 0x2baa2a4b515b4991fca14a54357c7b))))) (br 171 (br 59 (k 7 17 0x1764895a4ea028aa124cd0cd35451b2550926d4514535454d922499a1a36425a71106f1457792844d926c97b4334e3a4c93e5ecd3525116258727d739493940491294d53255d3d5114551b9ae0c64e6c1ac9d40513319024fa3a5d89aa3a9ed0c2bc4d9b1377313ad3949353649d284ad4053219f4ebba92a0a6a25d0cbb62d131ad732659b5ec2c14cbbc595a85a36bda3b2f) (br 80 (k 0 0 0x0) (br 51 (br 53 (k 6 13 0x4ac8e849298996a710cd6a44a1a80a3a8493257d0d898fb0b10c9497a9b0ad4752d2c501649726e8fa86b4d43) (br 71 (k 6 13 0x14b57ca5a8d292ad1b0ab249aa929a383344b92c47d86abe28a124ca5373149af95a9ca1a5dadab9a3b1308d2050129592849b268b4c24cd32b5a2468a33e8d131a12869330b) (k 7 19 0x8097649a1b5f252c197b01455715b50d47567496964d656238d52f4858590b56885d7c859bd2b15d462e4d950509344ad2f47d26485d44852ba6cc9686216a191ee60135f16a9ca3a649bc57899354c543365294bc4a6be97c4c9f559112b4b9255014250d345a69b))) (k 7 18 0x64a3c9f26cb53d44d50bb49ba889725a9ac88a3a60972269ba5190a6f6496a4d92aa1a028a9a2519023ca2692a3a929ea5c94a58a16d34354f29f9b61d09344b5c198c4f9a6409b24a84d4e2a4b261658a266e98237603291a28e9359caa2259150716a9725ac449d6492f4fa86ab097cad510bd9b135809a286a26178ba858e293192c1a86899bd362228495285a4d1318cd6bd)))) (br 53 (k 0 0 0x0) (br 148 (k 0 0 0x0) (br 179 (br 59 (k 6 14 0x8aa7252a1a7aa373552d195444c977889b2a58ae558569ab3b4d53953d2d649a2d34bc84a2a92a2264aba56af75197ae669c4cbb064d45015595b03) (k 7 20 0x3c9126495a4251e68d7d0115d7746c8f2d51952539223092ec7a8ccd10c74baf8b628e560123888e468c65e94e36bbe4caf9569ea2a8da4a95932689114d8b684a7f8315f9da3668a4a4c9924da7ea586680dcc09d1a389367aa2256915405322baa5a7a8da7656c45016494a68b4c2ba68b366aa5a5da034125a6ea025db174506280d251b0333997a3ab9c4c2395698a7303)) (br 129 (k 5 12 0x14a5db26226865a933352744e4bb4048155cb48d18c915c501304b5a1a16cd95b2f) (br 105 (k 5 13 0x2834f4ca2aa892a9aa8abfa72b9a873b2ac9aa3a55a768ab24d1) (br 205 (k 0 0 0x0) (br 185 (k 5 14 0xbd26491454c92b5193553d4d55925b1d4acae89aced1d4e60295a8d0b) (k 7 17 0x4ac2f53a60976aca824da5a8ea6a8591268a334307f4d51d1bd2b464812b676859414d50960d1d4b424b02689aa9ad85594553b192809366096a56912672c2509832b0554950d474ad4552d4aab2a08fe44aec2052d475594e93b2f5768a932a896a449be878704fa6abfa7a8ea3240e8e7626b01264d1224b5274f535515494d13552a909ea44a5a608fe5c942bb22ac9464b0a4a8ac7686ab)))))))))))) (br 147 (br 105 (k 5 10 0x355152753d4b51d3455a92b24831c4a151e3a98a9e2c49d20e1a96a4ac1) (k 7 20 0x1714752d4c56155cb92d4a5235924e87aad5a26095a28dbaa5a4213635a6a1d8e66e90ec1906c13263b0b494d54645891a26ab553d2521d824c82248e398de2d8eb3527481264ad68852e4ac18ec342e55a4e8f28d952408d64184ea8292ae48b264448fe4ea4a4cb24b115b1d51a529fc44608154c4d92947d2c499132afb266a6a8c93065303145649164e9a290972989826e8c992a1a96a2b13)) (br 67 (br 93 (k 7 17 0x19cd13d499464770dd0b1ec755a9aa48992354b5375524ca021c54a4ea16a32545b051375523ba325a8e2529252d4d94a956732ae54992a394a5aa1a9693a4c85a952a388f2316c65358ee23e3285c0c1ce52b7aba86a7e8888f264a52d6160e68f294b53750354c4c7f) (k 7 17 0x4344cad4550928c36622a3a6a84a26d527428512458d63f8452163a928ff094d52922dba1dc69214831d4654a47f22d3a4d92a10c09a1206e4a49606459ac479d4a31dc68a7492a1a83528869162f88e51c2d0126c7740c832255a1a25091a4a93656c2d6ac10fe6091a529325696ac9)) (br 163 (br 105 (k 3 4 0x6eb05152645598277) (br 65 (k 5 11 0x42d414943e96a7aa16c935509a8a163a9526e9925694a9a8752acb15aa52c1) (br 59 (k 7 17 0xc9295a74749321b3b46cd918762d1b44f26818b5434b909d5aa2a64a34649aa609fe4664d0d30531404c93d51b9d90394d446c93b2645b86864dccc12d6067a9a28dcd440aec7d40d3524c6b16c8d2b4b552d713a992345328d9470b) (br 53 (k 7 20 0x449ea94aba92a3abb3050144cd12d4912b4648c23e9aa1d56a68a268ea345da022d91a4896b352c41823f244d52370e9aa067f0c191ab689c2c69d250ad1b6096a548d127a5225373899762192f27e988f2968ce97a53a78183faed2f176a92c4ad42d4f306464723a9aa06a08a55a9355c8fa6a96264a5257) (k 7 24 0x5a9925c8e26715d6b46c11e1a2ba126aa96a30ec2b474b11ea86a96bb12c7b202498f28daa449c2c9596c2d9cc994a45c85061a71404c9a8a529f8bb54962b6af662e172325a948ae9f8e65dc0c0ea3733b362bad713))))) (br 59 (br 105 (k 5 12 0x44d1547495518b6aba9e898ceab4d47f34529344291bc615587e5693a648ea94b050b) (br 171 (k 7 16 0x16b115045ab24c129492ca4d5294c9474a392a824ca2a5aa2268a37350b53a8fa889aa6893a224d11f5564c8ad64a340c238d452919cf55a992203292ad829b0755ca269ca529ea8a3c8f51e49d6495a6ea3a3aa3aa093a2d49d949eb230a52385639a4c4340c6f0e61d87e33e2ca327237a5f135da130b) (br 148 (k 0 0 0x0) (br 179 (k 7 17 0x1514256d4d4a32951b2828492ad13d49d24a9a9eaa094ab94054f4d5595756d2b5419d91b5596a4e8ea4d50980b044694a5696a4ea5a60935474a51847d2b602c921a4ecf52d66a848a59469ec8e3297aec17660cbd73446a2b6a3b1316a1772f24c5ca634b5151328cea4194b648d14caba8db070b) (k 7 22 0xa8a6a9ea7256c8d492055d2ec934ad1b1cd135b51928d835cccb97652b02bb4b583354c9264d12d4c1204ad6dcab5bd09918ab5ed6f8990d446568ca374f19c3e82ac768da8c6ea366adcc8348cad306a22d44b0ec431bc990cc732ad2320ca53d4793450d3051b9a8a7b06333b))))) (br 51 (br 179 (br 77 (k 6 12 0x182589325ca226a993233256296a3a5c982568fecd957130ad2d47149511288ea48b0689a4c649826c8ead3) (br 71 (k 7 18 0x1d12569ea588fa6aa32689b25ca8c51ae67a9b2bb1764ea22929724696c8c852b04c93d4792ecb9444a24e889274a32b4a5174b946d113aa4c609765c8e2889cc60a4a4695a5ca226a992cdc4c27496569623a8e648972469b299119374d54048d51aac14a8099245b04f5224d5444a2488fa4c9563a9b2d3) (k 7 19 0x10d4259b52d2f444c930486a22a595a8ee4cb140423c2d3f46cb94ac5c9924485a992952e489205762d562346bb28c8d2149122e1723111324b5a5a565ca6a52cafa96889aa64a34c5c2f268da76930e65a98249962a2a36d5a7e55b371315649582849b23a9a2d3))) (br 53 (k 6 21 0x39a7a28a56ae8cabb3258344c5b344930c2c14243aad4912c4ad1225ca3a2d59240d828d0f53256a2398249a269b135304c9918dd4993281a270b) (k 7 20 0x1b268aba40912bb156c124c4eae45ca44a51825c9cc60c4cad4241d4ab609b23e9aa4c9928d2c4949ea6c9a246922528fa304ea346122ed3264c2c29582259b258a226a9ea488fa4c956d32d44a64689a229895a6aa12499326491258a0614ad9244b1424995c90b47471325254a43f214ab225829b))) (k 7 18 0x4d94a468ca9e91256b04713249d35445184d10e63e9aa649225890a6ca364e8e241946b51256ca26529a66895a3e962889aa304ad35491344149aa9b5a9d44795a5ca22588fa6a992325a6688612a47d4751523d2d435093451334cc14daacaea3a3e93a206a5184ab609621066ec2d03111a898248a6d6b29)))))))))

set_option maxHeartbeats 0 in
private theorem p1_2 : ClosedState 117 238 (0x8000000302000000000000000000000000000, 0x888082438880000000000000000000000000) :=
  (br 95 (br 133 (br 129 (br 100 (k 6 15 0x20d063e936a5205551069f264892e5054c42a6972049f82a4288a62ad26e4090abd304999faa0a9290a229d) (br 156 (k 7 18 0x1fc911dc8b4c54920ca7262aaa0b3f20a2d73f5d5519e9823c9059894aa4a6b5b5045e9630d4c4710ac7917c813d541414bd1fca518ed64b88b545695ecb13065f4f1534a58b5ed6e6893fbfab2a7a8337) (br 191 (br 65 (k 6 15 0x2c4bd3f65282a424cd6c98af63b90252a432f44456d7b59d6a6894b495dd0d4dd3f0ba8694aaca0a67) (br 86 (k 5 11 0x2d49d435326090a6196a52a7d6b4cc5b96a4891242b7eb5aeea710a4c9ea9f9fa9ba9258a228b) (k 7 20 0x1496a45cf5494bc7a90a33a6e82913292651148462ca72dcb516e619dcb625ab61fcd62944729cb72d536434a7215372649109729444dd57d1622cb74cd5f174bd24294a0aa533d541174d19d32be90aa4949539b22da5e98aaab5abea88eef517cc130e529083bca56b52951304b730c672953f82a221ac6730e1a9f))) (br 170 (k 7 25 0x54c8930c911d5592d54d5455f4353d2f4d1ac245dad77374674fc830b5645593448998cbd11524a509ed7ca527d770aca7b584c51644dbd874f56e344ce4167e41d6c9ea6a2eab495a45edd35246d6d7b0ecbade99af6a98974f1a3565294d5414fd516c57522d77224c356d61b7aa64baf737) (k 7 22 0xadc14dd3f56d2449f19d3757d0d3733d2049eac54f04c93a3e97a6cdad954cd3719e62a89634d4bca529f215249ba925894a33d04a2c449ea8aa6a7ea098b3f69229b3d52511265224f541515511fc994450616b5355ab4cf6b69793e2e51115a4bd3e3192e3fdacbd4169e2a6acac29ea7ead912a0a6a94ade6f71))))) (br 136 (k 7 20 0x2e93acaa52b6a9ad3504bd54d3527e5a8c697a6ac99661ca7f554bd4560d712b4a12f5864e87adfd4b60d35a0992a980ab36b6a82ad53535246674915550535052aa8c23faccc91f4bd5fd8318d2f66d337a9bb4f1a659c74890bd618c66993615a531fcd925c9b18cc35bd6d4768a41a92bc82df46ddab51d998912b533524dd2751ba78b5546ff0d) (br 122 (br 153 (k 6 15 0x416bf553251d5dc770cd6f23aaa9936b1919aa2a56cbc1ff46b5abf555853d4754d2d5414e536698439323b99d677f1a3bfa5eb3966a9d3c2989cd351d264b186a9235aa737) (br 89 (k 6 14 0x2829d4e5511acb125c58d14a39fc6f1a30d474ad4c5b2358fe54b225e97c4e94a5497a4b95a2f56b4906f339624ca0c4c95a5ea9a54a8ea58febe8de5a9075b) (br 65 (k 6 14 0x5554122ca9828ce52a62a48d37f52cb91ec994bc4fa5e9a8ce94922348949d5325c94b5b056e92b78fca8c6d7721c771fd0dbfe0d7b) (br 63 (k 0 0 0x0) (br 49 (k 4 9 0x12e348fa991ec771bc87294b9) (br 41 (br 169 (k 7 19 0x5555f52531295353251d5044a4fd2956e9fa62aaa6a8ea829c9a264856a73b732555b5abf3751cb11e61a42a369f93a55652bea0a52a82a4a6a2b54929672af9054c535a39934f2aa9cabe263b71bd51554baaf2bea8ac3aa29aa728eadc7ea39935b) (k 7 20 0x54902439a23d88e2e932754a4379a29d284a4aa2a5a5e4ea52a514a671f5410f698a9286a2aad26e529b250a52af8de439a2bbb273931640a9654c749ad1c0fd3929c7d11ca11a49d5dd1d4a5162f8de3394b5b)) (k 7 22 0x11a3a228c275174694d43f19d7f474ea8293a2e95a9f504148ce56a0442a8a4e8d2991a2a51f453a1d2f1ec9726a828c233a5268a5e50a2c264a546d294d4911ec97a7a3a688cec9a5e6b0671729895a8eafe97a9250a524e8fd16528875b))))))) (br 108 (k 7 21 0x2731b56d3f504d32a4a393e2aa4f9370d56d354bea226b0d505372a63698a7eb50cea38f651d314dd32a79364c672bd082a44b12047d51c83585511fd215249f86a629d1621592c66e4f8f604506a9a661aada5e9fa9290afa086995f51b2e57a9ca62a0ab44e95a9ca8a2e35559c7d5656d4e95a8aa8a9c95333344b130c972f5359bab71d) (br 164 (br 138 (k 5 10 0x26f292e53551cad15ac913a56d4a9b8ad2cd336490e325479a96aaaa677f2cc9146cd354e5285) (br 134 (k 6 15 0x4bb0c9b275332cc25c9b27d6a5160c7f374c10cb4d18c1029d2869a589a6428d2a2aa260a944b95599a8ea99665698341a8abd29a9bb1632a99ad4bdb8982a78fd9ca8f35) (k 7 25 0x29433af4c15e69a42aa25d67a5aab2588b52f6a5a66a8d554f54d4d2f4c146e52a2b74c94e57127226245a36c3274b354d335e841cc4c160c61a08bd4e49f64a8a246e2aca7a2e26b1dd3e4ba96418a6c5ab631adab5274c12cd5332575515332f53794bf4155534ea30b0c9b54d33305472cd6a54972528dd5899251d5326cb3214a55c5291ecb74cd4f324b15ea7335))) (br 94 (k 7 17 0xfd5a598fe4e992a996aa3c1452c9951d864da9ec1a66a98c353cb354d335055a414b364cc453d8664a66a990652c843eca51d2c666bdacebba96a2aeaa9afa13a4d94f3330e3a8d9660f58341aa225cb356c344ba1aa594a5496a26275415292944194e5cce49928420cea828ce42a725394aad1531d618bfaaaa0abe9bad694a2d512d5314be6653ea621c7f599554ccb70ad2f4353b9d) (k 7 20 0x55469c89b8ac2529a31d5654f544b54a41b6e2a96646948982a88619d47b569021d53eb0a8e1d56230e52689a690822c9f5692e38b0cb8912c1ab33329cd18ecf4a8a363c9a22953e2952240857d6b2466661aa652a96449633756a4215abbaa7552944ec14c129a53d163b0d))))))) (br 138 (br 134 (k 6 15 0x186a9a8699274d959d3e5995a61a966394abb8c3a3a666cd347f22427cc32cc9135a8e3f859adeb3abe8cdfcdd34d5799ac416749b8a8e4ae7609d476ca5b35) (br 126 (k 6 14 0x4f5374a53127a97a629bc6d4327aa1dd68694ac298a7a3fa66909a29b9295c63a53bd49ea144f5d56756d37324ea5b94e091214eab5376527ad2525) (br 130 (k 7 20 0x27a5ab0cb764d8310b4351c9eccd45544698eec32d49d95a52a899245833ab6c331d675deaa3f92b8ea8e59e673b1ec29d5a4e96a3ea66b39552d65664ae29a93f110d353a663186e4c97214d95a5253a869be1ca95ab65310a74c4911655a9aa8e5c9b32d) (br 136 (k 7 18 0x29e525aa369d8f6c19663f8b56199210e4eab49199d25354bd2d474122c356a3a549367a93a6454e648c1ab499224c92452f4a66615b29f0ea8d549d5ad0c2a5495e55a4e83b5c54d21c8957d674d49930d5355e66187276b6675fc7b46d6f1f58150d335acac6e8a6ae6aa7aa8ab682a5a6b6966a2aae5cd6cc3364a74f94d64a5b25) (k 7 18 0x9f51cb91e57b1fc914dcad05d978754f8fe3da65335244c65e5993ec92d40dd439d8c64be6696ac49d29c54d494c57f50c7f688a6a62995aa6e6489d46d6246d4e1f5214bd5355e67290b8d551b585675296645902295832456754ca94f9924a56160d5754d4d9988da7d574dd4f1d))))) (br 108 (br 129 (k 6 16 0xbd4349d16d59525314ea9a5e9864356a9f9d52f4f44353b41525504b97a87aced3d2c48352529505314e90d5aa5e9f04ec15114d61a94a3298a5e9117b391624fa765a9ea98a7aa0a5ead) (br 130 (br 78 (k 7 14 0x2773d1d52d545474944ae9aaca8e96a52a8d4c830b72ce6e95ab64b93629a86a38ff0d56c8934d4ebe906555576153f56e4b1d0a78ea9e4ca5610c7f50d475ae4a5c96e41d045f6368ea1aa093f21c7d54d5551d97928455397246d069f) (br 94 (k 5 10 0x172a47d4b4b72053327ea8a5a9b2fa96906a8952972cc435354fd3756d065152d95a9e99) (k 7 17 0x27cb92a51d102948fe488d2585327d5040fe9118c831d49f868fa504a9a8695ace9ba671d4440f6a78e9067b1c45d1f54720c811cd3e4c8ea95c6d521ec5d1cc754949f4cd4229ca15152518c6926d415ca1454d25a38d64d93e538a1d1d394dd5b446a2948a8a8e4da86a9a6a9cc967e29c532cca12a53730c994ae36b5))) (br 148 (k 0 0 0x0) (br 122 (k 5 16 0xb8ac5390e53754d4b1ec9b1fd425b93e56962274ad53c755f53c6896227d32598fe41a6f35) (br 140 (k 5 12 0x9f2dcb125d4e48c453b053d451b88a6eb54bd2d49481) (br 134 (k 7 15 0x1865893e994cc7f2040aa831fcb74cd534ca7256af5250bbdbd5f4ecc3aab0604556d44d330e8a2d695a76a5d451b5a8b88be4e972ad4856d246662ab514ce4b112662f4cab5aa73320d474ec7f13ad1aaa720c49b0155e96269a8e50a9cd1a281161829aaa4b90a4dccc8927d471a64b1d13659a3a43a36538f24dd4f4c96e2653746d6d20d3926ca75a9724f92335) (k 6 13 0x12b5e8b25393f556648114e5892297b4e9da565e93b1d173352d56954a7eaa912a08d25aa429a9724ca5b25))))))) (br 88 (br 136 (k 7 24 0xa4a9a5ba2c91154514f5505171d53d3523ac94ac509664c92295b4c8ea74dd13ab50a186b0aa4b5a9f8c68b21a97264891549d56a5a6e8fe54a6a5a83ab4abca970d6155b1553f65549505352d4692a4b3a7ea4a74b5a82f5186b3aa83dd54c3524a94cd3529a3e93a9d9424fad4ad9584bbd5935105ad256d215454b47a8eaaf94ea990abd4d6aa998fa20d1b5b59329) (br 129 (k 6 17 0x531ad5a25ab30d374832949f1fc59c8350e1b394b460a72a9a6f350a14fa66a1a6e96ca4c95052f) (br 134 (k 7 13 0xa7a669ed2499534abaf49bbd4a8d1d2b28e95a6f2d2366196a4f8c3aa93e419666098e6b5ac959fea21fc7330e8e1fcd6af8fe59982b594a7a9a77f4d6673b0bd61a6a7a94eab850d55454d4a6bd4b74653930445a726e9a660a6a528ff3b998a74acc35668f1d) (k 6 18 0x246866493e399666e9069faa6afca567585354ad370836194e4e89abd4894e557306662db535655751ca9cde531d1595fd7b94a7a50a7295ae319)))) (br 83 (br 163 (k 6 18 0xc1a863fa5aa79ea8ea4a9ac6d934ced6c3a8aad95bab8a698a6aa7af646d814758b55ea63d5429697a999715b4ad2f53356d1d4b6870548455e3aa7aa64768696a6a4ce924f9870d) (br 148 (k 6 12 0x7aa82a197a9ac0d574b4b897b1b28705374375335a9024c942829869697b1114330d5782a8a6e9a31d) (br 153 (k 7 22 0x54caaaae27353624c3b3a070d0f65b94a3e96aa897a54d5aa19552a4f592c155946541029a2c2d1f4811168a7a9ba829123392e7b1bac32d49d5055a9aa4b1109d514694650e6189d102a0ab6f54f54322545569ba3795210e4ea82ad2a5358884590e5b9a25295a408de508ea61c357b1d) (k 6 17 0x555032f55b11b4fa6e298f6a9285415452d1a4bd25d86556ee2a4f527da640e8619eb6afc15210ad434d12755b4d6ae349ba06ba195abca6e409870d56d3f5e97f2f4852a5677ac7519)))) (br 78 (br 148 (k 6 18 0xb34155f53ca399259a0aa8d4d315552f34e86a0a8ea5ab6a6b22b6b0aaaa769e8fd7a9a31d4843aaaa5ba9a9e93f03374174bd5b5ea40a9a82a6664a5b11) (br 153 (k 7 19 0x434f5192a7b3a50a8e95d4d3b3d64a5ea7a5696f05564a6a9ea48f2b096e6e90d414d256ab2b69eb1116b41282afac25e9ea88cbc1d521439029788a205ea3494a6492b4bca55c5055e912283054beae5067630450aa6abb567acdd471360ef4d26d82a3af3255861a496231d) (k 6 14 0x92aaa56c6c672dd0d2e5034f85ac94ad4dcb92dcbd5c4f540e830516b4596e59afe50aae9bd5d435054d1dc693053f285473264a062d186c752f))) (k 4 11 0x3f4b5615192053548503294dd444d1))))))) (br 99 (br 138 (k 7 25 0x2a4b13245a972b5a2682a465494eaad453328695a763b97264a263db4c89a2cb70b5a0d134cd626e9366a9113d54e29d0544d235496e7f2b52d2664cd114d52355d4ea393b4d4fd959935f2b4b11bcb92d567434fd4445bb5aae3987635a4a61a7630d7f414990dcfd17cd395a4629d5748c6b496264197f3d96e9f155648fe31a528e96e549252d4b3c453351e867e8ee24a9496a99bd6272f) (br 88 (k 7 19 0x40c8ea82a8a7aa3a1a81d0c9f0f54de3a4b54f4ccd34dc10c8d7f50cad4761a53cad59d435fe0612350c834fd5a5aa9a7a91b514cd1d88a9c24c17a0c5f27c4fd3e1a9f9338ca820f649a5aa09865c9064fa7f5188cac2b5412354d27e23514dc4fa9a5bca43ea9b4729a53ae2a3cfdea699829c8aa9932f0f5aaa829cca52b4fe5a9192d48d394ad3351d5b869fb13) (br 83 (br 148 (k 6 14 0x13f134fc7b5fd3d4752150d194454d3ba7a91a264daa245a5a9fa9eafa22bd222dd0758982f88ab6bfa866ea329ea7e7ea06b5) (k 7 24 0x27b4724606969aacdace50a6ab8d3c3f55c3dcdd494fc266a3aa675a790651c7b4fa7f2509191ae24fab69bad6bfc842b586459064993e818c9dc66a2454d1f4b530c992f461b12cbae23da9f352b66657d4f4ce8e0dd9ee8e9aae2abd3d3791c34a3d0c86aae0bd4f0a74754d418293e96a7f1329b1928e3da6e0f245986bd34e1a569479fa32969fb1d14f505355344fafa86bba26378fe92a3b11)) (k 6 13 0xea775362292a332b117134ed1d11c0f37f5ad8f5bd36899167f0974e51989cbc97897ad49f4b4c189a7aa08b557e6e6185ac44fd4843d56a60c4d1d44ca4ad)))) (br 149 (k 0 0 0x0) (br 100 (k 0 0 0x0) (br 83 (br 79 (br 137 (k 6 14 0x12347445252d51512d949628ab550d42d664195256936d30754c5495aa7e1fa4a6aad694a3696b44b9) (br 173 (k 7 18 0x8d2947d2b446b45194451d4a4d52c41d96e4c902528fe204994a49d234d547519688a52d572b3069294ad5b895234d542d0582a529ea3258a166ea226a99c429bc9d5993649b4c4f42251a3e90a3c94ad927aa7ac2b8af235d5d2d2b60aa4854d24a185a324fd252849953d194a622c30d34147f364a54352d619165896a83186379624191703) (br 167 (br 129 (k 4 10 0x3dc1491234c34b48b51c2b1bd6b) (k 7 24 0xb93551b55d2948519444fd2370b9f8f2b0a8a34a6aa4a6290aa2a0a5a569628d94a88845ac2abaea98b2f7f4b5472c4a546daa8c9a27ea17232364ca5a8ca526aa2210a8d5151935479295b223692a62a58f3053f5194455256b0c0a4b70fcad8693aa0a624c84e966b7485ea529aa96a8e94a4a8d8ad4c4611c49d4a52d26545254b66a896b752c6946d5306f17e3685acca58288594a56add168c936d3)) (br 133 (k 6 14 0x791a4912949d1bab321c82a2c9346c832628aaaa4c9425292a8695ad14742daae498ae9a941a48f2888fe59a62c3022b9) (k 7 25 0x2910554d3946d1d3453592abe918b72b4852d4d1085468fac348d1d2761a1871125523295393d632a4b65313f457cb79192661a8a8e85ca6da32759520d796caa32357d3965d551725ac6ca1236934b4ad307575160a46d052c5fa8ccf45ca36919fa2d557829a29893d9aa3b15))))) (br 167 (br 86 (br 39 (k 6 14 0xc32357aaba5a6cc3451c0d193d5132d4a3b5427a8d2949b2048b4cd7a56cd31b489244f55056e5a881cf55b61c149f9aa7a92340d41bfa3651aaa9698711) (k 7 16 0xa1a7aad88ebd2d4d130cd34b4d911a10d2340d5348e8a3ca06a9a8f432548d07e40c9954a5a163134f50315d164d9ec234973e8ee368ea4a8a69ecd90fc391d4f2a35e886a06d95a82192aa92448926cb55b851af5a20f2b73651b46513345a65f)) (br 72 (br 163 (k 5 16 0x19b54cd142c6920495294fd374752d5292c4d52365891b96aaa509b2819aa94b0cd3) (br 156 (k 6 16 0xa52d51b5d4f5354ad964855f437915034b5723492a6a902529fa5ac1446962a494a9f9fa689ba5a9aa81a4335052add9b25dea3cafa8296a589fb29) (k 7 20 0x16b37abec337495216d52d4a516185cd4b144d214652d0df111ea8296661a5a6896b2909a93294a266f2851922c955b94a5888da86afcf5112dd5234c15214a458bf5491b2a51e5864f43667a89a9abca35056c44956d7946a0658aa689a22f552521274995c8a54d5493d52922c95275a25a8a14a535485133644d917111fc88b0cd1292a6a6ab52c5ab71))) (br 58 (br 163 (k 6 18 0x5546d212e4a94c4792462f16cf29e9624b9863bc3543566a230cfd8d8a34eaf4618fed117af549448616d52072d1fb2915561c5381a5a7a9a3354144d52d28d726a986689ba4b962d3) (br 145 (k 0 0 0x0) (br 136 (k 5 13 0x2d4b43d92e45a362fd154355d1b4fd6f1bcb789afe4aaf503) (k 7 23 0x589a6a490a68c4c6a9ed331ad7f54cb752d312a24ea8d3d4fcc346d7a69805af46f2e49934c85345ea4ceaeac98f5ac6f8189509745913a894a9f8f28d9eabd5645a94a408fe4dabe8db4451ae40cd46ab8f27ea7e35b0c7ab4e730b4b45aefa21aa314cc34fc6eb4d53aaa4a90885d553f5ae06afa5b35116429814c55957d353d55340d0daa94a08b7ab4c7d1fd2d5c96b05)))) (k 7 16 0x71534795e91268986459a70d15130d7aaca6aa09faa691669c2cd51fc7726c6d2153130ca3204970b6795157a6988d1bd335355530c6128c7922d730515182912ab9a658a9a458f296a429a9faa29bb29)))) (br 159 (br 163 (k 6 18 0x24abca426aa3a949a244962d360cb317c7f6acfd30d032420b5214c503625395e4fd2c56e8da9a929a313) (br 137 (k 5 14 0x54491464b1525052f55a48a428cd54833f52d2167ede4828b7365315e91269a5a6ad051b34525) (br 133 (k 7 18 0xad5ed49445414d531237552cc53559515559ea8288c74d31ea48d6e588d77b54d6146c875dd5f5e95a29abd565065caaaa496b63d532256604b54cad7aa96b7344b3525a6112b09a2a4a84a54e4ad2f5862f4c32dd41585531ee07370d52cda2c3a0a34d612a6c1e1d6e0464d9065c94a4c95a5896af530d032f511b5abf5b) (k 7 24 0x12d23a69aa691a865ec751b52cbd9c912c32d45be0d455855f1678eaeea2abeb09865ac8c45b4c29ac2bba4ab5a73435567a9698311d396c9365eb02bda8696c74b597aaad4cb55855fad892ce58f50d23a88b32dcc32251b48d414c65250d2d56c1549485190c35dd41515494b5615447b91aa6b5ab6aaa87030644898ea5a4cd0cb9254b55053541496c94916ca5311)))) (br 63 (br 175 (k 6 15 0x26a98af4d1216c34552d4a50546d1924661a92599faa0a9245c2d29414f5146d94b4b3ada333944448d6e8d97201f86a0a44a335b42d1b61a4459d1c3568ea6a66a889b5ea828c9a313) (br 137 (k 4 8 0x48d36a3a367aaf491354d1) (br 173 (k 7 15 0x11d50d19445332448b4f616cda3aa5b0ea1a664e53645a22bd01dc2d4561cb74c46f4cd115eae4083859aa3f6ad7740d294cd7ad101f82a928588d35622a3a065e94642b0c1d43110d866896630d555e8d95ba72111618ff36446ee26c832c6076f) (br 161 (k 7 21 0x534859e962aac761aa889ca471d2973359d8d515398eab2bea46b59624dc371ebd454554795163a8aa72a892a928a29369eac2bd49491122b930d395451b82a32d952430eaaa292a6a8ea5ea46116bd30d1b4563b1109b5ea4a68c0d2d) (k 7 17 0xd530cfd9e8f288a329ca8298aa3235255510e8a939a4a22a8a3298aab1b2cd3308ec8c4b5e843646a4aa2bd218b5a16bca7292a324d9fa8ac75466889caf4d1819395994b61823a3f40d499ea62bd0eea4a2298a82a68f2a59fa85b1ec30c385a4ad1455077f))))) (br 175 (br 47 (br 163 (k 5 9 0xb35aaea7e8d596a4c792dc0a57a5996f1346d33) (br 156 (k 6 14 0xb5b651b2c47b526d63c9423daaa6aa36a9c1529504fd484005ea1ac3b62c7925d6b3d4519a2b59635b2cc9b5ec2d19) (k 7 23 0x1052a5331e424ca386af4992e51b222b5464d126a948b5a5244b4cd5454d12d67a8ca267e82c5113661a98a52d3264d53f4d12d6aa91504224914f57b4b5aa3c8bca42a58aaa6a929ea62d5c2c168f625c4c43a2a9aa4a6e96a0aa5aa65b8b151a7b0d25a9ea8a89c8d7a21629a4c6d1d4791268d48cb71ed41265728d899c44b93f56a48d132d51b455a2ad))) (k 7 25 0x9ec2cf54a46ac143caf519233114b51b1624b9a67a9128cc4cba850c2d2145535aaa36969fa8c911434a115586a2ab942cc3464fd34468ad52dad8aa9129badcb5464d189a44b301644aea5cbd49b25d61224812ccdd254b52f479526b6235a258975919fa94a82908b94dcc3524fd8590b8da3339)) (br 142 (k 7 17 0x365754f49d5a53522519454d53445eacc55cf2b0b0cb120e0acaa729a97a689eab09665892aa09fa8ac6c34d7586a2a7e9121a30d3f53a54ef75b09d9ea5258a368c9aa32e9cd5d615ad4d48d5b61e0a6991988a2b43) (k 7 19 0x58a1a5aa8242af4d122436a0aa6b4cc3ada063ca42a992a4eafea1a628aa5230e0a8ca266a90d889d486a866aa2a819fa2a5114a5231e503618d568d346d274512c4f513aba8f2589375b50cdd5252144531454995ca26246889637140c832e5335aa442a6a1c6d751e53334e0aa49626ea6a1b35b4dcd14f4b150e1aa08d17ea3339))))))) (br 77 (br 96 (k 5 12 0x1395fd553f44fc0c4acb505216a1474bd25e9d1dd25) (br 94 (k 5 12 0x2b43a8ce974754b28e1689a5a82a8a5c91356eaa52a3a56b64989fa7aa7a86a168ea46a0a7499) (k 7 25 0x589129e9174f40c81a0a8cccc97a7e2fa9a98a8a8ca7ab54b4a692a3b912a4a6a98d3cf550d3d37a2a13b112354d61d035acf5458a7a270b25c8d17d11455055aa5a9126644c954148c52503859eaaf93f245b2a09626ea5a92ce41e5150fc4f458be6c89d245155aab44be66a0a4a91a0b1d2464b626b5a4a8a9669f08d4e52d82a5e9aa82a29ea8a95a3094a92ae499))) (br 89 (br 79 (k 6 16 0x4a4c12e4fd4d51d1aa8cb05053d4d525b112e486a16d9a7a3a6f59d3b454364dd294694e942289727e9824aa2725039c4c914a4714951937535254b169a6485a2a6a94a6c95ac3) (k 7 16 0x2c44bb64c3569464888d204955891260d3d254742f53260a3a61a4b3f4549d0bd28d0b286724ea4ac3a96888494d94a4bd4fefea3ab74b8e83654ac3489fc439127a9726c8ee5e942354d956c97284953f5192f4f50d798743bf92e8c942969fc92a833f8e9326f)) (br 137 (br 59 (k 6 10 0x244be4c9a656c2d5a5297a4c96ad9304aaa66a897aa0a744593a8a8449d49137a4a969832f2727f073698fe609729f) (br 41 (k 7 23 0x6f355055352f454fd4dd43a7a8a33a0697ab6afa62a4a8292903526666ea5a09e8b1eda68a87b21c992d537505b35530411a0645a7e53cfe9190e92a833916a9990e9293269d1c42ca53f55f454b54cd031ec5f179321f89e6c90ead) (k 7 19 0x1bc9f1fc8d4e5471844f9a692a84c1182b50c65aa2a338ea4b8fe30a4a952f482a82ad93e21a2a4a952438c65aab499494d329499284d91ee9e5a90e8c9ea449116e85896a508cea0c2d19224d921e723f8a79aa9296af53743aaf492a8557a38a917a82a16974fc870fc2a63f2349785a6627a2d152d55a22cb52b4a11bc994951525d3e6b))) (k 6 19 0x5d586969a66091a7ea84954d4b9272bd3d525504a5265192b49a9351424ad553926ab529533374bd30cad859fa0c325617a3435234b4bd2b60a90a334f)))))))))

set_option maxHeartbeats 0 in
private theorem p1_3 : ClosedState 117 238 (0x302000000000000000000000000000, 0x8888082438880000000000000000000000000) :=
  (br 99 (br 151 (br 128 (br 94 (k 7 20 0x2674f50d371f48324cc34ad1d504954248b08b4d4852566ec293521656a796f4f58b53c634da67231294e531aa92e55a54a12c4ad20c9b215432ec9314f2c5432b5724baa63b90a99143b2aa341252a0ccc04e4badcaf24ca1a6ecb099682b49524e5a9fa2c992fb3129eaa952a8a5698d05fa1cca98e8fb13) (br 86 (k 6 20 0x2cb3728eb8b1a55936b0d157d525851034da099299853505491f4c926c771ad335365b134ac64ab69590a45a66b89bb214f410a6642a8696a425795315286157338995e5fa571d) (k 7 14 0x4dcb559475134851260a9249542304a12bd52475629ea2a2b6ab57c8f4f41b6268aa528eac48ea84a0a3a4caa50a4d5714ad1549477284b5c74814a52a5fbf69a9cb0a95a92999864ad338e91d9a922a084297e9ea57415455f4853554853d4d26d2b25c6d50c4d234d4bf4ca2add))) (br 138 (br 95 (k 4 8 0x15eb5204c92c4ad47469bf509) (br 137 (k 7 17 0x28ed528ab12e4bb16aabd35434c9563591ec7a6f5d565625d96e3b9ba568af2c5373252b5a9522a69a92bf46ecb45aa66568ada9aad15b4daea86969f465214752341aa86a697296c248ccccb55883e9a75d4cd792a63a24b712d54d4cd92f51128ea5a3fa6729) (br 153 (k 0 0 0x0) (br 149 (br 132 (k 5 12 0x1c51e3a8fa46a7a6eaa581256a292a629ea8a9a9524dad437622b911eb11435c952f5) (k 7 16 0x49d74ad34d353752a4f9369192e5688e4688d49a6a54ad48f0b169a865d8fe54a6abcb0c69a8725049a9a4bad4c3a895a16a2a95a6ee1d379d8936995212ab5534a91927759c4aa6c8f34c47b0cad57a4afd0fd23d623b88d2b4af08e5792e4f8ea3fa3c7713eae8eeb96193613eb94a64a2a2c9445594f4ad2354d1fa9e91aa2ab248ace4ba9ab12a56af5)) (k 4 11 0x1336f2e5473f49b5355f4dd5723d71))))) (br 93 (br 126 (k 7 25 0xad2855941cdd854b44acad225415aad55723d411bc9f53481514a91d48998a923eaf2a784592b0e0ada8a923b8faa6d3d41494c996c4d214a40b5b2ac6263598695a763ea9a408ee92a7a94c64bf1574ec9f4a4bfb1aca5ea5b1d) (br 129 (k 6 16 0x244b5254a92f4ad2653588a8e908d5484954ed299bace830065493256a6e94a3c35686c4972549336eaa2024ab2a4b74a57a2dd5b130a92d47f88a429ba52bf) (k 7 21 0x7751c892b5214d51d4653d22296a7a92a428f012929250a96aa6a50cf4954a428495a8a6add1fc3f9626aa6a54932bd88a9a56d298ea42475094d54d8c95b2b0499535b16d471ddaa25ab72648324c4caa57a256a299a86b0a854124519354b1514c90ab424b927c93245ba928eaa2ad441a642ab2d50cb91d6a2a4a8ab89aaad09996a9555499514d5a7906b0a5656af4a92871d88c4d37))) (br 88 (br 137 (k 7 16 0xad5555b51c7f2a55d504b7536a29991a17a7f23ca92dc8d88a6e53493164ad1a495235552d5338c80d6a27f4dd1955cb794bd4b18aad45331fdea6491a9c86b4ccab34c8d2655a4e55b5ecb47a8d65ba9a49ae247a52a3c74b8a9a368ab9c97a3a9323d565554c91f54d96a82a28a1a3a3afd) (k 7 21 0x10950d474dc8ea769e8536a2f5554852fc7f5749525d37226525faab1d265354e5235053d7ea925c82547f50567286a246bd4ad34cd50c28f464bf0bf5e91b3527b292651d88cac2b57e9191e9ca52a39fa9b9eb03)) (k 7 20 0xf564a8e84aba9c9526aa3a48a3313545216153f1fd4f6e97a92b027aa869e82f5eaaea4a5a91f514dd1d464dd0ce999927aa26265f9822d54d3d45755e4b98650a62a69eb1d1d5492f5217e8c3aa29b913134f5432fe07292b523))))) (br 159 (br 181 (k 0 0 0x0) (br 137 (br 128 (k 7 17 0x42a86a98eac2a4250aa23ea9ababf509254a789b374d33f6cab6992216832d524558d25eaf2a69422e3374b44d952418de3eaf6ba9594d50d552f5574b6662cf574b4bfaf54d2acb7556831d0d396a6e9ca3aa98cebfaa2988a14c5454b6661f551ae829d5e9693655ab48b1a551a089b544ab20c7f22d7a1732d545494e53112a3093e5791d4dc87a0ab4bf88eb2a6237ac29ca9e96972bd48d6f05) (br 88 (k 6 22 0x5354366d198e8a633a324a8e6bb96e6491e58d2b325aa4694d7a96a474a95ec4464a56448c6aad45533f5234e55b053a823fafeaa96f1d265fa84a6747) (k 7 23 0x29a171b296a8c9123f5455abb8fe5ec446f15b550f55490a508d25dca9239125ec75411ea15f972252334c69a0d33ab8ff470a647892ac70553d211324397c6b568ca6e8fe238de47942349122f63b3354c2ac9f82d1c44c8d6e2ba6e972919235697a958d24cc45374e411552bea725eac29194154d3920d5a34c1531326a206f2ae671148e862b2a8c454d48e32bb))) (br 149 (br 128 (k 6 13 0x2791ab34f2c53d57533058ccda67ea8691a5b1d5048ec250554932649725d95e3da8696a82a6c9551) (k 7 21 0x5752d374bd5051d50c47ccc8d4f49b1a755d0647aeaa6e0d9b235417a9ba919323764aaf88f2ecd55655d4244490e5691a57d0d5f4967a4646aa329692a8eaecbd2d49916abf21cdd49666699366057550c8f2454d0e33d49653112762f2a1a6eaf96aa6ac55d4c4bf2be52968ae883a3aaa4a97e969a6abac6b14dd2548d438ea429ebf4246a95d5472fd3756ebf05)) (br 155 (k 6 17 0x4f48b20d51584714d5292ed392dc8f11d57535870fcd357d4353af229e662164aa0c04b120a8e9625bbf519) (br 161 (k 6 16 0x14f9ea8aa49328492a9292564a5a6a96229db55152554c9b8ec45393f426b776057a4c9fa56a3aa75e56990a92b289b54d51564872ed1d204dd5256984a4b01) (k 7 25 0x73d5bd512f5012ec8351c9f285655cd49061cf48354499496220ed25829fa4b4a1526028f24a6991a88a664dd5c5f604a95958f5253d2249f0ed7311cdd80ac642576489428891a14eae69a320a27ea9d354952d4cc56c15090a67f09624b114b6e69aaecc904fa160a7e8d26e976a0963014793d05769d4d23cf65baaf014251913d3f53eaba9d374f)))))) (br 136 (k 0 0 0x0) (br 77 (k 0 0 0x0) (br 155 (br 145 (br 175 (k 6 16 0x103405054555238a525894234a322da6aa79ba95a024ce2a264a91bdfabb195bda3286a66b1ae6405052b53545494a0b491ecd547853225a9434d32b563ab90d5353551686a7) (br 167 (k 7 18 0x17d034ce02a6a523a88ea72ed2b5cc4f304d315a5889aa8351485692c60294992958fd2a4d540d769da3d6321a8285e8985da6631986949aa8291a8f378a633646a6a6f539a6b1ae75703bc3576b1a52434bd534b14cd258088091258a9b473548b4a6262f60ab7) (br 163 (k 0 0 0x0) (br 183 (k 7 19 0x12158d731ed0334c6a9928e9166096256a8a69a42c34ec9a90a949aa8ea429cd051509669b47330aa549724d551254b50fd4e5897642d04c9355054551d5c52b665350e2c34791a2028723cb94751323582999a7572665d9011eca955d732c56316c2b4b11da824c9524aa6637aed1e4b96a8a9169d97ab72a2909229ca8a469aa8aa3b43) (k 5 8 0x8ab0d1d4a4fd28b41586028a91635652a4a9cd32b4d31db2e8ca8abb94d435494151522ee733))))) (br 137 (br 148 (k 6 13 0x3551937602a1932b5a82b79015392695a32af34cbb504994cd472d56b4156e5390122d41324c12c5a68cd3c16ef54571eb59a6a8a0a649821434f475ba8f) (k 7 17 0x539e4c92c48b11625a54c04b14666628526a087d464fd5057629afd34cd52a51953a3cbd54d471624991295ae22f5523198f6996722d438a96e24d415953929cb7a3abcbf899594f2a6a2a60aa4752b45323666b0ad67aadc8b404fd08a808d246a62b7d451ea9a8e05d54c55512dd5e2ae54c05415ed535ad2b3f69f05)) (br 149 (k 7 22 0x8cac52d5351d51caf4952915f53652a2aee46ae6af8fa478ee9325c732fc8334ca92b62a9087355d258e805a0bf53353c34e6a1323e8da5a922931cc6f20d4f2fd5711961ab2a097ea7cd4d3588b12f53555d768e91da3a670d1a67eaaea9a5a5e95754d4951e6aafa9e1624ca9efd3753594a830111e2f847a6715265252d54f4f54754a5211f0d51d29585255066a21d771bd4754d5f2bd3953dfb05) (k 7 22 0x2c5474f55f404bf4cd3950c9d87a90a5cafd8f304b53254f82a865b95e80c945fca423cea4c9435e9926a96e2de76bfa6612e50abe9e96ebd224c994c8415b9da7a50a3c7754cbf5d94e9983e9129e96eb11b5252851ea98eebb2fc85244b196eb529caf306521764ca3cbf2d54f234af56a7319)))) (br 95 (k 6 17 0x4150d1fc9953d5f1e4bb0b19aa3a569525090da8cccfd1294ed05224ce8e8f68354c1fd32a094244a763f56294aae99a12a7b4c5697b87284ad304b15ccb55c469505492f52d4c5faa78b53f61b43) (br 137 (br 87 (k 6 12 0x272a71f49f3f4ad2d5411a7252852b06993e499f65698a7234d4e5ba4b1d1825e96a538666aa3a5351d504bd5b8c66e8d52c5a729) (br 79 (k 6 13 0xa703ccefd5ac3f14e419fc8519d5d4551d4854e60ad68d14ea93d471264891a4ce548864a5314ad061dafed353cf553469376524697256a3a112a191a62819a6b7) (k 7 17 0x4e4d52a4c14748d5b5094c533302a8a62949aa81a2aa49eab28c1aea13431a682aa2949265cdac958fa589aa33aaca8a5cd39990622682548d52a48d4564a257052a4d34c915849737f26680aa67ea8208d50d7a44d052535549416461623ea8a5b94ea6bd505304a4b4cc4b765295d3d57))) (br 149 (br 65 (k 6 13 0x11d27694a3a46d0d0521a93604fd4a55d5051d58a4a2ed52829437f1574272e96b061b986698fe9f) (k 7 21 0xa10fd21504691fd3e8e89e4395ea1a137f2d57f414b943494e5d092a52620a84a3bbf4f91a3fb06a196d3317c24afe2d86658929129bf95a1f619152a4a14ed0949a0a2981f99d7c84a5a469faaf8f63c8fe2fa869704ac54fd245254a48530ca1404bfa25415795ad313b86aa669a429495a8293f4f0f62983063a5c932a7a0aa1234fe8a90e08906ca65b1324499248a9e6ab4c8d1ed5e77)) (br 145 (k 7 26 0xc342515595412b4d54a5494b4b549499a2a829aa12d3f91a9e9a6449fa6725ebe928854f88510a7f244952d4b1494d54a505424ab21a9ea4a4365a8491265e06a4a525dbf52d515414944d2e4854853d2349090529354bb224fe2152d4f9ecd3a789e1f821c250d4a51522aa6b1e5a87ebca62aca72b287f849ab5f5052521a84962acb0aa896a6a92a9290a5365a94d3e86a755cb7) (k 5 17 0x11a7ea825d92255d3cafa1a1a5aab682a9c53ca4b757c9f)))))))))) (br 151 (br 91 (br 137 (br 94 (br 93 (k 6 17 0x37d3d112749725a992d51d29e4e92e91956af0bd234a5572746b1fcee32a3aaa9fa375095aa6e14d329515639a8222932ad) (k 7 17 0x26cb94b4dd2ac4ce529ba8e98a1227309444b54ce164b48d2954765db26e9d49912a6089ea5545554c4a790299ae2952647f304a97ea1250972102329329b1fca10971374b8fe8ba782f4c89784a55332d6ada6694d565b012221553798255aae9b1dc8d594954e6667ac743da6e91b0e9fa6648cea12e4c91a39a471142ca56c94d204b9284d92b63a8e64b94240a672d2a44ac7602ad)) (br 96 (k 5 9 0x2755526c951037eac50142d2924a45c7494a9a4da72b5) (br 93 (br 59 (k 6 16 0x284b51947f1425696b4d25571015365032751220542d540cb54b50145529474fd2b5334a8dd2b44b1e515424d5478feab1033f54d5856a96a3ab8cdc23a92ac2a16e9b22856a6f) (br 86 (k 6 19 0x25cb15249d274fd20539374ea29922a6aaa8a9aa8e81325c9d58d56528e7334dc1028f25d4550585968f21e62a57a64398f6b5) (br 71 (k 6 13 0x10961519134dd25d1d0e66ea3a88aa46d11292a128eac2a11564b8da54a1292a2a8ea6e95075225625495ea4a06c2bf4928fd615154753140cea84ac29d1fa99) (k 7 15 0xa52d427e2298a063da7480c74511d457bf45d4b6be4e8f67ea4a4252e9b9155aa3a55a541462284897424af4dd2a55912a0ac2abaab5d4949f4fd095a95252b754d02aa8b4f6ea3ab08ca2ad2a0a6dd40cfd194d9534959295384a320895584e3594d3725d4a4c836a2559585092a4952456aa1)))) (br 128 (k 0 0 0x0) (br 105 (br 148 (k 4 7 0x524f53652d23cdd2667ac451d) (k 7 20 0x8f56ae28ea8aa4ccd2525a23295225412b56247a4aa4bf5093d43aae46f25c8b2045f23c892b5ea425624f8d26aa3a4265a99c5414e3a38972aab2a44a82a8a8a4ca4a2fe30896469728b50547494a128a9692292a65ead928a8aa827e9726e9453f4a137549445093a95e15a57c5509244fd2353127d57504dd212a2a67114c82e4ad3a8fe9fbd4af55d494cd414c4fd3769b0b)) (k 7 23 0x13cab65cad504aaa3aa4a837157cb5506aab491ab194244a325aafe98a4a8eae29cd6c96aaaada828ea725aca5092e226c8f245491fc6b11c6f88a4a50e3a8ca129cccc81a12588d64fa6f4713ea3a67150de9ca326e91a30ead27555374ea9882b5eb232bd5515b3728533a694d4554558e530b11a96a4a98a22b8ae499)))))) (br 95 (br 142 (k 0 0 0x0) (br 133 (br 94 (k 5 13 0x81444ad1ed292d652908ce9aa9eada6e8b26c974253940422d11424b5bface4ba6f03) (k 7 31 0x13f2d532589519b94d9ca6af54cd3d56d5927d1626572a38e23d8fe3c9fa44a122256a3ba624d92206f5d2249b1e57d55686172add34755ed4a9ea669ac549d505215250322a2baa7a9284bd4b5b8b2a265864f6663d66a81c440129d30d15292a7ac661a82adac5397a93f22c9758c7b56c4bd0c6d57489455394cd6aa295d4cd155154a60a032905a9d50988a825294f27cc194a02a3932a6ac6dd)) (k 5 15 0x1015297aaea52a0a8a6c9ea3fa6a96889a1c84b52c45ea4a3f93f11))) (br 77 (k 7 23 0xa13657f6a84f4254b2757a60ccc1baaba62ad1bc9f6a932b8a6a84a5a7e97a09accd0b459ba6093abd26ad92cb3d80c8d252bc579334f5294852e48a6256ac65a93d94c2d2d375411172315715495aa339324cc25e16ad5e80f848485165793a9692d84af545495158089aa5b2340d33494ab225555158217a88c263b432875b) (br 71 (br 173 (k 5 12 0x1494a5014d5694653d5446cd8c7355c6c9153749639b3680cdd11) (k 7 16 0x16f3f55f20290a3a4962a4c9fa455035dc8d3b4a54b34d6b464bd9229a8d394a32a5b16abb3680976a08d522e061d4995c51555d3566d013049d2ee470b035aed35244b184a7a4f52159d7130c998895a8c9fa7a861c453748c7abf5014841652a8a56a626a9768c9b23764248e22754e5428ca6a6c9eaaeace68ec61aeaebd95f4d15a809ba50a3257a42889766ca64a58dd69a6eab8e699ca6174f)) (k 7 18 0x121515514f4f526a5aaa25da7a6e9fa4a93a6ac5480a4a53576c59323553b3f64296c0d294644ca82a7b0e8b3554755d152d4892449d2ee46578ad525012ec914e53d55c16abcdd285195749e9ba45a9f2961a9615a5cd354517735524bd405555052940e870b))))) (br 145 (k 0 0 0x0) (br 95 (br 129 (br 136 (k 6 15 0x25d55274b528612ae93e4c936908adb3aee4f6aaabaa2dd0af374b15452eab9b25e993354a458aaa5da6a94cb4286b51fd2e57956509524daaeb399325) (k 7 25 0xc387655015ed395955d2f252e7245ae252eaaae95d9ecdd450a5c069e41ac69dadea19ea6c8295ba4ed0d495943745b8595b8b68c4b1ccbb15c6b26c8ba7c04604ddaaad6aeac2969779aacb3317b2936494bd52e1929a9429da8b011eaaaa76caca4dd9bc8403e9d4b91e4d9165097254a6ab48549564ea9aa2936a5809b32555d6702e6ca4ca76be952bb12f014d49f529ea5aa7b09)) (br 133 (br 155 (k 7 20 0x1d44e632a084394a7af552cb14c47923c85574d9225475ecaf244c98da03355141628b214c923d3d162977a864d44d12a48122c912955e94a6a6cc542631b1e489215195755b5ed2ea2a2add1191fb295c5475fd3d504b97a97b4666aa284c95e4ed34b14d5298a929455bad31717a976302b3a9b5d5555f8a9baa0a525ea9343) (br 163 (k 7 15 0x752f44759d6353c809fb3334c990769ead2999a641ac66ccd44c94a3e8aac054b4e55b575414c5357ea9214abd34d634c5356ea8b211a65ca66bfacab7acec5aaa5cd35214d6864fb2a264c99881d325434d67b15) (br 75 (br 105 (k 6 18 0x615563225a22a0a52b8bd5314d5453f4b14f4832b6849fa90a9a94963490c288a12b18d698b7539) (br 153 (k 6 15 0x465294d51120431d0c6b26e22a2aaaa694a5eb74c94e4569767ea425de9a94a7aa0aaa9cd2490a52bb94a6ea8aa4a6a6cacf0110958d7717d87b787680a72c3) (k 7 18 0x26a9ea62849035b505212f52953d872ecdd40417a7aa931b516ce2038759cc69ca7a809baae97a8ca22a2d9c80e1cd9224768a9162d5153f52142491295012f43b3743aa2a630967f4e6b6c32c61f9492f511265194c49ad8d415154d456ce831353187ac44a54554d2a284af4fd4a48ae4521418a6aab1557cbd5ad413f52909b21426b62baa7a1311295452f5636e8546e2afc452959e9343))) (br 148 (k 0 0 0x0) (br 179 (k 7 20 0x15b14a5a95a08d3e47bd417d625d90a56a6aa2a824eb644cb748316252a12af90749099375626c84cab5554e9355556a4d8d34fc444195a52af45e94b010a497a7aa9f1b3a912a0abaa2a223f9b2a68fd4d53d18cbb22cdd2f44ea0d0132541b193d4d49ea6a5a93311504a530c63454bb4666664b0ea0ae2a6a8a68a64c36448118cbb20ca6bf535294bd5268677) (k 5 14 0x12152d8b11930e808ea45b0f465dd3d6f28af55a591425355f6225d94a8aa427ea9343)))))) (br 149 (br 128 (k 6 20 0xee9da529ac954126a5eb563b976afa730953d6f23a7ea9aa7a7290a4a4092eaf243494ec4baa4a12e54a0b55a1a5094d53d2857a6cb0c2b644a4a97365865d93753) (br 132 (k 6 13 0x14725c853747744488ad4b9529825c91e50a8e4c93e548e6bb455478eabe5c96a9ea22a49424cac43ba3aa09594f4a1524b147541a1a8e39a7425e7a9a93a5094abd) (k 7 19 0xfadd589a7514d51d4945aa4a9ab644d5434ba763ba96ab89761c542b2d353eaf29179abaeebb1298e9866992e58a364ea7a5dd4f57da307a9e9622ed8fb198d1b0ad4ca4a9a9a29e8ded30b399c97588e292b0d5e4196f51c77265555e4914c5295a9a29293ea98971dca92bd8715284a99a6619624e9a31dab84cac49b4857a4a692fd))) (br 155 (k 5 9 0x69c74b52c471464c953d628a9428eac645bf4d9071618e701) (br 167 (k 7 21 0x99ac64fae252a7afd62d190fd358766ea02b2abafd545694655f1c555375394b5091925495acb8e652c056799ac64cd869705ea52b8a92fd425112ae6661b164faf75714a2ab01544dd5a5595255d5c4aeca53d505637e95684d1c13a9727dfad3) (br 179 (k 7 19 0xbd444d32651d295091721fc8355d2d374ab15c69a6a8eb17119ea725952d1f4a12953f444f54ee32a48bd2655f4651d34e12b14c40ed59324ab14cb957d3551e66988ad25d0927d4769ac612e98b4d4741b17151198aa728ea6a5ea62a4b64326aa52a2a17b1d23cc34f557224a199d55494c515264a57ea124cc5729551525094c4dd4553b2ac99549334e56b5e50954ebf01) (k 7 24 0x27a58ad6ae94a8cab2fd454b54242fbd4dd27b1d4c45ad1d46562c3a6269a2a218d69fa0d3b0ff8b69c35d8cc9bd4bd485066eac284a924493a389b2808461db36b58d6238f5425616a480a3a6b2ae66bd955454af476a63d54942499365a747))))))) (br 77 (br 75 (k 7 14 0x92a9e3eb245e9fa634250109d404851f4ad649a23189d405412a5392b47d3657a1154e92258a9e8095a46b24086029ca8a7a962b39b2bd2bc4c2cea7b2509227012b72f033f59284a72b1a329ea429aa2a489b26a96361d014a6070b) (br 59 (k 6 12 0x2428ca2b4b4048b858df430b585982cdc0cab1514a5b719c9f58d0b5ee26a5d5c8997a1fd569ea0767) (k 7 18 0x494b5474633f4d13045c5494c5924aaba689826a95a345b3132f488a4b039e9b294abea69ea7ea2a21a021926a9825ea1231e1c49d7d5b2391e57ec6445a6126ad893559b256a3a345a680e5c49abe8f111948d58a9b28095e261626c8c242912b792640aac58a12d366ece202b195696b6e4f95a6ac4e9e405135853d58c995455f62d4f2861757))) (br 71 (br 137 (k 7 15 0x2127aaacd342c55abe6aa3235a122fb3699495112ad76365a69483718d098599c2ed5623a524c8d6859dc8bb7aba5ca5a4c9ea8ca528a9a64555d306166c9aa1fa7d0d530aaa5ca2a9947529374a15dcdc2ac85585924a9ba58a12459b246a16548c697) (br 129 (k 4 9 0xaea970b94cdd252ad0944567) (br 85 (k 0 0 0x0) (br 105 (k 6 15 0x24c4ed2924dfa888fa4dd6725d866c8fe5ca732b53c648fa319731551535245394654d4a4a19bc2d09) (k 7 16 0x494d922c9961d6725cd53440647f2ecad444d5424a53d54b9587ea5d4b858d62344e4892c53524632a2a027757d71234631f54d4d4bb2462a4f6530b3766ec32028ab36af8c3304c9584bb2e4a952cc8a225cd7d9b4e6ae30c61bd5290a45d03efd4e5191eaa09a28e9529a9fa31c6c339768095b0b2e66e93))))) (br 137 (br 59 (br 133 (k 6 12 0x633f5155555d3165b1bc7b22c1b2ad5e8ceb8a023f592225765ca2b375697a4a8de30a2a31a12a69426c97697) (k 7 18 0x5ed1d1d53d013044a4894b51d5d972319328a9b28097a12ea54454d264c92e4bd22ea2710bd5051d6caf6449828d4065a6e94244a4a8e9824893e68a526aa2a5daf67f052a251d544ad5357156592504bd18cab5e4955356f808fe509ba608558a2d1304a129495374ad2f576fd1115d91a6093319)) (br 41 (br 155 (k 7 17 0x1152ec911bc79224d3364632c48c9a6a195c4699c949124a924b90b164aba569b28095734576a0a9e53d5754d6f344aebd8c3abe94cad435ec8e254b9374d3344ad1f4cf5128254abe8cd9c5da846c8bd4b602466528b) (k 6 17 0x932ed290fd5d9eaab12937b4cad2ed11254b12e48d18cd336529404adcb8b9474853f4d322484b44c92d4adb399c2c5a65a9a25e91d4a50134c8ea78be0c5672ec5f244a91e52519d57471ec8b)) (br 47 (br 163 (k 6 15 0x1314542b57a689b26099351494d5474356127a97a64915569b280a3b43132649829296a5e8b52f4ab68bf4974e5314253f52461354a15d992468c6609094057b0b) (k 7 16 0x2be60a02931153f4dd2b6bebb56c8a9b258a02ab34c11256a5a40c55012c48d649ba404ad214c9345295e8c9235193f55d455094e54d286160cc9537432a3a6e92aad2f5769708dc59eab8b262a6097a6a942226528180d55a3ea56bd3248928515809b23f5155754d29ad152464a2ca1306163751d25a8e97a309a3452327ea7244a3a6895295554588de64a526ec5481b557737)) (br 155 (k 6 17 0x1bc80932294d3324c1454b556962378991e5415ca521f52a22ac9364dd254b5304a944d455d56af2a09fa58a72a7a326097a948bd8092296a3a8b06f37445255766c96a5c952859ea6a9a6a1) (k 7 24 0x24c8524525454634a56356d0b5349f2b4454d942d934951dcbb565c8f65dab66750d191fdc32523386ed322d9b5fca10a5475114952934576859a623a8929aad6480a5fa7ab445dab4a528501364b1216b537532548c64b5011f4b54e4d947447324d12ed7a97038a125ca02819ba28e1cce9c96a6aa528e97a31a9a4f8ae1b8309fa92a5c7f3569e61cd33251d2e54d18cbd2843d2529f4048f47))))) (br 59 (br 85 (k 0 0 0x0) (br 149 (k 7 25 0x3462ca42bea253953d356456f5254d5c5925ea3660bf4d92cf114251925c28e8ea129ea8abd284c117a568debb3247f224b9c39094569743137142809aa5ea6aa7a32a0a224892ebb11c994e4b531d8c8e8d94068e888635d8d69485eaed3b1ac99a186b8c8a12b4c12d4852f48d2651b7e824a8e9ea3a849829da24fd59cfec3) (k 6 17 0x3f535202c32365daae80a52a29514a5578aa96f545531404fd4d545505494a4bda19730b49452d634b6529c85693aaab2a5c9bb013d4a1344d54a6429ec0c94d4d1d))) (br 155 (k 6 19 0x7d474ad354c12ed352f4dd4ec91274a1254898aa9a6ea329e9425dafe4a9828dadeb18c6495a65ebf4b9056a249161972a7a728da8301) (br 163 (k 6 15 0x62fd4050958526298c63fab6a1a364766c474b1424d54851549901a1976a7a5c226fe9492a5ca9ed3) (k 7 25 0x68a92fd4ecd958cd50ad64a7e9d9424ac440ed934353c63424c115abd2e4569fa3e972b7afe4f9128ea7aadaa69caec49c05c710c5330c92c55116256163d8b58d9b57d1bd5a125caf2adade9d942a892e2528ed4d3d17a4eea6bcab694c44f50a99ea6b091a284b4c4318d1522284a2ac5b0f2e5da024469f57)))))))))) (br 95 (br 155 (br 129 (br 133 (br 148 (k 7 14 0x2f33f575514d441d2c2d491b686d7ea969c97aa6a6aaad0c3387ebb2f489539825a9865886f2d477578a750abe0fc6729cbd2c4a145dfc2ed42529624f5faae8bb2bca582a6a8f04b3d497489625297a3c9fa2d4b122d7b1e6726088b304a530e02b7) (k 6 18 0x5ddeaa596f5d5153f56952a8d348528a42b74893442d576a6822c97a6bd4855155ab14e416e6095268a9e5ad355fbf8a72d56534672a2ab2a50a5a7e9e8f291b894b35)) (br 140 (k 6 12 0x14abb3645d9ea5a9835d164857ea7a2065a61ca457652a68ea96a1a9e9ba50cd92c50d4f54f23d773513d53cbb294833052d5896a6cab539) (br 88 (k 0 0 0x0) (br 134 (k 5 10 0xbd41533565390b74e54182ae54f404d92d66a545fb254f56f2026ca8721) (k 7 14 0x2a4b9295770a94e9067ed545caba509fa0af572e53d5fd5250c67304b94f66a4b91ebb2869690a7ea83390a57e8a59a90a4597299902bf98638b245d97a5094a48a0296992a52e4a95952d2454f23c6e96e96972ae8615ea9f0117b3d132d99aa6628299bd48908b25d7a5291261adcaecd4913245fd7a5d856538a6a1a824796e50bf65321))))) (br 149 (br 130 (k 6 18 0x153abaee4796b15265252927b25cbd3055f23b1b51d3d1299295aa0a3654a9215e3d5149956ca98a97afd43415875619924c8f686982a095792a5a5e94151e3735) (k 7 18 0x5469a429922966a3dc553350492a824292524497698f66e94a5e8a554da7575259ac74a39a71b0b15dd1d9da5a3da3661c55515a55351d3d57d6f30d1b23d199aa829993a30cdd294b13642bced1546da757c8dcd5a70d069abc858a80bd5c7b525259aa8e969425ea42bba828d8284af34eba969f5554d42ed01ae93aaaad29ac9444d04bfa2a41966d11a2adb4ea3af63afd)) (br 133 (br 140 (br 110 (k 3 4 0x1594a51546c99) (br 142 (k 6 15 0x2ba58a853325d3929d652a418aba61a7a3d4af364a12dd43a583a8c661a62acbd5ab9f98765575894c5612c53f5654399966365655658f2c68aad3445969a948a168a8a9aa66a5) (k 7 19 0x14d28694bd4d32cd594cca10751dca72a5ea609122c5425796640857e8699dfc975291ebb4f43752d612ed6750d534fd457a9225b8d63a976afa9ea2bd5510bb7aa853fa69121123b8fa4790e2650699dfc975290a6c93315350d165d90aa292e99bd5629eab45954a68a7b39))) (br 138 (br 87 (k 6 16 0x1f4d329cc3324ad1354a4c9295123ea7a37b0d4b569765c9a2bba3c871eb2aa1a8aadaf3514748e99250c8f4d50d46cb5618c6a994e8b) (br 108 (k 6 13 0x972457b2dc87344a94150698aca2668e829129a9528d8fa5dad4b910d2e247ac51b59489998a5d4d4546e3a9896aad) (k 7 16 0x4ec152934d35654c91a28da9a6ea6a5adc49726b4550e3a5693a5ca8a165924c96a52902869a24766a274a53453594899c14d12945ad1cb12e33554d5f1232950c9ad1692852c264a66a49029ea62a2962046e25a5492069a5bab61d4c356d692a4a5204c92c45690254d3464562a993a37976539a248953718e88b20d1d554c3d0cc918c8eb0cd34ce52f5))) (br 141 (br 96 (k 5 18 0xa7cf4dd4355f50c83525414e4b9294b542d94828ea528fa5aa92a12c53516aaf) (br 154 (k 6 13 0x2baf52d4dd2f7692656514a59eccb12e6de5b68669b4f55022d8669dbeaaa08a9acae6a1c747e97aae94a3e9128eb240fabaa895ebdadf47) (br 152 (k 4 10 0x1baa72cc972649d564fd17b412baacc74c9) (br 142 (k 7 24 0x2665a6d6569b2349ba5e96371345796aedeae9a6d38b2a67a35ad5db386eaf3716ad67414d12f67f5563d395cc20aaaaf210eca6cae65e9ba42a737fb8ac2b3d0c5e9162f9b34107a2858f2bcd956aba4cd523489d689925894ab4d6430c534ccd3c395f47) (br 156 (k 6 15 0x5acd11e57aa094aaac34c94794e449664b95e5ad6a369022bd929f850dc4892e4915693fae9512857a2e5416554b05) (br 158 (k 7 16 0x149575614fc5255d634b958602aac157f635995e5875860a5e9eac92c4a7ae6b3a92b099c8b5ccd14ccaf2ccb55e9015897330d996355d2f4f564dc5511eab4a7e5995a62da3574b5cccaf20cb35ce0a2bd935920ab9b7ea896aaaa9e64d0464d1c3aacad3) (k 7 16 0x1e48b214b9184d9274af594b3286deb5abeb993a59a86a3a66b2aa2aec144896a34abea3a94d32e2b1105a494ace9a69fd54a5224b1264bd5455d569b25797ba9544b113b812956b365495ecd3a388b20ca5544b35ccd3224b12bdfa6e83e6193a69962ceae6a4e54a8ae48b21a7e962aad64a54ce024cd9341))))))) (br 142 (br 156 (k 7 16 0x1d414e8b57a053d52cbb5096e7a933b8ab25dad765284ea10e3190a8b52db2ad1a46cac435b24569763696e58a82c114ed11022b52e158e26c8f229d5e5b96668942a5a7ebd18634ab6a99a699982589a2a5) (br 159 (br 94 (k 4 10 0x54d52569a250a964e967652bd41) (br 87 (k 4 9 0x344a54f48f2cc42a8491274a710e8b) (k 7 21 0x14ea1aa489564912cc693045a50e349669d4a535294c90aaa757734d0e539860bfad365998fa61966a194e52a1d0aa5962a10a9bf8d2adb3eaca52bbb0ec7d0cc920c6334d162a4a5285a2086a9215861ad594f569998a9244791ed4ea0bd410a5ba84832a5417a912a297110eae91237a2cb112c6334c7d23c832cc50966d15053a5dcb152c855048956c635155ad9))) (br 162 (k 6 14 0x1712a4694d4a55491e37ad26091653a84c92c463d69618de53916ada6aaf35654ad2d945942589523c87741a8231aea2d26712d8657966bd29b431a73d) (br 165 (k 6 15 0x30c814a4c92977e4e99252a9a5491eb383f5b986f50ad2c4a9999a261b655d4794e3e96244976a19663785b9dc8f224851f4692c53a31a84c11ea94a6a52a9a4eabc07cb72bd3a3e942bd) (br 153 (k 7 18 0xd1b4abcb2a5693a828ddb28d9ccd3461d011a5475058fb7ad659d54aad0c61d995ac535a6aaacaeea1a8f6719fb09b23aad6bcaee7aa0aa68828678734cf5bfd4ccc9a647aee2cb6f67d535dca6d5d7415a5eaba68e058fbfb12a19bab095a54dfcbfd4d8d6258f59d3d585772ff43576cab5ae6364ad5dc56d353d2a55954e0b7127a10a3a9fa449a23eaba52a1d42c1) (k 4 8 0x414ba9a9127d29d652b494962bd)))))) (br 110 (k 4 7 0x5255b2f6ca529130150d51304bb) (br 94 (k 5 11 0x2c4974d55d4153d214b39fa66aaa7a57986a5c044cd2e9ea964e916c910aa78a17aada5a94b39) (k 7 19 0x13d5fc6150d8d3255f4eb0e60aa6193652955d9faea9a864d746d555311656d295351d6a230e7a2d4a59cc154d1bd4ea7abfa86a79866754d53cc3a8ada29b4318cd32959b30e7e0d7534fd73998534ead11a4b5294799c992f527a5091236a0a9a95e59935589064890a3b9ea4fd4f2cc9718333575925256a2d672fd))))))) (br 140 (k 5 13 0x2b6a26ea5a54ad2b16ad6156457d5966cd386cd5394ccfd) (br 154 (k 7 18 0x3f41ecb130cea5797a8ecf4a53249957d697aaceb097a57a5aa8a92af8e614c83172969a343474a1ac4891ce1a60967474ec61c1438882a650698a3a3c9ea5c9054891e3a95269962d920a4155d54486ceda72d35fb18a4bf5513655d4168e64a3b15) (br 157 (k 6 12 0x4f5ba9ea2a528ae58aa52d49456a82acb4c3796264bd4366a24894a8ea2a1666b2865722c7330d1d5491da3ac3050b1295552b9430d) (br 130 (k 7 18 0x6cd7da765d47454af81bd7a64913011d4a52d76660a92a3a2b515acb5dc563224c1574aadee7aa8db4af3648920c16ded5d1bcc1a0b1e56555575898e9658aa8620341304b325d5d546be22a5c96660a7a854755d5468ea9584324a52f51d63d5f51ca999856a82a397a45aceafa5ab5ccd1d5cc8353853d24995453d8a982fd) (k 7 18 0x9fd5573504a12152d4954748492d75591dd3d1869292e53a8ed32ce99a7a69bd54332eaeab2aa94e55d954e541b5a7b0d0c9224692bcb3284a569d594fcd350d0e588539065994268963555055d50cc3d1d3f5ea2afd)))))))) (br 149 (br 163 (k 5 15 0x2b4bfc955b20d2d2f4c33463afd4ecb557c4a5fa41c14afc2551) (br 171 (k 6 15 0xe243a03b318d8f1875f11d3b58c4db752d414878894a8094d949faaaa4a5dd554f63b331014f63a6262284aa24456361c679d9b223d6c4955d53d335e68680aa2bb) (k 7 18 0x27aa88e64db56a091eafab64fc451d464fd1714655d3f541bb85ac46bf33106bb4040dcec47686699fa16b115655f99aa2a09114752d69e7b4357c9f5047f46551295769d91147652174fd52567214a5584ad19d594255f292b3c6c7b546024158687))) (br 129 (br 140 (k 7 15 0x14f4d4cd89565454c499cb4d94f52505dad64a96c44b1aaa9c9ea7530d535dd4353487264ab143a9a954e4781d499adad4a54b56f353f40831fcce9aac4532ecd12d45a9fb434b54e4784f475534f5488da9290eb503a9aa95434b56f29) (br 136 (k 6 17 0x5242dcbb5a94364c154d0a14394ebfaa4b91fd67212b726d3a13ebb554a75fd6713eb75a84fa74852d567265ba55d93254b4bd192ad) (br 146 (k 7 18 0x2dd351f5975755b5f52d375435b55130d3d14d4b53d5b6ca7e94aa09869d858d3b295557709d2d4834faaa9cb642e5925a987331064088e5091247aeeae2aa4ea7a5da73575ac7f4b499a76b1d9cfd151a9a52988c2b1a7a9cd0d0e42a64fd285712d4a54cd294f53930c42a7c6caac754b54e1129f30555274a54cd6f05) (k 7 26 0xd1a193233986aee9d411bd874c4bb3249f5250157c8f13aaea728285fe7aa6a869ca2c26a256a609395293da497a1d48151602b741adee3b2e3e98668a66aea82afb0e5d982508ea52896cd93e64a02a4a1d2d5cd57)))) (br 133 (br 163 (k 6 15 0x1fa9a9b25bd6cdd504849a26194b34d531a67a344dd52e6241982b3ac6298a9af6b71d524c3574d12c4bd9e9398096a84aa2a0a921d4f56a51d1ee664c8a4ccc834f6cf1b) (br 179 (br 140 (k 5 12 0x67998a79aadaafae2a6ab6f54f410dea9ead47aabead906a515add) (k 7 18 0x998418ce4797a45b0cbcad27aa8ab5b0f8352c7ad8cbfa23339e8bd504894d4a92dcc329c9f2b4dd52cc1988a7ad888a9cbd2dca5284bb364f517f5e67a88b226e94a284b72953512d112f54e5ba1c74338feb28ae259165c91e118b2a3b3d0bb315649f365069e9825894a6e9726ca63352b50169a9ea4abe598cba1c6ad871855f43a6aaaacdbb60e664c51d5a5356dd59305876bd5f6ee871b)) (br 91 (br 173 (k 5 16 0x20b1d61d4537a029cac67e982a1a8a5294f2948549444dd2d4bd) (br 161 (k 6 19 0x15a40af4a51fd8f30c99465094c4d94d4913d5654145b549b8a432927a90a6a56a32609625ca933905b4251121cbd17a5f61c23bf844a2cc352c6f424b14d4a5306da294bd53847305bb1d) (k 7 25 0x889a66c982528b3a4a66989496e97a116bd2c54534d4924535808d9304b19cca4267115aca9515ba9a9534f471374811e47f0eb354c45dc815946913ea7d366d45458f6b58f2a48fea594d392cd7a619016ca83210a9cd5314e4b37aa2256a7a6ec64136d92853d44509594a74e98658a323d5312854b2cd5a30d4a6093d6e8434257b1d))) (br 83 (br 161 (k 6 19 0x695c50542cf55d8e94f344dd94a6a2866765585314652161c485054d6c25aa528eaf4aa9768caba5aaca2e4b5424bd9aa8a122ad5749d284bd8ea531108558577b2a42c0a6a88abc8daaa90aef49) (k 7 20 0x34f1b4a5494f46dcad4c74e2597a5aeee9c8ae5d9a75363c9f60c8db0c46cdebbccd633068ca62a4a225a8871bc672650548af6b0906bd8462fa9fa719c331bc4b0ac6b0ed7761b0e26cc399aa611d465526897258932a894252a722c53e56c6da77f0994a5314d49f295493d5054893a5a916a98a6698575b)) (k 7 28 0x670ecf55b63a59a82d596a88ab33314d772bcdd20c15adb651ed7722666318a63e9a652932419866ea832151551166a99324e94a31b0669a6629a023dca53958d350d64d9666e906a2a6ac1ac7191fa6ed2422cbb57509244854e4892d4e2a8a3299a6ab2a92298ea2f9066ea37434c45b))))) (br 163 (k 7 25 0x4753b57d653d4fd2cc60e3a9da926cb0c4960a7ea6a58986d326a82abe7eccd3360d3b2f47d8ea0a7a9b26896a4c8f65954e4f906c496229ea2bd9864945247d2b461244b929499564a720d0a9cac2a8abb05374b169a522a6ac9eab4a8290a3a61956852c4dd585fb7f0a94d4fd55e7a90a82a4a538b) (br 83 (br 128 (k 6 19 0x2a423912b0a929ea9f3362c92a75494e551828a23a9424cac25caba949ba7e96256b4c4750aa897aa4a5283) (br 132 (k 5 16 0x197a1aa24766b3d38a6a4394a5e9ea5aa62a4b36b9a9ea8ccd4157d19) (k 7 24 0xf54cd410faaf9ea4faa6b2a8299cd559056a146fa1942589ba9aa82ae8b17a9435e93f1d4a48e827da6acacf1d9eabaa7a22a4a8371294bd5ad732d511525412b55959d4f2ae669ca5226755294b52f4a98de57aba52ae71d2b53921e8655539575412b6be4e6a257ec22e6a1aa6b6cf4bd4e66b0526b1902d4d67abfa820af58dfd5f374bd9494156821e66b993f7f5a63afd))) (br 171 (k 7 22 0x212b6c74ad444fd3245e5415aca15d48930d5d7eaa2305a6a7a226eca5554ed350759eae23f652bfa76a7972a0a92b123a152a1a92aaaa29ac94b55ad4f8295ad92ce828c3ac2d8a924ee12c59323795a29a1c830dcd3358a097aa8dcc6f2ba9f011661554d5534ed56b8b1e7323cd31bc44b1f432babe1a92264acf65575594f4b5555514d53b4c4ad50561425494450e494a9abb1d4f54153e0333) (br 167 (k 0 0 0x0) (br 179 (k 7 20 0x8ea22bde0d9b544d34c4fd1fa829a6b5aa298a76b0a2238abe5c9bb335ad9b20d0ab0a6a5cabea8a76a4a629296a9c93e56a32d9057264d99ab56998849fb35afa3236676a4a724fac482ae6b09a6ac9fa4cccea8abf01) (k 7 27 0xa0d4d754856d5ad6f525113d55d5653d5ed6162d2914999abaa99bab09167abf4c3202d320e66c1b1eb595a90a929e9323e96a309127aa22bd9b229aa6ae9069488093ea08fa85264a53755d69ac2585539adcc99a7a7ea1261d0d19)))))))))) (br 129 (br 137 (k 6 23 0x1761f18c7322c97364a52351e9c9425c85a2194e9faee378ef3351caf0972f4be458b54b48b57899a32d53d4a53051e53ca501) (br 83 (k 6 19 0x2252930c8d244952d4b14645e95b3d51569117354054158d395e4b0bf646988a69024cad2b095abb4f48b3f63214a4ea9a7aa7abb22cb92364a96aab3f1b20b654964a11bd351a5293657645a3d47) (br 71 (br 133 (k 6 15 0x16113d6755cd5545451bd3d4d42b49161a664edbc974fc5da734109a379621d5ea9aa7a7e98280ca4575ea4a95252a522ff335bdaa9a98319) (k 7 18 0x1196a97252a8256a028688a58e3c5357c8096256b0c56a467ea0286a336f12214e0258a3291a829c95c99092b049930e466c8b11dd1994ccc569aaa093a4a92d86a66828ad2c4f509156962c34d46f304952a456ac29a9ea618f237a66464d57f4ecaf30c7aa64d92864abb)) (k 6 25 0x2253d5155d5253b435212356351d394048b4c535255195052d494a52b499141569824a8a14e96a4591a4c9218092985abcb9)))) (br 137 (br 87 (k 7 19 0x354d92c48d1a4c12f4dd2e485a0ab58a631b36a0a3a6f4542fc649d2e4bd1be16869b2968c6a3a42949626e91a990d6a9a52a8abe1ad6247830932408f63cab46f164c1244b10a28f5acb98581344a2c19d828697ab5) (br 159 (k 7 18 0x6aa72aaa428c84794c950a7052cc874846f464b9a9e3aa10553753930531808ea90a8a13e3a29c29a16bb94e4a8ca8b2cd5a14f05535214746f53cdd5daf453d05592754f48c75245554e60a98a421124691e568eb772f46f8e9628cb64304bd809595b5b25e48f485556e4dd1be3a58a32afaa72d23a9cabea096a4e42babb289b25ac64aec7453d55411acd32e616a8a5af5) (br 71 (br 75 (k 4 7 0x9d2bab4953750b266858aed32351d) (br 195 (k 6 14 0x2e4c1275633f551455572ed7f0df33504f55855d5ec6b29c8d55f1f1d26480a0abf9226aa3290a3a8a9eb230bb7a94a809824cdbb29) (k 7 15 0x5ccbb505631429694a5c9eaa8983050972923a949ba37aeea8a9a8c8a6ccd41456ff0b48c999a64ca4680aa25c84cb4d55244d51e6160d2551e52d475769485da84b9505ba6093c374d51bc73586669184c8a6a2b4cd585869964b31bd4e58a04ad454a7264f52a4d9129a8a8ab135404a671d14e82a3b632e67a8eea7cb57620b332958357))) (br 142 (k 0 0 0x0) (br 167 (k 7 19 0x2e4bd1ecc134c7313a39922aeaf6a9a5a4aaed632b5472cca6a72aaac6af9aaa2ab254646a097135545908f5545634ccdd3f63260891968a12448b22444b74b5304b39493c50a1627a824495a58aa30d485633d54d1bb292353312b0b1cc80cb5050fc6334cbe465294146f27566972664b565534c134e52a2962599514cd7334cc151616a0886e8c95665492452991929b1ad757) (k 6 19 0x5a99cc12f49118e469497a6ea02b0a5a12d4aaec911e4dd339a66089e7b2ccad21c5ed9f8296a609a78f1223f1a35d8c682a82b491a599a656aa61fa5c5e8a1415292baf54b5195d972599bc8b)))))) (br 150 (k 0 0 0x0) (br 145 (br 71 (br 122 (k 6 16 0x4d4b943521504fd09fd3d5a48b2a8eb4682aea46a9a4b94e40a92ad1bcb9254919cc2c859fa528ee9ca43290172ed2961a4b15) (br 157 (k 6 17 0x17f809ac80b7561164d6b9a52379624694253d414a5824893a6a9a76f2422661a2662a8295a8e9514a4994d4b12451907cc11a586379aabb) (k 7 25 0x34acaa08eac1374ad2949930c1da8a52a1b0b4a515354504e61192aa7a1a37aec8d594694fcd325539585192b491514a5998379b51943501204976183a9bd4558d394657334cc3294dd9288eb4d4e4c9053054d2746f1a481374995da4237521244a59489fa9e94c2d216a89d58a85350d1ae660aa29f92abb2e4a52b59b405414c5454d616afa42274b12e53d2b61a9c89d284a9294b94d60b49))) (br 59 (br 51 (k 0 0 0x0) (br 167 (k 7 18 0x4cc4ea0a9292a6094648a6701514619ea319aa5e8aa51922bb62c2b4913d4d350529466e290a6a66e023d5769d97d7358ca8901869b2929ea48a9a6a9a382a6a66cd35053bb8c35293d563414d53f48cac68293269cd4911766ac84c1b793c2f4dd1046928cc32457513e0221a89244d52f4c11bd3b25576407464355a69ac757) (k 6 17 0x1334550b30ca14a4fd305512e56199a76b2986a0a6a45946a1a2b012d4991329da327a92a7ea4426a663c982809fa8cce521112409823c9ea5c53a909aa9a8a1519225ea66bb))) (br 159 (k 7 22 0x6a97a6e94a4aa8a9aaae44b131d2ed432f339122ad525610d92847920499294bd2549d5d972458bb4cd5a30d258ea73054856308b5ea823d9764c92252912b095a6c92a17b3d2954f22c955d4892b5614e60a2c2459324a976bd34e6a2e4951d48d92c0456a725da87190f55854f25559514ad415514a5392d57afd) (br 167 (k 7 19 0x234a602a28f65d8b63c9bc1bc91d1cf49110ca52ed4128d29466e25466a7a85de8e42406c6b9dbcd322c205193f5523783cc34dd354f53f50b5d96a519125c533534ad3f5252d5193d50535516486c64893c30cf551495354b52ecde5694669ac757) (k 6 13 0x33c35293f5052d4d54d499a1a90ac69aaf434d24b1bd42da894f60a7ea1a8c9ea475011d9aa6c92aa0a250d17694a0a7ecf486c651522a90a8a9ca6af5b79bc8b))))) (br 138 (k 6 13 0xb92649526694a6a4ca3a895850d1e48d46414e664590ead266bb6c8c5b4cb92ec917aaae8f51c5ab0ea2d0d575255a4eaa65192a699722b6c5ad6c32ec7b22d1eaf) (br 140 (k 7 17 0x354b31769caa6999324e479539ba5692e59d3d1d5c4874f4754a4dd52c56a653569976122459766a8f24b9ba46a6b9f618acc74a5264b122d292353d376662b56660a3c6a85351e46b55b26ae8a53a6a4c92a252a589635ab6d32ed5350dea9e9ba5acfc5a86aa1b4b21d4563d356192aa989551895699320791dd4b5696246b0d1eaf) (br 142 (br 87 (k 5 13 0x850d509162b51a52a52c34d4a5ab529294b14d4c1235864ea3ca3254bd) (br 94 (k 4 14 0xbb17d394cd8950c792cda325d73584a31dd5d) (k 7 17 0x2cc9d2548b3d4c10795d94e15a4b8e2ad8de6edd533234459e5862ed42771855d58487504a92949d29c8d4f4550ec5918481244d5295865395245dfd3569945254a54f44f4d4b35048b60a3c43a0a34a52589aa6c94a4e93d2b55b2957f2346b34cc10da1d896409b22ca6a58976c3478b350d53234d31aca54d5392c4ad53916a092a13552da637962a088961a9cbb50deb3f))) (br 86 (k 0 0 0x0) (br 163 (k 0 0 0x0) (br 87 (k 4 12 0xd52545d4348d264fd23d01304bd514b9) (br 51 (k 4 12 0x13d3d4bb625a328cd3555615cc7736533) (br 94 (k 5 19 0x1765aaaaa58f6438b24c94654a9c8d2549d25c732cd612e543) (br 96 (k 3 6 0x4e94a9c92a8f434b5) (k 7 29 0x112b091a4c9dc9513abd8f29aaea86a7abb30d553d746a9aaeadae6399164ccd66992f4f0b78e640ccdbaba9ea86a7a9aa0a6a92e2c4d52948b4150d245754f55b235865fda654a3d452a699a6a5da86cdaaa35cfc2f9a6baa7e479fa8691a4094a4b8f245a9258ce46a932354a52a479274d356d1e5a946a291a86912d92cc4cd3f2cd4d555754d4a530d516e91aa2952869b282c04b9)))))))))))))))))

set_option maxHeartbeats 0 in
private theorem part1 : ClosedState 117 238 (0x302000000000000000000000000000, 0x88082438880000000000000000000000000) :=
  (br 143 (br 99 p1_0 p1_1) (br 147 p1_2 p1_3))

set_option maxHeartbeats 0 in
private theorem p2_0 : ClosedState 117 238 (0x300c00000000000000000000000000, 0x8888243a080000000000000000000000000) :=
  (br 129 (br 143 (br 145 (br 148 (k 6 16 0x2a36d5cd2d51d49504d115f4d9468ca744ecf4bca82a4a329eac4a13248d5d5571dd7f49536529424f52e4c8de4693e26c8d32c6f494715046d2653a51a8eb5) (br 146 (k 5 16 0x1574d8fe9ba7ad3a7eb5a6a54aec9f3258313ab55b539) (k 7 23 0x27ea0aecd1325092d579265632a55724e6e4a9364fa922d4bb4cdba26737546da2b54960d592d495be8a95b5519f985668a9a0858d7ca524cd12ecc9565419cd142a93ad6a66ccaa25690258e9e68a6e26e7f3d1324ea7a3ba82488b1a64934fd734dada52499504d1569424249b28cc7136995056246cb4146a8a6e9958d334f4775d93ec1896d7d4160d3f589920eebb28c9f2c56b35))) (k 7 19 0x49c994649b08da092a4ca8aacabca31469e92d28c6158aaf35294a9334b51ea9e9a2b58b6cb549576a2344715655758e863d4991ec7714d434699a227411b495939271c4bb5a92d94aa2cb91a96b22afa86b6a7b5d15e52a7ea899b4116b588d65299b4f175c3a72b5a8a9f9464fad66a54d1cad42525)) (br 148 (br 145 (k 7 22 0x13f2db3f335475a8f2968de519264a9eab72fe7a98ecb8fea2a6696c9cb5d7d5109d5db45350bb5a9a2afac6b596b6546b25cc732dad176d13368a999ea2c73f28e6b1907b5a92a4ca8290a322d5a29acdc24ea2d7c9f52d6b09fa48be41b1665ad69a9a29bcfd6a3fa833d13f57d47a699a82a7a46a6aa0cac27c932eeaeb5aee3faa20ae99aa64aadd511fc16ab7bfaa295a6a9eaee7f25) (br 91 (k 7 16 0xef3d17d3328c9327c951bd552bd2d22d714eae6a6a5a5da92276fe96b2ea2a2573999224e91ab9d7ca127d495a8892d49d57563525974595e0753324d532ecaf52d9751ca62bc8f1fc8b3bc4c2aa96936a6a753da089b999432106d4eaca46a5a9b81993aa6cfc5f1bca3162af5a93e4cc93459431908b52d53534cb9fa6626d76378fe498bbc155d9ba2725) (br 79 (k 6 12 0x3ea35354449b113a0c9c57cfd510af19242cd22c89a7ea3a4e2769ea5689c653ab52764992e4d98f25) (k 7 23 0x911219b87e898eebb23492af2a0a6a96abaaaa42adaca9cabc89485734ad4934513af99a4a94aa88ea5091a5193a588a4c453d4849d3f83f97688a5a908a64ca6ab328c96ac446abd51499359fd1c8f15d5053d345766496a508b3638aead6a0a724aa4cb126a9ea228caecfe92893159295518ccdd274851e465434d5512354155525575051a29c9424a962b591a5a93347578bb51d2b56e7f3b)))) (br 153 (br 145 (k 7 15 0x5452d1fc8326ca5274cd0fe3394a4ca5a4e8409635f5ad1e51d064daec04b99cdebb1fc8fa7ad64198d3f42525464a51c53a5d92a969124d93d18d6d141526129aa7b4d254894b5479f8034793a4694a5096c5327a9b2552d18ebe9dadca6aae8ca96a9a8a1ac9b374bb55d35256bea3a5a93) (k 7 21 0x55c4f4cd22d2d8c91a93a135f5448f2b55d5cc732d44b52516c8f5d9673f49c8b88a9a90a96b708712b1324c24ebe5a9532b52495a933f88d1c54e7e90a92a389aa5b194f4b522d4951e22a5ced3753c9d)) (br 93 (br 145 (k 7 21 0x29a3ecdc3f27668d7d6561d6354e6eb38b75b67eb5c65494e44ea6ea69330526f354454128ab6a57254b4a2a6a8ca4a2329925ca5494d11c47d1dc9b4fcc6264d12a49d37d3cbfa6a3fa82c387f57d254d4572a49d26c2764292b0e96a6aa89be9e4996e0a92d77a1d53c833467f3d14a29ea49eb094f46f504fe5492641aae9f85ad253d0dc6f32d414853b24d6f47) (k 6 17 0x11926a9ecae223fa7282a5a4164a68932ad94f90cec6f09b1119f91e4a4d632afa1237a6e90adc5bc4c51a825ba9e00666a77430e24a89e57a7e1bd532b16e54c845ad3e224862747)) (br 144 (k 0 0 0x0) (br 88 (k 7 22 0x2120da9b4ed7751e565494f524b55ad439396f1110995a7e93a82a69092dc992a54d3753f275414d66e09996a7688ac62ad3d39424b52a53f2dd414aca5a38c74156e518de4e906bd92ea3a4e9b98eb52a4f54b5414d4939ec8c4dd3f49e9a6eaca9da9e88ae27aa5a32c26e464396e5193e3795e4b93ab5654939ec642764eb2a86aea6f13) (k 5 11 0x1274ed532b55951d5f26d495449b9fa9eb0ab217d3f27d6a49a82495a323))))))) (br 130 (br 149 (k 7 17 0x274ad2249ca7e35acc95157a4ab658d7cbb8aa8251966a9a7e1a5532651d505392cca3949531cca348cc72ec93504b39ea4a9b13b2bd1613d665da7e91d0c4fd1522d2d25b3d4ed532653e44d264ee4acc92b27) (br 99 (k 7 20 0x46c45374c53d2d525454b315a478fe379560853d5344f92aabd9d3723c95969023eafa9ba9a47a729e95b491379ecfd4e9793d26cab4bd2629eafa8e41d2437cdc932649ec9d2f58893264774f5251269b2d4ab1bd772322a9396294a925dc4d5d) (k 7 19 0x27b515b52714eb757d630a703a84a756e4c956429064f4ad1b442a6d472347149d6b2316264c4c23549a3a7e06aa195a9ed1c61d3e27943a78c65893657d4d3b276448c684992409633f4de364996e1629f22cc99eb72d1ac2339363ba5245a9e88a76589933f2d51593accbb))) (br 132 (br 143 (br 104 (k 7 16 0x54d752d2bd192b426d26a4a265c54714559a192d99a3295aec89a6646ad4166b24093e5a92745569124eaca7a9435464a4695f50e5b230fe91a7e4d89198d6129c9b1fd2a28c5f1fd1297afaa5aac7f1bca748caf24d5f28d25548a1a469992ca36549b4ad5f4e93f1d) (br 159 (k 6 24 0x29c75192d51d254895cc9b4456b50d4152539585654b4776393a928772756a18d76468be8eaa1a4ac70bb9291aa955c8c55cab548a6c4976b8a363dd1d51) (br 149 (k 6 13 0x153233193ab160d272350533235434bd523d95e58b1c2de4ba4d4397a66518f62c464d36a8a8e95274474995198e3baa46f91aec2c9115495e519363e8dd245314f91a5893ab5) (k 7 18 0x147223935154154a9e24d5657b06569628981d6a48760e872f1fc7b02f2aca7a1a4b1d5cc0fe952047d2b49f24c88ac5255964626c9327cb197a82286bb4cc9357cb153c18ebe58afa92956a8c8c99a5ebaafab2aba92957115055349)))) (br 145 (br 138 (k 7 14 0xb2cbd5729d334b53726ea695a3ba8649abf5160c7d57d4326cad24d8e9693f4913349a5a4f96a4b53750d51a490ad132ec1abea1a5eb985bb2d5f594d1a7a5a11d4f4b4aba4aa22ce5baa2a7d348d2151d9bcd432ea2a2a32b9a9296a4cad52c7b274d127ca3525475cf06588aba8749475355ccbecb6bf2b) (br 153 (k 6 14 0x524b691ea68ab534f59fabe498b72ed51535499aaa54f53ac256962b9a6244abe8ca6e25f5320d49659474bd4949b1c1fa9e9f8834fc694752d5d95a5a90ad1) (k 7 14 0x934d4b6d252b254ad44565274a4aa69f9323e9a22a53f928999a84de6a4ea7e9cb2e9abb468fe899069f952b396a429267a94f4ad534bd7f59d3f22237ace4ca5649946a927e7f5d93f8eafaa893aa953d65535494b4f5589ea3793e3c8ee5191246aa52d24cab54d6f47))) (br 141 (k 5 11 0xaa8a72dab1265379a93ab532c4e90f5153d1d4dd135889ac553f5aa664d5a32f) (br 149 (k 7 17 0x47458d7d954b666baa265193a6895ac7d5caf146c193aa0a268eaa64ca7d3f15ea990a2aaa92d53f28cb32bd4f27cb14b6222e2afae7572bc99494bb53ca39a93a2cc7328e874719689858c44af15eafa22c1a864db1c5162657a86cb8a9a26fc445524c92e4795e4e9a26f16f65a82a2a2a88a8ea4a4d772f) (k 6 14 0x15f4955527d2d0d188996498eebda4aa94b4b75d9628c93e32c775943469b192ad5b51c63ace5a99642d0d5f2de2b2f))))) (br 136 (br 143 (br 144 (k 7 16 0x2566ac74fc9f50c49abccb10e9493695ae8f29f855d0c9b92a669e8debb504282c7a193e4d92aad49ca7a82998728d8c3c946f2bd7546d3f5cd419e94a3695aa911b9a946a1a4e126408f65693ec72958f28c87af95ea7) (br 149 (k 6 21 0x4bea2bb334a11bcafae9464b8ea7d2351d49cad48c1f54697aae5299a8dac6b98de9fa4639a7ca0aa4c70e691a4e48d52379465782c69257c54a54a53f37519235355cc714fad533) (br 159 (k 7 15 0x9ea3b7358d13193352349b53d2529c7b6395e4f525475525cd6354513a3a32ab065ad5252b47d438a616ac75052514ca95595ea7cec5d9568e94ea3a860e2ab3d4a754c8c5aa8e6694e2c4832a4b5b9a4a6582295b19495512053b32c912a6462ae269f) (br 99 (br 60 (k 3 3 0x2e33349d5f) (br 87 (k 4 7 0x9d8fe50c958313eb544ca7) (br 51 (k 5 11 0xea42ccc7b5597649a82bfa92a7ced254cd355054f2c557aea928ccbc9ea6697a8292c8d13) (k 7 16 0x1474d4cd4eca12c47548c8527ca3a465099aa715325143284b12a49729c71af9894bd3b9aab29293ba495791ccc20d4727c9a95641a9ec7a9c28465a3a9e9eb1e31c96c61bb3568d6d516e6086b9d76862552f2c4dd15f53e5f5d1d5491fe6613e46ad5419d8a12c4694f4a94ee475128a91abe89a4e4fcf5351155f575714a4f54758349d4510d1353ac775)))) (k 7 20 0x58d4f1b51b544085a2942b51fc6f24ef6a8cf5415b53329c27c915aa824a8fe3c95e49ab40c6a7a5e4daecc950d6b49d1b2bccb3e8af92912196665392511ab54cca7548cb494a92d4cd2ba9eabea492e632a49b5aada4a996449262d54e66a4b6313b5adcd3f35))))) (br 149 (br 153 (k 5 15 0x874a53526d195da523c895aba2633f5732ea65aa2aa1a7b5f13c96cfc8b23d4f) (br 93 (k 6 15 0x91cfc7b51d4f1e49748d2a9ea827d464545474a98e9a9668cc9491aa40daa94764aa7a5a3e9bc8c936115a4a4a89a1d4f1bd521bd66b5) (k 7 17 0x31c5446b22d2756d472469da8e46a4e51a7d6a05ab531c8f1e51d5489f52c54b32bc22a90a5a47a2642a3ac95ed5e8c95256a4e93504a1a5a26a926e91e549665446323d1329523a090e9da7e1229f204934552328c8751d2746455214fa26d531cc8546d3f49c973194691a8e89a7d190859ea8ea885a5291236aa56ab1))) (br 145 (br 144 (k 6 16 0x1bb154b494936be9ba56a3a968569fc932dc9f9e88dcf529525694568611dafcf4951b54346d524551d93a9c2a53f2168e52aca64a774127ea9a76b7584c92acc724e7a7a92aa0a4e8ea5b33) (br 159 (k 6 16 0x2b414cf464c75472552d5051349444976979628ca26a7aac53d0c2156b61d8b53cf52d68c6344ebea0aa29d82c44518c8d5acf46d494dd4b6529f1338e8b18eeb51fcf529d259e91aa9) (k 7 19 0x29c53ab4b15f54149432ac19763bd8d3b46e9e97aa33d2acc7b4a5aa3264a66bcaa2127a7a9cbb5e53324e524f5515e533af82b67a38ccc9544c8ac945593eb54654323497a78da54b06af8fe41a4e8991e40926a7b3866ada48aeb292c4a90dea3cf4ad0df335053b0ad8a96299926a08f32750c094b1a8cbe92c7))) (br 137 (k 7 19 0x4945167e8d95ea73755d50e42b596a5891a6347924d753364eb689faee4b474b4177439791e9385b992895c4cbc2b3ab9c75655842a59d5c4855cd61af98e2c55f5968e66d1431e3a5a99b1918f2d4967e4be922a54759463494935252790ccc49c4fa4aa391693acd73a9a9229e4329) (br 93 (k 0 0 0x0) (br 147 (k 7 14 0xa8abeb731c9328d1b4b5434aa92caada5486e9d56da3a3259a5aa1ac53b009a2cc74bccda7a42298b66ea32b724ca3a352d50d4e3e8b15aca4af926b6a763ea4a1ce8696a5eb593b9ac542a245b1cc92b5494996a5987922c89464b516d675cd3b57d6f33) (k 7 17 0xa732caf0fe9d99a11a4f9028ea9ca92c53ba995eb322a5aaa6bba7609fc3cf543504cda3a673526b3d2c49f2551d5558f4d4a955b06bb815cf579525335068e3f86eac4ad3351d9dcfc2c6bccf4ad3d5332551953d628a99b2f08321))))))) (k 0 0 0x0)))))

set_option maxHeartbeats 0 in
private theorem p2_1 : ClosedState 117 238 (0x300408000000000000000000000000, 0x8888243a880000000000000000000000000) :=
  (br 143 (br 129 (br 145 (br 146 (k 6 16 0x58d5724d3d53c950991d52f4da7a9f31497d156bb1a9e9ea9668a9248a821fd2d3459226c7f514c55054b9caacc4a84514aa84a96a0ad4b1932a9) (br 154 (k 6 22 0x27cb160cdd5f4cd234bd2ad9fb19b546561af945abb1e649639bbec4f9ba469562ecab2c65a64d3c9315696ade49a7a46ccc4ca66a90aba93295154f2aa669cafab51769592741) (br 150 (k 7 19 0x990fba8ac2a0ada84abe9ea7c9312c771ec24d2aaf9369e9ba3fadaa4aac24d32999569e9f6bd15f20c9f2acfe4da9268ab47daed3d0fc7f235392149326c8355a566591e4894956a66c527a6489723d33629424993ea0abeb1) (k 7 16 0x4dc6ea72b6a6e55d8c99d44254a923c9f4ac992d5ba3e899588b53a8c4d7c633156d58497932abcdd4126d49568568a67f15ac518a9326d7b090b52f59d7db2aa0932a4b12669a329081a7a66a8a6e68ab2b9a8f6368d6516b495bd595ad872d74b4dcb1b465254a833d)))) (br 151 (br 154 (k 6 15 0x42ac27aa5b91374cd5653350446b2c58ab2b8b16448ee54cdcaecf54934e0d53d3156f24d57544f5b899a3149333537908af4f4a9a0a93252c6b5) (br 161 (k 6 11 0x1525d95e588feafdac9e8c25091a3f95e5898c9b187a3ab292a7a96a8a4a97499565064d8668fe579dc9b2c592ab) (br 98 (k 5 19 0x17b5d21547204bb25c9eaa494ac483bfaceb0a7a96b4a99a9ed1a262393656a929c90a90abeab) (br 175 (k 6 16 0x4f41850e7a9625494f46a7b7d4a44cc8f3f9365a95246d645d87629952569eb6b1492d7069b876588a6b5b243c91a9b505373755e479324492e27a9b5d9425a96254a4c07e92469124a95aab) (k 7 16 0x1255797a96a124c8ee93224bb2b4870fe97126b793e4499256aac59d333f912a3ad6254e246a5224d065e9964dab2b58aba7ac2991765691a55b454996a7a2ecaeb25714f48d1ac64abca192d441fcb124d832acbda285c67aa4a9f7b2ae4aa5aa521))))) (br 132 (k 0 0 0x0) (br 163 (br 148 (k 7 16 0x65abc7316c973ec1ee6a890979aaec0dd12258fa5e9275452d19d5d4ac8950d423d52a41ac4a893289a4ea0af2688ee4d56a93057aa295b2d49a092a9aa5a11295aecb1235f64c96a9f1eb6b3355d55ea2bca825a9a2a485eaba9ea92fbafa262d4d1564b1a18b6a25499aaac688289129ea724aa92178eefb27aa4b451324c8350d56c5) (k 6 17 0x1ad574853d2f491524e2bb20c9693241ac4552344caa443abc4f4faaba4e4c8ee54a4cc518a448fa9e9ba90a86668c2a0932a4aacb5)) (k 7 16 0x9ca7aa4c95412d4994b4d13ec4ba7a4c8964693e3754f3155d7d8c38b3757524b63525593ecb52bd2d2649f41cd42d6fb2d4ba4d95d4b59261d2625d512346712a6ebeccd1224c9929b5266a4f44499695a9341564236b258992fb0be38ad464a6464cb405c9ea524491c8f2c4ab3e8614c840aecab574dd2f4b17d88d5aa5b354fd7cad))))) (br 132 (br 145 (br 149 (k 6 12 0x53dba569364cb0b5150cacd25612c4268efa356b22659262d4bb50cc56eac22c4c550d475ed145249f59cdd50d5a58cb4226c699a2959a3aceb097aa1abe9da831d) (br 164 (k 7 17 0xa95ea5c06418ae4a9266993e3aa04b1ac53b344636223cafa5da769c9a258d5f55d0244562ad1f4711954a89156a823157a4f8fb588adafa872d06993e9b95648e355aa8a764ed37a3962b5aca3ec548896a54aa325) (k 7 21 0x5857b4b56b4dd255ccb6ac208f1fefd8f15b3b2f49dd8457a2a225b4ab4ee4b6316d63d7996aa25aa329dce41ee4aa0a5a62583b6979b0d1d43558f6b691e5e9323fa5a9c936b7a22b5a4aa1a6ec7a82a3a771d141acac29ba5e9ca32afa8eca8a724d412ec4993e4caf55f655472c65a9d896d1d3b4de2a51ea22caa8a6e994ed394764b67))) (br 151 (br 85 (k 7 21 0x2d44d5f50c244a926506389a2a3a9ebf92a2f73b5454f4b53951ec669892b16263453b235616a6b2889bab2ab6b79fd8f5ac9b2b407a8b4f23b83265414b68650ebf5d4ccaea8a9895a9ca8ea0abe6e96296d2519) (br 79 (k 7 13 0x1ea388ea56936448fe831842096a5e9624ed71254bd2c6c6568e75112d9cab2a7aa319196444dd32d26a4d7cae95aa391a2592a3f8c226d474ad5e15a8325541525452252b58b4c5e9528a9624c8c22a4b14552551458c45311634969a8f13) (br 73 (k 6 16 0xbd009a8a76c18ea89a3a95a8ea497b5d47565506224ad1a8caa52d1845167648a26475524088f4c9362697a968fa4e52b51d1aaf25644a6e7a98a8ca923ea5ab12fa5e9326ea32b5) (k 7 17 0x2836b58c8992e7aa92c2a575926ca3a445d2ecad224bd255254182296a138968344c73548fe4ddec5f68aaea8e39a6ea09ea8ad4458a8a4b93218d831a4cb2f4b13145d2bebaa4a0d61c387aa575da08339682c4cb40d75615655151cb59bd0c8ea627aa5b190cb99a6ea0b062fec191b5d4b68656656bea935f)))) (br 142 (k 7 16 0x15d4b4bea18ea2833f8894e928ee259268c9a6ab59d2b4dca2b127dad7634dc9357d332beae8ee9bd04bcd855256ef2c895e4cb12afd14ab4fd715863215a88ac35d69857d525797a559a64cd752ba1cec5152b565615057f5b53757d520689fd0e3455653d768614e4992b814ada747) (k 7 16 0x1493748932c9553c9faac43a8ab396aa4b36b99ba2bb519597aa08a2dcd1360e7f47254a95ac7f32d4353ebabfb52b0a7e1635d53d615c47f2d5755f4bd25692a095d30669abac4ae65592ab0a86ada2854b6b5d3764b3b)))) (br 125 (br 145 (br 137 (k 5 15 0x2daab2057563c9f5047f2a51153d15095629523fd25474dc69ca914d565ea233f) (k 7 19 0x32d495d4bb4eea33d51d57312afb0664a76abd145ac8fbd94ea8951a3cfc4fc744fcac9aaca18e922eb615948d59d4951d2b338c94ad45525355b419cb55bd935ad3e6295b3b2aea2156bb1ed474ad1d96c5433b264f84fe35295dac262ab254a3ab2d151515fb1aea4fa77392c53d9ab1ea884ee8a94a7ac7d8d514e67e0a94a8e27b55e5719)) (br 157 (k 7 19 0x1e4ad095aa6223ca32629625e8dd56a1c571629f08eab4e489b5afeb3a92c8a326596a2857f4655b64e8ab791e9ca964f9638328aafa96a8a7a10648aa4dd026ad0b53daad5f8889fc65375247d2b4835898b630f21e53f5fd4920c57535449965e96347562a4a1e228a888dfd31575569c98b33088a253e488962693f2555a948ae1428c9023eb2c891ccad254915898ad3) (k 7 18 0x224b127aa92c4911fcc92b622bfa3aa0a5698a52d34e56b0532b5512eca761d570cd9fadb735051560e228ea7253d11898711512ed5958c531ed57889679aa72a0a63335ad15afaac1525aa1d8f1ecc96048d8a94ea593e9c9510e2548fe46a2a4495a9eadb1149d2d314e64fd5719cb132c9f52ec614d3f525154c5394a4c549e273d5854f4747d57c994ad35194c9254a92b48920cb19eda747))) (br 76 (k 0 0 0x0) (br 136 (br 83 (br 145 (k 6 13 0x15117aafcf5472a341040a7d432ac915daec9f62565334912b4d3494ddb1957a3d249ed8c8d59d1d58632a8a8e549022ad7a55e873f) (br 79 (k 6 19 0x44c272b515515574f56d24c673991a44963899522a506252f532cdd4f4ad4d48969d1c9b0ce6692247891698fe558f65dd7d19) (k 7 14 0x494a4aa229ae67aca4374cb5b49194cd54149c0497a8e92a3a89e1895f6b24f1307558c89488e61c5763f89526d5a15a9b1fe3a28b515252105553d6db9cd4c8d8ca8d0d131499ea4a94a7e8ea6ad3a3a3238a66a791291475512b47f2ec7b11d3d94214cea42d0cc0b4ebeab))) (br 90 (br 87 (k 4 14 0x4798c935152b5449f285191dc9b234bd1c4ad) (br 159 (k 5 10 0x2348527e8aaea6a4f9633b26d2b44c05a7a959226ea4a46a87230ad549424f91a93a2747) (k 7 19 0x410b4c9334dd2b4a2936891ec692ba958eaa4a464d68a1925693f5d3356549466d24a951454cd6a243055d7d674ed7b234a995ad615eba5595aa4ae35151e7a6a64a8c8ab4ed49544bd51ccd9a9632ec38d74c915d44ab5194d68a4d64e0b8d451952676a7ac6a3cf4a3a47453751349eea550a12151557536449624895aa38bd468b14ae32196934949f2acdd2466a67))) (br 146 (k 7 22 0x43a552344c7526d430961e8fea0cf46520c4d2546d53e762893d3aa2aa8826a0d0e08351c979eada48a7ecda3b7152cd329a46a9234b19926692a454176488f691a9e5d54a243d37449912a13344d8ba269528e8ea9529aac509924d92a438a62a4912353b37526af) (k 7 17 0x4faf4ab0f24b8a6478f66eab52b2ec6992e4990a47ac423c971b49f56a253527e0be9f8f71950d2712b3534d624480fa88f641a8aafc8ca12f49715d2f44c955689125c871c4894d49544d3b0f25095a4a91590a0d56958b69bb430959a95aaea436b44d3f524d319c8ca929a93659ec6ae856e8ccb2ecdd4d4c929f49a89a72f2daa887eb2a2a69996b192a54515a4a8a9fc8ca733)))) (k 5 11 0xc54a47f2a57b34d375152718aae8ce69a4ab6a3ab3d1e86a28fa92acab8a8e9c98a94cbd3f)))))) (br 151 (br 137 (br 138 (k 7 14 0x9f58956d329ec51dcad55ca149caea9e5690262a672d13669a3291b2c1ba4d314f98aa195d5347d20cc52ad7634557a38b8d5c8bbd95e69d15192353751e560b73fabd5a2324d9a23baec8d2bcb7314a6aba99a86ad55e5b09) (br 98 (br 85 (k 6 14 0x495235955b4aaba6896257512a28c242ce429d553129ebfa0682aec4daca91ab230aaab7a9298ab45054954d858490a40e52a2a5a25576425475955a51e634315b19) (k 7 21 0x515494dd4f5053f51e0aa19eb5d5955525269d344aaf4adac691a66aa9eb2d46448a46adb369b2349b9a64691e4d87ab0ab89a23e9bc812349b26e934886f1a242a4d29234955548f22d252b6aaa6d0619b49a9f29206561234324e8e8cabc49a46a9aec4995e02f096ea6268931a6a4e3a90a7a9094cd4d4dd4f51d275ea32a911e4250691a8e69ab6ad)) (br 93 (k 6 15 0x15b20cad2a5370c397aa9264de3b9a2951a2912b47d21c7f265561bc59cd2118ee4a97aab6cd064b66e4dd0c9686f2ac491f57d2b6b6aaa529bc6523) (k 7 18 0xcb595572dd09444892b4a129b432d72724c8eaaa96992a395d4b55553d4d285a634ccb5495a0de50b4c475b91e565652a4995546b4e5718ca4e28527335ec2bc8941916a6a9e49cdd831fc6f27c9b56d6eb792d2249b69a6655a62a38d34b55958d6f56d474ccd152531a1a32192aaaff2d22cb72d4d33464f29)))) (br 129 (br 148 (k 6 21 0x14d4956f5553d2d5115155925d364858a44986a3aa258cacb749c9991a66aaa908fa4da563b95e68a82929334318a3164a5d96a4496337) (br 88 (k 6 11 0xb4a7acb0ad53e0aaca829acdc2a6132b54c0af5aa9e99cf59618cc654a769aa828325cb7a185550e571127a7aa8727) (br 98 (k 6 10 0xa6aa52d0a2ad212b72ac9ba19969ba764996e95c8449963545095491a27b2b5549b57d55052354324d374ed6e20d572519727) (k 7 19 0x2a22bb514b57d8495605d4a9064256a5497acb2b4ab1525e99a2a55a5592a0bd36a7d0c125526499a4a92ea195a4dcae2218e6a999324a8eea895a5598664d3d6f51c835ec88a8a27cc31dca9a8a0aa395b2b0835496e65a7a32ebe9acde461969ba66a7936a2d0d5f4ae42bb)))) (br 132 (br 149 (k 7 14 0x11d575414d4ad2f49b5257a54a92619ba5c64a26b5d23e2256a768cd44389534704d5272548c755491a49a7665a86a9a9f2560d5e7a8a95e95ac511e475526295a8c9a6b111156abe49a6a6598a5784c8ea829a69330d1132c5495a88c8d1e13bae8e2a92d4812b5a254d2350c929ba47c455f4dc59d7756d7f41abe9bcecc32b57715) (k 7 14 0x16b3947552a4a829c96398a9a8ed9c9f2c5151195ea9a409ba8aa338d2b5315d84fa5abb534b15e6c74f51c20d2ebd9ba61902512b576b78b0cb55f5be3a585674568e9fd0c254bd5daae569358aa929c91d5168f37)) (br 136 (k 7 17 0x2ceafccd2945458a2b4f09b2d4ad1dd4b8aa829dae25e96237d0cc322a58d479eac28ca925d882d25534652751e9e908a796b832ecbd5253f1494fd1941a9eb157e872355559a8a42afa32a7a8669a7a1229b50d352bd1d8a95a54a7ea08790de4fd22aca9e4789a3c97a8eaa519254ad1411d5264fa9e29a6d7611e5d1b5154a44d53cbd474a12b495465632b) (k 7 17 0x272a393ea8ad2beb1b2557cb14551d4f6ce4ccbb5169214954d7692d44c5455459b9474dd4554cc94569e9f92556c8b504b5276659a7152a5394fc48da6a0ac4ae96aa4a7692a8261a2abb22a46a92b1a7e58891919ea5ea62a0a7256b165612945561ad8ee933152d2c4ad064cf4f55466656a9e62962918eea0987674fe4f05))))) (br 147 (br 129 (k 7 18 0x25accbd2dc9126d134dd232d414d928ca7a4d9424dd133d4954647da468ca7a50a256e4c8c95a97b292b54f1924795a3ed5a9a992a09962aa8ea4c8c934acb328695c46a213f4f5049326537968c989ac45baa232d47919229aa569d8b32b4a925d357d8816893b4d64a2b69ec5) (br 136 (k 7 18 0x4fd5527d356554f465494ac95ad42ce9e569965a9230fe9fc4d5f5fc91d3cc34b491d0cb353d1c9da8e69a56894ac9b2f56f44c914748b34d26a194e919674aebe17ab14ac79a7cccaa8b54cd7f89a5a9f85babe8b5453f48d2da79860a63228aaa96a7a91ac2ab25e99a6ed3d331fd214fe872912315b514eccb51cd34969229f5134e86baa5a8e89f23d2557d4f2c65715) (br 137 (k 6 20 0x1623f96e9fd1c5ac5495a9f33099a8e6697a5aadca724e92b59a28294e49a9aa4b2d4741499564c92d46f6bd4b53d3750cb7a9ca4a2992a4a529ca8e9fa4323) (br 144 (k 0 0 0x0) (br 138 (k 7 15 0x13b48ccb27b3329c9f2ae969974f4c465a6e4dd4c9daea37a9eaba5b2b05bd1ca7314b326d71326922669134c1ab24cb26ca71625396e65a7e6a56a9ac351d61564cb2768b29c9f256d315b2d50d298e96723b3b2858d32d2d524a7d1e46fb) (k 7 20 0x11d48d7534d4d1f48d2f4b54b49f2449ea4aaaa3aba9164953ea726691a5abaaa2a79a6b10b753e4659b1491a4ab398a58a6ea7d4c9692d1de467a93eaa936a0a62a7a4a62a8e9dcfc55c8f2d4ad26d595ccbd32c5f998a962a9f2b0a727e3a3c98a69a7e96a5268a56fb52535)))))) (br 159 (br 137 (k 7 18 0x50c15714751923a8295abb2f49b2ac5e9eac527c2aec54dd1d3260a88d4d111dd73494a12bc9f29ccb485521f8a6414fb15ab095e989629999629a9c896989f338449966ec45394c499c14bd0eea5a54a5a7cb9ada65a72a9ac56e5d4a7574954ad395352562d1c176b72ad6f29ec637905494d19c90a9084e5415245332d1db68fea72c449505534ad485762991a50adc8290ac534e8e8ca8723) (br 125 (br 140 (k 6 17 0x2b56d214a15dd2920c9f2265ab7afaaaa62a88fe2de2bca53e95a726695aa6cecc34f410aae196a74ecb1335332b465956bb136c555ec6a8862a7b4d255254d6722c65723) (k 7 21 0x1eb3b6149b27c0be47996af977632ae66a8a86534ad204c39c93e9592d315492f567344ad5852b27cbba3c8c489ba96a869ea567a9512b48f26d4357c333753637996548fe4a956a389b9293d96a8723554bfa4661a672b287355d80ea9ebd9772d2a53d0536995a5ea532b50c56a8696c8d620fd494f54357c6f2b4b187f5249b2a56b2b48b59c8f5467ac4a4a96a872334d5553c4531)) (br 145 (br 130 (k 6 18 0x29b3d4452555d776056d475331c45eac6a991a9e90a929425396b425259c93d8ecdcc54f48528692b7a4a9b8ce3b986558ae4f99253d3d470772d56158d1d564c35d96284a9f2b) (br 136 (k 7 15 0xbcd7d4f3d46509505514942da4aa0a5a4cc5329d4167ec63f925a3dcc55986b1cf54950525595475454f673244ab0632d625495a5ea7696894adca2ad2b0c64bdb189b2c4ad2ad934f2b2afd0c4b53d30cad46576465632b) (k 6 17 0x19737525654952d27655b2c4b57d2d59e92568ad9ba32c18ef6350c0fd254ed496290256a329ba9a58ce49f068cdd3b60d676597a55a5b1d2fa9cac2a4aaeaf91a92cac6291ab3abe5596f47))) (k 6 17 0x13b51caf26c0ce8ea593e6197a29aa461c655f50d765784896b4760c952f5294654f4cd435893711059ac53330d52508e246937050a3c960ac5)))) (br 163 (br 137 (br 79 (k 7 16 0x27294ad6a72bd152461327952c91475312bd1565aa4212950868965d768a94257a52828de5eaeca1454af2c4b5424d61ad23498e656adc475154a531659ea9095628a94a8254bd44559650a4239ad74f4c4ad53a5644906d3) (br 167 (k 6 17 0x299875bac733504516a690a9aaea92699054ab22a096b45535394cd7319b4950d215bca4a2aba929ba9094eba95ea091a2c4a750e53114ac2aca12c4c52f56eb0929a49a6b3a8695a4323) (br 87 (k 6 12 0x10523525504b72ae0ac5474658ab4c96a5ba8284ac511252aea4a95c158ac4952888952448d2d56e8ea4c7708db593238aae68a3aa7) (br 183 (k 7 17 0x15732c792b4ab109abafeb59968e8fe09965912932ac8755cf2a90469e4d1244a794a629c96256a121fe46c5242b3afa9ca6e4aaecf2ae98a8a96253925849091fd2191d0c4752949477829ea889425488ea9d7f1dca9315154a437d253159d5641a5691b4d63) (k 6 17 0xc54a4cb2851519cb142448932d30368d6647726525336528894254a3a588c5849a6ab129314ab2c4bb4cccb1e70e8188ea62fbba89569888ccd154c612b7030e1d03455755b98a689625493293))))) (br 129 (br 145 (k 6 14 0x3ecee94acaa0b1eb3a7a65a433755ca8a7b2b0de2fb0e28a9e9fc849bd577da5649d7c0e2cb5cd76499865aa12588fe5b91a9f0a95dabe299624f8549124a8fa3b92e5aaecc5235974f) (k 7 14 0x166932f47d4ac8d20c7332c3e956489965bb149f1664c9265066ea28c3a79964fcd4aaa7a4fa565b95a5ad0ca94ec54922969072b2569f2cd76579434f52d504b52bc9f53d2b2a5620535aa66a0ace3b92b2b49c442496e6190e4f95eaf935959265491b09)) (br 125 (br 136 (br 149 (k 5 9 0x2533312a6f34d0f5f25c5dd3cad12a69abe41a469f) (k 7 22 0x27d6f5fc1ae7a94ae69aaa22fa86af966212a8cd52d2b69ebf8132ce931504d1ce865990eb19a64f906bfa92b11a696b0ecdae2a5ad2b9a92b0dfc754ed971ec794a4fea9a6a425355c4b51e529594bbaf8588f66695a4b8ea5eadc4d4c98a962bfaad491e45692e558e659aeca9a7ccc2c5415e559595694cd45a7aa2b0a4a2dd3e455334b56342465a7cc31e6ce57d3d50d572f4832569323)) (br 142 (k 6 19 0x26ecb56d672ac772153d48d6f54ca927d314d44faba3ba9abfacf3b4acbda46b7996add5cbfcb44f92207f5696c694ad625594e5d952ab8ee15aa92dd7b09) (br 138 (k 7 18 0xc32855b52c9150c9954c4b54321d6eafccca72ac53c7f5091a4ca5b3b2e668abe9f2925898b2b14334d739da925d8969a659992b72acc955962a68d662996599a654a673b4ae9e4194e2c4b732d612eca74fcd4118de9ea5650cbb32d534dd4958529535454ae9eab951525292ed574aebe2dcc920cd12a5675bd53424ab5152b5ed3f23) (k 5 12 0x4ad4d1fd254ecb1c4a56bc9a29d8feb3a9aa4cb45ba7c9dcd57f)))) (br 149 (br 130 (k 6 11 0x13e932b4af426bea793e444f29e95e92a66a909f54a4a9495e2c52a56966d313749abe5e80adeccb5795a91a9ec5) (k 7 19 0x35c54995793eaaa665d957af9eaa4a5a5897a16299abe5daa52d16259b4e3aa7a8253c9f57e47090a19ac7b1e45b14cb343a46142b51e4952a4bda3a4baec25552b1252d31264aa52b88f62fa475f37869ca4b12ec5ea553e0b325652589a693504775782f55256aed2d28454a7d332c4b32be9f11)) (br 132 (k 6 10 0x2ed4f1bc9954d452d288d7d11496ceab926a98cd794dc339a7495347f59e9e167c5976569a39355d3ea7088a3ab2d0ede83) (k 7 17 0x57c2e75f2d5419ea665bd532d64acb151b7a5b4312d2f6a2468dd5264224552a9921a1a8a3c96e2ee425a9633d62543544954954554c8916f6765d3c92ade4f55f4cc775bc98a924fac29e8d25ad9d96bd8999fd494f54558d8754e6e32d6357cc51dcb71e40bcd34a53d4b54e096428dd29658f349514b0aea9bd4e9eabc14d1)))))) (br 137 (k 7 21 0x15723b6722c7714ccb6fca133475324bb2bab0a5a458a6379ea3b8bf916a1c55571dc932ecbd3d63a81a421ea81a3d199498d2d5ed55425152a4ad3259b2ed6b465414869e47529578d60a1a799a59ca6a6b75bc8a9928ea5295ac64ae9ea9a32a18a4c55294156e69a4323) (br 145 (br 129 (br 167 (k 4 12 0x1ee8aa0aa692a6a9ea42bb4156f2eb633252b) (k 7 25 0x2345d98ad5d3541495214d5294ec212a91a4cd464952448932d354853b2f427e3c9320d77196cfb2a90b467d96e478ee6f29b8d5d82f6a2479bd77958ad64848926b7b1dbc56ae6c4aee61acf515b57954d4955d6f5949aca5054f5215d85dab4972148d285692d5b79c9220fb484d108c3730d76828c68fb184f51e4a9f6bb225354265629a9aa132b499935f)) (br 144 (k 0 0 0x0) (br 132 (k 7 17 0x5256f57e6aaca76b1ac2c49ba92a9aa9a86bb20c92aa6a4ce44d4de56986af91a92cad49a6b1249ace2eb2a6eabe82b36a895a9d8abcd5815854554e3a1baa92c4ad95c5457d538eae6a8a9e92a2aa6a8a53cd32b563a490733) (k 6 18 0x47a771d544c92b45dd9d6f1772b126bb4e4812f4955ba66b1a76ab933454c92c4a9474bbc7aee2f53d2a5815d515476be4e54f6dd5f58e922ed7361cc9475631dea657e570534d19)))) (br 125 (k 7 18 0x2671d0c55d932649a23f986adaeecfa86b7abe3bd7567143533263a9584bd4c8522cb334cc920d1d21d4357d2b9a8170cb2a6bab3a7a6981734d436466aa9c7458b241027f326bab3aa6ad1432b9dc5503) (k 7 23 0xaf95e34d975cede3dc551d224bb4b55f166c354cb52f66abfa82a7c2415f8aab7b36852664c142ecb754eb6a7a56439865894f2bea6aaebb2c52b9e992a88af4b57f132acb46a1ab63e8d692aec7f4ad510965d8fec31bc5aadd5309eabe76a9996a19764cd6e50c86521864a6769eaa6a7c960b0329d6b)))))))))

set_option maxHeartbeats 0 in
private theorem p2_2 : ClosedState 117 238 (0x300400000000000000000000000000, 0x8888243a888000000000000000000000000) :=
  (br 143 (br 83 (br 133 (br 104 (k 7 18 0x8d51d211bc871c48f22469284f54d51d1fc9103748e629491328d6348d0950c626b2a3b8298a533fa5abeb08b655a4637922acaaf398e83d8df2350c91a8e912f49b204870eea39ea924fe424c51d254994a4c9932bd9aaec9313635a929095a2046f265462daa25096a528969a926af) (br 144 (k 6 16 0x5f51e7a4aac29ca6aae926d3654a54a4872ac44c8325c9357d5ebd28e9aaba8995ab5922cd2ba51ec657b264ba9e378a5cfcafa1abe12d3150d3f89946bb) (br 94 (br 159 (k 6 13 0x334c8ee338e65120cb0a1c9d2d53d26c2751d38ac234a72a3a2658884d1d3553e4656aac21d5119d4741a3a2fa6eaf) (k 7 25 0x102a7ace4dae2af90eabb12bb2bd1129f29026b8af68dace9ba733d49d4728ea1b1eb5926a4a365aacaa892a2398aabaa239936af90643aed6b24cb52acb12b48d2867216b5da364ea3a8124cab98a7a12ebb8885dcf49b53e535d0d1dad6126d4f57ace1cc831ec874453d28d4326caf5da4f35)) (k 7 17 0x574913756751cab26646a38a68ea22aeac64d95da19464395ebb0675590ecd2c412256dc4a23a93a4388cb12a8ab288acb432c6b0aceaca924ec4ee33f02aa0c310f50ea795e379473548c8ca6abf9469957d315d93d57c9142567465354c56aa9)))) (br 145 (br 154 (k 4 9 0x4faaccb4fd3d27e9f8caa29697afb) (br 104 (k 6 16 0x9fafaa2b3a86d3a7ebb24c974e91e44a2a4894a5a95a8ca3a49aac2b6928eace4faf448a349f95651bd53d) (k 7 23 0x13d1119ea875f4c5253d5598c99a96a3a509224ca7284a8e40a264695ac19620a54760c9144c8d659a609a8ea4aa8aecb515d5262cfc13ea7d8d7d50477274b14dc4d84a529e85d95aaca8a99cf55750d478885152d26c9f19d7665aae9cacea8a8646c24a1c75294f49ea8aa4ac2a890a4693ea3ac67ac467ebd))) (br 85 (k 7 20 0x39a527157e22a8aee6291a49cd4b134c9aa42284589f7353d52139a92c1abe899a69f01b56d5f94a7e56a668eac2a7ae33f3d56724cb1176ad2851b58c4e9354748ecfc75486e69f0a89063fa9f3552c9d5b6e62d4a164455b18b54991b54687472875f8896350d392349d27d1b4fcc54b626bd42457e129ea7e5aa6ad1) (k 7 23 0x84a5b1334488aec90b4c9f96a5e8f65682a7dac7730cda763d932bd5f59ccb2549a89e52b06b98ee9350d2734c5e9765a90656a7e221ea54a7e92a4e69adaa4c45311119fc75433162649c59ca31fcaf4393e69932a1cd52144e2a475a2494b19271d27cc534e1347)))) (br 87 (br 133 (br 129 (k 7 19 0x8d1f4ad5b57110681564859cc249926f29324a15f47d629024aaca548a92553f5eb2a10e79254932055a57d3628e7d56ca1596422b52126c774c8ad5a97d8cab2649435dca15455b56653451a23435f4fd435cd4b5ae52bea425fe8ea8a9f3d28e3bada9e96231a5228e6e4391e0beb8adac556c9b2a53d2c46b2f48f5269e325324656b35) (br 159 (k 7 18 0x9d96abd4f4c9484a92842ef0eb29929cb222595664a42a49dc832d6fa0acbea58c99b9434323c2d4d1be8be9da976316b4728e4ea628e82eefa52c7549595a2a796a4c91a549429091e9bc4ca79928eaf2d3) (br 144 (k 6 13 0x1a944c2f49544c6bbd95a4d95d52c975ccd3325133b9f419cd4ee3599256936d48beada26d103123cc9a293689a64a1) (br 104 (k 7 16 0x669a8de574e3915cd7f4c53d15d4d68697cdc9c99298ab25aa9f13524a11094766ecd956c1ac6475354c53d23ab2a6a98cdd492931353d7352cee5095b57cbb1dcbe544d7a30ee1bcab58f169da96359dc8751976013c988d3b1ad474993d1d88fb9ab64dd2f4c4a156d4f526277b) (k 7 21 0xad097e161298a529ba7a4e42b52f8898a3495238d153d097beacaa7a77310615692e349b25893a548e31d4a6ba4c5094d8bb1954f21d2924cad2355126d32bd1bc18d0649aacb15456b51c975cc8f1aca320c9334d194a8674c8de4d95335324b5))))) (br 157 (k 7 19 0x612352b5fd6727c515254556552cab27d0635e0c775645751543d0cd30a3d0c9f52d452a57a65a32a09620b74356ca324d1932e5669c753f1a6468fea5ac2cb24cab2ed3e26b2b52cab4a89f2c4ab1c4dd5e8bd3b89fa78909baa2a3a529629f97649a7c9ea3aa293a9faf682548a29babd4556723ccb234d34fe121969acf54156d4f52c9334cc95b64a0eea395a50a7d6b11) (br 136 (br 90 (k 5 20 0xb1374ab1ecd925c8321c51184771c547274a32b4a14fc21d47215623893abd44d43) (br 94 (k 7 15 0x871bcdd15c671ecad28c6e95a89a7cab1b233a7ea1a6c409dc970c2568f2899ea8ea8a9fa6a5494328d134fd364ed04255569face4f946898a19f53da387d56d3c0e54f2c5472a6ba3caa24688ea96468f32f51cdd526562367f09) (k 7 21 0x90a1c2550f4712a51cee37aecd31ecc90632ec933e8fa958a2a3ac6358de3d92ecb2ec93afa4a106519f52534e52575414962628c8d495411fd134650e84a7c24a89a1d4b27d764bac669b0649aa465976b5a2684a8243b073f1254853f51c9320c8744d0923a4190eaf92631aaea94652a4795764942ab))) (br 138 (k 4 6 0x5dd4656aca8669cbd49) (br 132 (br 151 (br 105 (k 3 4 0x54b147f4dcab) (br 149 (k 6 16 0x46a923168aa5c0c8760c6b27c5f57f2a4c96a5e9524693693464204c646896a5d0c12e86ada96ab9268cab31d) (br 129 (k 7 20 0x2b2ca6e90a5a962a5ce4a950c9b90ea895b4909f5696a65ab2388d6aeb06629562a66e3893e55b36a0acabea9f7b60d61a39364ba96a1d14e5b42bbafea5956468bda8eab2f54b2455f4dd6724cad62965a193e4dcb42e34f5249fae8b5aec8da8926a2ace06f719ba9725) (k 6 14 0x17f0d22725693f5d51e268e926bd54462936514932a4ab27d4789a3a3bb448ec6492dc5655dd61545452b559689624c8bfdad7a2f75d524852832d2d565a391b43)))) (k 4 6 0x1a2ab1dd3750d7a58a7f4732cd3)) (br 129 (br 151 (br 146 (k 7 15 0x25b7761d515757dbb926caa7aa2aff6f17f6891a4fa6a6067a7adac61d7daeb26c5a862e2bb09d5591ac927d2e17ed74f09b559969a8a8cf57d1569a93662d0d8365462d3f0f63292a8b2a54ac6545455f6e240a836709eaecc9a88d13d6865c68aa0cdd4b) (br 90 (k 3 3 0x1373d52d37) (br 154 (k 5 13 0xa19848d3157635992bb99647d3c932832b26c5d99241a8243932775243e99265a833718b3d) (br 148 (k 6 18 0x5044dce54752d5d6757950d4921d95275a2468cba09432d1f432eee41a96a3aa2a0d1428ed16056f58d3720ccb62936a1a833d) (k 7 18 0xa19f4ad5041f58a4c93e46a9ea0bd54915f5d97a6494f30a865c4c92b58b452842ecc94994237a9e55aee3593e13abb2f4c94f4a13d66e33a7a4e942569ea6493ebb8ee7f15a83a895f24cab4682ecb1379065691acba5d6724d4b4d843aec810aac92f4832b5495068618c4a962ab4dd4728ebd234832b58b2d))))) (k 7 17 0xcc498f6972d4a128cad26c549a24e91a498fe649421768f26d7724d2eab1dd370b1254922f9565096b575415b483284cb4ad45a8896b4483284cb4f56da18cb46a5c954e4c92c4a51e48d214256b689a56935b48332d8a5a95137956959064995246a54a34f47707a9f5492a55648b14c929e5da6e9e95262b2cb59ad1d67)) (k 4 8 0x5d98a9ba8e1de52d123450c853f))))))) (br 105 (k 7 22 0x2429fadaada8a9d97d4726cd91fc8344c755b4fab8c4428a4efb4651509da9291b2d4726d2755cfa3793f3aa5213565a5e9595a399424ad1df68c9324ba26b14941124793637a361fc8546ccd9a8ce4ba42c988a2a8caaca923b09) (br 101 (br 84 (k 5 11 0x236fb5e52140c4c89d84a76573449126c8e9a32712681a429a8de508fe8da5d25) (br 88 (k 7 17 0xa340f0e9f8ce8720d231bc9d4452324d3f20d1b4568e8993228f0344d0e7f55d090528d9b25d89fc250343a231910e2b8de40a364893284a5a9b03fab6a29931146d468ca5a27aa28cf2981a7e4462727) (k 7 19 0x8d9fca2a6a95ac6792747112d4ea3a9a942fb2645093225a3890e6111521264951fd3a3ec0c8e9330926c26d3d91a3a40a6a7da2a8ca2248cd1194994b5034a44ccd4d1a4662e067f55c8193ab8a428889666c652e9d8674253913c5b4bd574f44b3890290a4a8495f3fa324d93b03454318fa68a124091ea34fd3b43844a56b193a9fc444313d23ab633a56b0a9ec3a5f03a388751c9d55e26bb))) (br 147 (k 0 0 0x0) (br 93 (br 77 (k 6 20 0xbd91aba49c4497a470325513344992124fd5723d3191b1ebba5ea097a89d9e5288a3a39a269697a218ceb3a2a84a422da32b1a9625489ca46caf479294a9206467706658d115dc473191e9fa1d6b) (br 137 (k 4 9 0x1ed2359d2f5dd2f6891e6ea06909325eaa52d) (br 129 (br 71 (k 5 10 0x12b1ac4b8c9529cb2aaf90e254cd3749d4e6d61ad2b97abb57) (br 84 (k 4 7 0x95474252f194754f49d) (k 7 19 0x57d493745b1bcab2d52353c1e52a5296a4c8f6975dc7d4fc672569196a9f9dc4bd6c9fbd4897da8232a9e6ea92ae80356d234bd419694a226124a54192a7a51c2f1ac974bd251ec94d5c19cfb1e4da979229294a2ea24dd4f66a255471ec9792d3d204a521c915b4b53b9c462cd606fd3a46849ae8e92ade9faee48cab3bab6b59fcab94f5ad3f2d66a9eab66e8ee5b5572d49d4f64719))) (br 132 (k 6 13 0x51b193291cad492467f4fcb59462473b2ad3f5b47f28cee4bd0e5eaa6b2a7a627aacaa8ada96a8ab58aca5aa2a3b2b264ab5c56b4b90e48e7f19) (br 138 (k 6 13 0x4724d12a48fb351dd7f49593274225464ea3238ad64cafe92c8c8f07d374b59a93aa491e11efb4ecb554a4a908ff11) (k 7 20 0x256d3acf455449d4b496cbd4b4fd3d23c6e92e33a76bb9f62553ba2a425a9229f8fa7aa9637d75574f48948d454944f646adcfd491f61025f1dd3b498d60fa2dad695399229fcd4b538825cd6b58de7da8c6321c7328b234fcfe2c7352473f4bd4b4ecb58c93f1dc875485a9233892692a82aeab6a5ad757276a9073548e2874851f11)))))) (k 7 21 0x1ba7f2a49b1c413691c45f698a3a81b640aa74a127b3f28d49236229283d4648d1f477819ba8992ea3a124e95a8a86713620a7aada22d9494774c4dd25d479aad4455132a53a8e8fe9ab448903ed124c9a23e98e6a46cfe5692d454fb1fd364186320d6a1dd3a22626c916aa38fe929924e8b52f4a12546f48d49276221fe26cd))))))) (br 147 (br 149 (k 0 0 0x0) (br 91 (br 129 (br 133 (k 6 17 0x17325c948dac3a7e4fd7554902a4dcd6959d59514535bd4954d6161e66292548da8f30f3f324ad2f56a4fe6a7acdc9fa467aa6d2f) (br 163 (k 7 25 0x550ddb0e469a96282a225a92ab5a67731bc44d6cf5196a0a72baa7a5aa5b432ea4f8ee9f962568a34fd3927cad5aa42a698a15594a7288a8a39dfe6697c4c0eeaaa4a86bb8ee9792646ab650a74a32d4792f54d516269e962a8a5ab0a6afb) (br 153 (k 7 18 0xcd32d3b854657332d424aa6f29314894f492c153b25e6591eaf94d57d73898817da6e9148cb3113524b52762290a7a97a869b921919f6ad29a5eb7a4bd23525614f53b29a94aa64a95aa0a7697c8535465254592949519a8ce42cd1332cc5a2aaa90a4a32d23525614e91aa695a4d8fb2cea1a6d395852148c9732d4d97a6ac9) (br 108 (k 6 13 0x9153519aaa769ba7b255c539246bfa7d494bd674dc9148d39658a527ca959b0cad2229795a82a729a93eb5) (k 7 18 0x48d19555210712753f1dc95659664da864d52f929517d8ad8cb144f56f4dd35325052d57f91ac513444225664e8fe978b3294cd5349d25d1e499929b9125ea8b5f2beb5a8a9ba73134ed435bd3d25c9e9454f53ea1c652f7d857eaa9cc4d232e290aaaa2a7e96b2682162a68dea499246a5e49a2ca12f49f11950d372f52faaa0a4fa7a9d2733f5a86d4e53d285214442cc658729))))) (br 125 (k 6 19 0x29ec497527d711e57a50a8b2948cb12a5254b4913253913e5487a4893664851b251d23aa92a596538e244a7a4db3e529baafa3a2d73d22cb52954d32d8f9da7d2d9a8ea56c5519) (br 130 (br 94 (k 6 15 0x13d4c53a6c8f6a74dcb5d0d134e49eab55a3b8caa0a629ba9eb08ce3793a8993e8b12aa0aa250a6c29d1a45ae2a28c69b94243a86b5) (br 84 (k 6 22 0xe67530c8d50d1353c9f2b4910e71d27cad60d451ed235392a98966a88a3aee4a9163da9d2f2453153e4a9ba8689bd4b5504448ca5091e4f91a3da9e5a8ea89922d933b1124b3b) (k 7 18 0x24aad96a508b645a523d93da7a8261a9c53e7a92a5e4a8c6ada6d3114288c4d3b0d36c9427ac75874448d27d4f539134c6829d9415c63a508ce96a7698a74956b49cb1511929926195a42d734753757cc34ed2944516b3))) (br 133 (br 94 (k 6 12 0x26f53545354bc88ab49d25e9eb5a5e4fc5b4d94f9a8778ea2c59a927aaa656c8d374a5354e433a7a3a23b2356ca7c4c334e4b39fa9c555479f9525090e9792e4993ab5) (br 90 (k 4 8 0x13f45491569ba9ed2444cd53b) (br 89 (k 7 18 0x284d95153b1dcc344498a7b354dc5494252e664e94e69a534954c2cef552ed661929a4a226ca773f64a26478ee2e9b2629629e9524695a9ca429b9493d49755e9a50864a7ef544521524b1534a5364a1276534f) (br 157 (k 0 0 0x0) (br 84 (k 7 17 0x1174f21cc38a93398ab489a5e6e90eb9a7b47554ad9992a4794a45a8a15aa121e7a989266cade97987211426c94f88a62a394f3753189a6f3f13f53a4699a22499122e92b35061aa6ad95a88cfd3553b2b1d) (k 7 18 0xb1136b594e47a469fa726eca54724c871bb334745354e4da72aa9229495a4386951d536369eaaa674d0c9a7aa6a294b952557d21d29a4926516222aa94a728aa92b0947a6d3c50a9b335ac93899b321)))))) (br 136 (br 94 (k 6 18 0x18d50c5b5051d554873791a2da868ea749328ccd514b54d52d0de538ce8e96a9a93ed922c13a43a9c9b4fc9f508f2d89b2498554d56b290a7a4a3a5aa6b33) (br 154 (k 6 19 0x66ca455135672054e54a2a58a825aafa27dbb492352d47429d519988760ca72d5b264c947a992ba99a97afa589ba22b6d3354554575a3aaa969b34f) (br 144 (k 6 17 0x56d3eb89669d2bedd4fd4f2b4cd2bf1d0df4514727d3a56a3a46b653b22c3fa8a4f94eafa3a9dae3150c92b4cda4ab689a82b8a3aafccc53d3ab8a2aba99aa291b29) (k 7 23 0x2a2438fe49b1a5092a408f23aa26ad24547294f52a3552c57511e998f2aa94a9da829d4957d28ea0aa261a4a8aa66a18b6ae66ea5a4bd1d4350533162c922cada782548f53ca48118c9321d254ecc35048b4cc4ab24698a243abea09eaaa93eada4acca0a9e4954b1dd7154d231bd5f29cad2d49b5051353d836c92a648cd3753b2d51d30c53c94aacb68e4b6533f)))) (k 6 21 0x53a82b4ae2aaada58a9ab5a5f474f90e4994246a9a69946968ea97ad64584ea7d7a9c91ebf922334a4926a098a5e94252d5427d3b752364264ca525)))))) (br 133 (k 7 18 0x1ba4ea8a8a9624995a3aaa5294e425c84cd2e2abaa2299a6a4952345228da221551b4452107ebf8b6773f84d54d68a4282a234f37ab634493544d32b511479054847319cbd5454298a538163c8f4e5494467ec32d44494d4469e5e8be3fa0a9aa7e2f4cd2c46f34c8955d3514d52902498955e96250a7e8299e7205a37b452134c8f4d428f3d63ed66191e88cfe3ab3) (br 130 (k 7 20 0x224f544ccb59c9b5cd614c5374b55122c6726e8a936bea6288ae689d7c33d3c216523e92aadaa23796a399b26194f284b14954b54531454b544d66aba7c75244ad02c63647acd3eb593645a869195a3d8a13142e24fa9ab9aaaa19ea4aa0a62a898aa92b427d1d1edb2bd445873f) (br 125 (k 7 22 0x2ccc323c8b2455b9ea5aa2a9a5aabeb994a458f6a1cfc9b01fc6c8b26d7b2359ca90bfc8d134b53eaac64ad49515474a39262f4adb0ccb22d672d53eabb0613ec1bd51d1ec8bafae6919362d49123d2d1ec6196a65a5a4ca7d2959c7722d2326e2b35) (br 136 (k 7 18 0x13f34cb350c0e244acd1d4cd19af9a6931fc8f53c89ca4f522477284cb25421d4228b34dd2348c8fe4a8dea4a9e4699a9d599520cda3943134d4b33657a2848d454dd4956a9f054dea5167e8a9bb474b5434751965c8cad11d9fa9256a428a92132cb327d194cd0e9a853d3f494b48d50e5253d3f3652927d7ac3) (k 6 17 0x59a4c8b1ed4f59a9268926529164d8f69f2457f2c48f4fc4851b24e8e8ca62bfa666ca7a33a5a58c8cad47535))))))) (br 151 (br 91 (br 125 (br 140 (k 5 13 0xbb27c954456132d2d9993f1d234b53354d4c53d) (br 129 (br 148 (k 6 14 0xaea74c31e55122c9750c4ee5d8554ebaa1aa2c5d55595144aab2ae9432d2f4c3a5a4dcf42bebb27d3965eba99a86a2a8f13) (br 137 (k 5 18 0x1254e537525853d4c92b51664aca4eb36c3aeeaca92a08adafa9aab91e9cccd5528aa6d1c9f) (k 7 14 0x5356554c9d4d45d93e7a99aa3993490caaa3492b65b3d03bd454113a9697a4d95ab0d0c8f13b495d9622a4b122c9d59ca151c4e93e5e9429a962cb4ecad9ec445fd4320666629675c537a8a82a2ad2a4a86752a34d16f3ba6a66a9a9e952ab21d7612a84afea694abb52d3e57533534c55153b27cf564aab25))) (br 154 (k 6 16 0x59462a9b2522c9f4e4b12664fc74549222f91e48a8abba868e9478495b96b0695016bd23cc328e6191e9f4f57622c45c74d33752d51cc927d6311) (k 7 19 0x1252c5553d45da6648a8f3d0cb13285312923baa64f9474cc9b2b49f4cd3aa589e56a9e379564b896a0536575555155b4a8954faee22014a13d48b2349d1433d4b5330b55d91a4f942a39eb139495b44d3322c9f26c3aca53d8ea620ee6595225d5a545364faee121364593b1325d3d19d8abd)))) (br 137 (br 138 (k 0 0 0x0) (br 129 (br 163 (k 5 14 0x2c2bc99b45284c53d5492758728b374a47aa52a6afb435549f) (k 7 17 0x10d2d23d4d19559614f5515494e5552b537105574ada0a924893f9c9436a53f65cf592b649f55e9245ab296aaabfa9aa2ac6559493d48daf92d58e865172e9c8af504a12d66f290deabb0e568b5a5b55595595355d1fe86b08c913623a5252672acac29699245aaf2e505a35759b4fd715fcb5565570a264b0aaed1482d345dca482d56bf33)) (br 94 (k 7 20 0x109334b52929ca62a093a9fa6626e12969d42671137a9a98a1285a05552d536498f23f9562ac7f21d2d24d3326c654a952bb0b0d152d4fc771cc9b45a8e31b0b57cc526e12364812a46b99942ad088cfd3999c7422e523ba129195a9f) (k 7 26 0xaf51c712d54d57c8f37aec6322cd3034e138d569565dad2aaa8ea09b2ad89d22cad55666988ad1135d92aaaa49ea8cab2a091a56abeb0d6d794c4dd535090775dcb152465584f532cdd48d1d534a12b4d3cbd1c44a32a0a92b2ac26e95aafaaaa69973309d2c4d92bc8b194f5234a1aea4658519a69ba569a70b9faa52d31529)))) (br 129 (br 161 (k 7 19 0x14b88abe036429686355a7b3354c1570b52d35234d9224b12bc9d88ad488d04489765ea5a4ec24244c6a9a129eac644505254656cc5b5bd21335772525284a1650cdd470a9abb6f5044b58d5f505254d9523095e4e89612d2e4aac2bb1fd33267478883318d6b58cf54d545495613664229b51314f558612cb) (br 101 (br 155 (k 5 13 0x30264a8b054e55351d2d52d2955430d8aa29526c9765097aa0c84b117709) (k 7 16 0x91176914b666a68ee62a72a3aaa7a9b2948c0dfd4530e43492242c4d95a9864fa8257e664cd415d861ce56313ab513f3559c5751cbb4cd419198b30e533d1514a5a55ed3a9a8c95c5054a48d628fe4b896b25579982b6c9514cca925c5b65d574f5295daaa30a9ea9ab1a457b4152314d525419189b2d5534b95d9eaecf52467ab26cf25)) (k 7 18 0x2bccd18cb12554922c9d54d4b2d563504bd15158cbb6192aa393a29a528c6ad2349d84a825ec8d354b4b8a6a848aea9a4b92b0555d234ed535d93b64891aac949485d8fe49b2ec5364972a4a157d869a894dec8b1bd35a0a4b21))) (br 133 (k 7 17 0x16334c205b23b92a5095e9d94db89ba88a532111a9ea926e9492369a57987350bb88a629189196a43aed5522d294e57a1499fcccaf1ab53e9257b0e38a2e4235e5ad0eb649a6e8e5da9e4891e459a69aafe8c992a5a728aaaaaea5337) (k 7 14 0x4eaf48d3d49102793a4daed7a9fa735114f5e91a56ccd1d51c2be074aa4891a8e986cb549332367a2cb2c9f34ab1d3d41196a1a8f493d57a5253390c44a6a4b1513dbfa8e3796a49aeca153cad27d7a48a72459924767f05))))) (br 133 (br 137 (k 6 17 0x64d3f5548322c8d265065da8e574eea688d569474de9e61d360ef3745aaa4c884d5d4d51d552648b9faf4b5284c94549c9474e69a8ca6294b0e5f54f55d473262ad1) (br 155 (k 7 23 0x2d420e6aaaae2aca6aa393243a725da535d14a9aa8eaaa934d122aaa8e5da7294cf493689423591a51d35264d1364934a57ac32540c9aec54f568aaa94a925ed0c9ab4cae845d55a2469ea5e95f9ea8703) (k 7 18 0x9f8fe8364c931a2a5aaeb192a5493612f493d5878189569d3c8751ca7932458ba2396a64afea4956103c3aaa9eaecc922cad0cd2ead91ac370c9d2050352c4f5a21588f872ed0522b095e456ad412509634baaa9862384a8f48d2a471294acb170e509622c56a8717c56d7a94a328aa423e98654a5c093355acbd5e4a153642b2aa21de2a82a125ad1d0743))) (br 129 (br 137 (k 5 12 0x59d09494c9b14b55048d50e6ea2937291dc34672cd8a29490a9fa6e554c55f54d4a686a2d1c9f) (br 148 (k 6 12 0x223772c45751d0562a82ac89b4b9265890ea3aa32b0c6a9a77bb92112c8758cab4b94132e8e58d0c25ac545a765094392aa29e962a6ab337) (br 144 (k 6 15 0x2ba4692e5492a42a5a4e8de499065ecdc9bacea5a92b593acb2ac24e6e19a9acda9e4b8519a95630c83534bd29a934dcab6294347) (k 7 17 0xcb5acd12a4c324c8f2ac815f5054b49b52c8d0cb20cde47986b7a6e4dc9b2461268926137a7dc5355bd775f53b32d0552e56c50de43986a89266866e4f9425acf4469964f9022c9525e93526c8f2a4cb1fc95b256212a772a4ad57c8f061caccba891e56a5c7f13541abea798649ddc9b5d821d96cd8fe56906bb196b11769ea0a9352cab30e8f11)))) (br 137 (br 163 (k 6 13 0x14f95a7f8759e7e27b36c3a5692ad6831a29faaccb4dc9593e41ad65595ad31dc1dd53235155356934e1343) (k 7 17 0x84a32ab2cab7a524f9a284a2b5f34c65b392a96992569164264aaba3247869d5c8f495193465208ebd4e4b534ccb6c85da564791b098aa1c9486f20d4f2ad8aa6977094a5a28891a257154a53e6c9a66717a568a95d9066493e688fe2ad43565058a9dc2460a8ca3a0f65634d2d294a1526525a9924b576595a2848375c52b2650534e2b37)) (br 149 (br 132 (br 163 (k 6 17 0x6897a30a22a98eea793e4c96a5d8866b2345898355dbd2a57f59c776296a5da0c3591a17b1b2b51562932c3162388ae2596a4698aa098743092a54ad3d48d629324093ed3) (br 138 (k 6 17 0x13b0535d9624598a10ebb5bd9646937530634391a459025a9a2a5d0c25b4c07eac92ec52e88e659325a93ec355c92aa369514851f4711a51d185a28891aa990220c812c5051e4712ed3e3151693) (k 7 18 0x12ebbc45192f43e872549322697aa1cd49b986254a95048b54d26bca329d94f54ccb60d3f52c60dbd53d3a659baaed453b92b14444831f54f2a57a5a9964ca6f354fea25d91e8cac49ba7ea5aef1d41545))) (br 130 (k 7 17 0x5d49549585412f55f4fd3946c8d445431772d4c38da86afb0e5da3a34e4a9ba82a2cf458a6d83284c320c6b2ed3e3ba86628433149349516445575ea6f2909d38906ab98a27cc36596f2a4b55166f1507ab15574c51d515068aa9ea981d1254f495a6a196b47) (k 7 20 0x17a4396ab39164949713eadad48b26b4f2b643d8d7759c8f32cc6254bd17a9fac42b50ebb2529b52cd9a18bb0bd4e9628ca2a46952872d48b27d0626c4a48d57c573e92e569363c952bd59d1522c488c25697a3491e45ad4c9498cebb2354f1a53d214b5245152b48f22d192a4cb0c647a765d9263597ad9285861251452918d3b65a7ca91ac56b0da711))) (k 7 17 0x58c8496a9320ecea79a69099d7f16a4590697293051dcc321d4714153d192d4c388915476122760acb024c8b1acad5eabe9d996c54749a932afa62a79a71584830d06bd2d515474c92855f2b4cb82a4337)))))) (br 129 (br 133 (br 145 (k 6 14 0x16f224952753d4d5292846f55cc5acaad226fea99579ca8a64a524aa6b3f082cf6fea89195fd3f274a8cf57620ab0aaf7f9c8c34e6529aa3cbd) (k 7 23 0x275094ec7f30ca32bca53145d654cd25c8d1b4954cc8b284545eaa2a8643b3eb799a52ab6ab94553612c7a7ea9945334af5a92a99ab4b3058a3d6967cc52855b6569a59a8ac7a665a92aa9ce45291a28d124e96a30d42498af4a85267a4a9eab9aae915348d116a68da4aa6739266bb478c34e4a1535194f497275665eca547)) (br 145 (br 159 (k 6 16 0x13d465652a4955dd533645f0ed094951e4ea9299a7a4ea3d6d8294a4492a2749594aed3524a7aa8aa099a6195ac957c92a82b0a13632f28499694a4a4a942a0ce4bd) (k 7 17 0x32d4722d2a7d91694b1a4e92299a1250905424fb569454f521a397a53545a3c2519364cd29b254f529274bd486fe7f4a97a5a89724576549426493aa3aaea2a6ab7844c25294f4ad7da435f58caba1292a4ab0a753d2c541204a92a292c15210dac34ed095d91a28a5f245572c4a4aa24692309294f51eb195052156963267495ed5729309564951b49ed4484a35414a493486728f)) (br 130 (k 7 16 0x2669f9463ba52aaa7489194a9284a3235552cc4252d55cb34fc9199ab4f5af95e065bfa9a9ca933358d872be8eb0c4c4ea7eb980e9969d9494296a9a32db213a51adea69dc971bd8a2eeb6998a95995d5054d4b5092ce7725) (k 7 19 0x534294954958a9e95264966a3a826c97b212c49daeec6abe84c667a9caa66c9263a976c7a8e509ea23cb328ca1294cd618f5a0a662eab1a7250aaf551f696b0e45bd4b55cc7716a49abcaa9ea5791a8f89a7e9295f4ccc3294958cca4ad)))) (br 144 (k 6 21 0x2f5492ec97a7aaa9ca86baa3a2bd5f554bb25ed6236832923ab2aaaa1abeb3a96bda5aa2d1d3f574c34956f56d3d4ed35) (br 125 (k 6 12 0x4f531374875057155464a724ee3a56a12b34944f4d24991ec92945c69e49abea94b62a7aa4b352bea7a5a1774f89a6a56a7abd) (br 137 (k 7 16 0x29a99a8eb8a834f555311b35f282af3d50529e9eb49463ba62a0a8ea9a52bfabeb34747aa120deafa5a849fcb5aeaa613a45ca4ad424abc8d2da7807c2c6f2752d4a51d2d55ebd123555395c4955760abc93111698acb7f213555c55d07b539b29895f1d11922e3ab2a62a4992b320a98aaab8a3abd8588ea5aaca8a98aaea7a92aac142b63aa4a9aa2a9e84a330b32e673f) (br 133 (br 94 (k 6 15 0x8b2849d20a999174f55d675bc9c94925612a29433f27f351dd2321d4354d3f5387545a664b8f32924cb30ca4ba663ca469aa7a2f69ca9cd9274a12a4a6aaeb793a50c8d339fc74af) (br 89 (k 7 17 0xad15a212ad99a7b4914b351bca4aa637b242e6cbceede53a7aa988929d311a4612c48bcba1c3f41410cc3225429c91e45cf5092567f1d0d92867eb992aaaa76649269aa932915a4f4619423b94e54a131d0a16cb1e9ece4959faca9d92627f095ae6b19) (k 7 18 0x2e64792644a7658c756b29c5153d5114e5da869fca523a19a651abaa2942aca7ac6a9ab8aa69992a4cd575454591aaa08aa9a489dcf5a795e47aed550a6479629ead653c7453c8e6a0f52d4d95691e52d35333753d4d53151405aacb0d53425793b91ea6c742ae48d3482cf489284d962565bf8a741557625098e92a9ac8e7ea9))) (k 7 22 0x1227724ccb58d4f5862a62ab2a0a66b4aa29fa728eaa654c4e92e49a8f335456f4fc95315454757a0ef512366b091453f8ca4a93aa896a45a66a79469c98bacadaafcf4c54ccb1544b54950953cc958d29585399f996ce85095a49a9c8b58d1d5bcb511d2d4514e48b58441234a12b54eb1cfd4f32d7b05)))))))))

set_option maxHeartbeats 0 in
private theorem part2 : ClosedState 117 238 (0x300400000000000000000000000000, 0x8888243a080000000000000000000000000) :=
  (br 107 p2_0 (br 99 p2_1 p2_2))

set_option maxHeartbeats 0 in
private theorem part3 : ClosedState 117 238 (0x80000302000000000000000000000000000, 0x8082438880000000000000000000000000) :=
  (br 83 (br 142 (br 143 (k 7 16 0x162868daf5375094552526e8aa82a5aa46aa6c41c653528cc7296724589cc2e6e54a629a90b9f93f2835759d5b1fd6b89a5a4249b2b5351d4a999af4d92ae84a5254a8e9f936d327e4e94251a5a9a9566ca66d1) (br 159 (k 7 19 0x113375a5834c57b20d252bc575599ba5a5ea6698b0c54a8ec74e49b49cd3059dfd5b2266e619365ccf53466e48956b8d94c322666aba7257927a3a4afd2324c491214a1464c34195e378d995a7a97a56d5ec322cb29a248ccc68916c5b4e6ea3aae93c2cbfc24162858ded33d49b5b94755c8f1fd7b4658e3d8ab235a22345ba74852c4c74e4af22c7b3657b13) (br 87 (br 137 (k 5 13 0x1ec6734569589b2aaa5244a4ab495298d5cc70d1594b34a8a64a4fe3da1b4756c8f) (k 7 23 0x119365414c5252f48a9faaca5285ad6359666aa82a3846d8651c2c85ca4d92488db0d6352c6b23c6f1ed293f4b131d4251e4a45cdc2f4d151c9760e1ab995296a127ea622962a8c93767186285863f9365497a6a8df4b505215356b55c8b85ade63a5a1655e94263cdd57465fa9294d31d57505253756126c6f86a135b)) (br 71 (k 6 19 0x12d2e3c8f6359263656f45529a5aae3664a9893996a3658d194a50b25d5b1436f4d66ec322c9d2a49692254a123c93a45add1321a8a9334b5194a4fd4d66e23626c7) (k 7 23 0x594d1435194e45497a93a3286accb146c435395eab68ccccc7267090c799ab658c4d8334c4b4d529535411ecb720deabd9469c9b260e1a8ca4a5064e69858c3529464d31ed6ba598e49d756ac1565beac8599a8ec1a337f31cc3426b651d313655b899fd2d))))) (br 86 (br 143 (k 7 30 0x8b50533274a3cfcdd42c750a95960649a42aea9eab946a0a6691abe55bd57a4798eaca265ccc4b102aea29fb1cbd9992651a46a09bb110a8c452153d234c58f19524d34e4d12a25d57f9bad60ce52946bd31cd32e5192d672ad83e98e4e9a3515254b22663b0ab0a9668b4d1999c34162a0a358e519131e4229369bc0d3f5e9a28c9a66acb486a5aa8a8e5aa6e529aa68a6315) (br 87 (k 7 20 0x98a5abd31c8930c9ba5b0d484799b8d64b8ee2d86b638fa489a2505214e4bd2951b16d864e912fd08990aa26a92aaba0a8daa4d32066aab6a6aba0d5551647998a3651aaea591390a1a5349f91e8d8795190b3708a54a362c8f3313f52155d86147374c5215cc2cb517a6a9a6d94446182a4d116461a8a9240b0cb51aaa32a2d358e6e4d9fa86a4296a2315) (br 71 (k 6 12 0x85295314e6227a94a48b550328cfd42c8aa6e81a164280a9fb15236abc2d4641b0c9707d4b7a8ea96a22a4a726a92d506068690b3712f132468b446660552d4462ac7126d1) (br 159 (k 7 18 0x11134d191896a4691298a062398e6182d4855d4654d4b5632d66e698b10d65eaee6898e5cd94891aab589ccd3917a6a98e5b8be13b054854d4e5272dcb189a5a619a7471ab4f1869c94a48a9a7a93a6e9a26a87540d4951c91274439224ebd49b57cbfccd13988adaf45f57d7153e421eac344cd18c96a2c5a70b25aa6a06d9) (br 47 (br 167 (k 6 17 0x7b48d1b2e4a32dcc3354b16392e8d9a25bae29092714d46ad83d618c725d5b899565352328d6344d5b5ac972ae074734c2f61a88a329c9a2819a698b642261f146258d645a5d7a68a325b9870b) (br 137 (k 5 14 0x222a4a6290a466ca5aa3ab6558994baf46aad4d30a9999b23d96a4d962b7) (k 7 18 0x2730d3d4d541486aab4744493d050b2229c9aa45a368aa5aa3adaacccc9997aa6a8e6896a5ca826ca3655cc51930c5451b82ac69099cc34b51b22c535aca324d1a68858ad69992ec5af51b2d4d17e92d5b8fd504b7534d5698d13d445504d56c8d98c86730ca95d4d328d7b5ac9785cdc344ceb78bd5651146531414d531b2d99816a8296916bd354d15198e28cfd4654b215495050d4dd2d2dd875b))) (k 5 12 0x48cc71f46d355192dca534cc31a655a62969865184bad86b81d1c6aa228d962519a681b649b)))))) (br 156 (br 143 (k 7 19 0x4fcbd525592454714f55d51564b14cd614fd7a8cc0cd12e4d309b345a521d3f27e38ab258cd5370cf092e47757d7b2d13581a52dd07e99a6e6c9475122caf1fcd93445353c4dab268a12a30855aa5a3c91657a17134d49accd375ea3269899a2629a829aab2b126c79374a111abd638a7cd4b551cd92c5375cc34869ba69a6252aee6c9a250a52409ab25) (br 167 (br 148 (k 4 7 0x12aa6cdcdd4d5254b4d9) (br 108 (k 5 14 0x69987352f4d29f9a66191e5c88305535034c42e4c33453146a323492a6aa06915e4a5) (br 163 (k 6 17 0x485134953734c859fab6a4a6e96284a6b73215355754d415792ac955e98e6a9ba6994d4d5312e525355862270d34d63490b35e9a66e9aaaca825c962639872d0dd98a6e52a0aa0a266895703) (k 7 18 0x25cd2579368da555d1547ea1289aaaa0af43aad4a535571a4ada50abaa68b2a0a128c95e2954146495689575c857b4e0a28d6a1228d1b5aa8182d6a25cc153514cd52dcb120485534486269f9869ba36409aa84a06989d57b0b)))) (br 137 (k 7 16 0x26f513657534d19344d518e999b35457b49cd9466d6364f66a9fd8e90a1298a3268a0655d315e972544bd828d19284488269c156d345196ccfd2d4a4415b285a321a25e9730b4b50d59d635bcd99b88d16489494fd364d1434b12f68e94abc6aa0a859fa8f) (br 179 (k 7 17 0x99af5314b5492daaca0a4896e5a97244a669896747266489628297298b64a4977a4bf4d54154156482cc42fc366681a5a1a3495652d225731726eac261ada449a33140e8e92830d7a5596e509625cc35034c5b27f1b207537435314b52535505162d96192a36495688535ca3c5c87eaf4b1224c3354d14243b912689730d4c498a0b03a3aae2d5252e433c14d55ad316c936af) (k 7 17 0x50af4852d49557d3f4848f2a32d266dd14a5a95eafa7efd2c42be0a449a25aa7e969ba6ccc48595e5196e96a7e6cc646aa8e4b9a28cc945aa42989aa6ca5a82af55d355495b4dd40cd94b5fa6e94a929726c95151cc73f60a999aa85dcca62e6929ba94adeb19fa81abcee354b1374d3069254812358e4896682bf5128684a91efd495712950d355a221ab1344d942d3f4b531374d54963337))))) (br 72 (br 143 (k 6 18 0x9abd49534d333752356549455091eb0d1526aa129f9423ca5269a2686d1c4852d7aa92989bab92750b25251daa85a325cad4a521ad1) (br 163 (br 159 (k 5 16 0xb54166a6aaba90a527ea5a5896e5c98e0f54952d875b4ccd316e8496244a4e98aba7ec4d23) (br 87 (k 7 20 0xb334d033f452cb5354a3c9ac652c975a61aaea5a51b539358eb65948d4b56f52ca35ec89b99a642561a7a073522b211358698e6aa0a908a381942859527e9a73744c6896a6c9aa3e9866e913311fb29) (k 7 17 0x10a5aa526a92ad12c47aae4b7224c709aa5ac33ba525a8d6898a346d0b59a524ab44532dd032e4be374b646d5663d3cd30aba796e6aa462d90626a7eaba82a534f59533a4a349d1148116c69254d5224f52a529344d9988d130d5d60dc352cc720c2cebf2d2ac96c8d33868d34254949d314a6267f))) (br 170 (k 7 20 0x1ba6a9ea5acc50d3f498c85192974b4648b4850949cb73d4d5374b514b03a7ab6595039fa93351fa6e90a58a5a9aa32354fd375121434d4652d12f3518705868d1274b7355311dcb95accc5366e45afaaca4230e5a93a0a9896f154448894f96aca268774ea061d455135194d56b29) (br 184 (k 7 26 0x5246895b52d5f5758358d1b5cd035953f464f53451a524f55292b35354a6a0a9f96a7a9aa55c8b7e92a5ba3244a065491684aba829ba5c9ea5a9ab4f46c7acfe6a15740e9f3593c2d2131c1865ca0b5b8696a9fae6afaba11f0d57cd589ab29191290a6e4d4fd284d94357f8cccc595679a8b531d33a4a3631d3393a461a3495348b234c72de6e7aa43150fa4eacaaca2aae8b57ea2729) (k 7 20 0xfd534b931d0b52c4e8a4b44894655f40d37619ea5496e899722a58e8f9aa324dae68194290a169496a6aad6ababe89a628d850d24d59babca48279625ca9296a0cc72bc5f23cb752c7eaaeb6698f5584d1464b5564fd2253189a465fcd94a4c730cd59bcfc86a9a8894a3f4d33465284a62819191866896b3546c61cc4b9436174f))))) (br 65 (br 143 (k 6 15 0x3d5154347d28d672c5131dd0b4847d376e6b085447519d0d4ee6c932c5eabd2628aa4a6aa1694a6ab522481a46c1814c9e86b06f5226f609633e4d7f5acfec718ed3) (br 71 (k 6 16 0x18eb11e4dd4fc8b2a4b32e4a3274b14550b4ba7e3c91a5c9ba4593a519527e8c79aa948f654ac4dd63d8c4ca329a942859fa51952468ea91956d1) (br 55 (k 5 17 0x4d5374652d3d4d54647f52c85276de929ba96a37292e4a91a30b454d3) (br 159 (k 7 25 0x88af4d130cd317ad944c2bb7f30cb9ada9aab9a70b1ed6b24e01aaf661a12ae8fca5376b658a337f44c531ecd346d5785ae7551272050b3f4bd1d42648d11cdd14d6b414d934552818752e56a4493eb6698d91e4859fa3f2a52734cb189d1cc70b11d55122469364b32e662889fa3f65290a4b7f234c714c5e9aa63dacab466b669a3691a267f) (k 6 22 0x1355e94a8db3e2598686b1ea098e89c9c5052949c96589469a966436d661a125457a6c9ba8a973313f4b14a4c1c9c8934d2530d0d31d23bfa37472b6b3a8eb5d2d2d))))) (br 163 (br 58 (br 143 (k 6 15 0x1347934525294b54fd291ea86c4c46a4c96aeb0317aa942c3d4a581a1a8aa5a9fcd453c774a57a92a8cd3) (br 159 (k 4 11 0x40dfaa896a44a4a9396e98963135fcd3) (br 63 (k 7 20 0x12d4d4c325c3b0ccb928cab34d6b40d7f0819865cadca325e126ea6ab5aff3106669b4525134792c4fd4a5254851b2e4a65283f4a694af5214954614d735ed834c535619a285956424a54a4c32c50b345a62e6298fabd52484ac458ae4a508229b0ca3345052ae074f0d12a433374a52f44752c97619575b09494d315e9725596233a125b9a713) (k 7 24 0x62d331ea549fab596ea697a255a3372e4b52ac0976196294e4cce1f96eb5d6c84a6294c4d2d28c1dd354b47d699125ec9d9b58d25374a9425051c4d542d7b34c3f4b956ad96a8998eb5a061725ea0677518c31ecb9414d52f43f2dca92542d8ee532d55b5ac84ab629a8d0b0f65ba13132fe5aa46ad90a4b946b5a0b032acbf4f)))) (br 143 (k 6 14 0x5b4c796a35a25aa6e5ca8c63cfd214a4afc4d250a67a8b934627510bd274b95752d48ea26ea430307aadb7360e06869aa6896b3517a6a94689a1aa5a430b18ed3) (br 159 (k 6 14 0x2dd5f494d92d4af12d274af31cb5b9a1655abf5b48dea688fac4972a6aba9290a578b655d8e7e96313) (br 87 (k 7 21 0x14911b9a96a51a830dc9b06b9ac646d059297367485294c50b0972cc7d28d619ab1e94a420adfa2e7318588aa128594b934a54b62cc7afd6c08d1c4bd254d18dd8d4d69d4b86ab6519fa82a1628d8fb9cdc4ba962db7317d679bac7030d592962aea6e90a53131127ea1298a162e4b14a626d3) (k 7 18 0x4cd3123499c2cc728d234346b14d630d6954d4b77a8fdc5972688a65196685a9a4cec33752c1eb155354b49d214b529c99fb5b44c6c90a8594692899a5a9ad2448d8baf9ea449b33124699c3525b3a968198e11ca4a1a60e5b5f31d5d2ad0952d03ad8d9485314a4fd434d1536267f))))) (br 167 (k 6 14 0x1466994b352ad134fd195fcd544509103a8bd55927f19375099aa427a9868d9ba9faf4b72e4b59890334d4d9ba270b49444d7a9896a9298e529ba61a36689a729) (br 159 (k 6 20 0x346b6c49aa529628298eb8a129acccc32257b5345ea9a90a4e52af65a9629b9fa44c4d1934d25172639a69aa329bcb511) (br 71 (k 5 16 0x4d5294b5ea6eac5054c4ab08ab1d212adeab9254a53551910a2c8dad12dc9d) (k 7 18 0x96cccc310d3f54d7aaea8d96a6992ac582d2d5a296cdd514b5659996e51a5298a0a5a9aa85aea88a135b1314452d5e9124c89669c4c265ea4496a3b87aaf4672dcb9224c78995b49857819468ca2a859a2699bc1dc9aaf5192dd0330d2d99af630d9b1954c57a6aa32688676195650a5a5ba0733ad8198a63baf4d331e264a6967f)))))))))) (br 99 (br 138 (br 143 (k 7 19 0x75548faafa46559a657b549334ab14b4b6c749b2e46d5a36157f5b6a290a4aa492b6e8b6d45575249b2bd5b114dc126578fec9468f697aca0a91d52db9d45835884b4af24467468c24d8fa3aa4c8b2ad378e92d4dd3b2a666f52969aa4699cad3718d472bc8b589566e99b22caf2c55d5aa926985f34caf21d5a4da4b0d) (br 155 (k 6 22 0x1335cc2559242adeb152525414af374a959475499aa56a9615b4bd6f46ab458a5cb7a64af11a936192d9985b91a3cd30c31626b25e9aade368c6931c4a948d1e37a8e83) (k 7 21 0x2bea5a5a5496f3311a86a4a2b9225aa4c832bd2f16a999a641a4654b2eaa8f6a582c6fe8352cfe55ebe3f5365691a64aaeb4aaacaa92a5a6a91a5a525335555b536be6a8afbd5613255b53497215557eac49b15ba88f6bba3ab7abe91a667eaa44ed1114d49359524da6691ab51e1fab153471374b92a48f08f2b4a9a893b84b0cbbb4c9b97846a3a7ea4a44952649866a95a8f17d971bcd326d5f2b))) (br 143 (br 88 (br 142 (k 5 11 0x505375663255d4169a8f0d1d569354a92769fad2a091e99c2535) (k 7 18 0x12b27e6496a578febaa57112db290a7c0d5a94c64911756165631a82b6a8e48995ac90a6095e4595a48a35412e672a483a8db95615654452b505a62769b8c7512baa7ce5234ce330d1194aea248a82d52a45a8955b6066aa563aa72695333d537868af4ad2355c752ac5f22d334e57a9fcd42847553c5f14d23a391e459a6234bd14e7201bc0e72a3a355a8c88f264b94d5412f4c9959ab2d)) (br 73 (k 7 17 0x4d5295044c94254a0c7f0ab9a8f696a4a318fe549425334c8696a97d46226ea8e2bc99214d32a4dda0a62a485aa670d3752f9a88d5065a94cad369ba0684a624a8ca6e8ea21a9b2d4835e90250a528cce49a9ea96a1a94a44445414a66a0475ca6cb4aadea3689b57d113d56d44d6ac910d6097a5593648a267a909549931d) (br 68 (k 7 17 0x11b2557c75464910f25aa32d523ca92848cb744852b9aaa292c4488c24b6aba94a55652456a4091e3a9566a9423547d54bd4ba9134cd6d4ed2b88992a09ba488f590ac298a72ad08d4d5194ad112456a5087ad04912653956c344661a848535495e64a6b1d) (k 6 17 0x95a3a8891a91af4911113d942468fa4ca4a64a8eb93548d4a9164ca4a4d91e35672509825e82b64a1a8ea56af1474bd134cdea4adba929698eaa40751d4b50d48ca95e9aa4c8836e91d37542ab)))) (br 88 (br 71 (br 148 (k 5 11 0xb78fe99c4e9af54d48547424d2a3251d2853953c50a4642a8260cacc2fd29a4ac452d) (br 153 (k 6 14 0xca8c91a3e8ea6f5cc975445bab4a9324a6aa2a08eaa4aaa2dd2d46551525395561a6a92d81cdd3508d2a5195656f425ea42aaa0aaf5534c95266a4d5aa6063a504c9534d54de5b2b) (k 7 21 0x509d56d464186325b8ea4651a1ae6a8caeaaaae2692bc7f25d815b49aac6899552d7ea541fb351d549959f4c91269a92e458622e2babf47f26b0d4b45c92ac1ade2aa5a5792e8d2268928656a7888a3425524311a48964aaa22d4d1fd8f26a88c35494b4ea10633a9e64984753ebd47e9759ba9ac1a7e9dbd5554452d4ad414e5492e44a91b0d358fa40eb6ad0d69c8fa84a56ada5a3fb54a9))) (br 65 (k 6 18 0x9494c674b44b8fd535494b6a2b0a3a6a95b2f0c37ea724b8950fdbfa6b2f2b4d5a88bea3a5b2b1ec6f4d55b30cb96065e2fa7eaaa92a0a726aa5a56d3f5be5286a8f37) (br 137 (br 86 (k 5 14 0x17cbe9fa72bfadeab2843f2647d2342fccc29add47023979228e90a9987e97) (br 92 (k 4 10 0x25b3351d2b868e6952147d2349315e4690abd) (k 7 18 0x444c9245194e44ad475a8a63690a648aa3abf47aa8f1d4a47aa3a4cb54544fd4352d325562a9a66f326a29991a42cbc378aab714c673588895293cbcc923526244fea3849924b71fa86d448b4a4a8c44a8cb48d5796b56d474cd274dc732668b5fd3f1ac5467ea395e6725c3f8a6b72fa54a0a3a5eaae3a95194a929392696a9a7d25e7e956ab96e1ea5594c3f25c6b3a95e95926a1))) (k 5 12 0x9725c911d4de3ea8e2f87e83e37a4d2d17d5e3fa541395eb9284ad)))) (br 86 (k 0 0 0x0) (br 148 (k 7 20 0x1634c555245032858319c95525ea9ca8e3fa5a60a3a6ec4d5f17f5cd4957cc288a724887acbc7b44d114d56b2b05e64a8297a3a7eabd0344d4d47539554914b65e61abeb99a69a95e649bb371ba7aa3c899fa5b9862ad8295816d2b51d06b9a9e4d8ea50bf5135a95e0d2b51d5395b53753c8f2dcab2bdba44e4e0aeb75255acad134cd3f2456d324f588a244b) (k 6 15 0x595051d4b48b34cc963cc1264ab2131319c57ca89a77f285367f10946539474dd89cbc4149b3756d4d495264851f4c95ca328e9528f)))))) (br 91 (br 77 (br 138 (k 4 8 0x56d24892cd231dd2f47525) (k 7 19 0x1114b523535034d44e81d7aa9a44a6209d1b56244d6d4f4c52259a73294748996284a0a8ea5a02d4450589a44ad2cd1d4ea63331bd7358c4f205422c8ce5995a8e9469a884c4d355cd6328dea52c6f3b89125d63464ad818a78df1328c8d23c9757c2c5a8bf1356cad22d6f2cc6740d1d4b89ea5946b995e1bc3f5299fade84a9686c75672970b53caf4ea46bd15e2ca4a5e9314a5194d50b15eb14963ac1)) (br 89 (br 86 (k 6 11 0x2261696a666ea224397a73408f233abe43956475b28a9225f1dc0dd116ca5a4b8793753a589024dc7742d6f57d868f) (br 72 (k 6 17 0x45415213fa6ed323c89474c31352149d293f84b478e2508eea5454fd07a8d2225f12d3fa16508f2389464391234a54f5) (br 142 (br 71 (k 5 15 0x44d0b4853a5894ab1b646155c89bd44aa5d2d4244b53a55a5285b04c3) (k 7 19 0x2f4c10896ca77374550934c13b0d424a9466da58876529ba4a9ea36531456ce9389d59c9717cc1ad8b6859a7334a5392c489364c3424426e6618be9c9b298a427eced153d52549efe969fc2321e94a92a246b3745f2c50950a76044a56c97a2251321dea02487b993130cfd555352c50b3750952d1917c7a97a6ea32608be69c4cff3f)) (k 6 19 0x12f0b2c4ab494d93742ce4ad6d4b267132246130d3944429355254548a899721150e4a8c27a91261dfcfe4c8558e64490f479f92e2f4de67)))) (br 137 (br 108 (k 7 17 0x8d4352f4b4b14748ea7288a622344de3a969bd5f58c8eac5475854225a911427aa163b8d657a6e97c748d1fd5f47b54a38578de47a6635c167290a62928b152a22b90eabd31a86cb50b51d494854146539b29aa98857eb69fcb51951d0b43497265ea5295b68d2d4bcb18e96aad) (br 88 (k 7 16 0x12d4bd1922495595337ea9245965969bb394a51125a94a447ed1c1d54245a5aa0a5297c741ecbe5285e85a8ead2128ea66aba5a81a2255d39574a90ba4ea447f48d1d478f5475394481d63a9d2bc89444b55092d535394747342d4756b5442d49479128196ac1) (br 133 (k 7 19 0xaba4ec38fe772a48ea4ef517314e663ba9e9ba4e4dd8794a5e8c91d9cac65a95aa1272a78de5e66e9f91eaf091a7ac244c843fc75294bd1925c993f4ad4254282848b0e93a85054cd572b4ee23a549ac204d69794a4c91aad224fd4343bae55ed32c2a48b233916579ba5ab044b89ba134f4fc7f3a8772bc975063a0af9b9420cc73234dd4b9ad5abd) (k 6 16 0x979131d0bc6744450a5a5ea828e88997a225323a48a5e37a6e770eead5548b55ebe358de3991a23a3a475825ca1a4ba3c156c1a66add55414c53aa3a3a4757a699826eca539)))) (br 155 (br 71 (br 96 (k 4 4 0x894ec74af4e44ce3b0b) (k 7 20 0x3792c8d4e57f99a4657c140a4911bd2941555b79555b569466663b91a9cc0c2e682a728b2a4972bc9d81a2a98a3aa7c2c96a724e60a368d252a2a9aa4ab90f2328ea40a3aad294d9455294d4dd008a06ad16463288f68eac447459420526a96286a9458ab52d2e479285224682852f1ec5318d054ed5b1c63aa54b50d1641e6168d14b20459448c6ad3755e21a8aa067aa0a6a9d459234992452ec3)) (k 7 20 0x37c0d1d4bc6b2f4c30892e4d32f55e3795a81a5ed911269a3ad18d614744b0cdd3f4d31a49d256c66a8c3978de91c542b51d51d4f57b0e4493a7ea6a5c9328aabc676987e278e63789cd3d5d61caf518af81853c892b74639986259a633ace532bd47a586a8894e5291a5864aa6a5e9727ea06af1cee70b13a4c92333)) (k 6 17 0x22284a5cb93047f4fc5b25284922559836313985a5c7f4fc774b53b57d4b1aad93aab62c522568d6c312323))))) (br 87 (br 143 (br 105 (k 5 12 0x2c66a4e946b2c34ad44488c55250d544cb92b56152622c9474d1) (br 129 (k 7 20 0x374d12ac7730489162689aa0c22f8ce85a54d106738aca6a85e90a169b5ece4b52444d55d7a9355aaf29293a13b252d50b6896252c5ca9289cbc9d2d5250b137a8d361f48d295612154b27402ea29fa97254e52144b26723ea62a88baae8f6609ba4a91e5a936359525293a0be168c912ad) (br 137 (k 6 15 0x494dd4c5215b42d559344a55b4bd86a4a6ece468a44a9296724c93a889529fa426a8f5969126ea62ad0892c4bd7aa169cb242bab2d1d6f183571be164d956344c123d375ccab1fe7e3265a54a5f1d) (br 81 (br 77 (k 5 14 0x5899c525891698abe11942159bc9153c8907f198ce64dccb7cacad) (k 7 20 0x9290294a6a98ae69ba7255a5a8eb244d55f5452b164ad86992c119256ae42c59718e568e9929caf6a7ad656ca3a2a4aad6b8a7256a76b2d452947519a586495b5baf9b24892a5091a8c9826aa2a5a91298cad39474c90893051aadd197c18d092047b5dd5733b06d1a22649ea6c989355352565648a3a14632569dc4de3a5c9ea9a8ad364bd3547f1bc675ac84e4cbea38ef0b)) (br 136 (k 5 11 0x1ac9b2b56b2829595a45a529d8d6f552d4955cbd454ad27726c92ac91) (k 7 18 0x4ad191c4d1474a918c2f4d12d69631c341f1bc914548eb2452cce378f68ec2c15a2ca3a85d2d254a53561d8264a3c2635f1be161be569d9528c9ac569920ce38da5372e521858f654a320a0a96afaaf0d42cce4355a5cb04109569693ac947a34f5325152a4912749cae4652d4ad1ec33193252552b4ddcc26ac12f41f1bcad86a12a38d64899383)))))) (br 138 (br 77 (k 6 15 0x2ae6e95a968f690d24891bb312e50d34c8b4949a9622f8f621aa337ae63f9724984ea247d474d52b477525a72b26292a3a7ea6a958d1698ef2f) (br 149 (br 90 (k 5 11 0xd1254b919cd51c44355d7330c619264e9b2689aa4aacc38912274d92551a359fa77) (k 7 18 0x11114a3b9aa6995ac3374952c446a6e6995ac90fe651bc97648ee6c9a63e91d214694b47d185a2544c934cd91dd5a2a5ba23daa4a84694a549aa8f34c9558e446491e3b9663d952b928cc491a568b4bf4a5544329eab8a228d4c49d2b425f51555774a5fa82cdc46aef25648f62948d445621ad374153b34d25619ba8904ba3d3734d1b495864a9ba15ad351c995c82366e358fe48a3cb91bcdd34d630d)) (br 155 (k 7 18 0x545fa82ae285a8d12318bac920a05f43491536b6b990f6f46d8b85885b25055951d5353b4348146a4ac32e44c89dc746b7ea528951d71649aa6c98669947021569935162d6b8597217c812948d34cb986a4ab308ea24d5274b932495468dd364d5474c99a8c9359a62c6c93454d255fa9794b166c0b4eddb5635ae6c392b512451d5352f22e1677) (k 7 25 0x12d214a5444b959d6535469374955466aaeaaa4e95a90817354a527547254dd948c996d251d2248d013b3a163b8be569099d91e8daae2175f5cd575448f4eeb66e8df310fd29551524d93748d254b934e6b0d0f56495325)))) (br 133 (br 155 (br 69 (k 6 17 0x1a71c67260a6b7356cadcfc6328d1b61939304fd819728f5ac9308f6497ab98d65a97215e5e468ef13) (br 80 (k 5 12 0x44c34d521a4ac14fd274a5ca5a27e90ab35cd1b6c93a358de898f71d15ac12e4b1) (br 168 (k 6 18 0x14b1554157562682a5aee97ac2a485ec14b55655b989aa12ad53048929632ad16ac14c56d448d66c92a2b57a2c9a6688697e8d96a9625cce5294d423cd658ae246a6a5e9fac9) (k 7 14 0x146ad364b16197160a262c5925ca3cd50a5b0d135692a5ca3a7e97a64946772b4914c54b1bcc9828c2948559aa325553553d475044352c6f869397eacc474d52c53551e36899052f555224b14a51d23ad59c8d581ab61bcc32cd6b2e50334cbd9f8c12e4c95e4b14a6965f)))) (br 137 (k 7 23 0x8f5acbd4b82e3790e6492645ae64d8f6c98ee3391e19e7e5cdaf2848f3046fab96b392e55105f1f4b92a4c92f4ad82ab62d66cce5658e95f9f91f310a791ed59ca63292aa1139b5c54d564d32347f284932c49b23dfa949727aa132f) (br 173 (k 6 15 0x30e9f8deaaacc6a94b4848d64a3a56a62a3a8c90a968c9fa9aa7e8699c6b166c96a4a158e9eaaa1a8ea8e9f95a33d5c4b9267ecbc9a8977ea125689798a3260a3a25e1a9f9728f) (br 167 (k 7 21 0x9da48fa86a32388f6458d656a5cd12434b304829ea869fa5895a35dcc952e47ea0a7aa6a4892e989730316ca31fa1faa52753f48531464972d49517c8d2e49948aa237825e924c982fd4c4bd234b964835a9a7ece531305574fd5ab30b1264b328c8d3f50d2556a829825c97a2e43f93a81a5e58d25922046b4355a9b) (k 6 16 0x5348d489928e8663f8cf3565d410ee43aa2478cf1b16d2566a3f8cec79734757c55e92a6a728eca52112a50c6531))))) (br 108 (br 136 (k 6 16 0x44c11a4aade9ac3572a0acd4d15497644a9235134a57a6188f6a8a32cd6a44cac6a91e54a325aa9aad) (k 7 17 0xa9484ad464d54749a9325ea3a61861ae6671acad4e4d34654d26a4a9024c97b2b474ee4acbd4c9724acd47f4e4912051934d1d2b5664dca1037469563e92251ae499494b3274d12b51e272b92f4994951d89c349ba261a69aa7eb344e8e124d3166d49424ea776f51c30d476996a9a99e562724acac52972b34dc8f292c32a4d54892b34d132f63b05)) (br 86 (k 0 0 0x0) (br 148 (k 7 19 0x44b25651dd2d2451d4851911d28240a25491f52f4d5924a942254dd608b34757a2ac9b51cd32856261842cdd26fd15130d12689428c9aa479265e86f4d89b1fd3951d3756c8f4662703226589269b1dc71225133d4b364a9a96a32619a65e92a6e84da2651a6a3baf48f494a12cc6494659a26d5225190aa6e97a6ab0c2eb4e5711) (k 7 16 0x1fa5917a86c4c69cdcc323ca5354a1448a22c96a37936ac89b5e92e0fa528d68f2a4bd6194225b1328d72255a60bdab2b2aaf69f8d218a9eaa96a7e9499aa26618ba889f4693549d5546b47a725287aa6eab89b354e4d340d135b5121fd72c9126849523fa1a618be5450332460aa3392a5573550934cb94fe265094747))))))) (br 71 (br 97 (k 7 17 0x599ea9ba4b35415612148b4491542cea3eb24d9264dd26a7ea1a46a6e12349465414e50d4dd09859034646d1f50b1fc8d6ca944a5376ea3a9c9b244a12a12168c906a78419fd19425294b51d3a89aa163fa8c555a54a8192d166b49468aa1441a94597ea2253d295552d474a120d116ea151536511224f560d6f2cc5953c7ac2c7b1fd033751ab1) (k 7 20 0x1291668d1a51d2253529459aad234bd378aa9e35a262b45291a3fa9e2366a45a6ef508da055d4d5377a90a4594afd5880d35144a6eb31f4a51eaa4ac6a7a26b10728b4be162c485494a54eb24d928503)) (br 89 (br 63 (br 81 (k 5 11 0x256bd344a94690a858e282a8ea49494a8ee5eb24324bd1e52d348ae5492a83) (k 7 18 0x968f2bd354c91a25ea2264a4aa89064ea3a274d31a6832a4a1354a89a6c909342a9e988ba6ca5291bf8fc1526493aacd2531505512850d99a4e50458a0b474a4524a12a6666e9a661dbd77958b12a4d1226227e97a85ae63d6629aa66a08e244b24a4a45654e50daf895ac4715947aa5a5ea8e82b2692648ee909ea38a624aa1288a0a912a4a14949d3469f1b)) (br 65 (k 0 0 0x0) (br 55 (k 7 21 0x49c4edf5717cd493aa4cccafdac225928ed6ca1495371a66aa6e50c2c2c8c6af9a642a174f464589aa96d4541435392f4dd5257d5bca1afa4a3266e8596f1930b5969e55c6c9597a17c852846558afea31b2588664ea2abea1667) (k 7 22 0x8696a319524d9a2389fb5b465134e555455374ad6309a86a0a649325e8aa619526e9fa1c48549c6949936214d3545637f2347aa1634c9b2b4d1464b51fdacc9175555051134a72b2a527e9ba50952699aa4a95a1fa4aa52851a481588c959e1655c6c9c9628ca8c34e3644d6334ca12648db0cd52f5111a65ed4509588bd2b4ab26491344b530db34f)))) (br 97 (k 6 18 0x529ba589129c8b77f17d9f42c7700d9328c2b1ec2ff5d2f48d58d1d365217aa5a818fd949aa8ea2a5adbd776bd5759d3722a8ca6eb39dcd995a672f0f6aba3681a168ca5ec18feb9d3d5f) (br 105 (k 5 8 0x1369b92b0b55d734455a3b8fe0ef334a54753d56c9) (br 155 (k 1 0 0x14f) (br 137 (k 7 19 0xd91c49d1bc4a8ba429baaf8960155a54af4891fa2f92aa7b243f51d4154f294852b53a5346f5fc892d6ae468beb8a46f54e51d3f56227939235314851d85810b5599a62469d499b251d20d4f25e7ea9296aba4a622509fa869d557aaa8245a1224ebcd450922d299c9338e9511ec7f418a89fb2f56ac44a95b3d563424dd324ad4c65e4689e213391f4fe8ec2d7a1927ea3a378fe46a753953da29b) (br 77 (br 167 (k 6 10 0x14943523295093f52f12328d2d648c9555314e52f5eca50348a724e95a9394656cad275495e897c0c63294a32c59286c2cd1) (k 7 25 0x998f2c5b576f15c6668b066f19c631cca320c5fd7a324a320d09295627f2b4446de319429caaea49fa398ff2f4752b1f48513d7a3ca2a4895a68992359492f45f818c6c1ae6b18e641946192689fa8edfd6f49c2f4648b26e906b11e6fe3f17aa33fa16426ae2f52915c8aa6294e6c7ac2c1aa5f11d6a631ea588c65462244ac684a328acce5f5b)) (k 4 12 0xbd2c52d1bd19354ad53c9d4cc6b4bd5f))))))))))))

set_option maxHeartbeats 0 in
private theorem part4 : ClosedState 117 238 (0x8000302000000000000000000000000000, 0x82438880000000000000000000000000) :=
  (br 95 (br 129 (br 134 (k 5 14 0x24e3fac4bd594a527cbb484b727b05495414051f) (br 130 (k 7 16 0x13d1579b94abbb07411fc9f53d535ac2fe4dad67ab9ad6a0aaa4c842c2d515048b23c0c916478e6b79bca4bb0b3ab76b504b727c67858bd1d47f3256b94a765dcc4a0aa62dd270b99fa4e9b87da0a929d5b6caa08eaaa8da9b9429ca925ca15b29894a2153725cb52dd6b60c7f9497725) (br 146 (k 6 22 0xd908b5b92e43a6ea9a8b292a52f152bb49d1f5b432eb8aaed1ad777516a2a5aa65b936b189b47d951e487524691149f4e92ec0a8b5112eb72ec7f46652a7a4ea52d688a4e4ca3edd) (k 7 18 0x5ba6e3f92f294eca953ca0cc55116e33ace58a829dc9c59cb725efe5ca029bcbc85c7d5d5c4852966e9da7a5ab26b5a4e08793d34938ceaeaf53b98a020fc8747d3790a72ab85aa7eb1a649f2ed014853d4e4b19790b5b4875453b49c9946622dd)))) (br 89 (br 90 (k 7 19 0xa126e0a8ca229895ad9245154a4915154d51d391b49b2a5274c60a6ea230b2aebb2ba93a8ab8a1a8a8874da36b290554a322a5195d82d1a5592a5415153146d193751185a641589b42d1b465112b50d6c8832453a5da7c8a976b2a324d813c549937494a15191b4bb2261654a941a61641a22388a6429364389d4c94252a1aa29babd) (br 104 (k 6 16 0x12726e2a86a56aca768da04ab2a55112286a650b55e524da4e36ac28c90b4646b51e3aa7a56a082da8f2992a8a86a94429424da36a894a23a40a74a1296164ca8abd) (br 146 (k 7 19 0x2247aa9424a10aac9d4926cb74c60aa0a62888d2b8a52a3adca3c9c9f8ea125d88f20c8526d1125c42a64ab54a7515324535928e9365096e93a951904c56ea893e418fe22ca4852ed3a8aa4e54a3add) (k 7 21 0x42d0d49c4c5294ecb126eba8890a09d94a3656a9aa2cdcbb24f2b44531828634051b26d2b4c5115157a13a4527c692152726d0b2f511464b16e82c64ea295e8ca833b2ed1b86a651d06e97a4b8d7675b4772ac8f554b727d3a4497658a7686c767aa48bd98a02416563763309)))) (br 169 (br 41 (br 93 (k 4 8 0x3d95691275475450b11c99) (br 133 (k 7 17 0x204911eca1474364595acb7375494e4bd344275a26090a5bc75419b899506ce8709d555392b49d376d6b0aea9cc745ac644cc55499b827642488d66ca72b74dd054669e2d636b3a4e8b1211e54946527245153651d5ba0a43ace9b) (br 128 (k 5 14 0x494014c9228aaa22ba8e978f6a0a4ab72140da0aa0887928aea929e9b) (k 7 17 0x852ad5b26e64a52a4a4a6e8f68e9a28b16a52a0a8ea6c9fa5e8ea82b7414572bc45aa4719b936a79575dd1549d2fb7ace55529245154bd6721433cdc4951682ad7272beb627aa919cb749e8e9d43a4a3ba9e9da4286a4e8ea2a21cb715caf2a51d9b8b597a325694959d415dd2753ede4bcb75450d47527a391d494812849126455d9caf11d2f5173749d0551eb6d9)))) (k 7 19 0x692ac4ba4a4ec892c68aa7ada55aa5394752922a949631919c1e65286a2ab72ae35a9e3d9165ba53275ed955ae5e92a8abaa8282a3a0dd5aad6aaa3a92cbc859bb0e9da7e1374e52fb58fd3b93956bb9114752f5acd9454444d94e95325244572843651110d274594248ad5412948ea8abd5bd6c415522d5412f4ad5b9a20fe4e86a3a8dd1c494d1484dd2951d548d2488ee21e32ad956bb)) (br 177 (br 49 (br 133 (k 6 18 0x3768f2f22c8f4a53f61caaa8a98ae33d2951d52c875e9b28aa0aa3a93671ed6b2b6a3b0e3bacf4f) (br 163 (k 6 13 0x30eb5a9282aa477c3a6290a82979425ead692a3ab7089364854b9075b0b2c956e5590a57b26b596290d3d67) (br 173 (k 7 16 0x2bcdd3f59d775ec2a6ca95a7a58a8263e3abdaef57082a828ed5cd909d5290e4c2a62a4257a6ea52b2af60ae5eab2a94a66e8ecbc26eaf2851d3665e9da53191549b5852f1a516309325694a588556ea2a0b1d5b1e98a2d9552d492853b5aa9e0868b25d7ab7) (k 7 15 0x11d1412a4b1466565b88ca5d6a52a02b49123ba0d0d59d3f26c26eca56a1a5e8f6c19634fcb95c2dd9b464cde9c7b11e4a51d4956eb48f7979bb0660c6356e42937292b519434b1a7b1e6b1069b8ee5ba3b2f)))) (k 7 18 0x86774f4971a50120ad93746eaf4979ed094bd15344a51f4ad2d4b12baf636547439054b89d2147b2c47515cb55eaa49da528ead6aea4a43a9a3b92e152b5205b2b3c64a3b0e80a9290a324b8ee8d82a49d595719e94a90af65e94ad70b12f25e2156d1a4af57366b685ad6b7860529294d14757b5ecbd6b65d2e3d90e9b)) (br 151 (k 0 0 0x0) (br 185 (br 57 (br 91 (k 6 15 0x694e94aa2c94bd2d5311a56d1753b4153a52922509b25e8ff2942427f2526d6152d474e97a849ba52c743aa3a228fea3a12b1) (k 7 18 0x274891a4d1252a5534c92f441c15471474e92e508fa7f2c4ad2123fa8e16cb58a8b54247922c7b5ad4f4853f594439023dc951b88a624dd2b60c7f51d3b4553146e0aca97a68aff372baaab2f3b4454516d8f97abc9a2bfcfc7f25d472770926f1b24b3d2c63aa925613e8f97b114c52922254a1ab10ce489b24f8ea58c7469abb1e3f9294ad8f69d6765d1d4baf69b)) (br 77 (k 5 16 0x23aa6b2e27a0286dad052bd5d0b23a85a1d2b22c7f1ec97) (k 7 19 0x415774448b27494a226ca0a349169f25c3ba228d92e94a0a7f2b4c4a0a98a3a263055ad251a2589b25ec754d9baf661d1b4ec535145ea7682ecc6b5ed0e4ec5361c87a38fe4ad1b51d7b4baa423ece5293e80a72a4ad690a52ad96a9ca9a9e92eb5ca4c12e4b12b4552a54547c2f4691dd16a594a9e9a31d9b8b5c75494849941515a3959474994c6370b))) (br 133 (k 5 16 0x1223494aa09324c46e5a8d63aa8b1f3657f43a0aadcfd151dd4b25ca5afe8aa0a9eb4ebd8f727) (k 7 16 0x13f3747b4ad151fd652c57752d472ce4ee3e68a7ab68f6abc754d14b3b514bb51cbfc55014387b46c9f959163f92b4baa44ea764b962ad91d22d3db8b0f5b6edaf62d0d0a94fa2a98a0b671a26ca2a5296298a537f1f8b1958fe1151d25d5b2446923aa54544451d25cc6b134f290868751cce5ad2b3dc9c2c4ce5d91e8d9b29e95b52d273463a9292e5c49746d2b52d3f9484c92edd133252ae2319)))))))) (br 91 (br 137 (br 138 (k 5 19 0x252a4ad4551e4812bca9414b12654d23cd92b45aa62ba95e23db2d5474b32e49b) (br 128 (k 5 11 0x4dd057b313054f28523584d90bd2769e52a46a3a122f65e4cb742f6470d) (br 108 (k 7 21 0x2648926d39664aeb5542a09324591e589372954d4948d3f2b52f46531484528eaa091e4a5414c52f6aa460455753b055c9372527e1ad534152948e828ca6ecb976a3837a8298a5297b2ea3b549b92c748ea470d) (br 92 (k 0 0 0x0) (br 88 (k 5 16 0x612ec8f2055e5993681ca541234ad43445c749942549) (br 93 (k 7 21 0x1095055b2d44ea4aaea72a6d1ca12f4ad10550a8e5595b392449d4c50d53d413546f3b93247c8d3715d92abea29baa48775e9429ba9a4795a4ccbc4c94236c652127e9caeea6a0aa3a8256a6e5ec741424ea32dd4149540c1ca32d512aa59282f29497a0a925e84ba0a48aea950a54ea8abaada894656a2f53329) (k 6 14 0x2bca140cb550452a0a409ba50a3a9d142ba8fe8e93745a9e81ab65791e6e98c97d352128eb329aa14eb54a092ab9a9ea4a6e50a8e5aaf499))))))) (br 77 (br 138 (k 0 0 0x0) (br 94 (k 7 17 0x13d404d924288a1a6c81d5164cca50d5045b49749d9b9e92ab5a7448e7ad92cedea2a2e20a4a93b014444f646519024f56a569728b1f93a4692e4a9d4b3292d91734585d3d2f13d28d2f45a2e39a064684ac74b92352f5244fd5394a425ca0aaa88d93a5e8ecf53a8693222282a5240cf51d294752650d6c8372649e821dad5fa7aa6aaca52f436035b) (k 7 18 0x4e91a85a4f054852f435312c4610893491a8ea9a235428284a9029d466068694940d62436020d2dd294951750554e5246a74af24694a926ec04525ba8c94b0b05257a9a468da4a94ab1a784691e9d2c50b4150125566c12b499))) (br 89 (br 72 (k 0 0 0x0) (br 94 (k 7 23 0x95a7a3a3bc5d454f4b92946aa0a9ba923b8fea0a9e93a4252a52aba7ea58a5a48594bc5e160aa9aa3ba9625aa72949e9e9b9be7a86a7498a1b0921c992b421a7f25c53ce2349023c8ee9b9bcb94e95a4394a43532d920b01) (br 76 (k 0 0 0x0) (br 96 (k 5 11 0x212308a19292a8b88aa4a7405d37525428ca830b43494c04435451b51d184d280a128c912b1) (br 132 (k 0 0 0x0) (br 106 (br 146 (k 6 16 0x530d23116c551dd4d23c7f9488a98a7481234a52a48e89a94a424f53f4dd3105e3fac68f4e8371cd371ad4725c7f4c5522e69fc5d3723c9f21d534a54ad90ef15) (k 7 18 0x2848955c6913a50ca477234952be9492a46b2698c14484659ea8a4a95246a4f111121fd7325d3a439024695b45481569ba4a90b4fc3d2b5632c4a948498a524395247ab60a52ed91126c962aa92a47cee6e0a5a6b65292c495234dd8ca231727b5b2c7374849f2b4612c48121d291e5b22d8e2566224694b41)) (k 4 11 0x8fa093e9cc1515434b14c51111461))))))) (br 155 (br 71 (k 7 16 0x1514a4d91149992aec8b294a0ca5615357342d0552daa8c86f4653b505211311bd5b1cd4b85b2f052c62e4c895574b92952f45c8d4064a86c0d150576ca525296280830b751d1033d5242e294c94ad169cbb0e4bc5d4115f4f55c8bd846dad81892eac9846d5c40295e52a2d5753cd6d53193363) (br 177 (k 6 17 0x13a6cca4ad4853146545253254049909d51d57496528ca2ea34751554c8a912d198c25a2481164651d53a3ca925792a5295a8a9b2809326b) (br 129 (k 6 17 0x365411d597304bb32ed53047544ae729534ad4c5214642522c95ab5205416a9825ccf5451b30d404948b5304955da82809b250a9a46a2e5cc9499) (k 7 19 0x676963090e458b280af491374b5514892ed1925325264295124097a46972489164a4d9455010a52754d434bd5a92f66d4d1e5779294d8e95aa0aecb912f5aa4b4714d4553d2765293a3aa09730b299335329e4c91d245171230b2e499a5aeea08a5415291a5153548b265175051d0ee7624aa0aec8b304bd2e494d1c99a9901484bd31298a9a90ca51d26517b9a8c1bd764ca2e63)))) (k 7 21 0x10524288a963fa8a9fa2e82962949394c4775147f1ac4592b55092645364a6c922869624c95abb090cf4954ea8a4fe16588928759e8d2ac92aa4c04814c4dd1256ea9a52ca54151434c2c9eac5829ec953b4c46f19481514c12c4a924ad52546b1630d2b4995dc8c4fd21949622746d375452c50d4f5825698caf0b08d62ca46a08ee2ba749ea46b131ade848a52bd41525293751945cb160a165c9b363))))) (br 71 (br 93 (br 63 (k 5 17 0x11250a1a8e96660a0aa0a5e89a5657ddcab16286a3aa08fa64a0a68a5659a5c994fca9) (br 140 (k 6 20 0x2d294a229fa3ac9cec15d9e3e928ad4452559e5681a268752d9756d4f2c488a5e86a3a94a5c379a24caba86a529291d11d2a50e2ba52d10ad1f50e5892e99162dd53c8ec96e64a6262665f37) (br 134 (k 0 0 0x0) (br 84 (k 7 18 0x6f274534ecdd2547d4151d2b4d142c4f5aa92946688fa56a2a4aa064c84759a0a20a892b4992562607ab38e689b54a31f4ad4554530406a56568710368a26a6a9e409ba204fa92893b9912379663e90e40c951540d134acad82a5e5885362b7340521565414bd1340d254153337) (k 7 17 0x2e4c94bc1d6b681abe978d28488725c8348d32559924a53b5652f48d2ad50ba4e972449824392a3eb74d5376aeb395a98a9aa093f1c50934541264b343a2a828ae4bb54c9364af4f4ad5153f0e66a89d59aaa378d52b546d123e378a6bba6456d04534d1506530329add9b83e92f294253f2c5674c44867a98a7e94962d52b4994de9e97c2d13))))) (br 104 (k 7 18 0x1953a47e3a3a956a2a953d2b4275032b63e41a2f0d0a5518a64d8fa02b0b5051d4ed5a3551d1fca3254ad5591ac93651d6c90aa2a768aabe95a9243a6e10a896aa1a10f1d568a936537117548ce868ee994749b4f53a4693e1199ba948d09d94abe3face8ba4284a329890ed5524948d92b59510a9d465719ba7a90c5616b3) (br 100 (br 133 (k 6 16 0x4f5374bd179bae649932ada7e59ace988ad3064698a6eb8d256d56d4b4fd8155e2f054451f5045cd575966e889295ce3e9fac64de7a91c741673755e2e45a5e9ea4715) (br 77 (k 6 14 0x23e80adac12352145d5d2acb325c544af21c992acb392916565814c4a5a890246cac52cbcb38ba3f1511728d3a52966a2a2a409631d1239ea26a2a629ca56276528a9318ba3b05) (k 7 18 0xae912a5524951d4309f4b94f447cab5354649ddd293ba5697abe15f151747d2acd54162e3992e0d31725c612c5667f2b51d07d2054d4bd13265aa569728b96624d1327ca302b1cc6f24e2eb290aac93243acd3d8a9825889292b1f25c6f534b345c98c563a8d))) (br 106 (k 0 0 0x0) (br 75 (k 0 0 0x0) (br 76 (k 0 0 0x0) (br 96 (br 139 (k 6 18 0xa32acb326c61057b75038ca92afaa3292a50513a57906439023a92614d9ca82931d4899b9428d961b2b66b989357ab244a7ebdcdc9b58d418e87f6ea5eaba930b) (br 146 (k 6 14 0x34c14a95240ef4f2cc874dd2b82af61f65f012044e9c53765d314fc9d4f54b5163a6e8eb1f1052949d4d92a9b8ff291bb19) (k 7 15 0x1d458a16b157c7b27c7f616534f4bc6721d0914625a7a51a771f534ab5561259a2694889a53852525895a9ba95455553ba0c742954d2551a458fe28ab14ad895f6320ff3b16d5463f41255454f6461624e92a8ca769ba7ab2a8b1f8ec343ba5659a6e818abdc53b435674ad0344ca5a08fe1dc6740d2344d294582ce163aa9e3bcf52344e1305))) (k 6 13 0x1174dcb344c59cad3b40ebeb68ee9b87d2349f859564dc149e88d44d511de569b9368fa430d09b2ad4a8fa7a428ea88a2a4aa1b25)))))))) (br 75 (br 93 (k 7 18 0x75535112ba6493249a22a6c554142503ab903978fa3da465652a98a12a6b548494251a828aa94178ee97a069e93d88b750d25eafaee1252646e37cbc819ee264a56744d667f47406e519b3535bd5b9baceafa12568f2bc96a6ea4b13142834f50918e5e81a9e59a23195ac4f652988371dcb9a0641a9f5717da30f241a8c2adae6ea3a3a90a1297a470b) (br 104 (k 7 18 0x24ed502956a9b2164a9397a8e84bd2b94a46bd495092b50d51d1d4de7a9d2a5192524ea7a86894a463fa1a8ea6caf2557a9b9271fca9465512d566d91272746d26e5294a2e97a8aaea7a398d29b64932549aa8ea6e10a4da74b54353d2b54936566518ff15) (br 100 (br 89 (k 7 16 0x157445134748890a9e9368eca515215254f51d2b505939174697a1fa4d1b1513690b2755c954454f28d5a8d91a236828da8aa22b59ea3a516821dd7b0b20a4ac041bd7a4891a4aa5680a4a8a9fc4f63a89a028aa92b1) (k 7 20 0x6312b2bc8d11d5a4a93e771fcb12ac2bd1aa2a4e5ea3b1312f41431a4693cf51d294ad5bd3a519134f5230d688ab6348e24892a4291ab528c890eeab12f51626af8a844d2354ca3a7c152f4951522e0205d132b4a32353d48d1d4054f40d6256c8b48d534e5274f4ad1e4af22e9e8b94705485414551d4be165ccb1474a31e4fe9b)) (br 94 (br 77 (br 133 (k 6 15 0x98d6c7b22d6bb9ace9cb46a9a4e8196644546bbd3c37662a0a7251c5c59c241ee7a45c8c59e7a90a52528be8bcbd1d) (k 7 20 0x1951d106428f6b7966918d33d4346725658caf94916aa8e6cbcbd7340d454a4b353d279e95384a2e86a46125178eac420d16559664a93a1cd0349cb35dc4595e4e8ce979662f20eb6045314748b4bd4119caed915328c6794a5690aa29793d8491686a470111750529a8a3a53e023e906429b20f66f4748520d3a599464f51d5ae127f)) (k 7 15 0x157132750b2a52728454ad632a523b9321de163ca123fa0cada9286a629ea568e95715529504778ba26a794656c8da8288a429913d444654e9ba42ad49559d5d4e5291df268d946abc5c8ec2446d3a90a4e568be519b34f8593d3745f254ad2c5132370128d1a0a3b750d4151d8d947174f48ea5689c241474f8d90a1fa3a6f49cfeb3)) (k 7 17 0x2be32939469191b2b2250b2a48493a9b9162a8c6832ac4c90aa6a82448d956a8a98c2d99465631c51128c8546cda55d1b9ba9aa3a7298ab6a7946a2a230bae86d445811351a848ab9b288c2d1542552b3))))) (br 87 (br 77 (br 139 (k 5 9 0x12b2225e9ba81ca5052c68eab6aba5f0b59c8e8af2b4a50b48456cbd1d64a1b15) (br 59 (k 6 12 0x297574bd9340d1d1ec94a026c932598c66b5dd191015195697a527f47c9495a4fa32b98ce8fa6281a5f0b) (br 61 (k 0 0 0x0) (br 171 (k 7 18 0x649829497abfa3b532ae5e3c95a4688e599ba5192689ae686aeeb6d6c23a5ea0a22bf9538e82f58ab66b252ada56b9a271f23e8ea2a4ca0b0b22abd2348954c68ca5414450d416a2429028e9465dd13446da252a8a56a3253132c4893646b5dd73a78b6a7e68c753d4550d8f88924c7d4552f58d734154f54e1657) (k 6 14 0x2ccdd4356d474ae829123ca9268a4a8ea1ad944d19004cbd0564a3a3ec545ea1a8eac451a3abba56b9a2692a071f))))) (br 137 (br 140 (k 5 10 0x4ccdd3f57d5b2d4d1234c10fe354d13066f2907d94ab71d) (br 84 (k 6 16 0x354bd0b485515154dc5f46c95cc5472cd092f6a6ab6a29bb535dad68dafe20a89609164687d5ec74b110949576459a24c97222d7abda826aabf2f) (k 7 18 0x574d1949b325454b93249796abd5046c93aa68fa50a13054352f4149f50489274d1264a12ccb91a25dacaa0a2a5eb2ab497286d7e8e495154ac9d284af9428aa9a60a56bfca50ebd89d2f51b60d7f3b9fd1d0a6a39826c93a8a97244a5e64a42929628f85296cc9375792f55d454d98e9668d))) (br 143 (k 7 17 0x8e8ae9b8de3e94d2b1252d50b60a22649726b07142e8e464d12249919e6e95a52648feb2a826aced5759d114651d60c354ad2e67a5094a4aa6e44a3aa5c2d2b3ba8c4f521254a5a8e5897aa2aa329505aa92ad66ea1b03) (br 149 (k 7 17 0x12684ae6a7d5c7b4bc64972aca9aa0a1ab98c73745c2e66e6893eaf90e8baa44dd82569b22caba869a25dc647f26ea79a284aaebb404a14f5154396ab3a2e2750d449462768292a870dd94a9aada2a4ac5d933f88b90e3fc54c146d014685de454f22505445172a27f23552344c12ee32b30875d93213aa35fc5195c534652f1ac036532f541a9a9ec1aecb39fea277) (br 89 (br 140 (k 5 12 0x2c93e85294992b44553733a364cb44952345ab04a3224bb) (br 84 (k 6 21 0x11d4ed5b23a82cdcad4991a8a9a288902472645291a6090317929424a95a8b9328890282a123190a80a2a224de3c8fe29a366e91a87) (br 133 (k 7 18 0xd14843b9729090e3fb0e4868eafcf501265310ce4c9469883e9080155e2ea9a035b171105795054d30449af4a52541bd3a4494a4aa8e529cab29f94a48a82aaac24cc1547345318d851922568de4494ad11a4c12563a1a3ad91aa38bec3a8c8762c4fd5524eeea0a8f1b8ba8b37016c6c993ba7e98a6e69e52c189ba62aec6d3f4a55b4854d8ba224deaf4f) (k 7 16 0xd117a6ea2a5297651a1d5b10e951773d10e849728ba7a9321a9e93a892764a9d8c2889a26ea2a5ce52ad8de29494af495354a156e2e43852c8ed15355d375674146f11544521b2aeea09aa86c5d7f21ebe7f47488a3a9281717f9b8fe9ea4ac92e50d8a9820a65e8df05486028d)))) (k 6 12 0x14a64932a391a5ecbc875dd2f45d29516a2458d6325052e5458586f8cc0d1b28e64b56aba3235a06d998c5e68e5c8a9b162385a32a3)))))) (br 89 (br 141 (k 5 15 0x405055090eb3a2249972608a586d44b52b43260288a34b3c651d23a3ba428c9a298c2cb1) (br 81 (k 6 13 0x264954251d4654f2d54927567448fe6a9259395a2ee3280a3ab392941616772c42c5925d90e8ea3256a1646c4485a02438fe8ca125a96285) (k 7 18 0x2092a6a95a649224498258a52899a24cc9c3256a43922378fe84932688d921cd69b1928aa3a68a124ca226cc2c19a4aaea122fa3a9390e354c134487958a3c750b68d114aece89e9c4ac95155255594a8e4ca76849a2a08d186acea7894a4a449a28990e475048e93a60933670deb153e4e12ad9434dd2c5014d823a751321d0153d1a27b15475394254153c994061757))) (br 77 (k 7 18 0x33a7a88a16b5244794060a85a4298a3eb5a5e8aa34b1294ad25e8b052ca52644894d3c8b4bd31524a54651f21e16234a52b48b808b54351f474ab58b0416aad2350b4c5298a9829e90b2647f2254f1e4c14950122e0a22d054963ac922a448fe6ca1ad1) (br 137 (k 7 25 0x4ec74ad194952947555545544dd2d52f5355f49c8eac51906d22ea293a828ca3b2913b0540493a0656942d503891ab52b53a3f94244a1a8eb44a0ae446a3e948e280916609a244915568878e95658b24126772845f255555752f206dd434991fd05a8a3a17d521de32bb) (br 65 (k 6 12 0xb5495414148b42c506a28ca0a93962144a58e9bb0923286a8246ad47f94a3a548ca93c944947e81a2e3ec14bc47e32a396254a124593a46b54364a1505275a8fed1) (br 59 (k 7 18 0xc95ce8ebbc9511505154f50d18264a52a09ab3b0a5649a24ed827f2b416a869b28ad5e4649a3a9da34294b9445151f499354b54c4ad51a072704f6aeb3a8e8eb7541345035d9925c9330b17660a524cc6460a52ab9565cace88a171b09359d414347b5d982a6992295722e53216a92a9e86a135746cd9469893655d5cd1b60cfe12651ae48f9b2b520ac1938536cea7b2e3daec8d2651b2b527306332b) (br 53 (k 7 20 0x8d4f50d37481244892b505534b1246a90b64754c931b2239225899c8717d190d5304be4c886a79a3272168dab60a9474ea64a5285d5c8b2b9329d9232249316a609a28d40d2947448c2cb11827f22cce5da3210b219b24c922648e25d8fe54c8d1911a3fa32859cc8b4ed1b438b940d4f3464f1f) (k 6 16 0x914ac895acbb2a47b46c1e59260932439a25d91d9495b85ad686a4ab893298c9d1b1828742d29344bbd1a8c21a8887ea32b6a2bd96221cb954a16d19172310f03))))))))))))

set_option maxHeartbeats 0 in
private theorem p5_0 : ClosedState 117 238 (0x100302800000000000000000000000000, 0x82438080000000000000000000000000) :=
  (br 130 (br 141 (k 7 13 0x2746522c89254a51254694a35a8eaf1bc65104891ad1a4e94a94a7c0d67a41a6e4aacc599565785348d4eb18ab28cb34dd574fd530b8a36ce3e94aa7a1ae5490fe52b1aaca7e9eaca53d5d2752d52686c9282bf) (br 137 (k 6 23 0x16b272aeadc8f1d5574dc7d50d990c485434951de5a5ad534fc7750e62b92956d5448931c38b2549) (k 7 24 0x18259d7cb72ed4127e9ea6e0da8d254a54a44692a528eb5327582a09575c97658cb32ed6f254544c93a9da5a3092a3c8f6b8942b71f4915b5434d4832ac852e29aac6ab91e87aa69ba8cc75c9514c52d63d35214c726d53096d3d0f4de1a3aa7e36ae25c54213aa8a628eadca34a8775290a63a6a55ca14dc95822e5615cd7612242a347d0bca511aa153a9323))) (br 126 (br 137 (k 5 12 0x5048b4ccb3282c92ec4b666a9ae29f93ec12ad5f564994b6d6b89761827722666a4a722a6832f) (k 7 29 0x1515a55b55545624a354d5d25d6752c954b4a72448921475204993749d53457d5d55493495924794e6e8ea6397e5b93a50c85414a5594fc1149793f9da8e4ba9296ae6ab1fc4eabc8d28c52946b36492250845a6652a8241c7499575314f5492bd524a9252669289f5f933b0a5ab2c754f5644952a9fa5aa4acb2916592a6647ab24f916a8ac286a5ea56094f1b)) (br 110 (br 99 (k 5 14 0xaf0be524293e9ea3a3b93697aa2a1454915054126d61595554f63a53a9a81a6a57aa24d532a9) (br 96 (k 7 18 0x12a8b4cd1b50c9b5b47d51491a5e8da8a4a5134349b48e6621f2946d0d4eca93eac458a34596a29ba7eab8ee9ca34b11d4bf163338f851c0d1f21c9f91a5f352149fa3e5fa7aa5a5e8da464dc7447d1b4f5555154d8ea1eafa2709) (br 95 (k 6 19 0x15f4d477275291e5534854d40d3554a52579664e9bc205528b544b726d0f1358fa62bfaa64da1e5b90a54a5e2a6369925e87a9a57a5a81c2461) (br 141 (k 0 0 0x0) (br 66 (k 0 0 0x0) (br 91 (k 7 17 0x5894a8aa3aaea5290abc4bd3b2d08f25576468ea4e95284a8452962979324faea53a9531284954253d4ea2a9a8a154846a434f4549f4dd4723016c69528e689aba8b2ba98902999491a26299184bb91a2a4c65e4be130f) (k 7 21 0x91a2699ca5095045763eaaa128aa3a99aa689ac29ea074328b3b47d574c56124d6928d3d504af8eabaa7aaa515552751528d534f50322b2328aaaa2b1d5892a10e579f54a53aa421a7d25e82acaca53a1f51047c8d295749347c49a8c972ba95588ee3094e1f49320c8724425a9d3f54ca325d4b35))))))) (br 134 (br 96 (k 7 17 0x2158d22c9b57d4526691a724dac44cd2526d3d426469cabac2aeaaaa8a49d349b93b24c9f9291258ade162a31fc7b2146516cbb27d4aafa9b4f29f37918a300d496a29c89b99a95452ec9dac63f3544c9989b4d63e9ba269ea371d) (k 7 19 0x2b2a6a6692ced2d1ec145a8ace42a95554b5259dd049692a5dd4ab74f415682a3abaaca2a9ea9a077a6abe8fab29d21495294ab91a34a527cab5acb728e9ea385dad65b9474f9ba2a57ade1ec45aae57d3ca7264a34de3e9e87f5fa9a59cd431a6663912899662ec1ecfe9528d534f4b39a93544d1f4697e51c55d75504994e8bb2765b232830f44d1d5b9234d94f8dac471)) (br 138 (k 7 20 0x7554a864d9465996f1d4b48d4ec8b1847d1dc0eb1f2ce6ab949423a8923d1b5450f2e4551fc8d26d16a393e59a4a91b248f93e47af6a1a473b214932bc752dc8d8ea9223ea9524b748d432545bc249b2347d58a4a57458abb4d1a51f4857217325475332c4892fc872ac47d5699aba8e94645a6d929d1735ca3640855a3e8da929a94c9ba2e664d54e1b54d48c49a6c7d29e4aa5) (br 175 (k 0 0 0x0) (br 82 (br 164 (k 0 0 0x0) (br 142 (k 6 13 0xc12dcbb54d1b2ccbf5151b4cc972ecee46d7e305534d9665bc942a4af5da4a4da36275255ed4746c8f2bca3609f40251b4cd82909565ba2ca7) (k 7 17 0x11b2325c81515214a5474d494c7d1b1575953b8f92e909022be365ba9a87e5cb316c9746cab4dd5123d0f4bd5e28ca71529d5357223f354a5655352f608a11dc95204975d96f4f0a6c8cb9818a987a3e8d99448c3f4a553153358fe7d22d65609024c9665b94e9b05dcbe1e2763e99a8e59a36bf))) (k 7 15 0xde32afcbb2cd132149347caf09995ea6a5ebf2dc93929128112f2548b424bf5b926429d49da34212875496e919264da3e2dcd2a6892aaac29165fadc7d3a84d953251c48946b04bdada4291aa1aea3eac44955e4f9164391f5597ec9))))))))

set_option maxHeartbeats 0 in
private theorem p5_1 : ClosedState 117 238 (0x40000302800000000000000000000000000, 0x182438080000000000000000000000000) :=
  (br 135 (br 104 (k 7 18 0x16535527152b52a485294af274711fd270594e90e55acdaa0e2a32ccad2fcab64cec7b44c4f536b29525457693c8cb19524d97e5da464a93d64cbc8982f5246a9fc95a8acaabb1a1ac692cd368ca5e4ee4f291061471f2bd52948b393a4697a271d) (br 139 (k 7 19 0x11a959633b49d112a48509da9aa326c85adb269792a1375149e624464a12751b272b5ad294c56da483192648ade348d68d2157b5266ec94355524e59aba4595e5292ab0a928896a56d4458947275dc8d2a65655a422bd27584a99885796658d34854157b9ba5eb9274b522c915b54d2bc775ad3b2b69244a3a9286eaccb52bca349e62b0857a8d492e54d2b45b14cb31cd7b9ba5eb7) (br 146 (k 7 17 0xbf2dd375c52b5ac9b4656d095d354522d552a52746626a590a2148d2ed192a5272e5272f09b2359397a92aaad6a2a4eb6a9ab2c44b7204dd4f567445832a4855b4aeab92e13ab7214c92e56d35929594fe444a2add6d4f4a95dc8d1f) (br 90 (br 93 (k 6 16 0x1c4832b7464aa0a3da4643a8d2f44cb31cc1a52e9e95a5c9628c8c488aa4a492a2c886a26978f6772556e3563e829629d) (br 143 (k 5 13 0x3073b46a925c8e28c952a31cc9b2a2aba8ab2953232fd13) (k 7 17 0x9ec8c8b595374a4b30e2a4a4e3593a58851a46895bced194bc9eacaa5825ca5314ac3dc9cb3a49160c6b727a86aba98a56572cd731ad271168d9d913979dc4ed4a4b9464da0a9191aa4952938972fc9b585494157345a140551a4d96e319628c8dd2dd1918c9b948adc4cc926c8d15e5eaf04692a5cd44b32a6565b85ccf49591a8a94a4eb14acbf2e4832147d162c3c9c951c4a95cc8b2bcb3a4ad711))) (k 6 18 0x2bd1f4452f294a33f95289aae3d95a97a32bb475052342a4694694a82ae49b08d5790a4d93a93956152a344c7f49c735b8bb91b3b4bd723757e8b2cd23))))) (br 134 (br 154 (br 104 (k 5 11 0xee9d9238f97e9b8f6b51518ba4e9b95645a7c7b4dca32bd6a49d1f5f926a52ed2d) (k 7 21 0x2556b5353d2143b8268b8d629a565998e47895a4d1f57a3429a3ea72ecbf08da347b524de4ad234fae62e57e10e99a6e7529d23584a38f95e5dad45d0ce8d5654b524b527c95c24a728b336395ea6ac6599365180b2d47328c8f2bd6e15e8f93e48a36b52dcb35f8952bd76b10b5a8d572d4a75c92221d764f92e57846d0648a665b95e59ad57ea5)) (br 139 (k 7 15 0x57caf20d635957323c792cc7f24c49a566394e4acad1e4a72dd5eb9204a88674cc2d9eb2d2151a48d2d93a6e5595e544afcad375251f2b5275c851a8ea5c9c51cdc7323c56ccc28d372e6bf2d2bd6e28d36b10ee5693313b589167f5ba6e92a3e9596a57a94d1) (k 7 19 0x2fc46a4653ae4d144c16f455249b99a6e1ea5d8c655b1e63e1d6346d09216e21462ecb72bd6a8d9662fcc72ecab24c8f58d1b99dc676b105fa0caf4aca321c712ccbb3f4b75aa5a2a31f57c9b514a714c8f1fc4ae12bfa4e9dac6475916261cad27cc74dc9328d4b93aca9ea5656922b914b4ea324dad50931cbb29cf52047aac5371635f34646bba274d))) (br 130 (br 139 (k 7 14 0x4795f2d3f45aa76adac2a3a473559561224b71dcfe5596ad52d481224ad324c757a6a15f512054931cad2dd359d937315dc95194ad1bcd547592b08ad638b9a47355c8a348d6f3749ca52755e56a3a939aa4da464d5275c91a48d8e39803abd271bd2326cc71cd6b2b) (br 147 (k 5 12 0x2b44b5112b57252a9c9f4ad4b4fa6ea1ab6b58ceaf89acf52b50e7653a22b50eebf) (br 145 (k 6 11 0x13d4dd4326d3514934936714ac8d26ca74f90a88a36b51fc9aa86cfafe95822a5b432252b515715468f09) (k 7 22 0x4ec25ab31d735bc533256324c7ed2662c3ae23ea3b4721457cb48b0175b98e59aa2649492156b372764f54344d72aa89dad5554b51d2b57e27c6344d924585a97231abd6123c8eafe6f1b52c2966aa4a866a94d13e57a765192a59bf51146c578eb351872fd294c559a3d0c3da226aaec4fa6d6a57caf44d432fc5aa6a96b26a19ab47476132b)))) (br 126 (br 137 (k 6 16 0x1474c56529b37294b74cc853248b0af2ed4a4298e5a9a2ad3455131d254ac91234a52d4b8abe46abd37648a1b45554ce9b2f49d49) (br 139 (k 7 26 0x1554d4b54bc8f49497a66294b52444795e37a5f5b95ada23ca3dcc6b58d8b23481448baaf53457ad4871cc83126b34a46f4bd339bab22d4b39284e92623ddc731fcb3a4b247aa4a94a6a998afad4b3584a52a4ada488918d5eb7095495525a95ac7) (br 147 (k 6 14 0x11b22c5ba8cc94ad434951a56859b24b74f98f3b1ec64a66a1ca49d96e42a865298e6495b1d0a52de3aafa6aa48f692afc4a53ba1aae4f9269aa372f) (k 7 16 0x9d5a88f92a86c92ec57a8e755a97659aba4a952146b52cc932554a46cd53316a639764797ea196699ca45998e64a665fc74948b1b44a925cc74994d4ee869a8e72f1434f592645492bc953766a0e69f4cd431a6524ed294d4954ae3a0ea3fb251d4cca18e699aaa8e95ebfa3864dbd470e6bf4ce6e27b332be5e53c6cb7)))) (br 137 (k 6 16 0x1254ad2d2ac968fb49545710a91d493a2a32234b72748558a5a5ccbc9696e3e92663a32d5126b12e4b597a92b9a674d2cc87) (br 132 (br 139 (k 7 18 0x532e6da96ab6afa366896a57d2458c7c8d475510beabb514ccdd4b5aa5c94988951aca3b2b2672f2faa5a8e68a3a96ab2534b53451b4ae9297cd424d1a1b4af2ccb74b56323d332ba5b8ee95a5a9ad252f6aaab31) (br 143 (k 7 16 0x5da7a4dac4d12d53351c6b5155f525334ad6a9689d2a5332452d1fd764bd2b4b48d29d4926d63232fcb921c354b592abe9989f584a9354b126cbf2d6924bebac18eb435bd732fc852e4b556d33a296b4ad2f57d5d4cd499ec445f52b1f49524c8d54a7a27aab4ad33655715d93d6891621d7f1d) (br 151 (k 6 15 0xc72ecb91aaab93a4f972a29eaa5d8caf2fcc0d0c92a2296aceb0abf615648d26d515a55f59e8699a6a7aa33232629595e91c6c2e65abf9527a9629aa334d) (k 7 19 0xbe95eb193ec3ae647ae33563cbf555251ba2d4b127c7363946599a2c789f1cd725fcacb7173526569e97f47274a185d97f3550e564d91a5bc754d0b799b12bd98ec7a8a6896aa8a6aaf897a18b99595f535574b533345714ad45545250799591268ac2bfa7d1da3a3323)))) (br 136 (br 139 (k 7 19 0x1a915eb791eb1ad5a92e4ad172919ab2ba8a5e90afeb3a5a5996e9292b31cb349c7f5ceab3b57d33136aeaa2549272c4a948d755458e519660b39aa4edd2a4955c8af2e56e46d92126a957c7b2ccb12dd2756d24999923d962579494ad514b4af568fa15f494ad734956b4d) (br 143 (br 90 (k 7 17 0x2ef435957117653cd54549cbf0dd2b52567e4646aba9a89b5a535516e6b5a875105698c7d2fc9b4495243a4e4f91a1723aa347b27c875386335a2cea4aac2d6a92b296231818d499db2ad52e56555a5697a664ccb92ad5950d4e939734f97f1b135376ba4f92a538e2448d6af) (k 7 18 0x14743525355890e5495abb2349f46c9b15a5c93ea8afc5952f236861e4ad27d2726c8d2bd923f89aa86388e76b4bd4549d722b5522b57e8b48c15a7a8eeab1fcbf49c56972939ba4699279c38a491aae926ad1fc97aa4524ea3fae516152ab1fd773548d8dccc4f4dd49a8aa190650e460ea3e92aa92b576578ad235351c572a706d22c7d2bc5d2556523552235926e8954ed2756cbf2a57325)) (br 147 (k 6 22 0x2b53b46cbf0b559d7d9b63f0ebda363faf29d916b7926c197f494b52f14d53a766496a5697e96a5f4328635cac58a865fb4e95ad691a5eababf3312f54972aaa5a6a9ba27d6a5194f25) (k 7 17 0xd554ad46323c8d4b56b0bfa1ae2b6a7659ccc5aa9c5f95f2bc632fcb31bd432ed6a4991e4f5434a54d57d679994392cacb70dd2b692bdac246ace96a7613eb595a872312f631e5514a6862991e4fa363994391a8a50e66498bb50d554a53b4cc939293345ad72f)))) (br 148 (k 7 18 0x49d5f5548325d512ca4f8da24936a54b4691268e92a3aae236a4ec91f423a4fb464eb2afcc72ed192dc8ea5a4b51d295512bca38b91d25caf28d1b2954eb892b3ed2d551cc8f1953755d632bc9f4bd3b50ca34e97e5dac4274d25888a16eb1226dac68da648a4ac52f22e9ab5) (br 142 (k 7 16 0x49c9695ea1aaaaeac4a726d314ad5549d37498fa53a8699aa45eeb2aea8698b249d24e3193e4d92e548be648fa3ab4447d434bcb34cd524d90a569925889f2b47b324b193afc345434f56d8f95e4794ebb98a7aab95ac391e9ba469693e5f9765791697a86b7) (br 100 (k 7 14 0x22d1f4dd2b2b48d23e52aceb553446ac5331331a52dc48de5a97e58c9c9b588ab2e9665794a5a89a3695a03f2b46d2523e57cb41b69a40cdd33185a89029dcc51a2628d2c51b22d2d2b64f1708d5448b1b4ad4996a02fa8c7c97a1a3639a4e4f6672f136999564f9a2a191f27c715aa4b23) (k 7 18 0x8b946b1a5691a66a92cc712d47913b598fa01f4be2f6529d6e8fab247c7b5cd632cd1b4ccad1f5592d57e48d76a5176a6aad594654d27d2b28c9d5a95a46a5a49e6658c93cce5e5b9339186b53846cdd835646347d2f4cd5529b2d2b449c9c9d8a3cdd3b52e4657ab228e5a97ade2eb1)))))))))))

set_option maxHeartbeats 0 in
private theorem p5_2 : ClosedState 117 238 (0x302800000000000000000000000000, 0x40182438080000000000000000000000000) :=
  (br 143 (br 134 (br 154 (br 141 (k 5 14 0xfe589327aa0d3765c44a8d252767acccab18caf344a7) (br 81 (k 6 16 0xb5a34a52d49bac42fa2452d1c9122ce242a46589069e96a9bae4a70448be3fa34a560a46539224cb444954a889224c94e5a96268aecf5) (br 181 (k 6 14 0x2e53d5d93e4d9a2a08f6469377327d6a2d5627ad46e65d9725f93e4c8e24d90e68cb58316a5f8f64aa0649972ada2c2675140d4a4496a5d89ed445f26d62c12b337) (k 7 20 0x5dac4b5374b934471b9ccd8b5b55929d250bb38a5a58a8a655ea689735b12681a4a5c97f3749cb98b0dcd8d5a5b5444b9998c693a075f4f45d9a21373a906bee1c874944c9624aaecce498632ee58abe4a94ea3972b524c2d9ea5892a38aeea24f8912eca726c8727cd196816d6351224bb608d157d5c58ae64394a4896a4f93660b06afa560a53457660e249127c9b495495855f919165797e7b)))) (br 142 (k 6 18 0x10ec129cb11d53d087294b12bd65609ea2c57f6d2ec918beb7956ad2fcdd5ec8329d8f426ca958bb27cbf2949b28caf1c4ab3d6965dd4b4aeba4f6b3190b0cec716097f27) (br 136 (k 7 23 0x11ab48f695a9e4c9bb512453d485455b52727c9b03c9168d99a264c8f66e906a71fc9309dd45451fc6333a26b78f6b5a9eaba56a4a4e4fac4af05891a41ced3d29d65a8a82928e24f56a90a8a53ca74acb520e4eb91272c5251ed32a48b14d9564f8f25695ebf0f62c49929c952b525595711eea290aaebb) (br 160 (br 77 (k 4 12 0x10ea3292a527c8d225824c98f232b4b12fd6b) (k 7 21 0x2bcee44b0ac129c9d0f6b93d416d7959489529ea9997e6385590e29ccd0f27ca352d1a615655fd3329cab2fed131cf506f999464595ab58baaf5f2ee768b90e81a669ba265590653912bf95a48f0a6897e11a3d9477f18d4f4ac99cec9f264bb2c55748d6a15a5ccec99224d12fcbb55d23b297f2746898e56cecbf55dea274519565396a63c5cbb2fe4a17f34676a53d68b51)) (br 139 (k 6 16 0xa5a56b121533604795f5893042a23eb1cb926d632d204d1294b2abe4d9029b8e3490acd7ca3294c108360973514649b58ce525) (k 7 21 0x13245c64d12e48d05f234af5a87f4651b275322369e1beca2e4bb0fc609729393a93234ab99ac4a2a7a5fa326383f8c64a972994e55d1bc9d1c57668d65252669ba3241976559729d94e46aee4f922a7a96958ff1955c9b1732d205092a29d526b29e89119c85304c72eca74cd7f4f4f50a65194a7aa34264915dabe4f9466094f192275726d6323)))))) (br 135 (br 142 (k 6 14 0xaea7a84a4a3ba7e4eabcab2765193a3aaae4b505114c53d4ecb88eaa35d8ab588b5a0d115faa42752951582578c6558ea5f96256a6caca8aae97f1904b5197e58af66a99327) (br 146 (k 6 15 0x2a5465aa94dd354ab312b694128ea2bb16a68abab2aecc92ac9b2d4af2d6bfa8a7b2924c3b9ba5a97e4dc4527) (k 7 22 0x57a1291aa2bb24298aa4ab24295a231915ec92532713a98902bc8d63fa225d926a097b48d3f46d2b2f8319764ea433b48d29419299bcf4710835153f2046f1f48b24d6b8ca422d6a2aba7ac98f23793abb2bc9922cc12a2bf44d279491a848914f53b2bc935248d49e221767f1c48d91b749b))) (br 132 (br 142 (k 7 23 0x5528d5b52c519d450d52b0ad232b2abb45caf2c450d4b27d6b92ab6caad258afd411764a8dab690a8b965175411c57f52ca32348b2155231cbb6548524d1927d71112a92bd176089f5fb742ad764d93f4bd7d45d4748cbeab8ea8929c9b27c9349443a8cd152caf5484b4e814d52a5a24654acaf4649327ca32749b5890ad5) (br 106 (k 7 15 0x3b5d494f54b491a264ca9c97a263b932af09f2acdd448963754e4991a29d2f26523928eaa903ec8d2fa2a5ab12872b4947ac8d471d52d05138cbd2a14396c8d32565514e90e2ba929eb7f24c87444a35492d8caec92a46aca5a438fe8cb44145655055965646a38ea43a221323ea747121d1192a2eb5) (k 7 24 0x1543290a5f9165caa4695448d275431c6825aa924aa7a928ea0aabb2bc9ec956d2149e93350d2f5f64ab6ae49ead622dd4b4b125e9ea8a14f3d4ac955762214ea18ca4fac479a095f1633d4cd6d48d2d247415d93a0fab14b46d275475fbd4d1))) (br 129 (br 148 (k 7 14 0x1636d5155d5949ba62a1adb3d0d1504b53eb12b28a8a86b6a6ebf29cbb4e8af936b11d48b345374d67af50ae2969b29cbb4d5436254a9e89f4d5495054552c0ed0d6b2524a515253e95f2e64d8eec1a4b35ae85aa6ec49772549cb14ea32419125193aa3a4e9ba6a2fad45193abb143259eb548b87719495579464e88325477274a14e5766a92aaf21ca34649b28527689163457e539832d) (br 139 (k 7 21 0x20b247b2b4b16aa32b294e135a2609ba5cab32d4c4a52a428c7f2a23a946b1284a79694f8c9529094a6893af52d43548964a7e4b47528d495b5625b54e529526e9215c982113311d4b14cd6b352a2579ea6e96ab6b12638a5a7eaf1d4952e4b5648c92d5aa324af2d4c14de6b25) (br 154 (br 106 (k 6 13 0x1224a9f483234994cc9b2a52521c2a67a518e2308ee968a34a9719284adf455545252a532bb00e9f4775790ec924ab5) (k 7 19 0x4c8e44d2bd3729c750fa9ea9c772bc6328ca92657243912528891d49f55d7e4a83aa7e53ea2a3a946f5d87521c894dcbb6083a91a419265794653c655f4dd4126562dd0872e471539364a932132bb2554729c8d26e7e14d164f94657982648a758ad4235514955e4a88d28c9f26c891323aa0c54666b4aba4ca55374f496db4b5a9d621633d5b4a52a28d2648b28d52f5)) (k 6 15 0xf53243554f5d94b5aa7e689831915753d6d2653a3f98e50576c4af69ba9653976d3a94d55a53d5b531a8c9434f51344bb4cd474c90eb6a7e2ecad4e5492e49f28c7d346bf2d)))) (br 136 (br 142 (k 7 19 0x1363ca76ab115235049f20d752bca90d549a464291a6ec9499a7e5671ea093e91abaa718f29d2756a6a4d93e3f90e49a2d3f1e54ea0956929262eaca578fa15657ab73f4bd455952a519ba509414cc7528d6214f3f28ca11e54124caf56aec2a4bb2b5ea6eafc11689559469397e3f93f5893f44d252355ec9) (br 110 (br 146 (k 5 10 0x48d3329d21a7c8d5d4ed2128e7ab935493ad45a9423ca86ad902a7aecbf) (br 154 (k 6 19 0x2c4952fd765f8fe419726391a459174cd4e545269396caf27ca3264a09465c8fe4c93e469266a9c56d352959463f93e6391a5f93249916b6a1c5d956b6a6697926a0abb21) (k 7 21 0x12b46d7b5d435575b8972468b236a56d2d448707f22d9720d6ba1af64f90eba8d5a8cfc95d5d490ff21132ab2ecaf31d33504992e48b2fc489c55fa193e4994e15e95504b1264652e4bf3f951254b928d1a0faa7264ad2449f28c6524d7d2363290d7527))) (br 86 (k 7 18 0x49c5a93649a66b8d454f13679505215745590e4d9925096aa8a773f276af439924292290a4e6396a45a369f83aa42a31773346d2b2da26576ad8ea58d0d3f2f95f265732ac9b2c45595e4993e4d9625dd452a2a2a7aaea2a7ec72eca346c935385a9924da9f455056d918bb5fbd4998b54cd232faae95a7e4da42a48bb2a4912bca348c9f4849353cf4b9) (br 106 (br 93 (k 6 13 0x1191c5250d28ca8c0da7d498d69fac48116da88fe3aafa5453f4846b9e87a2eaa44d67e91126af1e438a47515b5451d47f3e92b9990e4485f5395295) (k 7 20 0xa1aac9b484931e48d11a2c54951686a7a2e89abc6d28d2522e92a66544672c4af50454942a75d67a126a91a49121475204673242dac4793682a8cea727caf44c790dd1ac72a2237bd6a6fa93a662b6389f529aea9213654d768a3a843a249b2bd752349b19c691f6e2ae9064ce6aa7946bca4622a9cc914e9ad267a0833d1d4a153d2744e4ab5)) (br 122 (k 7 16 0x15a352f50c53594ab574546da5453f5d4a14ed7b9ea56546bab122c2ac99246ba49a46999f53d1d56d588dabb2ca4f87d574a12bd62bf0fa498419269149c9b505624c95d24d1b5793e9194628caf468dac928a92a822ec9f504c912ab12a4991156513635a564fa76489168d8e25dae8bad458d1b5251551a948452a4af494a728cbf2ec634ae7ab5) (k 6 18 0x53c9ea9e4caecbf26d272e6649622195e8d8aa4daea5793251b42c690eb2e440e27d4a5935b2b6a713253ae443c96ba2451b1f495494b9468e3a9c5dd247d21c4db25252267b35)))))) (k 0 0 0x0)))))) (br 93 (br 135 (br 140 (k 6 12 0xdd3553d16a68a9f4f5acd12d61a6e8d297aea98a424095e97926d59ecec9e95392adab2932a2c44928d258c74992c5755953d6aa3aae8b12953b6e9a25340b6bab6acb254f4dd5a92329) (br 84 (k 7 20 0x9890668aa29ecbd2340d092d42d67a3c8a6848e23695a4aadb111324f440c8c8728a4192a84c45aa3e83152c9491a765294258b742cd5e4989523c8328c9392945848ab92b02b9a6e36aaea0a76688ea43ded6d2e69f94691b547d2b67a8894b1d) (br 91 (k 7 16 0x121434732850547511206a79565a9332513b4e5414c469356469baba97a226255552c88d3d052664b5110210e88a7edd534915aa822760a23e3a5369f231953f4dd2f54c872bc8f44d03929332909d9496288a1a47a620ab034c52f1a52328d49a094224505505294c5374bd0d5aa1248d532ac8728d212d64b3d) (k 7 17 0x7caea524b92ab6a957750511345555b54f4fd032d65240e4652e76495234be6284897c9622d506ad54af24d5d95a2684a629ca4a2ba92aaf292554add0a0cad7f5ac8f344959da930d029a473d1e4a3425136aa929594a07f294e51348dba24d6544d314ed49444b94acb112a92ad689a0a68c353d0de294b94ae4a6aa7a9cab286a124a47d3553d1acb11be4698b76a27f2b51d)))) (br 137 (br 151 (k 7 18 0xd1615614ce86589325491249b5519285512d41568c9224ad74756ea8a03aab5f64a4c8992b439c65411c65a27f335563b11294a1a8a9cad296aba46532a6898a653357d2d55682a496a465392d54957c9952bf4a1a8aa4a5729) (br 159 (k 6 17 0x1529596a15638b54b9a0a86908e6b8b75192d45ad34a999aa29184792c442de66aaaf692a331d29484ab4d51fcc12e4a54e465276462b65a9baba8ea4a9598f05) (k 7 21 0x4c447ccd7f2bd8f04b2247d6a973829a28ea566eca4a948ca9aa2a2a729ba5282ca5455254d4b4931f4552e52b2c4d12a5313f6be2662b4d537531afb1e8eadd6f4ac88aa48ebf51e929514ad3157d374152957d5c7f1823c962a8a125b882956fd2dc5bc255126459374b1151829bb2957952918bfa0a95a93293752355ca93f6bf47))) (br 151 (k 7 17 0x46492d45214b922ad93225e6a25ca19ea3a5491e54557484ad46499498e7111224a9824e972589428e94396a325480ee4b51244a9225194744bac69fa5aa0cf52b266232329457a4aaa83755c892bd3725cd150e3a9aa829ea92fd) (br 145 (br 134 (k 7 18 0x38e3d254d45dc814451e304b11bcb55b93a9aae46f224b525d41344c115a5a9a29927423d2a3796a568955b93ab113b3f9324ea96a2ad4d45d5046f2c5514b4d130481274b91fe7b4f2822c53558c274b1255375b94b511c69e41a56c7aa7570b13fac25586ec24ab2649d29cad2d56e82a562f906abd1d1d) (br 130 (k 6 19 0x106529ea96a533f475471bc2846f274a323ebe2561260a4a2b8f2a19eaa7245892853b5dd2552c50c24c19f93252a3ab713d9f8ee7aa5a84cd4a497260a4a958d52e67e8ea7a7f) (br 132 (k 7 17 0x53541445894b5354752557ca689d374b154a5a24b112c4892656e8c94d9ad3cbe93a50a9a53c952a5bb511ea132588faa1bd525284b91de9a4a8a4d7d534fcab4aa56418eed5304b93465a12ad5224a16e92b4ea3b47) (br 142 (k 4 9 0x28654af63ea4a58cf5414ad8f) (br 140 (k 7 16 0xdd3d4baac7535352b1520655a58922509327acfc68a667a9ba5396a9aa4a52925478de552847f28b33304a5264a31aa92d45a3a79061ba489ea8f2d4a529c8754c7b5fc7aa4a689ab2915a6eafe50cf67f03) (br 136 (k 7 13 0x7d5b4d529ef5548ce5bccd415d52b5445a922dd29e95a7e99cb43d4b5a78dd204d52552d9f953252dc8f1f4c7b18fe518d55d525a892e90a8607c6f25c6d4947d968a707af5284830c2dd2e448952419425cad450c967f3d) (k 6 12 0xef254b4894c492932a3a52c79494f4b95965b4f4febe989fc55d2156531409254c53252962a90d1ad6529694e3793298a4ab7092cf537504dd9fa5a9892d3d4b51ea58cf69f35))))))) (br 129 (br 163 (k 6 16 0x2bd6b21d411431dc834ccb76aa9a6e8c29e972af28d2d4ce6a4ec84c89326894e7eca531414b54253f) (br 148 (k 6 19 0x5a97f11589424092244a6a5394a60a7aae9fa58d6a2d60a4a93a4d4d15b4fd90cdc7f029c894f4da2e8fa4aad4c19a9a25096d2d481294a13d549255415893b3f) (br 130 (k 5 12 0x5457ecd8a5544bfcf66eb74d48754d51285779f8ff2509acf5519f9131157d6f) (br 136 (k 6 12 0x1726a9525aa4b3d2549a932928de5acee5a3c9325092a9295225c951c4896a96aa9ccc23a7a9d883284998caa25496aa48993549592cfc28d6a509724c92b57) (k 7 20 0x5acfcc1022cd69e3d8452b7352b458d065a9ec356f57cd63f94238932a9a863ba4a5295e51aa2a6868a86d54346f20cfd374f5295252d66e57e7e98b120a79fa6e5b946b55750d4ec5896e5296a43aa6538ee4b927339ac645051e3f9725094aa19465bcd5664519fa528ce3796f5b50d7f9b95f2deafa9e51a5b372dd3d4ce6b21))))) (br 130 (k 5 13 0x4f47d92a7a96a22afa133527e7f4749d2b44c93a399669695e8e95aafbf4d5) (br 132 (k 5 13 0x3db74812645d4fd2d4cd2511f3d088d75334352da7cd5191aa9fa32b8aa6ad91e51c749d) (br 134 (k 6 17 0x264a52667f59d4726f8354d3952d771bd5758d33a7ae629525244992e4731fc7b4b57e478d15047b57a7b3501eaba7aa38b555cbf23caf4b4c14f66afd26f19) (k 7 19 0x38a924c97251d7d1d56cad1325697254a3abf2546a95a5c9468f2a3252bc3eab34357d491bb412e427cd48f49499a8a9aa9aae2a35d49479535575dd539984a95a8cac47b2665b4f1514f47f2e45353d25286863993257a820925fa5a8ed0c733dab64cd1f3f0dd1ea57a773794ace5a42566694ad357495411ed4328c92a6eb4ab630947478ea7afd))))))))) (br 148 (br 126 (br 83 (k 5 14 0x1492ccc72bd1926651a3292a9e692962e4f89f2ac6755d4353d8eb5485054751b) (br 73 (k 6 21 0x4752128cf545c8f4bc9b5fd3d51d374c54d5cd418ea6a99a0645abea49652249b1bd2f2be2e93a7a13eb2a947520632c137492a3264acc9caac8c9168b9ba45d1950a4e4c956c7) (br 78 (br 110 (k 6 17 0x479a4c1a48e2448b24c9532cd2f4f55e458dabf2852d254043b296a4a913334956e5995f174849f) (k 7 23 0x1054748b4b51b26c4d14392afeb6ab6b1a6e81abca345c92a2eab26692b0a50a5e96acaa48a104520c8b5f9664fa5a9d90d2702a9dd512252d1cca1599bc8f4bd3f8d829605378183292a92a9eb720c494c9224813fa6ea32ce2ec112b4fd6b325652853b51e922caa2ab966939123891641942bf122388d29da7ca32ac97164c916644946af2fb2f13f3f8da6e4a96e16e3f2acaf136a320d2f2ce2eb5)) (k 7 18 0x11710345d5e2bcbf46d824d93e7d206952668bacc1ed2f4752b46d5e4f9365f956998faa5464b72849ea8297a62a7aba50a564a92a5794637a665094aa596737324754d54114263cae2e19430a5934a9eb6d944516ea54ec758cad42fe365093e5596e8b94aa2a42dd)))) (br 130 (br 83 (k 6 15 0x4da7b234755d44c5264645a26aeadc93accaf46c5f41293a733d5b5353d64624a75504c781aba1be265753f4f63657ad481122a5) (br 73 (k 5 17 0x3e92aab9022ea4a4e9124da6a52abca124ab34754149c4eceeada7a9ba4e4493695a6ac1) (br 99 (k 0 0 0x0) (br 78 (k 7 16 0x27e1bc594fd0f48d13a892ab514aa1b04810ae9fa82a19aa81a56afa46899fc60d4f5468655860d3cb3505531835f8783ba06b53d4a11fe468ea6c22d4144d826a89ea870355c954ecf55ac9c0f70387a6eb7a8e40d251fd3d91a5a59a4e27d494b6268e93265d51a3aa2b1a6e9ea7f234b55d5048b49ccbc4d1d26702b7) (k 6 16 0x1368b48c4caba26566938fe8189b57b24a12fd412e21ea56a995eae9539a936206519324d9427adb53d5f4da899aa5f94aa0db55b5750f4ad3744caf26cfa4aad42292a4f9023aa3ac1))))) (br 136 (br 90 (k 7 20 0x544552846d3249ea6aa69927d3d49717c5743a8cd25334ed4f17d194ad275551b9a89a22a449944c264d621936ae91749e6a8da0c44dba2e98e579ea95069604caaa31949dba89a8aa18ada4f353e9227a8f514f8da46abab6afa56a188a51b748dcd67a894944d5a9564a155543605236e8e24d69a489193e8ae9f54d1d4a15164a7a8b98d73f40d57574af2331b9ea26a7) (br 110 (k 5 21 0x9393e40aba4da9d2f225134653d4d52b49581142b716e992bc8994640a66b12cc7d13d4b93ebf) (k 7 18 0x2c69fa7a8daa2b10af58a5ea1a8a939335fa4a50946539f4955b46d1ea5455d4ed625595e508f23a94f2bd034fd3545d195765a29d2b4be7a4f49343c3d4b4aea5a9eac49f48a368793e4b926388ee3ca5aa1a26af28d256492d5754944d2b4ed3f43d3d494af5982944cb6ac545224a2d7479284af5253d4956ed5))) (br 135 (br 73 (k 5 15 0xfaaf20475194952ac91274b14f48949d1d26c299169e84ed955b1b4954e56d4be4a93a82c1) (br 146 (k 6 16 0x205572bc792843b95e509aa81852d24b3374af40ca14d8c12ccff5147453d8fa4ada6aa829ea6eaba2697a3acb9aa36a6e59aaeb5aa297a26a514b3ba073130a40db4a14769ab7) (br 142 (k 5 12 0x4f49da0936529ba8b9429eadcc92c42b73726c956896eb59628bc9c3e9429d9a319) (br 106 (k 7 15 0x599924a96e479226d294a12ac7d1553749c6b56cb35aaaeae8a15b99241cf4142b720d2b464995a92e3fb7457a76688f24792a818fe9e9922cd311fe4e5585a94259a7a45d34892556e9d044a0659aea97ae6a6cdd6e3f855ad49123d411f53720e7a2764c9ba57ad4b38ca56b1) (k 7 17 0xa7946b116a7522c87204b345c2324ca2ea5578ea50937465553498565d19978b59e83b9325990245d34954ed3d23294c14f4654ed19225452bd1328c2851289a323295e2c93a5253b4aad48c8e64da6562b70572dc834ea323d93620c5b53519514b35891922c89578febf))))) (br 129 (br 106 (k 7 17 0x48c9f50caf44d2522448946919eaa1a7a3bd253744d434f5251331cd1347a869f9849f0ee8b16f4d8eeaba66a1a2644a7a6f4e837a74911cc6d27c8ba6ca3225434f562b74644eb444a9332554945d6b5055b5751350d3d58a4a4db1c14a2e4ba6e3689a4cab6aea2610d061f46d25d5d44c6f28d129289f45d134953720c9728caf50d3ab5) (k 7 20 0x1953a9ba32a1b04b725ca72fc4b62eaba869e8a7275369b91e5395e519431726429ceb19225435b92e2957e68a4a14d4de2ea1ac4892fd92f500a14e4a8ef495b93264a6e98858adc871f49b31c4ed7caf28e2e5b632a197e1375bcfd5f28d6b4ed33312baa9a518eeb2c5d270a75b92ed394698c8d392635750e6a26a34cfc6f2bd3d28c7d1d43793e4ba75432fe4a55e26b5)) (k 0 0 0x0)))))) (br 88 (br 163 (br 137 (k 5 13 0x16d524fe5bc34a4c8d1b16f1d2a52750ca140d2f) (br 129 (k 6 13 0x14f9a95fa4a7284cd5594f4ad96a830d14696a760c67f86ac29e94d14b0d3d57f424a9a7a6f232d65b9069f8af2855d53cb9849469c95a46b1c9d2dca32b53f304b920e5a6ec5d43) (br 134 (br 91 (k 6 18 0x2d53b1ec5253a36acd41224993748d29d2d2e4a33fc5d534740dc89349327a85b3d54127e5aabc8caf) (k 7 18 0x51a37634cc972fc833498e5295e44946bf9353049531cf59594e2ccb94ae664192e5fa3a0c19aa3abf27ca725ca32be3628ca75349731cf5919fc3062eaaa6a5fa9a0fe59a7b7f56d2b28d239daa64752324ca7ab88eafd237a8a298eb6b2aa997f5996c9c0f6c720cb396a364e982528ab9d9460be4a8ca419fd265a87f7a8194f6935fca32949554d1b57aae8d)) (k 6 20 0x30982539ab352843f96e5995246bd4852d66ac9a5a959468dafe9c9831707acb54154539534a1225455b90a9598e60c8c959aa31c74b9)))) (br 158 (br 132 (k 5 13 0x9a9823fc6cb729d4d40d2d4349d43c4e96e53c74b9) (br 135 (k 6 16 0x20cab2356a59cec7f24cad2fd5b4ac9b535491b56a6491a568fb112e49d5592eaa9665793632a329ba8aad84720d232ac9726d6aae926a0c340d96f1d) (br 129 (k 6 13 0x4bcd4755a8deaea664de769394f194e499cb44de6611f0d28c7f2e4f5a794e16b192e67e96c8d41155bab5a869d9496a95eb196aa6a6a354b729d5b2e52d9faaf11) (br 136 (k 7 20 0x2dd456057550d3b16abaa77513246aa1b2d3d54d057534ab538fa5c9ba26c9f1b48d60d6b3f29e57c9b52666a0cbc41ad552a795e47966a4a1a3f992568c69a89a8febf284a36e94f2b4ddb684d5391a2da86a44a31f4852b49f5cc6c56d6a5998e5fb06a6a1a5695d9fa366e8fea1a5a5c93f524b999a832b) (k 6 14 0x9ab04972fc9f1fca74740ff334de762449728d1b4de6aa7a5b2716a1ccaf6397e4f972ae8fe4dcac9dd252756585515352d4a7a7a8229c979b97596a9a4ddeb23))))) (br 153 (br 134 (br 95 (k 6 18 0x2d4a53d5895c5355255326d092754d55c4b9361fe6ab5a3a6093a2e45f9dc9c55dba4794a4e8bf2b5043fc6c5bcdcab) (br 167 (k 6 18 0x1825c93a5593646d957f614b52dd572c66ecb4f507ab1d1e5287e4b56e4d9664b9573546d4d096a3ca763956599365b87e8da9b1109d31cf591aba1faaa8d9665a9573b) (br 183 (k 6 16 0x5f2cd1aaaa8a52b04910a663886539fca4c9ca5a74b529a9b04aa4e56a7557514b59da1281add1146c97) (k 7 16 0x4dd1a3aae6a5b1e768baaaa2a3a25a268889eb746c5b98e525112149331cf529e2e91a367f25cab2e4b528a898d24894e11a5ca6a9348d8e5a8c74d5570fd564e9092256e444f54d8568eaa294b4292a9da4648b1c3aa325691240982b726cab4783f3049d09523453214756394a608b64e9115bc5c9b3f849d5d414dd2f5f)))) (br 132 (k 6 15 0x274a92551150d1346489114da3ea92a69269594d4b54353d194bdeac72cc852fc25e0697aaa348ab7a90a5093a5fad4c1232a6c74b9) (br 156 (k 0 0 0x0) (br 129 (k 6 15 0x5462242abb4561c25dbb352d54d1512fc9b25e32a4a46a0a865abd4c127432647d3d8d66e2289a824ea929bd7c7f565353048d26cf524ca7214c78b9199da472d) (k 7 21 0x2da0fa42a34bf4665a939365ba922864d96ead5753546c50e26a7a568c92eb6a772d1925ba7693c747d6a9495b52f49d4d2a233a36558eaa6a5cafa56b7a9e97a3a9fa8655b1c56a3a93afd237a89a97e938da91a4445254d52ddba226c6c6cd53b2a4c7264752dc1ea6cbf5e4453242fcfa44bd5450fa50d348d2156b11))))) (br 132 (k 6 19 0x4d4da4ea9a49b54bf2348b97e5a9464ad1a4be9aaa93ab6bd4b944c5c967354e46d5fe2e4baaea6aa689a1e4ea0640e468c9358d97f0d) (br 122 (k 7 17 0x8bb029f92e3aa9ab5a86a7a832757535554b1aa6a0aaaa1cbc27c736495a5492e46a9b2b2766393a4981366a96a4ec72cca38b80f9587f8dc3493a326488d4d51ec096f3749cad26ca33254908a57a7693a9f2d2762ea0a8703) (br 134 (br 90 (k 6 16 0x22f3546c4493aa99465baba4aced41235131ec9526d4f28d5b4ec9f93a829aa56468fa8dc449d9564f93a1ed4926cab2745b1ae2e8d92e4a8de8994eaf) (br 82 (k 5 13 0x2567f2355326d1940d2744d233a9063d93a469124d9665b8b601e44a355f1729c97) (k 7 25 0x925c8de348fac746c972cc9b2dc9d03126d3a6394e4b9d4c14dd4958caba796649906b092e6395a469365fa32a691260a23651658b912ababe93a1e89a569bae28ca7355614254bf5c5793764e87a6e9da565784a97327595372acb326d0f28cb73752b2be9e60d1541023e9e53aae455356b3e81f3a92b4ba360c1a7ad6558bc8926d1b25d2a2bc8926d275aca33054f25d1b35))) (k 7 21 0x3ac0cdd29e81a468995b455755529c9586395ad4b744d1b1fcb92ba2aa925c94e4c92b554656d595ba918ad4bc7d2bd0f2d4a94ed41a28a3a691b111bb3927428cb93246f24c7f304af5662e89a82a197e08d2658ea092651ab4a1b547d2be232d0649f52d31da9374bf54cb32e45a9ab495153f88ab29194b35))))))) (br 83 (br 158 (br 129 (k 7 16 0x22c9d26a22e0a84a4a48e22a0ad4a14266a929fa90a22a09164e90256aa4a31fc9a96abf91e1f9425690213e7555e22a0a0ac72e2869265bade9095e286755bd2d2dd5788a8ea093a5ed234b47f51d31435792749fa4a51aaea7a832724a938fea3d0cb9b0ea5a6e9191e3d92755d3723d6f5053a56946b782ae4d1) (br 147 (k 6 23 0x85274f54b42d96a4d8d7235ad552cc8b5b9064298e8d972ab92656a8635a98ac29fa86a0ae4c796c15491373aa9a4996682a869090256bf519) (br 145 (k 7 17 0x1712c9428d3549728c6d2b42cad54926c2d94240add350aa47ac63d8a926d6e8d8b750d515046b51525414a95c87d244a3224852351b5a8a9009245452b4895a952b71fc8296a54ae404a32489363387fa195255b1e7f1106d4851d2a4a319d2d275414d56ef516e96863c454d5053528d72419367a9115253520c9b5ac34d1) (k 6 15 0x9fa6b114c4869ed4f505574b4ab27cad2a62237a865323c48a0c46cdc1bd1a33accad2749f82946b93f45256a479aa57b451d)))) (br 163 (br 92 (k 7 15 0x274dd2146d283232bf3750cb509f13295210b5c35312bcb513c9f469034253350cab4849f9a810d3e5ba6e4ca74ab2d414cfe9ba0635a464fa347d82829a064ca8682a6ea6a74a152d3c29cc54546d395255d4dd6d1f60a52a6a90d8445d5eae9ec9f4694655926369325ba425494aad) (br 91 (k 7 20 0x13a54d251d4dd0d225053fa4a52a1a9b88e258c254922b32d44b4fe92a9686a8c7b2b43d4a92854347521303252950d3f854a662da823ca8a82a4252a1a7fa7aae07b928d64cbd5615052d2b55347589484899fc8c28e62a0a4a9aaaa1fe1a8e9faa9a66a1aaf270a91a499254a1246123d96a5295a2d61a4490559a6a7ea7c7e9423c95292a1a56c4c9aa0a568f693a4296a1a4fa26ad946a1a6f03) (k 7 16 0x29655c5ca12bc9327d1d06b8ba3ab2aae57c354344c938f52151b27d1a54a8aa19fa5794943543534af9a9492bc55e4e5791a3695b056aad452646579263dc8d1d49caf2549382a4289a067e84191a49c5c7aa131d48d528687aa34751ec8914cd5284852bd6a40d1748c5311a7e92e7b50d5ac7))) (br 92 (k 6 17 0xa1a4e9b94d252128dd3c2f91a50ad48196a9d44cb9a942355d2d54588c8d6d59d6554d2d2657757cab58cb34e66a4e88ba6c344698e19a4e2f9d4518892691922aa9324e96a52952ad) (br 90 (k 7 18 0x13546cfd4dc9d3d58749c8ba6a45a326aa26a1ae65b94222f191ab133d54388d7ca515d5347146e229ba3298a06468ab44e4a52931445197a9fa48d17465519acfd0d214a5566469ca8698a3245a06a6abe509ea8d8379352722d354fd035751b889fb4f) (br 99 (k 6 18 0x4b4a1504a924d43102ae9ba489324aa92a6a3aa1c44478faa92854b4de2ea7a7292a428ea5aa0bd49fa4f130f54d54f26d1154a4696c0c4fd4f4748f88a06ad1564d8af0d) (k 7 17 0x204d58ba6add44c8e9494ea2ea0b55434751984a1a9acb4a923a228d24892a4c94a6aa844d52553d234651d525aa4748b91e21a2c9b2455a509271fc696ec449191e54a6a50a4b031372845b2649119c812767e5285121d273f926a7b4497)))))) (br 78 (br 153 (br 134 (k 7 31 0x6b57c9b91a2e898b9555272041ad1ed6ae757545615252754e46a5aaab788d8b9dc9b44d0357e9a292dd2e58551d214dd5f40c9b55d13a0a5a4aadc0771a54a32ab6b726d5157c85254f54b62e95a4e0fd5b537546caaa9eb413793292a9eb3282599368d9eaa4ad4ad25cab24ebf16f1239da7a9ba26b72ae9b609ea3a95a2d256936b0c9d1b5f9571d) (br 129 (k 6 20 0xaf3f50c8f4847f242aaaa7494dd3b6a9324696aa1a7a98891a76d52665a52826e7e98c8d274de4ab7182932e422afc97) (br 137 (k 5 14 0x4b4c92845b9563790b1d494b5156a4b25252565a5496a50a3a60a8244cbcaaa5a9292f09) (k 7 24 0x255496a932a08ee97cb4d124ca9214f52847aad4c12e51b04b5aa50952b7304b95c6472550d3d4acbf0928ee96afd0ea69aa3a96e49a2f1d121504952965e3f9660de9594ab31d4ab131aba5aa3ab2a08d252ac295ab69ba9a93afcad4bc55b263a5b812e5a40966a09265290b3726d3b524c92ad2f292f52d62efd)))) (br 142 (k 6 15 0x1254fe4e95b04ab2bcd52b5371ea50adc50c8c348d16a8ca42a46b98ea82aca16ea5aa4c9345575064b0f1369397ecbc349faa4d15550d1a57e59a0a5b4a38795e4996e97a5709) (br 151 (k 5 12 0x141a9acaa4a82939a298a770f4b4f52827ac2543) (br 145 (k 6 15 0x87a6f2525d47504ab2b4d11f46a9eab52e51b3242dd729b850a37494dd432e56a3054981a767aa5a50add534dd473249da5aa3d0c5a94296aa69bd464b05049e0a6f2d48528d7241a8268a6f0d) (br 130 (k 7 16 0xa697242a86a08b79ba772551cbdaa65196649aa2a0c3d537ea6e46ac2ac8fea097286aba84a872b27f534953b58ca34dc83146c12cdfa6a9511bc85424d5468a79064bb0659a7eaba772556555a188d5cc6cafcc416651ad5474fd1aa792e5f8818de8dabeaaa7eb920d3e46daaa1926284b950cb32fd474ee4a4950f57c895548195b714ec56a068327) (k 6 17 0x2b4d555d5924cab2ccc12d48d325472e4d1182114835cd926ea6e478ea5c97e6ac6d2b05bc84b520c7d6ac3c2c2a9a8243aee57a36b552c85594ab4b4f546aab0d)))))) (br 151 (k 5 12 0x474fd444ad8ba4aab26c8d23c4d92744cdd54992c721289b044cae53d) (k 7 20 0x339724aa6a9d9ea88acc973545bd9284a326a836c450944d1d495524d9668689d8a698afeb319ca122e95892459431d1d4c9495822acb32a5314dd255c9bca517f8b89119c5346aa27e9424aa4a89b04a5425664b9326aa223056551cd525503648a8a828e91a84982a919d0d63865324991d4a1514a94f52549c95295727f0a54958215f45cf537a6ea93250d27a54a1ab96395a2d9568f))))))))

set_option maxHeartbeats 0 in
private theorem part5 : ClosedState 117 238 (0x302800000000000000000000000000, 0x82438080000000000000000000000000) :=
  (br 128 p5_0 (br 138 p5_1 p5_2))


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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1.H1 := by
  intro c p hlo hhi hc hr hb hs h3 h16
  have hp : p = 116 + 1 := by omega
  subst hp
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  ·
    exact one_case (by decide) part1 (fact_or (fact_or (redAt hr) (redAt (p := 117) (hq (118, 0) (by decide)))) (redAt (p := 109) (hq (110, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 121) hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 111) (hq (112, 1) (by decide)))) (blueAt (p := 112) (hq (113, 1) (by decide)))) (blueAt (p := 113) (hq (114, 1) (by decide)))) (blueAt (p := 103) (hq (104, 1) (by decide)))) (blueAt (p := 127) (hq (128, 1) (by decide)))) (blueAt (p := 107) (hq (108, 1) (by decide)))) (blueAt (p := 135) (hq (136, 1) (by decide)))) (blueAt (p := 139) (hq (140, 1) (by decide)))) hs h3 h16
  ·
    exact one_case (by decide) part2 (fact_or (fact_or (redAt hr) (redAt (p := 117) (hq (118, 0) (by decide)))) (redAt (p := 106) (hq (107, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 121) hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 111) (hq (112, 1) (by decide)))) (blueAt (p := 112) (hq (113, 1) (by decide)))) (blueAt (p := 113) (hq (114, 1) (by decide)))) (blueAt (p := 103) (hq (104, 1) (by decide)))) (blueAt (p := 127) (hq (128, 1) (by decide)))) (blueAt (p := 109) (hq (110, 1) (by decide)))) (blueAt (p := 139) (hq (140, 1) (by decide)))) (blueAt (p := 135) (hq (136, 1) (by decide)))) (blueAt (p := 131) (hq (132, 1) (by decide)))) hs h3 h16
  ·
    exact one_case (by decide) part3 (fact_or (fact_or (fact_or (redAt hr) (redAt (p := 117) (hq (118, 0) (by decide)))) (redAt (p := 109) (hq (110, 0) (by decide)))) (redAt (p := 139) (hq (140, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 121) hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 111) (hq (112, 1) (by decide)))) (blueAt (p := 112) (hq (113, 1) (by decide)))) (blueAt (p := 113) (hq (114, 1) (by decide)))) (blueAt (p := 103) (hq (104, 1) (by decide)))) (blueAt (p := 127) (hq (128, 1) (by decide)))) (blueAt (p := 107) (hq (108, 1) (by decide)))) (blueAt (p := 135) (hq (136, 1) (by decide)))) hs h3 h16
  ·
    exact one_case (by decide) part4 (fact_or (fact_or (fact_or (redAt hr) (redAt (p := 117) (hq (118, 0) (by decide)))) (redAt (p := 109) (hq (110, 0) (by decide)))) (redAt (p := 135) (hq (136, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 121) hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 111) (hq (112, 1) (by decide)))) (blueAt (p := 112) (hq (113, 1) (by decide)))) (blueAt (p := 113) (hq (114, 1) (by decide)))) (blueAt (p := 103) (hq (104, 1) (by decide)))) (blueAt (p := 127) (hq (128, 1) (by decide)))) (blueAt (p := 107) (hq (108, 1) (by decide)))) hs h3 h16
  ·
    exact one_case (by decide) part5 (fact_or (fact_or (fact_or (redAt hr) (redAt (p := 117) (hq (118, 0) (by decide)))) (redAt (p := 109) (hq (110, 0) (by decide)))) (redAt (p := 107) (hq (108, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 121) hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 111) (hq (112, 1) (by decide)))) (blueAt (p := 112) (hq (113, 1) (by decide)))) (blueAt (p := 113) (hq (114, 1) (by decide)))) (blueAt (p := 103) (hq (104, 1) (by decide)))) (blueAt (p := 127) (hq (128, 1) (by decide)))) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1.H1 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1.result
