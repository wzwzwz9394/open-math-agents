import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1
import Mathlib

-- Credit: @ordinarybob. Symmetry-folding Central238 SIMD verifier adapted from
-- @bigdegenenergy / @GusEllerm / @wholien / Michael Siebert.

/-! Refutation of OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1.H1 (slice p = 117) for Van der Waerden W(3, 16)
on N = 238 via reflection-folding multi-lane unit propagation and lane splitting. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1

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
private theorem p1_0 : ClosedState 117 238 (0x80000300080001000000000000000000000, 0x400243a108400000000000000000000000) :=
  (br 126 (br 107 (k 7 19 0x52ccd47585354555b2553728c8b274958ea42b6a2a48a4a529561949d2956d495558ca4c9b1f44d54a51b02ac89ab08a54d4a75ba2b4924a9aa7e99a331f2148a9364ecab585194dc95a9912b98c1cd54153555525154852f26d2546526af024ee7374cc779aa4aa984595c6b53d2f54d254dc9f47c0b92a388ee4fa3e97a4a9352aaab9) (br 79 (k 6 20 0xe6458c6a556519414931c4591e5552048926c26d261c93aaf1f44eac41289d19477565351f54a5789b82a9aaaae4c303d619164d9624e9128c982a7) (br 142 (br 143 (k 5 11 0x225355944a91253a8f2526c29ce63193a4d946b125d1525d714bd19564a755d264da7eaf) (k 7 24 0x113415556559d2f465595841129345676a0add3503a9dd335948f4987a16c2c8a6a0a424aa748d4542f4791248a4d6e3ea7e4bcdc47ac4a3048cdd1e3a93a8502c88d2452689464771f51558df631abcc30d6b09128a92a4c8e6608fa4ea7e4293758829a34992c5192547d2755ea726a8294699a9aa08fa539328a94a588ea9b)) (k 7 20 0x5042266ac0a9abca827d214a0d6462d551926c4cd16408fa4c8acc8d3328d1e57a14c556cb722caf264a34cd37254935384a91e97cd5f6564b929ca325cab2bc752663e0caacc554d29495556c222b051d4994d829d714295e3a94b3525420a8e5792a51c7c9b4156228d234ccb71dc9326b212bd054481794a4cd654d5948d555254de3291)))) (br 130 (br 149 (br 71 (k 5 12 0x29e9d2343ca7c7d14f2853ac12451d2252328c48d3a4292e46a3ab107b4252645a4658946c5) (br 77 (k 6 14 0x9f55c771eca114a9992649a669d46d5d1ecba4fae52328c7d07b49aae519aa97ab62da4ac507eb113eaf) (br 59 (k 7 18 0x3048d51d7f2ab15445494942e81bd2669974a54e87d2943d3057160541495311e51a42ae444533554bf8f3574c4976196f54d47274d34c55e8913a9d1d531124571e50f454a5145723691a1e8fa4886a8aec19bd0f2348b57a54618ea8794a4882ea5c9343d2352d33a4a5e1869715eae51c9d43d532455ec5) (k 7 14 0x2ba8eb0c5b4dc9325c97c7547528f24ba1eaf4c48d22b5d354b11e5311f50f57946951264595e3f8fa4a92ea4a8ea15340f4fa3c92a428a0b64792848546aaab90973687b1bd5e489163e87a3f946c5)))) (br 77 (k 6 18 0x1552c4934749f24d114bd415eca9c3d3a27582b693e488da5182e9d49d2458a8e8fa4d5635b29a98a6a5898a36836c958d4bd2748d154c52210aaf2e53f4f) (br 167 (k 6 15 0x5263698afe5ba5e91554a9a6250a6e9d25c6b28cc3aa98a3e8752c4d94551a4a98a3edc531554a348840c95314d47d22c6b1ec8d4fa9c219626c946628b92c4559829aa6293c8ca34f8a68f) (br 155 (k 7 19 0x98a4aacc3caf0c52351d350c39fa4aa5abab5aa2a3965aaa6a1f522895242671db8902a0a1298a469a922294b70de96d3aea8da12a4ae29a94a62922935fc4fd1522d7f3da5e3f91d8daa2c3147544f697a2b530b748aa723cb83ca4d0b1f4c095e6194e2ca7e9a9227b22ca51fc088e692a4649adc8e92657c6ee6770a11ac8d04e932545f29473245155b9625ca469aa9262aa28f) (k 6 12 0x4d5311dc7d30ca9a8e87a74af2048d23cc51f6621a64fa748f1f692cedcda9a3a62ae91a9aa66a493a4798a5896f1d144752048d11a45a12a8cc49d1f5332c5135b))))) (br 98 (br 58 (k 5 13 0x165b58d673b8e24fe3e9794f859473543c55d3b545474ad3343c533b93555d0f49d3485) (k 7 18 0x27412b5d4eca316d1f9aa824ea4aa51a62bd3b3fc8f4ceba51b546aa6651d34b89464a90a592c50a3bb029faaa5264a90a764ec7b40926ac88f24d6d52a3229c9b5885291f4f28c9b14e5191e3d9aa57bfcb1a68698c647a6691962848e25190b353eaca910424dc9b26ea093695ae691c950b5294e02e3f91698a9aada56631b4a748daa48c85589470f)) (br 106 (br 97 (k 7 18 0xa51164b8a6518f63fe3b2b2350b5453156c53388b2358be27d1a36a323aa6e2690a8ebec495374cc81ae8f2268eaa890a90a92aaa9a85a84495215353e51a2a3a89f95f2545509468f6988a68c89a4d4d92be3aa7) (br 87 (k 6 13 0xa14254123aa7455315255b2554f26d2b12a26aa6a3a6b426562c91d2463e4f8b0a5688a3a8cc3d096b829a624bd8d1d53485a74ff4d98c48a128ea9aa789a9ba164691f4a94ed3) (br 91 (k 7 16 0xbe69a6a8a94d4b18d091fcff48c3b9121cd0948e1eb0a9e235228c88922e3aa70d34ed153b92517d154654f50a22a4a6a4889191beca142d5149515464774266e9da9e7da229191a8f09192297c25253b942999512c4634cc6f56d5d22622d7) (k 7 17 0x1095051f364993fcfb1ed151fc40a6c9725426d535450b2fa6e368aa97d12245b25554e1cc3114d494ad744b9346b9368792a9d1f69b8de9992e1bd0b3fc9f1ccfb4788525d2a26a9fc7c8b365195554e6b9371d1b34d)))) (br 138 (br 97 (k 4 7 0x29a9722c855b48d27cab) (br 91 (k 6 19 0x17275244a723c7335d114bc87c748d48d6323d099b922588da9a94aa49b2aba22284b9444b129d23235f76131a529274c6aa9785b42d2f364a32e4a12bca7235221b5af4f) (br 92 (k 6 17 0x4d93f7d535654cd4729d3ad6b1a75097c452395956595aea3aa624c73879f61acfb2747724c9b23d3e85a9537424654bd3334d916269a9a92a7da4298ab2859228d) (k 7 14 0x2c2e9ae4f92b27cd74e91a8f088cad351b692b693e48a3a85a6cb1d749d1b523888ea46a168790b8e9369510aa71378e9023e9624c91a539ae0b31d1270f18d6b35d2f42c9115649c452a4f83e3e9264e91a8e93e6354cfb34d0942d4aaf)))) (br 142 (br 82 (k 7 17 0x5d4b4bd5749d253645ba126194d332747318c939b9dc97a4a3bc7cab002b0c935788e319355b8e658a3efb0d61dc0ea4df63ee5669a66858e65880fbed6122c973fd338f94695095268e29291928c6d1e93e18c9bc2cff5b4fb09a732549f588735ba3cb29629b0b2d4c7f9bafe55a4a4d9628d946d7) (br 88 (k 5 15 0x11f3ecff4ac7d18eca578da328fe5b8f6aaa54d92150f1d48f92a9b27cd7) (k 7 21 0x5649f3fc9310f3ec7a851c4f6ad8de2c91a3f9264951f42cfb46cd34d93e21e531fc436b8fb4ad31595125d29c538fa4fa56328f649a6421537aa8774cd271fc69a6cd742d2a4f82c8e2a0a669394e8cd551f4949f1ccab3a919468fac123c3d8591be1e7fa960779dd2c46cdd21276892e74758531505f6399324ccff2352524cb0ae6988c645bed1e2854e554a7255256ba12b7))) (k 7 20 0x1dd3642a6e51c3cff1d547255352da13a7547c8f5753a459f69391e4da469f5b49192693b5e22a991a7f8a58dea090a46a4c8b1f6a09cd2387ae4912244791287a823a9aeb7085245f6a39a695a228fa823e93e4ea9a54c935049f6ba9eaf0a5a9b1195a6e3a9fe1dd22c3)))))))

set_option maxHeartbeats 0 in
private theorem p1_1 : ClosedState 117 238 (0x80000300080000004000000000000000000, 0x400243a108401000000000000000000000) :=
  (br 149 (br 87 (br 142 (k 5 10 0x419f669a0b4b46d3151c58982499f7354ec7daa64da5e7aaaf15) (br 150 (k 6 14 0xf558c6cd346539524b15566a4ebeca33fc46936bc98ad529e20ca32145324ca18a8babd9125668e9cc145454f28e2a509796aa3311) (br 78 (k 5 7 0x454f5364c6419ae4daf7051364b9064f86369b5454519419a67fa0ab1) (br 70 (k 6 16 0x272c893f293fd4753d3b2aefb26d195854f629b26acd4552e5594c4219064993e4de1e51c544e49f6996f51d1541a62518a36b9370520a92a6294a8e2aa2af5) (br 174 (k 7 21 0x19d2956547415151379a98a4d8912052e508de33aae8c98c7f2a27fa8e35a6e8aa0a5d31a760b12ea5f635e5371bd8a4f92f3f89fb99368caae8322282aae8a8d238a329494a6c8674158aa99320cf9346c7f26d194d4f5378ca9311514b2555d194c4ba5c9636954b5e54951e0a4cb4c18cd6309ae419368c9a620d3e498fea318aa38c5948c51562aac962989321f72f2c51b55c999a9358c9357a9464d) (k 5 10 0x53cb925ca12658a389364ba1ed554cd326a6293687c14c6bd4c1)))))) (br 88 (br 77 (k 6 11 0x26691c552d4648888b41592c78fb2906c45233fd0f4153a694d51d1ed5726696a9916bfa9255e5a91bd48d) (br 79 (k 5 13 0x3d45f294c110d272755343c275071919c4e9fc3d66a4ea33230c931a0a218ced3) (br 71 (k 7 25 0x4d48d47492973047d19c9d52c4eabaa8892609424292e2fac619d1949cc14153955cc67d444975557562c8514d27284c1275194a51d3ecff414634e4fe00d8a3d4a13fc7b46a0c1934b55e6a9393a46a6e3d4c5646a28ca73332a26293a8c91b23) (k 7 20 0xf5214d947d699a98a87a3a6b11c6718a8aa0a8ed4c7f49d7311d9bac68a8fe378a64291d8285e33942d3105355113d65a8ca6f230b29d4cc8c89abaa0a6998a1a53935519554c513448cc2c08f691969198e87f34d3a83)))) (br 92 (br 105 (k 5 11 0x1a48b20ca5236728aae23ca6a5291abea4697a6c8a8a54549d498ce4ba5afb) (br 154 (k 6 14 0x9348c830333d91a919ea9b17752ec649a36a898291a947d88932499827a90aa499a7da6e6ca732f01bd5d2f23c671f4c63f8454993624d9a8d9829f) (k 7 19 0x4c49929539334f51ea668a2648934cd5348d391755527cc12669ca6260aaacd4d8f524c9f1748f4689b2345d27d334c846a464f8fb153fcd9494c14e58d52d4429705546faaa9158889d544975854f11aa3a73052665a415ea0b5114c59a99c9c648d2429266692548d2d37abd916a7a469348c3d2447f25c611653751cc119c7b4cc8396c153a1368b1e49747d4ac5))) (k 7 18 0x123254d54b4cc9347d291263c92266bec22c97526529191a9db1a6a99b0f15d24d2322516519224b87746c14a9a8ec4cb5394dd3582a52a4a1e4d5ea4e4813263e4d8b9a1ea89467fca5274ec8faae93a66b0a771d11d49a76a49373518a97a4e8e93e3ac14a8bd54a4284a5f6b0c750f3d44ea5a7a94a92a730550b0511)))) (br 125 (br 142 (br 87 (k 5 18 0x4e53758c8326d195cc65215593d48d2745f2acd326d351fca64e53b46506a5ac531) (br 88 (k 6 13 0x7faaa5baceabcb6aac7912558d35ba3e64cec9716eb2aaeb4a774746c649eaac9a6b8a2a8f9368ccd44498245a968caa64d993390f5318e64191e3f94e8d9a737) (k 7 14 0x22c9d0f63371a3594a3792e4d8f51fc97335654e456daa8aa8f2d3193b1324ed1d3125a9ba636532529454a56984b1d5370d2c93b8ca52d3b56c9d8c912cd3d49b4989cb4c5350adc5cd4a4ea761d4c9234a55ba629c90614253992776988d2949f4ed3129d391d63259536c1))) (br 126 (br 154 (k 6 11 0x2bc8524d5551c4d4e4a52442449f20d5e4293648ae76353c9715e9f27f477aac54908d4bd235baeecd) (k 7 18 0x13b97a46b12345e56d635855648921562aace4994dcb9d1c852bd6d26c57a8e9f4e441d54592451958cb47aa6f15525254843268122cb724d7757a8e5592353a324daf25248351d4a0535655e2690b393d414a6e97a96a3ab683464aca46a3af252a7d622dcaf23ca70499dcaf1e54a4e9128caa258a7d8329)) (br 106 (br 98 (k 5 9 0x46d55246699dee64a5128f93725024ac5220c8d22aa9b1ed4e55cb44eaf319) (k 7 20 0x3d44e8837a8624fa729b4dc1029120d6d14c9b22e5a52b4c8f1f45255d22d6d4889a3e93604dcb4a74892e4289a3ed8c7f51deb351ea9194a3ea6a87c64494d29889a8883489666a962ccb4bcca53144535a3831b4c9b29c8f03191e4bd8d475fe5288a4625d372d4c52209bb2afa6689633a96695b6c63f9232d5e4489dd290691de5b3729658a8672151a9aaeb9c95194e5554c53b4461eb7)) (br 102 (k 7 21 0xeb2d464d95443b8ca408d7972647348d2f284d96148923cce25936a524447cb91d6caaca9297a32a7922ad8979569dae62b8e65c9d491216aa4c84b92236adc272e4732968f352c69f9425594a538e69192229aee4da3287a5f111ea42a428fa222b8a8cd525224854d8594e8d23d47502a91cd5212144d275566094ac9) (br 122 (k 7 15 0x129265351649d27c9103493e9d1356d1d6224c91a969e52d2bc611d4852648b4bc4d2466ab925a57a969f9162bd3a42a760fb354a4634fd4b5e57526e52abcb52225c83154a7244854fe8e0b5a8f2d9a98c7f454af26d3e4561eb116396a5eb28aa8794a3eae292a62c10fa3696eba81f5575126cb748cb91b49a92652a7e8d4590a49582c9) (br 138 (br 77 (k 6 15 0x5d5754b594b1a932d2948d0852948b2dc77316c64999238cd48b34c915f53547d4f235924294e578fa9693f31) (k 7 26 0x1cc710b724d9250a2cd919233b4c9743caf20c9a94a5396e9ba9e4d47b48aaa8787555d3143d2912d6e2b8fe418e64891e9d2646d4d48d29592888d36caca509dc9f16264a4abc822ac4933248b2e4b74dd31244a7cd6ba12222a6e46ac4a10aaa7922af0f25791694922b74c65a26ec90a65b91e41ac4554c5292bc911c53a65)) (br 150 (k 6 13 0x1391e5552e519484914bd37224595e67241a6ebf9125393629c9b48a32aaca40c9a64192e8c9124d8fe20d19224912dd5e42a6eb1) (k 7 23 0x936995e8ca93293647d445355b4ab32488ae4754e4b91fd0f4bd473049b5254b55ebabe8698c9024bada2bd5351ca392e698b2b1a477306952c7faea8eaa9824b8da89524bca6c8524519948ea10a5b9729191a44a2d57245922464b922979a677077225164da4c112c28fa835249bb18e290a9e2ba5eaa922af1028515eb112290ab3199ab14a39a6a4a4641aaab689497523225928ca7531)))))))) (br 107 (br 126 (k 7 17 0x26af54bd3f4e446a4a9c9363fa4c771e4635246f4cc28cea418e240946498de46a94a72bc899a831cdc2968e9fa5e9bc7c5d4cc39a9f4926f2d9494b4fc7514a57cdc94c955526e3a064931de0ac10c69b9154b4652353782a6603532a789aa2d214e54f54c794154ab9) (br 136 (k 7 19 0xc2834ed5e378fe498e6b9a6645a37351165396e499ea6d28c979628a9723b94245aa25394a6a9b225e41b0e87a7f6351c7f4ec93579467d022a394691ae6c4a36948c6498eec5aac6526d7349c97c3d3f1ea3face9da8f231bd331e56e1493ba373549c655cb3448d6e9da4f2d) (br 135 (k 7 20 0x354893d4c9474c92c55955579285299b91298a2a66a929c9374154b4854929339495294552604798a3a8abd465519494c4892c646b71925c9aa17264c953105ed53b962448831cc46993312bd79565152c5eb5115197962a9a76a4a73271928294e91ab294946b9a7258e62579628aa3a9b) (br 102 (k 0 0 0x0) (br 130 (br 152 (k 5 14 0x2e4b71069d7a91ba521460cd56d1dc8926d6b15160a6ab696e469732300f9695e46ada42b551d) (k 7 16 0x68d5b4fd4760d6318c23712b095f354bd531bd230c9a88b7324732167ebc9b2a3a4e2dca1354af3665a0e25b9dd1d26e722be6b2524b2d3647d2756d354c9454b148ea28e97223c3d65a92a726494a8aa8c09af54bd825ca728aa4d3f273235b89790a46b04b936439ac523224af9acdc18d5e588da4dd8748c9d4bc9328d6e246b7294b15b5154bc8524d362c74f56d4746d694e56f5f5514be6b49)) (k 5 11 0x6d235294bd1d51c6f5bb252926e4e9796e9ba3a8faa246ac420d6298926af)))))) (br 143 (br 136 (k 7 19 0x5f5b5926a8ea8aaaca75fc9f866d456d455729494e4fd29524915b49f589aa53d7b5b55e51a6c309b24cada9da2a2a9274f4eca5525254ccf55944d5c8ea539735b569589463886d2c51524ca36496324ca353d6d5cd653568e1495cd8c731bca3354a529d9b352ff19) (br 133 (br 142 (k 6 17 0x41cee72448ee6a8de5399a5195657afa649374b25c464b15955926ca3324cd19ac19cd5d3108b27caf55d62b28ea608ee4da626255d4c57d1acaf52ec6539572bd3152da73f) (br 126 (k 6 18 0x2c4cd306c651ae72917348a92608ea9f902b3a76b9a0ca72457d11669922b953d49b194666cd5371939485294c89193c8ae6a8cd49b5894666869ac4a51a57339) (k 7 19 0x27ea59424cd8cb15b5191cc7564d7328d3b4dcc1334c92e48ca72c9a92abb0e9fa6223ec69bae6173588da5c9825395ec98af518e7515b5ea1ad23cb15cca322506a4d8c55d4f579569d962a8a93396a851a4244b253b5cd3f1cc5599297aa25c983394dd9b35))) (br 126 (br 142 (k 7 16 0x1474752d2f24aa522d3f4d5334ec6126ca7274751353fc83576c637a32c7a6e5129cab4e48934d1926c7555e7e20c9f2ac9d34c9ba592e55cab1ec9f5fd6d4dca725cd3a393556c891b45351d372bcd34649d9dac45754a268eacd) (br 88 (br 154 (k 6 15 0x13b30433abd2334c4d1b4850c28f29cab7a9a64d91294ab29ba44971565790aa792e9f0b9ed475564a64492ec893739019d07636bd7353d3b5792e539b569a6f47) (k 7 18 0x276a5a7d2f4cd37b9b2699b2aaba8ea7ab2c292ebc80a94d8f48d191349726d59b6a6f396247516da3a96999228ca9e97a732d27e2db4f48a6ea896d4fd7f25d3e29e9bb5abc9feac9376348d4b9c94f2752355d71544f55656d19c97a3ca47aa5ec2ac24ba6f15)) (k 7 21 0x28ec6419369f2bc8917320d3eb091aadd1e6a2693a0a52bc89468ba3da0c9d5254f334a70a517519498f6579069f94b042349f3054a6b4a526f3a9789fa78ca7aab6b0a936303f474dca4a8e42c544d1866a4e922b925e41b5aa3a32083224abc49a457a6ea493a5592f2f4649b48e523d8eac5))) (k 7 19 0x5d2e4b1029abcab23c751f4b9419495b4d52c68ec54e462a6d1925a90a3238962a756cab1d4b164ca548475b1a0c8f25a914cd19629369c890adaa4d1c8f4e453464993559b3530a65d5e4b93ac29166099b63a8a9e488c5969292bc83356724dc941572d6298266962c90754e4af20cab2c6329aab6998c6649371d04f99251d452147531469514dc54d3)))) (br 155 (br 71 (br 81 (k 5 13 0x8290294aaa64a4c8319482bd4d1c2c3aa84c525cd5) (br 145 (k 4 7 0x377aa74c1234cd465392a2a7a7e1ba72fd) (br 73 (k 5 13 0x4e4ea1088ab2a947314a4eae459264c90998e99246a72b7314a7) (k 7 20 0xbac94651d23a7ea333956d550ee509ea2c53929aaa7b1554e51602ea54742b05697234c530485274a161c77366c63f98c3254a3da5a4c9fa4fd19097364fe2aa727e91a3ddcd62aa99a07c371dcb91e4851bd821a4853644b1bd4e979cc46573508f67e9029690a32571595395453f14cc1859fe82a5a8ca7ea8a723d942349154e5fb7355431d8c8d588829fb7318d2f2167ebd48d5c98a83)))) (br 65 (k 7 24 0x3f5929aad6ae88e7e94ab1902f51447b34c8d48c46a847e8ee5093a44a4cc521497264d9182979a6648f63090a4e82b8fa7e8d2a51ed2e4cae469ae6918f67e98a8cac424e3a87a72a48ee6a8c64b9a609653061468d2628fa4e9fa589a6171bed68589a98aaca3a7ed8c5cb4c9dc2e5e0626ca726f22546af) (br 83 (k 7 18 0x4ea5aa30ea8b1dd2317ca54d401a44d3594a334d495448b4d52648892c3d5122d297aa1696b34238f691902fd464ff42c69a84eac9a522331d4c5292054987b049725d63354b7264c10ead34565a9194212e757a86b4890a87ac4d90d324c8543c7b3ba324b546c50859fa62a6a6f22c9922546245a68e90f47526af) (k 7 21 0x3042f9727e9d44b234d313ac50b92765e69a3ac900745ac260a8e508f64e8a2991fcc1284b9455053148d24a828d246a2ac9193354e52628f73585193f4c54e4a5456661fc6b318c99188289d91a3a9da5a9aa2d0f18d2252d33544992e5154d4cd23afd4e5a6b70c95ca3a9703d4893147a8aa0b53878fe9a9fa48a16b9932475a646916af)))) (br 167 (br 77 (k 7 21 0x5a5ba5e912e428cc57f9a6919d4a502ac165a2e94a468fac927d2324aaa2e8e23d8c69793218d6e66a165594a3993e525820dc631fc971ccd34bccd649dc45905494ff1a5566a94e6099a7e9463d9324fa6285252216d52e4b14d4b748a5e8a8a6bc93eaf09f9299a529925889ad26e68c8c92dca7354b14664615c7546551294cd3254711) (br 71 (k 7 20 0x19c19cf548aa262cd47142ca1214c93d4232dd16218ee46aac9d0d26496e8893a3a942589ea48a5cc10ea5293e469320ce3f91ac95549f5894e4150b3f49f21583731bc324648eab9a32949a47124485629b25088593ef51f48d4e4a160a22a3043416ca8da2a398fd589152dcc53f531b19460a4472ad3128519274cd1c48d30493a8d3e4b49f485294d51520a9a94a939eab12359323) (br 79 (k 4 9 0xf5214b1232ab274cd1ac7b4448d) (k 7 20 0x98cb4a144515294455ea92ac694aaa66b12908337e9fe9a8b12be22988d54d4a52927eaaa46ac511284eb4742c668f26ca623894219d1b1c4cd35896116b746c975587d2acb1214a1364af64d2d5e411962fd6987ab3479284c5214d92bd461eb474655539a446a8c52c4d52de9246d453154d6f14b7982a42b1ada1f4b1234af304852856d5561666ab294882b148d1ccb1565fb39)))) (br 83 (br 173 (k 7 17 0x17b3d56151d311d59354466d252d222509ea6f2047554c89489824694b8e8531bd31a3965585113349b224f54661e4ba8c2dd3660889445490c51629355444a7331fa1b4fd224d933460acaf54447eabe8e0fd3a9124da52c12be3a4a51d4661e931ea92a62428aaa8a3252a5254d023893685885a226cc654958a1e7326a98a5240a5a4d8e65893a468d69f) (br 152 (k 5 13 0x2751d51caf0e23a9026999c8f2447526d0b82ab29ab14993348eb0469926d9) (br 140 (k 6 13 0x8e9fa7a9b240a4649ccd2527d0f0538e9b2aea5a629a691a667ece51111164cf54cd0b34e969ca4735) (k 7 20 0x3ca463baca0ae9b5cd5723d11aa926298e6609612153525cb128c73304fda38c14f95e1aa4d91e29c1563594cd484fd9ca1f491aa9a91a9ca3a82926698d32751d57a4e7e92d1f51d22ca32248134cfd608d348d0f27266a6aa58fa47dcca32448562c8d791c521455633d5112748d3f499334a54750f3049f4d8e725)))) (br 136 (k 6 12 0x9d5ed6d24b335953ab6ae52d1eaa4a6634adc99b549f46441535aea5ab6ac437a8c2c68346ca327d2d465aa87926af) (br 87 (k 5 12 0x2e8de4b98d4b3fcb17e9feb98de51a969fa0c9327ea5af31d27c92a3b0f) (k 7 19 0x1b4a54cd213f4912dcd54a49f2c48e8a4aa244b24912c46d4760a4c9aa4fcb4a31734b8a699ae64bc656312562389326a93e6687e91a5293b254853326572495354c51d609494b4a4a7f6352d835cd6e11d1d2648d25d513250f294c151bd40ad29225924b58a4093e6a94660a14979fa192331c5292053a41982528c1468d28e84746e38a748d17c6d3056e2e53e93))))))))))

set_option maxHeartbeats 0 in
private theorem p1_2 : ClosedState 117 238 (0x80000300080000000000000000000000000, 0x400243a108401004000000000000000000) :=
  (br 79 (br 92 (br 102 (k 6 17 0x14f49c971cc7f0fe47ae691caca747c7a8c61d64632a5a92a6c9aaa24525cee90846d8d85b2af2aca9a1a93611a498f248a9335485ea494cafd5545e4754da72aac3d310c98f9ea6c9430b) (br 126 (br 77 (k 5 18 0x178a962aaa4a36a0a32a3647a5a8b1ec5d24c7f264af18491) (k 7 19 0x12f2460dce64b932219a5534d4c32bc4e864a7535304af1b47f928219ae53c946b20c7f4e54a4b85798335275592b260a6a9c8d64ba963e770d264932a6a2aaca5a11e6a64d354bc7b8f81d5647b4b535535ae5960aaa994929154d465459262e8e23c8fe9087f4b8fbbc8e28b10c7f174772bcc324c8329c8f468154c9223096211e69564992c53af5)) (br 122 (br 78 (k 6 15 0xfb1b4a73391f4155d1556495a7e5d1d48f20ca53894ea98591751a96d44b12b65392e96c9d0523f0b) (k 7 21 0x299a9375d42d6d1e48f083a8a4e8f9f6539163ed1e54536545826d0479f6a54449b244993692622c7f29c36a6cc1284910e49996a427524b235acc9634c324d164b9223ca0ab09b2ac8a8bed27414c99695130ca51e4ab244972bc25e49d45234fdf63b88a3ed4e41b666a2f34151e42b2864aa292a8eb69b43d245854862a1cd1e8d)) (k 7 19 0x1d41150632a64b14c4c90af7da128d29e6bc9d0b29e0da9b35d8d19d1f1b33521f275b54f458e25450f49d2e1b4fb6088322c8f11d1f29cd73ed3a11ab0c451f1c50952e56a491e539af5108b4ae2297c9cfb088a972f959b2b6a3e4794e6bcd44bcda9b8aa16a5023e2a7d2c4a79a9824d88f20d790d923e5692cd56d594a726c059754f2ba92a951a85823cd717d5395a9e53a47275753b05)))) (br 97 (br 102 (k 6 18 0x524854bccafd2656d2855b4d4792ac4b6323ba36b19a67a90a53c754d69eaabd51b24549294c1464937e82adeac9cd4a54e52149d1b85a62a71ea528d28914b48d4a4c92eb19ea2fa6a69cac7f) (br 126 (k 6 18 0x1654fc43194831651911692a3693d25234ecf54669e49a6ab09063d48f24d1953a945d29e02a3555) (br 96 (k 6 19 0x17729c834ed398c9028da92c690ab08fefb42d275454f0094794252aa285aca11d0b53c14088ba44a3a428a7858fef5) (k 7 19 0x4851a3aa3285a768ea56f50324d4f5544d34665611325525352151b1b48d20d1523df6524fb2255d1dc8d3d51d1cd1953a16a514e959463ea64232a5888448e269a952725caf0e35d2249746c8f2048549d193d52d88a854d95a0a122a125d110f242a36234f51f4792151d46512a4a2a3691ea57d81d11b1ea92b091e44956adaa2fb53d05424f54654ed5)))) (br 87 (br 77 (k 7 15 0x16cf52255134d05454832daf2429ea87a1641adaada348ea0a40a4a5e5054ad5b46a92c111aa11ec9906bd450f22d06a98fe359fa8d8ae4cac41ac7f54c913ea5a2d9022f9161027d4148d3d54d4e51d50932d5) (br 107 (k 7 18 0x16b3faa6499922ca1258a5a959127d304849aa1a8ee3d8e29d2641eab1204893ea3a47d4f52c5b4ac815cdaa0fa8352c7f5cca346d1d52933351355b60aad81f84a368d0414ac93848b6b9c643291223ea4a0e5ea9ae6a788953d468d851a0c8954d828c932fd) (k 7 22 0x3f5f6a5a326c8ab5193a5b5a65f29400cfd5192e198ba6b4142da0a848f6771fa8893a1e91a2d8a56c892849623d8c24bc5f4b53f4594ad3164814d5314e52d43cc14648d4ec8b475092c47b958817d92e83232468a5234b12051d465063f90a03bc54fa8cb554d4b5095cc8d53cfb69869a952117d494bd6585a0aa1))) (br 88 (br 83 (k 7 13 0x22c911cc9b0d98ca364dc7489015beda6889aead806a2296a128b8ca4e87b542953f46c5f554835752d6993705122429421c93f4b50f49e32889368b51c853e8a5535534a4672152751e3af5048d1647a3a48a247b1ccc18f8918c1215071f555ea9134d5d3054b475654e433982a51646d55632fd) (br 126 (k 6 19 0x68c6b205123a8da609a71f3ec9d26d351ea4eaba368054bcc123d4a2f8173ea2d4b55c69a46731b54728c7a9168527e9d8f89baa92e83) (br 78 (k 5 12 0x20a848ca8ca0d2b47cab20a1663a97a931f41616889f60726b8e68317e3291a3cd3) (br 122 (k 7 18 0x32a8d0b1cca1051c648116d7f48d129391e226da1ce1607293aaa8ea568b51d425f11e97ad6918be518e42b8c9823a90a3044266ac9a4693a2cc60396ba8d933ec45cbd3f51d233f847a5e8b28d731ce164ba0c3fa4e9d94a9faa2b698225293a5e9f98cc147aba859f74903b39ac62fa46b6a3a05d7f5ac26a57418c6a99742ea652323c5f45869205829b) (br 130 (k 6 14 0x4b54d5cd6f9aaba6b8fe4ba5e36d3c48a6cd308f19ca11b4fa49daa16131cd4a154c8134d0a34e3b2b) (k 7 16 0xd307d4d85693aae479466b92e42a0d0b1425186d194894d4a323da54654d1470b43c2865e47bed066bc74812d94a47a76449060bc3719c6b48d6d458fe518fa4b88f25c811fd0a34c41a46968be2d90aa125c9113f3186e8f1cc2d942528da3ea3a418fe9b7d87d34cfb26ca10831fd12a48458d63dd8d364794228d35364fabcd7418ab6b999d959ae8c9432d8887f28d2349e1ed5)))))) (br 106 (k 0 0 0x0) (br 108 (k 0 0 0x0) (br 96 (br 83 (k 7 16 0x47426d19968e224d474d63af53f55d4a4076b5b4c773d4d28c8ea47d2d3d6461cd06a488310cd34c5194a5029d23aa6a5a2b31f5950f51d233f54d4b5493a9ea50936cd2828ca12a4a169aa7204351526ba9487aa8e3ba36389d55d10b4da32a391f298e8da3c8ea8ca0c810ac771cd1b19c4da329323dfa43c931a4751cc7723d9a1cc36a0d192047719d3aa5) (br 80 (k 6 15 0xa48837da4e3a90a66c950b0835fd1b56d477da4e85ca47552c75094b4368d747d2b51e3aaea129699af5034c945d4690a52a1705) (br 82 (k 7 20 0x4bc1c5eab0a323a8c68da12828b9a0a7a9c475105268584fd4b53ee6fd4251b41475398b2a932349d161257ea4cf54fd3948c751948b18d6346c85205f68f34c11e3ba6a8fa4e49bf4f54e509a4a929a9031f5354135c631fd192fafb59cadc74f543d0938a0a2463b8fea5bf51924c39214126fd216528cbed35414f592a6c0fe4dbd4854ed2327ea8a4aa4a7284c7d2b45919116429ea8ea6c7751df683) (k 7 14 0x48cc9235295851f215354147e9ea8f34ccd1cc2159a334fd43c77424fb46a6c7e9ea92a8e95846c150b47d3b1258fbf48152434bd41d91a49956cd4787ea0a98a25233d4cd495496b81a4ea64bd420a3506a3)))) (k 6 18 0x1f48bd47734c9720c6ba254f1f4430dc29479f6338e63f85d1cc7d4191d10d2d4d8ee26da6850889fa859ea735447f1e45f4d83d622911a4a3478eecd0fb7ea16829ae888ce9d)))))))) (br 64 (br 102 (br 80 (k 4 11 0x14e5a6c9a62f912948ee7dcad373d50b) (br 85 (k 7 24 0x96a3e909a6670a0a928f9dc8fd3df69493585ce531135495f6988052dc7d48a668f9ea0fda0914211a59262a3d0f1fa3a98a7d91e9ca3ea7a5a52a229754d1b52d3f23c7f2143711ca54d53347c0abecd353d2d4465e43c914691f858f69b0d24ca1ea787aca5114e5350293ba2291a764791651c949fd3c91cc56ed7) (br 97 (k 5 16 0x4d48b0d988c9d233153b95a729b8ea7d88d7ea3d472241c419523114c5373f4f5479a685a8c5f) (br 98 (k 6 13 0x6722cfda09223aa6afb25e46a9e3b8f699a161da6c6b23c3b1ac6754d22a3a56858ee4b9a64da1ea5) (br 91 (k 7 19 0x24d291e5114e54f4cd353f4a518c34d3aad8ea459264ba723594a5189cbf5ae8905e6b8de2aa5299a5e498ee4484cdae8b224751dd4a4692e3da3c015224ba9a3daa65b4fc8f1d47b1dc8924dfa918e2282a494a88a4f2513f58d2728e4ab98f35b87a721de9e24d7328d2398a5a24ac9165655251148c911d54f294d54e5354b5f63d6169b) (k 6 19 0x8fb5c671c49d43d0b1d47334c4d192a08b2448e2a4c954d4d4a551c757ea56878274da6296a16a3)))))) (br 98 (br 149 (br 88 (k 6 17 0x175494d8fe3391e9191a61a52f51ea87a0aaf1366d4ed1f13745aae3f92e4891a9a8dac2ab28f94f1751f2bc9743e93152141fd2259d364ba32ada732d) (k 7 20 0x22c9b2743e91a608fe3c93a7712f0b48d4b9824e8a6a0d4923d36a9986f534c479fe9ca1e609a64ecec8ac7c48a725ed4f7d9febda5a8c9dc7f619124e809a7749465674bda68fa1ead91649830c9a3290a6aab6bd926911c4892945d358dea9e4eaf6290ecd34d844c951f5255b1ea6aa7682c3c92ce52d45506af)) (br 135 (k 7 17 0xf5294b12dca4a7ebfd4d7315e488fe9324a57a52559268351d3f245395b54126d732e7492164a505ea589494ee2afb090d6dea3baa68d8c12148da35191f526a70a71dc9d4994a58897a329724ca741cdcb58968a91b23) (br 100 (br 87 (k 6 14 0x3f55352e9e8fa6c19e3e27692448e298a0ad34dc7aa9298a4a9c91282a4c8a9eb5d52559505352252d4e56b8f8b12353b2256b7da6e83) (k 7 23 0x25a3b9261b8868a9f6829224b516979ea1da6c4d1c48f29e9742d334dc6b0348ee9d34c933d53611c895b4f53fd4125d351a70b8f8774181064a8f8d2ad912a7a2a9d4d4f5215f6ab08b25c91a6d5334e9e1394589a4b8eafd23424cb46d50535215494563e2928fa6cab1346d215f610669a466eb1)) (br 156 (br 130 (k 5 10 0x1364ba5b49305a911b312bd591a64d8c69691f4f0a724c8f3b953a792f37) (br 152 (k 0 0 0x0) (br 133 (k 6 15 0x2bd7f4ed49505591c5295b4fd2ba908ea488fa9da5ea495969dcd7f0be892449b52c53d3d497ea32a09ab1f0ee6aadb37) (k 7 16 0x4f94a33354dd49a7912b995ea998655a9a5b94e1dc899ba768ca932d09d9b6fa8c95eb28aa23f29354974d491466ba4286d2148b246da96c9464533b3857a9485244a3ca54b23e4a13638bed3323e92ac8272ac831ed2152d2f51c04e8b2447725cafb2ab238a940cf594595e4b94e42ac63e24aaf4b53b51c8f29d190a769a4b1f5269e0ff4f24c891d4834bc52c666efd)))) (br 163 (br 143 (k 6 12 0x5044b9a6ab1ecb12441e491274692acc119d063da9cb14b5214c535564f54550629da6a0abc16c7b3066a4eab23ee823aa2a93) (k 7 20 0x3babcb12dc829fa2667e99c975aee657962215352c4c37aa967ea4e9499c93a0d3f46d212749117c6f1ad4b2beb63d860ab6832146b1a4af34cc31ed1b9b8056f51dccec310ad348cc1274911acaf1ee9ea710649ae6ab8a655afa698ceaca36122b109d59e825890aab1aa9193a69a9e5a2aca72dd4d5f48552d379495b14ca54ec7b1fc93122b7236ab9a8618ea4894aa5a6b7320cb8a264afb)) (br 72 (br 184 (br 167 (k 6 13 0x4bd4904796d167d92f6306b26c855894a1363490d4e4bc8d36bf8fa8ca6e939164e9aa5288b1a53749d5d3554e82b4c3b91e4581f4dd491dd4ec3) (k 7 16 0x24d4e4790a3ba3e4d92f351bc7f4ec4db4d531362a9a63392e6190a09a8324c6b1a46723cc3538ee14e8311ac334d4a4e8675253b4dd6e470b3a9d534fcb72c49b1fdfa465379291a4fe0a59d6d3d4b79ad94b2a3e42a5247e96a48faac93747c855893a61aa723)) (k 6 15 0x14d91aca7ed2491acaaccdd0511f31137252fb4f05f4d88e6755d7b4dd3b12c8f195062dd2619d869294b19cc325ca74dcff3ed052dcf5a7d6c4ee3e989295e5599ba4b2f)) (k 7 15 0x2c4af2ce7f9826aaca9aa62928ee91a9d3b0779fa5aa0a9694a6a2747522c55ced3555e9227465ad92efb00e75274672bcab1ec8f9fa5ec99295652f48cab23e9615e3ae14ab23e921f4a54bc7c5792e498c156d4f37))))))) (br 106 (br 97 (k 6 17 0x25d0648a32a728c790b2a2a3ea37354b9a623632428774881c4cf2b20d3f1063ea2c851fc41a451e19c771fca720d12a534c791c48f56e22b2a6e8c91a9c9f64b50a449ea3aa16a1) (br 87 (k 7 18 0x853da3e35a5a95a849125c9d12f6b8be95a724ba6c2323b1adaea496e8585142d474b4912346753892cad3529d310c40b4e4a135d3652a8c3b942959394aca14db4c5ce32a0a8ea4aba9a9a632897a753696845a6d4734d194ad35184ba295371e45fa6afa9fa5e9db1a2ea4aaba3e96c652b0a758a6292a563ca6e7283) (br 76 (k 0 0 0x0) (br 88 (br 150 (k 6 17 0x5ba6c674dc8b28c7b34c9729c5266a9da22835041950648d1c7f49d190a7b69463493648ce45048354cc69ba72a49a64b8a126a4f2b) (br 78 (k 5 14 0x56e12a7a569392e699f68aa3e9b1ae87a851114d4d9eaa0a6e6ba0c85a1319) (br 166 (k 7 17 0x14a848d3393d55b51c7ac3c65272a153d2b35c1d47b45b4c674546514d6318d2b35d3542461518458dea31ec5b1551e1ea8b4ad3356c5b154734d820deaada726ca3c7a906a734c9b489f4a4a1e4d9ae9d8ca6d) (k 7 19 0x45cd5490b69136505284a38be2322f9f735415066b9224fd366d3d4189ae87906958ca4451212b20d1e53a73352854714ed335da645aa68da7e99912399ae368d218a7250a6d0f3e8fe2564d96ea7a447f1069734d3736439a17492850f4e4bb5d)))) (k 7 22 0x6b922388823ba9c891e49728c9b11ac4a423ca0a8a8f6774dd5b4eca34cc8b6b828d1910d234ccd717d49398f6298ee6f22d4e7d8c64bd214cd6328ca4adeada4a93a2a90a66d74652d3ec974d9a69d23c878be3a9ae47888b5c7519c534e46b18c6f4b5464b8aa35d36a1))))) (br 100 (br 78 (k 7 16 0x4954f7e8fe46a3e4195e7722d272c43b9f4a34ac5b4694bc915247d928eaa6a664aca4a62fb20cfd4bd332930b4b62a029304d25b8ee42874932bdb520c499f45bc960a9b0b6a3f215a5055764a98a5289) (br 130 (k 5 16 0xfa429faa4a2a69aac23d222a9367d1966ab690a69ad236a727eac444abcb7) (br 138 (k 6 15 0x4b946f508d95a3e9b35c551955d7a8d236ac4992145b52d525314d92695abc11d0a3b9a69a8e241a16ab) (br 146 (k 6 14 0x8791a9318d4f28dfa28d0a95af2af23c7504d48a7d28c8547c697ea9eab49c3d469094892bd2d4d8fe4b91e35946114eab7) (k 7 18 0x1f647912162579324ba4649a5f1f53d2d1dd373e8afa4cd56d30a55a6e58a1441a449b4ad49214d75892e4993235c9b3ed475baba4cd493ed5d53d6d5595e15e7d6448d5b46d63512126af25c8b4cc175fa29936a4ac52723ea79464792e93a6695a342d962baa569ba146d9488d5355357533989592ac9b2256d5044dd265af5))))) (br 96 (br 126 (k 7 19 0x9a44b6b4153505564b128cc3539d4a5234650ca28dea49935b7a1699a3eab8cec4916f5126775395e2e97326b4952d411ed2f56d054946128d3624ca31a4a52c68e2745b2c5351d4f544a0d190891d5334e8ca24c9abd51947d4612553506f54a48926d4f46493414795388d04b3541559524f55788f24a7aa6d1f2bc7729c2ba3e97a323b95e34a7646a0d4ad7) (br 130 (k 6 22 0x29e1693aa691a6628e569a8c258d349b51c772bc935948917435c8349833cd49b42d5e58a344da14539369599d4ae82ae9275064aa69a649a7417caf95a4a5ba72a3a6e10a69d1d3323d4f2d) (k 7 21 0x10f2726bc654149c8514f3547c9ba929d91e2ea164da3e99a5629c773ecab4fc9b4bc5d8798691a5649d3495d74898c89d5955356d3358d575355d98841c3c8f4ac7d49cc35e541928550af3e94691b5c306b99f6bb2b1af331130b47d47594859a9192b73529d4714eb749e5af5))) (br 88 (br 126 (k 7 18 0x832455327406f51d5d25d154b54e97bd5224dd3d3912fa7946baa8e4db3a12328ee2a7a79069da5e91225692d3479a9655b55951e5a1712ac535654f3506316d3b23c6b25d0657a9e48a9414d0648db42dac8d3d4ebfa167226e2b1f069a768b5b52d1b50545423d1c972bc9d418b1d3c7f48965414af2149153e733723e9994e5793a4d9062769b95ea59ca5b19) (br 130 (k 7 16 0x29b3554d6548d2f5749d4b46b8914e55d4bcd7a78fe53cd74d8ca2674d5b47f7aa5a5b4d74290b35d334ed24b7db5ae41a663aa1622e2a4886d42c7fa4a9ed925c892bd952453314ea7aa70b596725cca323c6508e53b64752c74948c6d9a84f968d71d50f4e50a4ecdcad90657a727f5348d5bc7b4dcd925caf524ab91a9bace9ccb46cc8e6a42851d352d4e54154e4e06da72b) (br 156 (k 0 0 0x0) (br 150 (k 6 16 0x26d2b4dd27282ac90ac8a9d474eca122559b693abfa925b8b756d1f23d363fa4e8c9594d54756d815054949e56f5) (br 78 (k 6 16 0x10f16d4469295a4e8f95d5b63235e529b266b29469da4646ab6948eaa11ae99a3e8894a9b1d52b34c6bc9d0f42e922929b49c8d42d0635e6f151ae4da5e49e574d) (br 122 (br 174 (k 6 16 0xa4a3d0f1ccaf29d4725685a8e998b7cdd3f26cfb4be326326cfb47d332254f59c478de9ba772b35d479a963a49f4972dc7f) (br 182 (k 6 13 0x1751064dc552955d27518e6146d73f9f6535168c92e0d633a9c5926a9b4ed151fd228d1ae7da7e9d91650a2a85) (k 7 21 0x6b9173520d752151543d4b61d239a9f6a3a5687a6e5788f4da66948fe4b96e93858d4b61c7f2dcaf8891a7da1e4ae338d53d3f29e3fb0257ab661a5e51d5348c7fc69429da6709297371e8d743d11564c351d414a53314e99ef4aa20cada527d0ca95a9f2758c9ba530b25c88a128ca6d472dc7f0d717d5930d2349c9b4ae32a3ac694a36ea11e8d1cd2f54d0b29c8326c4bcad330fea7a66c3c9e2b4d))) (k 5 13 0x146659aa3e9b9a66c88343d163995e8594e7d24432a345ccd7596927d9229ba176d))))))) (k 7 18 0x10687a0a8d2653534c8c9429c91285a6a178ee232d72250653a4aa524c419197aa16829a69d1b4d3414a15952f1dd0b19499a3d4a448ba2843993f22dae9aa43374648f2445946a5a1cd055cd337aa0a3c91a3d9162c946999a6a70a792a6669a32888c6894b4752853ab721418c831fdf69586d4647d46d274564a859127f82254a97cd4a11f519164a342deac3))))))) (br 59 (br 92 (br 149 (br 102 (k 5 17 0x4bea29da8eb9a661e66b114c54153d392353754cc534d0f) (br 105 (k 5 12 0x8d2453b5447f1a51508d82a4a9b44434826a67572931b15c8dd048b82a746728499) (br 154 (k 7 18 0x25cff4452d304c9415151fc4cd4b47d3b4547f35cc9468de41a6e1fc71455863e992a08c946a5d3b09b4b90637a2cd70de9baa2c1ae9514554f4e54b35cc14be9a5351f45646a507126c251d5235290a3e91a8aa6425d1a45a223e99237932af) (br 98 (k 7 16 0x6912f2c8d2479828d1ea429743129a6d37a46488f63391e4d9069992e4ba9e4d965312447b19c8323d1a29298936a6a6705564ba2670543c5d4bd929d30c12f3950523235475353382887aa2a6d24971b54155d3b92a3e5456146d0542491d24678aa94a9a1e21539504311a47941a2aaf) (k 7 21 0x25f151754f46d2d4c5392227faa691a8260916a7a72468723d93222d746d4954f1d52330c529f448e1e8d61452d24af54e2a1fe5a53cc303d9753aa798699c45530b3411d425cd91c4c152d34c90378aa128d11b2d7ad442c91b05))))) (br 107 (k 7 13 0x4961ea52148d4d5312bd2d42413a9308b23294635b892a355d2952d48e6aa9c151f08faac7928622cd1974fd5509149d2ec624e768d8e6083654eea6a785d2154d4553513a8ac142748b49a36a796e359569ca96927369c631ac3f52d472bc7b64d2f53e3efd) (br 143 (br 136 (k 5 8 0x9d33499a7ea0a6c7d13b66ae2d358d9a52a8e9d8f6a0a2b35) (br 133 (k 5 11 0x34c992c7712ad2f20dfa3a94a66cd49d1514fd831ce6af5) (br 132 (k 4 8 0xae95ea4932a8d04d324539) (br 160 (k 3 5 0x4b55d5eccd4e547) (br 127 (k 5 10 0x4dc94ab9da66aba72a54c4cd564991ec295063a98a6099aa781d5568d264a560e8e3152335) (k 7 19 0x36b25615953348491029c8b468f249922a791f630674858d24591586e2acce4377631c6e6a7ace9b9824bd1e6aa486f26a26a4a9087913521275791b6e223c7a8d2acaf275211549792aba668caac8da46951485498a9ea6926aa5a429ca76a4b2ea7cbd92575214bd4964c5ed16928baa78c691b2497182a4a42c9a6a4292f470834590b3952bf475)))))) (br 155 (br 135 (k 6 14 0xa8ade85d0591175593245856fa0a6285a73053345c51bb9a5e7aac6a0c94cb9eab6acebba92d193b5365cc9dce9ab19638295f15) (br 100 (k 7 18 0x4bcd5214e4ff455412837f4150b01492d7131666918c6414cd49a821eb332153f85a3c13a9325dfab0ae282a172f34c4552d7e8ea85a8290ae27f8fd485253fd5d4ea0ab726a4bac2a493a90a72aa94dfa7aae262a8285a0a97906af) (br 72 (k 6 13 0x1f6e29791453d5e4b8d66194e508da9088c9759539237254cd79274cd486e28d065a49a6c699a36a429a9d47a99a90a4a555fab19fe918fd4b6b21d6e299) (k 7 14 0x8a89a52a429a98a931ac8529cd3334085826693a69d548a9faac8e63fa9a3f68e578b2a8363105a3ab3230664bbf4d31fa1650c15215053529c6d30c971a4993d81fb5164565485157ad8d0b97a0c25d4948c8f4b4b72850b11aaf2160a083052948f7e99b39)))) (br 167 (k 7 17 0x66aa285a2aab1acfd10d4b244a52856d9ca167a9fa8a93248a22c327411c97649227a9cc6f0454894aa091a8a9872313a8899a1b24c95e669824e99e8e4b9fa85885144cd234a98ea37a95595067224a8d1bc4b2650b15d1111ac31cd22a7153648ea488de275534e4e65251546d0542531698b79fa42a42bca224cdc488a0ac9506469b) (k 7 18 0x25c914456355d0f1d6aeb1acac9a469d3f5355343fa39263e96e6692219cea96a1e2ef051d4529a5214b4cd14673492341a673144932dc8d33ac65052d91aaea98ea488b1bf67287c942149d2dc8d43d0b82a4242e6a4c99b31)))))) (br 87 (br 97 (br 96 (k 3 3 0x22d05164fd) (br 98 (k 7 19 0x21682a96849fe988a29aa5a6a8fa911714e4ce1da8e419fe8d109468967e94c8546c7b05d25d4f4554a1299aa5aacce4f54551aa48a54ed351f4ff2252d4552242bec9c872448d22e848a2aa8cd53b2c648aa69d8faa5979395545d8dcdc2b8f2a58a23e87d1ec51424d53fc83489571f49125d1242894a4a7fa448920c794688d4165b2b) (k 6 14 0xac8faa38b225bd4694446720c911951a8ca4a12c83244fe47532a48c685a9446a42429228e9a68590b1c48d46d314dd19216834747b53b54fd))) (br 105 (k 7 20 0x3f44d4893a0fa8da44715349d6a89aa17394dd314244dd879aa4a968fe8da451526347468838281d3ed0554c6746d3795b1414d4e9d8f692a65112dcae8aa3498a55a724ba228e9f69291a319569dbf5530c57ec2d2b4c51d444a98c64daa28595705aba2a52cfb2651147505339055bb24d923e53ab28893296a56849f6a1) (br 65 (br 185 (k 6 17 0x14b03144e6bcec67528314c1284a73b469579326d0b2f7474fd393554b425412a24e942c4a830b4563eaaa62a496f95937570e24691218a324d93a9a89d214894fc9b29d55629fa3f5827b) (br 177 (k 7 19 0xfb2acd718c2e895a8e8fa72a562a6e5952d9a8a58e8a3a6a532acd74dc8b29d1a47c9d474c1234594d53729dfb9326d0b092cfd15625126a8c24d9224b94f354e549445318fa7618a7aa8288a2a9aa5a555253125cd97da57570aec458b4e4978faaa988896453b62c9b4e6562aafd185711124ea767e92eac8c2c5304a19ba172f0911848514cab3ec6926ca76292b6ca222349b42d42188a129d827b) (k 6 12 0xf5294a15b426afb18e4aa4aaf1d355154bcc9294ff4463f4b1098fa2a92a92cbcec285114d4f68e9826494a4d8c526c9d1168d4765f2b1929aaae978d25291690a62a4a770b))) (br 49 (k 6 20 0x9126e8596e2d8768da567fa45191a45362a1e889b2609ecab59c92a7250a5e8ea22122c5444f635c7c7e922469823fb5c88a56469fe4b8de5ba6a6288d609929b) (k 7 16 0x3ed2f9ba625ba8e46b24594ad19304674dd55bb96e35a1233a9e908de42a0aa15244291a4151b3f6da958851ed4753cfd1bcb79290f5cd314ad094148935885a4b5c2ad1a4493a42a3646e924b8d6968a4a2c9d95a8e3db149ca1eb3ae68da9eab8cea7))))) (br 91 (br 107 (br 146 (k 6 18 0x9b1ea878a13049d235392ac8bb194b9da4c6f0758c94a31849dfd4b525414e61eb3a9f5319246a5a7324cd954d4126c6f5c53b4e9325298235a6b23) (k 7 16 0x2a9b2649fa9d23505112a524464a9e91a524a4d95b5153551d54e624c59a99a22554d528509445234e5334d632529c48d265051d53508d56608f6218fe19d26a58c69197c6a8ab4bd214ed291bc82b247b364cd4e9821828b4bd53365052454a3554349)) (br 125 (br 105 (k 6 14 0x2e2d5324fd48a42b2a75354e479235494652d354914c51d6693a60a2aa7272448ba46982908daa1) (k 7 17 0x8a949d325472c2338d62ca249928419d129b8b6052a7a7266a6ca5489822451e631fca70cd46a226493653ce4f5225154444732522608ca478fe1923cb34914c9255253707947922469fcb2d1c991749499c8b4e91d50a4c1fd8aaca6214e4ea34631d47f29460cd23fa9ed54c522a38915093224aa4a2a98a749922535648c5295393d52d4c58323)) (br 155 (br 80 (k 5 10 0xd94e91a8aa4c6b1e4d311d698de358fe91b54990f2a5) (br 82 (k 6 11 0x2247551c1fa90a442f45c8c4b2166caab33999123c84b53aa229685a9d3b8794b9fa1260a467307663) (k 7 16 0x12243d268d34c6f1e53342c66ae7394fc5b3d52353cd54b43b488f6c50f2c11cc52e4a879b26a8f222e0a849ea37860adeaaa769099b1d244d548c14ce645ade9fa46318dec94792334c7b1bd0f1e47353896c143b246c911694c3cd518d8a9d21e7fa6a24c8d34d0b1a6891bc7923d3366a2a918149cc1cd2d6691a3f93a99a252317cd32459299))) (br 135 (k 0 0 0x0) (br 167 (k 7 15 0x24a98a0ac94e5631ec8b284752ac6f09164a2a6ac8d6f0c13a90b9c8de30549365a61a7391b45b398731e5493146b9198b3f52d34c4b42cd552c1a4f566a2a829aa7348a9c48cd54b52294c9531414914550b64a5e60a72a9ade5094a9b) (k 6 15 0x224a12945b2749b07a5094a468b64ea66398f2a4d1c334fd46912498e66998250ce4b634aba509a6669fa4e91a859ea26662555398ca5a9100e9cca54e525a9ac6464d999942335271d)))))) (br 83 (br 96 (k 7 22 0x23afd1e52d3d4c520c699679aa9efd3344d164ab074851f4695c4d34498a50a9a4e9d45111d4dc8343d3a7aa6a4d98a499430511d46c7519c2b08e91431415354cc1d48cfd33a36ab11d38852369cc7d498694e891a7e99a6a2da6e3c9068fb151d3f5161263ea5287a3f571cd1b53d3623a849eb3543d052750aa5) (br 98 (br 72 (k 7 21 0x8488542cf54249d4ceae8d08330d53abb5461c144ea941f85be46a5a1757a79f69b9ea878ea3349e459268fa5ac99a426a949fb57b8a1f190768fca5055dd61425594c52d2152147d35354a54650b1ae727f84b295191a4ffa799c9baaea7a5b1b) (k 7 20 0x19c85a1e7e8aa378e4cd3f5091bd1f4954f38a6e6a8d6970f47d0531e46b34a2c9b066d3d331adb3338cd3ed1b415253552d11669093425a682a624c6429f94a3599c4fd3545a162daae4b9d67224d194c5234fd37878f61a5068d1848da1e918fa37a660312ae467119d064d8f669a744e50f468aaaa8963799a1862f897350f48334cd53a9fa43c673c8f685)) (br 102 (k 7 21 0x1122c90a559b238a9634a9250c95214b52953d310a09ab254650b5653146a92aa919544fd53d0b52a53394dc226aa9b9fa7a8d3428da3f51a3f54aa49d499a6226489285197d91b9bc74929b2a4a42529fe2523adc5337e88938a1698a5a4d5673fd31485253f53324d374b4fb8ca44294914a4ce1f8a63da3650a9e8ca6711) (k 6 14 0x14f10afb53da62151a8c8d32354285a221a5355254f42d2d3fd1148b54791b3050cea7a724686948942448fa8ea32123355447d4651d525b23aa94fd)))) (br 80 (k 7 17 0x11e41aa28d25c5548b22a6e90a67194248e8e2a8a7ea5a120bd74759bb0a90a9241c2c19a7dab2a38eaa599e9eab34c47e3a535eaa9a46a7a0ab899a7d8ea8fabb255f41d5652d3d408a96b5e4a998ba0e92d0bc8353e6f05a884acba9ca3e3ea6f1d4b4651d47dbd52310692a9e91a667a986b2a6eaea9632224751950969a92c1) (br 97 (br 82 (br 65 (k 6 13 0x2132b4550b464fb484753f47911a7e8551fc4d144fd194ceb2a440ba82cdd2515c8d34a423c9fa8b07f8e88ecbc539b85a39862909f646a24c1) (br 68 (k 5 10 0x76cd424389e42f2149105c3d484c52466e92a2c7516cab) (br 71 (k 7 21 0x334334e260a524d5f614ce4d94dc990c19a8a22648b25d37424758c98a428a8b3505424c521497388fb42533414f54ed153651b2b5b48c9eaa695642a6ac12649759e4a9fa66bf9169bada85a2a0452b6cc743167691aaea493294a227da4a34a323ed9a14955d1148c8645a72148e68e9b4fb289fa4cd21584850bd1b144fd1fc691546d4252e91) (k 6 18 0x24afb4dcab16d0b09a99c795450b3f5094dce2970f57142d7361d613389e2a8f23fa12388b68ca6e21290a72949c526b2a44349222d9563a8ce8b)))) (k 5 8 0x20a1da173926523455111c51ab6a651e449b2a490622582fb)) (br 108 (k 0 0 0x0) (br 96 (br 85 (k 7 16 0x3ab14851f4891cc9b4cd23324e31d928ce91a8e6291a3a906968b1c952320d475866a05e92fd23b090b223e4548c7f1cc9b18a592164a164a5235060837ea953921692fb414b29f691a3e8cafea98e620ac94d9a74f) (br 77 (k 6 15 0x424fb1b53546c47d2b41535214f564a32369ae8798b2535d1f4bd1b4cdfaaaa56879ea9aa7262a134909ac8c7e8e856978c683) (k 7 21 0x92a9291a6e7e9447d1bc754e43ec753146f14c5504c2b0a4da12b3a8967d944fe4682293ab2d74411544d5246d4252314d0533a3c3f4e22e8de46a3ea48fa26b5c8e9e428aa2c916d33554554751b2746d48ce284a0a7a851268ca3e9cc8504b629fa3993b1ccfb48c6f47a2c46a3a34a5e83))) (br 98 (br 85 (br 167 (k 6 15 0x1a75769d4b4ed734bc6493aa392e4b9c45f27437324c63f912b9bed2510a9b5fc8f07dd04d354d9323) (k 7 14 0x23c95594646f2156113b4925c38a92274971bea6648fe6303f9c479528b20d325468ea6488b44a4c34a7725534fd48672b08f26493a8cc8c4b6ae8ca523391a097935ed16498f6278fe97a0c24cd3276aea4af63da76bfa461c549494694b5094ccfd0424ba1244a96722668b4fc4fd16a5a8e4ba2438a5ea3a96919f64da14a08d285a5e9d6484b12d97a42a4b4e99a468b235351ed071f)) (br 77 (k 3 5 0xb8ec930f28353ccd) (br 65 (k 5 15 0x1094548d4152929a6e713244e48a32a469158c631465691a668fae67eaca43daa85a5c692248b) (k 7 18 0x991a0a85a5e34912298ce8b25c4798c710b49d1b431338aa458de4b8ca2e9123c84725c8d1e4652469d38837a9271225394d4cd235190a89c52e464475c52f1bd22449160b5234ed414ec9656334424ce9113c9722c64a72489123a9164bc963e1e47f2246f1448d25c7509634aa64e50525c9d54e5e3a8de719b86f324512251e93)))) (k 7 15 0xe2698be4193a52d5c5453b52dfa85cbc64d577e8c6388fefb41413b25296acabaa3c7d615cc326734e8e266d25fa24b2f4ed4f5266a31a46d703e90a3aa659a4b9062e8ae291bc6918c7d05c790ec5f24d3a3fa6c11685937333ed3f2254a4c8fe12f41919268f)))))))))) (br 107 (br 92 (k 7 19 0x13b4bd314251f595114d402d494e8de3194a22b37555494e66a93aa6b6c148a8b9c546fae90aaa8da4c849dcd2f5566a9089a93a5325aaea7e9cc1445535b28faa9a72a54be921952f8fbf43f4654b531b9b34b29fa9aa7eb1907253350a50a3e578da46a12359fa9b9375ed1f454e693a76c18fe3784ebf4ab33509a9d3c26aa29a95e4c91e9999b2b) (br 96 (k 7 16 0x7aa749b24c7920caf1f54949428e6a4e8da349265ba34a734a52634ccfa46aa62e8f2379364ed514655d4192653a942d9d43d4831bca116c934e95e1bd5126c832dd31468a8936f5234a124d4a1c50a2bd2d1ec7324c892166b05046cd4b72860aa4c2416662958fa8c893c75094655158c2154d2ccc5ea1276556d1992a930f) (br 87 (k 7 21 0x24c637ea223f94628d2f418aaa51842a6498ba8f9073752a222fa246f264712e2a4a429aa5688a4a30a0a37a150f1fb1526c1c8fe879464d8de428c28a9068d2dc52a32468de488b28490a4d9329a96ed512f5291a0fb512452b82a228aa6a5b932d9) (k 7 19 0x8aa5a94a72a0a7ea980e9f4834bc715069290bf53158d73aaa7e9da368899a47ada82a9294a628acd52553c82912498ea2d91e3793299a6a8a814d1e51a0a9d1e4891c48d24d92888519268916ca72344c9129b14e4da764c8df112759a848263090c6a648a6651912a72e69b23c9696d3b0de2db34796a8269fa4da22891b28f1b2a729288912ad91a8e8caaaa6f3352adca1)))) (br 83 (br 135 (k 7 17 0x292934c48358c55a0c73425619fa364994624cb94166214b651ce9258a9b5b2fe51ad6aca176721642c7b46d725191258d8258854d1ab92c4a3304d5274895b80eac4d51652149493274c18c84a51a932745712c9720ca546d8b37272a6a9288a823dc9c92a926caca58a2b23) (br 142 (k 7 20 0x13a41a129c9d4a149d05144851ea3da6e55c2c465095c50b28c83575129cac33506785a6a93a0a7da367ea9565119bfa624e94693a7e82b4c9b23eac942b291a69a0a8a86d46c8f19c752254a7a8b1c7d192e67b28d3734cd9454fb46e6ab19c94a84896859ea48946198e23d836398f24493354cd93d55623526365a67dadc10ab11e546258f64994aaf) (br 156 (br 130 (k 6 21 0x33b332252758559183312c5fa36a9a99ade38aa2509223e912499b26a96e9695e6098b372d67f9fa42a6a5ba5a46c8d6c9825095f4f) (k 7 22 0xb7292a0a6a38a629b852a5a9a96e9b1ec934dd197da9e53e16c5364529824b972504894d5377da66285654de1694b34535214c5255948533561a491a8c912424c5334919681fac4854c5256c8ff4b55d5088357b541f6a7a0c6d48537245191f63e4ba4635926a095ea51ec712158a5454d295a11a47b5c91253c14b9d4d497a8885a94971d537ac8a3a7c7d550bfadb595963e9ba1451abd62fd)) (br 65 (br 170 (k 6 16 0x27e9d4b4d546489444ff25a2898a8528cd5224913ee6a465fe14e22b1284af0621e58a4dbd4d52c519444a119cda428914e95e44a9409a6723d2d999127da22ab) (k 7 19 0x162509fa8fc8c9b35549444732bc891153f4fb49537528a5588589d4ada6ea54c515536f64e8f55290a2c8d35888248bf52d26a8d276ca6a9fe8886cd453353521505315251113747c977ab14a0aa25092e6ca2a6aa5aa4a22a69f6b1135628e2c1918a4983230cd0b090a95fa85a5298dad114d4af28d361d4a5444d9354554c49d44d8d27)) (br 72 (br 87 (k 4 12 0x2da0a34a3e93224b1284d5444a54fcfb) (br 92 (k 5 10 0x3d52d46d1524c3a8a3050af113f455ac43886b1e4714cdea98a345ba36888ae9b) (k 7 17 0x469a644b54348ea44a6698a32a991a4d9f685b34368f23aa1246a9425a69444da558fa6c896c8d5d26d0b2dc732aca37a8339f4a32dcd31b469565fa0ea5b1448952a1233a2b354b55d46cd93ecb71b4ff2950546ac4a12465ba4e4dade35aaa5c4fd41589b8a2a90a3298c8c6712d554cdea54d5b414fb48e5a1a73f4c5094552d56d374cd498f9370d69ad95490d28c9fa96a3693c8d1f3ed26c5))) (k 7 22 0x314fd1b54d4644dea61999a55a3298a427ea6a4b83f7ea9a9fade3dcd5054dd15484d55fca5276667d946f5172608ab58a6a6299a7ed245b8b596eb19a68d98a51ac4c12e66a669fea99128a93a1567dadd27315214dcf556c855ac89335ab2d0265c98a8a8d24ba0aa6aa68c94a9326aada5a4e91311)))))) (br 77 (br 91 (br 125 (k 6 17 0x4e43761c4f3d50f4752522491151cba1ebfacea0912a7a7214ce5af53d7f525213d515265292456d4765a2255f530d252922c394964a22b7a9f23) (k 7 16 0x23b3f535353f45318dea7fa5e4b88d57829b251d96d4d054443885e3a92e5cb0f63172fd354b14d4cd4450559ca5a4a328eccc0ea314952d37ace93a8cb18b118d6328d2714dea57a230f29292a32608caaa932668fd42494a4658a2a4ba7248daa52d24d23893519ad5264b14bca588891234713555f4f)) (br 87 (k 7 17 0x215152e4f5485255b4f564ab238a0a5c9828d284225fa95a6446ac47ebfcd525e0128d474d5284b14b8be324b18783f43d2b474f5284de6313f8f96343d0561d4917d0b65d6b2c71f3ee5e37a0cac81b5251f494de42ac63e91d1f5114550587906a3) (br 92 (br 71 (k 6 18 0x2b84e4eac539505214d43ab3451918e6ada66c903a9a4592464679075918da2b9bd2f42c64a5ca1) (br 141 (k 6 21 0x5982a42ae8fe389f6468a266b2535264b1295651d46f0594e8da66aca3a8de91c4488a470f244a1) (br 151 (k 6 16 0x4c5551fa4cce6bde6d654e4174ac1fece93a7eb794ab5b4d5353c0ecfd528b2a98534e89e7a9a46b144c51e592389394aca53d5654699a9706f872deb292da9a3efb14949515a9a730f) (k 7 24 0x20d4a58a6ab9aba8899a278de82cfc7f2929734d4d5552759d530915bd1149d65919823f8a169a723f4691c49d4c511334274bd3c27ec953506b2aaaa98bf5b43c4e890c7d2b56d4f1cd3157515468f58888d589320e46b1d5494554a32491594750eb1142d9a19258ab33f5354f2432d48d15193497edfc87a723fb2e2faca22aadcb53f5947f4469e5090653)))) (br 88 (br 65 (k 7 21 0x27e8f92ea49f6b197441199424c912348fa27a16308be311646d48c1fe828dab9d55712851199b064b67e87b2e27f351b4c51d49d2949726b39525158fdac426d688b069faf6556de85ac68788798e562c69ca5d494551d8f9a67dcbcbd8572748d1b5112844f1bc5f95a3ea3) (br 47 (k 6 15 0x23d6348ca316d111851f1a50f524698b6a30dc633d4fb23d2316cde39a3e9d26434cd22d8a631a3e6d2843191f28cf537a1e91a36298da399428d) (k 7 22 0x1cd5346cebcbca11eb0f28c257154fd2335551454f554c730dc529ca4e7f882424412ecb5113a8433050f174fb4bc5328cd33551114456ce63f8a69191e51bd4fa1a53907334cd541452359f4a30768794660d744947d6d5282912395a4f151aa1d9932d43c96a22aaa1e95c14a89f693a563ea465191ef54e89592e5295c731fc959bd0f3694349))) (br 136 (k 0 0 0x0) (br 76 (k 0 0 0x0) (br 72 (k 0 0 0x0) (br 96 (k 6 16 0x62a0a418f2693d4891f40c4fb3f48f928ba84a725758b09415193f4fb4951d23a9d23dea524f54150aa783995c6f5fca34bc8f0dd2b1b485c763ea50de1fc6f46d0552a926691ea1) (k 7 16 0x42d23bf85e7d92e29ace8346d3953d2523c20b5b4ad234e54f46cf215c8f0c6a09f6979a691b246d0a67aa0a8a8ba5fe470f0de95a46699fa8334d24449f63f455492b8da46ab295a829aa127aa164e4d309d33465094a5414552f4acf520cd31f))))))))) (br 125 (br 71 (br 57 (k 3 3 0x12eb12452f) (br 65 (k 6 21 0x324c69dafea4aaaf55467ec9a3297b06959193f52eb793956c275ec6348cfeb11c45526a2949d25d494bdfa3aaca9cae40c53f529429c90ac1) (k 7 24 0x1514d51f455192440f93a3789ab790aa8a569ca32b12aca116e3fa7e5590a50b55650a5648ca3c92e96a568ca7e448fa5093a55982530d6bd93ac38b2d3d113651554776c3aac5b19497474893547a9aa8ea9213a2a1ad2e2faa20bac49d14a8e90ac111d1acb94b82eb7b18a524467544cd274c11c43ab0eadadc7fc19428c98d2f))) (br 91 (k 7 17 0x2c56329a6a90a948d48cc924cab2743b494578d6348de4ea9271244698c64ea22498fd494ab2646b22b113d4af2c592528af25d252c4a59c849a4a31505311bcb187922b914a98a3a358ea6a93287aa2588e249463134b14d4711bc9148dea4dd8d18cd32749148e5a43ca588925578978d69ba46949fb354b44d244c15852689) (br 87 (k 7 20 0x27287a3b59224271f45ce4a7aada908ca9ba9e4ca628aa3a46b2453d928ea6e42912a53fc7eb1431195156492226a5ab28ba8c829a3292ce492cacd91fac943d153051a7aa224c89cb249112c5d1bcc152a3a00662b245d13511294971ed129308650a3a9c8ab0bc651c40f0cc4f5ed6525ca63787e8c91283) (br 80 (k 5 11 0x3734cf5565492951b1948529e9f92287a724ad3952ae4d50c65591ab1) (br 92 (k 7 17 0xcafd545651e4d33147d2350f0ceaaa1eb28b0b24994447b594be698de9d4e44681451a671d4d64e9153ea94a88f65898aa991a46d2da7951919259c88d879fa21e8a9faa526506972aa64a224694c5f47e6a3fa5e16547d799ca42adcb50f3258a4b64a25a913250f7aa2a1229ca36a497c7d4bdfa4554a17fb1ade3abd5314bd06ab) (k 7 19 0x4d46f1fd1f18c71082878ce648ea3d8cd2349d3889298d3b1bd2324c71448594ce3c89e8fa7e3a913634bd0641a5e8d9a5214d4931bc650fc6b25c8f8d2218fe359260ba36379e40ea2433a454ac50fd464751c43a906879ea2cb1485559a6c125e990648be8da3ec5298febf8f69784d5aa7a98a89295491ec8d4b93ab1)))))) (br 143 (br 53 (k 7 22 0x8f1397ea128a8e6854fc9157448951244851566a8ca728f25d4f7ea562689fcd5618e9378aa94d31b436a84509f54923433a829694248a5e23c912369e3e8973282c6a5284991c4551d5068f24c917a8f595ae4088418fa39518e29fa9e508c68a972af) (br 71 (br 133 (k 6 16 0x91182a52d2b11d4b953ec64c92efd64c73274575514251925d4141b26ddbd5375cc336c4cfc6541acedd8a6c9ae69b92e559471d) (br 98 (k 6 18 0x147512149d585214c5332452309faac91648ea575734e922918ca3aa9eacd9549529335254f979231069ba473921475465154b5595892e3dbf52b5041e86e4b8914553952c2535) (k 7 17 0x31906b98e67fae47b2c51d4544d5563d94644a3a712849d305090ceb990a4492e91a7e277734bd15083b98ab51048cd71252ae75b325392951d4cd153ed7497588caa7a926691d20d651cca8c8d4f525336087ad453f2a32d4947359491485395255b0df4f5cbf401a9e91aa29caca23b3f4ed514e4155fa3aa3a4ba95629aa2319))) (br 65 (br 87 (k 6 16 0x156fd09c974454a428fa46ac28ea2a7a93b1392e95a232f2d64bab69fdcc7a9fb831bc212b1e4d2b629428aa22a3) (k 7 17 0x18a849fe8a97264a228cae6ad8df6b018bd5111f5728a98a8c99c92898a4a9ad8ea288a328e9199ca832f5247e93a9c922368ce52c64f54c541495294b5354dd3b56d212151942dfb872929691a8489a3e8be4893c3799c27cac58c558a8e9294952d4e54950a8c04ea5629325087e8da85a94369fab11c4995ca3a97)) (k 7 19 0xfd475094cd39245111b52b19c7aac49919485364cd1628ea7292922a12b695a6a9c8f55596285ae405d5651a62246ab23498a8d9207d22c5112498ba4c855a5aa31752f2e59224e7284a223f63a50a56af)))) (br 65 (br 85 (k 0 0 0x0) (br 149 (br 87 (k 6 19 0x2f17c7f135b1b26c19748d4ed255254a4292250b225ca3a2953b4748544a732f018a94c91bd2d62a3a4491aa3) (br 81 (k 6 15 0x635d5355b4a4574548d4d49d22491912369d49d295391b4893fa2a42ac62474d4b5294548562905314854e4a556d1a8e9a6b11234b60a8491264a3a9aa52c1) (br 92 (k 6 15 0x939629ac54c510d3908f25e2a9a8867d18a4a26a7aa1e60a734d9190aa52641e98a9990a22a4e69a747aa5e8d) (br 80 (k 5 17 0x36491c6489235ea429a6a4a3a9c9fe6a8feb11bd25414bc9124ea52a8a92c1) (k 7 27 0x1154ccba94a9a93a8282a4a692453948c9d25d0f1e48907d17b3ed751d3646b3fa4e4892e2687d8ca941fe2a8ea129d3fc4bb54b7c1482ce496a0ab7c8c8503184a0a48a463aa4e9692e42b151e4651269ac43a9a662aba489fe22a9aafa92a46848da7f4652720a0b18aa0a5d69d4148dea8ca5292a6ac54748523a33a52998ae18a82b7a4e895283d5b2a51c5274cb0c2469ca0aa54a55147b048d))))) (br 87 (k 6 19 0x51ac56134ada3c8fd8e8facb9b2b9b263fa3235946a524262972649fa8d42c4550b1f8bec3038d8d3947519978a6449727ea5c6f) (br 81 (k 7 16 0x84a46909927ea528abd487c644f42c894e4c9554d94e4feb590a58d55475491a54236a1e14a428c51548d8a0c53948e32698a1858aea6a2692242bf51d17d231b50b44ac43fa728c8e2212f5465394b49d62a3a3251246a1623542c1) (br 80 (k 6 17 0x23ca522a9287a0a368fab1274ff48c4f1c47f2e27fa429ca5aaca0a4cae442a92968fa4eb0497a346f) (br 92 (k 6 15 0x10f8aa1290aaab2a948aa75252652d0b14ba76294d24c8ca97bf4c52466d21475274d94154a4ca169986d2752e61a1ef51228d) (br 96 (k 4 11 0xa4c15351f50b4749dbf48552a329ca5a8f) (k 7 23 0xd2b79fa9fc2c12ef59a93a8598c528d2308d66c8a63a8849fa35a5a9f85c5748d337aaaa7f0a58ea5e229aa4baa29cc649da5269245654d46d554178349fb632442e13bd5214cd4a8ca723c858a12909fa91a952e968e24e90ac510a8923452a3a8a9b296a162f9fe3d45898a5551d4846d7aa724e632a516299478535ea8ca3a2da948d215214e5494b65ec3)))))))) (br 71 (br 149 (br 98 (k 6 20 0x1829193a37a5242992a325d3316c5d0c318d2334912949828ca6a659ba4e33826bd48948cde193412da4a4b99aa51ec9ba2a29a764b5335ccb62eade26a4e3396f3792d4b90ab1) (k 7 22 0x1547f3366ea51e48ca848525d2713b52a127aa0a93b043a94930d055754d454c6b98f67aa46a4a5c1f2447d17d6f0f5919fe6a4e851cdc9716d334e54d48e3223a7fa7661d6e4eb11233f99a12e9190a3ea94cd1e66a29b334ec7d2764eb9)) (br 155 (br 80 (k 4 8 0x355863797260c2d6348d51) (br 81 (k 6 16 0x304b19fa9190ab1274cd2f69caaa6f12cc51e40d36f42539629b2318e29108ad25254e5217ea5a7f99ab798a2f8cb3b15d6b12d2318c6f334797a8c5429514e515858e2c9) (br 97 (k 6 17 0x474ea9724422c2cff4ed15485098e8eaa884558d8eb64c1544ca6290a10a751f4c54ba94cd2e479) (k 7 21 0x42c2e4b75283642a5a669ad6b554914fcc161c7b4bc5b9ea38a527e8a2848fa4285b21475589822957264a2aa8801c38d52c464ae4a54752e6304e64d752d54475315711eab293a39d25392c2d927319215626687ea0aa51c489464c56087e94ccd19164a4248bd57209d8e92262912669732d2c266a2ad91b339325195b82f334ec0a51bd625cd349d7a8d2669fa2947ea6a42ac47fa7499649aa5267323)))) (br 145 (k 6 15 0x48505455275bd25156b946cc34440e8d25598763355314b45268298a0a9aa2a252a8cb4891f493a74fd58b24a1) (k 7 21 0x29475264b142485ce4fd46442d2d6499a8dab6732841d5314946322471464599cab6c310b5298a3e90a969fe669498892d7a93f2721499ccd42c5d424a65bb1e05eb644846488239f94363319494b4712151542cd9444f52855b244cd19ac951aac294b7ad92e9796250a725b15b60d62e1a4a66982389566f)))) (k 7 18 0x91a945f2c4971c4c93344689e948fe33afe64923492253b1b45b19c48d0f22546978cef53354a4292e1924b4614e57f468daa34bc6716c8525a42a5d6238b148486730c8d34c6d294975256248a4a8299a37a844b9424e4d342505123499873526e7f5295d4c85324d231fc3d7a8a166ae44d55143d4a3792e428e2074a5324b12145d16c51c3c31a5c6f6293250849b15351bc7f26572af)))))))))))

set_option maxHeartbeats 0 in
private theorem part1 : ClosedState 117 238 (0x80000300080000000000000000000000000, 0x400243a108400000000000000000000000) :=
  (br 84 p1_0 (br 74 p1_1 p1_2))

set_option maxHeartbeats 0 in
private theorem part2 : ClosedState 117 238 (0x302080000000000000000000000000, 0x4002438100400000000000000000000000) :=
  (br 126 (br 84 (br 87 (k 6 26 0x126b9d8c9b9f5494542f17d2f1c51635a8e3f8b64bcc68bab2409324a92f1b53441636a792e2367f8f68d26471255054993a3ea9c525198ba9e80a6d0b2ec9f) (k 7 19 0xbb27cc7a7a8a8ac8d1758d2f4cc5db5cff49d5301ec74919b88e4e93e2468ea6b1b2ab155051708629d5c8b27d4e558539122d49492a952122c3a8bab894b65998abdc54b5154792a5e93c75412648ea8a53a830129216992c7435a954153e365953231b5c35c8729d018d91b8aa5e202434ca4252a3a910269f5f91d1014d91e9d9e53d4558e8513608d254898b90298b5d3d1d5828d93e809765392293)) (br 88 (br 87 (k 6 20 0x45c4753729aa296a331b22c9b11c9753e868a885294954551d19e168b88ba3a8aa327a9028d23a8522d46a754c634bd3b) (br 157 (k 6 14 0x10b174053d2549f0a3aea5a94a5e536e71d5fd5531c31d0640d8c8ac8d418b9fe8c8312aa6493a96a83174cd2f26e8bc6d3926f01a78ce8f) (br 122 (br 139 (k 7 19 0xbe97a675b54428d632445f3aaf2a083128d3f1ac831ed4e47abb5548c63916a3244552758b18cc725c73464530a73327e2a93ab2a33234796348c974aa8e08d25cc74fc6bad8ab3520547464534cc9548d4f3703d4bd199bb262fb064d6c60bd555054e58d2aada8f4f) (k 7 17 0x28d4ead92e6497ea9a674f4bd432529f8fa489764aa5e53cdd5514e60d53ada52a79559b92b275740d68f20d5729ca325e6e5064ea393729d47255794cd2d91a5f1d11d58d554f6bab593e4d96b2557193a8e91955475335755153c54a7a52a28a720cbb4dd1d4ce46a8abb19)) (br 174 (k 0 0 0x0) (br 150 (k 7 20 0x155215415151d1618bcd523405852c3333fc814a47d5449f48d478da4eada9e53d612442f1647d8ba7a8ca9c10b6152d478ba5e93a8680a329ea0ca7a4618f1d58d5b245175390614f1d27cbb4cd1b54e329524e267375b49f275538da7aa7ab680a32bf1291f632a0a46b2ac680a7a9b) (k 7 16 0x1154e4be6ea3aa68113750d415393f3514e4f9324ba24117374ce6a979131d2a6b8b0aaaa5f1517358e7eb392ea3a2aa5a6691ada9c9031712e244974f4d6378cf0b51d152c69b85b80a7aaa8894f48153cea5cccf1b26b2727d4e4cc448e63ea66338a64ec8d152551e26e4bc2cff274955ad2f4f5152fd2741a2f57)))))) (br 83 (k 0 0 0x0) (br 96 (br 95 (k 6 18 0x27e36ada7e9ba9297a4e41a169d4dd6152c7953cbda9f1b5247f27cee9fa5e9393641a1680a9519) (br 107 (k 7 16 0x49496c654929292a7644892a4cc2cb446cd49b525464a81f1254d6ca4aa5f494649ba5e4aa4aa4a82b2a4d4a25226a76449f43ca553f1dc9b1bd5f17044acb379da926951aae9a8470424aa3a40cdd5e3ba662d8de4fc6cbb) (br 77 (k 6 18 0x1414bd4f1964a9aa463b9122f95e46c5d4311b0b10b45d5e91a4e4994a3bc74a48472ac6f49a8685a463ba0c97a4692c049f) (k 7 18 0xb75ed3f5054945c834f50b49d1b0752ecee157399dc398aa9318c5b20c5327f195250147a942952345d1d554754951e82834a3d3d54d6596a6a544754a473464bb4f46f4950149a8c52a4a658ba0a94a8a85b25014d49f29297c5d0164a6685a0a4fa32a531cb72ed1f4f12b432acaf)))) (br 95 (k 7 19 0x4963645922adace2f90685a6e4d90e4b8b24f8ab27d2f49c83265154dd01aba14bb13a2749f5d5554d4974de369c9362369d4de424ce2a9387792a8a0fe3e8f241a74972454b4923a8da7ea793e4da4e4cab680cb485922318a64f97696956f5) (br 147 (k 0 0 0x0) (br 93 (k 5 16 0x20e46909333756cff2668a93296a4a90a5f3725c834e9eaad8ce8f24caf) (k 7 23 0x13f4ed2f4841cc7d18c371bd5514c5f8b8ee9181d4be864ca028aa6c8f46ca48e2478a6519329693a2fa4b855c5154a5394fd1b4848f17547574812947d2756d5fc1753a38a76c89229a926949064ce5e9c946a0d251d1467aa7e9c937258bb5c51a8e2fa6e40a7e9a92e03b4f51c5b4dc4898cfa97845cdd552146f204ab16c9d1f549494638ba2a3b9fe8589734ca314cd715169a1651c5d36af)))))))) (br 122 (br 100 (br 133 (k 7 19 0x13318c534f66691a9e398f62aa8645d369b91a4f85f2546b23c834dc47d1e33c5c8d4588e5748d5186f4cc912255d45d291844ac744d2352eb1041d754f3ea664b8de5191523c831d5322aaecd300191e8d9a8ba88afaa4a7a82ae446a3a51aba3ea928a87745c4725d5f54d734d94aaf) (br 130 (k 6 14 0x1359fc94a36255f15f4f0a7aacbb92c8d6b0a7334dc8b544bf12327ca5135724091251c9c3494a14f96a677748d5657a3aa38db17) (br 139 (k 6 18 0x256a29aa835d5348347d3b4598ea6aaa3a92e91ac458db52712ab921449abca31b451a3ea3a56a898e4b91623e6e4cd371fd555252b49d721bd563695f15) (br 136 (k 7 21 0x1f49f31c9714c1dd4324c8725cfaaf15d2ea9a9aa82b91b4a1aeca312e518ee5790a4fd3d229ea7e5793e51a2aafa9ea58bab8a8a11e9f97649946a5a4a4fc755f4a52aa8869dccea4c87721c932ec2448953c87a1abc9f0ee3388e57906d33e8851f4db1f1495353fa1a66a089728d362ad1d69c8c0fa8b4da562698e4b9065c8da4f9a64994727) (k 7 13 0x12d49d1f26c8d4c52f535296155323d176b52493846d453197a924b53d234bb91a532527a93a62a1a92a9a57332569eaaa5f9569894a3697669c7492aa26995e0c669974914b53d51ca1a8e9b8ca5f8da5dc74af8f8c35d))))) (br 108 (br 130 (k 7 20 0x1230be9ca451d918d68baaa259463da9d0b50c29e4e9b22e8f05d27d3753e56458235225293ea71fc9526c8350d2b9191e14f352dc9d1fd2b49e2e45e16b91f426a9bc94932351728d5f95a162dd3653abc4fe4a9a9464793e37abe1431d4d4b985a465baec08b1d58c8150a8aa09064fa9ea4a6a5c8c2ae240a847f27c832e53593956bf) (br 133 (k 7 17 0x11f255414cd6327f378ea5ea7aaa4b8cea893eb1a3c93a6c9fa4e9b942a78012748d5051d4556347a2eb709150aaa3793a2fac65893e5189d27d364ca2eaf05d588ceb18ee529329f8aecdd6341895264af244a52847553c778faec99a3a94a82ae8fa4f9555b55d4ca722731d2055d2654213e418c629a6650ca55d1d44fc6d6253364d43ae8b293a831d4eafc5f88b26d335051758cbb5549f9a93ab9) (k 6 11 0x264a745d55474ce4aa465362e4da4e295174a5554754eb1116a54c55553936a1a4ab71294a96e8eaec4de4ea494eb2a4a94ac6bf25a4694aaa97636a565da94551c47925699a369a92acab9))) (br 88 (br 132 (br 143 (k 5 12 0x45a6cc74ed191028d5b4912569d2573d4b4b8a1652a568ca5a97a775d10347) (br 149 (k 6 13 0x9ea0d5f4cc6ba2ea2a824fa6d2f54d2d235232ba51adec1ae6999063e8be5cd74852b72d5262ea3aa691cd49da6a26a5e91a7eaaa8a40ab299a5b19) (k 7 20 0x4bd112e4a75249ec5453936a090a3e91a8c84d5192e6395e3f91633b264291b5b29296b26a8ade53d3d470fa47ade5394b5190a57b5e6a978555899aada4eaa2408fb5b284b2ada4294253a9ad72248d51e665fe771713e4fc4bd3ac6aeaa294e5192e8aa6642a6b496b81747d478be134a314d4e5cd356d035a9d22a0a344b9424091629cb49da7a8f23))) (br 133 (br 142 (k 6 15 0x4dca350d535cd6325cbf12a8b184af1baae48a823396e4d92f5d0b726d3560e969fac693c5c5fabac2a6a4aac6a1937330d6419361596e4f88ac8d6345d4d27d1f2fd5b20d1620d2e5195ea7) (k 7 20 0x26b172354348c9193353aba4ba2a5262e16e53cf4998f96e9e8aa9ba46a18ce20d4e4aae647ca728d4364cbf2debb3514e29d179fa531925c39a4715b8a4422d22a09463494e50d11454834dca322b3d4653f3a95e49ca32bd0a5f49758d2f50d3d4fd335cd4f575115053b5513620c9b2454e5192e9f2a25447348e6e9aa7eb1946505064b97e339572821b8ea4ecdd9b53e3ebb)) (br 136 (br 78 (k 5 12 0x4ad36aa93e4cd5c9717656b2ada40a46bda3f1753c5569e40a3aa1adcbf2564093e91a9f27) (br 66 (k 5 10 0x7f3fcf49722c555b4a7555270adae71f4ad639ac7517) (k 7 16 0x408b20ea93bd4658163545455512669594f3d14f1d20d323188e508aea493e076552fc8f2466720d220fe675180363e37a8d6357834d45632c6914fca1154b1abe2e4585f4cd514fca11548b9386726c8b27d1d49c472bd4e7d1163394e2ed1929d5131d1725caf58c6386f5789a5d93e55d2f2b22eba9394358c47ccd19564c70c68b25ca72dd2349e3a95))) (k 7 17 0x24e5b93629c8c35e524face8fa936b4bd1d2928c96723a952e4a751e4e5d91d8fccc93caca1a6e2872b1cd3325e5e4594e9d96f5d28e276a2c1a7699a4e5594e4ed4749214af6ba5e4696328ca714d5bc8c7d20d339b80b91622902b8a76a8db49b4be3e55427497419475169d372e53348e5717)))) (br 130 (br 139 (k 5 9 0x535414b48d29a9691aa748c8f15547a834f25a85aaa99a833707b234ba34a82a7a472b) (k 7 27 0x14d4d54127cd3a72a0b12a7a6a4993f254dc058626927519cb727c8d4d54e4d97641a8651e5653ca751d394cca59bc8c51d2d5d45d4fca54f6724f93a4e646a0a2218e4ea8e96a821893f252454f95aab2710a4eaf2b9ac6298d2528fe5092a999364fa8a9c90614aa63da6622ad2b0906a2cd4690c4a1184731fc5d5045926ca52549d27e4e5da870b)) (br 136 (k 7 18 0x4995e91956a0916538d33d133489769d93eaa94993977959214bc91d8c50aec41926338fe9f5545092299a464fcae7a7513295624b2af28ad743a932aca822468ba3e9149533504bb24e18b1b2b266a7cf93e10c694951f2ec9f4ad09154a750533c492b2350c9914c7b24d154953b4ccbb5552b2aa9593317254b7b986959c2ba5eb39324fa823dcac8b1064cc5ca72deba9d) (br 138 (k 6 15 0x952655d2ec8b9163a93e538a747d435153251d8546d653d34d4927c8b0f54a2caba8b94e6395e488f22566d2451b4d) (k 7 24 0x3aada5dac68ba678d2bd7d5955109cab2a0ac2a893ea71dc8fa7906a1a6e8d29eb9aa2b1aae2ea66aa9773d0a79d66aa8acaae94a4ea82a391a09948a5aa2a8f4f2ec839189d92a7a08be34554b51aaea7b3557e565f84e90b7124d5b5aeda9697695aeabe94a22867ae92b9ed0533515991d63f091a521))))))) (br 130 (br 100 (br 82 (k 7 18 0x45c6b26c7d4744e8da478fa48a1e4ba164da2e7727c93a6a3691b49cfa34e2e4fa4c9ba2c4592548d292fc9f2e4bb3e9a50b6755f51cbf54c415ec9f48ca3afa47a46cec94794a53a13aa993e389de9a48d242a63493a4f9f5ae3ba2a8ba3a69a16af) (br 74 (k 7 19 0xd342d430ba3b90a27526274f685a6c85a7c38a3a2992310c8314e86999264e9a687825c2e7d17c418e66f4762e9aa529186e3c8bea9a1ea194c9327d36ab1ae8793a41a8c8592b45d351c5ae32912a291641936c11b429a16af91e55926518fe3593ebb) (br 78 (k 7 21 0xfe4ad5f46cd7478f649a1ea9a2e1a4d31ccaf574550f22cbdc5c931ed369b80d495555c64e1439ec8d1543c8322b1749e164953eb93041372596a6e418ca44a8c0a649d4483474814d89a2ae88a3a9fbfcd7456868d94369aac8aa569f90696a46929fe87a22ad926bb094a6cd714d5f95a2a35e1e4acd75ed4724d1d8ba3685a6eaf) (k 7 20 0x12da78aac71dd3f50c610d28b07b274550f45d35122478a9d3c8b91a2a22c9711c931fcd323e361a4d38ba1eab42c46dae948ee40936b69fe8aa1e26e2e22616af15e5fa4e1f4933054992a7c44a8c99c746d)))) (br 96 (br 87 (k 7 19 0x50ca92ac810e28ba6c9f42c3195d4748a95a129ea1e92a85714d48127c95a4dae4ad174750f27d36859528d1ae7f9264da964f8a3a6b2557e5626f25175454ae1e53d374ac6f14c938b91785a5407f16daf1b3fd1649a564762e85a12a5) (br 150 (br 74 (k 6 12 0x23c5090a47a52a2995331ae80a865da4a28902771234cd42a994551d3d898ba8aa995999a869a90e5da4b2b12b4ccff3b9025190a9b1729f) (k 7 21 0x22ea124d3319c9f23d5926d4d475094cc9f56c8348d1749d4248d6e6d2ac269510e5236244150a624fa029b956452029bcd48122e84a62a1a7a346d734c9f2ed2b575794264a1bc8f22cbb27d092dc4fa2e5ba1292d749b48d72257174a5234191720d2b4766e20cbb27c8d40a740868dafd3e45d415c93a9b94285)) (br 73 (k 7 16 0x1ba36a08b25dd44854a445cd49d57d1d112a949c52e2e94a7a55e4e4793e80a6c4de4a4de2e94abe24b5745e4ed71361534ceae9cc9c36cd64aaf84966a8d2b69d6251d848ab9523b91f1d4953714652cd5398b89f496832b) (br 80 (br 74 (k 6 14 0x8f5b64a2eaba8da8a99a867756c94a8a6511e8baa291d845651748d274693a2ea5252a8a85d3c8ea4a94a865dcac9f) (br 82 (k 5 13 0x11d0563a936948d2a99b64a3c9238b94c873328ba169ba8a9990e93a2c9f24b09) (k 7 19 0xf643a8c8b54c21cc6a991245afcab2ec50d7e3da2e9b976959dc4750b228ea8f15b6b91643a665ca6c47a162ea124d9168322e80a164f8a311d9eb5c834054323c6e9fa8e35b429cb2a848d251c941aa2c47a7cda9995d4ac8ece509545613038927c8a23d528d18e4191e5593e1364785371425ad0b5291c4da228871ac8948d174244b23c9f26d5285))) (br 171 (k 7 20 0x11d5ba1e6990695a745593a95a1e9f10f4ad3a9b1a641aa64d91a8d8d34fa5491a7299a9eb0a8284936a545c4da469a9029ca9f251e54113b0926b17528c23788a4a98e14a808e69b2244b1414d48aa28a29e9028f234755489aafd2343c91a2ea7a8630a6c8ba0d561a68f4d53d2347356d0b43d270c29b35c30a0c954fa14a3) (k 6 19 0x26c8f5b5563d964870b4454a48d2048da7d0ea3a1e9285a8488a40a024fa82a293663a468b91e46aa495)))))) (br 84 (br 95 (br 152 (k 0 0 0x0) (br 82 (k 3 6 0xe9d53527d4140491) (br 66 (k 7 17 0x176e295a12ad95792a6ea3974512247aaca8255c74a0a121eac631a5655c3c95a0434d0b4dc633fd0f5152b4d5491e8e68ac0446d2755d72aca8a8aa2287a5654d1552511494a743d474ad3a368508e244956a1a8f254dc92a2d45564a3912a78e9d41cd0150d0e93a6ea79361a67521c81115114554e1ecfa5591e9101611936ad9163986e47a569f) (k 6 16 0x18992abb1d4f54942d4120426e4aac9028da4f0f23c47a7c4793f2b29c46c49e4a38c753725ca73a96387a120a65647976a14545065629a1e5ba4e5393f11)))) (br 83 (k 7 22 0x1bc1e4a6499433fd0b215359fa963cc8c9345531809434891e8d1f42f26d111274550a928ae98a4688a749f0fa11ed31ac7b24c9b1e50a11f3d46a22c7224274955151d224ea4fd458092211d9194628902a38f68ba2a8d1c4916ca22b704294e86a9a6a489027f9268ba16af) (br 77 (k 6 18 0x49d4342d314ea7a8ad7c57455794251748e5675144a522d4109354c8bada470f2450127c4382b8f28b94c7d2450a4fa12c709d95a1649a2a87a2eaf) (k 7 22 0x8ea54126854491d4aabd4d2344255d50d4f2e8faa691a52a823fae523142bb27c5ce3aa89fe5da02b1848a147d524bb4d517918bb499461163ea92851b4955f54d91946a2c05553651727531a7a224fa3615c5357c9348d4134c9f1423d902a791aa093e848fac725ca311115d3a40a829193e51aee568f)))) (br 92 (br 82 (k 7 18 0x1748d4954f1d54d0859591746d254792b4f956a196e14c83215255754e4db65090ca498735050b4ccd33e93e4d85bcdc9b22b4353d5b5049f4953346a4e8b0668aa464fa1e4de16bb24a99a9e959764faa74724c9b22c575049bc3d4f23ca1b5cbb4ac85a7c83a49532ec8ba669590b1524c9f18a4e9d) (br 74 (k 7 18 0x57c945bc3c7315f1b4449f1fc2dc5e93a6e26cd749d1556d4314d37a98a13d86f49cd74dc8550cbb3493f2d222319a6508f6938fe4f9f447c2c4ada69baa649a4eaf9ae3f891a454719d4335d2743d6e0d23babb2b2dc912147b20d0f4d83b95ec6a4f318593e9d12b9ca4a8bcad332dc9b21e8b1ec83b191e378a6574512289bac8af858d218cd79b885a2eaf1acb723c9f634c71d5428d) (br 70 (br 154 (k 7 13 0x4dd1b4052b27c404f2418cea74fd1b2ad229593e26d8e7fc951b40523455174dd2b42d5caba4a98a9e8ba164d92580a2a4fabc1154ea0b2a99a9eadaba8b9339593ed928e7fa9e8bab6939015666f2d) (br 34 (k 7 18 0x16d1446b9561e5274cd1b49a72a18a1c949f4e50b5782ace5815d5895849d5094142d5b43d176c89f1dd432be5785287374e47323d5f27c938d93787922a08a28ba2a6ca6635d4156d1527cc795d7485) (br 44 (k 7 17 0x6992a5acaa129d1347d0d4c70641aa44511e49eb2aa1a4ab4b4226a128525ad90d2a0ac224cb49b4549f43c9345aae53d334acd94b44fd04ada56934e8671fd8e2368b89f95a16a18ef413c81148e143789a4186a53656b6a86808fa918a7a86d9286a0a6e3a93f1b0ab274ac9342d0f9ea1227434cb69b9434e98e8ba149b4ac23a4d0f2dc9f49e4b71) (k 5 13 0x4e4de5393a399a6479271b4cd1700e4ecac9b1365bc3c9f)))) (br 40 (k 0 0 0x0) (br 78 (br 34 (k 7 22 0x49d2545d094c5332ec9348d89446aabf8fa5790aa3a82878f65d9233fd17504bb47a4e49d3e49e1d2b14793a6e95a624993f5b28693a365790ad728287a62939ae95a86690d3959fe8aa2e84a1e4c6165b9236ba4f7d16e3da56349766ba1e4993f5d) (br 174 (k 5 8 0x3b2865b8c49b24d531ee86879368b9a65d9a49f) (br 46 (k 6 14 0x24d3154d255a439534a99656351d7d1a64a2690b34c8324a5926d2743cb79ea137107b2edb1a1a9eafa6e318075ba2e6255b53d4385d245fa7c61) (k 7 15 0x50cd345d2b16ea18ca699064da567b1a6499365da1e339af5322a848ca0eab70b0bb4ae868ba1e8f29cbf56d6350d4f858e64980e9d4af24c7b4c5a618c091bca74d9a46ba1e5b9b299a56b28ae939a68b16c731e4bb24e93a991e22ea79dd273661622c4da9c7323c45a1e859bcbb24e69a56933496429cbf85a4e92a7c2a93e1fd0b43d17496921168794f3db89a631)))) (k 6 13 0xaf11143d275e4a1496da45504692164d8394e50f56d2b4dcd7a4a4e5b57d53504695e53714f0b4ad27b88399271b3fd4f49d231752b26e6b3d0a4b4ca12da2e9ba4e4d8a9b12809d66ab2a832d)))))) (br 95 (k 6 16 0x14922c8127c8e88113ed357c8b0fa7f8d93641a6e5b89723aa726c7320439a449f1fc83939430759b8d31d49d515049f20e162828bca8d24d8fe42906a48fa4f903252a72746e1e2049f95a7535) (k 7 19 0x49517225414d4911ec6727d4f0faafa6e37a6a8b93f2b34c9328c0951a52a6a698678b926a710f4753a9a93e9b0ee47a1e8e9d5410748143c31cdc4522517171488a30dcd350d291e63a56eaaa71635566e4da2292a7a6994e8f4e8d6a284691e509473724a9b49c234ce4d8d6808538ea9d0f52adc830fe85835a8f2b56d6d544ff43d3742d3352a6a5b91e37aec85)))))) (br 82 (br 138 (br 132 (k 6 17 0x246428d2afa668c9365c92643a8e3b97692cac55d474ce56a48eea6a16bf1495890e998e226956929763b94e5cc7caf) (br 133 (k 6 13 0x364778eaa3494755d25d92879465dcdc2150fa4a5ebf26c254bf5253322ca39b93653d0c9bc64af) (k 7 17 0x5b44ee3e4caa6a3a6e5ba9b6b4ac5c4a926d2b5d5519197e57a368fc94494b124c95469365b95e8d8e25fa9c58a3649a4238c742a74d2157258a4e5494641abe5caab734bd231dd01495ae1248b2dd368c8b5ced4926d2548e3e2769492eab946549367d0b9a8a332549c215625c95f179584396e3c92e48a32772c48547d1d5fc3d33))) (br 142 (br 132 (k 7 19 0x299a64f8e239c950142a1e858874049f34c8942e3e8cafc9745c930d347a02928ee4d4754fca127656a389ac044d2847d2748fc2d195f85f525554a1ab917015749d4db044ecd32ed192851728c9727656459174d8549a64d94242a677916d472750b4063eb11124b8eeaf2324491e9a9368da9cb7) (br 135 (k 7 17 0x29c2c7f24d1964d474bd3b2a4a358d1b26c8f962419368b1ae4d8e25f851906892fcd947e6f4116eb8906519524653f46ca93248556dae938c92dcd94d8b6d95291dd5d285195f822483b6a34bf26d9751464c9e3f2505341a5e8d992579524652f4fd2746cb76b8b728d3717) (br 128 (k 7 17 0x28ad758d2b1dc8323d1b11e4b9aea1a2c6d26cb72fc49a369194647d7645a8e51956c1504d92a4b995654a6e860af9f8db1f46cd70a6bf26eda1732fee33f9a96f2548447d164b96e6c95e38936929565f926a7) (br 133 (k 7 16 0x94cfd35535435849746c9fa3657942a99a73758c9b9b25090e5b95e90aa68d8ee4da2c8b21d278f8aba3c799baaa4b9b25d8ee5b97e57d0406b8ccfcb7a7f37478fe4b96e578ee4dac717058a3e6e1425325d275f92a4dccc9b937508ce4da3210a674dc8f50d4b1a6918f95ea7) (br 83 (k 4 14 0x4d6864792e9992a93a36b124c9b2fc71494ab) (k 7 23 0x52c9323e57912a0cacb1a824ecdc57cfc64c9d1b1d4a11620eb1f5fca1157434dd2712a9b6092e4889b6c9525dccc59527285191429313aab1fe829a8fe54a9acba8a9fa568ca528f23e3ba6d82449462fd764b90655d1f2ed27648a94e5354fd1b2249325c9d28d5f2514b2a5334fd1b479424e936938b692a8daaeaaa3ca126c975896d49d924dd5f171199b897a1a7e51a4e58cab4947741aa64da368b)))))) (br 132 (k 6 24 0x4da74c1124a12248120c4d34c249128d464a729eada32699525392657d352b53ee2aaaea9ca7e9992ea39765faa2a4abab291226ab61764492f2b4990a5b95e53cd469) (br 128 (k 7 23 0x879924dd05454d490aa6baa96b182a4da519171fa0a1e5798254e5264db4b759460a6a26ae2909464b94f5496e578fa38942449024d424e3e95a862de426b2bc91c6c97204a7c68c12dd0f4ad4b504812a4a7be8a930497204a136a3424ea29b862c1264732acc92ec9728c712dd21204d92a4af87a869da6b4d) (br 135 (k 7 23 0x234b725f195351b20cb92154149ca312f48d728b90e4698257d34c922f4b506a25064e4baee5190b2b2a454646c9b06a9a36b6a829c87f2e5392354125e56ad8ca54a4e5963242b5c1b53927d652556d2051949d8254817aae9cd6c7726572519b2524a125cd95ba6c429768c95226d2f4a4e6c18c62ac9b2dc97b1906bf136a4b126148926d455f4bb0aea9526465fa4f1f) (k 7 21 0x389371f23d1b5051a5f8e2a1aa6a6a4293936b92668da42ab4e53514f26c9349d395ca2c9728c64838b24758f942a6895a6e8f947512862e939654db043b94eaf2a499a6a54a9e51aec5d97e948d25094e4d90719)))))) (br 167 (k 0 0 0x0) (br 138 (br 78 (br 100 (k 7 18 0x7f4aa7a418e63da6c8f27a93abe3392f6455f49e56aa96b55d7357d231e686b927c45a8ca1aac23f254d932afa36af26d515ed2b4ed5f2663e39a369390e4bae64fafc2e53d4994691956589258f83dae4b149d5f95a6e4c89b5fc3cbb26e3b88f2fd2f49e664c53257a2f0b) (br 92 (k 7 21 0x2f24622e97cdd234acbf26d3d87a16a1d351f1a4955242fd1f48cbb214af87a5a84acab14ec9b24521254632a63e69a165ba5e93a2e53a5a5da66b182664e85abb554cd6758e862aea6c8c931ed770ea9f2a4d34cd2745e5711) (k 7 24 0x4f90e9ba1e92afd172bc3da3a9b2dc9535d3121e1763c8a687916aaa3abf29d178892a499d44ad0f5f96e53a044acbb54d0f27d3142d375f94e57a6447a352b2dcd359d2354d3d4cd1122287c7d3693a8e9d90a45a864457e8591747d2b4450b47845d36b591f1128e4dc248d42c55d2788d0c5fa15065250f47d2d2be6e08c45e56a19223496f1143c47d234ccb788a169b35caf4aac477))) (br 100 (k 6 17 0x6147f4ac95a3e3da6c8d43c49e6691a2e0a4971b656a4a1e80ada46ac4a191d698aa318f27755c9b8fa368b91f87922ab42c9f28c2990143c874ca6685a3abb) (br 92 (k 6 18 0xb59633763d7d5663e87aa64da56bcc052345c36c2d334948f92327c7f95a66a4a6ab2a864aca922a1711) (k 7 18 0x87a5685abc8323cab26c2bb0149d174cd19564595b66a5b90f1b47d2ed2b888ea14342cba3ca56af4ccbb2de3a257014655942cc72dd1aa913b4bd534ae6ec7ac632a464d91f26c7d08691aa25d92e4fb1f2b29c538883a399328fa76418ff5d49c8d4746f22d5348e1e4ae320379b936d9444af52616b1)))) (br 132 (k 6 18 0xb74948d1144791232a76154ff9fa663da3697a765bc956148c4cc932be4a91c7cba1949b3a88d53a82a9133d391a4fafe91ac2a08fb2b04d4ec75548fa5ba56b1) (br 135 (k 7 19 0x324931bc731d4b749d5328c2a5239894224698aa5414a4693252792b5c929927720cb115292a4e519922dcc124cee4196337051c947560a16ae95e5d9b25055258c7c2996ea5c94891e487548faa9982a099293a16b18ae8ce609428b1dc7d504c942cc641962bf) (br 107 (k 0 0 0x0) (br 133 (k 7 17 0x4fcaf2a51112a4d96eb0ae68892e8d8ee8b484649624ba4293a6e50d3759c9f49eab411d412b3f1dcbba1ac298a4e5a57e36ae6b75b47d2141d57e3eaa4bb142c1254c92c66f330951cc6320ca34fd1e3b95e64936ab8a926d3f8fc5c26d2325c951ed171f53147c9f3a95ea7) (br 139 (k 4 8 0x779fa4a3a9629b20d2b49ca7) (br 127 (k 7 22 0xee438f69492eb192651aa69b9168d91e38952a3a55552341e9431fc8d4fd56588bf2c48d1d547548c2afe4e255773317e47a4e9bae26c962107434c52b4dc8f59eaa54d044d97e4992e8d87550946938438ea98a8e55a82bf5488f5d95f250851148f1ed5d234d23a92a41946a7) (k 7 21 0x4942ec21d7e918f6a9364532bcb19f8ce3b92f2b22d410aea7b33b28e29daeaab97e97adac4b1e5da76bbd753d59c6d28571157224ab27d5b4bd4b5f95ea992a831f46c1434cd52bf24ca35e4692548347e4aa099258a372713e449469996eb2952918eaa7)))))))))))))

set_option maxHeartbeats 0 in
private theorem part3 : ClosedState 117 238 (0x80301000000000000000000000000000, 0x243c4c0000000000000000000000000) :=
  (br 130 (br 139 (br 149 (k 7 21 0x2754f2a49757ca123cb5224a3af54d1ec9141932588d652abe54a0e5091247abd1d56d3307f47a925aa0e5e82e666b0ad23fd356f2f4a32bc894b55d9a94230e50d35392f45ecb64e46caf5d4a154b0c5497a9693554d415255e9da1ec5) (k 7 25 0x4b452e6aa0a7e878a8d3d5d5350348d7f2dd539cab6a74cc234812a53f5dd715254157a66438ee4bafeb594683b18bd2c2a9a82af5fd6ba396e2dcdb8789f94abd224a1534b557cb915d4696a4094f5e92299912b720e720ef7127ebd5ecb1ce55f225412c63b3712d0714b5976190e51a0c81254bdb18fe0bd5b8d24aaa32d2a47f5c55b4f98a2f68e07f28c4d2451a5296ab7a66b716b5120c959cc1d27)) (br 142 (br 149 (k 7 17 0x1524f942b124ecbcdd5b49d52aa92e4c89f2a52950abe5888da4ea9554a12c5296591ec326c62552afa8658851a67272848b26d432c55f4bd3abf09993947575672a6865789749d5f4daf691af44d97e47996bb) (br 101 (k 0 0 0x0) (br 94 (br 95 (k 6 12 0x80b2f334b53743c53c9d4799a7a87a6e9ca8a96a5e4bd2746d2da1d4c99274b126ca329d554b499a1a024fd74539164c93eb7) (k 7 18 0x5b4c35167ea98e62996f3d4b42733f54d5f9e96eb1d6d5d1014beba94a7a93a462f946a99b61c66655929127bc96e87aba968f2aaa52774cc8b1399faaa93a3691a669bd8a363c88e91a7261a1eb3a8ad2b1aa9af239cf54f430a1d755b57d4749d535fd6b28ee645a72aa96d49d332de7b37)) (k 6 12 0x7f428ea4f838a9eb2b4a8252aa44193e50c4faa4775557157436a954e4793da1b12baa3693aa49b55427b33a188329e4e4fa029d5fb6cbb)))) (br 145 (br 149 (k 5 12 0x4dcb559ca52a4eeaf93f9bb0e59d292a53f61d3e509035152957cc54b4a14b8d6c316a61952bb) (br 161 (k 6 19 0x2cabbaa2b5b3ecca5a52a529ca6e5652fa4a8abd17a97a5aaba8a58a53351f49954c13f5394b3953cc55157a48b0ccb) (br 155 (k 6 16 0x546c693a7ea8ac25ecf52928d7929a5ece5450b79e83530d8d2145bcd602948baa7e45af54d9ca8aa70679fb1a9aa0c1465b942a79e8ca4c912bb2542ee069aa9ecb) (br 101 (k 6 16 0x18c9ea7d292ed39bf8ce9398aaface87a9e5a906b5977035152d25429d625656e949269aa9a969766298749) (k 7 17 0x4fd4b565395e54d14d202b8dad0f46c854e4c39fafe0cf3943cbb8193f5466b3d13eacaf59720da54b49f1f4675451b2c4859ea1e1576b5e54d9ca6b490c52dc29d7a5c9123ea7c75256e21774bd2d526a2b2af464e6a5193ac5534a913f5e8baa5b3f2947953add530fea6a5a3cb0e023145baa33d5355f40d8954d3b87ac74f))))) (br 135 (br 149 (k 6 13 0xbf4fd6f294bba097aa94f44ba065da9e65d7c3e97aa797e6596ac50a66597f436d96a4ca864bb321329d1ed436657e4a94a3c98a5ea7327) (br 147 (k 5 13 0x4e4bcac33d445435ad530ff39538de1149f296821cd575ac0cc1a6e3cb6d01) (k 7 19 0x28ebf20d3f16b5e9b6a7a8739314cb13d4dd165a912b72549b24cbb27ca52ac992deb3a8e528ff43316069f9434dc0b2c0d45692dd432e67a42a72a4afcbb2657b2f1965fa5e9da36a58bb9fa8229c4594ea3a82bf1625b942b6b2e926d8bf24d3d1dc5fd8d93065adc9eaeeba29cb721ca12c5ab2ec855fa830336e6e27c792649536c8d32e9f29))) (br 141 (br 109 (k 7 16 0x9aa034353ca946a92aa93e505494e87d52a9c93a672b0d1d3c912a48349d3f4cd4e12daf952a755d63a1a95334fd4153d43264af57ca952656c304fa86a74ad72b521c1876b2a5a349c55d0d5f61c3493f4e4995247f30ca38095294d3d4e2be56bd36655aa2ceb0e224c32bc994ac9f23c911d66a14ec35844754c8713a5c942d9a5648d0e4e27b3349c752452b51d3550d52bf) (br 149 (k 7 14 0xa903aa19469a95245ac4b5314bc8b3cd4a11f5439ea924d65aaf98a27d7ac351d0750c8f4fca55aaaa5498a1bd55314bd57d86a489f22d5f294c527682af16293a86999274e98a4c84c88e2a98a54b0d4f51d335ea5abf) (br 154 (k 6 12 0x1675e98a4794a3a922c351c45ccd410874fd3ea88a924533b1941a3aaa62814d55a51536351d335ecf414ebbccd7aa3a823a9226592b43) (k 7 19 0x38afc9b214a318c932bd43254a5314a730cc3abea1a5e99aaac7ac64598a27a4fd455513633aaa4fac73950d7e4a95e0e242a9d5721c2127d554e4a34da76b1a8e2758a5b49f20ca351c851f552bf57caf50c5393e5498ac3a4af4a189ca7697af49151d56a993e292c7a82afce55561cfccb)))) (br 164 (k 0 0 0x0) (br 136 (br 149 (k 7 17 0x2ceb92d4972a67e4aaaa9a92e9e9074357c9b4d48b25cb55c91e44abd5b4cc57d2d4fc834ce0e9a8474b48f2552ebb133bbb0e83ace9fa969695d4f4714d52d4494b4b51ec330e61d0750e664faf6b3aeaa395e18e5abf162b191ea69765a9865484fa8eb4aaaa7cd58926d4357e9657d3551cbb96b2c5c97e3c9024289f4eab2aa962529524a97a17a4ade55396a7f27) (k 7 15 0xafa9f3f2fd2d544cb4cca915ba8ac69a8bb65a8e9fcbc4b9724497e4d99653a4e2acbd30caf2c5534fd414bd35576aa2baa9af6bd40c40b2e8f4318693a9e2c6c326c834f895a2a5a9fa9e539869f57d4320c4fc9d331364195261aed7b07)) (k 6 14 0x4eab2cca5aa08f654cad294e5512854151483565394fe56969534b5994fc834a57a54aa2c32dc95)))))))) (br 142 (br 82 (br 93 (k 6 12 0x95a250f285529b9465095a4b9b63697a8313e43a6cb716eb58de509224f85ecdd1936ea6888f6a7) (br 91 (k 6 15 0xf2559162655a80a9c6527c971331dca755d6949e024ca6ca32a55b535214050b4cd555fd2747942588a11123fc5cb10bc910794d62e91c65554054e54a86c3) (br 97 (br 83 (k 6 13 0x536e6449a248a34992f55f4d49391aaea6e9a8b8cd527689672647d2bc4725d7a58d0c6d97a9ac049f12752ca24293f9493952c7b8b8de9aa460fe4ba468109a9149d556893f45d234d53f19) (br 161 (k 6 17 0x14e6ea0a0291a5e51b065e9dd1155d2b4cc55a8eaaaae4c851dc66e358eaaf97a51e564ba673549c85106b1) (k 7 16 0x5fd4d4bd755751952d535153f49ca91ad4703aacea0d55835154d9392745e3224ea2aeaa5d6c97575479aa0c57d3546ece9992ea9a8ea6943012d693a2e4bafe5789f9fc9722c3f4ccee2d68328d392bd3315e9945d5f1d51242c8d49d421fd355550b29685a6a4b8de509dc9348449a8d330c6485331fc6b408ca809063b8da509a28d32e49c9d1f37))) (k 6 17 0x15cdcee958de9aa2e0eed11e51741926809469395221e45926834cd014d856a3ed12a46f1529b45d01559163f90a999dd7f5a55343d5f264932b41a556809264ca6d275393ebd)))) (br 78 (br 66 (k 7 18 0x7f21f6b9fa668f89ed9d1f1e5b6398ee8ba4ea71949f17c994ac99a4e3ca1e9ba5ea18e622a5285a862e912b28fb332ca4493ea71122ed05b64c9270c64493e87a8e93cf47d26485ada4f8ee55933314bc32d05379086336d2926c478fa548ba4c9133395afd192562a5623b94ecb) (br 170 (k 7 25 0xe253a1688ada4c946b721693936808e253adadb4ac909b69f46420c97298e29f926154931c56e95936b721c775ec5b5944724ca32ac971bcb14dd2b20d161e5323f95e2f6238ee6915c591044cc73348be15a1c831bc995393ebd10613790add2b2c51653a8657b2c10e831bc7f29c6b22c9726c932ad7a8c93e0e2bf2868c92eab23ca14dcea6595ad1) (k 7 25 0x2429ba5a39a568ca86bf162cb17eb713e12da22fa0295af51717d7e44952acb4656aba9faaebdaa6478752fcb117d53a19464f95e5ba328b822d7a4096222d6e51a428cafc5792656b466e2fcdb28d192be7a4fcd12bd97655b4a7))) (br 101 (k 0 0 0x0) (br 94 (br 83 (br 66 (br 139 (k 4 8 0x9fa2d4b54d1b59d7349d0f) (k 7 20 0x307351fd7354d272a67aa3c6c3397f3743c59d7341cfd1f48cb9d9c7f2ac838da1e548739baf62fac645abea19398f97b1bc52d115cd45a18deafaad3727e7e086568f34346d6365d3147e476b27e46c2ea39a623cc6e6aa2a720ed235fe4eaf9073db38921fcbf1dca94fd359b88d2ad3720c9faf76b55686c30b126d952056b1e48d9ea624c67280a3e9b8e24d4e654a4733)) (br 154 (k 7 16 0x5cd1a4da7a4fcfc46b444593e39adcbb28d55146288de4b9a28d9065f95e991063993f4b5635152745d6e99aaa14d53b3cf5334b55f5cc495549951e36889338f88b4dd672dd015547944531a182dd0c932ee7255) (k 7 19 0x593ca1d4b26c5124c3c9864997e41a646f2c449cbf4c88e4993e419165b95a1fd7b27cb717e991cd522c76748c532dd3322c4e6be9095eb39263f8f26190639a4693cf5622c95aaa8f2399a2b1896339869990627b3f54d232fd37459672fc834cd0ca1ae6b1a471f2ad148d))) (br 77 (br 66 (k 3 4 0x974e48b28c99) (br 58 (k 6 14 0x156972ec530a63b91a93afe4ba365fb4480a46418ee8b56d434d52911d3f1dd67555162f97649adca3) (k 7 17 0x5190633a469995a8b2c4bb2a4312eca30f47f49c8720cbf27d32872dd271dc512bcdb28c9f164ab5692f5547c7d0bf4ca4e21d2715e5da5639a4e991dcaa21e664b8772b52327d1628c5f25c594f4932b56f450e68fa56338de4190e5f83bcfd1f4bd2b554a3458a91cd0147d734acbb554994e5239992b2651f4853122c3549c8d25da335))) (br 95 (k 7 22 0x2a7372ad5f50d2d47ca30373ba6e2ad3750c774b44345aae9389aa04a922c791f4854b92b4292e548872755d294e52d4c40063a9c5972a44317d0b351ac8b26b0b0eb014fb0cb71462a4ad4dcb14593e5b881b28da25c548da8b2c48727e6aaad741996e25ea1a6aaea37652dd5295a721168fa56ad2c49bb0d271f4a94bccc5593eaab440f29aa4e5f1c46b21c8329a8b43cb74f8ca99) (k 6 17 0x6b25c9f1d48d07f47d1a4992eaaaac45841926afa2aaa998da4c8a98f8aaa9a7e95a7a68d15655d8ea4293e2353325d215751755a4e1e51722d6ead)))) (k 7 21 0x28a2e8ca5592e588eadb26c4ccab42d314593ea0aba539374c9469390a88a7a1f552939424ba4345615755548513799ab6419d40c4eaaeac49f2acaea4258a9db624e9f4dcb157d1995afc4dc976dadaa994e9e936d123517))))) (br 150 (br 98 (br 94 (br 139 (k 6 14 0x1490f2a5ab29fa62c347d0727eaf0fe6192eb2a6e3295e832dca747d334fc75988824b8b22a8da3e926ad0f32b) (k 7 18 0x1454bd3130d76aa93a2347d24d5a5ca56632bd3b51d3f4c5655549d11b6d11b354bda92e603211a4468d2a18199069d2b4a35f8fa54c635790120d551d54f41cbf618af29c9b2fd339a95995c6c4da565195e0a5015454331240d754f26d3327457cacd29195a58ca753c734cd234ad1a2ed634ce5f1f)) (k 7 22 0xeaab29d2b5349d2dc44a967db06a9a82b0a62a488159ec68da9298ac29f91e838da9153a565c9463a861a66499065cd1d49585194c55656829c8f60d335256758579566c6915bc5d550aad64a751d45405212bb6d2e66a4d5234cd4b5fd85584895256553d198ba6295)) (br 101 (k 0 0 0x0) (br 94 (br 154 (br 139 (k 6 14 0xa3d245392f73418eaa4a9b370eb4f584172774a8fe53ac29f1238fce4a68329e5395792e9998658ac32b2dd3f) (br 136 (k 5 11 0xf156a24ca4294b429fd5561234b12e47f58506a9a5e3ad0c1e48d5caead1ac25dcad45) (k 7 22 0x2549bae986c6afa5ca663a9a4556554d26453946619263b95e4b906558fea59725ddb418d5f51b196255b06b6a8697a8eb9a52ab83a9565891a57a4243a8d9310757585374bdf69185c8fe58a8d2f50d2326e9e13643a6e57bec4d8fe831bd7628e9ca464fca5612ed4e2ecb158d2f4ae671f554a4a3e4fac2163a894ea9a5299bec41d0eaa17efb50d334868e30d775853395a731b))) (br 162 (k 6 10 0x30d4d4ed6b25e61c85474cea2a38fe8396e93955635535fe87114ac93abea8ac6545272fe56a1a5e4ae671f25ea1a5723) (br 170 (k 7 22 0x27ab2932a1a52a4a662b2979263ba6d7751d27a9a571b2dc644c395a5e7dabaa9a529eaa25ba862868b24c4baa6fb2dc9f29d2730d722eedb1129a379a4fb29d3a5da56569064a93ebd8a24c83388a8e97b52948954a54b1b511b698721) (br 178 (k 6 14 0x2fec707459767d9869995f5394fc48bbb6906a3c844c54e4da7aa1a0e5fc6c4dd5e55a623ca525cd8553c9f5847f13ea7a8809afa6e7f54d4f1cc6928c9f274812ad6d29d6f17) (k 7 19 0x526b29fa42a695fa9a529b23f43444a1adc6dc5cc3b5b26bcac631a6e3ca7ea9a669088fabd3b4cd21949858894b46d214453f24d2f48d3354c97c053695853a3446a46999269fa6c53cdd1113746eb2a3a672b1630754ebe17751d3cb14cd2354c9b44431b26bf9764ba222c9623ca472b405492ba8b91f94a66a9ace88a57854dea21566daa31129d75273294fd2b4ed5348d314be8629e4e95))))) (k 6 19 0x46b6d2b534a32ac9f2c64288906519627da6ea1a568fa4eac9d54929c6d0b129c5188abb5513e588fe93a54614a393a323696e44642aea92bf232bb)))) (br 98 (br 158 (br 94 (br 148 (k 6 14 0x419cd3b1752f2bd3f5952341d4f2dc46d3f4bdf63e93f5388d5ba9e4c6470f13643ad651a9e7da0e8fa5ebb17e9191a579872b) (k 7 18 0xbb4ac28e5656a46a7c6d0751c2b65e99c7cb2a7e97aba95c3c1f72a5dcc34feda207025ca92b0842a8a66772549449d4fcbb15c5f879761691a9990637a8a8130cb9b2b52aa829e06a2a0e57d4c15edaa297641aba22d948397e42a4e358ee2a95295a7e57906c32e6e215f714fcb7204bb5566b21)) (k 7 21 0x504a395e5c96a8d46ca305d6faa3a92ae8da83a369120cbb5394657a5729544688a0cc423e064395e3cca51b10394cfc46e8ea8a473510f47cad98a5321242b946a9251cd14fd2f1a5034d54d48d192342d2cf6323d57a0a329f91a34a76a7a0691a5ea1c3d452ed0254aac4e91a03d30d43948f622aa6232a1a6ea7468c69da5e99a44b516a234b54be52a1af30f8195ab7)) (br 78 (k 0 0 0x0) (br 154 (br 94 (k 7 19 0x989365f9069985a672dd2f4dc9b5d5312a65ba6241cfcbf1465babe03214ad433444d95e4cd5150c5f94e4d90e9ba4f294c4d24ccd12bd2b468bb50c68d8d694dd2b2fcaf97c7c5fa86242972a4bb2353f6195e2bcbf215a28fc2c1065fd5652c6a628f94e1a487235215968e345294ce571b26e51a468fa921315b586bda97373131f5255746cfba3803546c39596f17) (br 91 (k 6 19 0x30d22a187350d4e914ed615452faea66909725a912b6c0c8cb3699a62b2c5c14f6346d48e2ea990ea72bc971eca38ca868d17501) (br 85 (k 7 16 0x11f2ed2f51cbf2a4b94053150c14e5fa0e32a1972a4a621471742e8e4855d2e49b184691e4a780d343d46cc98ea6891e3ba065390a5c8c639b0653a9e51ada81c7d434fcaebee8e4d81a6a285a9690a7e9580a3555) (br 97 (k 7 19 0x1590ee8c922a55452928c5f6523d8eb5d52547585516354aa2aaa80a4224551565315497253a92abab2b0a6e5ca6254c5d0142cbf3693f19cb91a56a232a5204bb4d14aaa97693a8e80a636d46c5f52ea88d622ea1a668dac2915444c62e8da8747539192455142d3150ccb5791e2328f4bd232454346ccb2e6565a8ea51a028d) (k 6 16 0x1172e9463f18c9351d4329d1a8da168329a85a864487a8fa369163451632a4a372b505552830112681a76a8a463d84a4daa29e5515052e1ed0e5787d9b5512548753946bb))))) (br 94 (k 7 16 0x2fe7e6194e42ac70764d2320d3b42d491537d94ea78bb2bd2b59d3f6197f819064be3e30d3f54d2755617711278395395a774d2dca32bc9b214b75b5274ce0ea1a9210a9593643a86819a4a1cbe3eb2a464cd0726cbb61d1f53d3f56d272de172928e93afa9f8d2a893750e464be3e95aaa47d0b555074fd474ae5331) (k 7 19 0x8961c852b26d23345294c51921495103344ab8fa4e85aaa29e9fa76a0aed271dd531123269d9463bca5673ed74b69f74d0f275556423535d21cbb544832a4554fd865595e3c8ba53d3565556320b3a053b21d8129c79a6c852747c9580a9402adc1251f26ca71cda244a02ad))))) (br 154 (br 72 (k 0 0 0x0) (br 94 (br 128 (br 143 (k 6 16 0x15158d3957d234cd2f50d46834a97242d1622e9e3994f6d88d5593691a660365e4ce879700d1fc8321d0b2d5564f95e93a944da4e4393ea70874a89b2be5e5aa165493e4cd4ebb) (k 7 24 0x2c33f5c56e3fa6251a965da6e61d3c17d2fc3a664ab2e9fc9caf574cba7eaaa5eb0a9e998aa186fb53c7736c852ad335ca7a5b83327c339166d977930ac3f4fd955f5716256d4cd3727d5d45926558e6aa97652adcaf10a9392aa3538a92acbb4fc042978ea33aaa4ba2cbb5ce9e49add5d52caf28d274d85ba0499654853ed3313251ab65b9364fa4e978a357e5c58532d0a723a95f555fc852b)) (br 136 (k 7 21 0x8e61946a8a9d2f47d0b2bc4bafc872bc775f4b929d7325cdb8f93351d4ba185d2d67a518e659d7e4d93d2c4b949eaa8312a4d91f5f9d4b71552e4e2529528ba9e4a91a4d947978a2ae245a36bf254af12ab94bc9b2963e26cb99e96e9f29e2671f4d94e5b8554bda99eaec2fe5e5898608d57b4e3b9b661a9f5112b1b29e7dd2d2732f174cd72b4a522c6b916d4d1d49b529772b) (br 144 (br 156 (k 2 2 0x58eef5f) (br 93 (k 5 12 0x8ea72a47527c87039a547f4ce3ed11953d26caf2dd3f) (k 7 19 0xb2a9d0321c974cd234f51b2fd4542d1f2b618caf2fc9b20ca7344a58fa3646c8d5c4a9574d1654a32e67a9f2dd3134e9f6546720c998dabea587397a7e5b92fae9a1a785c98668b62cac6cb752d5d53e7a9994a2cf5b1cd2f4cca3265f69bd54216ab2fc652bd634bd1b28d5f8faaa3450325d5d53d1f2a4a39e811d5e61a9e6727b9354c755552f2fe6f47))) (br 152 (k 7 25 0x49c57d675953b55c878da06a5a5ea4972bf1064faa6adbecb729d375754fca94eb3b16c1b0e3b9a2619f6a6a9293aaea297e1a31f85a969fa5ea9d1d2301bd369f25d3729c8328e3e578a4a6caf5cc832de16a5aaa9faed430bad6e36b9b0ab08ee5ca8aaa85f9a27d9324a9371b93a96a1a9e91a064ba8ea689f1c54d8babb2b) (br 139 (k 5 14 0x13ea394efb55c58ea31f5768ebdacaaca92a6b3ab6a7ea7cdd3908da92954e55e61cacb7) (br 133 (k 6 14 0x2eea292e4c9865796e51a9f43575872b69c93954523a7a76a1a9268a4f1f04ba0d4b56cafa1a3693955a4afc4a946a7a865b97f37) (br 91 (k 0 0 0x0) (br 141 (k 6 18 0x2945b5454e9d90eaba4e9f9b68fa0c56d1f28d574ed5693a7c0826928ca55595f474e4136b9a7ea755ccc7d91607a774f54eabb0c116c32763a916a8a7d3938aca58841a7d36bf12b2b) (k 7 19 0x1376355d28d634ad4fd4ab291a925dca321d6d524b119320ee6b7ac629c8351c874ed5151947aee268a2bb515153d58c8d818a39394f4ac8348d5b9c8a39769ea6ed15b4b14e49cd74a2ab2529b74fab84bd3d734dc83a1c7d654ccc3))))))))) (br 158 (k 6 21 0x5d55d4b50d5d4fd75534874dc9330c4d2bcab32c38a624da469595e51a9a9b9868c9968d2dcbb0698cac45895b51ca71748d32cb12dc9fd484b95e4da8e9dcac1b51a9f2c6715344daed555cc4501) (br 166 (k 7 18 0x3bcad4550c53a6eadb1a95c653951d2956456e56a396e53cc5722aa9e859b6a19364c97e8c90e5b8e26594e16531544c3444af09f88a72b92dccb46e140cb5a6c6c4c6471564b949d314dd1a4cae299a876d1632963238ada4ca6e65a4e53a7e5c8b949d474fd5b8895e999a355) (br 70 (k 7 19 0xaa52ce53732c41b0cb714a659861646ddc96e2491238db469296723ac65112e42af1f4648f4bd5661a225ca7d310d14dd439895e519868da2265d1c8ca52caab2989293449b2e4cb655594c6bb2b01d4a70e5571f5c99701) (k 7 16 0x3f2096f1909f4057e2991f5d9124a9965ba6517294b911f254b74c4cb94a86b0869294bf1c5318ca2e5c854a55434ac411a471464a5888958091f4a53f04158b2b192dc7da949bb0c44c5ccb2e576549124da1638a865390e5ba3265c450136d7475)))))) (br 90 (br 128 (k 5 20 0x2869991aa395ead96e5dac75957d534dcbf41d271372b2a47d0873e8ba4e96ec0ab242dc55d) (br 136 (k 6 11 0x1c497a3e99a6c8d23ea75554553832589526191a2a91f3e91fa2d0c29d6246aa75f0aa9792654a76a5a8a5da66b7) (k 7 20 0x17f03344834fd474ed435455d2a3535b51f4ad5f2a48fa462073f3ed3e5faba95aaa2fd5b47e5e5d8abadb1ba9d64c3081cbd4b57d433ed4f5d61e61a0e68aa74d001c3d4d41e86b6a8e5daaaaf953652e2aea1e2ad1aa2a069d98648d1f4ad072fcc3af89b4ac8d4ed4b55d074fd2330d2f40e869b8d2b029d48d0730d1b4fc8d9384da6e9790e5fc3d4550cbb41d6f29))) (br 162 (k 7 19 0x47c52d2750d631e63e95a7f2948cb72b5652a5074fe4e5d95a4daa6b6ac69196e5489fc9c9b174192dc69b890232898adcd127c9b2a483b2a5321544bb93e4193658986a188b27d618faa29985150e5f11) (br 170 (k 6 18 0x674dad68398651a14d23c8ca9495b214444065e419a26194e9ca5653e5299d0c29e5552e429794f94a66b727c3ed3a999725392140d3b43d3e80a729f96e56963270c353cfb29e229c93ebea6351) (k 7 17 0x9babe3ca8e56c852f203432e483287234ccc329e9cac6a3a6694c6eca98ae29d86390a6e83a3eba8575ad4b61479889620bd4f24ca3234b1949214a51161a0688ab50f4052b1a298ce5331749b36d372fca92e64251aaf6541cbfa3e9cad6519632314ec3af8b8aa6d2c6d2f595232b50f1658d9b6978c64ba0ed2a5699ad70127e87c468625231a06839469f4ccb1236c357d234fcdb93a1551)))))))))

set_option maxHeartbeats 0 in
private theorem p4_0 : ClosedState 117 238 (0x80000300014000000000000000000000000, 0x248243a480000000000000000000000000) :=
  (br 91 (br 137 (br 122 (k 6 11 0x23481245495552f11a6d15e40a5eaaaf460d492ad4f4096636a5e9f8da8b52ca3112af24549ad807cb236a2cb3526a32d) (k 7 17 0x112a59034165575524b92452751d034dc8f4cc4bcf258ada5a912a085ccbe664890253d0354d3fa3ce498aaaa4a4e47825d2767555492b65e51a964e53723d492255e9188f41e9e13683a837b1373f2b54b2bd4912e56902a595928e0e48956bad3d31226b626d072256d4dd5748d4b5254f5065216246a964ea82895254d2e55999cb4a98d4a629b97a72a5ae6206632ad4d9f81d47966a388b2ce9f25)) (br 125 (br 146 (k 6 13 0x5458f4ed4746b1294a9aa0a76bf81de972956d3b57dcd351bd2f075349229a98646a24506529aa5e91a2a9b) (br 138 (k 7 19 0x2974f5fd492e4932b42e946772ccad5b69ab1a8cc32d4b953cf52bea20b52a035559094f2c45d27495a4cdd7d564a6902ac8f2a9ac6afa421de924ec8d5715a4ea9f270a35795348cb117471a49562c52b291629b162ababe499560ee8d5793735) (k 7 16 0x9ba47512049111658966a39564d922409122bc8b4bc9b2ad475557a53c57936a4d0448936b129aad962aea6e9ca9f2f29259a9e9cb0dfb292834941d39225372ac6610e5e0a297d4d41ad9465697261c849526f03254bd55d2358d475193655846a8e61aaea32ac9b2c69e18d2148d394a51653d6a53d51505214e4a7aaaa497b29224b55794f4846d2d65f35))) (br 131 (br 74 (k 5 17 0xeacac32d2d5312f54659972368d24d90e2d8ee4991e5aa7e8d25a819265a9232f0d249ac553) (br 90 (k 5 14 0xaf51a722d8deb9a969aa0655a660bd264d9dd5b) (br 78 (k 6 14 0x50561545595352f40cb94ec6928e6e2d91e4d9722988940d4728d4f46956948c64d91a9492ec591e55d3c89a093397cb43193728c9b2acee97c5493) (br 81 (k 6 14 0x767f1bc3fabc9b53c89578be504fe5590e379724d926772343f9724d90ea9ac648acc4c5293d51abd) (k 7 16 0x29cb46f1fcab1e49325ab1a6649acd531371bd1a58a629985ca4cab97936a9c0c4cc93978ea4a4b326c6b3d51aa7975a9af4468f29318c7f21c2e86a6b1bcab20649a6d0229972234b91bcab51c7f3b818a4c6926c775eabc9b96247ab6999263692e3f83f912348dab11dc9354d66204b31dd4f4d8de91))))) (br 89 (k 7 17 0x96abaa5ac5531346d2446f276a3a9647ae28d0fe892e4149ae6f413d5254cd2e229263f94624d1247986489fcb922d55454ad26c8724c6b28d372253958bf4aea5a92937277392245d1124bc951a1024ba9648912569fd3f619350b91a45d184653f8df3758c0c7e93a42aba52499124d91a1168d9892e112478eea7a364a56a825e84891b317aa730f) (br 77 (k 7 18 0xa4ca523244b9454b78d2488ea51a2a5697b0f2c52f235ea94a5a93a424b95e988be378af2c5154a4ad4b4b94c41fbd4c62bcf511d461a666498409274943d7a4fd2a9a87e97b3f24caf57d4b4cd2d1bd3510f4fd21929ea99a3496ac6075b) (k 7 17 0x634e8e22d9dc9125c8b116b12ac951bd3515b48d2f30c6f45a6649a6a4a83fa5237a75792bcad81a2d5351c494fd09d3a3f92a630a3aa6fd17d3a4aa2a7aa6a81a4cda98ac296a9e37a6a5ea464a8918da6b2545f2448724ea69483d3d53b5650f4d682a306d518ea2e91a5692611eaf22ca38ab0c2b553244237ecccef37)))))) (br 87 (br 138 (br 150 (k 6 17 0x20e4e9264391b51574856241d22d371648126e45ca419cd420586a8aee30d1e56d1a5895697a3e2059b12ec34bcb14c60e9bd3d25) (br 154 (k 6 17 0x8741d223c906c32052f26e3b916408577234d2049b5ad1f55e9ec328cd314d4f18d2f1fcb924c9b17d5947c26a3e4d9268156e0e8d) (br 152 (k 5 12 0xc2db49b53d5d4bcd15255353cab4bcc3ae90a5758553d02909a3073d446ab2ad) (br 151 (k 6 18 0x53eb65ccac29b714a49761cdcab26d6724d1f0b3ad48995972c2af2c88d31fcb9a7a42ac8938f8d120c7753e6efda9a9a3f92242a9630a429493a5684ed4c6152c914091aac9363b973071270f) (br 155 (k 7 21 0x15341c274d261aa658d248d5e525554839a2388fe459665891b510ee4591e4b9023196ab334c3328c5922c9320c5f47c79215492055a4883b8bea9a8c6324c834e96209a349068fb12bad4581484913d51b712e22e8338f49756c93344815552522ea63f9620ba4896b5d4695161ca452972588d22948d274b12eaa6518711a491524b15a8c35cd5356cb7dc69f4d) (br 148 (k 6 17 0x4954f55d073f5511c48554e9eaaa565ce4a87a9641d1cb13ec8b1732d48526d464992e699022e85d495556554d102c9a4a8dab34f296a6c88fd204592154b6196349) (k 7 21 0x1142149d4ec77184b14791a30e0e8dab21dd4b24cd14ed6756d0aad9065891ab3972a3926a329258ab28f1171b41d6aaeaeab7a36aba96a8963491c57d564acaa2aba968dae555a783f48b2c55325ea35b205132b6456d189a4a0e06f4592631a96beb2269234ad41c81346771f10fb895153e9a46afabc8528fdae95db6dc5955f4abd35792354b9dc9453cab20c8722cd1204851756b7d91ea4a3f21))))))) (br 150 (br 156 (k 7 28 0x454c4c354cfd224aed654d495414ad35052a0adaaaa2668c1d3709bcb8deb59069ba9668a7e5896d838972b469205fad0838ad65edb4ad4dc833f4d1ac9598994ba0a631f093a592e5ea82ac8b6988deabaa36d0fd5d839569f8cda82abdb63ea7ad647d0668a92a9a6e7ea4b4708d032b15063e58d4b5ad4f5466e97897ab28d3454153e26a9aab29) (br 68 (k 7 18 0x15d1a2c295dc4a6e598de58d4497a6e8faab29185a0a7e3083a81a4248a4aaaac2c49214c4f509d518ee928c2aed0489a3e3bca48bad0deab24c6f0d285274914c47d68a5241cee3f5160e86140a4aaedf4478418de45165214a56630c9340a345452f28e3e9ba52aa9292c4694ed5156c8183a8335) (br 167 (br 163 (k 5 11 0xfd156ab30c6bad9a62c48d5cc1c02e069db16b354ca0cac98cdd25) (br 143 (k 6 13 0x41d2f5cd36258662e47722d5658c0d4105262606b595b7eac658a8c5c9fa9aa4ad3172ac94690a52a0c4d2b) (k 7 19 0x4b91e4dae41652b504fe4b91e9d116b130cad0f555c7f4d4ae9ba3541378d2b99023e8c38193a97962469412d7531a57352c48ac459a34a38988d90b5366c815acb14bd57235369a9359b937479561ac7f40d3b5dc8da8cab5cc318d62db0d3783d6c58825d8651aa35b4bc7783aa6aa859a355322d5589a6f29))) (k 6 17 0x28cc3136698d6ad9560435b10d3f2ad869789b58c1c934953762da356cb92ae0e48ad697a4a4988d24d9b2c63e4bd37035055315fada3ea890e299536888134553c197b13)))) (br 154 (br 94 (k 6 16 0x378fe35a8c98ac6a3a4ca51dc8b0fa9b4ac4c65e34a52a08c4908e2a58d6dfaaefb4c469518fa5292e624a525c7d1ac9b2ad378195197d3c4a60652a8297aa234aaaa4a5739) (br 166 (k 7 16 0x96acada95aea98ac75b1dc95aae92ca41468d83abe5cd1d3f22cb1b12bb98d7d93683d6d25909629791e94a7eabd3c20f51485715254f23cb1528f25ca62312533909194a764c52f56e0e45a929c95b4dc8326c7751ca35c52f81962b5) (br 70 (k 7 21 0x16a4d9123ba5e9fc7c1256697abea59374f08b18c6520d4697cdc4856697a3f31485a35455962d3f26d874bcb90ef73819519da36959219ba9623c52d3790a7ec3b37036357355c894ec932d6b707081ada5608b4be9e838ce49d6c9b20c891dc8790ab2a89594955b4dd2b17759a6e699874f46d5194bec81842a624bd6d2b1471f635471475123e9e4d9268d83d44906f5) (k 6 16 0x15b20e978dea89625c8d251d56528774dc0cd324c834e526b19a64190e9d96a4da5ea8a3e3489121d513b95140d4f4ed634fc831c51619cb122502fb)))) (br 122 (k 7 19 0x525370852341d4be1e9bd6c83966adaa695d1c8347c2eefb1dca3a48a5a88812168244a3ea38917e9034941cb1675412a3375654b44c40a34234abbda92bd4c6ea1474dc8f47cb17eae226eb9c1d6b46d441dc8b3454a48a9247cfc46aa68994658d5eda44d4922d034c53729f3f17accb3ac8ada9f8ee989a247a6f5151e9a2f7752c4b524489216ab29) (br 126 (br 148 (br 88 (k 4 13 0x19eb6aba048714c8b47d2b10f372148323ca3) (k 7 16 0x92d3c774acb5a56a6a073946ca7cfc43ad7372366451b58d4fa4912aba0e57672a388953d5f5353941e5602f8b544879bd4c6a5072d49bada56a7af2aba4ab88b515485a495d22d7149492d252120d4b410d64591f5252b4e4a8cdd257da9e2b69ba93812957149559216a6479494dd4f1fcef2f57cfb55c7d24d22479564392e909164e502204a78f2328ab495048f22c7d4850a418b2c3)) (br 144 (k 6 14 0x17b3b44d494bd375540b512bd91e51a9e5e96d41d4b412e422d5358e5e13b4f5cc8f9d97289d3525a0a7e9cb0aaeac241972a69869dd1c7709ba935d4e4bd97a7ecaa8f1f) (br 156 (k 7 16 0x1714bc65534d1abb2b2db0717aa6cdd7d5356797a6e92ae6b9564116e2c2a9a9b936689f4b50f2ad25ea09a24bace3eada9ba256108945ac4aeaa295b365eab2b0abea4b0a1570357c974ad6b2ba6e0eeae95a40df41a91e49907594de5e02a519136d2e53758c7c3464a2063ec2a9aa498747) (k 7 17 0x4fd5d25c814acd15a902a9d24a55ec1592e97d3cfb27ec49632069268adb1f0eeb6b1a8f9874728f9528f792249fa9eae8fab982753668cfd2b5254fb8b22cad45371575cdad1557512e4ea6f51ca96ab6a7e3eaf25b6e20fd7754d5b51d4a9da9341)))) (br 129 (k 7 17 0x13f2cd5b4dc933454fb8a7eb5a9629afaa495d9c9a5314ec5253f89ae6b3a769c9f6c98ee4c69e9bd4c54e72a68939ba962ce7e9da349d8ad9f6a49a2a524c972acce1f946c32aaa4a9ac5ad69da26b3a6e6894952e3e1571f5369f2f) (k 7 20 0x1415dcfa98912b6a7eaed6d792e48d4bca794a44a7246abab6d4d835cc7f4dc53cc64da62349312469a9c91646a8c44aa245a4c51d1c56c812457951c932d69a114b50fe8917c6f1dc9b53c874851ab32a697a7e9b92f8f9469d82caa655e4d374fc274aa95a9a35aba61d5d3b2a32f484a6a8ceead89352d2f525372829ca931f4ad5b408a55b41aa5751485494fd574ed5b4dd66fb))))))) (br 135 (k 6 14 0xb6c8d5328e4a2c6774f3d49351cbd40c872925891a24e6252d3b22d4f2c4ab52493479411265c90e489168da350a3492a5288aa4922b99268f9292b25d472a2ada7ea4a82aecc56d54dea5eaccfb) (br 75 (br 97 (br 129 (k 6 24 0x1730ec3a8da318635b1e57f3f5532e44d214be3b8575285e1f95697ac65a962c1a6707046d3d9f3fa521fa6e99aae33a0eb3) (k 7 19 0xeeb54b479204b157cab29e98aba5355196b06b9a5644a66b328c5891aa894a8f2b6082b0a664790a698f2a3946969dcb1204d19590aa6ac23ba2b4f175414e47905d42a3c59544b12d41fd0aa8972a98ee4996a9c97d66fd4d41ea96a62a9a24fd134be4788f55a5e4554a17255a5e9bccd5328c5317d4f51c933b96211e8551d4d54c2f91e268baa69fab113d02266ab2346d14c714dd6707)) (br 105 (k 7 14 0x4cc378be504b13f88d4a87f55a66c48ef2d021968d68a9629312a58936569732f07e449269c81f5895697a82a7c7d531625c95ab32c52f4945f2e5151f50a4582b8beab51d4f27226aa28aa52b12e4a38f94a23e5f495491ac834981fe923347ceefd) (br 89 (br 71 (k 5 15 0xde98a2af52049125a44ac456a14951dc0fae307484b50e45d5c8be38a6e8992a92ab68d) (br 63 (k 6 14 0x96d6d2949c8903e448e242a4e998892e48553e0f41455030ad7a8da7ea8281a72245ad96a6ab10de43ae24d4f242ae4d11bc6121c95839122e8a783e4495cad0fc851746f81a4a8d) (br 55 (k 7 18 0x5fd414848d4b5354c53916d40d59535133d45d24cb546aa6a0c1c40ea33707e81a6e9ca6a9697c44a5698a2c4c6068a9ea1cae2a0aae2a65344c951630322cd6559514090a589124acb48d57515485254dd314d4bb8be9bc0eb641d034ad4144d2554e8f4f13553c9b175131535c912a0bf47ea2a9a926f53c881214b52c4952a82192a66505176f) (k 6 20 0x47455290af4f1dc3f5419488ba6adabaab2a3a36be90aaeac2bfd6cab96bd531494954d49aa72a7a6303)))) (br 88 (k 4 11 0xba478ce3090a812b44d137032e40fa5535) (br 169 (k 5 21 0x1a256ab6408ba5aabe9191642a4244a8281c4d61454772ae94a2a8dc1d475cd4f) (br 151 (k 7 22 0x2e54f294f50ef354a5214c49ac95572a35d2a22ba6c5cd26064b51599a831f46d5b64c25aa793a98a6b1f19c5724e06506b6b7a2a25ab94a5155355b5bc9d2553999c1c83a3ca682d057adab294a9abfd3d5524c568c242aaa4aa254923f399685054d40a932d554a52e4bd7e89b92a6313) (k 6 16 0x2f49b2e51f27291bf51b494954d4aa90a5c91e08e4491ea31dc19224633fa9a9c91e37ccc53e5aaaa629ca6647c4e0e45a461264d8de2f9463191f075251348dfa92d0503))))))) (br 105 (k 5 12 0x96a4cab2349b1749d1dc3ba8c9baa27f1dd6344d334fe5a2eacca51372f) (k 7 18 0x13344d7b24c4aad4711fc47e7668d73a9a5a51e268d962a30954988fa52b79dd5b2b485255468996240a3c12a9da6e2a9bd6a48ace9c912b396242ade7aa8c9b2ac932555f4fc5d3f8712e4851b49517289a6255d8722513968ee42a6e9d93b3fa8c228d23b8ae43a451eb32a69fa5e558b32346d2b46b13d5b09ba34879a886429567e95a4dceea327e5196a42a449bac426a051ec3))))))

set_option maxHeartbeats 0 in
private theorem p4_1 : ClosedState 117 238 (0x80000300010000000000000000000000000, 0x248243a484000000000000000000000000) :=
  (br 138 (br 122 (br 58 (br 91 (k 6 13 0x1dc912552d4bcc3589566b8de8b08b6195649b1c536a63f836a62954690261962a31124092a47a4697003d7e5a7ea1e2b75397a624991a9b) (k 7 18 0x2b90e4da2d231dc812c54697ab422c7f2b4d1a8a464b52f24d36998814cd473ed2947d2349434d25faab54cb92e7275653318e5a338d6a991aaf9fa11a97a965718d3357d53569334c55f5cc8d18c8f17d534d8a491a9b2443f1346d23c451bc955c88d4983463e98a4b7325eb7916a4a9f534cd56c70a488eaf9fa9991aad2ad8e4c9a20a57e91a8f4b912c3)) (br 88 (br 74 (k 7 17 0x29d253731d1f116366ba3e4daa69b96e97a6657cb74cd5318d774a5a55b692a7b4327969565d635c509731c8f35cab27cba4990aad01248aa990ec72d497a886258e4596a34a525e6b936a991a45a765ba4f1d) (br 70 (k 6 15 0x5452d2e465045a3e4792ead10caf11293126b90af5aaf645a5a2ea0d8e7f41c6528d1b23c434b46b1748920c875996453d2d4ad3341d6617d368f95e25d2f24d1e4b66e4489122c9b2bd0681) (k 7 19 0x31d514dcc322c350f45d4b48328c4f85726d33474fb20d1f4dd168d82320d1f4dd467ea04913f8de459264190e579724f91e44a760c79398655d255a175296b5377e83fd663a8519415dcaa25ad565faa6ad42ccba8e8697e936a5))) (br 68 (br 168 (br 190 (k 6 12 0x2a75d4d96e59aa6958d22e94a9530d165b98e4d9665792ea3ada94ad5710639265ba54b32bd6a2e92e3c8c28d) (k 7 20 0x16e59a3e4d95661d75b511712308f27e9a25797453d4b26ca32a6aba8e4ba5ebb89594a3eadcb70a6648fb695a8d07156cb52ad9d2b577c2807cdaad116ba929530b34b9468d1749b27cab674654c65268e54a5018e5579ae936d196e9289a93ada46a53110a5a551f20c6d555952ea4e4dd1b25caf24eb696e9b91f95096a547d5a4dc8f4ed2752d1f4693771)) (k 7 22 0xa996f472acb30628dced9926f4b26d33056ac7372cd6e116ad4be4ebea3a4d91647a966b9364f9669da4f1d174ab2dcb553dfa99d5452dfa61af3250db2923451d539ba66bcaaa4da972d07a4a96699856ced4753c8f1b5555b96a16a8da548f1658d4ed954684aaa692d1c8b4bca31648153cd16564e9493731)) (br 63 (br 87 (k 7 15 0xc32dc8751c9f2e5314dc47a5a9893e994bc8324c1653e61a4a4c9365ca5e851943f586ad8e268abea396603efd47d3e69cd128e3a344fd9795aa52df373ee96544fd95a3645a8ead8c8a3d1b4c507598b3519251951f4bcc31dd3e49931419728d) (br 91 (k 6 12 0x4f926b32e48f4ec9327c99469469ba962cca38ea5e9508d25555524ab27d8e4bab428d1a5692f23) (br 85 (k 5 9 0x13e97a3a619e49920c7da223b9464c9728522c214ee59916a5) (k 7 19 0x14d23a9e39896a548121c8546a461b53ea34cc51d2d544fd95a4a9728d314ec8b1994b9fab89174f52d1a1336356d1bd2f4752d3b23d0f4c63a2b42051a3b94a2b4da5c92d4a89dc6c7742a8c42a44a6a6d3eb34bc2553b1a54d3f42aa348b54566bda9e4f85d235374cd2d21c8b2045f0a45326c9523d5ac712b5c8be9fab6a66a8acc9f344832952e45a960467e91a8f21c9724c56a7d8ec3)))) (br 87 (k 6 14 0x728d2157152435ab4fd4bcb74ac8f2b5472652f47d37545fa989474dc8b2b49b4bc914c51a4396eb5) (br 91 (k 5 14 0x36a5459a44871cd2f264ad11a43ab63988648ad45512a8b25c59b1c48d6a9b25a8f) (k 7 19 0x12a408da14a8c9b06f46a3a6ba0ea992d255252e49b234408daad3f53ea581747acc2d4852cdfa40a629692a8795a23e92a9647bf49526d114c65e26e3aa9aac4aa924f922269474c5294bc4b24469469fa36a6e6722d275a88d23c914b56640a3a4749155b1c5696a97916ad8b34ba966383690a3ca7c7722c59a5d1a4bcaac3))))))) (br 135 (br 91 (k 7 19 0x53d4b2b4b1565514a4b549c9b16d5754d4ec6949df6918236b867562b6a74711d49f4d9662cd472bc9b56d24a4c9446b1aae93ea78de5995a27d362254726cad8ecc44c526a9cbe3a468de43a5e39a9ea9916589ae5ca9a479a34996652cb54c55a2a74f24cada4847b1e3f902979626ba74ad24d5f37) (br 85 (k 4 10 0x574e93e9b51c7f4ec4fcc4ad47449aa72f) (br 87 (k 7 21 0x306b9966388be2189a4496249b02a3176568ea8e13e5c95a9b916a6a8ea3174b32c6a2979fcb50a5195663b9165c8594c55a5882254a9896ab32748b16a93b694b5b5474bebe8d08124d3a07e3b91e3f9269d2b48d27e569085ad4549989628e89d345971de5e9b) (k 7 16 0x12b224853fa463ba4292a529dddc48a351d2a2b10ad2c4934a56b5b69298a3a9b4bc25c912d48b214269ae4aa969d91e93468972b49b0970fd1a56a4c1dd464990a7f4f86769d7f14ca3a254f4ed37a9829254b9234850a35691b2712b2908f3758898ced5352d3726e3ab3)))) (br 126 (br 164 (br 86 (k 5 8 0x2756d30d335c5592ac61aa67530c7f51c93b8a3e4fa6ea5) (br 78 (k 7 17 0x1ccb52149b25cd32acaf47c11eb56b92e408a7a8cd325c932045d5785d1cd577710e5b9162bcb922cb74de9e558e6afd4c8324e43a56c09164792234ad49312bd6a9a1aae43ca94856b8d7699275b9569f) (k 7 19 0x17461aa6b353cb7926af58ca326a63aaa35a9e3988a92aa6b91724b9362ea9e399a63682443b1bcfeb6a4ab326c8b0b35192eb923d714f8af10abbabea39469a8a32153e7f25d8627ea6a5122b35dd5e8f8914f8e64b8b963956a69163b94647aa228e652456d2154ab52dc09368d8cc720cafa2d1b5451f5a9254ad4f30c6d1ad0754cd320d59534655290275))) (br 143 (br 172 (k 5 14 0x1a7745895f4c2ac6d6cbd2310657a764c96aa78eba9634ca559620d70b3547533) (k 7 18 0x554b25d475e5372c6a3e74b95754b48d7353cc4df59107b6d9d8d15fdad5e5676149753e5e92963574d15ce6f51276558da56972a7c846467697aaea5c753311d5dc9f4bed2c4962c8abeab963c2a9ece82256a690feb967479264ab2c46d1d44bc93c8a6eadaee469b5b4b2abe96255a96a2091428da46d6c9f296e335)) (br 87 (br 155 (k 7 19 0x5aea7698ea4a48a25912d42e8de4396e49b12a3a245d244b1274d18eaf35553c4996a688d14ea8e5891a40d340a5c0a9ec7a247f51c8323d4d2c6ba4090a4eca4ae9665691a52962166a52e49d344ad31ca6a7d44a894a9798d5dcd358c6b4be9ea68621a52f5a90a589514bd1d2e5212173b35) (br 154 (k 6 15 0xb4ae2baaa2acb0a545592960eb7abea69375b4bd471952454d2d4b14685a4775dccb3b535715295b1950a2068e215732b146408c69791a2ae855753b294b8e7446d4559ad88d2c52f55d9d2d5734f) (k 7 20 0x1dcc324c8313ace95a4296aa7aaaacaa2644275532b477aaa9f2f5cc812e56d83cec6182c4c32773b5b644b92a92661ae641abaa7b224895d5c95b550b1aec74819daf22d4b10c4d12d3552e3792b6a5a6cac0c6a7912b3d749d9daf2a8b2b252f2a78ee41a4b292a25a4b95452995a425554f54d732e52130e4b47))) (br 171 (k 7 22 0x4f92eafa962a8a72b214fb21c911b47556c812c4ad3449aaaaa5a762f93ea7ab692acc2aa8f83a4a4fabe97aacada7453df659a6a9992eb716da8956349354954757c9b27d2f1732b5d4551b52656d0ac7) (br 157 (br 146 (k 5 10 0x16f7b5d5532ccab4bd692e4b4ae25bb124496a63d7595) (br 155 (k 6 15 0x6956d75755cd692456d16297ade34d34d154c8108daea9a3b93a52c748553c52966b18aedbed258b3b350b92ccd3aea9ecab3a42aa6b693b21) (k 7 17 0x5693a8eabb55485235453516a56aa2528e25cab242afa56c859aaab4f1514d559294ad214a3ad81f51d7146c852b49d4bd4da7822a44a32acb731c9d18f5b574adaaadb0726ab1aa6a7b3a832e48b2758154cb131c5cd3d2f16663aeb5b2b6a2bf81d5a47918435134b553c75204b134491a6842ae4ad2451d576aa1021aa0d5b274d718ead296e32b))) (k 6 17 0x35d254d4712acb120c9b31d8f57c1dcad6b98e42e443ba668d9f64d9cd4b48c63a46938b59b90a558f28daaa9993a8ea4a8f54c1a43293a8dae555244852b51d4a4715c65628f2b4a4b3929169f)))))) (br 125 (br 87 (br 86 (k 6 12 0x1674745d24ca52251aaa829a0da6359215b9955ccec1273b59da6a991d54c8124c8b5b921468a793ab1aa76d2e6a28fcdca98d6afaae5b936a8a9eac92731) (k 7 18 0x2cd3790a368fab261a6aa481d4f8ee949fc52c6567581555535e5298ea24b126a8b0bb251211157957c1d27d123ca5238a4ab6926459628d0ad9062289e5192630a24b1468ba688e2b515116577928b79ba9e8eabead95f34c5520d022929b8aea9a0e41912d3689260b551d25252dc532ad1d20c934d91e1fc8d20d729d)) (br 99 (k 7 21 0x474feabacc9b23c571ad4927d1f2e414cb723d57aea4ec690a4ed5754c9f2dd298e91d47c8f5b51ab1162ab1d44451e418d64da92589168f93e42adab50622c92a689021987e398963190e839fcb6a62698ce9f22c3fa3caaa42852ae762db3b56c4acc521475378f8aec7d5508b5c90f2b22622ad) (br 91 (k 7 16 0x7f0914f88b5891e3a9b49b134348d354c8b2c49341e764d893ab91e8d1979da531d26ea5a4e98b0a838a6ab89b5357d4948d4f2c47f0ef1d2ba94a2291a3a9f24d2a48d8555d4f22d274c46f4793111d52eba4691f3b4452948d1222329475369d08d23c914a8ea458e253c8f22c91449314d536b507f275592d56d41d4f05d3fa4644a9e4fac5319da22ad) (k 7 21 0x6f2b53110a58aa256a9e4996ab354c0868f468aac347c9d11a4e986d312a1fca315d6b49c81485311dd1b23eb5936959468d90a95568bea48e29291d10b3b26d3553d49699223b9493c88d8d9fc1fcceb6a0e4789188936a48ae951a64890a8eac4610888eed39d936ad11a9311ab5598b91b51d34c83222698eead17c1a51ab56195f2e4712549b4d5569f)))) (br 142 (k 0 0 0x0) (br 131 (br 78 (br 91 (k 6 15 0x96a6d33134d763d3b524ad54d7b23d6f4ccd2a7ada988794849b23d1a9483d4cd5597b1e7712e2234b0a69b5248f24eba4ccd324e524cd294ed629514b1be5ad1a422b6931fc6f979639891e9f) (k 7 21 0xb92c52902b4f9028d4bc5534a37a5e56a7cb91550649a6e438a616d4853e31a0c9323d1a58902af25c3496241a5eab54d331063792620493579725254b55a669b09b14c8315cd14b91256868a62a992a3aab499498935194b4cd1f1fd2f55a22524b12350e528a9902a6ac6439a290db4694dc9318d492b49bae55ed3)) (br 90 (k 7 18 0xee59adb5146c9f2bc4ba3c5f21c9f3b95a419315ca63512b46912a9f244976388f5184fa4d666b821acc9f294ad8d821acc832b51f56ca3146478be56a4cb157a35555244d54b47d2f4cc48c454d2951a2ac7546d5a9b09f2b5263791e889365b5354c44ee5eaf9464fd8c861dd5eb7) (br 86 (br 91 (k 5 14 0x2651aa493e6190e5891240cb431e5aaac4459a669b9573b1e4771864993e90a5e5ca624b936af) (k 7 21 0x24cb317d934853731c589468d92e5794aa6868a7e569bd45311272f4cc25c8524d66408ee4f932619112152147d334dc6193e59a9a3fcb58e4b5214bd311667f25d1f20ca8a4cb957a346395e59a6649a6cc89124c8ba399069b8beb8a42a6db4952e4834dc9b24c851cd1a55a9e126969fd1b47d2b53d3721562a99314b5119798629e63524934bd5ed3)) (br 74 (k 7 15 0xab2dc7747c4d2951b1fcd312627d6e8f8febba5e698b72cd1b34c855c94a155b12445d588ea6d09bd76be9aa3eaca923988124c8734c5d226ee3f87728c832149b31c2296e519366890a439fc934f855d45591a649ac6558eab99784d9a647a6a692149326a5b8523a91eb958cb44f92e10f5f23cb953e5a52a767f27c6924d664a533166b1a96ada672d0f29990f3b13e931dd6e2dc5323d628d) (k 6 15 0x2cc9f24d46a9a5e2a9b45d0ba9725ec3214890b32e926a991258abc215535998657912aea5e8fb4c9b09daa2afa223c9fd666192e5c937699360ee8f8fe3789e4fabc5790ed348465449628d))))) (br 143 (k 7 18 0x69ced4715ebbb135d2ad952bb9d9d8c0afb3b53e5e4ef5291b5aa3947c295d254c75cd6b5fd77b6d443124a9166396abba5ea7ceebb254cc576be4e87135e76c6ada998c715a9f645a7490b92c54629a66979365453363883544b526cb9579a6a495735) (br 149 (br 78 (k 5 15 0x9f25e4a96ab6569265c96a4da9eafabc46a3c6d22c95) (br 86 (k 6 14 0xc3058d34da428f29792a15e4fa5a592d4851e5895e4954694d3aae4588ee97a5f4b26c5d224b1214954f91e4b93227c8b214775791aa5) (k 7 17 0x69245814a52511a929722ccb136ae29293641916618c369aae9f1a6972a2c596245aeeafa92aba6aaf528a8a6a972d49322c1254649962488ba47b5d2f1545897248aeaabb1d2b5d116a895e53d232d42d4b1599a64d9ae47a7c7525c6991aaf1354b4d04589a929228934831d1a4d9fc9f54c755557224e4dd55352359d588ab2d))) (br 164 (k 7 17 0x3892e55922a5625331a4c34ec4ba762ab12639229986cb154c9321ca7a5c8f126c730eda6996e6d2d47508b9aabe5592e5a94f3a86d698b54d98e5796f4d13e5982e53e438d6a89565b96ad716f4f1d5539d9361ae8b2ad632dc7916ec346cd32d55399ab423c775b94a99a8e9daee4195e4f9a69d) (k 6 16 0x5d475cd3b28d272dcb9184932d422d5149d66294932d52f6b9368d2147529e9496a2c9374d0915988229936978895dd2fa7a9a57cb402f5b94a57cbd36b993ea39a69d)))))))))) (br 143 (br 105 (br 146 (k 7 16 0x9b0aa651a55a82979363aae4a50eec1224fb044a7789475fa88abc19ca335d2f25cc17e87da8e893049b25d4a05e898899a28eaea768935d4f55a7c448fe9d92f5588d5ca3aa49823ab1c26a3a46b4495) (br 142 (k 6 15 0x93275314a4cdd091697a669c91abc95e25d6294bf4ab1c42c4d74a5132753e4d9a29ba947d9a266cd495) (k 7 21 0x23425c95c2ab4b92bd291ad2f240df571346726053963559a494922cb19494922537565292c53f032ab4572c4c141a26abb1633e152926cb148d3f4ed614489b2b53b1f6924e8ad90a7c6d528eafd444135729fa528394a60a9e9b9f6448579464ba25471615655e529629192e9fcdc9b53c2955e9998f49146ab0ca4c91a1aa9e19435a8a5e3694a0fac7244ab28d62b97e92b35))) (br 99 (br 88 (br 142 (k 5 12 0x11a8314cab25c93215ea369574b53f2ac9f565399abf4458c2b5b595e52f4e46d7e92a32c4d33) (k 7 22 0xa0843d45574fc8b949028d574751f441edaaca56888499164a8bf6d544757acd423c53d6a36db6525c85a98c635647f224f52151e348aa45a4c6d17d4f25c9f0af53c3525d0aae8fa3693eb92ae6a3a95afd09721cb95fc46a4ca8a2d5d27c532adea4a431564815b4854e4b91b4236c23aab2c2cd4ab27dfb2d)) (br 142 (k 6 19 0x41aac8f25cad3345ad3521cf54bd5723d06afe0c0f9574e48b3453b26d5e5ea4c9524a45a5e9b9827abf512ac9224c9a230a9321c8b468da6692d5697a4ac4d33) (br 146 (k 7 16 0x6b09f4bd9ab891a9b25c7fa8a7e48a5aa5abaabbd44da543f9d47d53c4492a8893553d3b5265ea08499f69b2559aab112a08ce2693e42b0453c9f4a463184fb2e5413e825a9f7aa4c49a254f21c8b46abc4330536a39069d91e57a624b90344e5e4595640e828887d0fa689eab6a0660a35314dc7552d3b2b69bae2bea76a5cbc88a92b8a7260d0526b5) (br 126 (k 7 21 0x4e56d634af4b52922c1a67294a241c54f114994f92e4d91f5121435135726080aa9ba34bd26526a7d455e4dccd94838a4d6155816d264d8be7d2ac9f33513350fe75151469366157d20559569565c82f46d498faa7983512ac7525e57a6e899aada09346abc972ad2f53d4b94bd4428ada92ac9569190f511d53725d3b9a89b949164c826c9925d1b353d5812bb2944adab5) (br 150 (k 7 15 0x2f4c13448f2b5612248b107a89363352689ada2682344a525591695027d5a94a6e9f92c8b3f95e1a93611a4d4755c41a254f08144ab24dab47522c951b4d14684fa54595047f5cbd4838a635a72ab91e44c0d415755122cb9584954dd331d4c12adea11a755b5294fd7b35) (k 7 16 0x13349ae644a7ea08c6a7d44916048f2bc892d49b18cfba8b5aaba7e99cc45055aa3956a7aae5793e29eb1ad647a6f5155e529fdb47511299a7e4192a5453f55d3346982369034c46922cab4bd3344441e52a0a2299a6e935a8a8a4d373ec8b40c974da569ca9e9ba469f9f683ae427d634d92aab668832ac9b4cc531115252b1ae5e223511b52b25d3e83a7293505234fca7927293ed7b35)))))) (br 107 (br 142 (k 6 19 0xef47335379cade60aba97a56ada4a4d9169995d6d5339d8a54956d344ab214794b539a59339f93b4953afd) (br 126 (br 151 (k 6 15 0x9dabc127352b6a24e904c1234b52b46d2e49fa59259d9359bd8ca4a96c4a429c97256a6b8326a4493a5cccc96a4a9bc4d4f) (br 79 (k 6 16 0x57d2d53c7f2bc832455910646946afa2656a94ab304a3a9e45ad2ae94695a76f5194b913a1f972a7a9651957250af2e526488c2359162347f518a54490a55cd4928fab5) (k 7 18 0xb90db5d1d43f304f509bce52640a524493a3b89d2447121481525292d41fd723a9024b55a3b98ca4a7781518de5c95a448ea8996a94d45215249d49420cec8155a7e544c8afa9695f49495694fd7f2b77353cad10e31a8d377709ca4d8922e06408ee5aa9e4493a29f394ed352752952d2520d4620c7129463494932b5368d))) (br 146 (k 6 18 0x4dc0d3e48a964c8ce9f862a78ba14d3b51d4f52ca327cd15293697a26af1d429546578eab90f526d234ecaf88aac579469d282b5) (br 154 (k 7 19 0x2249358ca3505614444fac651d44a8cbd372a22f90a9d93eb148d331d49520e51b04ae8ee4f90a9694691aac449b4519829989555a7297912cd222518bea09a23b8de45a6697a6e3e95e5596d5893eb5) (k 7 20 0x1824db0a950fe0373fa7e9f21c991549b2c51322d2a97ab4ab2bc81a669f818d231b4875ac9f26d5a41a6ea34bc02d7b57d8920c895af0aaea6e68a5eaf1225193e2f92ab1136ab96ae216a4592648a6e51a354f48d6357d6d224773453757d5ebf8ea488da4a9172d334a8aad2f52e5213b4cd41ada8ebf906b6d453f4a622f5))))) (br 87 (br 154 (br 94 (k 6 12 0x40c4d2944d8ca8e96a7a89a934445c9a243cbd7719ca326541344b51063ea92a09a29b4994b51038a4ca325d9b4da6e35b7f29) (br 90 (k 6 26 0x25ec62d8de98ab2328c7514ec9151d415b467214a51fad1135033049922ca323c1dc9b5a45525d2f40d3f55d4766dfab690646a2414642a729f91a41bf51145a92b6aae33a0e3293ea389ab1) (br 82 (k 6 16 0x18c971dc87234932c4d65591e9f906378eeaba8e0d651a0c6f215475853e19c5b55d0723cfa268776455b22d3f5056d8e91a8923ad1) (br 142 (k 4 9 0x24b696271ac8a7eda88b27c9b4e562346b2fd) (k 7 19 0x10326d1247d753f55c832dac6ac6c48b120cfaacac29b98d5ccb4a312f4990608b49ae6a253c9f20e5260925635471a5294bc2b840bec9b51d263b93e7d448a79728b55c811263791e33a725c936419f49f58bf43d4923884a3ca4d574c49926ea2268c2518f547a9e0be819729b1349ba3d3920c87195623b8389ea930d44d05c9923c3b21c27deaa320c7714d128d))))) (br 146 (k 7 18 0x26c52d57a0a5a98abaf54e440d3f4d91e459129c8e268ad4a552425a3ba248b2e48f468aea34711756a4453aa485748a4991618a254a68d440e9464797226a8e68939624f54dd47344a549973495b53f20d295cc7d23d47345954dca54ea7615d206fa909a3390d1c4af252cdc3ba266892651d1d3f4ed120ae90289abce4a32bb474bd374ecd12763afd) (br 150 (k 7 19 0x3f95a689226117a41a752923d1d28e4eada1a692fd22c5853f7ea24b10adadb5194ab227d312647e8fe9890e9f93241ab54f1628f2da7707746936459fa0963f91547a8a6289c2947225874fd5b5eeda438faafaaf414dcfd06b594c50257c7d4dc712c6ba1c4fd584854dd5968bd4b9) (br 142 (k 6 19 0x832b49d5052b2f513226b6a729888d4493647aba5891640aeeaca52c8ce49d252acad6ae9173f4adfb853442b75f44d375b69645889a247f9fa62f5) (k 7 16 0xa0a9e51a26b1a8e5eabe9bca458ea2c8a62aba7e81adb5d046a6e89ab4d11c96aac89a114312144d27c35234b92056216d5dc8d22e155d20512329515748923cb155d4f28c9357c812f6db39103474bc40aba5ea5f373269794a4fd26525256d27d5f4bc4bc896547649a8e56a95374ee42fd))))) (br 131 (k 7 19 0xa8c45031d4b14a4a799a28299b16a5906f53f93a5e8f51133356c8f27d4b4dcb44fc61245212770a5a89f9496296951345715753b7abf43d52e4899a5296a609a74e57b2d53151d4f40cb93aa769f8cec49323192e97a8efd5752d20ccd40ea228e524a80eaba4294b5b5b483255122da892e4952d53e08340972a893e2fbf5495b4952d56335) (br 79 (k 7 19 0x116fd4d46119c9720cb9124772647112d0d245bf49b1653125d7144a149aa3a4da5444ab47aad4cd2f4182851e51d4d9a23055a5c8672e4bd48d3b18ca3344ad56c837a9fc54569584974bc8122d3b344ad2d5fa8892a9d) (k 7 15 0x5456d2d5395ad8928d2d2f490c442229b4495a5e892ae694adb0356d473fbd4294ee295363a8a61dd124a9a29491f3510a3d47f24c779a90290845a247f28d5f9ca525f4d549274b9316931125316b5b4948f1129cc4e5ea3bf4969357e93ab111226b5728d5d2b4a551dfa4aac71d))))))) (br 153 (br 78 (br 136 (k 0 0 0x0) (br 142 (k 4 12 0x26d4b5b9ae4d91e2deae959265e9a3552953b) (br 150 (k 6 16 0x15b5552b2555a58ab2a4ac25e8ab43aa65c845aac9b54d61524b92c5ae46cbc6bcfd5f13f13477d38a64da26a9a5eaf92f44d1246a82b70954bd6eaf9128f16f23) (k 7 25 0x14d14d22cad22585655717ea26c4abeab4dcb934c8f59d735b493335035bcb9a0abed6ad6b0ae29baa6d3912b72da589a668907aa90b294ec4bd2924c7f5455f6255320da7aab0a5c9a295a46bd09b5b54ba4b5244b2a9ba56b50e73157495)))) (br 88 (br 142 (k 4 10 0x95a265ba6e3e94afd31c954ecd7) (br 126 (k 6 12 0x126b313c9b2b47f1ea6091a9b94a8f2e4b54b6c2f55b4ad554a52d60e09a4195ab3294d32d6562ce269ba5c3a96a9a902b7) (k 7 17 0x8d49d1159c8b4ad5d0feb7936ada6e40ac69fabe5045a92ec98ce3f90a48917294692741d512cc5691a9fabe3e96b11a6852a56d2d455f4febaaa831c97b6a354d30426d252b5755548e6af5226a4888e552aa6ab2aa847a3412a30dfc8f22cff851543d26c6122d2f35cc346d453f097e359b51e0eaa916959133509b899869ad7d537aa472d))) (br 73 (br 151 (k 7 16 0x48aac5cab4a5a4b5cbd2d51130cc725d030638da61cb5117aa729097abbd458b5bd4b535495855531abd2c2b59ad4cc32b5394ed2d17b5b52c5cb5cb758c4896e5e96a9ad55fa3f5a707474acaeeb88afbd4c1256526ba220d11dd637eaad6123446ab55f2f42b512b796a3b13) (br 71 (k 6 18 0x85234ad254a51cd392e53b1f475345fa7a91a2798636a624aa22b513955b5c2d4896691a989025692ab7046abe44bd4314b539599325b8fa3d5273053557c9556d6ac70cb1d) (br 63 (k 7 16 0x292fd62459cb48d4452b4c4951fab69829692a9ba4639bd5350e695c7426a7a954ad214314752d599a6972ac0fd663ea6e9686239a46559825ea728eb1c4e5fa96a3a4aa229aadc2cda91d4b7555fa81a6288860cd56d2b5317a859a9555624c70c7559ae88966c8a6294adaf52f4b7256ff07) (k 6 16 0x59b1c9aaac9b2aa9aa6e9c99a9da628eb044bc6c8b19ad32d45518c8d4e5371c5663a94a3e85ac45392ad1d6388992a7aacc7aaad112e5394d52b6b9a64da635f)))) (k 6 14 0x475dd5126ea9a8297b032d15982bca5eab95696bf47ecad852ab134753106f63847c4d2b4fd31555668e986979555284aada9aaa72d474fd4c556f51eb11)))) (br 148 (br 88 (br 126 (br 155 (k 6 23 0x93a8a96b194648a7e41cd51d4e541575795b4aead45d18e7534c57a94850d64892eae8fb5790a4e94a51a3c5b9b417d3f9a94ab3) (k 7 16 0xa094a398de31956599069f8da4298e8915e8f0a61147d5056d2149d40aa25053f605594bd535358e36c1c2c902a0aba204fb5fd232daf527ca5478135415e6b630c916151b52d3f42bd49f574a5598af4dd3c1bd5f9a94a4e946458531f6b6b193f355e5415d54752dea46d1d2750a4d9a60f54696a5293a42d6d3927d5f2b)) (br 142 (k 6 19 0xc75665a4191659ade4aa349f1947d294856956d55458d2746d557a94aaea6e578af9cbec6d14b0f) (br 78 (k 0 0 0x0) (br 135 (k 0 0 0x0) (br 122 (br 166 (k 7 16 0x932ad232d52727ca32dc93a6aa894a4993eba8559fd5748c9f44d273e96a1262babc971cd2328cb546a3caf4d6b69fa923f8faa891345ada95aaa4f94a5aa6cbab1a968e65be9e47a7e4994a4fa92b3) (br 62 (k 5 11 0x5d56b93aa66195e469369b8d755d27254c7a896b5449522d279aaeb2d) (br 150 (k 7 17 0x554d489a3d472ac831fc89922839469aaaa55a6cd729ea38feada9e91a96a9d070ad6b3217f41e82a5e1547a8aea22e6e2b6b6936d8a7f079aab28d27c268be9f85f478ea45a6e44aaa8518e458e6b58a697a6e0a69390abcada49e35635fd372ae2620e0e9a84b916491549b21cd75d5375e51a95) (k 6 13 0x13522d4f4bd7944d7f54d2720ea281aea167132155b5d68e1674f2467e4fc5ad456b2148b9b89323cb320e7f26c970aa8b2052a1373f55d8d9adb52b)))) (k 5 11 0x32abd6d4994a8d9364f9470707d1369aaec44855249ba0e4da9303)))))) (br 78 (br 142 (k 6 15 0x43cd727c8525c7d20cab3449b98c9b27d2b34cd135cfd928b7aaabc9516e3f92e9b9fa95af49292ab6a56aad5c2f4d12569697c4d2d) (br 150 (k 6 16 0x9f4bd2a3a91aa0adc7d214979aea393e3fa82ab113a7a9641af6a8d55415b485525364f89722683916b749c7f4aa6ebd1364496efd) (br 126 (k 7 24 0x8f2dc398fa31d24452645923c89234834ad374bc9325cab3b90324d1605da4a56329163eb5d3eb515e1565a92e7722c9fa4912ada6e36a945b936a59266b91e978fa5588d9029b4dd2b5cc89a08579564993e8d946d71828f25cb7a4c94154a52255e850555b56a3f902428829594abd) (k 7 19 0x25f071fd115cd3f48cd33050f53ca54ac554eed72049f4dc07a3c7d06694a9728d364f91a4798226d4951c7f24cc12ad136b8fb6990f3ed3744d4f4448923c7509b35c8955d4f56e62b8cbc6ba7c95206ad912096269ba9eb991e4b9494bd6d51e224ab356f25)))) (br 73 (br 135 (k 7 17 0x911d4d7294c117d375b49528d7d634c1469564ba9a4293606723d5e4a9468d5aa922356e2a69b4e54b136a6acd9728cab13688b5d494ad9b250af2f49b7d9732cc8b25ca32be4a6b84ca4acd35ca59ba4f1d) (br 126 (br 155 (k 7 15 0xa32ba96a429a90646902af294770a5216ee214b5a092da9a3a2f94192a965baccd32e67a9463e844a95215253528cb757b5cfa5a8ea4299a8e9ea369ae5754a919463b96e8f112af5ad4b505ea90af2aea926094a2256a6997b2f) (br 146 (k 7 19 0x46a5ec754caf40c6f1fca5039a3c8722c8525c6f3d6eebea8ec75a9022af39575355452f525472948b579472b08ece6a697a929a8b7ad846adc7da5a8efb15eb893e3fa06304a5a08b1d458b3ec859a85298357574f5545bd56d63a48baaa2a0a928edbe96b332246ab64caba818a9d24a314cf5a5a72d7) (k 7 20 0x23d9d1f4f55d4852eaa8cd51d14b4bea2aba3aa6a0d415741671b5355da08bd9c946abdfd4709722566b191e5287ad05574d5475794623dae12d2f5aabe4b956acb1cb71b4a3295032f55351e0e23d3549c47d2d477dd6cb7db429a5e3e986529464786235c8f294e64b95e08f26cb32454a0cd0a7117c8122cb73347d1653e10a4d1544f9f55131cbd1647728cc122cb71d5472956b49))) (br 142 (k 6 13 0x16f5323d55146448e74b25d2f51c699ea3ea5e5e9164def64fa6f4b21d2546d3934d5e2544693e4a9a74b575214e56efb55ccd) (br 150 (k 7 19 0x1494dd4d504c34bcab26e4785f46916aa9863ba6a41d3e891fc4fa544f92a9b23d6e26a8951d2335d7b5584292a9aa9a46a7d4b23d1b5cd0759829544b341d3535c8f5b54708d44ab3375255557bd51116e578ee4b9a2b989cd7caf5b4aacd60e273079b8c72de92bd) (br 146 (k 7 18 0x4b9a2a5304b52dc8134c4f8ee9792268a5647a2216644a7d3740c9b34c8b1238191e97b5d131a695344975295b6892abf93e5ab4a4797154d77c6a6aa6d457d2145aa824a966baaa34b46dea8d09f1366ba8ea4aa28dbd55757ada4b90322c9531c4598f351dc975a9f40376b9463ea26359669f16e7f30cab81a56478bbae63e9564ba47512ee619674b888a693f134aca530d3735c97979a6cd) (br 154 (k 7 19 0x15995a6eb54c493bd44ad072d49746c7721d6641d56519a61fd076b9f620eb53351e07d614634448546ada45ad442bd5395255f7702d4692b58cfa8892249dea1eb5b46c8f2d47d4ad736694d40d5d5b5551dc915255556e0e91a96a4aa2939f6518eebd15ef522cd335c3e9ae95aaaae92e8d9a644b36ee9f08b46ab298a4e5b9f63ba92b686d819075ce6e635372dead9162ab3f4d555495b5ea1f59ac3) (br 122 (br 141 (k 4 7 0x24f5323cc3235774bccd) (br 147 (k 6 16 0xa0a924a9466b98e98d7cb9d555118f7722c05f5999cc735c8b20d3ebbaa35b5ac27d02a3ad651ae698d4d4b14d23d6e4a8f2529af2f) (k 7 20 0x57d7b5fd3113e59916ad95eb72aca4a6c38cbd232be2db416458d57ea6368de5599ac39f6c9d4d5f30c7f35d2ba384694a6b8aa57aea4aaa76d0dabd3366e3366214abd26c753356baa8a5978479ae3b8fa418aa6697a5993657a345e9664da9436ad547a6d44b5aaa2faaf5554d2f46da8889a3d4926cbd2cc955b8164bd5c55f2b526be6ba474b))) (k 4 8 0x44d4b2d692a8a97114bc8f4ad37)))))))) (br 126 (br 150 (k 4 8 0xa7a6e27edaf55d5393047a8fa9c90a4fcd4ab) (br 122 (k 6 13 0x14d1ab691eaf2cd4b2294643e15371b4abd04ab2da81106818cda34a520c9f5990ea3a6e5596f35) (k 7 26 0x4d47727cc12acb70a34fd392dcab244835052f2356a06994e6e3790e4695697b0aad93eaba4b5d528431bd7d41c839098542855d3e9b91a3b95692a9491134859a9021345923487484faaf4846f19d0720c8d10e35acd4b9b9f61175d5a8c64d8da4092e6396e3a90a085bba8e31a9426a8c912a29755c9b2de6a5df0a55a5e4f96355d3f2dc22c9b5796e4b95651d4c7d92242ada9f1f6a9b172f5064b03))) (br 142 (k 5 13 0x1374ad5518c8344d2555c9526ebe7da6eaa94a4aada92a628da7ef549ccd) (br 150 (k 7 16 0x2dd2f4dc8d58d662f91ead9325b90a28cb331c7d4f8a331c8f2153f2cc9f61a5f072ae81ab697a831326a5b56b46c7f27ea8a5ea0981d6d6d750579aa5eb195e68d560eade14d12aeb35d50316eab49c53d6ebb956b5aa72f65c955554b89857d3f23d86a9ad697adc4fe0eafa5ebaaaaaf9bbd511) (br 102 (k 7 19 0x12b0a5a0a463fa969fa5e9bc0cd32b607f46aaad7494c72dc3fb0c08d66838be6b8fa9f81a56a7cd5811134d92e3b9464dd254c55552c811275b5754948152e266bd044c6aa9fb032f5b8ad89a48a969292ab1a374723d774fd312042048f89d056640d475dd7d18cb3a8aae9fa6240c1d2f46d4b4947f6184faccd71dd370c3a895b9fb628dc1e6af5) (br 122 (k 7 21 0x2264a88a4fd453f10b354bd714ad3753d3f2bc7f5dd5b5bc45a8a820e23caee9887961531c6d4495a6341ba8aa3682e307a7afe3fa4eba8af2ccb730cd135c7fa38b740ca3294d72bd539ba7f51b68a3a96abadeafa9e8395141d6b9be353f6b45524f6d9aa34ab09f44d5e5a9322265aaee4b916ce8f35149535bea4e7d) (k 7 22 0x471035f55f2952b6b49a2a8faadb0a88a34578faa7aae0db03ada235d2b7552b62dc9b2147d22d7781aaa93b269ca9f6d0af2dd4b4bca38191e95a267da222bd033ea06af27c8d3ed1334c871cca311a79154912d49b2140ee4f89a5a8a2438de42ad67d579664d9a655cd4313449552c9581))))))))) (br 142 (k 6 17 0xc72b4a51ea9f59cc34e4ab2dd2a56a827eac652d275b94a9a9565189a92a5bab73b5045f3d5634f87f8da72fb4fcaba729fc4c2b56eb3b0a4b95657c3cd7) (br 150 (br 168 (br 122 (k 7 17 0x61441c4c8f1fcc320d2b2ad1622c8f51c6b4d4b954d8e6b9d4b327d5d2bc7e84f8baaea6ea791e43abd7f30cc2534455251b5753735ea644e4e7d047174b3a6863966b6a96abaa6afc4d0351c2bc8fbda8e59d341ce270a2823aae44d1f48923c83117379aa3444faa4d91a12fa4c4d6126d3741c60e2683adcd71167f0d293237125589f25d073066a95) (k 6 17 0x24cfa4d95475605595e55328d7f2755527d6d44c5d54cab4aa6e7ea264391a3a835cab4a9871124c8d5c85cb0a95b693eaca82a68faad)) (k 6 15 0xb35347d1ad3920c8d1594e52a618fa42c1c9f4ad4110b112233f10730cb388a4f550a659912558d65791aa7a6e418952154d1d4891f4832acc3234af2da9faab3583bd43d60e95a6a9cb0afd)) (br 78 (k 0 0 0x0) (br 126 (k 7 24 0xd32bc8926cc72cc3e91234a0ea6936b526e851d5a5554810974683a559461484b95657bd512654a31348f5a86120c891bc5b1346911434abcfb0a51e55a9ec740cfa2bcd32ac934d85ba0e63a4c9b20c8f134499f431184695c844a2c9b5287d224da294b55553e1264d41c8323c4512e519361c9123fa0e4790643bd53f2955559857b1cb71b4ab28ca50af83906939f6519564894a8927e8f35) (k 7 20 0x89c9d63a4d35554ad5d46caf5054b2cd474fd4f31d3b28c174a535caf1f65631e5e519fcb7aeb1abaa4e4682bc972d4c7aecae9a0c54d506db510522b73f2bd2b53d1a8daba608ab5347353caf214fa4f98d1545bd669f95e9b97241a346091657a9e7d2249f255a509bbecd719d11304fa519665c92a5bd7555526a253ca32bcd75cd8541d4d09f254fa5289ad4aaa63d45495acd539)))))))))

set_option maxHeartbeats 0 in
private theorem p4_2 : ClosedState 117 238 (0x2000000300010000000000000000000000000, 0x8248243a480000000000000000000000000) :=
  (br 107 (br 104 (k 6 19 0x2b48fa4a1e9228aab31f484852953a349123ea6c712352722b1d1434f49f20ca35b4892d4951b52d4762aa9a7ef505644a8a9395b0331d35) (br 129 (br 146 (k 6 19 0x4a447d263a93a4fa948f8a6529324e8ea96a66b931d2b3d51aa7aa6a5a661ad3e6598e5292a4b932518ea5ec8d4ad3aa2a9aa4ad415d334ea8a00525526a893a9b59d33668fe9b9eab7) (k 7 16 0x26ac2519829d96ea4a9e9ba636d5344de5295a3e52847e6aa0ca4a34cd6aa7a9a80b349d2b494a666388a4a932958fa2668f9465b9378548426c938fa552756cb409b9ad057129531264b58f9412c4a51f45ba56a4a9a4f94698ad535948a7ac5374c4c12d53f32e66f5)) (k 7 21 0x27a8da74b91c48957d2726ca5304b72c44da36ba962afa4e5bad54d16b66a3a9e96a96a4b1108fc44c15c6824a96a92c4ca097266a9ea8a5a92a2a40a268793b2b4cc3056d24b1d4553d5352d206033526aa7a8256a2a88a272124a5a91258a6a9ea2a8e93247cb949d4f4548911f4bcb92344599a264a932ad4a449c87236664f88a4aac4136468e35127e2a66ad622c7))) (br 135 (br 91 (k 7 19 0x274cd3d4a4a03132c51d1fc7a932a8a5280b2c948b55da7e49895314b94fd011de264c9ea1729f98a9892f3d3d4996588b8eaf51527a55ac2c495aa997a9dd3d1350d01628cb1114dd3e2a444934c9438e99a22665a92c5264cd4768321129514631a44c53a1de9aa292e31b164a5e9eb03) (br 85 (k 7 18 0x8fd153d2d4b78fe9b3d51d056b163e5e8d27aa7a38a3a3d54a8aa8a5e9ea8eafe9e8a31f1dd535bd36d11362b9168ea2aa4a225d9263f933210ce09b4e9172528d6b57cc52c63e97a8ea6c0c2d47f2c503a88871dd672c51b1fd364ea7c315294552568a3aa699a899263f88a92a89a5e49b14cd476428f) (br 86 (k 0 0 0x0) (br 101 (k 7 17 0x46a569f8f693a9ab5474bb2e493485754d8faa3a2a4aa8a92a4e818fe7aa3a345762f56a4ca2a44aaf2b1c56d49d6b27b214752549a5cb1045a5638ae51d214b18a9824d89b49cb124c8d7a8a09a33d4ac4dbd51f5457a9f) (k 7 20 0x26cbd334a54549909b5ea2a8ea7a909464ca0658dd481a9a9e93d24c7b5ed445a8f63e9329d14d4f4bda885a94a3ea1c773d51d59d150b5a6a62a49a3512f53d24a8aa26b5a3b2f24ac14d93a9f03192a6249ad4cd3053622a2a8e87d688da4e9029092a47c952054f5358a3f92e8f))))) (br 141 (k 0 0 0x0) (br 99 (br 129 (br 88 (k 4 10 0x954192e5b93eb52b5454454d15b2d) (br 86 (k 5 12 0xfd0129365ca647d969fd4f3349f2256d1b47da0a3e4aa644527c7d54d272dcc396875a696b01) (br 90 (k 7 18 0x51cbba7c0545495295348324c4ae6e64d4715d47aba72a5a4aa492f652aea3a356b8f91f57d395854559cb751e5e25e9b244ab51c8da783f5271f4fa9b634cc4963e959f6495675b5594ed4127dfa9ba8e3aa9ac1) (br 94 (k 6 15 0xfd18cbb099136991b6a2a0c066a9c8b0a6d3996a5226dfa29c7c5068a46aea9aabe4a87ec7e9f2b23f370bb50495305274d96e49d3e46a9afb) (k 7 17 0x5318c9351c1fc934c986854ec1269b1b45f8f925809f69bb34668fd3ed3e6884d53e2aa5a99b3475132afa931f66a9a96a9f2f4d92e3baec0ee348fa40a2449a5a80b363ea39a2ab04625699405251c63ea39f61ed56948a693a6e952342ad9a4ba9a4993696adcc1))))) (br 136 (br 94 (k 5 11 0x2349350cb99e9325a92a4fe3b1f3ec4aa5aa68ee8ea7abb) (br 90 (k 6 15 0x25e9b2dd4d0954da8e208ea958311b44d51e9a3b9368f92ea8d24691146d51e7abb49c892b49793e4996ea3a9a938a19365b9d55a4692b1529ab1) (k 7 14 0x126255475055646a3a95c7cc302f4c8824f96e155325948549286954749125d369eaed2711e97a8e7da3e3ed1f8ea571500d45a3a99a927d9492e46d27c4523c992552b28aa5c75718fb0efb4ad334b4d322d6b26c8f1719ea568ea8b1f49c23e9eb990695a8e61a86b5d262aad))) (br 128 (br 94 (br 90 (k 5 15 0x12b3ea92a0abea195697acab69954a8c69893f3551d3d) (br 74 (k 6 19 0x3faa6498934c93e5dd952b49d33deb1a1e90ab1a5a60aae38a529f8ea45a86299f60ff4f4ccfb27c9390a573516b0d44b49c9f21532b48ee999f71d) (k 7 21 0x12f24e6ac2a5aba8fe9928e3ea4e498fe9f4f47511f50532348fe6090e298c639982458f63f994410feb91a4319c4ab27c5d9567d0612063e939a84767ea5a42a4a7a3f9829398533132934291f6152b2dd135355150cfd49d3d5d4651f4ea9b0a092e45a86608fe9ea926142a4ea889a9685ccb559535314f4ea26e66368fa1fb1d50532ad))) (br 90 (k 6 23 0x113714a471655595854124d2b3ec7d2ec634d92e499123072a4f87d2157258adaa0a67354c46d524952b51312f4dd43656a245ae22e8ea42a4ab6a8e4486127cb926489568da3892b1510b3d) (br 86 (k 7 15 0x3f6428ea8f3f5051552c14d4d8e92f2162a4fd5c9998647a862093e66a62a08fb490574f55349d95b5a6d1345527134856569e1724293ecaa4f13a09213e915619419592ba395799cb47f59c89095ab594fbc29324a8afa15650da9921c9b2e47d96a86214fb4ac75545fab894353c96a869902b333ee2b1f) (k 7 20 0x2423b972479764b9835155c5d96260d3d1d50e3ea6a833512f4dd7951d692e54352d2d3051d8fc94458fa9e83e8d24d92ea0a25562a81fe6a96a5649a4a992c572852dc8fa565889923f354ad7551d3396a6e92a55490954bd3f5c4634da9a2288b5049f495722e533255253ed6e47c9b51c83494fb4749f55986cd)))) (br 126 (br 138 (k 7 15 0x36dbd7525d8719d472e4a3a6e478b94dd292c5a6495169ea14bb4dd2150d594755a4941dab56e5a971588d24ac8f4f97655cec97a564be6eafa4c27ab691f51494b90879e932a3b12aba7759b38b8d453d3454f34c7195a3a0ce49ae4891d4d126eb52ecab5c66b1f) (k 7 19 0x774fd2d2f441ac53b2f48f42ac29b976caa8a516564988b4de6a1564592e97a6e9dda579514c12364a68c7c127519793ea7a5a5e845a8a409a2ab234b528e9baed595c4938f88fa1545534934aca6d3cb558a43134f529)) (k 6 21 0x12511e58976a49564f93616a772e48527c692ad2a23d67a79a2ab91e5c92aa2aa2aca573b57c9b27cba93e4da4e45a155a2ce68ab4b12ecb6aa3575ad3d173255263f15136bd4fccd))))) (br 143 (br 105 (k 6 22 0x77224654e5714a5113d53d514951fca5305252c54722ccb1332b4548ea2a98a833511356a4a9a8e2659ea9494ad1) (br 101 (k 6 14 0x12e4e9a29ea567d184912752526d3d5c935609355892b4f50afd264968931966a4a9357da26688765ca56a7d1d574d56d25dfa4da229eaf495a6a9692b5c9364296315) (br 70 (k 0 0 0x0) (br 85 (k 7 19 0x66a8f254e4b12249d4f51d4b445a8a6688b1dc9d2e64a5e96a9ebf499968e2aca52ab99aa7aa298a820ee5cbf4cd9296a2c4892447f4d92b0328288a26809f69293b494542267d4f5152d4bd2b5fa4db4455d595453b514d1584b97e99a4a97a5aa7a12f512056d2f4a32551d4b6021fab53454f255494b62b35) (k 7 19 0x294bd3442d63c92e9ca7ebd4a9128ea5a0ee2a9e99a68cd423a028197a5451540cee51d3f4f56f7d9fc1ae6a4ea5649aae3dade3ba7626a40ad266a3a9da970194af2a29829693a9ea96a3a77255b47144d125c47d4eda25ebf45ea52318b53d53d4e496d05253445acfd49007113ed130f30318d0e26aa4a26a58ec6b445034fcce3056b4446b53eae9b0958aa2266a264e89aad5254a52d3049d345fa8f))))) (br 129 (br 155 (k 7 16 0xb11c59a80a423d87f519629992f6291a495414c53a892f44c93a92ae56d94aae90aa29297a97a02999626293a9525e5ea9a7a92aa296aad0c5494757ea92a295a4aa6a7aae4c51b4954e54958535514f5534c32b67e2b495979dc3189e6196230c9750525264bd1295fd4d4fd257e93258a74fe2f49d2c65ecb) (k 7 22 0x9aa63613d44fd249accc4a50127692b7a62fb0b5a024697b2d629125aa8a53662544a6b149f928c57a931a8916bb91aa0ace5ca02cd27cb5304773149d4442e244ad661d45415254d668ee62a8a4fc94b118a3b93e4e98640ad2a0922a2bf4ad3d5f72f)) (br 94 (k 7 26 0x6a5852a658fe99ac24b98a5dd3ca7db53b25f3f9aa86a3a922b52751c9d9e845bed6732d434fc9d2b69a5965a14750d3f4f497b2a6650d3d25cc14c66b2f0fb4a92f378ea8301514f52d451e4e56a5a14190bf4f5514c155cbb26d4b545674b69e4593e25b015c4fd28b1d4e4f5979370922f93ea3a9e559764ca3a4a9825ac04f59fc4c4e8ad16a99a929eaecf52765f11) (br 154 (k 6 17 0x16d05a9532d214ee9ea1a6ea6a7a06ba79124da549f7dc553f1271d4944ee2a47982ce8999ba5eaba5a26a3a5aa4afd334f5) (k 7 22 0x14153c80a3a9ec9cc32ed2931ab2ac64f692a9aee2b69e4f8954d823d9a4fa7e4da93652556d50c47c74991a4b95c49f2554f9d93697acb155344db2c97b16020c32b57751d5f8aa7f3d4e5614748aaa6b7a8e4ca7f374bd417e94951d415c545315294fc7ea029fa8f278994333541594fb475134f6222ca7e98ac69968ea87014465b21)))))))))

set_option maxHeartbeats 0 in
private theorem p4_3 : ClosedState 117 238 (0x300010000000000000000000000000, 0x208248243a480000000000000000000000000) :=
  (br 142 (br 135 (br 104 (k 7 19 0xaf1565fa75372a7272873d514f52b43fa96aba8ebd95a4e8fa4bcdc9556cab5fc9b494cba191a19689d7ece9fa4f1f0bf56da3aecec972b73d4be864fa4e155366592a898ab03ba755e7aa5e5f9974327c2be869e97e659469b2ce6226d2794af31507b3eccb47d595854b1f471514bd2552f4fcb3a18872f49527cf547d36bb) (br 144 (br 158 (k 6 14 0x49cb35d45f2f4bb2dd3e49966c195eb3aa655a865da375b0b74ea36c1b2c2b4bd28d6e93a8a8dcdc51d5f4eb3ab4b0b41) (br 148 (k 6 13 0x2744ea2a4497e51adcbb2acaf29452e8a4ea826b956a3adb132e6256ba9ca7f653ec7d58d394fedaa390a52a825fa4f37) (k 7 17 0x4ed3a5e8da4aa829fadc2cd329fa8289d1c4799655a864d93b458cb26cbb27e8aa9a9a5a54b26c57966b9844b5cbf9dad606d45adcaf2cd965dd0d5308f5bada8b2fe762cf4397ad6ca96da99773727d47aea4e049ab5535a54d2fd6eb982bcad5aca32af465fade873b26d1306d4a97e57a2665936b290f312ec1452ce77972b4af5b90e2dea65dcddf715))) (br 94 (k 7 18 0x15b264794fd395b8e24ba547d2cc9892a528fe4ea6c97a5e9d90e951f662b6a8ea292e5284aadc2dee62fa8e3b941b6c4ea69fa74cd28d531bc972bc854fcbb5047d2966e2dd7f290a392e93429ea9ca8a56a7f3d136469965fa6e156bf254bb26ccba189b9fc7d27) (k 7 19 0x9565ca4ab2b4f52ed732c51f0eea6996c18c646a3e45957131fc589769d805f255ba76af97ecd2bd2728eb72fe6e429ea89a22afaceaca8a4da7a93c554313d4a53729545a092927d1b2fd37215f693ac44a93649aeea6b3)))) (br 143 (br 137 (k 7 18 0x27d393d5414c4bd24c6d2b49d45525254a52343ecb19c9168aa620d19cad2fd495316253324e5ea084ca4a8a9626897a5dbf493a3b1c8f156359224a9a61fb25404ad0f56998265a4aa2d053e5057a689625dcfd43) (br 159 (br 163 (k 6 17 0x5764aacbf5275153d4d565162f52f51114a950fa9e80d4c8fe469224a9ea88b1cbb125405595a55b32cbd2fdfa5da23633441fc9d29525305294f53e4953d558de4a9a226596588d6d3) (k 7 17 0x27cfaac90abcae6fd1069d4ccb2a6a5d8bebd10e269aead10ea524ad12548f1624493a568c72f49d5e6866bc453d14a20d0131ccd4e66a5164e9989aa4a4aa7caf32cc76995d7a9a2cbb535d3d57f515352f52b56d7335ccb15a65b4cd14cdfb3b)) (br 104 (k 6 16 0x2fd3550d5e5d97e659364fa24bd2646d2342ca5798e4c9949fae8d69589aad2752513baea7a7ac54a5) (br 149 (k 7 20 0xd350d334722c4f97e93ced352952f15e4ca96f515758c8956d91a285f264972ed634ecd32527f2fcbb2bc97244f53e9829f56c9daf4cb0652c4bd2b50121cf59da86afa2ebafd014c8334ca32946345ab6ab895a3a6aa5c56bb1105767649abcbd254bb34d2731d59a2a9612f698beb390e5da7cc7a3aaefb4f432d4b34d6f576027a84fb4cc12ecbf35d2750d2da39354a68a9dd0533) (br 94 (k 6 15 0x2fab46f2fcab045ab55e63a4cadaeccb4cc9385fd1d2f2ac8b50d3b4ce6a4edfaa1976988999a9363e995332ac95aec0449aba9aa4e5289a5faf2999964ac449d) (br 154 (br 74 (k 5 12 0x116d723d274e4d316251976a39324f926bb31cb122d5955cd37dc54cd24eaba8ef513ec1) (k 7 22 0x575472ecaf0235264cd756b564fb5797ea192e5d936136b1abe2fa875b34c772732525b0156556fd165245564791a9ba7acd17efb26c8b2c55d23d574bd63304d3a2a4a7a95696a7214aaf92669bed274bcc12c43ed974755c41a64a2acaab91b59055abb479cc95fa0af34c9b7da948d32d5726501565318aa7a24afd4f59a9f)) (k 7 16 0x15697a5a9bccd4727c8324a49a8e5793f111f7010772758c2d6993ed1549d3752d3b49506afbf49da6696a6e97a8e5d926a19320fe97ab49524c9f15a9b11552c9f56936a0a4a8d2bc46b4e223e8d324cbb27225e6e609a649ab69d8ab58d14449129325c8f26c9f4bcfa3289f36bd44ed5aacc543eca463d7d6458952ec6469a6a1c95fa09243a623293e2aa82ad4949313ecd28e55a56035d))))))) (br 137 (br 107 (k 6 21 0xa099a60946328fa5796e4692a52c04b12b5332742148d274a51947d4bc66b1c95809633f45499cac4fd691dd6f51cd332d1199c844ec949fa4ad1) (br 99 (k 7 19 0x534bb2152b1acf54a4af50d6f1fa454b334cd15799a5e95a5d96e10a3597a7d9829291afd0934a8e656adcd320d3f4726c5ede4952dd612f4cd2b51123532949629ca4a2f5114e4f52c48f998fd688fd959a72f10e5592a28aaa91f41254aaa8b33596021eab75d8ab929a33f) (k 7 20 0xb32cb552359754d2951515af97a56a8ec38eea0ae628aad32c8f51d414a4bb274bd57c844ce02a2cfcf51faa191eb595a7d8fd3d49d295154fcad4c56168a4a6987d9fa80a5a9895ab0a721975559d4711cab255114e531514ad9f9eabd494b14556f2f))) (br 125 (br 147 (k 7 22 0x30d2f202a2aaa52ac2274cd2947790a529992168962244b13366b3b10258b2cf52aa52a564f9463c93ba393640af40ad9ea8b153344fa5477505613f52952d334e67657c954bd456588092b555157a27c954bcbf4f4bd34ccd9a9627aadc59a8a48a52aaa7a47a565f94358a6b3b51cc326c9f5655734e2a215678097ac7) (br 155 (br 141 (k 0 0 0x0) (br 99 (k 6 23 0x1a73b2dc77344fd1f4c130c2423b9325b8f6459fe76aba0258aa6ad3344c55a9ea9a46a527ea6a60bd41ea3d7714c991a4854ad3559c8b20cb31bc8754c6b8a82dd3242ab6022dd6248abcbb176bd) (k 7 21 0x113014a4c32c4d34f449899ab48d4a53d0935693a3ba74b330cd324c43ab49128e2a596525be7b3b2c24a8eea9a5e9eb2c22a8b56946489764eabe42ab857bf53d3366a12b014cd452ec9d32d7a7aadd2b))) (br 99 (k 6 19 0x24c54bf12b25404bd12a256b646a8698a7abface58cd35fd794e4bf3056294a4b3b15f59c77265114a907154050e6199a7e901569825d97a2cc915f93f2b) (br 91 (k 7 27 0x16199ab660a8657a62aeaaf554f5452b495098aaab5ab65593f65809225d95e65a224e9fa2e91e3f97644c05113353b2ac911e46d204ad99901a19654ed294e52a0afa1ab529a2c84c334c4057ab0a62ad996579a69ecd5253d4b1) (k 7 21 0x9d17d571dc7132d2526c7b1c54b5eaae9ea4aa29963fa7695c05352ec11a7cb130c4855b46e524ec14686aaa6aad9372117b4b46e02588d12754d4ed5f2ac895744f4acc34e4cb54d252c6aeaf34c95))))) (br 136 (k 7 19 0x454b3485432549992a8a93290b5c931364cc2bc792ee86af97ea0a7e69d1d2526d8ead8972aa3894a8b2ec95a1ab6a583b9ac5434d8e4e92b474949da4b3d2f65e17f474fc7d27d3b4bc8b4f541265256bcacb70b5d0c8f57d9561d2b294bf2565894a49996c34d62aa08cd31c954ed2f514b7999154e8a52764a9f97b27) (br 128 (br 149 (k 7 17 0x52abea5a6e65b0c9d14b254d4bd27635a7caf4ecbb4d55b1fc9b4c857d3ba0c9d37459274d64a4d65e99893a6a772c47e94a4b962af32d86bf2544991e4da5e4f95a61856a6a7eaa65fd1cbb26c8f2a69f33466b0e5a4bd252ccc3147a28c24da5ea090aad57857d1d434bd7ac7) (br 147 (br 94 (k 5 16 0x17d3f2655f27d363f8e25989b1de6a9b9334a95ab72941882706a99a66aa529024cc8b3fafc7d) (k 7 16 0x24a9f28a4aa2a65adcad15a66a8a9294abf06dadb32aa94a568b74a9559ba7aa1cfc116bf4bd0a999829298622d4a3e899a952d4952b3513e0955a48f4f51651acc6694a9fafc9d34d43126a9a5ed79d8a1a7a4fd553f4ed3a40adca32ccc35147d65c842cece5f9369aa866996b1676724d472aaa2ac3534d54115ac396a42c7)) (k 6 17 0x2de2ae4a32a769f294b150e7e4aa6e97845a8665ccca590b5cc357cbd14a8aae64282164aadcfc5ad7a4faf32f28d3730dfa19a45cfc97494a34f536bf))) (br 126 (br 93 (k 4 7 0x9f3455f2f2cc4f9365ea2ac74cccb) (br 88 (k 6 10 0x11655a6e9793abf204b751c4597e9f91e61841a4ca0aba8f2ccbf2b42cd871595b1c0cba3af341456569f) (br 138 (k 6 18 0x15a4d9068b3d6ba4eaaf2b13397ad6abb5c95afc5fb0cab242b751c30d2732cd795ada9f1166193e5f82b6765f966ab8d2498da7ad743d55aab966c395b1c5cd4d4eb3a9398e5f99655a6ab2b4559) (k 7 20 0x1472f52f1ecab4ed2530c5ea8a92a6ab716690abaac97a49a5e1ae63a7caeab73b00bd755e4fcbcf513e40aaed720c46a6c8723d5e7a9575990a61857d74855158557d4d3d58e65a4cbd17aa6a76565b9212dcc327e4f29)))) (k 6 20 0x8b35cd157cacbb2cd3726e41ab4932255750c975746d27cb36195f999365d9a2c72fcb70c72fea6959a327)))))))) (br 148 (br 135 (br 138 (br 104 (k 6 16 0xa993639a953111695244b532d2f0ee57a768725d4ba99139790a98aca3d93e658a9a9e9b8febf35d2f939369d25e3d8fe429666d) (br 149 (k 6 14 0x1b49d215132354f52c83b4aacabea48e65153e5fd4ccb2baa791a13758d75572af7da89492d53153d8aa2cec6d52d5756d975eccb4deba32c81a695144c912064aa283babd5715ecb6297f2f) (br 144 (k 7 25 0x13a9ba497e6b9974f52d3b51c2ce9e49ad7274dc1dcba3a8d6cbabaa58fe93ade1f8b6adabf490c73b25d6b24d47264af32c48a7d3ab7116269662bcb6926bad4d5da4ae65d676a3996c50b7594879da26a5a8e4db0aa6a3424d979ba9b2f) (k 6 17 0x6f52c9b55c8f1acb12ac36a546122d652d49db15252144d18a4385356c895754f12662adcda4d9623149126c9f2dc812c69a15e42cdd5b5654f52c5feb6a796243cec57d351b53)))) (br 146 (br 91 (k 7 24 0x2a74f2343f5ad5b1fc5b2bccb155315fc975ad3a4689ba6ae6ad912d4a829ca7e9baa66b9534fc7327c6f5054d1649b4c6daa294d5253960d454fd130bb534c4154974ea9aa8a8b2f0eea692e579464d92aa9a358a2f6adaa6b992a44a8ab6977134fc28cdccbb5c519564fa9aa490eb78feb6afd9b0351ca091a5cc5b5262dd4c951fd474fc4ad254f4459ab3) (br 98 (k 6 12 0x25c8726d4d3ec5985fc0cb355d4c8d146558de8991a15e8d2ad45535664aa3e65d1c8f26e6593a4792a5d97e9baaeb1adf2b26d972ac3bafe069e8815753d23d45235a32f) (k 7 21 0x28e9ba275728d7f53ea63f9a281accd747c8f32c898227575da928d926a78ce9f2bc68a5d5ba9b2e95895a7c8b4fd6311cbf32caf2569756e5e6ba6c5a90e9b91e55ab64ba92a7a3e54e8e499aea54c4a3ae8ea08b97a8e4fa953a4ad032fccb51e9a13eaf4680568d2ad4d52977534c5495156751))) (br 102 (br 158 (k 6 11 0x97d254b55d375757b47c7735d375b6ca939532cd7b49e9e6f1452fd2f4d9ae46a4e7d17621566468a7976bd135375b9ae44a4eb5) (k 7 20 0x6505baa6652952735c7f2cd47a79bdb55d4b6a644c9f42dcbb1647d25d0753d3f4bcab4da6e939ae46ad42ac93a990e4ba628f849d6c971571f51d131af4faf9763f8d64794690aa6a7a02952fcb319489d04a7db5490caad9ae3a9314492e3591eb55b889a9e5fd4d315250393a5745)) (br 158 (br 98 (br 104 (k 5 12 0x4ec7d4c48f26d1b55ea64b91e8f94698966ab244adcbc8d) (br 89 (k 6 16 0x2bc8f524b51746d5145f1f698a8b4726cb111a7146d5f51c875792e45a8a589964796a930734692e4999654d4f488baa485aa296298a7e4dadc215494596aab) (k 7 17 0x2ea3e3b93665abc9d23cbf08391647a4d47579365197e65a9e518e6318b64dabe14b061de768b1f69351446b2c58ecac0946a58daa3d056e0fa9d214a9a2ca355c844da3e6584edd5f622a7e0af32c97468ba3a924791b4ab26e15e8d17473389964b85f4ddb4825754f2ad65a292f2dcab5154f4fd4798847d074c52b498ee4da72af12e8fa72ab53c732fc6d32cfabd))) (k 7 18 0x730216da908828d49acd451f475344bb274ab1768faf6b6996931cca9aed1b22d3e24d1f5149f558fe3a92e12eabd4c7332d4597a6ca9afc2b2a793ab9abe98d956d04edbc8d27d31acad445d15365157e59adca485a208fa98893a2a5f27)) (k 7 22 0xabd3d4b40d3f3ec770a0d5ccb8fa9a7da2698a9e4ad1d272cd2b1173b0af68aac6d5cc932d48b49e2659a02a6aba3b9f6574fb4ee56a78a355d2b25d7f53116a7a269f94f30ad6a4ea8a8eb68dabd2bd4d2fc8957501a9a62242bd575014c53f4ee821b56ab70d181aba4797e1f53b25d1323cd12fe92a98aeaee80aaeaf5bd5165c4997acb2fe572f08947d4754d4f21d2bae8fab1))))) (br 131 (br 138 (br 104 (br 78 (k 6 16 0x51d7b1dd2b214256af4ccd73dcec4c58a69aa2abae76d5754d5792e0ed7e4ad4d2713b4cc59629a6bd90a93a5b2f2be939769f) (k 7 20 0x1ec9f23c994bd5ea52045da555f31cb52442d4f6a99a65985290a40b148324d4921cb32ecc761a5e6d4d4751223baf6a896641aac3bb0cbf0f48f174b1a4424ce2598ee1e91e618d648abd4a5d93e49d2f27c93594af5a9020bbbd591a8ae69a8ee478ba57a949162d340124392659cd54d4885a2a95609f168da3f8aabb214935f52a27cc37ab2ab2a5f2d)) (br 144 (k 7 16 0x5556e6194ac9afb6527d3551cb334d2f30f26a693a5b8aa2dd554bd472ac9d5d57d4a8ea63c444d5fa4a93a850d727cbf23d3a1155d1d52a2ac75528bb61d24a6b146189d235135b93242a565b6fa235354f92f528c35998eaf) (br 99 (k 7 18 0x30a854ac416056d524968ab30d534ac9b5c4ea163532cc7f53d334b51af55742a63696e599275da8a6669962ba89a7a8b648adc851dc450deab24c99cbcbb26c9f0b79da5e9ba26a1a4e59a665a12e49adc672c51a950be4793e9785cc9f6151aa792ea6bd55d08daea93314d475a8835d4cb721535555495355d264911c45d4c55eb5) (br 89 (br 97 (k 6 19 0x1b54d4cd474cc49154731846b23d1aa696e49cd55100398aaf4cc6b2dc8f4697e36cdc49cb4fd0af13a5a36a0c579624ba9a9696f492a644a92ab) (k 7 20 0x3f4b8abacaad6c1b1e87564959d9ae47a865ba66a7a3449ac419d2aba95ea6a5a7e9068da7c498ae5b9512453521557184b544d2726c9d956ab976fd2dd3e969334b562a6d24574fba391e55d4757d552549b5356344d3e524955895d99cac628572dd3b524de4984ca5513524b13f54d2ad3e5b5494dd7e16a959124c91aaaa6e9351c631754f27d135355f53)) (k 7 15 0x4692e4dadcd72c45bad4912a2bb2142c53324c775b93651cb4379464c962ab1769790a5192e5a9ae99cac4d92a4e889579ae2757e1068f2fd862657648a54b530c8335cbf2151b1865a96e4aa34418b526cb754c35a4bf45dcb66a9f))))) (br 122 (br 97 (k 6 17 0x9ab1a9eadaaaa25494ccb32fc46ac4cd166688e269ab66351a9eaaa9f4b4b5334b34497e1f48d53c6d54d3f23cb3629631b1d4bb4dd03) (br 91 (k 7 19 0x53d494bccd2d5559793eb992e5895ea69472d6a25e98a59a9e2d4952cd4f9c91e69c4cfd0fe4a8e6a985553d2f5054954ccd2d6a2489024c89531c9724da727127a097666a765f92aa4a6ea798a1674f4ed499aa8f2d29a206b55346310c7f504d32664e5e98a5da8f3f) (br 151 (k 7 19 0x12b2069ea9a7ea4e9f9fcfd50c752347ea5c554dc9558b1c9934449af4a531451d4181a9e95a7aa197b2258d50caad4549292aaa9eadcb62688a7eaf0838fa6ea484bb1d47314a558932b193ebf0912649b505134ec4cd556f4ccb53ed3181a92a9a7a88aac5588d6892ad3) (br 85 (k 7 18 0x88a7a5e8fe8d9514b5274934c893f4c547ca885e9ecaf64d3d55cc6998ee5998e888634453d1dcc5346ca46c954b4af28d623ec9551c991f4832cccd2f53f35bfaf29c97ab2b0e98adeaba86b6a826696a25ab5d0c9f3349b89a669dc0c49aa24d93244a9e53cd12655f2c45f2563688a663157e44513534b5254bd4f99b53) (br 79 (br 169 (k 5 12 0x22668abc7e98e2f96d3f56361d5e519ae93534bf4d6369da4eb99025190aa39fa4aac4cd) (k 7 16 0x40cd122246a563eaaa58a9a9699b5106168a722fa06499f6a896266a9f35112fd2fc9f89b151505766b97e66c7cb581a6a7da62a0a7aab91f1f35cbf51a3617695598a8a4e67244434ac795045f46d2626c8d49c674b4955ad4f51d1b89d7c2a2b1a5ac728d6234491334b55997a5f89347cd12f5574e5633f53d4b576206073b)) (k 7 20 0x17ac71d4a334c5f15b44d735445f8d9a6c3a6e88abcd72066b9025e9a262a26a9a5ccd4b5554f4fb29491154b1314bb1fd41598bd335413457e2a2af89266acd491ec75698219ed41234bd524b1578b13444bacc8fb5d532565a9329a9a288abc57b4d274706d28c9123cb13154910e48a4d66a78f68f8b6a7f1f55c8f3f5032cd3d4b5375d8a528c7d2c5035f89354c378faaba7a7ea5ab111eb32fd8f3b)))))) (br 126 (br 143 (k 7 17 0x5ad434bc8d58d4715da3a5e14b5d56cb128cfb62a9258d51574c54e52d25d375faecbcaf26ca35cc972c44f1657e6bc0c0565e3faae9c9465f932a398a46af45ed3c9fcec2f4b557c77b29622d47d5b53d524af57676a78b54f54f5765ec717e9aa02639564895f58d734e53b2253f51ca4cd5517d9654d5513347d5b532aed1c992ad27274a34bd5f4f49123cbb24cb5a6d6a215634bcbd4fcc726e9e9f) (br 141 (k 7 15 0x352beabd5f28ccd5254f35c854f56561941a9a6aa8a5a4199a9d82be76a8982c0a4c7fa4a9eb316a9aa5a1124eaacb353d0a1328926cb35798609c7f3048951d269f2a654d5f4ecb5a4a86ad93a3aa8e1d57e3ed8a66a9ebd) (br 144 (k 7 19 0x13a91146cd5044491a5e92291605914dc8f234892fcc7334bdb2a8e619d56d1223ed4f2bca32ceca3ea82a3986851434dd27535533eb2aa790ab293e9e99a4197b351765f9ae57986224bb53d370d46559879244af1249d4f8b3124995ea942d96e13526698934dcb7578b7619a92ad0a1865790a51d4c61d1d2f50cab819934dcb72bd6604dbec4d9bd372085a811d43b8ca299564da02a52157ac5) (k 7 18 0x154892c5434f57b5ad5b1f4cd1d692ab982be97aad861c0c49accbd2254a9ee94c72dcc72f491a4a6e5f966a1833619629e913752045296a4793ea7a7b954b4af89323c756189b7daae3f87f9988fad97e9f962448afced534fcbf9b9494b54d5f59d2269e2b33b4fe7b3512616ec326c9d54d3b1ed434bcb58192f54d3f5ea7ac5)))) (br 150 (br 98 (br 97 (k 6 13 0x1ec11a5f57a6e245463ac849349cb7518d6a38fa3b95e97a76999569fc0cb11624991e57a029f956b3) (k 7 18 0x4ed2f2fc0211dcaa1691b6d909624ce7e97ab24ce6a1629524cbf4892f2fd3f566069d9bc20ab6469669bada9da82b285da44952f4bf4fd27234d39782aa55412fcb31c4b2a253b23ca355b44978ef431cc9318d0344d56488774da7a0774baad7a2ecbd5fa769391a11aa1a7aa7d1c81cbd3744d3b579627d)) (br 88 (k 0 0 0x0) (br 102 (k 7 19 0xee4fa5e4298ea1913214fc5d93669a4e46ab28f8954fd51575215353bb297a28ea1c85ad2435d49d792f6aa99524b315590840f2a5ea552f594bfae8b6d56929fccc7d0b7062bb2354d5651f5f44f906a1ab2954dd3f2fc8f5da7651d3b44db5320834fdb47b53d4323551535373e966177a94fd5999a93352377502153ea1a6e63a673514681154b357512a495615576c3) (k 7 21 0x345654e54951d1f53c49977354fd5d1d5334f48988a4295e63966bb44d8550d3f25c555955947d472749da4d794c88249da228e5997eb74ec934fe660fd474ee836d2eab288381126a7aea999a22f87f3052a9d91a3a846d1d3f4ed434dd4d5247553d339aa4e1d57e7d)))) (br 158 (k 7 25 0x39a4e80cfc61c6d374acb34c493a9e3ba7cd328d12ae8d6908ea3f96e55936a497688a3e26f3549cc1234fa1571b44459aed1f4dd6acd0fa9d50449e629aab2668fa23f2f5b53557c632029f0414ed4c93a628da4c5aa4e9c926b7076a34d893a725ba4d593354f2ed66bd15e50d1f215472fa6e0a7a6e414fd6e4fd56a3c85571c5274c51b4e49c93636a6e7d5e9865a8b2aae5aa7e57cdd66c5) (br 154 (br 102 (k 7 16 0x55a654f34c21e0614ca359ab66392e4d92a2665aa7f0325d4f4856e216b6af8be81aa25bb0d5d2554f4f89f8f8fa895242773f544974aa92da809d453f59666b6aba146a496a9f8f94f909869baaabb) (br 94 (br 79 (k 6 18 0xb593aea9094aa7c04fb344d157882248d63b94a26ce2368fa5192a638f2608be5ba4c9faca5292e9cabaaaa9e959824fcb74d9a259a92aca62bb) (k 7 16 0x5196aab16ab7564c149d1b0be1f6a7c853946d3f4cd564fd3953d4340d3349e764ecb52547731c9b498795b9ed06608f23f97e3da9e51a66066764c9663b96f6509d9f69b90ac5578992d5654c56e6898e4da371a42aba2a902a393288a4e5ba92ac98298a3610e639bc8da929babd2753)) (br 90 (k 7 19 0x20d4750cb72455f4ccb12947d404b294a80ab6588c324d1b5dc61d4d6d3954531404a8a4e9da8ea1a3668d24fa5bdf46a63e999666180dc7d9b30eb680a9e5ba235d5553716f0c5b9306ea9fa62a4aaaa7b1a14357abeb2ce5875756f0fba39564da873f49e3e99db454d491f56d4996e6ba06a7a7e294b3545558895f4d) (k 7 20 0x12753c953ecb72fc8f34d86a196e9facaa7aae57cbf1dcb74fe765d95e8fa8f6d1868d92aa991f25537469375bd7452a76a8afa4787a4aa3ed12ac19d1b53d1f2352e429225885590e49a72a3c849d90abac0537579f41e46d4fe0669aae68aa2a795eae9574d)))) (k 5 18 0x546665f99454d366baae9d4acd39993247d55112cc4d9ae5991ea527d751f45bad4c3))))))) (br 143 (br 137 (k 7 21 0xd13ec6718d4f6545728cb15055727c8f49cd734cc7058d3646a8662cbd5b35e0668c943ba8e0172253997a5d732db475bd5b52d378185d95ea3c0c8d49d3e6685454151d574de5ea58ea55962a197693c0d8e6991ef51a2c193e9c91aa0ad6accbc5eab2a8a8a4fd7d735dd4956d4b4dd27314d781cb463a6e9398aa39af21) (br 136 (k 7 17 0xfea1a7f4528f6d2346ba7ccb255433e8aaa294aae81dc9b5d95e9f31c3dafcab5eacb35274136bb35c559fd274f845194d713e3baad3fb297ea19459791a4eb34d30e29e85ea2d632dafb5953d50cb5ac69faaea1a7b4f9a94f4f53f52e5697bd42bb4728eb99ae69cfd4b5b53e979355755125444a356d1269791acd6393b25) (br 129 (br 151 (br 99 (k 6 14 0xed1495335514dd312344c5854a97e46a6f5d2c5413d47a8faa3abaa299a98a829ba9260ad41f537235ead101f25d497eaba58d6b2d59a2bd1b25) (br 95 (k 6 15 0x30a1cabd58ee7f0974ca4a25a954b60d6b1849f22cb12f6ba4e54b2f556fd24aaba8655a6c4955d294eeb59364bb14929ea628fe9ca96fb) (k 7 17 0x1363892a2dac67719c972d49d1fd475ad2d10a4d99a4e97a5aa8e4aaac8d32c1f4776a5a751d4baea865e9f6a895d25d6b0fa9cac6bcd1d453ec872cb377e8c1b0ea5a6ea4a86b5b14fd264bc996a8d154196a620e258b0ec8a62a2a5d4b1455449fbf8d74721cd8a5b37505ea2deaeac65593eb5d45794c4b5abb4950405eeea8a834552e4aaf))) (br 163 (k 7 20 0x4fa96771952b5a9ea9c92644bf45f543b19836d3f5492f4cd49d3f5acd45ad152d5442d45293e8927f452adfa16b6d5457d4ad379a97a96d741576d5f4cd52d4555deaa497b410fd4f94a2c45e8fe5aa4e58a56449829f28c8d5752a4ebec6b9024f9f64c92a3f57aa0a5acb15150cab7aa4e4e96a5291aaeb449c88319d26b5a8658996c5) (k 7 15 0x26cfb614bf4b54b12b4066ab294a44aae4ca965dcbd29465524d749c9755e8afd0954aca5aea82b5b34177395256b6166a4ea967ea82b508d2f46361ca35dd277d86ba09ae5a9625fbd4575414498a6881a94a429323093a5893f7f4d9ab28d015f87eabaa4b1cc5504bf7d829344615f96a2ad0cf557c5f2547e85fbeccd5cebea18b568b1c1545f5955d2772a51a8268d5cc513e97b58eeab))) (br 128 (br 151 (k 5 17 0x4f9ae63b025f903494dd4750d6353d591f410e56a7a427dd1541145a4cb525) (br 146 (k 5 10 0xcd4d48d2d49b1f4a52ee7e9f27e4faca669a6a1a82c7) (br 150 (k 5 11 0xcd2f4cb2fd4f5f9ae6391e4a936bf8ee4c912ab06f9aaba4aa8a9f) (k 7 15 0x18eb1a5669b35432caa29f669afeab94f5f53e3ba9ea59ae4bd955d50d47908fb2fc9f53c975748d264b526d7a2f42d6ba42aaeafa7cbf958429123e8eeab4dd955143ee8a4b9a6a1d1d4f63bf421d6356c8b4dd592f52735e76a38a3c846babe4aafaa3936a7c9c12a893148f564bf26d073f526d61faae97a6297e69d1d6553eae2f53b2355751e8735)))) (k 7 11 0x5a97aab294afabcd349c7aafc6b95d6baaeb199b4932ee6c2abe95925a389ba4cd4d3a3ae65267693a9ebbcfd3f472fcd753c6d296e65f9569a99649a7c55bed779097f494fd2751d4353ca7b2d3b3357afd))))) (br 137 (br 107 (k 6 24 0xa0d7d874cd6e90a86b79a660d14b54dd4931cab23d114bd2b256819a725166a0a665598e47a4297cb4d12c515) (br 99 (br 94 (k 6 12 0x2670a96932a7cbc5f4ac6f4043ac9c9f2345b25c6b1f485304af1848b2d45268299a4eaabd65e9b) (br 102 (k 6 13 0x9b97a9a47a4c6324e9f50c26497978d61266b4f92ea9cbd2152c5f53c6b4d86b47adc4ba5e39926478ee0848f2dd4327d36bb11eb3131a8a72a788a5da8e59a423193eab) (k 7 16 0x12f29e5793e9791e95afa3e9565bc46a9a99cbc0eeb75370629d1cb30925991e3cc9d262d43f97a9e5791e95a34855149f29a7d2ad6212a3ed1c832ccb123c9b5dbd4a395609327d8723d37369376d2a2979479596ea691e99a34ab7ac5454ca9a926891e24d5e22d415fc8f4cd632f16f372edeb2d))) (br 91 (br 144 (k 5 11 0x30e4f91ea6aea69a827dd148d45450d9a818938a95ea3a8337) (br 129 (k 7 24 0x25c2c68a4b587545412d5eaa4d7c774cc14cbd7a8da4a8ee4491a0935550ca3d14bb4cd4d6693a29aa4ded4365c9892ea693a62d44a8a9ac292e62ccd4592d95995457b32cb12bc6d25d531dd4d6149d3d4bd17f99aa6b59ea3bd549f5254196cbd4b5cc1bcc512b2f18aaf52cb17aa5a99ae737) (k 7 21 0x18b4f51511405411dc6133445a02aaa223ba96a3a63534cd371ea62afea793a96a0299981514c55653115e36a8efb2d692c6a72a78c26592e36aae468ee66ac65aaaa4c92af59784b92aaa93293bd5332752d9baf525))) (k 7 18 0x5349b2ad5557c9f46d3955d474dc9d635434b424ac526d41274b51dcbb2952e9c92d9ba9aa3c0cd31537a8c27d8ee5d87aa2a9a9baae5290248b1571264891dcbb3e90a4e82d5f54f55d5b524772ec9d59515969a6d1043d4d413ed3755c8d4b58ac685da9e8896a974d8ee8093abd)))) (br 141 (br 107 (k 7 17 0x51d3b2ac659064d8fa31abcab2fcb54fa5a2bd2d4d4cb9089ea4aa4ced5b2ad66fd2c44d52b45521beaaa18d3554d3f2ac7dae81f9eb354bc7f53cd39ea5a66c441599fb029f1d5fa66a5a254b34fca3294992bccb90c04d1) (br 74 (k 0 0 0x0) (k 7 21 0x4045e9863e962fd4d5113d5252caa7a229aa4a7a98a40a0268d5c2be7a7aa6a88a0266a4b474ec3d53d1f4fd5049b2d44793641a2d0195a5a00795936fd445559089592e7a93245a6d7a689f619a52d25fa95abaaaa629e895a1df63ea22bd1f68128ef52c42f55d30dfaada5aaaabe7aa7cd11a3155fcbca086f3ed01265869d94a8899a29efd445153d53e4e8a9d547f4bd31294f5315351f57a30da327))) (br 138 (br 125 (k 7 18 0x16e999065996a5d90a3ba54c316a9953499aac18a7cfd5b49121c8f4a9767e88d54cc33b94332d3aaf8c5274c35796a499ea59458db54d574fd08f21c9146abcbb6394b371fabf2923d93e589169d8774e8b522d4957d3b2fc9d3d56e2549b17e44a7c8d30d8f27) (br 147 (k 6 19 0x4a94a6bc444edfa529266b93e638c55a9624a94f4ed248d16e6394a5fcdd2d3444596a99947534935556e9990e4f96aa5ae6b30bebf4dccba9a5e24cc51d52f68bd531) (k 7 17 0x4c986a69964d96a9f0a6479364fab6619069b9268b18abcb442289530d5ba8a9ebc9a645aea9289b2cd4fa6a668d7a84c90aaf1d49b2ed4924a9ba9e61a9aa4ad4b37eb1c2148b56d3751e5e63a665196665a22bf0915a8aa929a64991699892a9e99aea68d1d3b22c9b675ea9b89f24c9b13eb328eb51d4bf4cdfa27d3a1d49329eb1344bf2765ed7))) (br 136 (br 147 (k 5 13 0x16a46a5e07d3d552d56ea186d23458d3d8e5fbd44d98ebd30c599ae3eb349d17b2d) (br 107 (k 5 15 0x13b27d5d554cd2fd2536912699169da8e99926aaaba55e4a9ea5e66cad2d) (k 7 16 0xa3a563daec912149d50c4f96e95a8e3d986cd2f52d3d4b1055bd68e478899da7a5ee0c9157d3b264951555d2f4cd489eac0a862d69a4a87f2cd9a5f97a69d1c9b9586697b355160696b1c50c52e56a1936a5334950893349751606b70cd5db0a3a912c734e4a2dd2b334bf7a95757d5b9597e4eaba669565ea8f3f25cb79ea5b2f))) (br 129 (br 107 (k 5 10 0x12b9dafe3eaa62957efd4d4aaa8a579674707524e824aa8a9ac9cd1) (br 147 (k 6 10 0x9b505495554550ca2b349d0c74d06550dfaa297a012c350d2f26d8a28ca520c9ba692f2053abf2eac7) (k 7 19 0x1434acfd3444daba4192e9692aa2b2e5ad962dc89614c33446d4b563a2922c5aaa8e6698e0b762cb541334c718afda18a4936a399aa5555450afae91a4e976afaaac532c9595cbd6d0fa28d2f32d332ccb6add8a6396566b2a314336ba96aea4ba92b6a8e998771d6e6d4add2b0aea0a965765e669323e88a4294abf31dfa286b72f4cd294bf30e6b37))) (k 6 13 0x63cad3b2dc2f497528fa5bb5263cbd45336dac093a44a7aaa99a4a8a7b368a19a7ea8e9f09db5d4c62b0d334bd7e0aabd63c9cbab5d2d))))))))) (br 138 (br 99 (br 86 (k 7 17 0x34e664aa7657aaa4fc1d4722d512664a95e559ec9521e76a396a4c9362a33b4688b34d571acb92d54f26d494facb1f10e4f9869983720c951d48b46803699372b2868f8afa3e9230eaa27d6b2d4c35254fa88b727cc369c9c1332b5954bb8aba9091a47c8d4f4b1144752149f2d46d5c87f1d48f9068b23ca2ccc46ad52b2f05c8ea4f91261c1d32299169e81fb0d3321c9f256572d) (br 74 (k 7 15 0x4d50729f5110f1f27c4bcfe5b8b32c49f54c8b5466a99ada5a96637d448f27c5da6c7f4ccb12ed75752bab6a4a21c752656d2c4b733a9e2c4aa99895ac4b32dd168d0b3b02994d5336249f83a4a234b326d3554c9f2c54f4ce572d) (k 7 17 0x54d2b2455fb88e25cb32a49633d08b49d51a4a5e69912beae222b0a369d4a998697a8e4970a5b92549c9b22d1f4bc754ecb7b88b736a355d23e3891a4fa4a5b9acc350cd75c9564dae32f51cfb12655a871f51495a3f3549549a886327c931668d26d4d2dd1611292a3555535352e5491755e116419865993646922a3d348993ad52d))) (br 89 (br 135 (k 7 15 0x334ed1aa493ead1a4bb295472649b5949e8a3a7d763f92612f5322c9523cd74696f251434954d53ea613693272c449a9e5448b56ca8c9cbb2654f9da96a193d4ec8b2e49f5252512f2756d4f50ea72b) (k 7 19 0x1d4f535554852d4955f22c53d3e4d96a45cac932dc224932346b3ca864c956a5574c32d55114aaf28f3d34e6a2ec852b4af4f426d352b54ba8a8657ad45ca644cb4cc39588725cb72b45bb4cb52ec93999434acad30e5b0709f49962a1a9e12666968fe69846c956b53c8b2d5ae0dea7932951954d0be4693ead30d6e162ad4b57f27)) (br 74 (k 7 21 0x37aad2e4ca6c7f22d3b28ccb0fe4da5eaa88aa3a4ad723c9f2fa4bd0725f3329f475b53a1d55ab719692aeab5a8e99c9c2656e9394a56a342e6d72648f2ee3e544912d60e5b953295272e49713f8721d6335c8bb68839f647adcb12d4a546956165d4b130796cd44baa64392641946a196231a9e2aaa64bd457726d751264fa75355da4e9695a28c2e91a569465cad49349449ccdaf2b) (br 79 (br 154 (k 5 14 0x36a35452ec711bdae479a661893468c3449361e97ea5214ab2652d) (br 149 (k 7 17 0xc335ccb9d87e2bd3243a35491fd470a332cbf2ec9953e76a3ae71f20f4b0deb113b2521c991852d20c715f9262b5866b9625ac9c2bccba9a5a9b09b1c52643962839f64c89b5da8e9693a938fe5fd7c22c998f91e6ba5aa6a4e92986d3) (k 6 17 0x35ccb34cab2ecb72fd3d5dd6e4babea3ae65daa64957e418892fc838388fd1d5325c8941e4e69907979569d26c93a1e5597e5b90a469364ca0e49d3b61855cedf6ad))) (k 7 18 0x27a9391e99adcd35ad2f47c5baac9320cd72bc5dcf6adcec852349b5956b87a6611f3b2349b8f91f53d6b9391f97906ad0af43c6b20e7643e5ea693a9aaa646a4e4da94c303a8c644926d721c8332d532c49d10ebf34c8f9d8971b4ad4d4a51269ab5c9d06ebf23c8334e5e162bf24c6d4d4a534d872b))))) (br 143 (br 146 (k 7 16 0x24ebf26c7b1d4a543c89234af1a66b99a4d9565d855b4d272fcbb44e7e5a8c74726c87264b95ccbf2ec12b34b519a5aaad3b9aa7c13576b689aa4d56bca4e4da764491a3a93a65a544f96a699455454b5954157455a764ba82a893e49ad67a4c8632548752d3b484994681c526b193e5d92aa1aac8f1367f68d565aac6478ae898ab6e4974993f2f2e48d1725596a5da6a4aced9ac7) (br 122 (br 159 (k 5 13 0x27d132a2d31f562a799a5e841dcea2a0a4e2b5a6bcced3d26d43) (br 149 (k 6 14 0x4cc21c9f56cbd53e5e2d4bb34e763184fb4d4335c95a3d457705cab75f53d7329f3b13f47a888b234a358a67352c72f18cb118d3f3b50ca334ea28daaea3a96999af3d) (br 94 (k 6 16 0x4ec8b59d5b31c9b4f4af28c830a54598e4daac9f26b5143d6d5153d44d5ea596a9d92a504b5638c799a4e9309f4aa82bb) (k 7 14 0x3fa5ea7ccd274ecb12354712fc2a765cd045a9565f95e58cf416d38a54b12b6a218c8b4f4b1246862555122d412b5365784d1c4914f49369d74a893657a8a5d99aae956368499069e9327d3346d2e4a51468d14a558da47b4d3e35c9f116ab2e58e378934f9aecd28d6d1b4892352b35)))) (br 154 (br 94 (k 7 14 0x4ccec7750d1b4fd33a0aaca7a6c8308b5f98e57a7aa7aa32f2349532c6390e6695657936428c23e94a9f099255412e58e8d96d155512642aae4792955e255969313e27ca31552a41a7e3da826595ebb) (k 7 18 0x4ee669d96243ae6a1a7ea3b22a4a4ea2b1ccb28cab16213683a86458a6b11449323c713e91ab2a5431cbb1dd8d26d8531a4e49a9238946b288f26cbb504935cca31c67a35ca523c9546a7c5f9365a9414caa25aa7e5daad2f23c5aa5ec88f2b92353b639a65194a16397a7625aec632e46f35ca528d4f0a8b1c97264a323c635daad2a0fa51aec8f16a4294a4aa369320cbf34d3ecd)) (k 7 19 0x4cd435748f254975954f3f9266bcbd7727d4728f272433b027d7b2f58e929da8f514fca8b4c19a5ea893646a7e5a85dad42fab56d2e48d6389b34d2b21c834ed3f2acbf2d4bb4f93a46d331e5434fc52666aea86a3a7f452ec4f95e45a3655a7e65a76b52757b3d)))) (br 88 (br 150 (k 6 17 0xb731cc32acbf26d3f81aaa23d031fcbf24d5b458fa9e8454f9135987d95e1463d7422d8e319664f9566ba0e95) (br 78 (k 0 0 0x0) (br 122 (br 74 (k 5 17 0xa1916ad9264d976979575d59533256c751456c9c7ddb47dadc6bcd4155164baea3e96a8d) (k 7 23 0x10f15e4b95a299862a9125aa6a8d35c8920d7525d3b544b515446ab55d959563196e4bd2b8988d4fc23d5fa4ab4892d64ec746ca4a9a4d9122151aa28b2ae8fb5691649c8d2b48b498ba41d1b618855588d5bacc7d15f2b485959169782ecfa89aae5aa375f21c8b4bcad4d95663ada535999384890a7d90ea791633a8a9fa0e939767d9a96e9f)) (k 6 13 0x12f474cc6746d5123cab0d73e96e46a548b2bc20e9b49cbb3ea7c4aaa246b1c6ba0e31a66458ea4489a4696e639973d)))) (br 93 (br 135 (k 6 14 0x2a65f9125ccf47da9f532ac9d32c7d9970323e7ea189b51d4359c953b03fcec44d4c7b25d4b5dd437aa5e136f51533eaf52f50c9d1d67a5464b2b0a51d4955147f668f2ba95e4f57b21) (br 131 (k 7 22 0x16f3327d2b4ecc30b562d5f506a24487d2dd0399ad6c5a962de9ea1a564bab64f986aea7ecd97a426357ab695f350ea5c8ab27c892cd6ab68ba3e95e4e92f1fcb35ecf45b94c7d55d4f25d4b23d3b0ab23d323ea763acd44ccfd2a4bc0bb2f4ed4344d6da8a658e959354faeabca7a599792cc9d4cd3d5ea8261cb40612d4fb4fd45435bcdcb129eaeb4714ac32bcbd4cd7752e565596ef5) (br 95 (k 5 11 0x245564b936c71dca32cc9f1569da4295a863d89727c7f97a94a3bd49d) (br 87 (k 4 8 0x9d24c9f3e93a9ea6cb932c8f) (br 82 (k 0 0 0x0) (br 99 (k 7 17 0x24d72994f49f1dcab12b53c971753d9793e7da6cb3029a5e47a769f93e7109397a6e56818ce28f4d5944d494892ae26b501d97a8e90c4d5f1fcb321c16aafcbea32b27c9b1d49f8fe29936fb66a5451c9554c551d49b9585bd1d3322626f50054d532b69ea09fcadeab6aaa1266a96d447513efb4aa7abd) (k 6 15 0x513ba42fb26d2a4b93ecd3a96a35abe4cab6aa93e9d8daa7a74cb1355e52aaaa5a1f73544d554b55d2655b1cd364eaf45ecf489))))))) (br 78 (k 7 21 0x52c1c09fa42afb348f4aadd5db29215f8da5eaa695cb4d349ccb2d4534994856d6557e89a4f033ec8f1ad6e276bf20d6d25d564a96a69996a3a5725018d6e55aa29d9068da5669a7d9a36aaa5a88d2e48b302b727ccb1045465e209566596e83d556d4cc612d57b3d) (k 7 23 0x116cd605f63599625d7a369123e90656a5a08996a92b8a4ab5adeab90635a8f0389921478cb9ecbcb33d52b166b7956899362d51e23ebe9685b9367a8fe9391ea5b348d224b3a42a990a44cb4d357d355765e9eb1ca5015dfcd3594feaba5aafa264796e558ad97a7ad727ab7855b1cb34adea5b8b55e8ad969a707))))))))

set_option maxHeartbeats 0 in
private theorem part4 : ClosedState 117 238 (0x300010000000000000000000000000, 0x248243a480000000000000000000000000) :=
  (br 139 (br 98 p4_0 p4_1) (br 145 p4_2 p4_3))

set_option maxHeartbeats 0 in
private theorem p5_0 : ClosedState 117 238 (0x80300040400000000000000000000000, 0x243c480000000000000000000000000) :=
  (br 126 (br 93 (k 7 20 0x58efa3a8a1b2a8a40c7d0b555530de4990e3fabe9b8d6839469520ea759483a5e8332e3e25e4b9071f5253354cc395aab352cc0c7071050324c658fa4626a5aa569e29d6665942032bbabe65c7d332ce56a4ca468a72508ca9793299a52142a726553194a9b1f334e5299b850b44a3265292cd3395c745c48728c835252a59a52b294230d0232a6721) (br 133 (br 143 (k 6 12 0x30a5229a0ea1a4681a9cb51395866a90942d12e4c911d4d5326883c93283142a327d0353a5e26ab51e545214eabf) (br 155 (k 6 15 0x4aa4ca71fc815cd355988b4d5452cd5d5f9a24cc75511929ca7e429424597e22e069aca5474bd23) (k 7 20 0xc30b3254fe4c92e5fd4759d79265234e53f539333455d2657f1d12f73574952cca521d3f2654ec0a4664a763aa9f1b5444d67264a3b294bc2aa753247f52e662caa3d54a55367e97803e6128d654196ab8873552e5474bc147715a6aaa3902759a96115525cb92055db2b1aa7af3219ca8a2baa7af29996a50ce453a7cc994c1c93))) (br 73 (k 7 14 0x11716e3aa0641a46a3cdc5fd45294854b8fe3acaccb27d2f19659aae4ca8f1d4ed2346cc7b9a0612ab348d0331c9f4bd2146ca326ecb95ca44a89a99c8546c53539724196a2e4711dc8321450ad4752965a90a3a8a6a493ea76384854238b44c707968882a74a4b520d971f) (br 83 (br 142 (k 6 16 0x775ed1b49cc745d3f2ba90ac6c3a7eaa91aae89b650f3791d446cfc6126527a1ccc4ccee9cad65fa872948c9f18e49d334e5699aaf24d4c15d565296ba4ce2e50e531f) (br 156 (k 5 11 0x852ce9ba9f174fc9aca52750d1aceadac2af294a8a41839294a123475b293f1f23f23) (k 7 17 0x951559f99651a6e46a4e81d1c9f47d230eab1aa281a928b92abba4e287634ce9238c6d695454f4dd0309583a072113f27a3a461895190e81906a1acb4748c81a46aca0e9f8fcd448ea2a190ab2d14bf9328197e9b8ee5191a9fa465ed734d55b5352131d1712b4f4fd6d51503a3b3a1163fa8e9ad3d3f49d4b5141650665c7d0348d3f29))) (k 5 12 0x43aca31a8aa7a8445a469f2852b4d4750d69f49d1627da2cb4cc42942ab324a5))))) (br 154 (br 93 (br 104 (k 6 12 0x874ac750b1fd3f41c32e3e9f8f285a0e9f20d378ea3e99a0ea8a523ca929e906a710714d5530a7a65ad4b3) (k 7 18 0x7d8c62d8e2858fe9b91d5b94c0bd3ea981b8ea672b216978c69caca7d8fe51d8742d392d53f4ae666087f5193f070ed0b52d3f54d3329a4688a923e93e7d87f9e90e0d285a7261cfc9747d7b28c9f83a9c12a5ba9e3ec456a8eaca3a89551a7a1e51147d472d47d4f4875392b4f4871e47524d3ecb1074ec8742e221bc8724c9790a3a41d5132e564fa7a4f56ab3)) (br 108 (br 91 (k 4 12 0x27e8d294792fd4f1d5856d4e49f45d49) (br 95 (k 6 14 0x7721d494289aab4dcb90754dc834749742902a3474fb53d1147c7930cd14296a9492ea7031a22b54186a95a3a9910a33916979468da16a7a925c94e9f) (k 7 20 0xd15751d1e4711fc8528c8b2e413e7714d2a45d729989541a3b1f0714e636a7a3e07a8fa0c795ed4f40d234e51a4cd5d34479135552953927a3cc7e3a8b91f46c735553ea4a9c8da7a25d1aa7a5e68a468bbec419567d8e21658da350a398fe3ca9a3892f3d295494dd4f4e45c4974cd3951d2d8ea5288a9f4310aa35396ac3))) (br 133 (br 142 (k 6 20 0xaeae6309dd5528c3caca91d84992c2b8aae4cb4429eba38a6668932bf2cab4ac33714e68aaf1f5553f1c57354d2748d4b2dca35393f59a6eb4902a191b4fd6999aae01b612047168a3f3d) (br 155 (k 4 8 0x599464caae9ee1d4f57543) (br 143 (k 6 12 0x7529d9350d572e54f34488ad25aaa2ab89355ee668b26a1a07472babeaa34f66c935948357652b4ac291b0b39) (br 161 (k 6 12 0x294752552f5a54b1fd4f186abae699a96c34ed7363d5753d034ceaa4ccc358cb53454b2fc99a9e60a9d5b9cca523) (k 7 19 0x5ba7c8125ca34bc9faa6aea3693a46a9a66a5a147d28d4f444289a291a66a7cfcb790aa25a90353d234fca359652a7abaea9fa2290972b4aba1f8e22996e40946a891699a9eb30c35392a5c9824596a4c9a20953a94f1b4cd4f14a938ce4f94ead946a9a9f214bd4b4feaa2669fb2acca9f214ed575ce8e25d9951d3f53c01a9e999832952e7307))))) (br 83 (br 142 (k 7 19 0xe33345d232221dc8d4e54b5852d444711866691d0cbaa87370719ca669394ab4a223c9471f27f432353f8da4ed8a6e90b2ac6a3e3c8938fea1ab7735953347ec28889f344b747d11136eaa583c9547f4fee2b4cf499) (br 79 (k 6 14 0xcb46c91a9e8896aae9a2949a2b9a46acaa293a35558d96f3d2645968ec3a4e3fa5aa59825b9170727a81932938ee3f90e418e691a0e5f94b1f) (br 156 (k 5 15 0x25b4355595615614cd4b59d2753d1748c1da425c92668ac299a4638b0b1f54549) (br 170 (k 7 16 0x151a3a86b9ac693ac25988e68d5d2558757d5b49cb3264a394a7f1b40c26f2d4fcea28cd2238e64992a75346365ca9a81ac24c87d9a4932e46d28c9949c7130d072111b4a54b49c471fd8629a9eb194659a065ba6717) (k 7 16 0x9eb0a691f4714fd11246c30ac47e528d292d1264a311b94a223ca34a5143a7a65276192a4a499256061dc7d4fc794f4e64f527254771b4b51a28d4994610f1b49c7f1c53350c8d11aa30da9341c83a428db0a9ea4e65a86c33a861c8788c6d2d345075943467a96c8537252b2a0f1f40d2728d0747))))) (k 7 14 0x13d32c994e44ba363bb468198e9190e8bcac5bcdc6897241a548346c5d45cb5598fe9ca566198f331064c8a67d90e5a88ea1cc720cb928e8e9fd5651a6e95a8c8727d1d59491d3c791d44a526d13ecb565c7cbf))))) (br 142 (br 91 (br 139 (k 5 15 0x1334aa9c73204a322c972649d5e4a5365a5554fb) (br 158 (k 6 15 0x7d9169d116a32ac348f240a4eb348c8d4fc0ea43bed3acb27c308eeb2a355521cbb11aa31ccea4f926459b2b0a9c5999745) (br 125 (k 5 11 0x3bcdccb4bd2750cbf2aab0926a292aadafc7750cc74dd61b294e91cccb994691a6eb094ebb) (k 7 21 0x27f3328c9916755a66aacfd53266669ca523383a879cc2f48ca31048ba19261ac7524c27e6b298793985e209277328c8b9bab60f2399464988e2091646cdc234772ad2a52c06c2a719450d3a55a42a98ee52a7215c872955b2349f1054e499160799b8fe90a4e95296c226e999029faae95266a580acc5ce5255602cb06919481294cb18cb34392e51916b0a964f85332d3211640ccd2727e02bf)))) (br 133 (br 143 (k 4 6 0x14b9b99495235579cb0b5d) (br 95 (k 6 13 0x24eb5d944727d4ebc902285860834e9d5a22cb7f49d45286673d133aea7a2949da98d1b3a5242d0c992964189d5998645965429464ca8b37) (br 155 (k 6 13 0x3ba653d1d48d30485204a122ca325c4e6d649aae9990f4e4a5584c1514a322eba1de7e07a5294cc168acc21ca527566519864b85cca76b28d4ebb) (k 7 24 0x266b359d3f19400516b99a227e246ab1dd3a519d55322cb35841196548d718dad29caad7751d635acb31de7eb9afe51aa685296a10859faa691947455392199cf46bd3d2356151d5f53916246bcae2c4a9c02ccc2ab3f584a559c8b538e2d151c9cd7556ab85292a4591a42a9ca2d9d4755d6629d2e519395ac9755ea743)))) (br 147 (k 7 25 0xbcd0c10b715a52165aeaa3a86a5ae73f654d15349cda579584429975527f212842167e4592e3a8f34528d4eabcf46393e5f94a4a8b332d4348cc77d84fcd33d304909dd79284a52fc9553831eaaa12052d5848d61c044f596ab92e5f9664f8a5a8f555154d9098e15b5393a96ae6c3dd49ed167f290e22aad127d3d5394632a56214a7265375fb6462596a1ae65f94a539471f18291a3eaaa564eccd17) (br 79 (k 0 0 0x0) (br 161 (br 108 (k 6 14 0xa2aac8b47c6b12e918e29c8b29eac661a153325d5d2955630d375cd014453346aa6a71952b28c22c854cd374e9861c5464392e53932bf) (br 128 (k 6 19 0x4fcb2966afab6b8cfca19eac2aaa8f6b1947725c63becc313f31cb34a8cab0d74aecac5cca551d7730ce6b0a5733) (k 7 19 0x5992e5fa8ed114b5f8fe4bcf4994b55d0852949920d2e439111c56f4dd7f330d19cae6a6aaa96a2263ae69b8dea5aeebf92ea398eb09cc8d2bb392fe669195931c415cc9d445710ee99ae63cae2852845e55f30d719faa6baac35513f2850ec68ea51a72b29164bd167a0b2a553d624857351a99a8a52cfcbf94a9c998532fcc70c74a9065f94a96a9eba3aa7b1f))) (k 7 17 0x4ccab2753936409d3f9e91659573675339fcf4fb5852145d1f429614052aa70b345d0a329374aa568fa5c0d33d32c932849553a564cb1c14e7ab9aba68a1e9985e8b9460d14f6d73745d33594a343d664fcc322c9328d2313f2cd4e619173d31d5d2c2aa8caaea8e49987016595d45cab29d6b28d615cd3d48e3e0d14a8ea6198e42b2d2345d33959fcbf)))))) (br 150 (br 91 (k 7 19 0x18918e9994ea599253a6681972a59264fa56c229cb332cb99eadb6526457d291c52a4c93e97d54aad14539f727065d96024c992a1c8c9e84a52a43c1d5132d3d5d99232a87114e44dcc96153341e967d98f17) (br 147 (k 6 16 0x29d973052f6157350c953ed534ad6b186638fe59a725392a648a7808555ac9994c1d03253111b24ea86499f6538c7b586594c7c7da5717) (br 161 (k 6 17 0x659670129cc33653319683ac295ae95f4ce926393253a571f10f234fca493291a3699a9e9fca54d257111b264a5745166659865f94f55) (br 70 (k 7 18 0x256cb3f92e55b0b1f27533126b330c59a663ea46659864ec04d918649a369992a59890a37655351f4a60220e9faa691a54854f672a7117bc93210a56c4992d49b2809568f992389328b9b25398ea5df581c285c942538f2999931f23f1716737b2a2294a7b51107538774988dcf53747d211172653e499072927f3942a6654e02649b36d) (k 7 19 0x88a9e4c97f03365535252b32428c6324c778fa46a9a6e8b96632a5688a555520e114b34ccd2919979328d5d24d0351d734ed3f555372cd1741d33b290788917619035252b535113240be53195331de3e958bb88a6e5994e9545d2914f29c774ce3e8bd94b5d56a27f))))) (br 162 (br 144 (k 7 13 0x12661a5f2731d2354cab1478fa0e91aa6a6c2c7dadc5ba168f893c7d3748e7220f274deaa47d9295a2cbb0bb9ea0e979b219d2f5fa9e3b9425b9170741ab63a956499425293253d771f5292a3a90a389325b916b5a46a785d8c5ba4e6c96d58d5f555472c26396ebb8384f9430b48d7332d272de7a48e6e959f73f) (k 7 17 0xa8aecd951d4342c83c9c85a5e99a8693c7c5de1e99a5e574c94e52f20d798faaa30e7a3ba0e48c68a6749167071931f4be4e20d3948cc9a184a97e59a671150d393255540c24d895397e4b9024cc3ca4c8d6e14d5b4bd6b555271033d534c3545334bc9555d4b24c7f2ee3e9ea9a2ad4d5ad5f5ed335395b609675d13d56ca1838a7a1a46af99287cfe161513fc7d072ccbf43e5729)) (br 74 (k 0 0 0x0) (br 158 (br 144 (br 178 (k 7 19 0x22d554a4d11d4bb30d3f4cc41d1f28d0f32cd953966bfa526899250a34bf339164f9a28f972519923451a6197659ac24049d4a4aaa7e5195520a52a71dcb35a42363712d9f538c94b8fe0e67eb91264fa524eb450a1868547cb34fc7f2ed021a54232481235392850f51c93404a327cbb32c2c4fd7299a1e4f906309027d9862888268a536d08b4e92e5d93e4394e2e4bf21c9322c973a8b34098eb0adab7) (k 7 19 0x9488b41caa1a9923293e688b9ad6b1a7eafe9c9f324675a56b52d73a78e6ad9069f9864fdc5392968dabe64916839669cca50a4a4bf21c8b1c46527d430b0a761a160e4654fa729fa6727177a6ad6a5a6e94abe819969393eb7)) (br 136 (k 6 20 0x1033f5dd5785ada9d9928faa28da92aeaa695dd5332dd2f2844fe166c91a20d8140d3f4ad2f284e25b992b5) (br 148 (br 178 (k 4 7 0x12f50cb34dee6a199280cfc29e1f4931d39) (br 170 (k 6 15 0x2ce4e9bc2d1b4bd6f58d4b28d2f4dd4355c7385c0d772dcc71663092645a0697996418cb5d41d2b) (br 90 (k 6 15 0x12750c85ae25da5e6193e499465081f45c0cd155a5e809965998e5d986216a72cd3ebc8c72ed433f00324d394691607785a9cd26c8d95bd74c92869793f2b) (k 7 21 0x21e65af32747d6348d6d4dd3b5ad5f2ecadd1c4fadd4352cb750d7922d4e5d98e64902ab8ee5acc365a6e8389f4e4d951d1b5ccafc8d3755c8db2d0f20459b1693a6ea1a72d13250b3f09cc2d8751da2b59864991b4b9461a2b590664a0f5b58d874f8a75bdc424c85ada6eb69469da968f99240af29196eb5d2459a1e9193f2b2855d)))) (k 7 21 0x14e4f96e439064ba8616a5590aa785a66619f72331d5d41c5a902b08fa2d53951d675857eb9ab691c2ccb30d59272acab74305f94d5b24c97284775ad452fa98710a7a7299c2d731f4b51c54ea3a5eab2cca19fa931b0a7a491a48cb72cd5f9fa1e99a172709fd65474ed3393a5ec08b531e86a8a9a919772b)))) (br 136 (k 6 13 0x1294acfb53ca799906a3942a8a8650d864fa9d4f2653330d2b5454b50e524861650d274fd850d5b2a550d272ddb29f91a5999649d4e5da16257b53254f948cab5) (br 144 (k 7 18 0x80865c049d45d4b4ccbb5b84592e51c1cb3859941618097e5d9a4c91d74a404e24e8bf2dcfb4ad27584ca114d12029c9939556d6152d65b6a9499a729fb1a52a965d92e63ac24cccd7727d292672f4e56e525295ad6913b335c5614e54732d034fe4e17e4352d715842fe66ada72a3a7e538e23a8b72ed474fd5328e96b992f0785d547d) (k 7 17 0x48c53a0ea49065fa4ea19394061610e2e97a674921e8bcdd2b50d2341c93a06808eea197e6f2eeb1a0295ab6c5a4693d2d4a42d4b2fcd140d512fe6ea7a868094291996a4a1e24e2e65206878de91946a4a0e8b9a36db2aec972654721d172dcbf22cc948c4de7eaeaf24c94293c1d432472b5a96327d6ead9a263aee61a4f174bd4b40d431995e66eb9c2d2baaca561))))))))))

set_option maxHeartbeats 0 in
private theorem p5_1 : ClosedState 117 238 (0x80300050000000000000000000000000, 0x243c480400000000000000000000000) :=
  (br 133 (br 129 (k 5 10 0xbb5057e5996a5b8d628c992d47d9baab2916711274c3) (k 7 20 0x1272fd6756d5d5cd435054f22c9ec453b2ec9d880a7d6b25c8b54cb942d953349cb7236b08de31906a3a8a99a4f3b0c232a763b8fe5ba8a93ace7a0b361a4ea9a96b993a998fa852560e4c89ea7693a5e8b51d415cc7d264a527a2997eb9d149512a52aca4e8febb8fc853711b2de7a93a762429f49d112ecb74ec958388555d0f57d1ba1a462de6f3f)) (br 93 (br 91 (k 5 12 0x99224b514644bec9f494811b4434dcfb1d4959096a26a3d03) (k 7 29 0x17251a5425e2290a0eb309596a22baa7e958f70330c47c3f135323ea0283a5a9c8cab2aaa9e8f234ae54921c168fe359069548c894a58e12b4a8da7f444c72ac8fafd55536064785191e4b96a9ec4566206528de619acb34fd442571f4faae8e84c92e55a931f5d51d63aa64dd855854f09f5254f244a34de4b1f1254f90652956aac860659bf49d)) (br 78 (k 7 18 0x40e428093e7f67d575653b57d535554d59e06a3a0e87851c8151906a198c474cc5c93e4595aaa9470393afc9545c8d20e0760256a7a5caca1d53f889129da2d072042057e9baaa44a7e4051f2529223d1d5552d4de66948ea83a56421551d48d96a4692cdd6756d114ed073ee2ea1822d5718d5b92afd431255fa5aad8eaa1ca49548e06b7) (br 128 (br 143 (k 5 14 0x2d34349d5a94a4a18d6a5f9724fb1ca528c92c848d) (br 99 (k 6 20 0x10749c8121d2555d6559a254910aad1f47548c4b507938ea2cd0748d6e5ca54bf23a5fa4aab20e91a7d511c4b5) (br 149 (k 5 13 0x2b44d57ca52d444d7d279693e61a9a52a4a4955d5354341e7641d6aa8acc4ed254b51d4ce4ebf) (k 7 19 0x4b557a191e5b93e50e1eb0a36a8a4e9da0e5c4636155d54499cb53d15c57c772dd4dabd0c8d51c8128d272156b27d415365b1d052d5e4aa6c3d07a9835c6e92b348c528215333fa7683acc59a0eabaf9465f89511a4fa7e479725595a998d28ce3fa7f454aced5525c928ea2295615c7741d2a56cb41fd2a39956408eac696d6e4cd256254930d554764f21)))) (br 143 (k 7 18 0x611064593ead495291dd164c90e4b9823c8aa26ab64294a8b9178e93e4856525c9f41d7224a8ec5c9720d1eab12a93916a08d226495568d64f8850fd1c475266067da568ea8c207257ea7c55206a55fa2e89) (k 7 23 0x4751b5998e93a0e9ecfca32fc18e852feca4aa8aaaa4e6196f2110a83c5d2b22e90aaf374fd412146f5fcc34ed661bcc355eb64f906639215fa964deaaa3a8a5465693a870316e1175bd55659b90a5fa4e81a7e4fa7aa1a8b2d))))))

set_option maxHeartbeats 0 in
private theorem p5_2 : ClosedState 117 238 (0x80300040000000000000000000000000, 0x243c490400000000000000000000000) :=
  (br 82 (br 89 (br 128 (k 7 19 0x293294ac2763790a85d952b45a8e5e5539f8e321544a0a4e9da8aa1861573b89775730a5fd94954eea6949299596e4ec851bc8b61643250509264797e95c95394a46f4ed6187a1611e9342d654ec6f22d072853f1a5612b6434d0a6b1a8e8d943224634948e4fcfd5346d272552b5084990aa730cfb496caa0946478c29bcad5849f23cc32fcfbab96f1d) (br 93 (k 7 18 0x95a433351d1d495414dca309d4ed222a8f27d8c64091250afc26a0c63514fd4d489474794cc3f284475f9bc9313737a32959194ad6a7d87983a1c379127e96a43a1e85a0e9f08e158d641841acf3f5fc7e43a6a2323f27c8783a1ea7) (br 98 (br 86 (k 4 6 0x10b1073f3ba072146c79) (br 135 (k 6 21 0xadd354740d1b28e811a471254914fc8f5152756d17a49124688bdcd4949d260229b9468b8a644d954524e07255852b13b48a431942c1dd032dd1bbb92643a16539450bca337a7729) (k 7 18 0x156bf21d613ed2b3f4a740ca2a42a3c2c49ca3348f2449867d90e8594f190a68b8a29aa6e9fac283a36858bb91a2da571750d5742d4741c1e51b20cee46a162375551e4f3528e5222e7724d1b16d6142dfa4d6769a8fe9f9f6a991a93a8e959464793b172fc594c353d17a4aee00aaea564aab6cacd57794c6e4a1434de530316c934ec238ee5191edca42b4cd56154c51c2e3291))) (br 133 (k 7 18 0x4192aae94f35aaa9a50aff2951c1468357c91256cab9c849d27f11236ad09aa9d67505572dc4fcd153aaeab5349d8eaa28189fa069daae835fd1194d0c9327656e9abc95757d5b53d51576524ea1e56a224fd118ec640d14394e5fd7ca32dc6f535352763a5351d28d514e48190a5ba77754d65337) (br 148 (br 79 (k 7 17 0x4d5192347f21d7f2dd2b23c7749d070863ca06832540b53b92a4ea48ca68805cf25a8de471de3649c894292a12b1b19489478fe9328c0a48d1fca32064aa4a4e8396e9d10a49d19446363b87f16d278385b41d3f2d46f20c871cd1e08f3f43d272256ea7) (br 72 (k 7 17 0x10c9a419dd7f49ca31a247a42aec6c950eea18b79d88e8e9428b1e4d2caaaa3b90f3350c3bcfd3721d6e9ca1e4284d54d9fa8642a1f118ca365ecb5224874e64e11495285fa2163a1425ba372543d1d51d390da851252146a9c4664a9c912aa89a438ee31a561e4fe930ca3c88a40857234a714e6916e4a4989a10e3a9d) (k 6 17 0x2dd254651d4ed2b0f3191fcc32fc5b174855447925512459274e4792248d0732a8fea0aca9c9fa2851a852330f4754e444951945d1347f18c6f15c8b1cd1e409461e4291bd1d4854d28c8f2053a83))) (k 7 18 0x39b6a354540ca4c9c4fa9288aa638cd50f0b8c3d1d5764aa6ae6888394464e81d0d512430703f2ae6a7ea8a93a064a8a642916478fe0ab929fb1b40c238fe938f3112868b8fe49cd49a389128d91a938f27ea4424526508ee7e935a184d88a4e1cd6f1d538909c555224811773885241a869b85c622aaadd2792a45410fea1a4e8b94e5bc74854e87f56ccd19)))))) (br 93 (br 79 (k 6 15 0xa392e239bcc32dc1dc1c23a54b54457f40d479493a4881f25501289493a97e4d5293f50b2847b51c754490e27ec38385faba398d50747541465118fa9c93) (br 129 (k 7 17 0x5a506672053f1e51106f1ac8128d1222a924a8da8896aa9a1c4cc3d1f3f51954eae5091295a665a8a39b9223688f98c5a9b5294450ebf2dc2b4f65b8534896a2fd0e3f906949fa26ebaa7e85ab63ca32a4957350b63aacaad8a62b8d68ca7f290ea8790ea3c452a8fad2a7) (k 7 19 0x3653b5051d1a52530d2b10d1123e9d4fcad2847da0e7f3f4b704cc460eb3a6e8fa4626546498a3a0e99cd5212673f305f604466a6c954fd418fe38a644d52b33a0e97a664667efb3050e2573328d2154c0c6a9c451d48d1947cab9a90efb4b84fe665328c4ce2280a3287a46fb4756e364791d5211450b58cd924b5321cfb525479ac44fd4751f2854e95))) (br 95 (br 129 (br 143 (k 5 13 0x2049d264899294e3696a8327cad49ca35047e98b2b) (k 7 16 0xb73b93f633448149c7950ca3544464b72446b27e4a37a740cd6ea88d73749cfd2ad433b9064f9a2a7069488eaa791e449374d4792ad86a995a13a33ab6912ac4ee4a832b5274ae424dc631ad06a9902ad9563891247c961e16590a3243e5293a45515154ec5095c948f2dc7355d3aa89fa60ccca7a6e4eaa268840a6b375146328a9ad0e527e95a889359093f0b)) (br 104 (k 7 18 0x1271352aa9c7146487a429d90a20e32b2a74a1ca52b3ed2f54d414855b2ae6ab080ba38d24ef25485614ee1e83a9a26b3b54d8125ca78cb146094253a829ba669488693883a4ea7a6ea3cee6a4663b0b07739a868590b4be728c83bd0d2f52d2293a661355391e97aae92a6e7759d278e9294752f9593f1f) (k 7 13 0x47c8923e80901194832261647cab30d0b1bd8a6730ead98725629428890a85a3b1b92a7634a968894658e3e94a1642a3a9d23e37aa25b9fa9a8ea4492b4d4fd2030b46557445865a85121501544892848c9cd1f1ec8353a7d43))) (br 91 (br 129 (k 7 19 0x48652a2a24c5112aaa1e7f5044ec2d514cc85ab42d9165592a0e68ca4e90a1699b0e6ea193a772544a50b535279b9a391a928b2ad22045a6a4aa0cdd5b879375954922555484fd2ad5a1053ea7044a329a96a919ba2246925314d956c638793e569568f) (br 79 (k 6 17 0x1da4a40a028f224952523ba3a368514852285a0e2391a808ea479224e8b6608f2928ce771ec8b1d48f2b4e64488c9ac8d23c952b4894750b91a9ca3) (br 139 (k 7 25 0x186915050f5553b48c8d2b49a83b26a3fa66772b5b24aa77370a64dd250ce5b5fcfd1e52507d5349c94ce55548a3a448ea56b0ca9aa2949ccab1fb333ba4614991a6735444ad45a9c24365446964592a524893148d9a94d2048b56c1c92a32fb) (k 7 20 0x42cea62aba7dc1ca752454c8b49d4f1111953a46518c71d0d20cb011a48b5569a7ea4a568e253c8f92ac291a7e22e9b0116c994a54b46676a0a6a8ea160a294a4e878ce39986a7275258888923aa6c046705cc529d0f2b5b321)))) (br 97 (br 128 (k 5 16 0x23a9f3151e4baa65693e85ac249ac63baaa07d27235169294e8dc8557) (br 79 (k 7 18 0x1255241fa50a5e88a728dc9503525214980141a8a51c9d2951d1748c971dd496ccac54e7e95a368b912b2a2297a8e9a9fb071fcad0891fcfd49c6f40d3f27e9ac65231d491d24ce56d254663629e2b90639ca51e0e72951d1b45d354460ea7252bf890a528da6a88a0c888eaa783a3b0b) (br 83 (br 129 (k 6 17 0xea44c5d6b23d3f5149bc854f0eefd113194452349429a22a4a7e39965928de42a169a91a38cdd47525333bad6478b1ca52123242a4f2551d3368a441e632ad) (br 104 (k 7 18 0xa2b64715249ca7ea59498d94293a8683a8b4742d1926a21616a2a46b3a36928774e53524c718ca0c83a164c97f8ba4eaea8685a466761d7b11b3f9486ccd527484715e5398c8b1a529fc5d33928b1cd46f5855d1c4895e50b484a16063691292107a48fe90a16a7aca9ca7f299aa8a8c9d442a328d8aaad24e46a2e2249111d7558c8d46db21dd2692a323a8e31d) (k 6 17 0x448e29c81e93d1cd9234fd53cc55947f46419cfebfaaaa494f5258a41dfa939558d8ae998e29110a498a28c9d47e9b294a671d18aad))) (br 129 (k 6 15 0x26b194bd219b95a46a662d9567756c232c54a47f4891a215358ca5eaaa42a0cdd274ce568895656a3d0b) (br 133 (k 5 16 0x13959cc115d8724d272b5514cd2f51c9a92649d474cd394fcee4495a42cdc7153c6b18b21) (br 98 (k 6 18 0x1f6d1544792ac534cc90a7e999fcee328d644937479fa4d44d479a7a47492248db66571750c485b2389fb0711e830919b84d543156567f58ca68de9724e90a7e92a3691689123cc64ad) (br 86 (k 0 0 0x0) (br 108 (k 7 23 0x6941a5e9b9434d6888a08fada9e35b456d9a8f319524812253351d655052346c9bafe46a9a050ceea38db3f13c634ac8b3f8f68dafe832846b03f555339ba368f68c7497c4420d4528d4722e0e44a329aa6e26e42a72a2c9d634d48d8ea928dc849b897485394dcb52356d47912329420d14d66eaba3c778ea0f17) (k 5 14 0x4954547519575214ac7f0654792eb392b1068ca42a49dd2b9ba37291ada21dd167da4c81))))))))) (br 129 (k 6 14 0x15551cad4448714156aff1f15b4f2544682eb541a42a78d14d6ab1953d213aa464a61e1c62251d2a489164855aa7119a78ad8fa528f) (br 139 (k 6 14 0xd908b4cd1e179fc9d6098a4a895569231f9f9a24b8ea488fe3d92a4584e6fe1f23495444a5a3e7722d262d50f5cc952b64647666a72b69aa4a1ce8e8fa3afb16514d4e4a87f25d8a4693b07) (k 7 16 0x8fa167f29cfd46421d0ba39064794638a4614d43d234d5f642d0647a0e819095ac5304b5087629225a9168d93a51d392b49143c8d95a48d251d24d0b2854e48ca7474934792946d4333a76439dc288eaa4a43391194a4ee47c7447a44a1254474ea409222ea92ad8f8adc65495951f2750f51c56c75f614ea29424aca4631fd212b419e8e4795ac52760ed1)))))))) (br 97 (br 136 (br 93 (k 5 10 0x2645540c20e9963892a653ea74acc79291e4faca9090285a848cab43893e81a16b5) (br 108 (k 6 19 0x27e7e97a66a397e95cf54122c9945c4f9064690a55a3699cf45520cfb53a3a5f93228e57351f453d148e99543099959461f6992347120d3d5c51ea3996b5) (br 133 (k 7 20 0x14525e40d4e3196645c852f4cd57428aaae8caba82454f6b46d2f55cb79fcf49928a10aa722cb79fa4ea6aa2b3aba2a8ca97c1c55d0c4f94f2a294a96a796e93a7d1d53902458ab51c9349d5153d2928e99a0e93aaea7a32915b5664fd335cd915b56951557a1cd4b5) (br 83 (k 7 17 0x9aa0717514c749d4328eb291a23a3693a0c18f3f92a3645c715346d28699a3683a2e8d29e65a643388665933719a93f2c613445164573c8cb46a5a5fcd5435b996b8ab294af23ecfd8d5fd1756d1b8c93593a443f9358ca0e52d6e9eaca1533ba329ec9455c1d2746d1a2649aa328da9627eab1b67a93a3449cce419fd0a9f01aaac9f49d1ab889a2a9424cc74ad) (k 6 13 0x60597514ad23cb5a6a364292b8bacd252848d46cb54f51959946232b32d4c725c85154a1959332959cfb))))) (br 142 (br 108 (k 7 16 0xbf05b2148d4ca5649c8d55542419764f5572129c13d3f9434323c97558ca65a565d98d09b351759e8b290a6e8d4654ed122a1696aa6bcafe97a469384d54e44a354d2de7aa2aaa809320475f92f274d47f2350120e569f26a3453551d335966e329359595717) (br 101 (k 6 17 0x27c9128c4951a508ea4ca4c49adc93a7e4fabe2347f50451689122a9d525214a15167a1255167eb19828db455d216529089ba8ec7aceb4a82a98da93913254d566a717150d2957e565ba4301) (br 150 (k 6 11 0x45d5351d8e59a9c812fd2b1065094ebb27d435e502c0ac2aeaaa9091b010afdcd279b97ea298ea1ca519) (br 80 (k 6 14 0x31c46a4a7eca64e40a9a3092694a425591b014648508d90932a1a6e9fc2c4f9fab28e290a16bb0727e8aa388485569b8da92a2e4ca15014a4d128d1aa7) (br 66 (k 6 16 0x11a3f982568ea4598e4fa327d9329328cbf2ac0b327cfd48a34ad224c1b2932a7046a9d5f2cc8114f43b29464caae9baff0b) (k 7 22 0x46c049942d3528d172ac3ca348127c5131c971bc7f1c46522d1b4048313332a8e38a169a88a6393e3fa0245a45665d80fa349122c6f518451b5353f53946c4fa5290a2ea3a66919251d45558477b2a34c7514c1538b2a9d5d584fb55cfd2cc3393e809952120d1b1548b233175683b9f65ba248f20d2b2b45546c8b31d3293)))))) (br 76 (br 133 (k 6 18 0x4fd4783a829f48c7ea9c934dc5aca4852048b2266e5fa9eaaac244976bacdcab53d579a94d93a4699a5ea0a8e7ec0c28599a69fa8ca6a48e0649a8321) (br 108 (k 6 16 0x7f51cbb27d4f5356d20d9d2fd43515075551b25e9fa8e1d66e7d97641a568dc8429e6a83a8a9396e4f976aaa872d) (br 93 (k 6 13 0x2844dd12baac296a5656c8cab2d441b1c9795a4a90a5e9aa6e9683ca84752dd3540d2d55d3794c654712d486329a96b07) (br 153 (k 5 9 0x26eb7234831fd35515434952396942a74ac44a565690693) (k 7 20 0x1372854f1fd435151b03f93f355d485505258b8aa63a8aa1cb4cb243035644ad3f4f96a639a28ba43454bd414fd5145d234949f1447f16c8d51e064645520521235421d5194dd4320e5a3f59d2155549ccb51521574754d48c96e83ada8da4e16346e6b19285274f8aabf98e91a872d08aaaab6559555366e2368e5fa43035381d56eab8fa93a468c8fe509073746ccb0c75acacd149ca4ad))))) (br 148 (br 70 (br 128 (k 3 6 0x2cd8a2a91650c8557) (br 149 (k 5 14 0x3148340ccb23d194e53d51d1b4998ea192eb308f9ba7aa398a8d92ea341c6390aaca8521) (br 163 (k 5 14 0x53c9ea5e60ab70732cc740c4499d0756c858ba7a599825196b37285430b9d5ca38b9963fabb25) (br 156 (k 6 15 0x83a36abd6d7f6555d4b51716642a5a90cdccb1a296d0c6ca2eb553c2aeb328ccb65cb71f4c7a1a9e49a428bcd4576ca63aaf25) (k 7 19 0x1172d52353d074b52f52c49a163e98e3594650956594b31266d1d4794b4164ce4bb1c369669f98e91c0c7d1354f579285811d4854963263966909dd4e0d12ce3290a363ea9cb528d9653d5725c7740c68abad928c8545c7d24cb310aa746e6a2cd6a32c646393f48d5153a36ab91b4992f254bc9fa9f0b27e9792f074f8b332c9f26b1b2d53341d0b20f2122d0763))))) (br 64 (k 7 19 0x1b50b50d371947d28cbb32c859fb0b31d173f49350cd10a647accbb2aeca4187d1dd3724cb332c839a8752acbf4b50a4aca32ed3f53cab2fd434064a91146938ee2da162a926895144056d50c97524632ed2b3f4c7a2a2e2ed434dc45535019285542a8414c8523c8932d1b20c494498ef1b4dd0b48a0e95a02974fd665d956c5) (br 58 (br 90 (k 5 12 0x23e6a9f92632a7d013148932c4fa7e4895703077628ca44c5cc7) (br 96 (k 5 16 0xfe93d566a36a9281a9cb71952b1f48b3f4ab534a3) (br 72 (k 7 21 0xbb2ddb2499120d6bf51d967e8fe858bf8090a9f4dcc544a727eafe838a299a4e9f9634fe068592ea1a363790b5c433a469f91e65aea9ca3644a0f3512342e7a47a0e4990afd053191f53e2929f13581314628f239912b5c0ca4cfd1b50cda20693aea9fa869c99ccb26b1b1fd196887f50d8ea72e24b91e93aae3293e37a02a19965f8a393f2d18d2b8183b32d16a30d1538c6809166397e3ea06ab) (k 5 10 0x40c8f68a9d3f4b47922e859dd4346d4518ccb51a24ab)))) (br 80 (k 6 13 0x4fd032ed71345ad4ad1746431a1649a8e9c97695a32453f4a491280994d6a8aaaa9a7e8da458c680912a1c9485a2e7ea32b5) (br 90 (k 5 15 0x852446745d2b4b96e51a7e81a24ab27c81b64bb314cb) (br 96 (k 4 10 0x42a7d2b1dc8b2dcbb1f4ab28d01) (br 72 (br 98 (k 6 13 0x1e51ba7a0ebfa4e99a7e8d93f46d4916d176899645d231fd331973f197274b5478183f8e6791b51b2149396c8359a9d2b0ca81a36a3) (k 7 24 0x24cbb1fc24a8d9fa90a1665a06a72acd922ca39a8a726e7731d471bd3f5f4a35247346d3950d4eab906158bf42d434ac836c97735368d40f2a7cd54e499a23b9463182cc5323c6d49d079aa9ca326a025d91427c931fd3f2fc6b599fa0867f46cc75388b9fd5651a144ad3e8b92e4183b91241a4d4342c8b4fd66429a265)) (k 4 12 0x41a4d0713cbf2ac63164a32254d2dd01)))))))) (br 154 (br 64 (k 6 18 0x12b139909a2d92fc7d41c499b23a97e51a6f0b224c149483a1644aec1de2e8da86398d647a0e65a445920d0b59a7e338fb50cb32fc8355976c5) (br 70 (k 7 23 0x10348d25504ab594acc6d434dd5f20642a473f3454346d4e3d92e5a906a88c655946c54b411e3a996419129f1dc6322ca325e32969f620e6ea1b64a1a2f3316725c3f20d3353ca346d4353c2d1b4fd4d18d0328ccb1ee42aba5e2160ea7b22a1a5a7dada9b95b24d375b5578b81fc7b49a7e609668dc5d5728d3392d1c53e5a93a4685aae49a4a8c99625f1942d436cce43151918d03599464f9b32b) (k 7 18 0xa78bae29f9dc8324c793446d2240778da46d1007194852d1b52349c79525694b5374669b03286c75392d45c43519165245b91e9ca368ba9235a0e96a9c7ea5a6cb2d3e292d942d0331c63a06a71f556910895396e4595651b0411e41b64892447d4f50b8c98a81a6e6598eb5))) (br 70 (br 166 (k 7 18 0x1252740d17566321f32d2f3ed0736465b2a869ba5a958da7513390a5a3da8641a5e479562b665c8479a389795946c50c532c9331e32a3a8236ad4a11814856556cc7506c69393f4bd23545414aca32ad8a3f921a3a672508633a46a5a5636b14cb29ca327c8b1d4a190a16608cb01) (k 6 16 0x51d5f242316564f8ea41ac32d42d434e44846554d5d9ea728ba56fd4dcb51512147f49d3f4b54e5a96695d1d3955e2e65a072525701)) (k 5 14 0x20cbb2ad1b1cc8920cbf62a8a5da86486169ba02ad216c1))))))) (br 91 (br 154 (br 142 (k 7 17 0x7da4cc718cb1aaa31b7392a5a27e531dc733048926687332fc5768693aa6a727c8188aae4ca822ce6e50d7f0b32d1722e9ba66a1b649ba165f94e6593e6c961023a9d5b2049755e224999693accd91d4c727d1b3d) (br 93 (k 7 20 0x4b5329ea8292cdd2f26e9ec8cd5946aa86a9e8e65198296a721f912a72acea9792e6389f48c934dd6928d534bc974cc6533204fb13d99894c956127d415253d659464b85591f3328df60a699946952069f3ed4f112a2a296a9fad2b1a424fa82a9a2299acf0b14e097cfd4b5452a9eb1b11322b090eaaab2a8a532d5240cee6a730666544c129d4707) (br 156 (k 5 17 0x14b94a324797290cecd948ca74b49345c539b349505253eccb) (br 79 (k 7 16 0x46dcc04ee72354d5549d075748914940d1124d27538a722d5549d962aea7c5d274ed664b8415f89397ea7a9d6a83ca45cc8d275397e2e91240aaa47a823aa928b96a4cb64127672fd2748d4f538b9839670b) (br 170 (k 7 20 0x494b5364538cb50d4f17e59886a34f5274cd0748455d0750d4649a4e2ecb4d3292cb3349d375653b2652f54d4983a82659b25a9032d49736616a1aae32c9541d2f25d2d50cfb8c8b2cb5573f519505494dd035362e75) (br 177 (k 7 23 0x232a340d232d533594571dd539f8f2518ce96a968191e8b8c1896952d4771b57788a7a90a6e519a65291823996b30cb16cfd5947948e7a968c28b27a7ea42c1a96999f677468a32677332d2354ceaa72649712d4dd4b48ccb2d58a11aa98ea4ccdd2353a5e115171b475174b548e669308ca7aaba869291e4b9a47b94ac297a6689094a228b9570353d495393297a865f92e99b64818ee499465fa470b) (k 7 24 0x1654855b52d179f91e4ab1293a9c7b1469295d57e2293a6e9194381ab69e9a49522d4b8891290a6e51a469ed9549538f622d27291035cd43538f65598e4aab6751741d54e9925c2fa040d28ba9ca32fcc72cd0794a424fd024bb152f137255165cae6628446baaca4693a663cacaa1ca4755ccae9463aa554e4b8a72545d1d57325d6a29d330b27e999194f565538ba5c912478eaa48691ee2ed9))))))) (br 142 (br 139 (k 5 16 0x652554b22c8954ecaaa92e56933165b9a3256aa74b5557996cdc49c95672cad931cfb) (br 99 (k 5 15 0x1f6358ea44a832d27d2556c99a4c8d4a5112ec9912a7d932cb) (br 144 (k 7 22 0x874a666518eeae977374054b0ce4ea72a595a5dbec9f07eccd232eca352e6e4694e4fa02296ad28ca72248d7d9d6029eaf685912a095a4ca5a519f649a4e9f94e26596194cb4b5664f899b0a97550ad6c956b094e4fa7a85a528099659d141d48d2ae668594e9c8a29a516949321559495a4c90f370999ba5ea5d8523968b5ca52365a2295) (k 7 18 0x1239eababb8eeb8a52cb0634b49f55e4e9e8586ca93444aaa8a2eb4a40aef2d99a1e19555256164a57192aaacb4cd452b49529cab0955149f46555bba832d42c5cc872ad9b9e8ca4f95aa292a85a83119faccd952c99)))) (br 136 (br 93 (k 6 17 0x28dcc4758c8113e488e24e87dcb53b4a996254cb29d3f1164b212d425cb5114991d51954d490fefb4952a3ecb54bd5ac74a46321c514b48117c7123d3d5844acbd96ab95a99a7703) (br 99 (k 3 4 0x16532c7527d67) (br 146 (k 7 16 0x328b65fa765585b4a8d18be45255023ed3b2ac87469329d1676361e668191a65dce7e969564c92a93a9c4cd4353d3f5991e0a362549b993249ddd4e5fca49716681a86a0a5ea99726354e5a9260ee598ae3d92a53cfd2f24e530f091d1aba3f926c6c5d5127e3192e9790249a7611b3f5fd57514972fd5b24d2f4ee529f) (k 7 21 0x45d3d54d4f3ed41292172a4cccd943cfb45c1170b18c7765e7a4f56756cd99f9f6759093f11ad2abe45cf557155335b652a194197d94266569473d27c93819278bad4952071941e529395648532a1a5e4b902459b232a827da7a998a748497b6519568a197e65c0d6b451212554e6e6662b9024b93d499b2b08a724ca2cf4d945d5a0954e92729584d91fd3f2d)))) (br 76 (k 7 19 0x48d37053d349d1366e4493e97aab0b49d1712a0bbaed153b12aaacdc0ab553ad0e0663a0e2ab3741d572262f2913f6ca069b9f66586ca82754a68a4ac84aca2eaea86baa46a892a8c8a791ab693f214fd2345e52a0cb44ee069f9564baa27d98e4492a1dca79b91e2caa24fa8aa095627c919193f979375fc0c34a9f174ec91b1d43949212fe6725) (br 148 (br 99 (k 6 14 0x95524bb27cb512a9ca7a3aa82a4a0235a42cb24c772ac99c847f40d2a628918ba9ea1a329ea4a46a82b3) (br 139 (k 7 15 0x234d914b245735b5510c5274956bd27652354153cee4bcdc4696a2c6a7ad6b7a838d92851a55272d5254fc92a35223f54d504d953d259c83996b4f4f85cc919b916ad92b652b69f504eaa729e9163527218912c92a4482ccfd5153d1a99a5a4b6720ca6125d2729c8924d2d4e53ea0acc2cb49466c655ada51a6e9c9fa5ad335265a5aaab07) (br 144 (k 7 16 0x204652352d5b42ecd983a065f96662ae22cc8925eef2d4fd5b4ec69808959c8754b6ab3332d45048a7c891ac551b4eaa285565b6556c75164fd224554a8956284b566c52249527d1a6ca9c06c97205393649342c5192f0132ada202539d491aa8273f53942d6d56d2a10e8a8b) (br 129 (br 64 (k 5 17 0x514499dcb32253a4f91e559461b804b2e4656d7f2552d0b1233322d43) (br 70 (k 6 15 0x7714e43c9f2caa3251d42c93eb515d53966af8aa8b5050f4fc8b4f49f4bd3b545239296a3a9b40433f87916954cd43) (k 7 17 0x5393b252664593e1b9b25d99436a4a93a469fa9c65489769991e1bb143286a538aa62a2545116188da51ad41164fad4d9515434ccc52c9222e691a1ead8aaa70a49f17cd93683b922559261fa9cd94cc8b50e9275093d152d4dd255948928c772ad4e4dd194bc9f52d7d5a92da1a6645842e86ada6ea4a1e51a9c892acea95))) (k 7 16 0xb1a1ea2b2c9552c1d59639a4eae912a74b477364b542d07276b9a9e8cac692ae265a822b631a82cb2ad7742d3b87834aca80902955050b195074f8aba78ca6927c934dd5549d452553b41d434ce92b3))))) (br 74 (k 0 0 0x0) (br 70 (k 7 17 0x3f52d504fb31c49a6ea0a4665a867d883c85433ed1731ceb652064f98ea0ad490a46639025a8f251b149f96f8b8ca7d93f3ed6608f9ea329fd36430f03313f54d43598b4a433d81c3c8ba685dd4e4b91f4d4fa2e63aa29ca672524a19455902bb92e4f92647947255843b9564b92647b164212773298ef2557d6124b0f50d3742d074e56649682ac96b01) (k 6 13 0x13a9e9466ca0699a17210cb010b3629764fa069ca032524b174b4a49fa65ada62a16baa8aa1d2cc7)))))))) (br 85 (br 142 (br 139 (k 6 15 0xadabea71d67ea0a8e9ca97292b4fb28c14f4711eabd2c8b4993a3f8e292ab6a094131e6b1f272a0a6b33232d9) (br 144 (k 6 23 0x5567ea2a9ab32fc99885599b29197e16599946bf10ab32354585823c9f59d473456691976a72fcd99acf457e7aaa97e5698e4c92a3b8e6a72757f99a1e91a8a5daf680a5a97becfd) (br 159 (k 7 22 0x4731e32468ee389fa85a023da362ca0cb5ab69a8f6bda367e8eeafa0246dcc9510a92a8296c8d3314e0b2cfaf24ca023a92a56aba4f62268a9c8755d8e9a983432223f4afa151a38a16bccf455575192332d1dd45344c11a2a155446a32aaa8e9553851686bddad790d2952e72523d5d50602286428de7f11a92aba889a2a72324fa553a496aeb3) (br 154 (k 7 21 0x49506488fea0c7cfb0aea5a42a8288923438f8b0d8e66aaa9c0bf1f6894ec10ceb2a5eb0a731f51d4b42d332647b28d2a1a31f4cd1e23d3e48d0b1ed335387160aec47cd123c9f28d0b5d89f538e2bf096aaa531dcd1071344777da4cbf9987785a32b3099acd2604fa35671b52c773454e97a4629d762363f3d14e4c8eea191ad9) (k 7 16 0x18d3d16481b1a96b59271f5055f14b8fa5aa0c8d01a2932a08ee92a72b1a22ab97ead92aa3d0c255332355553aae47d335d820d2a92c7d3349a035d2cc5c57b4650b4bcfb2553a46eaaa6a8a4a9a4813ed571742a92a9d046a9c954be1e5dae68da4685d9d424951948cfb4bd262eb394f47f5157342c9d5044650b4e53350c8d1c49d4ad75258f8438fe53af64bd0d3d47c8d575b2d1))))) (br 136 (br 133 (k 7 19 0xa5a765cab6468c6aba7ea3ac69789f1764fa8ea71dc83364934acd44f8f240cfc975a533545579aa9aa2935a3afe8795ab32865f9162fe529995a978bfb3a8f030852673f53aba408aa9a8c69492e0de459023889abeb2b814a53f59976a29732b45551c9d2ed5d176952e74583c8411b819ea5e9da525d8aaae92a146418e69f1dc6f504931fc812fca760c8b9aa871f) (br 70 (k 7 22 0x16ab313f59a0649871458fa3c8eaa7284d910e6384598e3d9047714d4e83081a66ada528bd3c0de6ab521d1b11d072d506a78be4b8b63fada928ee3caa2b3539424a90229c418eeb325503498b56cd1c1651b22c8da3283aa2b325447c0c67539022e5b251a7c14f2516455ae8ea51cd9535291d6424092b0f1021c48151d1755c5325d2192a0e9d) (br 79 (k 6 14 0x9ed8e3ed940d072cc9fa0e4e8c63989d5198e45d3b20e0627a4ea0ea6aa2a72b53b59c646c8b9164b9b99d54e8c922409424293a29d6656a5e7f) (br 140 (k 6 21 0x3ecbf40c29cd9b18128f6a78e281cfc639a92e9531d7687942bc93b892b54d4f51f18e49a3e9e93b2f) (k 7 18 0xbe4792ea394f2114f1740d2d41ca0acc4bd2520c5d2853d2d58e8ba9a31ca123c9d3f91659a835124a97a521224ca9d8e24a9d515415992a5a9b343059a9cc7349024c8c7978f61dc3563a7a81a7e2ca36a74bd0721c41a3e1e8b23a8c683a5481102bf0feb3a385951f1d4fe38a5e4a9a4d92fc7b4881ed2f3ed325a926c72e453ec62da8e4fd0e289264bc7b24ce241cc6950a7a7a76a3c0d7735))))) (br 76 (br 146 (k 7 22 0x2d4743d1b94a6aa085b51d214cd7923d455063e96a9c4a6c6b4946b6cd5450e3414ed33575798f91f9094296a9a9fa1e2babf20cfb29c974b632bb14e418975dae2aa922a69f68ca1e930775f94e4fa7e90a2e3f91a9d) (br 154 (k 7 17 0x28e8fa065caae5ac2c8f1064fac68ca82a1841d8c9f23e3eb8a468591f4a55148d3f23e06a71f68ca82b3ac2a8a464aa0c6325c41c8d332e4ad9732f28c83a5e5caae4bc2c9197e479469f5063e41c7b28c8142c9f9d8ae98e53c7d4781aec2d4c745c9125cb929d415b63e4bd7146d5529e3285a4c55cd140ca74bc28d0333a66bb8fa869192e5aa2ed9) (k 7 19 0x4fe5e50d34855155d46c9da36a194e4eadabaa071f45c538fe68a825193b1f4cd1b5550f42eba4294d50cd99f8504b55748ba2c7ca39225ad0d55819472d5418bca415a6394e6891e4aa0e5dac2bfc7d553ee8a469fa4ee332112f8ca366c95a2b51959cbfbaac283929aa923a29024668690b0a40d19234d95769a102bfa2f8546d214fcb9576832d))) (br 70 (br 128 (k 5 9 0x81615414eca1364954b459a0f4d5858a458ea4292b21) (br 135 (k 6 13 0xa65ca7681abe3169a9fcf490a5f1956429c09c9353d6e7a8ba072950c9ea424f4d150d03a0a728c88594c9495) (br 156 (k 7 22 0x25c164b927d2120e3e519fc8f2cc952529298e8b95199a37354a5211dc8f12963a0d6727d170ab2310eb39063a94d3d8fa324a52548d3d4665aa689550a9c1fab095168cd63e47d835ed5756d3b48d333ed792464a598285a290c7e5285a9a5767a53632931a24aa2e49b22a6885926950d4d14f6323aa824f57240a42d9) (br 163 (k 7 15 0x55ea3358faf2775654d23e99a86b6c1c3ccf53f041d4353c7d3350499c5e6aa6bf42563ea791b4cd439a91b41d417ea7e2bb1f50d352cd074fca19ea9b2912f46e6a9494646d294d53f56ca39ea9a4a53f57d6b3452d598b3344a14a4a383c87227d9068d9469ea7e9d966aba8646c9f28c8350c90a8651c7e829995146c8328cb32849dcfd3350e520eeb31cd3b1ecfb28e9b25) (br 177 (k 7 18 0x3a49b45034fd6b29184691e54f5953f1d4a16390aa70f227a81cd5174a4499e54eb3204fb274d91f6d14950e2787e519264890a4e966409163b881ad49124d3346ca1206909428b4b4fb47c819dc0f942968b5348eeb353848e068f8eea71574d63e59a4c814cc7563a0c27a5ca9696b64fd8fa82928233033390f733650b10f1b1dd5b10a835393a0eea725d574ed669f) (k 4 6 0x5ab6525274b346d663398e8192aa7)))))) (br 148 (br 64 (k 7 16 0x23cb30b33f97e6cd0c305265da86fd11f5fa7e42ada999827e942a292eaec2c5da164f97ea18ea5987d28c8f3f485216b31fd223bcd41dc8f8f90f51d7e6387f25c8759a868384b2429d23c7d809034857356d3f2cd2311c431ed1f41b1492881c952d2293e859a25cc7758cd2429b2a1e24839ecb324d959a8ea1dd2f4951748d8e5990ac525cfd0a70b10a9f18c7b2894695) (br 58 (br 74 (k 6 19 0x83a8e90a2e8ddfd4e438de4ba5e29906478693b96551b14818c2a1afe3b9470b1335d98c29e0e81a32978f6518ee45922fd) (k 7 22 0x29c7728a4992e6942c5914ceea7a7a2ea2c7b21453a7e6a29cc59f94624d1f8b91f10c5f174592153f22ca327e061dd1e22f1f27db280ad4bf48400d031e5214b54e45a02a48d15f89e116fd25d1e3f90324d8e518c69126a62a02c114381a7ea392e8393d90a02a4a2e29cfe9d)) (br 74 (k 7 21 0x23c8b495391cc8351d65405072cc9d24d4315b4952f8ca9e85d8d49239fa4ce0ea1acaa3a1e808aaaa9848ba068f91e4196680a0e28aaea1e8d92e83a9e979177d5c5178c80aae28bc65fa90a177f14f9ca3242d1f4847922d07418c64ea028793e479dc46d17629164ea86a3) (k 7 20 0x3149328d0322cd58fa4592685afe4fa0e9ca3e4b8cebfa328ba4a0d5faa75a97e166a0cf4351658a51a428518e5d97e8585997e6c8f685cd67aaaafe03faccc79ea9cd924c63429fa09f53a061e86a5da3e8391c633f48b5a946911a26389e9fd0b4868a8ca2e7e841916a747c912fd012ec9f174fd92a8447ceea1a0e489768090a25cbf1fd012456645842c650b4fa429d)))) (br 154 (br 58 (br 140 (k 6 15 0x29cbf4b48b40d179ca8aa591e45a7e9d8f629d3e8b9178195b6cad453a0690a2e968f2c50fbaaa5a3652d3ed764fa2e952aac1) (k 7 17 0x23e083d1c7d175554e47eb627f22b50b9c7d76aa8ee51a36950e2bf3042936341d9112fa4d1d4318e91ce63eaa883b15434e636163b2a0747364aacccb9a8e99c7c818b87f4f8a3c7d1b50e832d22e81ae2ad9b28fa2ea7a2d075cd470fe4591e9f2ed035c90268845a9c7118cd14eca324d0313eb9488b2abebec1cfd42c9ca0e68ae68d9fa28c7d2b21)) (k 6 17 0x48acc8f2168fa0e2d9552142ca318c7b4aaec71122d91dc7f2fc24abb6349f478ee459463e92659a1638b044a9268197e485031ed072fd764850685a7ac5)) (k 7 17 0x514bb4b471404c72ccd12d69f91e91d361e8d976a3a8a4ce3e47c8fd1cb323e832ed4d9685992691c3c832ed1f31e4a12ec780b145250328d1f22e4a9c9b28098f4308b18d452ec97536429f9a30b0c750d23569824f976fd))))))) (br 70 (br 99 (k 6 18 0x359169348c831d45f41c6f2654d03a9ad418faa6a6a2e05a5c8966b5763e44aa6672152632e469f91616d0683a9c12a9354d2340d4e31ad473) (br 89 (br 128 (k 5 14 0x614b63baba9694e3fa4e8ea4295aa3252a29541cb5) (br 133 (k 6 16 0x49d8554d350ec7f51c874292f3d10b07126b905f1dc4b1bc7f42a06a893aa6a9ca32069513d24c738daa22ea0e4b946b5) (br 83 (k 6 11 0x7926aa9a2f1b1fd4d2e687a333f4d52149e528d9874648946d0e1246d4ab2c29ea3b2c9ac6e521de2e85236a392a2d8fe938d6a8c1c8d8852d4899492a8f) (k 7 21 0x88d34692053b6591e4bc942ca142569ea06595743ca44a330469204979293d4ad1942a4e90a0e02530951689463f92e3c8df254b41a49728c8353d1958c6a96cd50719637a55123455b5046f8b942a3a7265a3a888fe9da1e81c952726b19187a397323d9d4653916c7f8ba1e4bcac4ac922d91e328de8c8fe93a55260bf1b125032556b29)))) (k 6 9 0x23f251bc8b40494a7e80a06a11dca6a6a818a0b65013ea4301364951d4de2a72720d0353d164cae4a7))) (br 133 (br 89 (k 6 13 0x5054f41c42a06a7304a320e952522e56a43a424d6829a8f285514a1255512754e93c450114e60942568ba688ca4a9471d12632a76a694641a6aa2a0e8092a81) (k 7 19 0x26ad18b65094690a06a3b163792e5ca0ea9a7e5f2d573007e6a90aa6a0dcce651c874fd2981b16a701f8ca5297a4e8fa3a33a0220f35485411ed1d4442c656a3ab5c7d325c96a6893a2b4197f4d4264915051b3066aaaae4b193a8320501518274ad3aa8a448d24c90aa70acbb21c6324f6b4ed2f28e06bf)) (br 126 (br 83 (k 7 21 0xb9a8e418ee93c7d495553f45d0746c47a925fd2c7749c8f2d47b45c8b4953f81a0e8d89fc652149d6d16a35cf51b226462552641ca41d5178fa36929762b646aac748fa065c95a5f90640e4e47cb92b6468da829fa64b3) (br 93 (k 7 17 0x13d918de5fa5ea4ca5412d49951ca3ae65a81796a69244c1949255a4d15253d52d591bca14092e49428e4a90ad25ccd4a11bd4b26b5925d331f24a0f2fd6b4bca323c931d55725e529e99660c644ae5260a6a5ca43072cc095a391ecb2849126656b2aae9182572a4cb4465253258f9671d) (k 6 18 0xcb00e4ca8e564c8be9390a45a5ea0c0d6d10a8354d7e89006ad24c4a830a055144a4e9e8de5fa3283a9eb32d4b9))) (br 140 (br 76 (k 7 20 0x730348d5320c5c5353aa4a42a369095d47d214e88553aa6bf28d12488e63d8d63c8fe508ce8391e53863c94a71fca594683aaf35224fa1f46b2248f29d3a40c8741c734bc5128c65942b38ce6317c8f4a83c8de30a9d0728ccb18c7f3a95b48ca14baec81ab41cd1e5092ab5) (br 58 (k 6 20 0xc69523d0754da2378fe21c6f65912bb1dcd6818fab591e3da221c90a3f8e6449268da9c8b0cb4e92253afc830bf2f9169e94e238c63b94649906b52b517) (br 46 (k 6 26 0xf2489123d8ce43a0e93a3642a752f4ecd11f4a124d2d52d35514d947cc72b446d66ae8fa5691e6cad4c1) (br 52 (br 90 (k 5 9 0x2cc0b3e8ca5994241d2a3daecbf2fa0e399263b9068bb648b8851ed0719e52a7) (k 7 18 0x22c3e80b97e908f69d28401f46bb22c94895544e89e9a2a5ca57688a4263a3e652fa8e828a4a8bca5614e56663a8a8514e3fa0e63916519b25f9773520c48e52054c7a2a969aa9e96aaa49ca51d2564bace6341d768b8e64194641c21eb990644cfd1b25d07239179591743c352246b25d2b32d1ba7a7646d1793aaa51ca56695)) (k 5 16 0xf2c754d4e8e9035d9469502b599468520c8b1f465364bf0e4ad))))) (br 63 (k 7 18 0x90ae68193a45a4f110729943d01099a387b20c851cd2353a5680b1d1d20440a6a539a2c104792a4692caca34a88a60942449a2b386f28c3646b9193d5188eb987d49b2c753466a4b84cc0c510cc731d54e2852128c971e447838cabb14ead0a0c0404ca5964a94696a2e3794e8889fa569d9a2cb45e6a8381756ccb27a5d92a5394311406a2b3) (br 147 (k 7 19 0x44529244932d52b1ec8b4bc1d511539b24e8655ca764390640b2c94a3e92a36a8a5a88a8e6ca028e8f65aafd071575063a9093aa69a2a88912753f2250156e524a8899aa2e2144b4b6912e4a1275252554e8396a88acc4f49d364812e5972326a60a7a4b511526f22764a4ba525aad660a8cc1a4a8f96b0334465a9353243015f91f40c91444b92d493638689a5012546f4953545d072d51159a4663) (k 7 28 0x1a4830da428fa3bd8c794ad2d20d41525398f9669eaa6bf1147552cc1475112e4b548c13d23d2d1dccb34acca348c7547e5263a3a9312e0d29724c474ec678f8dea58b628e1a8ce4a8b71150499484873451d246891d59608916c614750395a52908818d289444a31f4b98fa642cad4c15f8cb598b953c972ce0ebb08fb2d214a56d56c8f2555546d3248a7a2457227ab6afd3f5552346d6aa4a2ed9)))))))))))

set_option maxHeartbeats 0 in
private theorem part5 : ClosedState 117 238 (0x80300040000000000000000000000000, 0x243c480000000000000000000000000) :=
  (br 94 p5_0 (br 100 p5_1 p5_2))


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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1.H1 := by
  intro c p hlo hhi hc hr hb hs h3 h16
  have hp : p = 116 + 1 := by omega
  subst hp
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  ·
    exact one_case (by decide) part1 (fact_or (fact_or (fact_or (redAt hr) (redAt (p := 117) (hq (118, 0) (by decide)))) (redAt (p := 103) (hq (104, 0) (by decide)))) (redAt (p := 139) (hq (140, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 121) hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 111) (hq (112, 1) (by decide)))) (blueAt (p := 112) (hq (113, 1) (by decide)))) (blueAt (p := 113) (hq (114, 1) (by decide)))) (blueAt (p := 94) (hq (95, 1) (by decide)))) (blueAt (p := 134) (hq (135, 1) (by decide)))) (blueAt (p := 104) (hq (105, 1) (by decide)))) (blueAt (p := 109) (hq (110, 1) (by decide)))) (blueAt (p := 99) (hq (100, 1) (by decide)))) hs h3 h16
  ·
    exact one_case (by decide) part2 (fact_or (fact_or (fact_or (redAt hr) (redAt (p := 117) (hq (118, 0) (by decide)))) (redAt (p := 103) (hq (104, 0) (by decide)))) (redAt (p := 109) (hq (110, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 121) hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 111) (hq (112, 1) (by decide)))) (blueAt (p := 112) (hq (113, 1) (by decide)))) (blueAt (p := 113) (hq (114, 1) (by decide)))) (blueAt (p := 94) (hq (95, 1) (by decide)))) (blueAt (p := 134) (hq (135, 1) (by decide)))) (blueAt (p := 104) (hq (105, 1) (by decide)))) hs h3 h16
  ·
    exact one_case (by decide) part3 (fact_or (fact_or (fact_or (redAt hr) (redAt (p := 117) (hq (118, 0) (by decide)))) (redAt (p := 127) (hq (128, 0) (by decide)))) (redAt (p := 108) (hq (109, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 121) hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 111) (hq (112, 1) (by decide)))) (blueAt (p := 112) (hq (113, 1) (by decide)))) (blueAt (p := 113) (hq (114, 1) (by decide)))) (blueAt (p := 103) (hq (104, 1) (by decide)))) (blueAt (p := 106) (hq (107, 1) (by decide)))) (blueAt (p := 110) (hq (111, 1) (by decide)))) (blueAt (p := 102) (hq (103, 1) (by decide)))) hs h3 h16
  ·
    exact one_case (by decide) part4 (fact_or (fact_or (redAt hr) (redAt (p := 117) (hq (118, 0) (by decide)))) (redAt (p := 100) (hq (101, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 121) hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 111) (hq (112, 1) (by decide)))) (blueAt (p := 112) (hq (113, 1) (by decide)))) (blueAt (p := 113) (hq (114, 1) (by decide)))) (blueAt (p := 103) (hq (104, 1) (by decide)))) (blueAt (p := 127) (hq (128, 1) (by decide)))) (blueAt (p := 109) (hq (110, 1) (by decide)))) (blueAt (p := 106) (hq (107, 1) (by decide)))) (blueAt (p := 130) (hq (131, 1) (by decide)))) (blueAt (p := 133) (hq (134, 1) (by decide)))) hs h3 h16
  ·
    exact one_case (by decide) part5 (fact_or (fact_or (fact_or (redAt hr) (redAt (p := 117) (hq (118, 0) (by decide)))) (redAt (p := 127) (hq (128, 0) (by decide)))) (redAt (p := 102) (hq (103, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 121) hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 111) (hq (112, 1) (by decide)))) (blueAt (p := 112) (hq (113, 1) (by decide)))) (blueAt (p := 113) (hq (114, 1) (by decide)))) (blueAt (p := 103) (hq (104, 1) (by decide)))) (blueAt (p := 106) (hq (107, 1) (by decide)))) (blueAt (p := 110) (hq (111, 1) (by decide)))) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1.H1 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1.result
