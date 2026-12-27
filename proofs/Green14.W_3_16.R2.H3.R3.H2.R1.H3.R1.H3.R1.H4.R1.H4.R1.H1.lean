import OMAReductions.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @GusEllerm

/-!
Lane-parallel unit propagation branching certificate (`reject3`) for
`Green14.W_3_16.R2.H3.R3.H2.R1.H3.R1.H3.R1.H4.R1.H4.R1.H1` (i=4, w=2, extras=[(70, False), (74, True)]).
-/

namespace OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1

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
/-- The cells below `e` and their mirrors. -/
def maskE (e : Nat) : Nat :=
  Nat.lor (Nat.land (low e) (low 238)) (Nat.land (Nat.shiftLeft (low e) (238 - e)) (low 238))
lemma maskE_lt : maskE e < 2 ^ 560 :=
  Nat.or_lt_two_pow (lt_of_le_of_lt Nat.and_le_right (low_lt_512 (by decide)))
    (lt_of_le_of_lt Nat.and_le_right (low_lt_512 (by decide)))
lemma maskE_bit {x : Nat} (h : Bit (maskE e) x) : x < e ∨ (238 - e ≤ x ∧ x < 238) := by
  rcases bit_or.mp h with h | h
  · exact Or.inl (bit_low.mp (bit_and.mp h).1)
  · obtain ⟨h1, h2⟩ := bit_and.mp h
    exact Or.inr ⟨(bit_up.mp h1).1, bit_low.mp h2⟩
/-- Add the mirror images of all marked cells selected by `F`. -/
def foldM (g F m : Nat) : Nat :=
  Nat.lor m (Nat.land (Nat.shiftRight (rev g m) 18) F)
lemma foldM_fact {N g j m : Nat} {c : Nat → Bool} {v : Bool} (hj : j < 2 ^ g)
    (hs : Sym e N c) (hf : Fact N c v j m) :
    Fact N c v j (foldM g (tiles g (maskE e)) m) := by
  obtain ⟨rfl, he, hs⟩ := hs
  intro x hx h
  rcases bit_or.mp h with h | h
  · exact hf x hx h
  · obtain ⟨hr, hF⟩ := bit_and.mp h
    have hr' : AtBit j (rev g m) (x + 18) := by
      simpa [AtBit, Nat.add_assoc] using bit_down.mp hr
    have h1 := rev_at hj (by omega) hr'
    rw [show 255 - (x + 18) = 237 - x by omega] at h1
    have hc := hf (237 - x) (by omega) h1
    rcases maskE_bit ((tile_bit g maskE_lt hj (by omega)).mp hF) with h2 | ⟨h2, _⟩
    · rw [hs x h2]
      exact hc
    · have h3 := hs (237 - x) (by omega)
      rw [show 237 - (237 - x) = x by omega] at h3
      rw [← h3]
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
      let p := Nat.land (Nat.shiftRight code 1) 511
      let bit := Nat.shiftLeft 1 p
      let l := collect h (Nat.shiftRight code 10) (Nat.lor s.1 bit, s.2)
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
      let p := Nat.land (Nat.shiftRight code 1) 511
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
      let l := collect h (Nat.shiftRight code 10) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      cases hcp : c p with
      | true =>
        have fr' : Fact N c true 0 (Nat.lor s.1 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fr x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h (Nat.shiftRight code 10) (Nat.lor s.1 bit, s.2) fr' fb with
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



private lemma bool_ne_eq_not {x y : Bool} (h : x ≠ y) : y = !x := by
  cases x <;> cases y <;> simp_all

private theorem use_word {c : Nat → Bool} {R B : Nat} (F : List (Nat × Bool))
    (hcl : ClosedState 0 238 (R, B)) (hR : maskOf true F = R) (hB : maskOf false F = B)
    (havoid : ∀ (b : Bool) (a d : Fin 238), 0 < d.val →
      a.val + (if b then 2 else 15) * d.val < 238 →
      ¬ ∀ t ≤ (if b then 2 else 15), c (a.val + t * d.val) = b)
    (hF : ∀ q ∈ F, c q.1 = q.2) : False := by
  have hn : ¬ Goal 0 238 c := by
    rintro (⟨b, a, d, hd, hbd, hap⟩ | hns)
    · have ha : a < 238 := by
        cases b <;> simp only [if_true, Bool.false_eq_true, if_false] at hbd <;> omega
      have hd238 : d < 238 := by
        cases b <;> simp only [if_true, Bool.false_eq_true, if_false] at hbd <;> omega
      exact havoid b ⟨a, ha⟩ ⟨d, hd238⟩ hd hbd fun t ht =>
        hap ⟨t, by cases b <;> simp only [if_true, Bool.false_eq_true, if_false] at ht <;> omega⟩ ht
    · exact hns ⟨rfl, by decide, fun x hx => absurd hx (Nat.not_lt_zero x)⟩
  subst hR hB
  exact hcl c hn (mask_fact true F hF) (mask_fact false F hF)

private lemma k_H1_0 : ClosedState 0 238 (0x40000b0008000004044000000000000000000, 0x48074000000000400000000000000000) := k 8 15 0x81131244504a684d85953128228a5a2d4b933c172589ae0ea0731d4f502c6a3a864f97213b0a21484f97209b2c44b51521abc856d4308dacea3a32b2811e10b54ca39363787533c4f82162a8de49a82093ab64f84face08126c5c9b6a6826cb105927c36cb3811ac61b6ab87aab608f1dd5f69d393041bc1ea4b8968f25b81342049320cbb35406f6e4a306b2dc20426c6318d29a9f84f8cf23d3b0811410a24053b1a40caaeaa094d55c182a09315948505349eada8a90939cc9
private lemma k_H1_1 : ClosedState 0 238 (0x400000b0008000004044000000000000000000, 0x4000048074000000000400000000000000000) := k 8 17 0x46443c289aa1b25789a811e2aada8d90b08cada4e4e92c42ac0b32a4490d924c55ae203a97914e9e9520de44855824c75156b88e22884e42ba6a0934d47f0b297943443ce90318b3943594bca1a21e74b22216b6a8240858c8c8c62ce0711cc08c6958d43063232a788e88691d18c43487a1610e549b68099a0de0cf24ccd09709f04f8931fc23c471bc328b2204730d70878de047066379ea678db26cc100a2438438ca0da09a3f8751bc9b052d312bc8333c36c20ccf3346b97216210609b204e933c04713404d144872a40c643893204830f26a8679825d82e4b106d10a21e2c4e933c03ca1ab2843d5712b09314e9ea66a08a21564e484855a824080a6a6a9e282112a688611b2824654d27a42a02668043144890691c4970691e4d52dc272408d91720e627c409822ecb5
private lemma k_H1_2 : ClosedState 0 238 (0x1000000b0008000004044000000000000000000, 0x44000048074000000000400000000000000000) := k 6 10 0x510f2688b95d41269c8879b21073653d26a6a82040695d52b24e6c9922e50d0438368a21e4d11720879929e9e22964cc6783a56524c344af4e51d0087a7248aea6796a364f5
private lemma k_H1_3 : ClosedState 0 238 (0x4000000b0008000004044000000000000000000, 0x144000048074000000000400000000000000000) := k 7 14 0xa2214cf1ae42415e9c86784dc8c99e578b296d2c4144429728a9a207916e19e59a726a87a94d2723224247913929a14d27a2882ac43d1519eba93d4649cb224881b81c8f209212639ca918d02ad910456500ea1186e9eaea3c8a211503aa2a48d652f286867ada40831a289ce3d4915041261266d95e0ce25c1c4932acd13340592443899a2c4d90288102bcada5356714300e48733c55a3201c90e48af2ba8204af1269c9a2364b5
private lemma k_H1_4 : ClosedState 0 238 (0xb0008000004044000000000000000000, 0x544000048074000000000400000000000000000) := k 9 17 0x16d18219d6949b94f0db19a05a0e849c91a6e56da5332bc81a2d685ac086b52712355c2762e80c10e4b9192168756b405a5dc6f335430b9236a7aea0b39827a8998a19195d4b3b5a0939ea3457733565454256c091504cc5fd8d4accd0182102324cf50cad9b6999194556543410f23612b43c8db1a66a0206496ebc833cd94ac364126144c15c484a4e8682f2809710b8a025e5915d426c2e4b74dc0b9334b756c24d430689792129d9330a086d8cd5e4d109310964d6d4dc5e45d53b50c2ed0d49c042a86baa668da2a0554dc9580352a19a2b2b22999015d412734466a6e8aae209b3440c6325753340cd53d330570d119293864aae9ba2abc88aa128e83b88e88789fa5e1264ad0112b33ccd16aba806f59cd10498ae59cc109133527455195340ba0eebc99219278811933caf16268828c5b8ee0b685a3b8694ec2324d86939cc94541574bc93a1e266282918238bc8b89791a5335351517500a352ca78e2738af5d5714745b45352709fa5e0ab645270a1a4e455235d5192126680915c4bcaea594cd06cae2144c943419a8781dc4bc91aea66a326aa7a12f49c9584989195e8590920e03658d4ad0b041cdb16ec283a9269391b5342b62aea1ada4f4334126c29013442bd3d4cc24d1b4541433045da4e176065591342b7aea04dabea0aca9592f43c2ed1b0cd18219a2d5332368a9ea2e22da11ebeb0a454194788b55942dc4f467a9653409333c51a6e0c94f450ccf5b5571dc1a219a67a6e1a29e95e0cf1765a8e93d51d06c98218236581048a5609f304f515eba80e65a8b21562dc910cd1b238ae221ea0a1a1261b2077664c8a4e4ad0f13d25616e16e9792743c8d868a12a6814b3354143cf535539
private lemma k_H1_5 : ClosedState 0 238 (0xb0008010040044000000000000000000, 0x48074000004000400000000000000000) := k 8 14 0xba9114c48082c64f869843a8e4ccbb19e5e8594b7a66739a215f1d6a88d100a2baa6698810ec4a662c4771ce8893607b5440bb26d111a4b91451310671111ce3183e872a28f15dc0858c69d8eec689885e90b0b708688848a32a29393a4232e18465c31dc404998248488d2a2a2205c4695154739c9b17292814d2cab89394ec04d114948c89991d0ab2ee1a6049174871564dace272589a20d221c46c2ca3189b49480ace538349728a818d4d26213144412350c633644305ea8a4c4590a683180ee475955141454d57c07d5355f2e2a9a660afa6654d311129ca221472442be9f915514e726c03f92b135331ce4554d2e50d
private lemma k_H1_6 : ClosedState 0 238 (0xb0009000040044000000000000000000, 0x48074010004000400000000000000000) := k 6 11 0x29c43412b20c3fa625080931fd2d43cf533c09f24e4bd0f08113e8da7209b51c26213a4e48c0f2558cf0559022c49f03c95641a36057d3965455262878408794453534429cbd
private lemma k_H1_7 : ClosedState 0 238 (0xb0008100040044000000000000000000, 0x48075010004000400000000000000000) := k 9 17 0xa5a62c68488396742445c849c95a1615e39d1b624490bb03ba4e858678bb46d4d073a3611b2324881a23646413e8cb122486245da62352c0a22a280cc870451e40ca1451b12742c2116d01cc930ee3086994298811e1b90e15e4f9222e45d0808ce0e4308758b95342e59d4457508dafe12341c8dab632a1112163ea9a15f5f457cad922bab220644192569392342c8791b5b4445014e41945b4a890214408e5950b1762361895b51933c256859b62e9e226a29aa28f115f16507b5ccafa562bea1aea29e97813e39c5d0f2ba85e85d5652c6a78e996350d510bcaca54d350a7a229cb2216536c0c63085105d14f144db15614318cbd5d5310da88a1262883997a17a0661544ad1918412e319122e4830498ab44418cbd0f411c478ab244cf03daea4e429eba818575544a393e5884cd11024c5d27c55aa20ab445454040ce8c8d3063136047aea51533272a780d5272468c90724cbb47414749c97a1e0e925ebaa3609f09d95627d2b25e87855a369c8b28634bea662669384891b13359419e3084f922ba8ba1914ccc154409f5d533023c4ba963f99e9ca3a04e4a2abe99936889ea32247424d791574e41776454d09b157534a2a3a2a24453508149d3707f0a61a69381fc530ee9aab614d05ea9a0ba4e236464bb8860498a61dc4193e0498a620c6308e5588c95e01924cbb4d41ec0ce43a8608a144ab1ce4dace023616b3a2eaa20fa475392c515
private lemma k_H1_8 : ClosedState 0 238 (0xb0008000040044000000000000000000, 0x48075110004000400000000000000000) := k 9 16 0x21c692ec1440595d5332444cc8127c1452a25d92202ed7523c519260ee5b94207913e23c632ccbd1720b124c4944b49304942d1eca10510a689a3d87726c454f52dc49403baa2588aa22a69858858a763d9ea10d134266c685a5c93e07d0510ee1f49b2dc5e94e005d0aa3d8c61cd8d0b40ba18c328fe2045927c0b24897a5998209310d236494d328420c1cc3f8b21060b42c9421474e4793d41dc3d81fc3b9261ecf514e6089a8a702aa6211405bafa2a8ba929427884b84d4912cc1743683684b48daca4cda310c17625c4d15e9a90e5c825a8c814a4a508a712d26e05087a2ed8d0b42cc5789c92616e3f8b210d052a8819c3d0b2408867a84dcf502a84644d17c19c773d49314e608175351111155949ca4a7884183d4bb21cb959c1268c84644197a9689885c41ec499829c84ac110a7a7211e60b6a5b5510a9aa25c5314744b45d53f4642561268e8fe21e5ba227a88c88303192247818c4197625c5790e5ca96005d055510f47b1567a9626781ec0a6339264d81ccb307b2e49f11d21a08393350c9312e3f8455253c415c57972304cf0a109b43447421a8391d33c0594e45dd51205153d421cb934cdb
private lemma k_H1_9 : ClosedState 0 238 (0xb0008000400044000002000010000000, 0x48074000044000400000000000000000) := k 8 14 0x1bc4294606f10a518b73245d44785b9166785446f096a623089134c0e6a184591e22a474930bba660ba14c831264f84651d127454bb0298714f425ccd2ac22c1bc3c80f49713ed88a211d4cc1c432a8a499a66885c834d4712e3c80dd1106aaa2388d30cf09990f1bc419a61c4516443041bc388a224a32afa0668d54f467a1e1768d915464b308c8e61c434819a3c8d943c1a4590a33245d8860770dc112388c10c23985d80ee9f9922ec2d0751645f0d2bb896860a8a28c0d2458ab50c30428a4e2dd09051634a7151092a924454711124a3282e88f0454d32862e8531bc17c71151071444514b2a4a04bd0f222a29229887a26232afa0f21441c42a8a89311e441c5134c5bb22060889544245315e433c595a3495193d416449d190f20a299a8c899a3a28a92a860999928e84cd45494eb029c88aa29988899e03a89351d19133544c14b4e9
private lemma k_H1_10 : ClosedState 0 238 (0xb0008000400044000100000010000000, 0x48074000044000400002000000000000) := k 8 15 0x3d1e50d11d4f4cd1252221a60878de488e94c48887a21a444112929315f46511d1312469f85d93d49c24ac493146d19015c9111e3983988f0730750e6498878ee0b815c730510f42d5dc22c49a960ae13c1b8de50a8a09334c17cc103c99a354a71492621261265cc132629988594351cd70c13a52d11d13f4642c4538e94b449c1ea9392f4640c119abb94e21a6ba5a002a3caea99b2211929d2d474126668d5445471331ea1ea8c874a5a15e04f0a21e8151e496a3a8d85dcf502daca8514748db22464cf12f2966b8d54c5510d106f15c6b88c9ce24a0575c53d13d25a11924ad292d62428cd29b159414434467b5212266aeaa4811973c6f3348eaa22a22665091951547091091524b294546c1bc0745709e0bc9261b8c224a514c10a515017c652ac1a42b94e344d9
private lemma k_H1_11 : ClosedState 0 238 (0xb0008000400044000000000010000000, 0x48074000044000400102000000000000) := k 9 18 0x1563ac23c428f22624557d0364650f2538b94b413e2aceb09f50cc90689060d920c478b31bc3046c8e60d115c334a315e3b8668d22a81dcd11820b315693865ca117296857a7e1b841c8d89ea7e2983a8770cf5dca5829ca114b1443491e214284598ba1b8328d118224a8a1aa08e94b1d25d8b159410d3046aaf27aaa205e527262a38b3aa25d81a44933c10aab9114f5450ab33418293a2a878d8822a078e617691ade11e27d432440a71444940a648a8a509921426a9468c8131655511110e951492b12182b2853aea2b853035c6890e2e4570860d14fc458be41820c4f08311c21c5302ad3f2561e80b90913c218be0438a641c4f0d710c591710c14b4611750e4aca5d5510518be14c23ae2328ea04cc3718448a9a4f427c4b8ab35c1643094e087b6e0b82c835d3d2debba8a454a10cd3a473020cab1d41949f02986e2bc931e425c27c5790628c0e64f9263b825a4c47918433c33d4522a508d28582e8b91ea11520e239272cc1192cc68a3a35c970b90b92cca302891e1064b84cc8a91e2bcf501b91e25ca104193711c8396667820d4718d4ec8e820c511aa5981d40d837ade1445305d20cd11ae4f8494a298210a2e2544c10f26b84548ea66514d103b86e13c0ca2a8be509261420a124c124970d11ea4fa860612e411e679429690e69822c570a108722c1142e946142498ee0c21942f8f225a0791d296a621663d4910518ee21ca11a4b7
private lemma k_H1_12 : ClosedState 0 238 (0xb0008000400044000000000800000000, 0x48074000044000400000000010000000) := k 9 19 0x88aa233421aa88cd49c1562884b86b8f52ad434542ac59a120669728e8559ae968334af09716e6986483a50b03627885a7e5581d2438c625a279760f245406f49d474745d9661b810e2f94e14359c22468a7a19235d0b2ac07a24ab18c60c119c4fc21492a2a9ea465d8454d711922a689a619a0e2608892cc33c21200805404a324b5510d70d51aebe833527216a88c21a638829cd54448904f88511e5d817c6690a599822fa464d1018cbb1063386b8d1144c90dc27a6883a98203790a1d4c111d1272368c9a22883a86b9922c81082bc0103190a1ac37aa2444511a24484aa28438388324a711eb98e60e62162dd530192318e621ca716ea191606317c18c3485f35425a218a394e4f4cd08c8e66796625a12d18438a6211e1dc08f2cc6ba5a144a189e25ebd80ca1cc852ec8b52423c21849d75021c635cd3d2ec21c3b99e8e9a612e12e7883189709f08cc78a209f11e3a8672e41444452d0bb02785a10c0540e90a19c23147262078a383ea8896a124481662a2888be3189f1e48343c2dc4f813e8a8cf1bc0af4f467a3a4c54b0112cea7a9386aa16849a216e106be8698cd19e8c879018c835f4176608cf19a8c833c5d883544790cc1641643ab0a08b15eb781e03aa18455510bb22aa2887852cbb515315f4106a88f21e9ea07895e2dcd31165c839839ade0e613eb781e05f1e43a869144b32441ac2561cccf25c5585389f078a3a0be3046a9663a453aa238829c712a216629cc119210623a4c49f0bb2acd1098a1e6aa4e0792ec19a3052329c454b30cf2e4b73ac13e858398439560c64594e0424eb1e53d344d9
private lemma k_H1_13 : ClosedState 0 238 (0xb0008000400044000000040000000000, 0x48074000044000400000000810000000) := k 9 18 0x2dcf5019ab6b627aa320185184f16b4d10d132466a4e1825d523048a4e8da2a21a08a8b12ac67a86464d11193d46ba3a0668e2ba919009d7343c0ba982508b95cc7aa4e25e1b216e42d33050982335275d5230bb4650d02146b08cb5ac89623341196dc1719a16f4cc15e68a4e4657f1195ac16299a36b281c40eebba864ed2306899216e50a66055a7642cd11ea93aea8a81114ac97aa25d8145654551d52423688919127256256465650302999823652b0c149d7543435d1d059a660830b728459aea4748da9e149284770b32368ca2aa6819e5da321821820ee21c271090a42162929999234c678660d34cc6786e0f4a109118233cb306535d0d0604305b551d2700d6318872ec4f9a235cc9474085982535270d1a4e9dace8aa8a122122678cd115034d1d45484b22024b129392325e8c81451d11911d5d47110a789a215622a6989591933ca105882a6999234557d1445145c4345450cca13d44548e84cd1521a858b735d3d050a8a0c95152f02881229999233ca1514a8aea00ca8a678788cf2cc4ac919ae1a621e34c8cb6a232232da843c465af53cc283096513ed196d6dc173453d13d0cf2cc2cc68aa28e84ec8691d232678d100ba879110f4910cf10d222278388a216e1b81a2baa662226787a50919514f54c42c40e6498b72841151bc832e43a40ee43842c6720c1446f28423c184a59512ca4283786320cb933c0b290721e6990b5d531003a4288f6dc1752421e48d310b71751753d28427cb935c10a1442dc86a225c99a3652d
private lemma k_H1_14 : ClosedState 0 238 (0xb0008000400044000002000000000000, 0x48074000044000400000040810000000) := k 9 16 0x2500a85d144066b62be8a23286e0cd0d319abe8a21681b83881bc2487a458388ea1dc5f024c5f0dc7330419e8c8455190cc0a3156998cf037312222455511644454b5f427e679154643d24408333c444d5544292544ab126668f222a05f10e8ea661150874cd1d24c4dc0e22f88747422c4191e25ccf03a8be0510ca2f86722c0792142e8be41830833906194872ec0791ac04e358e214c5f0488a6338972ac044248610608660530646087a0ab2de1762ad632ce2986e488134771cc9f344344305190f55441068c80d410c9750c43cb759410f50c8ca5a03743cf5544cf1110970c92ac51a8603c8b2668192438771ac17c224876241e47147406f59153c3714d0f2dc93a6623226692a1674820d5101d4428d65199a0ea2144749706b2dcd304193e68827c464a332468851c4755128cd34540d31d44294685822c03e1e9062986988323c5b99e5c82f81d443a8a0e621d333246a83283347123c32475000c248be1ccc91e4a300ca34a6606b0e69999a0491c4d91e44495606c8be0d61243984e0cd7701e8ca07550c5b84e08d090878e20d21ccc9176219165385385152d24a679150b74cc1941445f12213d11b4551901bc328e22457108f22a4cd5149ccd043c7312d23a83a326780de9386e0835250734d4704885c8795d5331761114cc8792b0d316eba8969d2678449aa988538539820f26a88a83c80f42190a0f227c5309424a6669816489019a1b83d4cc8519422a164cd1e4b725cb3
private lemma k_H1_15 : ClosedState 0 238 (0xb0008000400044000100000000000000, 0x48074000044000400002040810000000) := k 9 14 0x23268a8a28804e2f85301182717c29ae22883c8ae1680140de0ca56578248211a40640e829d3f0672ec690428a22acaf01d1cc230144792ac2acbb0510f26b85a0510598ea118112338a21695e1b25c429cf11a42910c06b89e2e8420ce14819c751240e62e8750b715c2794212605f24c7504323c448a209321424c358ae02b852074750ce2181189e37812627c49033c21074610ca2b808c2982a288f21b85d40541083e278430231220d60d62b86e16619c6b886378078a7a6890717c33caf474544cd14413d3c5310398ae1b85128435034c6b1162781dc5f0af1221081b14c17c4301b01e0d70b45f019d1d2bc4889e06e01b84e358f22445905183e0a41ea345431a60b85781b05a3b86714c6f0929193d44c4d71a20a31662f81a23a87727caf0f51ae488de0e625a3c4488be00b22c3989e0e62994202f237a5a495310a4aa27a8be00a142126969254c47a8e6328ba0791bc27c338498751126686e0ea073b62a8844a8a1eaa4a8e1260894fc458461461385889e35814ccf021a7aaa2ce9ae3553117c1ea698cd11911d524d12bc510f41ac34c0d6698b73d423a8a9a24980a423c591bc14b0f4428f21bc933340a203d164298de6685a151334164539e23642be5d8f12846905d0168a61241e82e12b28a304a10f2a584786716428c6f24424c276608d52cc5185d87a8a134c29c508913542acd74c41ae9f847a5635821e2183d29c689b22f83c8074210be1643485d0ae218142108351744f02f85910c0321ae988f519400b82a1b92633cd31743d1cc33
private lemma k_H1_16 : ClosedState 0 238 (0xb0008000400044000000000000000000, 0x48074000044000400102040810000000) := k 9 15 0xe61dc5d0770973d4598b91a40dc4b806e609ea2845984e0cc750174429a20751062e9ea578488999725181b8f12364cc03343c3d0791d420c3720e9396608f0a68e81ac3735c971bc28425a6b8d12ec0a62483725c0f5614252bc8702f87330443c8e80d6b98260ee1b8733043c9ae11d0dc4f435ccd01e5715341d422aa28e9314cc23228a8a68843c0ba1b84f23cc9a5a0c1014194195140460945f04f0a21b85d8667a94249802e3085909a3982682e8d11240cc118598b20360f2118a212620c4d1bc18435c5905d134730dc3441bc49c372cc6b89e11905d544911820f54c48a8c1a3a688b314c9f0b905f061059112c08a643816825c3708a29806a842458674c45110c0c22785f0c904f34c458a64381445906717c851a41561764f91205102194e25c2705115c6922c2ac0dcd30284334cc0370cd332ac5da560ce4590e3582c8498ae15624c670ab069324324e905135c508d60ab029cc94aca31ac4b8be3c81e8d70d732403a0b44f0244a313c45067174309420a31262b832469946348f23b80d62b99a1e20f2508d212b1ac0ce27b72142a588521c1ac21443a660a66797200e846051094518660dc604454c45f194b7
private lemma k_H1_17 : ClosedState 0 238 (0xb0008050000044000000000000000000, 0x48074000444000400000000000000000) := k 8 13 0x8e8698f622c2162dc690b7214ab0428772dca304707507511c6b07508d8d23646319c24e218f60d2026266272518d21331ec4d4440f415c48c6328c3d9ce5b88e84750118c4048b0424690631dc431eca90b703e8863d98253811911c1c8d2a282148c8c68e88091123210f22231852477119444691cea280738eebc8caa22a69394cc28a1089133d1d2dc03d8c63b96e609d20698d615c4389592f22a10aa688a90d504a48f60d24596e101534282545010a2348e728cb9
private lemma k_H1_18 : ClosedState 0 238 (0xb0008040100044000000000000000000, 0x48074010444000400000000000000000) := k 7 11 0x1ac7389703f820c211bcb310e3d83d8464150c1474489a620c07a20c6f0f51d4b311101144920c7b0531bc9703493f4ccaf33c0d64381c84518c10e238511a43d43d44287b0e435c4442a200a5a2c8d20d2228ca0674440921651118222854459151069535010b32d6878a202fb2a2c8724b88891d39cb7
private lemma k_H1_19 : ClosedState 0 238 (0xb0008041000044000000000000000000, 0x48074010544000400000000000000000) := k 7 10 0x3d99e35c971262e22ee3181ed2b33c0239023d92e194e90d335cb711504d1ec4983f88b01647f18c3892e194b704087514926e3788790734d33354b302564659f25c18c3387ab760921c46b3547b01ac510c61ec652dca7
private lemma k_H1_20 : ClosedState 0 238 (0xb0008040000044000000000000000000, 0x48074011544000400000000000000000) := k 9 15 0xa0a728783ad4f4448c89384ad3943c266a5a224654d0a29d633c99a3a11121e2c8338458b267823a43d4f5dd014b406e2b81b8670691ac7b03c8d6069544291941a40450dc6b0ce3c8679d25582c80b29ea3a46d33091454e729c22425a448911440f422a072205ad3022690e12d4348a8a2698358511e41974f41d079122329566b844407a3da1e9584ad6f4b44b422448a1a4453d035c81122bba2a7a869828c39a664046f021063214454869a64b854820e239a61947f07929c202288de3d83c849c7f11e1b9260d32444181444d0890f22c8831bc21a1a687a5a09a8a839a364084ac8c82a0f2348ea24ccf03704d0930dc13a4e01b8f21ea40a4e19e0e29ca0e37820418c29b06a283187907510a3880923a8c654a664b8348318730f63c89129c0a91544706f49c4f2ac111504f519e21e515010148593d44447a887a326780fe8887151d3d11927a808f20348ea20d3d1113d4a901b869204144318f6449aa0c20e900424c7908910a968c60f2288b98808309023552d06315205310918c3886e3c9260c218cf50f419408110a1353318c14c1e46315c9706303189a408fe112458b219e0fe0f61fd111341ec458d24896e5980d31ac5134453886888a7208e256359a20de1ccb32040f234cd11664984549c843a567a84cc4709c8de20d070ae598a733c4640a91c51b22219e8ca8a0809a34ac8ca16a691d01f4510c235855004a9388e2887914c12e2183784f14c0431ac7511c710430270a22982188e0e21e4d919cd1055088a6e13c6b0388a91d41cc5911c10e218438a60a08ea998d91ad2b1390a0abe13711d634ac833d4ab04f49f89e9988709e89ba66688a747401ac494cc8321c11c4cc832ad2b39c0444534ccab07d28ce92dcaf
private lemma k_H1_21 : ClosedState 0 238 (0x40b0008000000044000000000000000000, 0x48074040444000400000000000000000) := k 9 16 0x1461014b42662995e4382ae29a02202a881ea2a5b8bb08e8379b69989596712b2ce118690c287841843cd31064d89b95e2dc1ec418a391e10e1bc9b15e6d855ca78c242c1fca993528432a54a22baa5a1421361442bc5b942b3847821d41184db454cf0b735c24a2a81275342152469091b0214d282c089bada34839c9b244b7020c2c82e2a8e72ec0ba96753453284b903d94e14e39c9b0630690b2458348f60ba042888a48ee39c9b0b38438d61ecd3146508d72dc2dc4fc106c1840a7e4549b051284e72ec444266889360ca4ac1545ba9a07319499a2250956a283482a94211129c1a42d628942a584f4690ba8d216f4cc4d4449b2dc29c08757d955d456c5d4a0a66c09520be134bb4e414727a5d8a90a929c5c9ce0a214c268b3854a8e1275953d0dc1742dc810b21313121b898a4ab294d0f460445285093240b394b14c3296e36ca10bb0a727cf503d85d00f6108dec8a66598a106507f0f6214a101e859134972dc2144993e0a7284c95340f65980fa2447b14e5096e07b14e50992af85c85386e14e1e83bae260c29c0de7a8775c4c18721660de5c89114450c0e4550f507f1165fcb934c09b17242a9a4b96e09990224cb336c0f62681f533029d334447726cc918c136648670a78f61dc1363b87f1451ec5509b25cb704d9722846f05b9ea0288267a82c8aa509261434fc41c4529a1262a642cd30ca1bd2d02c9362ed2b01bd4722296a321523251d59c2e4db33cc109ca5a13604f284834ac0f653818c67a224d85488087b02706a339361360ca3394e284ab324049c409923d89f18ca7304d9
private lemma k_H1_22 : ClosedState 0 238 (0xb0008400020044000000000000000000, 0x4048074040444000400000000000000000) := k 7 12 0x3d8730fa09b16436d2510f10f5d4f54cc142a2a0203f8f61d50f20e07d43c83a66102050a8a4d52743c8da0269825e318be0f20be318ea24c09e3c93e5d825a4ad11096a0e8c90f51c27288829c4743d31083a6203a952969312368891903888e87aea05312b13d252323c428a43d4726e238a759ccf1510631262c84581fc5119e2989e8ae18c7d0405191645f03ca220531e45926cb7
private lemma k_H1_23 : ClosedState 0 238 (0xb0008400000044000000000000000000, 0x4048074040464000400000000000000000) := k 9 16 0x10c2f8d23181a4431ec10c2224946b08e349b604714e214222348229882145113313136d114f406329d114949b05f05f01654517c3e9a649806e3a9a633c9708b003725d45144508f61d57507b0c91cd6729c24a3d45f0388de24c9b2a4c1005a319064389f03190e42806e318be1843c9261260ea0d21e4838c624c5f053004a648d224d1b18c6703189a0634ccc904cc490da8d836a3269819d470670da96818c810b2499064393615730606d2a46889a24c8704f4232a47508713d2b6938124124a912243a3604fd2d59d4726a8c8b38634630ea24d2709a94721d1b41cd31190c611125ab68348935447509127c793d4049a0e42d252464182b8f26b8438216198c608cb469e8a293d0cd111a427a11221d491a421c21c693c45129cbb01e5351ec19219c7b1268c827851a560198f60370b4a34ac0b0c90f142c515014646b0a5a6604f65d3d20209a89a438514443248088799e8c807a3d8931350b14c1143c83d99e21c7700474b4bb2240cc911a44283480868d8d22045105d8594448489990146c212939023182564653525aa493d33c7905145153124a8d9191a44648588c909594851332723c427a1a459d5311c5f416469145451454951132408c26613a2212f02705a8890b4cc6725c9b01484d82946c858d224a13d2a6318d20998d2164630cd1109c899a8a494031afa8da8a4e5491a4086212af89e92544410e5da5a3484f90a788a20859230cc7b05128ca129c2a227a33d0f2326988788899e509ea139494918116348448358675c45110e978144a34ad0f05247942d0935cb7
private lemma k_H1_24 : ClosedState 0 238 (0xb4008000000044000000000000000000, 0x4048074440444000400000000000000000) := k 9 17 0x2228788785950f4c51909da3221ea4887aa29699e05145117cbb07508c9d24b849815c8f14e1c829cb3a2a4443309306f126ba86e5080a88b1265d99e0328f6478198118b24d80d896933037a3a4b55111d5945112d073846a88ea59806c5445126cd7025a2b91e26c652ecb10154511bc2e228897039a5a328f61ce34c54418d3322a2a80f52d1ccb300a871244194732ec194a727c1c41c45d0939231744744b51b24eb3a2a04286b544bb02452311943d751628a8a211d4dc18d2b33cb73044ac2a299a3a1334751506149ea6a4181e49b0e23a841d1d22a498398428154530d6b38e91943c93e12608e1c47508aaee4d4512acbb0cf06993e5d9821494f415c37843c0ded8a3a454712ac6740732ac710febe8caa8962688222a399e2ec24a464cf091067a4ab38678d336d9d50449cb6a92018d4f4cc2662ca9f96d44411ebea3a959150b6a1e4751933c21c29e99915232678b734c19446d150328ba8e9a2a880baa8842883a823086445d099a9e328972c453ca133c11526c8702eaa210f20ea08c2284cf08799e5b9a696899824e3fa66598739760ce05926c478de0a882a478ea6782beba8a226e43ccf2dcc12e425a19d4c4d12c4027d5143c8d9622852d304d9
private lemma k_H1_25 : ClosedState 0 238 (0x400b0008001000044000000000000000000, 0x404c074440444000400000000000000000) := k 8 15 0x1d41b0648ee4d83b9ae0ee0974ecb307726d830be8be19e27cb914f4742dc2dc7b0932ec2c4b355c27c272505810850ada025258153455080a9e8e85b81457d17c27c5b97247419e2dc7b17605a59aae1b8261892dc18c970b12cc0e69393b246cf8292a394149c91af609f0dc21834c50599604302a7a9a2a82dc68a9e8ea663f8464550a7a2250416e22a9207b2dc4fa5a49cb914f4750f01cc3d92523a8889a09b2c45b8ee16e50922ba8688c09752f629a4e4910c916ea2a4a0850b11cd2546432458a4e09b49c9283252724a24a2f648a36a680b527236b68a082ed5709f43c274b54903b85d88aa48588b31bc73a3a1261dc24c13e6989b166cf849aae3f85052743cf159c0fa04d90210224dd518c26c2d52414d012cc0f627c4d2e4db
private lemma k_H1_26 : ClosedState 0 238 (0x400b0008000100044000000000000000000, 0x404c074441444000400000000000000000) := k 8 15 0x505256740a3404c919ea684f8b38922820a3505014952d0a6a82019e29a5a1084388959c6da822881382d25a78a920ea19c13328c891331464d90b324324bb44434c25c0de2283921c3d99e0a65d40d22864948736c3c4cf26c11e3481c8de51828c01010aea4397664824a49c6332469812d084148ca26c69072ba83246328cb708c8ca0d6194490c25890a09f1626885b8a334c3ac23a3080a1762399e57826a1369691911c4754f33c1761a527276648444c91ae4f835cd313314926abd826c4ccd15248c88e05ba6655c870f6a799e0524914cd11324133444c91ae4faea04726c3d84d89f3440a4aca57d3324e4d99210e10ebd804d4908f50c4733cdb1341a60d85882ed492f26785253324664a9e16e2c416506cd31010c953488a9e10ac2aea24a036b986986ba6a46d4f59c650cc96212328c5d99210f5d4cf464a1
private lemma k_H1_27 : ClosedState 0 238 (0x400b0008000000044000000000000000000, 0x404c074441544000400000000000000000) := k 9 20 0x1693d031810d49222358d217ca3027aa48d2218f623223a0a2a280a08c6ba8a350c99b5613d2da788afa02118d20068020ba788d2244408eea484949ea6626651a220c67393629205a1810aa288875246908b05110ea48a4aca429ae0d60271ac850a984e03d1ac4f1446794208e925089524b296e428998830afa4a06350c99a76266888d20b713c0c61a4f10405814cc418a23382193321c8526c23a9e9250370c626c36c13326c4303e3589219c08426c8c8ce1ed4900b53326c18cb74446929c093ace28d1915414648c4f2dca12ac0b2444691ce146444268e718c09eb46a48d2133144e72dc21c2669e813c5314619d491a40662022882f902a4828a224284fd2739c9b02ce339562a8b70b734ca12ec246144d716626635cbb09b055284cf050c7726c0ab176b68aa509925884dc9b0530be97519c5528426c20d3523a0911c44cd0b52401cc6f1022aac69a9334dc8c95e0ab08527d451454fc46ca688d95621e67a6a2369c8288751260f223a424510ea55804708caf144026578ea4f8428a13253d0998a25b424c0e29990f4f51d122ba97615b4448c8222ada1246565050d81155750a1a6a2868e9810474d36157111d5d41fc0cf50d35246abada9c8246ab8579d6b6811d1dc738920e4c96440bab6a32a885084ed352368483ac9f12335c154c95b43251d524624b8951044535232ab8b89d6b68144af0ee8e89a9274253d2c4d1
private lemma k_H1_28 : ClosedState 0 238 (0xb0008000001044000000000000000000, 0x4404c074440444000400000000000000000) := k 7 13 0x2321ae2cc2908c8a2057c691ec43021a6631a222620f14c45102494e0aa2a280a6620d111ce4d83589880de32956ab90a6b99227219e14833c9b1668c8ba826c598c6a2a0260843811e5988b0f446425d2d03e87a19cf121c092348ea1eccf06326612d24a1e99e5b97203d0a7ade18908408ac498105d0ea988c207a3024c48c852124b15941574c4614e52d08ca22a299e01e89333c4d8de0ee39c97304e9
private lemma k_H1_29 : ClosedState 0 238 (0xb0008000010044000000000000000000, 0x4404c074440445000400000000000000000) := k 7 14 0x1cc4e48b0084615d5472661193a45c87a0e65d99e2ac1332dc4f9920b793609aa9e9596e998b333c1cc118550f6124ab4441f478860855cc9194d709687218419417c32892184872e47490a02152d3a45c99e0428de09e439726983e81f447afa2881eaa2424d12bc1ae4b8d1065007c7b27cc913d034c4d0cdab0d3069b5a1a6c08429996e4384884d07504da724b56f1434cce908f075544d133c770bb1a20d1182b88a22ac93
private lemma k_H1_30 : ClosedState 0 238 (0xb0008000000044000000000000000000, 0x4404c074440455000400000000000000000) := k 9 21 0x24e0630ce8880920946521451067224124a98d309e80b4228f221443aea22d111392a2a48c60be0ba4399e0e6738d20be21c21d8f2049b04081549b0cf4646904080242a8a748879391391a41ec45822c630a68c6518d213511048851533212af8c673840833d392a2348a885d8849e2b290a1450bb6ccb28176be9b311c3cabe31892832eba88e1e55f0a2abe53d6f03183190aafaa69983194688850c6339c9b0cf1111274040634447733d453a45241362690e6b96e16e14d099af2a8aea4d8e91392a203196e5380b757c2d4cc9b44469027aafa6602887919c43a7a08e67aca0635154926c7490a5580e7134248811ecc913e07314e4f8930ea5d87480423788f4cc7b04046f12e39818c3d88e34c9127c40420e7389f144932cc25a808748a99929980be46c75b6212e34c450a68b264a022ea12e12d5357540474a663180ee6493629ccf2dcc10758a58550ea1369ea6e12b60d331312928d95e21e1569a89b119020c67144408aa04709e358e201e8e235821d9111c9f0759074ac8d99e57800a8a21b8be3188399e0e64f9265d9a20c90ea21c9f0319750348a2439920ea21c9f5443048784d51115e7884d45d09a8a20e42ea2e83921c3d89a1a453469c61030a623c58516d29acaade0fe3124642cd4703d0ea9baaeb2857aa29699e11159431e36c19e698b75340de2dcaf5c5311d2968445653041572c6268ba8d20c92a6baa5650d7906d89a19e2ccaf10a98aa299809f1a62ec611330608ba5b919614145955340bb58c8c8c29aa5a2864ac08f1acdb25e9989592f46c1a63585ed5f2a61716d498afa64533236ba895855cb1a9e999274d551404b9
private lemma k_H1_31 : ClosedState 0 238 (0xb0008000010404000400000000000000, 0x48074000000040400000000000000000) := k 8 15 0x176608b91960da1753043695a266041d7151c99aca2764e442c3f89daaea3ada0cb34d553045940fe21641c6151d6d2e52d27a9283f8968ba2da3e836848c3e8c226648c6d3442b4c103f89b554d94e43244f5a109aada4f5994843245b41335541dd392b49eabe3f83693d25a6980c95cd654949ea4eb8a2a0ca09a1721f86586619691a6a090901555352721554d49c8661963daca0b91962687b51c5b4172848f15e434c6ba421a20fe0fe26c3f0d10a6438b625d1160c1e29b857a661728093d5c408882a60826d0934474aaa17278abe8e82ec08a8fea38d95c4909822e52d061284f5
private lemma k_H1_32 : ClosedState 0 238 (0xb0008000010404000000000000000000, 0x48074000000040400400000000000000) := k 9 16 0x648cb39c0e650c569822e4122648b31962e93e2161392da1095d5472ae608f14b49e8f617232c57494006d9965125121624a48ba204524166968a4a4e2e89c965114db14f15a1f41a6648d907d5b42cd2d07f12e568ba4f83446d04e54f5d52d0d14f47b02e53749c5745425a608a93d40ee4d89317232c41c13632c6f054cc14b47b42c2160b45ca5a80848a7a9282e47f0c91dc3240b91fc4baca928424b8a4a48d5526a5685b412654d431a6aa9822e459a5a15534413e26c7f12264a7a8a892830465ae2525152227a83612726c5c8cb064a8e0a926aa393d41c4cc9ea220b9485014941fc2c81fcd71923682cc590b95cc4d42e460b024e54f4b414f26c658b364c24a9c901104ad0d109b3253d4541729685c9427a81fcbb09ca8e4248095a101080b1a06afa3e82682e9229e84949a851ca7a664fd7103d4e57d0b70bb14eb68da04da6649cd109b3253d07306c9362dc7709b0ee0da459ce56a2a0a752426c648d11ae88815d390539929e9960e61bcaf47407f0de1ed7d0f4509eaaf87e00e415c6d0e6329766c84590b13d07a13d1946589b0fc0e63295a5d8699721230ca5687d3440b60ca6c8d32ec5c9e20520cc0e29192727a3686c873116569928a81aea983246baa6dca222bc658444c90b932c4f432432a2a68b061921969a832d9b58c11126cd74cc0c922c10c7745499a4602db064f9a6d385c8d31960ca424d15c51d024c1fc5b2ec5c9e20bb16c2ec5c9e2698cb0f10f115a2a88e9222a4c949435c688cb3d487
private lemma k_H1_33 : ClosedState 0 238 (0xb0008000020406000000000000000000, 0x48074000010040400000000000000000) := k 5 12 0x3f85f18c06e1d429d111e40108de1fc370ae3c8ad9d293849c8301c44111293a025499a19a658bd
private lemma k_H1_34 : ClosedState 0 238 (0xb0008000400406000000000000000000, 0x48074000030040400000000000000000) := k 9 18 0x97a664f84cd712f25398228c00f04687a8e0c14b40a705d2d2129185d4a719a8d9b21823c406f32c539823c54911b11b475094545544f8a30c11468e88e90d29e97a663185249284f8bb2843798234425e4754907903c94e6c8a499a345650a3176ab8c6149304668aa938398e910d52c046eba120f21b23289e99a19833855888976a789699a22807a3387753c5d01b8171cc3380ec371d40ce6584594e3a479023053ce292f5dc151d43e8338f25581e43d0820ee1483c8990746506702b9763347920c630870438c604c3707312d15e28c49c03b1e4328c212439aee0b83ca121822cba6198304731161544d1d21c83282acd71d23c832c650cb1463c8ab5dc1e40732ec5798207529c6b99a3457705c304668d152c053524c11647142c1313d55311d4f427d470135730a41045511b21e28c3069291b15b49d71212a384b5550939a2b2a3a14726e3389682488f61cb390ea9a2a14719c18d0702aa4200cc65484614c4d7033076508d142c262b283ca7a041d551d43e9820de19c7935c19c0f22d85f164a106111d304d14ccd3
private lemma k_H1_35 : ClosedState 0 238 (0xb0008000200406000000000000000000, 0x48074000430040400000000000000000) := k 8 13 0x9e849d3d1744d4b38b39555b44d493a7a3680823393222408408c26c87264348ca2ac04119c99112075104046339321a4650a78ce55a5a5689392314f25a49d0f0a7a5a10656a361368a9ea11b152b2846d356e426c999e24040368f220c6726c1060fc9b35c56ae202310d2369f8ce1071fc434673d420e918076eda5a869ae0d2194ad26418c3286986517c1048303c4a916c329ae03e16c3280d4174830ca338198da1c53f26c19c0c61c4990b23295a439aa0cb01735c11d0746726c7906b8339363c80ce4d8f21fc5b5c40a60f8aa8920d70760d75cc5f34c54ae22162da368f515aca8ea0571960b6114309ea0c61360688209b1fc351e44340763f9ea5088387a4c98205b0f505b47475304e9
private lemma k_H1_36 : ClosedState 0 238 (0xb0008000000406000000000000000000, 0x48074000630040400000000000000000) := k 9 16 0x5526422a4c8ca28cd900674b436a2a3c8879526c8d12ac00eb96a08e20991c53503393518c549b2031ace3388742c0c61cd3d29c03b02aa291210b34c389a20b65395e0631d425a5044115429e1943686c946318808aa3481b4558af3447106f224ad334010c610a41c8e21363e87f16c4b42864850155421a4744109b16d4909b1754cd39149115202b284844108787e3385954c22aa490151c0ce29c9b445b9026ca719634d530571491254775c3644f8a748c791150550a614335c4d8cb10403575d6d444548f20998d90ec5393e00f8a70fc790fa4d86b86d4a094735d1534c5b008c4510d0fc1f080a8615a4040dca5a4e0251b21a936b28a1ace4f8cb054cf5454d31bd710f11554b48a8aaa121a624e2a41f0d323d210a110907d392220d903b0de1e46308e9094bc7127c65828e0412b54b594ad93e2bd2711d0cb87e6b8a10410be26e49c371ae8a9a62a57104841055505443c8090b4b4cd056a02928f5654751390d93d442d2510b12145435cd51f4124808919aa06d93f2ca07eb3936a385c5552a61552665391560c1cd015cd2510f0879075b4493d52d08a8de196127454d134c578a73340ea12727c4d8827895a9d842c6c8de28419c1331b2a99670fc0c61ec3f0338c6218f26b93609091d35c3d41752d19d3322a6982d83a81dd4909b216a984daaa3c8c6538af264c1
private lemma k_H1_37 : ClosedState 0 238 (0xb0008000020c04000000000000000000, 0x48074000010042400000000000000000) := k 5 11 0x5d81fc399160b71948902222c8b63d87307b0490e22d8cb51c504291e423a449d2668bd
private lemma k_H1_38 : ClosedState 0 238 (0xb0008000080c04000002000000000000, 0x48074000030042400000000000000000) := k 6 11 0x1a3c8292338f25d826c3da6640423a4355301e42d26c3da662a61670b49b4545b03916721a8a89290d4046530427a45479048a7a0d2809160ce079112a4a363d99a03d8ee4ccc11220bb1369993d194d5
private lemma k_H1_39 : ClosedState 0 238 (0xb0008000400c04000002000000000000, 0x480740000b0042400000000000000000) := k 6 10 0xc26c82ee338f26097624645866841c569826589281cc790793046ba5a060aee0b802e56a423c864912339760796343350922d0b0668668ce3c89706c8820463565dc43212608365753c48b051c7333451cc132d43
private lemma k_H1_40 : ClosedState 0 238 (0xb0008000000c04000002000000000000, 0x480740004b0042400000000000000000) := k 9 17 0x3388f4f41e458c1d20e9a90b334010c83882338da2163999a15f2aa2482eea190b4f46711e488246af9631a46c9166481fc1015049e8f21fd153641a4a08488454338f26c82026c8f22456350c0e66caaa0d241c4d4839b20f2969b604502455548c8da860829a9b24599a2364542363c8914d424407519d410338820921649150c858f2057c490b23c87519cab33422cc932cad0368ca0d95245155f2ced18a3843086a560d19ae219eaaf8fe0654b44944957305cc734ed2b16d0b1230fa1aa6c911065060d552a6968b613f5d4d950c19448c5b5532be2da1612d1352722c484ba86aa0236421e06716d2d10f3d54708784fd21594473656d11b1aa0ca7aaf60da0fa1e45b42c08c16c270be21a648086b8a421b4ad02186a05a118ce25a5140d423a2c8c954cb295f5244ec3648aada5ed55026a165b4405710a391559c4052157d255cc7301f408e3c87d43d2d16c041515011dc46c1e43b95a454d950c000a5e968d950c0b8a8e3c87b5d490aca28204ac430b23c95aba8e957c15a2fa1f48ea423a55f216a9a664d89d813e569851954700435b4654b4ad36448c1cc790928ad30a398b98b632854c918ce2c64fa0e8599660803a8822052d1341cccb00fe1f82351c8a9ea15328e969963c83c8910252220735b52d26c42c7f16cc110f10f1941351e49b55410f26a4d8f2a984ad532660791569593146c05aaf94741cf5049d2d59c5c42ea808822453d12d0feaaa2a6c843cd90349b29f810949c85aeab19672bea483f83989b5cd531330978399361fd1b2466caaa0c219413e308492244cc424730069323690e2445b3541b40794755f06d06aa7a4345b04d1a50b04d2163fa220ce6589e88786d354d9324bb
private lemma k_H1_41 : ClosedState 0 238 (0xb0008000000c04000000000000000000, 0x48074000030042400002000000000000) := k 9 16 0xc11c40f23381143a87e3f83f90e5d807911c670608d71d47f03f8ca1923a90e5d87601e433b129388e0d91aa5d849c3f3047f05699a304b722c0fe8a90b16e3d817c2ec5b1c402e8b65d8ad1fc0f62d8ab2dd8d01ec5b1565b82d8910e40c94f5071c459016cd51b25da6a03f10e5d8b7003cb12228b6af87e6093699885807927d3d2ec5b0f608e16e2d93617a3244c81d13122415cad04589a5ac390c11aa5b80ea17cbb16c2dc7b1c412f5ec3b03f0491744382e8858b76342d0ad4d48b0f63fa46118458b585d4bd19a8ea7a09b98215e2b53b17a1986b90e8a88481ecc11fcd908487f01f8f2194b722c16e2f80e2668f225c672ac156648c126d43031a0452b5751d2af9821325b9361320670fc1fc4db3eaf8b71ec1ec3887912e55a662183c846cd92ec0b64485d8ad68c15648a126480d9194991ecc10968cb2ec2f46506495a1825d8cb15c1163a84503495a2f4cd01399a659561563da160648925d8bd18212b0608d54ac0b09141c3b85a1220922444d10284819624956bb93542c3904915a0c9182238256b9a7621c490330e509024a7e1762baee0bd304122568c132c122668cb2ad430284bb3241ec3acbd3052704f4ad15e66a6a3880cc49c9f03a8c957c05a95a163d98202726a7384bc998b60ad424d915f324872ec7f0568ab32417417c32809a328974b53b1ecc126c73
private lemma k_H1_42 : ClosedState 0 238 (0xb0008400200404000000000000000000, 0x48074000010842400000000000000000) := k 9 15 0x8319c20c5d0ae0d924a24aa9a2241d3d03f9b25688d87a96e21a6b89e8d91eaa083484249b3652f01454f50717c25a998a7a0e3395203f1e42d80d9363d4b74444b40fe26c56a5a2681345f1a408310b52d071112dd2d0f52b53306704d5244b4f515a6c85c49112f09b4b44b5254453d09c93d4446ca02c1888846c7f1366c8175391b29e80859361fc7919cd92b55f18c21a318268670da4182045b1924d8b918309b07320c2246513417436834d472665c8419ae2da5a08d927244651470831928d92726cd901943f2442a52d093a1e46cd93d487049d6766c22d2306b88ea9846c7911b21a4183c48322c6702384d0b696811c41a5a0670c2a08f27a8fe05ca0e1d8d707f04096301b55d271ae328434d720c5f035c190461d804a208451e49b13d06ca364356710d35c83116338c626a0f220c5f08319c03395a6c8f216c7f15c127194ad05681b4612e44d08d9366ca5a0a99474b46d061364f521c99
private lemma k_H1_43 : ClosedState 0 238 (0xb0008200200404000000000000000000, 0x48074400010842400000000000000000) := k 8 13 0x32c750e61f8ce17c0990fca112d04343f4cc8da967a8fe03b19603688e505673d47527c1151fc7a87e4d817c7903f1123a81046704c8908f2338af0fc0ce04d4f07935c7a96e41824e3387e398236474472cc3048e9ea0631e451c7519c19c7327c26448896830912244cb1ea4397a08b0fc04920c458ce11b19c8732c4d99211519c04a2246720c266838978306a3a3a4544d1073d52d1fc48420e4bc6d22c4d80ea3694204d474304f551c46d151fc4545f0fc22a266bc84551d21a2689086132d2d06103f484f521cb9
private lemma k_H1_44 : ClosedState 0 238 (0xb0008000200404000000000000000000, 0x48074600010842400000000000000000) := k 9 17 0x8e90b4447382a810706c690f10f1154548ba0891545489a8e824879435110454754340ba19c4387e8e9ce4d88a88685f13e4888a8da5084e43c9332028e9d20f22048582381cc5f0ce3185b8a954c15a1cc338b711d2322c06314c2821da465c8134652b42b44341d4a119212d16c3d4869423243b05716e2a45f01e4f50fc24a568a939c476342d07383f0ec03f4ac752a62982667a8f232420e998761ea2f8c6a58fe07314518d2716e0999423a50b16e2983a87f0790454b942c7518c4727c02f8436243f0808f2318b61070fc4080b43f1e441c869928882d82be318614cc19d151e4459ea4d98201f8c603d4254cc6319c7901d81fa661982d8c63f83d46522c0871163284349295210e9a8b611634a5a00f8c6438a30872ac15c1fc3f0b641a2212d494a12e454c15c339061224383384890610f20c8b2dcbd35c1011953521621231aa482a6b6aaaba81941251104419c0b633892194414f409cadaaa93d4b42d043a220f21a4411e23693629213524e2aa7a5085050110153c404171212afaea5b4790baa02a0a7a07921216846c6726c266438208ce85aaa11b20e3383185921c4ac51d3114b0998ca90819c43242454f15550b09eace083ac6a092f52c30620a8e93822aa7a029aa5a56827e5052b57c52cab8338a0a4227a98abe9384b52715291853c95a4249c14951c95ada49d2d43c4842853513304587f19450a8e48c9aa5a25a1e45595a8d8146a48b5a7a9389b454f5048487ada0998ce2bc415552d04c4414b527043848c6720d2d35cbd3640f518cd9041881154b9016c15a1052328e339063185c891a420672f46c8b60360669684b4550bd19c6320c87029e91a0e2c6a38c60b64393e858092198630d20f51163480d88904d1046320c672a4cb
private lemma k_H1_45 : ClosedState 0 238 (0xb0009000000404000000000000000000, 0x48074000210842400000000000000000) := k 9 16 0x8588e0308ce9a8aa0b2082286809551330919a285896a4e8a810e3687949d3d042dc15041a4d104d245352ac10b40469112244a3019c1b090aaa4ad0b11c12155496a162aa4ac4f5152369a8aa5795a1a211c1a29a8aa09188eaa84e5351545499a20e7a82441c8430c62a896a160aa08360c4304e4871aeaaa16668f52ac23645441122116242137286458a34548d8822453512d0d10654545952d4d4551210d12462da90a2a13b1544c4414b50b2b4cb1551215b427249d6504db0615326c57932a486586d835c4d5b49b5552d0808820c62364daaa08d936aaa8201e46506c07f22c15e238e6248ea0a39b64d83993e32c635b454c26c6588397921224a86aaa5a5689384d84849b35c65a1e09ca5a2863193e2bd1b01cccb1369689692759c90a2a7a850825a49d0b36c9b354c103c5552b45484841963189b4f4ab11b09b23648c2bea096d4855505e4baa822083c97124e80a7a141105392b51503182aaa0882405151aa56849c6310145442c165450879529e9ae5599a6484549e9561064f8266bca16069242b284bc8790749c296988a5a4285ada13104319152c99a4285aaa9684f8968aa24613e28d2718d3d2b41235dc48d794548380d2218c620c4841e450c654b46695627d0b35cbd
private lemma k_H1_46 : ClosedState 0 238 (0x1b0008000000404000000000000000000, 0x48075000210842400000000000000000) := k 8 16 0x1a2116244d5166165011c835f52711b242474e910b344af02c80ae3b86957c3f13318c83069194b702d831a4e378b72cccd0a31566486488b1525c85b83052d03c96e2a41e43e9a310c28d4b1dd7102a45b94615a4b8ee4441e4354077244d14d40ae3b886418548db26c59abe1f826ca9028cc91dcad09707728ccd1150454d726c4f9821272cc6099a96a76025c411b4b915a0b60b62847b2dc870c10d11825b9323f81e4a31561365485584b46902b8ee5195a02384d42cad2bccd0648d11b4b908b10b0db1cc42c7b27c579820b6242938a92cc75027a4587a8a822cd733422cd503191628c6a8d12e40a18423b825e3183e6b9360e60c64d93e11d2ea4d96e6082d8731425781a410c2c8b607310cab0891bccd2cc61
private lemma k_H1_47 : ClosedState 0 238 (0x20b0008000000404000000000000000000, 0x148075000210842400000000000000000) := k 9 16 0x25a2aea08d12bccd06b9522bc106668ad2645596e06b8615153108b51c32cad2f407728c4595a0be5599216e0ae0d24187b0de458b29525c84d4d106312325a408134ab12e0431dc21cab12e22d411a2568a0820c4706f04715d412b42464ad55344af33426c4340134f49119ab995607728c4595a6481041296d4f40c63caaa04944135c6692e19256835c6692e19256b229081dc130698d127c65a8e1ae3349715abc812222cab13e6b851996345312f41a223c4926226c196a3864a4e0d359428236ada839462ca065aca96a4a54972017a319a61ed2535c4540ca508d134c32a9693936c9f020e36915212928a19454b49f32c22cad850a4a579823a8608608b935c21cb7018cd70ad27c0b49b30407b35c9704d9824f972069972334872dd2d09b08310e5b89f03049f1365c85c96e9686987d0970b393922ab293e608a94ec5b02686d22a06d22a3da764f83249f2e420c4396e5084b89d9922a416d28a228568ae66813483344b71dc7f
private lemma k_H1_48 : ClosedState 0 238 (0xb0008000000404000000000000000000, 0x2148075000210842400000000000000000) := k 9 17 0x1e4489ae0791c4d30830bc860c670c6aa82aa1a4196e28c24e378348bd2dcb3028c458865b9ae03795e2ccd332ccd0ab0432661061b891010c3d4f48b2dc2ce1e97a6883c82447927c286488a32ac0f128c7102194627d272b4c90db0810551a4a32e4010c771948128c0531c4a303c4790e25189b1dcc907b07b27c5180b63d46726c184a334c1ec36c9b12e6886985093e28cc92e40c66984ec5d43f04d1ecd306736c9b0d30c7816ace96a764f9821421ea698298650570c6418106878ee4b4d733463416c048826af87e264831a61ed3513724e849a20285372663389f34c5c47b304b703d015a40a5a2682924087a222488b6669663f8578ad01a473956077204a30a18c66595a0d30d351c4ed2711c25a9a89da4e2b9660e2282344599a65799a0a11ea6986d83d52d34c9f04ecb393e318b388f116699960e65798214604c8d81dc1c4e728c5581048b32cad1826480fc6f0be14335c51cd311132c631360a092126c519a614134c5049f344648fe0908da5691b22c0c64589f304b90c111d12d15348c9f8864cc6305c4d14f457cab9650adae6bca8a938474518860c110c304594cc14692859cba8de165550a35145d492a7ab889985549ea6656c43484d32f475
private lemma k_H1_49 : ClosedState 0 238 (0xb0008000004006000000010000000000, 0x48074000000440400000000000000000) := k 9 23 0x9f1bc22a3b8428d11bccd0788e72144484288b08c18242881064af0bb22a11d22a688990920da9099a2c48705199a3480da65aa61a44bc19e9f90f56c5351b24629e060ace9794d56c56cb2a9620e9db6615619eab8a350c13c658b35ed190328f115c214058de17a3ba16051a7e39ccd17a9382424c99a2d5351540670ee22a4296a2c4d119e0218da13e338ee204c126c3a427a0d2155410e24c819d2110639c89085204cd04d52742c2f5190219353351534419c216458ee6b96e1a204183b87e688da0a61bc7166422a3683446f0ee017046668b11b5810042f42f5150428e21a2368653344907706d53426c6782a838ab246485116378b53043908a8e70c10d21942a96a33865836c5b9a2264cd0658aa1ea4d982368a30550d108a91d3444c96a04914caf19c2c4454d10248ce0de4c8e933413513480932344b505d93206dafe1d9a2578da4380431dcb515419a5782a8870d25a8ce19a2eca32240de0c83a46d0d10ca1323899a4382c4cb0993346d8aa45800a96a2986e16a2bc8719c519021153440c66899a1a208a8da689763386880ecb7334af20d7906705502318c6f007d4b19c484518de3882dc4d9a208ab32ac81c46f484c10988de0de194552c48505a8461542c4710b33322f4588de19a349120449ea5a8246368850d28a8458b5474d121c085224cd05b88a9762bc6d10a6890608515e66810e338c65a90220829c3781547719403b5e46d16543410b10f50d914b41190ed0b5d53d5042d44748c99e13921c3482a86f4f499484cd0af0654b429ecb9413345d9d20ba1dc0c60f90a6095201b4c1176aca160690ec218378162b204820c33037852218420520841d8418660c81d1540d133cb51822cc630bb039304a923c1b407c1b827881064af10e0d11b451a1607710c116668128668d70dc209823385e94638833caf071046d3f1bccf13339ccd0873a4a90d126c75
private lemma k_H1_50 : ClosedState 0 238 (0xb0008000004006000004000000000000, 0x48074000000440400000010000000000) := k 9 14 0x5ba2a14e6c82cc968671fc428a320450c8681981189e07c4509da821c9520b208515c28c7f0319963781c53f19c4305e8ce0ce1bc430228de1d8326b8264264559966c8214432f40fe5d85e99617a679d605b8ee0899a2a80174d4570d61980d8a602c9163386f0114cb1bc0e2248551dc3b0668ce1026584596e2981961d8672044c89e0c82ec6705d881164388fe1024299e00f86c8921c8e202a8760ae19c3f03b26a319761b20bb3654b2d49905b83e1a2076658fe01b1542b83646887627976588da438354770ea2140ee6c80f90a02196e19a388ee5489210a0cd404a913c0121d8110428e219a809b2085404e9154691091572a66c8969d21b222c5d9320862c82081f86f2640870ccbb2c4334108d22a8162198630d22481f8691541e21e8ba03d0421f8690850b117a198691244b4116218cf0f44503d17593008a1d90e0f81143319c1f88219a2c40d1c40450643b0bb33c32c710369960248661d80ec3f0166590e588fe3980750e69f8ce21c27e4c81b44f0c64387f364354589ae01713c13c8733cbb0852dc03f21c992d49b
private lemma k_H1_51 : ClosedState 0 238 (0xb0008000004006000080000000000000, 0x48074000000440400004010000000000) := k 8 18 0xe912d0a908408713c3b0e66c95e19e0cf2a4748d20cf2a48904399e0371a4ab48408733c534ab6d40aa3a4548d203489e14ccf16644a020084d4551124b42a433c5593d27286a021322a40b9a4215ea68aa1d4990550da548696642cc36875355411040390dc438861272166c8a607707c550ae3899a0f515403b1fc8586e15406e35c5d16201a8410763f8ea2c4591cc9f02b9b606e7395e04f8b1104730ee4d819a26c3901f1c4a903987623c5916504dba20884daaa2099e6080aa08a0c90e27642c410592647f027d551fc4281540c9322c409ea98438d70ec2b8fe1621a4850db15651a6a10d264679526c827cd70b121619e2c4591ccc108c93230450c1cc991568581542da4ed214d45493210d1c4db364cd32c42c1ccab0712bc3643f89391966432cf14540ea1c4c1063063136bd8678fe36a3a354d10870d5109454678c60c61b22aa4e28e2fe0b21c4c11a28a8cf464bd
private lemma k_H1_52 : ClosedState 0 238 (0xb0008000004006020000000000000000, 0x48074000000440400084010000000000) := k 7 14 0x5da5a80832d7915e13e3688503196a0670b5124630723688510410b3525d8cd4b5013642d445422a22abba9a4c4b52823688534416a4246d10a037086668d52dc1b22e8691543542d4410e4890430cb18c0aa6782a82e808cd91553f0d918cbb19c17419a318aa3f932010a66404b71660318aa1d4992ec1b42dd31043976789aa1e2364364cd32ca9009826a438692d46319c81
private lemma k_H1_53 : ClosedState 0 238 (0xb0008000006006000000000000000000, 0x48074000000440420084010000000000) := k 9 19 0xd90853a46880c696b0617132c6786790a28c66ae60ceb7a7618f01194e24ab38e75ed1b0d149c43cbaa66a188c866a6a43421a1025393719c1640dc8511b2048f01c86723c4f5dc0e62363383689ec98a359c1074b4675bd3f027eb3884adeca9854bc839254f44fc5fc19e5a88b5ed432660d919e2ecb51a22c441019c2ec870a5410bb3c47505905521c0ceb290247a7204490e36805e8864290e388a60da204388c608b10a228124228bd3641d41d4438a60291d463344710148ea4c8428b5204670b500c89215406624805c53ae62de00c05a863189b10c2043707e3382a90e13c7304c8da19a0bd6b40d214518d6aa805c6710e0278318ea1cd411a4388da0a623c3646d0e65d81a4870348c6408732d427e9190f23617a1a43981b43990e2782053f19d9304f021a29a7e6c8ce208334bfae6067154318858338aa18d770595d55905d8d22c56523c850710bd09e1cc8700f8593646722d4f0730458c63a836855019c3502906e13c4118c2a8e60c60a08c63699a28c7510a348678086a195518c5b99a01f8c6339a23a48103988210e2dc432124486c82165d8cb3645e8822045953410a2981b44f0d68c80d65884121c0d61a48723c1641322c882338aa01b44f14c670851acb701647308b14c870364bd01989214ccd1769f81e2198a6458ce38ab60204cd0813444f0810dcb701c8b11b43a8230458e21d4530e610a3590e0821020c64286d0e42145523d57
private lemma k_H1_54 : ClosedState 0 238 (0xb0008000004006000000000000000000, 0x48074000002440420084010000000000) := k 9 18 0x46c1044390205511243815c410f519a438af204428ce04c8761b267844996438218393346d0870aa3b84d4990ba04c84209405d19c2316442bae0c11657d18c19e27d1b1fc73034955364334f50cb02b8860d4730da0553ae3d4d91d2348668208c64480ecb705499a364cf09932c36432d2d2edb506909933465afa10810e2bd8133c0820820e8454e40757905b882115213348106c83918c06726c4f8e607e579b60e61028c99e39cc102dc3a62088646515204609a20415544cc2664bd55272c1a3a102929e21486d81d8659b60690ce6696e4380690ed152dc1cc3397619a1dccb26405559d4305346c1a4338554fc0d219cb7152cd854afa6789281a515594205350810e611568c33c91a320cd154b710c0bb1a2108d2033892669029a82ec870e64daf203ba02008f12a46307c0cb204428ce11204118c2dc67204370318392140371b463031a42209121ea0e4811a427c0338461022188550c9a99e2641649f18c730b72bc0ba0e61dcdb3041a4d126c150cd0730aa1029d9b608c9b69d83610a1cc1047f33c0771a43399a0d2204e70548d11a4cf21c33
private lemma k_H1_55 : ClosedState 0 238 (0xb0008000004a04000000000000000000, 0x48074000000442400000000000000000) := k 7 15 0xcd11501388cae23899a7383c46311535ccb3240770fc0a1866286328ee21809c490864347918c0491c410c511dc00dc4318c41494868f216a449960999360e477009c4127e8a8b189f8ee22a3c88600cc750f2248591050918c0890f2218c66da7603e27e1091dc1f1242d418c490ae3c9ce648d206900447926c03506c18c431e45a8d28a84e54732c27e8a86939cc91aa4080324491e485b3a1383518c0430d94847918c388d22bcbd
private lemma k_H1_56 : ClosedState 0 238 (0xb000a000004804000002000000000000, 0x48074000000642400000000000000000) := k 6 11 0x19c4b8f222a24e454839b2218648cb22c25a8a84381731a09e8d28a849c808e2869b20038ce3c88b10e4899a03690721a939b26487896ab1833c5581d4790dc4ac9384ba2a474433341ac079454d910c1a46732533
private lemma k_H1_57 : ClosedState 0 238 (0xb0008000004824000002000000000000, 0x48076000000642400000000000000000) := k 7 16 0x6d04308da9a238f24c9b2354bb02195222cc90431765a8c10790ea16a3b860a760813041151b23c9925a807a89202519c4336479264bb5cc730408751343b86081b40d04a17311c1f88a92d1042655f1240d2648c110c2c8f21311a43690e244d90409822d4f50494b5152648409829da66029a8a9b23c8389166484047910e5a81dc9f30543
private lemma k_H1_58 : ClosedState 0 238 (0xb0008000004804200002000000000000, 0x48076000000662400000000000000000) := k 7 12 0xc90389ce010427016af8fe6490e2025b84850b2f407f39c6a90e06d1b2668c92ac4548096e182364bd58c192115334ab36421ccb02482488e1183c84e07368c43021860a1239887364bd50c1562dc4102c8651ac368364330138430cc471c487064a4208750cd91cc0b208702c0785a06b26a168422383324523
private lemma k_H1_59 : ClosedState 0 238 (0xb0008000006804000002000000000000, 0x48076000000662600000000000000000) := k 9 21 0xfccd19295893810ccd4ac670648939b2b98e625699806e668bb1e44885bc1b43f0bd0cd6303f48c67033d7332c5e8e623d3f049c433643689100746900e094082348d710c0cc1b8a2164790c92042ec7519c1d45e8b525c4f84d52b24e26a4253b16f4f44945053503a99a325190d949d631cc4d419213b5cccd46486a2a0916353d12d42d2309eaee17627a66a6a0ce5b834a1699ab20c91041b4388658f2668658d92440431e4d91d21962f50b081464735541b4086144690690b735d410668d71442c9223c8504411d44089588c88ca7649c95ace2561981a4cd1d21b23a42d45d8cd1a4b6a6a13f2562eac88d28cae63980cebdaee0f28582ec694d41e43396e99a9a27e1e48d86583c88f364998861962f40eaba827ecc8921447902346c2d1272ea35265d3f10d7700b40e922668e94d424419ab693d124244590868486684b8691cc0972f45949a892165a137a0b50dc2126c8b519c4b8138424d916a244670bd25c4f89203319c4f8a21644105a886d68f20c921a46c32d6701a4c92d45e88e09c7313e4480e6138878ce668ea0672d48158c1e412e3c8b51cc1043899a16e48aaa07919ad2825c7500e82d19c11c731240ea6683c9921125a86e0398425a519c411e44088634806710c790ea06c886164790ea398cd1056d16ea6809210cd91e42d44888e10733408633e648f2244d90dc1c433c0d29a8220941a44541043899a2f4659b20e61a4b510c04a648b20860dc511e44087519c027334790248591e43a86e3588f57d43
private lemma k_H1_60 : ClosedState 0 238 (0xb0008000004804000002000000000000, 0x48076000002662600000000000000000) := k 8 16 0x4844119c0a233a163c81488d8da019d351cc4d4691e4329320861a43297a6c80a243c4d0873641d4bd194d504b48c90b1cc7930421c43c59d3f19c6bc7f05d55929a3489106c8cf534262bbab212d10e2c93551c370fe8d80b53245e8ce1ac6919a2183f85dd1519e8d89a92d43c22a4b50b0a192d49424a2ca724d51b13525a87a8e21642442c969354542f28aa3226a87a7606e0338371e436a5a8a9191091155d49ea4a9f89688a88222a348914dd630c90750548d2648bd19c33c2d44d4371b4286648991fc8706704886e1fd631dd5302f50721ac6806d4fc9dab28c9434541a44c83c93e6c817a3c8c916ab1a169186c81122096a0248ca3f8ea20422a41c24aa3a363f90e648020a86218f26c9320792ecbd1cccb
private lemma k_H1_61 : ClosedState 0 238 (0xb0008000004804000000000000000000, 0x48074000000642400002000000000000) := k 9 18 0x25a42436466a7a454eb0871592be75996066a7a364eb0d517a5d8760ea0653641fcc90248590a238996438668658b721c5892204d0ba5e95e4585e81d843a7e18216e668d53ac6d8d60fe18211c3f87e1822ec5b8d64d82140dc791ac2ec1c411c070ea3489119cab4cc0c16cd7b03c9d62ec6b03c8c91ac239360438338875ecbb0ec0d958d3f0248d22bceb04c8691e4bb0bb076558d60ea00221c8da2386b16408e0fcc9174162c685da422890e17a579169184615f4fc7581b26490e2bc8b0438ae01f8f2348871ac0cb1e46915e339760908e29f81763349590a22c8711c3649f8ce55809d99e3c8d221ceb093a1a0e241c1c50d58cdb05a8ee0a2182268694b41e4438993642d48526c0fe2e85700da1ac590ae6c8bd3248722c2142882dc490a23481c8c916e36812e2884d8d23c83c8288d24288119c65cb38439b235956a181c486834a3a668eb0c923a0c11621f8874ac1fc32477011d1533c5aa7ecd81d2678c91dc3f85b8cea98678648cf1dd3b03c9922d4db26c16e368388388c917a9581c4cd36c6b03c8d202485a1445b8f24d8ce55a662183a891a7e4ac27eb989da46c3865a8e1160489169d9231945a90e115202668cb8cd9a7454cb2ac28e658b39d613f0ec3480cd3f32c2ce9f956b999e0d521c097af6848ca182678a38ae658aa832d3f19c4bc32c64a7e8495605e8ae3a88722d0b0c90bb1162b85cc22976324ab49c04a122678ca1e417a4f85e81a41dc4888a1757522a6789f1944b9d6009c331940f2198ce2480f42286628617a9584ba7e218b20851640bd16433aaa9582f43304608110c128b2122328408ce9f88e558364ab0f25d83240888e0ab11c590ba458e201744908a1382042702bc69124268ee218a1846d4754c192a98260648b2194271569f88e67803e268664f93602484d50c9b0424588ca0a98ca5886e04204e84811b54cf1192588ca1343b32c54c268992ec871fc73
private lemma k_H1_62 : ClosedState 0 238 (0xb4008000014004000000000000000000, 0x48074000000c42400000000000000000) := k 7 15 0x3046c99e2dd5904352c458db0732cc4d426a90a0e46c182be8a20658c15651546436465805704720e0c83d164208e635d6d30433cb94b46f0b90cf4d42324288b11955cada7606b0e22a91953c4546ca865582322a98236ce7
private lemma k_H1_63 : ClosedState 0 238 (0xb0008000414004000000000000000000, 0x4c074000000c42400000000000000000) := k 7 11 0xc11bc3babe8a810e214ab1163587742c12265822aac922608d1045a2a4c40e622d6d15510a98a5a1e221448a7a8584248a95627c608d149c470214ab0872ecd91a208b10a0de1dc9132c608d14644841ac0bb21c6512e398774b48aa162a815623a8a8aa43804e658d119e438a19ae42815432c278532143443445522c8704290e1dc651cc71
private lemma k_H1_64 : ClosedState 0 238 (0xb0008000014004000000000000000000, 0x4c074000400c42400000000000000000) := k 9 16 0x11619473464089155194f42324848742ccb16e0850852ecd7014c9f176859961551354048533cb9050c6511e13612b10d0b25ccf00fe1e80821383f21c551cc10b1361982321c6d19404e10b21e268da08e4590e559766c84087706f3642da6c87705915508591b744111046f017632c7f0bb09a47ada404411947316d35cc1087825c5da364646d33c609d219e18214310c33c4f8e69d9360c92dc8b0379160c922c7f05553b48c236aab7214307f4ec9f9e23052d4640688e6439762ad0b0c08aa091916378ab2e53532c4240918fe64b2213f644169e2ac82455f5c430421c4daa617612d26a9c95950c4309712d26a46d530969354249cac61b14e43255950c735b40ae9184b82502083565c53064852b6857d910715c5091d401126d59242b2aaa123266aa9a26c848c2ca2992e1fd5526a0872ecd91230b71fcc9182738aa820215432972365754d425a808aa880a5a5c863519202acaca42a2a16e1220e62445508b13e16627c651fccb01955f232aa865a7207f1d41662387f1bc4b8e635c0734ec7726cc1010c738ee4d811e3b9823980ab0b4b28aa4389b22c05349c8c95622c08e1c4ab11623c730ab35c8532422c298276118fe156aba4608a0a62a801b0e46f154248d60ae368d684c52d35ab2935194850bb21273972928298db04d88b3045ba5a00e64b9d26785b8b935c0e6679829689a0b74849891903f9921923c5751335f4262bab3aac808e558b73253d0679729a80a4c909e959324f10aaabe609155940924cc3f8b918267a5a4285d8b306890e10e1fc8b16627d4703991627c3328782a8458de3247f3c4554d14f4028b064589f50d1532d1d
private lemma k_H1_65 : ClosedState 0 238 (0xb0008001204004000000000000000000, 0x48074000010c42400000000000000000) := k 5 8 0x572e4631fc4788a90d1e40969965c8fe08f1cc791d42bc14b2bc7506718c8b05723cbd
private lemma k_H1_66 : ClosedState 0 238 (0xb0008020204004000000000000000000, 0x48074001010c42400000000000000000) := k 7 11 0x4b4b51065c83985c9063a86c8b18969b23446309f9a23d42e49f90b18cb508ca7e42c8321ccf087026a627a84380c62a8fe3c818c3990e5a81547f10e419b208b08c21c46c7f18c0ea3f88b20cb9053c9ea6a2468ca2a689320870ce418a30830428ca18f07c3990643867464bd
private lemma k_H1_67 : ClosedState 0 238 (0xb0008400204004000000000000000000, 0x48074021010c42400000000000000000) := k 7 11 0x208bd1341b41a41e807e439523689a05489b46c870348823a9b21b24b4f503d1225e90621203a88126c3989a1a52d03182b8631cc3493214110475364244f51e40b72a416ebc8da1e44d07909b19c478878aa93546c0ec1cc368c69390e1360194c44ad095d40791056d043d0b5d5314b4868ea6c80b2238711cc348d72f465
private lemma k_H1_68 : ClosedState 0 238 (0xb0008800204004000000000000000000, 0x48074421010c42400000000000000000) := k 7 11 0x3185742d2d10b4342623884581cc1904e4388f4b46501320b8e622c6711e0751c41541b47121c47a6a559b204283c88553ca69563588b007611c264730648711e328aa818d3353422a86a9e55a165e821c6509188e081215352acb9
private lemma k_H1_69 : ClosedState 0 238 (0xb0008000204004000000000000000000, 0x48074c21010c42400000000000000000) := k 9 19 0x10c3f0094431240e613882318f206907884d00106c550d20c8430fc2b906009a118aa0c9061948b02b90605720c104f509e88487e418e62a81cc1904e4d8fe013c0362a86709c3f1cc792bc4788389387146c0b21d89b01d9230cc3188e0488323488920d1506304d59f48c4712720d0d0412d418c26a1d831821696aea4847311c0429a9150f44b4208f10a4b50138c600641c5670ec1b4d4731940761ac5502aa7e3481a432aa60aa05d10c0762a85d0fc674fc0ba3387313c190550e60b515439a4e449064c90e049c3f0855cd671cc11c25a809063482662789987311c358e203b0919069f88e1c52704c4aaa464cc470154470ce9f9068590e041a4e238438aa47956071434485a504f4a38ceb88ac94b1052d093a620998e6338a98418ab19c1c48b21c57a5a4550b2f41122647f12b2dc03f15e23c7907f2d47303487f13620815457404830731332e631846d3112108418d010ec0864c91e08dae627a9996318c26646d35216398ca1311364052d0691129090643826c3f8820107705412f2858829690d1941072628590f4b48a81e439a161fc4120c7513f2acd90319020c60a98c6968764388f0b5010c6915e3689121c40820e908823a90610e08713421c854b4650672acb908390f4840792bc42a428e80d2224870ea368548ca09a0b390f4ac830fe5b81a4211d40272dd312047902a8f255a5a7488588c8e6090a7a958c4a6625a039a5a45479131215210512450b04301a4794858346483009eaca108d2908f2098882969b23297a6780d2559b221e2468c8262ba8f28497a28227e464a7a6a26a9c8a681e54f282106215554cc1413654f2329a8aa826465365395d42bc0bd20c55ba2489094f51501cc3f1e40af87e21c190da4196e33c4f40878acbaa2aa7a5b9e202a8674f4b7454bd474d1
private lemma k_H1_70 : ClosedState 0 238 (0xb0008080004004800000000000000000, 0x48074000210c42400000000000000000) := k 8 13 0x1154ec4306512e318438026a1a02244cd0872d4134c11cc08e268668bd82e5774cc6709989a398c6286359b607f15415426a2a83a8fea98860634d45dc83a16083abe95819c3b0198aa21a7ea1819c10c3fa5619b06d580fe668b51241e82380cc751fc430bd04321c5563c8306f09704312e5c8b518c0c610a4b9723250b042a5a04b57f25c25c6718c2a99a0512144096a19a06e34992a18832ac1026682a83347902a866428de0f2154570dc16a2183aa6a398334811fcb3
private lemma k_H1_71 : ClosedState 0 238 (0xb000808000400c000000000000000000, 0x48074000210c42c00000000000000000) := k 9 16 0x10a1c42e53515221e26ed58bb90f0574dda312d18311b51d974ad4318c16443c464808ea668b51cc1ea2ca25ab990a02189a969524381dc6301c8f22998222a3643795e07901a5652e4851ea3196e4d82445ca163060915e465c47072858d222a09e93154ca69228591918c12b5fc3b03199a2f42302c620a2aa988e9194ac4fd0b65c1540aa1c8348860b81f55c4fd8721c2f420819d4b053c5719c15e4880925c8861b4211a2348261151046354c08e2a829823086a6658da716365d4f04b4550691e43f0692bd3701a50f23210a18c4384a225655fd2b2dc04ad2121a24a166c811ce902101f5047910b0c64499a03f06905c792f47520c0c67a8419a20365631ac5cc4718c244830910d23999a2bc06c88603718d4b4040e61dc4d304cd04dc471ccaf1d40761574cc7718c39825a6689b18c399822bc6f36c1b2318349120d92247303492136411c0c6216238d21c4d91d421e2181ac390d229831818c7550c3b1e40851340f2215431ac63244cd07a86690a3196e0218d21431ac2982718c852e4ab
private lemma k_H1_72 : ClosedState 0 238 (0xb0008080006004000000000000000000, 0x48074000210c4ac00000000000000000) := k 7 12 0x50c631ac32c318398834d44d88e0cb16650c630205352144888e1724841c4cd122838de0860658c6238e607e0ec2190608511c2a8c91963582e53525619a2454309d8a63588c89aa2a24a1969aa7e24a0d932c5aa6ab183c8364470a6668648d932c10cb550c730b188e2160d22a849403d4326ab18c62684320d6719c17242816359d2b07c03b1a43183e1f81f84319c8306d0690108c6204b900dd2b23631881334851acb7
private lemma k_H1_73 : ClosedState 0 238 (0xb0008080084004000000000000000000, 0x48074000212c4ac00000000000000000) := k 8 16 0x4307712d1fc043324870268ca115324851fd4318c04347410e2186b4541a490818c35a5a329723448515e4d85e854d3d4744851902447f1dc0863bb2ea180f88a9211dc4b414310d930c6c181fc5e4774556359c29631806304d631543c87e12222a1e4968aa3f83488e8ee27a96806696b263c8860868da2e808604a2a434692bd534dc2ee33829ec78bba2a435890bd31ea1833474aa61a363c4dd1521ac4810d8f50d930250472446884957718364468a2a43487abe3b82e45508525a338215a307c634cc0851a4242b28ce0ec13030690a9622a242aa8d14cc0922186750c7708792d50c3b5e50b08500423d4574848517a2a8084854b43265ad4f01b046bf8d588c88c90b22435a9e2c6afb4e0b54b49cace3382e86919110d23a9b8b1b2e238d784f45d0d2b387e0ecaf02e4554b47a8fe959060488ca3f811503f43d6318c2e83e0c61747f20cb3
private lemma k_H1_74 : ClosedState 0 238 (0xb0008080004004000000000000000000, 0x48074000292c4ac00000000000000000) := k 9 15 0x3786c8e21ac5306c88e1a23c821c552d40208864c88e1023c80431556711c6f36c7302883f0431dc1b48742c1214fc0a99596452b5fd0742c4705c89154c19a168b942c8c841c2d5912444ac0cc1dc3b55cc3a1646487027a16b068597a2a9060da03189a9695224403493b21c854540aa3f83f80f87f21c854b46508520c10e2049d843a3a08104cd41242af97b21d654548509e8f21fc4848da2a6c9920751cc3580ee998660d11d4731bc3640aa1b5530e445409214c6936411cb91d42448120caf07f12205944318c328ee04a838f23240a63f87307f19715ea99434dc4ac07e0f8c61cd070ee379824d82147301d5351363988313c1943c89689d9333346a8de19a3a8fe07f0731d44d43f8de668d517a9b819a548731bc1bc7f08794f1cc1521cc6f0fe9b88e1b8238154471cc15e15e4c8e620c4f04b50d24a998256b28548cd1ea999d22f5211bc194194251120813344b4d51bc334751fd07095a0e32c2fe9981d47f0e68388e8cd1aa9ba6a11b41d1915cb3
private lemma k_H1_75 : ClosedState 0 238 (0xb0009001004004000000000000000000, 0x48074080210c42400000000000000000) := k 6 12 0x22a35c9b02a8e60d718c18c57a166589c92d3ac4341c81e451c0470aa3c8854ad3307c3918c9b27c018c4135c9722cbd
private lemma k_H1_76 : ClosedState 0 238 (0xb0009000404004000000000000000000, 0x48074081210c42400000000000000000) := k 7 12 0x4588521c4f9560d621a4547728c43c22c21a9981e4911ac97026a663395620e1314ac96a1a1332451528c0ab1e45188204b8f29e9a24f8c60731063c8262879094f4868348f22624f4912ac2441228a896a0e08f1050d18c2624b50d0b8a7a8a8e25181ac6f0ada460f22a90657a4e1211e445490aaa064a6648c93a1a988306579060ce0ca04135c0846918c1c92e06510c8b2ac1a42864346960ca34b50b
private lemma k_H1_77 : ClosedState 0 238 (0xb0009000004004000000000000000000, 0x48074081610c42400000000000000000) := k 9 19 0x31a6a23604184548590e20c4d5e4ac93e026a2a4384c4671e4ab4d46900ea2146b11521a9992e11e33845810c5fc6b18c18c358ea4b84b5a310a438e205a8d20de3c9a20338f26881bc390d6488c608510c3a8148848f2688e29a82381d4470691061d46313c1b83183689111c0d69184e3781b4428591222387121c08360c430751ac6749c0dc86809a4c839554869ae0c60862560b8e60471d46b1160d603a8854ac4304e39810c3f20d6708349c670428794ac0d61cc431d41d43c8246b189f96f4ad9711c434d718c072aa8de4b812e238394fc22aaf86d1c42aa07ab88e22c89121d0b2ac15b2aa8a838a1a6d808e858e60761e401285a15c6f1ce23a46459325788081b8908958358d21432aa218e23a89125c1223191e559466681169aa2a09da1639805745486a6a4387707f07f15e1f8016208fe318f203b4d421a9195237802115c551fc3b906459321231ac2166b80d436a2a3d46918c0791046300d22081f1b4791329a809248d1525ab1a164189690d0791ea26e9690d4d46f27c09f19c438e20873444881e46b03c99a688878f54c47106b18d350918de0c6242b38ce0ce2763990e8595665821e8081986b13620c7f27c424a3046d7953446c49dad5041365344113b10b5944cc91b5a266a6ab209f07f1c5234255509093615928c1592e2d685ab5820a9a93849c998baa1a7a02d09f0abb5a169e29e85345909e94632c411e290ada8a822aaca721150d216a7a24e01e4634fc87818ca31562186d4ac91aea2e284a622861ae0ea5189f1560690ea5189f156d183cafe95851855a7e29a84a4e2b291882039d754ac635274c421e39c26c34aea9583ca2aa6a0286819c7105310608f564a1842ab62193349c0428a88a8ce8584f427a0cc634047711e0712029382ca42378a0810c0521381d85711e218c6248191042728a8e23a842c6f2aca3334c9
private lemma k_H1_78 : ClosedState 0 238 (0x1b0008000004004000000000000000000, 0x48075080210c42400000000000000000) := k 8 20 0x3b902518b336c50c25c4f4870a197710d2d1a4ab33406d19a26c7728c5599207327cc101a44745510a8a9a20b2a6a504d12e40d242829a3c8ee10a4b9d601e48518ceb22c50c0970e6a694f4b46914d010d58d2b2363c8e943c36aca14153c1a41a4b91632054d4b4852ac10e418db2bc25a29a564852aca33342ca4283c82dd4d2152509b14301a49d8eebc8aa1b4a305bb8e092aca55823890aca2667396eaf85191e42a2a0271215948501c71a455116ab8851dca3047565214ab334c903980aaa5a8675809c7726c9f3046b1592b61821ce4d46b0a78a61cc9b0b920d431150853343445c83199a4183b8e722cb701d44f8ee0aa42992354a306090a598fe0de0e64385dc8301ad8d55c77034906106968861060e422c2c62562b90622c5118c30a418d24296e0ae29ac08a30668f28a85185181d4a355c7713b01562284d2e4da84233228aca24aa690a90992055ca31dccd35489
private lemma k_H1_79 : ClosedState 0 238 (0x20b0008000004004000000000000000000, 0x148075080210c42400000000000000000) := k 9 18 0x17a2121964e432caaa12b892215522a6ba42196324f102aa50c6310e23956055a5a5c9961412e4869920349566b8c92f41632ae4196e28cd56745948485e8214b713e6484f9968a88aa1a3554f05790e13b1a4c903480ec69102a683690e4196e66849c90b0a22a19a32d21096a1e19a909236444c478b2a0cb3c58955422c1ccaf5c4156969211e2bc93209f35c0471bc1ccdb2bc204a3023a4210e0470e6438974ec692accd0518a91b40872ad413340978da1e4ab334d132c07108b33402186e0b5151aa668212318924da76518ee0434431c4379466599200971165b4636e5794f41054d4242bc02e3549709722c63096a621c8f25e815caf1b60b90a64f996608ea0212144888b069344424d514d04195e27d3d01092e24a4548492222cd7023c6328cd52f42420f20e60530b41b92e1bd3b1a42043480de19d655fc4655b504852ac1bc10e2053336caf03486f2aca3334063086378672140ae4281a45723c2040a2205570512f4690e63b946010c838ee518ab4ec9b041c570a65e93e6483c801bc4348451102348ee6484283720e0cd1443a8ce07333419c3983b244872ac264af0299464f99615710c08555c968da485231630cd4cc2bc5eaf2028a5a668c92a4830668d72144b9560974cc9b2dc2bc4784d8cb27c6480ba579165e9823585b84b81464d89f32425ccd4ec2d52d1dc0de518648c127c5b90a09188792d51c424872e40b9083a4a48cc158c6335c9f32c7f
private lemma k_H1_80 : ClosedState 0 238 (0xb0008000004004000000000000000000, 0x2148075080210c42400000000000000000) := k 9 16 0x4c82ad413245e8658ab10e17a3359102d0820ab32c6497212e66a820554a08a25c9960092e422c3baf2649e207728c8118c0995fc0724897a2d4cb09d845a9e9099211b534cd46422c2e48506b1211024188d84f0af4840c62b8512458d08311608120c599ea12320caf10c55d0933443c07918c6b10e559ae5b81163593201b5832d63b8168c64185049ba464596e2cc51809d886348349023b9460ae10a39c832dc16e429566484297a93819619626c2d30468832cb90b534407918c8c99626cc10e4136608b92049f08301948b1661c99a35cb70830a1a125181cc1e43f28c1743193e9d809220c730832dc10e4f9360aa51aca08128d5721419a4084d93e109334b739c2e44853b27a02321c0823446305520c9f146a199664806b1543c9066681bcb902429aa46668318164471bcb922ccb2647f00e29e992ac863432da522c32c7f2e41412e4cb09292728c3f9923450912d0ab484282a1a7204f469504711a21351c5390ab1929081a1a211e3187f000a219571dc739922aca30349564b8922420c99a0af156a085585788102486f0ce31956669a20a326c28c6909191b18ccb32412e28c632f4791190565193c4232aa9413442acd72e42320e43387904706918cd12ac0338c6558af34499334232a181bc410fe0fe1c9462acc91b402e46350ccb03f8e65993e049c631ccb31965e8c930475
private lemma k_H1_81 : ClosedState 0 238 (0xb0108040040004000000000000000000, 0x48074000004440400000000000000000) := k 7 12 0x19221e2b688a6621e29c9309091224c17a538318a72ac134b719c16e2ac691325781263481061f97a449514840ab5952123288939534106438539560a31fc994d50b0309520888ab18d772dc0c25481c80fc512244896e059484c951501
private lemma k_H1_82 : ClosedState 0 238 (0xb0008040140004000000000000000000, 0x48174000004440400000000000000000) := k 7 13 0xc64282cc28c991928a9011fc12ebb88c849132324430a312e859012241a410b15d1120418c18c3b0a600aa888c61944515c831ec10a31813d331ec4195615606313c154571ec0e40fc484852047f2cc20c48896859a2226814c3190221c8523c0d212b19c8120c20c972bccf
private lemma k_H1_83 : ClosedState 0 238 (0xb0008060040004000000000000000000, 0x48174000104440400000000000000000) := k 7 12 0x36c0b23c97a1660430923381843d2644d4344448ce1230a26887a3183924c1e411119c791223194e1b60308821cca31264c8fe8a818c790338f2344931460a1a6a8a89fa5a03d24ca6a5e6d806d0b42aaaa4647f07704320c9315e4c8244a72ad0b0d10454b41652f0408ce0d208640906045469102b38ce29d0f2ac20486815443aaa3d483264d9
private lemma k_H1_84 : ClosedState 0 238 (0xb0008040040004000000000000000000, 0x48174020104440400000000000000000) := k 9 16 0x56c8301493208110cb70b725c48c01b204835dc16e25c670812424188612e2bc5922411912d31a9c94719c4e41029c9a61fc8310c9345444450c9ba9a1376353905b48128a8684e4b74452b08890f2dc69a420ac9212050f0a89029c821ac09024846704358120490906968156318a390695921464cf021aa18c613946c86aa24082bc2ac679064ca426c80e47905908aa72448c9144164144498a32244e4c948439c910309b62f40ab4d53f0112a6ae633a420b296a160308f22246702453525ab98e60c2a199e02f4c948448a9a8aa3210a04b4592148915228825654c6312633a2222248a1a06c863401114288c63d83c83295211d21a108721449313306106511b144890671e49308928cb704b41151546c7901cd4318c18c39364ab0319b2032a22218f60431eca33250102ad39147272a8833c7944467042956489ea53833810e239065e8e7020d151334740ce26a3d483454999b6499a6033a724484e4891dc0ee16c810c63f84741021a42d454890fe4188a90b099881454891ec0bd5e4611121912f28e88ea2241846c4323a0bc8c22251d0f42a2092bc955474043534814e4834540814e48342c22222260c6303f21d4502288718d1d404932dc444124047184348929a818c858869c8454205794d5113640af2043c89e0809068a81e48ca4e8e8418288ce9a84318c4440c210a8a1c926559a2049c7f14e8a8f60890f4930034855441214dc4710d41cd302a22c90aaaa6a02389c8fe464f50d22c93506308d88e6990a3d81e8a724ccf1350591063c83d51b24433c499525584183183f07a0832155122433c912f4b3
private lemma k_H1_85 : ClosedState 0 238 (0xb4008200040004000000000000000000, 0x48074040004440400000000000000000) := k 9 15 0x26c67534db17a0ce040b1a9c8865b8478242399022cea393e027c6759d1b21e5b89293336c7f15b10706087a19c43a3a033aee21a1e5e81d8198ce4f821d1d36c24e4dd1d0511020ce1fd47049d4d50d1d36c0b29b86704082e3b93e1b616459c6d8ce4c84dc878862b24296e8a9261370dc21ec08ce0f40430210f2a9a0e3382044321c8302c86e1d887826683a7243c67060c434dc8e89ba1e418ee20e20e3384550d4e450c131286bda8e55d3305c87a20d374741532ae999374748c92247898883a4a20e4348ea6e22a4653f2bc65cac886915115475372dc24aa384c45d48f07b1fd4711cb333c266838248969212e44890e007c614c48a9060863985154b0a5a4e9884188ea9699a9a019d4d28aa5a4e248262565a3165252f408204c48549d5b266baa9a56434450893896a361394c499a3aba896acea393e0a3b1a208b8809a2ab1aa68c218d134288ba8baae22369c8c2a58455450da12d2ae43aa647521167067184a12642a298898898826a72ad84e492ace8aa360488d15448aa9a475272dcbb
private lemma k_H1_86 : ClosedState 0 238 (0xb400a000040004000000000000000000, 0x48074240004440400000000000000000) := k 7 14 0x9ba72143535274540ab2254313700ba4d8af5346713e999262c51d019c9b4cd11107222162968364a74e44644653b0774dd1532c4ac266498129568e89f84cc929024b8ab45403f4cc95aa220419c4750727611125a839335449309593b544971fc45400910d472a2958958914fd1933c11d2254d08932c0fe598af33cb9
private lemma k_H1_87 : ClosedState 0 238 (0xb4008000040004000000000000000000, 0x48076240004440400000000000000000) := k 9 16 0x588fe006c1343b1cc48a2a3f93e01c89a4f82f96e538014a729993e5383d87f23a0fe2c88e9225893601c8e64f851c7302d1270e440a2a3f96613e39c15e4f88796e39c16e2bc670b31641cc4d93eb388ea428a85e83d02c8e626c9f14e13657a6623a23aa881ccaf1644b41ccbd27cb124c444474630428c626c9f15e020cb713e26a3616e3682dc55a3610749cbd4c4156ba84e49f51c11b4ac9896e2662dcab13ea8a3a2b688976099aca266aca3a09f24e41d6523aa896211b1cc46d83027d374e429e5b89f46c26e5e54d1435452759d15344086a4e3981546324c10d1ec11c630e40b49926c9f02d12349c10e1386d0e4246938ba25a10d5ec53457c6152c90a620be16709352d27154a12641049395602d1fcb12ec27c20ea6a6213946c58a2a689b205d4911a25e88725c4542f699a3a0448828e91543c930970970ceac9672ac54c54c7b053483264589760f659810754c151ec20e2c8438ce0f24192610724c2ae969625d80fc118f624cb304ad331ec97544033ace87859d0f2660c29ba3a2ce8a88aa4a49a863f859d4d28e28e12e24d434c4544b78a8804a8e969214ac0ce968ba92d256879214ec0ce0a8962988e6b9841a869fa3226207720c2ea9893965d430318f610d2a22c926010a4252d5320d3702a8630a687887a720f650c05758c7b0a98fe5d8c610f08558d9710f21a9b906a8831818c972ad6f4acb733c07919c564bd13249847810c672acd901dd3727e498ab33c08891d4c4bb26408e204b31766788e96212610d4b441c96a3a10721aa9a6267814e2ed531cc43c2c8bb24cb15440b24c8b109b99e0b2588e724c51a863f833854443d474c4929760a318c23a2a1434c42eca3a7e1229d99e05955122a3997a0a1aa24bc96a1e8e962015d0f23698851c8a90e9f9760478b351c47164990b12ad1902d96226423cab2a4cb
private lemma k_H1_88 : ClosedState 0 238 (0x40b0008000040004000000000000000000, 0x4c074040004440400000000000000000) := k 9 18 0x15527e43c06311e5590a1ec03918c3485a1b483029a3a20e959254cc2150f5d421641842c832bc142c6850cab9534d498a02ba89f820233906558404832bd670a89662bcdb4b421e9a92508312d24a5d8af59c20ca89b68a99e22a085a624d51920e67843825a30a324c9766580fe9694d13315923c5d90e1eccf34c02d84655153511026c5b5c52d18c3912d0499452723680b22845b1fc2d5c401f26c9314ea68a20a68a24984bc18c969532ea99915144144228924d824c9b29cb70b304b47b27c5b8fe007e3383e4d96e2cc154cb24c99096a4e1368584d8a101346726c59a6606726d1524cdb0318a125c5382f8cb06329c93043d01284b70b92641ec1fc509260fa1cca715eb384989736ccf30405905f0e47b26c0e609988e4d8c61c93e03f06d36c4f9364c82ac8713e10e07918c4393e0338b612432817c730861fc2d02f9062687e01b1e432833865134368c601a1010b42ce1f89aa288a4c9361260be0574c420e93ae22a9325097609591550c1eca918c20c3d8990405354e460a5a0fe8a94267842c4788a88f43c10b21c992ed7313909b99e2652d246839966c8272d18861310c16040b59d06915636d4318c28c0f69592357c165271fc272889526c826254a7e7381cc9589fa4e4044107908a8c63d98211d256da8a6853d755155f17554c3021010b575514a6a7e0c0a5627e989b29ca2207361c5bc809474fc51492a2a739362860ee9791d048c8c8678bb5e575134444d94fc41d390169228a99609f1fc444cf22a5c9922a242c10b2646490e0e61948f2ec216ba83046324c5d99e0933040d22d8658971cd0b016a5622414460a8618293860a323181a4730d917632c6311c3246096e53825e658c146418c4f9a659826418269b4230808ca8a1250355959d7705d15284bd
private lemma k_H1_89 : ClosedState 0 238 (0x401b0008000040004000000000000000000, 0x404c074040004440400000000000000000) := k 7 11 0x5089b2dc24c5d16260828843d3559cd10318a609f14c512e417d26c9a94511b55424d434cc3046883046887a16e2baaa15728a68a6a9b8a28564a8b06a1a4e8e828d5101ec51594a899e05926c3861182842113eb282cc6790aa893959cc10c13652d
private lemma k_H1_90 : ClosedState 0 238 (0x400b0008100040004000000000000000000, 0x414c074040004440400000000000000000) := k 8 13 0x920931248105119e2ea3a23a0ba4f8fa03d1f48e89188ca760ba99aaa09f1f45b51d4e427c8ea6ac18b69430831576a41f81f89c8aaa8ad48122221ea6e2225144ed6d09c91164427d7953409f53ca1a1e8ea6a14d56c2beb68c2a9e0fa2a6196a6b3aaa86ca869ca361262da09f192a68bd5e4b8ab609bb26a682f249a3aa8a869382e22a24fcbb0851fd4d49c15e04d634b6b225e54d4d51959c1712324d45d14509baa29aafa3e826eb895156c54543036a6e122d681364ed71272c1aaa024b0220819d37286268555a92223eb2299827c558498d904d5b2869a82ce49a7e4ec13e49a4e8ca9a2a2272998b5947286067b029cada09319ea69355e53704cd4d099936b89114dd55474db
private lemma k_H1_91 : ClosedState 0 238 (0x400b0008000040004000000000000000000, 0x414c074140004440400000000000000000) := k 9 16 0x2fe13527ea7a9a07d5dc26c7f176a88a186784d521276a6a9eac81349b05199634c8919e07b2360482ec40a6a4ec87015d81222a684f982ac84cd1d4854f0a69920ce6583049914d3247f19e9b85346d56d790c904452d242858579a6678288039192428a6ac92153c7f03f94d3246991207724c5183e92d54421436caca863189691d242698ac86c8bd4b410e1f53f4850b32c19221631ae605a1b6a181f47b049982325852dc182cb8fe3b8534c905d9925e8648d905e8e621c6332c8929c26e23811d0b4812e427cc11fcb301f45930410e29c3fa9a648bb02646713e608bb11b23a64b5226647429a9984cd37475a90241322682222092d1342646d2ec46cc93649b55426c27c39033829a51d2726c5993e16a5a0a23e86a4484390a2a68102bc9110b52d0fa5c8658b30b719629c77015c63072659125e83188909da1634ccb0a71361ce32c08c9b65c34c1dca707394e3523f9362e8448cb2f54d324554196b68da78a4a1350cb764f10658bb3c5250879823e836836eb9a426582088526c1a6322a189a1b4b913f23614e24d270498a749c6441ca4a2764fd211346e436c9091b1747d3054d039125145264d3019c1724cc10ac8a34949192132c24a48463023a4a0c691a3653809351cc149c3049089f1229d9665e85345359928405da4a5442d2045097213f2cea38b382845f16726d0f16414229c730530464d8b927cc14b519
private lemma k_H1_92 : ClosedState 0 238 (0x4001b0008000040004000000000000000000, 0x4404c074040004440400000000000000000) := k 9 16 0xb609389e4386318416b2ea9690a3f896826a594854b52b019c2eaca2a21fd1121457a366781f4398f624e17318c7724c0f218405a538935c46303983305ab88b887210a1dc1ec1ec6d02712416ae22893e049ab20ee07d552be289620118271b581061126b8850d7101d1843faa2021a5ec7819c1d07c25eba8e6aa9324d81e43d80e61fd451454dd7118c9f025651d511e461264b301fd5126409916c7f27cb93040894cc22242a36a8811e3f90a9080844c45d2ec0023191213146c2a6a8a66888225272427393626607e4cd1129cc90bb2862b25452b26e26ea2824c73b1225e2482c4d307f64c28654c50d810741eab20450755102c55724c27ce717451c1854f14709302ac1d6d4bc8c2a7ab288aea1931a7664a5a6e01fc1d222308910d5755140f20ee2e8c209b184b709f01cc1f826b88c649982998b28a383f8af2e57502a9712cea18998559ce95aa20b2876a5813e2892660a8a2569aa4e0aa95f13325630a222bd59053d2f445450998af24d5146cd1
private lemma k_H1_93 : ClosedState 0 238 (0x4000b0008080040004000000000000000000, 0x4414c074040004440400000000000000000) := k 8 16 0xf609718cab09914b21cbb4b46903d92e09965c6111211e0452ac25c7b18c69aaa0f14cd252141066995e03fa3643d3110f4d41d6418bd4ac1e428a7893920c50c9ba1e4ac50d0759421eb6829e52cba96e1fd1b21e9883f87b4ad6f1430daa9e50cb726e1515dc18c444b72aea792b1454dd791750a7b6a0251141945d17aba8bb97552cb70219263fa6213518c07a23c771fc346ba818cbd15ed39b72dc5153755533050c632f44cc46c7f03f86317c3e87a49a8e6880c6aa91924c3d8448910224b755426287a322284982249318c5107b0e6589e20431ec2a4db3241552326087924cbd29c1223d8239320851ec29c931567884956709b88e02e4188f34cbd2cc25aa190712d14b41c53a3626a1262ce53a860ee2a653a360630fe4185c9310f53707f0498fe8da0eb2843cbb13929c5984d49ca1e1352c51b26e1e84b54f0688c14e496a0e43d7551ccb
private lemma k_H1_94 : ClosedState 0 238 (0x4000b0008000040004000000000000000000, 0x4414c0740c0004440400000000000000000) := k 9 17 0xc901ba5e4b429e52d2f03d4d496aaa0a73253132c09592f63d553046493612615e2ac5e87a196649a200d40e8c29697225e46411b1548726425a8c97a018d1b2464388f264b932c262bb822458a621070b53932c4ac215312324d815643a9e53432c44a6223695972648438a7887a624bcc90b113e1712dc588ba1271cc3d24c1a41cd7507306953421189124bd344bb09f01e9266581822d93e36c9b12d09f2f402d5d51106939c12b46c93aa23c4b93241921f81449f24c2569397a6883253912d2724951b05710e9790f32cbb04497a27243c2f28d93924e928a291b55443d19324136ac91104dab25455500fa9a13e2c46d464c10cb36ca751c067554c1059551272a7937069ab25f4545912fe2a22e6baa9e4dd7908906096518444ab204d8c2ba8f15e4296bf99154555057ae25945cc4446d81d93e16e418ab97768c0757f185750a7ab25542f6ba94b5fd511e2989a224a2f4b30439722221212a2428e72e4c90438ce10e20cb724e151272c885b9575540c2ba8f10b7159595b54c49314f053cbc9a3185754c511344bb00b624c59122aa9823240a1a622aeaab4617d155915d42bc2bc5fca1aca98a726896205347939c2dcbd0a2a222f52505b97aaa9920498851049b0411dc0f6cb83d8b34ac1623245107318c9b554c129d33
private lemma k_H1_95 : ClosedState 0 238 (0x400000b0009000040004000000000000000000, 0x44404c074040004440400000000000000000) := k 8 14 0xbb1430fe2868d91118c0fa8781544d0cf1f483036c2d2046709a90e23c21e3988733c1cc439625d99613e04187907c3989a04ca422083f962169764d82c8154832840e62a85f02993e010c410b54b085aa653521264589360871a4a72ec02c8e61f49310e67843821c5d20c990398fe2ecb1039a1e1711cc43a16229960c65ea6207b0c6338498879065089593109f0670f20ce1e4650870b4369324d802d19455264a12ec22202d1644c9362854530501
private lemma k_H1_96 : ClosedState 0 238 (0x400000b0008000040004000000000000000000, 0x44404c075040004440400000000000000000) := k 9 17 0x8912513f42c0fa4f96211e07366c832eca109da421122080e6239326984188d9a60bb184b70a584a2c51900b8591844ba4a508498498b3164a733c10f4644656f019c5746419cd351c4655104eca2a4a2080c6126218f20ba58b6e0b83b932858e60464b1112398672ec176a59064389288d8126db82e858f22c47d32c04dc9b07f10221c28c63184544aa91280808eb3841d210a38868789e10124229a9387e9f90e1061fc632ec9934c1fc216544216318fe23c992eccb05904d174348ab83383b106bf82162c8a607241b760238375d57f67c970210430922c84182a843164390a247811b17551c631746702d0160d220228e959071759121e5d8108349064b80690e45d20caf21c18c16419c8304725c6904cc430723d889144ab07f1660552cc7b03d90e1fc4303097623c5341672aebaa6a809510b483264404a8808f14d0b10c10c2ae8cb722a83d8fe2e8214604a1194086418591a402394d1a48318454501174032184830b23eb1e4099e5c80f624ccf0192654509909934c175185452dc9b1662ca5c82cc530be1624d8284598be21629c9b4645c81ec9b03d96e5381fc9b2c41723d99e9582e45d1190b71f40fe194992e55104bc9b03fae22896e2654540433c2dabea4a1511f5014e459024ccf46480818ccf03e8f65b94e10b24c13318ca71265b8404412649b04448ca8e398af32c12e679723385946d031a1641c2d10b13b2c519019a660494cc930412c55508792751c10a1fd7503faea10a1dd7304c8da8a8084047f1620390cc08c1c8c6498276168720723181dc5d1070e4930318722c49b04d8727594e02b85a1c83d83f8b192b336c6a168c90128403da8a2ea02598e60289264d8a12bc13607b544b2a023f9724f98208c9665d819cbd04387f2645e9762c54705905e846c7327d4729c1cca8828e8ca762c96221e121236c18c68098201f4592c4c136ce9
private lemma k_H1_97 : ClosedState 0 238 (0xb0008000040004000000000000000000, 0x4044404c074040004440400000000000000000) := k 9 16 0x7f09192615e58a7221e658878b934d0b051cf11728d80ba419e28c99e1565542c442c533a45c88590f23612342c8791b4e49889888da72889a204c4d11728585c8f14452b15514b3451b33c23c3d8d134d7d02e50b32c6782325899633c26c32d390938b2a360995cd0f2ed3136408732cbb0699320e4cf2e41764644850b32ce95b46d031a26a3265846d0721611b31a30aea03fa4e8585da36a8851d1b133093a16445472feba82ae988220f60c61446120e1591851951446d396341268d90b5444d041c4d4e419e8d90b5447d34434c17446c8c89a07b46c0ce26a22bc84445d5449099e02648713e3f86d1341ce438835e49084388508713e1cec6859175512ecb901c8da0418aa5081cca1003e3189a4c9365d829c4513213236c5d10f0995cc6d32d3104f83c9568d898a2226649c33d1b1314445d344d953419232ca709a9454641651b33c026c5d4ec659923053909aaca2c52142c12e608d326a13f3240f42caa993f154c14cc1a64d53342c01359d2445b4592c4c10838ee64a7204d84d83a5ba0214e6481ce1fcc9404e9514272588998b399e8384d533444f15f41728585c99e0a2608d31470909e2304cf04f8bc962a382c4f118267a320b132c162a39822e5070164164730e4c109aa425ca16b68da12746414734d310439960d328698aca8d829d3342c88aea098ab65d84acb71a64fd33010d6542c88a764dd2104899e13e6081f8124328e629c850911642423accb166d091228e31224226ada1554cc5dd2742d79514bd0958db4cc1823081a65e8c972489061d2742c8caf2a2821cb9034d332626489a1921924297a0bd04da36648d3182998aa8cf4fc42d3b5952153525
private lemma k_H1_98 : ClosedState 0 238 (0xb0008000400804000002000010000000, 0x48074000044440400000000000000000) := k 8 13 0x1d449982398838c221a10f16b4b48eae23884349196b2fe6ca6207a1761646508b14664a4e0a69495cd3302c99a9e96e1821453054704ed213243ca7a8c88600dd191ccc11b20ee0d95443252149c0a26683c8593051910c024aa2334791441ac464793042d6341763881c50d05d9b228d2d1e44b4998519920288328b6a88e21e99a00f42707e3887322c15c2d86c8e20be248f26082ec3089746c1943089730419e9689298217625d210bb364324659463c82e0f20d61cc13d335451b24582f81c523334a332416e38899a3a0e2869ae03890d364791125d8860fa1110c2398973340b63a80ea1ba32399822caee05b22c518989b221e191475514f4077144609920d54c52d49c12425c248cb19a3c866850c514f4c912b3050b025639c513253d2dd09
private lemma k_H1_99 : ClosedState 0 238 (0xb0008000400004000002000010000000, 0x48074000044c40400000000000000000) := k 9 19 0x20cb908c8cd5440b235869095a6641972344cf00a23592222c8d86688b1d40d150cd724d150d13640ea6b82c8890ea5d83243a8d610b35c6497627a2160e61bc711490d6249ae6c8f203f0926b8f5003a05c790dc3f0e23581f9061bc910d901384760c9787e124299162f8bd81c435049a7e2790a0d73648b23c095a1e998d13641121d4d7043d2d21a959b28592e0f245404990a22cd708b325152240510dc850358930fc278f2106488c91a25d96e55834c02e2094d1270cb104418de0d86b51c49d3301e44925c0d7524324eb1ac51ccb2441a46b90a4480894b47921422208244483ab222241d2135c689820b71e41e43440f2a79ae399821ae42a2a49848806c1b9ae3a4850d71e400aad696879424304591d419634c8501b9ae6092609113c6b42c1824241b53044492242551095955305334748a88a8484389ce41c910490652145501c5910644490e6582a82d167091112be8b27a84286901f1cce92ec236b38124794f41e425c1a95620cd73649f024cd31e41a42a83582a87d27c378f20d62ec9132c176928cb020e46488886a2a16669d2216057064a7695a16359725181bc851a63341191bc0f22080e0c68e62389710d4704b9a6998ea19a10a608668429828a926011b5654711cd310f4647304887907c8303e90a4999e051c910f23998234c25e8c83c83887924446439c790ca39982049d472444734c6a93e10624ccf2ecb3
private lemma k_H1_100 : ClosedState 0 238 (0xb0008000410004000100000010000000, 0x48074000044440400002000000000000) := k 7 12 0x21e2bc4748b05d85d9962ccd30bb33c10e5d9ae9082ea8e99623a6b8032438278fa6581115445b1a6a78988ca6ba5a0d3554928ac869a3a658b34548512d03baa27a82d94e013e5386e2d92603b93e2d8ae3981cd1d08b2ec2c8be25a01dd5924cd3077082a8aaa03d544f535cc10544bb4b41169694e344d9
private lemma k_H1_101 : ClosedState 0 238 (0x2000000000b0008000400004000100000010000000, 0x48074000054440400002000000000000) := k 6 10 0x5d85d9260998eb5551d232688116608cf2ece90868a7a3a4981225da3a444d11963a49f0669d232ca30790515653d4969760691940be60a8a8586a93d33ca1
private lemma k_H1_102 : ClosedState 0 238 (0xb0008000400004000100000010000000, 0x200000000048074000054440400002000000000000) := k 9 17 0x11e1821e8168114a10cc17633c1f0263981cc358ba21c3d24417c2449581609eae24c4a13d46101d48b1841e45f0d60be3988c8bb1820ba05d1263985f194559160872ac610228d724c7929c0f22f8328ae598358365650142e9460d92acaf10c09f15e28c7510e3087906104107d07a2884f8ae3c86b91602e9221e84309f16707c558c23a80ab344510be3c89122515069966678d902bceb21e3c891028c4f1166682e8530ab13c1b9220762ac611d416c09f304578ea21c6109f1ae3c80f48b03b9822846109f1ae3ca2a49822d4315e06e5999e1a26cb9e3781164987517c47832e2dd1123a6b8458793240a29197653866815cc929c29ccb1ea51828e2f9820ea6696603d16c5595e06b1e406e3c93e03c8bb146398b327c570c908d94e344d90508161763645b24469016c911a43f03987e17c07a0ee2d8c929c689b219204787a5d8d916c4f4a12445d0b40a31d41924f8ab2441444f8f2358124144a30f2358142518d610c4f06909e10c5723c1740ae5d92209f1748f11d04e176b583f1e47303a8c207d1440668660f843104578ae03f2ec531e40608665385727c5d815d33092364d71cc93029c9f1a63986c9461460d11d20820c2248575c415d1d27c730a117c931dc170d107927c5581a2578a333428c29922142608ea01b8ea3087a89f1ae3c81f46b8f211b05c610a33351524c1d2578b333c6c8de0a354416c4787330400b55916c279823348f0f40baa0e378ea1cc610570654a16b40be7aafa5d8508af33c6c9222caee0de17624c9f15617613e448499820478d2399225984f8658cd1e44c443448511236a885450d50cd909313e6094e0c14942bc29ccb19a96851d65474e90698b601f15c1045b06e4983584f1110d94348aaa221e41d4314308aa9e29295aa2859560c155443c1a5510c11cd2b01b88b16c4c473224a735c85
private lemma k_H1_103 : ClosedState 0 238 (0xb0008000480004000000000010000000, 0x48074000044440400102000000000000) := k 9 16 0x832bccf0a329c1463088b24c2ec33c9704b8aa10e24c6122c15e2a8608a1184770174d1454212688c24185c90a028a12248852246b09584f1ac5546104b8b320c28c7706494609717c831ac0a142c6b14e2d8a78c22b807c6a859a9e1060d8c21062d82a8371ac9300b8d61841dc1546b15c0b606e608d335c02e6895e4993e3c817235d2108427cd10792840c915627c6b1163c81a85f0c92ac57864946418424ab21c429761723441645c8d125c177154830ee2160eebba9e0f2869420431164196667833c668f20f20f220992284a700d009ed8a421090a232489123480d2017104790c2908c110c2840d212e0b8284170b53d0c947435c67a5a3c83582cc570d23c87733410b017544308ae3c8773057708702b8691e49f04199e4b83b8858d62eca352c08e55835c668f2224a716605184235825a4192e67972428ca116088b6a0cd06533216308f20571e4a1027c058f22853308c8d120c6b8c893e858d60912e4688094831225781162b90624cb302b9225099e0851e4458a329c7d
private lemma k_H1_104 : ClosedState 0 238 (0xb0008200400004000000000010000000, 0x480740000c4440400102000000000000) := k 8 16 0x8312e0d20f23a84186b0a64b8419766782ec610651e41843ca960753045924c2448701390a32c07c39ab20072440ba39976458474870ee0c20ee4fc7310a6b80e6908c2508d124c2e4484359ae24a2e49125cb108506f0ee488488fa17643806e42c7324c58839976508858b104cc770e61bcb110b1d45b08920c0ee2423987603e1bc5b0830dc9335c098a8e4ccbb1628e88d8398974f421d750972c5153441e4020982498e62b21d4108f28a8238872ecf527c1a41d45884399e2988e8d610d33c8a90623a14d0610bab89794cd15022aa6aaa3a99a688244870184d145466a9a0c2176488ba7a95e09f04712e378ea08e87a3783993e58805b49c8f27cbb00d21bc73106a388e236037aea99a428399e5982e81f8a885dd511421f89f4547507924ca3
private lemma k_H1_105 : ClosedState 0 238 (0x20b0008000400004000000000010000000, 0x480742000c4440400102000000000000) := k 9 17 0x610f24981549590e558e61261aa0ba0c8c11cc33c6b0dc1263b85c8e925c25c8714c1dc1068393e1ae558cf13c27c5181cc9f0d23c8830bb03c8e6609422b82b8344679065781ae345511d295835c8f13cab0256438e6559622182c5230d1292938aaa420511624282845885a1928492203982e3a98292860853aea4bd0d06094e284d505e48b32432407e558a322c5792215627c146219961625390a9eb3a0a215c1062882c4ab09243820c8715c6102bccf20c518ba1061064b817cbb196b98d91d448c1aea283ea7a0aa09e218334cc325432ac2563446c95e11e2aca113e418454c91b251828c4f0a327ccb1ac4844842acd132429d2d0458c210621c748aa508d20488d63543f0a7092ae21330bb48d715942d1aa12b28c538af15c29ccf1a414c3444b56524a9584f0c91a20d14ac278d618451043151424752ac20c5193e3c84f8af0a7162458144c91b251829c850910fa519963bb061824cc19e4581d5453052119f1651435b4c9424142398398b92145182e8970a122c4c49290a6b8588a133c0ea27d253046ca5a25a35c55810a2e982538609428688481675448535c9302ac4192e0a71e45890a6b84299e96a7a0be29c509aa3285d53304b9ae3453d0d743405a9086b89112e9e809a999ae8693e1111e4b2822c9113f4346aa8a04cd2109ea4291aee0ba2a5084890905253f27a91933454b153c0e6458544791824981444987e14c50c21448a6641c870590458866b8e925c0926494e5581dc7302f8d63643f0e91962e47505c8d617cab1265185582ac538b94ac752bccd
private lemma k_H1_106 : ClosedState 0 238 (0xb0008000400004000000000010000000, 0x20480742000c4440400102000000000000) := k 9 16 0x7a93330445452484b4a08f1cc42982115344749925d819474aa2344b11153641d6909250c143420c3447495e2cc334a71e41b25d89f0379823546c87a19a28afa03587a1b24f5230e6538b94b42ec344ab0439162aca73244703988527c31a3986b0592964888551427c304a14b41cc2149f07303aa1a4949110aa28609254855b12112b15e28e4f9821824881a49f0479aa598609d24280cb51c5728c57a96a88182488e610c2442a84853f24e3587963413e2cccb21424e598a288218d514af050d471a946d2705999a305210c14b54d0cb041305251d40ee21d4d1274ec27c0c15651b19a378564c11644d09389f15e60827cc13455124c27c1224f8b332c2bccd2251509304ac9112b60c8302a8f24994208311c83966678428c10c1034996304855442226683c8cd04fc93ae6092b1a8a39982a380fc1cc459921e4cd10a9e84b8398973043c99e5380aa11401921cbb1cc5c90a2a212352515244cb0f500e64f839976b691d3d55104fd59121544f50732cd1502bd573a465a5a608d12c519
private lemma k_H1_107 : ClosedState 0 238 (0xb0009000400004000000000800000000, 0x48074000044440400000000010000000) := k 7 12 0x6b25a869431c419c4b8b792f07107e2f86718c25e10c8b21c34a1655842c63096a164193e09893e8791111b0a493e2924f4f149d150889092accd34404b50f35c64a124580ae428591cc3182b86b08a90a5583246310e45a8638855828a91afe534bb49ca7
private lemma k_H1_108 : ClosedState 0 238 (0xb0008000400804000000000800000000, 0x48075000044440400000000010000000) := k 9 18 0x8751421d312ec3b0bb033b6a458da88497632d4513d22a758d608b08b5148708b19c03490eb99760ce458b61185d93f02147119c5108b19a35c8708b2dc0f4174670648388992144ba7a33d4501f43c8ae21c8b43d4310c4f41146508b2240870f4610748d215c850b2a884286505cc4ad3116c872ec458b9843869514ab42c10e979310854fc0753046484e0cb2148701992b5cc572ec1d48b065ae60c9335452ad1906502b916648c149c7309711619a0ae4789716c1e421e8c92723c458be0ae05909410c69009c490422c8ea2d62ba3249c732cc22a22a208608923c85d0731151aa5d8979961822cc4c4bb6e45901247311eb9859a562250903a87d3041f4990612240d60671c40e6659160e24488768c430448e60c2182224731d4388224478e60c20a8846608891cc750e2dc822473008c85982224731d58d1644f41969ea160ce5ba12248398710112248e625c591d41cc7d06121c3708b0ba10c0e619cbb0732cc10e224bb03a889754b36e45908b04497622d0b16e848b6a280435c4711cc6086686092e59803c45b35464a5649d732a63989f2ec2dc3888d8d188627a84ac60078331cc3e9960cb4f50950c8b43c27e4ed1906699232d3d0b333c3244f40c11e43eae6398b346419cb7634095aa692a16064aa6859274f50948463
private lemma k_H1_109 : ClosedState 0 238 (0xb0008000410004000000000800000000, 0x48075000044c40400000000010000000) := k 8 14 0x32c32c5651521422cc112103e99635d2d17525a214246ce815d5516cc14740cf4846144448c1e80a6aa93d32c6ba5a8aaa217613f2ecf50a3a561475452f2cc43c3b855ae60851229d837a5e5982d8525151e24889ea4291822c5b09ea1996166678d146410e1dc8b0530ee1bc9f00be1f8ea0860dc6f1cc015232909091d4912cc25e4388b12e5c821e5d90e27cd710f1372328a9a269855c3053f48c10a244ab17624248ccb1a29e8122288a1b068a92149402ec2721d5721e6580e69090f194d74b50b04f80e2c1a9251cb3059a92116a89ea6082a90934527
private lemma k_H1_110 : ClosedState 0 238 (0xb0008000400004000000000800000000, 0x48075000054c40400000000010000000) := k 9 17 0x464cd09e9191ac2b9a21a67a88c9271190911c4cd19604652726e209822e4d32cc18c698304af0f22446f04b8820ec49ca38361962b8b24f84883891909760c5cd5b10c33449d090911bc6b2ac1065c85c96e0e624ea68378e25984f8b71710c20869096610f334145512e4d312723609f2464dd1d24e9e85799a6880855148327c2a23889b96e559ae0d61ae4284289127cc92243548486692745422c25a9e9212ac18c4193e6b84b82648318c25c30a4190a3497209095e669d20d30169164196e1d24b84b8398911064384b8c6122289561a61092ae9e91534428a669d25786588327c6b01046305932c689a620c12ec682c63588aa9e4888b12e8484b8b255869855d3d22a6895e3aa161a61541234f4959a224621e9880ea5a6b9060848c21211948535c30a1d9a24384c45b05b19c1e4848488870ec330710c21a432c7a9221a232c3447a92216332c6890e918c61220c64384f52726268851c593d4d327c32c0ae4c879001187a065bb18d271cc4598234c5f03a9221a4093a1ea39a603aa8e6080cc85ac1a4e46d4734c9118c9f2cc27e49cf50a88a607512213e3c85b4fc39d453d429296826473514b33042ce95927091a3a44442c24e8e90b42488b3a11d514429329e8465272468a845498b1a7a9a257812413d22ad19e221849d3d424d10858e61223452327e6b9565d80e91844ac5c90a1a23c9065b812b6749120c7585d88890b232419d204187334d372567a8298870698cd4fc832e4af10710704289e41c13c1d4af4dcd30690f25b90603c8b24882190a47813cd3065030a1e0715144f11e6984b492a7646d1951c732cc42c067484b934c7580d219c130879213a468a5610f03e21e1fac631906041887484b934cb725ccf
private lemma k_H1_111 : ClosedState 0 238 (0xb0009000400004000000040000000000, 0x48074000044440400000000810000000) := k 6 9 0x1cd2d10b16c0e687915053d0f065435511c425a266868ca05f11e31a568595606f1040370e22da9e49842c350f24193e10b24ea488da8a1091153c5274f42aa4f4ab334d1
private lemma k_H1_112 : ClosedState 0 238 (0xb0008000400006000000040000000000, 0x48075000044440400000000810000000) := k 9 16 0x1152640821650925a0e68a8969151741980cea79320ee1f81d8660c8510a30710e65d8be5082a28e83e93e42851c6f22c1623980fa3c93e07d27cb11664282b85987a4584c9468a83287908746427cd32ec2144c8338771cc1420c90e8599601e27c4c88584846121258807c328324f8e614214201e44143d3d42c53cb74241420e658a9e8a97609e8822883795612d1151055111d22a698a7a1658821e06518d332169e96e4c90a032a164c811884876509166b82ed190b148428a4fd2715b4bc17d5d52704d4bd3314f42d0d12f0524a18de0d71c45b4bc0de2b82322b90a1cd2f26ea39620b755413e0b153c41554d705b8a67489b8793d5334741492323987d28406e2c88d8de0e21bcb13d40f21f45716e5988e886ae61427a816c3c93e2854f35d153043d407d30445a1e0f20e21e54b2eca111d11d3d4af1190852dcb333c10622c578a32640b322238a1e032c51554a3aa24181bcab35c7907903c9ae4c8af304cd
private lemma k_H1_113 : ClosedState 0 238 (0xb0008000410004000000040000000000, 0x48075000044442400000000810000000) := k 8 15 0x25c59432d3127c610598a2232a8922091a3265813e4ca32699e219500440543d8542c13e69a4e848242be9654641c41c4350cb1a633c4f038ab6c3ab227e4cc9089992134c306919214640d76f47d1c555055d3f2769182ad0b0578b669a661829383c48cb0a0de56448aaa2663ad656b442c9382f80b5231a63586f5fc4cc345275d48db1aa4842ccb19e1a632d592129ea2a05727c0d60163290e5d81e9161160650e61f97608713c9f34c104328730f11641acbb33c111544850870e20c48ca5590a25d0b14924243cd335d2d08518216530416c2cd2122aaa8214cb4b55101dc3f19e288598d71a23784f841c8d976658d121cd30f149c43c49c33d3d12332cf106590a96a328e8455510c149c11b454cb01dd155640fa598bb544c1464f5
private lemma k_H1_114 : ClosedState 0 238 (0xb0008000400004000000040000000000, 0x48075000054442400000000810000000) := k 9 17 0x1554844851908703c43524423241aae6881224195628c4f99610622c4ccab13e6ba7a2ea1921a2aaa860a35aca1a7a041955334d101e946508b94cc1429f93304f9962853d4842922ae9e9a22e5274543341070ca558d34ccd7098a7e6580b860860a2aa2942868418669960b920cd3018c3495627c7900b2e4d74b411e4584588a8b901d8ae2161a43f22c3c9065b81ac318691e460821a9586520c3e97225609120d0f3d4086094a79066892e0832443c80cea787920cb705301845d1334454f0230eec19064b82e2199221064b83899645942016b06418eb0d306f091174833d406690d4ac69061174832e416e464833a4af069a0e045b1a0dcd316e308484d313412b22c8308305a488ae5999e25625e24e6889396628d47010aacaca6085b8b33c53306504f9a25b92700ce438791066896e49c4d03c4791c4938c2a8859835832d6f1c4a108314418c35833d1d2223c865a32a888c88c86b8cb2640b64f8af3454521421e41850a160888f255849d8d284d110f23a698cb42425650842c151754b74748c932020d0f2dd1d5d4d103193e2cccb12f12f474d33c53d147050ab21961aeb5a7a91850868aea4f429223a9e9a235cb70444a15150b4cc03cb468c94204191d51567009c2bae6b59574f4d149d15006706c3f20c479420792bc1e245419c5f1d641942107464b333c1463988732c08883a4188b2642dc43d0922a509ae9680e623d753046784183592206b174d30790e660820c458be679420359223ac9f14725e5983188f28ccb0418874f40b711e288f2559ae8682dc610b79429e82cc3b13d14551068a4e29214269a6621e4cc266c88f28ea2a01446b02118c9f1e405a124791ccc13d4bb
private lemma k_H1_115 : ClosedState 0 238 (0xb000800040000c000002000000000000, 0x48074000044440400000040810000000) := k 7 13 0x4186895628c0412ccc11a28c812d334410be6089993e28cd30d113334c0cd20cd102e53320cd32dc34cb31564480ea1b9a600090a0491e4751126b95617251a160f233451c2251522c334a30750b1a12138444790878f26b95619a51a160891820922ac793346aa325381681e483121086aa24553702283d20d3301e8d68d972256106879ea0690ce22c83344b733c17b5cc4b486a560be449560612ac0e610943cd722c5194e14d2acd150cd9
private lemma k_H1_116 : ClosedState 0 238 (0xb0008000400014000002000000000000, 0x48074000044448400000040810000000) := k 8 16 0x6f32c7a86c81d21d8d20511a47905b01705b0ec1921cbb07487601841f0ce1d8411a4bb2249f02d8e60e66086081043e88606707a2087d33403b8e62087d10cd91e4930670e61c41cc104115365272323986b10c42d091e42121a45b21cbb06c9760e62c9465383448b0d1033a3a07d21407710c411e4d71d299926022c438d620c690be6884ad1d25a087aa64188b10e9e807ea990621d3335c104c12ec05b24ccd0bb35ca72dc14e5d81191e4bb1cc3e98208508f0de39a32658449a659842827d0b1acb9
private lemma k_H1_117 : ClosedState 0 238 (0xb0008000400084000002000000000000, 0x48074000044458400000040810000000) := k 8 16 0x2c62cd4701f07635922059d511a448a8e42806b32c558de24e8492206a064a30338d751cd31d40dc13d344850411e47d0c10853446b8e60698f22143703443706a428a31f43443440f4f5304518e6999261af0dc079214609ae3a47307303706a428a31f41a60c8a39823a80ec344094d70dc85131244890530248ae6586089e35a1610912402532cc9064a7a6890a0510ae1a20b4670ec144411e401f1440a20841f0ec0cb1442c8760ce2986e429120d20f20e21d54730400f4748a8e21a40790646083e15c3b0d668824a8c9ce6581c43c8b27a92219219419c07a0c90a1184cc670938ce0670d471324214650ec3590e01e45751cc11a611559c3454703d419166a7a621d8e65d88d83c479236b38a1802c7949d3d08502d98206e3047924c419ae6c80ce448248671e43981230dc191cc3090e5d81261b8f2127212a38328792ec05905c7924c73304a7
private lemma k_H1_118 : ClosedState 0 238 (0xb0008000400204000002000000000000, 0x480740000444d8400000040810000000) := k 8 16 0x15d151d429c086858e22e4e907524407542c7700695dc5b0ca788e20bb1a43e8f253850c751bccb10b021e2482921634842c691ac771191bccb0f10485151e2bb878a123c80e21453d21224821822ace8d64c52321a3c8be13d0cca3878878a623c8e60478e2071014868ee2182090d424cd29c119454752e4c90b935407aa4e1381c4cb1dd1507a90b1d46b0cb24cd30838fa0654347900f2baa46455430710ee0be3c80662f8e207110c7705f1e55949cc900863895917d272ecd9
private lemma k_H1_119 : ClosedState 0 238 (0xb0008000400804000002000000000000, 0x480740000446d8400000040810000000) := k 9 17 0x7110cd70348371ac35c672ac07716c6105b1b21642ac1ac2d035a660671268786cb6ed1886165711c41b286a226686b871005d3d10467093832ada21807ab6a861381183884e0dc490b388221227ab9a563395611211910c79003d54471364790ea5580670dc1c4248823c86b8ca2190924c07151d192cccd1cc0fa0ea3d4730ce2d811d1047319c6b85c4c68ce06e19c6baee0b8591e41ac0590645b0251e416ccd1ae3386684105b0a23e8c210b5c47332c1e4478a38e6599820d208489264800b8822662cb2e092ca86e17c6510b16cc11cc358464430430b713d42cd71041195641088202110c710648219b23884917c24e12710468c714844309084a0c8ce09c730271232662f8d63c819d1247935c03086a2d8650dc12432d1b19c0713644917c7322407a2123285b1cc3090e5d822a08c251043240fc111c43c80fa2d9823c5450648d750cd903c9820f27886ca4602e86608c410672dd5363454c13d22ae1a8632e22aa1aa6092b1a8a27a50cd911916e08aa7a21a4c465112a180fc6910e5b860a3264807143d6533c8a87a22a2dcd768c1745d8c9091992355270792dd8d10c15c1389283a87d3243c88219a4481e4510614c416c0823986b194c10793c54310f2429385d8648cd4f4b74248b
private lemma k_H1_120 : ClosedState 0 238 (0xb0008000400004000002000000000000, 0x48074000044ed8400000040810000000) := k 8 17 0x44928f2608d32ec18239c751bc6786686f0ea0292620f99e0cf17cbb20c0de60807a5b86f1e41e4853341c45f24c0ea3991e0464969761287e01e85a1214ac492ec0e26b9b235812410c7135c344119094218f224c3f0544d935c712ec0998f21d4d935ccd1cc2121f8710490e23582ec3f20c9108907aaee5d849cd11728481c4d710c8b01040191e46c84a216308d25d90602c82e6b80f22183f35c4124c0879b20bb0f2208d142c0f2218e26b82e398ce09a0e22784990a1a22163a9164786b835c851161163a835c8511649a2a099a1a6b9b237803d0dc2799a3c8668d145410a083214459ae3451522400fc251e46b1063489108502f8f23589996720c459ae03c9061acd1324bb2dcab
private lemma k_H1_121 : ClosedState 0 238 (0xb0008000480004000100000000000000, 0x48074000044440400002040810000000) := k 8 15 0x92a78f20692e6538d71dc7a86b8519eaa58058b20ee22216613e1983449f15c0ee04d5524a22a3a08553c3ba1e4983c88e91b2142aa4951d21ed097908712146c05c3447aa9614e42a3a1aa88aa226246c88ab65d86a8668609ae2852d069ae64ad2542c2bc59849af61322cd4f042d7534c5d33c6107897633c28a78927464888458cd045aca164cf04908b334c929c1e4489420be598335213d53d01f87a0650f28e9193341aede84589133403caaa999ae42a42034992344ab0bb0572146508b0b30ab0fc48531214515140ab1e44305389f35c5990a52d2d2240571563582b9263c80f23092628c7712206628c1892e28e8cd4f4b39a213e6b8f50b41e401d104931dc2363b9161461561aeaa8bb22c448538d71e57710c1ae538d104998233cb321515
private lemma k_H1_122 : ClosedState 0 238 (0xb0008200400004000100000000000000, 0x480740000c4440400002040810000000) := k 7 15 0xce4984790ed181ac3b03054f17c3386b82e4988b5dc21c21c670794f40bb17c3b92621c6152c11516c8911d0372162e83c822a998de0c23b8821ccd70731f49302146919c439764f843c7306b90e017c6535c5092627c73116908494d71a202f88724c4f9ae9690a05b016d1d22aaa92524cd7304b1001b5dd75484668f22441762c51d05b0ba91b5c4bca668a9a257817c47823c9f49c370578de23d072cc1923790b0d60fa0f27a8a124ca3
private lemma k_H1_123 : ClosedState 0 238 (0x20b0008000400004000100000000000000, 0x480742000c4440400002040810000000) := k 8 15 0xca17d514a8824c28b72aa87903597b2e2aa824cd92ec6704557d0f4968428b15548709102888624d75162479560c124c9f03a8ee09119c1223390e558dc815c932149f0851825899619a0360fc990512ac2e86483a8d724c0fcbb1560b84f80f48b13d22a658cf3c407e499123048505b1561269e8b38325450c928d3d0491d5191641822d8652c4a70c105d8ce28da3048a3241c1451ccbb1460b82d5dc5149686a8c24f54b16250848c6aa3205599a2c52304f9e293a2a688032a298205b0ca90911334e9
private lemma k_H1_124 : ClosedState 0 238 (0x1000b0008000400004000100000000000000, 0x20480742000c4440400002040810000000) := k 8 14 0x19c170a899a05b3546690a4480d23390a28c0ce448793341cc3c48508b0670c98b67890aa29aa3253d0a70f2166658c90910cb1aa0d5192448d1214564915141cc6aa5a9e8a5832d3d12416c57982244752ec4744888e99a02eca115e339262cc7508396629c8933c29c518104931e4648ab0730ea07912448b0e0ea1a86916446c3445c47511293858c7539c28a304928ea1666788968c6f0cd0a349c928cb8334a749c49d25242ac82848b0d12ad5f06585e53f24aa29433044ca46bb803e4994e1731829191b25a658c904f49327cd12151503999637a116378a782468aaf6484730e92bc1647d16c1cc65304b1
private lemma k_H1_125 : ClosedState 0 238 (0x80000b0008000400004000100000000000000, 0x1020480742000c4440400002040810000000) := k 7 13 0x4322cf129c74849803b1bc933d4af03296224cb301f4791424982b8732cc24c8b29c24c4ac730792bc27c3a9225d98207a17d3d51500ce498f23244303ca8e21a64aee27a1648529ccd083847a1e1d63468791b51c16647a6653817c4f9660b6539766a81dd6508a8f25dc58a5a050d632b296a0e0671121dc4fad68aa7a15941c8da6212b10c28e0f2a196b4f483aee2150d36415e27c06f24c9f0474675dcab3c42acc9454d1
private lemma k_H1_126 : ClosedState 0 238 (0x200000000b0008000400004000100000000000000, 0x81020480742000c4440400002040810000000) := k 8 16 0x8f33c019922215153ac00ec5b35c410e642810a478b60461151e450866174733049327c10e085124930531163aa2a068a2a6b9b255832c931b2518144358ce03a0d924c411e40cc30424d152362080ca498661e8e61b251845827c7905d48c3300f27588b4541e51d1041a44905d0f47305728c2d11d02621983f24c28a3a1e80fa248d2174c911535c10e758a307743c3048e9152626481266c8f23046710f1126bb4621824cc102899e45414449982ac833c0d0882008c2aa93d4741244f46712b0f50d13d4555110712b24686883a8a1aa9686c8cb07a78a624282da3e88724c558b25383b87508a91d16c7306582f9828e81948727c16c0b6538cb24c10cab35c8506f0fa0cb21c3d22cb1
private lemma k_H1_127 : ClosedState 0 238 (0x800000000000b0008000400004000100000000000000, 0x200081020480742000c4440400002040810000000) := k 7 13 0x99a3a688889d20348e6448338c91a25d8868d1364ab0cb28c13715ccf0398ae5d9662362469f9330919335d53d17523602b88607e2daa64c8ab0ba1689f9331114f4170108d21564390a164a709589ea428e9150c13d4b1
private lemma k_H1_128 : ClosedState 0 238 (0x2000000000000000b0008000400004000100000000000000, 0x800200081020480742000c4440400002040810000000) := k 7 12 0xfc9886a82c4f54851b0b319a0588915d42c56d5f4f544421ea48598539d6484554f14ac51c13e2c4d153c28e48d75171326bfaaa9982bccf19214e3d40a71e4bb05d9122c48535c65a42245314742feaa9311470b2aea3ad1d1475152b04ccab35c59a460f51ae95a22868918555214dd15
private lemma k_H1_129 : ClosedState 0 238 (0xb0008000400004000100000000000000, 0x2000800200081020480742000c4440400002040810000000) := k 9 17 0x54c3c9ea90829e498675fd2d16f2da1762dec499f0fc9884f8a994e256a38bb8a739d750b11471ae9990f5fd1d02ecb31622b8588598b10dc33a6e08ea664bd770b2538558459266ba2205c53326ea39594b44cc98a3a1534cc13d6e4590de95899a46ba899837a562668ea228687589ea4221e8e81bc55a424751113725a4757f45425a0e627c53836166a9a56262515230f51330a73c52b0851335dc334594b432c32c35c668b62ac6b0448cd29cd9485110bb2d654c08a398434c119a59a562ca58c09153c9e93e28e958d64c53306b89994e24258aea91a3a14e23a21a53d2d51c1165389d9475cc99a6213d21a538d13650f02b9ce27a5384ed212464746b11d51d150909315cc1d43649f1622bc770b9aaa25e9595b39c0f547496a56068a664f8b353d4746db3059ae256c13c689b215e67813e3a8af146308ad8ad9535c4b98f204f996298b313d26e3aa2a156344d919ee78088450920a23581221b91e007c4127c791cc5703e8e622c530518ae0330ae398a329c770570bb13d29c730a711d3447a8d606b29c2224749f15c9309f0d928c0191947324c7705c0dc0a22cc3d1ae3c8d90918a31d5150af33c6f043ca31dc184288359760ba6494e0570d6539ae21aee1ae33c2450d0b309f24c1d84ad1d0598821e50d236c4866afa28e48d655540aa95b5cd3324c0de578a733c1acbb2244b488865a3a25e87a7a11b4fc9683243f1371ad3d4542ac0f22b94e344d92140cb2145306590a3088781aa3a0cb1052d030aaa22a3d57d0f46f046c879763984f521029b2a9890a32835c85144b1066966058a9eaa81d44f0e624cb3087982334e914c0871bc2887a1e4f516597
private lemma k_H1_130 : ClosedState 0 238 (0xb0008000480004000020000000000000, 0x48074000044440400102040810000000) := k 8 15 0x3b83e93e0af3445085083e8830eebb82e215150af10a19210604906e999274f4b39a235c334f545489011691992304771ea0790770f25199235c6aa7a0609d6198648ee27d3329c19a558518b20a71d21213a4690ba518214692ac509920d3264069184852acd70990324a358c17d334ac13228c5709719c8b20c0c12bc931464fa1608309922c0c929c4f84e13c0fc571e422a3c89206135c6890a34848c144ab053992518f21aa4184c9122f819468a461a2558a721c26648cd11a6579760d54c49285949ea3a07a28a129069b824241a96858908534accf
private lemma k_H1_131 : ClosedState 0 238 (0xb0008000480004000000000000000000, 0x48074000044440400122040810000000) := k 9 17 0x12e2b89f184027aa2428418c2218571a415e4188b19c1a25789f1dc22c1e43495627c4241336243f454d1025c8b20c2a2428968c234972051483484cd3a50b09f07701943e90aaa80463b8823c9322ac509ae1270418cea299a74835d573440cd2cc6b90a098932428608a118428c5f1f41ae2b85789e06e0b23e9663c82de4c90a13c4f8ce05093227c610608ae132284411e4518ee9984dc2cd334746b83e8518922ad9f0ab8920ec0b34cd1d1aec485213e13324e688f54751b454930790570890f2498ab2140ca428791326680491a42e8ee519921126a801324cd71aa42810c933040693247728d3305f0c922c182b981e53d1126b89f24c0111dcc91aa51a1606716c24c7703b8673246bb120ee0f20673346ba3a325890a433422cc946d1529c25c24a1e88606725c25cd314c17f19c3b8ba262438184b91213342229e887898a425c90a1e49900c209a9e08aa9e2687e489420ca19c10f10c690ce0981e45701db4e0576dd7f19d2b03f08642c454032972aab06908a9855d535fd0f15c2e9164b906067068a6646c4cc8dbae2361f93205f194a747414e4c8a143c9301a49122c1160f2c48ae133256988be41966678264788c202f93229cd71a2428184d10650b64c8af0265230ec0251949935c5390a1090d302533d211844290633853c3701422654554c24484a56988c21e21844890e067a5a9085589f24489007e418875d4991150918514549913e688a7214690cf05334406614e2b9ae208578978a713e33ae60909274f49984848311695b120834f59f0fc07e4c82094d6548684f486b2a12853533078932a8808210d212124c9114f42450d24aba8688a7029c410866ba42428086349ae96a620a120d1b1e4bb
private lemma k_H1_132 : ClosedState 0 238 (0xb0008080400004000000000000000000, 0x480740000c4440400102040810000000) := k 6 10 0x19c3aafe5d864479475330792324353f0b111d0871ac484489065797228e09119c1e4371ac24246c6b0b23a84548da8e0d64892e07d51c930610be10b17c48a0e5d94205309b916278929470754cc6f41cb3
private lemma k_H1_133 : ClosedState 0 238 (0xb0008000400004000000000000000000, 0x480740800c4440400102040810000000) := k 9 18 0x2642bc20cb31bc16c06c5111b27a6892127c32c8d850a4e15e2184b8b20b9674344af08e89709cb31bc1723d4af21c0b34243b11b03047312ea28a351c1b1590d71bd3327c75029e5644116f6bd1d35c344af07d0610f26094228c1e41bc098821a203614506c6f0baa38e60511e47d0c10730f28c83989f1c10041dc021304308ba0fc7309901fa9a564c11e57705c09e8b620a8e8494213e0c205153421ae25241444ca8a6895e0a11dca34549305085f28c5785790e06b1725781dca315e1f850824a32a8e848508d152c9f1d452c27ea382a03d3045d0d71442123082421a85f184730d720e608454191e4a11462bc9306895e24205b244cb1a24f91285819626a760ba86e84a8e1ae0875d5214cc054c0135c9343c35c2aa6ba4224e4ec98a1e858494938ea0de21d0f51c2622aa92a160ea8d8126aa90a87a6696825c49c3f60c46c3b84bd0f35c689260874bc938d609322c1a2498b31bc20eab92e05b0de0393ea38554ac8ea21410a2cc345bd5540851852d4c41d0d71a2032aaa6b8d15fc21cb9545334740374b50908e9ae43c15e4f807726e8793f24c4b8e66ba421215d4f118403b8b60d6459962cd752442124989f0b31ae4890a9e84fc9ba4a01251d25c57aaa4f418335c59aaa4f55903793ea4a66029aaa4f4611829083983789f1ae4283b83baaa2144598287a2a5880d20f42f9422cc8302850b17c8b07903391e0ecd10399ae027a42398ce07e1d4418be508688032876979ae2f8e6589260833444b441d3f07313c16702ca7e0c82e02c730ea1accb1a25890e07616b0a115967d5b23c3709104e2d81d5450a2a3628a4cd47085876938d21a2578ce002d7325e4fccb16c8727cbb
private lemma k_H1_134 : ClosedState 0 238 (0xb00080c0100004000000000000000000, 0x48074000444440400000000000000000) := k 8 15 0xb1a564cc631ec04146c9ba3a244d306900f842958998c641810620818d4f1a41ca422567591626a11b1b52b11b26a4b409a1ac970da06312b20459192428a62020de75886a1811c8506488e0de368319223d83187b25c18c8f4cc3d410c3090a22c489065585b83d8b2069184449060f510a2c83d09ba1a07d0f411c7510c2a8de07510c830d510f3d44b48534c7f07b08534c91069075061c7f4b48d80e838c48ae45966088a024752d12d26e1b845495a7e2568d8da2320ea13f534895542dc448418ab5347aa5616e8ea4215726eaa81bc434838c222483605332bc15e25d2b01d4ab12e88a6a23226a465114745040ac89a2bd950e46a87a037a0e598ab1d418c674b4a9023d332ac0f61ac8f15e698428242428425b88f20c99
private lemma k_H1_135 : ClosedState 0 238 (0xb0008040100004000000000000000000, 0x48074080444440400000000000000000) := k 9 16 0xd305788e6583194607b28c1a6aa95e6d8438338b386758c9388e23a35c338c6558c903587a07e2888105b01f85b154309060ae0474dc9d916659320f50fc659460750c28ca409b6598fe0392dc28c5781c88787e2bc0d4692dc64a9a07f28c08b1a4832dc1d4af264890298ab83483d4b45f28c25a5b92e0b74b4a915e0874b445822c222429065b93204286d155330938de2dc4f0cb0390831bc5b90a106548865581322a8ae08915c5f0a1aae0b20aa22c834b48896e5185181144d0d71a4ab05912b20cb725c21c1165b906578d60999095cc4315224445851d2d0cb07e37946049146558992bc7500511ac3090634cb726409920c6490a32ca308108553c2a65b8a3354971fd0b02ae9691d34c870370fe0fe1d47b2cc0de2b82b902518518518a94b421c19cd3106578458a68870bda6630669d2b18c9704b5711441021f43d085aca0da9a518194432a46b0971460ba82ca9a4b8a32143912d1447f010616a9a5783284b8c6025c1f03a418675348e8a880dd4d0fc25c598c6b28d2429125b80a910d2d1a41029985b9465781c81911b10c21643d2d0b74845d41c8454654d0af04510d1d0534348511110b08e1372bc2561ba225b83484ad11276428c6a68b1888a6650d1d0534a180a51804235c3921454a9e26623a5a22205443549d730b70c6958a6868d611944411696823a2234885847152578ea55843c8510f23221e4654d21a5988888ca9a21eaa9466a81a46d04654d2146b085aca01b545110d74eca332501
private lemma k_H1_136 : ClosedState 0 238 (0xb0008040001004000000000000000000, 0x48074000544440400000000000000000) := k 9 17 0x2461329e9ae1261191ac7519c1066b8868370f527a6b8de0f5114348ce6c81bc6591e25a1bc35cd31964981942122d9aa3d81aca39961ec990cf14739c16c10c791042f926538075354a71a63d92e60812e6784991142c0e50151407a678679015dd2d002d112326782889942d350411161ec1681163087d4b44444448b11924c671222d83380f4630d2bb8ca27a7394e25a0a8a9e4dc9309329d330248ee08722414f2ae35b2e5ad91123242ada1614624ca74f403f1946310e096890b2a998caa5e3180844321c3900863589353d771a50135c25a8690f3d4b703384f4db1ce2d9261010f419c9310b08a419d209327a53841d2d364f50750419b25599657817c3f9060104510d2558d520c3700b83285b0b42f8ea1260651ec498ea6d80f53d2dca704d12627a4641c41f8a203f1bc3d8728e8a380fc6f0791ec07e168fe838a71d44449133c14e4981ec3a8f203f88f51c471bccf08da4e25cab01e9261562323187b11410c692dd012cc010c770fd3d3644047508688ea02358a28438690ca9e9b255821a349011acb7016c6d0e22182185b13d28a318d20634f47506c8d225606902c06902d2b2321681283d1956313b50c6313d21691916010c6306946310c10c31892328088a23b807e17c6b0ee219163487380a284a224ed3d06b116a28ea518889390888ca23c6321a13d21ad182c60e2998a34f425e9ea72d1a221654f53b10c7b29cc9
private lemma k_H1_137 : ClosedState 0 238 (0xb0008041000004000000000000000000, 0x48074000545440400000000000000000) := k 8 17 0x1ac1ece909590f33cf51150673440ee42c93085926699ae4c8a384445951446515025a8ca1651c8b3541cc2723191667851c454999ce0b88c6dca222c909039a0203e0cca9a8e0714ad3310d28e4041641cc754cc6514718d54418d0b25c03f4ec5b0ee649aa080a5685896a32678f60c61cc5cc21e31857454858b60318eaa39ce0860861cc470c611918c51c7f16c28e8c9ce3d8eb26415c0cc8582be9192745416d0118c8b0330cf24e0fe998ce90d54c63085ae218d231ecb70750678e20cf0dc2468db1a19e7590f46410c051104430f4771e41aa2dc710670ea8c8b64994e0de2dc3449907913201f4d10f45b2dc23a8a9ce4980e68a8ea2322022ae8a8e24989936c2164c9965783f84545f02b88e0c28b232a2a3f8f603c87a1b92607b0ca53824c3d4540fe8889303f11918c4503f84b8c695919145012dc0f407a2d83285b1d44983a83a8ca25d3329c2229585142a2a6a5e8d92746501354b3
private lemma k_H1_138 : ClosedState 0 238 (0xb0088040008004000000000000000000, 0x48074001545440400000000000000000) := k 5 9 0x24c1c436c4181c51d24c11c232aa8e23aa2a1111062a83a8e26c9a211d154e904c8931c4a7
private lemma k_H1_139 : ClosedState 0 238 (0xb0008040008004000000000000000000, 0x480f4001545440400000000000000000) := k 9 17 0x6f084157085011ac4644749ca2a23a1a628a023a849c8a828a02688f514e4484452d24e6c811238a0211d34c1d44548e9a62d88e8e66888a9ea2166590203d15c10e8c806e1e87516c06e1e8f23882d8999271ac1d9a66881c81e47116ca70753d4930d322a0839a69092d4e42052b04ac8ca1610e09aa42859022a906106499d20de1350aa3788e02361e8e2464890f23781f86f03f20c8141c1bc572cc0670670fc710ea3c94e6782669fa1626a21667893154164390678b20958a642d015148e92d1c44cc1c84d5331247905512626603d5349aa56859022820861b29a84d52b22aaa821c4915771d3d42c1063583a8d20ea4046146406111428a0208ca8a0d61851d4042101e4d958c3652306d27e498ce09a88e12e3588f10c1554548eb3a91810c5324c751c4514a683890b0f426608c470330e60471442684f1ac490139371c48c8a60e24648f1d43913d0ce13527a419b22a9a206c867a6a2a809e144811b23a86c879164714e443420ccf4acf5079023a7e8583c824623a7e858d625a4d407aa8a7203453f20d35154859b2659561a620c20c34c34c41a66808d60d629a0670c22890e0423490622c8904743d03b20d1511b027a8a2485b4041a407a3589e99926083090a5626e555334748c99e08120c20c338d60ce498484ab91120c222418cea68224830cea2a1626605153496a5e2665155f12f25625e07a95a8a0cab2e4492b4dca4a3a25625649d4542c88a027480a2419121061069599e7a96e1960d629c7aa721d214e2da561d24e4126688cb14e8e87a0893445388a8cf0932160812ac499b26884994e9c80fa48c1a29188e21956958ce0a71cc434aa85350734453a160d91a221a4e09e19c11624c8e84a08609e15ca332c7a8de2820930d40fca702301eafe51996aa8b63888a90701bc6b0e68a8933444b40fd1532cd31d499
private lemma k_H1_140 : ClosedState 0 238 (0xb0008040020004000000000000000000, 0x4807400154d440400000000000000000) := k 9 19 0xea0c592e225511fc6984e4a69a60750fe69a5a47409a3fa4e8a828e238fe1d426649c7f07f1d51502d87a8fe3c94e3d803d0dc6f14e3c81045b0571e47f24c21e3c81b718c371e43f906018c3d9123281ed1b1e53329c0f2538890690810408b6308695343f01652d1e474817c970851e42561b82481fd39112db88b1e48304bc958a6408890f407f1e5112454d11902d8691ec4090aaf8a21120b65180848524c4b8bd8aa890a7a9982de979332251b03488131a2c83f90a95a9a05905524c348f20971a4895c41123d859c851fd5f18d0104305183087a408915341940ca2d85f0360ca448a75342d021ea787a3f82043d049b22418f21064488d92231a2a5b84289702662a91e07a10f0a63089990118c372dc9311b0610721443d03188a2c94e22a2021269a92718c751e44044444587518411c0711a428a6a2f805c1b83f46c6329c910b707a94e16e80a66749560308e68c83a8558654740e655a6a388328750068391a41a4299a63783d8378e60ca1b80de3d88313c1b8a208e1643921409e2dc53a4215509a908024584283d841cd31bc511fc8909b88e20e1070fc154534d46f0ae1150444b6aae3d5354b46f087a7225a484f534c7f055865164852043129b880a762a2134214594cc26a969190810a0a1a4448300a8d318c754cc4901cda329c11c504a74d40268f60f637a8e239a626623631861c1645513c0f4371ec4196e8788384d52d03ea6a2dd1113410f2662196e498fe3c820cb70fe06546c3f10f2424544ac9082a05ba426987e7a839827b720328ea205111eabb8d20f61355251b2149133c20c3a81257312b51c2aa87a366783a821a9392b1048ca8e1395351b4040de21a504830b26782c94e12743c24e87a32053421215410694e51b4048905b88f1e44283c820c1fc7543488a5a073126aaa366785950d29a21a53450488ae62984341522501204d5
private lemma k_H1_141 : ClosedState 0 238 (0xb000804008000c000000000000000000, 0x4807400156d440400000000000000000) := k 7 10 0x651ce0288ae418e71fc21e42805d1112b2146b08522501053c47421106348d60d24488c80e47902ca1e40a5a23215622d110fc4745dca5a5a08e888d267826a95a664850b3a40969195349185a44820d4326e16318c0421281550f21ab293d20d2b33cf5
private lemma k_H1_142 : ClosedState 0 238 (0xb0008040080004000000000000000000, 0x4807400156d448400000000000000000) := k 9 16 0x830650968ca42848d2d12b0791023290a19236a1635806e19c631e49305509319e3882199210103d99e24d1113542d330958d60150f009a408d6a7a723c8309227482163c8d61330dc08714434a2a0f2998da22c933441b44342428890d4ac4dd0f33cf502248333c0ee909111115349aa160be079474889060888823b888a6a13919c1e48324c0b4894540d64cc1fc3c88b55c830ce859a225a43c4e43f90613920c65c0fe41a6e52d0f256679ea1060851a60823caa65ec630418fe0863c8ee0968ee498218932ac484b683faf21211fd571214448301f92625e4b50f34d0b35c990958484a1a9a5650f09992b53455a3a11d06d114040ee24d4d0614d50b08e8651322246301a34cc773247f0dba6627a106a48d21a6499128a82f6318318ab8448c6db8ee99805119425a289062a91211230a5e09eaaaa680bec28ca55a6e809ae0652040651ad7701e8ca20c4322426e6b9267a94607910a33810f1b4998cf18c7910a4988781f4630c91dd3d28c54c9c8318770978c621c8b01b8ce1326b9260c655aa21b74cc10c1929cb0697a22c48544990525111c42c9921260f6132498da192518915cc130908498ab45454d3d4dc28c282a192693835c9315699833821d2308aa46319161551dc1fc3e8c6264a308b0f249b1201f43cac63184319c2243b9461330f44cd011ae49ae61f84cd1109e916738999230630348e718c370ce5583d8693ac15c05a3f8c64581b9263c83c8498ce164990771ea748d613925ab784d46357c18c43c50c6724d5523205b3240ce4c8c91b45248c8f211648a2a27205b22c630a99431e49340450c39c32e3d8935bc97aaa048b1250d6f5253346ca7
private lemma k_H1_143 : ClosedState 0 238 (0xb0008040000004000000000000000000, 0x480740015ed440400000000000000000) := k 8 13 0x1bc3481e4908670be858d6040b06218710918ca2e64ac5f1731bd0b364045ac63187e0711642125d4710475353d14d40446412238aee165490710404b98e68cb46888d210e0358671e41048b50c63047822c6503a3188750c5dd271c4d929c33c429190cf14e346075202e6885ada9d9491a433c8551423234a9a748438470911c41ac6306703086951435031a863686b81b84323c0da318ce3c89924c11431819c398c64882c8f526443c1ae218238e64c818c6d06a48a7a53848c0351e52d59c670848821943994e18324c3d4d713d29d35021e9091535c08e418d71bc1b48706d19d35154084ae653c6510d033a1a46da33d57111b34425a91890a3644484aa227a21a46d512220e61e4d14d471364514aa843d432769e848c810d683809f9069aa2a2ea96ace1231ad0719c13b25e278e604355766c6b1262aeb1a7e0498e69faf643807e0cc911d23389f8271cca742ccb
private lemma k_H1_144 : ClosedState 0 238 (0x40000000b0008400001004000000000000000000, 0x48074040444440400000000000000000) := k 8 16 0x21acb8c610e85821d0b0698f624ccf28422c2222d8c612206335c488ca2859710d5aca707b0827a8858d924e41c0ba1f85b010c3f0c69689317c01681d16d2d0fc4fc9319c750174932662d85146704d1a416c7520c20ea29a643842c4648589a4352d1b24c848c929262da48c25698a16272878c8a1a96831826c8321c19c4184187918c9304189317c19c3f9363aa226b84c496a4e49449cad84b5532469881e922868a5896aae8784192b24a889ea04d0d2968518428710d62181e2318ea2dc6716c0ba18cb704cd2d0fc75194a72ec1b25181d443a2207728c1d4bb42c1b6888194a3434d926c091434879b207624aaf846492abe31933139051a7e4cc5d01dc4318c4d5d51102d284a7044492a664d851827298a224d94e6b99204f02d264499762dc13943c3d0869192644997634c5b8be10733c21a2f83f8ea24cbb26cb3
private lemma k_H1_145 : ClosedState 0 238 (0xb0008400001004000000000000000000, 0x4000000048074040444440400000000000000000) := k 9 18 0x2ec12e53a3204da325d8b94d404d926a397622241cac99e9281e43051903a9824e55b2ec6c9ea13129c2842e86919706e43a16067284cf00ce2d8c63a8b701f8ea0a25b8be0b643842c6705d02084516c4189a438788ea14529eb2821d5306714f21d9510b33d4b0870ca8b63aab29883680fd451351926c4cc21d4710f0da2662d8650296858ce998a5aa2caa626b807e438b38a210e159312448e216805f43d8353c3d54441c6c810559246caa627a9760632ec4183a80fc6793224cbb1a62dc5f08899e07f1d4499764d9660a724c1ea4986e14e06f4ac8389a0f4126538b34642665380eaa8ab208b0fd472ecf517c41c35c1b43789a92824cbb4649b30407b25c478ce03286f14547095a0e598ea0c12a295843843c615c40a351c9b1d5310449061d51900f4831aeb29314950b05f0ce2221362886109b17c3387e1a6678318a0931151262308a88826981d42d10b1b48321cbb2e52d0d732e0dc24c24cd712b29d330969426780fc5e46354498849933098a96306ac90610f24e4655134c87093a6a4e491013406a5a3d43f0218ce3186343f02187e33c5f016c712221f8ce3a81fc170110821c46724c1d436820859db51445b13334c8726c1d424c870a3a5a4242655120c216424c18ea0a88c604607c9317c4793232807e3a89917c504411e4d703f05f2645b805f136969110fc7516e21c5b29cbb0a702d9410ce4997609304587e144992ec33c6717c2dc24c9582567a8f25d8a7264d73040ba92e0631bc8f19c3aa5a16719cc101464d8ea35d2d1828582d82f9060c605d04215116c7a8a20ce20a5a424d31190478b60da1fa5a4248321cbb2e403aaea9699e14e02387e4c8932ec0f4ba99e2f82e433d2d1d469041d7533c17c1fc751265d9365982ecd903492312298812b57cb69b29ca22538364a316e508d73250d
private lemma k_H1_146 : ClosedState 0 238 (0xb0008400100004000000000000000000, 0x48074040445440400000000000000000) := k 8 16 0x6b0424830831ac54c7f2dc9705911211609a106428fe6d93603f22c2562f8692220830b2358892152d024a5a13b1ac448b62150928c2ca2caa690a0f50fc1fc368998753d42648516c04d464f5194c106d09907f1361f82693e21d4702f9468583a8a589a0390f4855440fe1824f83f2cc51818c99146858204850c142d3305193221c26415c8107f1d4264853055116c1842661d49b1b483017c3f1d410a107262308da43828eba88e1f93201fc812148726cd34b40ea27c51a1a48976097132232c0821e4450d23295aea6083384783d96e508076238fe2ea479321764d85989b08308691120cb308326c4344347ab1a50ab222246d4b04b8c2434524a0b1aba90a01906ea082685248689a28899a220bb164c126c21e1a711cc134c991b52d33c2222d88690a12b21aa6814292a1ac082154d2224355130501
private lemma k_H1_147 : ClosedState 0 238 (0xb0008400020004000000000000000000, 0x48074040545440400000000000000000) := k 8 14 0x20e5449f0ea398ac8fa08b1ec1f81d47b06cd1916c2b93e398204711f54705b041d271f44da6649824c4c88ca9a3e83ea1a80810d60c851823187882847d0d29994e09718c10f1354d21428a4e47d13660a025b83f85c46327c23c0f296982424750318b627c4793218318c09a16cc10118ae3c8ea04608e1f8418c64c89317c22c1342e8be06115c8f1a400d4cc8d8470fc10916c04a1e4850651fc2da4e238b581823f8ca2662da8e00ea7a0e4f83a83184e2f9365d82687f11b1e41fc3a9820c60e64f976698ba92b09b17620e16e05443c2dd591345f1fd2d10f2360238be1cc830509062ed110b707f1a62f81fc5388e39a1e050a625255946d2d2144ac2044c9761254448c90607a0794b495a2243c4ed194f421e4e4c68b220c7d3c4cf
private lemma k_H1_148 : ClosedState 0 238 (0xb0008400080084000000000000000000, 0x48074040565440400000000000000000) := k 7 12 0x10935c2ed2f0489764051109b0a490a1a620ca140453a9a1761221f410a2850114e288244194850ee808f6a685a10d2361ac9b04d8f23e8d70a70499760da6093610a488d75641763c81fc7d344212a49229a8488d748c0fe688a70931333044340e4932ec9b084a92488849aea6842441002a498f25d9360809263c8fa05b2ec915c463
private lemma k_H1_149 : ClosedState 0 238 (0xb000840008000c000000000000000000, 0x480740405654c0400000000000000000) := k 7 11 0x54c20c518c20a23584649e8791224188793922cd1088a661ac9b0690fa07a2447b1112324184b425699a22464831112449b10d1394ac22c21422242aa25948343cf50358a60914ac83284cf03daa60f617d2b04cd2b232a7977028c534ac459120670846b26d0b
private lemma k_H1_150 : ClosedState 0 238 (0xb0008400080004000000000000000000, 0x480740405654c8400000000000000000) := k 9 16 0x2146082148714d14d0b4438f620c7f025a46d3934c6b0390868ce2328789134c1e4531ec12b17c851221fc8333c1ac4cc5307f13d2140dc46c794e40be1f47b304d302b93d2141e53920d010134f11fc1f42722f99e6092610a0be60810e958b6256095880a36b990e19d5312d4cc63019d8318d232ec1f41f42f8ce2460c15345f0648c6438fe0608814ad332147b0710d200d49c3252b05b07ea9834a863189e86348c8b018c5b3041948524ca708690b42421a42d0919c05b0fc6306324c1a44989a12d16c4b4690b4790b2a36236435330f12e6858da07e0358a22c8650ee1f467101092a5a9985d85d99e758f20790fa9982c99e3698200fc4143581088a66a882164455902c8b613d194894c53308c97675a5a2360d233c1ea4b51b18c8902e9822045b07d3254503c9062224653d3c443485a124282a299836a728681c8fa10a0f2085434bb0e41a407e3190a4480662d854c2d19c6329d4911b3d49114514b0662e846cbb18c0430fc3ba8a19e2e8244830b60a2892538463184b43f0bb19e988a6a980d61c54510c4180a216d4510c19e1f906348464cf08d90a808c619243a86459360ee14e2ed310d62d614e8581e539434848ae0a142c808f613d266538358424a710d404570808664080dd310a12042ba161ae17c935343f0911112826b8a10a894e2ec26c50a16122a08ba02494e888538a142c7b1010a894929c80a22036a924b49b142858d210935c508538849361760dd310791ac69013c9b1428588ca023d80e87d2054d0d7045a7a4cca757c5108905cd4d21459c52d2b093a1a9987e13cbb048d0d043c794ad3d0878f2999761334440ee13d2f43d0135c194408c9122538f518ca3
private lemma k_H1_151 : ClosedState 0 238 (0xb0008400200804000000000000000000, 0x480740405e5440400000000000000000) := k 8 14 0x1124c88118c9189a1a52d028d4d0fc10c488c60a30fc26c1b2368e6204632640e20f84cc09aba93d5cc470890763f8e604b51b5ccd59b21a46321c0e6968244f50540ba0e4732149f02168483f30430a5a3a8ca1221ac2446086612221a8881c444ae6968c61821c4570a30ba8398695cd2d02706d26c349121fc630428e62b9320c608908c434888664d83182456b0850ea2b8275cc0822a2ca932918e64f842d47109084a16a988e2560da1fd871871095cc7318c11c1323652d0353321c5b02463f8c628a34818c99a4e46c87053527434813644f41d50d444c9
private lemma k_H1_152 : ClosedState 0 238 (0xb0008400200204000000000000000000, 0x480740405e5c40400000000000000000) := k 5 8 0x3f8ea0ca2463180fe2b8c68791949c2444282123290a1cc570494794cc918fe6b80751e46317c9b
private lemma k_H1_153 : ClosedState 0 238 (0xb0008400200024000000000000000000, 0x480740405e5e40400000000000000000) := k 9 18 0x264790791824984e4791330424671e51b07949c931b20682369c9091e40791051b3657515120220242c839b22368490a08c926428d914108090a8c8b6080a3607361d19214d3514262021032a88a24c82d8652041fc3980ce4c8931fc39b1a11116c8504293e3288130412542c2509aa364440930651b24a49d8d1fc424eb1e42644083484104a1823280fd510811cc7946c28e3ca2249cd94b425693809f4ac97aea3c84f90a888132a290a31a0ea1a5331e50b04c5452141d6968f28ca7a1193042fe06314443acaa290a0809928d90736404921c3aa2242c8ca7a07318c236838a986cada182da87e27c990128ca0670fe8885fd593c4791d4364874b42d0810a490260899842a4e0872141d52b24a8583c44912288a7a2e85cd0b28e2620ea2624e51b11b27288aaa3d4d9024a3058d51c0ce498498871943c49a9066c8788ac97534d3346c51c97817c630318be3a8874ac24d2742c03cada20aaa0859066ca62888b282254551c08716c28a8a85a3296817c4c8874ac4b52504388e14411c0d353c9319c7908720c32a3625a25a6ca0e069883514850c14b5195346d059d2523249832819127222464795d420427c06a4f83f1d441ccf1e40940945b10607e33c793652d02aaa49a34cc75a5a0993d4c104b52b5550921429a998998c625a111104389b22447509691920e23854c219b21f89f2640634ccd921c2d01d45f0d66984fcd311c20e20e0b8d72043a817c338c64c81f8530108251640703f0160d4671ae498f21ae1021d404e399321f841c0708e4f808807e318f21fc4119c41c04e408139321323a87e2f84b4d90812148716c256465751471676944052b2324289886c90208526440982968ca068204c10810633048507a93e09f16c27b06488ba04454151c790750a21ac28e208712244ca5a0390ea9583ca4e052c4304f0d5711c41e40b62c8795b5114b4d902d8c604718c9f051264c11b50d
private lemma k_H1_154 : ClosedState 0 238 (0xb0008400200004000000000000000000, 0x480740405e5e60400000000000000000) := k 6 10 0x851cc43c88a7a0c605b0c686aea0c62a24e4511129e8138570591472a2b3848a7a3280641387623c7900ed6749cd31cc4cc2b6998b606311cd321cf5
private lemma k_H1_155 : ClosedState 0 238 (0xb0008400000004000000000000000000, 0x480740407e5440400000000000000000) := k 9 15 0x750de9684650d222ba8be0330423f846c92a322f880821e968b22f87d34c930358488731ecd31ae4b81fc2ea0211921a80849841da349c389b2398d727c1cc1cd1911913b4b47107502d1ec7f0968821644b43f9196344943fa1213b0fc06e0d47d0e63192601ccd918d2d03906d0b54d27c1eaa681ea4247b1333ac730398f624c5f4b47516c1cc244810086a3816b763989b4b4a68f64b84240b23196d1f40fa19a9a3d80ce3d8fa4d99210b16c23220aaa119194f510b07b11e9c82163d89f4e52b2464650d05b49b43485884a4e27e3ac93a32a680fe318f60b64984c8859191ec1d48b03902b8c61c45b24c7301947b4ac0861f81cc6504125c7b1263384645b0a24f9362166ba5aba82b8a68fa2440fa3181cc6320443431808c138b63247327c9b03903987d46407e4287326c5b24d2f05b06d192b182d93613e1024d827c42c328da9680cc5f05911c4d10b0cf30e968ea0424630e43aa561b24051b54c1fc38865063325631ec730610171c40e617d1901f90a1f49b16c9359ca7
private lemma k_H1_156 : ClosedState 0 238 (0x40b0008080100004000000000000000000, 0x48074440444440400000000000000000) := k 9 15 0xf44453f21e09a23c42c43dbb33e458ab95e26e1363f819ca12ed6704dcb190688ab22e213527e42d652aa80857a22ba8a083d461082a896503598129e2985cc4726d0106f08326c2824d439102558a494205d26a41932b3801a30aa20418de30951174176b2859413544810591a5590aca620611756505d1114d444555405752140923a8af0bb34c28e838c610f34c31ace1794048881b53f1194ac4c4bca66b2822231a5651d5909fa8eb6aea54a5a0531340a6aba820b3a864dd0f2164fd2d0db2829980024185a05a5cc5349443c43d372ae26e19c5bace0a7b624282054d4d492ab211928443d015d45512d1012a20688089a03fa1e9990b36c43c85885a5a4955906b04b4418b2429362bd6718426a59cac91960442c105bb12d24a4656701c90aaca822860baa9e59d3f26e9a89ba4a808da8a826cd3043c4726c6f13f0a987b594aa81711bcaaa02a9a865241423789951d2d07f09b1bc2a20cc591ed3301fc478a20e46f05085a3da4aba83d85782c93637812d1345926cd336cc1
private lemma k_H1_157 : ClosedState 0 238 (0x40b0008000100004000000000000000000, 0x480744c0444440400000000000000000) := k 9 15 0x444474d30ab0559521b4890369b669a5a25a14c29a594b716529a4fa561324d84f8116ba96e27c5301ed552ca9693635825e968fe12d5d499184c10ab07583a8b621ccb1a6488658d30cb19234d5b023a4d9ce64a8e8484284cc551512a4ab10f0184852644fa8e658d34b40a21752cea8859a322d8fe0aa10203b18c7f16c99304bb13327e26649d4d14949432c69835d2b2469982bc3d49d5104b8999566b8d30aa99634c6b86b8d31241534c4509960994c4d71a6308da07b01ec5b5c43927c04f27c1acb75c451027c5b52405a26b2a4c9820a09ae5595296a160ae1966481f8348648c65b9a635c1d451c9f0a1264144214134288fe5b84046b09f1fc48c5b1424c982142125284550a1244c902a86d07f2163596e698d75d424e80818c9f063264c104948ca9a5099228e21e4fcf532c224d759c1d451c9f0518a143c859a624e494c90919126bab20428fe3784d8a308553449c4dc470ce40824e26936439a626a05b51d0b26e658c936d15
private lemma k_H1_158 : ClosedState 0 238 (0x40b000a001000004000000000000000000, 0x48074440544440400000000000000000) := k 6 9 0x2984b48c89a0e607d550498720e64c8811e44b9360d60a2498266478be6784999614d0b40b47327c1643649f132579420d30f64547f03d03887a9990124cb3
private lemma k_H1_159 : ClosedState 0 238 (0x800040b0008001000004000000000000000000, 0x48076440544440400000000000000000) := k 9 16 0x15e10a15c3da0210b514aa81dd2d0caa5aa481684b5791754540402e2682b6a1a1e4ad015345105ec5b2722aabcb060498a7554a7af21c81545b0551e44749684ccbcb2a3024b4450baa4850c5b12ea2ae20aa94549533272a6a023189c94901dc172dcc3af20ee1335e4392021360bb5e4390c23682a87ab888084643389a2ce808d95342d0428710ee2d8859a614b5142dd550498e61dc610a73657101dc175e46ca9a09b2ec25aaa94e2cc2aa5388096e29e59ae214e1960ee49af21b280a9a1c82aabc87207726d010770e217607716c4d63407726c488b613632a02c181fc3baf2a68a23193e14e2ec5248c92d28a2d85481dd3324c6f024d6d2aa9c8ca9915d4016936a394e008c6751c9b15e5d84d8cb42c5b0498be2bca10918d624c6f63428aa689694516c266498de29208caeaa495570428aa0b4e02e882a285781a81f16c3c936b8b1a2fad08c20790ca4d84b49b12d093936a48f21363294e1361bc524a68f257827c5d8fe509b205d4157624774b5730b7142a7a9221ea6b2a052c55d955c5a54b40caa497129a50a8a1362863122d8652dd5540499028a9986680810f2dc77404116508a29b21683f534c9
private lemma k_H1_160 : ClosedState 0 238 (0x2000000040b0008001000004000000000000000000, 0x80000048076440544440400000000000000000) := k 7 12 0x5084989109108390b24e998d326c659762bc9f057a660f20792ec6595211915419c9b2bc2eca124c02053300d1e45f13e4d9763193204d8c6958d304aca11fc0d74ad7b24e4da66232ad81368e84da4e999260430a29691942cb7
private lemma k_H1_161 : ClosedState 0 238 (0x8000000000040b0008001000004000000000000000000, 0x200080000048076440544440400000000000000000) := k 8 15 0x9290114d2be9380c6a897695812726c53ae228a160958f6076498bb2841263c8498be1cca70a708116e5d93612623a26d372565799e14e09b29c5b816c7f0539b24d8538f610f2567a85d8cb17442d954b44dd1d54c29d6318c09c07e9582f879102b993608e18f4ac8eaa601382104465028ecf826a98b63183c99e538af1cc2a29c88584e49b15143c85aa65041f5114b42ec53a3205d8f21bd4d49c932640698f65b9421524d847433d6318c24e6c8cb2045b94e64829c4903e07f24c698ba1221e81767a82ec390824d8d724c2845d9a6a6869814ea1892ae6398464bb34d4d0b401fd711cc7b58c4981e5631a60cb58c69a9a12226d832ec49c9596e3185396303d4632eca18408615cc732649f
private lemma k_H1_162 : ClosedState 0 238 (0x40b0008001000084000000000000000000, 0x800200080000048076440544440400000000000000000) := k 8 13 0x508bb15407c9b5943081ec130770f60f8488ca2e83ac550f404896e8aa6616e24416329c80a661984d96695811cf50d61ea2cc5501f26d275341546b858d2d2faa390b23a04fc9c8ba1bc731452cd2b0b1a561015cd1d4cc43cbe83acb361d275342d0f5051c174cc0f21fc510ba7a8cb2ec50c9994e0aa26c0a22682785a1c8938aabaa2e96612224c4d8214f50b79ea32c910aa90a24c9b2ec0d31fc3c8aa26cb30551ae0671dc3c89390aa696ec184acd71ea0734cc1ccf512332cbb02b8510b4286a38d91b429a1c8369921e59929c0e44044f2cd7118c16e2a8af006a4287f154bb14e3180fe2e8820ec1e8e6039a4e5d8a72cc99
private lemma k_H1_163 : ClosedState 0 238 (0x40b0008001000004000000000000000000, 0x8002000800000480764405444c0400000000000000000) := k 9 17 0x959332bc508838a68a79ea14e8ea66050a864fc99aa620e4cd114b441d2524c1360ca216dd8e6538539423d8266a68ae0f624ccf0a712e31812705d4d15c15ccf03b84119426c5918c4d06b0a62666784cd4d19e2b81c4bb1160851e41e45b26c1fcb312e3185a09e2564cccf08a899adea684e54d0b442ccf15c05c679260202959332ec2d26c0b61949b12253829d3328a598c61c826d3307708a92b24e4287705d4d13928a095a4e1429990a1ec2147f5342d0770a70b40f80e25d8b30fc148ca1526989718c50c455330592169689593325a2289592d5e4cf17440425c0b5012163f826d3333c5380821284d88626825c3d0da1d809432a5a03ca66888b616642825d1519e7a85a0999366783e3180f4551ae24425a2d85992e0f61c4a10b42444ad4d0775e4148ca1760f8ba0661ec538971662b82f8d7091b1203bb063194d5cc1f0b315c93144b709b0f52dc5783084b4958be03e4d90a08a1b415c5d1ccbb01d89a0b45909594e14e6587a109127524a893609b04da92465892a24286b22c0d65b8a71dc03190a5d9362cc73001388e0f4111cca7166dd8f63289181b20f9360aa07c3287e0be288572ec5242189335c47410f4cd4d25a4e4bb12b04326c25a5d87b3d4670430e66b85a0a717c126598cb3ac3d0d9202368f219613633c65952093184b31bc20293824c55067c3b1b4731fc1fc2f8af2dca1264033c010da2ea8a1b226d0929c548524508ee0a2a4a4ad33444b70a91bcc9
private lemma k_H1_164 : ClosedState 0 238 (0x40b0008010000004000000000000000000, 0x48074441544440400000000000000000) := k 9 18 0xf618c44429c0caa862194e1f850c431151cc670b42aa9981a4d8a7819d3322a4d9ae32c0f29c84446709b4e484a7a232284464136a48d2284a7055225150671335ec0a14247112b22a4da860538a160c9f49cd903701681935c4f00c86a0941c40ea1a85126c24665b1a1680dc388021946f19c0b41ac1c9b22245542c910364630890af831912389b2285430d948ca712b35c8b00e6378c61b83594235ca303187310213e5580c606ac64cc873647380ea2052523a4f5090a3a4e8a831843d7b24e998409460b6b020c64f8754ac0e6338a5b2a93899a2a1680eabaa560871552722a269b20e61221391e5751d41549790e8893622a04e6c8165151b40712166c8ea0418e61fc552045f02d03f87e15c7505113e5592250828c75042ca71d44646993e4884546993e439965d82ea95a220328aa4f465cc88072caabe5ed651651435642caafa7a95a7ebaa620bb28453818ccf1b21b22ec910fa055aee168518de508888e726c05a4d8564911360fa3481f4431ec22c4d90eaf808c1f0863694e1361a612544491abe3a8ab35d3f01752b5d451c2ea98aca2eac094215b57c8e892808f19da1065336c4abe51d315d45d581445330a11960cb142ce8e287a8a19655c624664755b4c0852d5f11116d3652b09b042cacb1a169429384453d4759506c8a14ac9381ae99abe04fd3d57d1106307541c539b295883a3a49d950ab0a717643852ba865a4a9c839ca10e74f420e4f4285471d4559768495212345411648807e9ea2a3ca924441b44f4594076358bb34c33a8a424a90510e21764547f14e489420809460d6123454a355c7709ca66889ae0a3122ba83c83c91606729c911a425e8492739c116266224794e51126cb7
private lemma k_H1_165 : ClosedState 0 238 (0x40b0008000000004000000000000000000, 0x48074451544440400000000000000000) := k 9 18 0xaa42c9f01ac7128c1cc1bc4f8aa946388ea4c8a90969331cc26c658de1b613345496a6a508a933c0918de6b8721a42a425e48c6f11e6b8a726424421d3d2840a65089901cc472645099e5795607527c2044f814d59246389560ab0e40a68a9656048083a85d09f0558322b24c57f0f436b4201e90224cab4047103a93e33c7f4d41cc2569385519c05514c478e62bc9f05652b17ccf42c1ae5189592329c0be444ab1231115dca7123222658e20138822f82e8a692f6548a8aa1071947114929a33a4b54513d454a70ada7a0a74f54702a942a69ea9389785c497911514a8a5a4e425e0c8498b38978a315c838aa01082d195771c45f15e508cb42c1cc2b8a71ae0be32c1cc2f88f2ac16717d2b29c2021c45f284651313d53502081388a2041d695825a9592f19c3f87e33d5302a87e07e33c790b6998e6016d6b29c3f87e51810c51a5603a86a08c1f0711540ca5a25645449c208230421540ca5a0e24057d1940be3180921f84529c3f9463c854421d5318c470340870cea98c604453f2561f83e0d444449caaa02c193320c4d010c2706a318108ea369364c826c870d714208711e6b8a10e4ab04d83587104d8e23a82e8fe2d81543089a4181d4d72ad2d145272022d2d5147154435c18c3ab2a988ca4c828465a5a444cf2a4bb
private lemma k_H1_166 : ClosedState 0 238 (0xb4008000100004000000000000000000, 0x4048074440444440400000000000000000) := k 9 16 0xa08daa3a5a03f88e2a2328a38b64f89932c18c938155511511644d8fe08e8c23f87501b404b1a0635b4a0a9696822c3f89abaa8e29aad9326088e88e9826880f533043d194ac0af5f5334745d0ac84daa28e88ea1e2329f98226a2b21e887895aca5bc8e8da90852ca08bb48417926c59a8e10a0ba60a860ac936265472669b89989d84daa24cc5d4ad0f099a42132013c476349934c4b9828e831a699820da07534cc15bc305514652d33c2ca9294901ad2724aa0892a32a682861470e44c8fe2ed752b246407530468a869391b5344d0c10bba82544510bb16705564443d510e433c60902a68608ea19e1a42882647f1412b26798204289711d0f04ca1e0533049f1fc5248c9762254d04cace3a89a19e1040215f5410338fe29e679022a8678b709f060423634cf8fe55d6709f0d326422c3f8ca14119c1c865215753042d05e449c1eaeaa68ac8eaa08da96855849182027c7f28699ab2be81848502da921b153d593052d4751506581ea2a428679220545211840be96f2cea88fe1e90a6783f8679151840ca1acbb214cb4b4b1
private lemma k_H1_167 : ClosedState 0 238 (0xb4009000000004000000000000000000, 0x4048074440544440400000000000000000) := k 8 14 0x5492f0551329682a551036a722ea535314ac1e41164c8a94f52113513524e4c84d4992a52d2ec27c13233d2d09b8c69094e12724ca13044841969792b14325e49d311532ea90a7a08f1fc54851c51d9d1c45fd3513549cbb09b33c286a484cc43126a8982969620c14844dc5241622bd3d57d3325a4d81a22c549024658c9919d6b2ae9e97629a48415ea495b2424c8246a4a5a5898293858824ca1305434544e417654a5a0cb2c42469e8ac84ca46969760fe2564d982908091a5a2da909314f4999322c4bb12d3052741c1325581b4a105089c879142b68da0a99360ea548ca2d62a4831429693209aada36853ca904ca564c4a14b4ab2ec1361e450976049d674554d0498bb1cc2ec539369693e6088a816c5583210c17c28e48c5f086328ab2ec52427c2e2a89591c4753052d2c51b
private lemma k_H1_168 : ClosedState 0 238 (0xb4008001000004000040000000000000, 0x4048075440544440400000000000000000) := k 8 13 0x3d8e602318426c632641ec26c994cc284578136a6af60861ae4f8e751ca724c0538c695826d0f296a493215926c6993e0838e607518d6d09160c0b405a3a8e60f21fc55122a693e08625a26c50a320734b41cd2b59c07e30aea4ca8e05c47327c7503aa4213f48493a8a0ea9c93213946c88893a32a6ab65d89593b0a151c26c3ea1e41c28e9f92b007c9314e5089b0991550f10f27288853a0eb681764d87d4b428e9692b4645d41d5654454d04d9320a726c1264d95e3c86f474cf
private lemma k_H1_169 : ClosedState 0 238 (0x4000b4008001000004000000000000000000, 0x4048075440544440400040000000000000) := k 8 15 0x548b724d4b29e8d9274b418c4fa560b88a2a481d45150c0cab5667d490ea968a48754bc5b02cd2f1434b47525cb100bac58c609a1041363c8e76fd4d27c13962d8d26401ad511544d8c613604d0d63c8410b408a9a4f820e9cb1a4c9762be0576048781b1465492652d16c4b962a384d92d28628e50c2c426d474b50f1654dc0b71fd2d4accf04ad9154419e2be58ab214713edaaa21662a25888886ec1b544a6a5613929c58a6e22292b2228814e2c6da93e33a0a76d53933c5113215e18b4dc9294e03618c534acb1613ea784e49f494bb644790ab858ac62562aec1ae6a894d4b533043d3910f5352d02cc9f34d330b3a725353711b0918c6b68228498a204da36c68538bb43c265574b56712708d8811bc2da5a58a921511494b4b150d15
private lemma k_H1_170 : ClosedState 0 238 (0xb4008001000004000000000000000000, 0x404048075440544440400040000000000000) := k 9 17 0x2845bcb284f9415450f13906793695a220cf29d19008e3f8a727c43c991269380981fcbb15e6882aaa699826e524a193e0aa5ba4e16327c5b91b46567133232aca2a0e62ce5647f1322721ce8a92621e11916c132b39591fc67a2a5b80b81e459c3c87f05c9916e4d819c3290a1fc0c61c8751cc0e4551751195bc9127c026da732e2392751c7393e2ea4c9665d8a383984d847454a383e0790feba8398999364f8b72ec01fc635ed6745488b1653846c13e9293326c93a2a1268c95e2689c9331194541fcb708a93239c930495152844ad1933c21e49ca6a3206794e8c92551449c928535270b8abe92ace266aca2a12513724aa293f45499a42be8fa2a2058a56a880da66ac851d6d4949392312b2a213e588c884dd472664f85d8a74e44d093a920a1a8eb39595e4a88ba1764cc149544b314e5881649b3222920dede9a717429d3933c5f0cf04f08f2862d9622a22c4b71f404312658aa26ba1e153524a18978ea1620c6a484ad4b28aac94d2ec0b31cc9f13209b27c012b39325d867c26c2d0751f47f2c54715915954d3346c0572dd4d03a98b0ae9d96221e4ac256ac94d5bccf19109597633d4f0a719e2e824c4c94e33c05447510a11b1a0991d5450b4268fe050b0a3aaae3980feb6ace5346345342da1ea49360b32c433d871f54746430a9d8232ab8bab6891a9213758cb7817d0f5cc48c4cc1e976a496d60c0b195370458d916d4084655345057d0b12d602f94126549272b1957011c991142dc5104f8a22646509913e3c8578b2a697d0b421e6785b85b88a15e1ca9a1e85b82ed5749c21e5b8b150c29a1b85b8be1cd4f14d4645d5d44ec9f84cd8f2a6a780635b4b72322e843c9fa32a6a92034c4167c7f26692ab229a54c53c53c1308c2653b26e1275d450c9911b0baa4b3e1aeab817d7504d8b133c1741693ea483f86303f02383f0a45d147282269361f49943d674552d
private lemma k_H1_171 : ClosedState 0 238 (0xb4008000000004000000000000000000, 0x4048075441544440400000000000000000) := k 8 14 0x32c08787a17627d4732c0651fc5507a67a5a4280aa544b102a9325d9965482864e403a9e8634acb743c43c2ac3b11b27a4753928a5d843c23ab78765d81369589ba3a32caf0c8a1e14b3228d88d9115d54d06309b264678da13e1366d426441d8d10729edaaea0722a89a0ab0fc43c91a7a09926c1549f1562883f826c55b1a128eadca3a5da723c85d93511115e04457d1354d2ed452140698e24489999e5781fd1b07f49c4e44e4890a091224d2704f89743c91a3a9e89c91b09f0431fd275d4b703394929e8d85054949c46c1415354949c13e2a6daa9253c8ea66ba84ccc889226614734c8e923266e38ce0fe2da49c6d123214934f4bb151123050d510a21e8a1154284614f4b1454d1
private lemma k_H1_172 : ClosedState 0 238 (0x4000b0008010000004000000000000000000, 0x404c074440444440400000000000000000) := k 8 14 0x5c82ec3b8365b84cc35d5f2dc1161c52332c871331a208b50c3f99667865818c0c63c96e44849d432665c848d430cf18ccb2142e4bb0349a235c8b2ac4dc048873615632429b93355430a3b818c910f244a9205f18c458388871565d80fc630ee2a64cd1108b0be7396e127424b14f4a7137090a66aa85d8ab0389562dc911391e41761fd2727a4285b833d0f24e588eea485251b0a9a9e9e8a9a6e031953242a694553c9ea66888938b739c9b09b1270af94e32d3d1a426e48c3f0bb0a89491a58318ca69721120111ad3d099899b0a0ca2666b83c9369e8c624e26e4cd8507f0691ae53824e31b124da7a1fabe5b8448a193318c0452dc8935c65956518196588f61220d326c659762e5830d797613d32c4d8a309ba461a4b960c6309ba9212746c358c60d14cc939761374cc9397226652484982a68358538b12445d8852ac9f
private lemma k_H1_173 : ClosedState 0 238 (0x40000000b0008010000004000000000000000000, 0x40404c074440444440400000000000000000) := k 8 14 0x1168588e10a22cac89293350c938c627210aa890b06c94e345270a14cc12250a4a3886590b0cb033a16464911162380a24888b29c6b8d118c46405c910a724e46403f29c658c621dad0b4711b40892664949b196428ce84fc730c601f84a0b5bd3a24d8ce0692224d8f24889a0e712407f36449122538214489361c46901cc7f0d921c490572144249127c10b1e292a12222284911d44842227889209b0b448c635c719c7907f0d91ce4d8cb142ac8564792440a7565274244d0750fe1c456424e06a02538919960712acd11b40a15cc29c558a11cc284889223a829c631472449f05358d29c870f4bb1211e206c8fe538a156422c911594243c40825c4d91e2ac819692916488ac8dc848aea565254245d08b02d344848da588424850518d209129c1749b18c1dd8f0a4a4eb385589b0a70f416242891175890fc0a3162429ae2845642c6b597548c2be91a4a465491334444cce71acb7
private lemma k_H1_174 : ClosedState 0 238 (0xb0008010000004000000000000000000, 0x400040404c074440444440400000000000000000) := k 9 18 0xee07716c9b0465632a6319331ec1ec658ea0f64094e09290f4842eabda664d84f8a134c04f8c6d4a92042b2e4da4a939761331dc4cc214465673449f0390911a403950c9b85a20412440aca428e726c07219d4f19e29e5d94213635c1a450922124a72dc10a2444700f6baa664648536c10e2048534c0822f83c8ce0a49251e45f0c187e1061d46319c6904186b12403e20c328aa364670652140cc7f21c0630ca4287f21c812ec4dc19e1225da6649d752b25b85d4d11361395d4149564b2a6634c9b0698c6659760224631547f0888fe2ec912e49f08c9960911449f08f2e40d21d4830570ea3f89f2ec08553d3327213946c9bace564b72841125540cb0a42d0679422aab211b33c449724283593309296e4dccf043a6644899846d73524d92440722dca11a25d95603d89f304559360319b29985da422b292b2e073136ac8399228c94e2681423882e9a2a4852422c3ba725895900ba16b0258aea9189d82ac29555210350aa85d0d53b0e28c81d41a4cf23c2e62b8909ae518518658a11fc9f05093e0c60e63f94e1722323487528cbb00fca491223819960c29d974cc93a863189f91b0a4a3693a325580d35e49091972c6b0b89220a153d751432829393946cb75346d
private lemma k_H1_175 : ClosedState 0 238 (0x4000b0008001000004000000000000000000, 0x404c074450444440400000000000000000) := k 8 12 0x3db2e28a4b49b40424e578514b7172b39a204d8b114ec0824d335650104996e68a862464dc2be5c40fac8ab25153325a808079645110879769caea68a9e1260b6658809111812e2ab86da8a2d61914445c54f5ecaba429b857849aea0fe09307c9b144136c18a79535d46dae20a687e5b8db09309315e4d8d31842ca39d1b29a3eab21752aea7829c77136a68b2aa690a6604c89a5c8d706996632c0e44f8c196632d4f14c286544a71ae3b8808a98d35c45bcc380e811892205813b68793696aaa2ae48c2cc24ec28fe96826ebd95f1444b44e5b533d9109309318c19e9c92711409307c40a72286938a211b26c02d104790a19622da1e55d2d10f09b4dd5559c4b434c43ca292d26d37020b22939b604da8e93823631ada49d2d56549
private lemma k_H1_176 : ClosedState 0 238 (0x400000b000a001000004000000000000000000, 0x40404c074450444440400000000000000000) := k 7 11 0x1492aa6c9360330a62e83644712e2c815311c458ea3983995e6596205926c14c9f15e5c81844ba1e11143c26d391640b44c93e0269a6aa8b5a323a826d550d313692829ac58fe8cb6e0ca1191191844ba8e445830c29671d41d43f93e28e0448096224d3b07f1364e54d03288e26c9904cb3
private lemma k_H1_177 : ClosedState 0 238 (0x8000000400000b0008001000004000000000000000000, 0x40404c076450444440400000000000000000) := k 8 14 0x8d861cb1a9a4e41dc53d1b276e198f08c2c69daea011a32e195314d53c8584f840b0e9d861c9b4dc1304d8494d35bd3b1874ddb7024c416144d8a490904d8ca1687d5c46782e459a7633c059882c28ca09a4d85a1550b20cb5c4731ae588b717414e3b8164b114e4d8fa09826c5ca760ca14e4da6e49db767c1665883d96e21616e9b8b60cb2c40d626942162598588269422cc1302cd890a440b6e3f8588b3125570678b15d42d65349b02c93667867962a48292169361663e811cb32e40b41049b07f0ce3e8698b32e41302181f29c1423e8eedb932878132d48a19275cca7a92554d9
private lemma k_H1_178 : ClosedState 0 238 (0x400000b0008001000004000000000000000000, 0x80000000040404c076450444440400000000000000000) := k 9 16 0x4ec4656d07f292848ba00cc5917434c750a29d83784db7a678fa0b716c10c4787f0711a69d89917c42c4b90105547f1749f04e56d0b4bb26c0b2554a48fa65b060cb07f07534ca104b8b24d8a733c1914642e658d4724e27a9a127266a681fd1909753d3b63c0b4175490d35557127e4f8b982985a02c8598ea33c5d07a69aaa46433d492c4232a6853d4d0bb33d492a6136b896eac81441bc4999e265810015b4644d0824ccf132c084641c88c8ea6789f16eac8320011d42881d4a115e678194512dc0a19b94cd01232a6875264b90498ea10b5bc93842c610b2c69571fc6ca1206f26c1eca70650632ec5789294f2323a82e45d8fe4cc5127c1ec4247f09d93e3881fc411d407e3280263f8ca3d87104507f1042c8ea1282c82c8ea0c8852c407232826d591e418c712dc08b10a329720475cc5349b524a78a696d464990b418caa829c8093200e9623f9e22089f81447f52414f27d3b292b680a104d875e470426d55232b68822721a69d81fd0b24ea4a1200826c35cb116669853a862a656443c16c20a66d4829c770f6b98318996146e54f52443d192020c84645102da920c843c34d3360441091aaa8490a2e82ccb11421661622ddc90b119edbac607124c3997613f42c5cd2304b8ea9d8b61110a133c276104b15645f04f8ea214b943c0b434c1bc132e5330f575
private lemma k_H1_179 : ClosedState 0 238 (0xb0008001000004000000000000000000, 0x4040404c074450444440400000000000000000) := k 9 18 0x1210ce09714e338d755449c2dc678ce0c66b88a2425881428793919c2c4919ae2e814c2c59d286388599a605389a9f82c5234ec14e11d25236a390f46406f564cf132508ea07b2cc5380feaf96e1f89991933c07f174b70b314e31819d4fc85a4ab399e2289f90b23220214242d25266ac819f5545b1a6af971069b2e0d716d5556417449d5f59cb71b62884e5b90a705926d5f0999256e426e29848936166538d757c3f09b14e679621272668088088893343d5510f202a882663ba02345392657d088a7206704c82e538af26d3f0a7a7e4ed010488498538ee1ec5107abe84c8b728409b14420aea0b75d46d92207aacaaa15e173245750c59ab216a795556549050c1941d05b826d4981245753453309997129250c15e4f8b759c6d9a29384883126458740487a762029f827c879261423a82dc6529d2746458c0fe0816359d2dc4ca7224e4e55946c18c664495491014cc9f09b119072174a111929ccf01ec774cc0a61ac31eeb8cbb6a6ac174cd4f127464b710b084a7e42d73173053d8d15b05cb71329ca360a102326d254642ec0d93457f21e4f8bf96e93ace13614202155560c9703c93e1dc6b2dc39d5353cb988082925ec1d6f49117d143504b93448c850543035a1e8c84cb2e93aea14f54c9985c8358630e4644aca4a5049f0998ccaea634b92da4c824a5549f1ceb9814ec48821551924d2109b05327c4cc939192bc26cb336c4d0154a10af1d44648133c04b83aa789b4cc9c9272dc0a133c5ba4a0b74e51b09949d670a7899aaa4649914515524a9996e90849d19055136578578b32e4db1f54d
private lemma k_H1_180 : ClosedState 0 238 (0xb0009000000004000000000000000000, 0x404c074451444440400000000000000000) := k 8 14 0x25a48413e68851875265350750de10b26c4f5352366880832022aa7a9a94267809a9a91b3445080e53d026a6a46cd11326595607a0594f403ea5a4856d1d448aaa4d89e9420651fc2729092d42c4d429e3f88b4b54912302e83d15438a6a9e996046dbd55446d6d1f414324e1e93e9e9a25889e90b043aaa046c3d21d494d46502484116c4f46535c21caa89e89eb62369360135cc3180c6b5a7a93857c411fc2aab6827aa98c625a10121ea99334f4831341540229e8d2369362465544f53532c9904b53553c53c49d2d0535354904ca9a55c292ba94d4d4074ab852436aea9a8e221e49c7f4f4a111b0998f226a49d6753453c9f853427c6707309d6b2ae9385244d9452453313948d3d344bb
private lemma k_H1_181 : ClosedState 0 238 (0xb0008000100004004000000000000000, 0x404c075451444440400000000000000000) := k 7 11 0x22c1fc9f0852ac10ac885881c8b12141854d564b399e1620972dd4d34c4d40ce428af33c08e0281b4af1426785796269ae606913f0a650a860ae59842d7d127534264484af12e2382dd4d132a79a68c84ccaf08b1225581347f15e4f816e4195e08d9963f8af27c2bcab59c2a2be91d2c4d1
private lemma k_H1_182 : ClosedState 0 238 (0x4000b0008000100004000000000000000000, 0x404c075451444440404000000000000000) := k 7 12 0x18c4284457943c4d4a6a5a0d32b20671b41e22699e88af234533031aa217318c878aba469a80a2b28248678c280af217912435a535792da30aa29688550c11112579179222b689081a4f11211b4490c20968cf1a224a221e290aca9a896a9a9b853c3199615143c46d4329a968a9828d790cf16e88ac6111212c4aae2f690a6e14d2a6578428af56419e57a4299aaa15132c392c19a12c69b89b82bc91145910a7887959215b1099189215514b549
private lemma k_H1_183 : ClosedState 0 238 (0x400000b0008000100004000000004000000000, 0x40404c075451444440404000000000000000) := k 8 15 0x8726455810c990721362dc7f10b2ec5799e0a0936284870ce04db1a3684d8b343c9916e6983d842956284d70750751fc5780c65d90e4c8429561655cc5249b23204b8fe0ea75a360da9f93353c53ca191932c236808429760d99e04214721c3514f21431aa384d86753551c8705d90e51c292a090169c471964c81944284c869185012dcd304f8ca6baea0af27c1640364daaa09b2ed4f232678449aeac81323f8af11c10a5cc652326581321643a9361944734cdb
private lemma k_H1_184 : ClosedState 0 238 (0x400000b0008000100004000000000000000000, 0x40404c075451444440404000004000000000) := k 9 15 0x264624610caa3a324444641326588550c2c6a3a6ea88a7892a8e4fd5917910150c92a8213e50410a3586f2ac32c5db0619634d3b037a3209f32c33c5318434c8914422c27c7f0d8b12086072378aa1248513716e8896201fa2228e202a890a184cf00cb120b16245534c815940c218c7f049035202308379126982bc6110a67833c659061a633c852ec1422a84289202ba82658c21c82324c8b734c1fc44919154248a20308852dc2028c9b6698544550c267902a680a134d79028e928fe645652b28c8a0985222a89e207f0b60a6579a616246c3328c8fe28c579960ca6b8c23a82c456421e3fa920fe22d7953c29e3f84c88da8231a860bb15eb9a16075132788b1464cb01e90e1d428c0fe4d8af146b380d421c165a711c9b232ba932050a9a4196e28653421c1b03d83a86769c9b11cdb34c12e4284c90e069a4a50d6510b32c530a3a760d223829a1fd99595431068c81645d9a60d21d45daca4d82145e43ad8106418d4fd0118575026c872eca3ab20bb4fd6753ccf053c9f10426a809090449462ed79292b3844489564d71b404d4f12a2288288724f8ba87f11911c9908c8b60a88fe598bb194b1041ac6214519566581371fc4b88e3d8808b385d89e22d8316d69c870a784d88e13633a8e49c08e19c6f0bb15e43ace0471fc578788a39620276356721d8326408121436a1e26a29a4d485404b707507526c2bc10a408b106c53405594db34c2ce099072204012a2c08ca10654469055a0224869955286106a78348cb4642ecb3811d0f0694cd811942ca418bb26c5506b07226411c658856040e44c84d8af0af19c564b3976c080209951c878418596040040d24d8b151db11246d00f5551d41941d55528e418328348cb1b41324188b154bb3c4cf0858f119453c10a0be519562c44f91213e20ace0852255935c2d
private lemma k_H1_185 : ClosedState 0 238 (0xb0008000100004000000000000000000, 0x4040404c075451444440404000000000000000) := k 9 18 0xc205748c1e962069ab23a94202eccb1aea789b4d48da221622424647501d4cf1764d832c67a768caca1834eca1ab29284848cafa2323a832806353dd9605194d44d54926443c07a68a660bb344658c62020af4046704cdb119cbb34c32c5d94606f08526ccf089085196318870808d63d9561a226e1f853ccf1ae428af2dc0a3224cb1764f87210e3444cc1364c9a635c32c888d142c6b0d10a332c508fe0fe13e2653524e5d8a2080a824182bc42a82218458ae149202249212ec26c4b83448340461121232448d20d14644d49091156426646d555e424eba921504755340f11429a94926418d11068a4e4d40514d493afa0d149d1960c2ac0de26cd12142ab220510428aa04049934c6ba1e4fd4f28419e32d4310134d194d414706c5942cc4713e32834d4726d730bc9562f2444cf05b8cf284d353c292a09a29985243194334469a4eba82fa288e087053f404a48678d3645190bcb2250a6a13e2ec69a4e08c9a234d3546d67014314ca14d41492854f4cccf0b69194d4cb1aeac8266a791933c264d30ab35d215344d
private lemma k_H1_186 : ClosedState 0 238 (0xb0008000010004000000000000000000, 0x404c075451544440400000000000000000) := k 9 17 0x2460191fc9f036d991d46b8c221648c04e3f93e04fada2daa78b283d555392a2de82bc3993e0e66b8c22aa266de90abe80f55513b23603d48c8caaa176a4ada368a8848d392a22a80aa7593e196cc8c20ea1ae3e80e6cf8919d64f8d71540b75c52323236ada26a84a7a26a29e123074655b41453d0cb202091ada9c85a26a29e2a6b286ba7a9c8a229e6c43d1545aca98346ce87a17633a1eada9c8da050d5143d3d1634dc1763685799d5c53355416c0e83d01e92632c5109997613e13e658af1444443d155914740730fa9d93e10a24408b1b41ea7a4b51913d0b8a7a9092d04fa5a048aae2b2a891e4fd3d4d40530cc599228c8aa04face968485552d69e8a3a3201629c4f85c43d0da4b53b091ae23a8ca1162862189e91924c510510b3554478b61094f435c6d13d1f4a11fc4dc1b41f446c871fc5793e07f4f47523a6999607d4f40dc0412cc7f5551d07d0658af5551d1644645655507d4f4196aaa3a3a807e4d8e62cc9133c2844d84b49e90e07309319424c5121c5505b055039a5a8590f51c21d2311ccb046c9f996439a60d31369f82aa46266879ae5d85088e8509760664899e2661440ee9992321cd72dcf1
private lemma k_H1_187 : ClosedState 0 238 (0xb0008000000004000000000000000000, 0x404c075451554440400000000000000000) := k 9 17 0x4649f82d8672360aa4486b27c0f43580aba8a2da7a1b43d0351e475264534475552320f24d44cd1d2326d88582444cc4fc6f1322a90b58d3513513326a9ba3a4653d05253b0378aa2a623a6e9a89da32b399e0e61634d499a6e1194d4998ce091ac64384d4714dc0e40ce0e42108588e1c43506b1ec7509a8ce6788d912489965580ca9a93303b18446c910a7b1a4d403f01c25ca49436f4914cc9389a31a0076053308349c6d53424c29a9989990f4e54f14d0af10d554741f48d84f828abf96327c48a9a2868ea4e29a0522045f464481134204b68c4afa3ea6a0771265787f4753701eafa14d56c1221faa611d5254346d3959c29a55408965cd1a9a5d5bd4cc49c1f5330a9a6626e91a7205d49c99aea5ad4904cc8326455835c931390cf04cea9060a10c619e0986d20c3d8aa11d4cc938d6cf820c7f11626e4ccaf03595e55b122864dc9992eab849c8ea6e1711711f54d1715d533246738a989c9634dc0b1906a7a1e9a8a494d14f0af94f6447947414257a8a99a229e96e0a68a49322ac6708eaa656cb746c534232a691d514a0a4e093a36a488d89391b5244fd4f04654546c8586354949c4d5353512713526624410408da72c08824247909ca024889a0b76042dc55a4e4e46d53451c1969a83c8614550f288a66a7a3aba8ba80946710e1875349c8921cd4911d10e8883684392324e8e810e2a86d16c69a8a5780b8918a4a6ab694211142c2bd190578a11445d4690baa4e4c8aa0ce0da438e226617c632ac43c48caf03c86a0671e469049c6b1e449c551441d0630b68f22846905b5471e40d4911d41e45113416c06b1122aa3a288a11742ea5352709fa6a2e693a8e1e93e21e21c57815c7f2845599e0aa20218f2bc2be3ca228e9454cc29255d6749c6144893948cb74f4bb
private theorem closed_H1 : ClosedState 0 238 (0xb0008000000004000000000000000000, 0x48074000000000400000000000000000) :=
  (br 78 (br 86 (br 146 k_H1_0 (br 150 k_H1_1 (br 152 k_H1_2 (br 154 k_H1_3 k_H1_4)))) (br 90 (br 100 k_H1_5 (br 108 k_H1_6 (br 104 k_H1_7 k_H1_8))) (br 94 (br 28 (br 49 k_H1_9 (br 56 k_H1_10 k_H1_11)) (br 35 k_H1_12 (br 42 k_H1_13 (br 49 k_H1_14 (br 56 k_H1_15 k_H1_16))))) (br 102 (br 100 k_H1_17 (br 92 k_H1_18 (br 96 k_H1_19 k_H1_20))) (br 134 k_H1_21 (br 106 (br 89 k_H1_22 k_H1_23) (br 122 k_H1_24 (br 138 (br 96 k_H1_25 (br 92 k_H1_26 k_H1_27)) (br 84 k_H1_28 (br 88 k_H1_29 k_H1_30)))))))))) (br 82 (br 88 (br 58 k_H1_31 k_H1_32) (br 73 (br 89 k_H1_33 (br 94 k_H1_34 (br 93 k_H1_35 k_H1_36))) (br 83 (br 89 k_H1_37 (br 49 (br 91 k_H1_38 (br 94 k_H1_39 k_H1_40)) k_H1_41)) (br 93 (br 106 k_H1_42 (br 105 k_H1_43 k_H1_44)) (br 108 k_H1_45 (br 128 k_H1_46 (br 133 k_H1_47 k_H1_48))))))) (br 86 (br 73 (br 40 k_H1_49 (br 50 k_H1_50 (br 55 k_H1_51 (br 65 k_H1_52 (br 85 k_H1_53 k_H1_54))))) (br 83 (br 81 k_H1_55 (br 49 (br 109 k_H1_56 (br 77 k_H1_57 (br 69 k_H1_58 (br 85 k_H1_59 k_H1_60)))) k_H1_61)) (br 88 (br 122 k_H1_62 (br 94 k_H1_63 k_H1_64)) (br 93 (br 96 k_H1_65 (br 101 k_H1_66 (br 106 k_H1_67 (br 107 k_H1_68 k_H1_69)))) (br 103 (br 71 k_H1_70 (br 75 k_H1_71 (br 85 k_H1_72 (br 91 k_H1_73 k_H1_74)))) (br 108 (br 96 k_H1_75 (br 94 k_H1_76 k_H1_77)) (br 128 k_H1_78 (br 133 k_H1_79 k_H1_80)))))))) (br 90 (br 102 (br 116 k_H1_81 (br 92 k_H1_82 (br 101 k_H1_83 k_H1_84))) (br 122 (br 105 k_H1_85 (br 109 k_H1_86 k_H1_87)) (br 134 k_H1_88 (br 138 (br 128 k_H1_89 (br 104 k_H1_90 k_H1_91)) (br 142 (br 128 k_H1_92 (br 103 k_H1_93 k_H1_94)) (br 150 (br 108 k_H1_95 k_H1_96) k_H1_97)))))) (br 94 (br 28 (br 49 (br 83 k_H1_98 k_H1_99) (br 56 (br 88 k_H1_100 (br 165 k_H1_101 k_H1_102)) (br 91 k_H1_103 (br 105 k_H1_104 (br 133 k_H1_105 k_H1_106))))) (br 35 (br 108 k_H1_107 (br 83 k_H1_108 (br 88 k_H1_109 k_H1_110))) (br 42 (br 108 k_H1_111 (br 73 k_H1_112 (br 88 k_H1_113 k_H1_114))) (br 49 (br 75 k_H1_115 (br 76 k_H1_116 (br 79 k_H1_117 (br 81 k_H1_118 (br 83 k_H1_119 k_H1_120))))) (br 56 (br 91 k_H1_121 (br 105 k_H1_122 (br 133 k_H1_123 (br 140 k_H1_124 (br 147 k_H1_125 (br 161 k_H1_126 (br 175 k_H1_127 (br 189 k_H1_128 k_H1_129)))))))) (br 91 (br 53 k_H1_130 k_H1_131) (br 103 k_H1_132 k_H1_133))))))) (br 102 (br 92 (br 103 k_H1_134 k_H1_135) (br 84 k_H1_136 (br 96 k_H1_137 (br 87 (br 115 k_H1_138 k_H1_139) (br 89 k_H1_140 (br 91 (br 75 k_H1_141 k_H1_142) k_H1_143)))))) (br 106 (br 84 (br 158 k_H1_144 k_H1_145) (br 92 k_H1_146 (br 89 k_H1_147 (br 91 (br 79 k_H1_148 (br 75 k_H1_149 k_H1_150)) (br 93 (br 83 k_H1_151 (br 81 k_H1_152 (br 77 k_H1_153 k_H1_154))) k_H1_155))))) (br 134 (br 92 (br 103 k_H1_156 k_H1_157) (br 96 (br 109 k_H1_158 (br 151 k_H1_159 (br 165 k_H1_160 (br 179 k_H1_161 (br 79 k_H1_162 k_H1_163))))) (br 100 k_H1_164 k_H1_165))) (br 122 (br 92 k_H1_166 (br 108 k_H1_167 (br 96 (br 54 k_H1_168 (br 142 k_H1_169 k_H1_170)) k_H1_171))) (br 100 (br 142 k_H1_172 (br 158 k_H1_173 k_H1_174)) (br 96 (br 142 k_H1_175 (br 150 (br 109 k_H1_176 (br 179 k_H1_177 k_H1_178)) k_H1_179)) (br 108 k_H1_180 (br 92 (br 62 k_H1_181 (br 142 k_H1_182 (br 150 (br 38 k_H1_183 k_H1_184) k_H1_185))) (br 88 k_H1_186 k_H1_187))))))))))))))


theorem result : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1.H1 := by
  intro c hcent he0 he1 havoid
  obtain ⟨hl, hr, hne, hwb⟩ := hcent
  refine use_word [(114, false), (123, false), (110, false), (127, true), (111, true), (126, false), (112, false), (125, true), (113, false), (124, true), (70, false), (74, true)] closed_H1 (by decide +kernel) (by decide +kernel) havoid ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  exacts [hl, hr, hwb 0 (by decide), (bool_ne_eq_not (hne 0 (by decide))).trans (by rw [hwb 0 (by decide)]; rfl), hwb 1 (by decide), (bool_ne_eq_not (hne 1 (by decide))).trans (by rw [hwb 1 (by decide)]; rfl), hwb 2 (by decide), (bool_ne_eq_not (hne 2 (by decide))).trans (by rw [hwb 2 (by decide)]; rfl), hwb 3 (by decide), (bool_ne_eq_not (hne 3 (by decide))).trans (by rw [hwb 3 (by decide)]; rfl), he0, he1]

end OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1.H1 :=
  OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1.result
