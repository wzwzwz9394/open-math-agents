import OMAReductions.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @GusEllerm

/-!
Lane-parallel unit propagation branching certificate (`reject3`) for
`Green14.W_3_16.R2.H3.R3.H2.R1.H3.R1.H3.R1.H4.R1.H4.R1.H3` (i=4, w=2, extras=[(70, False), (74, False), (78, False), (82, False), (86, True)]).
-/

namespace OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H3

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

private lemma k_H3_0 : ClosedState 0 238 (0xb0008000004008008000000100000200, 0x48074000000444400000000000000000) := k 7 13 0x6917216a67829e9990720c4d8b331c33c2ac4d98e07124c4c84c9626684f89b1565c81a19a16e418b302cd2b2668690b20e9c81373347aa6a4352b25287859a2a03487518c2a4b30b2668668b133c2c4b91431435941ac2cd6f2ae9998e9688619f2de668188b32c424650cc7093156668589663985b85049916e6684d45b99a2c4ab166b182dca18761724189b52c0752cccd28d0903b0590c6558b30ab26cc1
private lemma k_H3_1 : ClosedState 0 238 (0xb0008000004000008000000900000200, 0x4807400000044c400000000000000000) := k 8 14 0x752ec1271d44301d443106af821a4e959560652ac2b9660304ab4b4324559b2348559ce0b9204182998b32ac8526c2cc19441a520d205520c32c654a4090739361960d43886920c7506702c4331062a8650ce3a8810965593e2460cb13623c753241b41947527c2ec0aa12ccd364739564581945d0d520419c398096358e62cc812ac9108f0861b209c33407131c1b22a9163a88148c4302a8590668e227ac618e918e655869c1563a86b1544339c13c0551cc358fa0aa13e2b8e211618e12d154710d64f8ba0c813c34956218cf20c99
private lemma k_H3_2 : ClosedState 0 238 (0xb0008000004000008004000100000200, 0x4807400000044c400000000800000000) := k 9 20 0x8a558cf084a0e23c1b58f12619820c4d04f832498cf0ec182244ab03685e49822d0918e0a7106558cf4847489a17208b20448a1212222cc717423c458931640b91b439154630679020465884293e01b0ec4181d88350c102488a357c33d0b0940c623c518931a424c911ae18833c4f9022c44987a01b19e588aa2b8484cf02c535242bc9b21b21365c8d14a404215c3a96212666a2a0f12c42c4d94f4554e08318da107704cf0450d43346a8658b91b424ccf0450d5090341432a6ba9624bc474e946c2ac3a82b92127cc1010a1d8932c4571544f01f4690631464095606b8da1f46304f2ac9f051902174b11ac0cc334931063384d84d99e08f11427823c430ce0ce2284f1d420c3048f18cab09ea860d225a4944d0691741b42b8aa858305214545393e0570ba4f88f057214b106689f0669622a866916ba8354bb196050ca0aba534a3156218b333419ccf4b41b2908e946c9305c91619a3a56304297209e0762cc930a323c2ac8b33431c6a9369686784d88b2e434a3640aca1361366782ecd52040325d8cd0cb1767380386733c93060a5a43410618d431468089327c15432d092721822023e84297210b4a4d74b424ccd2c54b0979aa33c2040326a8cf24c364679565d86a86899e5984f93d07516a9085589f3a4c70c7093364689629884d89f09b04da2a404a318e27ce703546926c1d48b36410d42c5493e08118c8b32c0d14e4a693d454305251aa5099210609b1065a84d862648d504199e13620cc91a404e18c4306333c8104d98e2cc07110c3389a164278ea03f134278592041d43e89111620c632ac4042cc4d0670676b4dc85a8f145417265a162e828d1513c9f060a0e0ae27c40a122868d83a86c8ba1662b80e51b1651502ba7a6682782454332d1d2c42d
private lemma k_H3_3 : ClosedState 0 238 (0xb0008000004000028000000100000200, 0x4807400000044c400004000800000000) := k 9 16 0x620a70ec1893212623c174748620d6279a20199563a818e2b8ea1ac9902a8ea5c916033134a900b82f0464982ed2119a2685d01c83f06307e3a8aa2022ec5d07516e2981c83f13cb909b09f1540ea1084513c299420ab24c4f8e203f134114278c6548da0720cb1b43481f9322445d04981c93e3686b13c23c0f4859321321a445011e1783f1749915423c8d83488a1322e805e0fc5d2645541c26426411eac8d22284c44c45d2645506d13227a463182e49f14c350174175af534b703883927c5ba520338ae3e82a827d2d15c7104513e18e13e968b515402315c9f116858ba4c84f8d506d13e5081aa638b927c498e213e22c021a5a2b9160b94849f1540622b83f174991d41ac1c4116218ea27c498aa0c71d40dc6d0d6279560c8358e907509b25608f19c4d1a45c8da0d21564884892631802e51d20ebaa423354f4ccc733c0172847503984f8aa3a86a8e22b8142a694f2d40ea5a8a913469091174b3
private lemma k_H3_4 : ClosedState 0 238 (0xb0008000004100008000000100000200, 0x4807400000044c420004000800000000) := k 7 15 0x22c3245b89a045364649969e824c0058da164934947a9560e624a1ea499151a49f30415633c751326c81a4cf09b1168a9929080c727c4c8fa3d4550b202783f1d4550ae07514c1f43a8aa164190ab9a2598e604dada0cf3656145432d251b42ac3e83987635962090a2a354c90bb49425a588d91926594608d8767a81a44d4b4e9
private lemma k_H3_5 : ClosedState 0 238 (0xb0008000004000008000000100000200, 0x4807400000054c420004000800000000) := k 9 22 0x23c1094ec691ce4d81d4d922c0d23188108a05191e739160458ea2051523a4d82a93e148478659161e82dc931660608a90ec9312226833c648ea24c8f04d073154202ba8ba4d84c81329699a2e48f02e5211d24f8c90c72649b05b8d23047d0678ea13e408c114c290b7080a5a3050d23a2ce4dc59ca7a361968591d17419e498b305ba365da4208589a4b49304789133cb33341aa9685528c1502446305d58c5507a93548474a361e96a19626a42ccd08684c8b11540c8ea18e064713645949398209610c3981f801b3345c87608d3504c8850ec5c8863a87315431c1ea4099a021443204cd2e4688d626a1ac246908cd29c6301d99a1ac675544d418c8790b5644940913046ca4228d594e44741f4cd04989f59521146a683d45c8d948409a23d7525a66a9e5a89e9330aba1605cb223aa4e96865a4a7883a89d8d232cc90c905382a4b435021a6a12d43c85ab226a0b28d21646d102245594e409e0c60b236af21c813c6d1341b4d953412c3180e4b910236859554b505c8cd054968182a696a4b5270488990555f16e7a80bb22c2c46d0ce4987e0910e4648c62a81604796235809c4d0730851962783989a358398b24083e84781168391b3d44d0b2408c918c14e4f80b22184b4d43508f0e913c172a68b24288d96a3487a02192623c690408694cc6b01143b1b459823c598861cc7513e2a8488a70668a357c8f18c0ecc182444f88f1ac26c498d208f484358ce998358e6258660861260cc218d219c0cc0d11c45c8b11d4430e62a808413902114256428f50478712147aad22d4690451544f093099ad21a2678431a44b0cb0b194e2683353524e478c606084999a218da19c0b31c4588ea0663387315420411e1b8d21544f068840a423346712c32c0d23688123c3047d18d650748fa03319c066478c62a824c690661963180da1582718c671340e21d83488d89a26c9313db30669b232cc90a4ab
private lemma k_H3_6 : ClosedState 0 238 (0xb0008000004000008000008000000240, 0x48074000000444400000000100000000) := k 9 17 0x1726583e8016a9ada5d9b22666a854c2987326c1d2908cd24c6341b4379264c99e0461366fc5d8e60335271ac47b7e1365d94611e3184e0cd1aa9e85488511eab83a5c153caa9660da1721c81494204b2e4810d41314340b152c6d19abc9b204c962668c9095927434969b29e818ec88d14f44f5410c90128392c4518da132668d94dc0bb204324a128c494b148c27c19a3558f30e398172939356fca34ed1508690a0c71768691536428cb94a509023c273245c8d10d11923546d0349aa2e4a90126978da33c691366ca360b32ac5d818c298ca11c49cab1664f8102a98e62cc9b0cf03e87626c6f0371365592600a5c51a426cab19e325210678ab4b4e9284c10c90c70731d42cc6f2841565884286d1a408c5189c8054270da8a8349b2558b31c42cc26e939565093e0869421c4c905ca7604e35c590bb2cc6f13b0d24f84b26c1820da588b20b209a1dc6d0ea34832d211462c4a124c1aa4983a8572c40b30dc23a4e26628ce72ac8f032dbf176398630bb0bb16a32c730d524c0211343f05e318da06f16a3999e03986b12c378b21a9322a83282a563212648739560ab1640ea5985986096a3b8d21623e82dc771562592601722aaae5ad2763c1543e9460ea5991e04288e3246903043f194559020ee4993619e010d055331d4cc8aa0b4cd0471a45c956063a6a464ab32c2ac9b26443
private lemma k_H3_7 : ClosedState 0 238 (0xb0008000004000008000008200000200, 0x48074000000444400000000100000040) := k 8 14 0x1960108251d4470961021699a13720233d330c6348998832e4ab065064902264c716605d0aa3288333c2585ad2708131c139564d81dc6906916450c0b23b99e2ac5b8da0170ba3489b2040b21a46d1321b21b26783e837b32668d54b42cc5ba3615660b2605a88333c598ee04182a194cb39c7500a8650de3484b2a493017257cb5a4ec79560470723a87d2cc8f0830390d23681090a10a26c7102156b08359c10a20d6b08359d6533450c599969685c8214c9172c1866a468488a80695a51532432c205692c48558ca3
private lemma k_H3_8 : ClosedState 0 238 (0x2000000000000b0008000004000008000048000000200, 0x48074000000444400000000300000040) := k 6 14 0xd6688648a128c0712ac9933428422a0ab1668a9822e4454c91c42ac3927c2dc910399564c96206f10a518b74041ea4285b922264cf
private lemma k_H3_9 : ClosedState 0 238 (0xb0008000004000008000048000000200, 0x200000000000048074000000444400000000300000040) := k 9 19 0x25841942106488244770c6498348592641a40047890a2423883445a8d216a1a2998ee1c491020ccd4e4752cc60c1cca10470b356c2cd8327c16a34871069096429360ab1d48f02b8e607e3193213823d33067a6649cb50a119a07258a2a1a235453c24c4180211e20d0f334404b54e41726784199235d21094a1e02c54343c9da6a4a5150cb192909b23682c86904f9622023446908f1646d0210198420a46d026cc91a28a8b51a41a4752840d132c5c8b727c0fc1793638839815c7304d24c6d038906689320c8508258932440de8085916208a8cd604011e2428359221c83786b0238de0fc318da244990368418470a4991222e86a0a59621b213e588da0e63a885084106378418c60de0de508fa1423c46d01d8ae0de2e81d8ea0cb1cc0deb69752ce63c931b406f5e45d0831d4c706409403f0de2686b0d4228da109321b21b2bc86ca5607305baf2639320b920c6593e05e4d8321625985c811c9f132df84e38826c0ca98b264980d49b126378558930cd1aa478851d408f41c9993d4c44b1641968085916219e2c45b8fa1423a81422c581004850e406d1bc3280218e0cf19a00b0204d08e0f4990da215210843340e60c9b22e4710d5284694b412d172a984ad550c954d3909b126a1832c9352c192afa66588968f51193552f06597208332c969b224a64a4225a3d4e946c1212369a99e26a24e868a689a82caaa9684199a0911c4d55e4d90c7087aaa19631d0d3645c8869a2948324711370b950c1b2c88b95543c45ca4a28668962132126126aa962344cd45432c6b82ed0d12d24e8a9b20bb4348a9a215765c2c4a33353d42441c6b83782c85d0d23983e9660ee49ada0372ac4540a11a4404714849f16259827c9348d2708f0fa0b126c47aa60d23342444d96259abe25e0ab5049db2625e64cb311515724ea092f48d1902c47326c33c9350cc1
private lemma k_H3_10 : ClosedState 0 238 (0xb0008000004000008000008000000200, 0x48074000000444400000040300000040) := k 8 14 0x26d8308a8b954c48c48cb1ab21e2a9a7213619649a8612924d4b078abe999621ce4b47a8809aa9789c820cc71965c81d4a926a18e7a9b208f19642865a4a64a420a95940992a4c74b47a9d212123667890823d7b4d426291a1a0c74d40731d4190cb1b52d083334122389aabc9b21a2334286658b70391326681c992344b1093a1a4b4d90d12ed3d0c90d11593245d03685d6b40e6558bb57c1942e91e02d1cc3e8ea58860cc904f5273246d05d85dad20c9b251848cab00c9462cc8f093b664982647120ccd45432c244c7043d5527a0c86d0cb18e86858a2a6c89d85088150c2443a89e8d64bd0d23a6882c5630b150cb94a5090b11561012acb303185319423893956159202349664f8066a2a349665591e1620b164d43014866d372369099e19ea18e610a2ac589664d86781643e87626c6f0ada4e08f49c372ac930134168d209386e348452ac14ccf091a2a64a420ab4b4e9284c1
private lemma k_H3_11 : ClosedState 0 238 (0xb0008000004000008000400000000200, 0x48074000000444400000008100000000) := k 9 20 0x1191c440a2a3553b26c0e20891632e11423c8b02a8a90754553b26c4f85211e0773348b0f424c24ccb05ba365d82dc770a61222644d09132c26cb94bc0694b493334062808cb28c0110ae3b88f136498531460a608f15c2a86e0b20da2b8530e414c450630272360c4750d226b660548ee0fa9a92623c4daca1366485203494b24c1a49b1dc1028391e1981dc2987a93548474a361e96a0b71b43e83641903f2d41366783f1b4690458498322cc750499a22e5291c40c70c4630116989961887e03b82e0251f43988a1345706b08a158658bb0fc190b718e2182280c90b1dccf26406433c8a9ea08b064679322360c459831af249922418458a30990638c908c9f1261ce519060138722a81983f33c5d8649464d84f84c854c2f24cbb0730859332ec6089f24c9b35c0b23a82c4931c41c4548d25984d81347127c488a63781728086230428c5d80693246a8861aca903f3049b0bb0d24982993e22c810648d207223cb10430b164c9313e3e809a4d81f96218814c9f1060cd5e4b48ae89aad2505ad36a11624c430189361f9521c806e9b81723c1cc1ccd924c4d8b20219524d9023a826c4585a13e2c52904999a0432a49b1d412d2a4609361f8e201999e4984a51b182589223281371bc4099e0b2204b10638cf4ecc926c13b41ccf1764784083646f05339cb12440423e8688b91c43682e43907d1c4408ea4f831c4d88f10c31c0911bcc71964581489182e455116bc8324f87720c9911c2cc67c3553314603a952126598e20fa34aca0b218d4b08e9682c565024c590ae1c85b8b51142644d0730d21e81d45898e2e4354b7054a025aaca0b920c4d8a352c1aa5a8b716698a5a1882c4770c719a2e483093172518639368481dc599260712c49b30497
private lemma k_H3_12 : ClosedState 0 238 (0xb0008000004000008020000000000200, 0x48074000000444400000408100000000) := k 9 19 0x9e94d6bc65026e4288f08f4b4ab192318861561564086309b9312ad2d1162c80ec218d20270bc1b8de10a1f46315413608519450a120810b48b32420420463334354bb60c0fa0e413e2684f8aa348158168460214694843519e2a84c88a31b064180aa2385913e0b226e13707405b3211cb1019ab384e368054b1196cc9323244b0588e912c26902049c6d154470c125c452ac3242dc6482143692e244cd11d1327495602453d2ac1508b13e329963181542122a8d2688c906ca6e658c704d11601582d1342a8e24c891334216d38f50aa1940691549f08c65a962be0cac7833d3755ce920c0972accd13b1250814e43350f4ac8c91d32418c55831a6e13ea599651ac60861923185b84799e03496e3244d04d14e2283344d0aab58264450aa318460d20d22a86563c7390613e032902264cf06931c430cf1cc9b0064690c64f829c6322ccb0cb0813345d443d0916b02713e9d85a0d227c10c650de3199251a860010deb2825872102034305790b42e42044faaa4f4b116e08a85a1a4c916e0096bc9721c8da1a49f18c16e4f81c4b720c09618cd91ae5d8509964c812c25c5908c10a42c6caae14e2dda318c057d09232cbaaa5382c49708d2b0c104b0de138938268838aa1184f46917265af24f9560cb18294828c65b365ac355093642ac172334a3116c183b8e75bd154ed230b718e00bc318462aaf24f8244e90b7811c9758c430aa6684288089da4a53d7925609113e3984349c0788021986523c50abe608334e70b121a509a208522a434a113e6495614f30403835eaf8d263800e2be639561985312c12cbd81c43e826902198408a6d793e09f14c6f26c25a2a863a360b94543451b08f16e9686a1ae36812223d5f2acc12ed33
private lemma k_H3_13 : ClosedState 0 238 (0xb0008000004200008000000000000200, 0x48074000000444400020408100000000) := k 9 17 0x658771922ac0d20ea369922ac830b90a19725893e1361922d46907703723c4f80fc1c8ee0760cc9f06432cb31d4252869210d91928a8cd1c43243246aa2a1aa5a82c49311e668da0c948406ae18bb1252860730d20d84e648b945403264a4e42aea0ab3345a82b866927069454c91564283b8ab057404830648ea1563888a8939b2428588690b2064906084690291647505c8424282c48512626c715d45510c32c6a83548f13e26c2704f9262ac350d52cc0d21f8730c61595acab85888694327aae86aaaad9858a962c81c43b89385caba555b30cd196b2ad20371d4d915c2842e466a4204d88f5d42736455036865966588409aa2981a0ab1aa0550c6d1818d5d50d3921a01b0ea588ab1aab2806c3a9623554b3342ac162a18588ab68c931066588603a88142c6901d4353646b97621613e6c8b532c4bc2b85e4cb42cb90c52d05709f1566c81f816432a2a08a9e83203b0668a86aa16368246cb88ea860551c450a4e8a82047742c538d202710c1143a8810fc1546f26c03324649537454434d935cc902c8e205590624c7108f205150ab8a75544d52b42c1262ac710498e258a7a668364d52ec0cd60c850391061ae42a2a08332d292e50901ce3a86f26cc903b8391d42ac7103881c8590ac2aa388391062a80729cac6128ea192004810b424c7d33413e2c4cb2e48b
private lemma k_H3_14 : ClosedState 0 238 (0xb0008000014000008000000000000200, 0x48074000000644400020408100000000) := k 9 20 0x608409920e211e3e9314b42ca9699a09b0c40608cb0ecb32444d9021bc1364087527c4712d011cab14e668538fa4589703e8b92ac1c4328478ea265430538ee1ce55a662184c83a4471d41566681a0478ea1bc4701592223c4b0766082285d8960ed1b1cc09155c55c1dd554e423212226c1505acaa764d48104799a3a9661ea08a0971cc3b03b08a1bb661b23453124c59057c918661d8730771425985089f32c07210c331664586589706512e9486589705b88f1f4928c9a2a9481206d2844b932498ae06532c22c24c5b4192ec194cb08494332d3736412308ccb10a5c8639d21920e21941c4c96b41941c4c9127272038a7a6c8b94b413d405272368c8585434a5950542521084ec5caaa0b94ed1909493b1b426d5f5b4ae8b68b94b471024c4b07e42822c3f1b4328428458da2b8620498da1261f82d4ec1bcab0e56508f04f9421bc7d067a6e4049b1723a80bb1cca15b40e6b6ac20ad9436cca1232688659729aa2a08531c2441f4a115665809b554150f12329d9372ac24c738de0851bc2b8ca60822c4daaa39cc9011996214b9494252788d104c89132c304932ac182498de13664a3a13627c2b2246b0a2a4841513b2868c824c7111521e3984d4bb19e508388de6c8156238c71c4379723a4f500da388595541b22587355cab00de6388e38836447166559161662ac3881bc712649302c8652ac8f334550494d72841949111e07d0e65083292225c570570b31640b91644726c23c4d9423a8998429422cc4cc07e6b8cf54c59936378194810ae0368de2049b1960d852c2106f1c40da0d9029480a4810372847527c53
private lemma k_H3_15 : ClosedState 0 238 (0xb0008000004000008000000000000200, 0x48074000010644400020408100000000) := k 9 19 0x41c9484f96542c5d85d90131c08d8ca348349822a4850c718233c1824785592e42860926ab81a4c10c12a4e74740c42522a49916e5d827d1b09915646d2140404526c3e8ca19c25615cbb16e3688e88da6a50c8533c0378ea498bb33c5582cee0a8609a40411ca74a49f3052d1210934e40a757cab4cc2665585597663812623c694b425690a0e2568c849a1e26e25a8784a52d4744ec95a320b8af85049da4226696a1e25a8e83050f2568c84a679ea19e19e4080430c660abe4d53300762c8551a43288e599560cf023b26558c91a4830b30ce18c016623b068a8d91d43e8b20aa2e40aa20e1188e00850b10c5520c598ea09a3644b1c412c812ac0151b22c8812ac8f02684618c0e2164ab1923a94e4583a82152d17504416e9682dd2d4842108ea1268803b23c3ea4e55982348096688d92ac71025a3486d134ab0431948124c1d419e31c751b29680aa55aaa8480aacc81183b14e1e8cc81602a8108fa918ea02aa72aa96b08c0aa138e6239560550f40839162a8f54b42ae2aa1290803f22c554b5710690ab04522c5508e15c4320c0aaa46238aa16409c0833648a8aa1648b31c6f1c409342c678ea03b2ac49a2a4088a80d28a84ad55364550559b233aea065a2a24e6c9562dd633449904b49935c5b8034118d22162c8164368e624621a5613758cb594e0ca0a71b2118b21d88c91e5580b2268652ac6a96604d26404d1a4210991c52d01342b8ea388d14248325c2dc21a9c9152ac0d429e91ad215606467a720a72968c85386a93aea0b210620e06520c29abe9c850db345416575053664191664580b20ca408694548095633cc1244cd
private lemma k_H3_16 : ClosedState 0 238 (0xb0008000044000008000000000400000, 0x48074000000444400000000000000200) := k 9 18 0x324850cf33428c8708701046310e6482eb1e51b0210e06490a21c630ba15ca31328083a89907490d20e9c9420875749104f90e07e15cd50d204d9b22e45906386c8e94c4311a41769a8232aba1a6a84f9e23a4a11d42dc0e4ab2441641647502e98e1962c8e64caea2a84488504d8a60214cd224b713241aa616110b5653912153c20e55a7691832c910429360d91a42e93221c4309133c2642186309d750bb1960872ac6599a3a56319c2cc1543a8ae0822440c727c830192ec1d4b315c284488aa10e0760c8430912cc4f1a427c48880810c5d8cb21c5b882154890430911122a8ee11227c8318c0691ea4d826d81306a188609f12c2b8c6196418ce0bd99aab83652f2524755d0c715f1b2678c94841420652a431aa6418648d50c91aad194624a2768391d48d390404a11b26a82c815ca309c0c99210666a4e0915641564099a0cb5ed214558707aa1a1ea8e83ba161b20324751a44d8622853112b2524d501122878648e914224442d014e41769a94d0f531c6680c99293833cf5067a6a6c83d4c73a5215d410441829c63152438cd0599aa3a46c9421923348108a88a88a8890ac06b02404cd1aa48ac63c8648d50cb1b2908648d50851654941965d9ea4d5211041967a89291d3246a8f20448c6648c70630cb29c32c911325d8639560bb31c4f93643815f2ac4f9ea639d28d80761cd1502590a0472cc7926c9f059a420f54844113708f48c9981349f05926c23ae6922ac848a5e3c8e92ac2161e4ab33cc1
private lemma k_H3_17 : ClosedState 0 238 (0xb0008040004000008000000000400000, 0x48074000040444400000000000000200) := k 9 16 0x2a811ea199e10e5387396e3581980d61952b10c8f1151ce4c809a2181354311c7112216f25c4894e404c7048a6e1574dc4714e28612e0d24ca46118b20853042e43b14e15f3040a7434b9202a181d4a748c8f061cc10249823c89129c9718cab04712310c1dc910c90e721c096165232c4a70c92dc0aa04f0e226846918478c61151540de08e2a84f10d230c66c8e72ac8b047823c5555c630032b263c9225b81d4cf25d571dc08b1c4ab04c92e23ccf08a9331c4a73d412e3881c4b70fc0ca1dc1748b1c422c9129ce720c0d2558d503a88123c4899e0ee11e2455b2c42243b820c8f215012cc1660891744394e5883981bd2308c94348d150792c48b14e4c80e23984e42c0769184550b17548d4331c40864d151151e43392221cab32c1623a83b8b31c421c13d0a51523a58818cc916280ac60ea0ee388a085052725614820d272561e8588ab1aab284288a9ce10a6c99216749c95a96b18860428520854ec6c8861020c9920b2204ab11527a588d54241627383f1960b214c324558d55541548f081162738ea0ab4dc0863a86f4f410c20850c7a8860f45503b16429aaa3888922ca3
private lemma k_H3_18 : ClosedState 0 238 (0xb0008400004000008000000000400000, 0x48074040040444400000000000000200) := k 7 11 0xea6381362e86327cc9018c912dc4caae1461d607e28c759922cc5ca76348434c7022cc716e9ca1623218e9c99e5081c48709113204910438ada0c6808de023164318f20389164384589b27c22a13d1e50114e9392328cc911b2460991bc3c976127236a1936639b21762a40411bcbb364f5
private lemma k_H3_19 : ClosedState 0 238 (0x40b0008000004000008000000000400000, 0x48074440040444400000000000000200) := k 7 13 0x28d1509e89192545467a122484f4a70e721633d3904f5272467380c80ca4a65a2a3c8738cb2a406448c2c8a90ec1123188b404264a70ab08490f27c67a520d28f29aa2a1611c450c555354252332c49c455430ad90e4f52331c2565547500553d49d15324d906790e4bc33d6905d99684827ccb1920ab21432c9121d152e40d64f8404a110a3d424a3d46b09e558c94bcc1
private lemma k_H3_20 : ClosedState 0 238 (0x40000b0008000004000008000000000400000, 0x4048074440040444400000000000000200) := k 9 15 0x1162be366849192844298e0552428391b0ab6cc22c4704e52927a8480642146d430cfa2a4851932c39c21c558454ab1625181d4551e24f81944193e45996037ab24284b96209b12e428914842150933c2c44f9ae5c850c8704184187e9c92128c10950ca322c508b38afa464bc8db1e04043f18c0ba3199601f906224691ae3b9460ee45842455285570458d608510c44946112112a1818c9f1023b84549b1a404d8ba18c9f1023b81388713634bb23c88481d4b14541d64f80f22eaea4d83e88a8ea458ee13328c4d90aaa83487910a47a76107025474a70a3099ab213340438ae2112a08f207e42a2a04951c4f4b106b4715c515424e732446484850881085a66424ab0a7266648d62864cc4cc46c8ea022f64cd1506342c5a418c21a862cc2163a899a2acc822c391021021082ed27232d3aca55850c4599664ab23c84784e44133c142558c9080ad2284410b4956324794cc4540d21023ca2a55966908154329562ec1024889f32c26c464ab0388aa0aa3584ccb3164793d412e23c790fa244e72c4c1
private lemma k_H3_21 : ClosedState 0 238 (0xb0008000004000008000000000400000, 0x4004048074440040444400000000000000200) := k 9 16 0x205370319062cccf1760648c1155214042e43a446cb931c6b850c535372ac25c6f305650099a424199e74847885325571dc1540aa9e82441b4a4650990991bc13e588cf194559720a3214c901bc9f214c132c093843976549d26389989f30423c548a7324e70c7028c45a860ba85b26246122a18cfa3232848c590d6559960731642829181e455a461551e52950c202146dc8f2079405414d4cb0870a615529e24e7587619c5912323621c678c65d821643a6a48426a49cab12ea1853d750a190b2c44caaa9198e6c82a89d82a8ba12163dad090852a6ab20b12b291a121961622ae90a6e4cd1d0791430f128293858c794cd590850f28e85ac78a4e84a7a04d90e3391b0870d21874ec9b1e438ea184284191209c9f1362a81631a53d2429391b3650101a49f1692123281381e879194710791d53d0710658f21555505655d1e53d48c36413b5d55d1e440a4208799639c710e72051d5b413627d5904293e26c55464c90282348ca25c9f0918d20692cc4f2ac204c90859963642cc18c459ae26c50c9983487d5941f5992ac164cf101325591e4272136dc8f23c42526c8e75b44e501048d594ec56543464b130406b146908aa0ca1361f8af94d1675ad3b0a355c1ac4386494631864858aaa2ca8098e4283184589f5641064c8c948419455962123252a184fa6a519965ca2a1360588991160c8e2152ad8a72ec22c4f8cf11b22a55844846d1521ea188da6a3c99609f1628d825d43454c7009b0e5591e5150105591e4a7048c8109e8a8bb0154754545d8a182ed33166e68a185da32b2ab23c86ca5e5584748c831ab23c826d53484cf1a50055371e55d08a8a7ac25647948417543c4ec8da2aac897923485192c4c105515209722a428909526382428a8aa67808109e8aa425589099e609720b31e427c2666789f1270870ba8d8dca3a9c8f22a4c70790678bb2ac4fa7212b43c93a32484c13a4f5
private lemma k_H3_22 : ClosedState 0 238 (0xb0008000004010008000000800020000, 0x48074000000444400000000000400200) := k 8 17 0x790e716a09e0e713c958b20b11542692b1b4026ab1ac22c8e222a6899a3a46905512713c6f2ac04d32c6f04d1271d4ab22d430438de18e0aa8e22a86904ba2a42c590cb04b08a388da668b92ac01544d29e3883c856cd965d9f31ccd02c96200fc5531ccd65ccb10b1071bcb922c18e1d87882c46d1c4538f21b25597691822a3498e354668558b905aa364ccc70ee03d3342e45d0771a57905d13331c1542e87922c4106909e5483d46aa360a749c2ed334341965da3a2ae2869391b455930cd17202794f22c5399ab0874a620b931c0e2458a733465a423c5230ab0c70cb0fc5597624218e174cd3650706432c04f0363885c85c9a23a8aa0623495615c430c70c72ec5599e0b91c40b91241f5c1112108d21549720c1d42ac2ac6903d1bc4f0348b19965589b16409d90750c0e26ca466382ec7149cab06f1064d8971540450c4c70229065d88715c73
private lemma k_H3_23 : ClosedState 0 238 (0xb0008000004000008000000800020000, 0x48074000000454400000000000400200) := k 9 19 0x82558d2174a70355231d41041343901b2588453345517238889059002a2181a104042218b31c4cd1ea2a82a8e71f4034282919821827a9723a81640da154cd1352312cab0752a48b0790fa08209e1d29490a1d23e83655d10a2425480cc3f1e4c91a4286218248ca21a04a3283b906198958271661f8e70e90d912b10c59962558ea08303a8d92c474a8e6782cd272ac494d71bc33c1560c82e46933c8303a86f64c5312c9b0668c133c09b1cc19a3043f2cc752c446c48ccd066b2e08916443136958464b309b18319f5bc97b2e41d2b1d4172368364c11d44b2ac9701b45326c3442c4cb2cc1361e46f06588cad61d83c9063482cc6f09658a520d21660b52cc791122a84d8da0c11e432c32c1e4831f46b89b17401b4b50a41b8ba13c550ca3481c45501822a8e21e4cb1b2378572c529024099a7a3553b2cc0d209cd1020c79124139b265832c6a8da5c81a42c9a22e4b50464552cc0ca5c916608ea09e09e0c8208da1071540aa588da2420ac0ac278823a46901d60a8691721d88b304658ea17231c838de91828242871304659665593e25e0b22c47313e09384b48ca705c8129929193e4580b91348b12eb180420e413471334649161964f82c8b925d2306494e399562ae2a44481ccab1aa539760da28e6786792b02c45c8ea1e4590c916a3485a8baa188619e35c5326c87
private lemma k_H3_24 : ClosedState 0 238 (0xb0008000004000008000000802000000, 0x48074000000444400000000000420200) := k 9 17 0x14e1aa07a885232348ea679660d511b20e678ea5d874820ccd1b40ce368fa08220266855ce71b26889b9663a819440469082668278432e4810671333444b2ac304598d983f276a390700704e41c21a3c8e9046c791a4d131c3a4b31723a80ca208404c72143687d1a407e608d12040368d2204c74cc4b2ac0cf4ec5d0ca2ea7a81d553364344e72c41ac2153b1ce0cf1dc09c3b8ea21440a2a12b22a6ca1a1751ce42a3a64802209c31c5d99e0fc791d41921f90204f01c6f3549b01663c9362a4538ea16626c5396214e14e3a992001205583071082a18862cc550fa3a84b2ac8b09b0de15c36426c4b0ae1c81c857102136166408574ec1b0b916a0d414c2e46d4cc1829191601b24d8f2638b91b48305a8aa598ea0391c42c464a660c14cc598ea0c11b4599025593e1150fc3644d8811bc194738174791ce2b89188b1bc17202b8622995757c9487e40962063876358638ce1ce36414e4053314326641c8331c09e8a9012cc6901ac33872998588692cc812ac9107105c89a368a913308b2ec9102a44d0963586929c32448c8b1564f835d4300f2678a759c6bb1e39c4301fa5627d3326c87
private lemma k_H3_25 : ClosedState 0 238 (0xb0008000004000008000000a00000000, 0x48074000000444400000000002420200) := k 9 23 0x14e4584da86031d3b1624daa60b9096b2618209ab3a563b98f26c1dc304790ba1cc8f50c67c1026a8d10ca4d9666781020f207910a8a9929d863b1e4d841d9f23c4b99e0d81125c81659b26c0d611e2646d13c26c458ca1342706b0848104789e32e1b29380dd432469d8e711b0859b203b5a422d5909742ccd0b13a427a8608226cb366c31c4788b13613223c4584222a26c4784e17826ecf8e61f40b10540d092015334410cb1cc9906082a1048b58c5909198e12e4a4f50588b21b429032c7a93225c590b7b3e097164479621481d0ec11513c1e24c88f2c45902788b264428821783704c8b208f12e2c84789e2084b86589e1284544188f13c2086388f11626c5904c88f1643648b03411e2788b00408f2c4590742f06e1082c84110d071454679320d91c48b13b25c0927a845485aaa6c883996214b1017a46908269d21382c58f0589ce05887ab36a18b220ccb0713649912e0d8aa08f30464826cd91968583b19426c671d40da31c3348a9a204d31c28653ccd3443681209e2421a2668e90ec1583506c33c484cd04845909e668e931c454d10849909089e1ac056a18639669d8359ce4d83444919b09782e0ac48468a76668e9164971a4ab01352322c2766485a93329c1151aa9d9926b93604ed630ed432560d958c04e3880cd0840d1d45903344d09c6d50c8b00aab384e4ad4326cab12e4386588701d9064b85991e2b810e00e2138aa3a89a3653b2ac8b0058271540aa3886b0278b91041c41721085e09c5548ccb0c717202aa2a89a1f4c704d22ccd1722c53b0a1ac641c28648ccd24263996558872646f
private lemma k_H3_26 : ClosedState 0 238 (0xb0008000004000008000020800000000, 0x48074000000444400000000202420200) := k 7 14 0x710560bd230b912f56c42d6f32c1743a9062cc10221ccf0808364ec9f06096235420ccf00aada83611b6d56705cb33d418e27d010cf0bb405531066c85d85db267393602a86b1362e8872c40ba4193e4b81720de15d2906c286cd86589642c31c0f24cc5d0de5d89b166af82cccb1729d87e5888724407712c0522e87509b205bb33c8f
private lemma k_H3_27 : ClosedState 0 238 (0xb0008000004000008200000800000000, 0x48074000000444400000020202420200) := k 8 17 0x558b106f02ce13a2a4353718e5588708325c990378d21d41a48505a976041a866395626c9904c9ea1dc9704b23d7502ec6d33c1624b81962c9564c88f334264668e92d46a83a86c8d215635c3343a8b131c2c4cf16a4b8658b50d502aacf8e25589b3646598e0711a42865588732c5926419e1391e2a82c46d1ae3540ea1b23a4ab25c1b2558832644d98e11e176368589b2354cf00da559b24c99618a5a0ab16666848cc714334412331c19e0c8e25589b63c23c773642c46482644399a32431c6692d3644295618e19231d5326c19a355352cd3b009120cd931cab166ab81569d858a5e1382acd100b1b258922055a5a2528a9b221e4dc56d433349932d09022832c6c8ca2d4690851964086c80bc590d66389655831e558d20aa379360364590aac78388911a44644b2ac970258ea4798200640caaa84e6494e4382d48715629c9902ec9121c166166cba5a4bb1e1dd1b
private lemma k_H3_28 : ClosedState 0 238 (0xb0008000004000008000000800000000, 0x48074000000444400200020202420200) := k 9 18 0x1bc408ab068890a2a3480541f83904f027155b53d442a4a19e06f30467a4a148348854041b03c81b4941aa6789f4b4196408328b21d207523c4899a349561aa4585602ac5a91e0852c48c92e3a8182758ea4f8aa156224404404c11011826593e34804a1f8cb19409e334b1956348572443b00498e0990d4368208790c46901564c91623ccd0348321d4791540543a82649f14e12827c990645d0071264552ac8b0cb1dc3f04f8aa19a1e4690dc02e4550b90d4cb27c5d9320638624886584127cab00e427922558638c9036af26593e0b8134244bb2642ec64a561f8371ac192428f5054a3a18e9684a0c74b4090712960ae4582640960c8520dc712022a829c3f0d21bc6733419a3243f2ae14e25c27c45972116648c750c2ac2ed2b13e9980e2b1a5627d231ac0310964788b1d431c678244bb16a1f84b26418e4c87527c790388aa13255c6f003245aae378421571bc3913c3b04b8459322e86789711e34803a2e82cc971a47504d89212c152348a7136338458451742465d8a71ac990fc0488ba4c99605d04c92227b2e5d85d9363780d25a8ba14f31c658348b956c1ac8787725c9912d05ca2a9182484d42c7527c075096348671041321a46733419a3484f3a4ab0ac04b0ba358d2132224cd0cb52c104bb04f88f1a40cb1d49f07e2481e8ae09b2643a8ba3c80dc3685d12c23c4544746c91563c7393e10727c6f029c1bc44a524f8990f41ac370410f2158960420760b54a49f0f41e41915c2e8d205d08f05d64c1dd230644b93248a3607607655818e1d9562cc910b50688f234806932d791acb927c3d42e52d0c706d2e54b1764d863875069264971540893246905387e0c7114ab2642645589b1bc6706c83
private lemma k_H3_29 : ClosedState 0 238 (0x4000b0008010004000008000000000000000, 0x48074000000444400000000800400200) := k 7 12 0xda27a8a90128c448266639362244849b8b1a4e29e4ac3045aa8658d1b4042ac10ca311e5885a4a6a6e1214cc9baaa8aaca04587e5180dc811060a6a02318cf594851dc1165383282153d2c4a30128368631948704950118c4193e17515443c8aa1251818ca306529c8b50c1bc5189f2a44f475a326581a4219460d20fa1a4408c6a38194714f44dc0553d454116af860847abe31887404e7
private lemma k_H3_30 : ClosedState 0 238 (0xb0008410004000008000000000000000, 0x400048074000000444400000000800400200) := k 7 10 0x11e1362240960d93e02591623c331d53b04194622a0ce538219ae0f22243185390121ca31d69d8d211524e4d84394e0eb18c11b1ac0421991626d4321c9f04d83b09e8f2808a749c1d44fa46519b20591a43a828c690ea4384384393e1152162a9466c84f4d92a4a1
private lemma k_H3_31 : ClosedState 0 238 (0x40b0008010004000008000000000000000, 0x400048074400000444400000000800400200) := k 7 13 0x2a82021f90622469102518aa93d08aa7a4e571020d751d421ec396a041aea3a8b50c4194714c402a8a887a6221ea6a0225e609b22560a90a34c492a029384e49194e84829a9e94749c4f4a0a468a9ce00c43f1a47710912328c870870878c6518a922c0da3487d08c8da3188c90e4f99608aa7a52c6b0455091cc0831128a8aa349460b227a4e4650d9087ab228d1515413ca921ca1
private lemma k_H3_32 : ClosedState 0 238 (0x400b0008010004000008000400000000000, 0x404048074400000444400000000800400200) := k 6 12 0x28e0820ca439161024481042a91620c15424a2088722c15c8907520d630919271042be9192721c1d483424a308b03aa12518cf23c0da20850c3d0f24393e24e46c1cc2ea0c9460a31e4388d210928ce74ec9b
private lemma k_H3_33 : ClosedState 0 238 (0x400b0008010004000008000000000000000, 0x404048074400000444400000400800400200) := k 9 16 0xc1b763ca7616355dad03c8ba84f83f0ae2a962928d14e413e0fc31a762129b82ac4b0b718c2ba4e1569183b8b1ab299a7a059d6b286939254ec0ae0ca7a8c813b564a319a4083193ea0813b50d2740468823d571432c691899a36aa8305a31430a193b404a0ab24383c85755958c0e41e45087eba946159124328b6959154b14942a692855ca9a4a9d8aaa824cd210a1a461233341c420446c7139c4104d1216648955428c2ce4d997102ac82e22a8c11c41b1194552856d03c8aac6a4a3453905b5252aa9d848c8716728d410a095949c918ba9672b2438b150d19594050b9ab68d150c2da51a6e0af946334150c69634ecabace02a02a368655c4284a1b1e9e810aa1aea143404aaab22b29e85382194666a6616f50c21c07acc90928d27050c79146ac93d4cc07a1947910928d3749427a93855c850c128533051a4e9da4205090e3352709d94690a321d626c272b390e8da9a2461194ec9ea4e042a169d8e74cc08b42d6f13b27a9393749424aac8204c284a27aaca1627a4051955c49c4585749e91906c919335d44f4918125692b292a12116197276a09462856350c2aaa194146c26c26d590692120a1116c795756410c1362994229d6721c50c57484a6e0aa1e22041b16a9383689388699893a325189984648f4ed21028c432124788b10e66a9a10e18c23c50a4609eabe9189ba4e1751551928c14255810eafaaa4dca313699b4e00c60a8011643b90a010c5515c7720ca302f691a12518ab14e4789b5ac08710410a1d8b21dc0b29193922c1961dc8b0a0a46848438831e46d07890a22c438860b21023b84e5182aa3b81905909ca319e13321cc726c1a410e20d5f13673848c8732ca70fc75
private lemma k_H3_34 : ClosedState 0 238 (0xb0008010004000008000000000000000, 0x444048074400000444400000000800400200) := k 8 16 0x2b885afa21e08b1c539242b28208870ee162738ea156101212219464284381069099e0c621420cd92ac8f0208d239c6c88ca025184850923245a9a2ca06654c7504da121362853b0fc0751dc63865814c751dc638860ab55c6584e849194f441d330c10a321422428c478ee0a323ca155c28403baea218c14cca193606955c09b1dd5949c4e50728c1dc8b4ec1823189c83ba1251848d072accb42c0ab10ed689a1064786088590a0ee20e47a764d84791267858d5d09daba998a189eaea8c832c7903b8cb1e445b4611ea9828d574cd21021c5890a32d6546d0108581f8f24d88b08716121255812499bb24d8d204e24246c890164251e410e318ca4583193e658a39332360f220e4ec3055d236a3a12464e729d25
private lemma k_H3_35 : ClosedState 0 238 (0x1000000b0008000004000008000000000000000, 0x48074010000444400000000800400200) := k 9 17 0x9584190721eaf9194844380f259a4211b36610699a424e51d07503296e0ab23c449663c8854b4e909695209b0ab2d484a5a2682c52d16a25a9981949b106a990a5c88e855887026a4221c691027a88d841d4329e0d21dd212728e82dc830839066788d88da4280850c9dade51ca74b423a46d330cf50cf53a446c26c41a66080a8648d2d3a426c12d4cc9d93622d4f21c23a8d8a709f4cc6b2e40d642813e42a5a749626382d50107aae20488ca25cb712d2ed3d17419e19e638b950c2dc5da7a4bc6b08daa650c24c1524d8930cc31c2dc931d64b80b8de197134a156453c22cb71769e85a8b90b717b50c99a9ea590e21a24c42d2d0a91125d8b928cd50478f2126a9843829696a1a519aa09e10b0ec8b10121a2be8d90b54c4d49e89c93d29c53c53c9c87608918c4590627a4e4a76443548490d56d230859aa2aca32ec19e9084f849d0d1ea3c88d90ea18848418484756452d1aa9198e1560594651b40cada5d8cf014d1b31c679ea589b21b206b14e6a9361ea4340870641a92611921c4b46b1bcd512d2c4bb048d3d1945896e0851bc194a306522cb935c2ac21c2ec9915612124421c9333cf508593e0632ec459322022244388693233c6f053d532ec5196a10b202519232acb909310e09146cf51294349689a82ad352d446c43487a5e20e909ea2169693221e48c21e435351527a89d9431529693e12612121a49aa6679b225a009e4f88b1546d10a968de0878ea8588d9073d4d92c4cb05d88c92b50d0f12946c21e658c706ca5e08a2be56d350a11d53d4241761753654343c9996a049ca15d4754e50d021c932d4266499e28e85952705d9e28c91b354d1
private lemma k_H3_36 : ClosedState 0 238 (0x2000000000b0008000004010008000000000000000, 0x100000048074010000444400000000800400200) := k 8 17 0x679360689366784596e32d43063815c24e2b82f06cc72ec4f8b75ac36413ed18096ba952b3a5a8584f88391d33c1964f8b70939b221e10d016ac67ad612d2ae5b89f42d4306702b93e1183b8861ac03559108cc73644848e99e2580ae638cb3640c41792b2ec1b0678ee27d0b60c0cd16e3b99e08b1a21d97632c41cc754c2d25c42847aaea3c8555714b53320c0aa67843c6d0548d21421bc590508da2aa5a46d9305b86a8b559c8390e0ae0d215d090aa6682a962a9843ca18de09607107111e2b84b074848da2aaf60a9364688588d91a2658196b390e67833c6d2dc4f042c833343445a84b99a678cb09735c770bb0a994332c6f22c93046c8392e4182023781a9064586bcb505720c9332c10e58c22426b5e1d82e4c702305d15431c690d4830831e40cb21c34669d4d10b505af1af54d671bcbb02241aa3e9b24198e1720830de969b2658b527c176638cd2dc63
private lemma k_H3_37 : ClosedState 0 238 (0x2000000000b0008000014000008000000000000000, 0x100000048074010000454400000000800400200) := k 8 16 0xda22d2101b49c8c81dca307124c24c488de11e3ca6a13600dc751dccd28c16e3886d24c3643343646d0639ce3e80962c8411f41766c8cd1c55515420e738519963a84b89313e428de09b10c13625d532662981dccd02190a1724f9965188c8cd0b74a40da1d90e498ca19623642c9e9b23a4a10ac92136432641cd919aaa81824d8ee0ee11e0fc40b2a0a82a8cd5949a8ca09f32c808ea3ca5a0cf0710ae498a346414c06c9346c0b94cc49a42839ea182214658ca8a3a5249811e5d8669464285aca3087244cb0d10d106c32c19a36876439263284d82dd2924c334a325c13628c771e51d
private lemma k_H3_38 : ClosedState 0 238 (0x2000000000b0008000004000008000000000000000, 0x100000048074010010454400000000800400200) := k 9 17 0x24e46501083135404b51720c60478f228c6d03209c7503692628c24c22464c93146b381949353c3b0d643855c650930d21e2859334b4812ec0a69391b11b24e3a88d90d03649b14d6721cc7085828638a168ca5a6b81d25c93625c0ec2562e45720c0d21c4cd18e4b85d81983f31c9b05a8638f212d2ece920ca11d40b51766c84d8f523a60a4208ca5a12e8e98274826e4b8761392424650f12112123a8793355c4848ea6e3b99a4985d860d4724c26c498cb53c1532ec910860335751543b20e4ec9359c8709b08911e3185d83052110e5a804d18c870ee1d8ca49902678858419120cf25209a0fa368348eec99530ec2982ec8b1810e20cd1345ec22d930ed5b26eb282d44d094a3a9ba5a328688688d219a549064984a483027a8e91933c0d23ba1641833c5524c45aae4887a8c7015c8331cb502690d2d4d10439266a94203c91d13d424cf20c12933d0924c2362d4424cf2164189353c972dc136688b90458809066c8b504b09487635c690d62524d88b30446c908c132c18234850c4d083143134c714332d011125c86396e9689b935085a5a05520d2731c24e6c89491932c364b516e68824c690072808364d8d74a4c1031c60a5a349728682d501041a360fa5a9b26a83043aaca16e0ea60d65196948574b69821721290f21ad4330468aca25e65a022251d27c2d45c83585326628d1d0b5364448488488720cb2d4691a326a26e93a9a0861763289760c065ae2808bb4742ec3351d2129391b1d41a2658659822ed2924c11d4a4d119a5b8af88e8658d946d6721ce7
private lemma k_H3_39 : ClosedState 0 238 (0x4000000000000b0008000004080008000000000000010, 0x200100000048074010000444400000000800400200) := k 8 14 0x404790598b188eaea2a88b454b103a8908b14540e480a1a6c82c51523a6885484d101284d5029c854b4e931c154156348599368a91d25a1ae049a16208e624a4b44b56d23a3488a91d1752101d8e626c26c0722986b1bc55a4a0f11bc23637a4a28696882474b101a4754b4e930427651c55043d6d2023a848d5b29e1554a49192d50d1504a4392850d3644549082c46f0631e4d70268f275982119474d132c1166084598e0c145410663a5a34858824626e48d432162a94621d1523618e26e348b1484cb05891b18e368c139cb906089a0f21f43b0a120c0e463890a2a0a121cd523a4d8608d1214b5
private lemma k_H3_40 : ClosedState 0 238 (0x4000000000000b0008000004080008000000000002000, 0x200100000048074010000444400000000800400210) := k 9 18 0x18e2e4690f20711cc08c388a110612841d1b0691e43d01d46920c6b862208bd9430518d21cdb732e03c88241a9e35c3703c94602d5634b4a321c3b021c730cc08c554a1839a7626e5585e2864f41729b9674ec331bc28c398ae06889dab2758f228c1b4136358f22146f0d121c498721061dc041b8a2b8e21dc3b08308308313617839cb90cc1c42e48315c6f0a1010942638c11cc3188210e1c8ea0c109d8c6ac93d1e418c8706c996518d20a145431cd91266a8aa06515c11b5559b032c4101a0e260a2a4053b1bc0609423288915403d4ec6f0b921c710e442c18e2a81ae0c8aa5c837982208638c10c7182948d128404132c608322cc711d41962153b074962344a10ca1825a90210e16a519aa29832c688d54540d2388658b51d44545a8d91aa3682e4710e613865966ba8638b916e16e10732c6b97218e6c8499aa2a850c638b53647481a968c3831c5c86590e3a543166b385ca0e8d815449c692cc0410729b8de252329620ea194e930426c0ca2081a43b1544d9660553ac1ac8a8ca0aa448c63c89e0530ae40818c790e41e427a188d634854837a3616e3880d65488131c658d203598e2dc631e43d01500b0f2408b10d20b52046a8b10d40542d4811152c43487a0f20c1196908d2172408129622081ac418c624c391b40da1e42103ac6b1063c8890e4136298932c41ac042418f2348aa0298da1262a9620e21048112109e3490a25811549c8d9066c828e8d93b4b4e91aa0931cc4d82cc99a423a46930410e0791a475a2a0e2869b21211a4c132c0410d631a5a3040ca9d90b0391629691b2426582c4c7182739720b11541b22a83586a0d221d631e4609a22dc49
private lemma k_H3_41 : ClosedState 0 238 (0x4000000000000b0008000004080008000000000000000, 0x200100000048074010000444400000000800402210) := k 9 18 0x419b2405591e419ce900ec0ec231c4398aa2c61821980f4710d14ec731acb1074a6e146b3851ade03985e2a81825986b49c0dd3713c259623785a81181ac0f0429083c9d260842c908f22e4cb0713441cc338808830711ac338760210723786b0bc158920c71ac1d8371543443049a89b4843046b0364c720c7912c0ec938730404c12cc2cd370dc4f1a405e358670358e628c4f0c1073172908689d226826c6b0da0b1276358e6259020190a61cd1504d9aa5a819430e1c8769181186b2ac14c9b0333acc704d03286622cc71ae344b901714214f48c230838ae14ca332c8708aac20974545a81d6b1a2a17413c508f2599a21aa35cb912301e5152725185584606f064138760871c42853514cd901f45510e8a9a20da0de232518aa046116518874b48d9726584d84d43b48c10451c3307605d1f40de0c87602f00e8ba16a9a8322a8662783652309a8aa198ae41842899865a4642c190b11b453058aea1aa2aa134310d50352d1ccc70eb0e635c2da4988b0b387aab69d8b3a9a9382461d8b349c5489e0c70821246f17458a42009a8ea86398694b47a9d20ab116268651e4c11d40aa5c81cc93a420da0ab484c12e44104d2a41a2758651e4106638cb13507d1b40580d71546b0fa6c8b531c2d4598cb3445b8f2022c24b4e438da1f4b91120ea04b06a1546b1d23c9821c8364cb1822dc5b4057714c11252e50b16e46417020ac60e91b2968f56ac0ec0462483689653848dab20cab10732c404eb31c34e55835d4f48431d0105a8f21f4d14d4364688c1214690c11660e930451c44972dc860851972c684487907932c2e43c9062027598e01bccb18e3687d2e4344794d45d0808d91e4548b935463
private lemma k_H3_42 : ClosedState 0 238 (0x4000000000000b0008000016000008000000000000000, 0x2001000000480740100004c4400000000800400200) := k 8 16 0xa74ac430e600d90a0d52b07636825d3331c454d101ce4788610a32ca3204081064a112628c6d0335430b349c63ace12609b49c274dc6f13c25c0dc3988f13621825c85136378a78668da3448712612d46c8e81048f3345c89e050ca7a3641c414b44b4cd1146505090a23c0cd0a48b10a0f20d11660a80dc1508a24876107172458d11048f08b1f42e49b10c10a25c411cc1664285993622c6f03591e25c1b22188912e3684f44b90a6381483b22c4b11514225c25c6d0399426388b21c19a1d8388652cc3348b24c55
private lemma k_H3_43 : ClosedState 0 238 (0x4000000000000b0008000006000008000000010000000, 0x2001000000480740100104c4400000000800400200) := k 8 12 0x1b4318869683c4a31265a81411e47a8b546c8c9d26384986d06d1165d8236ac8f20a7a862190e639b204510c6383ca8206513942c86a8220849cb192d45422d0b01148b42c02a268654558120409db4631a1e16e8a82b29e84b48143c8590a31d2702146ca1e0d68588695a0266885823c1b49c0f209b1e5752c69a96a24e21e26a9399a86824c43135049aea9999a8a9a213714307e10b0fd3b05569dad2da9283489b45426d2d0478d6091a2aa1883a16d182164b88b68c6f08f05c8c64b90a66817294887a02968f53a4c1
private lemma k_H3_44 : ClosedState 0 238 (0x4000000000000b0008000006000008000000400000000, 0x2001000000480740100104c4400000000810400200) := k 7 12 0x224f50508da1ea0c64b41c535434bb085a5a0a190e96a1a63818c692d4d902848531ce9031a02087404e90e200d0ca19c9304d202458499464099a12e14e42d331830958da2ea31a6625a918822462781481421d8808dea19194b4102678bb3d4e904089a1c409a998052428d21250123c1072163a8c64b8809166698223a0d925c478a143c43c4dd1d4e4126438cd49cd1
private lemma k_H3_45 : ClosedState 0 238 (0x4000000000000b0008000006000008010000000000000, 0x2001000000480740100104c4400000000c10400200) := k 9 14 0xb925a1b8539120790ea3288925c182054370ca4983985986206b23c5984188731c3b026c170521061a8478769584b98e368478930c70b086e10c1f84212660a423446315406e3782a87e06b0343a4688f23348101f8331e46685a848cac8f2608cd1a2958da0c12841020ea598864988f0ec02e3a8810410da4b80ca60ac24781b4412246313424c42810c93146368608378da11e68af619e0b91026685d9b211e608da3452b06087519440419a2dd2b1e46b04d1064984b4cd1413048f00dd01334214cb28c63066a2a0460dc1826688607d02e1d8de4984b93623cb30474e90a18626c8d126c0861183f01084308c15b6e2860ac4b44366c9731c4902246d1a2bd8668182908823346d1a29582dc1881d0f23582688324c12e668c123c1965388f224630a706890650853d3326cc712c24c24c51ace19a0793046896628c8f0608d12cc204a10a1982498a34dc0d621833c790e259933020936224a131c1664996e12618e4d88d828c50a861d824c4326d6721c4f
private lemma k_H3_46 : ClosedState 0 238 (0x4000000000000b0008000006000008400000000000000, 0x2001000000480740100104c4400010000c10400200) := k 9 19 0x6a1721721cc650fa208478498208b923c3e89b19c23221646557236969251944903b0431262084d8871d21a82484042182b23c3e882318961010374b45c89b10c398142839010ac0347910228622c4d89310c0b933e1d84348c6f060a56398da09b126218ce172096408478ab9371252668598208612481104631342cc19c1e28391b2e46088208a89a4989191e11e26c459722484781380941398e2cc9b14611602725c4d1362483044d1b24788609a378631e404d85225c2708b1261981b10c21c4b0ce388aa0b94b458d1523643c58c454e718e036a9e1d90e9a831c0d4268de09a318388aa8a84284990616a479b20ca2ce076bda8680a4e01e53b305270cb21d1913c01523c10c6533442ce9068c1510c4183348f13621c6d116344b9045a9e03e9263652108f0150fa4999a6089204f22c22c4389a19a0369822a86710c8f0cd19406510cc71664d8f20c60431b46706d0c62682784d1941349b2040cc2786c87a9d22a84d2854d0668830b90de1cc65124076378182408863681263989204303990225a60892b68823189a05e04e2e409c5c89204e106458e208f1041b4459063c8860c11341340548f12e19e22c419722087918c24c104a11cc5502a887284458454e723c0bc1b43b0429ce31c830429ce47a8617b2cea189bac60cd182478a11468a8519b219a3049349c1543052710e8c89e1086787494225c518538a109b99a478668b928d4312108a98209222a4099a19a3c91e08f1066694693814310cc71663c8e926d6b003c048821e4650fa03b06e1a21e4608b910c0f2668c61cc650e70c624c671240ec1369989310c398316208b91362187319410c670490498b699a608b9104631340bc12e6084784597224806c3b0d922c71051906136248364cd136478f22184982183b23c23cb904b89a2e4490f23182661d86624c6701784128473155a7
private lemma k_H3_47 : ClosedState 0 238 (0x4000000000000b0008000006000008000000000000000, 0x2001000000480740100104c4400410000c10400200) := k 8 14 0x126094cd1043981d8b916a1361a21083f10421c5186a01b24c10e1d89b0fc26c3304e32806448d2723c398a307391e1cc214659461085089b0fc6b0404cd0e62083718c04e9b826d4359c6f13c0872e40864781284122ccd1a23684cc3309b0410ec10e26d390cc3f04d84e0fc430b31bc6501891e1423683504110e07950c9b10c26c731ac022cb6a5a3299a208c62682846d0209723346889a22a29c26c478861cc6b0431263383341a84d23c448c625821c3c98e09a1b4c101343386e12c8f14666824d1534449
private lemma k_H3_48 : ClosedState 0 238 (0x4000000000000b0088000004000008000000000000000, 0x2001000000480740100024c4400000000800400200) := k 7 13 0x66a6a91823c22c47a6e554cd18218e68a2a06088628d2d22a8c8a18608cb1b23aa3601d94625d57066d3b28d670cd0cd32ca721c10e26cd90d1182334cb00e299a3a668659765192604b87e3e84b98e08b57c45463334b7
private lemma k_H3_49 : ClosedState 0 238 (0x4000000000000b0008000014000008000000000000000, 0x2001000000480f40100024c4400000000800400200) := k 9 15 0x146188711dc2cc851d403f3347124c551290948763886390e298498126608d91cc5c8e20821c47506b0a31dc891741463881c4531cc14c6d15c1465d455097038aea2a8126368c7364214b946c26cc1454214196ba8aa1968da3a0b9073364870659b249811e2990a19a4990207e4744d89304310a658ee0cd1829b8cb2cc63a5a0a312e4280b710a438da9684381b54324ccb18e7882cc8f13660a4a3280ba1d41507e6080fa598a323c11628c3f0b333c5d03298b26c811dc16d4b5272421a21161463a8574dc9384589748d150a746c29d0f3641b2519963c84288a80e214c1b2cc3690a08799a3c485116658d928c26e8a84088b3d49b0278da076388368608cd5546887e0688da0d10247d104116608d11c529024803652d1046532c51ace278da22c8724c6f0bb0919150ecc708ca5a0da0b31cc6b8aa9299620e196b68658cf13728ec685d8c75b51509a97633cf53641964dd3506c8aa949a23a4a1
private lemma k_H3_50 : ClosedState 0 238 (0x4000000000000b0008000004000008000000000000000, 0x2001000000480f40100124c4400000000800400200) := k 9 18 0x16a518104a933418c19414224c690e65a8349765183286f0478934544e5012cc6399a40822c808b304d2ec1762685990604d26c26c2987a89ab78376542cc24a8598e9dab23c8408218299365a8b928c14622c49a4e115585231414b4cd1d426a014ca11e5674945394607109320465024d1b24eb38999ae3785483490128c792ec0f285855cd713353d5909b09b50d6731c4b41bca909d8d25a97226a14631d270458e29699a43804d17410c691763c93614f09988d886a798e4d92e01149b31c532841822785a8cb21c74808696a8666832c43cb559c36460a421827482150f1374749099a228d1838a6a26c5d05a90e334d524c1a419a269521191a4548ca1191a4830418c11041946908305507a8aa1a4572cc7923c0d29681a4c715232820e4198e0c710cb31e49b09310a1260da6c8b51042026385d89b20c16a3691e3c83c82ed9909b0fa189394b4e90850962d46590e50808753c4326c3981c4830e66681a4509265a823a248ee6092e3a810e299261264845c91e009e1d90e20810d2d1a493003c29972908e926c6500dd150d25986b0282ac9aa3a52d04d3d49b1e42d46582088703458f31c9b14c08a34966509022560549821d8508932cc4b8574dc2ec21e4990e14263ace03698206659936031a42608b324d071bccf0d703b8f24483681d8d208714c8107100da1083f16713c2287614c870d240833434882548ca0d219a54906498638869a2040ab23c80ec9321cd50d13a4a109191b5bc1634b463031ccf1a431c5d0cd01099a968669ea3190623661c3192602150f23231b061c4b6966a784545500c641a56678d54b40cd4d52d1e53725c2ec19a4191204d4b48b29cb7
private lemma k_H3_51 : ClosedState 0 238 (0xb0008800004000008080000000000000, 0x400200100000048074010000444400000000800400200) := k 7 11 0x31c19631ab23c849a4204394227ccb0550120208da344530ec930c1068892389365886c8b905c9354b466868a3aaa86c8b90d91720931f431c79122aa8aa1a810c711360860d40aa3889b10426aea08e85266a6a3a832c5d9b27a93220e0b942d430216929762e5594ccd5
private lemma k_H3_52 : ClosedState 0 238 (0xb0008000004000008080000000000000, 0x400200100000048074810000444400000000800400200) := k 9 17 0x852ec5184548493e1768d9335bc1a758cbb0d52cd270408b31569992731c1724f8b10bb0c60c149c9f39c0994d4bb0a95bca384884f8aa13427c63031ac625a4e46cc765c2cc5344bcab04f2c407697846c9992618c95a8e1569390e16d04909a549195bc0cf5ad2d0b13654712f266ab92e25e14658c4a5352bea3810259ad6938aecb82e1460c60c6518d601b0bc3446689e1a43196609a132318761662c61765081d8b324c519561410690ecc11724f8b10dc34421e2ac93146668354a32e40e209912626871354678761acbb051a764bc1a2498a350c28d5f32c87024a5e0b10f28d93b27c124608cb2ec2e43652f28ce70a1a5228657d391434b4106558318ab106b180765594259a4e09692532d4342c0861d81cd5b32c0ab1cca12cd3b31c23a24427c79044976438c600863e8c61d8832ac4da8603f2ec4daa618215219aa18c6498ceb382524751534412e26ccf2e41d24981a43b11604e4d93e0218d21f43b0431acab3040da498498830d655849946668678458790812c427c21ac997b15c27c67364454679729a81a28490d4a42ce588cd45467a8608b15d5f32c116278630348fa21e13c2a9421b8970850508932144486e0ea0ab334710371f4550a619a2b9621360e626cc11964f82243733cb34dc0b31829492612159c24a3486689a072112228c606689a26c39065a52228aa55818eaa8aa4c8d542c10650842c8d933244334999325581b4331662e49b0450c61667492621ccf01c842c5526467996127236b198e304d9033435067a5a1226690a286236a995f15f1334849391d64c4cd8b3d44f08c99626a598ae06d28410a0b83355f32c4d8fa0a3126658608b926c710a31ac552c507
private lemma k_H3_53 : ClosedState 0 238 (0xb0008000014000009000000000000000, 0x400200100000048074010000444400080000800400200) := k 7 13 0x85ada19e32d1510f3d403886d50c430a62a8f53341e23652d07d0668d950c998d61a23346d0c11c5150530ae7a828c6b0e202588635822c431b4cd4d4150298da11519a166a787614f23c4d8a62a8ea0cd4b40ea998cf3d51d
private lemma k_H3_54 : ClosedState 0 238 (0xb0008000004000009000000000000000, 0x400200100000048074010010444400080000800400200) := k 9 19 0xd90e42dc278678723e818c9933428214299a2a4f436427cc109ea2a6887222a2423193222a40a9a07213b1a43387a1463684f8b715420c4f0418812844b8a61762cc4d354081216198ae13c1aa0dc8aada06216632c550923484b99a418033083074550ec148ae19c8f033c4083b15cb3134284531d4182454f547413e0a8870831663482081aa5aa2a348da09289613c248d21826b8ea0c135c4386a16a0ec658658c135c33c6c860a2a7a81ac630630e46a9d602f1d60785a94213e23cc11a4550040c65589906307a9762dce916a6780aa518b32d4204bb0a125a5b9aa021c390d24f831932176679b2658ba8154995840b35ecbaa822080770d53d43c42d3924442c8a90266a6a10109113e1d82494e5584397608b49c8d822c0ec3d0da2084883651b27a4f8b71540d91549f13d4309713e998678678aa13222c5704f996278fa0b51aa1c9121dc6312d009655ab651d591473a51b051d1d23674841d5935468a6607a93e2dce909f26a6c8d149c830150660911dc25c7515c0810e49112e318678d25985b8435330cf16e8591b28421c9714cc70d5033c5186643819c3f264bb00d41906d0ea2a86912c0d927c6d13c20e25813d1344b1b41546b0d29986605b4cf1b4751022998e04f88112c1f8530ccc11664d86388f0138298da1a4c726c08593622d5931c5a82099a6a8358a093616a0d22cc9b1166a902074885886ab26a8e726cc719a43844865865a9a16a9a89618e5348703045bd43134258da092338632043268a8418608c71664d83192ea6825cc71969a8d204f22c02e2a8369162681b2668f51543391e0da085a862688331c04e2a9664d8ea55812b1b40ed613444095622c1a2558cf20c3182b86312d06ca7a3a54326c15c0aa1a59112c83063155154134418ea5598e18e19a5596a0aa11b31c7395606694318cd929ccb2640960b52644089a1a52d04dd15334e72dc43
private lemma k_H3_55 : ClosedState 0 238 (0xb0008000004000028000000000000000, 0x400200100000048074010000444401080000800400200) := k 9 19 0x1b40c62b8c710427a4206925ccd05c85d87e5181c52d334d5031d3d1ac1c413c6d08f1123588a13d1ac0208aa1f4cf0d922491114630670cd2444d8a306881a2af87619c91136638669662a831c6888a08931c688760cd1046d1340823686889391b2444d98e2582cc8f03643b107134cf06b2249118c690688b913c31c0b33ac4f0e650823c372e45503a49b11e2584d886348458c63a95606b12c27a358c618e0b531c6883604112c03b5e4c717235956172172358e918c69060d2131c05728cb932c688ea0d61d4d527c1c416a658d115c3181723887531c2a66c8b515c57c1a8c6908344570224a999633cb90c718160cd9484410909761011727399635818ca711e22c18c638318c710413c2a485a5a18e9081555507ab08e234448b0607a055152ba97d50409e96ae22c20c72e443d555044100d29e886ba9a22454303650f21695807a8695610d364a749c0d11c4294756333416a6389099a344e92641aa1aa0fa9e9a23580843b1152164b891022c3ba6e43d1507733c859320854f48088a14f43c979aa6682a87d1351192527a8d220212731c89114e92dc1766c82ac2b8751326c8688d54bc4f09c99e7482a86c8d10cb1b23883b9322a44333493
private lemma k_H3_56 : ClosedState 0 238 (0xb0008000004008008000000000000000, 0x400200100000048074010000444421080000800400200) := k 8 15 0x5bc2e4b797b50cb18c619e1152329d98e0aa053a5a06a86668e606950c1a41341ac5550cc7047a9e29e182908821823446b04d03b11e66810ccd0851a41b4450cd2646b50c14e26855ccd1d235ac6318086638d206d134630c70188272669a94312c1b8d6399560c60c60b8318a608204133c4f96a2c40da25e6091b5ec4fa8605353c3048daf6c981346308e99a304d7051d4f21ccf54c3b0e9087937334cf03899a6b8ee4984ec9b86aa026683a9d201f8e205599a9a8ea2a80c124c551c43a8ae58966041018886358d20920e608a9a25886910c258aa134750228e20453441522d55919e266a798e2190e4d808c9f1aa1e22e4b5007e3a8871541b4572c4558d5334a3
private lemma k_H3_57 : ClosedState 0 238 (0xb0008000004100008000002000000000, 0x40020010000004807401000044c421080000800400200) := k 7 10 0x551b43586926c1a2638679153045b9560e219e1d83898e5d84b46c8d12c42c40582dd9119c3a90e0c7033b264f936162102639769984d88b50c5309f0571150d14cc18e1dac64c97627622a11554c992eccb06088c87ab5e1622042758c305431acab1cc1dc36460a420da15c3041d4d9484410689962dc870cf1827486c81a2ca82a8a8f52c493
private lemma k_H3_58 : ClosedState 0 238 (0xb0008000004100008000000000000000, 0x40020010000004807401000044c421080002800400200) := k 9 17 0x911a4369262cc3b0361960190740242cc810d22082e1463b8e610210e6584f83b0e649834966196518520bb1663a85a8d21162cc7d06d1d228c770391c433c8f0cc0821c47d0788e60e619c7d03b0672d4690f4404588da0580da0211b43a86a0e47d454182365211045182a05d9561d82ac870fc00841731c1921c6b0ae03507e4d825a1f9625d81e8639365584f89b15610b15643996a1802f0f46b2ac21406a368d1264bb58c22a18e6c8d12c46aaa63983881761f8730ec6d13e1dc9300763a9a23a4b102b8ea2096616a32ca315410a07d055151ea5883888a81ea2a87d0ec4588a3686724c0b116e948e731c6890e136162498588ae0ce10e3e8710e49f04fa020d4494162126ad83555b26e0c8aa1d8820aa1c831c598aa3886581ea748aa21ccf05506a0d91552d1ea588369ce1486082a99e12d3c4b10c713e4385d8cb28c010252688f11547a9621965182a3a80fcb113e07a196428338732d48706d26c2c4d72045301990e04609308c1323e8f50ec1506088510e3888f0cc7500621c43e98e4c8930fc176588660c704f82e0088223c751cc0991f4550930851544088209908a1e8214b11262a8ee0d5154228e20364411cc7a96233c03a0851c43b1541a8663a8ae18e0b7494d508734417649867a426088383b3a4690ab0811360710fc9913e2ac730eb86e27c0526c8c148416e678c13a42ec8a96249832cbb28c6d0d70fa00c876146008150478020cc2104787d1ea0a8823a8aa09f364608d51c40ea1082a8104752c43f1cc5301082a8d20820f43f1cc32ca31ac4f09f0cf14c7480da298e94d4b50d10c71673440a61d5672d487010475304264d94851502781d4ab13e909829285b800114c9b0e6638b721c02a8e21a48731c6b3544d
private lemma k_H3_59 : ClosedState 0 238 (0xb0008000006000008000000000000020, 0x40020010000004807401000054c421080000800400200) := k 8 17 0x8707e10e2a80fc931346d021896086438d60459723687d0b9224630aca720892d496a864f413e258490870cb13e24d610430923e84356123c4d8da2424489153428626cf50304136368895349cb462196abe85a84899a06d3345d9b29a8d20cd1b44f831d3306b14e3989312c0ec2d41ac65a8624c430fc18e3342e46b02699a6588f50c115134cd0d6b1863a663193208619a7a82096a09213c304f504f1125a8da0c10cd18c33c6b0c11b4f51341a2978e91461a90203b0541ea408d602a00a8da6c84cd552867a8d62581261961f8430ec7d13608611626419a439261f849896388198e609621c6b154b1
private lemma k_H3_60 : ClosedState 0 238 (0xb0008000006000008000000000000400, 0x40020010000004807401000054c421080000800400220) := k 8 16 0x224690cd1a23e80dc912140dc10499034926172334991163e82e4750991f48f0b9224430330330763584301a47510408f122428991a4334810da3585c912318358ce248318318b90fa1c4751320e20fa11623c4d8ea2184c83e88a0fc198e6588688b10b70d94f40e4b150c345331ac22a0521d93222c0371d4430c64784c8d6668364cb19a518aa0608c718d330a19b2099a2a9e9a235848822c6308b50c0ec931f415718c45a864799a04ac6d50c43036963364788e60358daa180ec14a661984c8e60188710ec6d24c552c44b0b303b08b2cc550da04e1b22dc266219ce4c81393e0e6488d602a86d24c51a4e018c5510450c6b49c2708a99a304e723c0d92c42726c4f0b90c14dc638270e716e9783988e8d218c16a31c1c4c14cc59a4220808aa7a65a866c8d11ac12222c630458da08f1b411636b461166393518c39a8606912f2f61b801d66c6d10d430ec2644091e4984088a8d2154b33344d
private lemma k_H3_61 : ClosedState 0 238 (0xb0008000006000008000000000000000, 0x40020010000004807401000054c421080000800400620) := k 9 19 0x861546309613c13e364630411b42446913412c2a8fa02289a09613cc11a424c5526c2e44880e46c8c61a43689a0da1a49b0b906b304434d150401051a76182978498679ea8781d431c6d09a8eaafa768a91b4640a7214e90076458a31c45510b20408091e4088b50cb91d266855c8f12667834831c431c450c6d3652d09790a0b1214c71a2176454d93c4093334438860c1204448e60e20ec1f8930659722d41344488f53426c23c23c4d8420fd274748104d90221c4511b2644f03302f0f11040fa4ccc72645c8860136a18a309c0d8ea10d1e26c88511426c3310c16231c9b196258e20870e44c83049308b1d409e22932218da08a0cc278499962cc7315410423ccd026cb313e0c12368e96303407626c411123690a0e22244513c29c11410e2184f1b40ca3604f19a369822689081c43b03b13623c4f0e609f13c4b50409b10c1328789e27c4d0765a8aa3480b82a82f02e4c89f0991165382dc932cc1026682e46d10a2a8738a71a42ae24ccd0933a44b23c1a420830527116218056209822281c8aa3e8454869b20a332cb9224630f512616a7482be53c8f132a189589910c23c9333402089a1244326c1d90e338520ce162494668aa18c18e2c55521e0d221e3887d64c2c45aa5616a47a861ea4952716e0710cc434438478d62583589e0c70498861d8b31c435867154244636542722aa2a85c90a868949213d405c91e678cb2152d0b94957d08109e19a2cc630630cd13c6d0e919c0d921d150690b9204f524a2682e4850bb10e27c4290203199e06469072488d619a1a29485c8994547d01d2d283913c2a84b1a416a2784d1b404332cb91d235912a681c4454810f52c44899a06321436839810e3389613c6d13e3883181ca862683191e6c82669098e334e94d43d
private lemma k_H3_62 : ClosedState 0 238 (0xb0008000004000008000000000000000, 0x40020010000004807401000254c421080000800400200) := k 8 15 0xa306d0864383a85192609313459ca318e29c873540b91d4410b90e44093e0b08760ee399261264799e1220cd1dc299265b8454809962ec04d05c8863185559d011a24381a46d1022e44ccc71a24f8a380d2219366381349305c98e01a8da1a4631348732c32ccd26405c4484486c86724d670bb060a324988f4841d444826e21a5a4999a67829c89132026886668349a24996e1484d4911250915d48793958c1462cd6310c48410e298368695d4930cf32c671350cf04ac3b134bb09919e6590e3a51b0f440432c0b743c4d0a6ba8aa3042e46c849899069132ba8aa3052112d25606e15d0f0c147431c2e42655f2166789f16e9088213b26e32c0a62196e4980343a83b92667966668448204e724c2e49f28c15
private lemma k_H3_63 : ClosedState 0 238 (0xb0008000044020000000000000000000, 0x48074000000444408000000000000000) := k 9 17 0x1e20138f213e339426a85c85793b484c904284f95e39cdb34405104e3c8b927c55805327c872e409f46c90a5a7498e147017515232ac92157445490ada9290d32422a509aa80803e2982727c1f4ab0b91e263828410d3b21c08614c870c651805315439b220ee0eeb2a62969b66a81e5250850fa9d81658f0774948a95e64a160959271d531021a42090ada478871d442a2a23641c2843c8ea0e443483820c93a160831d50d4c4454f136c1010634ac968ea8683a869454a33540c63c88f0830851069a83e8830271d50d27c0ce10f19c311e44346d03910b0754353522a4f89a88336c87344020a6640485040467214792ac1e422a2690a4f9826c81a4146242218ee04e1010b44318c7901dc57a7639d2503ca02868fa031434579066483c89983e8831e4489d23c40c63e804c4704b07c8327c6498e08713e9f86908d90e1f409a8da8d90e349b20124a91a4082548b91b48706920d2d3540fa50c1f4630790590da288631ccab13e6094e26640440452c1452942c10c75a320ba8da6a1560b71569789e36d0d00691d4398ce1dd371066da2a09f43446c5d04c86885217b3360f8da2a652c830e63388c85c4314b4770298ea4f9b610b08a8864192536c1a42a46d29c8735405e664670da04844f1b4318ce29c8506311e3e83681431443309e368e600f8ce0da398a21a48527c020a4a428ce0368d2245370b28d2928ee6d9824980c69890e0834840d23186d21c479320404833a47896e010c4d1ce3390e0834b4e91e24c98e0b29524381528d92b4c412f1b499404d9028ea9a960690c55921d2d35408506d59493083284b7344bb
private lemma k_H3_64 : ClosedState 0 238 (0xb0008400004020000000000000000000, 0x48074000040444408000000000000000) := k 9 18 0xa133c0bc498a724417429c7a8d64581340d40fd8f1dc4381155e5434b4b742c04e4b8a5a3c9421dd250388994b41462a9428a827eb98aa808ea019481132368a921c4647913b11b16f4ec83a863599e28620c4fc50d0b051d014fc9da6a08720c1352be438915d5014cd15012d20c755647906b0998f203250ab259c8746c266bf896821a7ab8846c6510d2163ca020692664389a939b201947d1064c88108327cdb0770650a2409465398e07d2b23c83c95211631c31ccf1d449966043906548c09021c413c2ca638eb1e436810e36a1618e9e8aca667885b867ada20e9ea8215927a4385d4c44d041c8682386f08609e41a964bc790d64c8388808acaaa12d2a641ada4d51b02aa6646c236808d209d150a349c870411061c4753641334c43890e06b46c8c8de0e2244793d44f4278198b389e4381229e8ba0968d952c978da438ca13d17406613c218352a40869f82043313c6d21c8324cbb04948ca2a40475042d252a4a707d08710251829d252a4690a3053851b229889fa028684347904044314e8690921c2025191e9380f24384047923d334541c41c4a691531c1164394e8d9b20551d449c4cd152366c9426480bb2046d021c831d4a94b40632a4458006318a20da4088b1944c4974b44d051c8329c17628e418971b52d3d4b9
private lemma k_H3_65 : ClosedState 0 238 (0x40000b0008000104020000000000000000000, 0x48074400040444408000000000000000) := k 7 14 0x11611615e248ea20401945501001040aca043946b28af09c0ca2a11e858ea428102969520d616511c4f11e29a0c623d5306311e99a4216507c4849d9922424b90e4288a88a91d25c429ea02aa36906b2a425799e03a81ac4704cc968ca3590e155324756cc5304048714635a32428e731c10a1bc0838dab2a424199e5d84084cc198d65581ad3348420480818c3590223ccf36cc1
private lemma k_H3_66 : ClosedState 0 238 (0x40000b0008001004020000000000000000000, 0x48074400140444408000000000000000) := k 8 14 0x13e49840831b3211c0a21a4066288e6204931164f81f5333246b10114e08110a5393e14e6488084594e20228207245480a6650ca72ac115404538d664ab23c809aa98de24c1331cc7903e8a220427e5350114d42d331ac0451cc630d606d4044f24c4cccf2ac2663c823d331ac02f1446f24c9f09c87356411e99a0203c90222d3b29c08113d5333cc948402688e3c86f2044ccc903b8d203e88a1b5332ac22c9f40408e4287d0348158da4787d1bc2bc2bcc906d194811431434ccab33c0de0b81331146d0bc092558e60da12104c06c1c8251b4ab21467003e1cc2f0862a8496647724cdb03c8de102228650cf06cc1308a0a825c550511023eaca9d8ee0a209f45483a760fa07d57c791162446f039a761449711515f50cab3d40fa1c40e21984f6cc1309480bc770e6378a22ac6d05fc131bc9124cb1
private lemma k_H3_67 : ClosedState 0 238 (0x40000b0008000004020000000000000000000, 0x48074401140444408000000000000000) := k 9 18 0x4097622a242ae9390a18e610a51ade2ee2ee2881e53b15e21a660552bc4ec18f535331460c82721422c23c458f21a7564478190a309c85454236ae89ea4254a021070d2908348acaca4284182bc430a29981e4288a15952103e84e9c95228609394631d3b15e138031946485b92b2ae93d4ec434240465951548515eb2850c5310b2e650c7300ad5904ac196928d3b0db037af64eca339c055594850a30ce282484850712bc214694ec0e2b89ce218478a10790d2214154a15940270d23c885484508f14ec204e70645341e5590d228a2a0d20ce1142bea693f4c4ac90a1730218c69dab20a315eb68ac90218c7904ec8b106b689dab22aa2a2a608306910c2145784eb2aba12123634ad254a023a8218409460330ca54809c651e4770218510d61f84b01ac470ce1f84b1d407e3e8d257827aa19460a193d4e40fcb9a2a518f27394e048473124af06d88d90eac82bc4cd6557c46c5796e9084386b424850a18860d231952678a181e4438a609da8edc8de2860551d4438154750f20c8478a29d8ee284a32c4c9
private lemma k_H3_68 : ClosedState 0 238 (0xb4008000004020000000000000000000, 0x4000048074400040444408000000000000000) := k 9 16 0xe20731c44cd372863c89121e41c2564b4db1372be8a886a0e5789391511521a678939151210834b4cf1d4564a18318028e63c81e4438d24193e1332868a89992746c4cc93a1a5598e06f1c40871e46920c0511bc18c790d6a583c90f087a6241c6904e90932071164b12ec12106d1e53329c08f4846b16115925e288391e4d9026a860631bc09a4b87d08a9330e6288392ac40ab23c89b83b85d64c0815b46f54c10222aaf8f299a426788a86f08f10a3221269b8a222a10a978726c84cc7929c9f04dc811cc4884088e9550fa23c51090a2a46483a7624211c1f477102678f2073122a19560590268de19e64c5d4ec558f2244972c4c10102538bb20c4b98e0520295646d12224206d10a4185892e9f8af45414311c188811b4484854b4cf054d2133c4f9825c82864ac4ad334748799e2c40d611d331330838f26d90227c08131c791566784748d8558791ac1e4775548c9822eca702dc870a98ab2044f94e6381e51d10f23a96899929484cf20ce9
private lemma k_H3_69 : ClosedState 0 238 (0x40b0008000004020000000000000000000, 0x400004c074400040444408000000000000000) := k 9 18 0x9994d1f44983a8991e435850c5653f4040d636c51aea99807514699a86a38a395d2720a3aea3aa620754c41423a9156447142c9aa5a12d1c4286219ce10108310ece8d222ab893e0e210a5384d53d404ab10122a4ca4e1422441331d45106728448b221560d60418aa0aa54aea2e2aa8ea0915d4850db1468ab223885589929d2931c1550da9790e06308626a9e838a5e3c83886d0a71942290e10e1cc6b26427a3c86b33cbb07508a9465381011e42aa56464750998f28a95e0dcaaa9c88aae224e45410e168959151d54d40409fb46baa5624e0a30e723c404834ad751d5313641468a849cba8ea13d49d15364165154752a4a1324025c5506a9585da3a604af1ce3c825d2b12910b26a1d4992ec4f420c8709a8f29398e6c842c6709386765471021475126598c936c54c2ecd9093b2a0289414d595405734f51503c8c96441743c81e464b223882e0c71d41763c9b260483424d10156b290a8a80991d45d90625cc706905590a2bcdb33d2d04f98e549720630651ac9f02bea7899a86558c9404034843594851425584b8de021aca428af204cf08a92d6444b44cd3705c4e44e51525a809b20d902090a1c56519c378a124cdb024c5550c0a70e44993e25214d404534d95d44a5552ac854bcc1
private lemma k_H3_70 : ClosedState 0 238 (0x400b0008000104020000000000000000000, 0x400404c074400040444408000000000000000) := k 7 15 0xea4788100676ac8331c5d8da3052d0871020da0a20dab398e0458ca638cf36d2d13424e4393306d933644470678ab21d4f063a8607532467ab20c60c1555331069081010e46b31c27e638c120440406a10c4704788e198ea1214fccf3244ccab0ab0ea419b619251aca1760bb0e43aaaa13733c608a34052d2144cc26e9980823699e41a4228caf
private lemma k_H3_71 : ClosedState 0 238 (0x400b0008001004020000000000000000000, 0x400404c074400140444408000000000000000) := k 8 13 0x2441dc6f040b32166b29560d60a1214459b24f847480a86266aa992025c4d54c6f12603c8814cc6b1260f25393e0d613c04d1556d14f4049b8d20d61e4812ac23c2055304dc8540533325211430690852ac22c9f40407d2bc968de13b1a4554b090a558389026782669b99e10a03c8c61bd330e4534512ac10109a2890a22c9f0286b68d14dc80aca349b201cc51073134710ab2146724cdb15503c87d5956d067a1e0c94040e69093359420422d652be2ea760fa1c4d91dc0e206f1f41445d0547324cb1
private lemma k_H3_72 : ClosedState 0 238 (0x400b0008000004020000000000000000000, 0x400404c074401140444408000000000000000) := k 9 19 0xee0590ee148164870ee3883289e8a2538f21334f491099a6e46c26e9991b1cc0a6378990b4af041087a026d83486503a8921b4970028e24288093d14300e4631944186212e9c8e20e22c9b609e8e21ac4339c87007c6d0e64180158925947d554511c41445902b2b2832438908ea286289424f81a4db09e8d6090802808808e2164db21432238819c4b8a606d1c44350c4190e0e605a6d92255804eb68820238ce1cc7d13d24409c8b36c1442690e4c98e039054d3d4fc8d8d24380de0aa248651b41948521c21cc733c11607318c458f21ad3d16d48499027aaa4f4b12ecd909cab228e0e2ae851d4342421e55847ad65355949c9091d015e3c8856053f0791210f22a84184394eaca660b14dd1d0af07916299a36aa81b2a682b2a69b228a664ec1469988e921574a0a6e26601a53f2f66ca66a691d50c18c4584195e0d223a358cf2142864cd593653d40450c0af1e45091e16b364830791ce45a7a13b19410eb281a0aa09a0534ec9ca9e4dcd91d440820c45937154a14848eada0e646c19c2c89091b564750a38ea0419469f9414848d8aa8c99217619c3c80ce214c716ea188eaa63885d85b8a198e3687920c2bc5084781cc7d1163a8934ec1923a9ce03b9663253b057880a761d673966324751b20ce1bc2024cae65d8f202ec756647105d8b715416e2384ab68364c70992ec5ba024383c9431260aeb5e178cc8c953d9104385b9564654f05ba8624d6d1342ec18e6c8935cc9d8e74046b4f412e33c7903643789b8ee3c89733caf04f469214579926d83647906c8f228e458520750164431d43f1dc2aa4d4d91e439c27cd922c1e4bb1c439c166739162ed012c4d1
private lemma k_H3_73 : ClosedState 0 238 (0x400000b0008000004020000000000000000000, 0x404404c074400040444408000000000000000) := k 9 17 0x2320da204bb0958f25b89d81e43a8ca2150f09716e8e91b4042bc5894e6780351e4632645b88e83a8f21431d48533c26a3587527a4c40baada3c8a953c98a7e0348f20b68d23caea3a8ba92715242a1e06b574b492747429649d310a795604390a678b28a0ae63aaeaa1a3680820c067aa6238511d4791a41023a89f0ca8f2082ae9592ac8529cc73a4043a865b81346527c14336c5b8ca39d0106504088e1ce98831e3490639d4f404750194db2044c94e23640419c459325d98e10e23c01d441102b2a424183781ad8f204464871340c7594831a46d06308103109e3490e0634ccab00bc690c63a8b720c156318870a190e2dc6925c8506450b0815bd53424cf2e421c4d4264650ea3c810b6d56d1d49a8212a9a4246c73010624d21236b28ea2495e0e20790549910b11411421e20c79043c8d8821c90eb28ca0870832ac7102f21e41c21643c8715638ada236216a1890a62808484a1a620a9a9e50d0f1470a3b322aa364a56d5d413e4387d12121ec880f226a420c428c715b42363c47150d551d454c87854d0f5b4082504a1202a18268510e2265554d4c708390e087a9e4c56d0438e206b1d56d55408743c84a9e4ad352640ea1b44d4c720c0ca43a026781640b20f90e389625d9b212942410422c5d11b10f42543232268d904d03787923c45ada0421dc2a48f1023482c50114e3e80251b44589a40972b28194cf0b28a1aba535010809d242ccf06b02888e3994e5589f0164104450d2202288b383e338a72ac93214c1
private lemma k_H3_74 : ClosedState 0 238 (0xb0008000004020000000000000000000, 0x4404404c074400040444408000000000000000) := k 8 14 0x60aaa176345350689762664dcc1594033c5531c5da4216e33c5d97203583ca3643d43011c630e667a665589f09b9564998226e46c2ba34816e0bc6954c135334842665598267992b290a2660f134464a7a0c152c3054d4044ac9980f23c5753447509f19e3245d8608c95d42964f52b266aa90a08d9d22e4cf4d58f024ccf4842ec67819e348d66490a0d133d3505d8f11e42ecb91d5651330bb04f90224cc114b19e6490a4d5812bc3243255d0c7192848688c94e4e7
private lemma k_H3_75 : ClosedState 0 238 (0xb4008000005000000000000000000000, 0x48074000000464408000000000000000) := k 9 15 0x418278991dc35cbd0428908d64f8578d71aa5e886857a36668b54cc06d31cb51720632d421a668b54cc9322405e8cd1e4cb08136d630511165b49a88d97110211222c9160c2e23889158c830939070c146c6305e9062d55308c85eb863197b5cc930c10c117a4b8b50b9041c4d2647399a1aa6390627e08641c10c24ab23194636d3305c8484bd0c72d55f4fc18e5a8bd51d2929c093906244692f406f4c4693541bc06d21c478f2284bd35c06f23cbd3040a990e4485b942418a70870b493921c6f0f26a84c4bd17265841c8697a6b82f4933055b049824c7109152c830f243810e92aba5a4bd06589a4c8e751c20e00f8d29fad25e8b90b913308d922b497a638909ae949761aa13e4c49696d49c27e10e668c736c31c9f48427e5648719613120e378b506902890ea58958de0268d24396a5d85388395e6693210e0a7a9643906044844ab2439066386399a6aa3611b31c4c4358439065d89a890a5a4c8908cb16a4fa1e0de1ac4a42524b54b21cbb19a10628c1d49398e0e220cbb3541bc0aa5198e2d49f434d9
private lemma k_H3_76 : ClosedState 0 238 (0x40b0008000005000000000000000000000, 0x4c074000000464408000000000000000) := k 9 19 0x10633c40831d0b020cb716a438d74b47706d04c45d21c6b0ca10e4184881c48712237855c104218554b48720cbb02969f912438989465a83496649818e4385ba72858498b333ca101d49e8d24f84f813c9f007c6b27c4ca6a2a8d521c21c02aa62389011d44493e5182144c47521c09110f25aca8de4381bc871d4d5024e3890e378830388aa0e23281c48720d3504b1d49908733cbb0498651069a80d29a8d612d35c4d4691bc1f4a127c679960cf09495925e9897643815421d31354659465a807d7509f0e72ec2524399e9a95e6c821c93057c63594650694d40ee8585844b5414cc042232d390e859261226c9aa0ee1020998963b91259828634a5a4649333c04987a6aa7a01dc6729c638752721aa1d5351c561012c7524c232358258711d535504990958911c451c1611d4714f4a739ccd04198e00ea29c834b46931c0c74048304b4834047532c9f0c719a5b8cf1aa5c8318479020d90e23a848c2323a9ce3b94e4384953f21610e0de0551a50128c7502490e0ea7394e028d5f4ac4f45aa4e349b24185189c887a02358a709ca5643cd922c0431dca313e14227c8109195e4599664814652d3158412b284754f44f4948499421292b25d922b481c53d04f5652b295923028c6f1440554f45135432afa0439463a992989b22ca1aa33c870d228e0cf51c6cab2065aca3e835c3b14331c7505e4831a46b9aa031c6cb463490632a7a98a5a5e80de9484a4a0aca328d6094ac212632c9f19292a5e334c1
private lemma k_H3_77 : ClosedState 0 238 (0x4000b0008000005000000000000000000000, 0x404c074000000464408000000000000000) := k 9 17 0x23610e09c1024f9726389588133460823609a215332e4c71250518d2ae842a4264818c9f3041a41f8753346b016ab1a5a06097a10a6d8d607918c6685e9924180e41a56310c21c1d4510ba3c94699818e6daca4e413e60ac210eafa52a18264668c920c076968cb4055302f5275d49c89c8335750ce99abe0bd1a48cac60cb2f4648e954c18e35cbd19a325594f41b618e4ca5a0ca31c608d72f41b63185e90673833410d432a631817a458c651996a394e11631e53c318134a74cc790de2e40bd20c539220b520c53932091a7a52cbd28cc704b54b1234f423635a8e5e9960de22cc12ec09592e306758cb1ac99886053aea4885e8db25c0268de969b6478c61d25999e14e4044043b0cf2d2b2810c69049c694041dc0d2c18c6b0aca32820d61036c511c460c4529c67a6a0bb2440d63a85d9291bc047aca90882329ae0226797a2321214d4cd0af36ce903b8ea1b678803e2a88b1c428832ccd0aa2bd650712020bd0ecaf1ae42850c9f06936d251bc1dc25e1b80d61c423069135651242f4594cd0ec7525cc10bb101091464cd2d4930bd0969212f41bcb959425a48408093e33c6f1ce968f12e40f2678db3a466aca3a826646d5d2125ca4a25a102338438c606785a3182181c8c6072338da2022a99a0cb36cf12d489
private lemma k_H3_78 : ClosedState 0 238 (0x40000b0008000005000000000000000000000, 0x40404c074000000464408000000000000000) := k 9 18 0x2a66b84583484184a21819324146304bd192a384b54703057325aa3849cc71969e97a2dcbb0658c72f460a5209359c24cb7a420488c65ea7a6780ba348ce0ea21ca319e03b92b21c831165b821ca331c42423c1343490e35d2d2ec25e4f533013425ac2509314244f40fab88e218e98a5a0ddaca196a986bab69d849da94f5212f413354c9da421020c606928c438d62ed65057ae24bc890a70a765c28c17a32c832a6cb86e2ec754b427627650d714c49aa125c84188b0418d228828c8b09c2624789f0810861ae1a4514e41a422d5f08b10c0ca120db4cc51a423580a23b90622c508ea33cc904d01b2423585e84593e3c827c6b0a133c499b660a160cb0d727c6797212e224518bb15d0a742414e3ea5a26e909961160874f4a397601d92e4392124cd702bd8924ccf2f413e1332f45cab24382cc5d05e8bb1ac3cb3212d2ec474f40672d46394e6d9aa04f8ac97abc85e8cf1d521042c9319e348b936cc1051840a724846b08f10e17a4194e33cc941c33c1aa3050b5641630a355d6542d43063aba0712e5591712ba1d936d650c1564750c71822d44d51c1063e8ca9421420c7154870d26aa7a060b3249820c4b4db58c18e6d8bd4a42f46aa7a53849832c6a8d25e97615718c17acc92667a7e2562169d93f27a9082423897a0e2192ae8f1182a384b4d51825da4e8c84ec5c497a8228e98a5a09313e6d9820ea04fb52aea666484fcc719e2ec2ae5184c53315728c6b13d0cb54ca719e64832419c126b68eeada760cf24c64aa615318c49a7e60a420ae8aa3a84086093e2dc679720b8abe045ada2aaea9f851a4264a3280841834a8e0d25d820c1f1472ec041a524497a354c70833242662e4890a7093049906a39332ecd51430bb3545c99e14e64ab2438594c105955f2f69993554c0c90bd2ed3357c16d594cf15f325534fc33d414851b
private lemma k_H3_79 : ClosedState 0 238 (0x400000b0008000005000000004000000000000, 0x440404c074000000464408000000000000000) := k 8 15 0x10499134bb16e11611e5d82122e896104932f45944c9b23040835949308b06b1041b9021023c841835429ce724c458963a99a04324c10f50c9309d90f40412680a166d8296319265baca2d413419ea3ada09a5c40ee20d711c53d0cf0b519ed084653d5c442c15d42d794f431cdb5953135418c24c770334a724c29c5d8b526483093176479b202ba4846329c9710a51851ca7051aca6c84f4970218410fca30e26a9065e80ee0ee478815956d304690330bd00d263a0235831c4929c9f0334691ac9720c02327c5e8ea0411348122c2042048b214b905b86789f46c0a3b82959314040a150cab97a9ea160622e42f4c11d28c8252deafa6541066388562440460b5287aca10211e668e91b25a80c4b94d47d
private lemma k_H3_80 : ClosedState 0 238 (0x400000b0008000005000000400000000000000, 0x440404c074000000464408004000000000000) := k 9 17 0x29cab94f031c5533a41851d652ba19a809315c4116b29828d849965083146638b490a87848ca74240c709c1704e4550ce8088146c83817294a362761328da0208118e0ba1ec288d8276d42464ad211292468482f4678419b23346925e8d818e4f89946d015d42ae52d3b2560d209c4a4bd0958da678989ce8d80ec971060b325c13e6c8cd20c4098e18237a1eb2829d470cd3641c402b5cd591b6988a143c919aab68a3820c4593e29d430d94c41822f46daca1325a8539aa8789e8aea528385d9294252703345aa564a54303052b5944ac51c4a491a86b29415e4b9063121246b883185e8959aab88220c71242d45d9aa0bb20cb917a34827d592966ba621276642e21272429f90e33cdb59432a4c5432ae0c705c25c4589618e32d835d44297a024b225187101729cd54f50b021c9f19e5c821ca33347482164f9962ec678126369ae33cbd0408fa1165c9823a56513b20213e5c8e92d40510aa4194601a59152c112418a351c42c26a7a438672ec6780964188151ca73551906390e083102658cf09f19e90867a825c867867a4266842c5501dc3592617641a1e46d6d36535
private lemma k_H3_81 : ClosedState 0 238 (0x400000b0008000005000000000000000000000, 0x440404c074000000464408404000000000000) := k 9 20 0xcf08093e2dcb9032d0f236b69b229e21e28214126469135213341426780a193e29c6b31c5d9065c834818e3490622d6d3640ba36541334350b29d210e154d91142ca09aa38d95b420c11ebc9429e89b84b8931dc17a18e2a8491ac5190619e40a620cf0ec508124a7084a568590622c03b24c0ce13c3b0d6388de0102c189aa3828c374f51901a56d3651b04c4470dec9a1e41820c4d1e4bb03797627c0bb46487a7a33e4490629cbd025c630892ec710448a32ec8331c87048c932f463809a388de1e4bb35c10b5c47109704136467ada2168c99a0cf1bc2f4832e4d507d04099a05e3e8ee004e088765d873972082204d51d2438278fa368076439760bb21c4c90606a9764184099a498ce11b21698821c3ea624dd871011722166a8e946407c33501102978c617633c0ac8acaca43a62269aa2f2204cd0104210ec24c20cd50832ed31364692d410e3e8bb0ce87a6784384384499e378832e404498e41879594342144aea7a5d40e220c73afab2a623c4bd0458af1348c808ac2ad206927d65404c10b92d485
private lemma k_H3_82 : ClosedState 0 238 (0xb0008000005000000000000000000000, 0x4440404c074000000464408000000000000000) := k 9 15 0x22c0899204599233d2108b0f29ca1624287848c858b8a3212742d091c425e8ca02ba828c8b12633c10622c1d4348a21264aca08e290893856c1d58722c6953f4850121eb28ca24e2e22d655d5d1e285849d5743c4843c53112941c49c285290a1485095d410634834a160d284893874a424a42420b5b42908d235d3125285834a32b28ca2624a413f484aea624a50b0c92ae50d190afa420d21921927886baba9892942c12142cd719e325095d442406b1a5a319129c43c9199698b0a4297a1710d2245270489e28580bd176cca5e4ac8b43c24e28471027ea3a6249c871ae7885d471335191570b28d949c3652b43d393541b64980da1a4870ea4c97608090f48407649a364399e19e32cb905d8a731ce903494e2166c827a4641469092769c8742c8792621e2f20432bd3d04b8cb134931412c25d47542c18c1c43a92e20ca7049d6319c0b556c95ac28d90b3649911b0838de0670de498b346d5b02e81c43aa8e4b8b524c57a3267828810641d3329c6c90e204e703ca161261cedc86a10639c450144465a70b52650b24c1062d49329c4accf134b733443c2050b08791b24c50af20ee119262b992628424e48d0b0989268d87596946565107066a7e3ad19172c689a2ea20e01bd27246b0a1646575079634cd10b03ca4e87aba9e820c5d8c74c42845d81263394e6688d98e8782ed3142cd935535
private lemma k_H3_83 : ClosedState 0 238 (0xb0008010084000000000000000000000, 0x48074000001464408000000000000000) := k 6 15 0x21431c4088081189e921454809122c48b0790288472bd0b028806b002ad9634cc2d454485012bc1b40512bc6b22cb92248327c19a4584dd152f4a704846d20c4540cf20c20c891546731c0d620d15214a1
private lemma k_H3_84 : ClosedState 0 238 (0xb0008800084000000000000000000000, 0x48074010001464408000000000000000) := k 7 12 0x14e19c3581dc550632ac4242840871dc38aea2a83e0260eeba82f4a1424672440ae1751541f0ce328ab2149308904494e3386880829e9332f4a70470c64890e0712844bc102a98ae14c3b08717a3546324cbb009a3194e0f121c204cd08aaae6884c97a498538931ac65044a860872f44bc19d0b334932ac08e538488a609ba2a13d2522087d29c54cbb2f4631e48b
private lemma k_H3_85 : ClosedState 0 238 (0xb0008008084000000000000000000000, 0x48074810001464408000000000000000) := k 9 16 0xbd14212e4581c434809c632147392e27c50a0204292e668236419426a8e905089146c08353c9700d90648ab2073a364188b0831794b47a92e04cc2539c43c5ca5a41932668668244cd10f2f4474f40bd4f49c91690a2a096a4221c83097087172212489060318ae488b922cbd0f53a41ea3c4832d52902965e87714c8b42c890057155574742865ea1e418344358ee22a2662eea5a1e41822a4353320c872840d219a43c998c655819711d8f50c1290f22a88a91d4b5c701f5dc33a1e817438b1e29b124d53320c9705085fd9750c25a2f51d21a0315d5154cc830772cc9933c12e27d33026a160f20a64b8860a605710c9904244d14c2392e2452322c1e426419a2b86524477019a3b8ae4889722cb32c40760762b83c46d042d3d2f47911c55c738354630ca0f20c83486a266678ae0821b9060c617a4190e48812318d2d21c2f42b8688d216a0ce0ceaa97a439064c80691541c49115c14f48c6919c83284bb
private lemma k_H3_86 : ClosedState 0 238 (0xb0008040084000000000000000000000, 0x48074818001464408000000000000000) := k 9 17 0x5107e18c830da156428046428ee042a42348d51b489025a2890a2668a8c60e21a40af1752b22408790d08d650869332024482b8f2a7a563199e0a78c63452b0590cf01e4448d242a02319d635810a318172428c66790b1acab03485708522a319125992e07912e0f2558d60a707733c4906325c1dc4496a419320ca06519c2a96a044af6318b325c5783e80dc811323386881a43703710cb321404183e18b320991a2ba8ce12726a8a829d554cd1b0834246d01a44d46d0ecb50748860da22aa98764195e23a0ca1d80a615d530ec6d0530a683f4cc832cc9764c1a2348338e206325c9902649746c12e13cd12bc7d046c3b33c02983b54d4f25c484b518c599120b519c26a03f20c32a9a23667a2a4cc0fc55a1636902112102a68ab21441089061c3d0ca4089919c132438830d10991dc4384bc6361c67093a2a2b699a3611b14e55c834246d0368631c40da22a266b295718d530c4915224b320c09636826655c83076a997b18c8725c12e13725c890430c984b0a6a9876418da09988608310c358763684f204af5e49308c96212629c5584b814d9324c584a094e1ce58a460990fc5584484255548c9ab062ae9ea6e1ea1194d58d46d15049c8aaf649812635b1a5780711446524c4c8ab55d0b0711192c414f24d390a194f5dd2d09ea3a4b53705389939c2c410d7f24d2304dcab92673a4e8a82143baca0a690a8ea5a809d6123106358408ca021497126a589a92d48c4bd2b42c30e2bd3745555042a02454634848b087868a4eba88e8cf2668d8258890cf11259815c8912645aae13546c29c0a2b881448b11b0dca720c0cebf9262ad1539c2de879153d491
private lemma k_H3_87 : ClosedState 0 238 (0xb0008000084000000000000000000000, 0x48074858001464408000000000000000) := k 9 17 0x1b93321e9ea2a08a9324588542c03311c2f48b15907885ab26238530648324410b4f48a97a4c822a2f469122419425d822c7d15e0b5134474a19230ec3b90e10a22a368d63a442c16a939234342025aa3a1e25e81ac0545d4f5151044d40d229633aea0a610b5d4674cc8d96a087474f109381f0a25789e90e8ab260da0da418770788da0a60da358ce424870b52124549103486d2d412703e418514f5152bd7924c11609722c5d90e2e5152c410222487065087010c3b21c831b493089065106538438d10b20fa409264581e489029d2f0319090b4a590e03b85a8a9011e48920c10e06342d4f5152124197a5d80ed570178bd4bc3d48720c4e48a9424992203c97a459010a79060bd1423c850a7a8a9012244045e85ea7a089116318d621617a0da2584354c0d62a641a6640463116439264b812d21c891764189985953504488110c0eec18338669aab217605d886449016652f01da164cd4b21c932d4d5019c3c9065d8af00f25e8d11a4578344792d4429060344670d25a906439421ea3445e8c886622a3a45e8561a202e424bd0af09988966cac97a2d5210d117a0630bc2b8ad83d2f45aa422084f48ca2a29623a04757c368634553d344454d51e415e908f53a4830470c0a962ae50d0f05aa1e48484a5610f69c4742f40f896aba664190e4881b42aaae16a4254b08311521a08a94248aee10d155575d40864195e99813c9125a0368c98761790657a6e21e1ac284bd1a28d92603ca2a4b42145eac63180f54b02e8da344130790570d69089b97f4242e419d7f21e142296448391740e4691b44245a9a2958488890a5a6e4cc410488892f41214dc9997a20b462c62c650dab16353c056348424bd1971a41a59d0fd374ac6320c10c10c1151b46b0a6bd87621e4dc10e2986b5ec14c418298831055318c9312b03c8d611c2157b0f54ac632ac970f50871264289129ccf
private lemma k_H3_88 : ClosedState 0 238 (0x20b0008000004000820000000000200000, 0x48074000081464408000000000000000) := k 7 13 0x358f25385581e19e1926c8348cf09f12c791d22386a812cbd16a3c86e050c5129c518af93f0c66a8d10911766797a14d2960aa5197a131434c91766c86485d8aa0ce26942d583647501b4874842f4d1087354bb054c1721c17a3489984ccbd4fc0f25ccf0d519222ca355c0d2019364872f4af
private lemma k_H3_89 : ClosedState 0 238 (0x20b0008000004000020000000100200000, 0x48074000081464c08000000000000000) := k 7 14 0x156668264d519a34809159c672ac5184b89913e5a82645190e5d84f9926c829651a620ca14b27c4b8ea9684849f15528d1508702392228c339760da539aa059c6708e4393213f11c9714e67829c8b14664821cbb13e6897a19e1a233cbd1922eca104ca7e0bd2444c97628c10eb18a327ccb007e458ea538518489b2344bd0a593f16a6c88399215b4fccb27c1635fd2b12d0a758d3f33caf
private lemma k_H3_90 : ClosedState 0 238 (0x20b0008000004000020000000000200000, 0x48074000081464c08000000100000000) := k 9 19 0x345352d45e90e0458ce558af33413225c710da21813e438a332c06e518e9324668439aa4481a24897a0d92f46493e32c05512e0b93e0fca31ac24416a6c86304705d1dcbd05a82e99a3b9324b8339566781744705e83486d4fc2f432c4483e3186c8de488a321c17a2e82e9421673648719c08e4895e5d84246d0424871726a83b99a96864833464a2a9f95e53833caf05d8f25580cf07c630de43833811c365554fc872ac2a69f8678d92f4af24419c01f08e18c7905e88e18c9121c1aa6c86a8d2339764c819cab0912bc8b0c90bd03f324d90bd0224770fcc90872ad3f116518938224c90cf1b4bd29d5f09a96a48419e5a8c960425c04c89a439762e4d5018c9929c5199a96821cbb14e0339760e2539e2424d50a33246897a17a0772645192e16a4f8bb3641020815fc9fb2e6785a93e13d154bd2bd2b051844a5a6681165199227caf0c90cf29c1211e4cf25c4f97a0bd13e5189932c0ba1f83583787e0d61d84b154154512841bc1ac3f0860bd10c25c6b1444b4658aa17a3284c84a53f21e65829d2d12b494d519a3256309f02f5910fc2185e8a114419a968aa17565cbf8ca51816a398cd5e4bfa1e08b4b44552555d4301728792924a8a81dc434b54303b8871464b89f52c04b886969435352b60c33425c3ba2a48523464031044a5a908a10630ee668af16a6792e0658648bd08c55064846248ee0730ee6a90e5180472969697a6c8d127c2ec991a41546789905a9b20f26593e0649165e94ead89f8d120e20e3781b2b39460d211c9f21c53956005cbd21c1aa438ee5180ee659464f88b14c75
private lemma k_H3_91 : ClosedState 0 238 (0x20b0008000004000200000000000200000, 0x48074000081464428000000000000000) := k 9 18 0x1b487835c68a7a3a4bd0530cd35cd904f8ab14e64835c4acd11aa9e8e92f41251d58d12b364489820ab3644899a39821e02f4853f04497aa39420715e49731c0914fc4b2ec2565e8c102be588754853f28e63818e3a97a04853f63cbd0bd0ae3b89621ca702245389690855d214ec17a265214acaf1cc08f1944b9aa07531c0d74ed211d2538bb2f431c5d9b231aa602b82f43b8d60451acb121ca112e63823c470ce2520b11c43ca720d4510390bd0cd364750268e25890e204ab03e8d736407c2888707d1aec798e4f86085e81b21f86f2c42c4bd25c0870fc37962508454b119a4c98e04397a3644706c89a224d72ac0a156cc700aa3884e0bcb13649f02a663a5a2685885898e5e94e3981828a9250a7112bc8928ea6390f03a86b14e9e8e92f430436899025d633062986b1c4809b23185e8d50495572f419a96929364ab06f071023a5a268bd0ee4b8608969293642c4bd2acc710d43039982039a2a60a4221a25cd909903b0bd11c21c772c40ce1d8a193d60c8903553926a2689c821d43272c88e26c98e0b90908d66693232400708c6b27caf05e84385706890e19c2326447012d070cc8f2ec1443381620d1135c365c4b9b22382f59736e08e118a60668668da2686508c3380a24f88e21c50c9caae09709c23b1e2986891ec183383884d13d2f44711ecf95691829cd5055b722041564f8771f450c00a54366d5f306dc8ee4398e0751dc6d83b8de2accd01f82d1dc14424e24e538ea27e55c6b15c03210c290ba3b849c1d5631dc6f2bcc9010d4fca58ea2b86f32425a32836992354bd2e4a3
private lemma k_H3_92 : ClosedState 0 238 (0x20b0008000004200000000000000200000, 0x48074000081464628000000000000000) := k 9 16 0x6b06b0b11dccb06931c1920de3a8b11cc196378da5086a80848fa1ccc732c6f0668de3b9620ee2bcbd00e6639626595648832c9f14e0ea0a629c570c907e578e603e1aa4080a86c881040866a0234ac602a8863a95e1481f87a648790c90c716a809423b82881b5150771d40af15c551a422a2a86d27cc903e93e5881e4773546b22407110c4513e1476641d46cb6e1230aeb2b76ab860cb18862aa18c6daae4ed7f12105ca9a93866a7606e5fcc1892aae4ed430d519ab1ace0450de1b85708902a96236c6f0e60582498719958c2c69d9235fc530650fa13e17204a066534756e53f04650758d4765c2c69684544b5c51d458a762c69face0b9960508322b83901c8320e224831c5316a2186d1d42d48083c9b627c8901903f06eb885e8658de1e4530330da329623b80323c8b132c334db0328ee6a94e43810731c3787905c6b0668b54040dc378c71c47707517a5392e07514e5e8224772d41a4bb0358f24041b4424630de39834972006477574750164755c479086579921922ecd9015c15d832bcc936c8f
private lemma k_H3_93 : ClosedState 0 238 (0x20b0008000204000000000000000200000, 0x48074000081664628000000000000000) := k 7 13 0x132284ab1bc12c33c5e8c627e0da12d1b44704d19c3b04d02c4551e4378e2218134d70651961182f468a7a3a424eb1849cd917a908e95fc22426b321d8c64c804d1b4d51963194e43829c9189609a2bc431011721ae51d5314c8f
private lemma k_H3_94 : ClosedState 0 238 (0x20b0008000004000000000000000200000, 0x48074000281664628000000000000000) := k 9 15 0x7758cd918e4b88603384321c4b98e29d3305dd3321e4b810d3645aa5a50809a328624889f82689483bb0a809254cc9731c31c0f260a4a43425649d0d1272668a9b21b2075594c14b49f02d4a113293819a90aa69f95e39810c771120991dc7507706acb98766c9320d64b90e07703345a8d23b8791d44392e23ccf08706d0ce2694e3180bd1d4408ce4489103e98e19a448608f1244730bd0368993345e8e602a8f12c46d8e627e19a588bd2440da4484b00eea1876448571cc9931c870608da0a187567c631823c93e04ca42a983244394e1193349e9329d82184384312d232bccb0d11823246dc48a7a07928420e238c392729cc703e8a64fa760792840a69d829a4e4f84b843b1a26a2f68a92208a92225c8755d3f58c2040810d23653b24eac84b99a3c8e90488b398724e53a760b3a7649ca71aeb18e631840849559097334791d210212556425ccd1e474b5619a0764b88f10c2242242f08700bc6f0cf05e338164882c4c7264cb0c10668f12444389932c5e94e04549112eaba7e1220556cc37659d5733ecd8489ae5898e238e61120b131c2041e497122e282c56f27ec4b7604baaecd97321c32e9f84949104096a4face0cd6314d4305ca1e4a42f2668f1684143494c10973340f221c478ea0cf2e4649129d8d20d121c0d24b82093e318004a71cc23c25c7519cbd02f52d31c609420de27c0aa968284871222251564418e90927404d94cc32c648c70c117208925c18c9911e2684b97a1825081bc9932c7500971e4488ca0f23890e29821c1349714c12e5e88e3981423689132c6f2c418e8a811c29af61d84889aa2a22a86810e3aa5a07935c3444d33e8ab2210e27d7f1c433e3788732cd948cab
private lemma k_H3_95 : ClosedState 0 238 (0x20b0008000004080000000000010000000, 0x48074000081464408000000000200000) := k 9 17 0xd11e4324850750fa2bcf10c10cb2c431c32cbd023d6d1a4c105585e906368478aa5c8ea04646b31cbd1821193043045e97202385322c6306b0a65198e06d0c16cccd9722026c8de3a84c4bd2156505c824c75364cb0214cb1aeb597aaa850ccb0464c71ae369729aa5a1921741962e55906d59c8709336c124ac86c84397a324831e431ca3899ac24e411c20c4986e31c0bca350c1d425d0f02f28cbda320a39061b8c756d9f018c8532c15c192192c191223c6b064912119460b936c9e80d23b86e15ca320d6b0c117240836cc71960ba3486884596731c091ac22f48558ccb21c08caf19d150c918203c8af17a4389758c4584b41068aa864e563296cf858c34906b59b20693046484bcd9085304648b967c40a662b210e042a5a49d9f22c558c60875fc5331d0d1090d2115144d70c70a386ba8663b3e0f20e242a2a14604398e35d9f2c5092f412636d33093035882459ae608182968369960c71963697acf97292820cd118218231c750c929c0631a4c124cb5
private lemma k_H3_96 : ClosedState 0 238 (0x20b0008000006000000000000010000000, 0x480740000814e4408000000000200000) := k 9 18 0x3297a928f225609d270650d92144883448f0592443708113f32c6c84098e5183a89301d9431357f0bd18e1b22c4710ca138668590fc8b21c043b42998ca10e24c6909c8d7116268e24b80d8831ae17f22c05122c490970cd0b11a2438691346d24c172439061d8658bb0a30999422457f04b89a6b98e3441545914c07c45851a0e0a114c5198e1780269f9060971b4429261b8de12225c11e2484789714c23c835642444b85e8c94cd3d0244d718e5e8116298ea05aa5246445866499a218e106488930c712334445493a9a0fd590bd16a979b24380543a8b1a8629829c1305382614c8b24ccd0cd17a748ce06966432d3107d08b14c2d4490aaac829cbd1a29e83783647910a4b81c56527e16525c33af64981c450c6f0bc126338a629c8b33408f67c6f12e5184f4a699a2f4e918c1723187d032ca719c33c6f24418c3a891815082244d922c0625d810a3881c4d91942c82ecc39b2269161186c88914c01f134288da4190e006d2144d22c2321c23c3886f14cb10214cd17a9f9393a4470428da08713f20c17a9e8c61b8154830c60f80747908321c408ce4882446728427a5e85e94f50c1e4214cd01c59f1e444aca0692144488e3192e06f0dc03a94ecf86e25e2392e10221a4b5230970ce8a9294fc102478970478970dc3385049718c19ae61222843f4ac252488a103392225c530669222246331d33085122284b985092b09707e9f8a60d917ab984489758c63055c6325c33a460bd07c338a788aa7e99825c1f09992e31ae649af6015485102638de25ca31ac19a31c5303190a20c6f0b901f46711d2b0170710d26681681ac23a563490a224630388d2638bd25c0871b440a5618c0d71d443a561723197a3648f00411c43e99a3a5a318c1763448716733400e8ce6c90e0e266b324c53f24c30e4289689ea1a0b94b44e50d1d40931d4304854b428696a1ab289392d0a18c666a6acf8e922c43
private lemma k_H3_97 : ClosedState 0 238 (0x20b0008080004000000000000010000000, 0x480740000834e4408000000000200000) := k 7 12 0x332b188604790a8a80f26692e23d2d058c6f25c3048f364630454550ce688810b522a488578319721d41314b4245094f47497a4b80b8aee9997a4b82147d10e2191e16a0b94b45eac6539061060318764382b28a92521c8324413f55d5303b00ec5755c834cc2991e5d822a43cbb2442a61b94329ccb
private lemma k_H3_98 : ClosedState 0 238 (0x20b0008000004000000000000010000000, 0x480740800834e4408000000000200000) := k 9 19 0x32c638a111e0cd28c508ea12223c6b0c729c14629ccd028853364508a312e63858ca304b5634648aa7e14e0270ae3182328d4332c8703b80de2b86b0ecaf14e66825a41d29050d3f4d496a2a43cd909f8de1225a99a0da135454948ce68996083a7e51c6701b44d0e2204570d623caf304930344791d422c2329f90932c2bcd13c44c408728c4b98e091946989b230475031d3d1ac4382e29e98e36460b060cb4f5b70988cb09710e6394619611625cc74f441c30519252a58ca0c146432c51a6242aca2621c428ccb09ea626baaa9689e822cc71963c82664b52924ea592f36406b2154b3050d1270368f24881424580f231b3e5198e32d2d0750cb1acc1494244508244499a232c22cc74f416555c330ee12e63820d55364a3454bd091a3212b0544257d55413449c8c8de1e400aaea87a3249d3b4d40c70c71357d21c1542760ab2aaa84288399a36432c1c425c6f0f2668b69b29da6a9687881ac32cb5866aaa5a5e819a2f4a316d25c2f4a11c4048897464c71b64297207728c2460da9a866439968a80fc0cacf90e204850969260bb21c2e98e1754b4cb2f418eae93906b08f1bcd7305252c411e29c830028ae51812e29c8b1ac0ca988f128c630bb08cabe4bc1dd6b28c1dc2ba3e85522c418bb18c12e29c630d61763384d0fc5d05a94e0b528c1bcbb23c18c538359464b835c9706329c1bc2f59f28c8b0a3034a5a539063a815c3b8638b91ac18e3b8ea51808311ec08d29694e2ec8104088929c28c5399a05d14e4b8a32f428cbb24cd510d0af22c0ea2c4748ee2aa2029e834a4a4282c4cd15e4583489e9251dc2f4af20ca30af031a7e0c61dc790630d22f46722413d21a3185d2f4589165384586908510927a4546928c1b63a8418a31a4af23cc9
private lemma k_H3_99 : ClosedState 0 238 (0x20b0008020004000000000000800000000, 0x48074000081464408000000010200000) := k 8 16 0xb101cc6d2c4cd01b473214bd04fc18d2321c538af1e405da7e2590e00a86b1f4ab10c14e438c6368b3894827a96a2a46494b2e252b3a7e041c87106cb976a385582acc74ec22a29c8751d73022a588fa63859cc729c43a860110438833653545429c2f53f485531cc991150251631cd3f01d96218d230b18d602046b4fc671290672c69d822a668d61151ae9c962a198e3981152aecb8d639850c4545e96239b360ec872ac1562c4730ce0ca0455434fc7307318cab079264cd0484732c4f129c22a00faae3590eb186309189183d03f2be26a7e43976418af24408712c21c5308510e31834807cd91e441c9f95e41ac65ec9f
private lemma k_H3_100 : ClosedState 0 238 (0x20b0008000004000020000000800000000, 0x48074020081464408000000010200000) := k 8 17 0x9f84252b090aa60b91044a51502d4088ea21ccd17a95ac69f858d5528687b2e4b81aa4397a041c6915cbd03690e10e5eaae4781223188b3640f44b41a5a345425a48c79354bd264bb004d4fcd921c364672441a25d8668e91bc8b055083a4220821cd955c8f2ac2ea368ab05da120484633345da6a3485590a968214cf1aa5e94e06b24423c4b54b3644ac1631b40ec198e69f92b21c41c2e4a72440ec0148923699a3a8a997a4b99e0ea1741d41441743687e4588f29cc92bc1725a849c05352c754b48a9b25e83e89f95e2463645aac622a495333249f
private lemma k_H3_101 : ClosedState 0 238 (0x20b0008000004000200000000800000000, 0x48074020081464428000000010200000) := k 9 17 0x2e4668078b463e98e35c68a7a3a4bd0ab13e4284c84ac7512b5fc4ad6d1c4809b208641c2642bc5e853b1a2daab8da12e156198db31c48a7e0992ec53a8e0bd18e4c8494bd29c2524293b24e55ab60af17a06690e1bcab12e2658d1223682bccd25a424d921e9584fcab05589121cbb53c7313b0bd132244c703789faae4c976086a7e5e94e0962bc21e9d81929090d65d3f28e53815e92803c0fb765397a4b84842ec58ada56c712024c820e56d3b31c5392239822a9f98e13f31c9711e29aa60b10810de488cf9326382882322699a3a4750264711541c40541f8231b407e4386f1544d0d9164b11125581634b4b121443cbd29c0e66390f02ea5a454174748ea14b31c6b0c729cbd04b89f31c87812e1698e43c750d64282486d05e8964c85f56f33e60c1150c4248ea355912fe3888692b404d918c1620a20f25e881244c705d45110238825c511b42ae5e80aa198151e2389b23a831cb1224ab0c70c798e5e8389b24f8a61b217a354630439ae172232588e955cab07516209a18c2b9321b20455d733e198e61bcb12acc710d4309a838a86ab81d4730bd18d9f0134793342c45e8cd172cf93204b2c46c9220530aaab833460a5a268bd0cd07d06d344648c72f40a6ad89fb0e428ea0b1962639120462424544d10d03aa5a4559104d5cb55c33afe389b2558438b902b2c39b2438609725584287323c2f4912ec046594ab0230669623552d13431c6a843821d5f2a613d57caab2e4ad6125e9f9432f4a70ce92b4fc4f406b1bd2133427e2f45d8e26c9320330963a89094e6495e06d1f42f418731c6897a3647d17208912c4395e1184b87d01b4ab1925888908c5327d23
private lemma k_H3_102 : ClosedState 0 238 (0x20b0008000004000000000000800000000, 0x48074020081464628000000010200000) := k 9 16 0x1e406218c710d517a2681ae9687610c14b4c4d917a318da0b11c4550550a20058862a8630cab681d865112808e643848c1aa9987617a3983c81231c4d91e57318c872440d921cd519e019e3a86d1cd6d134304b916421c809a20608f29297a478224091a429e8f26b8c12f40135731cd2d21cd529c0478fa2098202c92e3e8813344ac14eb3ac611208133474ac631825c5308106345473086a1880843aea22a9f92d4cd3b02187315433812e6690e1724488f4b44d021c5305c86b1a46325c4f86091e0cd21c1b4202202958d23192e1823248f0c11924faca016a31c6759d6324425c398c60a713eea84f8188648ced080219a3a4694cc4b484a869d860823cc11ae0c11accd2441825c92eab90a066ab626825c870cd244324891c42c6a184e50d25a93812e4299a95839a42809b209110a3a46b09f92211210e3694e09729c494915cc7304b4d71923453d12d21a2be27a8a90d67458d4f4fd230638d11d23581ac9112e29824a8a909244538e60c71b24b886a197a55825c430334cc1793646906c8d235475007e9f90f049499b4eb296b1a47525ccf16305cac63494e31833caf0c11b20110ea2653331c13f21c5b4993346095e4b88f1ccdb
private lemma k_H3_103 : ClosedState 0 238 (0x20b0008000004000020000040100000000, 0x48074000081464408000000810200000) := k 8 16 0x86146378af0d90a31bc4fa4e11e01b4a11323a8de0764fa0e0b81e4519b20660dc23c4f8911e41aa3a9465e8b0811e265ab2f41b80e83e2186f02f4372444c8c65d8318398634d40f2368865a84886797a27caf21c09a0379b226b5624cab0911266580ec4988f21cbb0910932f46495e338658bd0bb1460ba24c4493e19c2645099ec384f8930a596a2ec1466a84799e324bd04393e6584f926b882208b27c67ab617608b13ecb85e13ea7a5e2b85e80572f43b05e87621ae204854f02e5eae20885333c97
private lemma k_H3_104 : ClosedState 0 238 (0x20b0008000004000020400040000000000, 0x48074000081464408000000910200000) := k 8 17 0x19227c35419e9ea2a484bd06896a2ec3245d90a01f9466489f2bc10f3453d0a3454325212f4354935940448ee668bd25c0ee6a843422a1f86e1aa668ee648bd28c1466485099e5784789909e97a6a84fc8f132679760de19a43956ab81bc4397608f097284bd17267833c770c66685c8cd36d2d033cb519a43824ccd1dc176a59412721475d5652c211e27c3241919eb6864a1213224ccd021c3b2ec57810e668c91dc4c4bd28c498188b527c16a2b932e4824ccd0710bab32355312029685a82cac89995d53119a86827d4f4557105709f12643b0e348324af19ead808616a24c5186e1bd3f13e439566c804f82e9ca4612905d3f41c00e8a6518934fc28c9f21c09f36406e34992518931dccb
private lemma k_H3_105 : ClosedState 0 238 (0x20b0008000004000020000040000000000, 0x48074000081464408400000910200000) := k 9 17 0x17a35464a2a2425a84f85d89721c5c82f43b06c87a5d8cb13e2e817a5d8e625c27cb51a4990d917a1b2658b905d9aa32c6d86a0330764381dd3327e578ab33c0633225e87733c9724415604c976339261762ac9112e3182445190e24c771161962966493e4482ca555151aa9f84c80c97a18811521d532f46d87606f02f56b7246910c4482f491142578971263b8788649b200dc51364570b5b064494625c9f09722c7104890e3342182bc5197a0230c41a93e0a218cab1ac1924f8ab2242962ac9101884d2f49733c50ce18668bd4cca5926019d3324c5190e0219262448715e5e8ac8911a25584899e5d8da2c601243b09a3186f21cbb0678d92f4af09994b33c558339765085e83246908717a0d221c15cbd5c4d91dc0448863b8d20b510c8736ca3028c5d2f455916045487354bb0508ce55932af8348bd1562644585589a0d20ba5e85a93e2b83249f02b93e2ac230bd192578d60a113e2acc90a33345a912043932968c79a2364bb14f35617ab180cc12ca1132bfa0e0912ed6733d2b055a1a3541264384399e2ac6d11604ba4200863d3d244262518aaa5a13348515364454d102453d2ec0f22b9466a97a19e344b501468aaae358bb2e4087554d92bc8f
private lemma k_H3_106 : ClosedState 0 238 (0x20b0008000004000200000040000000000, 0x48074000081464428000000810200000) := k 8 16 0x2e59f10cab18e3785d8ce06f06327c79050c6f2accd0bc15e464a30b894624d0102441798e3250101bc2f28c4c8912e5d50b109f1466c83c84c89a14625d0133415e518a132425c3553d0d51c4bd0bd15e5cada0ad95e28ccd4e403984615c27008c713642f27c0ae21d232bcd11ac04549f98e43d5b29e4f85785794217a4b803c1796205eaca63a7a4fac614225d531cc04a26487019a0e6380088961ad071f4270ad9b23993e2ad230d71aa0071c415c179ae12e6a97a0af25c5599a4987606331c21a0c72c45182a3a85d09c05e8464f8ab1f44894f0669562ecd719c0660a105e8ea57cab55c270a10bdaae2aea18932ac075fc2f431d5f35c8704999a0da6b92e2980321f80383b07eb6806887e289620b10ec871cc0020ec8714ca1122638668638c9404929460218521bc509922f4af1dc1aa5c8b6827c57ab61d86a9725e815d532ec8f
private lemma k_H3_107 : ClosedState 0 238 (0x20b0008000004002000000040000000000, 0x48074000081464628000000810200000) := k 8 14 0x4c82c46d1c408936c58a025180ea1cc9905307d0ecb11b4ab0db2bccd043a4210e1dcb11120ee0de0e2328da07736c4f8ab28c26221c339b6264b5094a2a4348508a93f43491364085365153c4cb0a10a21ac0deaca2a4341bc05e2b86b11e5784292522a4f9b60cb24a318592ac054145252c4c1060ab605313e2bd5b0ec28c1821d84f9aec39531c428c1443885090e1dc911826597a0a60a61d81302f0349322c4032896438438aeba8af5ec12d670ec3546086c8c15b42d412c3796265a7e3680e615c3b0a6388339965e8224d91ae0690ce5a86f3545e8ab18cbb
private lemma k_H3_108 : ClosedState 0 238 (0x20b0008000004000000000040000000000, 0x48074000081466628000000810200000) := k 9 20 0x6392e218438304970665789f4cc1dc478324a101f4170ec9911e5780754b4d5093a9a6c9420cd27a05d3303b4fc9731c1e44383e88510e1d8428c91dc31c608c95cc09710ec88e208f305254cc9f1cc1d425c8701591d437a02668e925c2e48f33c630488de0e64f8428430410f214227c870fa3a8272389251ccb105c0dc13e428de1181a41b92e13e43810d1519aad866d432e60e61784302f487284331c410a60a4a0428c64b89f2e46b06f009c7905e94327e0c8351cc3398e438890379620bd09384e63ae64388927c21c3792210a18231c6b19e1620d6112319720d65e9ae13b1a45ea9e4b8a613300f9221990e27c03aaea208f158c25c21a4600387e0cc714cc5309105084d21c4b8a63383584292e3187607519c35c6888610a2c49ea8605308602e4b9729991e5583981bcab2142140cc4fc27a788db59c6b8e6638af21c07905c730291b204a2247302b82e5790e0c71b40231346d1e4ab2640a63780bd4256331c8715e48804d2148758c08910ab1a4611810e3c85ea7ab18c64f996007032836094918ae17a3187610e37809a0bc896319960b8262404651c4344032168ca1642511212f32c1d29fa0231807c730ae2187643932033956399420c10348e6b689a2e421c0e68386f10e678991563684a5331726889e97a479760d225c3180640bc08ac992349c272144b8de2be0940cd2763eb720c83641f98e2d50124a43864822a648b131c6f15e0d20d24f84f95e4485e9220c703eaaecb82e4b8d60a190e08c99231c89122b5b2208703aa5a5899a19a5a8c94040ea5a842992928ee02b85327c578d603c8ae4f8c6125324668ee0588de0c64f98e26a0bd6ed2d27e838434dd86a3b90a06614c44839853086a8e50cdb02718e5589f3640ea3c8298772c4bd21c21a6c83b97a489960285012d42e47517a6a8db23ca3
private lemma k_H3_109 : ClosedState 0 238 (0x20b0008000004000000002000000400000, 0x48074000081464408000040810200000) := k 8 14 0x890871926a89f025c488d61e515023c750d6608b9494244cd2ac12e14887008634ae24499227c087354202449925188355c770c708f12e67833cb916a1152e4928de25cab03b9460214948f3240830ce4585c92e1824795616a15620c9733c1823a93eb284785193e08f59408f114298431a414d871d418e9291255a7642813d2449733c5386384f84f54331c6b07886b98e9e94e4586382143c92e23c6b01453d1e47494e558224a70438ae489760f20b90e23584594e638c928cbd00a42045119c43c5a8f24482245e8bb14e4384483994e0288f2538ce55883244324558638570ee4282892221ca30214c758c224439464f9960ee09f22c4b821c5592211522c9f16b0a651afe38828ccd0bb16a9a8a382ad3126a93a1a8085d8ab0ab28c079214144874549f32cd9
private lemma k_H3_110 : ClosedState 0 238 (0x20b0008010004000000002000000000000, 0x48074000081464408000040810600000) := k 7 14 0x658c719a05a8f24181e4892149f03395608333c4f90a2d48f00da188e60db80e2148ea115631a47710c3c91212346427e80a7a0d29290a0bd0c404929c690138ea39a124794613d22a1463a86b4946681e2424a70328f22147d1ae9e8484731728a83ca1a5e8869153648b
private lemma k_H3_111 : ClosedState 0 238 (0x1000020b0008000004000000002000000000000, 0x48074010081464408000040810600000) := k 9 16 0x6d09922c51a5a071045a02b283881b879116ba838aaa3a8389aa9682ea3aa5a0ea49c156969295fc0fa3ab2238a1a6c8d106d04bc1a8764381d8d71bc21c8324c24215c312aa3c433c6513313233d0d0244870ec419aa6c8d11d25d88c8b281e55513f5d47510a908388d928c68c41814e3c98e0ae6baca0891b425c28c448b68ae174a71e47510f1a242a7a10f36412722cf1212a6851a5a0d112218a7a6a80ab4cd21073165484c71e41129092292831c678f21752e2594713650d2f40f243491a5a1060a31752444fa7a43485121494bd1a26585e828cbd06b2ac09217a908d61d423c4304389a2f48b0bc971194418ab0c46d4b424292831c6d10a9683684d3550904c98e36cf12e44940d253814d3524a499535cc4e523043a9a068ae6878a3a4e9a85382455d2be43a1a49575027d35364748f20a1aee0cb28d7b4d424e6ca1a9f821c251121764c84fd2109209711e1d8cb10c1123689710a1897211219621c3e83a0872ec678cb5b4d94b4b5
private lemma k_H3_112 : ClosedState 0 238 (0x2000000020b0008000004000000002000000000000, 0x100000048074010081464408000040810600000) := k 7 11 0x772644388b02998e007cbd08c6b58c25a2d4d920c182349264f825a3b99a1b25e8868484d931c25a3b8879aa66a020a606f14c750c719a359725181226c8d121c1e4378d120c12d2641b49321c19c4c89120c244533540ce2b8328244d520c872f4bb05d90e0cd0ea3b816a248ea53c8325c0ea19c8323ccf
private lemma k_H3_113 : ClosedState 0 238 (0x4000000000020b0008000004000000002000000000000, 0x200100000048074010081464408000040810600000) := k 9 17 0x36d211d20890bd134658da1464280946522a7890e08305e98e5190a01f28ccb0dc10e4f82f49f156458460851bc4180de6c8e23045c8a20432f429c870512144ac831e44e417ade832d2d22a5ca424482e4b5055926609023e817a5d90e0c70329026a8bd21c15c8528c16a3044199e0a33645c8b521c2d410c19e5c8b54ac850959823c95605c87911255883484bd25c0d6558a303708512420c5309a3a86083b82e06d20d3518ebc93e0ab2ec1b44096a0e6608344b50db3045d8ea49833c6b8d12f424cc123c690730ae10629824c731ae2685c8419960c71828a89a8ae224d90b524c510b90b968c22c6598e1729a8ba1721720b85ca6a196638d219618e32cd9083a42608608b90d118e9a96a05653b2729098292828cd91828695603056d4852d21a08f08f68c23c4f57705c2aa4f48b09721cc74b43050d19428c172a7a428a844818eb6a423c8c1494bd006d0ecbb21c930c08d216349c92a023c4a31066a816a299461aa53828c9314e659b61120f236c58c8325c07536cc10832d48f33c4101c52d242658a706516a097194344b51a428c9588a4389083794640820c750298ea338a70389ae27612d50d6724e3386094e498092538d20371d49304122c1723490a4b80430c4298d24285c8de5195609314e12e24d711c427651927404d504b47903c87710a3a88736c1331a47520c9733ccd
private lemma k_H3_114 : ClosedState 0 238 (0x8000000000000020b0008000004000000002000000000000, 0x400200100000048074010081464408000040810600000) := k 9 17 0x91810a0ec6589a23c870eaba84389f58c670564872e46685b4b919a8081b442972365214b436cc101aa6c8e24386386581b4711125d88b21c9104092221ca302b29194358cbd9960d64593e0d632c0fa0a8752f4a71e40ea6682f03706d03a82e208a619a6592607497a1384889919c0228fa3686e0810bc6724c3594e0ea0a64580a63a8d21f4851324f812692935104748a323cab05da5613b28e6386b8912ec608e2022cb90d4ab19e27c8505d90e10e488214ab28c2649f32c2444f81ae3895666833821982658354412ec9309308731c1d4c105d90e0871049313e23c6d027c2335c2e48f22c21c851346f024c7d0b38a34b48711e36834529090a5a2682687136414e668bb24c8b02ec931b484855982488264a7002e1a93228cbb14e4384393e3c86c8608fa24427c27d352fa3482ad4d2044946c97a428ca06e0cf1d25e8ce13e06e53ac610e1e44249102642090e3392629cbb04f8ae091134a722c83
private lemma k_H3_115 : ClosedState 0 238 (0x30b0008000004000000002000000000000, 0x800400200100000048074010081464408000040810600000) := k 7 12 0x12f1d4171042f41325399a39810c5e8d535c4f85e94e458638d513e5189586599a2e410e5d8cd1726a8cf07527c6f00970c4411d4710d623c1d41d4428d61722f4890bd17247892020a9a408334411d4334968d22986b833c711724b8208668e23388f114ab0cd087127335630872ec83
private lemma k_H3_116 : ClosedState 0 238 (0x20b0008000004001000002000000000000, 0x800400200100001048074010081464408000040810600000) := k 6 9 0x808f20a62086c8a210d0bb56431d391e44587a1272563784046f49418e32c671169a88a1210822284d05107a0671444d4d4b506799a2d421aaf92b07c0da2b84b031114062298a203103a2289a338928cd30485
private lemma k_H3_117 : ClosedState 0 238 (0x20b0008000004000000002000000000000, 0x800400200100001048074010081465408000040810600000) := k 9 18 0x479b63a403532c6d04c9965a88521c0c728c850449466586e18209f1324388900c487264cb08b2f46d10a11828c370428e214e24c5121c28c810751160438ee6d98e05a8e6499960399264b88329c99014ca19260408de2485328c37049897134732ac12e29c25c53ae23881e53d404d5006e1cc7510e6d88325ccf33414c5c8bd1aa0752821acd90464711d44399a304db06a81886a86e3a99a4980c41854cd210dc97039819cd75cc931026684b88f28c2045e9d2558438751321820ab24ccb1722981772b2ba8ea4983446d21c4d02654d2b2909125a8144a70cb0f40ea65806e4b8811242894e3584b8a63c825c710850c40dc4b8f214e338688678d52d45ca661560ce4c8a72ec831a43641564988f10c20c47a6a02edb92d4204cd24c21c4497a07625c479b26a80e24b88312411e368378e61064b9aa03490e20c6d06a98e4496a268182d793e3541341961b23a5a52242d48f56473025c670f2188130b501892e20c7915c0524487910c112338a608326a5a92d282ac84544d10612e20c790bd0e296ada3489692120214e0cb24c4089a116298835b42aa4f52109919ea0a6a0434b42ac22a6caaa02192622c97106968623899a0478863685e9165c8ea0310a233819cb51210971a4608623a80681323049310e4b8830c4710a300840d1343580c44d1cc1a47524c0de0683a8730c48f05ca7e06204c6720c0e22e4ab17a458da03681a00da5a4b8b50c4c7224451212560d9172968bd5d406905c379068a83c9aa08f10c6396a0b92aa9681449f17a8a8289aa002c8910c931b25a83a2ce0f23581b4b523c58c835b4083504cd1729a86a0368de0054d01b541335350c719a0de1cc2b2398e21a45348145415079041976ac858471202668b935410e20c6d101204b50f441
private lemma k_H3_118 : ClosedState 0 238 (0x20b0008000404000000000000000000000, 0x48074000081464408002040810200000) := k 8 14 0xf21d40f25d8ce048c87a62aa90a65871c6733c0c44842968c843ccb485550c9122ba90a1311cc653c40b131c6ca622e430410e63a7a13124cd959404133e498860194fcaa89208b13e6c8459823382186c892518ea1992c404e63a7a0c14642a6638d74c56503e94e2e4484484664314c45c996262484d7554854b4051a66baa620065312aab88ea1e418e9e90a968c143451c9986b9570f208354d3327a908574850ea10a090a62428f26385898296a4a0fa19c124a303e92562417550d552ca94824ab3878a7a3e8695841615549e93b6a5212144941a2d9a7a07957424aae9551440fc316f4242aa8caa7a4881ac41aaa5c82a8a84884ca7a10e06504d20c87264bb0a990e0268da438ca49821cf129cd5
private lemma k_H3_119 : ClosedState 0 238 (0x40020b0008000004000000000000000000000, 0x48074000481464408002040810200000) := k 7 14 0x275541cc578f20a342485034a824ec1d5470ab09312e6d8791621f89d9470ada765052104fa8e6db4e25a1160d7134934ec2454328e97982095906678c91761091146486485545daae4ec53096165ad0ab162968558cf4348504b90a349720ee24c2ec5ca2a097142638b94b4d5
private lemma k_H3_120 : ClosedState 0 238 (0x20b0008040004000000000000000000000, 0x4000048074000481464408002040810200000) := k 9 17 0x26655815697aba8c80cac783aaea6c9274e40a219c770499622457d2ca08622c324891a2077192224490490864b8578ce0326e412c310ce45aaa0674e408622c9919218821899065751d443c9190d0bbafa90909049d4140443c93a122468caea21a485652153d0b10a700de218a2458812ad650458c74fc30427e6c90e204db09706388600f8320c44306e4b89a15622c25c28db9034156458620b125c370ce9f96b5d41468792309e95627e52db92b290819820c33124132b592e04b0c70644322c2ac4c8ceb8aaa3a81e4870591721e4102a0921594aa9561095d4b12152d06c8a212e06b0a62684b8a24396206d1340a606cb11b2288269021a4ab163087484cf0a30066ca962518268338864c8de06f28c14c2881064fc5328c4590e21831029916214672ac25a2186442da909410c40a41910c3393225a20cd925c7508716233c33c03e458db1612646792e0289162986b08ca5a438a72ac0298ea068863789a2460eab090d161282b1820da751d3f0931226888a9a89c8588815544f4a0b2a05a0a233c58afe116648ba10e08124c53956116648cf59424ea09191191390a1a66bc82b8535c5556b41394849984b851b8e246485932bece8a089aaa82bcdb162968ba08717404843f554868da204512ac648cf594250b5a7e10e1a42252d0343250900923b8a6408861621262485552d2320ee19e2ad6515ec888310c9709912e3381646b0960db0532ac4d10c24c6722c7545406f22c9912b0da0e622cc71ae4b8a700ce1f85729c9724cd5
private lemma k_H3_121 : ClosedState 0 238 (0x20b0008400004000000000000000000000, 0x4000048074040481464408002040810200000) := k 6 14 0x24e6c90e1ac0bfa5a6c90e1323a88122c13200dab69010643b1944192608b06d264454910ecd921c0418766c9323c97609a5c8c9
private lemma k_H3_122 : ClosedState 0 238 (0x20b0008000004000000000000000000000, 0x4000048074440481464408002040810200000) := k 9 16 0xc909c9763240bb4d5751635742bd330658ca1d5394a426a9fa460559769aa4e6c84a48530400cc8715e2487328c3c8062438820cb114435352ca32810c870871123382ac4f90e1f48b010f4c5552cac890110c971d4c70190e610e9c843a7e10e14b0ec419161b49902690e589766c86588b05e44d1b4788ca156131554b1214b906b0ce0ab10c189162824284080de498ea2b24293e157276505212ad653052d0ac8a20e6464c905caaa32404baaa1e8a658b5a1822323655905ca32348625191724088c992b282ac870ab204588c49413446ca6a08555410665812c733656d07324414e2ed412721629eb2a12932c6c83981b8de15c130d11822c57f08b3245d066d1925a5c8438bfa3268a6a1821261a2438304688ba168695b408312ca71765caca328188a089a1644a4ac8a205127c379922c40b22646489a1322b822cc914dad0789590b41429492742422c6d819819b3a51b8e0de12332c2d02ed3d3446095e10e15c2466885653b5b46f5fc64b2625a1962ecd1182325790519b218257816992af8ba1460d9182c1ab20558db1acc10db344810790cf21a6c8358933445d03c4a32e4c95942504998204d3646086207e0ab74c3310224824824c410d395633c8709336cd904988b484c1192338218554d90b590678892518b0886ab212d464949616a424248d59252435ad0c909a9b232460ab204928c5397205728d096644649eb2a19214e5cb3a42802ad6564443364c70c88866092e3a809313eb38ce15627cd705183a9b64f8459620764c98e0ce25c5799e165554869766c84c8998d619e6d8638bb28c096429625c8348b913f2b60a72c5550af0d29e94148c2d65653d49c8c9921211d456ca7b3a04f90a0514b491b0eac891464868b930424458c998d60fa3c814c9f0c124cdb06b0a6116378772c4d105515
private lemma k_H3_123 : ClosedState 0 238 (0x1000b0008000044000000000000010000000, 0x2048074000081464408000000000000000) := k 8 15 0x14e418448ce127025d8331d2922425a6594e43819d4d1255fc305670578b334460a5206725a6594e498112c99b61821063045c9b6126668ea08f564029b2694860a4a499b64084ac3447aa864189a91d0534a1a524953f21e7a8cd24c8733c3049693504b9121726584898221a68a520971d419c30565043acecc9268a8978c72ec224bf83446092625c449b6334cf2ac112284690339423a8788679420da28c811a2499aa1aa1a2305150810673441f4d524c10a638d529c9f092a02304c9
private lemma k_H3_124 : ClosedState 0 238 (0x1000b0008001004000000000000010000000, 0x20480740000c1464408000000000000000) := k 9 15 0x12b2ac0ea558a722c1c43a8458ab6849703283c8b10ea3788084099e33809131d1b57c788d655827cb122c5306b14e0ea29c2f49122c0d629cab25c4f86690f0c182f2ac4fa022ae0b9122558c94046b01bc9123c4b99e08b19606c0129d4318c02310ccd0ab17a25813e939254ec35c1dd99322978aa05149c14e939294ec29a53c510a3a4e46d9914d252a5a5e09696af20b08aa1ac36892b329d819c4b4b48f01502a8da22a488ee0559222890200f8a20f51b44933413e9392525e2a809e248d61ce2881246b25caf1d419a2bc3712724a2a91eb986680de2480f8e26686e22a4043344f1540118de3a99a06d3344b06da2a4949106f12201dc511b44f1d4555e421e4282a8da47a8610122a6680c81b4ab12e668d712c1dc33c7581346f0a21646d12e3a83386f2145509799a19633cdb05d8de58922076053a9a738f11444a48092e57b2649843c93a9a07124466a8e0f549c122929294553b09f066a2a498bb504b304fcbb015627a864ec912c466a2a4a523
private lemma k_H3_125 : ClosedState 0 238 (0x1000b0008040004000000000000010000000, 0x20480740010c1464408000000000000000) := k 8 16 0x868f5282388911270751275047104295648a7a1a14b41162145553b1441c43787921d350793d412d32d710ca31a5a459c49d9910f6244742464b487afab4891b12d0857d7d23ac8aea4280f22185543c0a61564989a9fa6a9e9620389ce3248709708712e0c4b88e207906925c45956688ea0a21991b42bc9393539c6d9a22fe1271b6bfaf2489260ba332624062ccaea9a846c9105c8764787392ecf8565ad08f08f6541512d1756b2c51500e29a91d5cc0ee9a91d64c911d203b9d63584895611b11b5e49124d4316667823a0390e0f22e4ab07933c4f4c908e90e14d4b43c8912ac09380e43a3a58828d57324850ac83b8588ab0543aa7a938b68750a395767453d6d0754f53b05c9b6a6a5a8a8ac91b12f236a688783a89349d3d35501
private lemma k_H3_126 : ClosedState 0 238 (0x1000b0008000004000000000000010000000, 0x20480740410c1464408000000000000000) := k 9 18 0x30e27683863a8e5882d2519620a1946658a198e8085d8004871755a5014a4b91d20870c419633c8713d35cb106394e032ad2519620579460ea4f99631d0110128667853901067a02c0a525c8638cf3a405194e98a8e6a8da18e038a866b8cf0a19ae25263aca16216219d47494bd1aa3c88d836a4a20c27e02d21c8919e4885c4912841221c4a32865898e0428f20a319eac8f52c41e4a121c14620c550e23489d821d5927a919290a336a2464a48364c9132c48c948258498754ec2ba5893d48d2508912d09da464b55921c10a4f8932c47135c0588ae6585e98e1566b9460ab35c8f12e02147120224831d015a55908709f31c6b94609f31c679b611214625c850ab12e5e9623686b8db0570a20870ec490cf13c17a638db20c11cab57c19c1243684f1bc1b6448cf20d9324406b27cc71ae18e11e679b624e2441225184350c245232c4552e41434f48db324a423cb909312e34835836c8f12e368162438ca1a4a113533265422c5d8923a8aa0ea4f4a0822c579d60cb22c5da1e2869fa6a1629189aa363c833c1aa6a49c21e6782bd3f21e9a92736c48c0c74fc87a6a48d954f491344172204a306b05e942518599b62a82b24b8a32f423cbb1e4d509197208f12328cb92140312244293e083162439420a10d61252528c55325150c703a9ae2ecab04188732c448a727c28c1795552d13f49421e8e82aa5a9e827e91819845a5a24a4f5234ed9312309d1532c47449c9fa4a08547449c49c9688e92a7a27e8a98e13f25e658c72ecb108722a0b14f409fab24a523236c9a2a25a46c25a4fd3d23aaa846c96ab232648a2a438454b12e4cb2f41124083a8a72f435cbb354172ca82cc326604252451524c2964546a97a2acbb344f1
private lemma k_H3_127 : ClosedState 0 238 (0x21000b0008000004000000000000800000000, 0x2048074000081464408000000010000000) := k 8 15 0x214cd06599a9f92105799a18e2f4162658af3353f242538a093505e9213c53d2ec08f604c91ae04799235d2110eac831c6a97a3253d057932324cd0459961166484b86093e3c86884b8991247599a12558c28668866b1a368649d69e89f8cd05591e648d74847509908b06d1d63a95f1ac22c14c4395609eb72458b315c22c0645306635b0617524a9e80cc8b1569f8aa93d50d6f17506c4cd19258d71024587565214ec32c5ca6a2fea1ab65884f5970358c631d5f06917a9f8244305971ad6f04fc6d334638d520c24424443a7e5fccb0c9afe4fc3546b0e70c70cc324875b432c648346ada7617568d3f0cd8722c2761a4cd18e0cd2c4cb3aca705c8aa97a17a0a71225e8f221d590332c53f0b9055972305595040338f2224990cb1a24888f5ac92a7a5da2a17a18e2c6c18488b95d5150b130529
private lemma k_H3_128 : ClosedState 0 238 (0x1000b0008000024000000000000800000000, 0x2002048074000081464408000000010000000) := k 8 15 0x4b54707912934440a7617a2b64288108324a478991169383ca360938db4548e9a23341a4d540416a3345ea2a17a949120b9a5a0991c42f52549d3d022c4f0a6116ac95715424eac82453d202ab8ae0ccb16c9831d15202acade0e931c23ccd1572f55b4ec0668aa3787343c23c9151c23c39815c730973347153cb10b104b4bd3046a91e0688731a4c7196354992ec0961c45d8c71e45a88d85e85e84ed0f23601e15db30baa76d1abe22a46c87b263c8e621e41c8324425a46d4723ccf
private lemma k_H3_129 : ClosedState 0 238 (0x200001000b0008000004000000000000800000000, 0x20020480740000a1464408000000010000000) := k 9 15 0x8521ca712e04098e3686b03345e90a4388929c03103acb9071ac3392e0278ea1bccd1624795613518e23c23c23c551722b84b90e9d81a96f1150750da588a721c279560de0d43042ac538da06a63ad26d916021d834049f0608325634f46b0670678e24888f10a6680ea038d2749560d621c33c2144c98e4b845458d2d1a47394e0da479b61222f24383c88727ccb09f0cb5fc2ac27c334ab454750c886d972495150c70cd2150122432c5e94e458c60b50c12c44fc3499e5384489731c1326380c921c31b420094e4582f48910e162112358cf2440751bc33ade08931c4b81b46f18ead88645818e458892145e84484b88617a8a8d20cd182428748d27594e0d24c9560f20d20cf1629f91b2ac9109f81a475a7e46d9706351ca721c2c44ec9904380253916658e611e31c0b1244c70970c13249f22c17a438b102896233c0504492e0ea4f8911c413b24e58889454679720c10cd18e9693b214304e7404ab0968bda2a4f87391e6d8a609f09f156156c18adaea3a8354cd1ad010b502690e26447a5a67816a9689a27a324e729c1568082f40bac798e9e842a8e5385a821c9914e9699e128788bd0478992ac22ccb40418e9e92902f5794b44284639ca7010e5c8d52d463a5a1ea6699e2182c259c1b663aea5e5014d412ca6a4a4a42f418310c750d65585e94e112045afe4485e94ebc98e938638658854d42052d43c0c95648712d3351b45483
private lemma k_H3_130 : ClosedState 0 238 (0x1000b0008000004000020000000800000000, 0x200020020480740000a1464408000000010000000) := k 8 13 0x15f1575d49684f93d4bca384d41768e867a6a4a59943c0c726447a5a51d2706586b1124fa5ea5816a9694e0c9534a5a021872969692751c94a5625222a13e9ea4e0d529c80a5e27a4d4c989392f29c4d48f05e8b51d49f1e449c24e879074f49ab0e0668e949c97a7a4d57556c2ec4bd4d0689ce13e65a8e0968870ce4c88f2ec80a968d831d4f09706893e0864c897454750c90c917a8a85a8b917a949120e708b12255831932324cd17a3264fc4b416a949014fc8d8466394e0bd1569f92705e922264d10bd14b264cb2ed63
private lemma k_H3_131 : ClosedState 0 238 (0x1000b0008000004000000000000800000000, 0x200020020480740000a1464428000000010000000) := k 9 17 0xb51e53f23617ad989781ac870bb0448d2204c709e1882886f3053f08746c236678ce558348489960f20f25d8db2bc439320f21f415c2c4ab17644867827e18eb799a3a4692ac910cb09f9962ed9b0b103c8b2668cb4ec2568d86588a9ae9f9564394e1150589ea04c4944d496a9a575c729e9f90f33c0d60b2b78d20512f47d069224439560ee7592e19e0de0ea19c4389f99e199760c91b4579b64782ec870870ce2481e25da7e4ecc70589560d3a769f85e822a588da6681346d2d4ab17643865cab03c9621ea55ada10e0f2588c961c8b29c32c276658bb22c17a248b52bc19cab012487102658ab29c990494cb12c2f42c4c70b132c8b007c638674fc6b0c72ecab0cd0cb2c419a3a4ab1a4a724405113263a760d712d25646d971ac06b69d3f29cab0af18e15ca39b64bac60f12f4558990bd0bb1964c8ab22c116a3868d1528e49c430495731a4176218218da1764d49393212768c8b5b53f29c0e28a88a855a023588d849494a2a0bd51caaa5a9d821d6d0810812ac6d8d29f83353b27e9394e0d20e222c6b0910cb1ae4c90e5daf20ab2642ac12c248c38d1a8e3469f84e539160851125592e22a2249f1d429c448538bb4052b04ba2a08b31c5591203a5bb3461197a13b334ab009da351c24a69c4955f21d3f32ca701194e17a22c35c87264559760f21320ca27e4acd529c8705387d10a6689e9d255819a5392213213b236d184f42509a9f94e4399608799e4b89936d731cc63
private lemma k_H3_132 : ClosedState 0 238 (0x1000b0008000014000000000040000000000, 0x2048074000081464408000000810000000) := k 9 15 0x80818a86368388658f219332c09332c5cb3236ae200caaa368116c99963caca5e8e9049d7311b2cc1d63ca46b689a8aea52ca822cc70ac93d48c50caca5a4a4cb1951ea13222c791c4bd12709aafe4880ca27afe0642f453086a1848a465c8116ac9990c4c94540931b4bb12513d16d22c5dac61d6a18176baa2a4fd23049d3b27a9296663827c4c90e18e1664f89321431c43831c8728422a6393e1255e49322c10e4c80ca438da1bc06521c6d0731bd7924cbb046d2522aaa84750f36623aa5a7a22aac92265843c770b1a4a50cc736cf113b15f2469e84953b08b1229e99627e20e2462ae9d99620e6ba7a33cbd04d51528cb9048caca7e8a99290824c6d0519963b8498fa04294621e4d49332c24c27a9a91d1015d44052d25d4f1c41969a87aa5a0a59969e9015d44b44f496b663251513d12612f22a808b925c1d4368268cb4f467956325990c42ae9a84781d5612ae9fa2a40467a4214f10c8a858c7314b0ba11523accb225fc712024b8404b30cf3ac8791e12d2462186593d1cc991e4cd0cf2c227eac92112900e616a422d691ab2252aaa762460fa03304d9324d3f048d590aab5a9489ea1a2a0f146c8a85651515b2b290a76047826b08c94fc6b4122ae848af22364555913d434940910931bc64abaa383c54352c5d50f474c1
private lemma k_H3_133 : ClosedState 0 238 (0x1000b0008000204000000000040000000000, 0x2048074000091464408000000810000000) := k 7 13 0x1a24399e06890e678d55d435c2845c822cb96642e44058100427a98901147202d88508cf202c086236874867862404b50710a10e2b28b50c73a46a8f296831c68a3a1a2558658650910328da11d21c9904bd3f21e9e922658a5897a7a68aaa5e85e81ccbd26417351c8724cd53c409921c9309e98e13d5643c54d4b44f523033d6721d292f415705d5951cd5f28e939234f4d11728a84885e85e8ea2ac8f0e924cc1
private lemma k_H3_134 : ClosedState 0 238 (0x1000b0008080004000000000040000000000, 0x2048074000291464408000000810000000) := k 8 16 0x4389aa9612d28e4b8ab4ac83836caf1562361dc9711e3982d53504d4ec9e833465a6a4f4296d9a76bc89d91b23c2841aa2c89fa9604b99a448e96643102d587224748923042cea383353525a12298a7e12e2ee3ba361476cd3b12d41d790cd23d730608af5049684d44d5992969092525a0cd16a90929094a9696ae21292cea58af63416a6aa029f81674d5b352d0f05948720ed9a76c992613f20c3d48a9221064c827eab8d610e4ac8390636c8f0638e60ab8ea3b818c4b1595c4aaa7e28e9590627e4ecdb25c10e7a852c891d26689492530425cbd15732c10e7a8448e9334658bd06d0e61c4c15e419a18865b3216a3044f00c57543c839063a821cb518247926132122378bb8418930832456719c1c45c92e0a14b5072ad43087849ace276ab8ee03c8831a4991226389d91b41cb3
private lemma k_H3_135 : ClosedState 0 238 (0x1000b0008000004000000000040000000000, 0x2048074080291464408000000810000000) := k 9 18 0x1ea5a98e2e416a6588793f12f2868e9253049304581393e638d701343390e03b21c9931cd504f89288b36c3101458d4ec0c450a7e9099203892e23c87025db32fe638af264cd0c1172166b79570518a1324504b9182928146b88e22ae78a5a1a29a929045ab611e3581b0bd1824f85c52105c53d344eb2cc042ac650d6b15c1c490b060191c450a8e5180bd5c4b348415ca32bd270658c90c9485592aa06d1d6668d6841b1a9086484ed212e4a350413e2ad59146a182ac4399a345350cb1256cd3d48c2ae9d8b19430c127c0425c87128c07613966938214cb03c9561564c99a0cd484b94d41966d8874a496a1e025c495acd1097284156458975ec25c3684955c09a558648ab10691a420179420f20bdd30cc49c648196cc8c96ac6b0d75bd6b28d3f048cd13344384f8cb5ec196669d68d8ea0a30a30ab90e1dd930ea658489ae5e8488a692314d0929d827a829098205d1c4055a6a9089a4c821912669268a86384544548711527ca3115284c909298e2e4d50354a311e4399a1460d5122122bc98e08f1ccaf21c30411621c608e218236af223c9f0688cb2e4991ac1821964181bcb909730420cb550c9f0cb08b0484eb454668ee0854546690e6481922e527454d528c25c36d73027e90a2a6494620caf06d8b509d9472144b9824f833515354b31d424a47415e4b8a136c4bce7304334d524d01
private lemma k_H3_136 : ClosedState 0 238 (0x1000b0008080004000000002000000000000, 0x2048074000081464408000040810000000) := k 8 13 0x658ce4b49e811eb29474ac8390616a19a1b86686686e4b8348da26225a305471bf04b5991b5474fc8d9075e447822acc832515182928cca5a4c53f06703a9262ec3b19646d0f14741c735cc43c658af91b21e43832cb50cd2244894e0a5856418ab02b18e2ac75a1e27e51d2b2364b82f4bd8968bd65c65cd5aae9f84d5974ac8391e05aa5aa693512d182878bda3641c26adf868d2d18287819acbaf68d9075e40e69f90723c9350c0408ee3c92224cb3
private lemma k_H3_137 : ClosedState 0 238 (0x1001b0008000004000000002000000000000, 0x2048074080081464408000040810000000) := k 7 13 0x38e0923a95f32c71c2ec22c9114eaf98e06b4946d823dd50bb13c75824c490f23a89291d114ab07308b2e49f30432c27a9090a30408914e3984290eac823c852e42425184f90a34a2a474c9019d3d16306b17687a6a46d1505aa4e8e9a210a22a49809e348d6172182388791d42361c4afb2a0e21e4750194534b0972345b304c694541d4b52ac28c9d9926689388da9a1592366683b8f28a8ab8932d4d5
private lemma k_H3_138 : ClosedState 0 238 (0x1400b0008000004000000002000000000000, 0x2148074080081464408000040810000000) := k 9 17 0x50c22c438815643055d034a86a3828c87051ada4589909c06d324608e210e408144db0692ac5a8c124419a2f57f26579043843ada6d8438911a4264304251aa5e8438993d44949d91b39d5f02f53f04fd8d564aaa76918348bd50c8f06903703b06e2c85a8d2168348da0d45c408622c3cade166188668e290828c458da408f109c0f131c6a96a0960ae18e28d8308329c8733405a4897a03694e27c313257903687a96a0db21ccd1165381925a851204348ab28c14e28c870b918e2ac10e6397a1692218e4cabe19209750c5197218d4ec2ad732865391e44853826487112348f508913222c27059caca7e4f4bd0379222ac850c139d5f0559222643669e8d60d529c4c90e16a0811a48712251af25d8b88428890db146cc9714942e259a420d11826da520cd27a68a6a07620c0bd22460aee538324a31161465c84f90629d910a30a311612d22460aee5384c976bf81c4d519211e60a4a022da3534aba7613e2654706d0836653d5b5270cd18d4842e6b785dd7b2d6ab855d214ec1cebd97158d410668d153c2e5414d40961a56517b33451a860668c95d4a1b669ea460b34ec1a2348518fa1cd270990cd1b668a6a1b69492d43c0f5485b30608304ab3341a4d56cc130cd0da05da4239ae650c0841021b81d8e62483528d9908b11e0e2519929f86082acd118266a363a80ce5857f2d41b4d10b51827a8264731060a750c51afe1121c5993340cb534aaa7646c0bd1653b05950c083054cd4d57f2440ab19c35429d7f12c09acc8e6668388909120cd19cd11a40e65a8fa3a80bd51c49c555994fd73286538608bd49413c8323c93
private lemma k_H3_139 : ClosedState 0 238 (0x1000b0008000004000000002000000000000, 0x42148074080081464408000040810000000) := k 8 13 0x11620cbd0a31164385e9261e23d427e6d96a4484c85a91225c25c2244bb4a0281244b0830835dc1726a368ea0992442360cd46c05d7b66493092a360864d52d04349d4305e8e60e65ec931b6b9843846c93a86cc8c958c6d13419210c35c638f25e8939410991220980692ac911146ab321ce6499a06b84e5e835c6597a368cd4b418e354bd3c53d063a5a155474f11310913040ca8e9e25e8e7048d6f13f21e658d72f435424c438912f4f10a3a6296a7a5d8278789320bd21ca316f2440e22e474a5a1765a8474e9304a70370988b2132328e616a3e869032cbd3c4344b510d3057903e9823448f24c15d31c38a5a0cb474f122529
private lemma k_H3_140 : ClosedState 0 238 (0x1000b1008000004000000000000000000000, 0x2048074000081464408002040810000000) := k 7 11 0x96aaa075474c111d3444482f427cc10bd3554703982147332c6a97a9e94e17a17a305590458a3124609722c617a35460a862ce36d470a197a9e94e0cb2f417a305590642f4205931f49304b49099635cb92251508a9a20b94fc9e95603690e32824415454bd05e90e2644c493354bb
private lemma k_H3_141 : ClosedState 0 238 (0x11000b0008000004000000000000000000000, 0x2049074000081464408002040810000000) := k 8 13 0x20241c870930d25582299e1b928c146438809160bc90e369265583a88090e3323982d25c454652c43d41153d0250ce8624d448c2d1d51526422c4986792209e94eaa8f525c29c6d8cf20c890af9234f411248a2a048d552153d13d454cb1310b357c12249a7667892892a7e6b97a1761761ad4053b0bb19324d3f4941755ac19e168f2ac813e3a9bb06c2ec4f5044ec665930b0ae6398b6857aaa91a7e8a84953b4b4c10305233d419602d35c585554fca0827d7f4ed2304f09251a2a33cb9
private lemma k_H3_142 : ClosedState 0 238 (0x1400b0008000004000000000000000000000, 0x1002049074000081464408002040810000000) := k 9 17 0x585732c628617a3253d2aa5855f1955042bc124851220915d4ab9a23346aa6a0a1a6a504d11822f5291291355cc124a32ae9680fa3c833d692ea489a20b11d4cd0a32e42ceac89faaa18e33c2c46d9822e46ab5a2ae2e2ac8b8aaab6831cbd1929ea4a1b309aaaea1b260892020860340c962668c11d41326686d5e52d1712d2554214489a208626a244a32e460a529d84c8a709f0912ac530bb0530b390ecd9561765ec2455758c5e429d7550c7315928e141252bc87550cb190613b14ebf82f57f176bc87524c192518a1075146284850a32244c85e83795648ad60b91b4668538bd1a22ec7904f891214c167c14c1d6b99431cc2f4195790ea4982f5b10cd5a4759063385c825a5cb22cc80c834547276b48491b42c4c1205271632ea17a32427e27e658c72f41b4c921c1ae304bd1aa3cab21691755c53b0b0aea9f8161655ab2ae9f82ad714ed5916105859329c3aaea0b7ae2ba9615554104c8ea9a99a24a0ea0de5d826196334af1929e84585e8cd1e425cc12c523053d994ec595470b90850b485a489a20ea66a6a28651c2d61e54328eac80f2deaea0ca9ea55d752cace85cabaa084ed5b28232e345432ae9ea4e02f4156653b0b94d4a3a5287850cc719205c8c96c46d122ac819633cbd182ac8f22862c632ebaa822aa2b29f8328930ea0890ea168d5654aaa829193525a66814c1090a25c1e46382e54326ab48da0a150ceb2c51b
private lemma k_H3_143 : ClosedState 0 238 (0x1000b0008000004000000000000000000000, 0x1042049074000081464408002040810000000) := k 8 15 0x4ad271233d44ac1232c5a13d486aaa12f43c86a52024c6d5b53f2869280da324b11b69290d14321a28e50d251ea9389f8f546c75aba04bd1d4a409f475434052704052f1b69290d4fc4a48e85d9ea87aea10f4f48e9230879560268f29e9620ea67a6a12751cf512b15513d1432aa51cb115533d3525648d3f0aaa5e0792c42c467a7a9a867a56879275a4256b7824649d714fc5050f08500ee12e42b32b188627e49c8b5a411625c851e4b119e9e828693ab21574fc8e9274f5015d4cd04ed310ca20e5548718e354bd0554b883aa76ba962668b28bfab20b91b43cae230415d21426242aaa658c707534210a05d5a4754d41e4f53342ca49591362608214a32e4b103046d5e4182428ea5da8e0ca2142e2b297a34260a522862d214f5a4750f29783a83eaca494c14052d
private lemma k_H3_144 : ClosedState 0 238 (0x80000b0008000004000200000000800000000, 0x102048074000081464408000000000000000) := k 8 14 0xaf18e1626d9320965386483251523a588db2ac49429c9ba1a02643f0d419a1ab1a36a2a18e2ac134df94e2183789909c2ed0718c13e09f32463896087b326388a99a6dab605ea52448bb52c3252b04f4a72b6c18046638c94fc6309f0c929cdb0a704894e66956b19060a70bb41c57d1d4f42422ad5727e063a429dab626e8682f55f2c60e756cb1aea9ea2a27a2b660cc718294a461021152245893209ea2a3a84f46da2a0e931d292240a6119624f8535832c618e3048511507331c12cc11aa5e94e16207520c2998e1971b403e08d971d48706159727e8a88396217a44ab618e19a304850872f4a72ad430bb0248e6688c704905e843d011d4d103796266a761624844b23c2c42c53b099023c790ee269622592218e0753355b2acb3
private lemma k_H3_145 : ClosedState 0 238 (0x80000b0008000004000800000000800000000, 0x102048074000081464608000000000000000) := k 8 13 0x34443019a438b23a86f09192b21c3241d4cd182278da1233346709595b10c4344f8404588ea2ed754cc2e52314c0674cc410750348431f4a7334632ac05d1d4174b14041e427d0115726e122a396225a27258976608408550550ca05306c12c751e4489626680ea668f26a96605c956264750cd01e4b317a9ea2a2122ac4c9766884288095e0958da12caf29cc909f14e00d8f215852d8f15e9586309ec18664794ccd920c12313912cb10a38ea688d52cc07604d05eb3ed1aae5989c826ae6918de14e05898259aae259760bd02097a3a8996ec2ec872bc73
private lemma k_H3_146 : ClosedState 0 238 (0x80000b0008000004000000000000800000000, 0x102048074000081464e08000000000000000) := k 9 16 0x11523a6d8c61020af32431cbd0412ac6d0ab2143c9060412bc1625585731c1561e4413646a8e616a3340762bcc917a418bb0558960128a20e4ab1762180cd17a9f9566c84545a95e364c901f06c99a219b641810cdb0d52ec631b422a5e80965787920cc91aa3980b25c95612310c2ec5e8766c8db2148700d6318da638af036c690726086f0c60a08ea608d12cc8506490a1ac3190e031c609563688514c8107510d22a3c885115034a2a42821484a2a6c82d47929cc90790da06c8d23246d03706d06e348f25384286c8aa4480aa558531f414e1b23a44121406a0f8f201f29c6d1a58f04f0358425971544f06e3689990a7398e06d851454750454bd144d93441541b62027498e3246d2e48327c3345388a88718c3986686890206d3645c9125586c858419c39a426c94e0de15e29cd91aa4480f257a2a17a0762663187a886368550908b9ace318e66c84f473354872ec1a42f45a88700d21a83e6394e05e8ae638439a25d8f20db1a204fdbb15d8f29cc705e98e17a689762d47305e87329c0694f4d92ec6720c0c72ec7303998e36c89041a020348d120cc71aa5d8b11e406396a448e6409664c85888707316324603c93f4f4b39b23446321c579760c10310a22054331c1ac1ad230c10ce998de1a24381ac5386f3042f43045aa4204f27e4e4c12125898e10921cd11cc29c28608487236a7a484c71ac0bb1acc10cd46c6f0a719c632ac1ac57807a5590e1563184297a5d86c89897a0d65584c94e6384f51504c97607a6c83268831887046cd91ac07e6c94e5599a41826473056c4d0c198e334572c4772cc91
private lemma k_H3_147 : ClosedState 0 238 (0x80000b0008000004080000000040000000000, 0x102048074000081464408000000800000000) := k 9 19 0x20cb53446a85985991e6089e8305372c6a685fc28d752f634a8618e05134469182cb84188b0e60c11cc2f45c90617a3acb30bc17a304791e20dab61460693046890a1a2418871329982f48310a0c11e451b320f2168305290db56451afe18247a8e8a85c8c10c10458d12f41a24181c57f22cc71828a8ea35855828c6f0c6638c90c105e8ea398630ec1b618cc11923b80ed0d0793541ac28d7f31c24250d15057434c90ab1465e90e0724f44b4750850f221a96a2a14214613115c1e439b5602f1f4e75ac0d6c08a5a5acf8a202616558c2cab1a5a398389460c806c870fa0a21d4269420531d4268d209a388da638b50a0a2a649061aa0289063c8989465e8c123c0d51ac418f202b8e64198e2d4993640ad947272598f2608d10608258531f46f0b31dc18e2982f55b23c344771cc8503c4c711d3446b11e45814c7588b1cc0ee648bd28c870bd0359a2458c7264b1028c14c6b0c602e8da8a815c359461b4691473d48336422c069454a3116419722c4c70d90a30c614229842856525172cb8a3b76418418631dd1503b8a658992448508214519b25e80711ad1d6447882bc398ea11e4283b88f1b46f075014c1f1d4478ce1151ea908db1cca101746d1dc02a07d1d1d4b530493
private lemma k_H3_148 : ClosedState 0 238 (0x80000b0008000004200000000040000000000, 0x1020480740000814e4408000000800000000) := k 8 17 0x15729632a5a26286aca27a27a34ab08f28a97a01915cbf82b805c7921cbb0bb1623882ac8709e06b10e34afe212b681095ac6915c0644248a9ce4381d44a41bc27a9abfa1a3228a956419013647481acb12e4c70389b20d91c49313d014d9728e96823c7d0f46f04388f594428ca5883888a8584c7434d908f2e4ab3341264f50105d8c6159404508ea05096a3340ecbb404870989b25ea1a0ea24c181405b31a418e2ed0126eb8a2a0869228aa126a845409eae238843a828a838a0e6c812622c711bcb13341d2438434839b23892531c31cb936c21a9289080ed2567c086a085053713349597125282dd90626e4586cd252151503ca4a43421a3687718e0630ec22a028ee59c871211a5012240b283ab1a9894d22441a1a21a50490a2a6c81cd250272cf90e92ae21374940ca1bc85474532c4c9
private lemma k_H3_149 : ClosedState 0 238 (0x80000b0008000004000000000040000000000, 0x1020480740000816e4408000000800000000) := k 9 16 0x55c34a2a085454b108508b1064a43ca2a5e84c83792606f04cd0118c3b0288c62f48326418c0ca18c5e93239c3b24c8701da1a2963684b55902ba569e97a2c48f36421c04d04b0c6328b50ec8726417a3c84346f12d1e53d2964780c61943b21c933541624998210d1a25e86c81b4cd11d0b2609ce1b222a434c136c93060926041893454d91825e91e03a892a664188b324a10d919a01e4d92ec5a8e60bb144930ec24c1b25d841c513345cab608759d2f1ac992bc17a588589420d52d46645e9224983a85d97a13d454021a2a8085122d372c40f2194bd03a83b8ae3c8652c4c10258f26a81e4750430758ea258652c4cd23c2f4012c371f4790e6608cd2c42ec458832842ec990608cd214931bc3440b522a73982334930478379266097a57966019a278d63c93219a4582ec1ac0e4599821a48524c0d4172869064886e17a2ae06e10c6b2c50703497a22a0f20850dc930f53652101953b2cc10c598bd1e4489626081762cd3d1e40524596268803b12c379a21c83c88b0d10348da1b86884e6c8ea04f1660b22cd371e44f48b2c40dc933348f05899a2ec0da3341e44297a6c817a2ec7916a419a247820cbb1a24885e94222c8704788b14c3183046b047982999b207121436c3d46b11e6084c81a4388da2d4d9334930872ec672ac1063785583981ac4f2ac8505706d059c731ac4f2ac5990603f0ba2882b6399622b86f22c16307565c171ac22c758ee163027056a18d60eb1cc5fcab4cc5300323a86b05c7316a4190e50821a3d4d91ac3646f06aa0221a344748868f51a22d4ab0b51b26d9060db0d55fcb39122990e09295622c3b8a65880ae21cbb20cbd2440bb18c10cb38e64388b0748ae0431211a5350b52ec4490e15b15c8b09989e55906005e3a896508e60d120c1aa1a2418158311c4a11cc5701a2419423988b1bcb3264c7
private lemma k_H3_150 : ClosedState 0 238 (0x80000b0008000024000000002000000000000, 0x102048074000081464408000040800000000) := k 5 8 0x28c4c820c9f1328086685a8cd17a8a92922407c1bc13c8f2149301cc9915cbb
private lemma k_H3_151 : ClosedState 0 238 (0x80000b0008000004080000002000000000000, 0x1020480740000a1464408000040800000000) := k 8 13 0x1e40fa0ae3c9b21d4d108a91608f4dc2c2435150a33547909ba7a4348536422cd12f406522c5a9aa5c8194a30530851a4399563ac14750c2f5152024481a46d1462acd901f46d03d22c2f01446ac691e4830dca71040a72e429c6920c0da5391609e06920c378da22c895e40108363a48310a3487303643b0da4183e87322c1063490a1a8418690fa448ea6383984ccab23c075256010a864dc751052d1340460bca71cc259161ce03482a3a8852d43792660827aa39334540448d221ca3106cb80870e444b323c8c14cc0b51e4429061cd473642d416a6c82b1e44549e91604186e06e19d21104ab29cc9
private lemma k_H3_152 : ClosedState 0 238 (0x80000b0008000004200000002000000000000, 0x1020480740000a14e4408000040800000000) := k 8 13 0x7384c41953d0428931c50d594242b08d98a74f5152f43647488a8178b910e245710911a4bd04f02989e6c9566386c89e94324c0911ac6f0b923cab3344f44d50104311607d0ea6c8811942f47903ca025aa1a1120931942046f10c21c448f217a45a2a06d14c29a50d8336a3285e8f2849aa14e2240c4930d91d263824c21a8a9022ac7133431c6a9726d843c8505c85a45851d090732142e4209168a819a9d91d4840ee23c431168a9120f1454316b5a0201891e34a6e6c80f48703342910c1242c82c86e1aa2190e23c6901c54321c2e48b2f40a08f2cf90e23cd929cc9
private lemma k_H3_153 : ClosedState 0 238 (0x80000b0008000004000000002000000000000, 0x1020480740000a16e4408000040800000000) := k 9 18 0x2f46882041bc890a21d9aa43819c04605c5105a92d4d41a4f522a1d86b21cd904cc6509eac60f299876439aa4c80bd0ec372443443545319c07a06d08c2baf26c82444126627e0e2b9933364688764392603c90613f05120c358f213f4d4652ecd90150ca2ec0ca1e41e4288fa45893304bd0398672d409eae643881194bb09e9011948b354034a2a6a96a17136419471032a7a0690f54345406d21cd941c24d1d334db06c8ce0d22d43c90e27a4580ce349b2419925383345d80dc1e94d1b41a89086682a06a148ea0bb1d4855942ec304db1013357f02f66d8d260a6e498236668bd0a199a2f44124c344bb20c1d85c8bb0418448d61b9072440ea04a488a60104c11f4488850ec4186e1828392622c6f03c99a06c85612ccd1724881cc3347112c9316313d202d584983881e0ac4b22c66419cc10f522c0ac4591219a2f49305c84899acc9321f88d84cc1046d1f4359822f411420c5d8b91440e634982488104d92243729c0928f510409c4f3040b519c4588264a4213929aa192316104f0cea1af620295803ca722ccd23cab03548108103d0ae5d90603b2ec45843484a62494e701761e8da4182ed9f1e4bd03c9126d90e0a1880acebb8d60d92023589283656359cbb1bcab24406c8bd5c43497604d364db21c3643c80f86f22c830d91dc990731060371b43b8104ab1cc890182358076289b24186e55836451264910bd08110c1aa7a8750608fa2e4bd0bc17a558c90fc8b29cc7
private lemma k_H3_154 : ClosedState 0 238 (0x80000b0008000004000000000000020000000, 0x102048074000081464408002040800000000) := k 9 17 0x1561a2354c718219205048515e648b918e4f81e4c919a5183348717a488b09328a81324188b0830a25c98e9491206720c14c5e85585e9066390e2bc15b19cab17a10e6393219208321cc72844b4454150830f14548515e08321c0fa4190a1063998e08505120c55a7a4e4c91213049f0064bd19a9b89b81747706521c5709f17a3346b65c36c03243afea39466c831c870a389e94b1e4bd06f2ac9108a810c870e6368bd36402a8a9a210e6a9321b25085c8439b2519760cd2043783345e90e5585e80c88a9070bc2b8a21560289825985d9060cd2cc5d9a24288b1bc0850e6289820374bc578732f49f0d91aa0191b42ac4c9a2354bb21c4109908b2ac5181463280aa2a6c8d52f42f40de4288b27c559820252288de1b90a22cb364c09a0e42845d0cd475150344bb17a3051505406d0de6c9760439462cd65334344bd1957924c10e424cd00c9b218815c8301743103241866813ccd0345121c0c434852ce7192668ee2182f49f01b8d20638a202e418864245309e438498ee2482f4344bb21c0918862890e0d93347728c03714c278d24f8439424286088902f12606f27c518d60a35fd4745430424ccd4040c72ac872ec8b0998432ac48cbb19c75
private lemma k_H3_155 : ClosedState 0 238 (0x80000b0008000004000000000020000000000, 0x102048074000081464408002040820000000) := k 8 14 0xb121c430429620e615620c851166484584288b5fcb398e1561a42cc5590a22cc106aa2a182224751625c93e15e0752bc55b2e005c7321c4c48511626858902638324853042146c9765082149f08690a59808a86f144db19c9f04510a12127c03e8a9b62895e0214d39b6348ce5598208d8a220ce700a443214116b28b3a2a06d214d919c379562cccd0af2ec930f5162087212404d93345c8bb050d15266668424e73245d90212610e0871e4893245da3a0868831441269f8de2bccd0b108921a43d6514305115c39d33454c94dca302127389a638304db1aa4980f57d06f2145f4250930de21c450278ca284692ac91
private lemma k_H3_156 : ClosedState 0 238 (0x80000b0008000004000000020000000000000, 0x102048074000081464408002060820000000) := k 9 21 0x870fc4f92618e064a304594621821c9288a05909e868bd21450cf504307e049b321f82713417627c8712224c4b093024c8713e368c112c4903486f2444f5a404d4547a90209321c450910933045c8d107c2446f04989f304244cd1a21ea8208524a21821ca7146b284f831c4f28c0fc935742f48a8369b2ac831c8513224d574b41a25e8c10608bd454b93c4ab06689a21c1761893209209e5e9461b22e44d40ba2582f42e84d29c8711628d5f04b0ba2080aaf2b485d8102558e70f4cd115345410c709f1266ca5a0452f45c9e236813eb598e048972639b6146669121b23343640ba1299a2e45dad218e3345ca5a172788324182bc4d0720398ce4c84c88327c4b04493e1064c8ae04628c6f1e405899a1765c8da0830f21f9165381e4a70d92ec2ec2e4db2bc990890d522c12cab0458f2116364f11cc1b2344c71724193e006a2a1122053b156638448ab334a306084a07330404b5a46d3343046897a2084584581f9822f4671d49314417a085364808e609e27c438bd20cc705e98e5d839893304a1
private lemma k_H3_157 : ClosedState 0 238 (0x80000b0008000004000000800000000000000, 0x102048074000081464408022060820000000) := k 8 14 0x1061061226d89921c0a764c731666a83996207920c21a212454e721c0444052f2c4a302c4651b4141584ac9ce518b324c1464392211629c5793266843c8508708691528c83126b2886822a9e94b67c0f253ad6b88a193b43cc704fa2a29cd52f400d93e428811cc45804c219160e619c9f14e4998218e0e606d20c8911653842829c831d63993e04199f4f47502b266a1a43d3d23ab284389e94e4052508e820d3d24ae48d216b4f492ae28a9466481d44398e2cc0512cc36cd91cc4193e10e488244b324cd1
private lemma k_H3_158 : ClosedState 0 238 (0x80000b0008000004000000000000000000000, 0x102048074000081464408822060820000000) := k 9 17 0x13b03e4c4ab1643280d919226886668669262ec6d1221391b4182269d607e21d2301340707e0bd6904101f86387a18e3689a164ab19291846051134328bd0b2956609264585e86503683c88601136c2328c4990e2b80a23a91607d0f25588910c11660809610d3f2accd24c6702146a84548527cd92f40ab2144093e0432ac9312260827c370518f22b98e0812ac45992398324850490c92151508a83d47931c6493e264509b216b1e4438428960e602d0c90dc9f1e4570811323394e05e88a6c9760428bd04c6d8ce49848cb581e4c703c886ad6b29b25e8668c9204115324d9021c69102c794e6d9460c71cc0940e84f1e4990750324510fca722c14e17a2ed3f2149310c0871cc4885189e0e62149f36421c29cdb1390bea3a4b5430d94fcab09f95629c993340f2264a7032885594d91a25e82be2b86222c2f4d107505d06915c31364bb0638bd29c5d9720c8114870bd0e417a2580f29989e1c93e28405d08c5109a0bc3241e45d0c91348714602f22c438334871222682448702f43d07c21b1e3282f41f1022e89617a3247302045122c6729c0674fcd918e5d86c81f8a70558af10c086558af19d3f3345d92636810ca31160bd19a9e8988cd43404663a5a428174c7099334474c917205731c6d84742d3241502494609e458ea02331c6d840559324854541432e4c70993342ecd93d431c1468a8a732525224830162838e62b82b95e10a28c3046895e14666824c8509e348de020c6f09613c8534424cc127cb3
private lemma k_H3_159 : ClosedState 0 238 (0x4000000b0108000004000000000040000000000, 0x8102048074000081464408000000000000000) := k 6 9 0x15b12d4dccf09698e3352306d16d1342aa9684196a638d1069024d5b504cf3351b0143272ba956679064dd1d0bb04ca7e26e474cf48501
private lemma k_H3_160 : ClosedState 0 238 (0x4000000b0008000044000000000040000000000, 0x8102048174000081464408000000000000000) := k 7 15 0x1761814cca11224984048733c27c1294348e90e2accf1766882e82ec8f1323c86583c84c8da27c73a621969090e10624c0d127c8303b9964988f1cc2ca3c9d62620498a6b39870bb2ad6d0ab5fc23c4c5a308da8e4a56d1348743c4a41d49f08f0671cc0cb2b2b08ea19487284296878b0a7e98a1a0791069589584384c92697a1e1261262bccf485013641f413227c8311e3a9722360ad99e4c80875ec968cebc81655546cd9484cd
private lemma k_H3_161 : ClosedState 0 238 (0x4000000b0008000104000000000040000000000, 0x81020481740000c1464408000000000000000) := k 7 12 0x20c638990658d120c10a714711a2558994541945781f51527c06890623c9f1328a8ea3584246f08521e4247501569999a8d887925424150850cb22c15625ccd23d2d037a2a28825c850971c4652c4090906559220da0db1bc164319564291e03190a5588325ccf1810458836046d09292d4a4ada12454bb
private lemma k_H3_162 : ClosedState 0 238 (0x4000000b0008400004000000000040000000000, 0x81020481740001c1464408000000000000000) := k 7 12 0x9d8f522c52c244830489425051525a43822a46c8321c459326c822a4948321ccf03c80da2b84d1e48f04fd1513146cd92448706383991613d4548d90e23cd90434d952cf52640691949100e22443b1944190e4c9265d81e4cf2cc19e3c824d611c4cd
private lemma k_H3_163 : ClosedState 0 238 (0x4000000b0008100004000000000040000000000, 0x81020481744001c1464408000000000000000) := k 8 13 0x2863c89ea1217602ecaf4ad011e414225ccf424058c834fc9ba5227e9199608b21c6b8252ba9396549919e5d8624b0a52639b28684c8b295d31c20c1ae63a869f8638911429d8194302808f2658679666d83c823a60561574c680de4290e0272141874048f14c4716159479644594c6832cc70733656d284b10574795840a094208aea584130752f20ba0d234ac3ac23c859887aeaa088e0d295d1e561195504af4f51507902661c9563c91e0c728e8d867da506b5051508f10e879322360ad886559161161e443c432641d61ce4b80a08f2ad8866c916558655612824ca2a3a86c82363890a1567392e08b10e659321152ac2cc364ab4dc8f2c4cd
private lemma k_H3_164 : ClosedState 0 238 (0x4000000b0009000004000000000040000000000, 0x81020481745001c1464408000000000000000) := k 9 17 0x1152124782c8a12b613745486b0e5789082882646f156aa843851d551347946c55c9c81751c5611434c53f14b28e87a521814fd2343406906eba92213245840490b261d4404405216e47909307915e4f84f89922c21c3a8b1164a14545b44245e4aca36908bc84548b286b6a029699604cc6590650931050aeab0a52091a868693d05589f5d42424f8a320c2428792322c21e298a30b10a20e628c7502719e42b3210d0655b419632b02d8aca43827c5590e22cd7101244a113d10f27a80a828a82ac3c87307114332c29a399b64f8a190d28c32c9921c43c9185d453156438d722c15687923028d554845b50121c06d27c4caf234906968595210032ac9064f899860496806a194d2ad1b0585334a50d3d4c716d09fadaad8073284b10d2b09414f410e33c21c994fc265334042840da31c7111525680843d4b27e9893212324ce701321d5951c56126255a1a16209921a455954052d013152c8726431cb146c10e28cab132869ea5d8bc809a8daaac08958134ab0f28d8a39cd4556108dada3d45542364e5550a418e4c8f2b08e210f14448c23d1b21eaa84cc879095552d09f9230b390e31d1b21eaa884a5a55823c2ac8b1d41261e822c4ca36425551094b47114f11b5f46920d2102ac6d24c0ab24c6d48411e558458690ba4193208b132057265c110479504cd
private lemma k_H3_165 : ClosedState 0 238 (0x4000000b0008000004000000000040000000000, 0x81020481755001c1464408000000000000000) := k 8 14 0x870751150515049733c43c20c4d0af25a8a81c490a2a3a812e498eb1b42c824c4195620e4255b48446c1c4368c72ad4133c9908b09e08522a4590e0ad90a4b47523c21422c24c7d10a0732ac990a4242aa8498a351c4b51532c1cc2c8f508b12608f126428520ea2152d5541e89a08a04f214499461152ac8b1c46f023d3346c11696a2a7388d8a79551ea1332ca28846c6ba8e4cd551090a20f53d1593d591022d7d0f496ada38822c166aa90a0a23ba7a51c8aa6e4b88a82aa5b5610b30c719ec382cc6f03b21cab644710849612cc454cf4dc9702b6ac9391d4b308d96d1341d437a6e5591e026996b0856d55424991e4b1
private lemma k_H3_166 : ClosedState 0 238 (0x4000000b0008000024000000002000000000000, 0x8102048074000081464408000040000000000) := k 6 8 0x8e85a9a205d1b611e669a28a86686882acd1334971224980f20ca399326397609e23c19a22ace90209e23cab244cf
private lemma k_H3_167 : ClosedState 0 238 (0x4000000b0008000044000000002000000000000, 0x81020480740000a1464408000040000000000) := k 8 16 0x4282ed3121c7909f99e5c8e90498cf3442f2c892204c9b20465c8639d2908419a20e74cc94922aa8688669229580871b44caf26c9294c492a360d91729f81466a83d2043645ca02345430b099a12e10632c572e4334d153c163344db0d9485374540772051508a926808244bb14e08f214cf2e40823c93136429c11e679026684e42456312b5d4670f268a1a2aa04899e4190229e90807d054930b0a2a349022443c9aa12633c6a89792b5cc0ea2643caaa1262ed314840411cc99404d9020ccb33c2449707527c479a287823c7501d55919c931760c7454244bb04790a678a72e4102bc8538ea12353d153351d
private lemma k_H3_168 : ClosedState 0 238 (0x4000000b0008020004000000002000000000000, 0x81020480740000e1464408000040000000000) := k 8 16 0x17694a1201309912223a7a09122c559b68a802c914744dc13e4285dd314fc58d0f4a442523027cc70ae4186d8a32ac1c436cd10db19e08b58cb0a8655c26e4caa6d28ca28621e48d3d10f4054110d26e0830f420c350ca208258ea3ca2a03493e2651b09ca5243d0d3d448480a5a6c88a8458a31151ab4fc97a023580ca43883264bb19e5c82443ca7a0369320d12441524c1164c8689263aa2a05101a238a864ec6724c13ca32ac2442868d92361499364cd
private lemma k_H3_169 : ClosedState 0 238 (0x4000000b0008000004000000002000000000000, 0x81020480740200e1464408000040000000000) := k 9 17 0x9f29c0910f48333c36c21a6d8792ac4f84184ccf52ac1e44193ee3846c244338d23c88790d2620f5555211c422aa1898834aee8d93320d7f03ca420e61e421e2628d9063488210f50c909311c56d04cc9fa828a81a5434b50136413e3581b24387525c0d221c9727c830d922c559a20ab46c0a74cc91a428e820e4847929c26690a02969d2048af2498f5036809c6529c20c93146438354871262020e622a38b3e122268ca0a767c7901e469144832641060e63784731c116278ce08b1223c94e55831c339560654549690e73806d0ec871c408ab3a6a8f50f49133cd909104182a40418e558cf434d910a68846c4851d14f2aa9698e344e92ec0a449825c559326c823c8133c12d0a47502643b8930a4751aa6c83649733c2041464b84091b4cc930ab12b584425213640912ac970a1a364999ebf81023a85182fe4c8d125cab4cc9307a8558f24b81e88124ccf644710266d9afe6c81acd904fcd919c932ac02047124db314c22a1343592224cab33c8303a8124755549907506b264458f201dc970e63486d26421c286264832ac7914415524c9703d20c3c849822a3987524c9710605a5a41146a87a6c8795847110d023628af27aaaa0792ac4c836c6a90e27a5589e932288cf6441ce8691b0f55fc2ac236bc8a233d915049108787525c1c44cc879ea558132594935dc21e425a70995847495620d3d13327a83a425399a13f31c3343688545421406d50c2184cc534fcc71aa808d612e041a3610d3306921a8a99a0418da3498e0d26b94e18e1ea6a8d12ec2042ae1c83581652d19c1bc9723c4890a12d2acf533cb9
private lemma k_H3_170 : ClosedState 0 238 (0x4000000b0008000104000000000000000000000, 0x8102048074000081464408002040000000000) := k 7 11 0xda4392210e51810e328da4c8bc83288e825c4346d65134106ad8b0a8612286a2a1062ec6ba525380a3194cb1ce3681464385192e3282ed910491090971343eb22aaa5a428438a388a0959554cc854b4cd2c415620c970af0da4c8132559064899e0a314e4384549f1564582c49905894628828c8708a8de4581a0588db0b25190e2499a0bb14e458278278de20ca321475
private lemma k_H3_171 : ClosedState 0 238 (0x4000000b0008400004000000000000000000000, 0x8102048074000181464408002040000000000) := k 7 14 0x454d921cdb06c9b6398048abe8a92d364454cf21c11b25a439b24f8a720c13225a439b229c8b0c70d921c0d91cc349061152366c92d21c9908708120ca70cb815c650de1d81d80920c86d0ec65106bc90e499761790f448c25c97a1e1268aac214e33d413342ecb3
private lemma k_H3_172 : ClosedState 0 238 (0x4000000b0008040004000000000000000000000, 0x8102048074400181464408002040000000000) := k 9 17 0x10f0394cc9320427e4c8d14f458441c8d81a12141c5851b5949696221e123256b4a1a12b21a1321d6439935f43d584d90538459023444d0558cf1e448a7a0aaad28e8aea36003a9691d20e24ad211b23ac9a42aa88e83ca36b0a6614623a2988e895a1e288458f29e8cf2c42aa8790d0b0aaa12343487ad214810c5591621e424971e4d921439c22c810278624c89e961242043a766c825c430ce3483903409684821c9309610e33c5910c14c6721424c588d11241ad46c879b212640821e48d0d2366c814c932056102644312e6c9a20a321c14cc89210533641910a58aaa08b2040c499504290428a324c39c8b10f2b21160eb22d91242b4822c8db22b080ee4b84f48b59419022d915a466521215552c40b2b22124870850820dcb125c21a4b824a2a499a21a2554d914409946c849b20495e40ee4b80ae4b8a3124854cc25c2496951cb10212bca426c80348b12e8aada1952050d4b47512b058a5a999470908555212ac484b156c12f554a195614e2ac934cca3a360ea58448a1a055a66588cf41cf5
private lemma k_H3_173 : ClosedState 0 238 (0x4000000b0008000004000000000000000000000, 0x8102048074440181464408002040000000000) := k 8 15 0x1623c90904988a1e424c67a128682c56908b0af0547909d99631c6d8678af16604732c5a5572ea9e82a4882c41951447d2124985887527c48ad2504854542ea9f82c6a3aea0e624d2f43c564ba90948c26410e12d3f2669484252f1332ac73a460e60511ccab19e959762660438991b445087a6242a526382ec958321762526788a5785853d21a07a2ea489091941096c56d031c58a864dd6d21a3122ea0aa7a68819c32a7a0658b16ad37236b6ac2b48ba83908697f0391620a80e4b6ac23aab20c846c9ead2849428a89c85596d2645882ac850791562646d32c0d24f8aa9566388d83683695d48495aca17631d3343c26648d6112b66421eb0a72869ea0d8962b6887a02090a1e4556d0264438776a4694054f0a143422c116bfa1e23690aaa0425155b42aa8d8aca2ad09621794248da4212122aa7a026583487a9161b410955521202558e704d2c4bb4b4d9
private lemma k_H3_174 : ClosedState 0 238 (0x10b0008000004000000002000000000000, 0x408102048074000081464408000000000000000) := k 8 12 0x182498868608f16d446d795d475039049872224250639463aa4a1e221a474929922ea1611d4713353d03c4412f4608344bd013eb48de2ad2f304930494cb1ae5c91294828c6908b0d21dd2d043992304cb0c12f425c25c196a09326682c29192d50430a5ed23276789462769e8ea08d90e2e4d508d9aa668bd22433467ca30cb17a0bd5a46d0bd28d9924d150b4a1a3344345eaea043d6d4b40bd1a52906397f1c547435751d425248d0d0608668c11d4714b55506e55548c18e2085e9469492d4544b4116538c75bc46d15354d9
private lemma k_H3_175 : ClosedState 0 238 (0x8b0008000004000000002000000000000, 0x408103048074000081464408000000000000000) := k 7 11 0x1752f49f9391470538a33653f0a599a305394ac30419e20ac653c19e2e42e4715c436cc151c0da5c8c15052d06c8f53541b24cd4d0cf51d2d093022cc151d2d4e41d296a528d812653a720c74a421423cc133d2d4740935bd7515509327255428d5736494a5a46d23
private lemma k_H3_176 : ClosedState 0 238 (0x40b0008000004000000002000000000000, 0x408103848074000081464408000000000000000) := k 9 16 0x2f45c8d625a16a2145501a24b889364bd0b53247920c0e26c83646b11ed5843d4710e119160428fa5e8b524c22a6c823cd91a43647306909311520452c49559404d52d412b36c73b2222a25a23a9992f36c64a026686497203ca62048b223b81e59121c71364bd28c36c06b304648de1b80e26cb2e0ea25e6c8894cc1c4668bd03899a1543b0d10891045324c9706922a2666c8034a6e609b633453106498ce16a19a9693f39cab04c8d211543c9fa0212d27e4bd011ac4b49f8104c11a2808928252ce87a304410ea8a9260db24c22c4990e1463b81a84b5150ea2093e6c99612555c3349ea664ac9b85e8668b91ac12d2143c99a55812c34a7a07900110a668b51a47510e41822a349a2266668c136c97032c434b417a438208833353f0db27a99860a6e4999e24625e454919254fc365330959153641e411548d5f2566c817a3ca7e73b460511e44e48b10265ac224625e9f86ca660cb23a3c83c81894636c6904708b57c116388ea10f40460b5219d08ea7ab28e20ea8080a66ac2008126068ca116af88a8d56445ac43caf88f65d010cd0a30bd10245897126b28192988c13642e4669ce32cb5091b5a091b566cabe8a85a8b905ea5625615f365c91a497b2e6ab4604e26e8a807e55847926d1a662c654c4b49492368d3f5dc4303c8d5454968969ce1153641226c8bd60428c304472629684fcb539da313118222a4a41d0751c5b90389b20711826c8e76ac205815845929c182020b02488c158c80a5220296851a4a0db1469491d0a34940075d57f0c2aea0eeb18d5afecb84c836c69066afe5592e27d770bba521a28eb0612e28c23a3499aa38ea0b1ad24c52d24a09936c066bf9469491d14b0d2a08820d921c22427e418eb21c910224435fca305dd15364a757d331470752d60d229e20a8e96853a3a878aa8574abae296836866828cab182cb9575551548cc7
private lemma k_H3_177 : ClosedState 0 238 (0x80b0008000004000000002000000000000, 0x408107848074000081464408000000000000000) := k 8 15 0x419b27aa7213e24c6aa620cb4f41e45e8b54c52f0668bd574cc82f2a6b060752f44fa8e28e0d567ccb8595053d29c21c2144c44c54768c16a20aa6498498b6a821d6262305651a34cce927a4b99e07904f8a0956348995d45a98e069112498a70810f25599a2ce60a02060a5e21db913d0668b540460b462180d70fa458cb5bcb3a7a097132a099a639b29682f6389821821825e898a5a0795942644b8ea2d5470cd0c917a32a7a5384382386b0c1af65588325c2240b54e47530493066a7a4899e8e8688ba85eabe54d791635642d46589308727ad295f1472d6c8a722ce9b89e82ab0a66426ed595627a17aba99930a51851d7524d3305e9460c10cf405a310131ccd0cd06399aa0a7a96a2a0af92f68c430cf055a0268ccd0d925a5e8459824b89c92d59c2ac4b4a735d2b
private lemma k_H3_178 : ClosedState 0 238 (0x400b0008000004000000002000000000000, 0x40810f848074000081464408000000000000000) := k 9 19 0x27a66a720b3aee5ad7953417316f2e6cb9a35dd7905e8f55e49cabe54d250d7ac653c28c6dabe10e28d914a428c5646dac602041f22423c4328c750479b6678b29470c156417a51a52928338349b228e5dc9309119a2be9e9560865194e0c94f46690615736ca68405575640c18d22a863b2e35d7508f3055f0639b64f5b30790648c72f44f9460b1b92348c136d4757412e12529e558eb27c7905c98e3541b2648bd1e418ea09015d435c13e3c8555dcafab25180a73655f2fecb83047d0608e249469172bb82e59d182a39b600f2cbac2388d12f42e66c9929eb322ba1955853d0cbaf2aa8bb95f0b2aeebc818117ab1aee5cd915854d17902456357d4d2aaac9294fc1d40f26c99a0b28de6692618e2ac1b2bb94e6d8404550d917a2d47928d7b4cc35c12e3a88913f29c7912d0cb0711e23a85e94e0d932c935d460d5928c174348aa849aae5dc5d496b0a25a5553f2ac584d5192668658584b497a17a22ccb0b4116658d932427ecb88e9ea460c14e42eae1a822721eaa083046f40441024da359c57458c23b86abaf227255c7591e02f48559c69075ace55cab0751266b8458558c736cc149428e6d8ba8428c736d991470b4a8ecf828da358d674a431c554b494128cac8af94f066b3aab8d7615234ec0991226389492d6756709f060d4d2820c119655a4a48d770c151d591e4126aa91d0a7956bd81d4418935353f031d012c2a08d599d196c89554e45dc7585dd1d282558a09323552d09c95529c2be53aee0ab29cc748ccd46c5ec0c91e53307967d990cb17a040b323c93f4941e51d0814b56703494e33c688538cf1a25c84746913f08958c519566584b84b92606724c24c3902155cab0931166598208f2141464488f1a4c936d37
private lemma k_H3_179 : ClosedState 0 238 (0xb0008000004000000002000000000000, 0x40814f848074000081464408000000000000000) := k 9 18 0x1462241754ac9ba027582155d04b90a14e404790a31a22aaea0570570af9923d5991e55d04b89133c19c930c912653aea5a802a498ea40460c2d4750db16a80ab20931d5610970852020790da7394e5580b23aaaa2d4931d6ba8a68498a759413e498a7405813040ca5385392678a6618251c1e451a5216a0ea2d4c1404146b194e2c6262b2894aaa2cacc8608850b7b660348ae63b06bc828d7f4c55d0d199702a8ae18e55c305376a44dd8160c5fdb355429c14e3c97a988c1931060aea3aa02b8a660c125c27c668cb88f33d01010e15da32d44329d2b0a701c4935bd7116b09994eba85cade9484a5552a653d4d0930a598280ada32e13329d795752f246968608c9029912079306608b5594cf0c10b29711475ec572d5290b50f533c12e1c49298249810c32460ac27394e999234e412e4581f4bba8e40417a539014746a8f55641bc4589f03689112ec198e33c25c458538539014746a8f5564791ac20c1aa4889f6741a4928f551c7384b43d096a022520e24f8a7126ce8d204054727c4898e29c49ae2b386ac6b1ce2beb3a964381b27aa7216329e1264054d246558cb02243e926265770751566385929c0ea4b81a4a092e5585a92667a5a0194e7057d8339cab16124d3329c0b2a9a9692b2ad010968d60f2214ab17b24ccf474cd05509490ac08083605550e757533246669390ab0574299568083a94e6380b91a46b07910a5592e24ccf0931d608524c4580609493e808cf084c14b4224f53a51b
private lemma k_H3_180 : ClosedState 0 238 (0x2000b0008000004000000000000000000000, 0x408102048074000081464408002000000000000) := k 8 16 0xde1225e8e724c17243812c498a21d4b108b32422c6097a5384a47a8c11e416221d592964583588b25c9f025c414b420d250ac9069184f8666384b8c18d60912f44cccd24c4a4cb33c25648ccd0a73c431c31c668ea0ab25245822cd919a328855942d2156c883c832d1d2dac19755c4b1296aaa5a0b10c1956b9aaa19aa085955523a998b49794b432c6385542a8510bd172b29561a20f2b6ab658a528a865855841893122659b212d454cd3d40b4a2a5e8c931c67a4a10819eb9aaa05894b5c455019cd95c4156458975d4754b40de05a558688aa11625c7533412923acc95658a2a03c8913645e99612d24c48cab334f526415320c8710104321c8b04b90e17a3247927c12c2126685c9224394e33cd5
private lemma k_H3_181 : ClosedState 0 238 (0x8b0008000004000000000000000000000, 0x408302048074000081464408002000000000000) := k 7 12 0x1d56303e85531d550bd1312b24f8998668bd4f4a093929c2645399e0324fc27a36cd91a2638b91829485e89313e0bd5c46094e0bd172b884998294860a8296a1a19a14f334574a70668b116f1d46ab222aa539b21715bca7a52968a790d12d2626ca129182c494aaa0538f21d4651ea9c85c9474b51d
private lemma k_H3_182 : ClosedState 0 238 (0x10b0008000004000000000000000000000, 0x408302848074000081464408002000000000000) := k 8 12 0xba90d2c208b21c4199209f4b431c60a4a25a8e86484ca5a86a8e095aea8e8648c14940771a2668668d15d50f0ab08b09d254f4b106890a1ce02aae25c8c14b452c9692b475550e7495290918c70c74c4574b69314b475060a520c711448c115912c43046509190f31c65827e5198e335711823aa5aaa831d2d354d9055d5f49425a585674a451c5c860aaa0c15543ca4a162063aaa58b3205190e2c44cad2505674a53b03a9920551d4b90b960c0138ea364c921c2d264946ac84e4365cd0751b2239563546499a0b49833442b23a91d645550c111d6444b5b15b43045ca4a58a460c960c16d6c5830aab06252ca8508929162255f23ac896227213f5549ca464b4cd4dd15
private lemma k_H3_183 : ClosedState 0 238 (0x40b0008000004000000000000000000000, 0x408303848074000081464408002000000000000) := k 8 15 0x658c90ba97a9582eeb0959555230a59471446482f52f43c91a623321462457503cb3206b36c51aea6381eaba83d57531c5eac69fa5226e09e98e5a55f05c87936d414cc0cb36d630db4cc9fa520d0891554a0ab24f5234542662669489ea466c8555710ab28c116c98f221e63996012f2a6aa96515595365710792ca2a69ea625e853972968a392309fac225e8780f239c855a41a314422c4b2ac4c9b2958958aa9b2455234f4042a1e3ad2b246b4899a2aa0810e6c8ea2ac1cecaa8215348c29d3704991619811ca5a5e5041326ca46ca84ad4158d714b459407958533049a7a5650f5d51d33447433e4fd2922a6c80b5b2a53d3f4a4969b263851d6310f27e9682a822d751d47aa56474cd12523a64a7211524c0d64884988b624ab19205588296849808a428812ac334936253304f8971ad2b36c5a41941264f8a74cc9fa524052f0930b927c4a4c752cc1
private lemma k_H3_184 : ClosedState 0 238 (0x80b0008000004000000000000000000000, 0x408307848074000081464408002000000000000) := k 8 12 0x6a99a16f4f53108503b99a1831d54725e2685044109d97a5043053970c790a309f29c4c4d90cd18210abaa02b58a98ca93b28e34266412e6caa6b489da7258aaa9687a8564c1554146978558a34cc9e96209c996325970608ea1823348551c32e3ba665381dc2c99a0754e4c133d1d05196155457cb09594f42b24f5911929c82c40ed7531c2ca5899a1012c4c11830b10f52aacca7618ea9ad25e407565d95276a0a5a0913661982f666a8218353d590c109eaf95628e49831d5528d334542b24049ca7a4b4404202668c15049792e19a4e45052d59c2ac2ad3335d2b
private lemma k_H3_185 : ClosedState 0 238 (0x8000400b0008000004000000000000000000000, 0x40830f848074000081464408002000000000000) := k 7 11 0x7925acc8364cb17a24a64ace1612142ac8b01e5554a4625616744b4bf8af977664bdad2051b225a5290c14946252d59c08b1f539129272b084287d1aeb4b06588474d106886c87294858a5a6584a4cb19e354b90105611f45c86789f174b5982080946349926d83b8a0af617b2a69c94148c1335855547460c0994eca3962b49794b4cd
private lemma k_H3_186 : ClosedState 0 238 (0x400b0008000004000000000000000000000, 0xc0830f848074000081464408002000000000000) := k 9 17 0x6084f4a15e55f066c2c451b226baca1821a2c8a72948b2828d634a52d0a0b2e51c122af85ca8205390e214c956451d615d4354504c717a96812e24da162412d06c68b122998214e17a51894894aee146afb4610a17a304790475732ac1cceb2c40a2154c90c92e4a305e8c95dd3d27c25c1dc1a4a75dc162498a351cdb09e86209921c671291475052d18263b321821345bc04d1dcd957ca7009e43afece81dc9733c21cab55c5d44a5651754f41e4134cf027c1f29cab565770948066e48d22ad751546098ec784e49481ac338a632639aee0f2b79560bd15425cb282c453624c124c3245fc51cbbaea1e45528d7b02ad3d2aabc858cafaee2c65d427aaaac835d654a53f4cc584ab97f0ac95b65c2b6b2aee055ab226aaeba829c5d0abb12558933040ba1553245c8ca0d91d449b06ba85d555068ada475390baaaa4e5612c415f2ac4c8c94e42ca58595504cd04b48b5bc28257caaade67d754f58f02bebaa52494d715f2ae06caeaaf95765432c66ab29c8b09652b20b2ac2bb95957d554fc12571da90a0b8eaa83c829cab126588bf849a7e519ae116156325750c1ad2588c1ab2ababa04321c4b81e92d022c48866bbaea564a70669322b24f4bd32d5348c304d685e8c10bd182d689a19331cbf84e58f55ca3aaa19a3044040f5690c14e59f09912e1d618e558e628e58ca35ac3c419a2f5a15a434258a72aaa5a0279b2588af9392de6386386c94707331cb10c70c72f4a36645d4ad8968baa72a385a54729eb78b482056968c5a48558d674a42aeaa83063baae6b8279c716d2825e557057dd75d41dd5735d8f48d3b
private lemma k_H3_187 : ClosedState 0 238 (0xb0008000004000000000000000000000, 0x40834f848074000081464408002000000000000) := k 7 13 0x12b5d4eb01945506b92e10a538f2ba85549312224a3d5592c22aa564b884f85549364c2aa288ea978554931222eaea6084b8a711278a661722f44acae8c102dec98328bfb26ca806cd76f4b155480a66b881b4b106b9722f5331654057915505c55552d370608b9555334a52d03b89355c2c5470c14a432458a6648d39
private theorem closed_H3 : ClosedState 0 238 (0xb0008000004000000000000000000000, 0x48074000000444400000000000000000) :=
  (br 63 (br 9 (br 32 (br 75 k_H3_0 (br 35 k_H3_1 (br 50 k_H3_2 (br 65 k_H3_3 (br 80 k_H3_4 k_H3_5))))) (br 39 (br 6 k_H3_6 (br 33 k_H3_7 (br 42 (br 177 k_H3_8 k_H3_9) k_H3_10))) (br 46 k_H3_11 (br 53 k_H3_12 (br 81 k_H3_13 (br 88 k_H3_14 k_H3_15)))))) (br 22 (br 90 k_H3_16 (br 102 k_H3_17 (br 106 k_H3_18 (br 134 k_H3_19 (br 146 k_H3_20 k_H3_21))))) (br 35 (br 17 (br 76 k_H3_22 k_H3_23) (br 25 k_H3_24 (br 33 k_H3_25 (br 41 k_H3_26 (br 57 k_H3_27 k_H3_28))))) (br 100 (br 142 k_H3_29 (br 106 k_H3_30 (br 134 k_H3_31 (br 138 (br 46 k_H3_32 k_H3_33) k_H3_34)))) (br 152 k_H3_35 (br 165 (br 76 k_H3_36 (br 88 k_H3_37 k_H3_38)) (br 178 (br 79 (br 4 k_H3_39 (br 13 k_H3_40 k_H3_41)) (br 85 (br 88 k_H3_42 (br 28 k_H3_43 (br 34 k_H3_44 (br 52 k_H3_45 (br 58 k_H3_46 k_H3_47))))) (br 115 k_H3_48 (br 88 k_H3_49 k_H3_50)))) (br 55 (br 107 k_H3_51 k_H3_52) (br 60 (br 88 k_H3_53 k_H3_54) (br 65 k_H3_55 (br 75 k_H3_56 (br 80 (br 37 k_H3_57 k_H3_58) (br 85 (br 5 k_H3_59 (br 10 k_H3_60 k_H3_61)) k_H3_62))))))))))))) (br 77 (br 90 k_H3_63 (br 106 k_H3_64 (br 146 (br 92 k_H3_65 (br 96 k_H3_66 k_H3_67)) (br 122 k_H3_68 (br 134 k_H3_69 (br 138 (br 92 k_H3_70 (br 96 k_H3_71 k_H3_72)) (br 150 k_H3_73 k_H3_74))))))) (br 84 (br 122 k_H3_75 (br 134 k_H3_76 (br 142 k_H3_77 (br 146 k_H3_78 (br 150 (br 50 k_H3_79 (br 58 k_H3_80 k_H3_81)) k_H3_82))))) (br 91 (br 100 k_H3_83 (br 107 k_H3_84 (br 99 k_H3_85 (br 102 k_H3_86 k_H3_87)))) (br 133 (br 21 (br 65 (br 71 k_H3_88 (br 32 k_H3_89 k_H3_90)) (br 69 k_H3_91 (br 81 k_H3_92 (br 93 k_H3_93 k_H3_94)))) (br 28 (br 79 k_H3_95 (br 85 k_H3_96 (br 103 k_H3_97 k_H3_98))) (br 35 (br 101 k_H3_99 (br 65 k_H3_100 (br 69 k_H3_101 k_H3_102))) (br 42 (br 65 (br 32 k_H3_103 (br 58 k_H3_104 k_H3_105)) (br 69 k_H3_106 (br 73 k_H3_107 k_H3_108))) (br 49 (br 22 k_H3_109 (br 100 k_H3_110 (br 152 k_H3_111 (br 165 k_H3_112 (br 178 k_H3_113 (br 191 k_H3_114 (br 132 k_H3_115 (br 72 k_H3_116 k_H3_117)))))))) (br 94 k_H3_118 (br 146 k_H3_119 (br 102 k_H3_120 (br 106 k_H3_121 k_H3_122))))))))) (br 140 (br 28 (br 90 k_H3_123 (br 96 k_H3_124 (br 102 k_H3_125 k_H3_126))) (br 35 (br 145 k_H3_127 (br 89 k_H3_128 (br 161 k_H3_129 (br 65 k_H3_130 k_H3_131)))) (br 42 (br 88 k_H3_132 (br 93 k_H3_133 (br 103 k_H3_134 k_H3_135))) (br 49 (br 103 k_H3_136 (br 128 k_H3_137 (br 138 k_H3_138 k_H3_139))) (br 120 k_H3_140 (br 144 k_H3_141 (br 138 k_H3_142 k_H3_143))))))) (br 147 (br 35 (br 69 k_H3_144 (br 71 k_H3_145 k_H3_146)) (br 42 (br 79 k_H3_147 (br 81 k_H3_148 k_H3_149)) (br 49 (br 89 k_H3_150 (br 79 k_H3_151 (br 81 k_H3_152 k_H3_153))) (br 29 k_H3_154 (br 41 k_H3_155 (br 53 k_H3_156 (br 59 k_H3_157 k_H3_158))))))) (br 154 (br 42 (br 116 k_H3_159 (br 90 k_H3_160 (br 92 k_H3_161 (br 106 k_H3_162 (br 104 k_H3_163 (br 108 k_H3_164 k_H3_165)))))) (br 49 (br 89 k_H3_166 (br 90 k_H3_167 (br 101 k_H3_168 k_H3_169))) (br 92 k_H3_170 (br 106 k_H3_171 (br 102 k_H3_172 k_H3_173))))) (br 49 (br 132 k_H3_174 (br 131 k_H3_175 (br 134 k_H3_176 (br 135 k_H3_177 (br 138 k_H3_178 k_H3_179))))) (br 141 k_H3_180 (br 131 k_H3_181 (br 132 k_H3_182 (br 134 k_H3_183 (br 135 k_H3_184 (br 138 (br 155 k_H3_185 k_H3_186) k_H3_187)))))))))))))))


theorem result : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1.H3 := by
  intro c hcent he0 he1 he2 he3 he4 havoid
  obtain ⟨hl, hr, hne, hwb⟩ := hcent
  refine use_word [(114, false), (123, false), (110, false), (127, true), (111, true), (126, false), (112, false), (125, true), (113, false), (124, true), (70, false), (74, false), (78, false), (82, false), (86, true)] closed_H3 (by decide +kernel) (by decide +kernel) havoid ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  exacts [hl, hr, hwb 0 (by decide), (bool_ne_eq_not (hne 0 (by decide))).trans (by rw [hwb 0 (by decide)]; rfl), hwb 1 (by decide), (bool_ne_eq_not (hne 1 (by decide))).trans (by rw [hwb 1 (by decide)]; rfl), hwb 2 (by decide), (bool_ne_eq_not (hne 2 (by decide))).trans (by rw [hwb 2 (by decide)]; rfl), hwb 3 (by decide), (bool_ne_eq_not (hne 3 (by decide))).trans (by rw [hwb 3 (by decide)]; rfl), he0, he1, he2, he3, he4]

end OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1.H3 :=
  OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H3.result
