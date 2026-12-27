import OMAStatements.S_oeis_a209266

-- Reduction oeis-a209266.R3 of A209266.
-- Credit: @teamwong111

/-!
For each gap write x and y for the least prime factor of each endpoint
divided by that endpoint. The two estimates concern the lower and upper
endpoint separately under the same weight (xy)^4. Each asks for a
weighted mean above 3/4. There is no cutoff on the centre and no primality
test in either sum.

The power four makes the test lossless. A composite endpoint m contributes
weight at most 1/m². On each side the endpoints are distinct, so a single
prime pair outweighs the entire negative part of each sum. Conversely,
without a prime pair x+y is at most 3/2 at every gap. Hence the two bounds
are jointly equivalent to the conjecture. Both estimates are open.

The two tests distinguish different obstructions. For comparison, if q
is allowed to be composite, direct rational evaluation at q = 1845 gives
negative lower score and positive upper score. At q = 1905 the signs
are reversed. These observations are not used in the proof.
-/

namespace OMA.R_oeis_a209266_R3

open OMA.S_oeis_a209266 Finset
open scoped Classical

/-- Lower endpoint moment. -/
def H1 : Prop := ∀ n : ℕ, 3 ≤ n →
  let q := p n
  let D := (Icc 2 q).filter fun d => 2 ∣ d ∧ Smooth5 d ∧ 2 ≤ q - d
  let r := fun m : ℕ => (m.minFac : ℚ) / m
  0 < ∑ d ∈ D, (r (q - d) * r (q + d)) ^ 4 * (4 * r (q - d) - 3)

/-- Upper endpoint moment. -/
def H2 : Prop := ∀ n : ℕ, 3 ≤ n →
  let q := p n
  let D := (Icc 2 q).filter fun d => 2 ∣ d ∧ Smooth5 d ∧ 2 ≤ q - d
  let r := fun m : ℕ => (m.minFac : ℚ) / m
  0 < ∑ d ∈ D, (r (q + d) * r (q - d)) ^ 4 * (4 * r (q + d) - 3)

/-- A finite telescoping estimate, with no dependence on the largest element. -/
lemma square_tail (s : Finset ℕ) (a : ℕ) (ha : 0 < a) (hs : ∀ m ∈ s, a < m) :
    (∑ m ∈ s, 1 / (m : ℚ)^2) < 1 / (a : ℚ) := by
  induction s using Finset.induction_on_min generalizing a with
  | empty =>
    rw [sum_empty]
    positivity
  | insert m s hmin ih =>
    have ham := hs m (mem_insert_self _ _)
    have hm : 0 < m := by omega
    have hstep : (a : ℚ) + 1 ≤ m := by exact_mod_cast ham
    have htel : 1 / (m : ℚ)^2 + 1 / m ≤ 1 / (a : ℚ) := by
      field_simp
      nlinarith
    rw [sum_insert (show m ∉ s from fun h => lt_irrefl m (hmin m h))]
    exact lt_of_lt_of_le (add_lt_add_right (ih m hm hmin) _) htel

lemma ratio_le {m : ℕ} (hm : 2 ≤ m) : (m.minFac : ℚ) / m ≤ 1 := by
  apply (div_le_one (by positivity : 0 < (m : ℚ))).mpr
  exact_mod_cast Nat.minFac_le (by omega : 0 < m)

lemma ratio_eq {m : ℕ} (hm : m.Prime) : (m.minFac : ℚ) / m = 1 := by
  rw [hm.minFac_eq]
  exact div_self (by exact_mod_cast hm.ne_zero : (m : ℚ) ≠ 0)

/-- The least factor bound gives both the separation and the summable tail. -/
lemma composite_bounds {m : ℕ} (hm : 2 ≤ m) (hc : ¬ m.Prime) :
    4 ≤ m ∧ (m.minFac : ℚ) / m ≤ 1/2 ∧
      ((m.minFac : ℚ) / m)^4 ≤ 1 / (m : ℚ)^2 := by
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < m) hc
  have ht := (Nat.minFac_prime (by omega : m ≠ 1)).two_le
  have hq : (m.minFac : ℚ)^2 ≤ m := by exact_mod_cast hsq
  refine ⟨by nlinarith, ?_, ?_⟩
  · field_simp
    exact_mod_cast (show m.minFac * 2 ≤ m by nlinarith)
  · rw [show 4 = 2 * 2 by decide, pow_mul, div_pow]
    have h1 : (m.minFac : ℚ)^2 / (m : ℚ)^2 ≤ 1 / (m : ℚ) := by
      field_simp
      exact hq
    simpa only [div_pow, one_pow] using pow_le_pow_left₀ (by positivity) h1 2

/-- A prime pair forces a positive score on the first coordinate of any
finite collection in which that coordinate has no repetitions. -/
lemma moment_pos (S : Finset ℕ) (f g : ℕ → ℕ)
    (hi : Set.InjOn f S) (hf : ∀ i ∈ S, 2 ≤ f i) (hg : ∀ i ∈ S, 2 ≤ g i)
    (k : ℕ) (hk : k ∈ S) (hfk : (f k).Prime) (hgk : (g k).Prime) :
    let r := fun m : ℕ => (m.minFac : ℚ) / m
    0 < ∑ i ∈ S, (r (f i) * r (g i)) ^ 4 * (4 * r (f i) - 3) := by
  intro r
  let T := S.erase k
  let B := T.filter fun i => ¬ (f i).Prime
  have hsub : ∀ i ∈ B, i ∈ S := fun _ h => (mem_erase.mp (mem_filter.mp h).1).2
  have ht : (∑ i ∈ B, 1 / (f i : ℚ)^2) < 1 / 3 := by
    have hj : Set.InjOn f B := fun i h j h' => hi (hsub i h) (hsub j h')
    have hb : ∀ m ∈ B.image f, 3 < m := by
      intro m hm
      obtain ⟨i, hi', rfl⟩ := mem_image.mp hm
      exact (composite_bounds (hf i (hsub i hi')) (mem_filter.mp hi').2).1
    have ht' := square_tail (B.image f) 3 (by decide) hb
    rw [sum_image hj] at ht'
    exact_mod_cast ht'
  let F := fun i => (r (f i) * r (g i)) ^ 4 * (4 * r (f i) - 3)
  have hneg : -3 * (∑ i ∈ B, 1 / (f i : ℚ)^2) ≤ ∑ i ∈ T, F i := by
    unfold B
    rw [sum_filter, mul_sum]
    refine sum_le_sum ?_
    intro i hi'
    have his := (mem_erase.mp hi').2
    have hx : 0 ≤ r (f i) := by unfold r; positivity
    have hy : 0 ≤ r (g i) := by unfold r; positivity
    unfold F
    split
    · rename_i hc
      have hw : (r (f i) * r (g i)) ^ 4 ≤ 1 / (f i : ℚ)^2 := by
        have hle : r (f i) * r (g i) ≤ r (f i) :=
          mul_le_of_le_one_right hx (ratio_le (hg i his))
        exact (pow_le_pow_left₀ (mul_nonneg hx hy) hle 4).trans
          (composite_bounds (hf i his) hc).2.2
      nlinarith [mul_nonneg (pow_nonneg (mul_nonneg hx hy) 4) hx]
    · rename_i h
      have hp : (f i).Prime := by tauto
      rw [show r (f i) = 1 from ratio_eq hp]
      norm_num
      positivity
  have hunit : F k = 1 := by
    unfold F
    rw [show r (f k) = 1 from ratio_eq hfk, show r (g k) = 1 from ratio_eq hgk]
    norm_num
  change 0 < ∑ i ∈ S, F i
  rw [← add_sum_erase S F hk, hunit]
  change 0 < 1 + ∑ i ∈ T, F i
  linarith

/-- Both inequalities follow from the original assertion. The argument
requires just one successful gap, even when all the others fail. -/
theorem necessary (h : ∀ n : ℕ, 3 ≤ n → 0 < a n) : H1 ∧ H2 := by
  have aux (n : ℕ) (hn : 3 ≤ n) :
      let q := p n
      let D := (Icc 2 q).filter fun d => 2 ∣ d ∧ Smooth5 d ∧ 2 ≤ q - d
      let r := fun m : ℕ => (m.minFac : ℚ) / m
      (0 < ∑ d ∈ D, (r (q - d) * r (q + d)) ^ 4 * (4 * r (q - d) - 3)) ∧
      (0 < ∑ d ∈ D, (r (q + d) * r (q - d)) ^ 4 * (4 * r (q + d) - 3)) := by
    intro q D r
    have hw := h n hn
    rw [a, card_pos] at hw
    obtain ⟨d, hd⟩ := hw
    obtain ⟨hI, he, hl, hr, hs⟩ := mem_filter.mp hd
    have hdD : d ∈ D := mem_filter.mpr ⟨hI, he, hs, hl.two_le⟩
    have hlb : ∀ i ∈ D, 2 ≤ q - i := fun _ hi => (mem_filter.mp hi).2.2.2
    have hrb : ∀ i ∈ D, 2 ≤ q + i := by
      intro i hi
      have := hlb i hi
      omega
    have il : Set.InjOn (fun i => q - i) D := by
      intro i hi j hj heq
      change q - i = q - j at heq
      have := hlb i hi
      have := hlb j hj
      omega
    have ir : Set.InjOn (fun i => q + i) D := by
      intro i _ j _ heq
      exact Nat.add_left_cancel heq
    exact ⟨moment_pos D _ _ il hlb hrb d hdD hl hr, moment_pos D _ _ ir hrb hlb d hdD hr hl⟩
  exact ⟨fun n hn => (aux n hn).1, fun n hn => (aux n hn).2⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a209266.main := by
  intro h1 h2 n hn
  let q := p n
  let D := (Icc 2 q).filter fun d => 2 ∣ d ∧ Smooth5 d ∧ 2 ≤ q - d
  let r := fun m : ℕ => (m.minFac : ℚ) / m
  let L := fun d => (r (q - d) * r (q + d)) ^ 4 * (4 * r (q - d) - 3)
  let U := fun d => (r (q + d) * r (q - d)) ^ 4 * (4 * r (q + d) - 3)
  have hL : 0 < ∑ d ∈ D, L d := h1 n hn
  have hU : 0 < ∑ d ∈ D, U d := h2 n hn
  have hpos := add_pos hL hU
  rw [← sum_add_distrib] at hpos
  rw [a, card_pos]
  by_contra h
  refine (not_lt_of_ge (sum_nonpos ?_)) hpos
  intro d hd
  obtain ⟨hi, he, hs, hl⟩ := mem_filter.mp hd
  have hr : 2 ≤ q + d := by omega
  have hsum : r (q - d) + r (q + d) ≤ 3/2 := by
    by_cases hp : (q - d).Prime
    · have hc : ¬ (q + d).Prime := fun hq => h ⟨d, mem_filter.mpr ⟨hi, he, hp, hq, hs⟩⟩
      unfold r
      linarith [ratio_le hl, (composite_bounds hr hc).2.1]
    · unfold r
      linarith [ratio_le hr, (composite_bounds hl hp).2.1]
  unfold L U
  rw [mul_comm (r (q + d)) (r (q - d)), ← mul_add]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)

end OMA.R_oeis_a209266_R3
