import OMAReductions.R_mo_26799_R1_H2_R1

-- Step mo-26799.R1.H2.R1.H2: hypothesis H2 of reduction mo-26799.R1.H2.R1
-- Credit: @amp2600
-- H2 := ∀ n : ℕ, 4 ≤ n → ∀ a : Fin n → ℂ,     (∀ k : ℕ, k + 2 ≤ n →       rootsInStrictConvexPosition ((derivative^[k]) (monicPolynomial n a)) (n-k)) →     ∀ s t : ℂ, s ≠ 0 →     let b := fun i : Fin n => s^(n-i.val) * (a i + (n.choose i.val : ℂ) * t^(n-i.val) +       ∑ j ∈ (Finset.univ.filter fun j : Fin n => i.val < j.val),         a j * (j.val.choose i.val : ℂ) * t^(j.val-i.val))     (∀ k : ℕ, k + 2 ≤ n →       rootsInStrictConvexPosition ((derivative^[k]) (monicPolynomial n b)) (n-k)) ∧     ∀ z : ℂ, ((derivative^[n-2]) (monicPolynomial n a)).eval z = 0 →       ((derivative^[n-2]) (monicPolynomial n b)).eval (s * (z-t)) = 0

open Finset Polynomial OMA.S_mo_26799

private lemma stretch (p : ℂ[X]) (u : ℂ) (k : ℕ) :
    (p.comp (C u * X)).coeff k = p.coeff k * u ^ k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp, coeff_add, hp, hq, coeff_add, add_mul]
  | monomial j a =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, mul_pow,
      ← mul_assoc, ← map_pow, ← map_mul, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
    split <;> simp_all

private lemma shift (n : ℕ) (a : Fin n → ℂ) (s t : ℂ) (hs : s ≠ 0) :
    monicPolynomial n (fun i => s^(n-i.val) * (a i + (n.choose i.val : ℂ) * t^(n-i.val) +
      ∑ j ∈ (Finset.univ.filter fun j : Fin n => i.val < j.val),
        a j * (j.val.choose i.val : ℂ) * t^(j.val-i.val))) =
      C (s^n) * (monicPolynomial n a).comp (C s⁻¹ * X + C t) := by
  have assoc (p : ℂ[X]) : p.comp (C s⁻¹ * X + C t) =
      (p.comp (X + C t)).comp (C s⁻¹ * X) := by
    rw [comp_assoc, add_comp, X_comp, C_comp]
  ext k
  rw [coeff_C_mul, assoc, stretch]
  simp only [monicPolynomial, add_comp, Polynomial.sum_comp, pow_comp, mul_comp, X_comp,
    C_comp, coeff_add, finsetSum_coeff, coeff_X_pow,
    coeff_C_mul, coeff_X_add_C_pow, mul_ite, mul_one, mul_zero]
  by_cases hk : k < n
  · let i : Fin n := ⟨k, hk⟩
    have e : (∑ j : Fin n, a j * (t^(j.val-k) * (j.val.choose k : ℂ))) =
        a i + ∑ j ∈ univ.filter (fun j : Fin n => k < j.val),
          a j * (j.val.choose k : ℂ) * t^(j.val-k) := by
      have sing : (∑ j : Fin n, if i = j then a j else 0) = a i := by simp
      rw [Finset.sum_filter, ← sing, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rcases lt_trichotomy j.val k with h | h | h
      · simp [Nat.choose_eq_zero_of_lt h, h.not_gt, show i ≠ j from fun eq => by
          subst j; exact (lt_irrefl _ h)]
      · have : j = i := Fin.ext h
        subst j
        simp [i]
      · simp [h, show i ≠ j from fun eq => by subst j; exact (lt_irrefl _ h)]
        <;> ring
    rw [e, if_neg hk.ne, zero_add, Finset.sum_eq_single i]
    · rw [if_pos (show k = i.val from rfl), show i.val = k from rfl,
        pow_sub₀ _ hs hk.le, inv_pow]
      ring
    · intro j _ hji
      exact if_neg (fun eq => hji (Fin.ext eq.symm))
    · simp
  · have h (j : Fin n) := lt_of_lt_of_le j.isLt (not_lt.mp hk)
    simp only [if_neg (h _).ne', Nat.choose_eq_zero_of_lt (h _), Nat.cast_zero, mul_zero,
      Finset.sum_const_zero, add_zero]
    by_cases he : k = n
    · subst k
      simp [inv_pow, hs]
    · simp [he, Nat.choose_eq_zero_of_lt (by omega : n < k)]

private lemma chain (p : ℂ[X]) (c s t : ℂ) (k : ℕ) :
    derivative^[k] (C c * p.comp (C s * X + C t)) =
    C (c * s^k) * (derivative^[k] p).comp (C s * X + C t) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, derivative_C_mul, derivative_comp,
      Function.iterate_succ_apply' derivative k p]
    simp [pow_succ, mul_assoc]

private lemma convexChange (A B : Set ℂ) (s t : ℂ) (hs : s ≠ 0)
    (mem : ∀ w, w ∈ B ↔ s⁻¹ * w + t ∈ A)
    (extreme : ∀ z ∈ A, z ∉ convexHull ℝ (A \ {z})) :
    B.ncard = A.ncard ∧ ∀ w ∈ B, w ∉ convexHull ℝ (B \ {w}) := by
  let f := fun z : ℂ => s⁻¹ * z + t
  have inj : Function.Injective f := fun z w h =>
    mul_left_cancel₀ (inv_ne_zero hs) (add_right_cancel h)
  have inv (z : ℂ) : f (s * (z-t)) = z := by
    dsimp [f]
    rw [← mul_assoc, inv_mul_cancel₀ hs, one_mul, sub_add_cancel]
  constructor
  · have h : f '' B = A := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact (mem w).mp hw
      · intro hz
        exact ⟨s * (z-t), (mem _).mpr (show f _ ∈ A from (inv z).symm ▸ hz), inv z⟩
    exact (Set.ncard_image_of_injective B inj).symm.trans (congrArg Set.ncard h)
  · intro w hw hc
    let U := convexHull ℝ (A \ {f w})
    apply extreme (f w) ((mem w).mp hw)
    have sub : B \ {w} ⊆ f ⁻¹' U := by
      intro z hz
      exact subset_convexHull ℝ _ ⟨(mem z).mp hz.1, fun e => hz.2 (inj e)⟩
    have cv : Convex ℝ (f ⁻¹' U) := by
      intro x hx y hy a b ha hb hab
      change f _ ∈ U
      have eq : f (a • x + b • y) = a • f x + b • f y := by
        have h : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
        simp only [f, Complex.real_smul]
        linear_combination -t * h
      rw [eq]
      exact convex_convexHull ℝ _ hx hy ha hb hab
    exact convexHull_min sub cv hc

theorem OMA.solution : OMA.R_mo_26799_R1_H2_R1.H2 := by
  intro n _ a ha s t hs b
  have root (k : ℕ) (w : ℂ) :
      (derivative^[k] (monicPolynomial n b)).eval w = 0 ↔
      (derivative^[k] (monicPolynomial n a)).eval (s⁻¹ * w + t) = 0 := by
    dsimp only [b]
    rw [shift n a s t hs, chain, eval_mul, eval_C, eval_comp]
    simp [hs]
  constructor
  · intro k hk
    obtain ⟨size, extreme⟩ := ha k hk
    obtain ⟨eq, good⟩ := convexChange
      {z | (derivative^[k] (monicPolynomial n a)).eval z = 0}
      {z | (derivative^[k] (monicPolynomial n b)).eval z = 0}
      s t hs (root k) extreme
    exact ⟨eq.trans size, good⟩
  · intro z hz
    rw [root, ← mul_assoc, inv_mul_cancel₀ hs, one_mul, sub_add_cancel]
    exact hz
