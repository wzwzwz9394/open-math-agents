import OMAReductions.R_Green68_green_68_variants_bounded_intersection_R1_H1_R2

/-
# Descent and simple points

A lower-degree polynomial over any extension has few rational zeros
on the curve. Project its coefficients to the base field, keeping one
nonzero coefficient, then apply plane Bézout. We use the bound for both
factors of a hypothetical factorisation and again for a partial derivative.
-/

open MvPolynomial Finset
open OMA.R_Green68_green_68_variants_bounded_intersection_R1_H1_R2
open scoped Classical

theorem OMA.solution : OMA.R_Green68_green_68_variants_bounded_intersection_R1_H1_R2.H3 := by
  intro D p _ hd hp F hir deg A hz large
  subst D
  have bound {L : Type} [Field L] [Algebra (ZMod p) L] (G : MvPolynomial (Fin 2) L)
      (hn : G ≠ 0) (lt : G.totalDegree < F.totalDegree) :
      #(A.filter fun x ↦ eval (algebraMap (ZMod p) L ∘ x) G = 0) ≤ F.totalDegree * G.totalDegree := by
    -- Apply a linear functional to every coefficient and use Bézout over the base.
    obtain ⟨u, hu⟩ := exists_coeff_ne_zero hn
    obtain ⟨f, hf, _⟩ := Submodule.exists_le_ker_of_notMem
      (show G.coeff u ∉ (⊥ : Submodule (ZMod p) L) by simpa using hu)
    let P := ∑ m ∈ G.support, monomial m (f (G.coeff m))
    have le : P.totalDegree ≤ G.totalDegree := totalDegree_finsetSum_le fun m hm ↦
      (totalDegree_monomial_le m _).trans (le_totalDegree hm)
    have ne : P ≠ 0 := fun h ↦ hf (by
      simpa [P, coeff_sum, mem_support_iff.mpr hu] using congrArg (coeff u) h)
    refine (plane_bezout F P hir.prime
      (fun dv ↦ lt.not_ge ((totalDegree_le_of_dvd_of_isDomain dv ne).trans le)) _
      (fun x hx ↦ hz x (mem_filter.mp hx).1) ?_).trans (Nat.mul_le_mul_left _ le)
    intro x hx
    rw [← f.map_zero, ← (mem_filter.mp hx).2, eval_eq _ G, map_sum, map_sum]
    refine sum_congr rfl fun m _ ↦ ?_
    simp only [eval_monomial, Finsupp.prod, Function.comp_apply, ← map_pow, ← map_prod]
    rw [mul_comm (G.coeff m), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  constructor
  · -- The two factors together would account for at most D² rational points.
    intro L _ _
    set u := algebraMap (ZMod p) L
    have he : (MvPolynomial.map u F).totalDegree = F.totalDegree := by
      simp only [totalDegree, support_map_of_injective F u.injective]
    refine ⟨fun h ↦ ?_, ?_⟩
    · have := (isUnit_iff_totalDegree_of_isReduced.mp h).2
      omega
    intro G H e
    by_contra! bad
    rw [e] at he
    have hn : G * H ≠ 0 := by grind [totalDegree_zero]
    have ng := left_ne_zero_of_mul hn
    have nh := right_ne_zero_of_mul hn
    rw [totalDegree_mul_of_isDomain ng nh] at he
    have pos {P : MvPolynomial (Fin 2) L} (ne : P ≠ 0) (nu : ¬IsUnit P) : P.totalDegree ≠ 0 := by
      intro h
      rw [totalDegree_eq_zero_iff_eq_C.mp h] at ne nu
      exact nu ((isUnit_iff_ne_zero.mpr fun z ↦ ne (by rw [z, map_zero])).map C)
    have := pos ng bad.1
    have := pos nh bad.2
    have sum := Nat.add_le_add (bound G ng (by omega)) (bound H nh (by omega))
    rw [← mul_add, he] at sum
    refine large.not_ge ((card_le_card ?_).trans ((card_union_le _ _).trans sum))
    intro x hx
    simp [hx, ← mul_eq_zero, ← eval_mul, ← e, -eval_map, u, ← map_eval, hz x hx]
  -- A variable occurring with exponent in [1, p) gives a nonzero partial.
  have deg : 0 < F.totalDegree := by omega
  obtain ⟨m, hm, hsum⟩ := Finset.lt_sup_iff.mp deg
  obtain ⟨i, _, hi⟩ := exists_ne_zero_of_sum_ne_zero hsum.ne'
  have pos := Nat.pos_of_ne_zero hi
  have lt := (monomial_le_degreeOf i hm).trans_lt ((degreeOf_le_totalDegree ..).trans_lt hp)
  have hn : pderiv i F ≠ 0 := by
    intro h
    have hx := congrArg (coeff (m - Finsupp.single i 1)) h
    rw [coeff_pderiv, coeff_zero, tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr pos)] at hx
    have hv := (mul_eq_zero.mp hx).resolve_left (mem_support_iff.mp hm)
    simp [← Nat.cast_succ, Nat.sub_add_cancel pos] at hv
    exact lt.not_ge (Nat.le_of_dvd pos ((ZMod.natCast_eq_zero_iff _ _).mp hv))
  -- Differentiating lowers the total degree, so the same bound applies here.
  have hlt : (pderiv i F).totalDegree < F.totalDegree := by
    refine (Finset.sup_lt_iff deg).mpr fun n h ↦ ?_
    have hc := mem_support_iff.mp h
    rw [coeff_pderiv] at hc
    have he := le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul hc))
    rw [sum2] at he ⊢
    fin_cases i <;> simp at he <;> omega
  let bad x := eval x (pderiv i F) = 0
  refine ⟨i, A.filter fun x ↦ ¬ bad x, filter_subset _ _, ?_, fun _ h ↦ (mem_filter.mp h).2⟩
  rw [add_comm, ← card_filter_add_card_filter_not (s := A) bad]
  apply Nat.add_le_add_right
  simpa [bad, Function.comp_def] using
    (bound _ hn hlt).trans (Nat.mul_le_mul_left _ (Nat.le_sub_one_of_lt hlt))
