import OMAStatements.S_mo_316982

-- Credit: @pankajarm

open OMA.S_mo_316982 Module Polynomial
open scoped Padic

namespace OMA.P_mo_316982

noncomputable abbrev Q : K[X] := X^4 + C 9

lemma val9 : Padic.valuation (9 : K) = 2 := by
  rw [show (9 : K) = (3 : K)^2 by norm_num, Padic.valuation_pow]
  norm_num [Padic.valuation_p (p := 3)]

lemma valNeg (x : K) : Padic.valuation (-x) = Padic.valuation x := by
  by_cases h : x = 0
  · simp [h]
  rw [← neg_one_mul, Padic.valuation_mul (by norm_num) h]
  have hh := Padic.valuation_pow (-1 : K) 2
  norm_num [Padic.valuation_one] at hh ⊢
  omega

lemma val6 : Padic.valuation (6 : K) = 1 := by
  rw [show (6 : K) = (3 : K) * 2 by norm_num, Padic.valuation_mul (by norm_num) (by norm_num)]
  have h3 : Padic.valuation (3 : K) = 1 := Padic.valuation_p (p := 3)
  have h2 : Padic.valuation (2 : K) = 0 := by
    rw [Padic.valuation_ofNat, padicValNat.eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2)]
    rfl
  rw [h3, h2, add_zero]

lemma noNegOne (x : K) (hx : x^2 = -1) : False := by
  have h := congrArg Padic.valuation hx
  rw [Padic.valuation_pow, valNeg, Padic.valuation_one] at h
  let y : ℤ_[3] := ⟨x, (Padic.norm_le_one_iff_val_nonneg x).2 (by omega)⟩
  have hy : y^2 = -1 := by
    apply Subtype.ext
    rw [PadicInt.coe_pow, PadicInt.coe_neg, PadicInt.coe_one]
    exact hx
  have hh : (PadicInt.toZMod y)^2 = (-1 : ZMod 3) := by
    simpa using congrArg PadicInt.toZMod hy
  exact (by decide : ∀ a : ZMod 3, a^2 ≠ -1) _ hh

lemma noFourth (x : K) (hx : x^4 = -9) : False := by
  have h := congrArg Padic.valuation hx
  rw [Padic.valuation_pow, valNeg, val9] at h
  omega

lemma quadraticForm (p : K[X]) (hp : p.Monic) (hd : p.natDegree = 2) :
    p = X^2 + C (p.coeff 1) * X + C (p.coeff 0) := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow, hd]
  have h2 : p.coeff 2 = 1 := by simpa [hd] using hp.coeff_natDegree
  simp [Finset.sum_range_succ, h2, add_comm, add_left_comm]

lemma qIrred : Irreducible Q := by
  have hm : Q.Monic := monic_X_pow_add_C _ (by decide)
  rw [hm.irreducible_iff_natDegree']
  refine ⟨X_pow_add_C_ne_one (by decide) _, ?_⟩
  intro f g hf hg hfg hd
  have hs := hf.natDegree_mul hg
  rw [hfg, natDegree_X_pow_add_C] at hs
  simp only [natDegree_X_pow_add_C, Finset.mem_Ioc] at hd
  have noLin (p q : K[X]) (hq : q.Monic) (he : p*q = Q) (hq1 : q.natDegree = 1) : False := by
    rw [hq.eq_X_add_C hq1] at he
    have hh := congrArg (eval (-q.coeff 0)) he
    exact noFourth _ (by simpa [Q, eval_mul, add_eq_zero_iff_eq_neg] using hh.symm)
  have hg2 : g.natDegree = 2 := by
    by_contra hn
    exact noLin f g hg hfg (by omega)
  have hf2 : f.natDegree = 2 := by omega
  rw [quadraticForm f hf hf2, quadraticForm g hg hg2] at hfg
  generalize f.coeff 1 = a, f.coeff 0 = b, g.coeff 1 = c, g.coeff 0 = d at hfg
  have he : Q = X^4 + C (a+c)*X^3 + C (b+d+a*c)*X^2 + C (a*d+b*c)*X + C (b*d) := by
    rw [← hfg, C_add, C_add, C_add, C_add, C_mul, C_mul, C_mul, C_mul]
    ring
  have h3 : a+c = 0 := by
    have hh := congrArg (fun p : K[X] => p.coeff 3) he
    norm_num only [Q, coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, if_true, if_false, add_zero, zero_add] at hh
    exact hh.symm
  have h2 : b+d+a*c = 0 := by
    have hh := congrArg (fun p : K[X] => p.coeff 2) he
    norm_num only [Q, coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, if_true, if_false, add_zero, zero_add] at hh
    exact hh.symm
  have h1 : a*d+b*c = 0 := by
    have hh := congrArg (fun p : K[X] => p.coeff 1) he
    norm_num only [Q, coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, if_true, if_false, add_zero, zero_add] at hh
    exact hh.symm
  have h0 : b*d = 9 := by
    have hh := congrArg (fun p : K[X] => p.coeff 0) he
    norm_num only [Q, coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, if_true, if_false, add_zero, zero_add] at hh
    exact hh.symm
  have hh : a = 0 ∨ d = b := mul_eq_zero.mp (show a*(d-b) = 0 by linear_combination h1 - b*h3) |>.imp id sub_eq_zero.mp
  rcases hh with ha0 | hd0
  · subst a
    exact noNegOne (b/3) (by linear_combination (b*h2-h0)/9)
  · subst d
    have hb : b = 3 ∨ b = -3 := mul_eq_zero.mp (show (b-3)*(b+3) = 0 by linear_combination h0) |>.imp sub_eq_zero.mp (add_eq_zero_iff_eq_neg.mp)
    have ha : a^2 = 2*b := by linear_combination a*h3 - h2
    have hv := congrArg Padic.valuation ha
    rw [Padic.valuation_pow] at hv
    rcases hb with rfl | rfl
    · rw [show (2 : K)*3 = 6 by norm_num, val6] at hv
      omega
    · rw [show (2 : K)*(-3) = -6 by norm_num, valNeg, val6] at hv
      omega

noncomputable def A : Matrix (Fin 4) (Fin 4) K := !![0,0,0,-9; 1,0,0,0; 0,1,0,0; 0,0,1,0]

noncomputable def F : Module.End K W := A.toLin'

lemma fApply (x : W) : F x = ![-9*x 3, x 0, x 1, x 2] := by
  ext i
  fin_cases i <;> simp [F, A, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

lemma fChar : F.charpoly = Q := by
  rw [F, Matrix.charpoly_toLin', Matrix.charpoly]
  let B : Matrix (Fin 4) (Fin 4) K[X] := !![X,0,0,C 9; -1,X,0,0; 0,-1,X,0; 0,0,-1,X]
  have hB : A.charmatrix = B := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B, A, Matrix.charmatrix_apply, Matrix.diagonal_apply, Fin.ext_iff]
  have h0 : B.submatrix Fin.succ (0 : Fin 4).succAbove = !![X,0,0; -1,X,0; 0,-1,X] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have h3 : B.submatrix Fin.succ (3 : Fin 4).succAbove = !![-1,X,0; 0,-1,X; 0,0,-1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [hB, Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change (-1 : K[X])^0 * X * (B.submatrix Fin.succ (0 : Fin 4).succAbove).det +
    ((-1)^1 * 0 * (B.submatrix Fin.succ (1 : Fin 4).succAbove).det +
    ((-1)^2 * 0 * (B.submatrix Fin.succ (2 : Fin 4).succAbove).det +
    (-1)^3 * C 9 * (B.submatrix Fin.succ (3 : Fin 4).succAbove).det)) = Q
  have d0 : Matrix.det (!![X,0,0; -1,X,0; 0,-1,X] : Matrix (Fin 3) (Fin 3) K[X]) = X^3 := by
    rw [Matrix.det_fin_three]
    change X*X*X - X*0*(-1) - 0*(-1)*X + 0*0*0 + 0*(-1)*(-1) - 0*X*0 = X^3
    ring
  have d3 : Matrix.det (!![-1,X,0; 0,-1,X; 0,0,-1] : Matrix (Fin 3) (Fin 3) K[X]) = -1 := by
    rw [Matrix.det_fin_three]
    change (-1 : K[X])*(-1)*(-1) - (-1)*X*0 - X*0*(-1) + X*X*0 + 0*0*0 - 0*(-1)*0 = -1
    ring
  rw [h0, h3, d0, d3]
  change (-1 : K[X])^0 * X * X^3 + _ = X^4 + C 9
  ring

lemma fDet : F.det = 9 := by
  have h := congrArg (eval 0) fChar
  rw [LinearMap.eval_charpoly, map_zero, zero_sub, ← neg_one_smul K F, LinearMap.det_smul] at h
  norm_num [Q, show finrank K W = 4 by simp] at h
  exact h

lemma simpleOfQuartic {k M : Type*} [Field k] [AddCommGroup M] [Module k M]
    [FiniteDimensional k M] (f : Module.End k M) (c : k) (hc : f.charpoly = X^4 + C c)
    (hi : Irreducible (X^4 + C c)) (S : Submodule k M) (h : ∀ x ∈ S, f x ∈ S) :
    S = ⊥ ∨ S = ⊤ := by
  by_cases hb : S = ⊥
  · exact Or.inl hb
  right
  haveI : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr hb
  let g : Module.End k S := f.restrict h
  have hf : f ^ 4 + c • 1 = 0 := by
    have hf := f.aeval_self_charpoly
    rw [hc] at hf
    simpa only [map_add, map_pow, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one] using hf
  have hg : aeval g (X^4 + C c) = 0 := by
    simp only [map_add, map_pow, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]
    change (f.restrict h)^4 + c • 1 = 0
    rw [Module.End.pow_restrict 4 h]
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact LinearMap.congr_fun hf x.val
  have hd : (X^4 + C c) ∣ g.charpoly := (hi.dvd_iff_aeval_eq_zero hg).1 g.aeval_self_charpoly
  have H := natDegree_le_of_dvd hd g.charpoly_monic.ne_zero
  rw [← hc, LinearMap.charpoly_natDegree, LinearMap.charpoly_natDegree] at H
  by_contra hn
  exact (not_lt_of_ge H) (Submodule.finrank_lt hn)

lemma fSimple (S : Submodule K W) (h : ∀ x ∈ S, F x ∈ S) : S = ⊥ ∨ S = ⊤ :=
  simpleOfQuartic F 9 fChar qIrred S h

noncomputable def planeMap (j : Fin 4) : (Fin 2 → K) →ₗ[K] W where
  toFun x := x 0 • Pi.single 0 1 + x 1 • Pi.single j 1
  map_add' x y := by simp [add_smul]; abel
  map_smul' r x := by simp [smul_add, smul_smul]

noncomputable abbrev plane (j : Fin 4) := (planeMap j).range

lemma planeRank (j : Fin 4) (hj : j ≠ 0) : finrank K (plane j) = 2 := by
  have hi : Function.Injective (planeMap j) := by
    intro x y h
    ext i
    fin_cases i
    · simpa [planeMap, Pi.single_apply, hj.symm] using congrFun h 0
    · simpa [planeMap, Pi.single_apply, hj] using congrFun h j
  simpa using (LinearEquiv.ofInjective (planeMap j) hi).finrank_eq.symm

lemma planeStable (x : W) (h : x ∈ plane 2) : F (F x) ∈ plane 2 := by
  rcases h with ⟨u, rfl⟩
  refine ⟨![-9*u 1,u 0], ?_⟩
  ext i
  fin_cases i <;> simp [planeMap, fApply, Pi.single_apply]

lemma planeDiff : ¬ ∃ e : W ≃ₗ[K] W, (∀ x, e (F x) = F (e x)) ∧
    (∀ x, x ∈ plane 2 ↔ e x ∈ plane 1) := by
  rintro ⟨e, he, hv⟩
  let y : W := Pi.single 0 1
  have hy : y ∈ plane 1 := ⟨![1,0], by simp [planeMap, y]⟩
  have h := (hv _).1 (planeStable _ ((hv (e.symm y)).2 (by simpa using hy)))
  rw [he, he, e.apply_symm_apply] at h
  obtain ⟨u, hu⟩ := h
  have hh := congrFun hu 2
  simp [planeMap, fApply, y, Pi.single_apply, Fin.ext_iff] at hh

lemma weakOfRank (V : Submodule K W) (hV : finrank K V = 2) : Weak F V := by
  refine ⟨by rw [fDet, val9, hV]; rfl, ?_⟩
  intro S h
  rcases fSimple S h with rfl | rfl
  · have hd := LinearMap.det_eq_one_of_subsingleton (F.restrict h)
    simp [hd]
  · haveI : Subsingleton (W ⧸ (⊤ : Submodule K W)) := inferInstance
    have hd := LinearMap.det_eq_det_mul_det (⊤ : Submodule K W) F h
    simp [LinearMap.det_eq_one_of_subsingleton] at hd
    rw [← hd, fDet, val9, top_inf_eq, hV]
    norm_num

end OMA.P_mo_316982

open OMA.P_mo_316982

theorem OMA.solution : type_of% @OMA.S_mo_316982.main := by
  refine ⟨F, plane 2, plane 1, X^4 + C 9, ?_, ?_, ?_, planeRank 2 (by decide),
    planeRank 1 (by decide), weakOfRank _ (planeRank 2 (by decide)),
    weakOfRank _ (planeRank 1 (by decide)), fSimple, planeDiff⟩
  · exact (Module.End.isUnit_iff F).1 ((LinearMap.isUnit_iff_isUnit_det F).2 (by rw [fDet]; exact isUnit_iff_ne_zero.2 (by norm_num)))
  · simpa [Q, Polynomial.C_ofNat] using fChar
  · intro z hz
    have h : z^4 = -9 := by simpa [Polynomial.IsRoot, add_eq_zero_iff_eq_neg] using hz
    have hn := congrArg norm h
    norm_num [norm_pow, Complex.norm_natCast] at hn
    nlinarith [norm_nonneg z, sq_nonneg (‖z‖^2 - 3)]
