import OMAStatements.S_mo_404085

def fibH {E B F : Type} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace F]
    {f : E → B} (e : E ≃ₜ B × F) (he : ∀ x, (e x).1 = f x) (c : B) : {x // f x = c} ≃ₜ F where
  toFun x := (e x).2
  invFun y := ⟨e.symm (c, y), by simp [← he]⟩
  left_inv x := Subtype.ext (e.symm_apply_eq.2 (Prod.ext ((he x).trans x.2).symm rfl))
  right_inv y := by simp

open OMA.S_mo_404085 MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_404085.main :=
  ⟨⟨⟨inferInstance, inferInstance⟩, fun E B F _ _ _ _ _ e he => ⟨fun c => ⟨fibH e he c⟩,
    fun c d => ⟨(fibH e he c).trans (fibH e he d).symm⟩, fun ⟨b⟩ => by
      have := (contractible_iff_id_nullhomotopic F).2 (by
        convert ((id_nullhomotopic E).comp_left ⟨fun y => e.symm (b, y), by fun_prop⟩).comp_right
          ⟨fun x => (e x).2, by fun_prop⟩
        ext; simp)
      exact ⟨this, inferInstance⟩⟩⟩,
  fun a g ha => by
    have E (x : Fin 3 → ℂ) : eval x (lift23 g) = eval (Fin.tail x) g := by
      rw [show lift23 = rename (R := ℂ) Fin.succ from algHom_ext fun i => by fin_cases i <;> simp [lift23]]
      exact eval_rename _ x g
    let Φ : (Fin 3 → ℂ) ≃ₜ ℂ × (Fin 2 → ℂ) :=
      { toFun x := (eval x (triPoly a g), Fin.tail x)
        invFun p := Fin.cons (a⁻¹ * (p.1 - eval p.2 g)) p.2
        left_inv x := by simp [triPoly, E, ha]
        right_inv p := by simp [triPoly, E, ha]
        continuous_toFun := (MvPolynomial.continuous_eval _).prodMk (by fun_prop)
        continuous_invFun := (continuous_const.mul (continuous_fst.sub
          ((MvPolynomial.continuous_eval g).comp continuous_snd))).finCons continuous_snd }
    refine ⟨⟨Φ, fun _ => rfl⟩, fun c => ⟨fibH Φ (fun _ => rfl) c⟩, fun c => ?_⟩
    have hC (n) : (C a⁻¹ * C a : MvPolynomial (Fin n) ℂ) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ ha, map_one]
    let φ := aeval (R := ℂ) ![C a⁻¹ * (C c - g), X 0, X 1]
    have h1 : ∀ p, φ (lift23 p) = p := AlgHom.congr_fun (algHom_ext (f := φ.comp lift23)
      (g := .id ℂ _) fun i => by fin_cases i <;> simp [φ, lift23])
    have h2 : φ (triPoly a g - C c) = 0 := by
      rw [triPoly, map_sub, map_add, h1]
      simp [φ]
      linear_combination (C c - g) * hC 2
    refine ⟨.ofAlgHom (Ideal.Quotient.liftₐ _ φ fun p hp => ?_) ((Ideal.Quotient.mkₐ ℂ _).comp lift23)
      (AlgHom.ext h1) (Ideal.Quotient.algHom_ext ℂ ?_)⟩
    · obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.1 hp
      rw [map_mul, h2, mul_zero]
    rw [AlgHom.comp_assoc, Ideal.Quotient.liftₐ_comp, AlgHom.id_comp]
    ext i
    fin_cases i
    · show Ideal.Quotient.mk _ (lift23 (φ (X 0))) = Ideal.Quotient.mk _ (X 0)
      exact Ideal.Quotient.eq.2 (Ideal.mem_span_singleton'.2 ⟨-C a⁻¹, by
        simp [φ, triPoly, lift23]
        linear_combination (-X 0) * hC 3⟩)
    all_goals simp [φ, lift23],
  ⟨fun d f hd hf i => by
    have : Finsupp.single i 1 ∉ f.support := fun h => by
      have := hf _ h
      simp [Finsupp.single_apply] at this
      omega
    rw [eval_zero, constantCoeff_eq, coeff_pderiv]
    simp [notMem_support_iff.1 this],
   fun n u => (isUnit_iff_eq_C_of_isReduced.1 u.isUnit).imp fun r h => ⟨h.1.ne_zero, h.2⟩,
   by
    rintro ⟨e⟩
    have h : Ideal.Quotient.mk (Ideal.span {(X 0 * X 1 - 1 : MvPolynomial (Fin 3) ℂ)}) (X 0) *
        Ideal.Quotient.mk _ (X 1) = 1 := by
      rw [← map_mul, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq]
      exact Ideal.mem_span_singleton_self _
    obtain ⟨c, -, hc⟩ := isUnit_iff_eq_C_of_isReduced.1 ((IsUnit.of_mul_eq_one _ h).map e)
    have key (t : ℂ) (ht : t ≠ 0) : t = c := by
      simpa using congrArg (Ideal.Quotient.liftₐ _ (aeval (R := ℂ) ![t, t⁻¹, 0]) fun p hp => by
        obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.1 hp
        simp [ht]) (e.injective (hc.trans (e.commutes c).symm))
    exact absurd ((key 1 one_ne_zero).trans (key 2 two_ne_zero).symm) (by norm_num)⟩,
  fun A _ _ ⟨e⟩ => by
    refine ⟨(Polynomial.isDomain_iff.1 (e.toMulEquiv.isDomain _)).1, fun u => ?_,
      fun c => ⟨(Polynomial.quotientSpanXSubCAlgEquiv _).restrictScalars ℂ⟩⟩
    obtain ⟨c, h, hc⟩ := isUnit_iff_eq_C_of_isReduced.1 ((u.isUnit.map Polynomial.C).map e)
    exact ⟨c, h.ne_zero, Polynomial.C_injective (e.injective (hc.trans (e.commutes c).symm))⟩⟩
