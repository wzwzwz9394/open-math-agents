import OMAStatements.S_mo_369335
-- Tangent space: evaluation at the points identifies S / I with k^n; a homomorphism φ : I → S / I is determined by the values of
-- φ ((X_j - a_ij) e_i) at the i-th point, and all values occur, through the partial derivatives.
open MvPolynomial OMA.S_mo_369335
theorem t (k : Type) [Field k] (n d : ℕ) (a : Fin n → Fin d → k) (h : Function.Injective a) :
    Module.finrank k (Tangent (pointsIdeal a)) = n * d := by
  let F : MvPolynomial (Fin d) k →ₐ[k] (Fin n → k) := Pi.algHom _ _ fun i => aeval (a i)
  have I : pointsIdeal a = RingHom.ker F := by
    ext
    simp [pointsIdeal, F, funext_iff, aeval_eq_eval]
  have e i : ∃ p, F p = Pi.single i 1 := by
    have j : ∃ p : MvPolynomial (Fin d) k, eval (a i) p = 1 ∧ ∀ j ≠ i, eval (a j) p = 0 := by
      have q j : ∃ p : MvPolynomial (Fin d) k, eval (a i) p = 1 ∧ (j ≠ i → eval (a j) p = 0) := by
        by_cases e : j = i
        · exact ⟨1, by simp [e]⟩
        · have ⟨l, m⟩ := Function.ne_iff.1 (h.ne e)
          exact ⟨C (a i l - a j l)⁻¹ * (X l - C (a j l)), by simp [sub_ne_zero.2 m.symm], by simp⟩
      choose p q r using q
      exact ⟨∏ j, p j, by simp [q], fun j e => by rw [map_prod, Finset.prod_eq_zero (Finset.mem_univ j) (r j e)]⟩
    have ⟨p, q, r⟩ := j
    refine ⟨p, funext fun j => ?_⟩
    by_cases e : j = i <;> simp_all [F, aeval_eq_eval]
  choose e u using e
  have s : Function.Surjective F := fun v => ⟨∑ i, v i • e i, by simp [u, ← Pi.single_smul, Finset.univ_sum_single]⟩
  rw [I]
  let E := Ideal.quotientKerAlgEquivOfSurjective s
  have G f q : E (f • q) = F f * E q := by
    rw [Algebra.smul_def, map_mul]
    rfl
  have m i j : (X j - C (a i j)) * e i ∈ RingHom.ker F := by
    rw [RingHom.mem_ker, map_mul, u]
    ext l
    by_cases e : l = i <;> simp [F, e]
  let Ψ : Tangent (RingHom.ker F) →ₗ[k] Fin n → Fin d → k := ⟨⟨fun φ i j => E (φ ⟨_, m i j⟩) i, fun _ _ => by ext; simp⟩, fun _ _ => by ext; simp⟩
  have : Function.Bijective Ψ := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun φ z => LinearMap.ext fun f => E.injective (funext fun i => ?_), fun v => ⟨⟨⟨fun f => E.symm fun i => ∑ j, v i j * eval (a i) (pderiv j f.1), fun _ _ => ?_⟩, fun f g => ?_⟩, ?_⟩⟩
    · let J := Ideal.span (Set.range fun j => X j - C (a i j))
      have T : Ideal.Quotient.mk J = (Ideal.Quotient.mk J).comp (C.comp (eval (a i))) := ringHom_ext (by simp) fun j => by
        simpa using Ideal.Quotient.eq.2 (Ideal.subset_span ⟨j, rfl⟩ : X j - C (a i j) ∈ J)
      have w : eval (a i) f.1 = 0 := by simpa [F, aeval_eq_eval] using congrFun f.2 i
      have ⟨g, l⟩ := Ideal.mem_span_range_iff_exists_fun.1 (Ideal.Quotient.eq_zero_iff_mem.1 (by rw [T]; simp [w]) : f.1 ∈ J)
      have : e i • f = ∑ j, g j • (⟨_, m i j⟩ : RingHom.ker F) := Subtype.ext (by
        simp [← l, Finset.mul_sum]
        ring_nf)
      have z j : E (φ ⟨_, m i j⟩) i = 0 := congr($z i j)
      have := congr(E (φ $this) i)
      simp only [map_sum, map_smul, G] at this
      simpa [z, u] using this
    · apply E.injective
      ext
      simp [mul_add, Finset.sum_add_distrib]
    · apply E.injective
      ext i
      have w : eval (a i) g.1 = 0 := by simpa [F, aeval_eq_eval] using congrFun g.2 i
      simp [G, w, F, aeval_eq_eval, Finset.mul_sum, mul_left_comm]
    · ext i j
      have w : eval (a i) (e i) = 1 := by simpa [F, aeval_eq_eval] using congrFun (u i) i
      simp [Ψ, w, pderiv_X, Pi.single_apply, apply_ite]
  simp [(LinearEquiv.ofBijective Ψ this).finrank_eq, Module.finrank_pi_fintype]
theorem OMA.solution : type_of% @OMA.S_mo_369335.main := by
  refine ⟨fun P H _ _ _ f c o => ?_, fun E B _ _ _ p o s i => ?_, fun A R _ _ _ _ _ => ?_, t, fun k _ => t k 8 4⟩
  · have i := Set.image_univ ▸ (IrreducibleSpace.isIrreducible_univ P).image f c.continuousOn
    have K Z (h : IsIrreducible Z) (n : (Z ∩ Set.range f).Nonempty) := (subset_closure_inter_of_isPreirreducible_of_isOpen h.2 o n).trans (closure_mono Set.inter_subset_right)
    exact ⟨⟨i.closure, fun Z h l => K Z h (i.1.mono fun x m => ⟨l (subset_closure m), m⟩)⟩, fun Z h n => (K Z h.1 n).antisymm (h.2 i.closure (K Z h.1 n))⟩
  · have ⟨b⟩ := (inferInstance : Nonempty B)
    have ⟨x, _⟩ := s b
    exact (irreducibleSpace_def E).2 ((IrreducibleSpace.isIrreducible_univ B).preimage_of_isPreirreducible_fiber p o (fun b => (i b).2) ⟨p x, ⟨⟩, x, rfl⟩)
  · rw [← isClosed_compl_iff]
    convert PrimeSpectrum.isClosedMap_comap_of_isIntegral (algebraMap A R) (algebraMap_isIntegral_iff.2 inferInstance) _ (Algebra.isOpen_etaleLocus (R := A) (A := R)).isClosed_compl
    ext
    simp [and_comm]
