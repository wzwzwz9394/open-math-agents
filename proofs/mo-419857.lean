import OMAStatements.S_mo_419857

open OMA.S_mo_419857 TensorProduct Module in
theorem OMA.solution : type_of% @OMA.S_mo_419857.main := by
  intro k _ _
  refine ⟨fun A _ _ ε => ?_, ⟨⟨TrivSqZeroExt.sndHom k k, fun a ha => TrivSqZeroExt.ext
    (by simpa using ha DualNumber.eps) (by simpa using ha 1)⟩, fun h => by
    simpa using congrArg TrivSqZeroExt.snd (h.eq_zero _ ⟨2, DualNumber.eps_pow_two⟩)⟩, fun V _ _ β c hβ h => ?_⟩
  · have r : ∀ {n} (e : Basis (Fin n) k A) (e' : Fin n → A), IsDual ε e e' →
        ∀ a j, e.repr a j = ε (a * e' j) := fun e e' h a j => by
      conv_rhs => rw [← e.sum_repr a, Finset.sum_mul, map_sum]
      simp [h _ j]
    have nd : ∀ {n} (e : Basis (Fin n) k A) (e' : Fin n → A), IsDual ε e e' → Nondeg ε :=
      fun e e' h a ha => e.ext_elem fun j => by simp [r e e' h, ha]
    refine ⟨fun _ => ⟨fun h => ⟨_, _, _, LinearMap.BilinForm.apply_dualBasis_right
      (B := (LinearMap.mul k A).compr₂ ε) ⟨h, fun y hy => h y fun x => by rw [mul_comm]; exact hy x⟩
      ⟨fun x y => by simp [mul_comm]⟩ (finBasis k A)⟩, fun ⟨n, e, e', h⟩ => nd e e' h⟩, fun n e e' h => ?_⟩
    have := e.finiteDimensional_of_finite
    have t : ∀ a, ε (a * handle e e') = Algebra.trace k A a := fun a => by
      simp [Algebra.trace_eq_matrix_trace e, Matrix.trace, handle, Finset.mul_sum,
        Algebra.leftMulMatrix_eq_repr_mul, r e e' h, mul_assoc]
    have si : Special e e' ↔ handle e e' = 1 := by
      simp [Special, comul, handle, mul_assoc, ← Finset.mul_sum]
      exact ⟨fun h => by simpa using h 1, fun h a => by simp [h]⟩
    have tor : ε (handle e e') = n := by
      have := Algebra.trace_algebraMap_of_basis e 1
      simp at this
      simpa [this] using t 1
    have ti : ∀ φ : A ≃ₐ[k] (Fin n → k), ∀ a, Algebra.trace k A a = ∑ i, φ a i := fun φ a => by
      rw [← Algebra.trace_eq_of_algEquiv φ]
      simp [Algebra.trace_eq_matrix_trace (Pi.basisFun k (Fin n)), Matrix.trace,
        Algebra.leftMulMatrix_eq_repr_mul]
    have sp : IsReduced A → Nonempty (A ≃ₐ[k] (Fin n → k)) := fun _ => by
      have := IsArtinianRing.of_finite k A
      let f := ((IsArtinianRing.equivPi A).restrictScalars k).trans (AlgEquiv.piCongrRight
        fun I : MaximalSpectrum A => (AlgEquiv.ofBijective (Algebra.ofId k (A ⧸ I.asIdeal))
          IsAlgClosed.algebraMap_bijective_of_isIntegral).symm)
      exact ⟨f.trans (AlgEquiv.piCongrLeft' k _ ((Pi.basisFun k _).indexEquiv (e.map f.toLinearEquiv)))⟩
    have sr : Special e e' → IsReduced A := fun hs => ⟨fun x hx => nd e e' h x fun b => by
      rw [← mul_one (x * b), ← si.1 hs, t]
      exact (Algebra.isNilpotent_trace_of_isNilpotent ((Commute.all x b).isNilpotent_mul_right hx)).eq_zero⟩
    refine ⟨t, by simp [Z, tor], si, ⟨fun hs => (sp (sr hs)).elim fun φ => ⟨φ, fun a => by
      rw [← ti φ, ← t, si.1 hs, mul_one]⟩, fun ⟨φ, hφ⟩ => si.2 (sub_eq_zero.1 (nd e e' h _ fun b => by
      rw [sub_mul, map_sub, one_mul, mul_comm, t, ti φ, hφ, sub_self]))⟩, fun hs g => by
      simpa [Z, si.1 hs] using tor, fun hr => ?_, sr⟩
    obtain ⟨φ⟩ := sp hr
    obtain ⟨θ, hε⟩ : ∃ θ : Fin n → k, ∀ a, ε a = ∑ i, θ i * φ a i :=
      ⟨fun i => ε (φ.symm fun j => if i = j then 1 else 0), fun a => by
        simpa [mul_comm] using LinearMap.pi_apply_eq_sum_univ (ε ∘ₗ φ.symm.toLinearMap) (φ a)⟩
    have hh : ∀ i, θ i * φ (handle e e') i = 1 := fun i => by
      simpa [hε (_ * handle e e'), ti φ, Pi.single_apply] using t (φ.symm (Pi.single i 1))
    exact ⟨φ, θ, fun i => left_ne_zero_of_mul_eq_one (hh i), hε, fun g => by
      simp [Z, hε (_ ^ g), eq_inv_of_mul_eq_one_right (hh _)]⟩
  · classical
    have L : ∀ c c' : V ⊗[k] V, Zigzag β c → Zigzag β c' → c = TensorProduct.comm k V V c' := by
      intro c c' h h'
      obtain ⟨S, rfl⟩ := exists_finset c
      obtain ⟨T, rfl⟩ := exists_finset c'
      simp only [Zigzag, map_sum, LinearMap.rTensor_tmul, lid_tmul] at h h'
      conv_lhs => enter [2, i]; rw [← h' i.1, sum_tmul]; enter [2, j]; rw [hβ, smul_tmul]
      rw [Finset.sum_comm, map_sum]
      conv_rhs => enter [2, j]; rw [comm_tmul, ← h j.1, tmul_sum]
    obtain ⟨S, rfl⟩ := exists_finset c
    have z : ∀ v, ∑ i ∈ S, β v i.1 • i.2 = v := fun v => by simpa using h v
    have : FiniteDimensional k V := ⟨⟨S.image Prod.snd, eq_top_iff.2 fun v _ => by
      rw [← z v]
      exact Submodule.sum_smul_mem _ _ fun i hi =>
        Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hi))⟩⟩
    refine ⟨this, (L _ _ h h).symm, ?_, fun c' h' => (L c' c' h' h').trans (L _ _ h h').symm⟩
    rw [← LinearMap.trace_id, ← show ∑ i ∈ S, (β i.1).smulRight i.2 = LinearMap.id from
      LinearMap.ext fun v => by simp [hβ _ v, z]]
    simp
