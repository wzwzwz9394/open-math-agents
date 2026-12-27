import OMAReductions.R_sierksma_tverberg_partitions_conjecture_R2_H2_R1

-- Step sierksma-tverberg-partitions-conjecture.R2.H2.R1.H2: hypothesis H2 of reduction sierksma-tverberg-partitions-conjecture.R2.H2.R1
-- Credit: @amp2600
-- H2 := ∀ d r : ℕ, 3 ≤ d → 3 ≤ r →     Dense {x : Fin ((r - 1) * (d + 1) + 1) → EuclideanSpace ℝ (Fin d) |       ∀ e : Fin (d + 1) ↪ Fin ((r - 1) * (d + 1) + 1),         AffineIndependent ℝ (fun i => x (e i))}

open Finset Module Filter Topology
theorem OMA.solution : OMA.R_sierksma_tverberg_partitions_conjecture_R2_H2_R1.H2 := by
  classical
  intro d r _ _
  let N := (r - 1) * (d + 1) + 1
  let E := EuclideanSpace ℝ (Fin d)
  let S := fun e : Fin (d+1) ↪ Fin N =>
    {x : Fin N → E | AffineIndependent ℝ (fun i => x (e i))}
  change Dense {x | ∀ e, x ∈ S e}
  suffices h : Dense (⋂ e, S e) from h.mono (fun _ ha => Set.mem_iInter.mp ha)
  apply dense_iInter_of_isOpen
  · intro e
    exact isOpen_setOfPred_affineIndependent.preimage
      (show Continuous (fun (x : Fin N → E) i => x (e i)) by fun_prop)
  intro e x
  let I := {i : Fin (d+1) // i ≠ 0}

  let B : Basis I ℝ E := (finBasisOfFinrankEq ℝ E (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d))).reindex
    (finSuccAboveEquiv 0)
  let v : I → E := fun i => x (e i) - x (e 0)
  let T : Module.End ℝ E := B.constr ℝ v
  let g : Fin (d+1) → E := fun i => if h : i ≠ 0 then B ⟨i,h⟩ else 0
  let u : Fin N → E := Function.extend e g (fun _ => 0)
  have hu : ∀ i, u (e i) = g i := fun i => e.injective.extend_apply g _ i
  let f : ℝ → Fin N → E := fun t => x - t • u
  have hf : Continuous f := by unfold f; fun_prop
  have hs : Dense (spectrum ℝ T)ᶜ := (Module.End.finite_spectrum T).countable.dense_compl ℝ
  have hsub : f '' (spectrum ℝ T)ᶜ ⊆ S e := by
    rintro _ ⟨t,ht,rfl⟩
    have hk : (T - t • (1 : Module.End ℝ E)).ker = ⊥ := by
      rw [← Module.End.eigenspace_def]
      exact not_ne_iff.mp (fun h => ht (Module.End.hasEigenvalue_iff_mem_spectrum.mp
        (Module.End.hasEigenvalue_iff.mpr h)))
    change AffineIndependent ℝ (fun i => f t (e i))
    rw [affineIndependent_iff_linearIndependent_vsub ℝ _ 0]
    have hEq : (fun i : I => f t (e i) -ᵥ f t (e 0)) = (T - t • (1 : Module.End ℝ E)) ∘ B := by
      funext i
      change x (e i) - t • u (e i) - (x (e 0) - t • u (e 0)) = T (B i) - t • B i
      have hi : u (e i) = B i := by rw [hu]; exact dif_pos i.property
      have h0 : u (e 0) = 0 := by rw [hu]; exact dif_neg (not_not.mpr rfl)
      have hT : T (B i) = v i := B.constr_basis ℝ v i
      rw [hi, h0, smul_zero, sub_zero, hT]
      exact sub_right_comm (x (e i)) (t • B i) (x (e 0))
    rw [hEq]
    exact B.linearIndependent.map' _ hk
  have hz : f 0 ∈ closure (S e) :=
    closure_mono hsub (image_closure_subset_closure_image hf ⟨0, hs 0, rfl⟩)
  simpa [f] using hz
