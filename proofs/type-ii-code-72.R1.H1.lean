import OMAReductions.R_type_ii_code_72_R1

-- Credit: @ordinarybob

/-!
# Self-dual binary codes of length 72 have dimension 36

We prove `OMA.R_type_ii_code_72_R1.H1`: every self-dual linear code `C ⊆ (Fin 72 → ZMod 2)` has
`Module.finrank (ZMod 2) C = 36`. The dot-product pairing identifies `Fin 72 → ZMod 2` with its
dual, restriction to `C` is surjective over the field `ZMod 2`, and its kernel is `C` by
self-duality; rank-nullity yields `finrank C + finrank C = 72`.
-/

open Matrix

theorem OMA.solution : OMA.R_type_ii_code_72_R1.H1 := by
  intro C hC
  let ψ : (Fin 72 → ZMod 2) →ₗ[ZMod 2] Module.Dual (ZMod 2) (Fin 72 → ZMod 2) :=
    { toFun := fun v =>
        { toFun := fun u => u ⬝ᵥ v
          map_add' := fun u₁ u₂ => add_dotProduct u₁ u₂ v
          map_smul' := fun c u => by simp [smul_dotProduct] }
      map_add' := fun v₁ v₂ => LinearMap.ext fun u => dotProduct_add u v₁ v₂
      map_smul' := fun c v => LinearMap.ext fun u => by simp [dotProduct_smul] }
  have hψ_surj : Function.Surjective ψ := by
    intro f
    refine ⟨fun i => f (Pi.single i 1), LinearMap.ext fun u => ?_⟩
    have hu : u = ∑ i : Fin 72, u i • Pi.single i (1 : ZMod 2) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hu]
    simp [ψ, dotProduct, map_sum, map_smul, smul_eq_mul]
  let φ : (Fin 72 → ZMod 2) →ₗ[ZMod 2] Module.Dual (ZMod 2) C := C.subtype.dualMap.comp ψ
  have hres_surj : Function.Surjective C.subtype.dualMap := by
    intro f
    obtain ⟨D, hCD⟩ := Submodule.exists_isCompl C
    let g : (Fin 72 → ZMod 2) →ₗ[ZMod 2] ZMod 2 := f.comp (Submodule.projectionOnto C D hCD)
    refine ⟨g, LinearMap.ext fun u => ?_⟩
    exact congrArg f (Submodule.projectionOnto_apply_left hCD u)
  have hφ_surj : Function.Surjective φ := hres_surj.comp hψ_surj
  have hrange : LinearMap.range φ = ⊤ := LinearMap.range_eq_top.mpr hφ_surj
  have hker : LinearMap.ker φ = C := by
    ext v
    simp only [LinearMap.mem_ker, hC v]
    constructor
    · intro hv u hu
      have h := LinearMap.congr_fun hv ⟨u, hu⟩
      simpa [φ, ψ] using h
    · intro hv
      exact LinearMap.ext fun ⟨u, hu⟩ => by simpa [φ, ψ] using hv u hu
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [hrange, hker, finrank_top, Subspace.dual_finrank_eq] at hrn
  have hdimV : Module.finrank (ZMod 2) (Fin 72 → ZMod 2) = 72 := by simp
  omega
